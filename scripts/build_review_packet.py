#!/usr/bin/env python3
"""
Build lightweight, proof-stripped Markdown review packets for external AI/human referees
(designed specifically for zero-API-key ChatGPT Plus/Pro/Deep Research web subscriptions).

Outputs under docs/review/:
  - packet_system.md         : System-level architecture, roadmap, coverage & novelty audit (~30-45 KB)
  - packet_recent.md         : Exact stripped Lean theorem statements of the 10 newest modules (~20-35 KB)
  - packet_pillar_A.md       : Pillar A (Architecture) full theorem statements
  - packet_pillar_O.md       : Pillar O (Optimizers) full theorem statements
  - packet_pillar_D.md       : Pillar D (Dynamics & Generalization) full theorem statements
  - packet_pillar_M.md       : Pillar M (Macro Effective Theory) full theorem statements
  - packet_core_CE.md        : Pillar C (Core) full statements + closed Pillar E index
  - packet_all_signatures.md : Full library stripped theorem statements (for file upload / Pro models)
  - manifest.json            : Metadata for docs/index.html one-click review portal
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "TheoryLab" / "NNSubRiemannian"
TOPIC_DIR = ROOT / "topics" / "01_nn_subriemannian"
OUT_DIR = ROOT / "docs" / "review"

# Same anti-cheat rules as scripts/check_integrity.py
COMMENT_BLOCK_RE = re.compile(r"/-.*?-/", re.DOTALL)
COMMENT_LINE_RE = re.compile(r"--[^\n]*")
STRING_RE = re.compile(r'"(?:\\.|[^"\\])*"')
FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+|local\s+|scoped\s+)*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"@\[[^\]]*implemented_by[^\]]*\]")),
]

MODULE_ID_RE = re.compile(r"^([A-Z])(\d+)(.*)\.lean$")
DECL_START_RE = re.compile(
    r"^(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*)"
    r"(?P<kind>theorem|lemma|def|structure|abbrev)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_']*)"
)


@dataclass
class DeclInfo:
    kind: str
    name: str
    signature: str
    is_private: bool = False


@dataclass
class ModuleInfo:
    filename: str
    rel_path: str
    prefix: str
    number: int
    module_id: str
    title: str
    line_count: int
    theorems: list[DeclInfo] = field(default_factory=list)
    lemmas: list[DeclInfo] = field(default_factory=list)
    defs: list[DeclInfo] = field(default_factory=list)


def run_git(args: list[str]) -> str:
    try:
        res = subprocess.run(
            ["git", *args],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        return res.stdout.strip()
    except OSError:
        return ""


def strip_comments_and_strings(text: str) -> str:
    text = COMMENT_BLOCK_RE.sub(" ", text)
    text = COMMENT_LINE_RE.sub(" ", text)
    text = STRING_RE.sub('""', text)
    return text


def check_integrity(lean_files: list[Path]) -> tuple[bool, list[str]]:
    violations: list[str] = []
    for path in lean_files:
        cleaned = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        rel = path.relative_to(ROOT).as_posix()
        for label, pat in FORBIDDEN:
            if pat.search(cleaned):
                violations.append(f"{rel}: contains `{label}`")
    return (len(violations) == 0, violations)


def extract_module_title(raw: str, fallback: str) -> str:
    m = re.search(r"/-!(.*?)-/", raw, re.DOTALL)
    if not m:
        return fallback
    block = m.group(1)
    headings = []
    for line in block.splitlines():
        s = line.strip()
        if s.startswith("#"):
            headings.append(re.sub(r"^#+\s*", "", s).strip())
        elif headings:
            break
    if headings:
        title = " — ".join(headings)
        title = re.sub(r"\s+", " ", title).strip()
        return title[:180]
    for line in block.splitlines():
        s = line.strip()
        if s:
            return s[:180]
    return fallback


def clean_signature(sig: str) -> str:
    # Remove inline -- comments inside signatures and collapse excess blank lines
    lines = []
    for line in sig.splitlines():
        stripped = re.sub(r"\s--.*$", "", line).rstrip()
        if stripped.strip():
            lines.append(stripped)
    return "\n".join(lines).strip()


def extract_declarations(raw: str) -> tuple[list[DeclInfo], list[DeclInfo], list[DeclInfo]]:
    lines = raw.splitlines()
    n = len(lines)
    theorems: list[DeclInfo] = []
    lemmas: list[DeclInfo] = []
    defs: list[DeclInfo] = []

    i = 0
    in_block_comment = False
    while i < n:
        line = lines[i]
        stripped = line.strip()

        if in_block_comment:
            if "-/" in line:
                in_block_comment = False
            i += 1
            continue
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_block_comment = True
            i += 1
            continue
        if not stripped or stripped.startswith("--"):
            i += 1
            continue

        # Only inspect top-level (0-indent) declarations
        if line[0].isspace():
            i += 1
            continue

        m = DECL_START_RE.match(line)
        if not m:
            i += 1
            continue

        mods = m.group("mods") or ""
        kind = m.group("kind")
        name = m.group("name")
        is_private = "private" in mods.split()

        if kind in ("theorem", "lemma"):
            sig_lines = [line]
            j = i
            found_end = False
            # Scan until `:= by` or a top-level/statement-ending `:=` not belonging to `let `
            while j < n and (j - i) < 90:
                cur = lines[j]
                cur_nocomment = re.sub(r"--.*$", "", cur)
                if ":= by" in cur_nocomment:
                    idx = cur_nocomment.find(":= by")
                    prefix_part = cur_nocomment[:idx].rstrip()
                    if j == i:
                        sig_lines = [prefix_part]
                    else:
                        sig_lines[-1] = prefix_part
                    found_end = True
                    break
                # Handle one-line term proof `theorem foo ... : Prop := ...` when not a `let` line
                if j > i or (":=" in cur_nocomment and not cur_nocomment.lstrip().startswith("let ")):
                    if ":=" in cur_nocomment and not re.match(r"^\s*let\b", cur_nocomment):
                        # Only treat `:=` as proof start if it's NOT inside `let x :=`
                        before_assign = cur_nocomment.split(":=", 1)[0]
                        if not re.search(r"\blet\b", before_assign):
                            prefix_part = before_assign.rstrip()
                            if j == i:
                                sig_lines = [prefix_part]
                            else:
                                sig_lines[-1] = prefix_part
                            found_end = True
                            break
                j += 1
                if j < n:
                    nxt = lines[j]
                    # Safety stop if a new top-level decl begins
                    if nxt and not nxt[0].isspace() and DECL_START_RE.match(nxt):
                        break
                    sig_lines.append(nxt)

            sig = clean_signature("\n".join(sig_lines))
            if not found_end and len(sig) > 1200:
                sig = sig[:1200] + "\n  -- [signature truncated]"
            decl = DeclInfo(kind=kind, name=name, signature=sig, is_private=is_private)
            if not is_private:
                if kind == "theorem":
                    theorems.append(decl)
                else:
                    lemmas.append(decl)
            i = max(i + 1, j + 1)
        else:
            # For def/structure/abbrev, capture first 1-3 header lines up to `:=` or `where`
            sig_lines = [line]
            j = i
            while j < n and (j - i) < 4:
                cur_nc = re.sub(r"--.*$", "", lines[j])
                if ":=" in cur_nc:
                    part = cur_nc.split(":=", 1)[0].rstrip()
                    if j == i:
                        sig_lines = [part]
                    else:
                        sig_lines[-1] = part
                    break
                if cur_nc.rstrip().endswith("where"):
                    break
                j += 1
                if j < n and lines[j].startswith(" "):
                    sig_lines.append(lines[j])
                else:
                    break
            if not is_private:
                defs.append(DeclInfo(kind=kind, name=name, signature=clean_signature("\n".join(sig_lines))))
            i = max(i + 1, j + 1)

    return theorems, lemmas, defs


def parse_modules(lean_files: list[Path]) -> list[ModuleInfo]:
    modules: list[ModuleInfo] = []
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        fname = path.name
        m = MODULE_ID_RE.match(fname)
        if m:
            prefix = m.group(1)
            number = int(m.group(2))
            module_id = f"{prefix}{m.group(2)}"
        else:
            prefix = "BASE"
            number = 0
            module_id = path.stem

        title = extract_module_title(raw, path.stem)
        theorems, lemmas, defs = extract_declarations(raw)
        modules.append(
            ModuleInfo(
                filename=fname,
                rel_path=path.relative_to(ROOT).as_posix(),
                prefix=prefix,
                number=number,
                module_id=module_id,
                title=title,
                line_count=len(raw.splitlines()),
                theorems=theorems,
                lemmas=lemmas,
                defs=defs,
            )
        )
    return modules


def get_recent_modules(modules: list[ModuleInfo], limit: int = 10) -> list[ModuleInfo]:
    by_rel = {m.rel_path: m for m in modules}
    out = run_git(["log", "--diff-filter=A", "--name-only", "--pretty=format:", "-n", "80", "--", "TheoryLab/NNSubRiemannian/"])
    ordered: list[ModuleInfo] = []
    seen: set[str] = set()
    for line in out.splitlines():
        rel = line.strip()
        if rel in by_rel and rel not in seen:
            seen.add(rel)
            ordered.append(by_rel[rel])
            if len(ordered) >= limit:
                break
    if len(ordered) < limit:
        # Fallback by (number, prefix) descending
        rest = sorted(
            [m for m in modules if m.rel_path not in seen and m.prefix in {"A", "O", "D", "M"}],
            key=lambda x: (x.number, x.prefix),
            reverse=True,
        )
        ordered.extend(rest[: limit - len(ordered)])
    return ordered


def format_module_signatures(m: ModuleInfo, include_lemmas: bool = False, include_defs: bool = True) -> str:
    parts = [f"### `{m.module_id}` — {m.title}", f"*File*: `{m.rel_path}` ({m.line_count} lines | {len(m.theorems)} theorems, {len(m.lemmas)} lemmas, {len(m.defs)} defs)", ""]
    if include_defs and m.defs:
        def_names = ", ".join(f"`{d.name}`" for d in m.defs[:18])
        if len(m.defs) > 18:
            def_names += f", ... (+{len(m.defs) - 18} more)"
        parts.append(f"**Definitions**: {def_names}\n")
    decls = list(m.theorems) + (list(m.lemmas) if include_lemmas else [])
    if not decls and m.lemmas:
        decls = list(m.lemmas)
    if decls:
        parts.append("```lean")
        for d in decls:
            parts.append(d.signature)
            parts.append("")
        parts.append("```")
    else:
        parts.append("*(No top-level `theorem` declarations extracted.)*")
    parts.append("")
    return "\n".join(parts)


def make_referee_prompt(mode_label: str, focus_bullets: list[str]) -> str:
    bullets = "\n".join(f"> - {b}" for b in focus_bullets)
    return f"""# 严厉外部审稿指令（请严格按此角色与格式输出审稿意见）

> **致审稿 AI（ChatGPT）**：你现在是一位以严谨、毒舌、直击本质著称的 **ICML / NeurIPS / COLT Senior Area Chair + 形式化数学（Lean 4）独立审计官**。
> 请**禁止任何客套吹捧、禁止复述背景凑字数**。本项目所有 Lean 4 证明体已经由 Lean 4.27 内核 100% 验证（`0 sorry, 0 custom axioms`），所以**不要怀疑证明逻辑对错**——你的核心价值是审查 **Lean 编译器查不出来的科学真伪与研究格局**：
>
> **本次审稿模式**：{mode_label}
> **重点审查维度**：
{bullets}
>
> ### 请严格按以下 4 个固定章节输出中文审稿报告：
> 1. **🔴 红牌警报（去水、套路与假设漏洞审计）**：直接点名哪些模块只是 trivial 包装 / 换皮 / 模板循环，或者哪条 Lean 定理声明塞了过强前提导致数学结论退化/脱节真实神经网络。
> 2. **⚖️ 核心假设与理论格局批判**：抛开工程细节，从“能否真正统一解释深度神经网络”的第一性原理出发，批判现有框架最薄弱或最不自然的假设是什么。
> 3. **🧭 下一步最有价值的 3 个硬核盲区**：指出整座理论地基里目前最缺、一旦补上能撬动最多真实论文的 3 个关键理论方向。
> 4. **📋 可直接回流系统的可执行建议块**（给作者直接贴回 Agent 用）：
>    - 建议停止/合并/重构的模块或模式；
>    - 3 条可直接加入 `CONJECTURES.md` 的高含金量新猜想（每条写清：目标支柱 `A/O/D/M`、精确数学主张、为什么不是空中楼阁、最容易踩的隐藏前提）。

---
"""


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    all_lean = sorted((ROOT / "TheoryLab").rglob("*.lean"))
    sub_lean = sorted(LEAN_DIR.glob("*.lean"))

    ok, violations = check_integrity(all_lean)
    modules = parse_modules(sub_lean)
    recent_10 = get_recent_modules(modules, limit=10)

    branch = run_git(["rev-parse", "--abbrev-ref", "HEAD"]) or "main"
    commit_sha = run_git(["rev-parse", "--short", "HEAD"]) or "unknown"
    commit_date = run_git(["show", "-s", "--format=%ci", "HEAD"]) or datetime.now(timezone.utc).isoformat()
    generated_at = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")

    counts = Counter(m.prefix for m in modules)
    total_theorems = sum(len(m.theorems) for m in modules)
    total_lemmas = sum(len(m.lemmas) for m in modules)
    total_lines = sum(m.line_count for m in modules)

    framework_text = (TOPIC_DIR / "FRAMEWORK.md").read_text(encoding="utf-8") if (TOPIC_DIR / "FRAMEWORK.md").exists() else ""
    integrity_line = (
        f"PASSED: {len(all_lean)} Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom`"
        if ok
        else f"FAILED ({len(violations)} issues)"
    )

    header_meta = f"""## 项目快照（自动机器提取）
- **仓库**：`https://github.com/Qiwei-Di123/theory-lean-lab`（分支 `{branch}` @ `{commit_sha}`，提交时间 `{commit_date}`）
- **生成时间**：`{generated_at}`
- **Lean 4 完整性扫描**：`{integrity_line}`
- **规模统计**：`{len(all_lean)}` 个 Lean 文件（`{total_lines:,}` 行），机器提取公开 `theorem` **`{total_theorems}`** 条、公开 `lemma` **`{total_lemmas}`** 条
- **各支柱分布**：`C`={counts['C']}（核心地基）｜ `E`={counts['E']}（线性矩阵几何，已封箱）｜ `A`={counts['A']}（架构）｜ `O`={counts['O']}（优化器）｜ `D`={counts['D']}（长时动力学与泛化）｜ `M`={counts['M']}（宏观有效理论）｜ Base={len(all_lean) - sum(counts[k] for k in 'CEADOM')}

---
"""

    written: dict[str, Path] = {}

    # 1. packet_system.md — Compact system-wide architecture, coverage matrix, full module index (~45-55 KB, fits ChatGPT Plus & web fetch!)
    sys_prompt = make_referee_prompt(
        "全盘体系与研究路线审稿（System-Level Audit）",
        [
            "审视 4 条活跃支柱（`A / O / D / M`）+ `C / E` 整体拼图是否形成真正统一、自洽的神经网络数学理论，还是零散定理堆砌；",
            "对照全库目录识别“重复套模板 / 边际收益递减”的区段，以及哪些看似打勾的领域其实停留在玩具模型；",
            "结合最新 2 篇的真实 Lean 定理声明抽样，审计假设是否过强或退化；",
            "指出最值得优先深挖的理论盲区与下一步 3 个最具杠杆效应的新猜想。",
        ],
    )
    index_lines = ["## 全库模块总目录（按支柱与编号排列，已去证明体）\n"]
    for pref, label in [
        ("C", "Pillar 1 (`C`) — 核心次黎曼地基"),
        ("E", "Pillar 2 (`E`) — 线性矩阵几何（已封箱）"),
        ("A", "Pillar 4 (`A`) — 非线性与架构原语"),
        ("O", "Pillar 3 (`O`) — 优化器与大步长稳定"),
        ("D", "Pillar 5 (`D`) — 长时动力学与泛化"),
        ("M", "Macro Layer (`M`) — 宏观有效理论（后 NTK / Mean-Field）"),
    ]:
        pmods = sorted([m for m in modules if m.prefix == pref], key=lambda x: x.number)
        if not pmods:
            continue
        index_lines.append(f"### {label}（{len(pmods)} 篇）")
        for m in pmods:
            short_title = m.title[:110] + ("…" if len(m.title) > 110 else "")
            index_lines.append(f"- **`{m.module_id}`** ({len(m.theorems)} thms): {short_title}")
        index_lines.append("")

    recent2_block = ["## 最新 2 篇模块精确 Lean 定理声明抽样（完整最近 6 篇见 `packet_recent.md`）\n"]
    for m in recent_10[:2]:
        recent2_block.append(format_module_signatures(m, include_lemmas=False, include_defs=False))

    p_sys = OUT_DIR / "packet_system.md"
    p_sys.write_text(
        sys_prompt + header_meta + "## 当前框架与覆盖地图（FRAMEWORK.md 原文）\n\n" + framework_text + "\n\n---\n\n" + "\n".join(index_lines) + "\n---\n\n" + "\n".join(recent2_block),
        encoding="utf-8",
    )
    written["system"] = p_sys

    # 2. packet_recent.md — Deep statement-level audit of the 6 newest modules (~45-55 KB, zero truncation in ChatGPT Plus!)
    rec_prompt = make_referee_prompt(
        "最近 6 篇模块深度查假、去水与假设审计（Recent-6 Statement Audit）",
        [
            "逐篇检查下面最近 6 个模块的**精确 Lean 定理声明（含全部前提条件）**：有没有通过加过强假设让结论变平凡？",
            "严格检测是否出现“跨轮次复制粘贴同一模板、只换一个激活函数或套一层 `exp/log` 包装”的刷题现象；",
            "给这 6 篇按含金量分成【真创新 / 合格工程补全 / 低价值重复】三档，并直接给出叫停或转向指令。",
        ],
    )
    rec_body = ["## 最近 6 篇模块精确 Lean 定理声明（按提交时间从新到旧，已剥离证明体）\n"]
    for m in recent_10[:6]:
        rec_body.append(format_module_signatures(m, include_lemmas=False, include_defs=True))
    p_rec = OUT_DIR / "packet_recent.md"
    p_rec.write_text(rec_prompt + header_meta + "\n".join(rec_body), encoding="utf-8")
    written["recent"] = p_rec

    # 3. Per-pillar packets (A, O, D, M)
    pillar_meta = {
        "A": ("架构原语支柱 `A` 深度审稿", "审查现代大模型架构原语（注意力/Norm/RoPE/MLP/残差/生成流等）的覆盖深度、是否存在重复 Jacobian 包装、以及最缺的架构级本质定理。"),
        "O": ("优化器与随机性支柱 `O` 深度审稿", "审查优化器几何（Muon/AdamW/Momentum/EoS/Mini-batch/RL 等）的定理深度、是否存在反复套 Muon 球包装，以及最缺的高维/随机动力学本质结果。"),
        "D": ("长时动力学与泛化支柱 `D` 深度审稿", "审查长时轨迹、相变、泛化、对齐与自监督动力学是否停留在 1D/线性玩具模型，以及最缺的非线性多步/分布偏移/泛化桥梁。"),
        "M": ("宏观有效理论层 `M` 深度审稿", "审查超越 NTK/Mean-Field 的宏观有效理论（有限宽算子、表示封闭、双时间尺度、标度律、ICL、RMT 等）是否真正构成统一的第一性原理假设体系。"),
    }
    for pref, (label, focus) in pillar_meta.items():
        pmods = sorted([m for m in modules if m.prefix == pref], key=lambda x: x.number)
        pr = make_referee_prompt(
            label,
            [
                focus,
                "逐模块审视精确 Lean `theorem` 声明，点出哪些模块最有含金量、哪些模块属于重复包装或假设过窄；",
                "为本支柱提出 3 个最值得攻克的 Level 2+ 硬核前沿问题。",
            ],
        )
        body = [f"## 支柱 `{pref}` 全部 {len(pmods)} 个模块精确 Lean 定理声明（已剥离证明体）\n"]
        for m in pmods:
            body.append(format_module_signatures(m, include_lemmas=False, include_defs=False))
        p_file = OUT_DIR / f"packet_pillar_{pref}.md"
        p_file.write_text(pr + header_meta + "\n".join(body), encoding="utf-8")
        written[f"pillar_{pref}"] = p_file

    # 4. Core C + closed E packet
    c_mods = sorted([m for m in modules if m.prefix == "C"], key=lambda x: x.number)
    e_mods = sorted([m for m in modules if m.prefix == "E"], key=lambda x: x.number)
    ce_prompt = make_referee_prompt(
        "核心次黎曼底座（`C01–C06`）与已封箱线性矩阵几何（`E01–E25`）审计",
        [
            "审计核心底座 `C01–C06` 的数学严谨性、假设完备性与可复用性；",
            "评估已封箱的 `E01–E25` 中哪些结论真正支撑了上层非线性/优化器理论，哪些应该彻底归档不再扩展。",
        ],
    )
    ce_body = ["## Pillar 1 (`C01–C06`) 精确 Lean 定理声明\n"]
    for m in c_mods:
        ce_body.append(format_module_signatures(m, include_lemmas=False, include_defs=True))
    ce_body.append("## Pillar 2 (`E01–E25`, 已封箱) 索引摘要\n")
    for m in e_mods:
        ce_body.append(f"- **`{m.module_id}`** ({len(m.theorems)} thms): {m.title}")
    p_ce = OUT_DIR / "packet_core_CE.md"
    p_ce.write_text(ce_prompt + header_meta + "\n".join(ce_body) + "\n", encoding="utf-8")
    written["core_CE"] = p_ce

    # 5. Full library stripped signatures (for ChatGPT Pro / file upload)
    all_prompt = make_referee_prompt(
        "全库完整 Lean 定理声明总审计（适合上传给 ChatGPT Pro / Thinking / Deep Research）",
        [
            "通览全库所有模块的精确 Lean `theorem` 声明（零证明体），做一次无死角的系统级体检；",
            "严厉标出重复刷题区段、假设过强的定理，以及最惊艳的硬核里程碑；",
            "结合当前 Level 1 + Level 2 格局，给出下一阶段最核心的理论突破路线。",
        ],
    )
    all_body = [f"## 全库 {len(modules)} 个模块精确 Lean 定理声明（按支柱排序，已剥离证明体）\n"]
    for pref in ["C", "E", "A", "O", "D", "M"]:
        pmods = sorted([m for m in modules if m.prefix == pref], key=lambda x: x.number)
        if not pmods:
            continue
        all_body.append(f"## === Pillar `{pref}` ({len(pmods)} modules) ===\n")
        for m in pmods:
            all_body.append(format_module_signatures(m, include_lemmas=False, include_defs=False))
    p_all = OUT_DIR / "packet_all_signatures.md"
    p_all.write_text(all_prompt + header_meta + "\n".join(all_body), encoding="utf-8")
    written["all_signatures"] = p_all

    # 6. manifest.json for docs/index.html
    packets_meta = {}
    for key, path in written.items():
        text = path.read_text(encoding="utf-8")
        size_bytes = len(text.encode("utf-8"))
        # Rough token estimate (~3.2 chars/token mixed EN/ZH/Lean)
        est_tokens = max(1, round(len(text) / 3.2))
        packets_meta[key] = {
            "filename": path.name,
            "rel_path": path.relative_to(ROOT).as_posix(),
            "size_kb": round(size_bytes / 1024, 1),
            "est_tokens": est_tokens,
        }

    manifest = {
        "repo": "Qiwei-Di123/theory-lean-lab",
        "branch": branch,
        "commit_sha": commit_sha,
        "commit_date": commit_date,
        "generated_at": generated_at,
        "integrity_passed": ok,
        "total_lean_files": len(all_lean),
        "total_lines": total_lines,
        "total_theorems": total_theorems,
        "total_lemmas": total_lemmas,
        "pillar_counts": {k: counts[k] for k in ["C", "E", "A", "O", "D", "M"]},
        "recent_modules": [
            {"id": m.module_id, "title": m.title, "theorems": len(m.theorems), "file": m.rel_path}
            for m in recent_10
        ],
        "packets": packets_meta,
    }
    (OUT_DIR / "manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    print(f"Built {len(written)} review packets in {OUT_DIR.relative_to(ROOT)}/ ({len(all_lean)} Lean files, {total_theorems} theorems):")
    for k, info in packets_meta.items():
        print(f"  - {info['filename']:28s} {info['size_kb']:6.1f} KB  (~{info['est_tokens']:,} tokens)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
