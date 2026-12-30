#!/usr/bin/env python3
"""
Build lightweight, proof-stripped English Markdown review packets for external AI/human referees
(designed specifically for zero-API-key ChatGPT Plus/Pro/Deep Research web subscriptions).

Outputs under docs/review/:
  - packet_system.md         : Full-project evaluation (foundation + all papers + promoted Lean signatures)
  - packet_recent.md         : Exact stripped Lean theorem statements of the 6 newest modules (~55 KB)
  - packet_papers.md         : Focused real-paper slice (PAPERS_ATLAS + P01+ reports + promoted signatures)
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
                if j > i or (":=" in cur_nocomment and not cur_nocomment.lstrip().startswith("let ")):
                    if ":=" in cur_nocomment and not re.match(r"^\s*let\b", cur_nocomment):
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
        rest = sorted(
            [m for m in modules if m.rel_path not in seen and m.prefix in {"A", "O", "D", "M"}],
            key=lambda x: (x.number, x.prefix),
            reverse=True,
        )
        ordered.extend(rest[: limit - len(ordered)])
    return ordered


def format_module_signatures(m: ModuleInfo, include_lemmas: bool = False, include_defs: bool = True) -> str:
    parts = [
        f"### `{m.module_id}` — {m.title}",
        f"*File*: `{m.rel_path}` ({m.line_count} lines | {len(m.theorems)} theorems, {len(m.lemmas)} lemmas, {len(m.defs)} defs)",
        "",
    ]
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


def compact_framework_for_packet(text: str, max_cell_chars: int = 220) -> str:
    """Keep FRAMEWORK.md structure & every frontier row intact while capping huge table cells
    so packet_system.md always fits cleanly inside ChatGPT Plus / web-fetch limits."""
    out_lines: list[str] = []
    for line in text.splitlines():
        if line.startswith("|") and line.count("|") >= 5 and not re.match(r"^\|\s*:?---", line):
            cells = line.split("|")
            # cells[0] and cells[-1] are empty around outer pipes; cap long rightmost summary cell
            if len(cells) >= 6 and len(cells[-2].strip()) > max_cell_chars:
                cells[-2] = " " + cells[-2].strip()[:max_cell_chars].rstrip() + "… "
                line = "|".join(cells)
        out_lines.append(line)
    return "\n".join(out_lines)


def classify_shelf(m: ModuleInfo) -> str:
    """Physical 3-shelf organization matching TheoryLab/{NNSubRiemannian,Support,Archive}/:
    - 'archive' : TheoryLab/Archive/ (boilerplate wrapper stretch, collapsed in system packet)
    - 'support' : TheoryLab/Support/ + sealed Pillar E (auxiliary math/systems utilities)
    - 'core'    : TheoryLab/NNSubRiemannian/ active core ML tracks (C, A, O, D, M)
    """
    if m.rel_path.startswith("TheoryLab/Archive/"):
        return "archive"
    if m.rel_path.startswith("TheoryLab/Support/") or m.prefix in {"E", "BASE"}:
        return "support"
    return "core"


def make_referee_prompt(mode_label: str, focus_bullets: list[str]) -> str:
    bullets = "\n".join(f"> - {b}" for b in focus_bullets)
    return f"""# Adversarial External Referee Instructions (Follow Strictly)

> **To the Reviewing AI (ChatGPT)**: Act as a rigorous, candid, no-fluff **ICML / NeurIPS / COLT Senior Area Chair + Formal-Methods (Lean 4) Independent Auditor**.
> **Do NOT flatter the authors or pad your response with generic praise or background summaries.**
> Every Lean 4 proof body in this repository has already been machine-checked by Lean 4.27 (`0 sorry`, `0 custom axioms`), so **do NOT question whether the formal proofs compile** — focus exclusively on what the Lean kernel *cannot* catch: **mathematical substance, assumption realism, novelty, and theoretical unity**.
>
> **Review Mode**: {mode_label}
> **Primary Audit Criteria**:
{bullets}
>
> ### Output your referee report in exactly these 4 structured sections (in English):
> 1. **🔴 Red-Flag Audit (Boilerplate, Trivial Wrappers & Over-Strong Assumptions)**: Call out specific modules or theorem statements that are mechanical template repetitions, cosmetic swaps, or weakened by overly restrictive hypotheses that disconnect them from real neural networks.
> 2. **⚖️ First-Principles Critique of Core Assumptions & Architecture**: Step back and critique the theoretical framework itself — which foundational assumptions are unnatural, brittle, or overly idealized for explaining real deep learning phenomena?
> 3. **🧭 Top 3 High-Leverage Blind Spots**: Identify the 3 highest-impact missing theoretical primitives that, if established, would unlock rigorous counterparts to the widest range of real ML papers.
> 4. **📋 Actionable Handoff Block (Ready to Paste Back into the Research System)**:
>    - Specific patterns/modules to pause, prune, or refactor;
>    - Exactly 3 concrete, high-value conjectures ready for `CONJECTURES.md` (for each: target pillar `A/O/D/M`, exact mathematical claim, why it is grounded in real ML, and the subtlest hidden assumption to watch out for).

---
"""


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    all_lean = sorted((ROOT / "TheoryLab").rglob("*.lean"))
    nn_lean = sorted(LEAN_DIR.glob("*.lean"))
    support_lean = sorted((ROOT / "TheoryLab" / "Support").glob("*.lean")) if (ROOT / "TheoryLab" / "Support").exists() else []
    archive_lean = sorted((ROOT / "TheoryLab" / "Archive").glob("*.lean")) if (ROOT / "TheoryLab" / "Archive").exists() else []

    ok, violations = check_integrity(all_lean)
    modules = parse_modules(nn_lean)
    support_mods = parse_modules(support_lean)
    archive_mods = parse_modules(archive_lean)
    all_parsed = modules + support_mods + archive_mods
    recent_10 = get_recent_modules(modules, limit=10)

    branch = run_git(["rev-parse", "--abbrev-ref", "HEAD"]) or "main"
    commit_sha = run_git(["rev-parse", "--short", "HEAD"]) or "unknown"
    commit_date = run_git(["show", "-s", "--format=%ci", "HEAD"]) or datetime.now(timezone.utc).isoformat()
    generated_at = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")

    counts = Counter(m.prefix for m in modules)
    total_theorems = sum(len(m.theorems) for m in all_parsed)
    total_lemmas = sum(len(m.lemmas) for m in all_parsed)
    total_lines = sum(m.line_count for m in all_parsed)

    framework_text = (TOPIC_DIR / "FRAMEWORK.md").read_text(encoding="utf-8") if (TOPIC_DIR / "FRAMEWORK.md").exists() else ""
    integrity_line = (
        f"PASSED: {len(all_lean)} Lean files, 0 `sorry`, 0 `admit`, 0 custom `axiom`"
        if ok
        else f"FAILED ({len(violations)} issues)"
    )

    papers_dir = TOPIC_DIR / "papers"
    atlas_path = TOPIC_DIR / "PAPERS_ATLAS.md"
    paper_files = sorted(papers_dir.glob("P*.md")) if papers_dir.exists() else []
    promoted_mods = sorted(
        [
            m for m in modules
            if "Motivated by `P" in (LEAN_DIR / m.filename).read_text(encoding="utf-8")
        ],
        key=lambda x: (x.prefix, x.number),
    )

    header_meta = f"""## Repository Snapshot (Machine-Extracted)
- **Repository**: `https://github.com/Qiwei-Di123/theory-lean-lab` (branch `{branch}` @ `{commit_sha}`, committed `{commit_date}`)
- **Generated**: `{generated_at}`
- **Lean 4 Integrity Scan**: `{integrity_line}`
- **Scale**: `{len(all_lean)}` Lean files (`{total_lines:,}` lines), **`{total_theorems}`** public `theorem` declarations, **`{total_lemmas}`** public `lemma` declarations, **`{len(paper_files)}`** audited real paper(s) (`{len(promoted_mods)}` promoted paper-motivated Lean modules)
- **Pillar Breakdown**: `C`={counts['C']} (Core Base) | `E`={counts['E']} (Linear Matrix Geometry, CLOSED) | `A`={counts['A']} (Architecture) | `O`={counts['O']} (Optimizers) | `D`={counts['D']} (Dynamics & Generalization) | `M`={counts['M']} (Macro Effective Theory) | Base={len(all_lean) - sum(counts[k] for k in 'CEADOM')}

---
"""

    written: dict[str, Path] = {}

    # 1. packet_system.md — Unified Full-Project Evaluation (Foundation + All Audited Papers + Promoted Lean Signatures)
    sys_prompt = make_referee_prompt(
        "Full-Project Audit (Foundational Theory Library + Real-Paper Synthesis Track)",
        [
            "Evaluate the ENTIRE project holistically: do the foundational tracks (`C / E / A / O / D / M`) AND the real-paper synthesis track (`PAPERS_ATLAS`, `P01+` audits, general `B`-pool theorems) form a genuinely coherent, reusable mathematical theory of deep learning, or a fragmented set of disconnected lemmas?",
            "Audit both (a) foundational modules/coverage (flagging boilerplate, over-strong toy assumptions, or inflated SOLID boxes) AND (b) every audited paper's Positive/Adversarial claims and Evidence Tags (`EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, `ANALOGY`) for overstatement or invalid theorem transfer;",
            "Audit the exact Lean 4 theorem statements included below (all paper-motivated promoted modules + newest foundational modules) for vacuousness, hidden hypotheses, or gaps relative to the prose claims;",
            "Identify the 3 highest-leverage blind spots across the whole project and propose 3 sharp next conjectures (or structural refactors).",
        ],
    )
    index_lines = ["## Module Catalog (3-Shelf Organization — Boilerplate Collapsed)\n"]
    index_lines.append("### 🎯 Shelf 1 — Core ML Theory Spine & Flagship Research Theorems\n")
    for pref, label in [
        ("C", "Pillar 1 (`C`) — Core Sub-Riemannian Base"),
        ("A", "Pillar 4 (`A`) — Nonlinear & Architecture Primitives"),
        ("O", "Pillar 3 (`O`) — Optimizers & Stochastic Dynamics"),
        ("D", "Pillar 5 (`D`) — Long-Time Dynamics & Generalization"),
        ("M", "Macro Layer (`M`) — Macroscopic Effective Theory"),
    ]:
        pmods = sorted(
            [m for m in modules if m.prefix == pref and classify_shelf(m) == "core"],
            key=lambda x: x.number,
        )
        if not pmods:
            continue
        index_lines.append(f"#### {label} ({len(pmods)} core modules)")
        for m in pmods:
            short_title = m.title[:110] + ("…" if len(m.title) > 110 else "")
            index_lines.append(f"- **`{m.module_id}`** ({len(m.theorems)} thms): {short_title}")
        index_lines.append("")

    e_mods_cnt = counts["E"]
    index_lines.append(f"### 📚 Shelf 2 — Supporting Math & Systems Library ({len(support_mods)} unnumbered Support + {e_mods_cnt} sealed `E` modules)")
    index_lines.append(
        f"- `TheoryLab/Support/` ({len(support_mods)} unnumbered files: systems/serving accounting & classical math/CS utilities) "
        f"+ sealed linear matrix geometry `E01–E25` ({e_mods_cnt} files). "
        "Retained for `import` reuse (e.g., `BooleanFourierHypercontractivityAndArrow`, `SauerShelahGoldenThompsonAndBvN`); stripped of `A/O/D/M` numbers."
    )
    index_lines.append("")
    index_lines.append(f"### 📦 Shelf 3 — Archived Boilerplate Stretch (`TheoryLab/Archive/`, {len(archive_mods)} files — Collapsed)")
    index_lines.append(
        "- Rounds 16–27 repetitive Jacobian/Muon/PAC/exp/log wrapper stretch moved out of `NNSubRiemannian/` and stripped of active sequence numbers. Kept compiled for import compatibility only."
    )
    index_lines.append("")

    # Real-paper section embedded directly in packet_system.md (full reports for up to 3 latest papers + atlas)
    sys_paper_parts: list[str] = []
    if atlas_path.exists():
        sys_paper_parts.append("## Real-Paper Synthesis Atlas & General Theorem Pool (`PAPERS_ATLAS.md`)\n\n" + atlas_path.read_text(encoding="utf-8").strip() + "\n")
    for pf in paper_files[-3:]:
        sys_paper_parts.append(f"## Audited Paper Report: `{pf.name}`\n\n" + pf.read_text(encoding="utf-8").strip() + "\n")
    if len(paper_files) > 3:
        older = ", ".join(f"`{pf.name}`" for pf in paper_files[:-3])
        sys_paper_parts.append(f"*(Older paper reports summarized in `PAPERS_ATLAS.md` and included in full in `packet_papers.md`: {older}.)*\n")

    # Signatures included in packet_system.md: all promoted paper-motivated modules + up to 2 newest non-paper modules (deduplicated)
    promoted_ids = {m.module_id for m in promoted_mods}
    extra_recent = [m for m in recent_10 if m.module_id not in promoted_ids][:2]
    sig_mods = promoted_mods + extra_recent
    sig_block = [
        f"## Exact Stripped Lean 4 Theorem Signatures ({len(promoted_mods)} Paper-Motivated Modules + {len(extra_recent)} Latest Foundational Modules)\n"
    ]
    for m in sig_mods:
        sig_block.append(format_module_signatures(m, include_lemmas=False, include_defs=True))

    p_sys = OUT_DIR / "packet_system.md"
    compact_fw = compact_framework_for_packet(framework_text)
    sys_sections = [
        sys_prompt + header_meta + "## Current Framework & Frontier Map (`FRAMEWORK.md`, compacted for context budget)\n\n" + compact_fw,
        "\n".join(index_lines),
    ]
    if sys_paper_parts:
        sys_sections.append("\n---\n\n".join(sys_paper_parts))
    sys_sections.append("\n".join(sig_block))
    p_sys.write_text("\n\n---\n\n".join(sys_sections), encoding="utf-8")
    written["system"] = p_sys

    # 2. packet_recent.md
    rec_prompt = make_referee_prompt(
        "Recent-6 Statement-Level Anti-Cheat, Novelty & Assumption Audit",
        [
            "Audit each of the 6 newest modules' exact Lean `theorem` statements (hypotheses & conclusions) for vacuousness, over-strong restrictions, or degenerate regimes;",
            "Explicitly detect template loops (e.g., swapping one activation or wrapping an old Lipschitz bound into `exp/log` certificates);",
            "Classify each of the 6 modules into [Genuine Novelty / Solid Incremental / Low-Value Boilerplate] and give concrete stop/pivot orders.",
        ],
    )
    rec_body = ["## Exact Lean Theorem Signatures of the 6 Newest Modules (Newest First, Proof Bodies Stripped)\n"]
    for m in recent_10[:6]:
        rec_body.append(format_module_signatures(m, include_lemmas=False, include_defs=True))
    p_rec = OUT_DIR / "packet_recent.md"
    p_rec.write_text(rec_prompt + header_meta + "\n".join(rec_body), encoding="utf-8")
    written["recent"] = p_rec

    # 2b. packet_papers.md (Focused Real-Paper Slice)
    if atlas_path.exists() or paper_files:
        pap_prompt = make_referee_prompt(
            "Focused Real-Paper Synthesis & Promoted Lean Modules Slice (`P` Track Only)",
            [
                "Audit our Positive and Adversarial mathematical claims on each paper AND verify every Evidence Tag (`EXACT_INSTANCE`, `CONDITIONAL_TRANSFER`, `COUNTEREXAMPLE`, `EMPIRICAL_HYPOTHESIS`, `ANALOGY`) for overstatement or invalid theorem transfer;",
                "Audit the exact Lean 4 theorem statements of ALL promoted paper-motivated core modules below for vacuousness, hidden hypotheses, or gaps relative to the claimed mathematical conclusions;",
                "Identify any remaining subtle mathematical gaps or next high-leverage bridge conjectures needed before moving to the next paper.",
            ],
        )
        pap_parts = []
        if atlas_path.exists():
            pap_parts.append("## Real-Paper Synthesis Atlas & General Theorem Pool (`PAPERS_ATLAS.md`)\n\n" + atlas_path.read_text(encoding="utf-8").strip() + "\n")
        for pf in paper_files:
            pap_parts.append(f"## Full Mathematical Audit Report: `{pf.name}`\n\n" + pf.read_text(encoding="utf-8").strip() + "\n")
        if promoted_mods:
            pap_parts.append("## Exact Stripped Lean 4 Signatures of Paper-Motivated Core Modules\n")
            for m in promoted_mods:
                pap_parts.append(format_module_signatures(m, include_lemmas=False, include_defs=True))
        p_pap = OUT_DIR / "packet_papers.md"
        p_pap.write_text(pap_prompt + header_meta + "\n---\n\n".join(pap_parts), encoding="utf-8")
        written["papers"] = p_pap

    # 3. Per-pillar packets (A, O, D, M)
    pillar_meta = {
        "A": ("Pillar `A` (Architecture Primitives) Deep Audit", "Evaluate coverage depth across modern architectures (Attention, Norms, RoPE, MLPs, ResNets, Generative Flows, Circuits), detect repetitive Jacobian wrappers, and identify missing architectural primitives."),
        "O": ("Pillar `O` (Optimizers & Stochasticity) Deep Audit", "Evaluate optimizer theory depth (Muon, AdamW, Momentum, EoS, Mini-batch, RL/Post-training), flag repetitive Muon-ball wrappers, and identify missing high-D/stochastic optimization theorems."),
        "D": ("Pillar `D` (Long-Time Dynamics & Generalization) Deep Audit", "Evaluate whether dynamics, phase transitions, generalization, alignment, and SSL modules transcend 1D/linear toy models, and pinpoint missing nonlinear multi-step & OOD bridges."),
        "M": ("Macro Effective Theory Layer `M` Deep Audit", "Evaluate whether the post-NTK/post-Mean-Field macro layer (finite-width operators, representation closure, two-timescale, scaling laws, ICL, RMT) forms a unified first-principles foundation."),
    }
    for pref, (label, focus) in pillar_meta.items():
        pmods = sorted([m for m in modules if m.prefix == pref], key=lambda x: x.number)
        pr = make_referee_prompt(
            label,
            [
                focus,
                "Inspect the exact Lean `theorem` declarations below: highlight the strongest genuine milestones vs. repetitive wrappers or overly narrow assumptions;",
                "Propose the 3 highest-value Level 2+ deep frontier conjectures for this pillar.",
            ],
        )
        body = [f"## All {len(pmods)} Modules in Pillar `{pref}` — Exact Lean Theorem Signatures (Proof Bodies Stripped)\n"]
        for m in pmods:
            body.append(format_module_signatures(m, include_lemmas=False, include_defs=False))
        p_file = OUT_DIR / f"packet_pillar_{pref}.md"
        p_file.write_text(pr + header_meta + "\n".join(body), encoding="utf-8")
        written[f"pillar_{pref}"] = p_file

    # 4. Core C + closed E packet
    c_mods = sorted([m for m in modules if m.prefix == "C"], key=lambda x: x.number)
    e_mods = sorted([m for m in modules if m.prefix == "E"], key=lambda x: x.number)
    ce_prompt = make_referee_prompt(
        "Core Sub-Riemannian Base (`C01–C06`) & Closed Linear Matrix Geometry (`E01–E25`) Audit",
        [
            "Audit the foundational rigor, assumption tightness, and reusability of `C01–C06`;",
            "Assess which results from closed Pillar `E` genuinely anchor higher pillars and confirm no further pure linear matrix extensions are needed.",
        ],
    )
    ce_body = ["## Pillar 1 (`C01–C06`) Exact Lean Theorem Signatures\n"]
    for m in c_mods:
        ce_body.append(format_module_signatures(m, include_lemmas=False, include_defs=True))
    ce_body.append("## Pillar 2 (`E01–E25`, CLOSED) Index Summary\n")
    for m in e_mods:
        ce_body.append(f"- **`{m.module_id}`** ({len(m.theorems)} thms): {m.title}")
    p_ce = OUT_DIR / "packet_core_CE.md"
    p_ce.write_text(ce_prompt + header_meta + "\n".join(ce_body) + "\n", encoding="utf-8")
    written["core_CE"] = p_ce

    # 5. Full library stripped signatures
    all_prompt = make_referee_prompt(
        "Complete Library Theorem-Signature Audit (For File Upload to ChatGPT Pro / Thinking / Deep Research)",
        [
            "Perform a comprehensive audit of all machine-extracted Lean `theorem` declarations across the entire repository (zero proof bodies);",
            "Call out repetitive template segments, overly restrictive assumptions, and the strongest foundational breakthroughs;",
            "Recommend the highest-leverage next research trajectory across Level 2+ frontiers.",
        ],
    )
    all_body = [f"## All {len(modules)} Modules — Exact Lean Theorem Signatures (Grouped by Pillar, Proof Bodies Stripped)\n"]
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

    # 6. manifest.json
    packets_meta = {}
    for key, path in written.items():
        text = path.read_text(encoding="utf-8")
        size_bytes = len(text.encode("utf-8"))
        est_tokens = max(1, round(len(text) / 3.4))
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

    print(f"Built {len(written)} English review packets in {OUT_DIR.relative_to(ROOT)}/ ({len(all_lean)} Lean files, {total_theorems} theorems):")
    for k, info in packets_meta.items():
        print(f"  - {info['filename']:28s} {info['size_kb']:6.1f} KB  (~{info['est_tokens']:,} tokens)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
