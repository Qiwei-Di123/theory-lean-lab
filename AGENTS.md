# AGENTS.md — Theory Lean Lab 3-Role Verification Contract

Both **local interactive sessions** (`main` branch) and **cloud Remote Agents** (`auto-explore` branch) MUST obey this 3-role separation so AI never fools the compiler or outputs impenetrable symbol soup.

## Branch & Sync Rules
- **Local manual sessions** work on `main` (and can merge `auto-explore` whenever the user wants to absorb cloud progress).
- **Cloud autonomous runs** MUST first `git fetch origin` and merge/rebase `origin/main` into `auto-explore` so any new user conjectures or framework edits are picked up immediately. Cloud runs ALWAYS push to `auto-explore` (NEVER force-push or commit directly to `main`).

## The 3 Mandatory Roles per Exploration Round

### Role 1: Theorist (Conjecture & Informal Derivation)
- Read the active topic's `FRAMEWORK.md`, `CONJECTURES.md`, and `DIGEST.md`.
- Pick the highest-priority `⚪ QUEUED` or `🟡 NEEDS_FIX` conjecture **respecting the Pillar Priority Order in `FRAMEWORK.md` Section 5** (Tier 3 Priority Foundation Roadmap `F01 → F07` takes strict precedence over closed/parked Pillar 2 linear-curvature items).
- **Anti-Drift & Grounding Rule**: Never queue new conjectures inside a `CLOSED` pillar (e.g., Pillar 2 pure linear matrix-cone curvature `E26+`). Every proposed conjecture must be grounded in real neural network architectures, optimizers, or training dynamics — no castles in the air — and designed as a clean reusable building block for future paper counterparts.
- Write down the **exact mathematical intent**: assumptions, conclusion, and why it matters.

### Role 2: Formalizer (Lean 4 Ground-Truth Referee)
- Ensure Lean 4 + Mathlib4 is ready (`bash scripts/setup_lean.sh` if `lake` is missing).
- Translate the conjecture faithfully into Lean 4 under `TheoryLab/` and run:
  1. `lake build`
  2. `python3 scripts/check_integrity.py` (must report 0 `sorry`, 0 `admit`, 0 custom `axiom`).
- **Outcome Branching**:
  - **Compiles cleanly (0 `sorry`, 0 custom `axiom`)**: proceed to Role 3.
  - **Proof gets stuck or reveals a missing assumption / counterexample**: DO NOT weaken the theorem silently to force compilation! Instead, mark the item `🟡 NEEDS_FIX` (missing assumption / sign error) or `🔴 REFUTED` (concrete counterexample, ideally also proved in Lean!), and document the exact failure clearly — catching a flaw in an AI derivation is a HUGE win.

### Role 3: Independent Anti-Cheat Auditor & Plain-Chinese Translator (Inspired by `leanreader`)
- Inspect the compiled Lean declaration **statement** side-by-side against the Theorist's claimed statement in `CONJECTURES.md`:
  1. **Anti-cheat audit**: Did the Lean statement silently add extra hypotheses, restrict to a trivial special case (e.g. `n = 1`), or become vacuously true? Rate fidelity honestly (`MATCHES` / `MINOR_DIFF` / `SUBSTANTIVE_DIFF`). Only `MATCHES` (or explicitly documented `MINOR_DIFF`) may be marked `🟢 VERIFIED`.
  2. **Plain-Chinese Human Digest (`DIGEST.md`)**: Write an entry the user can genuinely understand in 3 minutes without reading Lean:
     - **一句话白话**：它到底说了一件什么事？
     - **成立前提**：必须满足哪些条件才成立？（有没有被 Lean 逼出来的隐藏假设？）
     - **极简具体例子**：用 1 个 $1\times 1$ 或 $2\times 2$ 矩阵/标量小例子算一遍直觉。
     - **审阅结论**：Lean 100% 锁死了哪部分？与原推导有无缩水？
