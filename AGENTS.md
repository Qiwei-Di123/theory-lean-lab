# AGENTS.md — Theory Lean Lab 3-Role Verification Contract

Both **local interactive sessions** (`main` branch) and **cloud Remote Agents** (`auto-explore` branch) MUST obey this 3-role separation so AI never fools the compiler or outputs impenetrable symbol soup.

## Branch & Sync Rules
- **Local manual sessions** work on `main` (and can merge `auto-explore` whenever the user wants to absorb cloud progress).
- **Cloud autonomous runs** MUST first `git fetch origin` and merge/rebase `origin/main` into `auto-explore` so any new user conjectures or framework edits are picked up immediately. Cloud runs ALWAYS push to `auto-explore` (NEVER force-push or commit directly to `main`).

## The 3 Mandatory Roles per Exploration Round

### Role 1: Theorist (Conjecture & Informal Derivation)
- Read the active topic's `FRAMEWORK.md`, `CONJECTURES.md`, and `DIGEST.md`.
- Pick the highest-priority `⚪ QUEUED` or `🟡 NEEDS_FIX` conjecture **respecting the Pillar Prefix Convention & Uniform Round-Robin Exploration Rule in `FRAMEWORK.md` Section 5**:
  - `C` = Pillar 1 (Core Sub-Riemannian Base: `C01–C06`, **BASE COMPLETE**)
  - `E` = Historical / Pillar 2 (Linear Matrix Factorization Geometry: `E01–E25`, **CLOSED** — never queue `E26+`)
  - `A` = Pillar 4 (Nonlinear & Architecture Primitives: `A01`, `A02`, `A03`, `A04`, `A05`, ...)
  - `O` = Pillar 3 (Optimizers & Large-Step Stability: `O01`, `O02`, `O03`, ...)
  - `D` = Pillar 5 (Long-Time Dynamics: `D01`, `D02`, `D03`, `D04`, ...)
  - `M` = Macroscopic Effective Theory & Post-NTK/Mean-Field Natural Assumptions (`M01`, `M02`, `M03`, `M04`, ...)
  - `P` = Real-Paper Counterparts (`P01`, `P02`, ... — reserved for user-supplied ML papers)
- **Post-Review Focused Research & Flagship-Only Numbering Mandate (`2026-12-28`, MANDATORY)**:
  1. **FREEZE HORIZONTAL EXPANSION**: Do **NOT** open Tier-22+ classical-math/CS encyclopedic quartets (no more 4-in-1 unrelated bundles like pendulum + queueing + Kepler + PoA). Complete the **3 Flagship P0/P1 Conjectures (`A58`, `O58`, `D58`)** in `CONJECTURES.md` before opening ANY new research territory!
  2. **KEEP `A / O / D / M` SEQUENCE NUMBERS SPARSE & SACRED**:
     - **NEVER mint a new numbered file** (`A59+`, `O59+`, `D59+`, `M59+`) for minor incremental lemmas, wrapper variations, or standalone classical-math utilities!
     - Any reusable pure-math auxiliary lemmas needed to support a flagship theorem (e.g., permutation algebra, martingale tails, matrix calculus, Walsh orthogonality) MUST be placed in unnumbered files under **`TheoryLab/Helpers/`** — do NOT burn `A/O/D/M` numbers on helper math!
     - **Deep Multi-Round Craftsmanship**: Hard flagship theorems (`A58`, `O58`, `D58`) are expected to take **multiple rounds inside the SAME flagship file** (closing Stage 1 → Stage 2 iteratively inside `A58...lean`, `O58...lean`, `D58...lean`, plus `TheoryLab/Helpers/`). Spending 3–5 rounds completing ONE genuine flagship theorem is 100× better than minting 5 shallow numbered modules!
  3. **NO MEGA-CONJUNCTIONS & NO BOILERPLATE**:
     - Export **individually named, reusable mathematical primitives** (NEVER pack 4 unrelated theorems + witnesses into one mega-conjunction!). Put concrete numerical witnesses in dedicated `*_witness` theorems.
     - Explicitly banned: mechanical wrapper pipelines (`Jacobian → Muon ball → exp-rate → log cert`) and encyclopedic grab-bags. Every new flagship result must have a clear downstream consumer and an explicit failure/separation witness.
  4. **Sealed & Supporting Shelves**: `C` (`C01–C06`) is the established core base; `E` (`E01–E25`) is **CLOSED** (`E26+` forbidden); `M15–M23` and `49–57` are classified as the **Supporting Math & Systems Library** (importable utilities, NOT expanded further unless a flagship theorem specifically requires a lemma in `TheoryLab/Helpers/`).
- **Anti-Drift & Grounding Rule**: Never queue new conjectures inside a `CLOSED` pillar (`E26+`). Every proposed conjecture must use its track's dedicated prefix (`A`/`O`/`D`/`M`/`P`), be grounded in real neural network architectures, optimizers, or training dynamics — no castles in the air — and serve as a clean reusable building block.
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
  3. **Strict Frontier Matrix Update (`FRAMEWORK.md` Section 6)**: After a module is marked `🟢 VERIFIED`, update the corresponding capability row(s) in `FRAMEWORK.md` honestly: **NEVER promote a box to `✅ SOLID` unless its principal behavioral assumptions (coercivity, compactness, confinement, sample-reuse concentration, non-commuting curvature, etc.) are actually discharged for a concrete neural network and optimizer** (conditional classical analysis stays `🟡 PROTOTYPE`). Do NOT append new Tier-22+ frontier rows while the Horizontal Freeze is active!
  4. **Refresh External Review Packets (Takes <1s)**: Before committing, run `python3 scripts/build_review_packet.py` so `docs/review/` stays up to date for the one-click ChatGPT Review Portal (zero CI quota required).
