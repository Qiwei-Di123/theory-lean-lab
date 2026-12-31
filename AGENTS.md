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
  1. **FREEZE HORIZONTAL EXPANSION**: Do **NOT** open Tier-22+ classical-math/CS encyclopedic quartets (no more 4-in-1 unrelated bundles like pendulum + queueing + Kepler + PoA). Complete the **3 Flagship P0/P1 Conjectures (`A35`, `O37`, `D35`)** in `CONJECTURES.md` before opening ANY new research territory!
  2. **IMMUTABLE MODULE IDENTIFIERS & 3-SHELF HYGIENE (NO NUMBER RECLAMATION — MANDATORY `2026-12-30` POLICY)**:
     - **`A / O / D / M` sequence numbers are strictly reserved for Core ML Theory modules** inside `TheoryLab/NNSubRiemannian/` and are **PERMANENTLY IMMUTABLE once assigned** — NEVER recycle or roll back an old identifier when a module changes shelves (moving boilerplate to `TheoryLab/Support/` or `TheoryLab/Archive/` updates its shelf status only and keeps historical aliases unambiguous!).
     - Any reusable pure-math auxiliary lemmas needed to support a flagship theorem MUST live in unnumbered files under **`TheoryLab/Support/`** (or `TheoryLab/Helpers/`) — NEVER burn `A/O/D/M` numbers on helper math!
     - **Deep Multi-Round Craftsmanship**: Hard flagship theorems may take **multiple rounds inside the SAME flagship file** (closing Stage 1 → Stage 2 iteratively) rather than rushing a new numbered file every hour.
     - **No Horizontal Expansion Without End-to-End Chains**: Do NOT open unrelated Level-2 frontier categories until end-to-end theorems connect architecture → true backpropagated derivatives → optimizer update → statistical/generalization observables.
  3. **NO MEGA-CONJUNCTIONS & NO BOILERPLATE**:
     - Export **individually named, reusable mathematical primitives** (NEVER pack 4 unrelated theorems + witnesses into one mega-conjunction!). Put concrete numerical witnesses in dedicated `*_witness` theorems.
     - Explicitly banned: mechanical wrapper pipelines (`Jacobian → Muon ball → exp-rate → log cert`) and encyclopedic grab-bags. Every new flagship result must have a clear downstream consumer and an explicit failure/separation witness.
  4. **Sealed & Supporting Shelves**: `C` (`C01–C06`) is the established core base; `E` (`E01–E25`) is **CLOSED** (`E26+` forbidden); `TheoryLab/Support/` (41 math/systems utility files) and `TheoryLab/Archive/` (47 boilerplate files) are kept compiled for import compatibility only and do NOT hold `A/O/D/M` numbers.
  5. **Real-Paper Synthesis & Paper-Derived Theorem Storage (`P` Track — 5-Step Locked Protocol)**:
     1. **Extract Exact Math**: Read the paper (main text + key appendices), strip buzzwords, and isolate exact algorithms, equations, and hidden assumptions.
     2. **Two-Sided English Audit**: Write ONE English mathematical report at `topics/01_nn_subriemannian/papers/P<NN>_<ShortName>_<arXivID>.md` covering both **Positive Audit** (what genuinely holds) and **Adversarial Audit** (gaps, hidden assumptions, exact small-matrix counterexamples).
     3. **Framework-Grounded Support & Attack + Mandatory Dual-Axis Evidence Policy + Cross-Paper Linking**: Cite **exact existing Lean theorem names** (`C/A/O/D/M`), prior `P` papers, and `B`-pool theorems that support or attack the paper, plus derive new framework-native propositions. **EVERY public milestone and Support/Attack row MUST record TWO independent tags**:
        - **Mathematical completion**: `IDENTITY` | `CONDITIONAL` | `CONCRETE_INSTANCE` | `FULL_TARGET` | `REFUTED`. A milestone **CANNOT** be `FULL_TARGET` if it is missing any of: (i) existence of a trajectory, optimizer, minimizer, or admissible extremizer; (ii) derivation of an assumed behavioral inequality from the concrete model; (iii) identification of a supplied proxy with an actual derivative; (iv) probability-law construction or expectation identities needed to interpret a stochastic claim; (v) a converse indispensable to an advertised classification; or (vi) a measure-zero argument indispensable to an almost-everywhere result.
        - **Paper correspondence**: `EXACT_INSTANCE` | `CONDITIONAL_TRANSFER` | `COUNTEREXAMPLE` | `EMPIRICAL_HYPOTHESIS` | `ANALOGY`. Every `COUNTEREXAMPLE` MUST name the **exact proposition refuted** and state whether that proposition was claimed by the external paper or introduced by the repository itself.
        Link shared mechanisms in `topics/01_nn_subriemannian/PAPERS_ATLAS.md`.
     4. **Generality-Based Storage Gate (NOT hit count)**:
        - *Paper-specific special cases*, scalar bookkeeping, coordinate-substitution restatements, and intersections of independently defined parameter equalities stay in `papers/P<NN>_*.md` (never promoted as flagship theorems).
        - *General, paper-independent mathematical theorems* enter the **General Theorem Pool (`B01, B02, ...`)** in `PAPERS_ATLAS.md` and may be promoted directly into Lean 4 under a **paper-agnostic** `A/O/D/M` name (e.g., `O45AsymmetricPolarAndShapedWD.lean`, NEVER `O45Toner.lean`), grouping closely related theorems into one compact file (`Motivated by: P<NN>` in docstring). Every trajectory theorem MUST specify optimizer state, initialization, geometry evolution, polar selection (`IsSupportPolar` vs. `IsCanonicalPolar`), and step schedule.
     5. **Catalyze Framework-Native Conjectures**: Propose **2–4 new conjectures** sparked by the paper that are more general and deeply tied to our core `C/A/O/D/M` architecture, for the user to selectively queue into `CONJECTURES.md` (local exploration or cloud `auto-explore`).
     - *(In chat with the user, present results in clear, concrete, metaphor-free Chinese with exact formulas, theorem names, and small concrete examples.)*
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
