# Theory Lean Lab (`theory-lean-lab`)

An autonomous **AI Theory Discovery + Lean 4 Verification + Plain-Chinese Anti-Cheat Audit** laboratory, supporting both **cloud daily autonomous exploration** and **local manual prompted exploration** on the exact same repository.

## Dual-Mode Workflow (Zero Conflict)
- **Local Manual Exploration (`main` branch)**: Open `/Users/qiwei/Desktop/Projects/00_AI_Hub_Studio/active/theory-lean-lab` to brainstorm new ideas, edit `FRAMEWORK.md`, insert high-priority conjectures into `CONJECTURES.md`, or merge cloud breakthroughs (`git pull origin auto-explore`). Push your updates to `origin main`.
- **Cloud Autonomous Exploration (`auto-explore` branch)**: Every day on Antigravity Remote Agents, the cloud agent pulls latest `main`, picks the next conjecture, runs the 3-role pipeline (**Theorist -> Lean 4 Formalizer -> Anti-Cheat Auditor**), pushes verified Lean code to `auto-explore`, and uploads the plain-Chinese `DIGEST.md` to Google Drive (`00_AI_Hub/02_Reports/Theory_Lab`) for one-tap reading in the iPhone `AI Hub` App.

## Quick Commands
```bash
bash scripts/setup_lean.sh          # Install elan + fetch Mathlib4 cache
lake build                          # Verify all Lean 4 proofs
python3 scripts/check_integrity.py  # Enforce 0 sorry & 0 custom axioms
```

## Active Topics
- [`topics/01_nn_subriemannian/`](./topics/01_nn_subriemannian/): Neural Network Realization Map, Driftless Control-Affine Systems, Singular Sub-Riemannian Geometry, and Holonomy Drift.
