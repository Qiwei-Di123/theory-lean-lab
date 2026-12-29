#!/usr/bin/env python3
"""
Archive unimportant / off-axis modules out of TheoryLab/NNSubRiemannian/ and
reclaim (roll back) contiguous A / O / D / M sequence numbers without breaking
any Lean 4 imports or proofs.

Usage:
  python3 scripts/reclaim_numbers.py --dry-run
  python3 scripts/reclaim_numbers.py --apply
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NN_DIR = ROOT / "TheoryLab" / "NNSubRiemannian"
SUPPORT_DIR = ROOT / "TheoryLab" / "Support"
ARCHIVE_DIR = ROOT / "TheoryLab" / "Archive"
THEORYLAB_LEAN = ROOT / "TheoryLab.lean"
MAP_OUT = ROOT / "docs" / "review" / "renumber_map.json"

MOD_RE = re.compile(r"^([A-Z])(\d+)(.+)\.lean$")


def classify(prefix: str, num: int) -> str:
    """Return 'archive', 'support', or 'core'."""
    # Rounds 16-27 repetitive Muon/PAC/exp/log wrapper loop
    if (
        (prefix == "A" and 24 <= num <= 35)
        or (prefix == "O" and 25 <= num <= 36)
        or (prefix == "D" and 24 <= num <= 35)
        or (prefix == "M" and 25 <= num <= 35)
    ):
        return "archive"
    # Systems/serving M15-M23 + broad classical-math encyclopedia 47/50-57
    if (
        (prefix == "M" and 15 <= num <= 23)
        or (prefix in {"A", "D"} and 47 <= num <= 57)
        or (prefix in {"O", "M"} and 50 <= num <= 57)
    ):
        return "support"
    return "core"


def build_plan() -> list[dict]:
    files = sorted(NN_DIR.glob("*.lean"))
    parsed = []
    for p in files:
        m = MOD_RE.match(p.name)
        if not m:
            continue
        pref, num_s, rest = m.group(1), m.group(2), m.group(3)
        if pref not in {"A", "O", "D", "M"}:
            continue
        parsed.append((pref, int(num_s), rest, p))

    plan: list[dict] = []
    used_support_names: set[str] = set()

    for pref in ["A", "O", "D", "M"]:
        group = sorted([x for x in parsed if x[0] == pref], key=lambda x: x[1])
        next_core = 1
        for _, num, rest, path in group:
            old_mod = f"TheoryLab.NNSubRiemannian.{path.stem}"
            shelf = classify(pref, num)
            if shelf == "core":
                new_num = next_core
                next_core += 1
                new_stem = f"{pref}{new_num:02d}{rest}"
                new_path = NN_DIR / f"{new_stem}.lean"
                new_mod = f"TheoryLab.NNSubRiemannian.{new_stem}"
            elif shelf == "support":
                # Strip A/O/D/M sequence number cleanly; guard against name collisions
                stem = rest
                if stem in used_support_names:
                    stem = f"{pref}_{rest}"
                used_support_names.add(stem)
                new_path = SUPPORT_DIR / f"{stem}.lean"
                new_mod = f"TheoryLab.Support.{stem}"
            else:
                new_stem = f"Arc_{path.stem}"
                new_path = ARCHIVE_DIR / f"{new_stem}.lean"
                new_mod = f"TheoryLab.Archive.{new_stem}"

            plan.append(
                {
                    "shelf": shelf,
                    "prefix": pref,
                    "old_id": f"{pref}{num:02d}",
                    "old_path": path.relative_to(ROOT).as_posix(),
                    "new_path": new_path.relative_to(ROOT).as_posix(),
                    "old_mod": old_mod,
                    "new_mod": new_mod,
                    "changed": path != new_path,
                }
            )
    return plan


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--apply", action="store_true")
    args = ap.parse_args()
    if not args.dry_run and not args.apply:
        args.dry_run = True

    plan = build_plan()
    # Sanity checks: no duplicate target paths or modules
    new_paths = [x["new_path"] for x in plan]
    new_mods = [x["new_mod"] for x in plan]
    assert len(new_paths) == len(set(new_paths)), "Duplicate target path!"
    assert len(new_mods) == len(set(new_mods)), "Duplicate target module!"

    for pref in ["A", "O", "D", "M"]:
        core_items = [x for x in plan if x["prefix"] == pref and x["shelf"] == "core"]
        supp_items = [x for x in plan if x["prefix"] == pref and x["shelf"] == "support"]
        arc_items = [x for x in plan if x["prefix"] == pref and x["shelf"] == "archive"]
        last_core = Path(core_items[-1]["new_path"]).stem[:3] if core_items else "none"
        print(
            f"Pillar {pref}: {len(core_items)} core (01..{last_core}, next={pref}{len(core_items)+1:02d}) | "
            f"{len(supp_items)} -> Support/ | {len(arc_items)} -> Archive/"
        )

    changed = [x for x in plan if x["changed"]]
    print(f"Total files to move/rename: {len(changed)} / {len(plan)}")
    if args.dry_run:
        print("\nSample renames:")
        for item in changed[:12]:
            print(f"  [{item['shelf']:7s}] {item['old_path']}  -->  {item['new_path']}")
        return 0

    # Apply moves safely via two-step temp suffix to avoid any old/new name collision
    SUPPORT_DIR.mkdir(parents=True, exist_ok=True)
    ARCHIVE_DIR.mkdir(parents=True, exist_ok=True)

    temp_moves: list[tuple[Path, Path]] = []
    for item in changed:
        src = ROOT / item["old_path"]
        tmp = src.with_suffix(".lean.moving_tmp")
        dst = ROOT / item["new_path"]
        src.rename(tmp)
        temp_moves.append((tmp, dst))

    for tmp, dst in temp_moves:
        dst.parent.mkdir(parents=True, exist_ok=True)
        tmp.rename(dst)

    # Rewrite all `import TheoryLab.NNSubRiemannian.<Old>` references across all .lean files
    mod_map = {item["old_mod"]: item["new_mod"] for item in changed}
    # Sort longest-first for safe regex replacement
    pattern = re.compile(
        r"\b(" + "|".join(re.escape(k) for k in sorted(mod_map.keys(), key=len, reverse=True)) + r")\b"
    )

    lean_files = sorted((ROOT / "TheoryLab").rglob("*.lean")) + [THEORYLAB_LEAN]
    rewritten_files = 0
    for lf in lean_files:
        orig = lf.read_text(encoding="utf-8")
        updated = pattern.sub(lambda m: mod_map[m.group(1)], orig)
        if updated != orig:
            lf.write_text(updated, encoding="utf-8")
            rewritten_files += 1

    MAP_OUT.parent.mkdir(parents=True, exist_ok=True)
    MAP_OUT.write_text(json.dumps(changed, indent=2) + "\n", encoding="utf-8")
    print(f"Applied {len(changed)} moves/renames, rewrote imports in {rewritten_files} Lean files.")
    print(f"Saved mapping to {MAP_OUT.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
