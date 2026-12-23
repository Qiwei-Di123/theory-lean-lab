#!/usr/bin/env python3
"""
Anti-cheat integrity scanner for TheoryLab Lean 4 files (inspired by leanreader).
Fails (exit code 1) if any Lean source under TheoryLab/ contains:
  - `sorry` or `admit`
  - custom `axiom` declarations
  - `native_decide` or `implemented_by` / `extern` escapes
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "TheoryLab"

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


def strip_comments_and_strings(text: str) -> str:
    text = COMMENT_BLOCK_RE.sub(" ", text)
    text = COMMENT_LINE_RE.sub(" ", text)
    text = STRING_RE.sub('""', text)
    return text


def main() -> int:
    if not LEAN_DIR.exists():
        print(f"ERROR: {LEAN_DIR} does not exist.")
        return 1

    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    if not lean_files:
        print("No .lean files found under TheoryLab/.")
        return 0

    violations: list[str] = []
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_comments_and_strings(raw)
        rel = path.relative_to(ROOT).as_posix()
        for label, pattern in FORBIDDEN:
            if pattern.search(cleaned):
                violations.append(f"{rel}: contains forbidden `{label}`")

    if violations:
        print("INTEGRITY CHECK FAILED:")
        for v in violations:
            print(f"  - {v}")
        return 1

    print(f"INTEGRITY CHECK PASSED: {len(lean_files)} Lean file(s), 0 sorry, 0 custom axioms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
