#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

if ! command -v elan >/dev/null 2>&1; then
  echo "[setup_lean] Installing elan..."
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi

echo "[setup_lean] Toolchain: $(cat lean-toolchain)"
lean --version
lake --version

echo "[setup_lean] Fetching precompiled Mathlib4 cache..."
lake exe cache get || echo "[setup_lean] Warning: cache get returned non-zero; continuing."
echo "[setup_lean] Done."
