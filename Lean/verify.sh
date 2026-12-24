#!/usr/bin/env bash
# Clean, sequential verification of the Lean proof sources.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x ../toolchain/bin/lean ]]; then export PATH="$PWD/../toolchain/bin:$PATH"; fi
export LEAN_NUM_THREADS=1
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--clean" ) ]]; then
  echo "Usage: $0 [--clean]" >&2; exit 2
fi
if [[ ${1:-} == "--clean" ]]; then
  # Only remove this project's own compiled outputs, not Mathlib's pinned cache.
  rm -rf .lake/build/lib/lean/Steiner
  rm -f .lake/build/lib/lean/Steiner.olean*
fi
lean --version
mkdir -p .lake/build/lib/lean/Steiner
modules=(Model Connectivity Boundary Layering Marks Chains ChainGeometry ChainLayers Joining Targets Packing Models Capacity Traces Assign Recursion Parts Ordinary Weighted Fractional Main Directed)
for module in "${modules[@]}"; do
  echo "BUILD Steiner.$module"
  memory=2048
  case "$module" in Fractional|Main|Directed) memory=4096;; esac
  lake env lean -j1 -M"$memory" --trust=0 -DwarningAsError=true -o ".lake/build/lib/lean/Steiner/$module.olean" "Steiner/$module.lean"
done
for file in Steiner.lean Controls.lean Audit.lean; do
  echo "CHECK $file"
  lake env lean -j1 -M4096 --trust=0 -DwarningAsError=true "$file"
done
echo "PASS: all modules, controls and axiom declarations"
