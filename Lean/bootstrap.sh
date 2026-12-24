#!/usr/bin/env bash
# Materialize the exact Lake manifest and the needed Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x ../toolchain/bin/lean ]]; then export PATH="$PWD/../toolchain/bin:$PATH"; fi
export LEAN_NUM_THREADS=2
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version
lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Card \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Basic.Real.Basic \
  Mathlib.Tactic.Push Mathlib.Data.Fintype.Fin Mathlib.Data.List.Chain \
  Mathlib.Data.Finset.Max Mathlib.Data.Fintype.BigOperators \
  Mathlib.Data.Fintype.EquivFin Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Tactic.Linarith Mathlib.Tactic.FinCases Mathlib.Data.Fintype.Prod \
  Mathlib.Analysis.Convex.Topology Mathlib.Analysis.LocallyConvex.Separation \
  Mathlib.LinearAlgebra.Pi Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp \
  Mathlib.Logic.Relation
