$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '2'
    $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
    & lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Install the Lean 4.37.0 toolchain using elan first.' }
    $mods = @('Mathlib.Data.Finset.Powerset','Mathlib.Data.Finset.Card','Mathlib.Algebra.BigOperators.Group.Finset.Basic','Mathlib.Basic.Real.Basic','Mathlib.Tactic.Push','Mathlib.Data.Fintype.Fin','Mathlib.Data.List.Chain','Mathlib.Data.Finset.Max','Mathlib.Data.Fintype.BigOperators','Mathlib.Data.Fintype.EquivFin','Mathlib.Algebra.Order.BigOperators.Group.Finset','Mathlib.Tactic.Linarith','Mathlib.Tactic.FinCases','Mathlib.Data.Fintype.Prod','Mathlib.Analysis.Convex.Topology','Mathlib.Analysis.LocallyConvex.Separation','Mathlib.LinearAlgebra.Pi','Mathlib.Tactic.Positivity','Mathlib.Tactic.FieldSimp','Mathlib.Logic.Relation')
    & lake exe cache get @mods
    if ($LASTEXITCODE -ne 0) { throw 'Mathlib cache materialization failed.' }
} finally {
    Pop-Location
}
