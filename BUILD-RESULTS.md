# Verification report — 2026-12-23

- Lean 4.37.0, compiler commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d.
- Mathlib v4.37.0, revision b19a33db3379b26e9dd8e640ee93c4f0548fca0a;
  full transitive pins in the included Lake manifest.
- Source preprint: Git commit b0c1b891ad24af988da4dcee3e9d84a3a1bd7a2b.
  All nine entries of its original SHA256SUMS.txt verified successfully.
- Cloud replay: all 22 proof modules plus three top-level Lean checks
  (library import, positive/negative controls and Audit) passed,
  using `--trust=0 -DwarningAsError=true -j1`, memory limit 2048 MiB
  for smaller files and 4096 MiB for fraction/digraph modules.
- Exit 0; elapsed 39.93 seconds for the cold-project replay with cached
  pinned dependency artifacts. Max child RSS 2,622,756 KiB
  (about 2.50 GiB, not total system utilization). Cloud had about 9.7 GiB
  physical memory. Mathlib acquisition is excluded from that elapsed time.
- All 18 named axiom checks show exactly `propext`, `Classical.choice`,
  `Quot.sound`. No project proof source contains any sorry, admit, new
  axioms, native_decide, unsafe or partial declarations.
- Controls include finite complete-graph minor witnesses, a positive
  K2 application of every bound, two negatives distinguishing whole-edge
  induced connectivity/touching from two-section adjacency, K3
  non-2-colorability, K4 failure of the weighted and fractional bounds
  without the exclusion assumption, and directed positive/negative tests.
- Original JS verification: 7,020 labeled Sperner hypergraphs and
  1,160,218 mark pairs including seeded trials; audit records ordinary
  29,763, weighted 55,724, minor 29,387 outcomes; both exited zero.
- The separate comparator specification and Solution wrappers were
  locally checked; wrapper theorem axiom reports contain only the same
  three axioms. The comparator itself, independent second-kernel check
  and Palomar review were not run. No Windows replay performed.
