# Coloring Hypergraphs with an Excluded Clique Minor

[Qingyong Liu](https://orcid.org/0009-0005-9968-512X) · v1.1.0 · 24 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean sources](Lean/) · [Zenodo series](https://doi.org/10.5281/zenodo.25550598) · [Palomar comparison files](https://github.com/thriller1982/steiner-hypergraph-minors/tree/96e05ea7c2601235bf7d025ab1f12eb3aa5a31fa)

For every positive integer t, a finite hypergraph whose edges have size at least two and which excludes a clique minor of order t + 1 admits a coloring with 4t − 2 colors. For arbitrary nonnegative real weights, t disjoint independent sets cover at least one third of the total weight. The fractional result constructs a feasible coloring of total weight at most 3t.

## What changed

The [23 December preprint](https://doi.org/10.5281/zenodo.25550599) and its LaTeX source are unchanged. The disclosure in that PDF refers to the original release. This edition adds Lean proofs, controls, axiom reports and a separate comparison snapshot. The formalization does not certify every line of the prose.

Theorem 1 has three targets in the namespace Steiner.Palomar.

| Conclusion | Declaration |
| --- | --- |
| Ordinary coloring with 4t − 2 colors | chromatic_main |
| Disjoint independent sets covering at least one third of the weight | weighted_main |
| Primal fractional coloring of cost at most 3t | fractional_main |

A clique minor consists of disjoint connected branch sets that touch pairwise. Connectivity uses the edges entirely contained in each branch. Contact requires a whole hyperedge inside the union of two branches meeting both. The bounds apply without uniformity or connectedness assumptions. The proofs use recursive boundary restrictions and a shortest chain of hyperedges. The fractional certificate follows from convex separation. The directed corollary is proved separately in Steiner.directed_main. Algorithmic complexity is outside the formalized scope.

## Reproduction

From the Lean directory, with elan installed, run the following in a fresh checkout.

    bash bootstrap.sh
    bash verify.sh --clean

The scripts use Lean 4.37.0 and Mathlib at b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The supplied Linux [build log](verification/clean-build.log) records all 22 modules, the controls and 18 axiom reports. See [build details](BUILD-RESULTS.md) and [statement correspondence](REVIEW.md). The separate comparison files use three intentional placeholders in Challenge.lean only. They are excluded from the proof library in this release.

Run node verify.js and node audit.js from the repository root for the original finite diagnostics. These do not replace the proof.

AI systems assisted with the mathematical arguments, writing, programming and Lean formalization. No independent peer review, official Comparator result or Palomar registration is claimed. [Code license](LICENSE) · [Paper and documentation license](LICENSE-DOCS.md).
