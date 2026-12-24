# Coloring Hypergraphs with an Excluded Clique Minor

Qingyong Liu · [ORCID](https://orcid.org/0009-0005-9968-512X) · [Original paper](https://doi.org/10.5281/zenodo.25550599)

For every positive integer t, a finite hypergraph whose edges have size at least two and which excludes a clique minor of order t + 1 admits a coloring with 4t − 2 colors. For arbitrary nonnegative real weights, t disjoint independent sets cover at least one third of the total weight. The fractional result constructs a feasible coloring of total weight at most 3t.

Theorem 1 has three targets in the namespace Steiner.Palomar.

| Conclusion | Declaration |
| --- | --- |
| Ordinary coloring with 4t − 2 colors | chromatic_main |
| Disjoint independent sets covering at least one third of the weight | weighted_main |
| Primal fractional coloring of cost at most 3t | fractional_main |

A clique minor consists of disjoint connected branch sets that touch pairwise. Connectivity uses the edges entirely contained in each branch. Contact requires a whole hyperedge inside the union of two branches meeting both. The bounds apply without uniformity or connectedness assumptions. The proofs use recursive boundary restrictions and a shortest chain of hyperedges. The fractional certificate follows from convex separation. The directed corollary is proved separately in Steiner.directed_main. Algorithmic complexity is outside the formalized scope.

## Checking the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. Its four definitions reproduce those in [Steiner/Model.lean](Steiner/Model.lean) so the challenge can be compiled in isolation. Each of the three targets has one intentional placeholder. [Solution.lean](Solution.lean) imports the proofs without importing the challenge. The complete proof library contains no placeholders.

With Lean 4.37.0 and the pinned Lake manifest, run:

    lake exe cache get
    lake build Steiner Solution Challenge

The challenge produces three expected placeholder warnings. The proof and formalization were developed with AI assistance. This MIT snapshot is for Palomar comparison. The paper retains its original license. No registry verdict is claimed.
