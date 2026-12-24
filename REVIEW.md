# Statement alignment and proof map

1. **Model (paper §1).** `Hypergraph V = Finset (Finset V)`.
   `Admissible` is exactly the no-empty/no-singleton edge condition.
   `Connected H S` is the nonempty induced cut property; `Touch H A B`
   requires an entire edge in the union, meeting both sets. Clique models
   quantify over nonempty connected disjoint branches and pairwise touch.
   Connectivity via ambient adjacency is not substituted.
2. **Joining (paper §2).** Mark growth and separated marks:
   `Marks.lean`. Existence/minimality of chains, direct shortcuts and
   edge shortcuts: `Chains.lean`, `ChainGeometry.lean`. Actual first-hit
   layers and the extra right layer: `ChainLayers.lean`. The modulo-three
   partition is independent and respects both marks:
   `Layering.lean`, `Joining.lean`. The complete lemma is
   `Steiner.joining_lemma`.
3. **Boundary recursion (§3).** `Compatible` explicitly forbids completing
   a hyperedge with the owner branch. Its gluing lemma does not need
   different models to be disjoint. `Traces.lean` proves minimal-trace
   absorption and reduction to singleton constraints. `Models.lean`
   allows a pair of overlapping models and tracks slot updates;
   `Capacity.lean` constructs a genuine (t+1)-branch minor if there are
   t active touching branches in a connected region. `Packing.lean`
   proves combination across a disconnected cut, and `Recursion.lean`
   proves the shared well-founded induction on region cardinality.
4. **Ordinary (§4).** `Ordinary.lean`: two private colors per branch,
   2t−1 slots, separate model labels, free-slot and join cases,
   Sperner reduction back to arbitrary H. A genuine total color map
   with palette `Fin (4*t-2)` is extracted from the partition.
5. **Weighted (§5).** `Weighted.lean`: one color for each of t slots;
   delete a lightest vertex in a nontrivial minimal trace or edge,
   take a heaviest of three connecting layers. Real nonnegative weights
   are arbitrary, not bounded or discretized.
6. **Fractional (§5).** `Fractional.lean` replaces the paper's cited
   finite LP duality with the proved finite convex separation argument
   (Mathlib Hahn–Banach). A separating functional is replaced by its
   nonnegative coordinate part, using the hereditary property of
   independent subsets. The constant 1/(3t) vector is in the convex hull
   of incidence vectors; the convex coefficients yield a primal
   fractional coloring. `Main.lean` exposes the explicit three clauses.
7. **Digraph consequence (§6).** `Directed.lean` uses strongly connected
   subsets of size ≥2 rather than only directed-cycle vertex sets. The
   independence/acyclicity equivalence is proved for loopless digraphs;
   connected branch sets are strongly connected and hyperedge contact
   implies arcs in both directions. Both dichromatic bounds follow.
   Running-time statements and actual execution of the original solver
   are outside the formalization scope.

The finite model has no extra restrictions on cardinality of the vertex
type, on the number, cardinality or relation of edges, or on t other
than positivity and the exact excluded-minor hypothesis. All theorem
statements are independent of any finite test output. No proof step
assumes the conclusions of the preprint.

This is internal machine verification, not a claim of publication
priority, external peer review, or Palomar registration.
