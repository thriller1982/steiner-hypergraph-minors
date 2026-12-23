# Coloring Hypergraphs with an Excluded Clique Minor

[Qingyong Liu](https://orcid.org/0009-0005-9968-512X) · Preprint v1.0.0 · 23 December 2026

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Citation](CITATION.cff)

For every positive integer t, a finite hypergraph with no singleton or empty edges and no complete minor of order t + 1 has chromatic number at most 4t − 2 and fractional chromatic number at most 3t. For nonnegative vertex weights we construct t disjoint independent sets covering at least one third of the total weight. The proof uses two overlapping clique models for ordinary coloring and a single model for the weighted result.

## Reproduction

Run pdflatex paper.tex twice in this directory to resolve the references.

Run node verify.js to check the chain lemma and the trace step on small instances. Run node audit.js to test the outputs of solve.js against the input edges. Both scripts use Node.js without external packages. The exhaustive part covers all 7,020 labeled Sperner hypergraphs on one through five vertices with edges of size at least two. These finite checks supplement the proof.

The solver reads a JSON object from standard input with n, edges and t. Vertices are numbered from zero. Add an array of nonnegative integer weights for the weighted version. The output gives a coloring, a weighted solution or a clique minor certificate. Use small instances to avoid recursion depth limits.

## Status and reuse

AI systems assisted with the mathematical argument, writing and internal review. The preprint has not been peer reviewed or formally verified. No claim of priority is made.

The paper and documentation are licensed under [CC BY 4.0](LICENSE-DOCS.md). The JavaScript code uses the [MIT license](LICENSE).
