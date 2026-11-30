# Math results

Lean proofs, LaTeX manuscripts, and reproducible computations in graph theory and probability. The status column gives the mathematical outcome for the stated question. The [source notes](graph/sources.md) record what is known about earlier work.

## Conjectures resolved in full

| Question | Status | Result | Manuscript | Lean |
| --- | --- | --- | --- | --- |
| Ferrero–Hall–Hogben–Hunnell–Small, Conjecture 1.8 | **Disproved** | A connected 12-vertex graph has fixed standard zero-forcing propagation time one and a connected complement, which rules out a standard fast join. The construction gives a counterexample at every order ≥ 12. | [PDF](output/pdf/open_zeroforcing_fixed_pt.pdf) · [LaTeX](graph/open_zeroforcing_fixed_pt.tex) · [Original conjecture](https://arxiv.org/html/2511.16335v1) | [Disproof](graph/Open_ZeroForcingFixedPt.lean#L923) |
| Written on the Wall II, #361 | **Proved** | In every tree of order ≥ 3, the total domination number is at least the number of isolated support vertices plus the number of center vertices. | [PDF](output/pdf/conjecture361.pdf) · [LaTeX](graph/conjecture361.tex) | [Proof](graph/Conjecture361.lean#L181) |
| Written on the Wall II, #365 | **Proved** | In every tree of order ≥ 3, the total domination number is at least the number of isolated support vertices plus one third of the number of edges joining two degree-two vertices. | [PDF](output/pdf/conjecture365.pdf) · [LaTeX](graph/conjecture365.tex) | [Proof](graph/Conjecture365.lean#L266) |
| Written on the Wall II, #376 | **Proved** | In every tree of order ≥ 3, the total domination number is at least the number of isolated maximum-degree vertices plus the number of vertices minimizing total distance. | [PDF](output/pdf/conjectures376-377.pdf) · [LaTeX](graph/conjectures376-377.tex) | [Proof](graph/Conjecture376.lean#L390) |
| Written on the Wall II, #377 | **Proved here independently. Earlier proof documented.** | In every tree of order ≥ 3, the total domination number is at least the number of isolated maximum-degree vertices plus the upper median degree. | [PDF](output/pdf/conjectures376-377.pdf) · [LaTeX](graph/conjectures376-377.tex) · [Earlier proof](https://github.com/Ari-Gilchrist/wowii-conjecture-377/blob/e5c3bd0f5e692a6fbfecc46c9a52b1904c36c99e/README.md) | [Proof](graph/Conjecture376.lean#L360) |
| Graffiti.pc #379 | **Proved** | In every tree of order ≥ 2, the total domination number is at least the number of components induced by the maximum-degree vertices plus one third of the number of distinct degrees. | [PDF](output/pdf/conjecture379.pdf) · [LaTeX](graph/conjecture379.tex) · [Original conjecture](https://math1um.github.io/Research/r05.pdf#page=11) | [Proof](graph/Conjecture379.lean#L330) |

Isolation in the tree results is measured in the induced subgraph on the indicated vertex set. A *support vertex* is adjacent to a leaf, a *center vertex* minimizes eccentricity, and a vertex minimizing total distance is a *centroid* in a tree. The numbered tree statements come from [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

All six named statements above have full proofs or a disproof in this repository. Earlier-work leads for **#365** and **#379** remain unverified. The repository makes no claim of first discovery. [Source and attribution notes](graph/sources.md)

## Dice and packing coloring

| Question | Status | Result | Manuscript and verification |
| --- | --- | --- | --- |
| Purcell’s five-dice disjoint-pair game | **Exact optima proved for three specified rules** | The minimum number of faces per die is **3 for the mean, 4 for the maximum, and 4 for the minimum**. The dice are fair and equally sided, use integer labels, and the responder must win strictly with probability greater than one half for every opening pair. | [PDF](output/pdf/dice-results.pdf) · [LaTeX](dice/dice-results.tex) · [Lean](dice/PairLower.lean) · [Purcell’s paper](https://doi.org/10.1080/00029890.2023.2178218) |
| Minimum faces for dice realizing the 67-vertex Paley tournament | **13-face upper bound proved. Exact minimum remains open here.** | The 67 dice have 13 faces each. Lean checks that their strict pairwise win relation realizes the tournament. The independent Python verifier also checks that every choice of four opponents has a common beater. | [PDF](output/pdf/dice-results.pdf) · [LaTeX](dice/dice-results.tex) · [Lean](dice/PaleyDice.lean#L447) · [Python](dice/verify_paley.py) |
| Gastineau–Togni’s (1,1,2,3)-packing-coloring conjecture | **Infinite special case proved. General conjecture remains open.** | Every graph formed by replacing each vertex of a finite simple cubic graph with a vertex-deleted Petersen graph has the required coloring, for every assignment of edges to the three ports. | [PDF](output/pdf/petersen-expansion.pdf) · [LaTeX](probability/petersen-expansion.tex) · [Lean](probability/PackingSimpleGraph.lean) · [Original question](https://arxiv.org/abs/1403.7495) |

## Additional research

| Question | Status | Result | Manuscript and verification |
| --- | --- | --- | --- |
| TxGraffiti Conjecture 3 | **Dense regular case proved here. General statement disproved elsewhere.** | Lean proves the inequality for an order-$n$, degree-$r$ regular graph when $2r \ge n$ and $r \ge 1$. The published 50-vertex cubic counterexample lies outside this range. | [PDF](output/pdf/open_txgraffiti3_dirac.pdf) · [LaTeX](graph/open_txgraffiti3_dirac.tex) · [Lean](graph/Open_TxGraffiti3_Dirac.lean#L790) · [Original conjecture](https://arxiv.org/html/2507.17780v1) · [Counterexample](https://arxiv.org/abs/2609.10783) |
| Kashima–Ozeki odd coloring conjecture for $k$-trees | **Open. Proposed upper bound has a proof gap.** | The draft explores $k + \lceil \log_2 k \rceil + 2$ for $k \ge 3$. Lean checks supporting lemmas. The adjacency condition needed for the graph-level halving step remains unresolved. The conjectured bound is $k+2$. | [Draft PDF](output/pdf/open_ktree_odd_coloring.pdf) · [LaTeX](graph/open_ktree_odd_coloring.tex) · [Lean lemmas](graph/Open_KTreeOddColoring.lean) · [Original conjecture](https://arxiv.org/abs/2504.20573) |
| Kontorovich’s concave expectation comparison | **Sharp constant 2, with an analytic proof and Lean certificates. Earlier preprint reports the same result.** | For independent symmetric real variables and nondecreasing concave $f$ with $f(0)=0$, the manuscript proves the comparison between the square function and the absolute sum. Lean checks the rational estimates and a sharpness witness. | [PDF](output/pdf/open_kontorovich_lowther.pdf) · [LaTeX](probability/open_kontorovich_lowther.tex) · [Lean certificates](probability/Open_KontorovichLowther.lean) · [Original question](https://mathoverflow.net/questions/478477/expectation-comparison-inequality-for-concave-function-of-symmetric-random-varia/478525) · [Earlier preprint](https://zenodo.org/records/24548728) |

## Reproduce the results

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The project pins Lean **4.33.1** and the mathlib revision in [the Lake lockfile](lake-manifest.json).

```sh
lake exe cache get
lake build
python3 dice/verify_paley.py
python3 probability/verify_gadget.py
```

The default Lake build includes the completed Lean results above. The principal theorem declarations print their axiom dependencies, which are among Lean’s standard `propext`, `Classical.choice`, and `Quot.sound`. The [tree audit](graph/search_trees.py) and [packing search](probability/packing.py) are additional computational checks. The historical `graph/Conjecture365.lean.wip` is outside the build. The manuscripts are research write-ups. Lean verification and journal peer review are distinct.

See the [research handoff](RESEARCH_HANDOFF.md) for proof sketches, computational methods, and the project history.
