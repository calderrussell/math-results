# Petersen fragments and packing coloring

Gastineau and Togni asked whether every connected subcubic graph except the Petersen graph admits a packing coloring with radii `(1,1,2,3)`. Their Table 2 reports testing all cubic graphs through order 22. A 2026 preprint confirms the claw-free case and describes the general question as open. [Original paper](https://arxiv.org/abs/1403.7495), [2026 status](https://arxiv.org/html/2608.02566v1).

The [proof](petersen-expansion.tex) establishes that replacing every vertex of any finite simple cubic graph by a Petersen-minus-one-vertex fragment gives a graph with such a coloring, for every assignment of incident edges to the three ports. Starting from a connected cubic graph yields connected, cubic, triangle-free, nonplanar examples.

Run the exact search and the independent finite-witness check from the workspace root.

```sh
python3 probability/packing.py
python3 probability/verify_gadget.py
```

The search recovers the Petersen obstruction and enumerates the 48 colorings after removing one edge. It checks all 1,023 nonempty partial triangle expansions and rings of 2–13 edge-deleted copies. These experiments guided the fragment construction.

The Lean code targets Lean `leanprover/lean4:v4.33.1` and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The following files check the construction.

- `PetersenGadget.lean` certifies the finite witness table by kernel reduction.
- `PackingAssembly.lean` proves the crossing-edge argument for short walks.
- `PetersenExpansion.lean` joins explicit fragments with prescribed compatible boundary colors and marks.
- `PackingMarks.lean` derives the injective marked-edge selection from Hall's theorem.
- `PackingPortGraph.lean` assembles the coloring on a port-incidence structure given an orientation.
- `PackingOrientation.lean` constructs an orientation by applying Hall's theorem twice.
- `PackingSimpleGraph.lean` proves the full coloring theorem for any finite simple cubic graph with arbitrary port bijections. The conclusion is stated with Mathlib's extended graph distance.

The general Gastineau–Togni conjecture remains open.
