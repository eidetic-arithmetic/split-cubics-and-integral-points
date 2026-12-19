# Which statements are checked?

The library contains 30 theorems in the namespace `IntegralCubics`. The [audit](Lean/Audit.lean) lists each declaration. Its [output](Lean/AXIOM-AUDIT.txt) contains only `propext`, `Classical.choice`, and `Quot.sound`, or subsets of them. The proof modules use no extra axioms, placeholders, or native evaluation.

| Paper | Checked in Lean | Written argument |
| --- | --- | --- |
| Theorem A, Sections 1–2 | [`Split`](Lean/IntegralCubics/Split.lean) proves `local_points` for any commutative local ring and parameter, `no_integral_points` for integers $d\ge2$, transversality, and nonvanishing of at least one of the three displayed partial derivative expressions at every solution over every field. [`split_arithmetic`](Lean/IntegralCubics/Paper.lean) collects the global, real, and $p$-adic statements. | Identifying the partials with the relative Jacobian and applying the smoothness criterion. The blow-up, ample boundary, Picard group, and simple connectivity. |
| Lemma 1 and Section 3 | [`split_intersections`](Lean/IntegralCubics/Paper.lean) locates the two plane points when $d\ne0$. `split_second_fibre` equates rational and integral squareness. [`Split.real_choices`](Lean/IntegralCubics/RealPlace.lean) lifts the two sign examples to the original coordinates. | The residue sequence, character bound, extension of the quaternion, invariant evaluations, and reciprocity. No Lean theorem assumes the Brauer computation as a hypothesis in order to restate it. |
| Theorem B, Section 4 | [`Circle`](Lean/IntegralCubics/Circle.lean) proves local existence, integer exclusion, intersections away from characteristic two, and the derivative test in all characteristics. [`circle_arithmetic` and `circle_second_fibre`](Lean/IntegralCubics/Paper.lean) give the arithmetic statement and the impossibility of a rational square root of $i$. | Relative smoothness, the meridian argument, comparison, the norm-one torus, residues, and reciprocity. |
| Changing the lattice | `original_split_line` and `original_circle_line` in [`Paper`](Lean/IntegralCubics/Paper.lean) give integer lines. [`Circle.classification`](Lean/IntegralCubics/Circle.lean) proves the biconditional for all integer triples, including the three lines and nine exceptions. | Interpreting the coordinate changes as rational isomorphisms and checking the singular point at infinity. |

## Independent finite calculations

[`verify.py`](verify.py) uses only integer and rational arithmetic from the Python standard library.

- It tests the two local witnesses, the real examples, and a box of integral inputs for each $2\le d\le101$.
- It enumerates every affine solution over the first eight prime fields for the circle and for each residue of $d$ in the split equation. It checks both the predicted counts and the Jacobian expressions on all 17,840 solutions.
- It computes the nine exceptional triples by division on the 25 pairs in the remaining square.

These finite computations are reproducible cross-checks. The universal statements in the middle column of the table follow from Lean proofs. See [verification instructions](README.md#verification).
