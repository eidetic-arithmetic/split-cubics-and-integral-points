# Split affine cubics with local points and no integral point

[Four-page paper](paper.pdf) · [LaTeX](paper.tex) · [Lean statements](Lean/IntegralCubics/Paper.lean) · [Proof map](PROOF-AUDIT.md) · [Independent checks](verify.py)

Can every prime admit an integral solution to the same cubic while the integers admit none? For each integer $d\ge 2$, set $h=6(d-1)$, $X=h(2x-1)$, and $Y=h(2y-1)$. The variables for the integral problem are **$x,y,z$**.

$$
 (XY-1)z=X+dY-(d+1).
$$

For $d=2$ the two points $(7/12,7/12,0)$ and $(0,0,-3/5)$ cover every prime between them. An integer solution is impossible because the right side is nonzero and strictly smaller in absolute value than $XY-1$.

For all $d$, the model is smooth over the integers. Its rational fibre is a simply connected ample log K3 surface with a split boundary and geometric Picard group $\mathbb Z$. The integral Brauer–Manin set is nonempty. The two points where the line $X+dY=d+1$ meets the hyperbola $XY=1$ determine the Brauer group modulo constant classes.

| Model | Brauer quotient | Why there is no obstruction |
| --- | --- | --- |
| Nonsquare $d$ | Trivial | The double cover has a nonsplit fibre at $X=d$. Only constants remain. |
| Square $d$ | Order two | The quaternion $(X,1-XY)$ takes both invariant values over the reals. |
| Circle in Section 4 | Trivial | The norm-one torus has no rational square root of $i$. |

[Harpaz, Theorem 1.10 and Section 4.2](https://doi.org/10.5802/aif.3132) already gives failure of the integral Brauer–Manin test on a split log K3 surface of geometric Picard rank zero with a quotient of order two. Here the split family has rank one and includes vanishing quotients.

The choice of coordinates matters. Taking $X,Y,z$ integral instead yields a full line of integer points. For the circle, the paper lists all integer points in those coordinates. Both projective cubic closures are singular.

## Verification

The [Lean library](Lean/IntegralCubics.lean) checks the arithmetic over local rings, integer exclusions, Jacobian formulas, special fibres of the double covers, real sign examples, and the circle classification. The compactification, fundamental groups, residues, and Brauer–Manin arguments have written proofs. See the [proof map](PROOF-AUDIT.md) for the precise boundary.

Use Python 3.10 or later, Bash, [elan](https://github.com/leanprover/elan), and TeX with latexmk and the packages in [paper.tex](paper.tex). The library pins Lean 4.36.0 and Mathlib v4.36.0.

```sh
python3 -B verify.py
(cd Lean && lake exe cache get)
bash verify.sh
```

The first command runs on its own. The shell script checks the file hashes, runs the independent calculations, rebuilds the paper and Lean library, compares [axiom output](Lean/AXIOM-AUDIT.txt), and replays each of the four proof modules.

## Credit and licensing

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

The [MIT license](LICENSE) covers the code. The manuscript and PDF use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
