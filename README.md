# Sharp bounds and equality cases for three-constituent word-order optimality

Su xinping · [ORCID 0009-0000-5308-3012](https://orcid.org/0009-0000-5308-3012) · 9 December 2026

[Paper (PDF)](paper/three-constituent-optimality.pdf) · [Lean source](standalone/WordOrderOmega.lean) · [Axiom report](audit/axioms.txt)

For the six orders of three constituents, the index Ω has lower bound −3/2 whenever its denominator is positive. Equality requires two mutually reversed orders whose weights are both strictly higher or both strictly lower than the common weight of the other four orders. The denominator vanishes exactly when at least five weights coincide.

This release extends the [first preprint](https://doi.org/10.5281/zenodo.24979514), which answered [Ferrer-i-Cancho’s lower-bound question](https://arxiv.org/pdf/2604.01938v7#page=21). The [four-constituent preprint](https://doi.org/10.5281/zenodo.24994910) classifies an analogous reversed-pair pattern on the 24-vertex permutohedron.

## Reproduce

Use the pinned Lean and mathlib versions (4.36.0), with elan and Python 3 installed.

```sh
lake exe cache get
lake build
python3 audit/check_equality.py
```

| Lean theorem in the `WordOrder` namespace | Statement |
| --- | --- |
| `distance_is_shortest`, `random_mean_eq` | The metric counts adjacent swaps and the random baseline averages all 720 assignments. |
| `core_bound` | For arbitrary nonnegative real weights, 2D + 3L ≤ 5R. |
| `reference_minimizes` | The fixed reference placement minimizes the energy of the sorted weights. |
| `omega_equality_iff` | All defined-index equality cases, expressed in sorted coordinates. |
| `R_eq_L_iff_five_equal` | The complete zero-denominator classification. |

The two classification theorems use only `propext`, `Classical.choice` and `Quot.sound`. The manuscript proves the support consequences, including the limit for three positive weights. The independent Python script checks finite coefficients with exact arithmetic.
