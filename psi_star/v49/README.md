# psi_star/v49: scripts of `docs/addendum-v49.md`

Answers to stress test round 5 (`docs/psi-star-stress-test-v5.md`): the terms beyond all orders of 𝒪(q) at q = 1 and at a third root of unity, and the exact dual formula at q = 1 (Proposition K′).

Requirements: Python 3, mpmath, python-flint. Both scripts use `../v48/roots.py`; `k2_dual1.py` also uses `../v12/common.py`.

| script | what it does | run time |
|---|---|---|
| `q1_conjugate.py` | (a) The series at the second saddle x = (3 + √5)/2 against the Galois conjugate of the primary series, 40 coefficients. (b) Fit of the two dual series A(P), B(P) at q = 1 on rays near the imaginary axis, against their exact coefficients. (c) ζ = e(1/3): the extra term against the Galois conjugate of the closed forms of v48. (d) The terms of the Bessel series of the primary term (convergence). | 1 min |
| `k2_dual1.py` | Proposition K′: 𝒪(q) = E₂J₀ + O₀J₂ and G(−1; q) = O₂J₀ + E₀J₂ with state integrals by quadrature; J₀ and J₂ against the two saddles. | 4 min |

`run_log.txt` is the complete output of

```
python3 q1_conjugate.py
python3 k2_dual1.py
```

Note. `k2_dual1.py` uses the default integration line of `../v12/common.py`. At w = 0.12·e^{−i} that line gives J₂ wrong by 0.9 %; the point is left out (see the docstring).

- `check_further_v48_49.py` (Claude Opus, 9 Dec 2026): further check of Propositions K (v48) and K′ (v49); output in `check_further_v48_49_log.txt`.
