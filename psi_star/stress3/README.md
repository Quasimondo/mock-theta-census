# Stress test, round 3: the matrix chapter (addenda v30–v33)

Brief: `docs/psi-star-stress-test-brief-v3.md`. Report: `docs/psi-star-stress-test-v3.md`.

All code here is new. Nothing is imported from `psi_star/v*/` (`common.py`, `fad.py`, `frames.py`, `smat.py`,
`cocy.py`, `words.py`, the `check_*.py` scripts). `p3.py` (a) uses `psi_star/stress2/common2.py` from round 2
(own code) for the saddle W and the volume.

| file | block | what |
|---|---|---|
| `core3.py` | – | state integrals on e^{−iδ}ℝ (trapezoid rule on one grid for all six integrals of 𝐒; Φ_b by products at b or 1/b, inversion relation on the right half of the line; inner loops in python-flint, midpoint arithmetic), the frames 𝐉, 𝐉̃, Δ, Λ, 𝐒, 𝐒ᶜ, Ω⁽¹⁾, Ω⁽²⁾, Ω⁽³⁾, the series form 𝐉⁻¹Λ⁻¹𝐉′, the 2 × 2 block by series on both half-planes (Theorem C, Proposition Q (ii)), automatic precision for the series |
| `u_block.py` | U | v31 Lemmas U0, U (sympy), the factors and the divergence, Theorem 22 (i) and its hypotheses, the supporting identities, the counterexample for \|q\| < 1, Proposition U |
| `t23.py` | T23 | v32 Theorem 23: the word, the dual frames, the branch identity, i·d = λ, the domain, Ω⁽³⁾ against the other formulas near the boundary, holomorphy at 0 (mean values, Fourier modes, Taylor coefficients and the radius) |
| `w_block.py` | W | v33 Lemma W exactly (c ≤ 300), Lemma Σ, Theorem 24 (i), (iii), the hard point of the v33 check, multiplicativity of Λ_g |
| `b_block.py` | B | v33 Lemma B exactly (cyclotomic arithmetic), the order of the factors, the deduction of Theorem 25, the jump across (−∞, −½) |
| `p2.py` | P2 | v30 Lemma E constants, Theorem 20 at the edges, Theorem 21, E₂² = −1, Proposition Q; (R1)–(R4), (A0), (A1) exactly; v31 Propositions 1, 2; v33 c_k(z) exactly, Proposition T to order 8, the presentation of Γ₀(2) |
| `p3.py` | P3 | v27 (Theorem 15′ facts), v28 Proposition N exactly and Theorem 19 on rays, v29 Casoratian identities exactly and the dual Casoratian numerically |
| `run_all.sh`, `merge_log.py` | | run everything (two streams), collect `run_log.txt` |

Fixed seeds: `random.seed` in every script.

Numerical notes.

- **Precision.** 𝐒 is computed with guard digits ⌈π·u²/(sin 2δ·ln 10)⌉ + 7 (the peak of the integrand on the line), and the series with automatic precision (`auto_prec`, repeated until the cancellation estimate is below the guard). At Im x < 0 and Re a ≥ 1 the matrices are badly conditioned (entries up to 10²⁶ against det 𝐒 = O(1)); Theorem 22 (i) is run at 40 digits.
- **Complex balls.** python-flint's complex balls are rectangles; in a long product of factors that rotate the box grows by up to √2 per factor and the result becomes NaN after a few hundred factors. All inner loops therefore use midpoints (`.mid()`), i.e. ordinary floating point at the working precision.
- **Near the real axis** every formula for Ω_γ has one factor whose modulus is close to the negative real axis of 𝐒 (or the positive one of 𝐒ᶜ), where the admissible line flattens. The first row is computed there only at distance ≥ 0.05 (line angle ≥ 3°); the 2 × 2 block is computed by series down to distance 10⁻³.
- **Real moduli** are never used. Values on the real axis (Ω_γ(a, 0), 𝐒(a, 1)) come from means over circles.

Run: `bash run_all.sh` (about 2 hours on two cores).

How `run_log.txt` was produced: the outputs `out_*.txt` come from the scripts as they are now, but some blocks were run in pieces (U: parts a–c and the first six points of d in one run, points 7–9 with `U_START=6` in a second; P2 and P3 part by part, e.g. `python3 p2.py b`). `merge_log.py` concatenates them.
