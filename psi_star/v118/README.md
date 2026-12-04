# psi_star/v118

Script of `docs/addendum-v118.md`.

- `theorem.py` — mpmath (120 digits) and python-flint. 1. Lemma P99 (i), the Wronskian identity of ω₀, as an exact power series to p¹⁵⁰. 2. The prefactor of Lemma P99 (ii) against its definition. 3. The integral of Φ_b(y)·e^{−πiy²/2+2πiuy} over the contour of the proof of Theorem 122, by quadrature with the product formula, against prefactor times M_c. 4. The descent condition (L1) on a grid of that contour for four values of τ. 5. Theorem 122: M_c against κ·e^{−iπc/3}·exp(i·Cl₂/t) at five angles and three radii, next to the same quotient for the decaying block alone (which fails at 3° and 5°, as §4 of the addendum says). 6. Lemma P99 (iii) and the lower bound of Corollary 12. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log.txt` — complete output (about four minutes).

Changed on 4 Dec 2026: test 4 of `theorem.py` uses the constant 0.0874 of the corrected Step 5 of Theorem 122 (see the note at the top of the addendum), and `run_log.txt` is regenerated; all checks pass.
