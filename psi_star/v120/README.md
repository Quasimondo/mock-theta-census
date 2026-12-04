# psi_star/v120

Script of `docs/addendum-v120.md`.

- `growing.py` — mpmath. 1. The identity of Steps 1 to 3 of Theorem 123: (2πb)⁻¹·e^{2πic−π²/t}·(T₁ + T₂ + T₃), with the three pieces by quadrature over the contours of the proof (T₁ over the line Im v = 2π/3 and the imaginary axis down to −iπ), against the prefactor of Theorem 120 times N_c from the series; three points. 2. The sizes of T₂, T₃ against T₁. 3. The inequalities of Steps 5 and 6 on grids (the Clausen function against the parabola on the axis, the bounds for the exponents on the two parts of the line Im v = −π). 4. Theorem 123: N_c and the growing block B_c against κ·e^{iπc/3}·exp(−i·Cl₂/t) at arg x = 3°, 5°, 10°, 20°, 26°. 5. Corollary 13 (ii): the decaying block against the sum of its two terms. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log.txt` — complete output (about eight minutes).

A first version of part 1 compared against the integral over the line Im v = −π cut off at Re v = −12. That fails: on that line the integrand has not decayed there. The reference is the series side.

Changed on 4 Dec 2026: the Clausen test of `growing.py` uses the constant 0.0413 of the corrected Step 5 of Theorem 123 (see the note at the top of the addendum), and `run_log.txt` is regenerated; all checks pass.
