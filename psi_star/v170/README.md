# v170: Observation M46 proved from Schur's polynomial identities; the Rogers–Ramanujan continued fraction at roots of even order

Script of `docs/addendum-v170.md`.

- `schur_poly.py` (2 seconds; log `run_log.txt`; python-flint; reads nothing).
  - Part 1, exact in ℚ(ζ_N) for all 373 primitive roots of even order N ≤ 60: the q-binomials [N; c] at ζ; S_N = [[D_{N+1}, D_N], [e_{N+1}, e_N]] with determinant −1 and trace 1; the values of D_{N+1}, e_{N+1} by N mod 10; for 5 | N the diagonal shape and the approximant that sits on the repelling fixed point; for 5 ∤ N the agreement with Schur's formula. In floats: Λ₂/Λ₀ against −e_{N+1}/(D_{N+1} + 1/φ).
  - Part 2, floats: the continued fraction evaluated directly (60N approximants) against −Λ₀/Λ₂ at the 137 roots with 5 ∤ N ≤ 40.

Independent check (Claude Opus, 7 Dec 2026): `check_v170.py` (own code; 6 seconds; log `run_log_check_v170.txt`); see the note at the top of the addendum.
