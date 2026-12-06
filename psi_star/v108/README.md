# psi_star/v108

Script of `docs/addendum-v108.md`.

- `intertwine.py` — numerical test (mpmath, 80 digits) of Observation M16: the 6 × 2 matrix m(z) of theta quotients of k = 2 (Theorems 116, 117 of v106, with the prefactors that make N⁻₂ = m·N⁻₁ + remainder) satisfies m(z)·W₁ = W₂·m(−1/z) at three points of the unit circle, and m(z + 1) = D₂·m(z)·D₁⁻¹; two controls that must fail. The last line is `as stated` or `FAILURE`.
- `run_log.txt` — complete output.
- `exact.py` — Theorem 119: the same statement as an identity of constant arrays, exactly, in the field of 140th roots of unity (elements of ℚ[x]/(x¹⁴⁰ − 1), reduced modulo the cyclotomic polynomial): 1. the powers of Q in front of the 18 terms of m vanish; 2. the 204 identities, and a control that must fail; 3. numerical checks of the two classical transformation formulas used. `run_log_exact.txt` — complete output. Needs python-flint, sympy, mpmath.
- `check_classical.py` — the two transformation formulas under Theorem 119 and the independence of the 17 series, by the second model (Claude Opus, 6 Dec 2026), own code: Poisson for θ_c mod 140 and the derived law for ϑ_a, the Gauss sum of χ₁₂ and η as a unary theta series, at three points to 40 digits, with controls (mpmath, 20 seconds). `run_log_check_classical.txt`.
