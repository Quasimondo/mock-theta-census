# psi_star/v226

Scripts for `docs/addendum-v226.md`: the dual factor at q = −1 (Observations M93, M94; numerical).

    python3 stokes.py > run_log.txt                # Observation M93; about 2.5 minutes; 3 checks; python-flint, numpy
    python3 borel.py > run_log_borel.txt           # Observation M94; about 4.5 minutes; 3 checks; python-flint, mpmath
    python3 integrals.py > run_log_integrals.txt   # remark 2 of section 4; a few seconds; python-flint

`stokes.py`:
- A: at 21 points near the positive imaginary axis (|τ| = 1/40, 1/50, 1/60; |p| from 10⁻⁴ to 0.04): G(i; q)/𝔖₊ against e₁(p) and G(−i; q)/𝔖₊ against −o₁(p); the differences are 7 to 20 times the last term of the cut series (10⁻¹⁸ to 10⁻²⁷).
- B: a least-squares fit of the coefficients of p¹..p⁷, without the candidates.
- C: the other candidates (𝒪(−p) on G(i; q); the parts of G(ip; p)) are excluded.

`borel.py` (K₊ = e₂G(i; q) + o₂G(−i; q), K₋ = o₁G(i; q) + e₁G(−i; q)):
- A: K₋ against the cut series 𝔖₋ at 12 points (|p| up to 0.082): equal to half the last term (7·10⁻²⁰, 3·10⁻²⁴), while K₋ is 10⁻¹⁸ to 10⁻²² times its two terms; the alternative A₁(p)𝒪(−p)·𝔖₋ is off by |p|².
- B: K₊ and K₋ against Padé–Borel sums of the two series (approximants from 81, 101, 111 exact coefficients; Laplace rays at 35°, 45°, 55°) at 9 points with |τ| = 0.1 to 0.3, arg τ = 60° to 87°.
- C: the order p⁰ of the second exponential at arg τ = 30°, 45°; the determinant e₁e₂ − o₁o₂ = 1.

`integrals.py`: the three integral formulas for G(i; q), K₊, K₋ at one point.

The functions are summed directly in ball arithmetic (up to 13 000 bits); the β_j come from the engine of `psi_star/v214/large_orders.py`.
- `check_v226.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v226.txt`.
