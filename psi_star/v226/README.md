# psi_star/v226

Script for `docs/addendum-v226.md`: the dual factor at q = −1 for G(i; q) and G(−i; q) separately (Observation M93; numerical).

    python3 stokes.py > run_log.txt      # about 2.5 minutes; 3 checks; python-flint, numpy

- A: at 21 points near the positive imaginary axis (|τ| = 1/40, 1/50, 1/60; |p| from 10⁻⁴ to 0.04): G(i; q)/𝔖₊ against e₁(p) and G(−i; q)/𝔖₊ against −o₁(p); the differences are 7 to 20 times the last term of the cut series (10⁻¹⁸ to 10⁻²⁷).
- B: a least-squares fit of the coefficients of p¹..p⁷, without the candidates.
- C: the other candidates (𝒪(−p) on G(i; q); the parts of G(ip; p)) are excluded.

The functions are summed directly in ball arithmetic (up to 13 000 bits); the β_j come from the engine of `psi_star/v214/large_orders.py`.
