# Stress test, round 4b: the theta-weighted sums (addenda v46, v47)

Brief: `docs/psi-star-stress-test-brief-v4b.md`. Report: `docs/psi-star-stress-test-v4b.md`.

All code is new. Nothing is imported from `psi_star/v46/`, `psi_star/v47/` or any `check_*.py`; v45's coefficients are not used
(the expansion at q = −1 is fitted here, `fits.py`). The paper of Folsom–Males–Rolen–Storzer (arXiv:2305.16654) was read
from arXiv in this session; its Theorems 1.2 and 1.3 and the constants γ^± are compared in `fmrs.py`.

| file | block | what |
|---|---|---|
| `core4b.py` | – | exact integer power series (𝒪, v₁, P, θ₄; products and quotients by 1 ± q^e); direct multiple-precision sums of 𝒪 = G(1; q), G(s; q), v₁, θ₄; interpolation at Chebyshev nodes (`fit_series`) and on rays w = t·e^{iθ} (`rayfit`) |
| `ident.py` | P3 | θ₄·𝒪 = v₁(−q) − 2P; Andrews (1.8), (1.9), (1.10), (1.11), exactly to q²⁹⁹⁹⁹; the printed (1.9) with (−q²;q²)_m as a negative control; the zeros of V₁(n) |
| `fits.py` | – | β_j of G(i; e^{−ε}) = √(2/√3)·e^{iCl₂/(2ε)}·Σβ_jε^j (151 nodes, 820 digits; second fit for the error), cross-checked from 𝒪(−e^{−w}) on a ray; cached in `fits_cache.txt` |
| `conj.py` | P1 | c(n), p(n), V₁(n) exactly to n = 20 000; C(n) from the fitted β_j (optimal truncation); −2p(n) − C(n), c(n) − C(n) − (−1)ⁿV₁(n); v47's I_{k+1/2} against I_{−(k+1/2)} |
| `fmrs.py` | P2 | v₁ at q = ±i on rays: γ^±(z) with the phase (principal √(2πi/(∓z))) against Theorem 1.2 (3); the relation to round 4's constants at q = ±i; Theorem 1.3 against V₁(n) to n = 20 000; the full contribution of q = ±i and the size of what is left |
| `remainder.py` | P1 | which roots of unity carry exponentials in −2P = θ₄𝒪 − v₁(−q) (orders 3–12); the expansions at the roots of order 6 and 10; R(n) = −2p(n) − C(n) against their contributions Z₆ + Z₁₀ |
| `run_all.sh` | | runs everything in order (about 16 minutes) and writes `run_log.txt` |

No random sampling is used (every point is listed in the scripts).

Numerical notes.

- **No cancellation** in the sums at the roots of order 4, 6, 10 off the radius (largest term / sum ≤ 10¹⁹ at t = 1/6000), so 320 digits suffice there; at q = −1 on the radius G(i; e^{−ε}) cancels about 430 digits at ε = 1/2000 (820 digits used).
- **Exact exponents in the fits.** The exponent Φ of a fit must be exact at the working precision: an earlier run built Φ = i·Cl₂/18 from a 15-digit 1/18 and lost 14 digits in every coefficient (the two rays then agreed only to 10⁻¹³). Now the denominators stay integers.
- **Optimal truncation.** C(n), the contributions at q = ±i and at the roots of order 6 and 10 are asymptotic series; each is summed up to its smallest term.
- **Branches.** Fractional powers are exponentials or principal powers of quantities whose argument is checked: √(2πi/z) = √(2π)e^{iπ/4}z^{−1/2} and √(2πi/(−z)) = √(2π)e^{−iπ/4}z^{−1/2} for |arg z| < π/2.
