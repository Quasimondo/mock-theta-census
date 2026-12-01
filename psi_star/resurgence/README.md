# Resurgence of ψ₁\*: the Stokes series against T_min (Claude Opus, 1 Dec 2026)

**Question.** For the knots of Garoufalidis–Gu–Mariño, the Stokes constants of the asymptotic series are integers, and they equal coefficients of the 3D index ("peacock patterns"). If ψ₁\* is a T_min object (`docs/related-tmin.md`), do the Stokes series of its asymptotic series Φ₁ turn out to be T_min half-indices, dual-frame blocks or index coefficients?

**What Theorem I gives.** ψ₁\* = P·[J(1/(2b)) + I(1/(2b))·pW₃(p) − I(−1/(2b))·W(p)], with P·J the Borel sum of Φ₁ (Theorem II). The I-terms are the non-perturbative sectors. With N(ζ) = Σ ζᵏ q^{k²/4}/(q;q)ₖ, and E_e, O_e the even-n and odd-n parts of Σ p^{(n²+en)/2}/(p²;p²)ₙ:

- D(1/(2b)) = N(i)·E₁ − N(−i)·O₁
- D(−1/(2b)) = N(−i)·E₃ − N(i)·O₃

Collecting by N(±i), and taking N(±i) as single-sector objects (the S̄ and S saddles), the trivial sector couples to them through

- Σ_S̄ = (W·E₃ + pW₃·O₁)/(p;p²)∞
- Σ_S = (W·O₃ + pW₃·E₁)/(p;p²)∞

A term pᵏ sits at Borel-plane position S̄ + 2π²k or S + 2π²k (p = e^{−2π²/t}).

**Results.**

1. **Both are integer series with positive, growing coefficients.**
   - Σ_S̄ = 1 + p + p² + 3p³ + 4p⁴ + 6p⁵ + 9p⁶ + 12p⁷ + …
   - Σ_S = p + 2p² + 2p³ + 4p⁴ + 5p⁵ + 8p⁶ + 12p⁷ + …

   This is the GGM shape.
2. **They agree at high order.** The difference has small coefficients, 1, 0, −1, 1, 0, 1, 1, 0, … (5 to 9 by order 40). Relative to Σ_S̄ it is 4·10⁻⁴ at order 40 and below 10⁻⁴ from order 60.
3. **They are not T_min objects in the space tested** (`stokes_vs_tmin.py`, exact linear algebra over F_p to order 400). The test space is:
   - half-indices R(w; Q) = Σwⁿ Q^{n²}/(Q;Q)ₙ for Q = p, p² and w = ±1, ±Q, ±Q^{1/2};
   - the blocks B(e = 1, 3; ±);
   - θ₃ and θ₄ at p and p²;
   - the constant 1;
   - prefactors (p;p)^a(p²;p²)^b with a, b ∈ −2..2;
   - Laurent coefficients of degree ≤ 2.

   No relation was found for Σ_S̄, Σ_S, W or pW₃. The basis has rank 100 of 105 columns; the targets add full rank.
4. **They are not infinite products** (`stokes_products.py`). The exponents c_n in Π(1 − pⁿ)^{−c_n} are not periodic, for Σ_S̄, Σ_S and the four sign variants W·B(3,±) ± pW₃·B(1,±).

**What this means.** The structure is the one the exact formula shows: Stokes data bilinear in the family's dual series (W, pW₃) and the dual-frame blocks (E, O). It is integral and positive like the knot case. In this test it is not reducible to T_min's half-indices, so it gives no new support for the T_min picture and no evidence against it. The 3D index of T_min is a different kind of object from the half-indices, and was not part of the span.

**Not done.**

- A numerical Borel–Padé confirmation of the first Stokes constants from the exact coefficients of Φ₁ (`psi_star/v13/phi_exact.json`).
- A test of the S ↔ S̄ series against Σ_e I_Δ(e,e)u^e, the T_min index.
- A proof that N(±i) are single-sector. They are written as such above; if they are not, Σ_S̄ and Σ_S mix.

## Files

- `stokes_series.py`: exact integer series W(p), pW₃(p) and the Nahm-type F's; helpers `shift`, `mul`.
- `stokes_vs_tmin.py` and `stokes_vs_tmin_log.txt`: the span test. Run as `python3 stokes_vs_tmin.py 400 2`.
- `stokes_products.py` and `stokes_products_log.txt`: the Euler exponents, Σ_S̄ and Σ_S, and their difference.
