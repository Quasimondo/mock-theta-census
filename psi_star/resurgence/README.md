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
- A proof that N(±i) are single-sector. They are written as such above; if they are not, Σ_S̄ and Σ_S mix.

## The peacock test: the T_min index as a bilinear form in the blocks (`index_bilinear.py`)

**Reading [GGM].** Garoufalidis–Gu–Mariño, *Peacock patterns and resurgence in complex Chern–Simons theory* (arXiv:2012.00062), Conj. 3 (c) and 4, §3.1. The Stokes matrix is bilinear in a fundamental matrix W of the dual q-difference equation, S⁺ ≐ W(x⁻¹; q⁻¹)·W(x; q)ᵀ; at u = 0 for 4₁, S⁺(q) ∝ W₋₁(q)·J·W₋₁(q)ᵀ. Its *diagonal* entry is the rotated 3D index: S⁺_{σ₁σ₁}(x; q) = Ind^rot(0, x; q) (exact). In general S⁺ ≐ (Ind^rot(j − i, q^{(i+j)/2}x))_{i,j}. The cross entries (S_{σ₁σ₂} = 9q + 75q² + … for 4₁) are not the index. So the negative result above for the cross series Σ_S̄, Σ_S is what [GGM] would lead one to expect, and the test has to be made on the diagonal.

**Result (exact integer identities, verified to p¹⁵⁰).** Let W = [[E₁, O₁], [E₃, O₃]] be the dual-frame blocks of Theorem I (rows: descendants e = 1, 3; columns: the S and S̄ saddles, through N(±i)), and J = diag(1, −1). With Ind(m, u; x) = Σ_e I_Δ(e + m, e; x)uᵉ, the index of T_min, at x = p:

- E₁² − O₁² = Ind(0, −1),
- E₁E₃ − O₁O₃ = 1,
- E₃² − O₃² = p⁻¹·Ind(2, −1).

So W·J·Wᵀ = [[Ind(0, −1), 1], [1, p⁻¹Ind(2, −1)]]: a Gram matrix of the blocks whose diagonal entries are T_min indices at zero and nonzero flux, with constant off-diagonal (det W J Wᵀ = Ind(0,−1)·p⁻¹Ind(2,−1) − 1). This is the shape of [GGM] Conj. 4. Further, in the span of the ten products of E₁, O₁, E₃, O₃: Ind(0, −p) = E₁E₃ − O₁O₃ (= 1) and Ind(0, −p²) = E₃² − O₃² + E₃O₁ − E₁O₃. The fugacity is u = −1, not +1: Ind(0, +1), Ind(0, +p), Ind(0, +p²) are not in that span. (A guess, not tested: the sign is the sign twist z = −1 of ψ₁\* = F(−1).)

**What this does and does not show.** It shows that the p-side series of the exact formula of ψ₁\* are holomorphic blocks of T_min in the precise sense of [GGM]: their J-pairing reproduces T_min's 3D index. It does not yet compute a Stokes matrix of ψ₁\*: that needs the asymptotic series at the saddles S, S̄ (of N(±i)) and the identification of W with the fundamental matrix of their dual q-difference equation, then a Borel–Padé check of one entry. That is the next step. The orthogonality E₁E₃ − O₁O₃ = 1 is the analogue of [GGM] (54) and of Lemma P36 (i) of `docs/addendum-v72.md`.

## Files

- `stokes_series.py`: exact integer series W(p), pW₃(p) and the Nahm-type F's; helpers `shift`, `mul`.
- `stokes_vs_tmin.py` and `stokes_vs_tmin_log.txt`: the span test. Run as `python3 stokes_vs_tmin.py 400 2`.
- `stokes_products.py` and `stokes_products_log.txt`: the Euler exponents, Σ_S̄ and Σ_S, and their difference.
- `index_bilinear.py` and `index_bilinear_log.txt`: the T_min index against products of the blocks (needs SnapPy only through `psi_star/knot/index3d.py`'s import; about 2 minutes).
