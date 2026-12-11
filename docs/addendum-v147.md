# Mock theta search: addendum v147 (the remainder again: its dual sequence, and that of the lattice values of k = 1 themselves, is (Q)∞ times a sum with the indefinite form (r/2 + j)² − 7j²/2; and the lattice values are, up to the factor 2 and a polynomial, the q-Hermite moments of one convergent series in two variables)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v146.md`. Started from an idea of Claude Opus, passed on by Mario Klingemann: that a variation of Lovejoy's recipe for the Bailey pairs of the paper (v105 §1) might give a Bailey pair whose β is the remainder. The first two steps of a test were agreed: find the right normalisation of the dual sequence of the remainder, and guess it in closed form.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v147/check_v147.py`, own code from the text and from v103 for the lattice values; nothing from `dual.py`; about a minute). Observation M32 (a) for 12 ≤ r ≤ 81 and every J below the turn (567 cases; with 5j in place of 7j it fails), (c) for r ≡ 0 mod 6, r ≤ 78 (12 cases); (b) for 12 ≤ r ≤ 30 below Q¹³⁰, from 2u₀ = −2P₁, 2u₋₁ = −2Q·P₃ (cone sums as in v103) and the three-term relation (57 cases; ord u_{−κ} ≥ ⌊κ/2⌋ checked for κ ≤ 30). Observation M33 for κ ≤ 8 below Q²², with Θ, E, S expanded as series in s = Q^{1/2} with Laurent polynomials in z: the moments are integral power series in Q, and equal 2u_{−κ} + π_κ with π_κ from the stated recurrence (π₂, π₃, π₄ and π_κ(1) = 2^κ − 1 as printed; with Q^{κ+2}·2 in place of Q^{κ+2}(1 + Σ_m [κ; m]Qᵐ) it fails). §3 is labelled derivation and interpretation and was read, not checked; the bilinear generating function of Remark 1 of §2 was not computed.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated** (both observations read and tested independently from definitions). `Observation M32` ((a) `522` exact polynomial cases `12 ≤ r ≤ 78` + wrong-quadratic control; (b) `90` exact cases extended to `12 ≤ r ≤ 36`; (c) `r = 6m ≤ 78`); `Observation M33` direct Laurent moments of `½ Θ·E·S` vs `2 u_{−κ} + π_κ` extended to `κ ≤ 12` below `Q³²`.

Labels: **verified** (exact arithmetic, to the stated ranges; no proof), **derivation** (formal, not justified), **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v103, v105: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃, u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); c_κ the remainder (u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ; c₀ = c₁ = 0, c_{κ+2} = Q^{κ+2}c_κ + Q·c_{κ+1} − Q^{κ+2}); [A; B] the Gaussian binomial coefficient; s = Q^{1/2}. CT is the constant term in z.

---

## 0. Summary

1. **Observation M32 (verified; §1).** Take the remainder c_κ, or the lattice values u_{−κ}, as the β of a Bailey pair relative to 1 (even κ) and to Q (odd κ), and let ĉ_r, û_r be the α. Then, for both,

       α_r = 2·Q^{⌈r/2⌉−1}·(Q)∞·Σ_{j=0}^{J} (−1)ʲ·Q^{jr−(5j²+7j)/2}·(1 − Q^{2j+1})   below the term j = J + 1,

   for every J up to about r/5, where the exponents turn back. With the factor Q^{r²/4} of the limiting Bailey lemma the exponent is the indefinite form (r/2 + j)² − 7j²/2 plus linear terms. So the normalisation asked for is (Q)∞, not a finite product, and v105 §6 item 1 ("no visible form") is replaced by this.
2. **Observation M33 (verified here for κ ≤ 12 below Q³⁶; proved, given Theorem 149 of v154, which is this statement for every κ; §2).** Let S(z) = Σ_{n≥0} (Q)_n·Q^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}). Then for κ ≤ 12, below Q³⁶,

       Q^{κ/2}·CT[ ½·Θ(z)·S(z)·H_κ(z)/((sz; Q)∞(s/z; Q)∞) ] = 2·u_{−κ} + π_κ,

   with the q-Hermite polynomials H_κ(z) = Σ_m [κ; m]z^{κ−2m}, Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞, and polynomials π_κ (π_κ(1) = 2^κ − 1) given by a recurrence. For κ = 0: the negative cone sum P₁ of k = 1 is −¼·CT[Θ(z)S(z)/((sz)∞(s/z)∞)].
3. **What it suggests (interpretation; §3).** The object to aim at is the generating function of the lattice values against the q-Hermite polynomials, not the remainder alone. It was found in v148 (Observation M34; a theorem since v149, Theorem 144): −½·E(z)·(L(sz) + L(s/z)) with E(z) = 1/((sz; Q)∞(s/z; Q)∞) and L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1}, a product times the even part of a series of Lambert type; every single sum of the collapse (v143 to v146), for every k, is the constant term of a theta function against it. This is a concrete form of the idea of Claude Opus; it was not tested against Lovejoy's recipe.

---

## 1. The dual sequences

For a sequence (x_κ)_{κ≥0} of power series with ord x_κ ≥ ⌊κ/2⌋ its *dual sequence* (x̂_r)_{r≥0} is defined by

    Q^{−⌊κ/2⌋}·x_κ = Σ_{0≤r≤κ, r≡κ mod 2} x̂_r·[κ; (κ − r)/2]   (κ ≥ 0).

Dividing by (Q)_κ: for even κ = 2n this is Q^{−n}x_{2n}/(Q)_{2n} = Σ_ρ x̂_{2ρ}/((Q)_{n−ρ}(Q)_{n+ρ}), a Bailey pair relative to 1, and for odd κ one relative to Q. ĉ_{2ρ} is the γ_ρ of v105 §6 item 1. Put

    b_r(j) = jr − (5j² + 7j)/2,   A_r(J) = 2·Q^{⌈r/2⌉−1}·(Q)∞·Σ_{j=0}^{J} (−1)ʲ·Q^{b_r(j)}·(1 − Q^{2j+1}).

b_r(j) increases with j as long as j < (2r − 6)/5, and b_r(j) = b_r(j′) if j + j′ = (2r − 7)/5; r²/4 + b_r(j) = (r/2 + j)² − 7j(j + 1)/2.

**Observation M32 (verified).**

- (a) For 12 ≤ r ≤ 121 and every J with 0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1: ĉ_r ≡ A_r(J) modulo Q^{⌈r/2⌉−1+b_r(J+1)} (1331 cases).
- (b) The same for û_r, 12 ≤ r ≤ 40 (116 cases).
- (c) ĉ_r is a polynomial; for r ≡ 0 mod 6, r ≤ 120, its degree is r/2 + n(3n + 1)/2 with n = r/3 − 1 and its leading coefficient is 2(−1)^{n+1}: this is the term j = 0, with the factor −Q, at the index −n of the pentagonal series (Q)∞ = Σ (−1)ⁿQ^{n(3n−1)/2} in A_r(0).

*Remarks.* 1. Equivalently, ĉ_r/(Q^{⌈r/2⌉−1}(Q)_{r−1}), expanded in powers of t = Q^r with coefficients that are Laurent series in Q, begins like (t; Q)∞·2Σ_j (−1)ʲtʲQ^{−(5j²+7j)/2}(1 − Q^{2j+1}): its first three coefficients are 2(1 − Q), −2(Q⁻⁶ − Q⁻³ + 1) and 2(Q⁻¹⁷ − Q⁻¹² + Q⁻⁶ + Q⁻⁵ + Q⁻⁴ + Q/(1 − Q²)), the last one with a pole, which is how the factor (t; Q)∞, and with it (Q)_{r−1}(Q^r; Q)∞ = (Q)∞, was found. The full series in j does not converge (the exponents turn back at j ≈ r/5); what is verified is the part before the turn. 2. ĉ_r has about 0.3·r²/4 monomials, with coefficients of absolute value at most 6 (r ≤ 36); (c) says that the pentagonal series is cut off at an index near r/3. So ĉ_r looks like a sum of ±2Q^{b_r(j)+n(3n−1)/2} over a region of the plane of (j, n), plus a few terms with coefficient ±1 near the top; the region was not determined. 3. For û_r the terms after the turn are series, not multiples of (Q)∞; their beginnings depend on r mod 5 and look like ±Q^e·P₃ plus sparse terms (seen for 20 ≤ r ≤ 30; not in the script). This is what û_r = ĉ_r + u₀·â_r + u₋₁·b̂_r predicts, since â_r and b̂_r are monomials (v104). 4. In Σ_ρ Q^{ρ²}ĉ_{2ρ} = (Q)∞·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i} the part before the turn alone does not give the sum: each ρ contributes its error at an order of about 1.4ρ². A comparison of the sum with the cone sum 2Σ_{ρ,j} (−1)ʲQ^{ρ²+ρ−1+2jρ−(5j²+7j)/2}(1 − Q^{2j+1}) over 5j ≤ 2ρ − const fails from the first terms on (tried).

## 2. The lattice values as moments

If g(z) = Σ_r g_r z^r is symmetric in z and y_κ = CT[g(z)H_κ(z)], then y_κ = Σ_r g_r[κ; (κ − r)/2], so for x_κ = Q^{κ/2}y_κ the dual sequence is x̂₀ = g₀, x̂_r = 2g_r (r even), x̂_r = 2s·g_r (r odd). The q-Hermite polynomials are orthogonal, CT[½Θ(z)H_κ(z)H_λ(z)] = δ_{κλ}(Q)_κ (classical), and Σ_κ H_κ(z)t^κ/(Q)_κ = 1/((tz; Q)∞(t/z; Q)∞) (classical). So the dual sequence of a sequence x is read off from ½Θ(z)·Φ_x(z) with Φ_x(z) = Σ_κ H_κ(z)·Q^{−κ/2}x_κ/(Q)_κ. (For the lattice values this sum does not converge coefficientwise in s; Φ_u is then the symmetric series with CT[½Θ·Φ_u·H_κ] = Q^{−κ/2}u_{−κ} for every κ, see v148 §1.)

*Where S comes from (derivation, formal).* The recurrence of the lattice values is solved by the divergent series u(x) = Σ_n (Q)_nQ^{−n(n+1)}xⁿ at x = Q^j. Inserting x = Q^{−κ} term by term, Φ_u would be Σ_n (Q)_nQ^{−n(n+1)}/((Q^{−n}s⁻¹z)∞(Q^{−n}s⁻¹/z)∞), and (Q^{−n}s⁻¹z; Q)_{n+1}(Q^{−n}s⁻¹/z; Q)_{n+1} = Q^{−(n+1)²}(sz; Q)_{n+1}(s/z; Q)_{n+1}, so the divergent powers cancel and the n-th term becomes (Q)_nQ^{n+1}/((sz)_{n+1}(s/z)_{n+1}(sz)∞(s/z)∞). The step is not justified (the generating function of the H_κ was used outside |t| < 1), and the result is not Φ_u: it is off by a factor 2 and a polynomial.

**Observation M33 (verified here for κ ≤ 12 below Q³⁶; proved, given Theorem 149 of v154, which is this statement for every κ).** Put E(z) = 1/((sz; Q)∞(s/z; Q)∞), S(z) = Σ_{n≥0} (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}) and u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)]. Then u′_{−κ} is a power series in Q with integer coefficients and

    u′_{−κ} = 2·u_{−κ} + π_κ,   π₀ = 0, π₁ = Q, π_{κ+2} = Q^{κ+2}π_κ + Q·π_{κ+1} + Q^{κ+2}(1 + Σ_m [κ; m]Qᵐ).

π₂ = 3Q², π₃ = 5Q³ + 2Q⁴, π₄ = 7Q⁴ + 3Q⁵ + 5Q⁶; π_κ(1) = 2^κ − 1. In particular CT[½ΘES] = 2u₀ = −2P₁ and s·CT[½ΘES·(z + z⁻¹)] = 2u₋₁ + Q = −2Q·P₃ + Q.

*Remarks.* 1. Σ_m [κ; m]Qᵐ = Q^{κ/2}H_κ(s⁻¹), so the source of the recurrence of the π_κ has a product as generating function (the Mehler formula for the Rogers–Szegő polynomials, classical; v148 §4). The generating function Π(z) = Σ_κ H_κ(z)Q^{−κ/2}π_κ/(Q)_κ of the π_κ themselves is not a product; it was computed in v148 (Observation M34 (b); Corollary 29 of v154): Π(z) = E(z)·(S(z) + L(sz) + L(s/z)) with L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1}. 2. u′_{−κ} satisfies the recurrence of the lattice values with Q^{κ+2}(Σ_m [κ; m]Qᵐ − 1) in place of −Q^{κ+2}. 3. The coefficients of P₁, P₃ are half-integers and those of 2u_{−κ} are integers; the factor 2 is the natural normalisation here.

## 3. What this suggests

1. **For the idea of Claude Opus (interpretation).** A Bailey pair with the remainder alone as β has a polynomial α that is a cut-off piece of an indefinite theta series (M32 (a), (c)); the pair with the lattice values as β has an α that is such a series (M32 (b)). The second is the better target. Its α has the shape that Lovejoy's recipe produces (a sum over j with an indefinite form), with one more factor (Q)∞. Whether a variation of the recipe gives it was not tested; Lovejoy's lemmas were not coded.
2. **A function of z (derivation, given Observation M33, which is Theorem 149 of v154).** Φ_u(z) = ½·(E(z)S(z) − Π(z)), Π the generating function of the π_κ; by v148 (Observation M34; Theorem 144 of v149) this is −½·E(z)·(L(sz) + L(s/z)). For every k and every row r, 𝔑_{r,ρ} = Σ_κ Q^{(κ²−2κ−(ρ−r)²)/4}X̃_κ(r, ρ)u_{−κ}/(Q)_κ, and Q^{κ²/4}X̃_κ(r, ρ) is a combination, with coefficients that do not depend on κ, of the Q^{d²/4}[κ; (κ − d)/2] = Q^{d²/4}CT[z^{−d}H_κ(z)]. So 𝔑_{r,ρ} = CT[ϑ_{r,ρ}(z)·Φ_u(z)] with a difference ϑ_{r,ρ} of two theta series in z, and the conjecture (Observation M30) becomes a statement about constant terms of theta functions against E(z)·(L(sz) + L(s/z)) (v148). Identities of this kind are usually proved by partial fractions. Not done.

## 4. Numerics

`psi_star/v147/dual.py` (python-flint, 11 seconds).

| Group | What | Range |
| --- | --- | --- |
| 1 | M32 (a), (c): ĉ_r from the polynomials c_κ, against A_r(J) | 12 ≤ r ≤ 121, all J: 1331 cases |
| 2 | M32 (b): û_r from the lattice values (cone sums and the three-term relation) | 12 ≤ r ≤ 40, below Q²⁵⁰: 116 cases |
| 3 | M33: Θ·E·S as a Laurent series in z with coefficients in ℤ[[s]], its moments, 2u_{−κ} + π_κ | κ ≤ 12, below Q³⁶ (powers z^{±40}, order s²⁴⁰) |

## 5. Open

1. Π(z), and then Φ_u(z), in closed form: found in v148 (Observation M34), proved in v149 (Theorem 144, for Φ_u) and v154 (Corollary 29, for Π). A proof of Observation M33: done in v154 (Theorem 149); the moments are Q^κ·Σ_l (Q)_lQ^{l+1}H_{κ+l}(1) in closed form, and for κ = 0 the identity with the cone sum P₁ is Lemma P80 of v102 in another form.
2. The constant terms of §3 item 2 for k = 2: do they give (★) of v104? (Open; v148 §7 item 4.)
3. The region of (j, n) in Observation M32 (c), that is ĉ_r exactly. (A fit with linear bounds failed, v148 §6 Remark 1; for the lattice values the dual sequence is given exactly, as a double sum, by Corollary 24 of v148, given Observation M34.)
4. Lovejoy's recipe (v105 §1) against the α of Observation M32 (b).

## Scripts

`psi_star/v147/dual.py` (the three groups of §4), `run_log.txt`, `README.md`.
