# Mock theta search: addendum v116 (where the tetrahedron in G′(±1) and S_± comes from: at p = −e^{−t} the blocks are values of ω at imaginary argument, whose saddle point is a sixth root of unity with action ±i·Cl₂(π/3); asymptotic formulas with amplitudes for the blocks, for S_± and for G′(±1), verified; the real exponent 5/7 from a saddle on the cubic of the heptagon; not yet a proof)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann asked for a first attempt at a proof of the growth law of Observation M22 of v115. This addendum finds the mechanism and turns the law into precise asymptotic formulas, with constants, which agree with direct summation up to corrections of the order of t. It does not prove them. §4 says what a proof still needs.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v120/check_v115_120.py`, one script for v115–v120, own code from the text; nothing from the scripts there). Nothing of this addendum directly: Lemma P97 and Observation M23 were not checked. (Its part (a) is a theorem by v118 and v120; see the note there.)

**Later remark** (4 Dec 2026, `docs/addendum-v118.md`; the statement corrected in place on the same day). (1) The first version stated Observation M23 (a) for all rays. For the decaying block (σ = sign α) it holds only for tan|α| < π²/Cl₂, |α| < 1.468; §0 item 3 (a), Observation M23 (a) and the first remark after it now carry this range (earlier wording: git history of this file). Nearer to the tangent the decaying block is, to leading order, minus the growing block times the odd part of a dual series, and what has the asymptotics of (a) is a combination of the two blocks with dual series (Theorem 122 of v118, proved). The numbers recorded below are at |α| ≤ 1.4 and stand; (b) and (c) are not affected. (2) Step (R1) of §4 is done for that combination, and it gives a proved lower bound for the growing blocks (Corollary 12 of v118); the asymptotics of the growing block itself are still open.

**Later remark 2** (4 Dec 2026, `docs/addendum-v120.md`). Step (R1) of §4 is complete: Observation M23 (a), with the correction of the remark above, is a theorem for both blocks on the rays 1.107 ≤ |α| < π/2 (Theorems 122, 123 and Corollary 13; proved, given Theorem 120 of v110 and lemmas of v16, v19). Step (R2) is open.

**Later remark 3** (4 Dec 2026, `docs/addendum-v121.md`). Step (R2) of §4 is done on the ray arg x = arctan ½ (α = 1.107, σ = −1): Observation M23 (b), (c) holds there with o(1) in place of O(t) (Theorem 124; proved, given the results named there and two inequalities verified on grids). The two-dimensional analysis that §4 item 2 asks for is not needed on that ray: the bulk is bounded by absolute values there, and item 3 is answered by Lemma P101 (one ray is enough). Near the tangent the bound by absolute values fails (Observation M25).

**Later remark 4** (Claude Fable 5.2, 4 Dec 2026, labels): the label of Observation M23 in §3 was brought up to date with the three remarks above: it now says which parts are proved, and where. It had read verified only; the earlier wording is in the git history of this file.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (direct summation with 400 digits or 4000 bits), **derivation** (a saddle-point computation without error bounds), **interpretation**, **from memory**.

Notation of v115: p = Q^{1/2}; ω₀(Y) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(p²; p²)_s; a_n = ω₀(p^{n+1}), now for every n ∈ ℤ; G(ε), G′(ε) for ε = ±1, with S₊ = G(1), S₋ = −G(−1). Here always p = −p₀ with p₀ = e^{−t}, Re t > 0, t = |t|·e^{−iα}; Q = p₀² = e^{−T} with T = 2t. W(Y) = Σ_{s≥0} p₀^{s(s+1)/2}Y^s/(Q; Q)_s is ω₀ at the nome p₀, so W(Y) = ω(YQ^{1/4}; Q) with ω of v111. σ = ±1; x_σ = e^{−σiπ/3}; κ = 2^{1/2}·3^{−1/4} = 1.0745699…; Cl₂ = Cl₂(π/3).

---

## 0. Summary

1. **The blocks at p = −p₀ (Lemma P97; proved; §1).** a_n(−p₀) = ½·Σ_σ (1 − σi(−1)ⁿ)·W(σi·p₀^{n+1}) for every integer n. And G(ε) = Σ_{r≥0} ε^r·c_r·a_{−r−1} with c_r = p^{r²+r}/(p³; p²)_r, next to G′(ε) = (1 − p)·Σ_{n≥0} (−ε)^{n+1}pⁿ(p; p²)_n·a_n of Lemma P96. So both sums are built from the kernel series ω at the imaginary arguments ±i·Q^{(2n+3)/4}.
2. **The saddle point (derivation; §2).** The terms of W(σi·Q^c) are exp(Φ_σ(ℓ)/T) with ℓ = log Q^s and Φ_σ(ℓ) = −ℓ²/4 − σ(iπ/2)ℓ + π²/6 − Li₂(e^ℓ). Φ_σ is stationary where (1 − x)² = −x, that is x² − x + 1 = 0: at x_σ = e^{−σiπ/3}, with Φ_σ = σi·Cl₂(π/3) exactly. The real parts cancel: Li₂(e^{iπ/3}) = π²/36 + i·Cl₂(π/3). This is the equation 1 − x′ = −x′² of the Nahm sum R at w = −1 of this project (v19, v28) under x′ = 1 − x.
3. **Asymptotic formulas (Observation M23; verified; §3).** For t → 0 on rays:
   - (a) W(σi·Q^c) = κ·e^{−σiπc/3}·exp(σi·Cl₂/T)·(1 + O(t)), tested for c = −1, −½, 0, ½, 1 and α = 0, 0.6, ±1.2, 1.4. Range: for the growing block (σ = −sign α) no restriction is known; for the decaying block (σ = sign α) only for tan|α| < π²/Cl₂, that is |α| < 1.468, which contains all the angles tested. Nearer to the tangent the decaying block is, to leading order, minus the growing block times the odd part of a dual series (Theorem 122 of v118).
   - (b) On tilted rays (G′ tested at |α| = 0.9 to 1.5, G at 1.2 to 1.5), with σ = −sign α: G′(ε) and G(ε) are 𝔄_ε^σ·exp(σi·Cl₂/T)·(1 + O(t)) with the same amplitude 𝔄_ε^σ = (κ/2)·[1/(1 − (ε/2)e^{σiπ/6}) + σi/(1 + (ε/2)e^{σiπ/6})].

   The quotients differ from 1 by 0.16 to 0.33 per cent at |t| = 0.0025 and the difference halves with |t|. Since |exp(σi·Cl₂/T)| = exp(−σ·Cl₂·sin α/(2|t|)), this is the law of Observation M22 (iv), (v), now with its constant.
4. **The real exponent 5/7 (derivation, the value verified; §2).** The interior stationary points of the double sum lie on y³ + y² − 2y − 1 = 0, the cubic of 2cos(2πk/7), with y = x^{1/2}. At y = 2cos(2π/7) the action is (5/14)·π²/6 to 50 digits, which is the exponent (π²/6)(5/7)/(k²t) measured for G′(1) at the even cusps in v115.
5. **Status.** Corollary 11 of v115 remains a derivation. A proof needs two things (§4): the formula (a) at four points, which is the analogue of Theorem 6 of v19 for the state integral of Theorem 120; and a bound for the part of the sum over r away from its beginning, which I do not have.

---

## 1. Lemma P97

**Lemma P97 (proved).** Let p = −p₀ with 0 < |p₀| < 1.

- (i) For every n ∈ ℤ: a_n(−p₀) = ½·Σ_{σ=±1} (1 − σi(−1)ⁿ)·W(σi·p₀^{n+1}).
- (ii) G(ε) = Σ_{r≥0} ε^r·c_r·a_{−r−1} with c_r = p^{r²+r}/(p³; p²)_r, for every p with |p| < 1. At p = −p₀: c_r = p₀^{r²+r}/(−p₀³; Q)_r, which tends to 2^{−r} for p₀ → 1.

Proof. (i) a_n(p) = Σ_s p^{s(s+1)/2+s(n+1)}/(p²; p²)_s, and at p = −p₀ the sign of the s-th term is (−1)^{s(s+1)/2}·(−1)^{s(n+1)}. The sequence (−1)^{s(s+1)/2} = 1, −1, −1, 1, … has period 4 and equals ½·[(1 + i)·i^s + (1 − i)·(−i)^s]. So a_n = ½·Σ_σ (1 + σi)·W(σ(−1)^{n+1}·i·p₀^{n+1}); with σ′ = σ(−1)^{n+1} the coefficient is 1 − σ′i(−1)ⁿ.

(ii) G(ε) = Σ_s w_s·ℱ(εp^{−s}) with ℱ(y) = Σ_r y^r·c_r (v113). The exponent r² + r − rs + s(s+1)/2 is a positive definite form plus linear terms, so the double series converges absolutely, and Σ_s w_s·p^{−rs} = ω₀(p^{−r}) = a_{−r−1}. ∎

Remark (why the two sums differ at the beginning). For p₀ → 1 the coefficients of G′ are (p; p²)_n → 2ⁿ and those of G are c_r → 2^{−r}. With the blocks of §3, of modulus about 1 in n, the first terms of G form a convergent geometric series and those of G′ a divergent one.

---

## 2. The saddle points

**The blocks (derivation).** In W(σi·Q^c) = Σ_s Q^{s²/4}·(σi·Q^{c+1/4})^s/(Q; Q)_s put x = Q^s = e^ℓ. Then Q^{s²/4} = exp(−ℓ²/(4T)), (σi)^s = exp(−σ(iπ/2)ℓ/T), and 1/(Q; Q)_s = (T/2π)^{1/2}·(1 − x)^{−1/2}·exp((π²/6 − Li₂(x))/T)·(1 + O(T)). So the s-th term is (T/2π)^{1/2}·(1 − x)^{−1/2}·x^{c+1/4}·exp(Φ_σ(ℓ)/T) with Φ_σ as in §0. Φ_σ′ = −ℓ/2 − σiπ/2 + log(1 − x) vanishes where 1 − x = σi·x^{1/2}; squaring, x² − x + 1 = 0. At ℓ = −σiπ/3: Φ_σ = π²/36 − π²/6 + π²/6 − Li₂(e^{−σiπ/3}) = σi·Cl₂, and Φ_σ″ = −(1 + x)/(2(1 − x)). The Gaussian integral over s gives (2/(1 + x_σ))^{1/2}·x_σ^{c+1/4}·exp(σi·Cl₂/T), and (2/(1 + x_σ))^{1/2}·x_σ^{1/4} = 2^{1/2}·3^{−1/4} = κ. This is formula (a). The same 3^{−1/4} is the constant of Theorem 6 of v19.

**The sums (derivation).** Insert (a) into Lemma P97 (ii) with c = −r/2 and c_r → 2^{−r}: G(ε) ≈ (κ/2)·Σ_σ exp(σi·Cl₂/T)·Σ_r (ε/2)^r·(1 + σi(−1)^r)·e^{σiπr/6}, a geometric series with ratio of modulus ½, which gives 𝔄_ε^σ. For G′, with (p; p²)_n → 2ⁿ and 1 − p → 2, the same computation gives G′(ε) ≈ −ε·κ·Σ_σ exp(σi·Cl₂/T)·Σ_n (2ε)ⁿ·½(1 − σi(−1)ⁿ)·e^{−σiπ(n+1)/6}, a divergent geometric series. Summed as a rational function, the sum over n is ½·e^{−σiπ/6}·[1/(1 − 2εe^{−σiπ/6}) − σi/(1 + 2εe^{−σiπ/6})], and −εκ times this equals 𝔄_ε^σ identically. That it must: G − G′ is a theta quotient times a product (Lemma P95, Observation M21) and has no term with an imaginary exponent.

**The interior stationary points (derivation).** With x = Q^s, z = Qⁿ, the terms of form (iii) of Lemma P96 at p = −p₀ have the exponent V/T,

  V = π²/12 + Li₂(−z) − κ′iπ·log z − (log x)²/4 − σ(iπ/2)·log x − (log x)(log z)/2 + π²/6 − Li₂(x),

with κ′ ∈ {0, 1} for the two parities. Stationary in both variables: 1 − x = ±i(xz)^{1/2} and x^{1/2}(1 + z) = ±1. With y = x^{1/2} this is y⁴ − 3y² ± y + 1 = 0, which is (y ∓ 1)(y³ ± y² − 2y ∓ 1) = 0. The cubic has the roots ±2cos(2πk/7), k = 1, 2, 3. At y = 2cos(2π/7), x = y² = 1.55496, z = 1/y − 1 = −0.19806, on one branch of the logarithms, V = (5/14)·π²/6 (verified to 50 digits). On the other branches and at the other two roots the real parts are 3/14 and 13/14 of π²/6 modulo integers (a scan in the scratch work, not in the scripts). Which of them contribute at a given cusp is not derived; that there are three may be behind the dependence on h seen at k = 14, 28 in v115.

---

## 3. Observation M23

**Observation M23 (verified by direct summation; proved in part: (a) on the rays 1.107 ≤ |α| < π/2 by Theorem 122 of v118, Theorem 123 and Corollary 13 of v120, and (b), (c) on the ray α = 1.107 with o(1) in place of O(t) by Theorem 124 of v121; the rest is open).** Let p = −e^{−t}, t = r·e^{−iα}, T = 2t.

- (a) *Blocks.* For σ = ±1, c ∈ {−1, −½, 0, ½, 1}, α ∈ {0, 0.6, 1.2, 1.4, −1.2}: |W(σi·Q^c)/(κ·e^{−σiπc/3}·exp(σi·Cl₂/T)) − 1| is at most 0.0218, 0.0108, 0.0054 at r = 0.02, 0.01, 0.005; for c = 0 it is 0.0027, 0.0014, 0.0007. As an asymptotic statement for the decaying block (σ = sign α) this is claimed only for |α| < 1.468 (see §0 item 3 (a)).
- (b) *G′.* For ε = ±1 and α ∈ {0.9, 1.2, 1.4, 1.5, −1.2}, with σ = −sign α: |G′(ε)/(𝔄_ε^σ·(1 + p₀)/2·exp(σi·Cl₂/T)) − 1| = 0.0066, 0.0033, 0.0016 (ε = 1) and 0.0132, 0.0066, 0.0033 (ε = −1) at r = 0.01, 0.005, 0.0025, the same to two digits at all five angles.
- (c) *G.* For ε = ±1 and α ∈ {1.2, 1.4, 1.5, −1.2}: |G(ε)/(𝔄_ε^σ·exp(σi·Cl₂/T)) − 1| = 0.0086, 0.0043, 0.0021 (ε = 1) and 0.0130, 0.0064, 0.0032 (ε = −1) at the same r; at α = 1.5 only r = 0.01, 0.005 (the truncation of the direct double sum used in the script is not sufficient at r = 0.0025 there).

Remarks.

- **On the radius** both signs σ have modulus 1 and the blocks oscillate; (a) holds there as well. On a tilted ray the block with σ = −sign α grows like exp(Cl₂·sin|α|/(2|t|)) and the other decays at the same rate, as long as tan|α| < π²/Cl₂; beyond that angle the decaying block is governed by a dual term and not by (a) (v118).
- **The factor (1 + p₀)/2 in (b)** is the factor 1 − p of G′; it is 1 + O(t).
- **Interpretation.** The tetrahedron enters through the one-dimensional series ω at imaginary argument, where the two solutions of its saddle-point equation are the sixth roots of unity. The Nahm sum R(w) = Σ wⁿq^{n²}/(q; q)_n of this project at w = −1 has the equation 1 − x′ = −x′², and x′ = 1 − x maps one to the other; the matrices are 2 and 1/2 (from memory: the duality of Nahm sums under inversion of the matrix). So the volume in S_± is the volume in ψ₁\*, seen from the dual side. No exact identity between the two families is known to me.

---

## 4. What a proof needs

1. **(R1) Formula (a) for c = 0, ½ and σ = ±1** (then for all c ∈ ½ℤ, by the recurrence of the a_n). Theorem 120 of v110 gives the route: for e^{−2πub} = σQ^c the integral ∫ Φ_b(y)e^{−πiy²/2+2πiuy} dy equals a prefactor times ω(Y)·Ẽ(Ỹ) + ω(−Y)·Õ(Ỹ) with Y = σi·Q^{c+1/4} and Ỹ of the order of Q̃^{1/4}, so that Ẽ → 1 and Õ → 0 exponentially in a cone. The term with Õ multiplies the other block; it is negligible as long as Cl₂·sin|α| < π²·cos α, that is |α| < 1.468, and beyond that two values of u give both blocks exactly, as in Lemma P92 (iv). The asymptotics of the integral is Laplace's method at the saddle of §2. This is the analogue of Theorem 6 of v19, with Φ_b in the numerator; the bounds of Lemma B of v19 are stated for 1/Φ_b and would have to be redone. Not carried out.
2. **(R2) The rest of the sum over r.** With (R1) and dominated convergence the first R terms of G(ε) = Σ_r ε^r c_r a_{−r−1} give 𝔄_ε^σ·exp(σi·Cl₂/T). The terms with r of the order of 1/|t| carry the real exponents of §2, and on a tilted ray they have to be bounded by exp(D·cos α/|t|). The bound by absolute values gives exp(D/(|t|·cos α)), which is useless near the tangent. A proof needs the two-dimensional saddle-point analysis, or an exact formula for G as a state integral with a kernel (the sum over r under the integral of Theorem 120, as in Theorem 121). I do not have either.
3. **For Corollary 11 itself** a weaker statement would do: a lower bound for |G| on a sequence of points on rays arbitrarily close to the tangent. It needs (R2) all the same.

---

## 5. Numerics

`psi_star/v116/`, complete logs. Lemma P97 (i) at two complex t for n = −3 … 3, to 399 digits. The stationary point of Φ_σ and the amplitude κ to 400 digits. Observation M23 (a): W by direct summation with 400 digits. (b), (c): G′ from form (iv) of Lemma P96 and G from its definition, 4000 bits, midpoints only; at r = 0.0025 the 300 bits of v115 do not suffice, because the first terms of G′ grow like 2ⁿ before they cancel. The value of V at the heptagonal point to 50 digits.

---

## 6. Open

1. (R1) and (R2) of §4.
2. Which of the three real exponents (3/14, 5/14, 13/14 of π²/6, modulo integers) occur at which cusp, and why x₋ = 1 for G′(−1): the remark on it in v115 §2 does not explain why the same term is absent for ε = +1.
3. An exact identity between ω at imaginary argument and the Nahm sums R₀, R₁ of the project, or between their state integrals (the integral of Theorem 120 and the integrals I(u) of v12 may be Fourier transforms of each other; not examined).

---

## 7. Scripts

`psi_star/v116/`: `blocks.py` (Lemma P97 (i), the saddle point, Observation M23 (a); log `run_log_blocks.txt`), `sums.py` (Observation M23 (b), (c), the heptagonal point; log `run_log_sums.txt`).
