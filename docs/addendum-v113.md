# Mock theta search: addendum v113 (the series in Q of the correction of v111 for k = 2: a rank-two sum for the inverse of the Andrews–Gordon matrix of modulus 7; it splits into products of modulus 14 times third order mock theta functions and false theta functions, plus two remainders that are not identified)

Session of 3 Dec 2026, night (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a note by another model (ChatGPT) on v111. Its content: the two series in Q that v111 left unidentified are the values at x = ±1 of one double sum G(x; Q) with a positive definite quadratic form in the exponent; and the proposal to derive q-difference equations for G instead of guessing from coefficients. The reduction is right (Lemma P94 (i)). Carried one step: summing over one index first gives a function ℱ with a first-order recurrence whose values are third order mock theta functions, and G(±1) is then a combination of two such values with coefficients that are modular products of modulus 14 in Q, plus a remainder (Lemma P94, Observation M21). This is the pattern of k = 2 over k = 1 (rule = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*) once more, and the remainder is again the part that is not identified. No transformation law of the correction is stated; (†) of v108 is not proved.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v114/check_v113_114.py`, one script for v113, v114, own code from the text; nothing from the scripts there; exact Laurent series in p with integer coefficients). Lemma P94 (ii) at y = ±p^k, k = −6 … 6; (iv) the three values ℱ(1), ℱ(1/p), ℱ(−1/p), with ν, ψ from their definitions; (iii) for ε = ±1 with α_ε, β_ε and the recursion for c_s, exactly to p¹⁰⁰ (a second run with the negative range of the c_s down to p⁻¹⁰⁰); Observation M21, all four formulas, exactly to p²⁸⁰. Not checked: the identifications quoted from memory in the remarks.

Labels: **proved**, **verified** (exact power series to the stated order), **literature (read)**, **literature (seen in a search result)**, **from memory**.

Notation. p = Q^{1/2}. From v111: A_t = Q^{t²/2−t/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1} (the case j = 1), S₊ = Σ_{t≥1} A_t, S₋ = Σ_{t≥1} (−1)^t A_t, so that 𝒞₂(u_{1,0}) = c·[S₊·X₁(Q̃) + i·Q̃^{−1/4}S₋·χ(Q̃)] (Lemma P93). Here:

  G(x) = Σ_{r,s≥0} x^r p^{r²+r−rs+s(s+1)/2}/((p³; p²)_r (p²; p²)_s),   ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r,   w_s = p^{s(s+1)/2}/(p²; p²)_s.

Third order mock theta functions (**literature (read):** arXiv:1709.03213 and arXiv:2101.11779 for ν; arXiv:1208.1330 for ψ): ν(q) = Σ_{n≥0} q^{n²+n}/(−q; q²)_{n+1}, ψ(q) = Σ_{n≥1} q^{n²}/(q; q²)_n.

---

## 0. Summary

1. **Lemma P94 (proved).** (i) S₊ = G(1), S₋ = −G(−1), and G(ε) = Σ_s w_s·ℱ(εp^{−s}). The exponent of G in the variable Q is ½nᵀAn + linear terms with A = (1, −½; −½, ½), the inverse of (2, 2; 2, 4). (ii) ℱ(y) = (1 − p) + p(1 + yp)·ℱ(yp²). (iii) For ε = ±1:

     G(ε) = α_ε·ℱ(ε) + β_ε·ℱ(ε/p) + γ_ε,
     α_ε = Σ_l ε^l p^{l²+2l}(−εp; p²)_l/(p²; p²)_{2l},   β_ε = Σ_l ε^l p^{l²+3l+1}(−εp²; p²)_l/(p²; p²)_{2l+1},   γ_ε = Σ_s w_s·c_s,

   with Laurent polynomials c₀ = c₁ = 0, c_{s+2} = (1 − p) + (p + εp^{−s})c_s. (iv) ℱ(1) = (1 − p)·ν(−p), ℱ(1/p) = (1 − p)·(1 + 2ψ(p)), ℱ(−1/p) = 1 − p.
2. **Observation M21 (verified as power series to p²⁴⁰).**

     α₊ = (p¹⁴; p²⁸)∞ / Π_{n ≡ ±3, ±4, ±5, ±7, ±8, ±9, ±11 (mod 28)} (1 − pⁿ),
     β₊ = Q^{1/2} / [Π_{m ≢ 0, ±4 (mod 14)} (1 − Q^m) · Π_{m ≡ ±5 (mod 14)} (1 − Q^m)],
     β₋ = Σ_{j≥0} (−1)ʲ(p^{21j²+11j+1} + p^{21j²+17j+3} + p^{21j²+25j+7} + p^{21j²+31j+11}),
     ℱ(−1) = (1 − p)·Σ_{j≥0} (−1)ʲ p^{j(3j+2)}(1 + p^{2j+1}),

   and α₋(p) = α₊(−p) (this last one is proved: termwise).
3. **So**

     S₊ = (1 − p)·[α₊·ν(−p) + β₊·(1 + 2ψ(p))] + γ₊,   S₋ = −(1 − p)·[α₋·Σ_j (−1)ʲ p^{j(3j+2)}(1 + p^{2j+1}) + β₋] − γ₋.

   S₊ is (modular products of modulus 14 in Q)·(third order mock theta functions at ±Q^{1/2}) plus a remainder; S₋ is (a product)·(a false theta function) plus a false theta function plus a remainder. In 𝒞₂ the first is multiplied by the false theta function X₁(Q̃) and the second by the tenth order mock theta function χ(Q̃): mock times false and false times mock.
4. **The remainders γ_± are not identified.** They are sums of Laurent polynomials against the weights of ω, the same kind of object as the remainders 𝒞\* of k = 2. Their first coefficients are in §3.
5. **Assessment.** The two series have a recognisable structure, and it is the structure the project has met before, one level down. That is real information about what the correction is. It does not give a transformation law, because the remainders are as inaccessible here as they are in (†).

---

## 1. Lemma P94

**Lemma P94 (proved).** The statements of §0 item 1. All sums converge as formal power series in p.

*Proof.* (i) ω(Q^{3/4−t/2}; Q) = Σ_s Q^{s²/4+3s/4−ts/2}/(Q)_s. With r = t − 1 the exponent of Q in A_t is (r² + r)/2 + s²/4 + s/4 − rs/2, that is p^{r²+r−rs+s(s+1)/2}, and (Q^{3/2}; Q)_r = (p³; p²)_r, (Q)_s = (p²; p²)_s. The sign (−1)^t is −(−1)^r. The exponent is (r − s/2)² + r + s²/4 + s/2 ≥ 0 and tends to infinity with r + s. In the variable Q the quadratic part is (2r² − 2rs + s²)/4 = ½(r, s)A(r, s)ᵀ with A = (1, −½; −½, ½), and A·(2, 2; 2, 4) = 1. Summing over r first gives G(ε) = Σ_s w_s·ℱ(εp^{−s}).

(ii) (1 − p^{2r+1})/(p³; p²)_r is 1/(p³; p²)_{r−1} for r ≥ 1 and 1 − p for r = 0. So ℱ(y) − p·ℱ(yp²) = (1 − p) + Σ_{r≥1} y^r p^{r²+r}/(p³; p²)_{r−1} = (1 − p) + yp²·ℱ(yp²).

(iii) Put V_s = ℱ(εp^{−s}). By (ii) at y = εp^{−s−2}: V_{s+2} = (1 − p) + (p + εp^{−s})·V_s. Hence V_{2l} = a_l·V₀ + c_{2l} and V_{2l+1} = b_l·V₁ + c_{2l+1} with a_l = Π_{i<l} (p + εp^{−2i}) = ε^l p^{−l(l−1)}(−εp; p²)_l, b_l = Π_{i<l} (p + εp^{−2i−1}) = ε^l p^{−l²}(−εp²; p²)_l and the c_s of the statement. Multiply by w_{2l} = p^{l(2l+1)}/(p²; p²)_{2l}, resp. w_{2l+1} = p^{(2l+1)(l+1)}/(p²; p²)_{2l+1}, and sum.

(iv) ν(−p) = Σ p^{n²+n}/(p; p²)_{n+1} because n² + n is even, and (p; p²)_{n+1} = (1 − p)(p³; p²)_n. By (ii) at y = 1/p: ℱ(1/p) = (1 − p) + 2p·ℱ(p), and ℱ(p) = Σ_r p^{r²+2r}/(p³; p²)_r = (1 − p)·p⁻¹·Σ_{n≥1} p^{n²}/(p; p²)_n. By (ii) at y = −1/p the factor 1 + yp vanishes. ∎

*Remarks.*

1. **The equation in x.** The note proposed a system of q-difference equations for G(x). (ii) is the part of it in the variable that is summed first; it is inhomogeneous, with the constant 1 − p. In the other variable the corresponding equation is that of ω (Lemma P92 (i)). I have not written a closed system for G(x) at general x.
2. **A known matrix.** (2, 2; 2, 4) is the matrix of the exponent n₁² + 2n₁n₂ + 2n₂² = N₁² + N₂² of the Andrews–Gordon identities of modulus 7 (**from memory**); A is its inverse. The sum here is not a sum of Nahm's type for A: one of the two Pochhammer symbols is (Q^{3/2}; Q)_r, which is (Q; Q)_m continued to the half integers m = r + ½. Sums of a modular type moved to a half-shifted lattice are a familiar source of mock theta functions (**from memory**: Σ q^{n²}/(q; q)_n² = 1/(q; q)∞ against f(q) and ω(q) of the third order).

---

## 2. Observation M21

**Observation M21 (verified as power series to p²⁴⁰; not proved here).** The four formulas of §0 item 2.

*Remarks.*

1. **Presumably classical.** α_± and β₊ are single sums of the type of Slater's list; products of modulus 28 belong to the identities of Rogers and Selberg of modulus 7 (**from memory**, not looked up). The series Σ (−1)ʲ q^{j(3j+2)}(1 + q^{2j+1}) occurs in identities around ν (**literature (seen in a search result):** arXiv:2101.11779, (1.6)). Hecke-type double sums for exactly the two combinations ν(−q) and 1 + 2ψ(q) are the subject of arXiv:1208.1330 (**literature (seen in a search result)**: its abstract).
2. **The two moduli.** On the side of Q the coefficients have modulus 7 (products of modulus 14 in Q, the false theta series with 21j²); on the side of Q̃ the functions have modulus 5 (Rogers' series, the tenth order functions). For k = 2 the two parameters of the paper are p = 7 and p′ = 5.

---

## 3. What this says

1. **The correction at the special point.** With Lemma P93, Lemma P94 and Observation M21, for k = 2, j = 1, N = 0:

     𝒞₂ = c·{[(1 − p)(α₊ν(−p) + β₊(1 + 2ψ(p))) + γ₊]·X₁(Q̃) − i·Q̃^{−1/4}·[(1 − p)(α₋·θ^♭ + β₋) + γ₋]·χ(Q̃)},

   θ^♭ = Σ (−1)ʲp^{j(3j+2)}(1 + p^{2j+1}), p = Q^{1/2}. Apart from the remainders every factor is a modular product, a mock theta function of order three or ten, or a false theta function, and the mock ones are paired with the false ones across the two nomes.
2. **The same pattern, one level down.** For k = 2 the rule is Σ_κ (weights of ω)·u_{−κ} and splits along the three-term relation of the u_j into 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*, with theta quotients 𝒜\*, ℬ\* and remainders 𝒞\*. Here G(ε) = Σ_s (weights of ω)·ℱ(εp^{−s}) splits along the recurrence of ℱ into α·ℱ(ε) + β·ℱ(ε/p) + γ, with products α, β and remainders γ. The lattice values of k = 1 are replaced by values of third order mock theta functions.
3. **The remainders.** γ₊ = p³ − p⁴ + p⁵ + p⁷ + 2p¹⁰ + 3p¹² − 3p¹³ + 6p¹⁴ − … and γ₋ = p³ − p⁴ + p⁵ + p⁷ − 2p⁸ + 2p⁹ + 2p¹¹ − … (forty coefficients each in the run log). They depend on the choice of the two base values ℱ(ε), ℱ(ε/p); another choice changes them by a product times a Laurent polynomial. I do not know a choice that makes them recognisable.
4. **For the question of v111 §4 item 5** ("identify the series in Q; if they are modular or mock of a recognisable type, a law becomes a definite question"): the answer is in between. Their homogeneous parts are of a recognisable type. The series themselves are not, because of the remainders, and so I still cannot state a law for 𝒞₂.
5. **What I would and would not do next.** Not: the same analysis for k = 1, 3 and other j; it would give more instances of the same picture. Possibly: look for a normalisation of the remainders (a particular solution of the recurrence of (iii) other than the polynomial one) under which γ becomes a known function; the same idea could then be tried on the remainders 𝒞\* of k = 2, which is where (†) lives. Carried out in v114: the second solution is defined there (the solution of the recurrence that is a power series in 1/y); its difference to ℱ is a theta quotient, so G(ε) is modular plus one double sum G′(ε). The double sum is not identified.

---

## 4. Numerics

`psi_star/v113/qside.py`, exact power series in p to p²⁴⁰ (python-flint): the rank-two form against Σ A_t; the recurrence of ℱ at y = ±p^k, k = −1, …, 3; the decomposition (iii) for ε = ±1 with γ computed from the Laurent polynomials c_s; the four values of ℱ; the four formulas of Observation M21 and α₋(p) = α₊(−p); forty coefficients of γ_±. All hold.

---

## 5. Open

1. (†) of v108.
2. The remainders γ_± (§3 items 3, 5). The idea of §3 item 5 is carried out in v114: G(ε) is modular plus one double sum G′(ε), which is not identified.
3. Proofs or references for Observation M21.
4. Independent check of v109 to v113.

---

## 6. Scripts

`psi_star/v113/`: `qside.py` (log `run_log.txt`; about a minute); `README.md`.
