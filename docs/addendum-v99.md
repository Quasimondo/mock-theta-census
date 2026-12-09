# Mock theta search: addendum v99 (all k: the Maass forms of Bringmann, Lovejoy and Rolen for F₁(k, ℓ) and F₃(k, ℓ) lie in one vector of k(k+1) Maass forms for the full modular group, with an explicit matrix; the two halves of every component agree at every root of unity)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the first step towards general k, ℓ (open item of v96 to v98). What v95, v97 and v98 did for k = 1 needs, on the side of the Maass forms, only Zwegers' transformation formula. For every k it gives a vector of k(k+1) forms that the modular group maps to itself, with the matrix W_k = (4/√(pp′))·cos(παα′/2p)·cos(πββ′/2p′), p = 2k + 3, p′ = 2k + 1. So Lemma P71 applies, and for every k and ℓ the negative coefficients of the forms with positive halves F₁(k, ℓ; q) and F₃(k, ℓ; q) have, at every root of unity, the limits −F₁(k, ℓ; 1/ζ) and +F₃(k, ℓ; 1/ζ). No state integrals are used, and no q-hypergeometric form of the negative halves is found here; that is the open question of the paper for k ≥ 2. Scripts and output are in `psi_star/v99/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v103/check_v98_103.py`, one script for v98–v103, own code from the text; nothing from the scripts of v98–v103). Theorem 108 for k = 2: the six K₀-series of Lemma P79 (iii) from my own enumeration of the lattice, 30 digits: |U(−1/τ) − W₂U(τ)| ≤ 6·10⁻³¹ at two τ (|U| = 1.8), W₂² = 1 to 3·10⁻³¹; with weight 1 instead of ½ on the boundary the relation fails by 1.1. Not checked: Theorem 109, Corollary 6 for k ≥ 2.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v99/check_further_v99.py`, own code; F₁, F₃ and H_n from (1.1)–(1.4) of the paper as in my full reading (`psi_star/literature/check_blr_full.py`), with the Gaussian binomials by the q-Pascal rule so that the formal series at a root of unity can be expanded; the cone sums 𝒩⁺, 𝒩⁻ as exact integer series to Q⁶⁰⁰⁰⁰; 40 digits):* Corollary 6 and Theorem 109 in the two columns (2k + 1, β) and (1, β), for k = 2 at ζ = 1 and −1 and for k = 3 at ζ = 1, every ℓ (14 cases). With f(s) the formal series of 𝒩⁺ (= F₁, resp. −F₃, by Corollary 9 of v105) at q = ζ⁻¹e^s: f(0) equals the finite sum F₁(k, ℓ; ζ⁻¹), resp. −F₃(k, ℓ; ζ⁻¹); the negative side 𝒩⁻(ζe^{−s}) minus −f(s) truncated at s^K falls with K = 0, 2, 4, 6 as an asymptotic expansion does (k = 2, ζ = 1: 1.3·10⁻², 3.8·10⁻⁵, 3.6·10⁻⁷, 7·10⁻⁹ on s ∈ [0.003, 0.006]); and the positive side from inside, 𝒩⁺(ζ⁻¹e^{−t}), has the same series f(−t) (the expansion that §2 Remark 1 says still needs a tail bound for k ≥ 2), with residuals of the same size. So in these columns the two expansions agree to the order tested, which is Theorem 109 there, and the limits are those of Corollary 6. Not tested: the other k(k − 1) components, other roots of unity, and the proof of Theorem 109 beyond reading it. A slip of my own: my first run took s up to 0.025, where the asymptotic series (coefficients 1, 3, 38.5, 736, 18849, … for k = 3) is no longer useful at order 4, and the residuals stopped falling; at s ≤ 0.006 they fall as they should.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics, or exact power series to the stated order), **literature (read)** (Bringmann, Lovejoy, Rolen, arXiv:1603.01783v3), **literature (quoted there)** (Zwegers' theorem as quoted in its Section 2.3; see v95 §1), **from memory**.

Notation. k ≥ 1, p = 2k + 3, p′ = 2k + 1, M = 2k + 2 (the M of the paper), A = diag(p, −p′), Q(r) = (p·r₁² − p′·r₂²)/2, B(r, s) = p·r₁s₁ − p′·r₂s₂, b = (1/(2p), 1/(2p′)). 𝒜_k is the set of pairs (α, β) of odd integers with 1 ≤ α ≤ 2k + 1, 1 ≤ β ≤ 2k − 1; it has k(k+1) elements. For (α, β) ∈ 𝒜_k: a = (α/(2p), β/(2p′)), and for r = a + (n, ν): X = 2pn + α, Y = 2p′ν + β, so Q(r) = X²/(8p) − Y²/(8p′). F_j(k, ℓ; q) and H_n(k, ℓ; b; q) as in (1.1), (1.4) of the paper. Otherwise as in v95, v97, v98.

---

## 0. Summary

1. **Lemma P79 (proved from the definitions quoted in v95 §1).** For every a ∈ ℚ² put û_a = e(−(a₁ − a₂)/2)·Φ̂_{a,b}. Then û_{a+λ} = (−1)^{λ₁+λ₂}û_a (λ ∈ ℤ²), û is even in a₁ and in a₂, and û_a = 0 if a₁ or a₂ is in ½ + ℤ. For (α, β) ∈ 𝒜_k the function u_{α,β} = û_a is the K₀-series with the coefficients (−1)^{n+ν}·w(r): w = 1 for p′|X| > p|Y| (where Q > 0), w = 1, ½ for |X| <, = |Y| (where Q < 0), w = 0 otherwise.
2. **Theorem 108 (proved, given Zwegers' theorem as quoted and the paper's criterion for Φ̂ = Φ; verified for k = 2, 3 from the series).** The u_{α,β}, (α, β) ∈ 𝒜_k, are Maass forms of eigenvalue ¼, and the vector U_k = (u_{α,β}) satisfies

     U_k(τ + 1) = D_k·U_k(τ),  D_k = diag(e(α²/(8p) − β²/(8p′))),
     U_k(−1/τ) = W_k·U_k(τ),  W_k[(α,β),(α′,β′)] = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)),

   and W_k² = 1. For k = 1 this is Theorem 98 of v95 (W₁ = N).
3. **Theorem 109 (proved, given Theorem 108 and Lemma P71 of v94).** For every component, the series of positive coefficients from above and minus the series of negative coefficients from below have the same complete asymptotic expansion at every rational point.
4. **Corollary 6 (proved, given Theorem 109, Proposition 3.2 of the paper for the positive halves, and the radial limits of F_j(k, ℓ; q); verified for k = 2).** Let N_a^−(Q) = Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|} be the series of negative coefficients. For 1 ≤ ℓ ≤ k and every root of unity ζ, as Q → ζ non-tangentially:

     Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; ζ⁻¹)  for (α, β) = (2k + 1, 2k − 2ℓ + 1),
     Q^{Q(a)}·N_a^−(Q) → +F₃(k, ℓ; ζ⁻¹)  for (α, β) = (1, 2k − 2ℓ + 1).

   So for all k, ℓ: the negative half is, at the roots of unity, minus (for F₃: plus) the positive half at 1/q. For k = 1 this is Theorem 104 of v97.
5. **What is not done.** A q-hypergeometric form of N_a^− for k ≥ 2 (v101 found one for k = 2, 3, not proved; see §5 item 1); the k(k − 1) components that are not F₁ or F₃ (α ≠ 1, 2k + 1); F₂ and F₄, which contain σ and σ\* (there a − b is not in A⁻¹ℤ², and the orbit is larger).

---

## 1. Lemma P79

**Lemma P79 (proved from the definitions quoted in v95 §1).** For the quadratic form above, c_ℓ as in the paper (t₂ = −t₁ > 0):

- (i) c₁^⊥ = (1, −1), c₂^⊥ = (1, 1); ρ_A(r) = 1, 0 for |r₁| >, < |r₂|; ρ_A^⊥(r) = 1, ½, 0 for |p·r₁| <, =, > |p′·r₂|; e(B(r, b)) = (−1)^{n+ν}·e((a₁ − a₂)/2) for r = a + (n, ν).
- (ii) For all a ∈ ℚ²: û_{a+λ} = (−1)^{λ₁+λ₂}·û_a for λ ∈ ℤ²; û_{−a} = û_a; û_{a*} = û_a. Hence û is even in each of a₁, a₂, and û_a = 0 if a₁ ∈ ½ + ℤ or a₂ ∈ ½ + ℤ.
- (iii) For (α, β) ∈ 𝒜_k, if Φ̂_{a,b} = Φ_{a,b}: u_{α,β}(τ) = √v·Σ_{n,ν} w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u) with w as in §0 item 1; all Q(r) lie in Q(a) + ℤ, Q(a) = α²/(8p) − β²/(8p′), and are not 0; the series converges absolutely, the coefficient of e(mu) is O(√|m|), and u_{α,β} decays exponentially for v → ∞.

*Proof.* (i) As in Lemma P74 (i) of v95, with B(r, c₁^⊥)·B(r, c₂^⊥) = p²r₁² − p′²r₂², B(r, c₁)B(r, c₂) = pp′·(r₂² − r₁²), and B(r, b) = (r₁ − r₂)/2. (ii) Φ̂_{a+λ,b} = Φ̂_{a,b}; Φ̂_{a,b+μ} = e(B(a, μ))Φ̂_{a,b} for μ ∈ A⁻¹ℤ² = (ℤ/p) × (ℤ/p′); Φ̂_{−a,−b} = Φ̂_{a,b}; Φ̂_{a*,b*} = Φ̂_{a,b} (all four from (2.7) of the paper, v95 §2 Remark). With −b = b − (1/p, 1/p′) and b* = b − (1/p, 0): Φ̂_{−a,b} = e(−(a₁ − a₂))Φ̂_{a,b} and Φ̂_{a*,b} = e(−a₁)Φ̂_{a,b}, which give the two reflections; an even function with û_{a+(1,0)} = −û_a vanishes at a₁ = ½. (iii) Q(r) − Q(a) = [n(α + pn) − ν(β + p′ν)]/2, and both products are even because α, β, p, p′ are odd. Q does not vanish on rational points other than 0, because pp′ = M² − 1 is not a square. On the cone |r₁| > |r₂|, Q(r) ≥ r₁²; on |p·r₁| ≤ |p′·r₂|, −Q(r) ≥ c·r₂² with c = p′(p − p′)/(2p) > 0. So there are O(√m) lattice points with |Q(r)| = m. ∎

---

## 2. Theorem 108: the vector

**Theorem 108 (proved, given the formula (S) and the decomposition of Zwegers as quoted in v95 §1, and the paper's criterion for Φ̂ = Φ, its second theorem).** For every k ≥ 1:

- (a) Φ̂_{a,b} = Φ_{a,b} for every (α, β) ∈ 𝒜_k. So the u_{α,β} are the series of Lemma P79 (iii).
- (b) U_k(τ + 1) = D_k·U_k(τ) and U_k(−1/τ) = W_k·U_k(τ), with D_k, W_k as in §0 item 2.
- (c) W_k is symmetric and W_k² = 1.

*Proof.* (a) Theorem 1.2 of the paper (second alternative) asks for γ_M·a ≡ a*, γ_M·a* ≡ a, γ_M·b ≡ b*, γ_M·b* ≡ b modulo ℤ², with B(a, μ) ∈ ℤ for the shifts μ in the second argument, where γ_M = [M, M−1; M+1, M]. For a = (α/(2p), β/(2p′)): p·a₁ = α/2, p′·a₂ = β/2, so γ_M·a = ((p − 1)a₁ + β/2, α/2 + (p′ + 1)a₂) = a* + ((α + β)/2)·(1, 1), and (α + β)/2 is an integer. The same computation with −α gives γ_M·a* = a + ((β − α)/2)·(1, 1), and b is the case α = β = 1: γ_M·b = b* + (1, 1), γ_M·b* = b. B(a, (1, 1)) = (α − β)/2 and B(a*, (1, 1)) = −(α + β)/2 are integers. Also a ≠ 0 and a₁ ± a₂ ∉ ℤ (|a₁ ± a₂| < 1, and α·p′ = ∓β·p is impossible for 0 < α < p). So the theorem applies. (The paper verifies the conditions for α = 2k + 1 and α = 1; the computation is the same for every odd α.)

(b) T is Lemma P79 (iii). For S: in (S), −det A = pp′, and the sum runs over a′ = −b + (j/p, l/p′), that is over all a′ = (α′/(2p), β′/(2p′)) with α′ odd modulo 2p and β′ odd modulo 2p′. Since a − b = ((α − 1)/(2p), (β − 1)/(2p′)) ∈ A⁻¹ℤ²,

  Φ̂_{a′,a} = e(B(a′, a − b))·Φ̂_{a′,b} = e(B(a′, a − b) + (a′₁ − a′₂)/2)·û_{a′} = e(B(a′, a))·û_{a′},

because B(a′, b) = (a′₁ − a′₂)/2. With Φ̂_{a,b} = e(B(a, b))·û_a the prefactor of (S) cancels:

  û_a(−1/τ) = (pp′)^{−1/2}·Σ_{a′} e(B(a′, a))·û_{a′}(τ),  e(B(a′, a)) = e(αα′/(4p))·e(−ββ′/(4p′)).

By Lemma P79 (ii) the terms with α′ ≡ p or β′ ≡ p′ vanish, and the others are grouped by the representatives in 𝒜_k: for 1 ≤ α′ ≤ 2k + 1 the two classes ±α′ modulo 2p give e(αα′/(4p)) + e(−αα′/(4p)) = 2cos(παα′/(2p)) (the class 2p − α′ is −α′, with û_{a′+(1,0)} = −û_{a′} and e(α(2p − α′)/(4p)) = e(α/2)e(−αα′/(4p)) = −e(−αα′/(4p))), and likewise for β′. This is W_k.

(c) For odd α, α″ in [1, p − 2]: Σ_{α′ odd, 1 ≤ α′ ≤ p−2} cos(παα′/(2p))·cos(πα″α′/(2p)) = (p/4)·δ_{α,α″}. Indeed the left side is ½Σ[cos(πd₋α′/p) + cos(πd₊α′/p)] with d_± = (α ± α″)/2, |d_±| < p; summing e(dα′/(2p)) over all odd α′ modulo 2p gives 0 for 0 < |d| < p, hence Σ_{α′ odd, 1…p−2} cos(πdα′/p) = −(−1)^d/2, and (p − 1)/2 for d = 0. If α ≠ α″, d₊ and d₋ have different parity and the two terms cancel; if α = α″, the sum is ½[(p − 1)/2 + ½]. So each factor (2/√p)·cos(παα′/(2p)) is an involution, and so is their tensor product. ∎

*Remarks.*

1. **Tested without the quoted formula** (`family.py` part B): the K₀-series of the 6 components for k = 2 and of the 12 for k = 3, at τ and −1/τ for two τ: |U(−1/τ) − W_k·U(τ)| ≤ 1.3·10⁻¹⁶ with |u| up to 2 (the lattice data are in double precision). So (a) is confirmed too: the uncompleted series satisfy the relation.
2. **The type (from memory).** The factor (2/√p)·cos(παα′/(2p)), α = p − 2s, is up to signs the S-matrix (2/√p)·sin(2πss′/p) of the characters of the minimal model M(2, p), the Andrews–Gordon functions for the modulus p = 2k + 3, whose T-exponents are (p − 2s)²/(8p) − 1/24. So U_k transforms like the tensor product of the Andrews–Gordon vector for the modulus 2k + 3 with the conjugate of the one for 2k + 1; the two −1/24 cancel. For k = 1 the second factor is trivial and the first is the Rogers–Ramanujan pair (v95). This is what one expects for a theta series of the diagonal form p·x² − p′·y² and its Weil representation; it is recorded here because it is explicit.
3. **Item 2 of the paper's Section 4** asks about the other components of the vector-valued forms. Here they are: for the forms of F₁ and F₃ the vector has exactly the k(k+1) components u_{α,β}. F₁(k, ℓ) is α = 2k + 1 and F₃(k, ℓ) is α = 1, each with β = 2k − 2ℓ + 1 (§3). For k ≥ 2 the components with 3 ≤ α ≤ 2k − 1 have positive halves that are cone sums for which the paper gives no q-hypergeometric series.

---

## 3. Theorem 109 and Corollary 6

For (α, β) ∈ 𝒜_k let N_a^+(q) = Σ_{Q(r)>0} w(r)(−1)^{n+ν}q^{Q(r)} and N_a^−(Q) = Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|}, and F_a(x) = N_a^+(e^{2πix}) for Im x > 0, F_a(x) = −N_a^−(e^{−2πix}) for Im x < 0.

**Theorem 109 (proved, given Theorem 108 and Lemma P71 of v94).** For every k and every (α, β) ∈ 𝒜_k: at every rational point x₀ the function F_a has complete asymptotic expansions in powers of x − x₀, non-tangentially from above and from below, and they coincide. In particular the two limits exist and are equal.

*Proof.* The vector F = (F_a) is the function of Lemma P71 for U_k (s = ½, W = W_k, κ_a = Q(a); the coefficients are O(√|m|) by Lemma P79 (iii)). So Ψ = F − x⁻¹W_k·F(−1/x) is holomorphic on ℂ′, Lemmas P75 and P77 give its expansion at 0, F(x + 1) = D_k·F(x), and F(w) is exponentially small for |Im w| → ∞. The proofs of Theorem 104 (a) of v97 and Theorem 106 (a) of v98 use nothing else. ∎

**Corollary 6 (proved, given Theorem 109 and (P), (R) below).**

- (P) (literature, read: Proposition 3.2 and the proof of Theorem 1.1 of the paper; for F₃ the paper gives the power of q but not the sign; verified exactly to q¹⁶⁰ for k = 2 and in v95 for k = 1.) N_a^+(q) = q^{Q(a)}·F₁(k, ℓ; q) for (α, β) = (2k + 1, 2k − 2ℓ + 1), and N_a^+(q) = −q^{Q(a)}·F₃(k, ℓ; q) for (α, β) = (1, 2k − 2ℓ + 1).
- (R) (literature, read: stated in the proof of Theorem 1.3 of the paper; proved here for k = 1, Lemma P76; verified for k = 2.) For every root of unity ξ the radial limit of F_j(k, ℓ; q) at ξ is the finite sum F_j(k, ℓ; ξ).

Then for every root of unity ζ, as Q → ζ non-tangentially inside the disc: Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; ζ⁻¹), respectively +F₃(k, ℓ; ζ⁻¹).

*Proof.* At x₀ with ζ = e^{−2πix₀}: the limit of −N_a^−(e^{−2πix}) from below equals the limit of N_a^+(e^{2πix}) from above, which is ±e(Q(a)x₀)·F_j(k, ℓ; ζ⁻¹) by (P) and (R). ∎

*Remarks.*

1. **To all orders.** By Theorem 109 the expansions agree to all orders. That the expansion from above is the formal power series of F_j(k, ℓ; q) at the root of unity needs a bound for the tail of the series on a radius, as in Lemma P78; for k ≥ 2 the polynomials H_n grow and I have not written such a bound.
2. **What this says about the open question of the paper.** Any q-hypergeometric form of the negative coefficients of these forms must have, at every root of unity, the limit (and, with Remark 1, the expansion) of ∓F_j(k, ℓ; 1/q). For k = 1 the double sums of v92 do (Theorems 103, 106). This is a test for candidates at k ≥ 2; none is proposed here (v101 proposes one, Observation M11 there; see §5 item 1).
3. **The relation to q → 1/q**, which the paper mentions as a phenomenon observed in examples (its Section 4, item 1, with references to Li, Ngo and Rhoades), is here a theorem for the whole family of F₁ and F₃, at the roots of unity.

---

## 4. Numerics

`psi_star/v99/family.py`, about two minutes.

| | statement | result |
|---|---|---|
| A | W_k² = 1, W_k symmetric, k = 1, …, 6 (2 to 42 components); W₁ against N | 10⁻¹⁵; 0 |
| B | Theorem 108 (b) from the K₀-series, k = 2 (6 components) and k = 3 (12), τ = 0.3 + 0.9i, −0.4 + 1.1i | S: ≤ 1.3·10⁻¹⁶; T: ≤ 9·10⁻¹⁷ |
| C | (P) for k = 2, ℓ = 1, 2, exactly to q¹⁶⁰: the positive cone sums of (5, 3), (5, 1), (1, 3), (1, 1) against q^{Q(a)}F₁(2, ℓ; q), −q^{Q(a)}F₃(2, ℓ; q) | equal; F₁(2, 1; q) = 1 − q + q² + …, F₃(2, 1; q) = −q² + q⁴ − q⁶ + … |
| D | Corollary 6 and (R) for k = 2: the limits at x₀ = 0, 1/2, 1/3, 2/5 of N_a^+ from above and of −N_a^− from below against ±e(Q(a)x₀)·F_j(2, ℓ; ξ), for the four forms (Richardson in the height, double precision) | from above 4·10⁻¹⁰ … 5·10⁻⁸; from below 2·10⁻¹⁰ … 8·10⁻⁷; the finite sums have modulus 1 to 13 |

---

## 5. Open

1. A q-hypergeometric form of the negative halves for k ≥ 2 (the question of the paper). The route of v85 to v96 would need a z-family around F₁(k, ℓ; q) with an exact formula; for k ≥ 2 the terms contain the polynomials H_n, so the state integrals would be of higher rank. Tried in v100 without success: a first search at k = 2 found nothing, and the recipe that gives the double sum at k = 1 from the Bailey pair of the paper fails at k = 2. v101 then found a form for k = 2, 3 (Observation M11 there, exact to Q⁶⁰⁰, not proved): F₁(k, ℓ; 1/Q) and F₃(k, ℓ; 1/Q) with the sum over n replaced by the lattice values of the case k = 1.
2. F₂ and F₄ (M = 4k + 3), which contain σ and σ\*: there a − b ∉ A⁻¹ℤ², so (S) leads to forms with other characters, and the vector is larger; for k = 1 it must contain Cohen's form.
3. (R) and the tail bound of Remark 1 for k ≥ 2 with a proof.
4. The components with 3 ≤ α ≤ 2k − 1: do their positive halves have q-hypergeometric forms?

---

## 6. Scripts

`psi_star/v99/family.py` (parts A to D), `run_log.txt`, `README.md`.
