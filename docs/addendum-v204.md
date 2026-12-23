# Mock theta search: addendum v204 (the second family: the cone sums of v196 to v202 are the two halves of the Maass forms of Bringmann, Lovejoy and Rolen for F₂ and F₄; the step that v196 left unwritten)

Session of 10 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v203.md`. Task: before the announcement is extended to the second family, write the step named as missing in v196 §4: that 𝒩⁻ for (p, p′) = (2k + 2, 2k + 1) is the negative half of the Maass form of the paper.

**Independent check** (Claude Opus, 10 Dec 2026, `psi_star/v204/check_v204.py`, own code; H_n(k, ℓ; b; q) is the definition typed in for my `psi_star/literature/check_blr_full.py`; nothing from `maass2.py`; 25 minutes, mostly part A). The proofs of Lemma P225 (i)–(iii) and Corollary 67 were read; no gap. Tested: the positive halves (Proposition 3.2 of the paper, literature) 2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)} and F₄(k, ℓ; q) = −𝒩⁺_{(0,β)}, k ≤ 3, every ℓ, at q = 0.23 and −0.31 (to 9·10⁻²⁹); **Lemma P225** (i), (ii) exactly on the box |n|, |ν| ≤ 40 for k ≤ 6 and every pair (the cones of ρ_A, ρ_A^⊥, no lattice point on an edge, Q(r) ≠ 0, Q(r) ∈ Q(a) + 2ℤ, the sign (−1)^{n+ν}), (iii) exactly for k ≤ 8; **Observation M82** for k = 1, 2, every pair, at τ = 0.3 + 0.9i and −0.4 + 1.1i, with Φ written from the definition (2·10⁻¹⁵); §4, u_{(2,1)}(−1/(32τ)) = conj u_{(2,1)}(τ) at three τ (3·10⁻¹⁶). **Corollary 67**: its table is Lemma P225 (ii) with Corollary 63 of v200 and Theorem 214 of v202, both checked; read and consistent. My slip: in the first run the weights ½ on the edges were decided by the sign of a floating-point difference; for the cosets of (S) with second coordinate l/12 the edge |8r₁| = |6r₂| is hit exactly, the float difference was ±10⁻¹⁶, and M82 failed by 0.7. With the signs in exact arithmetic it holds. (Pitfall entry.)

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemma P225, Corollary 67, and Observation M82. **Extensions:** Lemma P225 (i)–(iii) verified in exact integer/rational arithmetic for **`k = 1..10`** (`110` pairs, box up to `|n|, |ν| ≤ 50`); BLR Prop. 3.2 positive halves verified as exact power series through **`k = 4`** (`20` exact series, plus off-axis complex `q = 0.25 e^{0.7i}` to 35 dps); **Observation M82 upgraded to 65-dps C/Arb ball arithmetic with exact integer edge detection and extended to `k = 4`** (all 2, 6, 12, and 20 components across 48, 120, 224, and 360 cosets, including small `Im τ = 0.30`: `max |lhs − rhs| ≤ 1.90·10⁻³⁰`); and `k = 1` Cohen law verified at 3 points (`Im` down to `0.0318`) to `≤ 8.43·10⁻³¹`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**, **literature** (read: arXiv:1603.01783v3), **from memory**.

Notation. The paper is Bringmann, Lovejoy, Rolen, arXiv:1603.01783. Zwegers' function Φ_{a,b}, the completed function Φ̂_{a,b}, the weights ρ_A, ρ_A^⊥, the vectors c_ℓ, and the formula (S) are as quoted in v95 §1. Throughout p = 2k + 2, p′ = 2k + 1, M = 4k + 3, A = diag(M + 1, 1 − M) = diag(2p, −2p′), so

    Q(r) = p·r₁² − p′·r₂²,        B(r, s) = 2p·r₁s₁ − 2p′·r₂s₂,        b = (1/(4p), 1/(4p′)),

and for α even in [0, 2k], β odd in [1, 2k − 1]: a = a_{α,β} = (α/(2p), β/(2p′)); for r = a + (n, ν): X = 2pn + α, Y = 2p′ν + β. These are k(k + 1) pairs. The cone sums of v196 are

    𝒩⁺_{(α,β)}(q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν}·q^{(p′X² − pY² − p′α² + pβ²)/(8pp′)},        𝒩⁻_{(α,β)}(Q) = Σ_{|X| < |Y|} (−1)^{n+ν}·Q^{(pY² − p′X² + p′α² − pβ²)/(8pp′)}.

F₂(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ(q²; q²)_n·H_n(k, ℓ; 0; q) (the average of the even and the odd partial sums) and F₄(k, ℓ; q) = 2Σ_{n≥1} (q²; q²)_{n−1}(−q)ⁿ·H_n(k, ℓ; 1; q) (with (q²; q²)_{n−1}; this is the display (1.4) of the paper, whose factor (−1)_n(q)_{n−1} is 2(q²; q²)_{n−1}. *Corrected 23 Dec 2026: an earlier version of this line called (1.4) a misprint; that was our misreading of the q-Pochhammer symbol (−1)_n as (−1)ⁿ, see `docs/errata.md` item 6*). β = 2k + 1 − 2ℓ. "rule" is the rule of v196 §4, B²_r(k, ℓ) the series of v202.

---

## 0. Summary

1. **Lemma P225 (proved from the definitions quoted in v95 §1; part (iii): given the criterion of the paper as quoted in v99 §2; §1).** For every pair (α, β) above: ρ_A(r) = 1 on p′|X| > p|Y| and 0 elsewhere, ρ_A^⊥(r) = 1 on |X| < |Y| and 0 elsewhere, no lattice point lies on an edge, and e(B(r, b)) = (−1)^{n+ν}·e(B(a, b)). So

       u_{α,β}(τ) := e(−B(a, b))·Φ_{a,b}(τ) = √v·Σ_{n,ν} w(r)·(−1)^{n+ν}·K₀(2π|Q(r)|v)·e(Q(r)u),

   and its two halves are q^{Q(a)}·𝒩⁺_{(α,β)}(q²) and 𝔔^{−Q(a)}·𝒩⁻_{(α,β)}(𝔔²), Q(a) = α²/(4p) − β²/(4p′). The conditions of the criterion of the paper for Φ̂_{a,b} = Φ_{a,b} hold for every pair (the paper verifies them for α = 2k and α = 0).
2. **Corollary 67 (proved, given Lemma P225, Proposition 3.2 of the paper and the proof of its first theorem, Corollary 63 of v200 and Theorem 214 of v202; §2).** The Maass form of the paper for F₂(k, ℓ) is a constant times u_{(2k,β)}, the one for F₄(k, ℓ) a constant times u_{(0,β)}, and

   | component | positive half | negative half |
   |---|---|---|
   | u_{(2k,β)} | 2q^{Q(a)}·F₂(k, ℓ; q²) | −2𝔔^{−Q(a)}·rule(F₂(k, ℓ))(𝔔²) |
   | u_{(0,β)} | −q^{Q(a)}·F₄(k, ℓ; q²) | 𝔔^{−Q(a)}·rule(F₄(k, ℓ))(𝔔²) |
   | u_{(2k+2−2r,β)}, 2 ≤ r ≤ k | q^{Q(a)}·𝒩⁺(q²) | −2𝔔^{−Q(a)}·[rule(B²_r(k, ℓ)) − γ̃_{r−ℓ}](𝔔²) |

   So the statements of v196 to v202 about cone sums are statements about the negative coefficients of these Maass forms.
3. **Observation M82 (verified here for k = 1, 2, 3, every component, two points τ, to 3·10⁻¹⁵; proved, given Theorem 219 of v209: Corollary 72 (a) there; §3).** Φ_{a,b}(−1/τ) equals the right side of Zwegers' formula (S) with Φ in place of Φ̂. The cosets on the right are not among the k(k + 1) pairs: the vector (u_{α,β}) is not closed under τ ↦ −1/τ, unlike the vector of the first family (Theorem 108 of v99).
4. **k = 1 (§4).** u_{(2,1)}(τ) is half of Cohen's form at 4τ (given Corollary 62 of v200 and Cohen's definition, from memory); its law under τ ↦ −1/(32τ) is verified to 5·10⁻¹⁴.

---

## 1. Lemma P225

**Lemma P225 (proved from the definitions quoted in v95 §1; part (iii): given the criterion of the paper as quoted in v99 §2).** With the notation above, for every k ≥ 1 and every pair (α, β):

- (i) c₁^⊥ and c₂^⊥ are positive multiples of (1, −1) and (1, 1). For r = a + (n, ν): ρ_A(r) = 1 if p′|X| > p|Y| and 0 otherwise; ρ_A^⊥(r) = 1 if |X| < |Y| and 0 otherwise; neither p′|X| = p|Y| nor |X| = |Y| occurs; Q(r) = (p′X² − pY²)/(4pp′) ≠ 0; e(B(r, b)) = (−1)^{n+ν}·e(B(a, b)).
- (ii) u_{α,β}(τ) := e(−B(a, b))·Φ_{a,b}(τ) = √v·Σ_{n,ν} w(r)·(−1)^{n+ν}·K₀(2π|Q(r)|v)·e(Q(r)u) with w = ρ_A + ρ_A^⊥. All Q(r) lie in Q(a) + 2ℤ, Q(a) = α²/(4p) − β²/(4p′). The series converges absolutely, and

      Σ_{Q(r)>0} w(r)(−1)^{n+ν}·q^{Q(r)} = q^{Q(a)}·𝒩⁺_{(α,β)}(q²),        Σ_{Q(r)<0} w(r)(−1)^{n+ν}·𝔔^{|Q(r)|} = 𝔔^{−Q(a)}·𝒩⁻_{(α,β)}(𝔔²).

- (iii) With γ_M = [M, M − 1; M + 1, M] and a\* = (−a₁, a₂): γ_M·a ≡ a\*, γ_M·a\* ≡ a, γ_M·b ≡ b\*, γ_M·b\* ≡ b modulo ℤ²; B(a, (1, 1)) and B(a\*, (1, 1)) are integers; a ≠ 0 and a₁ ± a₂ ∉ ℤ. These are the conditions of Theorem 1.2 of the paper (second alternative) as quoted in v99 §2; given that theorem, Φ̂_{a,b} = Φ_{a,b}.

*Proof.* (i) B(c, c^⊥) = 0 for c = (∓(M − 1), M + 1) and c^⊥ = (1, ∓1): 2p·(∓(M − 1)) − 2p′·(M + 1)·(∓1) = ∓(2p(M − 1) − 2p′(M + 1)) = 0, because M − 1 = 2p′ and M + 1 = 2p; and Q(1, ∓1) = p − p′ = 1. B(r, c₁)·B(r, c₂) = (2p·2p′)²·(r₂² − r₁²) with the unnormalised c, so ρ_A(r) = ½(1 − sgn(r₂² − r₁²)) is 1 for |r₁| > |r₂|, that is for |X|/(2p) > |Y|/(2p′). B(r, c₁^⊥)·B(r, c₂^⊥) = (2p·r₁)² − (2p′·r₂)² = X² − Y², so ρ_A^⊥(r) = 1 for |X| < |Y|. X is even and Y is odd, so |X| ≠ |Y|. If p′|X| = p|Y|, then p divides X (p and p′ are coprime), so p divides α, hence α = 0 and X = 2pn; then 2p′|n| = |Y|, which is impossible because Y is odd. Q(r) = p·X²/(4p²) − p′·Y²/(4p′²), and it does not vanish on rational points other than 0 because pp′ lies strictly between (2k + 1)² and (2k + 2)² and is not a square. B(r, b) = 2p·r₁/(4p) − 2p′·r₂/(4p′) = (r₁ − r₂)/2 = B(a, b) + (n − ν)/2.

(ii) The first formula is the definition of Φ_{a,b} (v95 §1; t₂ > t₁) with (i). Q(r) − Q(a) = n(pn + α) − ν(p′ν + β); the first product is even because p and α are even, the second because p′ and β are odd. So the exponents are Q(a) + 2e with e = (p′X² − pY² − p′α² + pβ²)/(8pp′) an integer, which gives the two generating series. On p′|X| > p|Y|: Q(r) ≥ (p − p′)r₁² = r₁²; on |X| < |Y|: −Q(r) ≥ (p′/p)·r₂². So the number of lattice points with |Q(r)| ≤ m is O(m), and the series converges absolutely because K₀(x) = O(e^{−x}).

(iii) p·a₁ = α/2 and p′·a₂ = β/2, so γ_M·a = ((2p − 1)a₁ + 2p′a₂, 2p·a₁ + (2p′ + 1)a₂) = (α − a₁ + β, α + β + a₂) ≡ a\*; with −α in place of α, γ_M·a\* ≡ a. γ_M·b = ((2p − 1)/(4p) + ½, ½ + (2p′ + 1)/(4p′)) = (1 − 1/(4p), 1 + 1/(4p′)) ≡ b\*, and γ_M·b\* = (−(2p − 1)/(4p) + ½, −½ + (2p′ + 1)/(4p′)) = (1/(4p), 1/(4p′)) = b. B(a, (1, 1)) = α − β and B(a\*, (1, 1)) = −α − β. a₂ ≠ 0; a₁ ± a₂ = (p′α ± pβ)/(2pp′) with 0 < |p′α ± pβ| < 2pp′ (it is 0 only if p divides α, so α = 0, and then β = 0, which is excluded; and p′α + pβ ≤ p′·2k + p(2k − 1) < 2pp′). ∎

*Remark.* The quadratic form is twice that of the cone sums: the Maass forms have the two series in the variables q² and 𝔔². For k = 1 this is the factor between 2F₂(1, 1; q) = σ(q²) and Cohen's form (§4).

---

## 2. Corollary 67

**The positive halves (literature, read: Proposition 3.2 of the paper; verified here as exact power series for k ≤ 3 and every ℓ: below q¹²⁰, q⁷⁰, q⁴⁰).**

    2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)}(q),        F₄(k, ℓ; q) = −𝒩⁺_{(0,β)}(q),        β = 2k + 1 − 2ℓ.

**The forms of the paper (literature, read: the proof of Theorem 1.1 of the paper; the data were recomputed by the second instance, `check_blr_full.py` part (e)).** The Maass forms for F₂(k, ℓ) and F₄(k, ℓ) are Zwegers' functions Φ_{a,b} for M = 4k + 3 with a = (k/(2(k + 1)), β/(2(2k + 1))), respectively a = (0, β/(2(2k + 1))), and b = (1/(8(k + 1)), 1/(4(2k + 1))); the paper verifies Φ̂_{a,b} = Φ_{a,b} for them. These are a_{2k,β}, a_{0,β} and b of the notation.

**Corollary 67 (proved, given Lemma P225, Proposition 3.2 of the paper and the proof of its first theorem, Corollary 63 of v200 and Theorem 214 of v202).** For every k ≥ 1 and 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ:

- (a) The Maass form of the paper for F₂(k, ℓ) is e(B(a, b))·u_{(2k,β)}. Its positive half is 2q^{Q(a)}·F₂(k, ℓ; q²) and its negative half is 𝔔^{−Q(a)}·𝒩⁻_{(2k,β)}(𝔔²) = −2𝔔^{−Q(a)}·rule(F₂(k, ℓ))(𝔔²), with Q(a) = k²/(2k + 2) − β²/(4(2k + 1)).
- (b) The Maass form of the paper for F₄(k, ℓ) is e(B(a, b))·u_{(0,β)}. Its positive half is −q^{Q(a)}·F₄(k, ℓ; q²) and its negative half is 𝔔^{−Q(a)}·𝒩⁻_{(0,β)}(𝔔²) = 𝔔^{−Q(a)}·rule(F₄(k, ℓ))(𝔔²), with Q(a) = −β²/(4(2k + 1)).
- (c) For 2 ≤ r ≤ k the function u_{(2k+2−2r,β)} satisfies Φ̂ = Φ (Lemma P225 (iii)), and its negative half is 𝔔^{−Q(a)}·𝒩⁻_{(2k+2−2r,β)}(𝔔²) = −2𝔔^{−Q(a)}·[rule(B²_r(k, ℓ)) − γ̃_{r−ℓ}](𝔔²).

*Proof.* Lemma P225 (ii) gives the two halves of each u_{α,β} as cone sums. (a), (b): the positive cone sums are the series by Proposition 3.2, and the negative ones are the rules by Corollary 63 of v200. (c) is Theorem 214 of v202. ∎

*Remarks.*

1. **What "half" means.** As in v95 and v99: the positive half is the generating series of the coefficients of the terms with Q(r) > 0, the negative half that of the terms with Q(r) < 0, written in a second variable 𝔔. No statement about a common analytic function of q and 1/q is made here; for the first family that is Theorem 109 of v99, and its counterpart for the second family is not written (open item 2).
2. **The other components.** For k ≥ 2 the functions of (c) are Maass forms of the same kind, which the paper does not consider. For their positive halves no q-hypergeometric series is given here; the series B²_r(k, ℓ; q) diverge for |q| < 1 (v202 §5).
3. **Edges.** In the first family the negative cone has lattice points on its edge, with weight ½ (Lemma P79 of v99). Here there are none.

---

## 3. Observation M82: the law under τ ↦ −1/τ

In (S) of v95 §1, −det A = 4pp′ and A⁻¹ℤ²/ℤ² = (ℤ/2p) × (ℤ/2p′), so the right side is a sum over the 4pp′ cosets a′ = (j′/(4p), l′/(4p′)) with j′ and l′ odd, with second argument a.

**Observation M82 (verified here for k = 1, 2, 3, every pair (α, β), at τ = 0.3 + 0.9i and −0.4 + 1.1i: differences at most 3·10⁻¹⁵ with |Φ| up to 1.7; proved, given Theorem 219 of v209: Corollary 72 (a) there).**

    Φ_{a,b}(−1/τ) = (e(B(a, b))/√(4pp′))·Σ_{a′} Φ_{a′,a}(τ),

with Φ, not Φ̂, on both sides. On the right the weight ½ on the edge |p·r₁| = |p′·r₂| occurs.

*What it says.* The K₀-series of every component, also of those of Corollary 67 (c), behaves under τ ↦ −1/τ as Zwegers' theorem says for the completed functions. This is a test of Lemma P225 (iii) that does not use the criterion of the paper. The program was tested first on the first family (k = 1, 2), where the law is Theorem 108 of v99.

*What it does not say.* The cosets a′ have odd numerators over 4p and 4p′, and a_{α,β} = (2α/(4p), 2β/(4p′)) has even ones. So the k(k + 1) functions u_{α,β} are not a vector for the full modular group; they are forms for a subgroup that is not determined here. (For k = 1 see §4.) The vector for the full modular group is in v209 (Theorem 219): it has 6k(k + 1) components in three blocks, the forms u_{α,β} with every α in [0, 2k + 1], the combinations V_{j,l} − V_{j,2p′−l} of the functions Φ_{a′,0}, and their images under τ ↦ τ + 1.

---

## 4. The case k = 1

**(from memory: Cohen's definition; given Corollary 62 of v200.)** Cohen's form is φ₀(τ) = √v·Σ_{n ≡ 1 (24)} T(n)·K₀(2π|n|v/24)·e(nu/24) with q^{1/24}σ(q) = Σ_{n>0} T(n)q^{n/24} and q^{−1/24}σ\*(q) = Σ_{n<0} T(n)q^{|n|/24}. For k = 1: Q(a_{2,1}) = 1/6, 𝒩⁺_{(2,1)}(q) = 2F₂(1, 1; q) = σ(q²) (the paper, (1.5)) and 𝒩⁻_{(2,1)}(Q) = σ\*(Q²) (Corollary 62 of v200). So the two halves of u_{(2,1)} are q^{1/6}σ(q⁴) and 𝔔^{−1/6}σ\*(𝔔⁴):

    u_{(2,1)}(τ) = ½·φ₀(4τ)        (the factor ½ is √v against √(4v)).

Cohen's law φ₀(−1/(2τ)) = \overline{φ₀(τ)} (from memory) becomes u_{(2,1)}(−1/(32τ)) = \overline{u_{(2,1)}(τ)}; verified from the K₀-series at three points τ with imaginary part 0.15 to 0.2: differences at most 5·10⁻¹⁴.

Likewise the two halves of u_{(0,1)} are q^{−1/12}σ\*(−q²) and 𝔔^{1/12}σ(−𝔔²) (the paper, (1.6), and Corollary 62): the two functions of Cohen's form with the sides exchanged and the argument −q². I have not written this as a formula in φ₀.

---

## 5. Numerics

`psi_star/v204/maass2.py`, 13 checks, all pass.

| | check | result |
|---|---|---|
| A | 2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)}, F₄(k, ℓ; q) = −𝒩⁺_{(0,β)}, every ℓ | exact below q¹²⁰ (k = 1), q⁷⁰ (k = 2), q⁴⁰ (k = 3) |
| B | Lemma P225 (i) from the quoted definition, on the box \|n\|, \|ν\| ≤ 6, in rational arithmetic | k ≤ 4, every pair |
| C | (S) with Φ, first family (test of the program), k = 1, 2 | 1.6·10⁻¹⁵, 7.5·10⁻¹⁶ |
| C | Observation M82, k = 1, 2, 3 (2, 6, 12 components) | 8.3·10⁻¹⁶, 1.3·10⁻¹⁵, 2.9·10⁻¹⁵ |
| D | u_{(2,1)}(−1/(32τ)) = conjugate of u_{(2,1)}(τ), three τ | 4.6·10⁻¹⁴ |

Parts C and D are in double precision. In C the lattice sums are cut at |Q(r)| ≤ 8, where K₀ is below 10⁻¹⁸ at the points used; in D at |Q(r)| ≤ 30, where it is below 10⁻¹².

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| F₂ for k ≥ 2 as the average of two partial sums with n up to L/2 for the series below q^L | consecutive averages differed, and the comparison with 𝒩⁺ failed for k = 2, 3 | H_{n+1} − H_n is O(qⁿ) for k ≥ 2, not O(q^{2n}) as for k = 1; with n up to L the averages are stable and the comparison holds |

---

## 6. Open

1. The check by the second instance.
2. The counterpart of Theorem 109 of v99 for the second family: equal asymptotic expansions of the two halves at rational points. Done in v209 (Theorem 220), with the vector for the full modular group (Theorem 219 there).
3. The group of the forms u_{α,β}, and whether the paper states it (I cannot read the paper here; the second instance can).
4. From v203: a proof of Observation M81 (done in v205); the tilted series of F₄; the series with (q; q²)_n.

## Scripts

`psi_star/v204/maass2.py` with `run_log.txt` (13 checks, a few seconds); `psi_star/v204/README.md`.
