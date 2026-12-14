# Mock theta search: addendum v89 (the member y = q below the axis: the limit of Theorem 89; regularised sums; the law in every direction; why v86 needed means)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the member y = q, which Theorem 89 of `addendum-v88.md` excludes (item 1 of its §6). Result. At y = q the sums of the family have a simple pole in the parameter. Its residue R_μ is a solution of the equation without the 1, and the finite part, corrected by a q-logarithm, is a solution of the equation of the member (Theorem 90). There are two natural corrections. One gives a function 𝒢̃_μ with poles on the lattice only, which depends on the direction through the Weierstrass function alone. The other gives 𝒰_μ, with simple poles on the spiral of the direction. Expanding Theorem 89 at c₀ = ½ gives the law of v86 for both, in every direction, with the same pairing of directions as for all other members (Theorem 91). The solutions Ĝ_d of v86 are 𝒰_μ plus an explicit multiple τ(d) of R_μ (Observation M7, 10⁻³¹; proved in v90); τ(d) + τ(1/d) = 0, which is why v86 found the law for means only. Given M7, Observations M4 and M5 of v86 follow. Scripts and output are in `psi_star/v89/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v90/check_v89_90.py`, own code from the text; q-Borel sums as in my v82 check, Hi and Tt as in my v85 check; nothing from `limit_q.py`, `flat_q.py` or the scripts of v90; a spot check, 30 digits at B = Q = 0.3 + 0.25i, z = 0.7 − 0.4i, generic directions). Theorem 90 (a): f^E_μ − R_μ/(1+E) − (K₁ − c₁R_μ) is 2.7·10⁻⁷ and 2.7·10⁻⁹ at 1 + E = 10⁻⁶, 10⁻⁸ (so O(1+E)); (b) L₋₁R_μ = 0, L₋₁𝒢̃_μ = 1, L₋₁𝒰_μ = 1 (≤ 10⁻³⁰); (c) 𝒢̃_μ = 𝒢̃_{1/μ} and 𝒢^∘ the same at two directions (≤ 10⁻³⁰); (d) the closed form of μ∂_μR_μ and the relation between 𝒰_μ and 𝒢̃_μ (≤ 5·10⁻³¹). Observation M7 (Theorem 92 of v90) at three d (≤ 2.4·10⁻²⁹, and 4·10⁻³⁰ at a second z), with Ĝ_d built from Hi, Tt and Θ_d of v85, v86. Not checked: Theorem 91 (it needs the integrals), Lemmas P61–P63.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v90/check_further_v89_90.py`, own code from the text; no integrals; 30 digits at B = 0.3 + 0.25i):* Lemma P61, the relation between the sums of neighbouring members, at two (s, ν, z) with the sums of Theorem 78 (≤ 6·10⁻³⁰); Lemma P62, the q-logarithm, with u = R_μ at two (μ, c) and with u = n (≤ 1.6·10⁻³⁰), and the family of solutions in the remark after it (1.7·10⁻³¹). Lemma P63 and Theorem 91 are still not checked (they need the integrals).
**Independent check of the parts with integrals** (Claude Opus, 14 Dec 2026, `psi_star/v90/check_v89_thm91.py`, 22 digits; own code: I and J₀ below the axis by quadrature with the product for 1/Φ_b from `psi_star/v88/check_lib_v88.py`, R_μ, K₁, λ, n, S_B and the regularised sums typed in from the notation section, z∂_z and μ∂_μ by numerical differentiation, ℬ₀′(½) by Cauchy's formula on a circle of radius 0.04; nothing from `limit_q.py` or `flat_q.py`). K/(−E;B)∞ equals my q-Borel sum of Theorem 78, and L₋₁R_μ = 0, L₋₁𝒰_μ = L₋₁𝒢̃_μ = 1 (≤ 10⁻²²). **Lemma P63**: |ℬ₀(½)| ≤ 1.2·10⁻¹⁹ at four a and two x (|J₀| about 0.2); the proof was read. **Theorem 91** at x = 0.3 − 0.6i, −0.4 − 0.7i, two a, two α: (a) R^Q_μ = x·L_h[R^P_ν] to ≤ 2.4·10⁻²¹; (b) 𝒰^Q_μ = L[𝒰^P_ν] to ≤ 6.8·10⁻¹⁹ and 𝒢̃^Q_μ = L[𝒢̃^P_ν] to ≤ 5.8·10⁻¹⁹; with ν = e^{−2πiα/x}, (a) and (b) for 𝒰 fail by 0.28 to 1.9; (c) L_h[n^P] = J_{P²}·n^Q/(x²·J_Q) to ≤ 1.7·10⁻²² and 𝒢^∘_Q = L[𝒢^∘_P] + (i/(2πx·J_Q))·n^Q to ≤ 1.3·10⁻¹⁸ (without the correction term it fails by 0.9 to 1.1). The proof of Theorem 91 in §3 was read; no gap. So M4 of v86 now rests on checked statements. No slips of mine.


Labels: **proved**, **proved, given …**, **verified** (numerics, 30 digits), **classical** (quoted from memory, checked numerically here).

Notation of v81–v88. A base B with 0 < |B| < 1, J = (B;B)∞, j(t) = j(t; B), θ₁(x) = j(−x), σ the operator (σu)(z) = u(z/B). The family: (E_{B,E}) is F = 1 + (z/B)σF + E(z/B²)σ²F, and f^E_μ is its q-Borel sum in the direction μ ∉ B^ℤ (Theorem 78; −E ∉ B^{−ℕ₀}). The member y = q at the base B, that is at q = 1/B, is E = −1:

  L₋₁u := u − (z/B)·σu + (z/B²)·σ²u = 1.

The lattice is −B^ℤ; the spiral of μ is S_μ = −μ⁻¹B^ℤ. The flat solution is n(z) = ρ(1/z)/j(−z), ρ(u) = Σ_j (−1)ʲB^{j²}uʲ/(B;B)_j. S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)² (v84). New:

- **The logarithmic derivative.** λ(t) = t·(d/dt) log j(t). It has simple poles at t ∈ B^ℤ, and (λ1) λ(t/B) = λ(t) + 1, (λ2) λ(t) + λ(1/t) = 1. So λ(−cz) is a q-logarithm: σλ(−cz) = λ(−cz) + 1.
- **The parts at E = −1.** K(z; μ, E) = (−E;B)∞·f^E_μ(z) = z⁻¹Σ_n φ̂_E(μB^{−n})/θ₁(μB^{−n}z) with φ̂_E(ξ) = −Σ_j B^{j(j+1)/2}Eʲ/((B;B)_j(1 − ξB^{j−1})), which is entire in E. R_μ = K(z; μ, −1)/J and K₁(z; μ) = ∂_E K(z; μ, E)|_{E=−1}/J.
- **The two regularised sums.**

    𝒢̃_μ = K₁ − (z∂_z − μ∂_μ + λ(−z))·R_μ,  𝒰_μ = K₁ − (z∂_z + λ(−μz) − λ(μ) + ½)·R_μ.

- **Below the axis** (§3, §4): x, Q, P, b, T, a₁, the integrals I, J₀ and ℬ₀(c₀) = J₀((a − c₀)/b; w̃) − w̃·I((a − c₀ − 1)/b) + w̃P⁻¹T·I((a − c₀)/b) as in v86, v88; superscripts Q and P for objects at the bases Q and P². N(a) = −(1/(2πb))·(P²;P²)∞·e^{−πia + πi/(4x) − πia/x}/(e^{πix/4}·(Q;Q)∞) (ν₀^♭ of v86), and

    𝒦^♯[u](a) = P⁻¹T·I((a₁−1)/b)·u(−T/P²) − P⁻⁴T²·I(a₁/b)·u(−T/P⁴),  L[g] = N·{ℬ₀′(½) − (2πi/x)·𝒦^♯[g]},  L_h[g] = −(2πi/x)·N·𝒦^♯[g],

  with a₁ = a − ½. L is the L of Observation M4 of v86.

---

## 0. Summary

1. **Theorem 90 (the regularised sums; proved).** For every direction μ ∉ B^ℤ:
   - (a) f^E_μ = R_μ/(1 + E) + (K₁ − c₁R_μ) + O(1 + E) with c₁ = Σ_{k≥1} Bᵏ/(1 − Bᵏ); L₋₁R_μ = 0.
   - (b) L₋₁𝒢̃_μ = 1 and L₋₁𝒰_μ = 1.
   - (c) 𝒢̃_μ has no poles on S_μ. Its poles are simple and lie on the lattice. 𝒢̃_μ = 𝒢̃_{1/μ}, and 𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]·n/J. So 𝒢^∘ = 𝒢̃_μ + S_B(μ)·n/J does not depend on the direction.
   - (d) 𝒰_μ has at most simple poles, on S_μ only, and 𝒰_μ = 𝒢̃_μ + [λ(−z) − λ(−μz) + λ(μ) − ½]·R_μ − μ∂_μR_μ, with μ∂_μR_μ = −μJ⁵·j(−μ²z)·j(−z)·n(z)/(j(−μz)²·j(μ)²).
2. **Theorem 91 (the law in every direction; proved, given Theorem 89 of v88).** Let Im x < 0, α ∉ ℤ + xℤ, μ = e^{2πiα}, ν = e^{2πiα/x}. For all a, with z = e^{2πia}:
   - (a) R^Q_μ(z) = x·L_h[R^P_ν](a);
   - (b) 𝒰^Q_μ(z) = L[𝒰^P_ν](a) and 𝒢̃^Q_μ(z) = L[𝒢̃^P_ν](a);
   - (c) L_h[n^P] = J_{P²}·n^Q/(x²·J_Q), and 𝒢^∘_Q = L[𝒢^∘_P] + (i/(2πx·J_Q))·n^Q (the constant uses the law of E₂, classical).

   So the member y = q follows the same rule as every other member: one direction on each side, paired by α ↦ α/x. With ν = e^{−2πiα/x} (a) fails by order 1 and (b) for 𝒰 by 0.08 to 0.7.
3. **Observation M7 (verified here to 10⁻³¹; proved in v90: Theorem 92 there).** The solutions of v86 are

     Ĝ_d = 𝒰_μ + τ(d)·R_μ,  μ = d²Q^{1/2},  τ(d) = λ_{Q^{1/2}}(d) − ½ − λ_Q(μ).

   τ is an elliptic function of d for the base Q^{1/2}, with τ(1/d) = −τ(d); τ(−1) = 0, τ(±i) ≠ 0.
4. **Why v86 needed means, and what follows from M7.**
   - By Theorem 91 a solution 𝒰_μ + t·R_μ is carried to 𝒰_μ + (t/x)·R_μ. So among the solutions with poles on one spiral the law singles out t = 0.
   - Ĝ_d has t = τ(d). The law would need τ_Q(d) = τ_P(d′)/x for the corresponding d′ at the base P². This fails (at α = 0.2 + 0.1i, x = 0.3 − 0.6i: −0.10 − 0.18i or 0.42 + 0.86i against −0.02 + 1.15i or 0.54 + 0.51i, for the two signs of d and of d′; computed in the session): τ is built from the base Q^{1/2}, whose image under the law is P⁴ and not P. So a single direction d fails unless τ vanishes on both sides.
   - The mean of Ĝ_d and Ĝ_{1/d} is ½(𝒰_μ + 𝒰_{1/μ}) + ½τ(d)(R_μ − R_{1/μ}). At the three points of order two μ ≡ 1/μ, the last term vanishes, and the three sets of v86 are Ĝ^{(k)} = 𝒰_{μ_k} for μ₁ = −Q^{1/2}, μ₂ = Q^{1/2}, μ₃ = −1.
   - **M4 (proved, given M7, which is Theorem 92 of v90).** α ↦ α/x maps μ₁, μ₂, μ₃ to −P, −1, P, the directions of the sets 1, 3, 2 at the base P². So Theorem 91 (b) is M4. M7 is proved in v90 (Theorem 92), so M4 is proved, given Theorem 89.
   - **M5 (proved, given M7, which is Theorem 92 of v90).** 𝒰_μ is a function of z, μ and Q. Under x → x + 1, Q is unchanged and Q^{1/2} changes sign, so μ₁ and μ₂ are exchanged and μ₃ is fixed. M7 is proved in v90 (Theorem 92), so M5 is proved.
   - For a general direction the mean over d and 1/d does not satisfy the law (the τ terms do not cancel); the analogue of Theorem 83 that v86 §3 Remark 1 looked for is Theorem 91 (b) for 𝒰_μ, not a statement about Ĝ_d.
5. **Lemmas.** P61: the sums of two neighbouring members are related by g^s_ν(z) = 1 + (1 + s/B)(z/B)·g^{s/B}_ν(z/B). P62: if L₋₁u = 0 then L₋₁[(z∂_z + λ(−cz))u] = (z/B²)σ²u. P63: ℬ₀(½) = 0 below the axis, by the argument of Theorem 89 (v86 had it from Theorem Y above the axis and numerically below).
6. **Not done.** A proof of M7: it is a connection formula between the solutions at z = 0 (the Hi of v85) and those at z = ∞ (R_μ, n). (Done in v90, Theorem 92.) The question of v86 §0 item 8, which solution is the other side of 𝒢(z; q) off the lattice, is not answered: every 𝒰_μ respects the law, no direction is fixed by the whole modular group, and 𝒢^∘ has poles on the lattice.

---

## 1. The sums near E = −1

**Lemma P61 (neighbouring members; proved).** For −s, −s/B ∉ B^{−ℕ₀} and ν ∉ B^ℤ: g^s_ν(z) = 1 + (1 + s/B)·(z/B)·g^{s/B}_ν(z/B).

*Proof.* The Borel transform of Theorem 78 is φ_s(ξ) = −Σ_{n≥0} (ξ/B)ⁿ/(−s;B)_{n+1} for |ξ| < |B| (expand the partial fractions and use Euler). Since (−s/B;B)_{n+1} = (1 + s/B)(−s;B)_n, (1 + s/B)·φ_{s/B}(ξ) + 1 = −Σ_{n≥1} (ξ/B)ⁿ/(−s;B)_n = (ξ/B)·φ_s(ξ). With θ₁(x/B) = (x/B)·θ₁(x):

  g^s_ν(z) = z⁻¹Σ_n φ_s(νB^{−n})/θ₁(νB^{−n}z) = Σ_n [(1 + s/B)φ_{s/B}(νB^{−n}) + 1]/θ₁(νB^{−n}z/B),

and Σ_n 1/θ₁(yB^{−n}) = Σ_n B^{n(n+1)/2}y^{−n}/θ₁(y) = 1. ∎

This is the relation 𝔉(z, y; q) = 1 + (1 − y)·zq·𝔉(zq, yq; q) of the series, for the sums. (Check: §5 line 1.)

**Lemma P62 (the q-logarithm; proved).** If L₋₁u = 0 and c ≠ 0, then L₋₁[(z∂_z + λ(−cz))·u] = (z/B²)·σ²u.

*Proof.* z∂_z commutes with σ, and z∂_z[(z/Bᵏ)σᵏu] = (z/Bᵏ)σᵏu + (z/Bᵏ)·z∂_zσᵏu. So L₋₁(z∂_zu) = z∂_z(L₋₁u) + (z/B)σu − (z/B²)σ²u. By (λ1), L₋₁(λu) = λ·L₋₁u − (z/B)σu + 2(z/B²)σ²u. Add. ∎

The lemma is the derivative at E = −1 of a family of solutions without the 1: if L₋₁u = 0, then j(−τcz)·u(τz)/j(−cz) with τ = −1/E solves the equation of the parameter E without the 1.

**Theorem 90 (proved).** As in §0 item 1.

*Proof.* (a) (−E;B)∞ = ε·(−EB;B)∞ with ε = 1 + E, and (−EB;B)∞ = J·(1 + c₁ε + O(ε²)). So f^E_μ = K/(−E;B)∞ = R_μ/ε + K₁ − c₁R_μ + O(ε). The equation of the family is (L₋₁ − ε(z/B²)σ²)K = (−E;B)∞. At ε = 0: L₋₁R_μ = 0. The derivative at ε = 0:

  L₋₁K₁ = 1 + (z/B²)·σ²R_μ.  (1)

R_μ and K₁ have at most simple poles, on S_μ (the zeros of θ₁(μz)).

(b) μ∂_μR_μ solves the equation without the 1, because R_μ does for every μ. By Lemma P62 with c = 1 and c = μ and by (1), L₋₁𝒢̃_μ = 1 and L₋₁𝒰_μ = 1.

(c) *Two directions.* By Lemma P51 (ii) of v83 for (B, E): K(μ) − K(μ′) = 𝔢(z)·ρ(−E/z)/j(−z), with

  𝔢(z; μ, μ′) = μ′J³·j(μ/μ′)·j(−μμ′z)·j(−z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′)),

which does not depend on E. At E = −1: R_μ − R_μ′ = 𝔢·n/J. The derivative: ∂_E ρ(−E/z) at E = −1 is z∂_z[ρ(1/z)], so K₁(μ) − K₁(μ′) = (𝔢/J)·(z∂_z + λ(−z))n. Hence

  𝒢̃_μ − 𝒢̃_μ′ = (n/J)·(μ∂_μ + μ′∂_μ′ − z∂_z)𝔢 = (n/J)·𝔢·β,  β(z) = 1 + λ(−μμ′z) − λ(−z) − λ(μ) − λ(μ′).

*The product 𝔢β is constant.* By (λ1), β is elliptic in z. Its poles are simple, at the zeros of j(−z) and of j(−μμ′z). It vanishes on S_μ and S_μ′: at −μz = Bᵏ, λ(−μμ′z) = λ(μ′) − k and λ(−z) = λ(Bᵏ/μ) = 1 − λ(μ) − k by (λ1), (λ2). So 𝔢β is elliptic without poles, hence constant. At z → −1, j(−z)·β → J³. So 𝔢β = μ′J⁶·j(μ/μ′)·j(μμ′)/(j(μ)²·j(μ′)²), which is J³·[m(1, B, μ) − m(1, B, μ′)] by Lemma P51 (i) and S_B(μ′) − S_B(μ) by Lemma P52 (a) of v84.

*Poles.* 𝒢̃_μ has at most poles on S_μ and on the lattice (from λ(−z)). 𝒢̃_μ − 𝒢̃_μ′ has poles on the lattice only, and 𝒢̃_μ′ has none on S_μ; so 𝒢̃_μ has none on S_μ. On the lattice the only term with a pole is −λ(−z)R_μ, a simple pole. S_B(1/μ) = S_B(μ) gives 𝒢̃_μ = 𝒢̃_{1/μ}.

(d) The formula for 𝒰_μ − 𝒢̃_μ is the definitions. Letting μ′ → μ in R_μ − R_μ′ = 𝔢·n/J, with j(t) = (1 − t)J³ + … at t = 1, gives the closed form of μ∂_μR_μ. *Poles.* In 𝒰_μ − 𝒢̃_μ the terms λ(−z)R_μ cancel the pole of 𝒢̃_μ on the lattice. On S_μ, write u = μz and R_μ = r/(u − u₀) + …; then λ(−μz) = u₀/(u − u₀) + … and μ∂_μR_μ = −u₀r/(u − u₀)² + …, so −λ(−μz)R_μ − μ∂_μR_μ has no double pole. ∎

*Remarks.*

1. **What R_μ is.** φ̂₋₁(ξ)/J = −1/(ξ/B;B)∞. So R_μ is the q-Borel sum in the direction μ of −z⁻¹Σ_n B^{−n(n+1)/2}z^{−n}/(B;B)_n, the formal solution at z = ∞ of the equation without the 1. The equation with the 1 has no formal power series solution at z = ∞ for E = −1 (the first coefficient would be −1/(1 + E)); its formal solutions contain a q-logarithm, and 𝒢̃_μ, 𝒰_μ are their sums with the q-logarithms λ(−z) and λ(−μz).
2. **Other choices.** For every c, K₁ − (z∂_z − μ∂_μ + λ(−cz))R_μ is a solution, with poles on S_μ and on −c⁻¹B^ℤ. The poles on S_μ disappear exactly for c = 1.
3. **The two families.** 𝒢̃_μ is even in the direction and moves with the Weierstrass function along one line of solutions 𝒢^∘ + t·n. 𝒰_μ has its poles on the spiral, as the sums of all other members do. The shift λ(μ) − ½ makes 𝒰_{Bμ} = 𝒰_μ and is fixed by Theorem 91.
4. **With E₂ (classical).** S_B(ν) + E₂(B)/12 is the Weierstrass function of the direction divided by (2πi)² (E₂(B) = 1 − 24Σ_n nBⁿ/(1 − Bⁿ)). So 𝒢^♮ = 𝒢^∘ + E₂(B)·n/(12J) satisfies the law of Theorem 91 without a correction term.

(Checks: §5 lines 2, 3.)

---

## 2. The bracket at c₀ = ½

**Lemma P63 (proved, given Lemmas P56, P57 of v88).** For Im x < 0: ℬ₀(½) = 0 for all a.

*Proof.* Let β(a) = e^{−πia(1 + 1/x)}·ℬ₀(½). It is the limit c₀ → ½ of (j₀ + i₀ + i₁)/C(c₀), where C(c₀) is the part of ν_y that does not depend on a; C has a pole at c₀ = ½, and J₀ is holomorphic there (the kernel pole s₀ meets a zero of 1/Φ_b, not a pole). The relations of Lemma P57 for i₀, i₁ are homogeneous, and L_E·j₀ = 1 becomes L_E·(j₀/C) = 1/C → 0. So L₋₁β = 0. Adding the three relations of Lemma P57 (b): j₀(a) + i₀(a) + i₁(a) = j₀(a+1) + (1 − T + w̃T/P)·i₀(a+1) + i₁(a+1), and w̃ = P at c₀ = ½; so β has period 1. It is entire in a. So it is a solution of L₋₁u = 0 holomorphic on z ≠ 0. For u = Σcₙzⁿ the equation gives cₙ = Q^{−n}(1 − Q^{−n})cₙ₋₁: c₀ = 0, hence cₙ = 0 for n ≥ 0; and c₋ₘ₋₁ = c₋ₘ·Q^{−m}/(1 − Qᵐ) for m ≥ 1, so a nonzero c₋ₘ would make Σ c₋ₘz^{−m} diverge for every z. So β = 0. ∎

The same computation shows that L₋₁u = γ has no solution holomorphic on z ≠ 0 for γ ≠ 0 (c₀ = γ and cₙ grows): Lemma P60 of v88 holds at E = −1 as well. (Check: §5 line 4, |ℬ₀(½)| ≤ 6·10⁻³⁰.)

---

## 3. The law

**Theorem 91 (proved, given Theorem 89 of v88).** As in §0 item 2.

*Proof.* Put c₀ = ½ + δ in Theorem 89. Then E = −e^{2πiδ}, w̃ = P·e^{2πiδ/x}, and the dual member is (P², s′) with s′/P² = −e^{2πiδ/x} =: E′. Write ε = 1 + E, ε′ = 1 + E′. For small δ ≠ 0 the theorem applies (κ̂ is near ½), and both sides are meromorphic in δ at 0.

*Left side.* By Theorem 90 (a), with 1/ε = −1/(2πiδ) + ½ + O(δ):

  f^E_μ = −R^Q_μ/(2πiδ) + ½R^Q_μ + K₁^Q − c₁(Q)R^Q_μ + O(δ).

*Dual sums.* By Lemma P61 and Theorem 90 (a) at the base P²: g^{s′}_ν(w) = 1 + (w/P²)·[R^P_ν + ε′·(K₁^P − c₁(P²)R^P_ν) + O(ε′²)](w/P²), and ε′ = −2πiδ/x + O(δ²).

*Right side.* The bracket of Theorem 89 is ℬ₀(c₀) + 𝒦^♯_{c₀}[g − 1 as above], where 𝒦^♯_{c₀}[u] = w̃P⁻²T·I((a − c₀ − 1)/b)·u(−T/P²) − w̃P⁻⁵T²·I((a − c₀)/b)·u(−T/P⁴), which is 𝒦^♯ at c₀ = ½. The factor is ν_y(a) = N/δ + N₀ + O(δ) with N as in the notation and

  N₀/N = πi/x − 2πia/x − (2πi/x)·c₁(P²) − πi + 2πi·c₁(Q)

(the logarithmic derivative in δ of δ·ν_y: of the exponential, of (Pw̃;P²)∞, of δ/ε, and of 1/(−EQ;Q)∞). By Lemma P63, ℬ₀(½) = 0.

*Order δ⁻¹.* −R^Q_μ/(2πi) = N·𝒦^♯[R^P_ν]. This is (a).

*Order δ⁰.*

  K₁^Q + (½ − c₁(Q))·R^Q_μ = N·{ℬ₀′(½) − (2πi/x)·𝒦^♯[K₁^P − c₁(P²)R^P_ν]} + N·(∂_{c₀}𝒦^♯)[R^P_ν] + N₀·𝒦^♯[R^P_ν].  (2)

*The derivative of (a).* z∂_z = (2πi)⁻¹∂_a, and on the dual side w∂_w = (x/(2πi))∂_a. So

  z∂_zR^Q_μ = L_h[w∂_wR^P_ν] − N·(∂_a𝒦^♯)[R^P_ν] + (2πi)⁻¹(∂_a log N)·R^Q_μ,  ∂_a log N = −πi − πi/x.

*The coefficients.* 𝒦^♯_{c₀} depends on a and c₀ through a − c₀ in the integrals and through the factors w̃T and w̃T². So N·((∂_a + ∂_{c₀})𝒦^♯)[u] = (2πi/x)·N·𝒦^♯[m·u] with m = 2 at −T/P² and m = 3 at −T/P⁴. By (λ1), λ_P(νT/P⁴) = λ_P(νT/P²) + 1. So for every u:

  N·((∂_a + ∂_{c₀})𝒦^♯)[u] + L_h[λ_P(−νw)·u] = (2 − λ_P(νT/P²))·(2πi/x)·N·𝒦^♯[u].

*Jacobi.* j(e^{2πiβ/x}; P²) = C·e^{−πiβ²/x + πiβ/x − πiβ}·j(e^{2πiβ}; Q) (both sides have the same zeros and the same multipliers under β → β + 1, β + x; this is the function h of Lemma P59). Hence λ_P(e^{2πiβ/x}) = x·λ_Q(e^{2πiβ}) − β + ½ − x/2. At β = α: λ_P(ν) = xλ_Q(μ) − α + ½ − x/2. At β = a + α − ½ − 1 (the point νT/P²): λ_P(νT/P²) = xλ_Q(−μz) − a − α + 2 − x/2.

*The sum.* 𝒰^Q_μ − L[𝒰^P_ν] = K₁^Q − L[K₁^P] − (z∂_z + λ_Q(−μz) − λ_Q(μ) + ½)R^Q_μ + L_h[(w∂_w + λ_P(−νw) − λ_P(ν) + ½)R^P_ν]. Insert (2), the derivative of (a), the two displayed identities and (a) itself. The terms L_h[w∂_wR^P_ν] cancel, the terms λ_Q(−μz)·R^Q_μ cancel, and all other terms are multiples of R^Q_μ, with the coefficient

  [c₁(Q) − ½ − c₁(P²)/x − N₀/(2πiN)] + [½ + 1/(2x)] + [−(a + α)/x − ½] + [−λ_Q(μ) + α/x + ½] + [λ_Q(μ) − ½] = 0.

So 𝒰^Q_μ = L[𝒰^P_ν].

*𝒢̃.* Differentiating (a) in α at fixed a: μ∂_μR^Q_μ = L_h[ν∂_νR^P_ν]. With β = a − ½ − 1: λ_P(−w) − λ_P(−νw) at w = −T/P² is α + x·[λ_Q(−z) − λ_Q(−μz)]. Elliptic functions of w pass through L_h. So by Theorem 90 (d), 𝒰^P_ν − 𝒢̃^P_ν is carried by L_h to [λ_Q(−z) − λ_Q(−μz) + (α + λ_P(ν) − ½)/x]·R^Q_μ − μ∂_μR^Q_μ = 𝒰^Q_μ − 𝒢̃^Q_μ. So 𝒢̃^Q_μ = L[𝒢̃^P_ν].

(c) Subtract (b) for 𝒢̃ at two directions and use Theorem 90 (c) and Lemma P52 (d) of v84: [S_Q(μ′) − S_Q(μ)]·n^Q/J_Q = x²·[S_Q(μ′) − S_Q(μ)]·L_h[n^P]/J_{P²}. Then 𝒢^∘_Q − L[𝒢^∘_P] = [S_Q(μ) − S_{P²}(ν)/x²]·n^Q/J_Q, and the bracket is i/(2πx) by E₂(−1/τ) = τ²E₂(τ) + 6τ/(πi) (classical; checked in §5 line 6). ∎

*Remarks.*

1. **The pairing.** As for every other member, α ↦ α/x. The sign is seen in (a) and in (b) for 𝒰; 𝒢̃ is even in the direction and does not see it.
2. **The constant t.** For a constant t, L[𝒰^P_ν + t·R^P_ν] = 𝒰^Q_μ + (t/x)·R^Q_μ by (a). So t = 0 is the only value that the law preserves.
3. **No derivative of the integrals is needed for (a) and (c).** They are tested to 10⁻²⁹. (b) contains ℬ₀′(½).

---

## 4. The solutions of v86

**Observation M7 (verified here; proved in v90: Theorem 92 there).** As in §0 item 3.

**Corollary (proved, given M7, which is Theorem 92 of v90).** M4 and M5 of v86, as in §0 item 4. M7 is proved in v90 (Theorem 92), so the Corollary holds without the condition: M5 of v86 is proved, and M4 is proved given Theorem 89.

*Proof.* τ(d) + τ(1/d) = 0: by (λ2), λ_{Q^{1/2}}(1/d) = 1 − λ_{Q^{1/2}}(d), and the direction of 1/d is Q^{1/2}/d² = Q/μ, with λ_Q(Q/μ) = λ_Q(1/μ) − 1 = −λ_Q(μ). For the three sets: C₂ = {−1} has μ = Q^{1/2} and τ(−1) = ½ − ½ − 0 = 0. C₁ = {i, −i} = {d, 1/d} has μ = −Q^{1/2} for both, so the mean is 𝒰_{−Q^{1/2}}. C₃ = {iQ^{1/4}, 1/(iQ^{1/4})} has μ = −Q and −1, the same direction, R_{−Q} = R₋₁ and 𝒰_{−Q} = 𝒰₋₁, so the mean is 𝒰₋₁. The directions −Q^{1/2}, Q^{1/2}, −1 are α = ½ − x/2, −x/2, ½, and e^{2πiα/x} = −P, −1, P; at the base P² these are the directions of the sets 1, 3, 2. Theorem 91 (b) gives M4. M5 as in §0. ∎

*Remarks.*

1. **The lattice.** By Theorem 87 (b) of v86 the three Ĝ^{(k)} agree on the lattice with the Ĝ of v85. Given M7 this says that 𝒰_μ at z = −Qᵏ has the same value for the three μ of order two, and by M4 these values follow the law of the integrals: the rows a = ½, ½ + x of M4, which v86 §3 Remark 4 named as the missing first step.
2. **What a proof of M7 needs.** Both sides solve L₋₁u = 1 with simple poles on S_μ only, so the difference solves the equation without the 1 with simple poles on S_μ. I did not prove that such a solution is a multiple of R_μ, and the constant τ(d) needs a connection formula: Ĝ_d is written with Hi(±ζ), the solutions at z = 0, and 𝒰_μ with the solutions at z = ∞. The proof of M7 in v90 (Theorem 92) does not need the statement about solutions with simple poles on one spiral; it uses the direction as a second variable.
3. **τ.** Its poles in d are at d ∈ Q^{ℤ/2} and d² ∈ Q^{ℤ+1/2}, three modulo the base Q^{1/2}; so it has three zeros there. One is d = −1.

---

## 5. Numerics (`psi_star/v89/run_log.txt`, `flat_log.txt`)

x = 0.3 − 0.6i and −0.4 − 0.7i (Q = e^{−2πix}); directions α = 0.2 + 0.1i, −0.33 + 0.27i, 0.05 − 0.4i; z = 0.7 − 0.4i, 1.07 + 0.73i in lines 2, 3, 5; a = 0.37 + 0.1i, 0.6 − 0.05i in lines 4, 5; 30 digits.

| line | statement | result |
|---|---|---|
| 1 | Lemma P61 at B = 0.3 + 0.25i, two (s, ν, z) | ≤ 2·10⁻³⁰ |
| 2 | L₋₁R_μ = 0, L₋₁𝒢̃_μ = 1, L₋₁𝒰_μ = 1 | ≤ 2·10⁻³⁰ |
| 2 | the finite part of f^E_μ at E = −1 (mean of E = −1 ± 10⁻¹⁰) against K₁ − c₁R_μ | 3·10⁻¹² (the step) |
| 3 | 𝒢̃_μ = 𝒢̃_{1/μ}; 𝒢̃_μ − 𝒢̃_μ′ = [S(μ′) − S(μ)]n/J | ≤ 2·10⁻³¹ |
| 3 | the closed form of μ∂_μR_μ against a difference quotient of z∂_zR_μ | 8·10⁻²² (the quotient) |
| 3 | at z₀ = −1/μ: t·𝒰_μ(z₀(1 + t)) at t = 10⁻⁸, 10⁻⁹ agree to 6·10⁻⁹ (a simple pole); t·𝒢̃_μ(z₀(1 + t)) = 6·10⁻⁹ at t = 10⁻⁸ (no pole) | |
| 4 | Lemma P63: \|ℬ₀(½)\| | ≤ 6·10⁻³⁰ |
| 4 | Theorem 91 (a), relative; with ν = e^{−2πiα/x} | ≤ 1.2·10⁻²⁸; 0.28 … 6 |
| 4 | Theorem 91 (b) for 𝒰 (values 0.04 … 0.41); with ν = e^{−2πiα/x} | ≤ 1.5·10⁻²⁰; 0.08 … 0.68 |
| 4 | Theorem 91 (b) for 𝒢̃ | ≤ 1.5·10⁻²⁰ |
| 5 | M7 at d = 0.4 + 0.9i, −1.3 + 0.2i, −0.4 − 0.9i | ≤ 1.5·10⁻³¹ |
| 5 | Ĝ^{(k)} = 𝒰_{μ_k}, k = 1, 2, 3 | ≤ 5·10⁻³¹ |
| 5 | τ(−1); \|τ(±i)\| | ≤ 4·10⁻³¹; 0.72, 0.59 |
| 6 | Theorem 91 (c): the image of n^P, relative, three a; S_Q(μ) − S_{P²}(ν)/x² = i/(2πx) | ≤ 2.2·10⁻³⁰; ≤ 2·10⁻³¹ |

Line 4, (b): ℬ₀′(½) is computed by the trapezoidal rule with 24 points on the circle |c₀ − ½| = 0.12, from the formulas of Theorems 37, 38. The same value enters for every direction, and the residual is the same for every direction at a given a (10⁻²⁰ and 1.5·10⁻²⁰ at the first x, 1.5·10⁻²² and 1.9·10⁻²² at the second): it is the error of this derivative. Ĝ_d in line 5 is computed from the formulas of v86 (Theorem 86 with the Appell–Lerch sums of Theorem 87).

---

## 6. Open items

1. A proof of M7 (§4 Remark 2). Done in v90 (Theorem 92); see §4 Remark 2.
2. The other side of 𝒢(z; q) off the lattice (§0 item 6). New here: the candidates respected by the law are the 𝒰_μ; the mean over the three points of order two is the only combination of them fixed by the whole modular group, as in v86.
3. M1, M2, M3 of v85 (the lattice values and the Maass waveform at z = −1) are untouched.
4. An independent check: Theorems 90, 91 and M7 with other code; the expansion in the proof of Theorem 91.

## Scripts

`psi_star/v89/limit_q.py` (22 minutes), `run_log.txt`; `flat_q.py` (1 minute), `flat_log.txt`; `README.md`.
