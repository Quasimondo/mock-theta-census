# addendum v253 (the cyclic sum of Lemma P326 is a Gauss sum times two limiting cases of Baxter's cyclic sum)

Claude Fable 5.2 with Mario Klingemann, 20 Dec 2026. After reading Au-Yang–Perk (arXiv:q-alg/9609003) and McPhail-Snyder (arXiv:2611.16987) in full for the g₃ paper (`papers/g3-radial-limits/`, where this is Proposition 8.2 and Remark 8.3).

**Independent check:** not yet checked by a second instance.

Script and output: `psi_star/v253/factor.py`, `psi_star/v253/run_log.txt` (mpmath, 40 digits, m ≤ 12, every primitive root, 138 points; 6 checks, all passed).

Labels: **proved**, **literature** (taken from a paper, here with a limit taken by us), **verified** (numerical).

## 1. The factorisation

Notation of v242 §1: q₀ a primitive m-th root of unity, T_m(x₁, x₂) = Σ_{r=0}^{m−1} q₀^r (x₁; q₀)_r (q₀x₂; q₀)_r. For complex a, z with z^m(1 − a^m) = 1 put s(a; z) = Σ_{l=0}^{m−1} (a; q₀)_l z^l.

**Theorem 281 (proved).** Let (x₁, x₂) ∈ (ℂ^×)² with (1 − x₁^m)(1 − x₂^m) = 1, and let γ be any number with γ^m = 1/(1 − x₁^m). Then

  T_m(x₁, x₂) = (g/m) · s(x₁; γ) · s(q₀x₂; q₀/γ),  g = Σ_{k=0}^{m−1} u^k q₀^{−k(k−1)/2},  u = −q₀x₂/(x₁γ).

Here u^m = (−1)^{m−1} and |g|² = m.

*Proof.* (i) If z^m(1 − a^m) = 1 and a ≠ 0, then c_l = (a; q₀)_l z^l has period m (because (a; q₀)_{l+m} = (1 − a^m)(a; q₀)_l) and c_{l+1} = z(1 − aq₀^l)c_l. Summing over a period: s(a; z) = z s(a; z) − za s(a; q₀z), so s(a; q₀z) = ((z − 1)/(za)) s(a; z) and s(a; z/q₀) = (za/(z − q₀)) s(a; z).

(ii) For sequences A, B of period m: Σ_l A_l B_l = (1/m) Σ_k (Σ_l A_l q₀^{kl})(Σ_l B_l q₀^{−kl}). With A_l = (x₁; q₀)_l γ^l, B_l = (q₀x₂; q₀)_l (q₀/γ)^l (both of period m: γ^m(1 − x₁^m) = 1 and (q₀/γ)^m(1 − x₂^m) = 1) we have A_l B_l = q₀^l (x₁; q₀)_l (q₀x₂; q₀)_l, hence T_m = (1/m) Σ_k s(x₁; q₀^kγ) s(q₀x₂; q₀^{1−k}/γ).

(iii) By (i): s(x₁; q₀^kγ) = s(x₁; γ) Π_{j<k} (q₀^jγ − 1)/(q₀^jγx₁) and s(q₀x₂; q₀^{1−k}/γ) = s(q₀x₂; q₀/γ) Π_{j<k} q₀x₂/(1 − q₀^jγ) (for the second: the factor of step j is (q₀^{−j}·(q₀/γ)·q₀x₂)/(q₀^{−j}·q₀/γ − q₀) = q₀x₂/(1 − q₀^jγ)); γ^m ≠ 1 since x₁ ≠ 0. The product of the two factors of index j is −q₀x₂/(q₀^jγx₁) = u q₀^{−j}, so the k-th term is s(x₁; γ) s(q₀x₂; q₀/γ) u^k q₀^{−k(k−1)/2}.

(iv) On the curve x₂^m(1 − x₁^m) = −x₁^m, so u^m = (−1)^m x₂^m(1 − x₁^m)/x₁^m = (−1)^{m−1} = q₀^{m(m−1)/2}; so t_k = u^k q₀^{−k(k−1)/2} has period m and modulus 1, and |g|² = Σ_d u^d q₀^{−d(d−1)/2} Σ_k q₀^{−dk} = m. ∎

## 2. Relation to Baxter's summation formula

In the notation of Au-Yang–Perk (22)–(24) (ω = q₀, N = m): T_m = ₃Φ₂(ω, x₁, ωx₂; 0, 0; ω), s(a; z) = ₂Φ₁(ω, a; 0; z), and the curve is their periodicity condition (24).

**(2.1) (literature, with a limit taken here; verified).** With D_m = Π_{j=1}^{m−1} (1 − q₀^j)^j:

  s(a; z)^m = (−1)^{(m−1)(m+2)/2} q₀^{−(m−1)m(m+1)/3} D_m z^{−m(m−1)/2} Π_{j=1}^{m−1} ((1 − q₀^j z)/(1 − q₀^j a))^j.

Source: Au-Yang–Perk (32) ("Baxter's summation formula", valid up to an N-th root of unity), β → 0, N-th power, with Φ₀^N N^{N/2} = Π (1 − ω^j)^j from their (43): the factors with β give Π_j (−β/(γω^{j+1}))^{j} · (ω/β)^{N(N−1)/2}, in which β cancels. The limit was taken formally. The exact form of the case β = 0 is Theorem 1.2 of McPhail-Snyder. Verified to 10⁻²⁶ (check 3), for every primitive root, not only e^{2πi/m}.

**Corollary 114 (proved, given (2.1) and Lemma P326 (a) of v242).**

  (2.2)  g^m = (−1)^{m(m+3)/2} q₀^{2(m−1)m(m+1)/3} (m^m/D_m) u^{m(m+1)/2}.

And given (2.1), Lemma P326 (a) is equivalent to (2.2).

*Proof.* Insert (2.1) in Theorem 281 for (a, z) = (x₁, γ) and (q₀x₂, q₀/γ). The powers of z give γ^{−m(m−1)/2}(q₀/γ)^{−m(m−1)/2} = q₀^{−m(m−1)/2} = (−1)^{m−1}. Since 1 − q₀^{j+1}/γ = −(q₀^{j+1}/γ)(1 − γq₀^{−j−1}), Π_{j=1}^{m−1} (1 − q₀^jγ)^j (1 − q₀^{j+1}/γ)^j = (−1)^{m(m−1)/2} q₀^{(m−1)m(m+1)/3} γ^{−m(m−1)/2} Π_{i=0}^{m−1} (1 − γq₀^i)^{m−1} (the exponents i and m − 1 − i add up), and Π_i (1 − γq₀^i) = 1 − γ^m = −x₁^m γ^m. The denominators: Π_{j=1}^{m−1} (1 − q₀^j x₁)^j (1 − q₀^{j+1}x₂)^j = Π_{i=0}^{m−1} (1 − x₁q₀^i)^i (1 − x₂q₀^{i+1})^{i+1} / (1 − x₂^m), and 1 − x₂^m = γ^m. Together:

  T_m^m · Π_{i=0}^{m−1} (1 − x₁q₀^i)^i (1 − x₂q₀^{i+1})^{i+1} = (g^m/m^m) D_m² (−1)^{m(m−1)/2} q₀^{−(m−1)m(m+1)/3} x₁^{m(m−1)} γ^{m(m+1)/2}.

Lemma P326 (a) says that the left side is (−1)^{m(m+1)/2} q₀^{m(m+1)(2m+1)/6} D_m x₁^{m(m−3)/2} x₂^{m(m+1)/2}. Dividing, with x₂/(x₁γ) = −u/q₀, gives (2.2). ∎

(2.2) is the m-th power of a quadratic Gauss sum; a direct proof is not given here (**verified** to 10⁻²⁸, check 4; check 5b verifies the computation of the proof).

## 3. What this says

Lemma P326 (a) (the Fermat-curve product formula of v242, proved there by Liouville's theorem on the Fermat curve) = Baxter's formula in the limit β → 0 + the factorisation of Theorem 281 + the Gauss sum (2.2). So it is not independent of the chiral Potts literature, and the g₃ paper no longer presents it as possibly new in itself; the proof of v242 stands on its own.

Not found in Au-Yang–Perk or McPhail-Snyder: Theorem 281, Lemma P326. Not consulted: Baxter (J. Stat. Phys. 52 (1988) 639), Bazhanov–Baxter, Kashaev–Mangazeev–Stroganov, Sergeev–Mangazeev–Stroganov. Open: a direct proof of (2.2); whether Theorem 281 is a known relation of the chiral Potts model.
