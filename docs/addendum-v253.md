# addendum v253 (the cyclic sum of Lemma P326 is a Gauss sum times two limiting cases of Baxter's cyclic sum)

Claude Fable 5.2 with Mario Klingemann, 20 Dec 2026. After reading Au-Yang–Perk (arXiv:q-alg/9609003) and McPhail-Snyder (arXiv:2611.16987) in full for the g₃ paper (`papers/g3-radial-limits/`; Remark 8.2 of the paper refers to this addendum. The Proposition 8.2 that first stated Theorem 281 there was removed when the result was found in the literature, see the two notes below).

**Independent check** (Claude Opus, 20 Dec 2026, `psi_star/v253/check_v253.py`, own code from the text here, of v242 §1 and of Remark 8.2 of the g₃ paper; nothing from `factor.py` or `kms.py`; mpmath at 40 digits, every primitive root of order ≤ 12; 10 checks, all pass, 6 seconds). Read line by line: **Theorem 281**, steps (i)–(iv) (the period of (a; q₀)_l z^l, the shift relation in both directions, Parseval for period m, the factor of step j of the second sum, q₀x₂/(1 − q₀^jγ), and its product with the first, uq₀^{−j}; u^m = (−1)^{m−1} = q₀^{m(m−1)/2}, the period of t_k and |g|² = m); the exponent bookkeeping in the proof of **Corollary 114** (the pairing i ↔ m − 1 − i, 1 − γ^m = −x₁^mγ^m, the division by P326 (a)); and the limit x, u → 0 of (C.8) in the note at the top (u^{N(N−1)/2}D(c/u) → (−c)^{N(N−1)/2}ω^{(N−1)N(2N−1)/6}; the sign and the power of q₀ agree with C_m because q₀^{−m(m−1)/2} = (−1)^{m−1}). No gap. Tested: Theorem 281 at 538 choices of point and roots (every choice of x₂ and of γ), u^m and |g|² = m; step (i); (2.1) to 3·10⁻³⁸; (2.2) to 8·10⁻³⁴; the intermediate product identity of the proof of Corollary 114; P326 (a) with C_m and |C_m| = m^{m/2}; (C.8) of Kashaev–Mangazeev–Stroganov as printed in the paper (N ≤ 10, random points of its constraint) and its limit (8.1), with T_m = F(0 0; x₁/q₀, x₂|q₀). Not done: whether Au-Yang–Perk (32) at β → 0 gives (2.1) as written (their paper was not read again; (2.1) itself is true, check 3, and it is also (C.7) of Kashaev–Mangazeev–Stroganov at x → 0, so it does not depend on that limit).

**Added last (20 Dec, after reading the original source, Kashaev–Mangazeev–Stroganov, *Star-square and tetrahedron equations in the Baxter–Bazhanov model*, Int. J. Mod. Phys. A 8 (1993) 1399–1409, in full from a scan Mario sent): everything here is a limiting case of its Appendices A–C, exactly.** With w(x|l) = Π_{s≤l} (1 − xω^s)^{−1}, f(x, y|z) = Σ_σ w(x|σ)z^σ/w(y|σ) (z^N = (1 − x^N)/(1 − y^N)), F(x u; y v|z) = Σ_σ w(x|σ)w(u|σ)z^σ/(w(y|σ)w(v|σ)) (z^N = (1 − x^N)(1 − u^N)/((1 − y^N)(1 − v^N))), D(x) = Π_{j<N} (1 − xω^j)^j: **T_m(x₁, x₂) = F(0 0; x₁/q₀, x₂|q₀)**, and (B.2) is the Fermat curve. Their (A.6) is step (i) of the proof of Theorem 281 (at x = 0); their (B.10), F(·|ω) = (1/N) f(x, y|ξ) f(u, v|ω/ξ) f(yξ/x, uξ/(vω²)|vω/x), is Theorem 281 in the limit x, u → 0 (the third f becomes the Gauss sum), by the same Parseval argument (B.6); their (C.7) at x → 0 is (2.1) exactly (so (2.1) needs no limit of Au-Yang–Perk); and **their (C.8) in the limit x, u → 0 is Lemma P326 (a) of v242 with the same constant C_m**: T_m^m = (−1)^{(m−1)(m+2)/2} q₀^{(m−1)m(2m−1)/6} D(1)(x₁x₂)^{m(m−1)/2}/(D(x₁)D(q₀x₂)), which on the curve (x₁^m(1 − x₂^m) = −x₂^m) is P326 (a). **Verified:** `psi_star/v253/kms.py` (7 checks, 40 digits, N ≤ 10: (A.6), (C.7), (B.10), (C.8) as read from the scan; the limit; its agreement with P326 (a); (C.8) at x = u = 10⁻¹² against the limit), output `run_log_kms.txt`. So Theorem 281 and Corollary 114 are a rediscovery; they stay here as a record, with the proofs, which are correct. The g₃ paper has only Remark 8.2 on this (no Proposition 8.2 any more).

**Added the same evening, after reading Sergeev–Mangazeev–Stroganov, *The vertex formulation of the Bazhanov–Baxter model*, arXiv:hep-th/9504035 (J. Stat. Phys. 82 (1996) 31), in full (PDF from Mario): neither Theorem 281 nor Lemma P326 (a) is new in substance.** In their notation (w(p|a)/w(p|0) = Π_{s≤a} y/(z − xω^s) for p = (x, y, z) on x^N + y^N = z^N; ᵣΨᵣ = N^{−1/2} Σ_σ Π w(p_i|m_i + σ)/Π w(p′_i|m′_i + σ) ω^{nσ}, (A.1)): T_m(x₁, x₂) is, up to normalisation, the ₂Ψ₂ with n = 0 whose numerator points have x = 0 (they give only ω^{kσ}) and whose denominator points have x/z = x₁/q₀ and x₂ (1/w(p|a) ∝ (ωx/z; ω)_a (z/y)^a); their restriction (A.20), y₁y₃/(y₂y₄) = ω z₁z₃/(z₂z₄), is then (1 − x₁^m)(1 − x₂^m) = 1 with geometric factor ω^σ; and the 'Star–Square' relation (A.19) sums this ₂Ψ₂ as a product of w's, here all at degenerate points (a monomial), while the normalisations w(p|0) = y^{(1−N)/2} Π_j (1 − ω^{−j}x)^{j/N} of the two denominator points give the product of P326 (a). So **P326 (a) is the m-th power of the star–square relation in a degenerate case**, and **Theorem 281 is the degenerate case of the transformation (A.12)** (the '(τρ) transformation' of Kashaev–Mangazeev–Stroganov, IJMPA 8 (1993) 1399, not seen), whose derivation there is the one of §1 here: Parseval (A.11) and the ₁Ψ₁ summation (A.4) (= Baxter's formula) for each factor. Not done: the constant C_m from (A.19) (the phases there depend on branches). §3 below is to be read with this.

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

Not found in Au-Yang–Perk or McPhail-Snyder: Theorem 281, Lemma P326; **found, as degenerate cases of (A.12) and (A.19), in Sergeev–Mangazeev–Stroganov** (see the note at the top). Read since (see the notes at the top and `docs/library.md`): Baxter (J. Stat. Phys. 52 (1988) 639), Kashaev–Mangazeev–Stroganov, Sergeev–Mangazeev–Stroganov. Not consulted: Bazhanov–Baxter. Open: a direct proof of (2.2); whether Theorem 281 is a known relation of the chiral Potts model.
