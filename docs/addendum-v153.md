# Mock theta search: addendum v153 (the series with Laurent polynomials, second half: Observation M15 proved for every series A_α of every k, so the conjecture for the negative coefficients holds for all 2k(k+1) series of every k; raising the index of a q-Hermite polynomial is the adjoint of a divided difference, the sum over the characters is the product of v151 at the argument z/s, and the double sums for α and −α differ by a constant)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v152.md`. Task: the series A_α with α ≥ 5 (v152 §4).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v153/check_v153.py`, own code from the text and from the definitions of v105 §1, v101 §1, v144 and v151; nothing from `afamily.py`; the closed forms of Lemma P104 are not used, φ_α is computed as the preimage under 𝒯₁ by solving the interpolation problem of v105; 44 seconds). **Theorem 148** end to end: rule(A_α(k, ℓ)) summed from the tuples of v101 for F₃ with the weight φ̃_α (Q^{j−c−1}u_{j−c−1} replaced by Σ_i φ̃_{α,i}Q^{j−c−i}u_{j−c−i}) equals +𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)} for all components of k = 2, 3, 4, 5 (68 identities) below Q⁴⁸ (without the polynomial it fails wherever there is one). With Theorem 147 (checked in v152) this is Corollary 28 for k ≤ 5. Lemma P141 (i) symbolically for κ ≤ 10; Lemma P143 (i) for k ≤ 5; (ii) and (iii) as series below Q³⁰ for k ≤ 5, all ℓ and a (the constants 2([ℓ ≥ a + 1] + [ℓ ≥ a]) are exactly what remains); (iv) at n = 0; Lemma P144 for n ≤ 6 with φ from v105. The proofs were read: the adjoint of the divided difference (Lemma P141 (ii) via the expansion of z^N + z^{−N}), Lemma P142 (ii), (iii) (the product of Lemma P136 at z/s and sz, with E(z)(z/s)∞(Qs/z)∞ = −z/s and the quasi-periodicity of B_β), the comparison of the sums over n in Lemma P143 (iii), the telescoping of Lemma P144, and the cancellation in pairs a, P − a in the proof of Theorem 148. Not checked separately: Lemma P141 (ii), (iii) and Lemma P142 (i), (iii), which enter through the end-to-end test. A slip of my own: the first comparison for k = 3 failed in the last retained order, because Q^{−κ}u_{−κ} loses the top κ orders of a truncated u_{−κ}; compared below two thirds of the working order, all agree.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 6 results read line by line and tested independently, closing the separate `Lemma P141 (ii), (iii)` and `Lemma P142 (iii)` gaps). **`Lemma P141`** ((i) exact `κ ≤ 16`; **(ii) directly `λ ≤ 12, |N| ≤ 14`; (iii) directly `λ ≤ 14`**); **`Lemma P142`** ((ii) `k ≤ 8, |d| ≤ 50`; **(iii) directly `Σ_{ρ,i}` vs `w_c(n)` across `324` series for `k = 2..5`**); `Lemma P143` (i)–(iv) extended to **`k = 2..7` (`166` series below `Q⁵⁰`)**; `Lemma P144` extended to **`n ≤ 16`** + symbolic telescoping; `Theorem 148` & `Corollary 28` verified end-to-end across all `2k(k + 1)` series for `k = 2..6` (`k = 2..4` directly from `v101` tuples).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151, v152: k ≥ 2, 1 ≤ ℓ ≤ k, P = 2k + 1, β = P − 2ℓ; s = Q^{1/2}; u_j the lattice values of k = 1; H_κ, U_c (with U₋₁ = 0 and U_{−n−1} = −U_{n−1}), Θ, E(z) = Σ_i E_i zⁱ, L(x) = Σ γ_n xⁿ; Sym, the basis H_κ, μ_{N,κ} = CT[Θ·z^N·H_κ]; Y_κ(r, ρ), ϑ_ρ(z) = Σ_j Q^{(k+1)j²−ρj}z^{ρ−2(k+1)j}, G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), J(z) = Σ_n (−1)ⁿQ^{n²/2}zⁿ, b_β(m), B_β(z) = Σ_m b_β(m)z^{−m}, the matrix C_{ℓ,ρ} (v151); Λ, M[f] = −½CT[Θ·E·L(sz)·f], the solutions v and Λ_v (v152); x′ = x/Q, m_j(x′) = φ̃_{2j+3}(x′)/x′ (m₋₁ = 1), τ″(H_λ) = x′^{λ+1}, M″_v[f] = Λ_v[τ″f], Σ(f) the sum of the coefficients of f in the basis H_λ (Lemma P140 of v152). New here:

- ρ′ = k + 1 − ρ.
- 𝐓 is the linear map on Sym with 𝐓H_λ = s^{−λ−1}H_{λ+1}. So M″_v[f] = M_v[𝐓f], because Q^{−λ−1}v_{−λ−1} = s^{−λ−1}·M_v[H_{λ+1}].
- For integers c ≥ 0 and n:   w_c(n) = s^{−k−1}·Σ_{i=0}^{c} ( s^{c−2i}·b_β(n + k − c + 2i) − s^{2i−c}·b_β(n − k − 2 − c + 2i) ).
- For an integer a:   𝒰(a) = Σ_{n≥1} γ_n·s^{n−a}·b_β(n + a),   𝒲(a) = 𝒰(a) − Q^{−a−1}·𝒰(−a − 2),   and c(m) = s^{−m}b_β(m).

---

## 0. Summary

1. **Theorem 148 (proved, given Corollary 21 of v144, Theorem 144 of v149, Lemma P134 of v150, Lemmas P135, P136 of v151, Lemma P140 of v152 and Lemma P124 of v148; §4).** For every k ≥ 2, every 1 ≤ ℓ ≤ k and every odd 1 ≤ α ≤ 2k + 1, with d = (α − β)/2:

       rule(A_α(k, ℓ)) = +𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}        (the sum is empty for d ≤ 1).

2. **Corollary 28 (proved, given Theorem 147 of v152 and Theorem 148).** Observation M15 of v105 holds for every k ≥ 2: for every component (α, β) of the vector of Bringmann, Lovejoy and Rolen, the rule of v101 applied to A_α and to B_α gives +𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)} and −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)}. Observation M30 of v144 holds in parts (a) and (b). With Theorem 113 and Corollary 9 of v105: for all k(k+1) components and both series, the pair (series, rule of the series) is (∓𝒩⁺, ±𝒩⁻) up to one Laurent polynomial read at q and at 1/Q.
3. **How (§1 to §3).** (i) By Lemma P140 the rule of A_α needs the sums of Y_κ(1, ρ′) against Q^{−λ−1}u_{−λ−1}, that is against M[𝐓f]. The adjoint of 𝐓 for the pairing CT[Θ·fg] is the divided difference g ↦ (g(z/s) − g(sz))/(z − z⁻¹), so CT[Θ·z^N·𝐓f] = ½(s^{−N} − s^N)·CT[Θ·U_{N−1}·f] (Lemma P141). (ii) Since s^{−ρ}(ϑ_{ρ′} − ϑ_{−ρ′})(z) = −z^{−k−1}(ϑ_ρ − ϑ_{−ρ})(z/s), the sum over ρ is the product of Lemma P136 at the argument z/s; E(z) times it at z/s and at sz leaves B_β(z) times a Laurent polynomial, and the row sums become −½Σ_n γ_n sⁿ w_c(n), double sums of signed powers of Q (Lemma P142). (iii) These are sums of 𝒲(a) = 2𝒩⁻_{(P−2a,β)} over a = k − c, k − c + 2, …, k + c, and for 1 ≤ a ≤ k one has 𝒲(P − a) = 𝒲(a) + 2([ℓ ≥ a + 1] + [ℓ ≥ a]) (Lemma P143). In U_{j+1} − U_j all terms cancel in pairs except 2𝒩⁻_{(α,β)}, up to constants. (iv) The constants and the values m_n(x′ = 1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n (Lemma P144) add up to the polynomial.
4. **Not done.** No search of the literature. The lattice values of k = 1 are the only input from outside the algebra: everything rests on Theorem 144 and on the collapse (v143 to v146).

---

## 1. Raising the index is the adjoint of a divided difference

**Lemma P141 (proved, given Lemma P126 of v149 and the generating function of the q-Hermite polynomials, classical).**

(i) For κ ≥ 0: H_κ(z/s) − H_κ(sz) = (z − z⁻¹)·s^{−κ}(1 − Q^κ)·H_{κ−1}(z).

(ii) For f in Sym and every integer N: CT[Θ·z^N·𝐓f] = ½·(s^{−N} − s^N)·CT[Θ·U_{N−1}·f].

(iii) Σ(f) = ½·CT[Θ·E·𝐓f] for f in Sym.

*Proof.* (i) Let K_t(z) = Σ_κ t^κH_κ(z)/(Q)_κ = 1/((tz)∞(t/z)∞). Since (tz/s)∞ = (1 − tz/s)(tsz)∞ and (t/(sz))∞ = (1 − t/(sz))(ts/z)∞, K_t(z/s) = (1 − t/(sz))·K_{t/s}(z) and K_t(sz) = (1 − tz/s)·K_{t/s}(z). So K_t(z/s) − K_t(sz) = (t/s)(z − z⁻¹)K_{t/s}(z); the coefficient of t^κ is (i).

(ii) Let N ≥ 0. By Lemma P135 (ii) of v151, z^N + z^{−N} = Σ_κ μ_{N,κ}H_κ/(Q)_κ. Apply g ↦ g(z/s) − g(sz): the left side becomes (s^{−N} − s^N)(z^N − z^{−N}) = (s^{−N} − s^N)(z − z⁻¹)U_{N−1}, the right side (z − z⁻¹)·Σ_λ s^{−λ−1}μ_{N,λ+1}H_λ/(Q)_λ by (i). Dividing by z − z⁻¹ and pairing with Θ·H_λ (CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ}): (s^{−N} − s^N)·CT[Θ·U_{N−1}H_λ] = 2s^{−λ−1}μ_{N,λ+1} = 2·CT[Θ·z^N·𝐓H_λ]. Both sides are even in N.

(iii) ½CT[Θ·E·g] = Σ_λ g_λs^λ for g = Σ g_λH_λ (Lemma P139 (ii) of v152), and for g = 𝐓f this is Σ_λ f_λ s^{−λ−1}s^{λ+1}. ∎

*Remark.* (i) is the action of the Askey–Wilson operator on the continuous q-Hermite polynomials (classical); it is proved here because the normalisation matters.

---

## 2. The row sums with the raised index

For c ≥ 0 and 1 ≤ ρ ≤ k let

    R_c(ρ′) = Σ_κ Y_κ(1, ρ′)·M″[U_c·H_κ]/(Q)_κ,     S_c(ρ′) = Σ_κ Y_κ(1, ρ′)·Σ(U_c·H_κ)/(Q)_κ,     a_{c,ρ′}(N) = CT[U_{N−1}·G_{c+1,ρ′}].

**Lemma P142 (proved, given Theorem 144 of v149, Lemmas P135 (iii), (iv) and P136 of v151 and Lemma P141).**

(i) R_c(ρ′) = −¼·Σ_{n≥1} γ_n sⁿ·Σ_i E_i·(s^{−(n+i)} − s^{n+i})·a_{c,ρ′}(n + i), and S_c(ρ′) = ¼·Σ_i E_i·(s^{−i} − s^i)·a_{c,ρ′}(i); all families are summable.

(ii) s^{−ρ}·(ϑ_{ρ′}(z) − ϑ_{−ρ′}(z)) = −z^{−k−1}·(ϑ_ρ − ϑ_{−ρ})(z/s).

(iii) For every integer n: ½·Σ_ρ C_{ℓ,ρ}·s^{−ρ}·Σ_i E_i·(s^{−(n+i)} − s^{n+i})·a_{c,ρ′}(n + i) = w_c(n).

Hence Σ_ρ C_{ℓ,ρ}s^{−ρ}R_c(ρ′) = −½·Σ_{n≥1} γ_n sⁿ w_c(n) and Σ_ρ C_{ℓ,ρ}s^{−ρ}S_c(ρ′) = ½·w_c(0).

*Proof.* (i) M″[g] = M[𝐓g] = −½Σ_{n≥1} γ_n sⁿ Σ_i E_i·CT[Θ·z^{n+i}·𝐓g]. For g = H_λ the constant term is s^{−λ−1}μ_{n+i,λ+1}, which vanishes for |n + i| ≤ λ and has order at least −(λ+1)/2; U_cH_κ is a combination of the H_λ with λ ≤ κ + c, with coefficients in ℤ[Q]. So the term (κ, n, i) of the family Y_κ(1, ρ′)·γ_n sⁿE_i·CT[Θ·z^{n+i}𝐓(U_cH_κ)]/(Q)_κ has order at least ord Y_κ + (n + |i| − κ − c − 1)/2 ≥ (n + |i| − 5k − c − 4)/2 (Lemma P135 (iv)) and vanishes for κ > |n + i| + c: the family is summable. Summing over κ first, by Lemma P141 (ii) and Lemma P135 (iii),

    Σ_κ Y_κ(1, ρ′)·CT[Θ·z^N·𝐓(U_cH_κ)]/(Q)_κ = ½(s^{−N} − s^N)·CT[U_{N−1}U_c·G_{1,ρ′}] = ½(s^{−N} − s^N)·a_{c,ρ′}(N).

For S_c use Lemma P141 (iii): Σ(U_cH_κ) = ½Σ_i E_i·CT[Θ·zⁱ·𝐓(U_cH_κ)], and the same computation.

(ii) With p = k + 1, the coefficient of z^{p−ρ−2pi} in ϑ_{p−ρ} is Q^{pi²−(p−ρ)i}, and in s^ρz^{−p}ϑ_{−ρ}(z/s) the term j = i − 1 has the same power of z and the coefficient s^ρ·Q^{pj²+ρj}·s^{ρ+2pj} = Q^{pj²+pj+ρj+ρ}, which is the same. In the same way ϑ_{−(p−ρ)}(z) = s^ρz^{−p}ϑ_ρ(z/s) (the term j = i: Q^{pj²−ρj}s^{−ρ+2pj}·s^ρ = Q^{pj²+(p−ρ)j}).

(iii) U_{N−1}(z)(z^{−c−1} − z^{c+1}) = −(z^N − z^{−N})U_c(z), and U_c·(ϑ_{ρ′} − ϑ_{−ρ′}) changes sign under z → 1/z; so a_{c,ρ′}(N) is twice the coefficient of z^N in U_c(ϑ_{ρ′} − ϑ_{−ρ′}). By (ii) and Lemma P136, with J(w)/(Q)∞ = (sw)∞(s/w)∞,

    ℌ_c(z) := Σ_ρ C_{ℓ,ρ}s^{−ρ}·U_c(z)(ϑ_{ρ′} − ϑ_{−ρ′})(z) = s·z^{−k−2}·U_c(z)·(z)∞(Q/z)∞·B_β(z/s).

So the left side of (iii) is Σ_i E_i(s^{−(n+i)} − s^{n+i})·[z^{n+i}]ℌ_c, which is the coefficient of zⁿ in E(z)·(ℌ_c(z/s) − ℌ_c(sz)) (E_{−i} = E_i). Now E(z)·(sz)∞(s/z)∞ = 1 gives E(z)ℌ_c(sz) = s^{−k−1}z^{−k−2}U_c(sz)B_β(z). And (z/s)∞(Qs/z)∞·(1 − s/z) = (1 − z/s)·(sz)∞(s/z)∞, so E(z)·(z/s)∞(Qs/z)∞ = −z/s and E(z)ℌ_c(z/s) = −s^{k+2}z^{−k−1}U_c(z/s)B_β(z/Q). From b_β(m + P) = −Q^{m+P/2+1}b_β(m) (v151: M → M + P), B_β(z/Q) = −Q^{−P/2−1}z^P·B_β(z); hence E(z)ℌ_c(z/s) = s^{−k−1}z^k·U_c(z/s)·B_β(z). The coefficient of zⁿ in z^e·B_β(z) is b_β(e − n), so the left side of (iii) is

    s^{−k−1}·Σ_{i=0}^{c} ( s^{2i−c}·b_β(k + c − 2i − n) − s^{c−2i}·b_β(−k − 2 + c − 2i − n) ),

and with b_β(−m − 2) = −b_β(m) this is w_c(n). ∎

*Remarks.* 1. All products are products of Laurent series whose coefficients have orders growing at least linearly; 1 − s/z is not a zero divisor there. 2. In (i) the single terms (s^{−N} − s^N)·CT[Θ·U_{N−1}U_cH_κ] are of bounded order only because the partial sums of the coefficients of Θ against U_{N−1} are small; a_{c,ρ′}(N) is a partial sum of the coefficients of G_{c+1,ρ′}, and it is small for large N because G_{c+1,ρ′} vanishes at z = ±1.

---

## 3. The double sums for a and for P − a, and the values of the weights

**Lemma P143 (proved, given Lemma P134 of v150).** (i) b_β(−m − 2) = −b_β(m), b_β(m + P) = −Q^{m+P/2+1}b_β(m), c(P − 2 − m) = c(m), and for 0 ≤ m ≤ P − 2: c(m) = 1 if m = ℓ − 1 or m = P − ℓ − 1, c(m) = 0 otherwise.

(ii) 𝒲(a) = 2·𝒩⁻_{(P−2a,β)} for 0 ≤ a ≤ k.

(iii) For 1 ≤ a ≤ k: 𝒲(P − a) = 𝒲(a) + 2·([ℓ ≥ a + 1] + [ℓ ≥ a]).

(iv) For 0 ≤ c ≤ k: Σ_{n≥1} γ_n sⁿ·w_c(n) = s⁻¹·Σ_{i=0}^{c} 𝒲(k − c + 2i). For 0 ≤ c ≤ k − 1: w_c(0) = 2s⁻¹·[c ≥ k − ℓ].

*Proof.* (i) With M = m + 1: b_β(m) = ε(−1)ᵗQ^{(M²−ℓ²)/(2P)+(ℓ−1)/2} for M = Pt + εℓ and 0 otherwise (v151, proof of Lemma P136). M → −M changes ε, M → M + P changes t by 1 and the exponent by M + P/2. Then c(P − 2 − m) = s^{m+2−P}·(−Q^{P/2−1−m})·b_β(−2 − m) = s^{−m}b_β(m). For 0 ≤ m ≤ P − 2, M is ℓ or P − ℓ, with t = 0, ε = 1 and exponent (ℓ − 1)/2 = m/2, or t = 1, ε = −1 and exponent (P − 2ℓ)/2 + (ℓ − 1)/2 = m/2.

(ii) By (i), 𝒲(a) = s^{−a}Σ_n γ_n sⁿ(b_β(n + a) − b_β(n − a − 2)), which is Lemma P134 with j = a.

(iii) By (i), 𝒲(a) = s^{−a}Σ_n γ_n sⁿ(b_β(n + a) + b_β(a − n)) = Σ_{n≥1} γ_n·(Qⁿc(a + n) + c(a − n)). For P − a: b_β(n + P − a) = Q^{n−a+P/2+1}b_β(a − n − 2) and b_β(P − a − n) = Q^{−a−n+P/2+1}b_β(a + n − 2), so 𝒲(P − a) = Σ_{n≥1} γ_n·(c(a + n − 2) + Qⁿc(a − n − 2)). With γ₁ = 1, γ₂ = 2 and γ_{n+2} = Qⁿγ_n + 2:

    Σ_{n≥1} γ_n c(a + n − 2) − Σ_{n≥1} γ_n Qⁿc(a + n) = c(a − 1) + 2·Σ_{m≥a} c(m),
    Σ_{n≥1} γ_n Qⁿc(a − n − 2) − Σ_{n≥1} γ_n c(a − n) = −c(a − 1) − 2·Σ_{m≤a−2} c(m).

(In the first line shift n by 2; in the second, Σ_{n≥3} γ_{n−2}Q^{n−2}c(a − n) = Σ_{n≥3} (γ_n − 2)c(a − n).) By the symmetry of c, Σ_{m≤a−2} c(m) = Σ_{m≥P−a} c(m). So 𝒲(P − a) − 𝒲(a) = 2·Σ_{m=a}^{P−a−1} c(m), and by (i) the two values 1 lie in this range exactly if ℓ − 1 ≥ a and if P − ℓ − 1 ≤ P − a − 1.

(iv) Σ_n γ_n sⁿ·s^{c−2i}b_β(n + a_i) = s^k𝒰(a_i) for a_i = k − c + 2i, and Σ_n γ_n sⁿ·s^{2i−c}b_β(n − a_{c−i} − 2) = s^kQ^{−a_{c−i}−1}𝒰(−a_{c−i} − 2). For n = 0, with b_β(−k − 2 − c + 2i) = −b_β(k + c − 2i): w_c(0) = 2s^{−k−1}Σ_i s^{c−2i}b_β(k − c + 2i) = 2s⁻¹Σ_{i=0}^{c} c(k − c + 2i). The points k − c + 2i lie in [1, P − 2]; ℓ − 1 is one of them exactly if c − (k − ℓ) is odd and at least 1, and P − ℓ − 1 = 2k − ℓ exactly if c − (k − ℓ) is even and at least 0. ∎

**Lemma P144 (proved, given Lemma P140 (i) of v152 and Lemma P124 of v148).** m_n(x′ = 1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n for n ≥ 0. So Σ_{i=−1}^{n} m_i(1/Q) = 1 + Q^{n+1}γ_{n+1} for n ≥ −1.

*Proof.* Let 𝔪(x′, w) = Σ_{j≥−1} m_j(x′)w^{j+1}. By Lemma P140 (i) (with m₋₂ = 1): (1 − w/x′)(1 − wx′)·𝔪(x′, w) = 1 − w + w(1 − x′)·𝔪(x′/Q, w). Iterating from x′ = 1/Q,

    𝔪(1/Q, w) = (1 − w)·Σ_{n≥0} S_n(w),      S_n(w) = wⁿ(Q⁻¹; Q⁻¹)_n / Π_{i=1}^{n+1} (1 − wQⁱ)(1 − wQ^{−i}).

Write q = 1/Q, A_n(w) = 1 − qⁿ − q⁻¹w + q^{n−1}w² and t_n = wⁿ(q; q)_{n−1}A_n(w)/(Π_{i=1}^{n} (1 − wq^{−i})·Π_{i=0}^{n} (1 − wqⁱ)). For n ≥ 1, S_n(w) − Q²w²S_{n−1}(Qw) = t_n − t_{n+1}: over the common denominator this is

    (1 − qⁿ)(1 − w) − w·q^{−n−1}(1 − wq⁻¹)(1 − wqⁿ)(1 − wq^{n+1}) = A_n(w)(1 − wq^{−n−1})(1 − wq^{n+1}) − w(1 − qⁿ)A_{n+1}(w),

both sides being (1 − qⁿ) − (1 − qⁿ + q^{−n−1})w + (1 + q⁻¹ + q^{−n−2})w² − (q⁻² + q⁻¹ + qⁿ)w³ + q^{n−1}w⁴. So S(w) = Σ S_n satisfies

    S(w) − Q²w²S(Qw) = S₀(w) + t₁ = (1 − Qw²)/((1 − w)(1 − Qw)).

R(w) = 1/(1 − w) + L(Qw) satisfies the same equation, by L(x) = x²L(Qx) + x(1 + x)/(1 − x), and the equation determines the coefficients. So 𝔪(1/Q, w) = 1 + (1 − w)L(Qw). ∎

---

## 4. The theorem

**Theorem 148 (proved, given Corollary 21 of v144, Theorem 144 of v149, Lemma P134 of v150, Lemmas P135, P136 of v151, Lemma P140 of v152 and Lemma P124 of v148).** For k ≥ 2, 1 ≤ ℓ ≤ k, odd 1 ≤ α ≤ 2k + 1 and d = (α − β)/2:

    rule(A_α(k, ℓ)) = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}.

*Proof.* Let α = 2j + 3, −1 ≤ j ≤ k − 1; then d = ℓ − k + j + 1. By Corollary 21 (a) of v144, rule(A_α) = −s·Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α].

*The sums.* By the definitions of v143, v144, 𝔐³_ρ[φ_α] = Σ_{κ≥1} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, ρ′)·(Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i})/(Q)_{κ−1}, where φ̃_α(x′) = Σ_i φ̃_{α,i}x′ⁱ. With κ = λ + 1 and Y_λ(1, ρ′) = Q^{(λ²−(k−ρ)²)/4}X̃_λ(1, ρ′) (Lemma P135 (i)) the power of Q is Y_λ(1, ρ′) times Q^{−λ−1−ρ/2}, and Q^{−λ−i}u_{−λ−i} = Λ[x′^{λ+i}]. So

    𝔐³_ρ[φ_α] = s^{−ρ}·Σ_{λ≥0} Y_λ(1, ρ′)·Λ[φ̃_α(x′)·x′^λ]/(Q)_λ = s^{−ρ}·Σ_λ Y_λ(1, ρ′)·Λ[m_j·τ″H_λ]/(Q)_λ.

By Lemma P140 (ii) of v152, Λ[m_j·τ″H_λ] = M″[(U_{j+1} − U_j)H_λ] + Σ_{i=−1}^{j−1} m_i(1/Q)·Σ(U_{j−1−i}H_λ). Hence, by Lemma P142,

    Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α] = −½·Σ_{n≥1} γ_n sⁿ·(w_{j+1}(n) − w_j(n)) + ½·Σ_{i=−1}^{j−1} m_i(1/Q)·w_{j−1−i}(0)        (w₋₁ = 0).

*The first part.* By Lemma P143 (iv), Σ_n γ_n sⁿ(w_{j+1}(n) − w_j(n)) = s⁻¹·Σ_{a=k−j−1}^{k+j+1} (−1)^{a−k+j+1}𝒲(a). The term a = k − j − 1 is 2𝒩⁻_{(α,β)} (Lemma P143 (ii); P − 2(k − j − 1) = 2j + 3). The others come in the pairs a = k − t and P − a = k + 1 + t, 0 ≤ t ≤ j, with opposite signs, and by (iii) with θ_t = [ℓ ≥ k − t]:

    Σ_{t=0}^{j} (−1)^{j+t}(𝒲(k + 1 + t) − 𝒲(k − t)) = 2·Σ_{t=0}^{j} (−1)^{j+t}(θ_{t−1} + θ_t) = 2θ_j        (θ₋₁ = 0).

So the first part is −s⁻¹(𝒩⁻_{(α,β)} + θ_j), and θ_j = [d ≥ 1].

*The second part.* By Lemma P143 (iv), w_{j−1−i}(0) = 2s⁻¹[j − 1 − i ≥ k − ℓ], so the second part is s⁻¹·Σ_{i=−1}^{d−2} m_i(1/Q), which is 0 for d ≤ 0 and s⁻¹(1 + Q^{d−1}γ_{d−1}) for d ≥ 1 (Lemma P144).

*Together.* rule(A_α) = 𝒩⁻_{(α,β)} + [d ≥ 1] − [d ≥ 1]·(1 + Q^{d−1}γ_{d−1}) = 𝒩⁻_{(α,β)} − [d ≥ 1]·Q^{d−1}γ_{d−1}, and Q^{d−1}γ_{d−1} = Σ_{j′=0}^{d−2} Q^{(j′+1)(d−1−j′)} = Σ_{i=1}^{d−1} Q^{i(d−i)}. ∎

**Corollary 28 (proved, given Theorem 147 of v152 and Theorem 148).** For every k ≥ 2 Observation M15 of v105 holds for all 2k(k+1) series A_α(k, ℓ), B_α(k, ℓ), and Observation M30 (a), (b) of v144 holds for every component.

*What the whole chain is.* (1) The rule of v101 for a series is a multiple sum with the lattice values of k = 1 in place of the divergent sums; (2) it collapses to the matrix C of characters of M(k+1, 2k+1) times single sums over the lattice values with finitized characters of M(k, k+1) (Theorems 141, 143, Corollary 21); (3) the lattice values are moments against Θ·E·L (Theorem 144); (4) the weights of the series act as characters of sl₂ up to the three-term relation (Lemmas P139, P140); (5) the finitized characters against Θ give theta series (Lemma P135), and the matrix C makes a product of two theta series out of them (Lemmas P136, P142); (6) the double sums that remain fold onto the cones (Lemmas P134, P143). All of them, this addendum included, have been checked by the second instance (the notes at the top of v143 to v153; this one on the day it was written).

---

## 5. Numerics

`psi_star/v153/afamily.py` (python-flint and exact rational arithmetic; 3 seconds with the defaults, 31 seconds with `7 50`).

| Part | What | Range |
| --- | --- | --- |
| 1 | Lemma P141 (i), (ii) as polynomial identities | κ ≤ 16; λ ≤ 10, \|N\| ≤ 12: 275 identities |
| 2 | Lemma P142 (ii) coefficient by coefficient; (iii): the sum over ρ and i from its definition against w_c(n) | k ≤ 6, \|d\| ≤ 60; 2 ≤ k ≤ 4, all ℓ, c < k, 0 ≤ n ≤ 6: 203 series below Q²⁰ |
| 3 | Lemma P143 (ii), (iii) as series, (iv) for n = 0 | 2 ≤ k ≤ 7: 139 series below Q⁵⁰ |
| 4 | Lemma P144 from the closed form of φ_α; the telescoping identity | n < 14; n ≤ 8 |
| 5 | Theorem 148 from the definitions: the lattice values of all indices by the three-term relation from the cone sums of k = 1, the sums 𝔐³_ρ[φ_α], the matrix C, against the cone sums of k and the polynomial | 2 ≤ k ≤ 4: 38 identities below Q³⁰; 2 ≤ k ≤ 7: 166 identities (56 with a polynomial) below Q⁵⁰ |

Part 5 is the statement that v144 had verified (Observation M30 (b) for 𝔐³_ρ[φ_α], 2 ≤ k ≤ 8, below Q¹⁵⁰), computed again with other code.

---

## 6. Remarks

1. **The two families.** For B_α the weight acts on H_κ ↦ s^{−κ}x^κ and the result is the row r of the vector, multiplied by U_{r−1} (v152). For A_α the index is raised, H_λ ↦ (x/Q)^{λ+1}; the raising turns into a divided difference on the other side of the pairing, the theta series are evaluated at z/s and sz, and the rows come out as an alternating sum of the double sums for a = k − j − 1, …, k + j + 1, of which all but the first cancel in pairs a, P − a. The pair a, P − a is the pair of cosets α, −α of the lattice; the two cone sums agree, the two double sums differ by the constant of Lemma P143 (iii).
2. **Where the polynomial comes from.** For B_α: from the 1 in the three-term relation, weighted by ψ̃_m(1) = γ_m. For A_α: from the same 1, weighted by m_i(1/Q), minus the constants by which the double sums for a and P − a differ; both are needed, and for d = 1 they cancel.
3. **What did not work.**

| What was tried | Test and outcome | What it rules out |
| --- | --- | --- |
| A new product of theta series with half-integer characteristic for the sum over ρ with ϑ_{ρ′} (planned in v152 §4) | Worked out and found equal to Lemma P136 at the argument z/s (Lemma P142 (ii)) | No new product formula is needed |
| The term-by-term identity s(w_{j+1}(n) − w_j(n)) = s^{−j′}(b_β(n + j′) − b_β(n − j′ − 2)) with j′ = k − j − 1, to use Lemma P134 directly | The two sides have different numbers of terms; after removing the two that match, the remainder is not zero term by term | The sums over n have to be compared (Lemma P143), not the summands |
| A first numerical run of Lemma P143 (iii) for k ≤ 7 | Failed at the orders Q⁴⁵ to Q⁴⁹: the series 𝒰(−a − 2) is multiplied by Q^{−a−1} and had been cut too early | A truncation error of the script, corrected (the truncation now allows for the shift) |

---

## 7. Open

1. A check of this addendum by the second instance: done the same day (note at the top).
2. A search of the literature for Theorems 146 to 148 and for Lemmas P135, P139, P141 to P143. *Partial search, 6 Dec 2026; status: open, with a negative partial result for the theorems.* (a) A literature check by Grok (relayed by Mario Klingemann; no list of queries, databases or papers examined, so it cannot be audited) reports that none of Theorems 146, 147, 148 appears in the literature and names as the closest source Bringmann–Lovejoy–Rolen (arXiv:1603.01783), which poses the question and does not evaluate any rule. It proposes to close the search; that is not done here, because the note does not say what was searched and does not cover the lemmas. Slips in that note: it calls C_{ℓ,ρ} a matrix built from finitized characters (it is built from the numerators of the characters of M(k+1, 2k+1); the finitized characters of M(k, k+1) are the weights inside 𝔑_{r,ρ}); it speaks of finitized characters of the Andrews–Gordon and colored Jones polynomials (the polynomials H_n are related to those; the finitized characters belong to the unitary minimal models); it speaks of orthant sums (the 𝒩⁻ are cone sums; a quadrant occurs only in the double sums over a, b ≥ 0); and it lists the Durfee rectangle identity among the ingredients (v151 to v153 do not use it). (b) Three web searches by Claude Fable 5.2 (titles, abstracts and excerpts only; no paper read in full). The abstract and §4 of Bringmann–Lovejoy–Rolen call the passage from positive to negative coefficients still mysterious and ask for hypergeometric representations of the negative coefficients, also for the other components of the vector; the searches found no later paper that answers this for these families (found and not about it: Krauel–Rolen–Woodbury, arXiv:1512.04452; Li–Ngo–Rhoades, arXiv:1311.3043; Zwegers, arXiv:1002.1175; Bringmann–Craig–Nazaroglu 2024 on false-indefinite theta functions). (c) For Lemma P135 the searches confirm what v151 said from memory: the duality q → 1/q between the finitized characters of the unitary minimal models (regime III of the RSOS models) and the characters of the ℤ_k parafermions (regime II) is standard, with a factor of the type q^{cL²} (for example Jacob–Mathieu, arXiv:hep-th/0703010, arXiv:0709.1658, arXiv:0805.2380, with references to Andrews–Baxter–Forrester, Berkovich–McCoy, Schilling, Foda–Welsh). So Lemma P135 (iii), (iv) should be presented as a form of this duality, with the q-Hermite polynomials and the Weyl–Kac numerator; whether the statement in exactly this form is printed somewhere was not determined. Lemma P141 (i) is the classical action of the Askey–Wilson operator. Not searched: Lemmas P139, P142, P143.
3. What the theorem says about the Maass forms: the negative coefficients of every component are now two q-hypergeometric multiple sums over the lattice values of k = 1; whether the lattice values themselves can be removed (a series without them) is not known.
4. Observation M33 (M34 (b)): done in v154 (Theorem 149, Corollary 29). Observation M36: done in v156 (Theorem 150) and v158 (Theorem 152). The items of §0.5 of the theorems document that do not concern the conjecture.

## Scripts

`psi_star/v153/afamily.py` (the five parts of §5), `run_log.txt`, `run_log_7_50.txt`, `README.md`.
