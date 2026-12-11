# Mock theta search: addendum v152 (the series with Laurent polynomials, first half: Observation M15 proved for every series B_α of every k; the weights ψ_r at q = 1/Q satisfy a recurrence that turns multiplication by ψ_r into multiplication by the character U_{r−1}(z) up to the three-term relation, and the constants of that relation add up to the polynomial Σ Q^{i(e−i)}; for the series A_α the same step is prepared)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v151.md`. Task: the series A_α, B_α of Observation M15 that have Laurent polynomials (v151 §8 item 1).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v152/check_v152.py`, own code from the text and from the definitions of v105 §1, v101 §1 and v144; nothing from `bfamily.py`; the closed forms of Lemma P104 are not used: ψ_m and φ_α are computed as the preimages under 𝒯₂, 𝒯₁ by solving the interpolation problems of v105 with sympy; 33 seconds). **Theorem 147** end to end: rule(B_α(k, ℓ)) summed from the tuples of v101 with the weight ψ̃_r (u_{j−c} replaced by Σ_i ψ̃_{r,i}·u_{j−c−i}, the lattice values of positive index from the three-term relation) equals −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)} for all components of k = 2, 3, 4, 5 (68 identities) below Q⁴⁸ (without the polynomial it fails wherever there is one). Lemma P138 (i) for r ≤ 6 and (ii) for r ≤ 7 (against γ_{r+1} it fails); Lemma P139 (i) on 15 random pairs of Laurent polynomials, and (iii) in the free module on 1, v₀, v₋₁ (v_j from the relation in both directions), r ≤ 5, κ ≤ 6; Lemma P140 (i) for j ≤ 5 with φ from v105. The proofs of Lemmas P138, P139 and Theorem 147 were read: the generating function and the telescoping of P138 (ii), the operator identity, the induction with W_r and the matching recurrence of the constants c_r = d_r, the two parts of the theorem (the first through Lemma P135 (iii) with U_{r−1}(z)(z⁻¹ − z) = z^{−r} − z^r, the second through Lemma P136 at r = 1 and the telescoping sum, where only m = r − ℓ survives). Not checked: Lemma P140 (ii) and the derivation of §4.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 4 results read line by line and tested independently, closing the `Lemma P140 (ii)` gap). `Lemma P138` (`v105` `𝒯₁`/`𝒯₂` interpolation check + (i), (ii) extended to **`r ≤ 15`** + symbolic telescoping); `Lemma P139` (iii) verified **in the free module `ℤ[s^{±1}](1, v₀, v₋₁)`** across **`88` identities (`r ≤ 7, κ ≤ 10`)**; **`Lemma P140`** ((i) `j ≤ 9`; **(ii) verified directly in the free module across `72` identities `−1 ≤ j ≤ 6, κ ≤ 8`**); `Theorem 147` verified end-to-end across all `B_α` components for `k = 2..6` (`k = 2..4` directly from `v101` tuples).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **derivation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v144, v151: k ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ, P = 2k + 1; for a component (α, β), r = (2k + 3 − α)/2 with 1 ≤ r ≤ k + 1; s = Q^{1/2}; u_j (j ∈ ℤ) the lattice values of k = 1, with u_j + Q^{j−1}u_{j−1} − Q^{j−2}u_{j−2} = 1 for every j; the series B_α = B[ψ_r] and A_α = A[φ_α] of v105 with the weights ψ_r, φ_α (closed forms: Lemma P104 of v128); the matrix C_{ℓ,ρ}, the sums 𝔑_{r,ρ} and 𝔐_ρ[w], 𝔐³_ρ[w] of v144; Y_κ(r, ρ), G_{r,ρ}, B_β(z), E(z), Θ(z), H_κ(z), U_c(z) = z^c + z^{c−2} + … + z^{−c}, L(x) = Σ γ_n xⁿ with γ_n = Σ_{j<n} Q^{j(n−1−j)} as in v151. New here:

- ψ̃_r(x) is ψ_r(x) with q replaced by 1/Q, a Laurent polynomial in x with coefficients in ℤ[Q, Q⁻¹]; ψ̃₀ = 0.
- V is the module of Laurent polynomials in x over ℤ[s, s⁻¹], η the operator (ηF)(x) = F(Qx), and

      𝒟G(x) = G(x) + Q⁻¹x(1 − x/Q)·G(x/Q),        𝐙F(x) = s·((x/Q)·F(x) + x⁻¹(F(x) − F(Qx))).

- Sym is the module of Laurent polynomials in z over ℤ[s, s⁻¹] that are invariant under z → 1/z; the H_κ, κ ≥ 0, are a basis. τ: Sym → V is the linear map with τ(H_κ) = s^{−κ}x^κ. ζ = z + 1/z.
- For a sequence v = (v_j)_{j∈ℤ} in a module over ℤ[s, s⁻¹] with v_j + Q^{j−1}v_{j−1} − Q^{j−2}v_{j−2} = 1 for all j: Λ_v is the linear map on V with Λ_v[x^e] = v_{−e}, and M_v[f] = Λ_v[τf] for f in Sym. For v = u these are Λ and M; by Theorem 144 of v149, M[f] = −½·CT[Θ·E·L(sz)·f].
- 𝒰_r = s^{1−r}U_{r−1}(z) (𝒰₀ = 0), and P_r(z) = Σ_{m=1}^{r−1} γ_m·𝒰_{r−m}(z) = Σ_{m=1}^{r−1} γ_m·s^{1+m−r}·U_{r−m−1}(z).

---

## 0. Summary

1. **Theorem 147 (proved, given Corollary 21 of v144, Theorem 144 of v149, Lemmas P135 to P137 and Theorem 146 of v151, and Lemma P104 of v128; §3).** For every k ≥ 2, every 1 ≤ ℓ ≤ k and every odd 1 ≤ α ≤ 2k + 1, with e = (β − α)/2 = r − ℓ − 1:

       rule(B_α(k, ℓ)) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}        (the sum is γ_{r−ℓ}; it is empty for e < 0).

   This is Observation M15 of v105 for the whole family B_α, for every k, and the half of Observation M30 (b) of v144 that concerns 𝔐_ρ[ψ_r]. With Theorem 113 and Corollary 9 of v105: the series B_α(k, ℓ; q) and its rule are (+𝒩⁺, −𝒩⁻) up to one Laurent polynomial read at q and at 1/Q, for all k(k+1) components.
2. **How (§1, §2).** (i) At q = 1/Q the weights satisfy ψ̃_{r+1}(x) = (x⁻¹ + x/Q)ψ̃_r(x) + (1 − x/Q)ψ̃_r(x/Q) − Q⁻¹ψ̃_{r−1}(x), and ψ̃_r(1) = γ_r (Lemma P138). (ii) For all Laurent polynomials ψ, F: [(x⁻¹ + x/Q)ψ + (1 − x/Q)ψ(x/Q)]·F = ψ·s⁻¹𝐙F + 𝒟(x⁻¹ψ·ηF), and 𝐙 is multiplication by z + 1/z seen through τ. Since Λ_v[𝒟G] = G(1) is the three-term relation, induction on r gives, for every solution v,

       Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P_r f))(x = Q)        (Lemma P139).

   (iii) For v = u the first term gives the row sum 𝔑_{r,ρ} of Theorem 146, and the second is ½CT[Θ·E·P_r·f], which the matrix C turns into ½CT[P_r(1 − z⁻²)B_β] = γ_{r−ℓ}.
3. **The series A_α: prepared here, finished in v153 (Lemma P140, proved; §4).** With x′ = x/Q the functions m_j(x′) = φ̃_{2j+3}(x′)/x′ satisfy m_j = (x′⁻¹ + x′)m_{j−1} + (1 − x′)m_{j−1}(x′/Q) − m_{j−2} with m₋₁ = m₋₂ = 1, and the same induction gives Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)·f] plus explicit constants, where τ″(H_λ) = x′^{λ+1} and M″_v[H_λ] = Q^{−λ−1}v_{−λ−1}. What is missing here is the evaluation of the sums with Q^{−λ−1}u_{−λ−1}; §4 says what it needs, and v153 does it (Theorem 148).
4. **Not done here.** The series A_α other than A₃, A₁ (Corollary 27 of v151); they are Theorem 148 of v153. No search of the literature.

---

## 1. The weights at q = 1/Q

**Lemma P138 (proved, given Lemma P104 of v128; (ii) also uses Lemma P124 of v148).**

(i) ψ̃₁ = 1, and for r ≥ 1: ψ̃_{r+1}(x) = (x⁻¹ + x/Q)·ψ̃_r(x) + (1 − x/Q)·ψ̃_r(x/Q) − Q⁻¹·ψ̃_{r−1}(x).

(ii) ψ̃_r(1) = γ_r = Σ_{i=0}^{r−1} Q^{i(r−1−i)} for every r ≥ 1.

*Proof.* (i) By Lemma P104, ψ_r = Σ_j B_{r,j}·x^{−j}(qx; q)_j with B_{r+1,j} = B_{r,j−1} + (q^{j+1} + q^{−j})B_{r,j} − q·B_{r−1,j} (Step 4 of its proof). At q = 1/Q: ψ̃_r = Σ_j B̃_{r,j}e_j with e_j(x) = Π_{i=1}^{j} (x⁻¹ − Q^{−i}) and B̃_{r+1,j} = B̃_{r,j−1} + (Q^{−j−1} + Q^j)B̃_{r,j} − Q⁻¹B̃_{r−1,j}. Since e_{j+1} = e_j·(x⁻¹ − Q^{−j−1}),

    ψ̃_{r+1} = Σ_j B̃_{r,j}·e_j·(x⁻¹ + Q^j) − Q⁻¹ψ̃_{r−1}.

Now e_j(x/Q) = Q^j·Π_{i=1}^{j} (x⁻¹ − Q^{−i−1}) = Q^j·e_j(x)·(x⁻¹ − Q^{−j−1})/(x⁻¹ − Q⁻¹), so (1 − x/Q)·e_j(x/Q) = Q^j·e_j(x) − (x/Q)·e_j(x), that is Q^j·e_j = (1 − x/Q)·e_j(x/Q) + (x/Q)·e_j. This gives (i).

(ii) Let Ψ(x, w) = Σ_{r≥1} ψ̃_r(x)·w^{r−1}. By (i), (1 − w/x)(1 − wx/Q)·Ψ(x, w) = 1 + w(1 − x/Q)·Ψ(x/Q, w). At x = Q^{−i} the factors are (1 − wQ^i)(1 − wQ^{−i−1}) and 1 − Q^{−i−1}, so, iterating from x = 1,

    T(w) := Ψ(1, w) = Σ_{n≥0} T_n(w),      T_n(w) = wⁿ·(Q⁻¹; Q⁻¹)_n / ((w; Q)_{n+1}·(w/Q; Q⁻¹)_{n+1})

(the n-th term is divisible by wⁿ). Write q = 1/Q, A_n(w) = 1 − qⁿ − qⁿw and t_n = wⁿ(q; q)_{n−1}A_n(w)/((w; Q)_n(wq; q)_n). For n ≥ 1,

    T_n(w) − Q·w²·T_{n−1}(Qw) = t_n − t_{n+1}:

with the common factor wⁿ(q; q)_{n−1}/((w; Q)_{n+1}(wq; q)_{n+1}) taken out, the left side is (1 − qⁿ) − w·q^{−n}(1 − wqⁿ)(1 − wq^{n+1}) and the right side is A_n(w)(1 − wq^{−n})(1 − wq^{n+1}) − w(1 − qⁿ)A_{n+1}(w); both are 1 − qⁿ − q^{−n}w + (1 + q)w² − q^{n+1}w³. The t_n tend to 0 in the w-adic sense, so

    T(w) − Q·w²·T(Qw) = T₀(w) + t₁ = (1 + w(1 − q − qw))/((1 − w)(1 − wq)) = (1 + w)/(1 − w).

The series Σ_{r≥1} γ_r w^{r−1} = L(w)/w satisfies the same equation, by L(x) = x²L(Qx) + x(1 + x)/(1 − x) (Lemma P124 of v148), and the equation determines the coefficients one after the other (the coefficient of wⁿ in Q·w²·T(Qw) is Q^{n−1} times the coefficient of w^{n−2} in T). ∎

*Remarks.* 1. ψ̃_r(Q) = 1 + Q⁻¹ + … + Q^{1−r}, directly from (i). 2. On the side of q the same statements read ψ_{r+1}(x) = (x⁻¹ + qx)ψ_r(x) + (1 − qx)ψ_r(qx) − q·ψ_{r−1}(x) and ψ_r(1) = Σ_{i<r} q^{−i(r−1−i)}: the value of the weight at x = 1 is the Laurent polynomial of Corollary 9 of v105 with e = r − 1, and its generating function is the series L of v148 at 1/q.

---

## 2. Multiplication by ψ̃_r and the three-term relation

**Lemma P139 (proved, given Lemma P138; (ii) uses Lemma P126 of v149).**

(i) For all Laurent polynomials ψ, F in x: [(x⁻¹ + x/Q)·ψ + (1 − x/Q)·ψ(x/Q)]·F = ψ·s⁻¹𝐙F + 𝒟(x⁻¹·ψ·ηF). For every solution v and every G in V: Λ_v[𝒟G] = G(1).

(ii) τ(ζ·f) = 𝐙·τ(f) for f in Sym, and (τf)(x = Q) = ½·CT[Θ·E·f].

(iii) For every solution v, every r ≥ 0 and every f in Sym:

    Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P_r·f))(x = Q).

*Proof.* (i) 𝒟(x⁻¹ψ·ηF) = x⁻¹ψ·ηF + Q⁻¹x(1 − x/Q)·(Q/x)·ψ(x/Q)·F = x⁻¹ψ·ηF + (1 − x/Q)ψ(x/Q)F, and ψ·s⁻¹𝐙F = (x/Q)ψF + x⁻¹ψF − x⁻¹ψ·ηF; the sum is the left side. On a monomial, 𝒟x^e = x^e + Q^{−e−1}x^{e+1} − Q^{−e−2}x^{e+2}, and Λ_v of it is v_{−e} + Q^{−e−1}v_{−e−1} − Q^{−e−2}v_{−e−2} = 1, the relation at j = −e.

(ii) ζH_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}, and 𝐙(s^{−κ}x^κ) = s^{−κ−1}x^{κ+1} + s^{1−κ}(1 − Q^κ)x^{κ−1}. For the second statement, (τH_κ)(Q) = s^κ, and CT[Θ·E·H_κ] = 2s^κ because E = Σ_λ s^λH_λ/(Q)_λ and CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ} (Lemma P135 (ii) of v151, from Lemma P126).

(iii) Let W_r(F) = ψ̃_r·F − 𝒰_r(𝐙)F for F in the image of τ, where 𝒰_r(𝐙) is the polynomial 𝒰_r in ζ applied to 𝐙; by (ii), 𝒰_r(𝐙)τf = τ(𝒰_r f). Since U_r = ζU_{r−1} − U_{r−2}, 𝒰_{r+1} = s⁻¹ζ𝒰_r − Q⁻¹𝒰_{r−1}. By Lemma P138 (i) and (i) with ψ = ψ̃_r:

    ψ̃_{r+1}F = ψ̃_r·s⁻¹𝐙F + 𝒟(x⁻¹ψ̃_r·ηF) − Q⁻¹ψ̃_{r−1}F,   so   W_{r+1}(F) = W_r(s⁻¹𝐙F) − Q⁻¹W_{r−1}(F) + 𝒟(x⁻¹ψ̃_r·ηF).

W₀ = W₁ = 0. So by induction W_r(τf) = 𝒟(G_r(f)) with G₀ = G₁ = 0 and G_{r+1}(f) = G_r(s⁻¹ζf) − Q⁻¹G_{r−1}(f) + x⁻¹ψ̃_r·ητf. The value at x = 1 of the last term is ψ̃_r(1)·(τf)(Q) = γ_r·(τf)(Q) (Lemma P138 (ii)). Hence c_r(f) := G_r(f)(1) satisfies c_{r+1}(f) = c_r(s⁻¹ζf) − Q⁻¹c_{r−1}(f) + γ_r(τf)(Q), c₀ = c₁ = 0. The functions d_r(f) = (τ(P_r f))(Q) satisfy the same recurrence, because P₀ = P₁ = 0 and

    P_{r+1} − s⁻¹ζP_r + Q⁻¹P_{r−1} = γ_r𝒰₁ + Σ_{m=1}^{r−1} γ_m(𝒰_{r+1−m} − s⁻¹ζ𝒰_{r−m} + Q⁻¹𝒰_{r−1−m}) = γ_r.

So c_r = d_r, and Λ_v[ψ̃_rτf] = Λ_v[τ(𝒰_r f)] + Λ_v[𝒟G_r(f)] = M_v[𝒰_r f] + c_r(f). ∎

*Remarks.* 1. (iii) uses only the three-term relation: it holds for every solution, and the constant comes from the 1 on its right side. `bfamily.py` part 3 checks it in the free module on 1, v₀, v₋₁. 2. In the notation of Lemma P104 the map that sends ψ_m to its target D_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²) is, at q = 1/Q and in the variable y = x/s, the passage from multiplication by ψ̃_m to s^{1−m}U_{m−1}(y): the lemma says that on the lattice values this passage is exact up to the constants (τ(P_m f))(Q). 3. The lattice values of positive index enter here for the first time since v105 (the weights have negative powers of x); nothing about them is needed beyond the relation.

---

## 3. The theorem

**Theorem 147 (proved, given Corollary 21 of v144, Theorem 144 of v149, Lemmas P135, P136, P137 and Theorem 146 of v151, and Lemma P104 of v128).** For k ≥ 2, 1 ≤ ℓ ≤ k, odd 1 ≤ α ≤ 2k + 1, r = (2k + 3 − α)/2 and e = (β − α)/2 = r − ℓ − 1:

    rule(B_α(k, ℓ)) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}.

*Proof.* By Corollary 21 (a) of v144, rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r], and by the definitions (v144, Lemma P135 (i) of v151, Q^{−κ/2}x^κ = τ(H_κ))

    𝔐_ρ[ψ_r] = Σ_{κ≥0} Q^{−κ/2}·Y_κ(1, ρ)·Λ[x^κψ̃_r]/(Q)_κ = Σ_κ Y_κ(1, ρ)·Λ[ψ̃_r·τH_κ]/(Q)_κ.

By Lemma P139 (iii) with v = u and f = H_κ, Λ[ψ̃_r·τH_κ] = s^{1−r}M[U_{r−1}H_κ] + ½CT[Θ·E·P_r·H_κ]. Both parts are summable against Y_κ(1, ρ)/(Q)_κ: U_{r−1}H_κ and P_rH_κ are combinations of the H_λ with λ ≥ κ − r + 1, and M[H_λ] = s^{−λ}u_{−λ}, ½CT[Θ·E·H_λ] = s^λ have orders at least λ/2.

*The first part.* As in the proof of Lemma P137 (i) of v151, with M[f] = −½Σ_n γ_n sⁿ Σ_i E_i·CT[Θ·z^{n+i}f] and CT[Θ·z^N·U_{r−1}H_κ] = Σ_{m=0}^{r−1} μ_{N+r−1−2m,κ}, Lemma P135 (iii) gives

    Σ_κ Y_κ(1, ρ)·M[U_{r−1}H_κ]/(Q)_κ = −½Σ_n γ_n sⁿ·CT[zⁿ·E·U_{r−1}·G_{1,ρ}] = −½Σ_n γ_n sⁿ·CT[zⁿ·E·G_{r,ρ}] = 𝔑_{r,ρ},

because U_{r−1}(z)(z⁻¹ − z) = z^{−r} − z^r. By Theorem 146, s^{1−r}Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −𝒩⁻_{(α,β)}.

*The second part.* In the same way Σ_κ Y_κ(1, ρ)·½CT[Θ·E·P_rH_κ]/(Q)_κ = ½CT[P_r·E·G_{1,ρ}], and by Lemma P136 with r = 1, Σ_ρ C_{ℓ,ρ}·E·G_{1,ρ} = (1 − z⁻²)B_β(z). For c ≥ 0 the sum telescopes: CT[U_c(z)(1 − z⁻²)B_β(z)] = Σ_{i=0}^{c} (b_β(c − 2i) − b_β(c − 2i − 2)) = b_β(c) − b_β(−c − 2). So

    ½CT[P_r(1 − z⁻²)B_β] = ½Σ_{m=1}^{r−1} γ_m·s^{1+m−r}·(b_β(r − m − 1) − b_β(m − r − 1)).

Here 1 ≤ r − m ≤ k, and b_β(n) ≠ 0 only for n + 1 ≡ ±ℓ mod P; among the integers of absolute value at most k these are n + 1 = ±ℓ, with b_β(ℓ − 1) = s^{ℓ−1} and b_β(−ℓ − 1) = −s^{ℓ−1} (v151, proof of Lemma P136). So only m = r − ℓ contributes, if r − ℓ ≥ 1, and the value is ½γ_{r−ℓ}·s^{1−ℓ}·2s^{ℓ−1} = γ_{r−ℓ} = Σ_{i=0}^{e} Q^{i(e−i)}. ∎

**What follows.** (a) Observation M15 of v105 holds for B_α for every k and every component. (b) For every component, Σ_ρ C_{ℓ,ρ}(𝔐_ρ[ψ_r] − Q^{−(r−1)/2}𝔑_{r,ρ}) = Σ_{i=0}^{r−ℓ−1} Q^{i(r−ℓ−1−i)}, the relation at the end of v144 §2; it comes from the three-term relation, as guessed there. (c) For k = 2 the series B₃(2, ℓ), B₁(2, ℓ) of v150 §8 item 2 are settled; A₅(2, ℓ) is not.

---

## 4. The series A_α: what is prepared

By the definitions of v144 and Lemma P135 (i), with x′ = x/Q and ρ′ = k + 1 − ρ,

    𝔐³_ρ[φ_α] = Q^{−ρ/2}·Σ_{κ≥0} Y_κ(1, ρ′)·Λ[φ̃_α(x′)·x′^κ]/(Q)_κ        (derivation; the case φ₁ = x is the definition of 𝔐³_ρ),

where φ̃_α is φ_α at q = 1/Q. Let m_j(x′) = φ̃_{2j+3}(x′)/x′ for j ≥ −1 (m₋₁ = 1, m₀ = 1/x′) and m₋₂ = 1.

**Lemma P140 (proved, given Lemma P104 of v128).** (i) For j ≥ 0: m_j(x′) = (x′⁻¹ + x′)·m_{j−1}(x′) + (1 − x′)·m_{j−1}(x′/Q) − m_{j−2}(x′).

(ii) Let τ″: Sym → V be the linear map with τ″(H_λ) = x′^{λ+1}, M″_v[f] = Λ_v[τ″f] (so M″_v[H_λ] = Q^{−λ−1}v_{−λ−1}), and Σ(f) the sum of the coefficients of f in the basis H_λ. For every solution v, every j ≥ −1 and every f in Sym:

    Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)·f] + Σ_{i=−1}^{j−1} m_i(x′ = 1/Q)·Σ(U_{j−1−i}·f).

*Proof.* (i) By Lemma P104, φ_{2j+3} − x = Σ_i A_{j,i}ν_i with ν_i = x^{−i}(x; q)_{i+1} and A_{j,i} = δ_{i,0} + A_{j−1,i−1} + (q^{i+1} + q^{−i−1})A_{j−1,i} − A_{j−2,i}. Since ν_{i+1} = ν_i(x⁻¹ − q^{i+1}) and q^{−i−1}ν_i(x) = q⁻¹(1 − x)ν_i(qx) + x·ν_i(x), the functions Φ_j = φ_{2j+3} − x satisfy Φ_j = (1 − x) + (x⁻¹ + x)Φ_{j−1} + q⁻¹(1 − x)Φ_{j−1}(qx) − Φ_{j−2}. Dividing by x, adding 1 and putting q = 1/Q gives (i); the terms without m cancel. (ii) As in Lemma P139: in the variable x, with 𝐙″F = (x/Q)F + x⁻¹(Q·F − ηF), the identity [(Q/x + x/Q)ψ + (1 − x/Q)ψ(x/Q)]·F = ψ·𝐙″F + 𝒟(x⁻¹ψ·ηF) holds, 𝐙″τ″f = τ″(ζf), and (τ″f)(x = Q) = Σ(f). The polynomials U_{j+1} − U_j satisfy the recurrence of the m_j with the same two starting values 1, 1, and the constants satisfy c_j(f) = c_{j−1}(ζf) − c_{j−2}(f) + m_{j−1}(1/Q)·Σ(f) with c₋₁ = c₋₂ = 0, whose solution is the sum stated. ∎

**What is missing (derivation; nothing of this paragraph is proved here; it is carried out in v153, where the product of theta series turns out to be that of Lemma P136 at the argument z/s).** To finish as in §3 one needs Σ_κ Y_κ(c, ρ′)·Q^{−κ−1}u_{−κ−1}/(Q)_κ for the rows c, and the sums Σ_κ Y_κ(c, ρ′)/(Q)_κ. With Theorem 144 the first leads to the moments Σ_κ s^{−κ}Y_κ(c, ρ′)μ_{N,κ+1}/(Q)_κ, in which the index is raised and a power of s is inserted. On the q-Hermite polynomials this is the Askey–Wilson divided difference: the map H_κ ↦ s^{1−κ}(1 − Q^κ)H_{κ−1} is f(z) ↦ s·(f(z/s) − f(sz))/(z − z⁻¹) (classical, from memory; not checked here), so these moments should be ½s(s^{−N} − s^N)·CT[U_{N−1}·G_{c,ρ′}], partial sums of the coefficients of G_{c,ρ′}. Since N^{(k)}(ρ, 2ℓ) = N^{(k)}(k + 1 − ρ, β), the sum over ρ is then again a product of two theta series, now with the characteristic β/2 and with the theta series Σ_m (−1)^m Q^{m(m+1)/2}z^m in place of J, and E(z) times that series at sz and at z/s is a monomial. So the same mechanism should give double sums of signed powers of Q; the folding and the polynomial −Σ_{i=1}^{d−1} Q^{i(d−i)} remain to be done.

---

## 5. Numerics

`psi_star/v152/bfamily.py` (python-flint and exact rational arithmetic; 7 seconds with the defaults, 80 seconds with `7 50`).

| Part | What | Range |
| --- | --- | --- |
| 1 | Lemma P138 (i) against the closed form of Lemma P104; (ii); the telescoping identity | r < 14; r < 28; n ≤ 8 |
| 2 | Lemma P139 (i) on random Laurent polynomials; (ii) | 40 pairs; κ < 16 |
| 3 | Lemma P139 (iii) in the free module on 1, v₀, v₋₁ | r ≤ 8, κ ≤ 12: 104 identities |
| 4 | Theorem 147 from the definitions: the lattice values of all indices by the three-term relation from the cone sums of k = 1, the sums 𝔐_ρ[ψ_r], the matrix C, against the cone sums of k and the polynomial | 2 ≤ k ≤ 5: 68 identities below Q³⁰; 2 ≤ k ≤ 7: 166 identities below Q⁵⁰ |
| 5 | Lemma P140 (i), (ii) | j < 10; −1 ≤ j ≤ 5, κ ≤ 9: 70 identities |

Part 4 is the statement that v144 had verified (Observation M30 (b) for 𝔐_ρ[ψ_r], 2 ≤ k ≤ 8, below Q¹⁵⁰), computed again with other code.

---

## 6. Remarks

1. **How the proof was found.** In the free module on 1, v₀, v₋₁ the difference Q^{−κ/2}Λ[x^κψ̃_r] − Q^{−(r−1)/2}M[U_{r−1}H_κ] has no component along v₀, v₋₁ (computed for r ≤ 5, κ ≤ 6), so it is a constant c_{r,κ}; c_{2,κ} = s^κ and c_{3,κ} = s^{κ−2} + 3s^κ − s^{3κ−2} are ½CT[Θ·E·p·H_κ] with p = 1 and p = 2 + s⁻¹(z + 1/z). The operator identity of Lemma P139 (i) explains both facts.
2. **What did not work, or was not needed.**

| What was tried | Test and outcome | What it rules out |
| --- | --- | --- |
| A special solution of the three-term relation in closed form, to compute the constants with it | Power series ansatz in Q^j and in Q^{−j}: the first gives 1/(1 − Q^{j−2}(1 − Q)), not in the module; the second is inconsistent | No elementary special solution; the constants are found from the operator identity instead |
| A linear functional on V that is an evaluation and kills the image of 𝒟 | Sums of evaluations at x = Q^{−n} or x = Q^n with the weights forced by 𝒟 diverge on Laurent polynomials | The rule is not an evaluation; this is the divergence of the series at 1/Q in another form |
| Expanding ψ̃_r in the basis e_j = Π(x⁻¹ − Q^{−i}) and treating each e_j (shift formulas Λ[e_j x^κ] = ±Q^{…}u_{2j−κ} + constants, and M[(sz)_j(s/z)_j H_κ] = s^{(2j−1)κ−2j(j−1)}u_{2j−κ} + constants) | Both formulas were derived by induction on j (not written out here); the second was compared with a computation in the free module for j ≤ 3, κ ≤ 5. The constants are unwieldy | Not needed: the recurrence in r does it in one step. The second formula extends Theorem 144 to lattice values of positive index |
| ψ̃_r(1) = γ_r from the recurrence at the points x = Q^m | The recurrence at x = 1 needs the value at x = 1/Q, and so on downwards; at x = Q^m, m ≥ 1, it closes but does not reach x = 1 | The generating function in r and the telescoping of Lemma P138 (ii) are needed |
| For A_α: the same induction in the normalisation τ(H_κ) = s^{−κ}x^κ | The operator that appears is s⁻¹𝐙 + (Q − 1)x⁻¹, which does not preserve the image of τ | A_α needs the map τ″ with the index raised (Lemma P140), which leads to Q^{−λ−1}u_{−λ−1} |

3. **The polynomial.** Σ_{i=0}^{e} Q^{i(e−i)} = γ_{e+1}: the Laurent polynomials of Observation M15 for the family B are the coefficients of the series L of v148, which also carries the lattice values (Theorem 144). On the side of q they are the values ψ_m(1).

---

## 7. Open

1. The series A_α for 5 ≤ α ≤ 2k + 1: §4. First the moments with the raised index (the Askey–Wilson operator), then the product of theta series with characteristic β/2, then the folding. (Done in v153: Theorem 148.)
2. A check of this addendum by the second instance.
3. Whether Theorem 147 or Lemma P139 are in the literature. No search was made.

## Scripts

`psi_star/v152/bfamily.py` (the five parts of §5), `run_log.txt`, `run_log_7_50.txt`, `README.md`.
