# Mock theta search: addendum v202 (the middle rows of the second family: a tilted series for every row, with weights that come from the lattice relation, and its rule, −½𝒩⁻ + γ̃_{r−ℓ}, for every k; at q the tilted series diverge)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v201.md`. Task: the rows 2 ≤ r ≤ k of Theorem 208 of v198 (open item 4 of v200): which series belong to them.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v202/check_v202.py`, own code; the rule of v196 §4 from its definition, the lattice values A_j from their double sums and the cone sums are those of my check of v196, taken by name, with the tilt V_{j−c} → Σ_i w_i(1/Q)·V_{j−c+i} added here; sympy for the weights; nothing from `middle.py`; 30 seconds). The proofs were read: Lemma P220 (one use of (E)), Lemma P221 (the induction for (i), the functional equation of Ψ(x, w) and the telescoping for (ii)), Lemma P222 (the recurrence of W_r and of d_r through P̃_r), Theorem 214 (the collapse as in Corollary 21 of v144, the first part through Theorem 211 of v200 and Theorem 208 of v198, the second part as in Theorem 147 of v152, and k = 1); no gap. Tested: ψ̃₂, ψ̃₃ and ψ₂, ψ₃, ψ₄ as printed; **Lemma P221** (i), (ii) for r ≤ 10, the equation of Ψ (w⁰ to w⁹), the telescoping step T_n(w) − Qw·T_{n−1}(Qw) = t_n − t_{n+1} for n ≤ 5 and T₀ + t₁ = 1/(1 − w), as rational functions; the lattice values satisfy (R₂) for −8 ≤ e ≤ 13; **Lemma P220** for v = V and for a second solution V + h (h a solution of the homogeneous relation) at 12 random pairs (m, F), exact below Q²⁸; **Lemma P222** for the same two solutions, 0 ≤ r ≤ 6, κ ≤ 6 (98 cases), with τ computed by expanding in the basis H_κ, exact below Q²⁵; **Theorem 214** from the definition of the rule, k = 1, 2, 3, all ℓ, 1 ≤ r ≤ k + 1 (20 identities, exact below Q¹¹⁴, Q⁵⁴, Q²⁸), the six rows r = k + 2 of §5 as well, and rule(F₄) + 2·rule(B²_{k+1}) = 2γ̃_{k+1−ℓ} ((b) of “What follows”); **Observation M80** for r ≤ 6, with 𝒯 applied in three different spanning families (j′ = 0, j = 0, j = ⌊J/2⌋), which also shows that 𝒯 is consistent on ψ_r. Not tested: the formal Hecke form of §4 (a derivation). My slips: a dict literal {2: 1, e + 2: 1} for Q² + Q^{e+2} lost a term at e = 0, so (R₂) and the second solution failed at first; and the tilted V2 called itself.

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemmas P220–P222, Theorem 214, and Observation M80. **Extensions:** Lemma P221 (i)–(ii) checked symbolically through **`r = 16`** (+ telescoping `n ≤ 5`); Lemma P220 (`12` pairs) and Lemma P222 (`84` cases) checked on both `V` and a generic perturbed solution `V + h` of `(R₂)`; **Theorem 214 extended directly from the tilted `v101` tuple rule to `k = 4`** (`46` identities for `k = 1..4`, plus adversarial boundary `k = 1, r = 4, 5` confirming exact polynomial shifts `Q` and `Q² + Q³`); and **Observation M80 verified in exact `ℤ[x^{±1}, q^{±1}]` through `r = 12`**.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**, **derivation**.

Notation of v152, v196, v198 to v200. k ≥ 1, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ, (p, P) = (2k + 2, 2k + 1); s = Q^{1/2}; V_j (j ∈ ℤ) the lattice values of the second family, with the relation (Lemma P209 (i) of v196)

    (R₂)   V_{−e−2} = (Q² + Q^{e+2})·V_{−e} − Q^{e+2}      for every integer e;

γ̃_n = Σ_{b=0}^{n−1} Q^{b(2n−1−b)/2} for n ≥ 1 and γ̃_n = 0 for n ≤ 0. From v152: V is the module of Laurent polynomials in x over ℤ[s, s⁻¹], (ηF)(x) = F(Qx), 𝐙F(x) = s·((x/Q)F(x) + x⁻¹(F(x) − F(Qx))); Sym the symmetric Laurent polynomials in z, with the basis H_κ; τ: Sym → V with τ(H_κ) = s^{−κ}x^κ, so that τ(ζf) = 𝐙τ(f) for ζ = z + 1/z and (τf)(x = Q) = ½CT[Θ·E·f] (Lemma P139 (ii) of v152); U_c(z) = z^c + z^{c−2} + … + z^{−c}, 𝒰_r = s^{1−r}U_{r−1} (𝒰₀ = 0). New here:

- A *solution* is a sequence v = (v_j)_{j∈ℤ} of power series in Q that satisfies (R₂). Λ_v is the linear map on V with Λ_v[x^e] = v_{−e}, and M_v[f] = Λ_v[τf]. For v = V these are Λ and M; by Theorem 211 of v200, M[f] = −½CT[Θ·E·L̃(sz)·f] for f in Sym.
- For a Laurent polynomial m(x): 𝒵̃m(x) = s·((x/Q + 1/x)·m(x) − (x/Q − Q/x)·m(x/Q)).
- The weights: ψ̃₀ = 0, ψ̃₁ = 1, ψ̃_{r+1} = s⁻¹𝒵̃ψ̃_r − Q⁻¹ψ̃_{r−1}, that is

      ψ̃_{r+1}(x) = (x/Q + 1/x)·ψ̃_r(x) − (x/Q − Q/x)·ψ̃_r(x/Q) − Q⁻¹·ψ̃_{r−1}(x).

  ψ̃₂ = (1 + Q)/x, ψ̃₃ = (1 + Q)(1 + Q²)/x² − Q. ψ_r(x) is ψ̃_r with Q replaced by 1/q: ψ₂ = (1 + q)/(qx), ψ₃ = (1 + q)(1 + q²)/(q³x²) − 1/q.
- The tilted series: for a Laurent polynomial w(x) = Σ_i w_i(q)x^{−i}, B²[w] = Σ_{n≥0} (−1)ⁿ(q²; q²)_n·w(qⁿ)·H_n(k, ℓ; 0; q), and B²_r = B²[ψ_r]. B²₁ = F₂(k, ℓ). rule(B²[w]) is the rule of v196 §4 for F₂ with V_{j−c} replaced by Σ_i w_i(1/Q)·V_{j−c+i} (the factor q^{−in} is Q^{in} at q = 1/Q and shifts the lattice point by i), as in v105 for the first family.
- P̃_r = Σ_{m=1}^{r−1} γ̃_m·𝒰_{r−m}.

---

## 0. Summary

1. **Theorem 214 (proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151; §3).** For every k ≥ 1, 1 ≤ ℓ ≤ k and 1 ≤ r ≤ k + 1:

       rule(B²_r(k, ℓ)) = −½·𝒩⁻_{(2k+2−2r, β)} + γ̃_{r−ℓ}.

   So every row of Theorem 208 of v198 is the rule of a series: the row r belongs to B²_r, up to the polynomial γ̃_{r−ℓ} (which is 0 for r ≤ ℓ). r = 1 is F₂. This is the counterpart of Theorem 147 of v152 (rule(B_α) = −𝒩⁻ + γ_{r−ℓ}).
2. **Lemma P220 (proved; §1).** For every solution v and all Laurent polynomials m, F: Λ_v[m·𝐙F] = Λ_v[(𝒵̃m)·F] − s·m(1)·F(Q). With m = 1: multiplication by z + 1/z on the side of the constant terms is the shift by one lattice point with the factor 1 + Q, Λ_v[𝐙F] = s(1 + Q)·Λ_v[x⁻¹F] − s·F(Q).
3. **Lemma P221 (proved; §1).** ψ̃_r contains only the powers x^{−i} with 0 ≤ i ≤ r − 1 and i ≡ r − 1 mod 2, and ψ̃_r(1) = γ̃_r.
4. **Lemma P222 (proved; §2).** For every solution v, every r ≥ 0 and every f in Sym: Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P̃_r·f))(x = Q).
5. **Observation M80 (verified here for r ≤ 7; proved in v203, Corollary 65 there; §4).** ψ_r is the weight that the formal Bailey transform with ρ₁ = q^{1+j}, ρ₂ = −q^{1+j′} assigns to the target x^{1−r}(1 − q^r x^{2r})/(1 − qx²) of v105. With it B²_r has, formally, the Hecke form of the coset α = 2k + 2 − 2r, equal to ½𝒩⁺_{(α,β)} + γ̃_{r−ℓ}(1/q) (derivation). For r ≥ 2 the argument of Bailey's lemma is −q^{1−r}, outside its range, and B²_r diverges for |q| < 1: the middle cosets have a series at 1/Q and none of this kind at q.
6. **A second series for the component of F₄.** For r = k + 1: rule(B²_{k+1}) = −½𝒩⁻_{(0,β)} + γ̃_{k+1−ℓ}, and rule(F₄) = 𝒩⁻_{(0,β)} (Corollary 63 of v200).

---

## 1. The lattice relation as an operator

For G = x^e, (R₂) reads Λ_v[x²G − Q²G − Q²·ηG] = −Q²·G(Q). So for every Laurent polynomial G and every solution v:

    (E)   Λ_v[ηG] = Λ_v[(x²/Q² − 1)·G] + G(Q).

**Lemma P220 (proved).** For every solution v and all Laurent polynomials m, F: Λ_v[m·𝐙F] = Λ_v[(𝒵̃m)·F] − s·m(1)·F(Q).

*Proof.* m·𝐙F = s(x/Q + 1/x)·mF − s·m·x⁻¹·ηF, and m(x)·x⁻¹·(ηF)(x) = (ηg)(x) for g(x) = m(x/Q)·(Q/x)·F(x). By (E), Λ_v[ηg] = Λ_v[(x²/Q² − 1)g] + g(Q) = Λ_v[(x/Q − Q/x)·m(x/Q)·F] + m(1)·F(Q). ∎

Against the first family (Lemma P139 (i) of v152): there the relation has three terms and η is removed by a second operator 𝒟; here (E) removes η at once.

**Lemma P221 (proved).** (i) ψ̃_r is a combination of the x^{−i} with 0 ≤ i ≤ r − 1, i ≡ r − 1 mod 2, with coefficients in ℤ[Q, Q⁻¹]. (ii) ψ̃_r(1) = γ̃_r for every r ≥ 1.

*Proof.* (i) On x^{−i}: (x/Q + 1/x)x^{−i} − (x/Q − Q/x)Qⁱx^{−i} = (1 + Q^{i+1})·x^{−i−1} + Q⁻¹(1 − Qⁱ)·x^{1−i}, and the second term is 0 for i = 0. Induction on r.

(ii) Let Ψ(x, w) = Σ_{r≥1} ψ̃_r(x)w^{r−1}. The recurrence gives (1 − w/x)(1 − wx/Q)·Ψ(x, w) = 1 − w·(x/Q − Q/x)·Ψ(x/Q, w). At x = Q^{−i} the factors are (1 − wQⁱ)(1 − wQ^{−i−1}) and Q^{−i−1}(1 − Q^{2i+2}). Iterating from x = 1, as power series in w,

    T(w) := Ψ(1, w) = Σ_{n≥0} T_n(w),      T_n(w) = (−w)ⁿ·Q^{−n(n+1)/2}·(Q²; Q²)_n / ((w; Q)_{n+1}·Π_{i=1}^{n+1} (1 − wQ^{−i})).

Let t_n = (−w)ⁿ·Q^{−n(n+1)/2}·(Q²; Q²)_{n−1}/((w; Q)_n·Π_{i=1}^{n} (1 − wQ^{−i})) for n ≥ 1. Then T_n(w) − Qw·T_{n−1}(Qw) = t_n − t_{n+1} for n ≥ 1: with the common factor (−w)ⁿQ^{−n(n+1)/2}(Q²; Q²)_{n−1}/((w; Q)_{n+1}Π_{i=1}^{n+1}(1 − wQ^{−i})) taken out, the left side is (1 − Q^{2n}) + Q^{2n}(1 − wQ^{−n})(1 − wQ^{−n−1}) and the right side is (1 − wQⁿ)(1 − wQ^{−n−1}) + wQ^{−n−1}(1 − Q^{2n}); both are 1 − wQⁿ − wQ^{n−1} + w²/Q. The t_n tend to 0 in the w-adic sense, so

    T(w) − Qw·T(Qw) = T₀(w) + t₁ = (1 − w/Q)/((1 − w)(1 − w/Q)) = 1/(1 − w).

The series Σ_{r≥1} γ̃_r w^{r−1} = L̃(w)/w satisfies the same equation (L̃(x) = x/(1 − x) + x·L̃(Qx), v198 §2), and the equation determines the coefficients one after the other. ∎

## 2. Multiplication by ψ̃_r

**Lemma P222 (proved).** For every solution v, every r ≥ 0 and every f in Sym:

    Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P̃_r·f))(x = Q).

*Proof.* For F in the image of τ let W_r(F) = Λ_v[ψ̃_r·F] − Λ_v[𝒰_r(𝐙)F], where 𝒰_r(𝐙) is the polynomial 𝒰_r in ζ applied to 𝐙; 𝒰_r(𝐙)τf = τ(𝒰_r f), so Λ_v[𝒰_r(𝐙)τf] = M_v[𝒰_r f]. W₀ = W₁ = 0. By the definition of the weights and Lemma P220 with m = ψ̃_r,

    Λ_v[ψ̃_{r+1}F] = s⁻¹Λ_v[(𝒵̃ψ̃_r)F] − Q⁻¹Λ_v[ψ̃_{r−1}F] = s⁻¹Λ_v[ψ̃_r·𝐙F] + ψ̃_r(1)·F(Q) − Q⁻¹Λ_v[ψ̃_{r−1}F],

and 𝒰_{r+1}(𝐙) = s⁻¹𝒰_r(𝐙)𝐙 − Q⁻¹𝒰_{r−1}(𝐙) for r ≥ 1 (from U_r = ζU_{r−1} − U_{r−2}). With Lemma P221 (ii):

    W_{r+1}(F) = s⁻¹W_r(𝐙F) − Q⁻¹W_{r−1}(F) + γ̃_r·F(Q).

So c_r(f) = W_r(τf) satisfies c_{r+1}(f) = c_r(s⁻¹ζf) − Q⁻¹c_{r−1}(f) + γ̃_r·(τf)(Q), c₀ = c₁ = 0. The functions d_r(f) = (τ(P̃_r f))(Q) satisfy the same recurrence, because P̃₀ = P̃₁ = 0 and P̃_{r+1} − s⁻¹ζP̃_r + Q⁻¹P̃_{r−1} = γ̃_r𝒰₁ + Σ_{m=1}^{r−1} γ̃_m(𝒰_{r+1−m} − s⁻¹ζ𝒰_{r−m} + Q⁻¹𝒰_{r−1−m}) = γ̃_r. So c_r = d_r. ∎

This is Lemma P139 (iii) of v152 with γ̃ for γ; the proof is shorter because of (E).

## 3. The theorem

**Theorem 214 (proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151).** For k ≥ 1, 1 ≤ ℓ ≤ k and 1 ≤ r ≤ k + 1: rule(B²_r(k, ℓ)) = −½·𝒩⁻_{(2k+2−2r, β)} + γ̃_{r−ℓ}.

*Proof.* Let k ≥ 2. *The collapse.* As in Corollary 21 (a) of v144, the rule is linear in the weight and the collapse does not touch the lattice values, so rule(B²[w]) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[w], where 𝔐_ρ[w] is 𝔑_{1,ρ}[V] with V_{−κ} replaced by Σ_i w_i(1/Q)V_{−κ+i}; with Lemma P135 (i) of v151,

    𝔐_ρ[ψ_r] = Σ_{κ≥0} Y_κ(1, ρ)·Λ[ψ̃_r·τH_κ]/(Q)_κ.

(The collapse needs the summability of the terms; the V_j with j ≤ 0 have order at least −j, the finitely many V_j with 0 < j ≤ r − 1 are power series, and Theorem 141 of v145 uses nothing else, as in v198 §4.) By Lemma P222 with f = H_κ, Λ[ψ̃_r·τH_κ] = s^{1−r}M[U_{r−1}H_κ] + ½CT[Θ·E·P̃_r·H_κ]; both parts are summable against Y_κ(1, ρ)/(Q)_κ, as in v152 §3.

*The first part.* M[f] = −½CT[Θ·E·L̃(sz)·f] (Theorem 211 of v200). As in the proof of Theorem 147 of v152, with Lemma P135 (iii) of v151 and U_{r−1}(z)(z⁻¹ − z) = z^{−r} − z^r:

    Σ_κ Y_κ(1, ρ)·M[U_{r−1}H_κ]/(Q)_κ = −½Σ_n γ̃_n sⁿ·CT[zⁿ·E·G_{r,ρ}] = 𝔑_{r,ρ}[V],

and s^{1−r}·Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½𝒩⁻_{(2k+2−2r,β)} (Theorem 208 of v198 with Theorem 211 of v200).

*The second part.* As at the end of the proof of Theorem 147 of v152, with γ̃ for γ: Σ_ρ C_{ℓ,ρ}·Σ_κ Y_κ(1, ρ)·½CT[Θ·E·P̃_rH_κ]/(Q)_κ = ½CT[P̃_r(1 − z⁻²)B_β] = ½Σ_{m=1}^{r−1} γ̃_m s^{1+m−r}(b_β(r − m − 1) − b_β(m − r − 1)), and for 1 ≤ r − m ≤ k only m = r − ℓ contributes, with the value γ̃_{r−ℓ} (b_β(ℓ − 1) = s^{ℓ−1}, b_β(−ℓ − 1) = −s^{ℓ−1}). This step does not depend on the family: P = 2k + 1 and B_β are the same.

k = 1: the rule of B²[w] is Λ[w̃] (v196 §4), so rule(B²_r) = Λ[ψ̃_r] = M[𝒰_r] + (τP̃_r)(Q) by Lemma P222 with f = 1. For r = 1 this is V₀ = −½𝒩⁻_{(2,1)}; for r = 2 it is s⁻¹M[H₁] + γ̃₁ = Q⁻¹V₋₁ + 1 = −½𝒩⁻_{(0,1)} + 1 (Corollary 62 of v200). ∎

**What follows.** (a) Σ_ρ C_{ℓ,ρ}·(𝔐_ρ[ψ_r] − Q^{−(r−1)/2}·𝔑_{r,ρ}[V]) = γ̃_{r−ℓ}: the tilt by ψ_r turns the first row into the row r up to a polynomial, and the polynomial comes from the inhomogeneous term of (R₂). (b) rule(F₄) + 2·rule(B²_{k+1}) = 2γ̃_{k+1−ℓ}.

## 4. The weights and Bailey's lemma

**Observation M80 (verified here for r ≤ 7; proved in v203, Corollary 65 there).** Let 𝒯 be the linear map on the Laurent polynomials in x⁻¹ with

    𝒯[x^{−J}(xq; q)_j(−xq; q)_{j′}] = (q^{J(J+1)/2}/(−q; q)_J)·x^{−J}·(xq^{1−j}; q)_{2j}·(−xq^{1−j′}; q)_{2j′},      J = j + j′.

Then 𝒯ψ_r = x^{1−r}(1 − q^r x^{2r})/(1 − qx²), the target D_r of v105 §1.

*Where 𝒯 comes from (derivation).* Bailey's lemma with a = q, ρ₁ = q^{1+j}, ρ₂ = −q^{1+j′} and the pair of the paper relative to q (v105 §1) reads, term by term, B²[x^{−J}(xq)_j(−xq)_{j′}] = ½·Σ_n (−1)ⁿ·(𝒯[…])(qⁿ)·(1 − q^{2n+1})·q^{(k+1)n²+kn}·Σ_{|ν|≤n} (−1)^ν q^{−(Pν²+βν)/2}; the weights x^{−J}(xq)_j(−xq)_{j′} with J ≤ J₀ span the Laurent polynomials with exponents in [−J₀, 0], and their images those with exponents in [−J₀, J₀] that are invariant under x → 1/(qx). The argument of the lemma is aq/(ρ₁ρ₂) = −q^{−J}. For J = 0 it is −1, the case of F₂ in the paper (a limit). For J ≥ 1 the lemma does not apply, and the left side diverges for |q| < 1 (its terms grow like q^{−Jn}).

*The formal Hecke form (derivation).* With 𝒯ψ_r = D_r the right side is ½Σ_{n≥0}Σ_{|ν|≤n} (−1)^{n+ν}q^{pn²/2+αn/2−(Pν²+βν)/2}(1 − q^{r(2n+1)}) with α = p − 2r, which by the argument of Corollary 9 of v105 (here p − P = 1 and the cone has no edge) is ½𝒩⁺_{(α,β)} + ½Σ_{i=0}^{β−α} q^{−i(β−α−i)/2} for α < β and ½𝒩⁺_{(α,β)} for α > β; the sum is 2γ̃_{r−ℓ} at Q = 1/q. So formally B²_r is (+½𝒩⁺, −½𝒩⁻) up to γ̃_{r−ℓ} read at 1/q and at Q, the pattern of the first family; but only the half at 1/Q is a statement about a series.

## 5. Numerics

`psi_star/v202/middle.py`, 13 seconds; exact (sympy for the weights).

| | statement | result |
|---|---|---|
| 1 | Observation M80, r ≤ 7 | symbolic |
| 2 | Lemma P221: ψ̃_r(1) = γ̃_r and the powers of x, r ≤ 9; the identity in the proof of (ii) | symbolic |
| 3 | Lemma P222 for v = V, r ≤ 5, κ ≤ 6 (35 cases), V_j from the double sums | exact below Q⁴⁸ |
| 4 | Theorem 214: the rule from its definition (sums over tuples, lattice values) against the cone sums, k = 1, 2, 3, all ℓ, 1 ≤ r ≤ k + 2 (26 identities) | exact below Q¹⁵⁰, Q⁶⁰, Q³⁶ |

The rows r = k + 2 (α = −2, the coset of α = 2) also satisfy the formula in these cases; they are outside the theorem (Theorem 208 has r ≤ k + 1).

## 6. Remarks

1. **The weights.** ψ₄ = (1 + q)²(1 + q²)(1 − q + q²)/(q⁶x³) − (1 + q)(1 + q²)/(q⁴x). For r ≤ 6 the coefficient of x^{−(r−1−2t)} is ± a power of q times (−q; q)_{r−1−2t} times a Gaussian binomial in q² (computed; the closed form is Lemma P223 of v203). The factors 1 + qⁱ are what the positive lattice points need: V_{j+2} = (V_j + Q^{−j})/(Q² + Q^{−j}), so for instance (1 + Q)(1 + Q²)·V₂ = (1 + Q)(V₀ + 1).
2. **What did not work, and what was not done.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the rows r ≥ k + 3 | k = 1, r = 4, …, 7: the rule differs from −½𝒩⁻_{(4−2r,1)} + γ̃_{r−1} by a polynomial (Q for r = 4, Q² + Q³ for r = 5) | beyond r = k + 2 the coset leaves the range of Theorem 208 and the polynomial changes; not examined |
| series at q for the middle cosets | Bailey's lemma with ρ₂ = −ρ₁ needs \|q^{−J}\| < 1 (derivation) | within this construction none; tilts q^{+in}, which converge, have images that are not Laurent polynomials (not examined) |
| the family with H_n(k, ℓ; 1; q) (the series of F₄ with weights) | not done | the counterpart of Theorem 148 of v153 is open |

## 7. Open

1. The check by the second instance.
2. The tilted series of F₄ (a = 1), and through them a second series for every row.
3. A proof of Observation M80, and a closed form of ψ_r: both in v203.
4. The series with (q; q²)_n in place of (q²; q²)_n (Bailey's lemma with ρ₁² an odd power of q; for a = q and ρ₁² = q its argument is −q, inside the range). Not examined.

## Scripts

`psi_star/v202/middle.py` with `run_log.txt` (7 lines of checks, 13 seconds); `psi_star/v202/README.md`.
