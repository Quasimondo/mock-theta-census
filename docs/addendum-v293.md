# Mock theta search: addendum v293 (the trick of v292 for every a and at the fixed point: between a and a + x the Mordell integrals cancel for every member of the family; the Casoratian behind it is (Q;Q)_∞ for every Jacobi variable, a two-variable identity with an elementary proof; at y = −q^{1/2} the kernel series is the same function L at −P, and the side of Q gives a double-sum formula for L)

Session of 29 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v292.md`. Task (Mario, 'Ok and try the same trick'): item 3 of v292 §6, the elimination of v292 at the fixed point y = −q^{1/2}.

**What came out.** Three things.

1. **The elimination is general.** Lemma P417 of v292 holds at every a and for every member y of the family: in (Q^{1/2}/z₁)·N_Q(Q/z₁)·J₀(a₁/b) − N_Q(1/z₁)·J₀((a₁ + x)/b) the Mordell integrals and the sums E cancel (Corollary 162).
2. **The Casoratian is a product for every Jacobi variable.** The combination ℬ of v292 is, at every a, −e^{−πia}·Q^{3/8}(Q;Q)_∞. Behind it is an identity in two variables (Theorem 343) with an elementary proof: one residue vanishes. This proves Lemma P418 of v292 again, now without Proposition M and without the modular transformation of the Rogers–Ramanujan pair.
3. **The fixed point gives no second identity in P, and one in Q.** At y = −q^{1/2} the kernel series C_{w̃}(1), w̃ = −1, is P^{1/4}L(−P)/(P²;P²)_∞ with the same function L as in v292; the part of the relation with x^{−1/2} is Theorem 342 at q = −P. The other part is a formula for L itself as a product times double sums over a cone (Theorem 344 (iii)).

**Status of the pieces.** Lemma P419, Theorem 343: proved (no input beyond the rules of μ). Corollary 162: proved, given Theorems 37, 38 of v55, v56. Theorem 344: proved, given Theorem 38, Theorem 33 and Lemma P3 of v51, and Theorem 342 of v292. Checked by a second model (note below). Script `psi_star/v293/casoratian.py`, 17 checks (§5).

**Independent check** (Claude Opus 5.5, 29 Dec 2026; own script `psi_star/v292/check_v292_v294_opus.py`, log `psi_star/v292/run_log_check_opus.txt`; one script for v292–v294, 23 checks, all pass; the authors' scripts were not used). *Read:* Lemma P419 (a)–(c). For (c): the shift of the integrand by i; the strip between L\* and L\* + i contains only the pole s = i/2 (σ = −i/(2x) is not parallel to i, because x is not real); its residue carries the factor (Q^{1/2}e^{πix};Q)_∞ = (1;Q)_∞ = 0; and the Gaussian decays on the lines L\* + iη. Theorem 343: Ω(c) = iQ^{3/8}e^{−πic}W(u), Ω(c + x) = Q^{1/2}Ω(c) via the recurrence N(u) = N(uQ) + uQ·N(uQ²), and W(0) by Euler. Corollary 162: the shift algebra, redone with the general rule of μ and with 𝒬₁(a) = −Q^{3/8}e^{−πia}s(1/z), which I derived from v55 §3. Theorem 344 (i): from the formula for C_{w̃}. *Tested:* Theorem 343 as a series in two variables (u⁰ to u⁷, exactly to Q⁸⁰). Theorem 344 (iii), exactly to Q¹³⁰, together with its equality with L(−Q^{1/2}). Lemma P419 (a), (b), (c), by quadrature. Theorem 344 (ii): K_b = C_{−1}(1)ℬ (|K_b| ≈ 0.06–0.09), K_a = r̂₀𝒜, the λ-form of the sum and the closed form of K_a, at two points x, with errors ≤ 10⁻³⁴. *Not tested numerically:* Corollary 162 (b) at a generic c₀ with J₀ by quadrature; I checked its algebra only. **No error found.**

**Labels:** **proved**, **verified** as in v292.

## 0. Notation

As in v292 §0 and Part III, Sections 11, 12: Im x < 0, Q = e^{−2πix}, P = e^{πi/x}, μ, γ, e_j = Q^{j²/2}/(Q;Q)ⱼ, the line L\* = σℝ with σ = −i/(2x). A point is (a, c₀, x), with a₁ = a − c₀, z = e^{2πia}, z₁ = e^{2πia₁}, w̃ = e^{2πic₀/x}, ϵ = e^{2πic₀} = z/z₁, r̂₀ = e^{πic₀²/x+2πia₁c₀/x}/(Pw̃;P²)_∞.

- N(u) = Σ_{j≥0} Q^{j²}uʲ/(Q;Q)ⱼ (so N_Q(1/z) = N(u) at u = 1/z; N(1) = G, N(Q) = H).
- **s(u) = Σ_{j>m≥0} (−1)^{j+m} u^m Q^{(j²+2jm−m²+j−m−1)/2}/(Q;Q)ⱼ**, entire in u. In the notation of Theorem 37: 𝒬₁(a) = −Q^{3/8}e^{−πia}·s(1/z). The sums of v292 are S₀ = s(1), S₁ = s(Q).
- L(q) = Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})), the left side of Theorem 342.
- Two double sums without signs, with a shift: U₀ = Σ_{j>m≥0} Q^{(j²+2jm−m²+2j−2m−1)/2}/(Q;Q)ⱼ, U₁ = Σ_{j>m≥0} Q^{(j²+2jm−m²+2j−1)/2}/(Q;Q)ⱼ (series in Q^{1/2}).

## 1. The statements

**Lemma P419 (the alternating sum of Mordell integrals satisfies a homogeneous equation; proved).** For Im x < 0 and c ∈ ℂ let M(c) = Σ_{j≥0} (−1)ʲe_j·μ(c + jx), and u = −e^{−2πic}. Then

- (a) M(c) = N(u)·μ(c) + i·Q^{3/8}e^{−πic}·s(u);
- (b) M(c) = ∫_{L\*} e^{−πixs²+2πcs}·(Q^{1/2}e^{2πxs};Q)_∞/(1 + e^{2πs}) ds;
- (c) M(c + 2x) = Q^{1/2}·M(c + x) + Q·u·M(c).

**Theorem 343 (the Casoratian of the Rogers–Ramanujan sum and the cone sum; proved).** For |Q| < 1 and every u ∈ ℂ,

    N(u)·N(uQ) + Q^{1/2}·[N(u)·s(uQ) + u·N(uQ)·s(u)] = (Q;Q)_∞.

At u = 1 this is Lemma P418 of v292.

*Note (30 Dec 2026, `addendum-v296.md`, Corollary 165).* Theorem 343 and the relation (1.45) of Shibukawa–Tsuchimi (arXiv:2603.03693) for their little μ-function are the same statement: each follows from the other by the elementary Theorem 348 of v296. So this theorem, proved here through M(c), also proves their (1.45).

**Corollary 162 (the elimination for every a and every member; proved, given Theorems 37, 38).** Let Im x < 0, and for (b) let the point satisfy the conditions of Theorem 38 at a₁ and a₁ + x.

- (a) *The state integral.* (Q^{1/2}/z)·N(Q/z)·I(a/b) − N(1/z)·I((a + x)/b) = −b·C″(a)·e^{−πia}·Q^{3/8}(Q;Q)_∞.
- (b) *The kernel integral.* (Q^{1/2}/z₁)·N(Q/z₁)·J₀(a₁/b) − N(1/z₁)·J₀((a₁ + x)/b) = b·[r̂₀·𝒜 − C_{w̃}(a₁)·e^{−πia₁}·Q^{3/8}(Q;Q)_∞], with

      𝒜 = (Q^{1/2}/z₁)·N(Q/z₁)·𝒬₀^{c₀}(a) − i·ϵ·Q^{3/8}e^{−πia}·N(1/z₁)·N(Q/z₁) − ϵ·N(1/z₁)·𝒬₀^{c₀}(a + x),

  a series in Q, z, ϵ alone. No Mordell integral and none of the sums E occur.

**Theorem 344 (the fixed point y = −q^{1/2}; proved, given Theorem 38, Theorem 33 and Lemma P3 of v51, Theorem 342).** Let c₀ = −x/2 (w̃ = −1) and a₁ = 1.

- (i) C_{−1}(1) = P^{1/4}·L(−P)/(P²;P²)_∞.
- (ii) With the kernel integrals of Part III, (2.2): [Q^{1/2}H(Q)·J₀(1/b) − G(Q)·J₀(b + 1/b)]/b = −i·P^{−1/24}Q^{1/3}·[λ(x) + c(x)·λ(−1/x)], where λ(τ) = e^{−3πiτ/8}·L(−e^{−πiτ}) for Im τ < 0 and c(x) = e^{πi/4}x^{−1/2}. The term with λ(−1/x) is C_{−1}(1)·ℬ; this statement is Theorem 342 at q = −P.
- (iii) For |Q| < 1,

      (−Q;Q)_∞·(Q^{1/2};Q)_∞·[G(Q)·H(Q) + Q^{1/2}G(Q)·U₁ − H(Q)·U₀] = ½·[H(Q)·A(−Q^{1/2}) + G(Q)·B(−Q^{1/2})] = L(−Q^{1/2}).

## 2. Proof of Lemma P419 and Theorem 343

**(a).** By the rule (M2) iterated (Part III, Lemma 11.2 (ii)), μ(c + jx) = Q^{j²/2}e^{−2πijc}μ(c) + ε_j(c), with ε_j(c) = iQ^{3/8}e^{−πic}Σ_{m<j} e^{−2πimc}Q^{(2jm+j−1−m−m²)/2}. With e^{−2πic} = −u: Σ_j (−1)ʲe_jQ^{j²/2}(−u)ʲ = N(u), and Σ_j (−1)ʲe_jε_j(c) = iQ^{3/8}e^{−πic}·s(u). The series converge absolutely.

**(b).** Σ_j (−1)ʲe_jXʲ = (Q^{1/2}X;Q)_∞ (Euler). On L\* the modulus of X = e^{2πxs} is constant, so the sum can be integrated term by term against e^{−πixs²+2πcs}/(1 + e^{2πs}), and each term is μ(c + jx) by Part III, Lemma 11.2 (iv) at ν = 0.

**(c).** Let 𝔪_c(s) be the integrand of (b). Then 𝔪_{c+x}(s) = e^{2πxs}𝔪_c(s). Under s ↦ s + i: e^{2πxs} is multiplied by e^{2πix} = 1/Q, so the product becomes (Q^{−1/2}e^{2πxs};Q)_∞ = (1 − Q^{−1/2}e^{2πxs})·(Q^{1/2}e^{2πxs};Q)_∞; the Gaussian is multiplied by e^{2πxs}Q^{−1/2}, and e^{2πcs} by e^{2πic}. Hence

    𝔪_c(s + i) = Q^{−1/2}e^{2πic}·[𝔪_{c+x}(s) − Q^{−1/2}𝔪_{c+2x}(s)].

On the lines L\* + iη, 0 ≤ η ≤ 1, the modulus of e^{2πxs} is constant on each line and the Gaussian decays; so ∫_{L\*} 𝔪_c(s + i) ds = M(c) − 2πi·Res_{s=i/2} 𝔪_c. The residue contains the factor (Q^{1/2}e^{πix};Q)_∞ = (1;Q)_∞ = **0**. So M(c) = Q^{−1/2}e^{2πic}[M(c + x) − Q^{−1/2}M(c + 2x)], which is (c) with e^{−2πic} = −u. ∎

*Remark.* With the Euler series of Faddeev's function, Σ e_jXʲ = (−Q^{1/2}X;Q)_∞ without the signs, the residue has the factor (−1;Q)_∞ = 2(−Q;Q)_∞, and the equation is inhomogeneous. That is the difference between the sums 𝒬₁ (signs, homogeneous, a product) and 𝒬₀ (no signs, false theta functions at the classical points).

**Proof of Theorem 343.** Let W(u) be the left side. By (a) at c and c + x, with μ(c + x) = −Q^{1/2}u·μ(c) + iQ^{3/8}e^{−πic} and the factor e^{−πi(c+x)} = e^{−πic}Q^{1/2}, the Mordell integral μ(c) cancels in

    Ω(c) := Q^{1/2}u·N(uQ)·M(c) + N(u)·M(c + x) = i·Q^{3/8}e^{−πic}·W(u).

By (c) and the recurrence N(u) = N(uQ) + uQ·N(uQ²) of the Rogers–Ramanujan sum,

    Ω(c + x) = Q^{3/2}u·N(uQ²)·M(c + x) + N(uQ)·[Q^{1/2}M(c + x) + Q·u·M(c)] = Q^{1/2}·[N(u)·M(c + x) + Q^{1/2}u·N(uQ)·M(c)] = Q^{1/2}·Ω(c).

Since e^{−πi(c+x)} = Q^{1/2}e^{−πic}, this is W(uQ) = W(u), for every u ≠ 0 and hence for all u. W is entire in u, so W(u) = W(uQⁿ) → W(0) = 1 + Q^{1/2}s(0), and Q^{1/2}s(0) = Σ_{j≥1} (−1)ʲQ^{j(j+1)/2}/(Q;Q)ⱼ = (Q;Q)_∞ − 1 (Euler). Every Q with 0 < |Q| < 1 is e^{−2πix} with Im x < 0. ∎

## 3. Proof of Corollary 162

**The shift a ↦ a + x** (c₀ fixed): z₁ ↦ z₁/Q, r̂₀ ↦ ϵ·r̂₀, C_{w̃}(a₁ + x) = −C_{w̃}(a₁), E_{w̃}(a₁ + x) = (Q^{1/2}/z₁)·E_{w̃}(a₁) (as in v292 §2: γ(c + x) = γ(c)e^{−2πic}Q^{1/2}, and e^{−2πi(a₁−½−i)} = −1/z₁), μ(a + x) = (Q^{1/2}/z)·μ(a) + iQ^{3/8}e^{−πia}, and μ(a₁ − ½ + x) = −(Q^{1/2}/z₁)·μ(a₁ − ½) − Q^{3/8}e^{−πia₁} (the rule μ(c + x) = Q^{1/2}e^{−2πic}μ(c) + iQ^{3/8}e^{−πic} at c = a₁ − ½, where e^{−2πic} = −1/z₁ and e^{−πic} = i·e^{−πia₁}).

Theorem 38 at a₁: J₀(a₁/b)/b = N(1/z₁)·X + r̂₀𝒬₀^{c₀}(a) + C_{w̃}(a₁)𝒬₁(a₁), with X = r̂₀μ(a) + C_{w̃}(a₁)μ(a₁ − ½) + E_{w̃}(a₁). At a₁ + x, since ϵ·Q^{1/2}/z = Q^{1/2}/z₁,

    J₀((a₁ + x)/b)/b = (Q^{1/2}/z₁)·N(Q/z₁)·X + N(Q/z₁)·Q^{3/8}·[i·ϵ·r̂₀·e^{−πia} + C_{w̃}(a₁)·e^{−πia₁}] + ϵ·r̂₀·𝒬₀^{c₀}(a + x) − C_{w̃}(a₁)·𝒬₁(a₁ + x).

So X cancels in the combination of (b), which equals r̂₀·𝒜 + C_{w̃}(a₁)·ℬ(a₁) with

    ℬ(a₁) = (Q^{1/2}/z₁)·N(Q/z₁)·𝒬₁(a₁) − Q^{3/8}e^{−πia₁}·N(1/z₁)·N(Q/z₁) + N(1/z₁)·𝒬₁(a₁ + x).

With 𝒬₁(a) = −Q^{3/8}e^{−πia}s(u), 𝒬₁(a + x) = −Q^{3/8}e^{−πia}Q^{1/2}s(uQ), u = 1/z₁: ℬ(a₁) = −Q^{3/8}e^{−πia₁}·W(u) = −e^{−πia₁}Q^{3/8}(Q;Q)_∞ by Theorem 343. (a) is the same computation with Theorem 37 (i), C″ in the place of C_{w̃} and without the terms with r̂₀. ∎

*Remarks.*

1. **Lemma P418 of v292 without its inputs.** At a = 1, (a) is Lemma P417 (b) with ℬ = Q^{3/8}(Q;Q)_∞. In v292 this value came from Proposition M and the transformation of the Rogers–Ramanujan pair; here it comes from Theorem 343. Read backwards: (a) at a = 1, with Theorem 343 and the transformation of the pair, gives one relation between the two state integrals I(1/b), I(b + 1/b) of Proposition M below the axis.
2. **(a) is the Casoratian of the state integral in the direction x.** It says that I(a/b)/(N(1/z)·…) changes by an explicit product under a ↦ a + x. The second form of I below the axis (Part II, Remark 6.10 (b)) should give the same; not compared.

## 4. Proof of Theorem 344

The point is (a, c₀) = (1 − x/2, −x/2) and its shift by x: a₁ = 1 and 1 + x, z₁ = 1 and 1/Q, w̃ = −1, ϵ = Q^{1/2}, κ̂ = 0, r̂₀ = −r₀Q^{−1/8} at a₁ = 1, with r₀ = 1/(−P;P²)_∞.

**(i).** In C_{w̃}(a₁) = −w̃·P^{5/4}e^{−πia₁/x}(P²;P²)_∞^{−1}·Σ_k P^{2k²+4k}e^{−2πia₁k/x}/((P²;P²)ₖ(1 − w̃P^{2k+1})) put w̃ = −1 and a₁ = 1 (e^{−πi/x} = P^{−1}): the sum is Σ_k P^{2k²+2k}/((P²;P²)ₖ(1 + P^{2k+1})) = L(−P).

**The left side.** By Part III, (2.2), with τ = x: J₀(1/b) = −i·b·Q^{1/60}P^{−1/24}·N₁ and J₀(b + 1/b) = −i·b·Q^{19/60}P^{−1/24}·N₂, and below the axis N = ½[Θ̂(x) − c(x)·𝒮·Θ̂(−1/x)] (Theorem 33 with Lemma P3 of v51; Part III, Theorem 5.1 and Lemma 6.1 (ii)), Θ̂(τ) = (R^{1/120}A(−R), −R^{49/120}B(−R)), R = e^{−πiτ}; at τ = x, R = Q^{1/2}, and at τ = −1/x, R = P. With η_G(Q) = Q^{−1/60}G, η_H(Q) = Q^{11/60}H,

    [Q^{1/2}H·J₀(1/b) − G·J₀(b + 1/b)]/b = −i·P^{−1/24}Q^{1/3}·[η_H(Q)·N₁ − η_G(Q)·N₂] = K_a + K_b,
    K_a = −(i/2)·P^{−1/24}Q^{1/3}·Q^{3/16}·[H(Q)·A(−Q^{1/2}) + G(Q)·B(−Q^{1/2})]

(the exponents are 11/60 + 1/240 = −1/60 + 49/240 = 3/16), and, as in v292 §4 with det 𝒮 = −1 and (η_G, η_H)(Q) = 𝒮(η_G, η_H)(P²),

    K_b = −(i/2)·P^{−1/24}Q^{1/3}·c(x)·P^{3/8}·[G(P²)·B(−P) + H(P²)·A(−P)].

By Theorem 342 at q = −Q^{1/2} and at q = −P the two brackets are 2L(−Q^{1/2}) and 2L(−P). This is (ii), up to the identification of its second term.

**(ii), the second term.** By Corollary 162 (b) the left side is r̂₀·𝒜 + C_{−1}(1)·ℬ with ℬ = Q^{3/8}(Q;Q)_∞ = Q^{1/3}(ix)^{−1/2}P^{1/12}(P²;P²)_∞ (v292 §3). With (i): C_{−1}(1)·ℬ = e^{−πi/4}x^{−1/2}·P^{1/3}Q^{1/3}·L(−P), and K_b = −i·e^{πi/4}x^{−1/2}·P^{1/3}Q^{1/3}·L(−P) is the same. So r̂₀·𝒜 = K_a.

**(iii).** At this point 𝒬₀^{c₀}(1 − x/2) = −iQ^{1/8}U₀ and 𝒬₀^{c₀}(1 + x/2) = −iQ^{5/8}U₁ (e^{−πia} = −Q^{∓1/4}, e^{2πijc₀} = Q^{j/2}, z^{−m} = Q^{∓m/2}), and 𝒜 of Corollary 162 (b) becomes, with z₁ = 1, ϵ = Q^{1/2},

    r̂₀·𝒜 = r₀·i·Q^{1/2}·[H·U₀ − G·H − Q^{1/2}G·U₁].

By the transformation of η for η(σ)²/(η(σ/2)η(2σ)) at σ = 1/x: (−P;P²)_∞ = P^{1/24}Q^{−1/48}/((−Q;Q)_∞(Q^{1/2};Q)_∞). Then r̂₀·𝒜 = K_a reads, after the powers of Q and P cancel (1/48 + 1/2 = 1/3 + 3/16),

    (−Q;Q)_∞(Q^{1/2};Q)_∞·[G·H + Q^{1/2}G·U₁ − H·U₀] = ½[H(Q)·A(−Q^{1/2}) + G(Q)·B(−Q^{1/2})]. ∎

*Remarks.*

1. **Why there is no second identity in P.** The kernel 1/(1 + w/w̃) at w̃ = −1 turns 1/(1 − P^{2k+1}) into 1/(1 + P^{2k+1}); the Rogers–Ramanujan weights depend on P² only. So the kernel series at the two classical types y = −q and y = −q^{1/2} are L(P) and L(−P). The twist R ↦ −R of Part III, Remark 6.6, is this sign.
2. **A proof of (★) from the fixed point alone does not come out this way.** Without Theorem 342 the relation of (ii) gives a function that is Q^{3/16}·(a series in Q^{1/2}) and x^{−1/2}P^{3/8}·(a series in P). Its 16th power is invariant under τ ↦ τ + 2 and its conjugate by S, which generate Γ(2), and Γ(2) has a third cusp, at 1, where nothing is known about the function. At y = −q the series is in integral powers of Q, the group is Γ₀(2), and it has two cusps only. That is why v292 works at y = −q.
3. **(ii) as a statement about the kernel integrals.** The combination Q^{1/2}H·J₀(1/b) − G·J₀(b + 1/b) of the two kernel integrals at the fixed point is, up to a factor, λ(x) + c(x)·λ(−1/x): one function λ at x and at −1/x. For y = −q the corresponding combination has two different functions (v292 §4: G·A(Q²) − Q·H·B(Q²) on the side of Q, and L on the side of P).
4. **(iii) is a formula for L.** With h = Q^{1/2}: L(−h) = (−h²;h²)_∞(h;h²)_∞·[G(h²)H(h²) + h·G(h²)U₁ − H(h²)U₀]. The left side begins 1 − h + h² − h³ + 2h⁴ − h⁵ + 2h⁶ − 2h⁷.

## 5. Checks

`psi_star/v293/casoratian.py` (Python 3, mpmath; self-contained; 32 s), log `run_log.txt`: 17 checks, all pass.

| | what | result |
|---|---|---|
| A1 | Theorem 343: the coefficients of u⁰, …, u⁸ as power series in Q^{1/2}, integer arithmetic | exact to Q⁸⁰ |
| A2 | Theorem 344 (iii) as power series in Q^{1/2} | exact to Q¹²⁰ |
| B1 | Lemma P419 (a), (c), with μ by quadrature | 10⁻²⁷ |
| B2 | Theorem 343 at four complex (u, Q), among them u = −3 + 2i and Re x = 0.45 | 3·10⁻²⁶ |
| B3 | Corollary 162 (a) with I by quadrature along L\*, at a = 0.37, 0.2 + 0.1i, 1 | 10⁻²⁵ |
| B4 | Corollary 162 (b) with J₀ by quadrature: y = −q, y = −q^{1/2}, and a generic y (c₀ = 0.21 + 0.13i) | 4·10⁻²⁷ |
| B5 | Theorem 344 at two x: (i); the left side from the kernel integrals against K_a + K_b written with L; C_{−1}(1)ℬ = K_b; r̂₀𝒜 = K_a; the η-quotient | ≤ 3·10⁻²⁶ |

## 6. Open

1. *[Done 29 Dec 2026, Claude Opus 5.5: independent check note at the top; no error.]* Not read by a second model. Places to look at first: Lemma P419 (c) (the shift of the line and the vanishing residue), the sign conventions u = −e^{−2πic} and u = 1/z₁ in Theorem 343 and Corollary 162, and the exponents in Theorem 344.
2. Whether Theorem 343 is known. It is a statement about the Rogers–Ramanujan recurrence: s is a second solution of an inhomogeneous companion, and the identity is their Casoratian. Added to search request S15. **Answered 29 Dec 2026** (`psi_star/literature/s15-readings-2026-12-29.md`): the frame is in print, the double sum is not found. Shibukawa–Tsuchimi, arXiv:2603.03693v2 (read by the research session on the page images), study the equation [T_x² − T_x − qxy]f = 0, whose convergent solution is N, sum its divergent solution to a 'little μ-function' and give Casoratians of the two that are constant, their (1.43), (1.45); Corollary 1 (1.51) there is G·M₁ + H·M₀ = 1. So Theorem 343 is a statement of a known kind and must cite them; Lemma P419 says the same thing on our side: M(c) = N(u)μ(c) + iQ^{3/8}e^{−πic}s(u) is a second solution, given by an integral along a line. My reading, not checked: their little μ-function and M(c) solve the same equation after a change of normalisation and so differ by a combination with coefficients periodic in the variable; s(u) is then the part of the second solution that is left when the Mordell integral is split off, as an Appell–Lerch sum is for Zwegers' μ. Whether s(u) can be written by their function is open; literature request L27 asks for their definition. *(L27 answered 30 Dec 2026, `psi_star/literature/l27-transcriptions.md`: their function is lμ̂(x, y) = iq^{−1/8}·₁ψ₂(x; 0, 0; q; 1/y)/((x, q)_∞θ(qy)), a bilateral series, obtained by a q-Borel and a q-Laplace transform along a Jackson path; the paper has no Appell–Lerch form, no double sum and no continuous integral for it. So M(c) of Lemma P419 and s(u) are not in that paper in our form. The comparison of M(c) with lμ̂ is `docs/addendum-v295.md`: (Q;Q)_∞·lμ̂ = iQ^{3/8}s(u) + N(u)·(an Appell–Lerch sum), and M(c) = e^{−πic}(Q;Q)_∞·lμ̂ + N(u)·(Gaussian)·(Zwegers' μ in the dual nome). One caution from the answer: the relations G(q) = θ(q)f̃₀(1/q), H(q) = θ(q²)f̃₀(1) printed there do not hold literally with the paper's own conventions; they are not to be used, and this is not recorded as an erratum.)* Theorem 344 (iii): not found.
3. The sum 𝒜 of Corollary 162 (b) at general a: at the classical points it is a product times G·A(Q²) − Q·H·B(Q²) (Corollary 161) or L(−Q^{1/2}) (Theorem 344); for general z it should be a two-variable false theta object, the other-side partner of F(z). Not looked at.
4. Formalisation: Lemma P419 and Theorem 343 need only the rules of μ (`N27.n27_mu_add_x` and the line of `N27CLine`) and Euler's series; Corollary 162 is algebra on Theorems 37, 38.
