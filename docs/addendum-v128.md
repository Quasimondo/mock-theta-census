# Mock theta search: addendum v128 (closed forms for the Laurent polynomials φ_α, ψ_m of Theorem 113: q-binomial coefficients in a Newton basis; after a note by another model)

Session of 4 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a note by another model (ChatGPT) on open item 5 of `docs/blr-components-theorems-v1.md` §0.5, "a closed form for φ_α, ψ_m". The note turns the definition of the two families into an interpolation problem: in the variables y = x + 1/x and z = 1/x + qx the images under 𝒯₁, 𝒯₂ are a Newton basis, and the targets are polynomials of Chebyshev type. It gives the coefficients as divided differences and by a three-term recurrence. I checked the note: every step is right. I then evaluated the coefficients: they are q-binomial coefficients times a power of q (Lemma P104), which the recurrences of the note prove in two lines. So the first half of open item 5 is closed. The second half, whether the series A_α, B_α are known, is not touched. Scripts and output are in `psi_star/v128/`.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v128/check_v128.py`, own code from v105 §1 and this text; nothing from `closed_forms.py`; symbolic in x and q with sympy). Lemma P104: the maps 𝒯₁, 𝒯₂ of v105 applied to the closed forms give the defining targets x^{−j}(1 + x^{2j+3})/(1 + x) for j ≤ 7 and x^{1−m}(1 − q^m x^{2m})/(1 − qx²) for m ≤ 8; the first values φ₃, φ₅, ψ₁, ψ₂ of v105. All agree. Control: one q-binomial changed fails.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (exact identities of Laurent polynomials in the stated range), **from memory** (literature not looked up).

Notation of `docs/blr-components-theorems-v1.md` §0.2 A: 𝒯₁, 𝒯₂ are the linear maps with 𝒯₁x = x, 𝒯₁[x^{−j}(x)_{j+1}] = x^{−j}(1 − x)(xq^{−j})_{2j+1} and 𝒯₂[x^{−j}(qx)_j] = x^{−j}(xq^{1−j})_{2j} (j ≥ 0); φ_α for α = 2j + 3, j ≥ −1, is defined by 𝒯₁φ_α = x^{−j}(1 + x^α)/(1 + x), and ψ_m for m ≥ 1 by 𝒯₂ψ_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²). (x)ₙ = (x; q)ₙ, and [N; K] is the Gaussian binomial coefficient in q, zero unless 0 ≤ K ≤ N. New: y = x + x⁻¹, z = x⁻¹ + qx, s_r = q^r + q^{−r}, t_r = q^r + q^{1−r}, P_j(y) = Π_{r=1}^{j} (y − s_r), Q_j(z) = Π_{r=1}^{j} (z − t_r).

---

## 0. Summary

1. **Closed forms (Lemma P104; proved; §1).** φ₁ = x, and for j ≥ 0 and m ≥ 1:

     φ_{2j+3}(x) = x + Σ_{r=0}^{j} q^{−(r+1)(j−r)}·[j + r + 2; 2r + 2]·x^{−r}(x)_{r+1},
     ψ_m(x) = Σ_{r=0}^{m−1} q^{−r(m−1−r)}·[m + r; 2r + 1]·x^{−r}(qx)_r.

2. **What the note contributed, and what I added.** The note: the two identities 𝒯₁[x^{−j}(x)_{j+1}] = (1 − x)²·P_j(y) and 𝒯₂[x^{−j}(qx)_j] = Q_j(z); the targets as x·C_{j+1}(y) and D_m(z) with polynomials C, D of Chebyshev type; the coefficients as divided differences at the nodes s_i, t_i; and recurrences for them. All checked (§1, §3). Added here: the coefficients in closed form, with the proof from the recurrences; that φ_α, ψ_m are unique for an elementary reason; and the form of the series A_α, B_α that follows (item 3).
3. **The series of Theorem 113 with these weights (proved, a substitution; §2).** Since (q)_{n−1}(qⁿ)_{r+1} = (q)_{n+r} and (q)ₙ(q^{n+1})_r = (q)_{n+r}:

     A_{2j+3}(k, ℓ; q) = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}·H_n(k, ℓ; 1; q)·[qⁿ(q)_{n−1} + Σ_{r=0}^{j} q^{−(r+1)(j−r)−rn}·[j + r + 2; 2r + 2]·(q)_{n+r}],
     B_{p−2m}(k, ℓ; q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}·H_n(k, ℓ; 0; q)·Σ_{r=0}^{m−1} q^{−r(m−1−r)−rn}·[m + r; 2r + 1]·(q)_{n+r}.

   So every component is a finite combination, with q-binomial coefficients, of series of the type of F₁ and F₃ in which (q)ₙ is replaced by (q)_{n+r} and a power q^{−rn} is inserted.
4. **Still open.** Whether the series A_α, B_α occur in the literature (the search recorded in the README found nothing); the same weights at q = 1/Q in the rule, which might give the single sums for the middle components of k = 2, 3 directly (the single sums for the middle components of every k ≤ 8 are found in v144, Observation M30, by another route: rows of finitized characters; no proof).

---

## 1. The closed forms

**Lemma P104 (proved).** The two formulas of §0 item 1 hold. Moreover φ_α and ψ_m are the only elements of the domains of 𝒯₁ and 𝒯₂ with the stated images.

*Proof.* *Step 1 (the note): the images.* For j ≥ 0, x^{−j}(1 − x)(xq^{−j})_{2j+1} = x^{−j}(1 − x)²·Π_{r=1}^{j} (1 − xq^r)(1 − xq^{−r}), and (1 − xq^r)(1 − xq^{−r}) = x·(y − s_r). So

  𝒯₁[x^{−j}(x)_{j+1}] = (1 − x)²·P_j(y) = x·(y − 2)·P_j(y).

In the same way x^{−j}(xq^{1−j})_{2j} = x^{−j}·Π_{r=1}^{j} (1 − xq^r)(1 − xq^{1−r}) and (1 − xq^r)(1 − xq^{1−r}) = x·(z − t_r), so 𝒯₂[x^{−j}(qx)_j] = Q_j(z).

*Step 2 (the note): the targets.* Let C₀ = 1, C₁ = y − 1, C_{n+1} = y·C_n − C_{n−1}. Then C_n(y) = x^{−n}(1 + x^{2n+1})/(1 + x) (both sides satisfy the recurrence and agree for n = 0, 1). So the target of φ_{2j+3} is x·C_{j+1}(y). Since C_{j+1}(2) = 1, R_j := (C_{j+1} − 1)/(y − 2) is a polynomial of degree j, and

  x·C_{j+1}(y) = x + x·(y − 2)·R_j(y).

Let D₀ = 0, D₁ = 1, D_m = z·D_{m−1} − q·D_{m−2}. The roots of λ² − zλ + q are x⁻¹ and qx, so D_m(z) = (x^{−m} − (qx)^m)/(x⁻¹ − qx) = x^{1−m}(1 − q^m x^{2m})/(1 − qx²), the target of ψ_m.

*Step 3 (the note): Newton expansions.* The domain of 𝒯₁ is spanned by x and the x^{−r}(x)_{r+1}, r ≥ 0; an element x·c + Σ_r a_r·x^{−r}(x)_{r+1} has the image x·[c + (y − 2)·Σ_r a_rP_r(y)]. The polynomials 1 and (y − 2)P_r(y), r ≥ 0, have different degrees, so they are linearly independent: 𝒯₁ is injective on its domain, and by Step 2 the image is the target of φ_{2j+3} exactly if c = 1 and R_j = Σ_r a_rP_r. The P_r, r ≥ 0, are a basis of the polynomials in y, so the a_r exist and are unique; call them A_{j,r}. In the same way ψ_m = Σ_r B_{m,r}·x^{−r}(qx)_r with D_m = Σ_r B_{m,r}Q_r, uniquely. (The coefficients are the divided differences of R_j at s₁, …, s_{r+1}, resp. of D_m at t₁, …, t_{r+1}; this form is not needed below.)

*Step 4 (the note): recurrences.* From C_{j+1} = yC_j − C_{j−1}: R_j = 1 + y·R_{j−1} − R_{j−2} for j ≥ 1, with R₀ = 1 and R₋₁ = 0. From the definitions y·P_r = P_{r+1} + s_{r+1}P_r and z·Q_r = Q_{r+1} + t_{r+1}Q_r. Comparing coefficients in the Newton bases:

  A_{j,r} = δ_{r,0} + A_{j−1,r−1} + (q^{r+1} + q^{−r−1})·A_{j−1,r} − A_{j−2,r},   A_{0,0} = 1, A_{−1,r} = 0;
  B_{m,r} = B_{m−1,r−1} + (q^{r+1} + q^{−r})·B_{m−1,r} − q·B_{m−2,r},   B_{1,0} = 1, B_{0,r} = 0,

with coefficients outside 0 ≤ r ≤ j, resp. 0 ≤ r ≤ m − 1, equal to 0. These recurrences determine all A_{j,r} and B_{m,r}.

*Step 5: the q-binomial coefficients satisfy them.* For N ≥ 2 and all K:

  (∗)  [N; K] = q^{N−K}·[N − 2; K − 2] + (1 + q^K)·[N − 1; K] − q^K·[N − 2; K].

Indeed, by the two forms of Pascal's rule, [N; K] − [N − 1; K] = q^{N−K}[N − 1; K − 1], [N − 1; K] − [N − 2; K] = q^{N−1−K}[N − 2; K − 1] and [N − 1; K − 1] = [N − 2; K − 2] + q^{K−1}[N − 2; K − 1]; so the right side of (∗) minus [N − 1; K] is q^{N−K}([N − 2; K − 2] + q^{K−1}[N − 2; K − 1]) = q^{N−K}[N − 1; K − 1].

Put B′_{m,r} = q^{−r(m−1−r)}[m + r; 2r + 1]. Multiplying the recurrence for B by q^{r(m−1−r)} turns it into (∗) with N = m + r, K = 2r + 1 (note m − 1 − r = N − K). The initial values agree: B′_{1,0} = 1, B′_{0,r} = [r; 2r + 1] = 0, and B′_{m,r} = 0 for r < 0 and for r > m − 1. So B = B′.

Put A′_{j,r} = q^{−(r+1)(j−r)}[j + r + 2; 2r + 2]. Multiplying the recurrence for A by q^{(r+1)(j−r)} gives, for r ≥ 1, (∗) with N = j + r + 2, K = 2r + 2. For r = 0 the term A_{j−1,−1} is absent and δ_{r,0} stands in its place; after the multiplication it is q^j = q^{N−K}[N − 2; 0], the first term of (∗) with K = 2. The initial values agree: A′_{0,0} = 1, A′_{−1,r} = [r + 1; 2r + 2] = 0, A′_{j,r} = 0 for r > j. So A = A′. ∎

*Remarks.*

1. **The first cases.** j = 1: φ₅ = x + q⁻¹[3; 2](1 − x) + x⁻¹(1 − x)(1 − qx) = x⁻¹ + q⁻¹(1 − x). m = 3: ψ₃ = [3; 1] + q⁻¹[4; 3]·x⁻¹(1 − qx) + x⁻²(1 − qx)(1 − q²x) = x⁻² + (1 + q⁻¹)x⁻¹. These are the polynomials printed in §0.2 A of the consolidated document.
2. **At q = 1** the coefficients are the binomial coefficients C(j + r + 2, 2r + 2) and C(m + r, 2r + 1), and the two expansions are those of Chebyshev polynomials in powers of y − 2 and z − 2 (classical).
3. **In the literature (from memory).** The basis P_r(y) = Π (y − q^r − q^{−r}) is, up to factors, the basis (qx, q/x; q)_r of the Askey–Wilson calculus, and expansions of polynomials in it are the q-Taylor expansions of Ismail and Stanton. So Lemma P104 is an instance of a known kind of expansion; I have not looked for the two formulas themselves.

---

## 2. The series

By definition A_α = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}(q)_{n−1}φ_α(qⁿ)H_n(k, ℓ; 1; q) and B_α = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙψ_m(qⁿ)H_n(k, ℓ; 0; q) with α = p − 2m. At x = qⁿ: x^{−r}(x)_{r+1} = q^{−rn}(qⁿ)_{r+1} and x^{−r}(qx)_r = q^{−rn}(q^{n+1})_r, and (q)_{n−1}(qⁿ)_{r+1} = (q)_{n+r} = (q)ₙ(q^{n+1})_r. With Lemma P104 this gives the two formulas of §0 item 3 **(proved, a substitution)**.

*Remark.* In these formulas the weight of the n-th term is a combination of the (q)_{n+r}, 0 ≤ r ≤ j or m − 1, where the series of the paper have (q)_{n−1} or (q)ₙ alone. At q = 1/Q, (q)_{n+r} becomes (−1)^{n+r}Q^{−(n+r)(n+r+1)/2}(Q)_{n+r}, so in the rule of v101 the middle components are sums over n of terms with (Q)_{n+r}; whether this gives their single sums directly (the sums 𝔴_± of k = 2, and the missing ones of k = 3, v125 §6 item 3) was not examined.

---

## 3. Numerics

`psi_star/v128/closed_forms.py` (sympy, exact Laurent polynomials in q and x; log `run_log.txt`, about seven minutes):

| part | statement | range | result |
|---|---|---|---|
| 1 | the images under 𝒯₁, 𝒯₂ as (1 − x)²P_j(y) and Q_j(z) | j ≤ 10 | identical |
| 2 | the closed forms satisfy the defining equations | j = −1, …, 14; m = 1, …, 15 | identical |
| 3 | φ, ψ from the linear system of the definition (as in v105, without the note) against the closed forms | j ≤ 6; m ≤ 7 | identical |
| 4 | the recurrences of the note for the q-binomial coefficients | j ≤ 8; m ≤ 9 | identical |
| 4 | the divided differences of the note against the q-binomial coefficients | j, m ≤ 5 | identical |
| 5 | the identity (∗) | 2 ≤ N ≤ 18 | identical |
| 6 | φ₁, φ₃, φ₅, φ₇, ψ₁, ψ₂, ψ₃ as printed in §0.2 A | | identical |

---

## 4. Open

1. Whether A_α, B_α, in the form of §0 item 3, occur in the literature.
2. The rule of v101 with these weights: single sums for the middle components of k = 2 and k = 3 (§2, Remark).
3. Unchanged: the items of `docs/blr-components-theorems-v1.md` §0.5 other than the first half of item 5.

---

## 5. Scripts

`psi_star/v128/closed_forms.py`, log `run_log.txt`.
