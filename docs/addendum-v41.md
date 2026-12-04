# Mock theta search: addendum v41 (the sign twist as two single sums: a proof, and two scalar laws)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of v40, a proof of the single-sum formula. Result: the formula is proved, the explicit covector of v40 (Lemma L) is proved with it, and the same argument gives a second single sum for the rigid direction. So the pair (u, v) of the sign twist is equivalent to two scalar single sums, each with its own law. Scripts and output are in `psi_star/v41/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v43/check_v40_43.py`, own code; a spot check). The Casoratian A₁·A₃ + A₂·B₁ = 2 and the single sum for μ₊ hold exactly to r¹⁵⁰. Theorem 31 in general is covered by my check of Theorem 32 (v42), which contains it. Proposition G′ was read, not recomputed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics or exact power series to a stated order), **from memory** (literature not looked up).

Notation of v39, v40. |r| < 1; for the laws r = e^{πiτ}, r̃ = e^{−πi/τ}, Im τ > 0, a prime means "at −1/τ". Signs of period 4: ε = (+, +, −, −), ε′ = (+, −, −, +).

  u = U₀, v = U₁, U_j = Σ_k (−1)^k r^{k²+k+2jk} (−r;r²)_k,
  G(x) = Σ_{m≥0} x^m r^{m(m+1)/2}/(r²;r²)_m,
  T_n = Σ_{m=0}^{n} (−r)^m/(r²;r²)_m (the partial sums of 1/(−r;r²)∞),  𝒯(x) = Σ_{n≥0} xⁿ r^{n(n+1)/2} T_n.

The four Nahm-type sums of v39, v40 are the real and imaginary parts of G at ±i (for real r; as identities of power series otherwise): with G(i) = a + i·b and G(ir) = c + i·d,

  A₁ = a + b,  B₁ = a − b,  A₃ = c + d,  A₂ = c − d.

---

## 0. Summary

1. **Theorem 31 (proved).** G(ir)·u − i·r·G(i)·v = 𝒯(−i), and G(i)·G(−ir) + G(ir)·G(−i) = 2. In real form:

     μ₊ := A₃·u − r·B₁·v = Σ ε′_n r^{n(n+1)/2} T_n,  μ₋ := A₂·u + r·A₁·v = Σ ε_n r^{n(n+1)/2} T_n,  A₁·A₃ + A₂·B₁ = 2,

   and conversely u = ½(μ₊·A₁ + μ₋·B₁), r·v = ½(μ₋·A₃ − μ₊·A₂). μ₊ is the series μ of v40.
2. **Lemma L of v40 is proved.** So Proposition G of v40 holds without proviso.
3. **Two scalar laws (Proposition G′, proved).** μ_±(r) = n_±(τ) + λ_±(τ)·μ_±(r̃), with n_± combinations of the two kernel integrals, λ₊ = e^{πi/4}·τ^{−1/2}·(r̃/r)^{1/6} and λ₋ = i·λ₊. Since λ₊·λ₊′ = +1 and λ₋·λ₋′ = −1:
   - μ₋ is rigid: μ₋ = ½(n₋ + λ₋·n₋′), kernel integrals alone.
   - μ₊ is free: its law has the shape of a mock theta law of weight ½.
4. **The two series differ only in the sign pattern.** The leading term of μ₊ is a theta series over (−r;r²)∞, the leading term of μ₋ is a false theta series over (−r;r²)∞ (§3). The rigid direction is the one with the false theta leading term. Coefficients of μ₊ grow much faster (up to 1.7·10⁸ at order 300) than those of μ₋ (up to 3.4·10⁴).
5. **Not done.** Neither series is identified with a known function. The sums of tails here carry the weights r^{n(n+1)/2}, so the known results on unweighted sums of tails do not apply directly; the result in the literature that does match is Ramanujan's identity of page 27 of the Lost Notebook (v42).

---

## 1. Theorem 31

**Theorem 31 (proved).** For |r| < 1:

- (a) G(ir)·u − i·r·G(i)·v = Σ_{j≥0} (−i)^j r^{j(j+1)/2} G(i·r^{j+1}) = 𝒯(−i).
- (b) G(i·r^J)·G(−i·r^{J+1}) + G(i·r^{J+1})·G(−i·r^J) = 2 for every J ≥ 0.
- (c) μ₊ = Σ ε′_n r^{n(n+1)/2} T_n, μ₋ = Σ ε_n r^{n(n+1)/2} T_n, A₁·A₃ + A₂·B₁ = 2, 2u = μ₊·A₁ + μ₋·B₁, 2r·v = μ₋·A₃ − μ₊·A₂.

Proof.

*Step 1 (the equation of the series).* U(z) = Σ zⁿ r^{n(n+1)} (−r;r²)_n satisfies U(z) = 1 + z·r²·U(z·r²) + z·r³·U(z·r⁴): split off the last factor 1 + r^{2n−1} of (−r;r²)_n for n ≥ 1. At z = −r^{2j} this reads U_j + r^{2j+2}·U_{j+1} + r^{2j+3}·U_{j+2} = 1.

*Step 2 (the equation of G).* G(x) − G(x·r²) = Σ_{m≥1} x^m r^{m(m+1)/2}/(r²;r²)_{m−1} = x·r·G(x·r).

*Step 3 (homogeneous solutions).* Put h_j = (−i)^j r^{−j(j+1)/2} G(i·r^j). Then

  h_j + r^{2j+2}·h_{j+1} + r^{2j+3}·h_{j+2} = (−i)^j r^{−j(j+1)/2}·[G(i·r^j) − i·r^{j+1}·G(i·r^{j+1}) − G(i·r^{j+2})] = 0

by step 2 at x = i·r^j. The same holds for h̄_j = i^j r^{−j(j+1)/2} G(−i·r^j).

*Step 4 (the Casoratian telescopes).* Let C_j = U_j·h_{j+1} − U_{j+1}·h_j. Inserting steps 1 and 3 for U_j and h_j gives C_j = h_{j+1} + r^{2j+3}·C_{j+1}, hence

  C₀ = Σ_{j<J} r^{j(j+2)}·h_{j+1} + r^{J(J+2)}·C_J.

*Step 5 (the remainder).* U_J → 1 and G(±i·r^J) → 1 as J → ∞, so C_J = O(|r|^{−(J+1)(J+2)/2}) and r^{J(J+2)}·C_J = O(|r|^{(J+2)(J−1)/2}) → 0.

*Step 6.* r^{j(j+2)}·h_{j+1} = (−i)^{j+1} r^{j(j+1)/2 − 1} G(i·r^{j+1}) and C₀ = −(i/r)·G(ir)·u − G(i)·v. Multiplying by i·r gives the first equality of (a). For the second, expand G: the term (j, m) is (−i)^j i^m r^{j(j+1)/2 + m(m+1)/2 + m(j+1)}/(r²;r²)_m; with n = j + m the exponent is n(n+1)/2 + m and the sign is (−i)ⁿ(−1)^m. The double series converges absolutely.

*(b).* W_j = h_j·h̄_{j+1} − h_{j+1}·h̄_j satisfies W_j = r^{2j+3}·W_{j+1} (step 4 without the inhomogeneous term), so r^{J(J+2)}·W_J does not depend on J. It equals (i/r)·[G(i·r^J)·G(−i·r^{J+1}) + G(i·r^{J+1})·G(−i·r^J)], which tends to 2i/r.

*(c).* Multiply (a) by 1 − i and take real and imaginary parts (r real; then as power series): the left side is μ₊ − i·μ₋, and Re (1 − i)(−i)ⁿ = ε′_n, −Im (1 − i)(−i)ⁿ = ε_n. (b) at J = 0 is 2(a·c + b·d) = 2, which is A₁·A₃ + A₂·B₁ = 2. The last two formulas follow by solving the two definitions for u and v with this determinant. ∎

Remarks.

- This is the Casoratian argument of v29 at the point z = −1, y = −q^{1/2}. Nothing in steps 1 to 6 is special to this point except the closed form of the homogeneous solutions.
- In complex form the content of the pair is one function: (1 − i)·𝒯(−i; r) = μ₊ − i·μ₋.

**Corollary (Lemma L of v40, proved).** At P = (½, −τ/2, τ) the lower right block of the frame of v34 is 𝐡(P) = [G(i), −(i/r)·G(ir) ; G(−i), (i/r)·G(−ir)] (ζ₁ = i·r^{1/2}, μ = −i/r, nome r²). Hence 𝐡(P)ᵀ·(1, −i)ᵀ = (1 − i)·(B₁, A₃/r)ᵀ, so D₋ = (B₁, A₃/r)ᵀ spans the (−1)-eigenspace of E. The row (A₃, −r·B₁) annihilates D₋, and its product with (A₁, −A₂/r)ᵀ is A₁·A₃ + A₂·B₁ = 2. This is the formula for ℓ. ∎

---

## 2. Two scalar laws

Rows m₊ = (A₃, −r·B₁), m₋ = (A₂, r·A₁); columns D̂₊ = (A₁, −A₂/r)ᵀ, D̂₋ = (B₁, A₃/r)ᵀ. By Theorem 31, m_±·D̂_± = 2 and m_±·D̂_∓ = 0, and μ_± = m_±·w. Put n_± = m_±·N and

  λ₊ = e^{πi/4}·τ^{−1/2}·(r̃/r)^{1/6},  λ₋ = e^{3πi/4}·τ^{−1/2}·(r̃/r)^{1/6}.

**Proposition G′ (proved).** For Im τ > 0:

- (i) M·D̂_±′ = λ_±·D̂_± and m_±·M = λ_±·m_±′.
- (ii) μ_±(r) = n_±(τ) + λ_±(τ)·μ_±(r̃).
- (iii) λ₊·λ₊′ = 1 and λ₋·λ₋′ = −1.
- (iv) μ₋ = ½(n₋ + λ₋·n₋′).
- (v) w = ½(μ₊·D̂₊ + μ₋·D̂₋).

Proof. (i) The first part is the relation M·𝐡(S·P)ᵀ·c_± = λ_±·𝐡(P)ᵀ·c_± from the proof of Proposition S of v39, with λ_± = (i ± 1)·δ and δ = (r̃/r)^{1/6}/√(2τ), divided by 1 ± i on both sides. The second part: m_±·M·D̂_∓′ = λ_∓·m_±·D̂_∓ = 0 and m_±·M·D̂_±′ = 2λ_±. (ii) Apply m_± to the law w = N + M·w′. (iii) From v39. (iv) Insert (ii) at −1/τ into (ii) at τ. (v) Theorem 31 (c). ∎

Remarks.

- **Relation to v40.** g = ½·r^{1/12}·μ₊/(r²;r²)∞ and n = ½·r^{1/12}·n₊/(r²;r²)∞; λ₊ is the ratio of r^{−1/12}·(r²;r²)∞ at τ and at −1/τ. So the law of g is (ii) for μ₊ with the multiplier removed.
- **(iv) is a formula for a q-series by integrals.** Σ ε_n r^{n(n+1)/2} T_n(r) equals a combination of four kernel integrals (two at τ, two at −1/τ) with Nahm-type coefficients. This is the content of (1 − E)·w = N + M·N′ of v39 in scalar form.
- **The same structure as v38.** A scalar law with λ·λ′ = −1 has exactly one solution. In v38 that case occurred below the axis and its solutions were false theta functions. Here it occurs above the axis, for μ₋.

---

## 3. The leading terms

Write T_n = 1/(−r;r²)∞ − (tail). Then

  μ₊ = ϑ(r)/(−r;r²)∞ − Σ ε′_n r^{n(n+1)/2}·(tail)_n,  ϑ = Σ_{n≥0} ε′_n r^{n(n+1)/2},
  μ₋ = φ(r)/(−r;r²)∞ − Σ ε_n r^{n(n+1)/2}·(tail)_n,  φ = Σ_{n≥0} ε_n r^{n(n+1)/2}.

The exponent n(n+1)/2 is invariant under n → −1 − n. The signs ε′ are symmetric under this map, so ϑ is half of a sum over all integers: a theta series. The signs ε are antisymmetric, so the sum over all integers vanishes and φ is a false theta series (**proved**, a direct check of the two sign patterns).

So the free direction has a modular leading term and the rigid direction a false theta leading term. This matches the picture of v38 and v39 (free and mock-like on one hand, rigid and false-like on the other), now inside one pair and on the same side of the axis. It is a description of the series, not an identification.

**Comparison with the literature (rewritten on 4 Dec 2026 after v42; see the remark at the end).** The matching result is Ramanujan's identity on page 27 of the Lost Notebook, as stated by Dixit and Kumar (arXiv:2411.06412, eq. (1.1); literature, quoted in `docs/addendum-v42.md` §2): its right side has theta-weighted partial sums of exactly this kind, and Theorem 31 is its companion for the other half of a bilateral series. The classical sums of tails (Zagier; Andrews, Jiménez-Urroz and Ono; from memory) are unweighted sums Σ [(product)∞ − (product)_n] and are not the right comparison: the sums here are weighted by a character times r^{n(n+1)/2}, and the tails are those of the series 1/(−r;r²)∞ = Σ (−r)^m/(r²;r²)_m, not of a product.

---

## 4. Numerical checks (`psi_star/v41/run_log.txt`)

| check | result |
|---|---|
| the equations of U_j and of G(i·r^j), j = 0 … 5, power series | exact to r³⁰⁰ |
| Theorem 31 (a), both equalities; (b) at J = 0; (c), all five formulas | exact to r³⁰⁰ |
| A₁, B₁, A₃, A₂ as real parts of (1 ∓ i)·G(i), (1 ∓ i)·G(ir) | exact to r³⁰⁰ |
| the single sums against m_±·w at τ = 0.3 + 0.8i, −0.4 + 0.6i, 0.9 + 0.5i, 20 digits | ≤ 1.7·10⁻²¹ |
| m_±·M − λ_±·m_±′ | ≤ 6·10⁻²¹ |
| μ_± − n_± − λ_±·μ_±(r̃) | ≤ 6.4·10⁻²¹ |
| λ₊·λ₊′ − 1; λ₋·λ₋′ + 1 | ≤ 2.6·10⁻²¹ |
| μ₋ − ½(n₋ + λ₋·n₋′) | ≤ 5.6·10⁻²¹ |

Coefficients: μ₊ = 1, −1, 1, −1, 2, −1, 3, −2, 3, −4, 4, −5, 5, −8, 6, −10, 9, −13, 11, −16, …; μ₋ = 1, 1, −1, −1, 0, −1, −1, 0, −1, 0, 0, −1, −1, −2, 0, 0, −1, −1, −1, 0, −1, 0, 1, 1, 1, 1, 3, 2, 2, 3, 4, 4, 4, 5, 5, 7, …

---

## 5. Open

1. **What μ₊ is.** Equivalently (v40, item 3): is n₊ a period integral of a modular form?
2. **What μ₋ is.** It is rigid and given by kernel integrals. Is it a known false-type or quantum modular object? Products with the simple infinite products of v40 §3 do not make it sparse or bounded; the smallest is μ₋·(r;r)∞, with coefficients up to 20 among the first 201.
3. **The same for other points.** Steps 1 to 6 apply at every point of the family; at the mock points the corresponding single sums would be new formulas for the fifth-order functions. Not done.
4. Unchanged: items 4 and 5 of v40 §5.

**Later remark (v42).** Item 3 is done in `docs/addendum-v42.md`, for the whole family (Theorem 32). The first version of the comparison with the literature in §3 named only the classical sums of tails and said that no covering result was known to me; the matching result is Ramanujan's identity on page 27 of the Lost Notebook, whose right side has exactly these theta-weighted partial sums. Theorem 31 is its companion for the other half of a bilateral series, at a point with a fourth root of unity. The paragraph in §3 was rewritten in place on 4 Dec 2026, and §0 item 5 has a pointer; the earlier wording is in the git history of this file.

---

## 6. Scripts (`psi_star/v41/`)

- `t1_series.py [order]`: exact power series with Gaussian-integer coefficients: the two recurrences, Theorem 31 (a), (b), (c), the sign patterns of §3, the growth of μ_± and the products of μ₋ with simple infinite products. No external modules; 2 seconds at order 300.
- `t2_laws.py [digits]`: Proposition G′ at three τ (about 2 minutes); uses `../v39/twist.py`.
- `run_log.txt`: output of `python3 t1_series.py 300` followed by `python3 t2_laws.py`. `README.md`.
