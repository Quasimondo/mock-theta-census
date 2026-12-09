# Mock theta search: addendum v102 (the rule of v101 as one contour integral: the lattice values are ∮ of a theta quotient over (t;Q)∞, and the terms of the divergent series are its residues; Observation M11 restated in this form and confirmed for k = 4, 5 to Q³⁰⁰)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: test the idea that the lattice values u_j of the case k = 1 are sums over the negative cone with a tilted weight, so that the rule of `addendum-v101.md` becomes a statement inside the cone. Result: in the coordinates of the cone this is false. In the coordinates (a, B) of the double sum of v92 it is true and exact: all u_j are one functional L applied to t^j/(t;Q)∞, where L sums over two opposite quadrants. L is a contour integral against Kronecker's theta quotient. So the rule of v101 is one formula, and the terms of the divergent series are the residues of the integrand. Observation M11 itself stays unproved; the new form was computed without the lattice values and agrees with the cone sums for k = 2, …, 5. Scripts and output are in `psi_star/v102/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v103/check_v98_103.py`, one script for v98–v103, own code from the text; nothing from the scripts of v98–v103). Kronecker's identity at x = y, two points (4·10⁻³⁰). Theorem 110: u_j as the contour integral on |t| = 0.6 at Q = 0.25 + 0.15i against the double sums of v92, j = 0, −1, 2 (≤ 1.4·10⁻³⁰). Not checked: M13 (k = 4, 5), the proof of Lemma P81.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v102/check_further_v102.py`, own code from the text; contour integrals by the trapezoidal rule, no state integrals; 30 digits at Q = 0.3 + 0.2i and −0.25 + 0.35i):* Lemma P80 for k = −4 … 3, L summed by diagonals, against u_k from the cone sums P₁, P₃ and the recursion (≤ 10⁻³⁰); Lemma P81 with g = t⁻²/(1 − t)², which is not of the form tᵏ/(t;Q)∞, on |t| = 0.6 and 0.8 (≤ 4·10⁻³⁰ relative); Corollary 7, P₁ and P₃ as the contour integrals on |t| = 0.65 against the cone sums (≤ 1.3·10⁻³⁰). Observation M13 (k = 4, 5) is part of what `psi_star/v145/check_v144_145.py` tests for Corollary 27 of v151: the rules R and R^{(3)} summed from the tuples of v101 against the cone sums, for every ℓ, below s¹¹⁴ for k = 4 and below s⁵³ for k = 5 (s² = Q); not to Q³⁰⁰.

Labels: **proved**, **verified** (exact power series to the stated order, or numerically to the stated error), **derivation**, **classical (from memory)**.

Notation of v99 to v101: 0 < |Q| < 1; p = 2k + 3, p′ = 2k + 1; N_a^−(Q) the series of negative coefficients of the component (α, β); P₁, P₃ the cone sums of k = 1; u_j = Ĝ(−Qʲ), j ∈ ℤ, the lattice values of the member y = q at 1/q (Theorem 94 (b) of v92; u₀ = −P₁ and u₋₁ = −Q·P₃ by Theorem 103 of v96; u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}). [A; B] is the Gaussian binomial in Q, (x)ₙ = (x;Q)ₙ, 1/(Q)ₙ = 0 for n < 0, θ(x) = (x;Q)∞(Q/x;Q)∞. R_{k,ℓ}, R^{(3)}_{k,ℓ}, e₀, e₀′, c_i, c = c_{k−1}, m = n_{k−1}, χ_r as in v101 §1.

---

## 0. Summary

1. **The tilt in the coordinates of the cone does not work (§1; proved for the first two statements, verified for the third).** u_{−j} = A_j·P₁ + B_j·P₃ + C_j with polynomials whose number of terms grows with j. The cone sums with the weight Q^{jn}, the cone moved along, are ±P₁, ±P₃ or 0, with period 10 in j. With the cone held fixed the difference is an infinite series along the edge.
2. **One functional (Lemma P80, proved).** For a Laurent series g(t) = Σ_s g_s tˢ with finitely many negative powers let

     L[g] = Σ_{a,B≥1} Q^{aB}·g_{a+B−1} − Σ_{a,B≤0} Q^{aB}·g_{a+B−1}.

   Then for every integer k

     u_k = ½·Q^{−k}·(Q)∞·L[tᵏ/(t;Q)∞],  that is  u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1}.

   This is Theorem 94 (b) of v92 in one line. The index a − 1 is the summation index n of the divergent series; the second quadrant is finite and produces the constants C_j.
3. **L is a contour integral (Lemma P81, proved given Kronecker's identity, which is classical and quoted from memory).** If g is holomorphic in 0 < |t| < 1, then for |Q| < r < 1

     L[g] = −(Q)∞²·(1/2πi)·∮_{|t|=r} θ(t²)/θ(t)²·g(t) dt.

4. **The rule of v101 in one formula (Theorem 110, proved).** With Φ_j(t) = −½·Q^{−j}·(Q)∞³·tʲ·θ(t²)/(θ(t)²·(t;Q)∞):

     u_j = (1/2πi)·∮_{|t|=r} Φ_j(t) dt,  and  Res_{t=Q^{n+1}} Φ_j = Q^{jn}·Q^{−n(n+1)}·(Q;Q)ₙ  (n ≥ 0).

   So the poles of Φ_j inside the circle are simple, and the residues are the terms of the divergent series Σ_n Q^{jn}Q^{−n(n+1)}(Q;Q)ₙ, with coefficient 1. The rule "this series := u_j" replaces the sum of the residues by the integral over the circle. For a polynomial weight the same holds with t = Q^{n+1}, i.e. Q^{−n} = Q/t.
5. **Observation M11 in this form (Theorem 110 (c), proved as an equivalence).** M11 says: the negative half is the same integral with 1/(t;Q)∞ replaced by a kernel. For k = 2, χ = ℓ − 1:

     −Q^{Q(a)}·N_a^−(Q) = −½·(Q)∞³·(1/2πi)·∮ θ(t²)/θ(t)²·𝒦_{2,ℓ}(t) dt,

     𝒦_{2,ℓ}(t) = Σ_{m≥0} (−1)ᵐ·Q^{m(m+1)/2 + χ(m+1)}·t^{−m−χ}·(Q/t;Q)_m / ((Q;Q)_{2m+χ}·(tQ^{m+χ};Q)∞).

   For k = 1 the kernel is 1/(t;Q)∞, and the statement is a theorem (Corollary 7).
6. **Numerics.** The new form, computed from L alone (no lattice values, no three-term relation), equals the cone sums for k = 2, 3 (F₁ and F₃, all ℓ) to Q³⁰⁰. **Observation M13 (verified to Q³⁰⁰; proved, given Corollary 27 of v151, which contains it):** the same for k = 4 and k = 5, eighteen further identities; v101 had left k ≥ 4 untested. The integrals: 10⁻³⁰ at two Q.
7. **Not done.** A proof of M11 (tried in v103 without success; proved for k = 2 in v150 and for every k in v151, not through the contour form). What is gained is the form of the statement: a constant-term identity between a theta quotient times a one-variable q-hypergeometric kernel and an indefinite theta series.

---

## 1. The tilt in the coordinates of the cone

The idea was: u_j should be the sum over the negative cone of k = 1 with the extra weight Q^{jn}; then the sum over j in M11 could be carried out at each lattice point.

**(i) (proved; from the three-term relation).** u_{−j} = A_j·P₁ + B_j·P₃ + C_j, with

| j | A_j | B_j | C_j |
|---|---|---|---|
| 0 | −1 | 0 | 0 |
| 1 | 0 | −Q | 0 |
| 2 | −Q² | −Q² | −Q² |
| 3 | −Q³ | −Q³ − Q⁴ | −2Q³ |
| 4 | −Q⁴ − Q⁶ | −Q⁴ − Q⁵ − Q⁶ | −3Q⁴ − Q⁶ |
| 5 | −Q⁵ − Q⁷ − Q⁸ | −Q⁵ − … − Q⁹ | −4Q⁵ − Q⁷ − 2Q⁸ |

**(ii) (proved).** The exponent of P₁ plus j·n is the exponent of the cone sum with α = 3 − 2j, up to a constant. The sum with α + 10 is −1 times the sum with α (n ↦ n + 1 and the sign (−1)ⁿ), and the sum with −α equals the sum with α (n ↦ −n). So the sum over the cone |10n + 3 − 2j| ≤ |6ν + 1| is, up to a power of Q: P₁, P₃, P₃, P₁, 0, −P₁, −P₃, −P₃, −P₁, 0 for j = 0, …, 9, and then repeats. This cannot be u_{−j} by (i).

**(iii) (verified).** With the cone of P₁ held fixed and the exponent of P₃ (j = 1), the sum differs from P₃ by a series with coefficients ±½ at the exponents 2, 3, 4, 6, 11, 14, 16, 19, 28, 32, … (34 nonzero coefficients up to Q³⁰⁰): the points between the two edges.

So neither version gives the lattice values. The statement that does hold is in the coordinates of the double sum.

---

## 2. One functional

**Lemma P80 (proved).** For every k ∈ ℤ, with s_k(a, B) = Q^{aB}/(Q)_{a+B−k−1}:

  u_k = ½·Q^{−k}·(Q)∞·[Σ_{a,B≥1} s_k(a, B) − Σ_{a,B≤0} s_k(a, B)].

Both sums converge absolutely; the second has only the terms with 1 + k ≤ a + B ≤ 0, so it is empty for k ≥ 0 and finite for k < 0.

*Proof.* s_k is symmetric in a and B, and it vanishes unless a + B ≥ k + 1. In Theorem 94 (b) of v92 put B = b + k. Then Q^{k(a−1)+ab} = Q^{−k}·Q^{aB} and (Q)_{a+b−1} = (Q)_{a+B−k−1}; write d = B − a.

*k ≥ 0.* The theorem gives 2Q^{k}u_k/(Q)∞ = Σ_{A₁} s_k + Σ_{A₂} s_k with A₁ = {a ≥ 1, d ≥ k} and A₂ = {a ≥ 1, d ≥ 1 − k}. The mirror image of A₁ under a ↔ B is A₁′ = {B ≥ 1, a − B ≥ k}, and Σ_{A₁} = Σ_{A₁′}. A₁′ and A₂ are disjoint (a − B ≥ k against a − B ≤ k − 1). On the support, a point of A₂ has a + B ≥ k + 1 and a ≤ B + k − 1, so B ≥ 1; a point of A₁′ has a ≥ B + k ≥ 1. So A₁′ ∪ A₂ is the quadrant a, B ≥ 1 on the support.

*k < 0, κ = −k.* The theorem gives 2Q^{k}u_k/(Q)∞ = 2Σ_{a≥1, d≥−κ} s_k − Σ_{a∈ℤ, |d|≤κ} s_k. The mirror image of {a ≥ 1, d ≥ −κ} is {B ≥ 1, d ≤ κ}, so the right side is the sum of s_k with the weight

  w = [a ≥ 1][d ≥ −κ] + [B ≥ 1][d ≤ κ] − [|d| ≤ κ].

For d > κ: w = [a ≥ 1], and then B ≥ 1. For d < −κ: w = [B ≥ 1], and then a ≥ 1. For |d| ≤ κ: w = [a ≥ 1] + [B ≥ 1] − 1, which is 1, 0, −1 according as both, one or none of a, B are ≥ 1. On the support, a, B ≤ 0 forces a, B ≥ 1 − κ and so |d| ≤ κ − 1. Hence w = 1 on the quadrant a, B ≥ 1, w = −1 on the quadrant a, B ≤ 0, and 0 elsewhere. ∎

In the notation of §0: [t^{a+B−1}] tᵏ/(t;Q)∞ = 1/(Q)_{a+B−1−k} (Euler), so u_k = ½Q^{−k}(Q)∞·L[tᵏ/(t;Q)∞].

*Remarks.*

1. **Where a and B come from.** The divergent series is Σ_n Q^{kn}Q^{−n(n+1)}(Q)ₙ with (Q)ₙ = (Q)∞·Σ_N Q^{(n+1)N}/(Q)_N. With a = n + 1 and B = N − n + k the exponent kn − n(n+1) + (n+1)N is aB − k, and N = a + B − k − 1. So a − 1 is the index n, and the lemma keeps, of the whole plane (a, B), the quadrant of positive exponents with the weight ½ and the opposite quadrant with the weight −½: the weight ½(sgn a + sgn B) of an indefinite theta series, in a sum that has the extra factor (Q)∞/(Q)_{a+B−k−1}.
2. **The constants.** For k = −1 the second quadrant is the single point a = B = 0: u₋₁ = ½Q(Q)∞·[Σ_{a,B≥1} Q^{aB}/(Q)_{a+B} − 1]. For k = −2 it has the three points (0,0), (0,−1), (−1,0).
3. **With L written by diagonals:** L[g] = Σ_{s≥1} g_s·D⁺_s − Σ_{s≤−1} g_s·D⁻_s, D⁺_s = Σ_{a=1}^{s} Q^{a(s+1−a)}, D⁻_s = Σ_{a=s+1}^{0} Q^{a(s+1−a)}. This is how the script computes it.

---

## 3. The contour integral

**Kronecker's identity (classical, from memory; verified here at x = y, four points, to 3·10⁻³⁰).** For |Q| < |x|, |y| < 1:

  Σ_{a,B≥0} Q^{aB}xᵃy^B − Σ_{a,B≥1} Q^{aB}x^{−a}y^{−B} = (Q)∞²·θ(xy)/(θ(x)·θ(y)).

**Lemma P81 (proved, given Kronecker's identity).** Let g(t) = Σ_{s≥−d} g_s tˢ converge in 0 < |t| < 1. Then for |Q| < r < 1

  L[g] = −(Q)∞²·(1/2πi)·∮_{|t|=r} θ(t²)/θ(t)²·g(t) dt.

*Proof.* Let K(t) = Σ_{a,B≥1} Q^{aB}t^{−(a+B−1)} − Σ_{a,B≤0} Q^{aB}t^{−(a+B−1)}. The first series converges for |t| > |Q|, the second (with a = −a′, B = −B′) is t·Σ_{a′,B′≥0} Q^{a′B′}t^{a′+B′} and converges for |t| < 1. By Kronecker's identity at x = y = t, K(t) = −t·(Q)∞²·θ(t²)/θ(t)² in the annulus. On |t| = r both Laurent series K and g converge absolutely, so the constant term of K·g is Σ_s (coefficient of t^{−s} in K)·g_s = L[g], and it equals (1/2πi)∮ K(t)g(t) dt/t. ∎

**Theorem 110 (proved; part (c) is an equivalence, it does not prove M11).**

(a) For j ∈ ℤ let Φ_j(t) = −½·Q^{−j}·(Q)∞³·tʲ·θ(t²)/(θ(t)²·(t;Q)∞). Then for |Q| < r < 1

  u_j = (1/2πi)·∮_{|t|=r} Φ_j(t) dt.

Φ_j is meromorphic on ℂ∖{0}; its poles are at t = Qⁱ, i ∈ ℤ, simple for i ≥ 1 and of order at most 2 for i ≤ 0. For n ≥ 0:

  Res_{t=Q^{n+1}} Φ_j = Q^{jn}·Q^{−n(n+1)}·(Q;Q)ₙ.

(b) For a polynomial p let Φ_p(t) = −½(Q)∞³·θ(t²)/(θ(t)²(t;Q)∞)·p(Q/t). Then Res_{t=Q^{n+1}} Φ_p = p(Q^{−n})·Q^{−n(n+1)}(Q)ₙ, and the value that the rule of v101 gives to Σ_{n≥0} p(Q^{−n})Q^{−n(n+1)}(Q)ₙ (linear in p, with Q^{−κn} ↦ u_{−κ}) is (1/2πi)∮_{|t|=r} Φ_p dt. In particular for c ≥ m ≥ 0

  (1/(Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c} = ½(Q)∞·(Q^c/(Q)_c)·L[t^{−c}·(tQ^{−m};Q)_m/(tQ^{c−m};Q)∞],

and for c ≥ m − 1 ≥ −1

  (1/(Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j+j−c−1}·u_{j−c−1} = ½(Q)∞·(1/(Q)_c)·L[t^{−c−1}·(tQ^{1−m};Q)_c/(t;Q)∞].

(c) Hence, term by term in the sums over n₁ ≤ … ≤ n_{k−1} of v101 §1:

  R_{k,ℓ} = ½(Q)∞·Σ Q^{e₀+c}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q)_c)·L[t^{−c}(tQ^{−m};Q)_m/(tQ^{c−m};Q)∞],

  R^{(3)}_{k,ℓ} = −½(Q)∞·Σ Q^{e₀′}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q)_c)·L[t^{−c−1}(tQ^{1−m};Q)_c/(t;Q)∞].

For k = 2, with χ = ℓ − 1, the first is

  R_{2,ℓ} = ½(Q)∞·L[𝒦_{2,ℓ}] = −½(Q)∞³·(1/2πi)·∮_{|t|=r} θ(t²)/θ(t)²·𝒦_{2,ℓ}(t) dt

with 𝒦_{2,ℓ} as in §0 item 5; this series converges uniformly on the circle. Observation M11 for k = 2 is the statement that this integral is −Q^{Q(a)}N_a^− for (α, β) = (5, 5 − 2ℓ). The residue of the integrand at t = Q^{n+1} is the n-th term Q^{−n(n+1)}(Q)ₙ·H_n(2, ℓ; 0; 1/Q) of F₁(2, ℓ; 1/Q).

*Proof.* (a) The integral is Lemma P80 with Lemma P81 for g = tʲ/(t;Q)∞. Poles: θ(t)² has double zeros exactly at t = Qⁱ; θ(t²) has simple zeros at t² = Qⁱ, among them t = Qⁱ; 1/(t;Q)∞ has simple poles at t = Q^{−i}, i ≥ 0. Residue: θ(Qx) = −x⁻¹θ(x), so θ(Qⁱx) = (−1)ⁱQ^{−i(i−1)/2}x^{−i}θ(x), and θ(x) ~ (1 − x)(Q)∞² at x = 1. For t = Qⁱ(1 + ε): θ(t)² ~ Q^{−i(i−1)}ε²(Q)∞⁴ and θ(t²) ~ −2ε·Q^{−i(2i−1)}(Q)∞². So Res_{t=Qⁱ} θ(t²)/θ(t)² = −2Q^{−i²+i}/(Q)∞². With i = n + 1, tʲ = Q^{j(n+1)} and 1/(Q^{n+1};Q)∞ = (Q)ₙ/(Q)∞ the residue of Φ_j is Q^{jn}Q^{−n(n+1)}(Q)ₙ.

(b) Linearity, (a) with j = −κ for the monomial x^κ = Q^{−κn}, where (Q/t)^κ at t = Q^{n+1} is Q^{−κn}. The two displayed formulas: by Lemma P80, u_{j−c} = ½Q^{c−j}(Q)∞·L[t^{j−c}/(t)∞], and Σ_j (−1)ʲ[c; j]Q^{j(j−1)/2}(tQ^{−m})ʲ = (tQ^{−m};Q)_c (the q-binomial theorem); for c ≥ m ≥ 0 the factors 1 − tQⁱ, 0 ≤ i ≤ c − m − 1, cancel against (t;Q)∞. In the second formula u_{j−c−1} = ½Q^{c+1−j}(Q)∞L[t^{j−c−1}/(t)∞], and the powers of Q cancel.

(c) Insert (b) into the formulas of v101 §1. For k = 2: e₀ + c = m² + (χ + 1)m + χ, and t^{−c}(tQ^{−m};Q)_m = (−1)ᵐt^{−m−χ}Q^{−m(m+1)/2}(Q/t;Q)_m, which gives the exponent m(m+1)/2 + χ(m+1). The terms of 𝒦_{2,ℓ} are bounded on |t| = r by C·|Q|^{m²/2}r^{−m}, so sum and integral can be exchanged. The residue: (tQ^{−m};Q)_{2m+χ} vanishes at t = Q^{n+1} for m > n, and for m ≤ n the term is the term of H_n at 1/Q by the computation of v101 §1. ∎

**Corollary 7 (proved, given the chain of Theorem 103 of v96).** The series of negative coefficients of the Maass form of Bringmann, Lovejoy and Rolen with k = ℓ = 1 are

  P₁(Q) = ½(Q)∞³·(1/2πi)·∮_{|t|=r} θ(t²)/(θ(t)²·(t;Q)∞) dt,  P₃(Q) = ½(Q)∞³·(1/2πi)·∮_{|t|=r} θ(t²)/(t·θ(t)²·(t;Q)∞) dt.

*Proof.* (a) at j = 0 and j = −1 with u₀ = −P₁, u₋₁ = −Q·P₃. ∎

*Remarks.*

1. **What the rule is.** Inside the circle the integrand has the simple poles t = Q^{n+1}, and the residues are the terms of the series of Bringmann, Lovejoy and Rolen at q = 1/Q. The circle cannot be shrunk to 0: on |t| = |Q|^{n+1/2} the integrand is of size |Q|^{−n(n+1)}, like the residues (θ(t²)/θ(t)² is multiplied by Q⁻¹t⁻² under t ↦ Qt). So the negative half is not the sum of the residues, which diverges; it is the integral over the circle that separates the poles Q, Q², … from the poles 1, Q⁻¹, …. The factor ½ of v92, for which there was no explanation: the residue of θ(t²)/θ(t)² at t = Q^{n+1} is −2Q^{−n(n+1)}/(Q)∞², because θ(t²) contributes the derivative of t², and ½ is what makes the residues equal to the terms of the series.
2. **The picture.** In the plane (a, B) the quadrant is the simplest cone: every row follows the same rule. The index k of the family does not change the region; it changes the weight g_{a+B−1} on the diagonals a + B = const.
3. **Other forms of the integrand.** θ(t²) = θ(t)·θ(−t)·(Qt²;Q²)∞(Q/t²;Q²)∞, so θ(t²)/(θ(t)²(t;Q)∞) = θ(−t)·(Qt²;Q²)∞(Q/t²;Q²)∞/(θ(t)·(t;Q)∞). Not used here.
4. **Relation to v92.** Theorem 96 of v92 had a second variable x in Σ x^{a−b}Q^{ab}(Q^{a+b};Q)∞; the variable t here is conjugate to a + B, not to a − B. The window with weight ½ in v85 and v92 is the difference between the two ways of writing the sum.

---

## 4. Numerics

`psi_star/v102/quadrant.py 300 5` (exact rational power series with python-flint, a few minutes) and `contour.py` (mpmath, 30 digits, Q = 0.25 + 0.15i and Q = −0.2 + 0.3i, 160 points on |t| = |Q|^{1/2}).

| | statement | result |
|---|---|---|
| A | §1 (i): u_{−j} = A_jP₁ + B_jP₃ + C_j, j ≤ 6 | equal to Q³⁰⁰ |
| A | §1 (ii), j = 0, …, 10 | P₁, P₃, P₃, P₁, 0, −P₁, −P₃, −P₃, −P₁, 0, P₁ |
| A | §1 (iii) | 34 nonzero coefficients up to Q³⁰⁰ |
| B | Lemma P80, k = −10, …, 10, against the u_k from the cone sums and the three-term relation | all equal to Q³⁰⁰ |
| C | Theorem 110 (c) computed from L, against the cone sums: F₁ and F₃, k = 2, 3, all ℓ | ten identities, equal to Q³⁰⁰ |
| C1 | R_{2,ℓ} = ½(Q)∞L[𝒦_{2,ℓ}], ℓ = 1, 2 | equal to Q³⁰⁰ |
| E | Observation M13: the same for k = 4, 5, F₁ and F₃, all ℓ | eighteen identities, equal to Q³⁰⁰ |
| contour A | Theorem 110 (a), j = −4, …, 4 | 2·10⁻³⁰ |
| contour B, C | the integral with 𝒦_{2,ℓ} and its analogue for F₃, against the cone sums of k = 2 | 5·10⁻³¹ |
| contour D | the residues at t = Q^{n+1}, n ≤ 3, j = 0, −2, 3 | 8·10⁻³¹ (relative) |
| contour E | Kronecker's identity at x = y = t, two points for each Q | 3·10⁻³⁰ |

Parts C, C1 and E do not use the lattice values: they compare the cone sums of the lattices (7, 5), (9, 7), (11, 9), (13, 11) with sums over the two quadrants. Part B is the link to v101.

**Observation M13 (verified to Q³⁰⁰; proved, given Corollary 27 of v151, which contains this statement).** R_{k,ℓ} = T_{k,ℓ} and R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ} for k = 4, 5 and 1 ≤ ℓ ≤ k (the statement of Observation M11 of v101 for these k).

---

## 5. Open

1. A proof of M11, now in the form: for the kernel 𝒦 of F₁(k, ℓ), −½(Q)∞³·(1/2πi)∮ θ(t²)/θ(t)²·𝒦(t) dt is the negative cone sum of the lattice (2k + 3, 2k + 1). For k = 1 this is Corollary 7, proved through the modular chain of v94 to v96; a direct proof (expanding the integrand, a constant-term identity) is not known to me and would be the model for all k. Tried in v103 without success: v103 tries to prove M11 in the form of Theorem 110 (c). It finds that for k = 2 the rule splits into theta quotients of modulus 35 times u₀ and u₋₁, plus a remainder (Observation M14 there).
2. The kernels: 𝒦_{2,ℓ} is a single sum. Whether 𝒦_{k,ℓ} has a closed form, satisfies a q-difference equation in t, or is 1/(t;Q)∞ times something recognisable, was not examined.
3. The modular behaviour of the integral directly: 1/(t;Q)∞ is one half of a theta function, and its transform is the kernel of the state integrals of v24. This would connect Corollary 7 with the route of v96 and might give the period relation for general k (open item 1 (ii) of v101).
4. The same form for σ\* (Observation M12 of v101), F₂ and F₄.
5. Independent check of this addendum and of v98 to v101.

---

## 6. Scripts

`psi_star/v102/quadrant.py` (parts A, B, C, C1, E), `run_log.txt` (`quadrant.py 300 5`), `contour.py` (parts A to E), `run_log_contour.txt`, `README.md`.
