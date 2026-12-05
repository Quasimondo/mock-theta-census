# Mock theta search: addendum v78 (what the q-series fix on the other side and what they leave: the image of the functional equation of F, its two divergent expansions, and the one free constant)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v77.md` §4: a reason for the constant ĉ that does not go through the integrals. Result, in two halves. The rigid half is closed: the lattice sums of v76, v77 are exactly the solutions of the image at 1/q of the functional equation of F in z; all of them have the divergent series of F as their expansion at z → 0, and they have the divergent series of the other half at z → ∞ if and only if their component along Υ vanishes (Theorem 76). So the rigid component Y is forced by the two series alone. The free half is not closed, and the reason is visible: the remaining solutions differ by multiples of ν, which are smaller than every power of z at both ends. No statement about the two expansions can choose among them. The constants of the candidates are ĉ·(1 + 4E(Z)) (Proposition V); the choice E = 0 still comes from the growth condition of v67. Scripts and output are in `psi_star/v78/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v77/check_v76_79.py`, own code from the text, numerics at 40 digits at q = 0.25 + 0.2i, z = 0.45 − 0.3i; nothing from the scripts of v76–v79; a spot check). the recurrence (R) for G_i built from Ψ\* = Ψ, and from Ψ\* = Ψ + aν + bΥ with complex a, b, at i = −6 … 6 (6·10⁻³¹); Proposition V (10⁻²⁸). Not checked: Theorem 76 (b)–(d) (the two expansions).

Labels: **proved**, **proved, given …**, **verified** (numerics).

Notation of v76, v77 (q = Q; ν_i, Υ_i, Ψ_i for i ∈ ℤ; L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}; σ_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞, so L(ν) = L(Υ) = 0 and L(Ψ) = σ; E(z), T(z), J₁, ψ, 𝔪, ĉ, Ψ̂_i; X, Y, U_±, 𝒮, Λ, σ^h, Z as in v72, v73). F(z) = Σ_{n≥0} zⁿq^{n(n+1)/2}(−q;q)_n and F̌(v) = Σ_{n≥0} vⁿq^{n²+n}/(−q;q)_n (v75); O(z) = −F̌(1/z)/(2z) is called the other half, so that F − O is the bilateral sum. New:

  z_i = −Qⁱ,  c_n = Q^{−n(n+1)}(−Q;Q)_n,  h_n = −½·Q^{−n(n+1)/2}/(−Q;Q)_n.

Σ c_n zⁿ and z⁻¹·Σ h_n z^{−n} are the series F(z) and O(z) with q replaced by 1/Q, term by term; both diverge for every z.

---

## 0. Summary

1. **The functional equation (proved).** For |q| < 1, F(z) = 1 + zq·F(zq) + zq²·F(zq²), and O(z) satisfies the same equation. At q = 1/Q on the points z_i a sequence G_i, standing for the values at z_i, has to satisfy

     (R)  G_{i+2} + Q^{i+1}·G_{i+1} + Qⁱ·G_i = 1  (i ∈ ℤ).

2. **Theorem 76 (proved; no integrals).**
   - (a) The solutions of (R) are G_i = −(−1)ⁱQ^{i(i−1)/2}·Ψ\*_{−i}/(2(−Q;Q)∞) with Ψ\* = Ψ + a·ν + b·Υ, a and b arbitrary.
   - (b) Every solution has the expansion of F at z → 0: G_i = Σ_{n<N} c_n z_iⁿ + O(|Q|^{Ni}) for i → +∞, every N.
   - (c) At z → ∞: z_i·G_i = −½ + (−1)ⁱ·b·J₁/(2(−Q;Q)∞) + O(|Q|^{|i|}) for i → −∞. For b = 0, z_i·G_i = Σ_{n<N} h_n z_i^{−n} + O(|Q|^{N|i|}), the expansion of the other half. For b ≠ 0 there is no expansion in powers of 1/z.
   - (d) So the solutions with both expansions are those with Ψ\* = Ψ + a·ν. For them (G₀, G₋₁) = X_a·U₊ + Y·U₋ with Y = (−Q;Q)∞(½ + Λ) for every a, and X_a = 𝒮/(Q²;Q²)∞ − ½a·(Q;Q²)²∞.
3. **Reading.** The canonical other sides of v72 are G₀ = Ψ₁° and G₋₁ = Ψ₀° for Ψ\* = Ψ̂ (Theorem 75 (a)), so Ψ̂ continues them to the whole lattice as a solution of (R). The component Y, which v75 found to be common to all candidates by the law of the integrals, is forced by q-series: it is the only value for which the divergent series of the other half is an asymptotic expansion. The free component is the part that both expansions cannot see: Q^{i(i−1)/2}ν_{−i} = O(|Q|^{i²/4−i/2}) at one end and Q^{i(i−1)/2}ν_i = O(|Q|^{i²/2−i/2}) at the other.
4. **Proposition V (proved).** 2(−Q;Q)²∞·σ^h = −4ĉ. So the candidates of Theorem 71 have the constants ĉ·(1 + 4E(Z)) in the generating function of Theorem 75 (b). For E = −¼ the constant is 0 and the generating function is a product, −(q/z;q)∞·J₁³·j(z;q)²/(4ψ²·j(−z;q)); its coefficients are the Lambert term of Theorem 75 (c). The canonical solution is this candidate plus ĉ·ν.
5. **What is left.** One modular function, 1 + 4E(Z). Equivalent forms of E = 0, each proved in the place cited: X has no constant term and no pole at Q = 0 (Theorem 63 (c)); W is the solution of slowest growth (Theorem 54); the two ratios of Remark 3 add up to 0 (the mean of v77). Each of them uses either the theta group or a normalisation that the two expansions do not supply.

---

## 1. The functional equation and its image

**Lemma P47 (proved).** For |q| < 1 and all z: F(z) = 1 + zq·F(zq) + zq²·F(zq²). For z ≠ 0 the same holds for O(z) = −F̌(1/z)/(2z), and F − O solves the equation without the 1.

*Proof.* (−q;q)_n = (−q;q)_{n−1}(1 + qⁿ) for n ≥ 1: the two parts of Σ_{n≥1} zⁿq^{n(n+1)/2}(−q;q)_{n−1}(1 + qⁿ) are zq·F(zq) and zq²·F(zq²). For O: zq·O(zq) + zq²·O(zq²) = −½·Σ_n z^{−n}q^{n²−n}(1 + qⁿ)/(−q;q)_n = −1 − ½·Σ_{n≥1} z^{−n}q^{n²−n}/(−q;q)_{n−1} = −1 + O(z). ∎

With q = 1/Q the equation reads F(z) = 1 + (z/Q)·F(z/Q) + (z/Q²)·F(z/Q²). On z = z_{i+2} = −Q^{i+2} this is (R). Its formal solutions: Σ c_n zⁿ is the only power series in z that solves it (c₀ = 1, c_n = c_{n−1}·Q^{−2n}(1 + Qⁿ)), and z⁻¹Σ h_n z^{−n} is the only series in 1/z (h₀ = −½, h_n = h_{n−1}/(Qⁿ(1 + Qⁿ))).

**Theorem 76 (proved).** Let 0 < |Q| < 1.

- (a) A sequence (G_i)_{i∈ℤ} solves (R) if and only if Ψ\*_n = −2(−Q;Q)∞·(−1)ⁿQ^{−n(n+1)/2}·G_{−n} solves L(Ψ\*) = σ, that is, Ψ\* = Ψ + a·ν + b·Υ.
- (b), (c), (d) as in §0.

*Proof.* (a) L(Ψ\*)_n = −2(−Q;Q)∞(−1)ⁿQ^{−n(n+1)/2}·[G_{−n} + Q^{−n−1}G_{−n−1} + Q^{−n−2}G_{−n−2}], and the bracket is 1 by (R) at i = −n − 2. The solutions of L(Y) = 0 are spanned by ν, Υ (their Casoratian is (Q;Q)∞Q^{−i(i+1)/2} ≠ 0, Lemma P38).

(b) *Boundedness.* G_i = −(−1)ⁱQ^{−i}·y_{−i}/(2(−Q;Q)∞) with y_n = Q^{n(n−1)/2}Ψ\*_n. For ν and Υ, Theorem 72 of v76 at the index −i gives sums over k ≥ i/2 with leading terms Q^{k²}: Q^{i(i−1)/2}ν_{−i} = O(|Q|^{i²/4−i/2}) and Q^{i(i−1)/2}Υ_{−i} = O(|Q|^{i²/4−i}). For Ψ: the y_n are the Laurent coefficients of E(z)·m(1, q, −z) in |Q| < |z| < 1 (Theorem 74). This function is meromorphic in |Q|² < |z| < 1 with one simple pole, at z = −Q (the double pole of m, Theorem 74 (b), against the simple zero of j(−z; q)). So y_{−i} = C·(−Q)ⁱ + O(rⁱ) for every r > |Q|², and Q^{−i}y_{−i} is bounded.

*The expansion.* By (R), G_{i+2} = 1 + (z/Q)·G_{i+1} + (z/Q²)·G_i at z = z_{i+2}. If G_i = P_N(z_i) + O(|Q|^{Ni}) with P_N = Σ_{n<N} c_n zⁿ, then G_{i+2} = 1 + (z/Q)P_N(z/Q) + (z/Q²)P_N(z/Q²) + O(|Q|^{(N+1)i}), and the polynomial is P_{N+1}(z), because Σ c_n zⁿ is the formal solution and the coefficient of zⁿ on the right depends on c_{n−1} only. N = 0 is the boundedness.

(c) Put H_I = z_{−I}·G_{−I} = (−1)^I·y_I/(2(−Q;Q)∞). By Lemma P38 (ii), Q^{I(I−1)/2}ν_I → 0, Q^{I(I−1)/2}Υ_I → J₁ and Q^{I(I−1)/2}Ψ_I = (−1)^{I−1}(−Q;Q)∞ + o(1). So H_I = −½ + (−1)^I·β + o(1) with β = b·J₁/(2(−Q;Q)∞). (R) at i = −I − 2 is H_{I+2} + H_{I+1} = −1 − Q^I·H_I. With H_I = −½ + (−1)^I·e_I: e_{I+2} − e_{I+1} = −(−1)^IQ^I·H_I, and e_I → β, so

  e_{I+1} = β + Σ_{m≥I} (−1)^mQ^m·H_m = β + O(|Q|^I).

If β ≠ 0 the term (−1)^Iβ is not a function of 1/z_{−I} = −Q^I with an expansion in powers. If β = 0: H_{I+1} = −½ − Σ_{k≥0} (−1)ᵏQ^{I+k}·H_{I+k}. An expansion of H_m to order N − 1 in the variable Q^m, inserted on the right, gives one of H_{I+1} to order N; its coefficients satisfy the recursion of the formal solution, which is unique. The start is H_m = −½ + O(|Q|^m).

(d) By (b), (c) the condition is b = 0. From the proof of Theorem 65 of v73 (Lemmas P37, P38 and Proposition U, which is Theorem 72 of v76): (−Ψ₀, Q·Ψ₁) = 2(−Q;Q)∞·[(𝒮/(Q²;Q²)∞)·U₊ + Y·U₋], (ν₀, −Q·ν₁) = U₊/(−Q;Q)∞ and (Υ₀, −Q·Υ₁) = −(Q²;Q²)∞·U₋. Now (G₀, G₋₁) = (−Ψ\*₀, Q·Ψ\*₁)/(2(−Q;Q)∞); with (Q;Q²)∞(−Q;Q)∞ = 1 this is [𝒮/(Q²;Q²)∞ − ½a(Q;Q²)²∞]·U₊ + [Y + ½b·J₁]·U₋. ∎

*Remarks.*

1. **What this proves about Y and what it does not.** The value of the U₋-component follows from (R) and the expansion at z → ∞, with Lemma P38 (iii) for the Casoratian: Y = (−Q;Q)∞(½ + Λ). The ½ is the leading coefficient h₀ = −½ of the other half. That the other side defined by the integrals has these expansions is not shown here; that it equals X·U₊ + Y·U₋ is Theorem 67 of v73.
2. **Why the constant cannot come from here.** Changing a changes G_i by a multiple of Q^{i(i−1)/2}ν_{−i}, which is O(|Q|^{i²/4−i/2}) for i → +∞ and O(|Q|^{i²/2−|i|/2}) for i → −∞: smaller than every power of z_i and of 1/z_i. The two divergent series determine the solution up to such a term, and no further.
3. **The canonical choice as a condition on the sequence (proved, given Theorems 66, 67).** For Ψ\* = Ψ + a·ν put 𝔈_a(z) = Σ_i zⁱQ^{i(i−1)/2}Ψ\*_i = E(z)·[𝔪 + a − (J₁³/(4ψ²))T(z)²]. The points z = ±Q^{1/2} lie in the annulus, and there the weights are Q^{i²/2}. By Theorem 75 (b), a = ĉ − 𝔪 if and only if

     Σ_i Q^{i²/2}Ψ\*_i / Σ_i Q^{i²/2}ν_i + Σ_i (−1)ⁱQ^{i²/2}Ψ\*_i / Σ_i (−1)ⁱQ^{i²/2}ν_i = 0.

   In terms of G: Σ_i Q^{i²/2}Ψ\*_{−i} is a multiple of Σ_i (−1)ⁱQ^{i/2}·G_i, a sum of the values G(z_i) against z^{1/2} over the lattice, which converges because of the two expansions (G → 1 and z·G → −½). So the canonical solution is singled out by a symmetric condition at the middle exponent ½. I do not have a reason for this condition other than Theorem 66. In v79 this condition is the mean of the q-Borel sums of the divergent series of the other half in the directions ±Q^{1/2} (Theorem 77 there); why the integrals give it is still Theorem 66.

---

## 2. The constants of the candidates

**Proposition V (proved).** 2(−Q;Q)²∞·σ^h(Q) = −4ĉ. Hence for the solution W + E(Z)·s^h of Theorem 53 the generating function of Theorem 75 (b) has the constant ĉ·(1 + 4E(Z)) in place of ĉ.

*Proof.* σ^h = −¼ψ(Q)·[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞]/(−Q;Q)⁴∞ (Theorem 63 (c)) and ψ = J₁·(−Q;Q)²∞, so 2(−Q;Q)²∞σ^h = −½J₁·(a⁸ + b⁸) with a, b as in the proof of Theorem 75, and ĉ = J₁(a⁸ + b⁸)/8. The second statement is Remark 1 of v77 §2. ∎

*Remarks.*

1. **The product candidate.** For E ≡ −¼ the generating function is −(q/z;q)∞·J₁³·j(z; q)²/(4ψ²·j(−z; q)), a quotient of products without an added constant. Its coefficients are −((−1)ⁱ/(2ψ))·Λ_i (Theorem 74 (d)): the Lambert series in the Rogers–Ramanujan sums alone. It belongs to the solution W − ¼s^h, for which X − ¼σ^h has the constant term ⅛. So Theorem 75 (c) is the sum of a candidate and of ĉ times the free homogeneous solution ν. In v79 this product candidate is the q-Borel sum in the direction −1.
2. **What selects E = 0.** Within the family ĉ·(1 + 4E(Z)): a non-constant E has a pole at Q = 0; among constants, E = 0 is the one for which the other side of f₁\* vanishes at Q = 0. Whether the family is all there is, is Theorem 53 of v67 (given the integrals). A selection inside q-series would need a second condition on the solutions of (R) that sees terms beyond all orders, as the condition of Remark 3 of §1 does.

---

## 3. Numerics (`psi_star/v78/run_log.txt`)

Q = 0.2, 300 digits (Ψ_i, Υ_i, ν_i at negative i are differences of terms of size Q^{−i²/2}); a = 0.37, b = −0.21.

| line | statement | result |
|---|---|---|
| 1 | Lemma P47 for F and for the other half, q = 0.3, z = −0.7 + 0.2i | 3·10⁻³⁰¹ |
| 2 | (R) for Ψ, Ψ + aν, Ψ + aν + bΥ, −9 ≤ i ≤ 8 | 4·10⁻³⁰¹ |
| 3 | Theorem 76 (b): [G_i − Σ_{n<N} c_n zⁿ]/(c_N z^N), N = 1, 2, 3, at i = 6, 8, 10, 12 (with a, b ≠ 0) | → 1: 0.9999973, 0.99994, 0.9985 at i = 12 |
| 4 | Theorem 76 (c): z·G_i − [−½ + (−1)ⁱbJ₁/(2(−Q;Q)∞)] at i = −6 … −12 | 1·10⁻⁴ … 7·10⁻⁹ (the size of Q^{\|i\|}) |
| 4 | the same for b = 0: remainders after 1 and 2 terms of the other half, divided by the next term | → 1: 0.9999999, 0.9999995 at i = −12 |
| 5 | Proposition V | 0 at 30 digits |

---

## 4. Open items

1. A condition on the solutions of (R) that fixes the constant without the theta group: the reason for the symmetric condition of Remark 3 of §1, or a summation of the divergent series Σ c_n zⁿ (in the sense of q-Borel and q-Laplace transforms, where sums over a lattice with theta weights occur) whose average over two directions is the canonical solution. Not examined here. Taken up in v79: the q-Borel sum of the divergent series of the other half in the direction μ is the solution Ψ − m(1, Q, μ)·ν (Theorem 77 there). The canonical solution is the mean of the sums in the directions ±Q^{1/2}, and the product candidate of §2 is the sum in the direction −1. The symmetric condition of Remark 3 in §1 is that mean. Why the integrals give it is still Theorem 66.
2. That the other side defined by the integrals has the two expansions for all lattice points, i.e. that Ψ̂_i is the other side of F at z = −q^{−i} for every i.
3. Unchanged: Theorem 66 and Lemma P39 in the picture of the generating functions; the modular completion of the coefficients (v77); the Borel structure of v74; the bounded remainder at R → +1 (v71 §3, the paragraph on the exponent in (b)).
4. An independent check.

## Scripts

`psi_star/v78/image.py` (8 seconds), `run_log.txt` (complete output), `README.md`.
