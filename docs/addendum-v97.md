# Mock theta search: addendum v97 (Observations M1 and M3 of v85 are theorems: at every root of unity the two halves of the Maass forms of the member y = q have the same limit, and the lattice values at 1/q have the values of the member there)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the two observations of `addendum-v85.md` that were still open after v96. Both follow from the period function of v95. M1 needs neither the state integrals nor Theorem 103; M3 is M1 together with Theorem 103 and the three-term relation. Scripts and output are in `psi_star/v97/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v97/check_v97.py`, own code from the text; nothing from `limits.py`). Theorem 104 with Lemma P76 at x₀ = 0, 1/2, 1/3, −2/5, 3/4: F on the vertical lines x₀ ± it (q-series above, cone sums below, both exact to q¹⁷⁰⁰⁰⁰), extrapolated to t = 0 by polynomial fits on t ∈ [t_max/2, t_max], t_max = 0.004/k², against the finite sums: from above 1.2·10⁻¹⁰ … 7·10⁻¹⁰, from below 2·10⁻⁸ … 10⁻⁷, each within the difference of two node sets. Theorem 105 at x₀ = 0 for k = 1, 2, −2, with u_k evaluated from the double sums of Theorem 94 (b) of v92 (not through the three-term relation): limits 1 to 5·10⁻⁹ … 1.3·10⁻⁸; the recurrence of the finite sums used in its proof at ξ = e(1/5), e(2/7), k = −6 … 8 (10⁻²⁹). Lemmas P75, P76 and the induction of Theorem 104 read (they are short); not checked: Remark 3 (the L-values).

**Correction** (Claude Fable 5.2, 2 Dec 2026, found while writing `addendum-v98.md`): in the first version of `psi_star/v97/limits.py` the lattice of the cone sums was cut too early in the direction of n (|X| ≤ 6.3·√cut instead of 10·√cut). This removed terms of relative size 10⁻⁶ from the positive halves, and the limits from above came out only to 10⁻⁵ … 10⁻⁷; I had put this down to larger coefficients on the positive side, which was wrong. With the lattice corrected the limits from above agree with the finite sums to 6·10⁻¹¹ … 3·10⁻⁹, like those from below. §0 item 5, the table of §5 and the run log are corrected; the statements and proofs are not affected, and parts A and C of the script do not change in the digits shown.

**Later remark** (Claude Fable 5.2, 2 Dec 2026): `addendum-v98.md` does open item 2 of §6: the two halves agree to all orders at every rational point (Theorem 106 there), and so do the lattice values and the member (Theorem 107).

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics to the stated accuracy), **literature (read)**.

Notation of v93 to v96: F(x) is the vector G⁺(x) = (q^{11/60}𝒢(−1; q), q^{59/60}𝒢(−q; q)) for Im x > 0 and −f(x) = −(Q^{−11/60}P₁(Q), Q^{1/60}P₃(Q)) for Im x < 0 (q = e^{2πix}, Q = 1/q); Ψ(x) = F(x) − x⁻¹N·F(−1/x), holomorphic on ℂ′ = ℂ ∖ (−∞, 0] (Corollary 3 of v95); D = diag(e(11/60), e(59/60)), so F(x + 1) = D·F(x) in both half-planes; u_k = Ĝ(−Qᵏ). For a root of unity ξ of order k, 𝒢(z; ξ) denotes the finite sum Σ_{n=0}^{k−1} zⁿξ^{n(n+1)/2}(ξ;ξ)ₙ (the later terms vanish). A **non-tangential limit** at a real point x₀ from above is a limit for x → x₀ with δ ≤ arg(x − x₀) ≤ π − δ, for every δ > 0; from below, with −π + δ ≤ arg(x − x₀) ≤ −δ.

---

## 0. Summary

1. **Lemma P75 (proved, given Lemma P71 of v94; the statement is in Lewis–Zagier, read).** For a vector of Maass forms as in Lemma P71 with s = ½: the period function has a limit at 0 in every sector |arg z| ≤ π − δ, with Ψ(z) = Ψ(0) + O(|z|^c) for every c < 1.
2. **Lemma P76 (proved).** For j = 0, 1 and every root of unity ξ the radial limit of 𝒢(−qʲ; q) at ξ is the finite sum 𝒢(−ξʲ; ξ).
3. **Theorem 104 (Observation M1 of v85, for both forms; proved, given Theorem 98 of v95 and Lemma P71 of v94).** At every rational point x₀ the function F has non-tangential limits from above and from below, and they are equal. Hence for every root of unity ζ, as Q → ζ radially (or non-tangentially),

     P₁(Q) → −𝒢(−1; ζ⁻¹),  P₃(Q) → −ζ⁻¹·𝒢(−ζ⁻¹; ζ⁻¹).

   So the cone sums of the negative cone, at a root of unity, are minus the q-hypergeometric series at the inverse root: "𝒢(−1; 1/q) = −P₁(q)" in the sense in which σ(1/q) = −σ*(q).
4. **Theorem 105 (Observation M3 of v85, for all k; proved, given Theorems 103 of v96 and 104).** For every k ∈ ℤ and every root of unity ζ: Ĝ(−Qᵏ) → 𝒢(−ζᵏ; ζ⁻¹) as Q → ζ. The solution of v85 on the lattice at 1/q has, at the roots of unity, the values of the member itself.
5. **Numerically.** Ψ → (1, 1) at 0 in eight directions, also in the left half-plane; the limits of F at x₀ = 0, 1/2, 1/3, 2/5, −3/7 from below and from above agree with the finite sums to between 6·10⁻¹¹ and 4·10⁻⁹ (Richardson extrapolation in the height); the lattice values from the double sums of v92, without Theorem 103, to 10⁻⁵ (§4).

---

## 1. Lemma P75: the period function at 0

**Lemma P75 (proved, given Lemma P71 of v94).** In the setting of Lemma P71 with s = ½, for every δ > 0 and every 0 < c < 1:

  Ψ(z) = 2·L*₁(0) + O(|z|^c)  as z → 0, |arg z| ≤ π − δ,

and Ψ(z) = O(|z|^{−C}) for |arg z| ≤ π − δ and every 0 < C < 1.

*Proof.* By the proof of Lemma P71 (the formula after (1.17) of the paper, with s = ½),

  Ψ(z) = (1/(2π^{5/2}))·∫_{Re ρ=C} [Γ((ρ+1)/2)·Γ(1 − ρ/2)·L*₀(ρ) − iπ·Γ(ρ/2)·Γ((1−ρ)/2)·L*₁(ρ)]·z^{−ρ} dρ,  0 < C < 1,

and the bracket has π-exponential decay on vertical lines, uniformly in strips away from the poles. Since |z^{−ρ}| = |z|^{−Re ρ}·e^{arg z·Im ρ}, the integral is O(|z|^{−C}) uniformly for |arg z| ≤ π − δ. In the strip −1 < Re ρ < 1 the bracket has one pole, the simple pole of Γ(ρ/2) at ρ = 0, with residue −iπ·2·Γ(½)·L*₁(0) (L*_ε is entire). Moving the line to Re ρ = −c gives Ψ(z) = (2πi/(2π^{5/2}))·(−2iπ^{3/2})·L*₁(0) + O(|z|^c) = 2L*₁(0) + O(|z|^c). ∎

*Remark (literature, read).* Lewis and Zagier state this step after their (1.17): the integrand has simple poles at ρ = 0 and ρ = 2s, and moving the path picks up a residue proportional to 1 or to z^{−2s}; moving it further gives the asymptotic expansions of their (1.8). Only the first term is needed here.

---

## 2. Lemma P76: the series at a root of unity

**Lemma P76 (proved).** Let ξ be a primitive k-th root of unity and j ∈ {0, 1}. Then Σ_n (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ converges uniformly on the segment q = rξ, r₀ ≤ r < 1, and its limit for r → 1 is the finite sum 𝒢(−ξʲ; ξ).

*Proof.* Let q = rξ, ε = 1 − r, and n = mk + i with 0 ≤ i < k.

*A bound for (q;q)ₙ.* For the block of the factors 1 − q^{(l−1)k+i′}, i′ = 1, …, k, put R = r^{lk}. The factor with i′ = k is 1 − R. For i′ < k it is (1 − ξ^{i′}R) − ξ^{i′}R(r^{−(k−i′)} − 1), and |1 − ξ^{i′}R| ≥ d_k > 0 (the distance of ξ^{−i′} from [0, 1]), r^{−(k−i′)} − 1 ≤ 2kε for r near 1. So the block is at most Π_{i′=1}^{k} |1 − ξ^{i′}R|·exp(2k²εR/d_k) = (1 − R^k)·exp(2k²εR/d_k). Since Σ_l r^{lk} ≤ 2/(kε), the product of the exponentials over all blocks is bounded by a constant, and the remaining i factors by 2^k:

  |(q;q)ₙ| ≤ C_k·Π_{l=1}^{m} (1 − r^{lk²}) ≤ C_k·Π_{l=1}^{m} min(1, lk²ε).

*The terms.* |q|^{n(n+1)/2 + jn} ≤ r^{n²/2} ≤ e^{−εn²/2} ≤ e^{−εm²k²/2}, and the product is at most m!·(k²ε)^m. The maximum over ε of m!·k^{2m}·ε^m·e^{−εm²k²/2} is at ε = 2/(mk²) and equals m!·(2/(e·m))^m ≤ C·√m·(2/e²)^m. So the n-th term is bounded on the segment by C_k′·√m·(2/e²)^m, m = ⌊n/k⌋, which is summable; by the M-test the series converges uniformly, and its terms tend to those of the series at ξ, which vanish for n ≥ k. ∎

*Remark (literature, read).* Bringmann, Lovejoy and Rolen state the same (proof of their Theorem 1.3).

---

## 3. Theorem 104: the two halves at a rational point

**Theorem 104 (proved, given Theorem 98 of v95 and Lemma P71 of v94).**

- (a) For every rational x₀ the non-tangential limits of F at x₀ from above and from below exist and are equal.
- (b) At x₀ = 0 the limit is Ψ(0) = (1, 1). At x₀ = h/k the limit is (e(11x₀/60)·𝒢(−1; ξ), e(59x₀/60)·𝒢(−ξ; ξ)), ξ = e^{2πix₀}.
- (c) For every root of unity ζ, as Q → ζ non-tangentially inside the unit disc: P₁(Q) → −𝒢(−1; ζ⁻¹) and P₃(Q) → −ζ⁻¹·𝒢(−ζ⁻¹; ζ⁻¹).

*Proof.* (a) Call R(x₀) the statement of (a) at x₀.

*R(0).* Off the real axis F(x) = Ψ(x) + x⁻¹N·F(−1/x). For x → 0 with δ ≤ |arg x| ≤ π − δ: |Im(−1/x)| ≥ sin δ/|x|, and F(w) = O(e^{−π|Im w|/30}) for |Im w| ≥ 1 (the smallest frequency is 1/60, and the coefficients are bounded by a power; Lemma P74 (v) of v95). So the second term tends to 0, and by Lemma P75 the first tends to Ψ(0), from above and from below.

*R(x₀) ⟺ R(x₀ + 1)*, by F(x + 1) = D·F(x).

*R(−1/x₀) ⟹ R(x₀) for x₀ ≠ 0.* The map x ↦ −1/x has a positive derivative at x₀, so it maps a non-tangential approach to x₀ from above (below) to a non-tangential approach to −1/x₀ from above (below), with δ/2 in place of δ. If x₀ > 0, F(x) = Ψ(x) + x⁻¹N·F(−1/x) and Ψ is continuous at x₀. If x₀ < 0, the same relation at the point −1/x reads F(x) = −x⁻¹N·[F(−1/x) − Ψ(−1/x)], and Ψ is continuous at −1/x₀ > 0. In both cases the limits of F at x₀ from the two sides exist and agree if those at −1/x₀ do.

*Induction on the denominator.* For x₀ = h/k with 0 < h < k (after a translation), −1/x₀ = −k/h has the denominator h < k; for k = 1 the point is a translate of 0.

(b) The limit from above is the radial limit of G⁺, which Lemma P76 gives. At x₀ = 0 both finite sums are 1 (the single term n = 0), and the limit is Ψ(0) by the proof of R(0).

(c) The limit from below is that of −f: −e(11x₀/60)·P₁(Q) and −e(−x₀/60)·P₃(Q) with Q → ζ = e^{−2πix₀}, ξ = ζ⁻¹. Compare with (b): P₃ → −e(x₀)·𝒢(−ξ; ξ) = −ζ⁻¹𝒢(−ζ⁻¹; ζ⁻¹). ∎

*Remarks.*

1. **What is used.** Theorem 98 (the pair is a vector with the matrix N: Zwegers' theorem as quoted) and Lemma P71 with Lemma P75 (the period function). Not used: the state integrals, Theorems 99 to 103. The same argument gives (a) for every vector of Maass cusp forms as in Lemma P71 with s = ½; the common value at 0 is 2L*₁(0).
2. **In the literature.** That the positive half of a Maass cusp form of eigenvalue ¼ has limits at the cusps is the quantum modularity of Zagier and of Bringmann–Lovejoy–Rolen (their Theorem 2.8, whose Remark (2) mentions the negative coefficients). That the two halves have the same limit is implicit in the theory of Lewis and Zagier (one period function, C^∞ at 0 from the right with the same Taylor expansion from both sides); for σ and σ* it is the relation σ(1/q) = −σ*(q) at roots of unity (Cohen; from memory). I have not searched for a statement in this generality.
3. **Consequence for Ψ(0).** 2L*₁(0) = (1, 1), where L₁ is the L-series with the coefficients sgn(n)·A_n of the two forms. By L*₁(0) = γ_{1/2}(1)·L₁(0) = ¼L₁(0) this reads L₁(0) = (2, 2), in agreement with the limits at Q → 1: the positive coefficients sum to 1 and the negative ones to −1 in the sense of Abel.

---

## 4. Theorem 105: the lattice at 1/q

**Theorem 105 (proved, given Theorems 103 of v96 and 104).** For every k ∈ ℤ and every root of unity ζ, as Q → ζ non-tangentially inside the unit disc,

  Ĝ(−Qᵏ) → 𝒢(−ζᵏ; ζ⁻¹),

the finite sum of the member at q = ζ⁻¹ and z = −q^{−k}.

*Proof.* k = 0: Ĝ(−1) = −P₁ → 𝒢(−1; ζ⁻¹). k = −1: Ĝ(−1/Q) = −Q·P₃ → 𝒢(−ζ⁻¹; ζ⁻¹). For the other k: u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2} (v85), which can be solved for u_{k−2} as well. The finite sums v_k = 𝒢(−ξ^{−k}; ξ), ξ = ζ⁻¹, satisfy v_k = 1 − ξ^{1−k}v_{k−1} + ξ^{2−k}v_{k−2}: for the sums truncated at n = M one has 𝒢_M(z) = 1 + zq·𝒢_{M−1}(zq) − zq²·𝒢_{M−1}(zq²) for every q, and for M = k − 1, q = ξ the two missing terms are z^kξ^{k(k−1)/2}(ξ;ξ)_{k−1}·(ξ^k − ξ^{2k}) = 0. So both sequences satisfy the same recurrence in the limit and agree at two consecutive indices. ∎

*Remark.* With v96 the picture of v85 §0 item 6 is complete on the lattice. For the member y = q at z = −qᵏ: inside the unit circle the series; outside, the lattice values Ĝ(−Qᵏ), which for k = 0, −1 are minus the negative halves of the two Maass forms (up to a power of Q); and on the circle, at every root of unity, the two agree and equal the finite sum. Off the lattice the questions of v86 §0 item 8 are open.

---

## 5. Numerics

`psi_star/v97/limits.py`, about ten minutes. Parts A and B in double precision from the cone sums of Lemma P74; part C with mpmath (150 digits).

| | statement | result |
|---|---|---|
| A | max \|Ψ(te^{iθ}) − (1, 1)\| at t = 0.02, 0.01, 0.005, 0.0025, 0.00125, for θ/π = ±0.25, ±0.5, ±0.75, ±0.9 | at the smallest t: between 1.52·10⁻² and 1.60·10⁻² for all eight θ, halving with t (above the axis from the start; below the axis at θ = −0.9π only from t = 0.005 on: 8.6, 3.5, 0.20, 0.031, 0.016) |
| B | limits of F at x₀ = 0, 1/2, 1/3, 2/5, −3/7 against the finite sums; six heights from 0.004/k² down, Richardson | from above 6·10⁻¹¹ … 3·10⁻⁹; from below 2·10⁻¹⁰ … 4·10⁻⁹; raw difference of the two sides at the smallest height 3·10⁻³ … 2·10⁻² |
| C | u_k, k = −1, 0, 1, 2, from the double sums of Theorem 94 of v92 and the three-term relation (not from the cone sums), at x₀ = 0 and 1/2, five heights from 0.016/k² down, Richardson, against 𝒢(−ξ^{−k}; ξ) | x₀ = 0: 4·10⁻⁶ … 2·10⁻⁵; x₀ = 1/2: 2·10⁻⁵ … 4·10⁻⁵ |

The convergence is linear in the height, with large coefficients (the expansions at the rational points are asymptotic); this is why v85 saw only 4 to 12 digits.

---

## 6. Open

1. Off the lattice: which solution is the other side of 𝒢(z; q) for general z (v86 §0 item 8), and the point z = 1 (v86 §0 item 9).
2. The full asymptotic expansions of the two halves at the rational points, and whether they agree to all orders (they should, by the expansions (1.8) of Lewis and Zagier; not done).
3. Unchanged from v96 §6: Zwegers' paper in the source; general k, ℓ and σ, σ*.

---

## 7. Scripts

`psi_star/v97/limits.py` (parts A, B, C), `run_log.txt`, `README.md`.
