# Mock theta search: addendum v179 (two factors 1/(−q) at the roots of unity of even order, both quadratic coefficients odd: both variables alternate, and a contour in two variables shows that the double sum is the sum of its terms continued to negative indices in both variables, up to any power of t; so the 126 census functions of this kind have at every root of even order the radial limit f^♭(ζ), a finite sum in ℤ[ζ], and an asymptotic expansion in t to all orders; the case of one variable contains σ(q) of Andrews, Dyson and Hickerson; the inequality that v178 had only on a grid is proved by a finite computation)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v178.md`. Task: open items 2 and 3 of v178, the proof of the inequality S < π²/15 for α = 3 and the functions with two factors 1/(−q) and both quadratic coefficients odd at the roots of even order.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v179/check_v179.py`, own code from the text; nothing from `twoalt.py`; 35 seconds). The 12 classes with 126 functions (all linear coefficients odd) and their 2,436 census cells (|κ| < 10⁻⁵). **Lemma P173**: R(·; 0), R(·; π/5) increase and R(·; π) decreases on the grid, with the sign of X − 2cos Θ; W(1) = −π²/4; my own cell bounds (h = 0.004 on [0, 4]², R at the grid points from mpmath) reproduce every line of the table to the last digit (W(3) ≤ −0.4477; S_HH ≤ −0.9405, −0.9412, −0.4516, −0.5239, −0.1428; S of v178 ≤ 0.3581, 0.1703), outside the square below −1.5; the hand bound −0.023π² for (1, ±1, 3). **Theorem 183** and **Observation M55** (a), (b): for the six samples |f − Σ_{j,j′≤NJ} c_{j,j′}| at N²t = 0.04, 0.02, 0.01 as in the table, from the double sums in ball arithmetic (the inner sum as polynomials in the block index at a real point); in one variable (σ(q) at −1, i, e(1/6), and two others) the orders 0.97 to 1.03, 1.91 to 2.04, 2.81 to 3.04; all 126 functions at q = −e^{−0.0025} within 1.5·10⁻⁵ of the 36 terms and within 0.092 of f^♭(−1) = ±4 (62 times +4); the eight functions at other roots as in the table. **Theorem 184**: the values f^♭(ζ) of the table; Remark 2 of §3: −2Σ_{j<M}(−ζ; ζ)_j equals 1 + Σ_{n<N}(−1)^nζ^{n+1}(ζ; ζ)_n at all primitive roots of even order N ≤ 40, and σ(q) = 1 + Σ(−1)^n q^{n+1}(q)_n to q⁸⁰. **M55** (c): f^♭ ≠ 0 at all 5,670 values, smallest 1.657. (d): the coefficients grow as stated; one difference of detail: over the 126 single functions the largest coefficient below q¹⁰⁰⁰ runs from 6.2·10⁵ (d489) to 1.1·10¹⁰ (d4495), slightly wider than the "8·10⁵ to 10¹⁰" of the text, which reads as one function per class (log(max)/√1000 from 0.42 to 0.73). **Corollary 44** and **Corollary 45** follow. The proofs were read: P173 (∂R/∂U = −log|1 − e^{−U−iΘ}|, the cell bound with the bilinear term at a corner, the bound outside the square); Theorem 183 ((−q)_{j−1} has ⌊(j − 1 + M)/N⌋ small factors; the phase identity in two variables; the decomposition (2) of the quadrant m, n ≥ −NJ; H × H, H × L with ψ convex and W(α) + ψ(Θ₂) = Ψ(U, 0) ≤ S_HH, L × L with χ convex along rays from the origin); Theorem 184 (f^♭(−1) = c_{1,1}(−1)). No gap. No slip of my own in the mathematics; one tolerance of mine was set at the printed digit and failed by its last unit (1.52·10⁻⁵ against "1.5·10⁻⁵").

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P173** and **Corollary 45** certified independently on `10⁶` cells in `python-flint` Arb ball arithmetic (`W(3) ≤ −0.4477`, all `5` `S_HH < 0`, `S_v178 ≤ 0.3581 < π²/15`); **Corollary 44** (`12` classes, `126` functions, `2,436` cells `max |κ| = 9.81·10⁻⁶`); **Theorem 183** / **Observation M55** (a), (b) (`6` two-variable samples, all `126` at `q = −e^{−0.0025}` with `62 +4 / 64 −4`, `max |f − 36 terms| = 1.53·10⁻⁵`, `8` functions at `N = 4, 6, 8, 10`); **Theorem 184** Remark 2 **extended** (`σ(q)` exact to **`q³⁰⁰`**, finite-sum identity exact in `ℚ(ζ_N)` for all **even `N ≤ 60`**); **M55** (c) **extended to all even `N ≤ 28`** (`10,962` values of `f^♭`: zero vanishings, `min = 1.6569` at `d4410, e(1/8)`); **M55** (d) confirmed across all `126` functions to `q¹⁰⁰⁰` (`max |coeff| ∈ [6.18·10⁵, 1.11·10¹⁰]`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**, **literature**, **from memory**, **heuristic**.

Notation of v178. ζ is a primitive root of unity of even order N = 2M, q = ζe^{−t}, t → 0⁺. Both factors are 1/(−q), and both quadratic coefficients α, γ are odd, so the linear coefficients δ, ε are odd too; σ, σ′ = ±1 and b is an integer with αγ > b²:

    f = Σ_{m,n≥0} σ^m σ′^n q^{E(m,n)}/((−q)_m(−q)_n),     E(m, n) = (αm² + δm)/2 + bmn + (γn² + εn)/2.

For a census class (a, b, c; s₁, s₂) with a and c odd: (α, δ, σ) = (a, d, s₁) and (γ, ε, σ′) = (c, e, s₂). Further

- D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞ as in v178; with it the terms of f are defined at all integers m, n, and the term at m = −j, n = −j′ (j, j′ ≥ 1) is

      c_{j,j′} = 4σ^j σ′^{j′}·q^{((α−1)j²−(δ−1)j)/2 + bjj′ + ((γ−1)j′²−(ε−1)j′)/2}·(−q)_{j−1}(−q)_{j′−1};

- f^♭(ζ) = Σ_{j,j′=1}^{M} c_{j,j′}(ζ), the same sum at q = ζ; it is in ℤ[ζ];
- for one variable: I = I(α, δ, σ) = Σ_{h≥0} σ^h q^{(αh²+δh)/2}/(−q)_h and c_j = 2σ^j·q^{((α−1)j²−(δ−1)j)/2}·(−q)_{j−1} (v178 with g = 0);
- R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ}), so A(U) = R(U; 0); Θ₁ = π/(2α − 1), Θ₂ = π/(2γ − 1), and

      W(α) = sup_{U≥0} (−αU²/2 + R(U; Θ₁)) + αΘ₁²/2 − πΘ₁,
      S_HH = sup_{U,U′≥0} (−αU²/2 − bUU′ − γU′²/2 + R(U; Θ₁) + R(U′; Θ₂)) + αΘ₁²/2 + |b|Θ₁Θ₂ + γΘ₂²/2 − π(Θ₁ + Θ₂),
      S° = max(S_HH, W(α), W(γ)).

---

## 0. Summary

1. **Lemma P173 (the inequalities; proved, given the computation of §1: bounds on the cells of a grid, with the grid values in ball arithmetic).** (a) W(1) = −π²/4 (**proved** by hand) and W(3) ≤ −0.447. For the seven forms (α, b, γ) of the census with α and γ odd: S_HH ≤ −0.940 for (1, ±1, 3) and (3, ±1, 1), −0.451 for (3, −1, 3), −0.523 for (3, 1, 3), −0.142 for (3, 2, 3). So S° < 0 for all seven. (b) The quantity S of v178 for α = 3: S ≤ 0.359 for b = −1 and S ≤ 0.171 for b = 1, 2; so S < π²/15 = 0.658.
2. **Theorem 183 (terms at negative indices; proved, given Lemma P172 of v178 and the proof of Theorem 181 of v178; §2).** (a) One variable: if W(α) < 0, then for every J ≥ 0

       I = −Σ_{j=1}^{NJ} c_j + O(t^J).

   (b) Two variables: if S° < 0, then for every J ≥ 0

       f = Σ_{j,j′=1}^{NJ} c_{j,j′} + O(t^J).

   The constants depend on N, J and the parameters. In both cases |c_j| ≤ C·t^{⌊(j−1+M)/N⌋} and |c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋}.
3. **Theorem 184 (radial limits and expansions; proved, given Theorem 183; §3).** If S° < 0: f is bounded on the radius at ζ, f(ζe^{−t}) → f^♭(ζ), and f(ζe^{−t}) has an asymptotic expansion Σ_n a_n(ζ)t^n to all orders, the expansion of the formal series Σ_{j,j′≥1} c_{j,j′}(ζe^{−t}) in powers of t (only the terms with j, j′ ≤ N(n + 1) enter a_n). At ζ = −1: f^♭(−1) = 4σσ′(−1)^{(α+γ−δ−ε)/2+b} = ±4. One variable, if W(α) < 0: I → −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}, with an expansion to all orders in the same way.
4. **Corollary 44 (the census; proved, given Theorem 184, Lemma P173 (a) and, for the roots of odd order, Theorem 156 of v165; §4).** The census has 12 classes with two factors 1/(−q), no coupling factor and both quadratic coefficients odd, with 126 functions. Each of them has a radial limit at every root of unity: f^♭(ζ) at the roots of even order, with the expansion of Theorem 184, and f°(ζ) at the roots of odd order (Theorem 156). The measured exponent is 0 in all 2,436 cells of the census. With v171, Theorem 170 of v174 and v175 (both coefficients even, 30 functions) and Theorem 182 of v178 (one odd, 144 functions) every function of the census with two factors 1/(−q) and no coupling factor (300) now has a proved leading term at the roots of even order, up to the vanishing of the constants there.
5. **Corollary 45 (v178 completed; proved, given Lemma P173 (b)).** Corollary 43 (ii) of v178 holds: Theorem 182 of v178 applies to the nine classes with α = 3 (108 functions).
6. **Observation M55 (verified; §4).** (a) The remainders of Theorem 183 are of the order t^J in eleven samples (J = 1, 2, 3; ζ = −1, i, e(1/6)). (b) With 60N terms in each variable f differs from the sum by 6·10⁻¹⁹ to 1.5·10⁻¹³ at N²t = 0.01 in six samples. (c) f^♭(ζ) ≠ 0 for all 126 functions at all primitive roots of even order N ≤ 20 (5,670 values, the smallest modulus is 1.657). (d) The coefficients of these functions grow: the largest for n < 1000 is between 8·10⁵ and 10¹⁰ for one function of each of the twelve classes (over all 126 functions: 6.2·10⁵ to 1.1·10¹⁰, from the check of the second instance).

---

## 1. The inequalities

**Lemma P173 (proved, given the computation described in this section).** The statements of §0 item 1.

*Proof.* *Monotonicity.* d/dU Li₂(e^{−U−iΘ}) = log(1 − e^{−U−iΘ}), so ∂R/∂U = −log|1 − e^{−U−iΘ}|, and with X = e^{−U}: |1 − Xe^{−iΘ}|² − 1 = X(X − 2cos Θ). So R(·; Θ) increases on [0, ∞) if Θ ≤ π/3 and decreases if Θ ≥ π/2; its limit at ∞ is π²/6, and R(0; Θ) = πΘ/2 − Θ²/4 for 0 ≤ Θ ≤ 2π (**classical**). The three cases needed: A = R(·; 0) increases from 0 to π²/6; R(·; π/5) increases from 9π²/100 to π²/6; R(·; π) decreases from π²/4 to π²/6.

*W(1).* Θ₁ = π, the supremum is at U = 0: W(1) = π²/4 + π²/2 − π² = −π²/4.

*The cells.* Let Ψ(U, U′) = −q_aU² − bUU′ − q_cU′² + R₁(U) + R₂(U′) with R₁, R₂ monotone as above (for S_HH: q_a = α/2, q_c = γ/2; for the S of v178: q_a = 3/2, q_c = 1, R₂ = A). On a cell [u, u + h] × [u′, u′ + h] with u, u′ ≥ 0:

    Ψ ≤ −q_au² − q_cu′² + max(−buu′, −b(u + h)(u′ + h)) + max(R₁(u), R₁(u + h)) + max(R₂(u′), R₂(u′ + h)).

Outside the square [0, L]²: U² + U′² ≥ L², so Ψ ≤ −λL² + sup R₁ + sup R₂ with λ the smaller eigenvalue of the form. The script takes h = 0.004 and L = 4 (10⁶ cells), computes R at the grid points in ball arithmetic (80 bits; the radius and 10⁻¹² are added), and adds the cell bounds in double precision with a margin of 10⁻⁹. W(3) is bounded in the same way in one variable. The bounds, with the values at the grid points in brackets:

| quantity | form | bound | at the grid points |
| --- | --- | --- | --- |
| W(3) | | −0.4477 | |
| S_HH | (1, −1, 3), (3, −1, 1) | −0.9405 | −0.9433 |
| S_HH | (1, 1, 3), (3, 1, 1) | −0.9412 | −0.9433 |
| S_HH | (3, −1, 3) | −0.4516 | −0.4579 |
| S_HH | (3, 1, 3) | −0.5239 | −0.5281 |
| S_HH | (3, 2, 3) | −0.1428 | −0.1469 |
| S of v178, α = 3 | b = −1 | 0.3581 | 0.3490 |
| S of v178, α = 3 | b = 1, 2 | 0.1703 | 0.1645 |

Outside the square the bounds are below −1.5 in every case. ∎

*Remark.* For (1, ±1, 3) no computation is needed: −Q ≤ 0, R₁ ≤ π²/4, R₂ ≤ π²/6 and the constant is π²(1/2 + 1/5 + 3/50 − 6/5), so S_HH ≤ −0.023π². For (3, b, 3) the same estimate gives π²/3 − 0.24π² > 0, and the cells are needed.

---

## 2. The terms at negative indices

**Theorem 183 (proved, given Lemma P172 of v178 and the proof of Theorem 181 of v178).** The statements of §0 item 2.

*Proof.* *The size of the terms.* (−q)_{j−1} = Π_{i=1}^{j−1} (1 + q^i). Every factor is at most 2 in modulus, and for i ≡ M mod N the factor is 1 − e^{−ti}, at most ti. There are ⌊(j − 1 + M)/N⌋ such i in [1, j − 1]. The powers of q in c_j and c_{j,j′} are bounded for bounded j, j′. This gives the bounds on c_j and c_{j,j′}; in particular c_j = O(t^J) for j > NJ, and c_{j,j′} = O(t^J) if j > NJ or j′ > NJ.

(a) The proof of Theorem 181 of v178 with g = 0 uses only that δ is odd. It gives, for J ≥ 1,

    I + Σ_{j=1}^{NJ} c_j = 𝓘(α, δ, σ; J),     |𝓘(α, δ, σ; J)| ≤ C·t^{J−1} + (C/t^p)·e^{W(α)/(N²t)},                    (1)

where 𝓘 is the sum over r of the integrals of g_r(k)·π/sin(πk)/(2πi) over the left side and the horizontal sides of the half strip Re k ≥ −J − ½, |Im k| ≤ Θ₁/(N²t) (in v178 the exponent is W(V) + αΘ₀²/2 − πΘ₀, which at V = 0 is W(α)). If W(α) < 0 the right side is O(t^{J−1}). Apply this with J + 1 in place of J and drop the terms with NJ < j ≤ N(J + 1), which are O(t^J): the remainder is O(t^J). For J = 0 this says that I is bounded.

(b) Write m = Nk + r, n = Nl + r′ with 0 ≤ r, r′ < N. For integers k, l

    σ^m σ′^n ζ^{E(m,n)} = σ^r σ′^{r′} ζ^{E(r,r′)}·(−1)^{k+l},

because E(Nk + r, Nl + r′) − E(r, r′) is the sum of the two differences treated in the proof of Theorem 181 (each gives the sign (−1)^k, (−1)^l, since δ and ε are odd) and of bN(Nkl + kr′ + lr), a multiple of N. Put

    G_{r,r′}(k, l) = σ^r σ′^{r′} ζ^{E(r,r′)}·e^{−tE(Nk+r, Nl+r′)}·D_r(k)·D_{r′}(l),

an entire function of (k, l), and τ(m, n) = (−1)^{k+l}G_{r,r′}(k, l). By Lemma P172 (b), τ(m, n) is the term of f for m, n ≥ 0, τ(−j, −j′) = c_{j,j′}, and

    τ(−j, n) = c_j·(the term of I(γ, ε − 2bj, σ′) at n, continued),     τ(m, −j′) = c′_{j′}·(the term of I(α, δ − 2bj′, σ) at m, continued),

with c_j for (α, δ, σ) and c′_{j′} for (γ, ε, σ′); note that ε − 2bj and δ − 2bj′ are odd.

*The residue theorem.* Let 𝒞₁ be the boundary of the half strip Re k ≥ −J − ½, |Im k| ≤ τ₁ = Θ₁/(N²t), and 𝒞₂ the same with τ₂ = Θ₂/(N²t). The residue of π/sin(πk) at an integer k is (−1)^k, the function G is entire and decays like a Gaussian to the right in both variables (the form is positive definite), so the residue theorem in k and then in l gives

    Σ_{m,n≥−NJ} τ(m, n) = 𝓘 := Σ_{r,r′} (2πi)^{−2} ∫_{𝒞₁}∫_{𝒞₂} G_{r,r′}(k, l)·π²/(sin(πk) sin(πl)) dl dk,

and in one variable Σ_{n≥−NJ} τ(−j, n) = c_j·𝓘(γ, ε − 2bj, σ′; J), Σ_{m≥−NJ} τ(m, −j′) = c′_{j′}·𝓘(α, δ − 2bj′, σ; J). The quadrant m, n ≥ −NJ is the union of the quadrant m, n ≥ 0 and the two strips −NJ ≤ m < 0 and −NJ ≤ n < 0, which overlap in the square of the c_{j,j′}. So

    f = Σ_{j,j′=1}^{NJ} c_{j,j′} + 𝓘 − Σ_{j=1}^{NJ} c_j·𝓘(γ, ε − 2bj, σ′; J) − Σ_{j′=1}^{NJ} c′_{j′}·𝓘(α, δ − 2bj′, σ; J).                    (2)

By (1) the last two sums are O(t^{J−1}) + (C/t^p)·e^{max(W(α),W(γ))/(N²t)}.

*The Gaussian off the axes.* For k = κ + iτ, l = κ′ + iτ′ put U = N²tκ, U′ = N²tκ′, Θ = N²t|τ|, Θ′ = N²t|τ′|. Then, as in Theorem 178 of v177,

    |e^{−tE(Nk+r, Nl+r′)}| ≤ exp((−αU²/2 − bUU′ − γU′²/2 + αΘ²/2 + |b|ΘΘ′ + γΘ′²/2)/(N²t))·e^{C(1+|U|+|U′|)}.

𝒞₁ consists of two horizontal sides (H) and the left side (L), and so does 𝒞₂; 𝓘 has four kinds of parts.

*H × H.* Θ = Θ₁, Θ′ = Θ₂, |1/sin| ≤ 4e^{−πΘ₁/(N²t)} and 4e^{−πΘ₂/(N²t)}, and Lemma P172 (c) bounds D_r(k) and D_{r′}(l). The integrand is at most (C/t^{2p})·exp(Ψ(U⁺, U′⁺)/(N²t))·e^{C(1+|U|+|U′|)}, where Ψ is the function under the supremum in S_HH plus its constant. Since Ψ ≤ S_HH and Ψ ≤ C − λ(U² + U′²) with λ > 0, the integral over κ, κ′ ≥ −J − ½ is at most (C/t^{2p+2})·e^{S_HH/(N²t)}.

*H × L* (k on a horizontal side, l on the left side; L × H is the same with the roles exchanged). Now κ′ = −J − ½, so U′ = O(t), Θ′ ≤ Θ₂, |1/sin(πl)| = 1/cosh(πτ′) ≤ 2e^{−πΘ′/(N²t)}, and Lemma P172 (d) gives |D_{r′}(l)| ≤ C·t^{J−1}(1 + |τ′|)^J·e^{(πΘ′/2−Θ′²/4)/(N²t)}. The exponent, times N²t, is at most

    (−αU²/2 + R(U⁺; Θ₁) + αΘ₁²/2 − πΘ₁) + ψ(Θ′),     ψ(Θ′) = (2γ − 1)Θ′²/4 + |b|Θ₁Θ′ − πΘ′/2.

The first bracket is at most W(α). ψ is convex with ψ(0) = 0, so ψ ≤ max(0, ψ(Θ₂)) on [0, Θ₂]. And W(α) + ψ(Θ₂) ≤ S_HH: take in S_HH the point U′ = 0 and U at the maximum of the first bracket, and use R(0; Θ₂) = πΘ₂/2 − Θ₂²/4. So the exponent is at most max(W(α), S_HH) ≤ S°, and the integral is at most (C/t^{p+3})·e^{S°/(N²t)}.

*L × L.* Both variables on the left sides. With Lemma P172 (d) for both factors the integrand is at most C·t^{2J−2}(1 + |τ|)^J(1 + |τ′|)^J·exp(χ(Θ, Θ′)/(N²t)),

    χ(Θ, Θ′) = (2α − 1)Θ²/4 + (2γ − 1)Θ′²/4 + |b|ΘΘ′ − π(Θ + Θ′)/2     on [0, Θ₁] × [0, Θ₂].

At the corners: χ(0, 0) = 0, χ(Θ₁, 0) = −π²/(4(2α − 1)), χ(0, Θ₂) = −π²/(4(2γ − 1)), and χ(Θ₁, Θ₂) is the value of Ψ at U = U′ = 0, at most S_HH. On each of the two far edges χ is convex, so χ ≤ −c₀ < 0 there. The quadratic part of χ is ≥ 0 on the rectangle, so χ is convex on every segment from the origin, and χ(sP) ≤ s·χ(P) ≤ −c₀s for P on a far edge and 0 ≤ s ≤ 1. Since s ≥ (Θ/Θ₁ + Θ′/Θ₂)/2, χ ≤ −c(Θ + Θ′), the integrand is at most C·t^{2J−2}(1 + |τ|)^J(1 + |τ′|)^J·e^{−c(|τ|+|τ′|)}, and the integral is O(t^{2J−2}).

*Together.* If S° < 0, (2) gives f = Σ_{j,j′≤NJ} c_{j,j′} + O(t^{J−1}) for J ≥ 1. With J + 1 in place of J and the bound on c_{j,j′} for j > NJ or j′ > NJ the remainder is O(t^J). ∎

*Remarks.* 1. In one variable the sum over h ≥ 0 is minus the sum over h < 0 (v178). In two variables the sum over the quadrant m, n ≥ 0 is plus the sum over the opposite quadrant m, n < 0; the two mixed quadrants do not appear, because each of them is a one-variable integral times a bounded factor.

2. Why the contour in two variables is needed: expanding in one variable and bounding the sum over the other term by term costs the growth of the other variable, sup(−γV²/2 + A(V)), which is π²/12 for γ = 1 and 0.566 for γ = 3. For (3, b, 3) this is more than the gain of the contour in the first variable, which is π²/20 = 0.493 at U = 0. In two variables the other factor is taken off the axis too, where it is e^{(πΘ/2−Θ²/4)/(N²t)} in place of e^{A(V)/(N²t)}, and the cross term costs only |b|Θ₁Θ₂.

---

## 3. The limits and the expansions

**Theorem 184 (proved, given Theorem 183).** The statements of §0 item 3.

*Proof.* Theorem 183 (b) with J = 0 is the boundedness. With J = 1: f = Σ_{j,j′≤N} c_{j,j′}(q) + O(t); each c_{j,j′}(ζe^{−t}) is an entire function of t, and at t = 0 it is 0 if j > M or j′ > M, because then (−ζ; ζ)_{j−1} or (−ζ; ζ)_{j′−1} contains the factor 1 + ζ^M = 0. So f → f^♭(ζ). For the expansion: by the bound on c_{j,j′} the series Σ_{j,j′≥1} c_{j,j′}(ζe^{−t}) converges in ℂ[[t]], and its coefficient of t^n is the coefficient of t^n in the finite sum over j, j′ ≤ N(n + 1). Theorem 183 (b) with J = n + 1 shows that f minus the first n + 1 terms of this series is O(t^{n+1}). At ζ = −1: M = 1 and f^♭ = c_{1,1}(−1) = 4σσ′(−1)^{(α−δ)/2+b+(γ−ε)/2}. One variable: the same with Theorem 183 (a). ∎

*Remarks.* 1. **A formal series at the roots of even order.** F^♭(q) = Σ_{j,j′≥1} c_{j,j′}(q) is a sum of polynomials in q^{±1} with the weights (−q)_{j−1}(−q)_{j′−1}; it has a value at every root of even order and a power series in t around it, like an element of the Habiro ring (**from memory** for the comparison), and f has the same values and series there. For the classes (3, ±1, 3) the exponent of q in c_{j,j′} is the positive definite form j² ± jj′ + j′² plus linear terms, so F^♭ also converges for |q| < 1. This holomorphic function has the same expansions at the roots of even order as its formal series, and so as f: it is 4σσ′q^k times a sum with two factors (−q) and the form (2, ±1, 2), for which the bound on the tail is Theorem 186 of v180; this is the mirror of v182 (Theorem 190 there), and for b = −1 these sums are census functions, among them the class of d1152.

2. **The case of one variable and σ(q).** For (α, δ, σ) = (1, 1, +), I is σ(q) = Σ_{n≥0} q^{n(n+1)/2}/(−q)_n of Andrews, Dyson and Hickerson (**literature**: Invent. Math. 91 (1988); the definition as in Lovejoy and Osburn, arXiv:1502.01109, and Bringmann and Nazaroglu, arXiv:2205.02643). Here c_j = 2(−q)_{j−1}, and Theorem 183 (a) with W(1) = −π²/4 gives

       σ(ζe^{−t}) = −2·Σ_{j=0}^{NJ−1} (−q; q)_j + O(t^J),     σ(ζe^{−t}) → −2·Σ_{j=0}^{M−1} (−ζ; ζ)_j

   at the roots of even order. This agrees with the classical identity σ(q) = 1 + Σ_{n≥0} (−1)^n q^{n+1}(q; q)_n (checked to q^80), whose right side is a finite sum at a root of unity: the two finite sums are equal at all primitive roots of even order N ≤ 40 (script, part 5). That σ(q) has values at roots of unity given by finite sums, and that they are those of −σ*(1/q), is known (**from memory**: Cohen; Zagier's examples of quantum modular forms); the formula above for the even roots was not looked up. So the 126 functions are double sums of the same mechanism as σ(q) at the roots of even order.

3. **They are not of the arithmetic type of σ(q).** The coefficients of σ(q) are small and are given by the arithmetic of ℚ(√6) (**literature**, Andrews, Dyson and Hickerson). The coefficients of the 126 functions grow: the largest for n < 1000 is 8·10⁵ to 10¹⁰ (Observation M55 (d)), with log(max)/√1000 between 0.43 and 0.73. Reading (**heuristic**): the growth comes from the saddles with a non-zero volume of v159, which give terms of modulus 1 on a radius and grow off it; on the radius the functions are bounded, at every root of unity.

---

## 4. The census and the numerics

**Corollary 44.** The statements of §0 item 4, with the labels given there.

*Proof.* The classes and counts are in `twoalt.py`, part 0: (1, ±1, 3; ±, +) and (3, ±1, 1; −, +) with 8 functions each, (3, b, 3; −, +) with 16 and (3, b, 3; +, +) with 10 for b = −1, 1, 2; all linear coefficients are odd. Their forms are the seven of Lemma P173 (a), so Theorem 184 applies. Theorem 156 of v165 is for two factors 1/(−q) at the roots of odd order. The counts 30, 144, 126 of the 300 functions by the parities of the two coefficients are those of v174, v178 and part 0. ∎

**Corollary 45 (proved, given Lemma P173 (b)).** The statement of §0 item 5: the hypothesis S < π²/15 of Theorem 182 of v178 holds for α = 3 and b = −1, 1, 2, the forms of the nine classes of Corollary 43 (ii).

**Observation M55 (verified).** The statement of §0 item 6.

*The numerics* (`twoalt.py`; ball arithmetic, 400 + 5/(N²t) bits, the sums over 3.2N/(N²t) + 50 terms in each variable).

(a), (b) |f − Σ_{j,j′≤NJ} c_{j,j′}| at N²t = 0.04, 0.02, 0.01, and the order between the last two steps:

| (α, δ, σ; γ, ε, σ′; b) | ζ | J = 1 | J = 2 | J = 3 | 60N terms |
| --- | --- | --- | --- | --- | --- |
| (1, 1, +; 3, 1, +; 1) | −1 | 1.5·10⁻¹, 7.9·10⁻², 4.0·10⁻² (0.99) | 7.9·10⁻³, 2.3·10⁻³, 5.8·10⁻⁴ (1.96) | 1.2·10⁻⁴, 1.0·10⁻⁴, 1.4·10⁻⁵ (2.90) | 6.2·10⁻⁴, 4.2·10⁻⁹, 6.0·10⁻¹⁹ |
| (3, 1, −; 3, 3, +; 2) | −1 | 1.1·10⁻¹, 7.8·10⁻², 4.0·10⁻² (0.98) | 2.9·10⁻², 2.1·10⁻³, 5.7·10⁻⁴ (1.91) | 3.6·10⁻², 8.4·10⁻⁵, 1.3·10⁻⁵ (2.66) | 3.6·10⁻², 9.7·10⁻⁶, 1.5·10⁻¹³ |
| (3, −1, +; 3, 1, +; −1) | −1 | 1.6·10⁻¹, 7.8·10⁻², 4.0·10⁻² (0.99) | 9.6·10⁻³, 2.2·10⁻³, 5.7·10⁻⁴ (1.93) | 2.3·10⁻³, 9.7·10⁻⁵, 1.3·10⁻⁵ (2.84) | 1.7·10⁻³, 4.4·10⁻⁸, 3.2·10⁻¹⁸ |
| (3, −1, +; 1, 1, +; −1) | i | 3.6·10⁻¹, 1.8·10⁻¹, 9.0·10⁻² (1.01) | 2.0·10⁻², 5.3·10⁻³, 1.3·10⁻³ (1.99) | 1.2·10⁻³, 2.5·10⁻⁴, 3.2·10⁻⁵ (2.95) | 7.5·10⁻⁴, 1.5·10⁻⁸, 2.2·10⁻¹⁸ |
| (3, 1, +; 3, 5, +; 1) | i | 4.6·10⁻¹, 2.4·10⁻¹, 1.2·10⁻¹ (0.98) | 2.2·10⁻², 6.5·10⁻³, 1.7·10⁻³ (1.93) | 1.3·10⁻⁴, 2.9·10⁻⁴, 4.0·10⁻⁵ (2.83) | 1.9·10⁻³, 2.4·10⁻⁸, 3.5·10⁻¹⁸ |
| (1, 3, −; 3, −1, +; −1) | e(1/6) | 1.9, 9.2·10⁻¹, 4.5·10⁻¹ (1.01) | 1.0·10⁻¹, 2.7·10⁻², 6.7·10⁻³ (2.00) | 6.1·10⁻³, 1.3·10⁻³, 1.6·10⁻⁴ (2.96) | 3.8·10⁻³, 5.2·10⁻⁸, 7.5·10⁻¹⁸ |

In one variable (σ(q) at −1, i, e(1/6); (3, 1, −) at −1; (3, −1, +) at i) the orders are 0.97 to 1.03, 1.91 to 2.04, 2.81 to 3.04. With 60N terms N²t·log of the difference at N²t = 0.01 is −0.42, −0.30, −0.40, −0.41, −0.40, −0.39; the bounds S° of Lemma P173 for the horizontal parts are −0.45, −0.14, −0.45, −0.45, −0.45, −0.45, and a factor 1/t is 0.06 to 0.08 in these units. For σ(q) (W = −π²/4) the difference with 40N terms is 7·10⁻¹⁵, 2·10⁻²⁴, 5·10⁻³⁵: there the left sides dominate, and the decay is not e^{−c/(N²t)} with a fixed c (§5).

*All 126 functions at q = −e^{−t}, t = 0.0025:* f agrees with the 36 terms j, j′ ≤ 6 within 1.5·10⁻⁵ and with f^♭(−1) = ±4 within 0.092; the limit is +4 for 62 functions and −4 for 64.

*Other roots, N²t = 0.02:*

| function | ζ | f^♭(ζ) | f | differences for J = 1, 2, 3 |
| --- | --- | --- | --- | --- |
| d517 (1, −1, 3; −, +) | i | −12 + 8i | −12.286 + 8.110i | 2.9·10⁻¹, 8.6·10⁻³, 4.1·10⁻⁴ |
| d2901 (3, 1, 1; −, +) | −i | 8 + 4i | 8.119 + 4.044i | 1.8·10⁻¹, 5.1·10⁻³, 2.4·10⁻⁴ |
| d3844 (3, −1, 3; +, +) | i | −4 − 8i | −4.070 − 8.078i | 1.8·10⁻¹, 4.9·10⁻³, 2.2·10⁻⁴ |
| d4697 (3, 2, 3; −, +) | i | 4 + 16i | 3.957 + 15.978i | 3.1·10⁻¹, 8.5·10⁻³, 3.5·10⁻⁴ |
| d4644 (3, 2, 3; +, +) | e(1/6) | 2 + 10√3·i | 1.780 + 17.488i | 3.4·10⁻¹, 9.2·10⁻³, 3.8·10⁻⁴ |
| d785 (1, 1, 3; +, +) | e(5/6) | −26 + 2√3·i | −26.382 + 3.468i | 5.2·10⁻¹, 1.5·10⁻², 7.1·10⁻⁴ |
| d4372 (3, 1, 3; −, +) | e(3/8) | −3.799 − 20.770i | −4.087 − 21.181i | 4.2·10⁻¹, 1.2·10⁻², 5.3·10⁻⁴ |
| d3896 (3, −1, 3; −, +) | e(1/10) | −42.180 + 58.860i | −43.200 + 59.833i | 1.4, 4.1·10⁻², 1.8·10⁻³ |

(c), (d): parts 5 and 6 of the script.

---

## 5. Remarks

1. **The rule at even order for two factors 1/(−q), complete.** From one block of N terms to the next a variable with an odd quadratic coefficient changes sign and one with an even coefficient does not (v178). Both even: the termwise bound is attained (Theorem 170 of v174). One odd: the exponent 1/60, the alternating variable contributes its terms at negative indices (Theorem 182 of v178). Both odd: bounded, with the limit f^♭(ζ), the terms at negative indices in both variables (Theorem 184).

2. **The remainder is a power of t, and no more is proved.** The horizontal sides give e^{S°/(N²t)}, but the left sides give C_J·t^{J−1} with a constant that depends on J. So Theorem 183 does not say that f minus a suitable number of terms is exponentially small. In the samples with α or γ = 3 the difference with 60N terms follows the horizontal bound; for σ(q), where that bound is e^{−π²/(4N²t)}, the difference with 40N terms is far larger than the bound and is the left side.

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the expansion of Theorem 181 in one variable, with the other summed term by term | for (3, b, 3) the exponent at U = 0 is 0.566 − π²/20 = +0.07 | the contour is needed in both variables (§2, remark 2); for (1, ±1, 3) the one-variable argument would do |
| the cell bound with R(·; π/5) taken as decreasing | the derivative is −log\|1 − e^{−U−iΘ}\| > 0 for Θ ≤ π/3: it increases | the monotonicity of the three functions is part of Lemma P173 and is tested on the grid by the script |
| the estimate of S_HH by the suprema of R₁, R₂ alone | negative for (1, ±1, 3), positive for (3, b, 3) | the cells are needed for (3, b, 3); the margin there is 0.14 for b = 2 |
| the limit f^♭ from N²t = 0.08, 0.04, 0.02 by extrapolation | errors up to 0.4 (3.58 against 4 for (3, 2, 3)) | at N²t = 0.08 the exponentially small parts are not small; with 0.02, 0.01, 0.005 the extrapolation agrees within 4·10⁻⁵, and the script compares with the terms of Theorem 183 instead |
| "the difference with a fixed large number of terms is e^{−c/(N²t)}" | σ(q), 40N terms: N²t·log = −1.30, −1.08, −0.79 at N²t = 0.04, 0.02, 0.01 | not a fixed rate (remark 2); nothing of this kind is claimed |
| are the 126 functions series with small coefficients, like σ(q)? | no: the largest coefficient for n < 1000 is 8·10⁵ to 10¹⁰ | §3, remark 3 |

---

## 6. Open

1. A check of this addendum by the second instance.
2. A bound on c_{j,j′} uniform in j, j′ and t: Lemma P174 of v180, which gives the expansions of F^♭ in the disk for (3, ±1, 3) (§3, remark 1; Theorem 190 of v182). Open: an exponentially small remainder (§5, remark 2); in the samples of v182 the difference between f and F^♭ decays like e^{−0.42/(N²t)}.
3. The coefficients a_n(ζ) of the expansions. The relation between the values f^♭(ζ) at the roots of even order and f°(ζ) at the roots of odd order: along e(−h/p) the two have the same saddles, rates and power series, and x → −1/x leads to a pair of partner sums at e(p/2h), not back to f (v184, Observations M63 to M66). Open: an exact transformation law, as σ(q) has.
4. f^♭(ζ) ≠ 0 for every even N (checked for N ≤ 20); C_f(ζ) ≠ 0 in v178 likewise.
5. At even order: the classes with a factor (−q) outside Theorem 171 of v174: done in v180 (Theorems 185 to 187 there) for all 616 functions with a factor (−q). Everywhere: the functions with a factor 1/(q)_n or the coupling factor; expansions in t for the growing functions.

## Scripts

`psi_star/v179/twoalt.py` with `run_log.txt` (1 minute; python-flint, numpy; reads `census2/`, writes nothing); `psi_star/v179/README.md`.
