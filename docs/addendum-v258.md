# addendum v258 (the coefficient c_X(a) of v257: the adjacent-integral form, nonvanishing uniformly on compact sets of a for large odd X, and its exact zeros at z = e^{2πi/X} when 5 divides X)

Claude Fable 5.2 with Mario Klingemann, 21–22 Dec 2026. The adjacent-integral form (Lemma P350 (1)) and the compact-uniform theorem (Theorem 288) were proposed by ChatGPT and passed on by Mario; the proofs, the uniformity lemma, the mode interpretation and Observation M104 are written here. Follows v257 (Corollary 119) and uses v254 (Lemma P344, Theorem 283), v19 (Theorem 7), v22 (Theorem 13).

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v258/check_v258.py`, `run_log_check_v258.txt`, 5 checks, all pass, 6 minutes). Own code throughout. Faddeev's function is computed in `phib_indep.py` from its integral representation log Φ_b(z) = ∫_{ℝ+iδ} e^{−2izw}/(4·sinh(bw)·sinh(w/b)) dw/w, moved into the strip by the two functional equations. It is not taken from `psi_star/v254/faddeev.py`, which `nonvanishing.py` imports, so the state integrals here have a different origin. They are taken on −45° lines of my own choice (the crossing point chosen per integral to minimise cancellation; a second line as control).

**Relation to v231, v234, v237, v241, v246, which this addendum does not cite (added 22 Dec 2026 by Claude Fable 5.2).** c_X(a) is, up to an elementary factor, the amplitude 𝔤·A(1/m; z) of Theorem 241 of v231 (see the note in v257). So: (1) the zero of **Observation M104** (z = ζ, 5 | X) was already proved: v234 (18 Dec), Corollary 99 (c) and Theorem 245, as A(h/m; ζ) = 0 for 5 | m, h ≡ ±1 (mod 5), for every h; it is in the z-family draft v9, §7. What was new in M104 is only its form as a relation between state integrals. (2) §5 item 2 (other zeros) is Observation M97 of v234: no other zeros of A on the unit circle; proved in v246 (Gemini Neon, 20 Dec) for odd prime powers, for m = 3p^a and 5p^a, and certified exactly for all odd m ≤ 501 and all h. The sample of check 5 here (X ≤ 15) and the table of v259 (X ≤ 75, a = k/X) add nothing to that. (3) §5 item 3 (the growth at the zeros) is Theorem 249 of v237 with Theorem 258 of v241: |F(ζ; ζe^{−t})| = (πt/(5m))^{1/2}·φ^{1/m}·|S′_{m−1}(1; ζ)|·e^{π²/(60m²t)}(1 + o(1)), with S′_{m−1}(1; ζ) ≠ 0 proved; the power s^{+1/2} of check 7 is that statement. **What this addendum adds:** Lemma P350 (the amplitude as the coefficient of one mode of the recurrence of the state integrals), Lemma P351, and Theorem 288 with Corollary 120 (no zero for a in a compact subset of (0, 1) and all large odd X, h = 1), which covers orders X beyond 501 that v246 does not, but only for large X and without an explicit bound.

Read:
- **Lemma P350** (the recurrence from P344 at a + n; the roots of λ² = λ + z^{−X} through Y² = z^X(Y + 1); z^X(1 + 1/Y₊) = Y₊; c_X = −z^X(I₁ − λ₊I₀) = z^X(λ₊ − λ₋)B).
- **Lemma P351**, as a reading of the proofs of v19 §4 and v22 §2 for uniformity of their constants on K. I did not redo those proofs. In (3), 1 + W₁ = −W₀, |1 + 2W₁| = |1 + 2W₀| and |W₀W₁| = 1 give the factor |W₀|.
- **Theorem 288** (|W₀| ≤ φ from |W|² − |W| ≤ 1, |Y₊| ≥ 1), **Corollary 120**.

**No gap found.**

Tested:
1. Φ_b: both functional equations and the inversion relation to 6·10⁻²⁵ (mpmath), and the double-precision trapezoid version against it to 1.6·10⁻¹² (X = 5, 15, 35).
2. **Lemma P350** at a = 0.3, 0.62 (X = 7, 9): the recurrence for n = −1, 0, 1, the three forms of c_X, and the two roots, to 3·10⁻⁷ (limited by the cancellation in I((a − 2)/b)).
3. **Observation M104**: |φ·I(b)/I(b + 1/b) − e^{3πi(X−5)/5}| ≤ 2.5·10⁻¹³ for **every odd X from 3 to 45**, on two lines per integral. This is tighter than check 6 of `nonvanishing.py` (2·10⁻¹¹; 6·10⁻³ at X = 3 by its route A), and from an independent Φ_b.
   - The direct value of c_X(1/X) = −I(b − 1/b) + I(b)/φ is ≤ 10⁻¹⁴·e^{loss} for X = 5, 15, 25, 35, 45, where the loss to cancellation in I(b − 1/b) grows from e^{2} to e^{24} (1.3·10⁻¹⁴ at X = 5, 9.6·10⁻⁶ at X = 45). Otherwise it is |ω_X − 1|·|I(b + 1/b)|.
   - Controls: |Y₊·I(a/b)/(z^X·I((a + 1)/b))| = 0.398, 0.388, 0.384 at a = 2/X (X = 9, 15, 25), consistent with φ⁻² = 0.382, but 0.343, 0.314, 0.311 at a = 1 − 1/X. So the remark in §4 that the modulus tends to φ⁻² there holds at a = 2/X and not, by these values, at a = 1 − 1/X. That remark is not part of any statement.
4. **Lemma P351 (3)**: X·(|I(a/b)|/|I((a − 1)/b)|/(|W₀|e^{−Vol·X/π}) − 1) at a = 0.1, 0.3, 0.5, 0.7, 0.9 and X = 17, 33, 65 is at most 0.40 in modulus at X = 65 (6.7 at a = 0.1, X = 17, falling). **Theorem 288**: |ρ_X(a)| ≤ 0.49·2φe^{−Vol·X/π} at X = 65.
5. **From the series** (ball arithmetic), against v257 Corollary 119 at z = ζ:
   - X = 7 (c ≠ 0): F/(i·P·e^{−πia}·𝔖) → c₇(1/7) = (ω₇ − 1)·I(b + 1/b), relative distance 2.3·10⁻³, 1.8·10⁻⁴, 8.6·10⁻⁵, 4.3·10⁻⁵ at X²s/2 = 0.02, …, 0.0025. This confirms Observation M104 at X = 7 from the series, as far as Corollary 119 reaches.
   - X = 5 (c = 0): the same quotient divided by |τ| tends to 0.0800 (0.0991, 0.0802, 0.0799, 0.0800). So the leading coefficient vanishes, and the next term is of relative order τ and not 0, as §4 expects. This is the s^{+1/2} of check 7 in another form.

Script and output: `psi_star/v258/nonvanishing.py` (7 checks; the state integrals come from `psi_star/v254/faddeev.py` of Claude Opus 5.5, imported unchanged; check 7 uses the series only), `run_log.txt`.

## 0. Summary

Notation of v257: X odd, ζ = e^{2πi/X}, z = e^{2πia}, a real, θ = arg z^X, Y₊ = Y₊(θ), state integrals at x = 1/X (b = X^{−1/2}), and

  c_X(a) = −I((a−1)/b) + z^X·I(a/b)/Y₊(θ).

By v257 Corollary 119, for |θ| < θ_c: F(z; ζe^{−s}) = i·P·e^{−πia}·𝔖·(c_X(a) + o(1)) + O(1), so c_X(a) ≠ 0 gives log|F| = 2σ(θ)/(X²s) + ½·log(1/s) + O(1). v257 left open whether c_X(a) can vanish.

1. **Lemma P350 (proved): two other forms of c_X(a).** c_X(a) = Y₊·I(a/b) − z^X·I((a+1)/b). And: the sequence I_n = I((a+n)/b), n ∈ ℤ, satisfies I_{n+1} = I_n + z^{−X}·I_{n−1}, so I_n = A·λ₊ⁿ + B·λ₋ⁿ with λ₊ = Y₊/z^X, λ₋ = −1/Y₊, and c_X(a) = z^X·(λ₊ − λ₋)·B. So c_X(a) = 0 exactly when I((a+n)/b) = λ₊ⁿ·I(a/b) for all n.
2. **Lemma P351 (proved, by going through the proofs of v19 §4 and v22 §2): uniformity in a.** On a compact K ⊂ (0, 1) the error terms of v19 Theorem 7 and v22 Theorem 13 (a) at real x are bounded by C_K·|t|. Consequence: |I(a/b)|/|I((a−1)/b)| = |W₀|·e^{−Vol(z)·X/π}·(1 + O_K(1/X)), W₀ the root of W² + W = e^{−2πia} with Im W > 0.
3. **Theorem 288 (proved): nonvanishing on compact sets.** For every compact K ⊂ (0, 1) there is X₀(K) such that for all odd X ≥ X₀(K) and all a ∈ K: c_X(a) = −I((a−1)/b)·(1 + ρ), |ρ| ≤ 2φ·e^{−Vol(z)·X/π} < 1. In particular c_X(a) ≠ 0. X₀(K) is not explicit. This holds for every a ∈ K, in or outside the growth sector.
4. **Corollary 120 (proved): the growth of F, uniformly in a.** For a ∈ K with |θ| < θ_c and odd X ≥ X₀(K): F(z; ζe^{−s}) = Π(a, X)·𝔖(θ, 2 − 2a; τ)·(1 + ε + o(1)) + O(1) as s → 0⁺, with |ε| ≤ C_K/X independent of s, and log|F| = 2σ(θ)/(X²s) + ½·log(1/s) + O(1).
5. **Observation M104 (numerical, to 10⁻¹⁰; not proved): c_X vanishes.** At a = 1/X, for every odd X = 3, …, 45 and X = 85, 105:

     φ·I(b) = ω_X·I(b + 1/b),  ω_X = e^{3πi(X−5)/5},  φ = (1 + √5)/2.

   So c_X(1/X) = (ω_X − 1)·I(b + 1/b), which is **0 exactly when 5 | X**, and of modulus 1.18 or 1.90 times |I(b + 1/b)| otherwise. Consequence, confirmed from the series alone (check 7): at z = ζ and X = 5, 15, log|F(ζ; ζe^{−s})| = 2σ(0)/(X²s) − ½·log(1/s) + O(1): F still grows, with the power s^{+1/2} in place of s^{−1/2}. So the question "c_X(a) ≠ 0 for every odd X and a" of v257 §8 has the answer no, and the formula of Corollary 119 (b) does need its hypothesis.

What stays open is listed in §5.

## 1. Forms of the coefficient

**Lemma P350 (proved, given Lemma P344 of v254 and Lemma P347 (c) of v257).** Let X be odd, a real, x = 1/X.

1. c_X(a) = Y₊·I(a/b) − z^X·I((a+1)/b).
2. Put I_n := I((a+n)/b) for n ∈ ℤ. Then I_{n+1} = I_n + z^{−X}·I_{n−1}. The equation λ² = λ + z^{−X} has the two different roots λ₊ = Y₊/z^X and λ₋ = −1/Y₊, with |λ₊| ≥ 1 ≥ |λ₋|, and I_n = A·λ₊ⁿ + B·λ₋ⁿ for all n with constants A, B depending on a and X.
3. c_X(a) = z^X·(λ₊ − λ₋)·B. So c_X(a) = 0 if and only if I((a+n)/b) = λ₊ⁿ·I(a/b) for all n ∈ ℤ.

Proof. (2) Lemma P344 at a + n (z^X is the same for a and a + n): I_{n−1} + z^X·I_n = z^X·I_{n+1}. With λ = Y/z^X the equation λ² = λ + z^{−X} is Y² = z^X(Y + 1), whose roots are Y₊ and −z^X/Y₊; the discriminant 1 + 4z^{−X} is not 0, and |Y₊| ≥ 1. (1) By P344, −I((a−1)/b) = z^X·I(a/b) − z^X·I((a+1)/b), so c_X(a) = z^X(1 + 1/Y₊)·I(a/b) − z^X·I((a+1)/b), and z^X(1 + 1/Y₊) = Y₊. (3) By (1), c_X(a) = −z^X(I₁ − λ₊I₀) = −z^X·B·(λ₋ − λ₊). ∎

So the growing term of F is absent exactly when the state integrals along a + ℤ are a pure geometric sequence with the ratio λ₊; the coefficient c_X(a) measures the admixture of the other mode λ₋ⁿ, which grows for n → −∞.

## 2. Uniformity in a

Notation of v19 §1 and v22 §1 at real x > 0: t = −2πix, V = Q + Li₂(−e^{w}), W₀ and W₁ the roots of W² + W = e^{−2πia} with Im W₀ > 0 > Im W₁, w₀ = Log W₀, w₁ = Log W₁. Note W₁ = −1 − W₀ and |W₀W₁| = 1.

**Lemma P351 (proved).** Let K ⊂ (0, 1) be compact. There are x_K > 0 and C_K such that for all a ∈ K and all real 0 < x ≤ x_K:

1. I(a/b) = (1/(2πb))·(2πt·(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V(w₁)/t}·(1 + r₁), |r₁| ≤ C_K·|t| (Theorem 7 of v19);
2. I((a−1)/b) = (1/(2πb))·(2πt·(1 + W₀)/(1 + 2W₀))^{1/2}·e^{V(w₀)/t}·(1 + r₀), |r₀| ≤ C_K·|t| (Theorem 13 (a) of v22, which states that its constants are locally uniform in a);
3. |I(a/b)|/|I((a−1)/b)| = |W₀|·e^{−Vol(z)/(πx)}·(1 + r), |r| ≤ 3C_K·|t|.

Proof. Both theorems are proved by Lemma L of v19 (Laplace's method). Its proof uses only: the constant c of (L1); the constant C and the radius of (L2); a lower bound for |V″| at the saddle and bounds for V‴, V⁗ on the disc of (L2). So it is enough to see that these can be chosen for all a ∈ K at once. The roots W₀, W₁ are simple (1 + 4e^{−2πia} ≠ 0), hence continuous in a, and W ≠ 0, −1, −½ (W = −½ would give W² + W = −¼).

(1), following v19 §4 with τ = 0. The contour is the line w = r + iη₁, η₁ = arg W₁ ∈ (−π, 0).

- (L1). With ρ = r − Re w₁: d/dr Im V = arg(1 + W₁) − arg(1 + e^{ρ}·W₁) =: D(ρ, a). It is continuous on ℝ × K, negative for ρ < 0, positive for ρ > 0, with ∂D/∂ρ at ρ = 0 equal to −Im(W₁/(1 + W₁)) = −Im W₁/|1 + W₁|² > 0; and D → arg(1 + W₁) < 0 for ρ → −∞, D → arg(1 + W₁) − arg W₁ > 0 for ρ → +∞, uniformly on K (|arg(1 + e^{ρ}W₁)| ≤ 2e^{ρ}|W₁| for small e^{ρ}, and arg(1 + e^{ρ}W₁) − arg W₁ = arg(1 + e^{−ρ}/W₁)). So D(ρ, a)/(sign(ρ)·min(|ρ|, 1)) extends to a continuous positive function on the compact set [−∞, ∞] × K and has a positive minimum c_K. Integrating: Im V − Im V(w₁) ≥ (c_K/2)·min(ρ², |ρ|).
- (L2). Lemma B of v19 does not involve a. Part (ii) is used at distance ε₁ from the lines Im w = ±π, and π − |η₁| has a positive minimum on K; take the radius of (L2) to be half of it.
- V″(w₁) = −(1 + 2W₁)/(1 + W₁) is continuous and not 0 on K, and V‴, V⁗ are bounded on the discs, since 1 + e^{w} stays away from 0 there.
- Moving the contour (last step of v19 §4) is an identity for each a.

(2), following v22 §2. The contour C = C₁ ∪ … ∪ C₅ depends on a only through r₀ = Re w₀. The margins of (L1) there are: Vol(z) on C₁, C₂; min(0, Im V(r₀ + iπ)) + Vol(z) on C₃; Im V(r₀) + Vol(z) on C₅, with slopes 2πa and 2π(1 − a) at infinity; and on C₄ the function f(η) = −r₀ − ln|1 + e^{r₀+iη}| with f(η₀) = 0, f′(η₀) > 0. All of these are continuous in a and positive on (0, 1) (v22 §2), hence bounded below on K. (L2) there uses Lemma B and one step of the functional equation, without a, and the distance π − η₀ of the saddle from the edge of the strip, which is bounded below on K. V″(w₀) ≠ 0 as before.

(3) Re(V(w₀)/t) = −Im V(w₀)/(2πx) = Vol(z)/(2πx) and Re(V(w₁)/t) = −Vol(z)/(2πx) (v22 §1, v19 Theorem 7). With 1 + W₁ = −W₀, 1 + W₀ = −W₁ and 1 + 2W₁ = −(1 + 2W₀), the quotient of the two prefactors has modulus |W₀/W₁|^{1/2} = |W₀|. ∎

Check 2 compares (3) with the integrals: on K = [0.1, 0.9], X·|r| is 0.40 at X = 65 and at X = 129; at X = 9, 17, 33 it is 2.2, 6.7, 2.1 (at X = 17 the largest value is at a = 0.1, the end of K, where the asymptotic regime begins late).

## 3. Nonvanishing on compact sets

**Theorem 288 (proved, given Lemmas P350, P351).** Let K ⊂ (0, 1) be compact and m_K := min_{a ∈ K} Vol(e^{2πia}) > 0. There is X₀(K) such that for every odd X ≥ X₀(K) and every a ∈ K:

  c_X(a) = −I((a−1)/b)·(1 + ρ_X(a)),  |ρ_X(a)| = |I(a/b)|/(|Y₊|·|I((a−1)/b)|) ≤ 2φ·e^{−Vol(z)·X/π} ≤ 2φ·e^{−m_K·X/π} < 1.

In particular c_X(a) ≠ 0 and I((a−1)/b) ≠ 0.

Proof. ρ_X(a) = −z^X·I(a/b)/(Y₊·I((a−1)/b)) by the definition of c_X. |Y₊| ≥ 1 for every θ ∈ (−π, π] (v257 Lemma P347 (c)); |W₀| ≤ φ, because |W|² − |W| ≤ |W² + W| = 1; and by Lemma P351 (3) the factor 1 + r is at most 2 for X ≥ 1/x_K and X ≥ 6πC_K. Vol is continuous and positive on (0, 1). Take X₀(K) larger than these bounds and than π·log(2φ)/m_K. ∎

**Corollary 120 (proved, given Theorem 288, v257 Corollary 119 (b) and Lemma P351 (2)).** Let K, X₀(K) be as above, X ≥ X₀(K) odd, a ∈ K with |θ| < θ_c. Then, as s → 0⁺ (X and a fixed),

  F(z; ζe^{−s}) = Π(a, X)·𝔖(θ, 2 − 2a; τ)·(1 + ε_X(a) + o(1)) + O(1),  |ε_X(a)| ≤ C′_K/X,

with Π(a, X) of v254 Theorem 283 and ε_X(a) independent of s. Hence log|F(z; ζe^{−s})| = 2σ(θ)/(X²s) + ½·log(1/s) + O(1), and F has no radial limit at ζ.

Proof. i·P·e^{−πia}·c_X(a) = −i·P·e^{−πia}·I((a−1)/b)·(1 + ρ) = Π(a, X)·(1 + O_K(1/X))·(1 + ρ), by the second form of Theorem 13 (a) with Lemma P351 (2). Insert this into Corollary 119 (b). ∎

So in this range two growths multiply: |Π(a, X)| ≍ X^{1/2}·e^{Vol(z)·X/2π} in X, and |𝔖| ≍ s^{−1/2}·e^{2σ(θ)/(X²s)} in s. The o(1) and O(1) are for fixed X and a. They are not uniform in X, and not uniform in a either: Theorem 286 is not uniform as |θ| → θ_c, where the saddle term stops dominating (v257 §5, last remark), so a version uniform in a would need |θ| ≤ θ_c − δ with a fixed δ > 0 and is not claimed. Only the bound for ε_X(a) is uniform on K. (Point raised by ChatGPT, 22 Dec.)

**How early does it set in? (check 3; a sample, not part of the theorem.)** R_X(a) := |ρ_X(a)| on the grid a = 0.05, 0.0625, …, 0.95, for odd X ≤ 41: on [0.1, 0.9] it is below 1 for every odd X from 7 to 41 (largest values: 0.43 at X = 7, 0.02 at X = 41), and above 1 somewhere for X = 3 (1.81) and X = 5 (1.09). On [0.05, 0.95] it is below 1 for 17 ≤ X ≤ 41 and above 1 for X = 3, 5, 9 (8.66 at a = 0.0625) and 15 (1.08). The exceptions sit at X·a between 0.2 and 0.95, in the boundary layer a = c/X of v255 Corollary 116, where the growing integral is not the larger one.

## 4. Zeros of c_X: the point z = e^{2πi/X}

At a = 1/X the three arguments are b − 1/b, b, b + 1/b (a/b = b), z = ζ, z^X = 1, θ = 0, Y₊ = φ, and the recurrence of Lemma P350 (2) is the Fibonacci recurrence I_{n+1} = I_n + I_{n−1}.

**Observation M104 (numerical; not proved).** *(Added 22 Dec: proved in v259, Corollary 121 (and already a consequence of Proposition M of v24, of which v259's Theorem 289 is a restatement; noted in the check of v259), as the case x = 1/X of the identity I(b + 1/b) = −φ·e^{−3πi/(5x)}·I(b), which holds for every x in the upper half-plane and for real 0 < x ≤ 1; there also I(0) ≠ 0, so c_X(1/X) = 0 exactly when 5 | X.)* For every odd X ≥ 3, at x = 1/X:

  φ·I(b) = ω_X·I(b + 1/b),  ω_X := e^{3πi(X−5)/5}  (a fifth root of unity, depending on X mod 10).

Equivalently I(b − 1/b) = (ω_X/φ − 1)·I(b), and c_X(1/X) = (ω_X − 1)·I(b + 1/b). So:

- if 5 | X, then c_X(1/X) = 0, and I(b + n/b) = φⁿ·I(b) for all n ∈ ℤ;
- if 5 ∤ X, then |c_X(1/X)| = |ω_X − 1|·|I(b + 1/b)| with |ω_X − 1| = 2·sin(π/5) = 1.18 (X ≡ ±1 mod 10) or 2·sin(2π/5) = 1.90 (X ≡ ±3 mod 10).

Evidence (check 6), by quadrature of the state integrals on the lines through their saddles, in two ways. Route A, with I(b + 1/b) computed directly: |φ·I(b)/I(b + 1/b) − ω_X| ≤ 2·10⁻¹¹ for every odd X from 5 to 45 and for X = 85, 105 (at X = 3 this quadrature is inaccurate: 6·10⁻³). Route B, with I(b + 1/b) = I(b) + I(b − 1/b) (Lemma P344): ≤ 2·10⁻¹⁰ for every odd X from 3 to 45 (2·10⁻¹⁴ at X = 3); it loses digits for larger X (7·10⁻⁸ at X = 85, 3·10⁻⁵ at X = 105), where the growing integral at small a is computed less accurately. For 5 ≤ X ≤ 45 both routes agree with ω_X. No such relation was seen at a = 2/X, where the modulus of the corresponding quotient Y₊·I(a/b)/(z^X·I((a+1)/b)) tends to φ⁻² without being equal to it (0.3866 at X = 17, 0.3821 at X = 129), nor at a = 1 − 1/X, where it has no such limit (0.34, 0.31, 0.31 at X = 9, 15, 25 in the second instance's check). (Wording made unambiguous on 22 Dec after the check.)

**The consequence for F (check 7, from the series only).** With h = X²s/2, the quantity log|F(ζ^k; ζe^{−s})| − σ(0)/h, σ(0) = π²/120, changes by the following amounts when h is halved from 0.005 to 0.0025 (½·log 2 = 0.3466):

| X, z | step | power of s |
|---|---|---|
| X = 5, z = 1, ζ², ζ³, ζ⁴; X = 7, z = ζ; X = 9, z = ζ | +0.3466 | s^{−1/2}, as in Corollary 119 (b) |
| X = 5, z = ζ; X = 15, z = ζ | −0.3461, −0.3460 | s^{+1/2} |

So at z = ζ with 5 | X the leading term is absent and F(ζ; ζe^{−s}) is of the size s^{1/2}·e^{2σ(0)/(X²s)}: it still grows exponentially, as Observation M102 (2) of v254 says, but Corollary 119 (b)'s formula for log|F| does not hold there. This is what one expects if c_X = 0 and the next term of the saddle expansion of the two dual series (relative order τ) does not cancel; that next term is not computed here.

**Elsewhere in the growth sector (check 5; a sample).** On 41 points of each window |θ| < θ_c next to a = 0, 1/X, 2/X, for X = 3, 5, …, 15, the normalised size n_X(a) = |c_X(a)|/(|I((a−1)/b)| + |I(a/b)|/|Y₊|) is at least 0.64, except at a = 1/X for X = 5 and X = 15, where it is below 10⁻⁹. So in this sample the only zeros are those of Observation M104.

Why a = 1/X is special (heuristic): in the layer a = c/X one finds numerically |I(a/b)|/|I((a+1)/b)| → φ^{1−2c} (at c = 0.95, 1.05, 2 and X = 129 to 4 digits; this is the ratio of v255 Corollary 116), so the two terms of Lemma P350 (1) have the quotient of moduli |Y₊(2πc)|·φ^{1−2c}, which is 1 at c = 1 (Y₊(0) = φ) and at no other integer c. The observation says that at c = 1 this is exact for every X and that the phase is a fifth root of unity. The golden ratio and the number 5 suggest that at θ = 0 the dual series are modular (of Rogers–Ramanujan type: σ(0) = π²/120); that is a guess, not checked.

## 5. Open

1. A proof of Observation M104: φ·I(b) = e^{3πi(X−5)/5}·I(b + 1/b) at x = 1/X, X odd. *(Done in v259, Theorem 289 and Corollary 121. At the points a = k/X, v259 Corollary 122 finds no other zero for odd X ≤ 75.)*
2. Whether c_X(a) has other zeros with |θ| < θ_c. None in the sample of check 5. Theorem 288 excludes them for a in a compact subset of (0, 1) and large X; open are small X, and a_X → 0 or 1 (ChatGPT's next target: a_X → 0 with X·a_X → ∞, to be matched with the layer a = c/X of v255, v256).
3. At z = ζ with 5 | X: the asymptotics of F(ζ; ζe^{−s}) (check 7 suggests C·s^{1/2}·e^{2σ(0)/(X²s)}), from the next term in Theorem 286.
4. An explicit X₀(K) in Theorem 288; the sample suggests X₀([0.1, 0.9]) = 7.

**Two remarks towards a proof of Observation M104** (added 22 Dec; neither is a proof).

- *Everything lives on the lattice b·ℤ.* At x = 1/X all arguments are multiples of b: a/b = m·b for a = m/X, and (a + n)/b = (m + nX)·b. Put J_m := I(m·b). Shifting the contour by i·b and using the functional equation of Φ_b gives the second recurrence J_m = ζ^{1/2}·ζ^m·(J_{m+1} + ζ^{1/2}·J_{m+2}), ζ^{1/2} = e^{πi/X} (derived formally, not written out here; verified numerically to 10⁻¹³ for X = 7, 9, 11, m = 1, 2). Its coefficients have period X in m, and Lemma P350 (2) is J_{m+2X} = J_{m+X} + J_m. So with the matrices T_m = [[0, 1], [ζ^{−1−m}, −ζ^{−1/2}]] and M = T_X ⋯ T_2·T_1, Observation M104 is equivalent to one statement about one ratio: I(2b)/I(b) = (φ/ω_X − M₁₁)/M₁₂. The two recurrences alone cannot give it: they hold for a two-dimensional space of sequences, and c_X measures which one the integral picks.
- *The point a = 1/X is the limit of the diagonal z = q.* Theorem Z holds for complex a, and at a = x one has z = q and a/b = b for every x: F(q; q) = ψ₀(q)/q is Ramanujan's fifth-order mock theta function, and the three integrals are I(b − 1/b), I(b), I(b + 1/b) with T = p. So Theorem Z on the diagonal is a transformation formula for ψ₀ under x → −1/(2x)-type maps, with the two dual series 𝒲(p; p), 𝒲(p³; p) depending on p alone. Comparing it with the known transformation of ψ₀ (the mock theta conjectures, in the forms used in v150–v162) is the most promising way to get the values of the three integrals, and so their ratio at x = 1/X. This also explains the appearance of 5 and φ. Not carried out.
- *A first step on the diagonal (22 Dec, `psi_star/v258/diagonal_blocks.py`; numerical).* ChatGPT pointed out that (Z↑) of v18 is the better form on the diagonal: ψ₀(q)/q = i·P·e^{−πix}·[J(b) + I(b)·(𝒲(1/p) − 1) − I(b + 1/b)·𝒲(p)], with exactly the two integrals of Observation M104. And the last line of Theorem Z gives both integrals, for Im x > 0, as finite combinations of products of a q-series and a p-series: with H(y; Q) = Σ yᵐQ^{m²/4}/(Q; Q)ₘ and its even and odd parts H_e, H_o in y,

    I(b + 1/b)/I(b) = e^{−πi(2x+1)/(2x)}·[H_e(q^{1/2}; q)·H(1; p²) − H_o(q^{1/2}; q)·H(−1; p²)] / [H_e(q^{1/2}; q)·H(p; p²) + H_o(q^{1/2}; q)·H(−p; p²)].

  The four p-series are G(±r)/(−r²; r²)∞ and H(±r)/(−r²; r²)∞ with r = p^{1/2} and the Rogers–Ramanujan functions G, H (v18 §3.1); the two q-series are Σ q^{j²+j}/(q)₂ⱼ and q^{3/4}·Σ q^{j²+2j}/(q)₂ⱼ₊₁, of the same type. Evaluated at x = 1/X + iε/X², the right side differs from φ/ω_X by the relative amounts 0.0187, 0.00938, 0.0047 at ε = 1/100, 1/200, 1/400, the same for X = 3, 5, 7, 9, 11. So the explicit formula tends to the value of Observation M104, with an error of order ε, and this computation uses neither Faddeev's function nor a quadrature. **What a proof now needs:** the limits of these six series as q → e^{2πi/X} and r → (−i)^X radially, which is the classical asymptotics of Rogers–Ramanujan-type products at roots of unity (the place where 5 | X and X mod 10 enter, as in Schur's evaluation of the Rogers–Ramanujan continued fraction), and the continuity of I at x = 1/X (Lemma R3′ of v25). Not done.
