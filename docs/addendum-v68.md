# Mock theta search: addendum v68 (where a law leaves freedom and where it does not: scalar laws on the theta group, and the pairs of orders 2, 3, 5)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 3 of `addendum-v67.md` §5: do the other laws of v53, v54, v58 have the description of v67 (freedom E(Z) times one modular form, the known function being the solution of slowest growth)? Answer: the description of v67 holds for every scalar law on the theta group (Theorem 55), and it applies to the mock partner Ŷ of order 2 and to ω(−q^{1/2}) of order 3. For the laws that see the full modular group or Γ₀(2), namely 𝔪 at the nome q, the pair (f, ω) and the pair (χ₀, χ₁), there is no freedom at all: the law and the shape of the q-expansions determine the solution (Theorem 56). Scripts and output are in `psi_star/v68/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v69/check_v67_69.py`, own code: Weber's functions, θ₃, η, the Rogers–Ramanujan functions, the Lambert series of 𝔪 and the generators implemented from the text, with r^a = e^{πiaτ}; exact power series for leading coefficients; nothing from `psi_star/v57`–`v69`; a spot check, 35 digits). The law of y_{λ,σ} for (λ, σ) = (−1/6, −), (−1/8, −), (2/3, −), (3/10, +), (−2/5, +) at three τ (≤ 2·10⁻³⁴); the law of Theorem 56 (i) for q^{−1/8}𝔪(q) with the integral by quadrature (≤ 6·10⁻³⁶); the bound of Corollary I at R = 0.95, −0.9, 0.9i (holds; 5.4·10¹⁰ against 7.9·10¹³ at 0.95). Read: Theorem 55 (b), (d); Theorem 56: the valence count in (i), the cusp width and orders on Γ₀(2) in (ii), Proposition W and the bound 70/120 > ¼ in (iii); no gap found. Not checked: Corollary J (needs ω and (W3)), Theorem 55 (c) numerically.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v69/check_further_v67_69.py`, the modular functions of my `check_v67_69.py` taken by name, the rest typed in from the text; 30 digits):* **Corollary J**: the law of F₃₃ = 2R^{2/3}ω(−R) with N₃₃ by quadrature of the third component of h₃ (2·10⁻³¹, two τ); the homogeneous solutions E(Z)·θ₃χ₀𝔣^{−16} for E = 1, Z, Z² + 1 at three τ (3·10⁻²⁹), with R^{−2/3}θ₃χ₀𝔣^{−16} → 1 and the factor e^{4πi/3} under τ → τ + 2; the bound |ω(−R)| ≤ (1 − |R|)^{−1}e^{2/ε} at |R| = 0.5, 0.8, 0.95 (largest ratio 0.1). The proof was read with Theorem 55 (the uniqueness step is the argument of Theorem 54); no gap.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified**, **classical** (a textbook fact, quoted from memory).

Notation of v67. Im τ > 0, R = e^{πiτ}, q = R² = e^{2πiτ}, R^a = e^{πiaτ}; Weber's 𝔣, 𝔣₁, 𝔣₂; θ₃ = φ(R); χ₀ = (𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸ = [(R;R²)⁸∞ − 16R(−R²;R²)⁸∞]/(−R;R²)⁸∞; Z = 𝔣^{−24}; for real a, 𝔣^a = R^{−a/24}·(−R;R²)^a∞ with the branch of the power that is 1 at R = 0; ε = log(1/|R|); "ps(x)" stands for a power series in x that converges for |x| < 1. A function y has the shape R^λ·ps(R) if R^{−λ}y is such a series.

---

## 0. Summary

1. **Theorem 55 (proved; classical facts of v67).** Let λ be real, σ = ±1, δ = (1 − σ)/2. The functions of the shape R^λ·ps(R) with y(τ) = σ·(−iτ)^{−1/2}·y(−1/τ) are exactly

     y = E(Z)·y_{λ,σ},  y_{λ,σ} = θ₃·χ₀^δ·𝔣^{−24λ} = R^λ(1 + O(R)),  E entire.

   At the cusp 1, y_{λ,σ} has the size |w|^{1/2}e^{πe·Im w} with e = δ − ¼ + 2λ (w = −1/(τ − 1)). If R^{−λ}y = O(e^{κ/ε}) in the disc, then E is a polynomial of degree at most (κ/π² − e)/2, and E = 0 if κ ≤ π²e.
2. **Three scalar laws on the theta group.**

   | function | λ | σ | e | the known solution is the only one below | its own bound |
   |---|---|---|---|---|---|
   | free component of the sign twist (v67) | −1/6 | − | 5/12 | κ = 5π²/12 = 4.11 | κ > 2 |
   | Ŷ = R^{−1/8}𝔪(−R), order 2 (Corollary I; proved) | −1/8 | − | 1/2 | κ = π²/2 = 4.93 | κ > ½ + π²/12 = 1.33 |
   | 2R^{2/3}ω(−R), order 3 (Corollary J; proved, given (W3) of v54) | 2/3 | − | 25/12 | κ = 25π²/12 = 20.6 | κ > 2 |

3. **Theorem 56: laws without freedom (proved; (ii), (iii) are uniqueness statements, the laws themselves are from the literature).**
   - (i) q^{−1/8}𝔪(q) is the only function of the shape q^{−1/8}·ps(q) that satisfies the law of Theorem 49.
   - (ii) (q^{−1/24}f(q), 2q^{1/3}ω(q^{1/2})) is the only pair of the shapes q^{−1/24}·ps(q), q^{1/3}·ps(q^{1/2}) that satisfies the first two lines of (W3). So for the third-order vector the only freedom is the one of item 2 in the third component, and it disappears if that component is required to be the second one at −q^{1/2}.
   - (iii) (q^{71/120}χ₁(q), q^{−1/120}(χ₀(q) − 2)) is the only pair of these shapes that satisfies the law (Q2) of v24, v53.
4. **The rule.** A law for τ → −1/τ together with expansions at ∞ controls the cusp ∞ and its images. For the full modular group and for Γ₀(2) (reached by pairs that the law exchanges) these are all cusps, and the valence formula leaves no room. For a scalar law on the theta group the cusp 1 is not seen; there the freedom is E(Z)·y_{λ,σ}, and the growth at R = −1 selects one solution.
5. **Not treated.** Laws on the theta group with a two-dimensional matrix: the pair (φ₀, φ₁) of v36 (Theorem 28), and the laws of Theorem 16 of v24, which relate two different vectors. The pair (φ₀, φ₁) is done in v69 (Theorems 57, 58); see open item 2 of §4.

---

## 1. Scalar laws on the theta group

**Theorem 55 (proved, given (W), (Γ), Lemma P25 of v67).** Let λ ∈ ℝ, σ ∈ {1, −1}, δ = (1 − σ)/2, e = δ − ¼ + 2λ, and y_{λ,σ} = θ₃·χ₀^δ·𝔣^{−24λ}.

- (a) R^{−λ}y_{λ,σ} = φ(R)·χ₀(R)^δ·(−R;R²)^{−24λ}∞ = 1 + O(R), and y_{λ,σ}(τ) = σ·(−iτ)^{−1/2}·y_{λ,σ}(−1/τ).
- (b) A function y of the shape R^λ·ps(R) satisfies y(τ) = σ·(−iτ)^{−1/2}·y(−1/τ) if and only if y = E(Z)·y_{λ,σ} with E entire.
- (c) For τ = 1 − 1/w, Im w ≥ 1: |y_{λ,σ}(τ)| = 2·8^{−δ}·2^{−12λ}·|w|^{1/2}·e^{πe·Im w}·(1 + O(e^{−2π·Im w})).
- (d) If y = E(Z)·y_{λ,σ} and |R^{−λ}y| ≤ C·e^{κ/ε} for all |R| < 1, then E is a polynomial of degree at most (κ/π² − e)/2; E = 0 if κ ≤ π²e.

*Proof.* (a) The first statement is the definition of 𝔣 and χ₀. By (W), θ₃(−1/τ) = (−iτ)^{1/2}θ₃(τ), χ₀(−1/τ) = −χ₀(τ), and 𝔣^a is invariant: 𝔣^a(−1/τ)/𝔣^a(τ) is holomorphic, of modulus 1 (𝔣 is invariant and has no zeros), hence constant, and it is 1 at τ = i.

(b) As Theorem 53 of v67. If y has the shape and satisfies the law, Φ = y/y_{λ,σ} is invariant under τ → −1/τ and is a power series in R, holomorphic at R = 0. For σ = 1 the denominator has no zeros. For σ = −1 it has simple zeros exactly on Γ_θ·i (Lemma P26 of v67), and y(i) = −y(i) = 0. So Φ is holomorphic and Γ_θ-invariant, Φ = E(Z) with E entire by Lemma P25. The converse is clear.

(c) By (W), for τ = 1 − 1/w: θ₃(τ) = (−iw)^{1/2}θ₂(w), χ₀(τ) = [𝔣(w)⁸ + 𝔣₁(w)⁸]/𝔣₂(w)⁸, |𝔣(τ)| = |𝔣₂(w)|. With q_w = e^{2πiw}: |θ₂(w)| = 2|q_w|^{1/8}(1 + O(q_w)), |χ₀| = ⅛|q_w|^{−1/2}(1 + O(q_w)), |𝔣₂(w)| = √2·|q_w|^{1/24}(1 + O(q_w)).

(d) Take |Re w| ≤ ½, Im w = Y ≥ 1. As in Theorem 54 (b): 1/ε ≤ (Y + 1/(4Y))/π, |R^λ| lies between e^{−π|λ|} and e^{π|λ|}, and by (c) |E(Z)| ≤ C′·Y^{−1/2}·e^{(κ/π − πe)Y}. Since |Z| = |𝔣₂(w)|^{−24} ≥ c·e^{2πY} and these w cover a neighbourhood of Z = ∞, |E(Z)| ≤ C″·|Z|^{(κ/π² − e)/2}·(log|Z|)^{−1/2} for large |Z|. By Cauchy's estimates E is a polynomial of degree at most (κ/π² − e)/2, and E = 0 if this number is ≤ 0. ∎

For λ = −1/6, σ = −1 this is Theorems 53, 54 of v67 (y_{λ,σ} = R^{−1/6}s^h, the constant in (c) is 1).

**Corollary I (order 2; proved).** Let Ŷ(τ) = R^{−1/8}·𝔪(−R). The functions Ŷ₁ of the shape R^{−1/8}·ps(R) with Ŷ₁(τ) + c(τ)·Ŷ₁(−1/τ) = N₂(τ) (the law of Theorem 51; c(τ) = (−iτ)^{−1/2}) are Ŷ + E(Z)·𝔣³θ₃χ₀ with E entire. |𝔪(−R)| ≤ (5/4)(1 − |R|)^{−2}·e^{(½+π²/12)/ε}, and Ŷ is the only solution with |R^{1/8}Ŷ₁| ≤ C·e^{κ/ε} for some κ ≤ π²/2.

*Proof.* The difference of two solutions satisfies the law of Theorem 55 with σ = −1, λ = −1/8; e = ½. For the bound, with p = −R and ϱ = |R|: 𝔪(p) = [1 + 4Σ p^{n(n+1)/2}/(1 + pⁿ)]·(p;p²)∞/(4(p²;p²)∞) (Euler, as in Lemma P27), the bracket is at most 5/(1 − ϱ)², |(p;p²)∞| ≤ (−ϱ;ϱ²)∞ ≤ e^{1/(2ε)} and 1/|(p²;p²)∞| ≤ e^{π²/(12ε)}. Then (d). ∎

**Corollary J (order 3; proved, given (W3) of v54).** Let F₃₃(τ) = 2R^{2/3}·ω(−R), the third component of F₃. By (W3), F₃₃(τ) = −(−iτ)^{−1/2}·F₃₃(−1/τ) + N₃₃(τ). The functions of the shape R^{2/3}·ps(R) with this law are F₃₃ + E(Z)·θ₃χ₀𝔣^{−16}, E entire. |ω(−R)| ≤ (1 − |R|)^{−1}·e^{2/ε}, and F₃₃ is the only solution with |R^{−2/3}y| ≤ C·e^{κ/ε} for some κ ≤ 25π²/12.

*Proof.* σ = −1, λ = 2/3, e = 25/12. |ω(−R)| ≤ Σ ϱ^{2n(n+1)}/(ϱ;ϱ²)²∞ ≤ (1 − ϱ)^{−1}·(−ϱ;ϱ)²∞ ≤ (1 − ϱ)^{−1}e^{2/ε} (Euler's 1/(ϱ;ϱ²)∞ = (−ϱ;ϱ)∞ ≤ e^{ϱ/(1−ϱ)}). ∎

## 2. Laws without freedom

**(V) (valence formulas; classical).** Let g ≠ 0 be holomorphic on the half-plane with g(γτ) = c_γ·(cτ + d)^k·g(τ), |c_γ| = 1, for the generators γ of a group Γ, and with expansions g = x^ν(a₀ + a₁x + …), a₀ ≠ 0, in the local parameter x at each cusp. Then the sum of the orders ν at the cusps, plus the orders at the points of a fundamental domain (with the weights ½, ⅓ at elliptic points of order 2, 3), is k·μ/12, where μ is the index of Γ in the modular group. For the full modular group (μ = 1): one cusp, x = q. For Γ₀(2), generated by τ → τ + 1 and τ → τ/(1 − 2τ) (μ = 3): the cusps ∞ with x = q and 0 with x = e^{πi(−1/τ)}.

**Proposition W (the Wronskian bound; classical argument, written out).** Let v = (v₁, …, v_d)ᵀ be holomorphic on the half-plane with linearly independent components, v_j of the shape q^{λ_j}·ps(q), and v(−1/τ) = (−iτ)^k·ρ·v(τ) with a constant matrix ρ. Then λ₁ + … + λ_d ≤ d(k + d − 1)/12.

*Proof.* Applying the law twice gives ρ² = 1, so det ρ = ±1. Let 𝒲 = det(v, v′, …, v^{(d−1)}), not identically 0 because the components are independent. Differentiating the law m times: v^{(m)}(−1/τ) = τ^{2m}(−iτ)^k·ρ·v^{(m)}(τ) + (a combination of ρ·v^{(j)}(τ), j < m, with coefficients depending on τ). So 𝒲(−1/τ) = ±τ^{d(d−1)}(−iτ)^{dk}·𝒲(τ), weight K = d(k + d − 1). And 𝒲(τ + 1) = e^{2πi(λ₁+…+λ_d)}𝒲(τ), 𝒲 = q^{λ₁+…+λ_d}·ps(q). By (V) the order of 𝒲 at ∞ is at most K/12. ∎

**Theorem 56.**

- (i) (proved) If y has the shape q^{−1/8}·ps(q) and y(τ) = −(−iτ)^{−1/2}·y(−1/τ), then y = 0. So q^{−1/8}𝔪(q) is the only function of this shape with y(τ) + (−iτ)^{−1/2}y(−1/τ) = ∫₀^∞ e^{πiτs²}/cosh(πs) ds + q^{−1/8}φ(q^{1/2})⁴/(4(q;q)³∞) (Theorem 49, in the variable σ = τ).
- (ii) (proved) If v₁ has the shape q^{−1/24}·ps(q), v₂ the shape q^{1/3}·ps(q^{1/2}), and v₁(τ) = (−iτ)^{−1/2}v₂(−1/τ), then v₁ = v₂ = 0. So (F₃₁, F₃₂) = (q^{−1/24}f(q), 2q^{1/3}ω(q^{1/2})) is the only pair of these shapes that satisfies the first two lines of (W3).
- (iii) (proved) If v = (v₁, v₂)ᵀ with v₁ of the shape q^{71/120}·ps(q), v₂ of the shape q^{−1/120}·ps(q), and v(τ) = (−iτ)^{−1/2}·𝒮J₀·v(−1/τ), 𝒮J₀ = (2/√5)·[s₁, −s₂; −s₂, −s₁], then v = 0. So Ξ = (q^{71/120}χ₁(q), q^{−1/120}(χ₀(q) − 2))ᵀ is the only vector of these shapes that satisfies the law of v53 §3.

*Proof.* (i) y(τ + 1) = e^{−πi/4}y(τ) and the law make (V) applicable for the full group with k = ½: the order at ∞ is −1/8 + n with an integer n ≥ 0, and n − 1/8 + ½a + ⅓b + c = 1/24 with integers a, b, c ≥ 0 has no solution (n + ½a + ⅓b + c = 1/6).

(ii) v₁(τ + 1) = e^{−πi/12}v₁(τ). With τ″ = τ/(1 − 2τ), −1/τ″ = −1/τ + 2, so v₁(τ″) = (−iτ″)^{−1/2}v₂(−1/τ + 2) = e^{4πi/3}(−iτ″)^{−1/2}(−iτ)^{1/2}·v₁(τ), and (−iτ″)^{−1/2}(−iτ)^{1/2} is (1 − 2τ)^{1/2} times a constant of modulus 1. So (V) applies to v₁ on Γ₀(2) with k = ½: the sum of the orders is 1/8. At ∞ the order is at least −1/24. At the cusp 0, v₁(τ) = (−iτ)^{−1/2}v₂(−1/τ) with v₂(−1/τ) = x^{2/3}·ps(x), x = e^{πi(−1/τ)}, so the order is at least 2/3. Since −1/24 + 2/3 > 1/8, v₁ = 0, and then v₂ = 0.

(iii) If v₁, v₂ are linearly independent, Proposition W with d = 2, k = ½ gives 71/120 − 1/120 ≤ ¼, which is false. So αv₁ + βv₂ = 0 with (α, β) ≠ 0; replacing τ by τ + 1 gives e^{2πi·71/120}αv₁ + e^{−2πi/120}βv₂ = 0, hence αv₁ = βv₂ = 0, and one component vanishes identically. All four entries of 𝒮J₀ are non-zero: if v₁ = 0, the first line of the law gives v₂ = 0; if v₂ = 0, the second line gives v₁ = 0. ∎

*Remarks.* (1) In (ii) the third component is free in the sense of Corollary J as long as it is treated alone; if it is required to be the second component at −q^{1/2} (as in F₃), it vanishes with v₂. (2) (i) and Corollary I are about the same Lambert series at two arguments, 𝔪(q) and 𝔪(−q^{1/2}): at the nome q the law sees the full modular group, at −q^{1/2} only the theta group. (3) The laws (W3) and (Q2) are from the literature (v54: from memory, verified to 10⁻²²; v24: quoted). Parts (ii), (iii) say that given these laws nothing else has them and the same shape; they do not prove the laws. The third line of (W3) is checked again here to 10⁻³¹.

## 3. Numerics

`psi_star/v68/scalar_laws.py`, 30 digits.

| statement | result |
|---|---|
| y_{λ,σ}(−1/τ) = σ(−iτ)^{1/2}y_{λ,σ}(τ) for (λ, σ) = (−1/6, −), (−1/8, −), (2/3, −), (0.3, +), (−0.4, +), at two τ | below 2·10⁻³⁰ |
| R^{−λ}y_{λ,σ} → 1 at τ = 8i | 10⁻¹⁰ (the size of R there) |
| the constant of Theorem 55 (c) at w = 0.3 + 7i, five (λ, σ) | 1 to 12 digits |
| bound for 𝔪(−R) at five R | holds (closest: 5.4·10¹⁰ against 7.9·10¹³ at R = 0.95) |
| Ŷ + E(Z)𝔣³θ₃χ₀: the homogeneous law for E = 1, Z, e^Z | below 2·10⁻³⁰ |
| third line of (W3): F₃₃(τ) + (−iτ)^{−1/2}F₃₃(−1/τ) = N₃₃(τ) at three τ | below 2·10⁻³¹ |
| bound for ω(−R) at five R | holds |
| the law of Theorem 56 (i) for q^{−1/8}𝔪(q) at two τ | below 3·10⁻³¹ |

## 4. Open items

1. An independent check of v67 and v68.
2. Laws on the theta group with a 2×2 matrix (item 5 of the summary): the module of solutions should be E₁(Z)·v⁽¹⁾ + E₂(Z)·v⁽²⁾ for two vector-valued modular forms; they and their growth at the cusp 1 are not determined here. Done in v69 for the pair (φ₀, φ₁) (Theorems 57, 58 there): the solutions are Φ̃ + E₁(Z)·u + E₂(Z)·Z·ũ with two explicit generators, and Φ̃ is the only one below the rate π²/30. The laws of Theorem 16 of v24 stay open.
3. The exact growth of the three known solutions of item 2 at R = −1.
4. Unchanged: ψ₁\*; other finite sets of points closed under the continued law.

## Scripts

`psi_star/v68/scalar_laws.py`, `run_log.txt` (complete output), `README.md`.
