# Mock theta search: addendum v67 (the sign twist below the axis: all solutions of the continued law, and the one of slowest growth)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task, chosen by the model: the open item "a canonical solution" of v58, v61, v64–v66. Result: the freedom in the solution is described completely (Theorem 53), and a growth condition singles out the solution G of Theorem 50 (Theorem 54). So the mock partner Ŷ(u) = R^{−1/8}·𝔪(−R) is canonical in this sense: it is the only one for which the free component of the solution stays below an explicit growth rate at R = −1. Scripts and output are in `psi_star/v67/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v69/check_v67_69.py`, own code: Weber's functions, θ₃, η, the Rogers–Ramanujan functions, the Lambert series of 𝔪 and the generators implemented from the text, with r^a = e^{πiaτ}; exact power series for leading coefficients; nothing from `psi_star/v57`–`v69`; a spot check, 35 digits). At u = 0.3 + 0.8i, −1.4 + 0.6i, 2.3 + 0.9i: (W) and the transformation of 𝔣, 𝔣₁, 𝔣₂; Z(R) = Z(P); E(Z)·s^h(R) = ρ₊·E(Z)·s^h(P) for E = 1, Z, e^Z − 3Z² (the homogeneous law of Theorem 53): ≤ 2·10⁻³⁴. X(i) = 64, s^h(i) = 0. As exact series s^h = 1 − 26R + 78R² − 300R³ …, Z = R − 24R² …. Lemma P28 at w = 4i, 0.3 + 6i, −0.5 + 9i: both constants equal 1 to 9 digits and more. Read: Lemma P25, the converse of Theorem 53 (the sign at u = i, invariance under u → u + 2, holomorphy at Z = 0), Theorem 54 (b) (Liouville at Z = ∞); no gap found. Not checked: the law for W₁ with the kernel integrals (it is Theorem 50 plus the homogeneous law), Lemma P27 numerically.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v69/check_further_v67_69.py`, the modular functions of my `check_v67_69.py` taken by name, the rest typed in from the text; 30 digits):* **Lemma P26**: Ŝ₀(−1/u) = −(−iu)^{1/2}Ŝ₀(u) at three u (3·10⁻²⁹); s^h = 0 at seven points of Γ_θ·i (i, ±2 + i, −1/(2 + i), …) with derivative of size ≥ 2.8 there (first order); on a grid of the fundamental domain (|Re u| ≤ 1, |u| ≥ 1, Im u ≤ 4, away from i) |Ŝ₀| ≥ 0.67, and the argument principle on |u − i| = 0.1 gives one zero. **Lemma P27**: both bounds at |R| = 0.5, 0.8, 0.93, eight arguments each, s₀ from its definition and 𝔪 from its Lambert series (largest ratio to the bound 0.05). The proofs of Lemmas P26, P27 were read; no gap.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified**, **classical** (a textbook fact, quoted from memory and checked numerically here).

Notation of v57–v66. Im u > 0, τ = −u, R = e^{πiu}, P = e^{−πi/u} (the R̃ of v57), R^a = e^{πiau}; ρ₊ = i·c(τ)·(R/P)^{1/6} = −(−iu)^{−1/2}·(R/P)^{1/6}; φ(R) = Σ R^{n²} = θ₃(u); 𝔪(q) = m(1, q, −1); W = s₀ + (−R;R²)∞·𝔪(−R) and G = ½𝔱·V₋ + ½W·V₊ (Theorem 50). Weber's functions

  𝔣 = R^{−1/24}(−R;R²)∞,  𝔣₁ = R^{−1/24}(R;R²)∞,  𝔣₂ = √2·R^{1/12}(−R²;R²)∞,

and

  X = 𝔣²⁴,  Z = 1/X = R/(−R;R²)²⁴∞ = R − 24R² + …,

  s^h(R) = φ(R)·[(R;R²)⁸∞ − 16R·(−R²;R²)⁸∞]/(−R;R²)⁴∞ = 1 − 26R + 78R² − ….

A solution of the continued law is written ½𝔱·V₋ + ½W₁·V₊; W₁ is its free component (the component along V₋ is the same for all solutions, Theorem 45).

---

## 0. Summary

1. **Theorem 53 (proved, given Theorems 20, 37, 38; classical facts about the theta group).** Let W₁ be holomorphic in the disc |R| < 1. Then ½𝔱·V₋ + ½W₁·V₊ solves the continued law if and only if

     W₁ = W + E(Z)·s^h  with an entire function E.

   Since Zᵏ·s^h = Rᵏ + O(R^{k+1}), the solutions with power-series components are in bijection with the entire functions E, and finitely many coefficients of W₁ can be prescribed at will. No normalisation of coefficients singles out one solution.
2. **Theorem 54 (proved, given the same).** With ε = log(1/|R|):
   - |W(R)| ≤ e^{2/ε} + (5/4)(1 − |R|)^{−2}·e^{(1+π²/12)/ε} for all |R| < 1; so |W(R)| ≤ C_κ·e^{κ/ε} for every κ > 2.
   - If E ≠ 0, then E(Z)·s^h is not O(e^{κ/ε}) for any κ < 5π²/12 = 4.11….
   - Hence W is the only free component, holomorphic in the disc, with |W₁(R)| ≤ C·e^{κ/ε} for some κ < 5π²/12.
3. **Where the two rates come from.** Near R = −1 (the cusp u = 1 of the theta group) the modular form s^h grows like e^{(5π/12)·Im w}, w = −1/(u − 1), and every further power of Z adds e^{2π·Im w}. The solution W grows there much more slowly (measured on the radius: |W| ≈ e^{0.14/y} at R = −e^{−πy}, against e^{1.31/y} for s^h). The largest growth of W found is at R → +1, where the law forces e^{(π²/6)/ε} on every solution with W₁(0) ≠ 0.
4. **In terms of the mock partner.** The solutions of Ŷ₁(u) + c(u)·Ŷ₁(−1/u) = N₂(u) for which R^{1/8}Ŷ₁ is a power series are Ŷ₁ = R^{−1/8}𝔪(−R) + E(Z)·𝔣³·θ₃·(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸. The choice E = 0 is the one of Theorem 54.

---

## 1. Classical facts

- **(W) (Weber's functions; classical).** 𝔣⁸ = 𝔣₁⁸ + 𝔣₂⁸ and 𝔣·𝔣₁·𝔣₂ = √2; hence (𝔣₁⁸ − 𝔣₂⁸)² = 𝔣¹⁶ − 64/𝔣⁸ = (X − 64)/𝔣⁸. Under u → −1/u: 𝔣 → 𝔣, 𝔣₁ ↔ 𝔣₂. Under u → u + 1: 𝔣 → e^{−πi/24}𝔣₁, 𝔣₁ → e^{−πi/24}𝔣, 𝔣₂ → e^{πi/12}𝔣₂. θ₃(−1/u) = (−iu)^{1/2}θ₃(u); θ₃(u + 1) = θ₄(u); θ₄(−1/w) = (−iw)^{1/2}θ₂(w).
- **(Γ) (the theta group; classical).** Γ_θ is generated by u → u + 2 and u → −1/u. It has the fundamental domain |Re u| ≤ 1, |u| ≥ 1, the cusps ∞ and 1 (= −1), and one class of elliptic points, that of u = i (order 2). The quotient with the cusps added is a compact Riemann surface 𝔛, with the local parameters R at ∞, e^{2πiw} at the cusp 1 (w = −1/(u − 1); the stabiliser of 1 is generated by u → 2 − 1/u, which is w → w − 1), and ((u − i)/(u + i))² at i.

**Lemma P25 (proved, given (W), (Γ)).** X is invariant under Γ_θ and maps 𝔛 bijectively onto the Riemann sphere, with X = ∞ at the cusp ∞, X = 0 at the cusp 1 and X = 64 at u = i. So every Γ_θ-invariant holomorphic function on the upper half-plane is a holomorphic function of Z = 1/X on ℂ∖{0}.

*Proof.* 𝔣(u + 2)²⁴ = (e^{−πi/12})²⁴𝔣²⁴ and 𝔣(−1/u) = 𝔣(u). X is holomorphic on the half-plane; at ∞, X = R^{−1}(1 + O(R)), a simple pole; at the cusp 1, with u = 1 − 1/w: 𝔣(u) = e^{−πi/24}𝔣₁(−1/w) = e^{−πi/24}𝔣₂(w), so X = −𝔣₂(w)²⁴ = −2¹²e^{2πiw}(1 + O(e^{2πiw})), a simple zero. A meromorphic function on a compact Riemann surface with exactly one pole, a simple one, is a bijection onto the sphere. 𝔣₁(i) = 𝔣₂(i) and (W) give 𝔣(i)⁸ = 2𝔣₁(i)⁸ and 𝔣(i)·𝔣₁(i)² = √2, so X(i) = 𝔣(i)²⁴ = 64. ∎

## 2. The homogeneous law

**Lemma P26 (proved, given (W)).** s^h = R^{1/6}·θ₃·(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴, and s^h(R) = ρ₊·s^h(P). In the half-plane s^h vanishes exactly at the points of Γ_θ·i, to first order.

*Proof.* The first statement is the definition of 𝔣, 𝔣₁, 𝔣₂. Let Ŝ₀ = θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴. By (W), Ŝ₀(−1/u) = −(−iu)^{1/2}·Ŝ₀(u), so s^h(R)/s^h(P) = −(−iu)^{−1/2}(R/P)^{1/6} = ρ₊. θ₃ and 𝔣 have no zeros (product formulas). (𝔣₁⁸ − 𝔣₂⁸)² = (X − 64)/𝔣⁸ vanishes exactly on Γ_θ·i by Lemma P25, and X − 64 has a simple zero in the local parameter ((u − i)/(u + i))², a double zero in u. ∎

**Theorem 53 (proved, given Theorems 20, 37, 38 and (W), (Γ)).** Let W₁ be holomorphic in |R| < 1. Then ½𝔱·V₋ + ½W₁·V₊ solves the continued law if and only if W₁ = W + E(Z)·s^h with E entire.

*Proof.* By Theorem 50 and M·V₊(P) = ρ₊·V₊(R), the law for ½𝔱V₋ + ½W₁V₊ is n₊ = ½[W₁(R) − ρ₊W₁(P)], that is s(R) = ρ₊·s(P) for s = W₁ − W.

If s = E(Z)·s^h: Z is invariant under u → −1/u and s^h(R) = ρ₊s^h(P), so s(R) = ρ₊s(P); and Z, s^h are holomorphic in the disc ((−R;R²)∞ has no zero there).

Conversely let s be holomorphic in the disc with s(R) = ρ₊s(P), and Ŝ = R^{−1/6}s. Then Ŝ(−1/u) = −(−iu)^{1/2}Ŝ(u), in particular Ŝ(i) = −Ŝ(i) = 0. The quotient Φ = Ŝ/Ŝ₀ = s/s^h is invariant under u → −1/u and under u → u + 2 (it is a function of R). It is meromorphic in the half-plane with at most simple poles, on Γ_θ·i; it is holomorphic at i because Ŝ(i) = 0, hence at all points of Γ_θ·i by invariance. By Lemma P25, Φ = E(Z) with E holomorphic on ℂ∖{0}. Near R = 0, Φ = s/s^h is holomorphic in R (s^h(0) = 1) and Z = R(1 + O(R)) is a local parameter, so E is holomorphic at Z = 0 too. ∎

**Corollary (proved, given the same).** For k ≥ 0, Zᵏs^h = Rᵏ + O(R^{k+1}) is a power series with integer coefficients. For every n and every choice of the first n coefficients there is a solution whose free component has these coefficients (take E a polynomial of degree less than n).

## 3. Growth

Write ϱ = |R| and ε = log(1/ϱ); p = −R.

**Lemma P27 (proved).** For |R| < 1: |s₀(R)| ≤ e^{2/ε} and |(−R;R²)∞·𝔪(−R)| ≤ (5/4)·(1 − ϱ)^{−2}·e^{(1+π²/12)/ε}.

*Proof.* s₀ = −Σ_{M≥1}(−1)^M p^{M²}σ_M/(p²;p²)_M with |σ_M| ≤ M·ϱ^{−M(M−1)/2} ≤ 2^M·ϱ^{−M(M−1)/2} and |1/(p²;p²)_M| ≤ 1/(ϱ²;ϱ²)_M ≤ 1/(ϱ;ϱ)_M. So |s₀| ≤ Σ_M (2ϱ)^M ϱ^{M(M−1)/2}/(ϱ;ϱ)_M = (−2ϱ;ϱ)∞ ≤ exp(2ϱ/(1 − ϱ)) ≤ e^{2/ε} (Euler; log(1 + x) ≤ x; e^ε − 1 ≥ ε).

By Euler's (−p;p)∞ = 1/(p;p²)∞: (p;p²)∞·𝔪(p) = [1 + 4Σ_{n≥1} p^{n(n+1)/2}/(1 + pⁿ)]·(p;p²)²∞/(4(p²;p²)∞). The bracket is at most 1 + 4Σ ϱⁿ/(1 − ϱ) ≤ 5/(1 − ϱ)². |(p;p²)∞|² ≤ (−ϱ;ϱ²)²∞ ≤ exp(2ϱ/(1 − ϱ²)) ≤ e^{1/ε}. And 1/|(p²;p²)∞| ≤ 1/(ϱ²;ϱ²)∞ ≤ exp(∫₀^∞ −log(1 − e^{−2xε}) dx) = e^{π²/(12ε)}. ∎

**Lemma P28 (proved, given (W)).** For u = 1 − 1/w with Im w ≥ 1:

  s^h(R) = R^{1/6}·e^{−πi/6}·(−iw)^{1/2}·θ₂(w)·[𝔣(w)⁸ + 𝔣₁(w)⁸]/𝔣₂(w)⁴,  |s^h(R)| ≥ ½·e^{−π/6}·|w|^{1/2}·e^{5π·Im w/12},

and Z = −𝔣₂(w)^{−24} = −2^{−12}e^{−2πiw}(1 + O(e^{2πiw})).

*Proof.* By (W): 𝔣(u) = e^{−πi/24}𝔣₂(w), 𝔣₁(u) = e^{−πi/24}𝔣(w), 𝔣₂(u) = e^{πi/12}𝔣₁(w), θ₃(u) = θ₄(−1/w) = (−iw)^{1/2}θ₂(w); so 𝔣₁(u)⁸ − 𝔣₂(u)⁸ = e^{−πi/3}[𝔣(w)⁸ + 𝔣₁(w)⁸]. With q_w = e^{2πiw}, |q_w| ≤ e^{−2π}: θ₂(w) = 2q_w^{1/8}(1 + O(q_w)), 𝔣(w)⁸ + 𝔣₁(w)⁸ = 2q_w^{−1/6}(1 + O(q_w)), 𝔣₂(w)⁴ = 4q_w^{1/6}(1 + O(q_w)), with explicit products; the quotient is q_w^{−5/24} times a factor between ½ and 2. And |R^{1/6}| = e^{−π·Im u/6} ≥ e^{−π/6} since Im u = Im w/|w|² ≤ 1. ∎

**Theorem 54 (proved, given Theorems 20, 37, 38 and (W), (Γ)).**

- (a) |W(R)| ≤ e^{2/ε} + (5/4)(1 − ϱ)^{−2}e^{(1+π²/12)/ε} for |R| < 1.
- (b) Let E be entire and s = E(Z)·s^h. If |s(R)| ≤ C·e^{κ/ε} for all |R| < 1 with some κ < 5π²/12, then E = 0.
- (c) W is the only function W₁, holomorphic in |R| < 1, such that ½𝔱V₋ + ½W₁V₊ solves the continued law and |W₁(R)| ≤ C·e^{κ/ε} for some C and some κ < 5π²/12.

*Proof.* (a) is Lemma P27 (1 + π²/12 < 2). (b) Take w with |Re w| ≤ ½ and Im w = Y ≥ 1, u = 1 − 1/w. Then ε = π·Im u = πY/|w|² ≥ πY/(Y² + ¼), so 1/ε ≤ (Y + 1/(4Y))/π and |s(R)| ≤ C·e^{κ/(4π)}·e^{κY/π}. With Lemma P28: |E(Z)| ≤ C′·Y^{−1/2}·e^{(κ/π − 5π/12)·Y}, which tends to 0 for Y → ∞, uniformly in Re w. As w runs through |Re w| ≤ ½, Im w ≥ Y₀, the point Z = −𝔣₂(w)^{−24} runs through a full neighbourhood of ∞ (Lemma P25: e^{2πiw} is a local parameter at the cusp 1). So E(Z) → 0 for Z → ∞, and E = 0 by Liouville's theorem. (c) By Theorem 53, W₁ − W = E(Z)s^h; by (a) it is O(e^{κ′/ε}) with κ′ = max(κ, 2.1) < 5π²/12; by (b), E = 0. ∎

*Remarks.* The proof of (b) uses the bound only near R = −1. Near R = +1 (u → 0, equivalent to the cusp ∞) the law gives W₁(R) = ρ₊W₁(P) + 2n₊ with P → 0, and |ρ₊| = |u|^{−1/2}·|R/P|^{1/6} ≈ e^{(π²/6)/ε}; W(0) = ¼. For W this growth is seen numerically (|W(0.95)| = 1.64·10¹⁴ = 1.00·¼·|ρ₊|). A proof needs a bound for n₊ near τ = 0; the matter is settled in v71 (Theorem 62 there): on the radius to R = +1, W = ¼ρ₊(1 + O(e^{−1.1/ε})), and every solution W + E(Z)s^h has the leading term (¼ + E(0))ρ₊ there. So the exponent 2 in (a) cannot be lowered below π²/6 = 1.64…. On the radius to −1 the growth of W is much smaller than the bound (§4); v71 determines it (open item 2 of §5).

**The mock partner.** With W₁ = s₀ + R^{1/8}(−R;R²)∞·Ŷ₁ (v57): Ŷ₁ = Ŷ + s/(R^{1/8}(−R;R²)∞) = Ŷ + Ŝ/𝔣 with s = W₁ − W, Ŷ = R^{−1/8}𝔪(−R). So the solutions of the law of Theorem 51 with R^{1/8}Ŷ₁ holomorphic in the disc are Ŷ + E(Z)·𝔣³θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸, and Theorem 54 selects E = 0.

## 4. Numerics

`psi_star/v67/canonical.py`. Part a: 30 digits. Part b: 22 digits, with the kernel integrals of `psi_star/v57/w1_twist.py`.

| statement | result |
|---|---|
| (W): 𝔣⁸ = 𝔣₁⁸ + 𝔣₂⁸, 𝔣𝔣₁𝔣₂ = √2, (𝔣₁⁸ − 𝔣₂⁸)² = (X − 64)/𝔣⁸ at three u | below 2·10⁻²⁷ |
| s^h in Weber's functions; s^h(R) = ρ₊s^h(P); Z(R) = Z(P) | below 10⁻²⁵ |
| X(i) = 64; s^h = 0 at u = i | below 10⁻³⁰ |
| Lemma P28: \|s^h\|·e^{π·Im u/6}/(\|w\|^{1/2}e^{5π·Im w/12}) and −2¹²e^{2πiw}·Z at w = 4i, 0.3 + 6i, −0.5 + 9i | 1 to 9 digits and more (Y = 4), to 12 digits (Y = 6, 9) |
| Lemma P27 at seven R (among them −0.93, 0.95, −0.9i) | holds; closest at R = 0.95: 1.6·10¹⁴ against 1.3·10¹⁸ |
| on the radius R = −e^{−πy}, y = 0.2, 0.1, 0.05, 0.025: y·log\|W\| | 0.009, 0.093, 0.128, 0.143 |
| the same for s^h (limit 5π/12 = 1.309) | 1.449, 1.419, 1.383, 1.355 |
| the law with W₁ = W + E(Z)s^h for E = 1, Z, e^Z − 3Z², at three τ | below 2·10⁻²² (22 digits) |

## 5. Open items

1. An independent check.
2. The exact growth rate of W on the radius to R = −1 (measured: y·log|W| rises to 0.143 at y = 0.025; not determined here), and an asymptotic expansion there. Done in v71 (Theorem 62 there): on the radius to R = −1, W = s₀ + θ with 0 < θ < 1 and s₀ = e^{π²/(20ε)} up to powers of ε (constant √2ϕ/5^{1/4}, by a saddle-point derivation and numerics).
3. Whether the same description holds for the other pairs of v53, v54 (the continued laws with a free direction): the freedom is again a space E(Z)·(one modular form) for the group of the pair, and the question is whether the solution written there is the one of slowest growth. Treated in v68: the description of §2–§3 holds for every scalar law on the theta group (Theorem 55 there; it covers Ŷ of order 2 and ω(−q^{1/2}) of order 3), while the laws that see the full modular group or Γ₀(2) leave no freedom (Theorem 56 there).
4. Unchanged: ψ₁\*; other finite sets of points closed under the continued law.

## Scripts

`psi_star/v67/canonical.py [a b]`, `run_log.txt` (complete output of `python3 canonical.py`), `README.md`.
