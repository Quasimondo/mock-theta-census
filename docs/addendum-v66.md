# Mock theta search: addendum v66 (the second Mordell law, proved directly: Theorem 39 of v58 without the literature; Observation S2 of v57 in its original wording)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v65.md` §7: Theorem 39 of v58 without the formula (L) from the literature. Done. Theorem 51 is the law of 𝔪(−R) under u → −1/u with the Mordell integral N₂; its proof is the argument of v65 for a second pair of Appell-type sums, in the bases −R and −P, and uses classical facts only. With it the sign twist below the axis, in the wording of v57, is a theorem given Theorems 20, 37, 38 and no formula from the literature (Theorem 52). Scripts and output are in `psi_star/v66/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v66/check_v65_66.py`, own code: the Mordell integrals by quadrature, the Appell-type sums, the Lambert series of 𝔪, m, j and P(ζ) implemented from the text; nothing from `psi_star/v57`–`v66`; a spot check, 40 digits). At u = −0.3 + 0.8i, 0.45 + 1.1i, 1.4 + 0.6i: Lemma P23 (a), (b) (≤ 6·10⁻³³); Lemma P24 (i) for a general q; (J″); Proposition M₂ at w = 0, 0.3 + 0.2i, −0.4 + 0.1i, 1.2 − 0.3i (≤ 10⁻³⁸); N₂ = √2·K(0); Theorem 51 (≤ 5·10⁻⁴¹). Read: Lemmas P23, P24, the Corollary (iii) residues and the pole cancellation in Proposition M₂; no gap found. Not checked: Theorem 52 against an independent N (it rests on Theorems 20, 37, 38 through Theorem 50).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v59/check_further_v57_59.py`):* **Theorem 52** against the independent N of my `psi_star/v39/check_v39.py`, with N₂(u) = k₂·Π₂(τ) by quadrature of g₂ (not through 𝔪): at τ = 0.6 − 0.7i, −0.3 − 0.9i, 1.3 − 0.6i, 0.15 − 0.35i, relative errors ≤ 4·10⁻²¹. Its three-line proof from Theorems 50, 51 was read.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified**, **classical** (a textbook fact, quoted from memory and checked numerically here).

Notation of v57, v58, v64, v65. Im u > 0, R = e^{πiu}, P = e^{−πi/u}, with R^a = e^{πiau} and P^a = e^{−πia/u} for real a; c(u) = e^{πi/4}u^{−1/2} = (−iu)^{−1/2} (principal values). 𝔪(q) = m(1, q, −1) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(4(−q;q)²∞(q;q)∞); Θ(q) = Σ_{n∈ℤ} q^{n(n−1)/2} = j(−1;q) = 2(−q;q)²∞(q;q)∞, so Σ_{n∈ℤ} q^{n(n+1)/2}/(1 + qⁿ) = Θ(q)·𝔪(q). N₂(u) = k₂·Π₂(−u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw (the definition of v57 and Lemma P11 (i) of v58). Below the axis τ = −u, and n₊, s₀, ρ₊ as in v57–v65.

---

## 0. Summary

1. **Theorem 51 (proved; classical facts only).** For Im u > 0:

     R^{−1/8}·𝔪(−R) + c(u)·P^{−1/8}·𝔪(−P) = N₂(u).

   With Ŷ(u) = R^{−1/8}𝔪(−R) this is Ŷ(u) + c(u)·Ŷ(−1/u) = N₂(u): Theorem 39 (III) of v58, without (L). Each step holds to 30 digits (to the accuracy of the quadratures) at three u.
2. **Theorem 52 (proved, given Theorems 20, 37, 38).** For Im τ < 0:

     n₊ = ½s₀(R) − ½ρ₊·s₀(R̃) + ½R^{1/8}(−R;R²)∞·k₂·Π₂(τ).

   This is Observation S2 of v57, word for word. Together with Theorem 45 (S1, T) the description of the sign twist below the axis in v57 is proved without a formula from the literature.
3. **The proof.** The integral K(w) = ∫ e^{2πiux²−4πwx}·cosh(πx)/cosh(2πx) dx, with N₂ = √2·K(0), is the only entire function with two relations for the shifts by 1 and by u; each relation has two terms on the right, from the two poles of the kernel in a period strip (Lemma P23). The sum 𝒜(w) = i·e^{πiw}Σ (−R)^{n(n+1)/2}/(1 + e^{2πiw}(−R)ⁿ) and the same sum in the base −P and the variable w/u satisfy these relations, one each; their poles cancel by the transformation of the theta series 2η(u/2)η(2u)/η(u) (Proposition M₂). At w = 0 the two sums are 𝔪(−R) and 𝔪(−P), with no theta correction.
4. **What rests on the literature now.** In the chapter on the sign twist: only names. 𝔪(q) = ¼μ(q) − A(−q) needs the Lambert series of μ and Andrews' relation (Theorem 48.1); no statement about the kernel integrals uses it. (L), (L1), (L3), (K5) are not needed for any theorem; they remain as checked formulas from the literature.

---

## 1. The integral K

For w ∈ ℂ let K(w) = ∫_ℝ e^{2πiux²−4πwx}·cosh(πx)/cosh(2πx) dx. It is entire in w. Substituting w = 2x in the integral for N₂: N₂(u) = √2·K(0).

**Lemma P23 (proved).**

- (a) K(w) + K(w + 1) = (−2iu)^{−1/2}·[e^{2πi(w+¼)²/u} + e^{2πi(w+¾)²/u}].
- (b) K(w) + e^{−4πiw}R^{−2}·K(w + u) = 2^{−1/2}·[R^{−1/8}e^{−πiw} + R^{−9/8}e^{−3πiw}].
- (c) If d is entire with d(w + 1) = −d(w) and d(w + u) = −e^{4πiw}R²·d(w), then d = 0.

*Proof.* (a) (1 + e^{−4πx})·cosh(πx)/cosh(2πx) = e^{−πx} + e^{−3πx}, so the left side is the sum of two Gaussian integrals, ∫ e^{2πiux²−4πax} dx = (−2iu)^{−1/2}e^{2πia²/u} with a = w + ¼ and a = w + ¾.

(b) For real x: 2πiu(x+i)² = 2πiux² − 4πux − 2πiu, cosh(π(x+i)) = −cosh(πx), cosh(2π(x+i)) = cosh(2πx). So the integral over ℝ + i is −e^{−4πiw}R^{−2}·K(w + u). The integrand decays in the strip 0 ≤ Im x ≤ 1; its poles there are x = i/4 and x = 3i/4, and cosh(πx)/cosh(2πx) has the residue 1/(2√2·πi) at both (cos(π/4)/(2πi·sin(π/2)) and cos(3π/4)/(2πi·sin(3π/2))). The exponential is e^{−πiu/8−πiw} at i/4 and e^{−9πiu/8−3πiw} at 3i/4.

(c) Let t(w) = e^{−2πiw}·j(e^{4πiw};R⁴). Then t(w+1) = t(w) and t(w+u) = −R^{−2}e^{−4πiw}·t(w). So d·t is entire with (d·t)(w+1) = −(d·t)(w) and (d·t)(w+u) = (d·t)(w); its square is doubly periodic, hence constant, and t(0) = 0. So d·t = 0 and d = 0. ∎

## 2. The Appell-type sum a(v)

For q = e^{2πis}, Im s > 0, with q^{1/2} = e^{πis}, let

  a(v) = a(v;q) = e^{πiv}·Σ_{n∈ℤ} q^{n(n+1)/2}/(1 + e^{2πiv}qⁿ).

It is meromorphic in v with at most simple poles, at the points of ½ + ℤ + ℤs. (It is −i·A(v + ½) for the A of v65.)

**Lemma P24 (proved).**

- (i) a(v + 1) = −a(v), and a(v + s) = q^{1/2}e^{πiv}·Θ(q) − q^{1/2}e^{2πiv}·a(v).
- (ii) a(v + 2s) = q·e^{πiv}·Θ(q) − q²e^{3πiv}·Θ(q) + q²e^{4πiv}·a(v).
- (iii) a(v − 2s) = q²e^{−4πiv}·a(v) − q²e^{−3πiv}·Θ(q) + q·e^{−πiv}·Θ(q).
- (iv) Res_{v=½} a = −i/(2πi), Res_{v=½+s} a = −i·q^{1/2}/(2πi), Res_{v=½−s} a = −i·q^{1/2}/(2πi).

*Proof.* (i) As Lemma P21 (i) of v65: with Xₙ = −e^{2πiv}qⁿ, a(v+s) = q^{1/2}e^{πiv}·Σ q^{n(n−1)/2}/(1 − Xₙ), q^{n(n−1)/2} = −q^{n(n+1)/2}e^{2πiv}/Xₙ, and 1/(X(1−X)) = 1/X + 1/(1−X). (ii) Apply (i) twice. (iii) Replace v by v − 2s in (ii) and solve for a(v − 2s). (iv) At v = ½ only the term n = 0 is singular: i/(1 + e^{2πiv}), and 1 + e^{2πiv} = −2πi(v − ½) + …. The other two follow from the second relation of (i), at v near ½ and near ½ − s: the residue at ½ + s is −q^{1/2}e^{πi}·Res_{½} a, and Res_{½} a = −q^{1/2}e^{2πi(½−s)}·Res_{½−s} a = q^{−1/2}·Res_{½−s} a. ∎

Two instances. With s = (u+1)/2: q = −R, q^{1/2} = i·R^{1/2}, and u = 2s − 1. With s′ = (u−1)/(2u): q = −P, q^{1/2} = i·P^{1/2}, and 1/u = 1 − 2s′. Let

  𝒜(w) = i·a(w; −R),  ℬ(w) = a(w/u; −P).

**Corollary (proved).**

- (i) 𝒜(w + 1) = −𝒜(w); 𝒜(w) + e^{−4πiw}R^{−2}·𝒜(w + u) = i·Θ(−R)·[e^{−πiw} + R^{−1}e^{−3πiw}].
- (ii) ℬ(w + u) = −ℬ(w); ℬ(w + 1) = −P²e^{−4πiw/u}·ℬ(w) + [P²e^{−3πiw/u} + P·e^{−πiw/u}]·Θ(−P).
- (iii) 𝒜 and ℬ have at most simple poles, at the points of ½ + ℤ + ℤ(u+1)/2 (two classes modulo ℤ + ℤu, those of ½ and of u/2). Res_{w=½} 𝒜 = 1/(2πi), Res_{w=u/2} 𝒜 = −i·R^{1/2}/(2πi); Res_{w=½} ℬ = u·P^{1/2}/(2πi), Res_{w=u/2} ℬ = −i·u/(2πi).

*Proof.* (i) 𝒜(w + u) = −𝒜(w + 2s), and Lemma P24 (ii) with q = −R. (ii) w → w + u is v → v + 1 for v = w/u; w → w + 1 is v → v + 1 − 2s′, so ℬ(w + 1) = −a(v − 2s′), and Lemma P24 (iii) with q = −P. (iii) The poles of 𝒜 are at ½ + ℤ + ℤs. Those of ℬ are at u·(½ + ℤ + ℤs′) = u/2 + ℤu + ℤ(u−1)/2, the same set. Residues: for 𝒜 at ½ and at ½ + s = 1 + u/2 from Lemma P24 (iv), then the shift by −1; for ℬ, u times the residues of a(·; −P) at v = ½ − s′ = 1/(2u) and at v = ½. ∎

## 3. Proposition M₂

**(J″) (classical).** P^{1/8}·Θ(−P) = (−iu)^{1/2}·R^{1/8}·Θ(−R). Indeed R^{1/8}Θ(−R) = 2R^{1/8}(R;−R)²∞(−R;−R)∞ = 2η(u/2)η(2u)/η(u), and η(−1/u) = (−iu)^{1/2}η(u). (It is the theta series Σ_{m odd} (2/m)·e^{πium²/8}.)

**Proposition M₂ (proved).** For all w:

  K(w) = −i·R^{−1/8}·𝒜(w)/(√2·Θ(−R)) + (−2iu)^{−1/2}·P^{−1/8}·e^{2πiw²/u}·ℬ(w)/Θ(−P).

*Proof.* Call the right side F(w) = κ₁𝒜(w) + κ₂G(w), G(w) = e^{2πiw²/u}ℬ(w).

Shift by u. By the Corollary (ii), G(w + u) = −e^{4πiw}R²·G(w), so G(w) + e^{−4πiw}R^{−2}G(w + u) = 0. With (i): F(w) + e^{−4πiw}R^{−2}F(w + u) = κ₁·i·Θ(−R)·[e^{−πiw} + R^{−1}e^{−3πiw}], the right side of Lemma P23 (b).

Shift by 1. 𝒜(w) + 𝒜(w + 1) = 0. And e^{2πi(w+1)²/u} = e^{2πiw²/u}·e^{4πiw/u}·P^{−2}, so by (ii)

  G(w + 1) = −G(w) + e^{2πiw²/u}·[e^{πiw/u} + P^{−1}e^{3πiw/u}]·Θ(−P) = −G(w) + P^{1/8}Θ(−P)·[e^{2πi(w+¼)²/u} + e^{2πi(w+¾)²/u}].

Hence F(w) + F(w + 1) is the right side of Lemma P23 (a).

Poles. The residues ρ(λ) of F satisfy ρ(λ + 1) = −ρ(λ) and ρ(λ + u) = −e^{4πiλ}R²ρ(λ), so it is enough to look at w = ½ and w = u/2. By the Corollary (iii): ρ(½) = [κ₁ + κ₂·e^{πi/(2u)}·u·P^{1/2}]/(2πi) = [κ₁ + κ₂u]/(2πi), and ρ(u/2) = −i·R^{1/2}·[κ₁ + κ₂u]/(2πi). With u·(−2iu)^{−1/2} = 2^{−1/2}·i·(−iu)^{1/2}:

  κ₁ + κ₂u = (i/√2)·[−R^{−1/8}/Θ(−R) + (−iu)^{1/2}·P^{−1/8}/Θ(−P)] = 0 by (J″).

So F is entire, and d = F − K satisfies the hypotheses of Lemma P23 (c). ∎

## 4. Theorems 51 and 52

**Theorem 51 (proved).** For Im u > 0: R^{−1/8}·𝔪(−R) + c(u)·P^{−1/8}·𝔪(−P) = N₂(u).

*Proof.* Proposition M₂ at w = 0: 𝒜(0) = i·Σ (−R)^{n(n+1)/2}/(1 + (−R)ⁿ) = i·Θ(−R)·𝔪(−R) and ℬ(0) = Θ(−P)·𝔪(−P), so K(0) = 2^{−1/2}R^{−1/8}𝔪(−R) + (−2iu)^{−1/2}P^{−1/8}𝔪(−P). Multiply by √2. ∎

**Theorem 52 (proved, given Theorems 20, 37, 38).** For Im τ < 0, with u = −τ:

  n₊ = ½s₀(R) − ½ρ₊·s₀(P) + ½R^{1/8}(−R;R²)∞·N₂(u),  N₂(u) = k₂·Π₂(τ).

*Proof.* Theorem 50 of v65: n₊ = ½[W(R) − ρ₊W(P)] with W = s₀ + (−t;t²)∞𝔪(−t). With (−R;R²)∞ = R^{1/24}𝔣, 𝔣(−1/u) = 𝔣(u) and ρ₊ = i·c(τ)·(R/P)^{1/6}: (−R;R²)∞𝔪(−R) − ρ₊·(−P;P²)∞𝔪(−P) = R^{1/6}𝔣·[R^{−1/8}𝔪(−R) − i·c(τ)·P^{−1/8}𝔪(−P)], and −i·c(τ) = (iτ)^{−1/2} = c(u). By Theorem 51 the bracket is N₂(u), and R^{1/6}𝔣 = R^{1/8}(−R;R²)∞. ∎

**What follows in v57 and v58.** Statement (ii) of v57 §3 (g₊ solves the free law if and only if g₊ = ½s₀ + ½R^{1/8}(−R;R²)∞·Y with Y of the law with k₂Π₂) now has the explicit solution Y = Ŷ(−τ), Ŷ(u) = R^{−1/8}𝔪(−R), proved without the literature. Corollary H of v58 (below the axis the only solution of the continued law of Ŷ is the false theta function Σ εₙQ^{n(n+1)/2}) was proved given Theorem 39 and Proposition P7 of v53; with Theorem 51 in place of Theorem 39 it holds for Ŷ = R^{−1/8}𝔪(−R) without the literature. Parts (I), (II) of Theorem 39 (the laws of A and μ separately) are not reproved; they still rest on (L).

## 5. Numerics

`psi_star/v66/second_law.py`. Part a: 30 digits at u = −0.3 + 0.8i, 0.45 + 1.1i, −0.1 + 0.6i; the differences that involve the integral K are limited by the quadrature. Part b: 22 digits at three τ, with the kernel integrals of `psi_star/v57/w1_twist.py`.

| statement | result |
|---|---|
| Lemma P23 (a), (b) at two w | below 2·10⁻²⁶ |
| Lemma P24 (i) for a general q; Corollary (i), (ii) | below 2·10⁻²⁸ |
| (J″); R^{1/8}Θ(−R) = 2η(u/2)η(2u)/η(u); the product form of Θ at −R | below 10⁻³⁰ |
| Proposition M₂ at w = 0, 0.3 + 0.2i, −0.4 + 0.1i, 0.5 + 0.02i (next to a pole of 𝒜 and ℬ), 1.2 − 0.3i | below 4·10⁻²⁷ |
| Theorem 51; N₂ = √2·K(0) | below 2·10⁻³¹ |
| Theorem 52 | below 2·10⁻²³ (22 digits) |

## 6. Open items

1. An independent check of v65 and v66 (the second instance has checked v64).
2. The names in the literature: 𝔪(q) = ¼μ(q) − A(−q) rests on the Lambert series of μ and Andrews' relation; the laws of μ and A separately (Theorem 39 (I), (II)) on (L). Both are statements about McIntosh's functions, not about the kernel integrals.
3. Unchanged: a canonical solution (the freedom G + s·V₊ of v61; done in v67, Theorems 53, 54); ψ₁\*; other finite sets of points closed under the continued law.

## Scripts

`psi_star/v66/second_law.py [a b]`, `run_log.txt` (complete output of `python3 second_law.py`), `README.md`.
