# Mock theta search: addendum v223 (the odd-even partitions: on the side where its exponential is small, |g_i(τ)| ≤ C·t^{−C}·e^{0.0265/t}, below the level V/36 of the sixth roots; and the arithmetic of the cut at q = −1 on the circle of the radius √V/(6√n): one cut does not suffice with the radius 0.48, two cuts do)

Session of 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v222.md`. Task: the two smaller things that the arc at q = −1 needs at the level of the sixth roots (v221, Observation M88 (d); v222, open item 1): the sector lemmas to σ = 20, and the constant of Lemma P266 of v217.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v223/check_v223.py`, own code (numpy, mpmath); nothing from `side.py`; 45 seconds). The proofs of **Lemma P283** and **Corollary 89** were read; no gap. The points of §4 item 4: the formulas N₀, N₁ (checked against Φ_i at six points), the cell bound (concavity in y and monotony in s), the pieces outside the grid. That Lemma P267 of v217 holds for every fixed Λ is what it states. Tested: **Lemma P283** directly from Φ_i on |u| ≤ 14, 0 ≤ s ≤ 80: the largest value is 0.026324 at s = 8.165, x′ = −0.5164, as in the text; max N₀/(1 + s²) = 0.026324, max N₁/(1 + s²) = 0.010580 at s = 22.9; the pieces outside the grid; **Corollary 89** (c): V/36 + 0.0265 = 0.0547 < V/18; **Observation M89**: need > 0 on (0.056, 17.94), need(1) = 0.2255; one cut: κ = 0.0726, G(1) = 0.1846, R ≥ 0.586 needed; two cuts: the margins 0.0107 (κ₂ = 0.15) and 0.0107 for the terms between at σ = 5, and on 5 ≤ σ ≤ 17.94 with κ₁ = 0.07 my smallest margin is 0.0026 (at the end; the text has 0.0013, a smaller number, so the plan holds with more room); the exponents of the Bessel terms 0.0583, 0.0496, 0.0273 for κ = 0.07, 0.084, 0.15 and the crossing of V/18 at κ = 0.0728; 1.158 and 0.3953.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script), **proved, given …**, **verified** (numerical), **heuristic**.

Notation. As in v217, v218, v221, v222: V = Cl₂(π/3), Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2, x′ = u + π/2, A₁ = iV/2, τ = t(1 + iσ), m = (1 + σ²)^{1/2}, g_i(τ), β_j; R = 0.48 the radius of Theorem 235 of v222. On the circle of v221, t = √V/(6√n): e^{nt} = e^{V/(36t)} and the level of the sixth roots is e^{V/(18t)}; exponents are in units of 1/t. Two functions of 0 < y < π and s ≥ 0:

    N₀(y, s) = −π²/24 − (3/8)y² − (3π/4)y + (s/2)·Cl₂(y),        N₁(y, s) = −(3/8)(5π/3 − y)² + (s/2)·Cl₂(y).

---

## 0. Summary

1. **Lemma P283 (the side where the exponential is small; proved (computer-assisted); §1).** For all real u and all s ≥ 0: Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.0265·(1 + s²). (Lemma P266 of v217 has 0.035; the largest value is 0.026324, at s = 8.165, x′ = −0.5165.)
2. **Corollary 89 (proved, given Lemma P283 and the proofs of v217; §2).** For every fixed Λ and −Λ ≤ σ ≤ 0: |g_i(τ)| ≤ C·t^{−C}·e^{0.0265/t}. So on the circle t = √V/(6√n) the part of 𝒪(−e^{−τ}) with the small exponential contributes the exponent V/36 + 0.0265 = 0.0547 < V/18 = 0.0564. The error terms of Theorem 227 of v215 and Theorem 229 of v216 are e^{0.0265/(4t)} and e^{0.0265/(9t)}.
3. **The sector lemmas need nothing.** Lemma P267 of v217 is stated and proved for every fixed Λ ≥ √15; Λ = √224 was only the choice of Theorem 230 there. The entries "the sector lemmas of v217 to 20" in v221 and v222 were wrong and are removed.
4. **Observation M89 (the arithmetic of the cut; verified; the plan is heuristic; §3).** On the circle t = √V/(6√n) the remainder of the cut series must gain more than need(σ) = Vσ/(2m²) − V/36 against |e^{A₁/τ}|, for σ up to 17.94. With one number J of terms for the whole arc this is impossible with R = 0.48: the end σ = 17.94 allows J·t ≤ eR/m = 0.0726, and then the gain at σ = 1 is 0.041 short; one J would need R ≥ 0.586, and rectangles give at most about 0.50 (v222). With two cuts, J₂ = ⌊0.15/t⌋ terms for 0.37 ≤ σ ≤ 5 and J₁ = ⌊0.07/t⌋ for 5 ≤ σ ≤ 17.94, the inequalities hold, with the margins 0.0107 and 0.0013; the terms between the two cuts are small enough at σ = 5, where their contour can turn (0.0107).
5. **What is not proved here.** Statement (ii) of Corollary 88 of v221. After v222 and this addendum it needs one thing: the Laplace form of g_i in the direction of τ with the gain need(σ)·m plus a margin (at most 0.40) on about 0.37 ≤ σ ≤ 18, with a new contour; and then the circle method with two cuts. (Done in v225: Lemma P286 and Theorem 236.)

---

## 1. The inequality

**Lemma P283 (proved (computer-assisted): part A of the script).** For all real u and all s ≥ 0:

    Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.0265·(1 + s²).

*Proof.* As in the proof of Lemma P266 of v217: Im Φ_i(u) = ½Cl₂(x′) and Re Φ_i(u) ≤ −(3/8)(x′ − π/3)² ≤ 0, with equality for 0 ≤ x′ ≤ 2π. If Cl₂(x′) ≥ 0 the left side is at most 0. Otherwise x′ = 2πj − y with an integer j and 0 < y < π.

*j ≠ 0, 1.* The left side is at most sV/2 − 20.1 (v217), and 0.0265s² − (V/2)s + 20.1265 has a negative discriminant.

*j = 0.* The left side is N₀(y, s) (v217: Re Φ_i(u) = −(3/8)y² − (3π/4)y − π²/24 there). *j = 1.* The left side is N₁(y, s) (Re Φ_i(u) = −(3/8)(5π/3 − y)²).

*Outside the grid.* N₀ ≤ −π²/24 + (π/6)·s·e^{−3π/(2s)} (v217), which increases with s: for s ≤ 3 it is at most −0.0847 < 0; and N₀/(1 + s²) ≤ (π/6)/s ≤ 0.02618 for s ≥ 20. N₁ ≤ sV/2 − π²/6: negative for s ≤ 3, and N₁/(1 + s²) ≤ V/(2s) ≤ 0.02537 for s ≥ 20. For y ≤ 0.005 and s ≤ 20: Cl₂ increases on (0, π/3), so (s/2)Cl₂(y) ≤ 10·Cl₂(0.005) < 0.315, and N₀ ≤ −π²/24 + 0.315 < 0, N₁ < 0.

*The grid,* 3 ≤ s ≤ 20, 0.005 ≤ y ≤ π. Let N be N₀ or N₁. N is concave in y (Cl₂″(y) = −½cot(y/2) < 0 on (0, π), and the other part is a concave quadratic) and increasing in s (Cl₂ > 0 on (0, π)). So for y_k ≤ y ≤ y_k + 0.002 and s_j ≤ s ≤ s_{j+1}:

    N(y, s) ≤ N(y, s_{j+1}) ≤ N(y_k, s_{j+1}) + max(0, ∂_yN(y_k, s_{j+1}))·0.002,        and 1/(1 + s²) ≤ 1/(1 + s_j²)

(the tangent of a concave function lies above it). ∂_yN₀ = −(3/4)y − 3π/4 + (s/2)Cl₂′(y), ∂_yN₁ = (3/4)(5π/3 − y) + (s/2)Cl₂′(y), Cl₂′(y) = −log(2 sin(y/2)). Part A evaluates this bound on the 8500 × 1569 cells with the sides 0.002 (y_k = 0.005 + 0.002k; the last cell contains π), the quantities that depend on y in ball arithmetic: the largest result is 0.026337 for N₀ (cell at s = 8.164, y = 0.515) and 0.010389 for N₁. ∎

*Check* (script, part B). On a finer grid the largest value of N₀/(1 + s²) is 0.026324 (s = 8.165, y = 0.5165), that of N₁/(1 + s²) is 0.010580 (s = 22.9, y = 1.397).

---

## 2. Consequences

**Corollary 89 (proved, given Lemma P283, and Lemma P267 of v217, Theorem 227 of v215, Theorem 229 of v216 with their proofs).**

(a) For every fixed Λ there are t₀, C such that for 0 < t ≤ t₀ and −Λ ≤ σ ≤ 0: |g_i(τ)| ≤ C·t^{−C}·e^{0.0265/t}. By g_{−i}(τ) = conj g_i(τ̄) the same holds for g_{−i} and 0 ≤ σ ≤ Λ.

(b) The error terms 𝔈 of Theorem 227 of v215 (the fourth roots) and of Theorem 229 of v216 (the sixth roots) satisfy |𝔈| ≤ C·t^{−C}·e^{0.0265/(4t)} and |𝔈| ≤ C·t^{−C}·e^{0.0265/(9t)}.

(c) On the circle t = √V/(6√n) and the arc |σ| ≤ Λ at q = −1, the part of 𝒪 with the small exponential (g_{−i} for σ ≥ 0, g_i for σ ≤ 0), times θ₄ and e^{nt}, is at most C·t^{−C}·e^{(V/36 + 0.0265)/t}, and V/36 + 0.0265 = 0.0547 < V/18 = 0.0564.

*Proof.* (a) The proof of Lemma P267 (b) of v217 with Lemma P283 in the place of Lemma P266: Re(Φ_i(u′)/τ) = (Re Φ_i − s·Im Φ_i)/(t(1 + s²)) with s = −σ. (b) As in v217 (Lemma P266 there, with the scalings ¼ and 1/9 of the exponent). (c) (a), and |θ₄(−e^{−τ})| ≤ C·t^{−1/2}. ∎

**The sector lemmas.** Lemma P267 of v217 reads "Let Λ ≥ λ (any fixed number)": the expansion of g_i for 0 ≤ σ ≤ Λ to every fixed order, and the bound on the other side, hold for every fixed Λ, with constants that depend on Λ. So nothing has to be added for Λ = 20.

---

## 3. The arithmetic of the cut

**Observation M89 (verified: part C of the script; the plan in (c) is heuristic).** On the circle t = √V/(6√n), for the statement (ii) of Corollary 88 of v221. Let need(σ) = Vσ/(2m²) − V/36: a remainder C·t^{−C}|e^{A₁/τ}|·e^{−G/t} of g_i is below the level of the sixth roots exactly if G > need(σ). need is positive for 0.056 < σ < 17.94, with the largest value V/4 − V/36 = 0.2255 at σ = 1.

(a) *The term of the cut.* After J = κ/t terms the remainder bound of Theorem 235 (b) of v222 contains Γ(J + ½)(|τ|/R)^J = e^{−G_κ(σ)/t} up to powers of t, with G_κ(σ) = κ·(1 − log(κm/R)). The terms of the series themselves have this size, so the same quantity decides where the contour of the terms can turn.

(b) *One J does not suffice with R = 0.48.* At the end σ = 17.94 the gain must not be negative: κ ≤ eR/m = 0.0726. With this κ, G_κ(1) = 0.1846 < 0.2255: short by 0.0409. One J would suffice from R = 0.586 on; the rectangles of v222 give at most about 0.50.

(c) *Two cuts* (heuristic plan). κ₂ = 0.15 for 0.37 ≤ σ ≤ 5 and κ₁ = 0.07 for 5 ≤ σ ≤ 17.94: the smallest value of G_κ(σ) − need(σ) is 0.0107 on the first range and 0.0013 on the second (at its end; stress test 24a and the check note find 0.0026 there, so 0.0013 is conservative). The terms with κ₁/t ≤ j < κ₂/t, which the second range does not use, are integrated on a contour that turns at σ = 5: there G_κ(5) − need(5) ≥ 0.0107 for all κ between κ₁ and κ₂ (G is concave in κ). The gain γ of the Laplace form has to exceed need(σ)·m = V(σ/(2m) − m/36), at most 0.3953; with γ ≤ 0.40 the factor 0.9(1 + log(R/(0.9γ))) of the estimates is 1.158 > 1. The series C_J(n) with different J: by Lemma P287 (c) of v225 the Bessel term at j = κ/t has at most the exponent min_c [κ(log(κc/R) − 1) + ((V/(2c))² + (Vc/36)²)^{1/2}] (the leading exponential is e^{√(Vn)} = e^{V/(6t)}), which is 0.0583, 0.0496, 0.0273 for κ = 0.07, 0.084 (J = ⌊√n/2⌋), 0.15, against V/18 = 0.0564: the terms from ⌊√n/2⌋ on are below the level, those at 0.07/t are not bounded below it (the bound passes V/18 at κ = 0.0728). So the final series has to be cut at 0.0728/t or later. (Done in v225, Theorem 236, with κ₁ = 0.05, κ₂ = 0.13 and the turn at σ = 5.5.)

---

## 4. Numerics and remarks

| quantity | value | where |
|---|---|---|
| largest cell bound of N₀/(1 + s²), 3 ≤ s ≤ 20 | 0.026337 (cell at s = 8.164, y = 0.515) | part A |
| largest cell bound of N₁/(1 + s²), 3 ≤ s ≤ 20 | 0.010389 | part A |
| largest value of N₀/(1 + s²) | 0.026324 at s = 8.165, y = 0.5165 | part B |
| largest value of N₁/(1 + s²) | 0.010580 at s = 22.9, y = 1.397 | part B |
| outside the grid | N₀ ≤ −0.0847 and N₁ ≤ −0.1225 for s ≤ 3; 0.02618 and 0.02537 for s ≥ 20; N₀ ≤ −0.096 for y ≤ 0.005 | part B |
| one J: κ at the end, the gain at σ = 1, the need | 0.0726, 0.1846, 0.2255; R needed 0.586 | part C |
| two cuts: smallest margins | 0.0107 (κ₂ = 0.15, σ ≤ 5), 0.0013 (κ₁ = 0.07, σ ≥ 5), 0.0107 (the terms between, at σ = 5) | part C |

1. **Why the constant matters.** On the circle of v218 (t = √V/(4√n)) the level was V/8 − V/16 = 0.0634 above e^{nt}, and 0.035 was enough. At the level of the sixth roots the room is V/36 = 0.0282, and 0.035 is not; the true value 0.02632 is below it, with little room, and the lemma had to be proved close to it.

2. **What v218 did with one cut, and why σ = 8 was its end.** There κ = √V/8 = 0.126 and R = 0.385, so the terms of the series stop decreasing at m = eR/κ = 8.3. The far part of the arc was bounded by the size of the leading exponential alone, which is possible at that level and not at this one.

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| one cut J for the arc at q = −1 on the circle t = √V/(6√n), R = 0.48 | κ ≤ 0.0726 from the end σ = 17.94; then the gain at σ = 1 is 0.1846 against the need 0.2255 | two cuts (Observation M89 (c)); or R ≥ 0.586, out of reach of the rectangles |
| the constant 0.035 of Lemma P266 of v217 at this level | V/36 + 0.035 = 0.0632 > V/18 = 0.0564 | Lemma P283 |
| the three bounds of the proof of Lemma P266 as they are | divided by 1 + s² they reach 0.0294 (v217), above V/36 | the two exact functions N₀, N₁ on a grid, with concavity in y |

4. **For the second instance.** The formulas N₀ and N₁ (from the proof of Lemma P266 of v217); the cell bound (concavity in y, monotony in s); the three pieces outside the grid. In Observation M89: that the size of the terms is the same quantity as the term of the cut in the remainder.

---

## 5. Open

1. **The Laplace form of g_i in the direction of τ at the level of the sixth roots**: gain above V(σ/(2m) − m/36), on about 0.37 ≤ σ ≤ 18, with a new contour in the rectangle G′ of v222. This is the one remaining piece of statement (ii) of Corollary 88 of v221, apart from the circle method with two cuts. (Done in v225.)
2. **A check of v216 and v218** by the second instance, before that proof is built on the pattern of v218.

---

## Scripts

`psi_star/v223/side.py` with `run_log.txt` (4 checks, 10 seconds; python-flint, numpy, mpmath), `psi_star/v223/README.md`.
