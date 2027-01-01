module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The algebra of v292 §4 (the two forms of `Ψ`)

A purely algebraic lemma: from Lemma P417 (a) of v292 with `ℬ = Q^{3/8}(Q; Q)_∞`, the
kernel integrals `J(1/b)`, `J(b + 1/b)` written with `M = J₀Θ^{AB}(4x) + c₀𝒮Θ^{AB}(−1/x)`, the
`S`-law of the Rogers–Ramanujan pair, the two `η`-identities and `C(1)`, it derives
`𝔡(Q) = −√2·e^{πi/4}·x^{−1/2}·P^{3/8}·𝔎(P)`. All powers of `Q` and `P` are written as powers of
`w = Q^{1/240}` and `v = P^{1/240}`; the other symbols are atoms (see `N77AL2T342`).
-/

@[expose] public section

open Complex

namespace MockTheta.N77

/-- The algebra of v292 §4. Atoms: `b`, `w = Q^{1/240}`, `v = P^{1/240}`, `s = √2`,
`e = e^{πi/4}`, `y = x^{−1/2}`, `k = 2/√5`, `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`, `G`, `H` at `Q`,
`U₀ = Q^{1/2}T₀`, `U₁ = Q^{1/2}T₁`, `AQ = A(Q²)`, `BQ = B(Q²)`, `PA = A(P)`, `PB = B(P)`,
`G₂ = G(P²)`, `H₂ = H(P²)`, `g′ = g(1/x)`, `h′ = h(1/x)`, `NQ = (−Q; Q)_∞`,
`PP2 = (P²; P²)_∞`, `Lp = L(P)`, the kernel integrals `J₁`, `J₂`, the components `F₀`, `F₁` of
`M`, `r = r₀`, `C = C(1)`, `QQ = (Q; Q)_∞`, `c = c₀(x)`, `iy = (ix)^{−1/2}`. -/
theorem n77_al2_alg {b w v s e y k s1 s2 G H U0 U1 AQ BQ PA PB G2 H2 gp hp NQ PP2 Lp J1 J2 F0 F1
    r C QQ c iy : ℂ} (hb : b ≠ 0) (hw : w ≠ 0) (hNQ : NQ ≠ 0)
    (h417 : w ^ 120 * H * J1 - G * J2 =
      b * (r * (I * w ^ 90 * (-(U0 * H) + G * H + G * U1)) + C * (w ^ 90 * QQ)))
    (hJ1 : s * v ^ 10 * J1 = -(I * b * w ^ 4 * F0))
    (hJ2 : s * v ^ 10 * J2 = -(I * b * w ^ 76 * F1))
    (hF0 : F0 = w ^ 196 * BQ + c * (k * (s2 * (v ^ 2 * PA) - s1 * (v ^ 98 * PB))))
    (hF1 : F1 = w ^ 4 * AQ + c * (k * (s1 * (v ^ 2 * PA) + s2 * (v ^ 98 * PB))))
    (hG : G = w ^ 4 * (k * (s2 * gp + s1 * hp)))
    (hH : w ^ 44 * H = k * (s1 * gp - s2 * hp))
    (hgp : v ^ 8 * gp = G2) (hhp : hp = v ^ 88 * H2)
    (hsin : k ^ 2 * (s1 ^ 2 + s2 ^ 2) = 1)
    (hr : r * (s * v ^ 10 * w ^ 10 * NQ) = 1)
    (hC : C * PP2 = -(v ^ 60 * Lp))
    (hQQ : w ^ 10 * QQ = iy * v ^ 20 * PP2)
    (hc : c * s = e * y) (hiy : iy = -(I * e * y)) (hs : s ^ 2 = 2) :
    (-(U0 * H) + G * H + G * U1) / NQ - G * AQ + w ^ 240 * H * BQ =
      -(s * e * y) * v ^ 90 * (Lp - (H2 * PA + G2 * PB) / 2) := by
  set X := -(U0 * H) + G * H + G * U1 with hX
  set Y := w ^ 240 * H * BQ - G * AQ - c * v ^ 90 * (G2 * PB + H2 * PA) with hY
  have E1 : s * v ^ 10 * (w ^ 120 * H * J1 - G * J2) =
      -(I * b * (w ^ 124 * H * F0 - w ^ 76 * G * F1)) := by
    linear_combination w ^ 120 * H * hJ1 - G * hJ2
  have E2 : w ^ 124 * H * F0 - w ^ 76 * G * F1 = w ^ 80 * Y := by
    rw [hF0, hF1, hY]
    linear_combination (c * k * w ^ 80 * (s2 * (v ^ 2 * PA) - s1 * (v ^ 98 * PB))) * hH -
      (c * k * w ^ 76 * (s1 * (v ^ 2 * PA) + s2 * (v ^ 98 * PB))) * hG -
      (c * w ^ 80 * (gp * v ^ 98 * PB + hp * v ^ 2 * PA)) * hsin -
      (c * w ^ 80 * v ^ 90 * PB) * hgp - (c * w ^ 80 * v ^ 2 * PA) * hhp
  have E4 : X + NQ * Y = -(s * e * y * v ^ 90 * NQ * Lp) := by
    have hne : I * b * w ^ 80 ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero hb) (pow_ne_zero _ hw)
    refine mul_left_cancel₀ hne ?_
    linear_combination (-(s * v ^ 10 * NQ)) * h417 + NQ * E1 - (NQ * I * b) * E2 -
      (I * b * w ^ 80 * X) * hr - (s * v ^ 10 * NQ * b * w ^ 80 * C) * hQQ -
      (s * v ^ 30 * NQ * b * w ^ 80 * iy) * hC + (s * v ^ 90 * NQ * b * w ^ 80 * Lp) * hiy
  have hXd : X / NQ = -Y - s * e * y * v ^ 90 * Lp := by
    rw [div_eq_iff hNQ]
    linear_combination E4
  rw [hXd, hY]
  linear_combination (v ^ 90 * (G2 * PB + H2 * PA)) * ((s / 2) * hc - (c / 2) * hs)

end MockTheta.N77
