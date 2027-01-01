module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The algebra of v293 §4 (Theorem 344 (ii), (iii))

Purely algebraic lemmas. All powers of `Q` and `P` are powers of `w = Q^{1/240}` and
`v = P^{1/240}`; the other symbols are atoms (see `N77AL4T344`).

* `n77_al4_alg`: from Corollary 162 (b) at `a₁ = 1`, `c₀ = −x/2`, the kernel integrals written
  with `P = ½[Θ̂ − c𝒮Θ̂(−1/x)]`, the `S`-law of the Rogers–Ramanujan pair, Theorem 344 (i),
  the `η`-identities and Theorem 342 at `q = −P`, it derives the first equality of (iii) at
  `h = Q^{1/2}`: `(−Q; Q)_∞(h; Q)_∞[G H + h G U₁ − H U₀] = ½[H A(−h) + G B(−h)]`.
* `n77_al4_alg2`: conversely, from Corollary 162 (b) and (iii), the relation (ii).
-/

@[expose] public section

open Complex

namespace MockTheta.N77

/-- The algebra of v293 §4 for (iii). Atoms: `b`, `w`, `v`, `h = Q^{1/2}`, `k = 2/√5`,
`s₁ = sin(π/5)`, `s₂ = sin(2π/5)`, `G`, `H` at `Q`, `U₀`, `U₁`, `Ah = A(−h)`, `Bh = B(−h)`,
`AP = A(−P)`, `BP = B(−P)`, `G₂ = G(P²)`, `H₂ = H(P²)`, `g′`, `h′` (the Rogers–Ramanujan
functions at `1/x`), `X = (−Q; Q)_∞(h; Q)_∞`, `D = (−P; P²)_∞`, `LP = L(−P)`, the kernel
integrals `J₁`, `J₂`, the components `P₀`, `P₁` of the period integral, `rA = r̂₀𝒜`,
`C = C_{−1}(1)`, `QQ = (Q; Q)_∞`, `PP2 = (P²; P²)_∞`, `c = c(x)`, `iy = (ix)^{−1/2}`. -/
theorem n77_al4_alg {b w v h k s1 s2 G H U0 U1 Ah Bh AP BP G2 H2 gp hp X D LP J1 J2 P0 P1 rA
    C QQ PP2 c iy : ℂ} (hb : b ≠ 0) (hw : w ≠ 0) (hD0 : D ≠ 0) (hh : h = w ^ 120)
    (hcor : h * H * J1 - G * J2 = b * (rA + C * (w ^ 90 * QQ)))
    (hrA : rA * D = -(I * h * (G * H + h * G * U1 - H * U0)))
    (hJ1 : I * v ^ 10 * J1 = b * w ^ 4 * P0)
    (hJ2 : I * v ^ 10 * J2 = b * w ^ 76 * P1)
    (hP0 : 2 * P0 = w * Ah - c * (k * (s2 * (v ^ 2 * AP) - s1 * (v ^ 98 * BP))))
    (hP1 : 2 * P1 = -(w ^ 49 * Bh) - c * (k * (s1 * (v ^ 2 * AP) + s2 * (v ^ 98 * BP))))
    (hG : G = w ^ 4 * (k * (s2 * gp + s1 * hp)))
    (hH : w ^ 44 * H = k * (s1 * gp - s2 * hp))
    (hgp : v ^ 8 * gp = G2) (hhp : hp = v ^ 88 * H2)
    (hsin : k ^ 2 * (s1 ^ 2 + s2 ^ 2) = 1)
    (hDX : D * X * w ^ 5 = v ^ 10)
    (hC : C * PP2 = v ^ 60 * LP)
    (hQQ : w ^ 10 * QQ = iy * v ^ 20 * PP2)
    (hiy : iy = -(I * c))
    (hL : (H2 * AP + G2 * BP) / 2 = LP) :
    X * (G * H + h * G * U1 - H * U0) = (H * Ah + G * Bh) / 2 := by
  subst hh
  set Y := G * H + w ^ 120 * G * U1 - H * U0 with hY
  set Z := w ^ 124 * H * P0 - w ^ 76 * G * P1 with hZ
  have E1 : I * v ^ 10 * (w ^ 120 * H * J1 - G * J2) = b * Z := by
    rw [hZ]; linear_combination (w ^ 120 * H) * hJ1 - G * hJ2
  have E2 : 2 * Z = w ^ 125 * (H * Ah + G * Bh) + 2 * c * w ^ 80 * v ^ 90 * LP := by
    rw [hZ]
    linear_combination (w ^ 124 * H) * hP0 - (w ^ 76 * G) * hP1 -
      (c * k * w ^ 80 * (s2 * (v ^ 2 * AP) - s1 * (v ^ 98 * BP))) * hH +
      (c * k * w ^ 76 * (s1 * (v ^ 2 * AP) + s2 * (v ^ 98 * BP))) * hG +
      (c * w ^ 80 * (gp * (v ^ 98 * BP) + hp * (v ^ 2 * AP))) * hsin +
      (c * w ^ 80 * v ^ 90 * BP) * hgp + (c * w ^ 80 * v ^ 2 * AP) * hhp +
      (2 * c * w ^ 80 * v ^ 90) * hL
  have hZ' : I * v ^ 10 * (rA + C * (w ^ 90 * QQ)) = Z := by
    refine mul_left_cancel₀ hb ?_
    linear_combination E1 - (I * v ^ 10) * hcor
  have hK : I * v ^ 10 * (C * (w ^ 90 * QQ)) = c * w ^ 80 * v ^ 90 * LP := by
    linear_combination (I * v ^ 10 * C * w ^ 80) * hQQ + (I * v ^ 30 * w ^ 80 * iy) * hC +
      (I * v ^ 90 * w ^ 80 * LP) * hiy - (c * v ^ 90 * w ^ 80 * LP) * Complex.I_sq
  have hA2 : I * v ^ 10 * rA = w ^ 125 * ((H * Ah + G * Bh) / 2) := by
    linear_combination hZ' - hK + E2 / 2
  have hne : D * w ^ 125 ≠ 0 := mul_ne_zero hD0 (pow_ne_zero _ hw)
  refine mul_left_cancel₀ hne ?_
  linear_combination (w ^ 120 * Y) * hDX + D * hA2 - (I * v ^ 10) * hrA +
    (v ^ 10 * w ^ 120 * Y) * Complex.I_sq

/-- The algebra of v293 §4 for (ii). Atoms as in `n77_al4_alg`; `R = ½[H A(−h) + G B(−h)]`,
`vn = P^{−1/24}`, `lx = λ(x)`, `lP = λ(−1/x)`. -/
theorem n77_al4_alg2 {b w v h G H U0 U1 X D R LP J1 J2 rA C QQ PP2 c iy vn lx lP : ℂ}
    (hb : b ≠ 0) (hh : h = w ^ 120)
    (hcor : h * H * J1 - G * J2 = b * (rA + C * (w ^ 90 * QQ)))
    (hrA : rA * D = -(I * h * (G * H + h * G * U1 - H * U0)))
    (hXY : X * (G * H + h * G * U1 - H * U0) = R)
    (hDX : D * X * w ^ 5 = v ^ 10) (hvn : vn * v ^ 10 = 1)
    (hlx : lx = w ^ 45 * R) (hlP : lP = v ^ 90 * LP)
    (hC : C * PP2 = v ^ 60 * LP)
    (hQQ : w ^ 10 * QQ = iy * v ^ 20 * PP2)
    (hiy : iy = -(I * c)) :
    (h * H * J1 - G * J2) / b = -I * vn * w ^ 80 * (lx + c * lP) ∧
      C * (w ^ 90 * QQ) = -I * vn * w ^ 80 * (c * lP) := by
  subst hh hlx hlP
  have h2 : C * (w ^ 90 * QQ) = -I * vn * w ^ 80 * (c * (v ^ 90 * LP)) := by
    linear_combination (w ^ 80 * C) * hQQ + (w ^ 80 * iy * v ^ 20) * hC +
      (w ^ 80 * v ^ 80 * LP) * hiy + (I * c * w ^ 80 * v ^ 80 * LP) * hvn
  have hr : rA = -I * vn * w ^ 125 * R := by
    linear_combination (-rA) * hvn - vn * rA * hDX + vn * X * w ^ 5 * hrA -
      (vn * I * w ^ 125) * hXY
  refine ⟨?_, h2⟩
  rw [hcor, mul_div_cancel_left₀ _ hb, h2, hr]
  ring

end MockTheta.N77
