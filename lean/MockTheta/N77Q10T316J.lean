module

public import MockTheta.N77Q10J
import Mathlib.Tactic

/-!
# v280 Theorem 316 (2) on the patches `J-1`–`J-6`
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- **v280 Theorem 316 (2) on the patches `J-1`–`J-6`**: on each patch (`J-1`: `a ∈ [0.05, 0.12]`,
directions `[−169°, −138°]`; `J-2`: `[0.10, 0.22]`, `[−167°, −102°]`; `J-3`: `[0.20, 0.40]`,
`[−164°, −66°]`; `J-4`: `[0.35, 0.68]`, `[−156°, −42°]`; `J-5`: `[0.64, 0.88]`,
`[−128°, −26°]`; `J-6`: `[0.85, 1]`, `[−84°, −18°]`) there are uniform `A, σ, R > 0` such that
for every `a` the Borel transform `B` of `Σ c_k(z)tᵏ` (`z = e^{2πia}`) continues holomorphically
to the strips of width `1/σ` around the rays of the direction interval, with the exponential bound
of Nevanlinna–Sokal on narrower strips, `F(a; t) = 𝒮_{θ₀}[B](t)` on `C_R(θ₀)` for every direction
`θ₀` of the interval, and `iPe^{−πia}J(a/b) = 𝒮_{θ₀}[B](t)` at real `0 < 2πx < R cos(θ₀ + 90°)`.
Scope: `F(a; ·) = n77_q10_Fp` (the integral over a straight block of the patch, uniquely the
continuation of `iPe^{−πia}J(a/b)` from the real axis by `n77_q10_T307FJ1` etc.); the Schwarz
reflection at `a = 1` and the patches `JI-1`–`JI-4` (one-bend contours) are not covered here.
[formalises: v280 Theorem 316 (2 on the patches J-1 to J-6)] -/
theorem n77_q10_thm316_two_J :
    n77_q10_T308F n77_q10_bJ1 {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-169)) (n77_m9_deg (-138)) ∧
    n77_q10_T308F n77_q10_bJ2 {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-167)) (n77_m9_deg (-102)) ∧
    n77_q10_T308F n77_q10_bJ3 {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-164)) (n77_m9_deg (-66)) ∧
    n77_q10_T308F n77_q10_bJ4 {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-156)) (n77_m9_deg (-42)) ∧
    n77_q10_T308F n77_q10_bJ5 {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-128)) (n77_m9_deg (-26)) ∧
    n77_q10_T308F n77_q10_bJ6 {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-84)) (n77_m9_deg (-18)) :=
  ⟨n77_q10_T308FJ1, n77_q10_T308FJ2, n77_q10_T308FJ3, n77_q10_T308FJ4, n77_q10_T308FJ5,
    n77_q10_T308FJ6⟩

end MockTheta.N77
