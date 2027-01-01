module

public import MockTheta.N71CV
import Mathlib.Tactic

/-!
# v285 Corollary 154: the numerical constants

The constants of the proof of Corollary 154 (no tag; the corollary itself needs Theorem 329):
`dist(2π²/V, ℤ) > 0.44` (with `2π²/V − 19 ∈ (0.44, 0.56)`), the amplitude
`a₊² + a₋² = √2` for `a_± = (3(2 ± √3))^{−1/4}` (so `(a₊² + a₋²)^{1/2} = 2^{1/4}`),
`Δ_g = 2κ_g/√V` and `−0.23317 < Δ_g < −0.23315`, `−0.11745 < κ_g < −0.11744`.
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71

/-- `κ_g = 17√(3V)/432 − 3/(16√V)`. -/
def n77_ab2_kappa : ℝ := 17 * √(3 * V210.Vcl) / 432 - 3 / (16 * √V210.Vcl)

/-- `Δ_g = 17√3/216 − 3/(8V)`. -/
def n77_ab2_Delta : ℝ := 17 * √3 / 216 - 3 / (8 * V210.Vcl)

lemma n77_ab2_V_pos : 0 < V210.Vcl := lt_of_lt_of_le (by norm_num) n71_c_V_bounds.1

/-- `19.44 < 2π²/V < 19.56`, hence every integer is at distance `> 0.44` from `2π²/V`. -/
theorem n77_ab2_two_pi_sq_div_V :
    19.44 < 2 * π ^ 2 / V210.Vcl ∧ 2 * π ^ 2 / V210.Vcl < 19.56 ∧
      ∀ n : ℤ, 0.44 < |2 * π ^ 2 / V210.Vcl - n| := by
  obtain ⟨h1, h2⟩ := n71_c_V_bounds
  have hV := n77_ab2_V_pos
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have a1 : 19.44 < 2 * π ^ 2 / V210.Vcl := by
    rw [lt_div_iff₀ hV]; nlinarith
  have a2 : 2 * π ^ 2 / V210.Vcl < 19.56 := by
    rw [div_lt_iff₀ hV]; nlinarith
  refine ⟨a1, a2, fun n ↦ ?_⟩
  rcases le_or_gt n 19 with hn | hn
  · have : (n : ℝ) ≤ 19 := by exact_mod_cast hn
    rw [abs_of_pos (by linarith)]; linarith
  · have : (20 : ℝ) ≤ n := by exact_mod_cast (show (20 : ℤ) ≤ n by omega)
    rw [abs_of_neg (by linarith)]; linarith

/-- `(3(2 + √3))^{−1/2} + (3(2 − √3))^{−1/2} = √2`, i.e. `a₊² + a₋² = √2`. -/
theorem n77_ab2_amp :
    ((3 * (2 + √3)) ^ (-(1 / 4 : ℝ))) ^ 2 + ((3 * (2 - √3)) ^ (-(1 / 4 : ℝ))) ^ 2 = √2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3l : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp : 0 < 3 * (2 + √3) := by positivity
  have hm : 0 < 3 * (2 - √3) := by nlinarith
  have hsq : ∀ x : ℝ, 0 < x → (x ^ (-(1 / 4 : ℝ))) ^ 2 = (√x)⁻¹ := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]
    norm_num
  rw [hsq _ hp, hsq _ hm]
  -- `√(3(2+√3))·√(3(2−√3)) = 3` and `(√a + √b)² = a + b + 6 = 18`
  have hprod : √(3 * (2 + √3)) * √(3 * (2 - √3)) = 3 := by
    rw [← Real.sqrt_mul hp.le]
    rw [show 3 * (2 + √3) * (3 * (2 - √3)) = 3 ^ 2 by nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have ha := Real.sq_sqrt hp.le
  have hb := Real.sq_sqrt hm.le
  have hA : 0 < √(3 * (2 + √3)) := Real.sqrt_pos.2 hp
  have hB : 0 < √(3 * (2 - √3)) := Real.sqrt_pos.2 hm
  have hsum : √(3 * (2 + √3)) + √(3 * (2 - √3)) = 3 * √2 := by
    have h2 : (3 * √2) ^ 2 = 18 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs : (√(3 * (2 + √3)) + √(3 * (2 - √3))) ^ 2 = 18 := by nlinarith
    have hpos : 0 ≤ 3 * √2 := by positivity
    nlinarith [sq_nonneg (√(3 * (2 + √3)) + √(3 * (2 - √3)) - 3 * √2),
      sq_nonneg (√(3 * (2 + √3)) + √(3 * (2 - √3)) + 3 * √2)]
  rw [inv_add_inv hA.ne' hB.ne', hsum, hprod]
  ring

/-- `Δ_g = 2κ_g/√V`. -/
theorem n77_ab2_Delta_eq : n77_ab2_Delta = 2 * n77_ab2_kappa / √V210.Vcl := by
  have hV := n77_ab2_V_pos
  have hs : 0 < √V210.Vcl := Real.sqrt_pos.2 hV
  have hsq := Real.sq_sqrt hV.le
  rw [n77_ab2_Delta, n77_ab2_kappa, Real.sqrt_mul (by norm_num)]
  field_simp
  rw [hsq]
  ring

/-- `−0.23317 < Δ_g < −0.23315`. -/
theorem n77_ab2_Delta_bounds : -0.23317 < n77_ab2_Delta ∧ n77_ab2_Delta < -0.23315 := by
  obtain ⟨h1, h2⟩ := n71_c_V_bounds
  have hV := n77_ab2_V_pos
  have hs3 : 1.7320508 < √3 ∧ √3 < 1.7320509 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e1 : 0.3694793 < 3 / (8 * V210.Vcl) ∧ 3 / (8 * V210.Vcl) < 0.3694795 := by
    constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [n77_ab2_Delta]
  constructor <;> nlinarith

end MockTheta.N77
