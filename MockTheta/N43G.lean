module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v17 Lemma G and Corollary G: the size of `D_N`

Notation of v17 §1, §2: `g(ζ) = ζ²/(1 + ζ)`, `c₃ = 2e^{−1/2}·sin(½)`, `L = 2 + 1/c₃`,
`D_N(w) = Π_{j=1}^{N} g(e^{−ωⱼ})`, `ωⱼ = w + t(j − ½)`, `c₁ = 0.04`, `ν = ln 2 − L·c₁`.

* `n43_one_add_exp_ge`: `|1 + e^{ω}| ≥ c₃` if `ω` has distance `≥ 1` from all `iπ(2m + 1)`;
* `n43_lemmaG` (Lemma G): `|g(e^{−ω})| ≤ ½·e^{L|ω|}` if the whole segment `[0, ω]` keeps that
  distance. The proof bounds `F(s) = 2g(e^{−sω})`, `F′ = F·ω·(−2 + 1/(1 + e^{sω}))`, by Grönwall's
  inequality in place of the logarithm `h = log(2g(e^{−ω}))` of the text;
* `n43_corG` (Corollary G): `|D_N(w)| ≤ e^{−νN + L·c₁·|s|}`, `|s| = |w|/|t|`, for `w` on a line
  `e^{iα}ℝ` with `|α| ≤ 70°` and `N|t| ≤ c₁`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N43

/-- `g(ζ) = ζ²/(1 + ζ)`. -/
def n43_g (ζ : ℂ) : ℂ := ζ ^ 2 / (1 + ζ)

/-- `c₃ = 2e^{−1/2}·sin(½)`. -/
def n43_c3 : ℝ := 2 * Real.exp (-(1 / 2)) * Real.sin (1 / 2)

/-- `L = 2 + 1/c₃`. -/
def n43_L : ℝ := 2 + 1 / n43_c3

/-- `D_N(w) = Π_{j=1}^{N} g(e^{−ωⱼ})`, `ωⱼ = w + t(j − ½)`. -/
def n43_D (t w : ℂ) (N : ℕ) : ℂ :=
  ∏ j ∈ Finset.range N, n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))

/-! ### The constant `c₃` -/

lemma n43_sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

lemma n43_sin_half_le : Real.sin (1 / 2) ≤ 1 / 2 := (Real.sin_lt (by norm_num)).le

lemma n43_c3_pos : 0 < n43_c3 := by
  unfold n43_c3; have := n43_sin_half_pos; positivity

lemma n43_exp_half_ge : 13 / 8 ≤ Real.exp (1 / 2) := by
  have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num); linarith

lemma n43_c3_sq : n43_c3 ^ 2 = 4 * Real.exp (-1) * Real.sin (1 / 2) ^ 2 := by
  unfold n43_c3
  have : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
  rw [mul_pow, mul_pow, this]; ring

/-- `c₃ ≤ e^{−1/2} ≤ 1 − e^{−1}`. -/
lemma n43_c3_le : n43_c3 ≤ 1 - Real.exp (-1) := by
  have h1 : n43_c3 ≤ Real.exp (-(1 / 2)) := by
    unfold n43_c3; have := n43_sin_half_le; have := Real.exp_pos (-(1 / 2)); nlinarith
  have h2 : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp (-(1 / 2)) ≤ 8 / 13 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [n43_exp_half_ge]
  have h4 := Real.exp_pos (-(1 / 2))
  rw [h2]; nlinarith

/-! ### `|1 − e^η|` -/

lemma n43_norm_sq_one_sub_exp (a b : ℝ) :
    ‖1 - cexp (a + b * I)‖ ^ 2 = (Real.exp a - 1) ^ 2 + 4 * Real.exp a * Real.sin (b / 2) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  have hre : (1 - cexp (a + b * I)).re = 1 - Real.exp a * Real.cos b := by
    simp [Complex.exp_re]
  have him : (1 - cexp (a + b * I)).im = -(Real.exp a * Real.sin b) := by
    simp [Complex.exp_im]
  rw [hre, him]
  have hc : Real.cos b = 1 - 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (b / 2)
    have h2 := Real.cos_two_mul (b / 2)
    rw [show 2 * (b / 2) = b by ring] at h2
    linarith
  have hs := Real.sin_sq_add_cos_sq b
  linear_combination (Real.exp a) ^ 2 * hs - 2 * Real.exp a * hc

/-- `sin(x/2) ≥ x·sin(½)` for `0 ≤ x ≤ 1` (concavity of `sin`). -/
lemma n43_sin_half_mul_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * Real.sin (1 / 2) ≤ Real.sin (x / 2) := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have hpi := Real.pi_gt_three
  have := hc.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, by linarith⟩)
    (show (1 / 2 : ℝ) ∈ Icc 0 π from ⟨by norm_num, by linarith⟩)
    (show 0 ≤ 1 - x by linarith) h0 (by ring : 1 - x + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at this
  rw [show x * (1 / 2) = x / 2 by ring] at this
  linarith

/-- `|1 − e^η| ≥ c₃` for `|η| ≥ 1`, `|Im η| ≤ π`. -/
lemma n43_one_sub_exp_ge {a b : ℝ} (hb : |b| ≤ π) (hη : 1 ≤ ‖(a : ℂ) + b * I‖) :
    n43_c3 ≤ ‖1 - cexp (a + b * I)‖ := by
  have hc3 := n43_c3_pos
  have hc3le := n43_c3_le
  have hnorm : ‖cexp (a + b * I)‖ = Real.exp a := by
    rw [Complex.norm_exp]; simp
  rcases le_or_gt a (-1) with ha | ha
  · -- `a ≤ −1`
    have h1 : 1 - Real.exp a ≤ ‖1 - cexp (a + b * I)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (cexp (a + b * I))
      rwa [norm_one, hnorm] at this
    have h2 : Real.exp a ≤ Real.exp (-1) := Real.exp_le_exp.2 ha
    linarith
  rcases le_or_gt 1 a with ha' | ha'
  · -- `a ≥ 1`
    have h1 : Real.exp a - 1 ≤ ‖1 - cexp (a + b * I)‖ := by
      have := norm_sub_norm_le (cexp (a + b * I)) (1 : ℂ)
      rwa [norm_one, hnorm, norm_sub_rev] at this
    have h2 : Real.exp 1 ≤ Real.exp a := Real.exp_le_exp.2 ha'
    have h3 := Real.exp_one_gt_d9
    have h4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith [Real.exp_pos (-1)]
  -- `|a| < 1`
  have hsq := n43_norm_sq_one_sub_exp a b
  have hea : Real.exp (-1) ≤ Real.exp a := Real.exp_le_exp.2 ha.le
  have hs0 := n43_sin_half_pos
  have hs1 := n43_sin_half_le
  have key : n43_c3 ^ 2 ≤ ‖1 - cexp (a + b * I)‖ ^ 2 := by
    rw [hsq, n43_c3_sq]
    rcases le_or_gt 1 |b| with hb1 | hb1
    · -- `1 ≤ |b| ≤ π`
      have hsb : Real.sin (1 / 2) ≤ |Real.sin (b / 2)| := by
        have e : |Real.sin (b / 2)| = Real.sin (|b| / 2) := by
          rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by
            rw [abs_div, abs_two]; linarith [abs_nonneg b, Real.pi_gt_three]), abs_div, abs_two]
        rw [e]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
          (by linarith) (by linarith)
      have : Real.sin (1 / 2) ^ 2 ≤ Real.sin (b / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (b / 2))]; exact pow_le_pow_left₀ hs0.le hsb 2
      nlinarith [sq_nonneg (Real.exp a - 1), Real.exp_pos (-1)]
    · -- `|b| < 1`, hence `a² + b² ≥ 1`
      have hab : 1 ≤ a ^ 2 + b ^ 2 := by
        have h := hη
        rw [← Real.sqrt_one, Complex.norm_def, normSq_apply] at h
        have := Real.sqrt_le_sqrt_iff' (by norm_num : (0 : ℝ) < 1) |>.1 h
        simpa [sq] using this
      have hsb : |b| * Real.sin (1 / 2) ≤ |Real.sin (b / 2)| := by
        have e : |Real.sin (b / 2)| = Real.sin (|b| / 2) := by
          rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by
            rw [abs_div, abs_two]; linarith [abs_nonneg b, Real.pi_gt_three]), abs_div, abs_two]
        rw [e]; exact n43_sin_half_mul_ge (abs_nonneg b) hb1.le
      have hsb2 : b ^ 2 * Real.sin (1 / 2) ^ 2 ≤ Real.sin (b / 2) ^ 2 := by
        rw [← sq_abs b, ← sq_abs (Real.sin (b / 2)), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hsb 2
      -- `(e^a − 1)² ≥ e^a·a²`
      have hsinh : (Real.exp a - 1) ^ 2 = Real.exp a * (2 * Real.sinh (a / 2)) ^ 2 := by
        rw [Real.sinh_eq]
        have e1 : Real.exp a = Real.exp (a / 2) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have e2 : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [e1]
        linear_combination (2 * Real.exp (a / 2) ^ 2 -
          (Real.exp (a / 2) * Real.exp (-(a / 2)) + 1)) * e2
      have hsh : a ^ 2 ≤ (2 * Real.sinh (a / 2)) ^ 2 := by
        have h1 : |a / 2| ≤ |Real.sinh (a / 2)| := by
          rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
        have h2 : |a| ≤ |2 * Real.sinh (a / 2)| := by
          rw [abs_mul, abs_two]; rw [abs_div, abs_two] at h1; linarith
        rw [← sq_abs a, ← sq_abs (2 * Real.sinh (a / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hea0 := Real.exp_pos a
      have h4s : 4 * Real.sin (1 / 2) ^ 2 ≤ 1 := by nlinarith
      have k1 : Real.exp a * a ^ 2 ≤ (Real.exp a - 1) ^ 2 := by
        rw [hsinh]; exact mul_le_mul_of_nonneg_left hsh hea0.le
      have k2 : 4 * Real.exp a * (b ^ 2 * Real.sin (1 / 2) ^ 2) ≤
          4 * Real.exp a * Real.sin (b / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsb2 (by positivity)
      have k3 : 4 * Real.sin (1 / 2) ^ 2 * a ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
      have k4 : 4 * Real.sin (1 / 2) ^ 2 ≤ 4 * Real.sin (1 / 2) ^ 2 * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (Real.sin (1 / 2))]
      have k5 : 4 * Real.exp (-1) * Real.sin (1 / 2) ^ 2 ≤
          4 * Real.exp a * Real.sin (1 / 2) ^ 2 := by
        have := sq_nonneg (Real.sin (1 / 2)); nlinarith
      calc 4 * Real.exp (-1) * Real.sin (1 / 2) ^ 2
          ≤ Real.exp a * (4 * Real.sin (1 / 2) ^ 2 * (a ^ 2 + b ^ 2)) := by nlinarith
        _ = Real.exp a * (4 * Real.sin (1 / 2) ^ 2 * a ^ 2) +
            4 * Real.exp a * (b ^ 2 * Real.sin (1 / 2) ^ 2) := by ring
        _ ≤ Real.exp a * a ^ 2 + 4 * Real.exp a * (b ^ 2 * Real.sin (1 / 2) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left k3 hea0.le]
        _ ≤ _ := by linarith
  exact (pow_le_pow_iff_left₀ hc3.le (norm_nonneg _) two_ne_zero).1 key

/-- **`|1 + e^{ω}| ≥ c₃`** if `ω` has distance `≥ 1` from every `iπ(2m + 1)`. -/
theorem n43_one_add_exp_ge {ω : ℂ} (h : ∀ m : ℤ, 1 ≤ ‖ω - I * π * (2 * m + 1)‖) :
    n43_c3 ≤ ‖1 + cexp ω‖ := by
  have hpi := Real.pi_pos
  set m : ℤ := ⌊ω.im / (2 * π)⌋
  have hm1 : (m : ℝ) ≤ ω.im / (2 * π) := Int.floor_le _
  have hm2 : ω.im / (2 * π) < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hm1
  rw [div_lt_iff₀ (by positivity)] at hm2
  set b : ℝ := ω.im - π * (2 * m + 1)
  have hb : |b| ≤ π := abs_le.2 ⟨by simp only [b]; nlinarith, by simp only [b]; nlinarith⟩
  have hω : ω = ((ω.re : ℝ) + b * I) + I * π * (2 * m + 1) := by
    apply Complex.ext <;> simp [b]
  have he : cexp (I * π * (2 * m + 1)) = -1 := by
    have : I * π * (2 * m + 1) = ((m : ℂ) * (2 * π * I)) + π * I := by ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring
  have e1 : 1 + cexp ω = 1 - cexp ((ω.re : ℝ) + b * I) := by
    rw [show cexp ω = cexp ((ω.re : ℝ) + b * I) * cexp (I * π * (2 * m + 1)) by
      rw [← Complex.exp_add, ← hω], he]
    ring
  rw [e1]
  refine n43_one_sub_exp_ge hb ?_
  have hη : ω - I * π * (2 * m + 1) = (ω.re : ℂ) + b * I := by linear_combination hω
  have := h m
  rwa [hη] at this

/-! ### Lemma G -/

/-- `F(s) = 2g(e^{−sω})`. -/
def n43_F (ω : ℂ) (s : ℝ) : ℂ := 2 * n43_g (cexp (-(s * ω)))

lemma n43_one_add_exp_neg_ne {u : ℂ} (h : 1 + cexp u ≠ 0) : 1 + cexp (-u) ≠ 0 := by
  intro h'
  apply h
  have : cexp u * (1 + cexp (-u)) = 1 + cexp u := by
    rw [mul_add, ← Complex.exp_add]; simp; ring
  rw [← this, h', mul_zero]

lemma n43_hasDerivAt_F (ω : ℂ) (s : ℝ) (h : 1 + cexp (s * ω) ≠ 0) :
    HasDerivAt (n43_F ω) (n43_F ω s * (ω * (-2 + 1 / (1 + cexp (s * ω))))) s := by
  have hne := n43_one_add_exp_neg_ne h
  have h1 : HasDerivAt (fun r : ℝ ↦ -((r : ℂ) * ω)) (-ω) s := by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const ω).fun_neg
    convert this using 1 <;> simp
  have hE : HasDerivAt (fun r : ℝ ↦ cexp (-((r : ℂ) * ω))) (cexp (-(s * ω)) * -ω) s := h1.cexp
  have hq := (((hE.fun_pow 2).fun_div (hE.const_add 1) hne).const_mul (2 : ℂ))
  have e1 : cexp (-(s * ω)) * cexp (s * ω) = 1 := by rw [← Complex.exp_add]; simp
  have hu : 1 / (1 + cexp (s * ω)) = cexp (-(s * ω)) / (1 + cexp (-(s * ω))) := by
    rw [div_eq_div_iff h hne]; linear_combination -e1
  convert hq using 1
  · rfl
  · unfold n43_F n43_g
    rw [hu]
    field_simp
    ring

/-- **Lemma G** of v17: if every point of the segment `[0, ω]` has distance `≥ 1` from all
points `iπ(2m + 1)`, then `|g(e^{−ω})| ≤ ½·e^{L|ω|}`, `g(ζ) = ζ²/(1 + ζ)`,
`L = 2 + 1/c₃`, `c₃ = 2e^{−1/2}·sin(½)`.

Scope: as stated. The proof replaces `h = log(2g(e^{−ω}))` by Grönwall's inequality for
`F(s) = 2g(e^{−sω})`, `|F′| ≤ L|ω|·|F|`; the lower bound `|1 + e^{ω′}| ≥ c₃` is
`n43_one_add_exp_ge`.
[formalises: v17 Lemma G] -/
theorem n43_lemmaG {ω : ℂ} (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, 1 ≤ ‖s * ω - I * π * (2 * m + 1)‖) :
    ‖n43_g (cexp (-ω))‖ ≤ 1 / 2 * Real.exp (n43_L * ‖ω‖) := by
  have hc3 := n43_c3_pos
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, n43_c3 ≤ ‖1 + cexp (s * ω)‖ := fun s hs ↦
    n43_one_add_exp_ge (h s hs)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, 1 + cexp (s * ω) ≠ 0 := fun s hs h0 ↦ by
    have := hlow s hs; rw [h0, norm_zero] at this; linarith
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (n43_F ω)
      (n43_F ω s * (ω * (-2 + 1 / (1 + cexp (s * ω))))) s := fun s hs ↦
    n43_hasDerivAt_F ω s (hne s hs)
  have hcont : ContinuousOn (n43_F ω) (Icc 0 1) := fun s hs ↦
    (hder s hs).continuousAt.continuousWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖n43_F ω s * (ω * (-2 + 1 / (1 + cexp (s * ω))))‖ ≤ n43_L * ‖ω‖ * ‖n43_F ω s‖ + 0 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have h1 : ‖-2 + 1 / (1 + cexp (s * ω))‖ ≤ n43_L := by
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
      rw [h2, norm_div, norm_one, n43_L]
      have : 1 / ‖1 + cexp (s * ω)‖ ≤ 1 / n43_c3 :=
        one_div_le_one_div_of_le hc3 (hlow s hs')
      linarith
    rw [add_zero, norm_mul, norm_mul]
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg ω)
    nlinarith [norm_nonneg (n43_F ω s)]
  have hF0 : ‖n43_F ω 0‖ ≤ 1 := by
    unfold n43_F n43_g; norm_num
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s hs ↦ (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hF0 hbound 1
    ⟨by norm_num, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, one_mul, mul_one] at hG
  have e : n43_F ω 1 = 2 * n43_g (cexp (-ω)) := by unfold n43_F; simp
  rw [e, norm_mul] at hG
  norm_num at hG
  linarith

/-! ### Corollary G -/

/-- `π·cos 70° ≥ 1.04`. -/
lemma n43_pi_cos70 : 26 / 25 ≤ π * Real.cos (7 * π / 18) := by
  have e : Real.cos (7 * π / 18) = Real.sin (π / 9) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  rw [e]
  have h1 := Real.sin_gt_sub_cube (x := π / 9) (by positivity)
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  nlinarith [sq_nonneg (π / 9), mul_pos (by positivity : (0 : ℝ) < π / 9)
    (by positivity : (0 : ℝ) < (π / 9) ^ 2)]

/-- The points `iπ(2m + 1)` have distance `≥ π·cos α` from the line `e^{iα}ℝ`. -/
lemma n43_dist_line {α ρ : ℝ} (m : ℤ) (z : ℂ) :
    π * |Real.cos α| - ‖z‖ ≤ ‖(ρ : ℂ) * cexp (α * I) + z - I * π * (2 * m + 1)‖ := by
  have hu : ‖cexp (-(α * I))‖ = 1 := by
    rw [show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  set v := (ρ : ℂ) * cexp (α * I) + z - I * π * (2 * m + 1)
  have e : cexp (-(α * I)) * v = ρ + cexp (-(α * I)) * z -
      cexp (-(α * I)) * (I * π * (2 * m + 1)) := by
    simp only [v]
    have : cexp (-(α * I)) * cexp (α * I) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (ρ : ℂ) * this
  have him : (cexp (-(α * I)) * (I * π * (2 * m + 1))).im = π * (2 * m + 1) * Real.cos α := by
    rw [show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [mul_re, mul_im, ← ofReal_cos, ← ofReal_sin]
    ring
  have h1 : |(cexp (-(α * I)) * v).im| ≤ ‖v‖ := by
    refine (abs_im_le_norm _).trans ?_; rw [norm_mul, hu, one_mul]
  have h2 : |(cexp (-(α * I)) * z).im| ≤ ‖z‖ := by
    refine (abs_im_le_norm _).trans ?_; rw [norm_mul, hu, one_mul]
  rw [e, sub_im, add_im, ofReal_im, zero_add, him] at h1
  have hm : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  have h3 : π * |Real.cos α| ≤ |π * (2 * m + 1) * Real.cos α| := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hm (abs_nonneg (Real.cos α))
    nlinarith [Real.pi_pos]
  have h4 := abs_sub_abs_le_abs_sub (π * (2 * m + 1) * Real.cos α) (cexp (-(α * I)) * z).im
  rw [abs_sub_comm] at h1
  linarith

/-- **Corollary G** of v17: let `c₁ = 0.04`, `ν = ln 2 − L·c₁`, `N·|t| ≤ c₁`, and `w = ρe^{iα}`
on a line with `|α| ≤ 70°`. Then `|D_N(w)| ≤ e^{−νN + L·c₁·|s|}` with `|s| = |w|/|t|`
(`w = i·t·s`).

Scope: `t ≠ 0` arbitrary with `N|t| ≤ c₁` (the text has `t ∈ 𝕊`, which is only used through
`α ∈ [−70°, 40°]` for the contour `Γ`); `w` any point of a line `e^{iα}ℝ` with `|α| ≤ 70°` (both
halves of `Γ`). `D_N(w) = Π_{j=1}^{N} g(e^{−ωⱼ})`, `ωⱼ = w + t(j − ½)`.
[formalises: v17 Corollary G] -/
theorem n43_corG {t : ℂ} (ht : t ≠ 0) {N : ℕ} (hN : N * ‖t‖ ≤ 1 / 25) {α ρ : ℝ}
    (hα : |α| ≤ 7 * π / 18) :
    ‖n43_D t (ρ * cexp (α * I)) N‖ ≤
      Real.exp (-((Real.log 2 - n43_L * (1 / 25)) * N) +
        n43_L * (1 / 25) * (‖(ρ : ℂ) * cexp (α * I)‖ / ‖t‖)) := by
  set w : ℂ := ρ * cexp (α * I)
  have hL : 0 ≤ n43_L := by unfold n43_L; have := n43_c3_pos; positivity
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hcos : Real.cos (7 * π / 18) ≤ |Real.cos α| := by
    rw [← Real.cos_abs α, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by
      linarith [abs_nonneg α, Real.pi_pos], by linarith [Real.pi_pos]⟩)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith [Real.pi_pos]) hα
  have hdist : 26 / 25 ≤ π * |Real.cos α| :=
    n43_pi_cos70.trans (mul_le_mul_of_nonneg_left hcos Real.pi_pos.le)
  -- each factor
  have hfac : ∀ j ∈ Finset.range N,
      ‖n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))‖ ≤
        1 / 2 * Real.exp (n43_L * (‖w‖ + 1 / 25)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : ‖t * ((j : ℂ) + 1 - 1 / 2)‖ ≤ 1 / 25 := by
      rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_of_nonneg (by positivity)]
      have : (j : ℝ) + 1 / 2 ≤ N := by
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
        linarith
      nlinarith
    refine (n43_lemmaG fun s hs m ↦ ?_).trans ?_
    · have e : (s : ℂ) * (w + t * ((j : ℂ) + 1 - 1 / 2)) =
          ((s * ρ : ℝ) : ℂ) * cexp (α * I) + s * (t * ((j : ℂ) + 1 - 1 / 2)) := by
        simp only [w]; push_cast; ring
      rw [e]
      have hz : ‖(s : ℂ) * (t * ((j : ℂ) + 1 - 1 / 2))‖ ≤ 1 / 25 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg (t * ((j : ℂ) + 1 - 1 / 2))]
      have := n43_dist_line (α := α) (ρ := s * ρ) m ((s : ℂ) * (t * ((j : ℂ) + 1 - 1 / 2)))
      linarith
    · gcongr
      exact (norm_add_le _ _).trans (by linarith)
  have hprod : ‖n43_D t w N‖ ≤ (1 / 2 * Real.exp (n43_L * (‖w‖ + 1 / 25))) ^ N := by
    unfold n43_D
    rw [norm_prod]
    calc _ ≤ ∏ _j ∈ Finset.range N, 1 / 2 * Real.exp (n43_L * (‖w‖ + 1 / 25)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have e2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e : (1 / 2 * Real.exp (n43_L * (‖w‖ + 1 / 25))) ^ N =
      Real.exp (-(Real.log 2) * N + N * (n43_L * (‖w‖ + 1 / 25))) := by
    rw [e2, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  rw [e] at hprod
  refine hprod.trans (Real.exp_le_exp.2 ?_)
  have hNw : N * ‖w‖ ≤ 1 / 25 * (‖w‖ / ‖t‖) := by
    rw [mul_div_assoc', le_div_iff₀ htn]
    nlinarith [norm_nonneg w]
  nlinarith [mul_le_mul_of_nonneg_left hNw hL]

end MockTheta.N43
