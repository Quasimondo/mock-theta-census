module

public import MockTheta.N74FPhi
import Mathlib.Tactic

/-!
# v118 Theorem 122: the contour

Notation of `MockTheta.N74FPhi`; `Im x > 0`, `Re x > 0`, `b = x^{1/2}`, `β = arg b`,
`e = x/|x| = e^{2iβ}`, `w* = 2πi/3`. The contour of Laplace's method is the line `w* + s`,
`s ≤ 2`, followed by the ray `w* + 2 + (s − 2)e`, `s ≥ 2`; in the plane of `y = w/(2πb)` it is
the contour `C(y₀; π − β, β)` of Theorem 120 with apex `y₀ = (w* + 2)/(2πb)` (a variant of Step 3
of the text: the second ray goes in the direction of `x` instead of up the line `Re w = 1/τ`, so
no contour is moved).

* `n74_f_poles`: all poles `c_b + i(mb + n/b)` lie in the open cone of `C(y₀; π − β, β)`;
* `n74_f_IC_eq`: `∫_C F(y) dy = (2πb)⁻¹·∫_ℝ F̂(s) ds`, `F̂(s) = F((w* + s)/(2πb))` for `s ≤ 2`
  and `F((w* + 2 + (s − 2)e)/(2πb))·e` for `s > 2`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- `e = x/|x|`. -/
def n74_f_e (x : ℂ) : ℂ := x / (‖x‖ : ℂ)

/-- The contour in the parameter `s`. -/
def n74_f_gam (x : ℂ) (s : ℝ) : ℂ :=
  if s ≤ 2 then n74_f_ws + s else n74_f_ws + 2 + ((s - 2 : ℝ) : ℂ) * n74_f_e x

/-- `F̂(s)`, the integrand of `∫_C F(y) dy` in the parameter `s` (times `2πb`). -/
def n74_f_Fhat (x u : ℂ) (s : ℝ) : ℂ :=
  if s ≤ 2 then z9_F x u ((n74_f_ws + s) / (2 * π * z9_b x))
  else z9_F x u ((n74_f_ws + 2 + ((s - 2 : ℝ) : ℂ) * n74_f_e x) / (2 * π * z9_b x)) * n74_f_e x

lemma n74_f_e_eq (hx0 : x ≠ 0) :
    n74_f_e x = ((x.re / ‖x‖ : ℝ) : ℂ) + ((x.im / ‖x‖ : ℝ) : ℂ) * I := by
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx0).ne'
  rw [n74_f_e]
  apply Complex.ext <;> simp [div_re, div_im, Complex.normSq_eq_norm_sq]

lemma n74_f_mul_exp_neg_arg (z : ℂ) : z * cexp (-(arg z * I)) = ‖z‖ := by
  nth_rewrite 1 [← norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

lemma n74_f_mul_exp_arg (z : ℂ) : z * cexp (arg z * I) = ‖z‖ * cexp (arg z * I) ^ 2 := by
  nth_rewrite 1 [← norm_mul_exp_arg_mul_I z]
  ring

lemma n74_f_norm_b_sq (hx : 0 < x.im) : ‖z9_b x‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, z9_b_sq hx]

/-- `e^{2iβ} = x/|x|`. -/
lemma n74_f_exp_two_beta (hx : 0 < x.im) :
    cexp (arg (z9_b x) * I) ^ 2 = n74_f_e x := by
  have hb := z9_b_ne_zero hx
  have hB : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
  have h : (‖z9_b x‖ : ℂ) ^ 2 * cexp (arg (z9_b x) * I) ^ 2 = x := by
    rw [← mul_pow, norm_mul_exp_arg_mul_I, z9_b_sq hx]
  rw [n74_f_e, ← n74_f_norm_b_sq hx]
  push_cast
  rw [eq_div_iff (pow_ne_zero 2 hB)]
  linear_combination h

/-- `0 < β < π/4` for `Re x > 0`. -/
lemma n74_f_beta (hx : 0 < x.im) (hxr : 0 < x.re) :
    0 < arg (z9_b x) ∧ arg (z9_b x) < π / 4 := by
  obtain ⟨h1, h2⟩ := z9_arg_b hx
  refine ⟨h1, ?_⟩
  have he := n74_f_exp_two_beta hx
  rw [← Complex.exp_nat_mul] at he
  have hx0 := z9_ne_zero hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have harg : arg (n74_f_e x) = arg x := by
    rw [n74_f_e, div_eq_mul_inv, mul_comm, ← ofReal_inv, arg_real_mul _ (inv_pos.2 hxn)]
  rw [← he, show ((2 : ℕ) : ℂ) * (arg (z9_b x) * I) = ((2 * arg (z9_b x) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.arg_exp_mul_I, toIocMod_eq_self _ |>.2] at harg
  · have := (Complex.arg_lt_pi_div_two_iff).2 (Or.inl hxr)
    linarith
  · constructor <;> linarith [Real.pi_pos]

/-- **The poles are above the contour**: every pole `c_b + i(mb + n/b)` is
`y₀ + s·e^{i(π − β)} + t·e^{iβ}` with `s, t > 0`. -/
lemma n74_f_poles (hx : 0 < x.im) (hxr : 0 < x.re) (m n : ℕ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z9_pt x (m + 1 / 2) (n + 1 / 2) =
      (n74_f_ws + 2) / (2 * π * z9_b x) + s * cexp ((π - arg (z9_b x) : ℝ) * I) +
        t * cexp (arg (z9_b x) * I) := by
  have hx0 := z9_ne_zero hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hb := z9_b_ne_zero hx
  have hB : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  set B := ‖z9_b x‖
  have ha : 0 < x.re / ‖x‖ := div_pos hxr hxn
  have hc : 0 < x.im / ‖x‖ := div_pos hx hxn
  set Wi : ℝ := 2 * π * ((m + 1 / 2) * x.re + (n + 1 / 2)) with hWi
  set Wr : ℝ := -(2 * π * (m + 1 / 2) * x.im) with hWr
  have hWi3 : 2 * π / 3 < Wi := by
    have : 0 ≤ (m + 1 / 2 : ℝ) * x.re := by positivity
    have : (1 / 2 : ℝ) ≤ n + 1 / 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    rw [hWi]; nlinarith
  set T : ℝ := (Wi - 2 * π / 3) / (x.im / ‖x‖) with hT
  have hT0 : 0 < T := div_pos (by linarith) hc
  set S : ℝ := 2 + T * (x.re / ‖x‖) - Wr with hS
  have hS0 : 0 < S := by
    have : 0 ≤ 2 * π * (m + 1 / 2) * x.im := by positivity
    rw [hS, hWr]; nlinarith
  refine ⟨S / (2 * π * B), T / (2 * π * B), by positivity, by positivity, ?_⟩
  have h2pb := n74_f_two_pi_b_ne hx
  have key : 2 * π * z9_b x * z9_pt x (m + 1 / 2) (n + 1 / 2) =
      n74_f_ws + 2 - S + T * n74_f_e x := by
    rw [mul_assoc, z9_b_mul_pt hx, n74_f_e_eq hx0]
    apply Complex.ext
    · simp only [mul_re, mul_im, add_re, add_im, sub_re, ofReal_re, ofReal_im, I_re, I_im,
        re_ofNat, im_ofNat, n74_f_ws_re]
      rw [hS, hWr]; ring_nf
    · simp only [mul_re, mul_im, add_re, add_im, sub_im, ofReal_re, ofReal_im, I_re, I_im,
        re_ofNat, im_ofNat, n74_f_ws_im]
      rw [hT]; field_simp; rw [hWi]; ring
  have e1 : cexp ((π - arg (z9_b x) : ℝ) * I) = -cexp (-(arg (z9_b x) * I)) := by
    rw [show ((π - arg (z9_b x) : ℝ) : ℂ) * I = π * I + -(arg (z9_b x) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hbB : z9_b x * cexp (-(arg (z9_b x) * I)) = B := n74_f_mul_exp_neg_arg _
  have hbe : z9_b x * cexp (arg (z9_b x) * I) = B * n74_f_e x := by
    rw [n74_f_mul_exp_arg, n74_f_exp_two_beta hx]
  apply mul_left_cancel₀ h2pb
  rw [key, mul_add, mul_add, mul_div_cancel₀ _ h2pb, e1]
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc n74_f_ws + 2 - S + T * n74_f_e x =
      n74_f_ws + 2 + (S / (2 * π * B) : ℝ) * (2 * π * -(B : ℂ)) +
        (T / (2 * π * B) : ℝ) * (2 * π * (B * n74_f_e x)) := by
        push_cast; field_simp; ring
    _ = _ := by
        rw [← hbe, ← hbB]; ring

/-! ### Changes of variables -/

lemma n74_f_integral_Ioi_shift (g : ℝ → ℂ) (a c : ℝ) :
    ∫ s in Ioi a, g (s + c) = ∫ s in Ioi (a + c), g s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) ((Ioi (a + c)).indicator g) c]
  congr 1; ext s
  simp only [indicator, mem_Ioi]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)

lemma n74_f_integral_Iic_shift (g : ℝ → ℂ) (a c : ℝ) :
    ∫ s in Iic a, g (s + c) = ∫ s in Iic (a + c), g s := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self (μ := volume) ((Iic (a + c)).indicator g) c]
  congr 1; ext s
  simp only [indicator, mem_Iic]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)

/-- **The contour integral in the parameter `s`**. -/
theorem n74_f_IC_eq (hx : 0 < x.im) (u : ℂ)
    (hint : Integrable (n74_f_Fhat x u)) :
    z9_IC x u ((n74_f_ws + 2) / (2 * π * z9_b x)) (π - arg (z9_b x)) (arg (z9_b x)) =
      (2 * π * z9_b x)⁻¹ * ∫ s, n74_f_Fhat x u s := by
  have hb := z9_b_ne_zero hx
  have hB : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have h2pb := n74_f_two_pi_b_ne hx
  set B := ‖z9_b x‖
  set β := arg (z9_b x)
  set e := n74_f_e x
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2piB : 0 < 2 * π * B := by positivity
  have hbB : z9_b x * cexp (-(β * I)) = B := n74_f_mul_exp_neg_arg _
  have hbe : z9_b x * cexp (β * I) = B * e := by
    rw [n74_f_mul_exp_arg, n74_f_exp_two_beta hx]
  set G1 : ℝ → ℂ := fun ρ ↦ z9_F x u ((n74_f_ws + 2 + (ρ : ℂ) * e) / (2 * π * z9_b x))
  set G2 : ℝ → ℂ := fun ρ ↦ z9_F x u ((n74_f_ws + 2 - (ρ : ℂ)) / (2 * π * z9_b x))
  -- the ray `θ₂ = β`
  have r2 : ∀ r : ℝ, (n74_f_ws + 2) / (2 * π * z9_b x) + r * cexp (β * I) =
      (n74_f_ws + 2 + ((2 * π * B * r : ℝ) : ℂ) * e) / (2 * π * z9_b x) := fun r ↦ by
    rw [eq_div_iff h2pb, add_mul, div_mul_cancel₀ _ h2pb]
    push_cast
    linear_combination (2 * π * r) * hbe
  -- the ray `θ₁ = π − β`
  have e1 : cexp ((π - β : ℝ) * I) = -cexp (-(β * I)) := by
    rw [show ((π - β : ℝ) : ℂ) * I = π * I + -(β * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have r1 : ∀ r : ℝ, (n74_f_ws + 2) / (2 * π * z9_b x) + r * cexp ((π - β : ℝ) * I) =
      (n74_f_ws + 2 - ((2 * π * B * r : ℝ) : ℂ)) / (2 * π * z9_b x) := fun r ↦ by
    rw [e1, eq_div_iff h2pb, add_mul, div_mul_cancel₀ _ h2pb]
    push_cast
    linear_combination (-(2 * π * r)) * hbB
  have I2 : ∫ r in Ioi (0 : ℝ), z9_F x u ((n74_f_ws + 2) / (2 * π * z9_b x) +
      r * cexp (β * I)) * cexp (β * I) =
      cexp (β * I) * (2 * π * B : ℝ)⁻¹ * ∫ ρ in Ioi (0 : ℝ), G1 ρ := by
    simp_rw [r2]
    rw [integral_mul_const, integral_comp_mul_left_Ioi G1 0 h2piB, mul_zero, real_smul,
      ofReal_inv]
    ring
  have I1 : ∫ r in Ioi (0 : ℝ), z9_F x u ((n74_f_ws + 2) / (2 * π * z9_b x) +
      r * cexp ((π - β : ℝ) * I)) * cexp ((π - β : ℝ) * I) =
      -cexp (-(β * I)) * (2 * π * B : ℝ)⁻¹ * ∫ ρ in Ioi (0 : ℝ), G2 ρ := by
    simp_rw [r1, e1]
    rw [integral_mul_const, integral_comp_mul_left_Ioi G2 0 h2piB, mul_zero, real_smul,
      ofReal_inv]
    ring
  -- the halves of `∫ F̂`
  have hL : ∫ s in Iic (2 : ℝ), n74_f_Fhat x u s = ∫ ρ in Ioi (0 : ℝ), G2 ρ := by
    have h1 : ∫ s in Iic (2 : ℝ), n74_f_Fhat x u s =
        ∫ s in Iic (2 : ℝ), z9_F x u ((n74_f_ws + s) / (2 * π * z9_b x)) :=
      setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
        have hs' : s ≤ 2 := hs
        simp only [n74_f_Fhat, hs', ↓reduceIte]
    rw [h1]
    set g : ℝ → ℂ := fun s ↦ z9_F x u ((n74_f_ws + s) / (2 * π * z9_b x))
    symm
    calc ∫ ρ in Ioi (0 : ℝ), G2 ρ = ∫ ρ in Ioi (0 : ℝ), (fun y : ℝ ↦ g (y + 2)) (-ρ) :=
          setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by
            simp only [G2, g]; push_cast; ring_nf
      _ = ∫ y in Iic (-0 : ℝ), g (y + 2) := integral_comp_neg_Ioi (E := ℂ) 0 (fun y ↦ g (y + 2))
      _ = ∫ s in Iic (2 : ℝ), g s := by
          rw [neg_zero, n74_f_integral_Iic_shift g 0 2, zero_add]
  have hR : ∫ s in Ioi (2 : ℝ), n74_f_Fhat x u s = (∫ ρ in Ioi (0 : ℝ), G1 ρ) * e := by
    have h1 : ∫ s in Ioi (2 : ℝ), n74_f_Fhat x u s =
        ∫ s in Ioi (2 : ℝ), G1 (s + -2) * e :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        have hs' : ¬s ≤ 2 := not_le.2 hs
        simp only [n74_f_Fhat, hs', ↓reduceIte, G1]
        rw [show n74_f_e x = e from rfl]; push_cast; ring_nf
    rw [h1, integral_mul_const, n74_f_integral_Ioi_shift (fun s ↦ G1 s) (2 : ℝ) (-2)]
    norm_num
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (f := n74_f_Fhat x u) (b := 2)
    hint.integrableOn
    hint.integrableOn
  rw [z9_IC, I2, I1, ← hsplit, hL, hR]
  have hBe : cexp (β * I) = B * e / z9_b x := by rw [← hbe]; field_simp
  have hBm : cexp (-(β * I)) = B / z9_b x := by rw [← hbB]; field_simp
  rw [hBe, hBm]
  push_cast
  field_simp
  ring

end MockTheta.N74
