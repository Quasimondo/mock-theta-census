module

public import MockTheta.N77AA3T327a
import Mathlib.Tactic

/-!
# v284 Theorem 327 (b): the constants at the two saddles `±2πi/3`

* `n77_aa3_cpow_polar`: `(re^{iθ})^{1/2} = √r·e^{iθ/2}` for `|θ| < π`;
* `n77_aa3_beta_plus`, `n77_aa3_beta_minus`: `−U″(±2πi/3) = √3e^{∓iπ/6}`;
* `n77_aa3_P_polar`: `T⁻¹(2πT/(√3e^{iφ}))^{1/2}e^{(−π²/3 + ic)/T}
  = (2π/(T√3))^{1/2}e^{−π²/(3T)}e^{i(c/T − φ/2)}`;
* `n77_aa3_sum_a0`: `Σ_r z^r𝔞_r(X) = 𝔤(Y)A(h/m; z)` for `Re X ≥ 0` (also on `Re X = 0`);
* `n77_aa3_F_shift`: `F_α(x)e^{−2πix} = F_{α−1}(x)`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44
  MockTheta.N9 MockTheta.Z2

/-- `(re^{iθ})^{1/2} = √r·e^{iθ/2}` for `r > 0`, `−π < θ ≤ π`. -/
lemma n77_aa3_cpow_polar {r θ : ℝ} (hr : 0 < r) (hθ1 : -π < θ) (hθ2 : θ ≤ π) :
    ((r : ℂ) * cexp ((θ : ℂ) * I)) ^ (1 / 2 : ℂ) = (√r : ℂ) * cexp (((θ / 2 : ℝ) : ℂ) * I) := by
  rw [z10_cpow_half_mul hr (Complex.exp_ne_zero _)]
  congr 1
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using hθ1)
    (by simpa using hθ2)]
  congr 1; push_cast; ring

lemma n77_aa3_exp_pi_third : cexp ((π / 3 : ℝ) * I) = 1 / 2 + (√3 / 2 : ℝ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

lemma n77_aa3_exp_neg_pi_third : cexp ((-(π / 3) : ℝ) * I) = 1 / 2 - (√3 / 2 : ℝ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n77_aa3_exp_pi_sixth (s : ℝ) (hs : s = 1 ∨ s = -1) :
    cexp ((s * (π / 6) : ℝ) * I) = (√3 / 2 : ℝ) + (s / 2 : ℝ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hs with hs | hs <;> subst hs
  · rw [one_mul, Real.cos_pi_div_six, Real.sin_pi_div_six] <;> push_cast <;> ring_nf
  · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six,
      Real.sin_pi_div_six] <;> push_cast <;> ring_nf

/-- `−U″(2πi/3) = √3e^{−iπ/6}`. -/
theorem n77_aa3_beta_plus : -z8_U2 n44_Xh = (√3 : ℂ) * cexp (((-(π / 6)) : ℝ) * I) := by
  have hw : cexp (-n44_Xh) = -(1 / 2 + (√3 / 2 : ℝ) * I) := by
    rw [← n77_aa1_neg_exp_Xh.trans n77_aa3_exp_pi_third]; ring
  have h6 := n77_aa3_exp_pi_sixth (-1) (Or.inr rfl)
  rw [show ((-1 : ℝ) * (π / 6)) = -(π / 6) by ring] at h6
  rw [h6, z8_U2, hw]
  have h3 : (√3 : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1w : (1 : ℂ) + -(1 / 2 + (√3 / 2 : ℝ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this
  have hq : -(1 / 2 + (√3 / 2 : ℝ) * I) / (1 + -(1 / 2 + (√3 / 2 : ℝ) * I)) =
      1 / 2 - (√3 / 2 : ℂ) * I := by
    rw [div_eq_iff h1w]; push_cast
    linear_combination (-(I ^ 2) / 4) * h3 + (-3 / 4 : ℂ) * I_sq
  rw [hq]; push_cast
  linear_combination (-1 / 2 : ℂ) * h3

/-- `−U″(−2πi/3) = √3e^{iπ/6}`. -/
theorem n77_aa3_beta_minus : -z8_U2 (-n44_Xh) = (√3 : ℂ) * cexp (((π / 6) : ℝ) * I) := by
  have hw : cexp (-(-n44_Xh)) = -(1 / 2 - (√3 / 2 : ℝ) * I) := by
    rw [← n77_aa1_neg_exp_negXh.trans n77_aa3_exp_neg_pi_third]; ring
  have h6 := n77_aa3_exp_pi_sixth 1 (Or.inl rfl)
  rw [show ((1 : ℝ) * (π / 6)) = π / 6 by ring] at h6
  rw [h6, z8_U2, hw]
  have h3 : (√3 : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1w : (1 : ℂ) + -(1 / 2 - (√3 / 2 : ℝ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this
  have hq : -(1 / 2 - (√3 / 2 : ℝ) * I) / (1 + -(1 / 2 - (√3 / 2 : ℝ) * I)) =
      1 / 2 + (√3 / 2 : ℂ) * I := by
    rw [div_eq_iff h1w]; push_cast
    linear_combination (-(I ^ 2) / 4) * h3 + (-3 / 4 : ℂ) * I_sq
  rw [hq]; push_cast
  linear_combination (-1 / 2 : ℂ) * h3

/-- The prefactor at a saddle with `β = √3e^{iφ}` and `V = −π²/3 + ic`. -/
theorem n77_aa3_P_polar {T φ c : ℝ} (hT : 0 < T) (hφ : |φ| < π) :
    ((T : ℝ) : ℂ)⁻¹ * (2 * π * ((T : ℝ) : ℂ) / ((√3 : ℂ) * cexp ((φ : ℂ) * I))) ^ (1 / 2 : ℂ) *
        cexp ((-((π : ℂ) ^ 2 / 3) + (c : ℂ) * I) / ((T : ℝ) : ℂ)) =
      ((√(2 * π / (T * √3)) : ℝ) : ℂ) * ((Real.exp (-(π ^ 2 / 3) / T) : ℝ) : ℂ) *
        cexp (((c / T - φ / 2 : ℝ) : ℂ) * I) := by
  have hπ := Real.pi_pos
  have h30 : 0 < √3 := by positivity
  have hφ' := abs_lt.1 hφ
  have e1 : 2 * π * ((T : ℝ) : ℂ) / ((√3 : ℂ) * cexp ((φ : ℂ) * I)) =
      ((2 * π * T / √3 : ℝ) : ℂ) * cexp (((-φ : ℝ) : ℂ) * I) := by
    have h0 : (√3 : ℂ) ≠ 0 := by exact_mod_cast h30.ne'
    have h2 : cexp ((φ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have h1 : cexp (-(φ : ℂ) * I) * cexp ((φ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, show -(φ : ℂ) * I + (φ : ℂ) * I = 0 by ring, Complex.exp_zero]
    rw [div_eq_iff (mul_ne_zero h0 h2)]
    push_cast
    have e : (2 * π * T / √3 : ℂ) * cexp (-(φ : ℂ) * I) * (√3 * cexp ((φ : ℂ) * I)) =
        2 * π * T * ((√3 : ℂ) / √3) * (cexp (-(φ : ℂ) * I) * cexp ((φ : ℂ) * I)) := by ring
    rw [e, div_self h0, h1]; ring
  rw [e1, n77_aa3_cpow_polar (by positivity) (by linarith) (by linarith)]
  have hs : √(2 * π * T / √3) = T * √(2 * π / (T * √3)) := by
    rw [← Real.sqrt_sq hT.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
    congr 1; field_simp
  have hE : cexp ((-((π : ℂ) ^ 2 / 3) + (c : ℂ) * I) / ((T : ℝ) : ℂ)) =
      ((Real.exp (-(π ^ 2 / 3) / T) : ℝ) : ℂ) * cexp (((c / T : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast; field_simp
  rw [hE, hs]
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hc : cexp (((c / T - φ / 2 : ℝ) : ℂ) * I) =
      cexp ((((-φ) / 2 : ℝ) : ℂ) * I) * cexp (((c / T : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hc]
  push_cast
  field_simp

/-- `Σ_r z^r𝔞_r(X) = 𝔤(Y)·A(h/m; z)`, `Y = e^{−X/m}`, for `Re X ≥ 0`, `|Im X| < π`. -/
theorem n77_aa3_sum_a0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ)
    {X : ℂ} (hX : 0 ≤ X.re) (hXi : |X.im| < π) :
    ∑ r ∈ range m, z ^ r * z8_a m ζ r X =
      zf_g m ζ (cexp (-X / m)) * zf_Wc m ζ z (cexp (-X / m)) 0 := by
  rw [zf_Wc, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [n76_z_a_eq hodd hζ z hX hXi (mem_range.1 hr), n76_a, z10_cc_eq]
  simp only [zero_mul, zpow_zero, mul_one]
  ring

/-- `F_α(x)e^{−2πix} = F_{α−1}(x)`. -/
lemma n77_aa3_F_shift (m : ℕ) (ζ : ℂ) (t : ℝ) (z : ℂ) (α : ℝ) (x : ℂ) :
    n77_aa3_F m ζ t z α x * cexp (-(2 * π * I * x)) = n77_aa3_F m ζ t z (α - 1) x := by
  rw [n77_aa3_F, n77_aa3_F, sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [n76_f, n76_f]
  have : cexp (2 * π * I * α * x) * cexp (-(2 * π * I * x)) =
      cexp (2 * π * I * ((α - 1 : ℝ) : ℂ) * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← this]; ring

end MockTheta.N77
