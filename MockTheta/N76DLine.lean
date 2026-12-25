module

public import MockTheta.N76DP359
public import MockTheta.N33EGlobal
public import MockTheta.N33ERegion
public import MockTheta.N50P345
public import MockTheta.N54SShift
public import MockTheta.N63ELine
import Mathlib.Tactic

/-!
# The state and kernel integrals at complex `x` on the lines `ℓ_θ`, and the kernel bound

Sector: `x ≠ 0`, `|x| ≤ ¼`, `0 ≤ ε = arg x ≤ 60°`, `b = √x`, `t = −2πix`; `f_m = n76_dF x m`.

* `n76_ker_le`: on `e^{−iθ_s}ℝ`, `0 < θ_s ≤ 85°`: `|1/(1 + e^s)| ≤ c_K·e^{−max(Re s, 0)}`
  (`c_K = n76_cK`; the text: `c_K = 4.3`);
* `n76_FI_eq`, `n76_FJ_eq`: `I(u) = ∫ g_u`, `J(u) = ∫ g_u·k` with `Ψ = n29_Psi x (1/2)` for every
  `x` of the sector (above the axis the product formula a.e., on it Faddeev's integral);
* `n76_gI_integrable`: the integrand of `I(a/b)` is integrable on every admissible line;
* `n76_FJ_line`, `n76_JmI_line`: with `δ = θ + ε/2`, `J(m/b) = |x|·∫ f_m(|x|re)·k(re_s)·e dr`
  and `J(a/b) − I(a/b) = −|x|·∫ f_{a+1}(|x|re)·k(re_s)·e dr`, `e = e^{−iθ}`, `e_s = e^{−iθ_s}`,
  `θ_s = θ + ε`, `k(s) = 1/(1 + e^s)` (v256 Lemma P345 at complex `x`).
-/

@[expose] public section

open Complex Set MeasureTheory Filter
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46
  MockTheta.N49 MockTheta.N54 MockTheta.N63

/-! ### The kernel on `e^{−iθ_s}ℝ` -/

/-- `cot 85°`. -/
def n76_c0 : ℝ := Real.cos (17 * π / 36) / Real.sin (17 * π / 36)

/-- `c_K = (1 − e^{−c₀π/2})^{−1}`. -/
def n76_cK : ℝ := (1 - Real.exp (-(n76_c0 * (π / 2))))⁻¹

lemma n76_c0_pos : 0 < n76_c0 := by
  have hpi := Real.pi_pos
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))

lemma n76_kappa_pos : 0 < 1 - Real.exp (-(n76_c0 * (π / 2))) := by
  have : Real.exp (-(n76_c0 * (π / 2))) < 1 :=
    Real.exp_lt_one_iff.2 (by have := n76_c0_pos; have := Real.pi_pos; nlinarith)
  linarith

lemma n76_cK_pos : 0 < n76_cK := inv_pos.2 n76_kappa_pos

lemma n76_one_le_cK : 1 ≤ n76_cK := by
  rw [n76_cK]
  exact one_le_inv₀ n76_kappa_pos |>.2 (by linarith [Real.exp_pos (-(n76_c0 * (π / 2)))])

/-- `cot θ_s ≥ cot 85°` for `0 < θ_s ≤ 85°`. -/
lemma n76_cot_ge {θs : ℝ} (h0 : 0 < θs) (h1 : θs ≤ 17 * π / 36) :
    n76_c0 ≤ Real.cos θs / Real.sin θs := by
  have hpi := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hs' := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 17 * π / 36) (by linarith)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have hsn := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  have hc0 : 0 ≤ Real.cos (17 * π / 36) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [n76_c0, div_le_div_iff₀ hs' hs]
  nlinarith

/-- For `c ≥ c₀`, `y ≥ 0`: `1 ≤ c_K·|1 + e^{−cy}e^{iy}|`. -/
lemma n76_kernel_le {c y : ℝ} (hc : n76_c0 ≤ c) (hy : 0 ≤ y) :
    1 ≤ n76_cK * ‖1 + (Real.exp (-(c * y)) : ℂ) * cexp (y * I)‖ := by
  have hpi := Real.pi_pos
  have hre : (1 + (Real.exp (-(c * y)) : ℂ) * cexp (y * I)).re =
      1 + Real.exp (-(c * y)) * Real.cos y := by
    rw [add_re, one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hk := n76_kappa_pos
  have hb : 1 - Real.exp (-(n76_c0 * (π / 2))) ≤ 1 + Real.exp (-(c * y)) * Real.cos y := by
    rcases le_or_gt 0 (Real.cos y) with h | h
    · have := Real.exp_pos (-(c * y))
      have := Real.exp_pos (-(n76_c0 * (π / 2)))
      nlinarith
    · have hy2 : π / 2 < y := by
        by_contra hc'
        exact absurd (Real.cos_nonneg_of_mem_Icc ⟨by linarith, not_lt.1 hc'⟩) (not_le.2 h)
      have h1 : Real.exp (-(c * y)) ≤ Real.exp (-(n76_c0 * (π / 2))) := by
        apply Real.exp_le_exp.2
        have := n76_c0_pos
        nlinarith
      have := Real.neg_one_le_cos y
      have := Real.exp_pos (-(c * y))
      nlinarith
  have := Complex.re_le_norm (1 + (Real.exp (-(c * y)) : ℂ) * cexp (y * I))
  rw [hre] at this
  rw [n76_cK, inv_mul_eq_div, le_div_iff₀ hk, one_mul]
  linarith

/-- **The kernel bound** on `e^{−iθ_s}ℝ`, `0 < θ_s ≤ 85°`:
`|1/(1 + e^s)| ≤ c_K·e^{−max(Re s, 0)}`. -/
theorem n76_ker_le {θs : ℝ} (h0 : 0 < θs) (h1 : θs ≤ 17 * π / 36) (r : ℝ) :
    ‖(1 + cexp (r * cexp (-(θs * I))))⁻¹‖ ≤
      n76_cK * Real.exp (-max (r * Real.cos θs) 0) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcos : 0 < Real.cos θs := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcot := n76_cot_ge h0 h1
  have hK := n76_cK_pos
  rcases le_or_gt 0 r with hr | hr
  · set s : ℂ := r * cexp (-(θs * I))
    have hy : 0 ≤ r * Real.sin θs := mul_nonneg hr hs.le
    have hk := n76_kernel_le hcot hy
    have he : cexp (-s) = (Real.exp (-((Real.cos θs / Real.sin θs) * (r * Real.sin θs))) : ℂ) *
        cexp ((r * Real.sin θs : ℝ) * I) := by
      rw [N45.n45_exp_line]; congr 3; field_simp
    have hne : 1 + cexp (-s) ≠ 0 := by
      intro h; rw [he] at h; rw [h, norm_zero] at hk; norm_num at hk
    have hne' : 1 + cexp s ≠ 0 := by
      have : 1 + cexp s = cexp s * (1 + cexp (-s)) := by
        rw [mul_add, ← Complex.exp_add]; simp [add_comm]
      rw [this]; exact mul_ne_zero (Complex.exp_ne_zero _) hne
    have heq : (1 + cexp s)⁻¹ = cexp (-s) / (1 + cexp (-s)) := by
      rw [eq_div_iff hne, Complex.exp_neg]
      field_simp
      ring
    rw [heq, norm_div, max_eq_left (mul_nonneg hr hcos.le), Complex.norm_exp, Complex.neg_re,
      N45.n45_re_line, div_le_iff₀ (norm_pos_iff.2 hne)]
    have : Real.exp (-(r * Real.cos θs)) * 1 ≤
        Real.exp (-(r * Real.cos θs)) * (n76_cK * ‖1 + cexp (-s)‖) := by
      gcongr; rw [he]; exact hk
    linarith
  · set s : ℂ := r * cexp (-(θs * I))
    have hy : 0 ≤ -r * Real.sin θs := mul_nonneg (by linarith) hs.le
    have hk := n76_kernel_le hcot hy
    have he : cexp s = (Real.exp (-((Real.cos θs / Real.sin θs) * (-r * Real.sin θs))) : ℂ) *
        cexp ((-r * Real.sin θs : ℝ) * I) := by
      rw [show s = -(((-r : ℝ) : ℂ) * cexp (-(θs * I))) by simp [s], N45.n45_exp_line]
      congr 3; field_simp
    rw [max_eq_right (by nlinarith), neg_zero, Real.exp_zero, mul_one, norm_inv,
      inv_le_comm₀ _ hK, he]
    · rw [inv_eq_one_div, div_le_iff₀ hK, mul_comm]; exact hk
    · rw [norm_pos_iff]; intro h; rw [he] at h; rw [h, norm_zero] at hk
      norm_num at hk

/-! ### The sector -/

/-- The facts about `x` in the sector used throughout. -/
lemma n76_xfacts {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) :
    ‖x‖ ≤ 2 * x.re ∧ 0 < x.re ∧ (1 / 2 : ℝ) < (x⁻¹).re ∧ 2 ≤ (x⁻¹).re ∧ 0 ≤ x.im := by
  have hcone := n49_cone_of_arg (by rw [abs_of_nonneg harg0]; exact harg)
  have hxr := n49_re_pos hx0 hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  refine ⟨hcone, hxr, QSeries.Analytic.half_lt_inv_re_cone hx0 hx4 hcone, ?_,
    arg_nonneg_iff.1 harg0⟩
  rw [inv_re, Complex.normSq_eq_norm_sq, le_div_iff₀ (by positivity)]
  nlinarith

lemma n76_c_half {x : ℂ} (h : 2 ≤ (x⁻¹).re) : n29_c x = 1 / 2 := by
  rw [n29_c, min_eq_left (by linarith)]

lemma n76_real_of_im {x : ℂ} (hxr : 0 < x.re) (hi : x.im = 0) :
    x = ((x.re : ℝ) : ℂ) ∧ 0 < x.re := ⟨Complex.ext (by simp) (by simp [hi]), hxr⟩

/-- `I(u) = ∫ g_u` with `Ψ = n29_Psi x (1/2)`, for `x` in the sector. -/
theorem n76_FI_eq {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) (δ : ℝ) (u : ℂ) :
    n29_FI δ x u = ∫ r, n29_gI x (1 / 2) δ u r := by
  obtain ⟨-, hxr, hcx, hc2, hxi⟩ := n76_xfacts hx0 hx4 harg0 harg
  rcases hxi.lt_or_eq with hi | hi
  · rw [n29_FI, if_pos hi, n29_glue_I_upper hi hxr (by norm_num) (by norm_num) hcx]
    simp
  · rw [n29_FI, if_neg (by rw [← hi]; exact lt_irrefl 0), if_neg (by rw [← hi]; exact lt_irrefl 0),
      n76_c_half hc2]
    simp

/-- `J(u) = ∫ g_u·k` with `Ψ = n29_Psi x (1/2)`, for `x` in the sector. -/
theorem n76_FJ_eq {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) (δ : ℝ) (u : ℂ) :
    n29_FJ δ x u = ∫ r, n29_gI x (1 / 2) δ u r * n29_ker x δ r := by
  obtain ⟨-, hxr, hcx, hc2, hxi⟩ := n76_xfacts hx0 hx4 harg0 harg
  rcases hxi.lt_or_eq with hi | hi
  · rw [n29_FJ, if_pos hi, n29_glue_J_upper hi hxr (by norm_num) (by norm_num) hcx]
  · rw [n29_FJ, if_neg (by rw [← hi]; exact lt_irrefl 0), if_neg (by rw [← hi]; exact lt_irrefl 0),
      n76_c_half hc2]

/-- The integrand of `I(a/b)` is integrable on every admissible line. -/
theorem n76_gI_integrable {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2 - arg x / 2) (a : ℝ) :
    Integrable fun r : ℝ ↦ n29_gI x (1 / 2) δ (a / z9_b x) r := by
  obtain ⟨-, hxr, hcx, hc2, hxi⟩ := n76_xfacts hx0 hx4 harg0 harg
  have hb : arg (z9_b x) = arg x / 2 := n54_s_arg_b hx0
  rcases hxi.lt_or_eq with hi | hi
  · obtain ⟨-, -, -, -, -, -, hint⟩ := n33_upper hi hδ0 (δ := δ)
      (by rw [hb, abs_of_nonneg (by linarith)]; exact hδ)
    refine (hint (a / z9_b x)).1.congr ?_
    filter_upwards [n29_ae_N_ne_zero hi (n29_e_ne δ)] with r hr
    rw [n21_g, div_eq_mul_inv, n29_inv_Phi_upper hi hxr (by norm_num) (by norm_num) hcx hr,
      n29_gI]
  · obtain ⟨hxe, hxp⟩ := n76_real_of_im hxr hi.symm
    have hδ' : δ < π / 2 := by linarith
    have h := N50.n50_gI_integrable hxp hδ0 hδ' (a / Real.sqrt x.re)
    rw [← hxe] at h
    have hc : n29_c x = 1 / 2 := n76_c_half hc2
    rw [hc] at h
    refine h.congr (Eventually.of_forall fun r ↦ ?_)
    congr 1
    rw [hxe, n29_b_real hxp]; push_cast; rfl

/-! ### The lines `ℓ_θ` in the variable `w = 2πby` -/

lemma n76_b_polar {x : ℂ} (hx0 : x ≠ 0) :
    z9_b x = ((‖z9_b x‖ : ℝ) : ℂ) * cexp ((arg x / 2 : ℝ) * I) := by
  rw [← n54_s_arg_b hx0, Complex.norm_mul_exp_arg_mul_I]

lemma n76_x_polar (x : ℂ) : x = ((‖x‖ : ℝ) : ℂ) * cexp ((arg x : ℝ) * I) :=
  (Complex.norm_mul_exp_arg_mul_I x).symm

/-- `2πb·e^{−iδ} = 2π|b|·e^{−iθ}` for `δ = θ + ε/2`. -/
lemma n76_b_dir {x : ℂ} (hx0 : x ≠ 0) (θ : ℝ) :
    2 * π * z9_b x * cexp (-(((θ + arg x / 2 : ℝ) : ℂ) * I)) =
      ((2 * π * ‖z9_b x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) := by
  conv_lhs => rw [n76_b_polar hx0]
  rw [show (2 : ℂ) * π * (((‖z9_b x‖ : ℝ) : ℂ) * cexp ((arg x / 2 : ℝ) * I)) *
      cexp (-(((θ + arg x / 2 : ℝ) : ℂ) * I)) = ((2 * π * ‖z9_b x‖ : ℝ) : ℂ) *
      (cexp ((arg x / 2 : ℝ) * I) * cexp (-(((θ + arg x / 2 : ℝ) : ℂ) * I))) by push_cast; ring,
    ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n76_alg_E {b x : ℂ} (hb : b ≠ 0) (h : b ^ 2 = x) (m y : ℂ) :
    -((2 * π * b * y) ^ 2 / 2) / (-2 * π * I * x) + m * (2 * π * b * y) / x =
      -(π * I * y ^ 2) + 2 * π * (m / b) * y := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  subst h
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n76_alg_k {b x : ℂ} (hb : b ≠ 0) (h : b ^ 2 = x) (y : ℂ) :
    2 * π * y / b = 2 * π * b * y / x := by
  subst h
  field_simp

/-- The integrand `g` at `y = re^{−iδ}`, `δ = θ + ε/2`, in the variable `w = 2π|b|re^{−iθ}`. -/
lemma n76_gI_eq {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re) (θ m r : ℝ) :
    n29_gI x (1 / 2) (θ + arg x / 2) (m / z9_b x) r =
      n76_dF x m (((2 * π * ‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
        (((2 * π * ‖z9_b x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) := by
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hd := n76_b_dir hx0 θ
  set e := cexp (-(((θ + arg x / 2 : ℝ) : ℂ) * I)) with he
  have hw : (((2 * π * ‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) =
      2 * π * z9_b x * (r * e) := by
    rw [show (((2 * π * ‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) =
      r * (((2 * π * ‖z9_b x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) by push_cast; ring, ← hd]
    ring
  rw [n29_gI, n76_dF, hw, ← hd, ← he]
  have hy : 2 * π * z9_b x * (r * e) / (2 * π * z9_b x) = r * e := by field_simp
  rw [hy, n76_alg_E hb hb2]
  field_simp

/-- The kernel at `y = re^{−iδ}` is `1/(1 + e^{w/x})`. -/
lemma n76_ker_eq {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re) (θ r : ℝ) :
    n29_ker x (θ + arg x / 2) r =
      (1 + cexp ((((2 * π * ‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / x))⁻¹ := by
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hd := n76_b_dir hx0 θ
  rw [n29_ker]
  congr 3
  rw [show (((2 * π * ‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) =
    r * (((2 * π * ‖z9_b x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) by push_cast; ring, ← hd]
  rw [n76_alg_k hb hb2]
  ring

/-- `|x|·e^{−iθ}/x = e^{−i(θ + ε)}`. -/
lemma n76_dir_x {x : ℂ} (hx0 : x ≠ 0) (θ : ℝ) :
    ((‖x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) / x = cexp (-(((θ + arg x : ℝ) : ℂ) * I)) := by
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx0).ne'
  rw [div_eq_iff hx0]
  conv_rhs => arg 2; rw [n76_x_polar x]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `|b|·2π/|x| = 2π/|b|` is positive; the scale of the substitution. -/
lemma n76_norm_b {x : ℂ} (hxr : 0 < x.re) : ‖z9_b x‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, n29_b_sq hxr]

/-- **A line integral in `w`**: for `δ = θ + ε/2` and any `k`,
`∫ g_{m/b}(r)·k(w(r)/x) dr = |x|·∫ f_m(|x|re)·k(re_s)·e dr`. -/
theorem n76_line_subst {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re) (θ m : ℝ) (k : ℂ → ℂ) :
    ∫ r : ℝ, n29_gI x (1 / 2) (θ + arg x / 2) (m / z9_b x) r *
        k ((((2 * π * ‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / x) =
      ‖x‖ * ∫ r : ℝ, n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
        k (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))) * cexp (-((θ : ℂ) * I)) := by
  have hpi := Real.pi_pos
  have hb := n29_b_ne hxr
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  set c₁ := 2 * π * ‖z9_b x‖ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set e := cexp (-((θ : ℂ) * I)) with he
  set G : ℝ → ℂ := fun r ↦ n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * e) *
    k (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))) * e with hG
  set κ := c₁ / ‖x‖ with hκ
  have hκ0 : 0 < κ := div_pos hc₁0 hn
  have hpt : ∀ r : ℝ, n29_gI x (1 / 2) (θ + arg x / 2) (m / z9_b x) r *
      k ((((c₁ * r : ℝ) : ℂ) * e) / x) = (c₁ : ℂ) * G (κ * r) := by
    intro r
    rw [n76_gI_eq hx0 hxr]
    have h1 : ‖x‖ * (κ * r) = c₁ * r := by rw [hκ]; field_simp
    have h2 : ((c₁ * r : ℝ) : ℂ) * e / x =
        ((κ * r : ℝ) : ℂ) * cexp (-(((θ + arg x : ℝ) : ℂ) * I)) := by
      rw [← n76_dir_x hx0 θ, ← h1]; push_cast; ring
    show _ = (c₁ : ℂ) * (n76_dF x m (((‖x‖ * (κ * r) : ℝ) : ℂ) * e) *
      k (((κ * r : ℝ) : ℂ) * cexp (-(((θ + arg x : ℝ) : ℂ) * I))) * e)
    rw [h1, ← h2, hc₁, he]; push_cast; ring
  simp only [hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left G κ, abs_of_pos (inv_pos.2 hκ0),
    Complex.real_smul]
  have hc : ((c₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc₁0.ne'
  rw [hκ]; push_cast; field_simp

/-- **`J` on `ℓ_θ`**: for `δ = θ + ε/2`, `J(m/b) = |x|·∫ f_m(|x|re)·k(re_s)·e dr`. -/
theorem n76_FJ_line {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) (θ m : ℝ) :
    n29_FJ (θ + arg x / 2) x (m / z9_b x) =
      ‖x‖ * ∫ r : ℝ, n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
        (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹ * cexp (-((θ : ℂ) * I)) := by
  obtain ⟨-, hxr, -, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  rw [n76_FJ_eq hx0 hx4 harg0 harg, ← n76_line_subst hx0 hxr θ m (fun s ↦ (1 + cexp s)⁻¹)]
  congr 1; ext r; rw [n76_ker_eq hx0 hxr]

/-- `f_a(w)·e^{w/x} = f_{a+1}(w)`. -/
lemma n76_f_succ (x : ℂ) (hx : x ≠ 0) (a : ℝ) (w : ℂ) :
    n76_dF x a w * cexp (w / x) = n76_dF x (a + 1) w := by
  rw [n76_dF, n76_dF]
  have e : -(w ^ 2 / 2) / (-2 * π * I * x) + ((a + 1 : ℝ) : ℂ) * w / x =
      (-(w ^ 2 / 2) / (-2 * π * I * x) + a * w / x) + w / x := by push_cast; ring
  rw [e, Complex.exp_add (_ + _) (w / x)]; ring

/-- **v256 Lemma P345 at complex `x`, on `ℓ_θ`**: for `δ = θ + ε/2` with `θ + ε < 90°`,
`J(a/b) − I(a/b) = −|x|·∫ f_{a+1}(|x|re)·k(re_s)·e dr`. -/
theorem n76_JmI_line {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ + arg x < π / 2) (a : ℝ) :
    n29_FJ (θ + arg x / 2) x (a / z9_b x) - n29_FI (θ + arg x / 2) x (a / z9_b x) =
      -(‖x‖ * ∫ r : ℝ, n76_dF x (a + 1) (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
        (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹ * cexp (-((θ : ℂ) * I))) := by
  have hpi := Real.pi_pos
  obtain ⟨-, hxr, -, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  set δ := θ + arg x / 2 with hδ
  have hgi := n76_gI_integrable hx0 hx4 harg0 harg (δ := δ) (by positivity) (by linarith) a
  set c₁ := 2 * π * ‖z9_b x‖
  set e := cexp (-((θ : ℂ) * I))
  set es := cexp (-(((θ + arg x : ℝ) : ℂ) * I))
  -- the kernel along the line is bounded and continuous
  have hθs0 : 0 < θ + arg x := by linarith
  have hdir : ∀ r : ℝ, ((c₁ * r : ℝ) : ℂ) * e / x = ((c₁ * r / ‖x‖ : ℝ) : ℂ) * es := by
    intro r
    have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx0).ne'
    show _ = _ * cexp (-(((θ + arg x : ℝ) : ℂ) * I))
    rw [← n76_dir_x hx0 θ]; push_cast; field_simp; rfl
  have hcos : 0 < Real.cos (θ + arg x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hne : ∀ y : ℝ, 1 + cexp (y * es) ≠ 0 := fun y h ↦ by
    have h1 : ‖cexp (y * es)‖ = 1 := by
      rw [show cexp (y * es) = -1 by linear_combination h, norm_neg, norm_one]
    rw [Complex.norm_exp, Real.exp_eq_one_iff, N45.n45_re_line] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [h2] at h; simp at h
    · exact hcos.ne' h2
  -- bounded: on the compact part by continuity, beyond by `|e^s| ≥ 2` or `≤ 1/2`
  have hkc : Continuous fun y : ℝ ↦ (1 + cexp (y * es))⁻¹ :=
    Continuous.inv₀ (by fun_prop) hne
  obtain ⟨Mk, hMk⟩ : ∃ M : ℝ, ∀ y : ℝ, ‖(1 + cexp (y * es))⁻¹‖ ≤ M := by
    set R := Real.log 2 / Real.cos (θ + arg x) + 1
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hkc.continuousOn
    refine ⟨max M₁ 2, fun y ↦ ?_⟩
    by_cases hy : y ∈ Icc (-R) R
    · exact (hM₁ y hy).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hl2 := Real.log_pos one_lt_two
      have hR : Real.log 2 < |y| * Real.cos (θ + arg x) := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        have hR0 : Real.log 2 / Real.cos (θ + arg x) < |y| := by
          rcases hy with h | h <;> [rw [abs_of_neg (by linarith [div_pos hl2 hcos])];
            rw [abs_of_pos (by linarith [div_pos hl2 hcos])]] <;> linarith
        rwa [div_lt_iff₀ hcos] at hR0
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h] at hR
        refine (n63_e_ker_le_one ?_).trans (by norm_num)
        rw [N45.n45_re_line]; linarith
      · rw [abs_of_neg h] at hR
        refine n63_e_ker_le_two ?_
        rw [N45.n45_re_line]; linarith
  have hkm : AEStronglyMeasurable (fun r : ℝ ↦ (1 + cexp (((c₁ * r : ℝ) : ℂ) * e / x))⁻¹) := by
    simp only [hdir]
    exact (hkc.comp (by fun_prop : Continuous fun r : ℝ ↦ c₁ * r / ‖x‖)).aestronglyMeasurable
  have hJi : Integrable fun r : ℝ ↦ n29_gI x (1 / 2) δ (a / z9_b x) r *
      (1 + cexp (((c₁ * r : ℝ) : ℂ) * e / x))⁻¹ :=
    hgi.mul_bdd hkm (Eventually.of_forall fun r ↦ by rw [hdir]; exact hMk _)
  rw [n76_FJ_eq hx0 hx4 harg0 harg, n76_FI_eq hx0 hx4 harg0 harg]
  have hJ' : ∫ r, n29_gI x (1 / 2) δ (a / z9_b x) r * n29_ker x δ r =
      ∫ r, n29_gI x (1 / 2) δ (a / z9_b x) r * (1 + cexp (((c₁ * r : ℝ) : ℂ) * e / x))⁻¹ := by
    congr 1; ext r; rw [hδ, n76_ker_eq hx0 hxr]
  rw [hJ', ← integral_sub hJi hgi]
  have hrhs := n76_line_subst hx0 hxr θ (a + 1) (fun s ↦ (1 + cexp s)⁻¹)
  rw [← hrhs, ← integral_neg]
  congr 1; ext r
  have hg := n76_gI_eq hx0 hxr θ a r
  have hg1 := n76_gI_eq hx0 hxr θ (a + 1) r
  rw [hg, hg1]
  set w : ℂ := ((c₁ * r : ℝ) : ℂ) * e
  have hk := hne (c₁ * r / ‖x‖)
  rw [← hdir] at hk
  rw [← n76_f_succ x hx0 a w]
  set E := cexp (w / x)
  have e1 : (1 + E)⁻¹ = 1 - E * (1 + E)⁻¹ := by field_simp; ring
  linear_combination n76_dF x a w * (((c₁ : ℝ) : ℂ) * e) * e1

end MockTheta.N76
