module

public import MockTheta.N77EP287
public import MockTheta.N69EP199
import Mathlib.Tactic

/-!
# v225 Lemma P287 (c): the single terms `β_j·𝔅_j(A₁, n)`

Lemma P199 (a) of v192 (`N69.n69_e_p199_a_hankel`, every Hankel path in the slit plane) on the
path `z_θ` (`n77_e_z`): the ray `Im τ = −r sin θ` from `−∞`, the arc `τ = re^{iψ}`,
`−θ ≤ ψ ≤ θ`, and the ray `Im τ = r sin θ` back, for `π/2 < θ < π` with `sin θ` small. On the
arc `Re(A₁/τ + nτ) = (V/(2r)) sin ψ + nr cos ψ ≤ ((V/(2r))² + (nr)²)^{1/2}` and the length is at
most `2πr`; on the rays `Re(A₁/τ) ≤ 1/2`, `|τ|^{j−1/2} ≤ √2(u + d)^{j−1/2}` (`u = −Re τ`,
`d = r sin θ ≤ 1/n`), so each ray gives at most `√2e^{3/2}Γ(j + ½)n^{−j−1/2}`. The text uses the
edges of the cut (a limit of admissible contours); the rays at distance `d > 0` from the cut
avoid the limit and change only the constant in front of `Γ(j + ½)n^{−j−1/2}`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N60 MockTheta.N69 MockTheta.V210

/-- The path: ray `(s − c) − di` (`s ≤ 0`), arc `re^{iθ(2s − 1)}` (`0 ≤ s ≤ 1`), ray
`(1 − s − c) + di` (`s ≥ 1`), with `c = −r cos θ`, `d = r sin θ`. -/
def n77_e_z (r θ : ℝ) (s : ℝ) : ℂ :=
  (r : ℂ) * cexp (I * ((θ * (2 * max 0 (min s 1) - 1) : ℝ) : ℂ)) + ((min s 0 : ℝ) : ℂ) -
    ((max s 1 - 1 : ℝ) : ℂ)

/-- Its derivative off `{0, 1}`. -/
def n77_e_dz (r θ : ℝ) (s : ℝ) : ℂ :=
  if s ≤ 0 then 1 else if s ≤ 1 then
    (r : ℂ) * cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ)) * (I * ((θ * 2 : ℝ) : ℂ)) else -1

lemma n77_e_rexp (r x : ℝ) :
    (r : ℂ) * cexp (I * (x : ℂ)) = ((r * Real.cos x : ℝ) : ℂ) + ((r * Real.sin x : ℝ) : ℂ) * I := by
  rw [mul_comm I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; push_cast; ring

lemma n77_e_z_left (r θ : ℝ) {s : ℝ} (hs : s ≤ 0) :
    n77_e_z r θ s = ((s + r * Real.cos θ : ℝ) : ℂ) + ((-(r * Real.sin θ)) : ℝ) * I := by
  have h1 : min s 1 = s := min_eq_left (by linarith)
  have h2 : max 0 s = 0 := max_eq_left hs
  have h3 : min s 0 = s := min_eq_left hs
  have h4 : max s 1 = 1 := max_eq_right (by linarith)
  have ha : θ * (2 * max 0 (min s 1) - 1) = -θ := by rw [h1, h2]; ring
  rw [n77_e_z, ha, h3, h4, n77_e_rexp, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma n77_e_z_right (r θ : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    n77_e_z r θ s = ((1 - s + r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ) : ℝ) * I := by
  have h1 : min s 1 = 1 := min_eq_right hs
  have h2 : max 0 (1 : ℝ) = 1 := max_eq_right (by norm_num)
  have h3 : min s 0 = 0 := min_eq_right (by linarith)
  have h4 : max s 1 = s := max_eq_left hs
  have ha : θ * (2 * max 0 (min s 1) - 1) = θ := by rw [h1, h2]; ring
  rw [n77_e_z, ha, h3, h4, n77_e_rexp]
  push_cast; ring

lemma n77_e_z_mid (r θ : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    n77_e_z r θ s = (r : ℂ) * cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ)) := by
  have e1 : min s 1 = s := min_eq_left h1
  have e2 : max 0 s = s := max_eq_right h0
  have e3 : min s 0 = 0 := min_eq_right h0
  have e4 : max s 1 = 1 := max_eq_right h1
  rw [n77_e_z, e1, e2, e3, e4]
  push_cast; ring

lemma n77_e_z_cont (r θ : ℝ) : Continuous (n77_e_z r θ) := by
  unfold n77_e_z
  have h1 : Continuous fun s : ℝ ↦ max 0 (min s 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  have h2 : Continuous fun s : ℝ ↦ min s 0 := continuous_id.min continuous_const
  have h3 : Continuous fun s : ℝ ↦ max s 1 := continuous_id.max continuous_const
  have h4 : Continuous fun s : ℝ ↦ ((θ * (2 * max 0 (min s 1) - 1) : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.mul ((continuous_const.mul h1).sub continuous_const))
  refine ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul h4))).add
    (continuous_ofReal.comp h2)).sub (continuous_ofReal.comp (h3.sub continuous_const))

lemma n77_e_z_deriv (r θ : ℝ) {s : ℝ} (hs : s ∉ ({0, 1} : Set ℝ)) :
    HasDerivAt (n77_e_z r θ) (n77_e_dz r θ s) s := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
  obtain ⟨hs0, hs1⟩ := hs
  rcases lt_or_gt_of_ne hs0 with h | h
  · -- the lower ray
    have hd : n77_e_dz r θ s = 1 := by simp [n77_e_dz, h.le]
    rw [hd]
    have hf : HasDerivAt (fun y : ℝ ↦ (((r * Real.cos θ : ℝ) : ℂ) +
        ((-(r * Real.sin θ)) : ℝ) * I) + ((y : ℝ) : ℂ)) 1 s :=
      (hasDerivAt_id (s : ℝ)).ofReal_comp.const_add _
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [n77_e_z_left r θ (le_of_lt hy)]; push_cast; ring
  rcases lt_or_gt_of_ne hs1 with h' | h'
  · -- the arc
    have hd : n77_e_dz r θ s =
        (r : ℂ) * cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ)) * (I * ((θ * 2 : ℝ) : ℂ)) := by
      simp [n77_e_dz, not_le.2 h, h'.le]
    rw [hd]
    have hl : HasDerivAt (fun y : ℝ ↦ θ * (2 * y - 1)) (θ * 2) s := by
      have := ((hasDerivAt_id s).const_mul 2).sub_const 1 |>.const_mul θ
      simpa using this
    have hf : HasDerivAt (fun y : ℝ ↦ (r : ℂ) * cexp (I * ((θ * (2 * y - 1) : ℝ) : ℂ)))
        ((r : ℂ) * (cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ)) * (I * ((θ * 2 : ℝ) : ℂ)))) s :=
      ((hl.ofReal_comp.const_mul I).cexp).const_mul _
    rw [← mul_assoc] at hf
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with y hy
    exact n77_e_z_mid r θ hy.1.le hy.2.le
  · -- the upper ray
    have hd : n77_e_dz r θ s = -1 := by
      simp [n77_e_dz, not_le.2 h, not_le.2 h']
    rw [hd]
    have hf : HasDerivAt (fun y : ℝ ↦ (((1 + r * Real.cos θ : ℝ) : ℂ) +
        ((r * Real.sin θ) : ℝ) * I) - ((y : ℝ) : ℂ)) (-1) s := by
      have := (hasDerivAt_id (s : ℝ)).ofReal_comp.const_sub
        (((1 + r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ) : ℝ) * I)
      simpa using this
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with y hy
    rw [n77_e_z_right r θ (le_of_lt hy)]; push_cast; ring

lemma n77_e_z_slit {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθ : θ < π) (s : ℝ) :
    n77_e_z r θ s ∈ slitPlane := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ
  rw [mem_slitPlane_iff]
  rcases le_total s 0 with h | h
  · right
    have him : (n77_e_z r θ s).im = -(r * Real.sin θ) := by
      rw [n77_e_z_left r θ h]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
    rw [him]; exact neg_ne_zero.2 (mul_pos hr hsin).ne'
  rcases le_total s 1 with h' | h'
  · rw [n77_e_z_mid r θ h h', n77_e_rexp]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    set x := θ * (2 * s - 1)
    have hx1 : -π < x := by simp only [x]; nlinarith
    have hx2 : x < π := by simp only [x]; nlinarith
    by_cases hx : x = 0
    · left; rw [hx, Real.cos_zero]; linarith
    · right
      have := (Real.sin_eq_zero_iff_of_lt_of_lt hx1 hx2).not.2 hx
      exact mul_ne_zero hr.ne' this
  · right
    have him : (n77_e_z r θ s).im = r * Real.sin θ := by
      rw [n77_e_z_right r θ h']
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
    rw [him]; exact (mul_pos hr hsin).ne'

lemma n77_e_dz_meas (r θ : ℝ) : Measurable (n77_e_dz r θ) := by
  unfold n77_e_dz
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ measurable_const)
  fun_prop

/-! ### Bounds of the integrand -/

/-- On the rays: `‖g(x + yi)‖ ≤ √2e^{3/2}(−x + d)^{j−1/2}e^{−n(−x + d)}` for `|y| = d`,
`x ≤ −c`. -/
lemma n77_e_ray_le {n r c d : ℝ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d) (hdc : d ≤ c)
    (hr2 : c ^ 2 + d ^ 2 = r ^ 2) (hnd : n * d ≤ 1) (hVd : Vcl * d ≤ r ^ 2) (j : ℕ) {x y : ℝ}
    (hx : x ≤ -c) (hy : |y| = d) :
    ‖n60d_g AV n j ((x : ℂ) + y * I)‖ ≤
      √2 * Real.exp (3 / 2) * ((-x + d) ^ ((j : ℝ) - 1 / 2) * Real.exp (-(n * (-x + d)))) := by
  have hV := Vcl_ge
  have hy2 : y ^ 2 = d ^ 2 := by rw [← sq_abs, hy]
  have hτ0 : (x : ℂ) + y * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rw [this, abs_zero] at hy; linarith
  rw [n60d_norm_g AV n j hτ0, n60d_re_AV_div]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  set u := -x with hu
  have hu0 : c ≤ u := by simp only [u]; linarith
  have hx2 : c ^ 2 ≤ x ^ 2 := by nlinarith
  -- `Re(A₁/τ) ≤ 1/2`
  have hre : Vcl * y / (2 * (x ^ 2 + y ^ 2)) ≤ 1 / 2 := by
    rw [hy2, div_le_iff₀ (by positivity)]
    have : y ≤ d := (le_abs_self y).trans hy.le
    nlinarith
  -- the norm
  have hnorm : ‖(x : ℂ) + y * I‖ = √(u ^ 2 + d ^ 2) := by
    rw [← hy2, Complex.norm_eq_sqrt_sq_add_sq]
    simp [u]
  have hlo : u ≤ ‖(x : ℂ) + y * I‖ := by
    rw [hnorm]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hhi : ‖(x : ℂ) + y * I‖ ≤ u + d := by
    rw [hnorm, Real.sqrt_le_left (by linarith)]; nlinarith
  have hu0' : 0 < u := by linarith
  have hpow : ‖(x : ℂ) + y * I‖ ^ ((j : ℝ) - 1 / 2) ≤ √2 * (u + d) ^ ((j : ℝ) - 1 / 2) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [Nat.cast_zero, zero_sub]
      have h1 := Real.rpow_le_rpow_of_nonpos hu0' hlo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      refine h1.trans ?_
      rw [Real.rpow_neg hu0'.le, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow]
      have hs : √(u + d) ≤ √2 * √u := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      have hsu := Real.sqrt_pos.2 hu0'
      have hsd : 0 < √(u + d) := Real.sqrt_pos.2 (by linarith)
      rw [← div_eq_mul_inv, le_div_iff₀ hsd, inv_mul_eq_div, div_le_iff₀ hsu]
      exact hs
    · have he : 0 ≤ (j : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hhi he
      have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
      have h3 : 0 ≤ (u + d) ^ ((j : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith) _
      nlinarith
  have hexp : Real.exp (Vcl * y / (2 * (x ^ 2 + y ^ 2)) + n * x) ≤
      Real.exp (3 / 2) * Real.exp (-(n * (u + d))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by simp only [u] at *; nlinarith)
  calc Real.exp (Vcl * y / (2 * (x ^ 2 + y ^ 2)) + n * x) * ‖(x : ℂ) + y * I‖ ^ ((j : ℝ) - 1 / 2)
      ≤ (Real.exp (3 / 2) * Real.exp (-(n * (u + d)))) * (√2 * (u + d) ^ ((j : ℝ) - 1 / 2)) :=
        mul_le_mul hexp hpow (by positivity) (by positivity)
    _ = _ := by ring

/-- On the arc: `‖g(re^{iψ})‖ ≤ e^{((V/(2r))² + (nr)²)^{1/2}}·r^{j−1/2}`. -/
lemma n77_e_arc_le {n r : ℝ} (hr : 0 < r) (j : ℕ) (ψ : ℝ) :
    ‖n60d_g AV n j ((r : ℂ) * cexp (I * (ψ : ℂ)))‖ ≤
      Real.exp (√((Vcl / (2 * r)) ^ 2 + (n * r) ^ 2)) * r ^ ((j : ℝ) - 1 / 2) := by
  have hτ0 : (r : ℂ) * cexp (I * (ψ : ℂ)) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hn : ‖(r : ℂ) * cexp (I * (ψ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [n60d_norm_g AV n j hτ0, hn, n77_e_rexp, n60d_re_AV_div]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  gcongr
  have hs := Real.sin_sq_add_cos_sq ψ
  have e : Vcl * (r * Real.sin ψ) / (2 * ((r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2)) =
      Vcl / (2 * r) * Real.sin ψ := by
    have : (r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2 = r ^ 2 := by nlinarith
    rw [this]; field_simp
  rw [e]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (Vcl / (2 * r) * Real.cos ψ - n * r * Real.sin ψ)]

/-! ### The ray integrals -/

/-- `φ(v) = v^{j−1/2}e^{−nv}` on `v > 0`, `0` else. -/
def n77_e_phi (n : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun v ↦ v ^ ((j : ℝ) - 1 / 2) * Real.exp (-(n * v))

lemma n77_e_phi_int {n : ℝ} (hn : 0 < n) (j : ℕ) : Integrable (n77_e_phi n j) := by
  rw [n77_e_phi, integrable_indicator_iff measurableSet_Ioi]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j : ℝ) - 1 / 2) (b := n)
    (by have : (0 : ℝ) ≤ j := by positivity
        linarith) one_pos hn
  refine h.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma n77_e_phi_nonneg (n : ℝ) (j : ℕ) (v : ℝ) : 0 ≤ n77_e_phi n j v := by
  unfold n77_e_phi
  by_cases hv : v ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hv]; exact mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (by positivity)
  · rw [indicator_of_notMem hv]

lemma n77_e_phi_integral {n : ℝ} (hn : 0 < n) (j : ℕ) :
    ∫ v, n77_e_phi n j v = Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2) := by
  rw [n77_e_phi, integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1 / 2) (by positivity) hn
  rw [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring] at h
  rw [h, mul_comm]

lemma n77_e_phi_eq {n : ℝ} (j : ℕ) {v : ℝ} (hv : 0 < v) :
    n77_e_phi n j v = v ^ ((j : ℝ) - 1 / 2) * Real.exp (-(n * v)) := by
  rw [n77_e_phi, indicator_of_mem (mem_Ioi.2 hv)]

/-! ### Lemma P287 (c) -/

set_option maxHeartbeats 1000000 in
/-- `|𝔅_j(A₁, n)| ≤ r^{j+1/2}e^{((V/(2r))² + (nr)²)^{1/2}} + 3Γ(j + ½)n^{−j−1/2}` for `r, n > 0`. -/
theorem n77_e_Bhank_le {n : ℝ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ‖n60d_B AV n j‖ ≤ r ^ ((j : ℝ) + 1 / 2) * Real.exp (√((Vcl / (2 * r)) ^ 2 + (n * r) ^ 2)) +
      3 * (Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2)) := by
  have hV := Vcl_ge
  have hp := Real.pi_gt_three
  -- the angle
  set ε := min (1 / 2) (min (1 / (n * r)) (r / Vcl)) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε3 : ε ≤ 1 / (n * r) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ r / Vcl := (min_le_right _ _).trans (min_le_right _ _)
  set θ := π - Real.arcsin ε with hθdef
  have has0 : 0 < Real.arcsin ε := Real.arcsin_pos.2 hε0
  have has1 : Real.arcsin ε < π / 2 := Real.arcsin_lt_pi_div_two.2 (by linarith)
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  have hθ1 : θ < π := by simp only [θ]; linarith
  have hsθ : Real.sin θ = ε := by
    rw [hθdef, Real.sin_pi_sub, Real.sin_arcsin (by linarith) (by linarith)]
  have hcθ : Real.cos θ = -√(1 - ε ^ 2) := by
    rw [hθdef, Real.cos_pi_sub, Real.cos_arcsin]
  set c := r * √(1 - ε ^ 2) with hcdef
  set d := r * ε with hddef
  have hsq : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsq1 : (1 / 2 : ℝ) ≤ √(1 - ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hc : 0 < c := by positivity
  have hd : 0 < d := by positivity
  have hdc : d ≤ c := by simp only [c, d]; nlinarith
  have hr2 : c ^ 2 + d ^ 2 = r ^ 2 := by simp only [c, d]; rw [mul_pow, hsq]; ring
  have hnd : n * d ≤ 1 := by
    simp only [d]
    have := mul_le_mul_of_nonneg_left hε3 (by positivity : (0 : ℝ) ≤ n * r)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  have hVd : Vcl * d ≤ r ^ 2 := by
    simp only [d]
    have := mul_le_mul_of_nonneg_left hε4 (by positivity : (0 : ℝ) ≤ Vcl * r)
    rw [show Vcl * r * (r / Vcl) = r ^ 2 by field_simp] at this
    linarith
  have hrc : r * Real.cos θ = -c := by rw [hcθ]; ring
  have hrs : r * Real.sin θ = d := by rw [hsθ]
  -- the integrand
  set F : ℝ → ℂ := fun s ↦ n60d_g AV n j (n77_e_z r θ s) * n77_e_dz r θ s with hF
  set K := √2 * Real.exp (3 / 2)
  have hK0 : 0 ≤ K := by positivity
  set Φ := n77_e_phi n j
  have hΦi := n77_e_phi_int hn j
  have hΦ0 := n77_e_phi_nonneg n j
  have hzc := n77_e_z_cont r θ
  have hFm : AEStronglyMeasurable F := by
    have h1 : Continuous fun s ↦ n60d_g AV n j (n77_e_z r θ s) :=
      (n69_e_g_contOn AV n j).comp_continuous hzc (n77_e_z_slit hr hθ0 hθ1)
    exact h1.aestronglyMeasurable.mul (n77_e_dz_meas r θ).aestronglyMeasurable
  -- pointwise bounds
  have hlow : ∀ s ∈ Iic (0 : ℝ), ‖F s‖ ≤ K * Φ ((c + d) - s) := by
    intro s hs
    have hs' : s ≤ 0 := hs
    have hdz : n77_e_dz r θ s = 1 := by simp [n77_e_dz, hs']
    simp only [hF, hdz, mul_one]
    rw [n77_e_z_left r θ hs', hrc, hrs]
    have h := n77_e_ray_le hn hc hd hdc hr2 hnd hVd j (x := s + -c) (y := -d) (by linarith)
      (by rw [abs_neg, abs_of_pos hd])
    rw [show Φ ((c + d) - s) = ((c + d) - s) ^ ((j : ℝ) - 1 / 2) * Real.exp (-(n * ((c + d) - s)))
      from n77_e_phi_eq j (by linarith)]
    convert h using 3 <;> push_cast <;> ring
  have hup : ∀ s ∈ Ioi (1 : ℝ), ‖F s‖ ≤ K * Φ (s + (c + d - 1)) := by
    intro s hs
    have hs' : 1 < s := hs
    have hdz : n77_e_dz r θ s = -1 := by
      simp [n77_e_dz, not_le.2 hs', not_le.2 (show (0 : ℝ) < s by linarith)]
    simp only [hF, hdz, mul_neg, mul_one, norm_neg]
    rw [n77_e_z_right r θ hs'.le, hrc, hrs]
    have h := n77_e_ray_le hn hc hd hdc hr2 hnd hVd j (x := 1 - s + -c) (y := d) (by linarith)
      (abs_of_pos hd)
    rw [show Φ (s + (c + d - 1)) = (s + (c + d - 1)) ^ ((j : ℝ) - 1 / 2) *
      Real.exp (-(n * (s + (c + d - 1)))) from n77_e_phi_eq j (by linarith)]
    convert h using 3 <;> push_cast <;> ring
  set S := √((Vcl / (2 * r)) ^ 2 + (n * r) ^ 2)
  have hmid : ∀ s ∈ Ioc (0 : ℝ) 1, ‖F s‖ ≤ Real.exp S * r ^ ((j : ℝ) - 1 / 2) * (2 * π * r) := by
    intro s hs
    have hdz : n77_e_dz r θ s =
        (r : ℂ) * cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ)) * (I * ((θ * 2 : ℝ) : ℂ)) := by
      simp [n77_e_dz, not_le.2 hs.1, hs.2]
    simp only [hF, hdz]
    rw [n77_e_z_mid r θ hs.1.le hs.2, norm_mul, norm_mul, norm_mul]
    have h1 := n77_e_arc_le (n := n) hr j (θ * (2 * s - 1))
    have h2 : ‖(r : ℂ) * cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ))‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h3 : ‖I * ((θ * 2 : ℝ) : ℂ)‖ ≤ 2 * π := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    rw [← norm_mul, h2]
    calc ‖n60d_g AV n j ((r : ℂ) * cexp (I * ((θ * (2 * s - 1) : ℝ) : ℂ)))‖ *
          (r * ‖I * ((θ * 2 : ℝ) : ℂ)‖)
        ≤ (Real.exp S * r ^ ((j : ℝ) - 1 / 2)) * (r * (2 * π)) := by gcongr
      _ = _ := by ring
  -- integrability
  have hiL : Integrable (fun s ↦ K * Φ ((c + d) - s)) :=
    (hΦi.comp_sub_left (c + d)).const_mul K
  have hiU : Integrable (fun s ↦ K * Φ (s + (c + d - 1))) :=
    (hΦi.comp_add_right (c + d - 1)).const_mul K
  have hFL : IntegrableOn F (Iic 0) :=
    Integrable.mono' hiL.integrableOn hFm.restrict
      ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hlow))
  have hFU : IntegrableOn F (Ioi 1) :=
    Integrable.mono' hiU.integrableOn hFm.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hup))
  have hFM : IntegrableOn F (Ioc 0 1) :=
    Measure.integrableOn_of_bounded (by simp) hFm
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hmid))
  have hFR : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hFM.union hFU
  have hFi : Integrable F := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hFL.union hFR
  -- Lemma P199 (a)
  have hP := n69_e_p199_a_hankel AV hn j hzc (C := {0, 1}) (by simp)
    (fun s hs ↦ n77_e_z_deriv r θ hs) (n77_e_z_slit hr hθ0 hθ1)
    (by
      refine (tendsto_atBot_add_const_right _ (r * Real.cos θ) tendsto_id).congr' ?_
      filter_upwards [eventually_le_atBot 0] with s hs
      rw [n77_e_z_left r θ hs]
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, id]; ring)
    (by
      refine (tendsto_atBot_add_const_right _ (1 + r * Real.cos θ)
        tendsto_neg_atTop_atBot).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      rw [n77_e_z_right r θ hs]
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero]; ring)
    (by
      filter_upwards [eventually_le_atBot 0] with s hs
      rw [n77_e_z_left r θ hs, hrs]; simp; exact hd)
    (by
      filter_upwards [eventually_ge_atTop 1] with s hs
      rw [n77_e_z_right r θ hs, hrs]; simp; exact hd)
    hFi
  -- the three pieces
  have hsplit : ∫ s, F s =
      (∫ s in Iic 0, F s) + ((∫ s in (0 : ℝ)..1, F s) + ∫ s in Ioi 1, F s) := by
    rw [intervalIntegral.integral_interval_add_Ioi hFR hFU,
      intervalIntegral.integral_Iic_add_Ioi hFL hFR]
  have hbL : ‖∫ s in Iic 0, F s‖ ≤
      K * (Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2)) := by
    refine (norm_integral_le_of_norm_le hiL.integrableOn
      ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hlow))).trans ?_
    refine (setIntegral_le_integral hiL (Eventually.of_forall fun s ↦
      mul_nonneg hK0 (hΦ0 _))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_sub_left_eq_self (fun v ↦ Φ v), n77_e_phi_integral hn]
  have hbU : ‖∫ s in Ioi 1, F s‖ ≤
      K * (Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2)) := by
    refine (norm_integral_le_of_norm_le hiU.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hup))).trans ?_
    refine (setIntegral_le_integral hiU (Eventually.of_forall fun s ↦
      mul_nonneg hK0 (hΦ0 _))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add_right_eq_self (fun v ↦ Φ v), n77_e_phi_integral hn]
  have hbM : ‖∫ s in (0 : ℝ)..1, F s‖ ≤ Real.exp S * r ^ ((j : ℝ) - 1 / 2) * (2 * π * r) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun s hs ↦ hmid s (by rwa [uIoc_of_le zero_le_one] at hs))
    simpa using this
  -- assemble
  have hnorm : ‖n60d_B AV n j‖ = (2 * π)⁻¹ * ‖∫ s, F s‖ := by
    rw [← hP, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  set G := Real.Gamma ((j : ℝ) + 1 / 2) * (1 / n) ^ ((j : ℝ) + 1 / 2)
  have hG0 : 0 ≤ G := mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  have htot : ‖∫ s, F s‖ ≤ K * G + Real.exp S * r ^ ((j : ℝ) - 1 / 2) * (2 * π * r) + K * G := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (∫ s in (0 : ℝ)..1, F s) (∫ s in Ioi 1, F s)
    linarith
  have hrp : r ^ ((j : ℝ) - 1 / 2) * r = r ^ ((j : ℝ) + 1 / 2) := by
    rw [show (j : ℝ) + 1 / 2 = ((j : ℝ) - 1 / 2) + 1 by ring, Real.rpow_add_one hr.ne']
  have hK : K ≤ 3 * π := by
    have h2 : √2 ≤ 1.415 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : Real.exp (3 / 2) ≤ 4.49 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp (3 / 2) = Real.exp 1 * √(Real.exp 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; norm_num
      rw [e]
      have hs : √(Real.exp 1) ≤ 1.6488 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      nlinarith [Real.exp_pos 1, Real.sqrt_nonneg (Real.exp 1)]
    have : K ≤ 1.415 * 4.49 := mul_le_mul h2 h3 (by positivity) (by norm_num)
    linarith
  rw [hnorm]
  have hπ : 0 < 2 * π := by positivity
  rw [inv_mul_le_iff₀ hπ]
  have e2 : Real.exp S * r ^ ((j : ℝ) - 1 / 2) * (2 * π * r) =
      2 * π * (r ^ ((j : ℝ) + 1 / 2) * Real.exp S) := by rw [← hrp]; ring
  rw [e2] at htot
  nlinarith [mul_le_mul_of_nonneg_right hK hG0]

end MockTheta.N77
