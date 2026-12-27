module

public import MockTheta.N77S11C
public import MockTheta.LemmaP185
import Mathlib.Tactic

/-!
# v281 Lemma P389 (2c): the contour `Λ_R` for `N_c`

On `Λ_R = {−iπ + se^{iπ/4} : s ≥ 0}`, with `ξ² = e^{(v + iπ)/x}`, `t = −2πix`, `ε = arg x`:

* `n77_s11_xi_right`: `|1 + ξ²| ≥ 0.79|ξ²|` for `0 ≤ ε ≤ 90°`;
* `n77_s11_Etot_right`: `E_tot(v) = E_ε(V₊(v)) − |t|·log|ξ²| ≤ E_ε(v₋) − ½Cl₂(π/3)cos ε − 0.84 s`
  for `0 ≤ ε ≤ 90°`. In `u = s/√2`, `G(u) = E_tot` has
  `G′(u) = −(3π/2)(sin ε + cos ε) − u cos ε + (sin ε − cos ε)log|1 − q|
  − (sin ε + cos ε)arg(1 − q)`,
  `q = e^{−u(1+i)}`, so `G′ ≤ −2.4(sin ε + cos ε) + cos ε·(u − log u)` on `(0, ½]` and
  `G′ ≤ −1.2(sin ε + cos ε)` on `[½, ∞)`;
* `n77_s11_P389_2c` (tagged): these and the `Φ_b` bound `|Φ_b(v)| ≤ Ce^{Cs}|exp(V₊-type/t)|`
  (from `n77_s11_P_right`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7
  MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-! ### `|1 + ξ²|` -/

lemma n77_s11_exp_pi_half : 4.77 ≤ Real.exp (π / 2) := by
  have h := Real.sum_le_exp_of_nonneg (x := π / 2) (by positivity) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hp := Real.pi_gt_d6
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.570796) (show 1.570796 ≤ π / 2 by
    linarith) 2, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.570796) (show 1.570796 ≤ π / 2 by
    linarith) 3, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.570796) (show 1.570796 ≤ π / 2 by
    linarith) 4, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.570796) (show 1.570796 ≤ π / 2 by
    linarith) 5]

lemma n77_s11_one_add_exp_ge {z : ℂ} (h : 0 ≤ Real.cos z.im ∨ π / 2 ≤ z.re) :
    0.79 * Real.exp z.re ≤ ‖1 + cexp z‖ := by
  have hE := Real.exp_pos z.re
  rcases h with h | h
  · have hsq : Real.exp z.re ^ 2 ≤ ‖1 + cexp z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, add_im, one_re, one_im, zero_add, Complex.exp_re, Complex.exp_im]
      have := Real.sin_sq_add_cos_sq z.im
      have : 0 ≤ Real.exp z.re * Real.cos z.im := mul_nonneg hE.le h
      nlinarith
    have := (pow_le_pow_iff_left₀ hE.le (norm_nonneg _) two_ne_zero).1 hsq
    linarith
  · have h1 := norm_sub_norm_le (cexp z) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, Complex.norm_exp, add_comm] at h1
    have h2 : 4.77 ≤ Real.exp z.re := n77_s11_exp_pi_half.trans (Real.exp_le_exp.2 h)
    linarith

/-- `|1 + ξ²| ≥ 0.79|ξ²|` on `Λ_R`, `0 ≤ arg x ≤ 90°`. -/
lemma n77_s11_xi_right (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 2) {s : ℝ}
    (hs : 0 ≤ s) :
    0.79 * ‖cexp ((-(π * I) + s * cexp ((π / 4 : ℝ) * I) + π * I) / x)‖ ≤
      ‖1 + cexp ((-(π * I) + s * cexp ((π / 4 : ℝ) * I) + π * I) / x)‖ := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  have hxr : 0 ≤ x.re := by
    rw [← Complex.norm_mul_cos_arg]
    exact mul_nonneg hn.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩)
  have hxi : 0 ≤ x.im := by
    rw [← Complex.norm_mul_sin_arg]
    exact mul_nonneg hn.le (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))
  rw [Complex.norm_exp]
  apply n77_s11_one_add_exp_ge
  set k := s * (√2 / 2) / ‖x‖ ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have e : (-(π * I) + s * cexp ((π / 4 : ℝ) * I) + π * I) =
      ((s * (√2 / 2) : ℝ) : ℂ) * (1 + I) := by
    rw [n77_s11_exp_pi_four]; push_cast; ring
  rw [e]
  have hre : (((s * (√2 / 2) : ℝ) : ℂ) * (1 + I) / x).re = k * (x.re + x.im) := by
    rw [n74_f_div_re]; simp [hk]; ring
  have him : (((s * (√2 / 2) : ℝ) : ℂ) * (1 + I) / x).im = k * (x.re - x.im) := by
    rw [div_im]; simp [hk, Complex.normSq_eq_norm_sq]; ring
  rw [hre, him]
  by_cases hc : |k * (x.re - x.im)| ≤ π / 2
  · left
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le (k * (x.re - x.im))],
      by linarith [le_abs_self (k * (x.re - x.im))]⟩
  · right
    push_neg at hc
    have : |k * (x.re - x.im)| ≤ k * (x.re + x.im) := by
      rw [abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hk0
    linarith

/-! ### `E_tot` on `Λ_R` -/

/-- `v(u) = −iπ + u(1 + i)`. -/
def n77_s11_vR (z : ℂ) : ℂ := -(π * I) + z * (1 + I)

lemma n77_s11_vR_re (u : ℝ) : (n77_s11_vR u).re = u := by simp [n77_s11_vR]

lemma n77_s11_vR_im (u : ℝ) : (n77_s11_vR u).im = -π + u := by simp [n77_s11_vR]

lemma n77_s11_hasDerivAt_vR (z : ℂ) : HasDerivAt n77_s11_vR (1 + I) z :=
  (((hasDerivAt_id' z).mul_const (1 + I)).const_add (-(π * I))).congr_deriv (by ring)

/-- `1 + e^{−v(u)} = 1 − q`, `q = e^{−u(1+i)}`. -/
lemma n77_s11_q_eq (u : ℝ) : cexp (-n77_s11_vR u) = -cexp (-((u : ℂ) * (1 + I))) := by
  rw [n77_s11_vR, show -(-(π * I) + (u : ℂ) * (1 + I)) = π * I + -((u : ℂ) * (1 + I)) by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n77_s11_q_norm (u : ℝ) : ‖cexp (-((u : ℂ) * (1 + I)))‖ = Real.exp (-u) := by
  rw [Complex.norm_exp]; simp

lemma n77_s11_q_re (u : ℝ) :
    (cexp (-((u : ℂ) * (1 + I)))).re = Real.exp (-u) * Real.cos u := by
  rw [Complex.exp_re]; simp

/-- `G(u) = E_ε(V₊(v(u))) − 2πu(sin ε + cos ε)`. -/
def n77_s11_G (ε u : ℝ) : ℝ :=
  n77_s11_E ε (n74_f_Vp (n77_s11_vR u)) - 2 * π * u * (Real.sin ε + Real.cos ε)

lemma n77_s11_G_zero (ε : ℝ) : n77_s11_G ε 0 = Real.sin ε * (π ^ 2 / 12) := by
  have hpi := Real.pi_pos
  have hv : n77_s11_vR ((0 : ℝ) : ℂ) = -(π * I) := by simp [n77_s11_vR]
  have hV : n74_f_Vp (-(π * I)) = (π : ℂ) ^ 2 / 12 := by
    have h := n77_s11_Vp_eq (-(π * I))
    rw [h, n77_s10_Vp, neg_neg, show n77_s10_V (π * I) = n74_f_V ((π : ℝ) * I) from rfl,
      n74_f_V_axis (by linarith) le_rfl, show π + π = 0 + 2 * π by ring, Cl2_periodic,
      Cl2_zero]
    push_cast; ring
  rw [n77_s11_G, hv, hV, n77_s11_E]
  simp only [div_re, div_im]
  norm_num
  ring_nf
  simp [pow_two]

lemma n77_s11_G_cont (ε : ℝ) : ContinuousOn (n77_s11_G ε) (Ici 0) := by
  have hL : ContinuousOn (fun u : ℝ ↦ Li2c (-cexp (-n77_s11_vR u))) (Ici 0) := by
    have hc : ContinuousOn (fun u : ℝ ↦ V210.Li2 (-cexp (-n77_s11_vR u))) (Ici 0) := by
      refine continuousOn_Li2.comp (by unfold n77_s11_vR; fun_prop) fun u hu ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, n77_s11_q_eq, neg_neg, n77_s11_q_norm]
      exact Real.exp_le_one_iff.2 (by simp only [mem_Ici] at hu; linarith)
    refine hc.congr fun u hu ↦ n49_Li2c_eq_Li2_disc ?_
    rw [n77_s11_q_eq, neg_neg, n77_s11_q_norm]
    exact Real.exp_le_one_iff.2 (by simp only [mem_Ici] at hu; linarith)
  have hF : ContinuousOn (fun u : ℝ ↦ n74_f_Vp (n77_s11_vR u)) (Ici 0) := by
    unfold n74_f_Vp
    exact ((by unfold n77_s11_vR; fun_prop : Continuous fun u : ℝ ↦
      n77_s11_vR u ^ 2 / 4 + (π : ℂ) ^ 2 / 6).continuousOn).add hL
  unfold n77_s11_G n77_s11_E
  exact ((continuous_const.continuousOn.mul (Complex.continuous_re.comp_continuousOn hF)).sub
    (continuous_const.continuousOn.mul (Complex.continuous_im.comp_continuousOn hF))).sub
    (by fun_prop)

/-- `G′(u)`. -/
def n77_s11_Gd (ε u : ℝ) : ℝ :=
  n77_s11_E ε ((1 + I) * n74_f_Vp1 (n77_s11_vR u)) - 2 * π * (Real.sin ε + Real.cos ε)

lemma n77_s11_hasDerivAt_G (ε : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (n77_s11_G ε) (n77_s11_Gd ε u) u := by
  have hF : HasDerivAt (fun z ↦ n74_f_Vp (n77_s11_vR z)) (n74_f_Vp1 (n77_s11_vR u) * (1 + I))
      (u : ℂ) := (n74_f_hasDerivAt_Vp (by rw [n77_s11_vR_re]; exact hu)).comp _
        (n77_s11_hasDerivAt_vR _)
  have hre := hF.real_of_complex
  have him := (hF.const_mul (-I)).real_of_complex
  have h := ((hre.const_mul (Real.sin ε)).sub (him.const_mul (Real.cos ε))).sub
    (((hasDerivAt_id u).const_mul (2 * π)).mul_const (Real.sin ε + Real.cos ε))
  unfold n77_s11_G n77_s11_Gd n77_s11_E
  convert h using 1
  · ext v; simp
  · simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, one_re, one_im, add_re, add_im]
    ring

/-- The bound `G′ ≤ −2.4(sin ε + cos ε) + cos ε·(−log|1 − q|)`. -/
lemma n77_s11_Gd_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 2) {u : ℝ} (hu : 0 < u) :
    n77_s11_Gd ε u ≤ -(2.4 * (Real.sin ε + Real.cos ε)) +
      Real.cos ε * -Real.log ‖1 + cexp (-n77_s11_vR u)‖ := by
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  set z := 1 + cexp (-n77_s11_vR u) with hz
  have hq := n77_s11_q_eq u
  have hqn := n77_s11_q_norm u
  have hqr := n77_s11_q_re u
  have he1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hcos := Real.cos_le_one u
  have hzre : 0 ≤ z.re := by
    rw [hz, hq]; simp only [add_re, one_re, neg_re, hqr]
    nlinarith [Real.exp_pos (-u), Real.neg_one_le_cos u]
  have harg : |arg z| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hzre
  have hzn : ‖z‖ ≤ 2 := by
    rw [hz, hq]
    calc ‖1 + -cexp (-((u : ℂ) * (1 + I)))‖ ≤ ‖(1 : ℂ)‖ + ‖-cexp (-((u : ℂ) * (1 + I)))‖ :=
          norm_add_le _ _
      _ ≤ 2 := by rw [norm_one, norm_neg, hqn]; linarith
  have hzpos : 0 < ‖z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (-((u : ℂ) * (1 + I))))
    rw [norm_one, hqn] at this
    rw [hz, hq, ← sub_eq_add_neg]; linarith
  have hL2 : Real.log ‖z‖ ≤ Real.log 2 := Real.log_le_log hzpos hzn
  have hl2 := Real.log_two_lt_d9
  have hp := Real.pi_gt_d6
  have hlog : Complex.log z = Real.log ‖z‖ + arg z * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have hd : n77_s11_Gd ε u = -(3 * π / 2) * (Real.sin ε + Real.cos ε) - u * Real.cos ε +
      (Real.sin ε - Real.cos ε) * Real.log ‖z‖ - (Real.sin ε + Real.cos ε) * arg z := by
    rw [n77_s11_Gd, n74_f_Vp1, ← hz, hlog, n77_s11_E]
    simp only [mul_re, mul_im, add_re, add_im, one_re, one_im, I_re, I_im, div_re, div_im,
      ofReal_re, ofReal_im, n77_s11_vR_re, n77_s11_vR_im]
    norm_num
    ring
  rw [hd]
  have h1' : -(Real.sin ε + Real.cos ε) * arg z ≤ (Real.sin ε + Real.cos ε) * (π / 2) := by
    have := neg_abs_le (arg z)
    nlinarith
  have h2' : (Real.sin ε - Real.cos ε) * Real.log ‖z‖ ≤
      Real.sin ε * Real.log 2 + Real.cos ε * -Real.log ‖z‖ := by
    nlinarith
  have h3 : 0 ≤ u * Real.cos ε := mul_nonneg hu.le hc
  nlinarith

/-- `−log|1 − q| ≤ u − log u` for `0 < u`. -/
lemma n77_s11_mlog_small {u : ℝ} (hu : 0 < u) :
    -Real.log ‖1 + cexp (-n77_s11_vR u)‖ ≤ u - Real.log u := by
  have h1 : u * Real.exp (-u) ≤ ‖1 + cexp (-n77_s11_vR u)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (-((u : ℂ) * (1 + I))))
    rw [norm_one, n77_s11_q_norm] at this
    rw [n77_s11_q_eq, ← sub_eq_add_neg]
    have : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
      have := Real.add_one_le_exp u
      have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-u)]
    linarith
  have hp : 0 < u * Real.exp (-u) := by positivity
  have := Real.log_le_log hp h1
  rw [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  linarith

/-- `−log|1 − q| ≤ 1.2` for `u ≥ ½`. -/
lemma n77_s11_mlog_large {u : ℝ} (hu : 1 / 2 ≤ u) :
    -Real.log ‖1 + cexp (-n77_s11_vR u)‖ ≤ 1.2 := by
  have h1 : Real.exp (-1.2) ≤ ‖1 + cexp (-n77_s11_vR u)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (-((u : ℂ) * (1 + I))))
    rw [norm_one, n77_s11_q_norm] at this
    rw [n77_s11_q_eq, ← sub_eq_add_neg]
    have ha : Real.exp (-u) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
    have hb : 1.625 ≤ Real.exp (1 / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num); norm_num at this
      linarith
    have hc : 2.92 ≤ Real.exp 1.2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1.2) (by norm_num); norm_num at this
      linarith
    have hd : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
    have he : Real.exp (-1.2) * Real.exp 1.2 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(1 / 2)), Real.exp_pos (-1.2)]
  have := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at this
  linarith

/-- `G` with continuous endpoints: comparison on `[p, q]`. -/
lemma n77_s11_sub_le {φ ψ φ' ψ' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hφc : ContinuousOn φ (Icc p q)) (hψc : ContinuousOn ψ (Icc p q))
    (hφ : ∀ s ∈ Ioo p q, HasDerivAt φ (φ' s) s) (hψ : ∀ s ∈ Ioo p q, HasDerivAt ψ (ψ' s) s)
    (h : ∀ s ∈ Ioo p q, φ' s ≤ ψ' s) : φ q - φ p ≤ ψ q - ψ p := by
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc p q) (f := fun s ↦ φ s - ψ s)
    (hφc.sub hψc) (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact ((hφ s hs).sub (hψ s hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      show deriv (φ - ψ) s ≤ 0
      rw [((hφ s hs).sub (hψ s hs)).deriv]; linarith [h s hs])
  have := ha ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  simp only at this
  linarith

lemma n77_s11_neg_mul_log_le {u : ℝ} (hu : 0 < u) : -(u * Real.log u) ≤ 0.368 := by
  have h := Real.log_le_sub_one_of_pos (x := u⁻¹ / Real.exp 1) (by positivity)
  rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_inv] at h
  have he := Real.exp_one_gt_d9
  have h2 : -Real.log u ≤ u⁻¹ / Real.exp 1 := by linarith
  have h3 : u * -Real.log u ≤ u * (u⁻¹ / Real.exp 1) := mul_le_mul_of_nonneg_left h2 hu.le
  rw [show u * (u⁻¹ / Real.exp 1) = 1 / Real.exp 1 by field_simp] at h3
  have h4 : 1 / Real.exp 1 ≤ 0.368 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  linarith

/-- **`G(U) − G(0) ≤ 0.493 cos ε − 1.2U`** for `0 ≤ ε ≤ 90°`, `U ≥ 0`. -/
theorem n77_s11_G_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 2) {U : ℝ} (hU : 0 ≤ U) :
    n77_s11_G ε U - n77_s11_G ε 0 ≤ 0.493 * Real.cos ε - 1.2 * U := by
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsc : 1 ≤ Real.sin ε + Real.cos ε := by
    have := Real.sin_sq_add_cos_sq ε
    have hs1 := Real.sin_le_one ε
    have hc1 := Real.cos_le_one ε
    nlinarith
  have hGc := n77_s11_G_cont ε
  -- on `[0, a]`, `a = min U ½`
  set a := min U (1 / 2) with ha
  have ha0 : 0 ≤ a := le_min hU (by norm_num)
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  set ψ : ℝ → ℝ := fun u ↦ -(2.4 * (Real.sin ε + Real.cos ε)) * u +
    Real.cos ε * (u ^ 2 / 2 + u - u * Real.log u) with hψ
  have hstep1 : n77_s11_G ε a - n77_s11_G ε 0 ≤ ψ a - ψ 0 := by
    refine n77_s11_sub_le ha0 (hGc.mono fun u hu ↦ hu.1) (by
      simp only [hψ]
      exact (Continuous.continuousOn (by
        have := Real.continuous_mul_log
        fun_prop)))
      (fun u hu ↦ n77_s11_hasDerivAt_G ε hu.1)
      (ψ' := fun u ↦ -(2.4 * (Real.sin ε + Real.cos ε)) + Real.cos ε * (u - Real.log u))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu0 : u ≠ 0 := hu.1.ne'
      have h := (((hasDerivAt_id u).const_mul (-(2.4 * (Real.sin ε + Real.cos ε)))).add
        (((((hasDerivAt_pow 2 u).div_const 2).add (hasDerivAt_id u)).sub
          ((hasDerivAt_id u).mul (Real.hasDerivAt_log hu0))).const_mul (Real.cos ε)))
      convert h using 1
      · funext y; simp only [hψ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
      · simp only [id]
        field_simp
        ring
    · have := n77_s11_Gd_le h0 h1 hu.1
      have := mul_le_mul_of_nonneg_left (n77_s11_mlog_small hu.1) hc
      linarith
  have hψa : ψ a - ψ 0 ≤ 0.493 * Real.cos ε - 1.2 * a := by
    simp only [hψ, mul_zero, zero_add, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, Real.log_zero]
    rcases eq_or_lt_of_le ha0 with h | h
    · rw [← h]; simp; positivity
    have hml := n77_s11_neg_mul_log_le h
    have : a ^ 2 / 2 + a - a * Real.log a ≤ 0.125 + a + 0.368 := by nlinarith
    have := mul_le_mul_of_nonneg_left this hc
    nlinarith
  rcases le_total U (1 / 2) with hU1 | hU1
  · have : a = U := min_eq_left hU1
    rw [this] at hstep1 hψa
    linarith
  · have haU : a = 1 / 2 := min_eq_right hU1
    rw [haU] at hstep1 hψa
    have hstep2 : n77_s11_G ε U - n77_s11_G ε (1 / 2) ≤
        (-(1.2 * (Real.sin ε + Real.cos ε))) * U -
          (-(1.2 * (Real.sin ε + Real.cos ε))) * (1 / 2) := by
      refine n77_s11_sub_le hU1 (hGc.mono fun u hu ↦ by
          simp only [mem_Ici]; linarith [hu.1]) (by fun_prop)
        (fun u hu ↦ n77_s11_hasDerivAt_G ε (by linarith [hu.1]))
        (ψ' := fun _ ↦ -(1.2 * (Real.sin ε + Real.cos ε)))
        (fun u _ ↦ (hasDerivAt_id u).const_mul _ |>.congr_deriv (by simp)) (fun u hu ↦ ?_)
      have := n77_s11_Gd_le h0 h1 (u := u) (by linarith [hu.1])
      have := mul_le_mul_of_nonneg_left (n77_s11_mlog_large (u := u) hu.1.le) hc
      linarith
    nlinarith

/-- `E_tot` on `Λ_R`: `E_ε(V₊(v)) − |t|log|ξ²| ≤ E_ε(v₋) − ½Cl₂(π/3)cos ε − 0.84 s`. -/
theorem n77_s11_Etot_right (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 2) {s : ℝ}
    (hs : 0 ≤ s) {v : ℂ} (hv : v = -(π * I) + s * cexp ((π / 4 : ℝ) * I)) :
    n77_s11_E (arg x) (n74_f_Vp v) - ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
      n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 1 / 2 * Cl2 (π / 3) * Real.cos (arg x) -
        0.84 * s := by
  have hpi := Real.pi_pos
  set U := s * (√2 / 2) with hU
  have hU0 : 0 ≤ U := by positivity
  have hvU : v = n77_s11_vR U := by
    rw [hv, n77_s11_vR, n77_s11_exp_pi_four, hU]; push_cast; ring
  have hG := n77_s11_G_le h0 h1 hU0
  rw [n77_s11_G_zero, n77_s11_G] at hG
  rw [n77_s11_log_xi hx0, hvU, n77_s11_vR_re, n77_s11_vR_im, n77_s11_E_vm]
  have hc : 0 ≤ Real.cos (arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hCl := n74_d_Cl2_ge
  have h2 : 1.41 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have : 0.84 * s ≤ 1.2 * U := by rw [hU]; nlinarith
  have := mul_le_mul_of_nonneg_left hCl hc
  nlinarith

/-- **v281 Lemma P389 (2c)**: for `0 < arg x ≤ ε_max < 90°`, `0 < |x| ≤ r₀`, on
`Λ_R = {−iπ + se^{iπ/4} : s ≥ 0}`, with `ξ² = e^{(v + iπ)/x}`, `t = −2πix`, `ε = arg x`:
`|1 + ξ²| ≥ 0.79|ξ²|`, `|Φ_b(v)| ≤ Ce^{Cs}|exp((v²/2 + π²/6 + Li₂(−e^{−v}))/t)|`, and
`E_tot(v) = E_ε(V₊(v)) − |t|log|ξ²| ≤ E_ε(v₋) − 0.13 Cl₂(π/3)cos ε − c₁s`, `c₁ = 0.84`.

Scope: `Φ_b(v) = n74_f_P x v`, `Li₂ = Li2c`, `r₀ = min(¼, ½cos ε_max)`; the sector
`0 < arg x ≤ ε_max` (the text: `25° ≤ ε ≤ ε_max`). The deformation of `v120`'s `Λ` itself (no
pole crossed, vanishing arcs) is not included.
[formalises: v281 Lemma P389 (2c)] -/
theorem n77_s11_P389_2c {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ C r₀ c₁ : ℝ, 0 < r₀ ∧ 0 < c₁ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∀ s : ℝ, 0 ≤ s → ∀ v : ℂ, v = -(π * I) + s * cexp ((π / 4 : ℝ) * I) →
        0.79 * ‖cexp ((v + π * I) / x)‖ ≤ ‖1 + cexp ((v + π * I) / x)‖ ∧
        ‖n74_f_P x v‖ ≤ C * Real.exp (C * s) *
          ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖ ∧
        n77_s11_E (arg x) (n74_f_Vp v) -
            ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
          n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 0.13 * Cl2 (π / 3) * Real.cos (arg x) -
            c₁ * s := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  set K := Real.exp ((30 * n77_p9_kap εm + 3) * π) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by have := n77_p9_kap_ge εm; positivity)
  refine ⟨K, min (1 / 4) (Real.cos εm / 2), 0.84, lt_min (by norm_num) (by positivity),
    by norm_num, fun x hx0 h0 h1 hx s hs v hv ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hv]; exact n77_s11_xi_right hx0 h0.le (by linarith) hs
  · have h2 : 1.41 ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hvre : v.re = s * (√2 / 2) := by
      rw [hv, n77_s11_exp_pi_four]; simp
    have hvim : v.im = -π + s * (√2 / 2) := by
      rw [hv, n77_s11_exp_pi_four]; simp
    have hs2 : s * (√2 / 2) ≤ s := by
      have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hP := n77_s11_P_right hεm hx0 h0 h1 hx (w := v) (by rw [hvre]; positivity)
      (by rw [hvim]; have : 0 ≤ s * (√2 / 2) := by positivity
          linarith)
      (fun h ↦ by rw [hvim] at h; rw [hvre]; linarith)
    refine hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) (by positivity)) (norm_nonneg _))
    rw [hvim]
    nlinarith
  · have := n77_s11_Etot_right hx0 h0.le (by linarith) hs hv
    have hCl := n74_d_Cl2_ge
    have hcx : 0 ≤ Real.cos (arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Cl2 (π / 3)) hcx
    nlinarith

end MockTheta.N77
