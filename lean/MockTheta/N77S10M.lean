module

public import MockTheta.N77S10Ctr
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3c) on the radius: the bound for `M_c`

`n77_s10_M_le`: at `x = iT/(2π)`, `0 < T ≤ 1`, `c ≤ 0`, `a = −2cT`:
`|M_c| ≤ C_M·T^{−1/2}·(1 + a)·e^{g(a)/T}` with `g(a) = sup_{x ≥ 0}(ax/2 − I₂(x))`
(`C_M = e^{1/48}e^{5/4}(40e^{3/50} + 8)`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.V189 MockTheta.N74 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

/-- `(ax/2 − I₂(x))/T ≤ g(a)/T − max(0, x − a − 2)/(2T)` for `T > 0`, `a, x ≥ 0`. -/
lemma n77_s10_env_T {T a x : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (a * x / 2 - n77_s10_I2 x) / T ≤ n77_s10_g a / T - max 0 (x - (a + 2)) / (2 * T) := by
  rcases le_total x (a + 2) with h | h
  · have h1 := n77_s10_le_g ha hx
    have h2 : (a * x / 2 - n77_s10_I2 x) / T ≤ n77_s10_g a / T :=
      div_le_div_of_nonneg_right h1 hT.le
    rw [max_eq_left (by linarith), zero_div, sub_zero]
    exact h2
  · have h1 := n77_s10_tail ha h
    have h2 := n77_s10_le_g ha (show 0 ≤ a + 2 by linarith)
    have h3 : (a * x / 2 - n77_s10_I2 x) / T ≤ (n77_s10_g a - (x - (a + 2)) / 2) / T :=
      div_le_div_of_nonneg_right (by linarith) hT.le
    rw [max_eq_right (by linarith)]
    have e : (n77_s10_g a - (x - (a + 2)) / 2) / T = n77_s10_g a / T - (x - (a + 2)) / (2 * T) := by
      field_simp
    linarith

/-- `∫₀^∞ e^{−κ max(0, r − L)} dr = L + 1/κ`. -/
lemma n77_s10_integral_maxexp {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    IntegrableOn (fun r ↦ Real.exp (-κ * max 0 (r - L))) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-κ * max 0 (r - L)) = L + 1 / κ := by
  have hcont : Continuous fun r : ℝ ↦ Real.exp (-κ * max 0 (r - L)) := by fun_prop
  have h1 : IntegrableOn (fun r ↦ Real.exp (-κ * max 0 (r - L))) (Ioc 0 L) :=
    hcont.integrableOn_Ioc
  have heq : EqOn (fun r ↦ Real.exp (-κ * max 0 (r - L)))
      (fun r ↦ Real.exp (κ * L) * Real.exp (-κ * r)) (Ioi L) := fun r hr ↦ by
    simp only
    rw [max_eq_right (by have : L < r := hr; linarith), ← Real.exp_add]; ring_nf
  have h2' : IntegrableOn (fun r ↦ Real.exp (κ * L) * Real.exp (-κ * r)) (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by linarith : -κ < 0) L).const_mul _
  have h2 : IntegrableOn (fun r ↦ Real.exp (-κ * max 0 (r - L))) (Ioi L) :=
    h2'.congr_fun heq.symm measurableSet_Ioi
  have hU := Ioc_union_Ioi_eq_Ioi hL
  refine ⟨hU ▸ h1.union h2, ?_⟩
  rw [← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]
  have e1 : ∫ r in Ioc 0 L, Real.exp (-κ * max 0 (r - L)) = L := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1 : ℝ)) fun r hr ↦ by
      simp only; rw [max_eq_left (by linarith [hr.2]), mul_zero, Real.exp_zero]]
    simp [hL]
  have e2 : ∫ r in Ioi L, Real.exp (-κ * max 0 (r - L)) = 1 / κ := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_exp_mul_Ioi (by linarith) L, ← mul_div_assoc, mul_neg, ← Real.exp_add]
    field_simp
    simp
  rw [e1, e2]

/-- The integrand on the horizontal left ray. -/
lemma n77_s10_left_ray {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {c : ℝ} (hc : c ≤ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖z9_F (n77_s10_x T) (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (n77_s10_y0 T + r * cexp ((3 * π / 4 : ℝ) * I)) * cexp ((3 * π / 4 : ℝ) * I)‖ ≤
      2 * Real.exp (5 / 4) * Real.exp (π ^ 2 / (12 * T) + n77_s10_g (-2 * c * T) / T) *
        Real.exp (-(n77_s10_rho T / (2 * T)) * max 0 (r - (-2 * c * T + 2) / n77_s10_rho T)) := by
  have hρ := n77_s10_rho_pos hT
  set a := -2 * c * T with ha_def
  have ha : 0 ≤ a := by rw [ha_def]; nlinarith
  set X := n77_s10_rho T * r with hX
  have hX0 : 0 ≤ X := mul_nonneg hρ.le hr
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, n77_s10_pt1 hT, n77_s10_exp_t3, ← hX]
  have hW : n77_s10_wp + (X : ℂ) * -1 = -(X : ℂ) + n77_s10_wp := by ring
  rw [hW]
  have hre : (-(X : ℂ) + n77_s10_wp).re = -X := by simp [n77_s10_wp]
  have him : (-(X : ℂ) + n77_s10_wp).im = 2 * π / 3 := by simp [n77_s10_wp]
  refine (n77_s10_F_left hT hT1 c (by rw [hre]; linarith) him.le).trans ?_
  rw [mul_assoc (2 * Real.exp (5 / 4)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  -- identify the exponent with `π²/12 − I₂(X)`
  have hU := n77_s10_mem_Uslit X
  have hz : ‖-cexp (-(X : ℂ) + n77_s10_wp)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, hre]; exact Real.exp_le_one_iff.2 (by linarith)
  have hz1 : -cexp (-(X : ℂ) + n77_s10_wp) ≠ 1 := by
    intro h
    have := hU
    change 1 - -cexp (-(X : ℂ) + n77_s10_wp) ∈ slitPlane at this
    rw [h, sub_self] at this
    exact zero_notMem_slitPlane this
  have hI2 : n77_s10_I2 X = π ^ 2 / 12 + ((-(X : ℂ) + n77_s10_wp) ^ 2).re / 4 +
      (li2 (-cexp (-(X : ℂ) + n77_s10_wp))).re := by
    rw [n77_s10_I2, n77_s10_V, Li2c_eq_Li2 hz hz1, show V210.Li2 = li2 from rfl]
    simp only [sub_re, neg_re, div_ofNat_re]
    ring
  have hcT : c = -(a / (2 * T)) := by rw [ha_def]; field_simp
  have henv := n77_s10_env_T hT ha hX0
  have e1 : (-((-(X : ℂ) + n77_s10_wp) ^ 2).re / 4 -
      (li2 (-cexp (-(X : ℂ) + n77_s10_wp))).re) / T + c * (-(X : ℂ) + n77_s10_wp).re =
      π ^ 2 / (12 * T) + (a * X / 2 - n77_s10_I2 X) / T := by
    rw [hre, hI2, hcT]; field_simp; ring
  rw [e1]
  have e2 : max 0 (X - (a + 2)) / (2 * T) =
      n77_s10_rho T / (2 * T) * max 0 (r - (a + 2) / n77_s10_rho T) := by
    rcases le_total r ((a + 2) / n77_s10_rho T) with h | h
    · have h' : X ≤ a + 2 := by
        rw [hX]; rw [le_div_iff₀ hρ] at h; linarith
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; simp
    · have h' : a + 2 ≤ X := by
        rw [hX]; rw [div_le_iff₀ hρ] at h; linarith
      rw [max_eq_right (by linarith), max_eq_right (by linarith), hX]
      field_simp
  have : π ^ 2 / (12 * T) + n77_s10_g a / T +
      -(n77_s10_rho T / (2 * T)) * max 0 (r - (a + 2) / n77_s10_rho T) =
      π ^ 2 / (12 * T) + (n77_s10_g a / T - max 0 (X - (a + 2)) / (2 * T)) := by rw [e2]; ring
  rw [this]
  linarith

/-- The integrand on the right ray. -/
lemma n77_s10_right_ray {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {c : ℝ} (hc : c ≤ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    ‖z9_F (n77_s10_x T) (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (n77_s10_y0 T + r * cexp ((π / 12 : ℝ) * I)) * cexp ((π / 12 : ℝ) * I)‖ ≤
      2 * Real.exp (5 / 4) * Real.exp (π ^ 2 / (12 * T) + 3 / 50) *
        Real.exp (-(n77_s10_rho T / 20) * r) := by
  have hρ := n77_s10_rho_pos hT
  set X := n77_s10_rho T * r with hX
  have hX0 : 0 ≤ X := mul_nonneg hρ.le hr
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, n77_s10_pt1 hT, n77_s10_exp_t2, ← hX,
    ← n77_s10_wr]
  refine (n77_s10_F_right hT hT1 hc (by rw [n77_s10_wr_re]; linarith)
    (n77_s10_wr_im_ge hX0)).trans ?_
  rw [n77_s10_f_eq hX0, mul_assoc (2 * Real.exp (5 / 4)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  obtain ⟨h1, h2⟩ := n77_s10_f_le hX0
  have e : π ^ 2 / (12 * T) = π ^ 2 / 12 / T := by field_simp
  rcases le_total X (6 / 5) with h | h
  · have : n77_s10_f X / T ≤ π ^ 2 / 12 / T := by gcongr
    have : 0 ≤ 3 / 50 + -(n77_s10_rho T / 20) * r := by rw [hX] at h; nlinarith
    linarith
  · have h3 := h2 h
    have : n77_s10_f X / T ≤ (π ^ 2 / 12 - (X - 6 / 5) / 20) / T := by gcongr
    have h4 : (X - 6 / 5) / 20 ≤ (X - 6 / 5) / 20 / T := by
      rw [le_div_iff₀ hT]; nlinarith
    rw [sub_div] at this
    have e2 : 3 / 50 + -(n77_s10_rho T / 20) * r = -((X - 6 / 5) / 20) := by rw [hX]; ring
    linarith

lemma n77_s10_integral_exp {K κ : ℝ} (hκ : 0 < κ) :
    ∫ r in Ioi (0 : ℝ), K * Real.exp (-κ * r) = K / κ := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

lemma n77_s10_integrable_exp {K κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun r ↦ K * Real.exp (-κ * r)) (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul K

/-- The constant `C_M = e^{1/48}e^{5/4}(40e^{3/50} + 8)`. -/
def n77_s10_CM : ℝ := Real.exp (1 / 48) * Real.exp (5 / 4) * (40 * Real.exp (3 / 50) + 8)

lemma n77_s10_CM_pos : 0 < n77_s10_CM := by unfold n77_s10_CM; positivity

lemma n77_s10_norm_expA {T : ℝ} (hT : 0 < T) (c : ℝ) :
    ‖cexp (-(π ^ 2 / (12 * z7_t (n77_s10_x T)) + I * π * c -
      z7_t (n77_s10_x T) * (1 / 48 + c / 2)))‖ =
      Real.exp (-(π ^ 2 / (12 * T)) + T / 48 + c * T / 2) := by
  rw [n77_s10_z7t, Complex.norm_exp]
  congr 1
  have e : -((π : ℂ) ^ 2 / (12 * T) + I * π * c - T * (1 / 48 + c / 2)) =
      ((-(π ^ 2 / (12 * T)) + T / 48 + c * T / 2 : ℝ) : ℂ) + ((-(π * c)) : ℝ) * I := by
    push_cast; ring
  rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **Lemma P389 (3c) on the radius, the bound for `M`**:
`|M_c| ≤ C_M·T^{−1/2}·(1 + a)·e^{g(a)/T}` for `0 < T ≤ 1`, `c ≤ 0`, `a = −2cT`. -/
theorem n77_s10_M_le {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {c : ℝ} (hc : c ≤ 0) :
    ‖cM (n77_s10_x T) c‖ ≤ n77_s10_CM / √T * (1 + -2 * c * T) *
      Real.exp (n77_s10_g (-2 * c * T) / T) := by
  have hx := n77_s10_x_im_pos hT
  have hρ := n77_s10_rho_pos hT
  set a := -2 * c * T with ha_def
  have ha : 0 ≤ a := by rw [ha_def]; nlinarith
  have hg := n77_s10_g_nonneg ha
  set u := c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T))
  have hβ := n77_s10_arg_b hT
  have hpi := Real.pi_pos
  have hP := (z9_lemmaP99_ii hx c).2 (n77_s10_y0 T) (11 * π / 12) (π / 12)
    (by rw [hβ]; linarith) (by linarith) (by positivity) (by rw [hβ]; linarith)
    (n77_s10_poles hT)
  set A := π ^ 2 / (12 * z7_t (n77_s10_x T)) + I * π * c -
    z7_t (n77_s10_x T) * (1 / 48 + c / 2)
  have hM : cM (n77_s10_x T) c = cexp (-A) * z9_IC (n77_s10_x T) u (n77_s10_y0 T)
      (11 * π / 12) (π / 12) := by
    rw [hP, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [z9_IC, n77_s10_rotate hT hT1 c] at hM
  set KR := 2 * Real.exp (5 / 4) * Real.exp (π ^ 2 / (12 * T) + 3 / 50)
  set KL := 2 * Real.exp (5 / 4) * Real.exp (π ^ 2 / (12 * T) + n77_s10_g a / T)
  set κ := n77_s10_rho T / (2 * T)
  set L := (a + 2) / n77_s10_rho T
  have hκ : 0 < κ := by positivity
  have hL : 0 ≤ L := by positivity
  obtain ⟨hmi, hmv⟩ := n77_s10_integral_maxexp hκ hL
  have hR : ‖∫ r in Ioi (0 : ℝ), z9_F (n77_s10_x T) u
      (n77_s10_y0 T + r * cexp ((π / 12 : ℝ) * I)) * cexp ((π / 12 : ℝ) * I)‖ ≤
      KR / (n77_s10_rho T / 20) := by
    rw [← n77_s10_integral_exp (K := KR) (by positivity)]
    refine norm_integral_le_of_norm_le (n77_s10_integrable_exp (by positivity))
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr ↦ ?_))
    exact n77_s10_right_ray hT hT1 hc (le_of_lt hr)
  have hL' : ‖∫ r in Ioi (0 : ℝ), z9_F (n77_s10_x T) u
      (n77_s10_y0 T + r * cexp ((3 * π / 4 : ℝ) * I)) * cexp ((3 * π / 4 : ℝ) * I)‖ ≤
      KL * (L + 1 / κ) := by
    rw [← hmv, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hmi.const_mul KL)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr ↦ ?_))
    exact n77_s10_left_ray hT hT1 hc (le_of_lt hr)
  have hEA := n77_s10_norm_expA hT c
  rw [hM, norm_mul, hEA]
  have hsub := norm_sub_le
    (∫ r in Ioi (0 : ℝ), z9_F (n77_s10_x T) u
      (n77_s10_y0 T + r * cexp ((π / 12 : ℝ) * I)) * cexp ((π / 12 : ℝ) * I))
    (∫ r in Ioi (0 : ℝ), z9_F (n77_s10_x T) u
      (n77_s10_y0 T + r * cexp ((3 * π / 4 : ℝ) * I)) * cexp ((3 * π / 4 : ℝ) * I))
  refine (mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hR hL')) (Real.exp_pos _).le).trans ?_
  -- arithmetic
  have hsT : √T ≤ n77_s10_rho T := n77_s10_sqrt_le_rho hT
  have hsT0 : 0 < √T := Real.sqrt_pos.2 hT
  set G := Real.exp (n77_s10_g a / T)
  have hG1 : 1 ≤ G := Real.one_le_exp (div_nonneg hg hT.le)
  have hcT : c * T / 2 = -(a / 4) := by rw [ha_def]; ring
  set P := -(π ^ 2 / (12 * T)) + T / 48 + c * T / 2
  have hLk : L + 1 / κ = (a + 2 + 2 * T) / n77_s10_rho T := by
    simp only [L, κ]; field_simp
  have hPR : Real.exp P * KR = 2 * Real.exp (5 / 4) * Real.exp (T / 48 - a / 4 + 3 / 50) := by
    simp only [KR, P]
    rw [mul_left_comm, ← Real.exp_add, hcT]; ring_nf
  have hPL : Real.exp P * KL = 2 * Real.exp (5 / 4) * (Real.exp (T / 48 - a / 4) * G) := by
    simp only [KL, P, G]
    rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add, hcT]; ring_nf
  have e : Real.exp P * (KR / (n77_s10_rho T / 20) + KL * (L + 1 / κ)) =
      (20 * (Real.exp P * KR) + (Real.exp P * KL) * (a + 2 + 2 * T)) / n77_s10_rho T := by
    rw [hLk]; field_simp
  rw [e, hPR, hPL]
  have h1 : Real.exp (T / 48 - a / 4 + 3 / 50) ≤ Real.exp (1 / 48) * Real.exp (3 / 50) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (T / 48 - a / 4) ≤ Real.exp (1 / 48) := Real.exp_le_exp.2 (by linarith)
  have hfin : 20 * (2 * Real.exp (5 / 4) * Real.exp (T / 48 - a / 4 + 3 / 50)) +
      2 * Real.exp (5 / 4) * (Real.exp (T / 48 - a / 4) * G) * (a + 2 + 2 * T) ≤
      n77_s10_CM * ((1 + a) * G) := by
    have h5 := Real.exp_pos (5 / 4)
    have h48 := Real.exp_pos (1 / 48)
    have h350 := Real.exp_pos (3 / 50)
    have hG0 : 0 < G := by positivity
    have hA : a + 2 + 2 * T ≤ 4 * (1 + a) := by linarith
    have hx : 1 ≤ (1 + a) * G := by nlinarith
    have t1 : 20 * (2 * Real.exp (5 / 4) * Real.exp (T / 48 - a / 4 + 3 / 50)) ≤
        20 * (2 * Real.exp (5 / 4) * (Real.exp (1 / 48) * Real.exp (3 / 50))) * ((1 + a) * G) := by
      have : 20 * (2 * Real.exp (5 / 4) * Real.exp (T / 48 - a / 4 + 3 / 50)) ≤
          20 * (2 * Real.exp (5 / 4) * (Real.exp (1 / 48) * Real.exp (3 / 50))) := by gcongr
      calc _ ≤ 20 * (2 * Real.exp (5 / 4) * (Real.exp (1 / 48) * Real.exp (3 / 50))) * 1 := by
            linarith
        _ ≤ _ := by gcongr
    have t2 : 2 * Real.exp (5 / 4) * (Real.exp (T / 48 - a / 4) * G) * (a + 2 + 2 * T) ≤
        2 * Real.exp (5 / 4) * (Real.exp (1 / 48) * G) * (4 * (1 + a)) := by gcongr
    calc _ ≤ 20 * (2 * Real.exp (5 / 4) * (Real.exp (1 / 48) * Real.exp (3 / 50))) * ((1 + a) * G) +
          2 * Real.exp (5 / 4) * (Real.exp (1 / 48) * G) * (4 * (1 + a)) := add_le_add t1 t2
      _ = _ := by unfold n77_s10_CM; ring
  calc _ ≤ n77_s10_CM * ((1 + a) * G) / n77_s10_rho T := by gcongr
    _ ≤ n77_s10_CM * ((1 + a) * G) / √T := by
        gcongr
        exact mul_nonneg n77_s10_CM_pos.le (by positivity)
    _ = _ := by ring

end MockTheta.N77
