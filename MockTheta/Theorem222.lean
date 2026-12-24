module

public import MockTheta.MinusP247
public import MockTheta.Theorem221
public import MockTheta.Theorem195
public import MockTheta.Corollary73Final
import Mathlib.Tactic

/-!
# v211: Theorems 222 and 223, a soft form

Theorem 222: there is `κ* > 0` such that for `0 < κ ≤ κ*` and `J′(n) = ⌊κ/t_n⌋`,
`t_n = (V/(4n))^{1/2}`, `W*(n) = W_{J′(n)}(n) + O(e^{c₂√n})` with some `c₂ < √V`. As in v211:
`𝒥(n) − (2/√3)^{1/2}Σ_{j<J′} b_jB_j(A₁, n)` is `(1/2πi)[∫_𝔖 (g_i − S)e^{nτ}dτ − ∫_𝔄 S e^{nτ}dτ]`
(`S = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J′} b_jτ^j`, `𝔖` the segment of Theorem 195, `𝔄` the arc of
`|τ| = 4t` of Theorem 221); on `𝔖` with `σ ≥ 0` Lemma P247 (b), with `σ ≤ 0` Lemma P189 (b) of
v189, on `𝔄` the bound `Re(A₁/τ) ≤ V/(8t)`. Theorem 223 then from Corollary 73 (a) of v210.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V211

open V210 (tn Bj circle_split th0 th0_nonneg th0_le_pi cos_arc lamB tn_pos gamma_stirling Vcl
  Bj_radius differentiableOn_Bj_integrand Jint Wstar Wstar_eq WJ)

/-! ### The contour identity -/

/-- `(2/√3)^{1/2}`. -/
def sq3 : ℂ := ((√(2 / √3) : ℝ) : ℂ)

/-- `S_J(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j`. -/
def SJI (J : ℕ) (z : ℂ) : ℂ := sq3 * cexp (A1 / z) * ∑ j ∈ Finset.range J, V190.bP j * z ^ j

/-- `(2/√3)^{1/2}Σ_{j<J} b_jB_j(A₁, n)`. -/
def MJI (J : ℕ) (n : ℝ) : ℂ := sq3 * ∑ j ∈ Finset.range J, V190.bP j * Bj A1 n j

/-- `𝒥(n) = (1/2πi)∫ g_i(τ)e^{nτ}dτ` on the segment from `t(1 − iλ)` to `t(1 + iλ)`. -/
def Jstar (t n : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ σ in (-lamB)..lamB, V189.gc I ((t : ℂ) * (1 + σ * I)) *
    cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)

lemma differentiableOn_SJI (J : ℕ) (n : ℝ) :
    DifferentiableOn ℂ (fun z ↦ SJI J z * cexp (n * z)) {0}ᶜ := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  unfold SJI
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((((differentiableAt_const _).mul ((differentiableAt_const _).div differentiableAt_id
    hz0).cexp).mul ?_).mul ((differentiableAt_const _).mul differentiableAt_id).cexp)
  exact DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_const _).mul (differentiableAt_id.pow j)

lemma MJI_circle (J : ℕ) (n : ℝ) {R : ℝ} (hR : 0 < R) :
    MJI J n = (2 * π * I)⁻¹ * ∮ z in C(0, R), SJI J z * cexp (n * z) := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hS : ∀ z : ℂ, SJI J z * cexp (n * z) = ∑ j ∈ Finset.range J, sq3 * V190.bP j *
      (cexp (A1 / z + n * z) * z ^ j) := fun z ↦ by
    rw [SJI, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_add]; ring
  have hcj : ∀ j : ℕ, ContinuousOn (fun z : ℂ ↦ cexp (A1 / z + n * z) * z ^ j)
      (sphere (0 : ℂ) R) := fun j ↦
    (differentiableOn_Bj_integrand A1 n j).continuousOn.mono fun z hz ↦ by
      intro h; rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith
  have hint : ∀ j : ℕ, CircleIntegrable (fun z : ℂ ↦ sq3 * V190.bP j *
      (cexp (A1 / z + n * z) * z ^ j)) 0 R := fun j ↦
    ((continuousOn_const.mul (hcj j))).circleIntegrable hR.le
  simp_rw [hS]
  have hsum : (∮ z in C(0, R), ∑ j ∈ Finset.range J, sq3 * V190.bP j *
      (cexp (A1 / z + n * z) * z ^ j)) = ∑ j ∈ Finset.range J, ∮ z in C(0, R),
        sq3 * V190.bP j * (cexp (A1 / z + n * z) * z ^ j) := by
    unfold circleIntegral
    simp_rw [Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum fun j _ ↦ (hint j).out
  rw [hsum, MJI, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circleIntegral.integral_const_mul, Bj_radius _ _ _ hR]
  field_simp

/-- `𝒥(n) − M_J = (1/2πi)[∫_𝔖 (g_i − S_J)e^{nτ}dτ − ∫_𝔄 S_Je^{nτ}dτ]`. -/
lemma Jstar_sub {t : ℝ} (ht : 0 < t) (n : ℝ) (J : ℕ) :
    Jstar t n - MJI J n = (2 * π * I)⁻¹ *
      ((∫ σ in (-lamB)..lamB, (V189.gc I ((t : ℂ) * (1 + σ * I)) -
          SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) *
          ((t : ℂ) * I)) -
        ∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
          (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))) := by
  set f : ℂ → ℂ := fun z ↦ SJI J z * cexp (n * z)
  have hd : DifferentiableOn ℂ f {z | 0 < z.re} :=
    (differentiableOn_SJI J n).mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h] at hz; simp at hz
  have hc : ContinuousOn f (sphere 0 (4 * t)) :=
    (differentiableOn_SJI J n).continuousOn.mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
  have hsplit := circle_split ht hd hc
  rw [MJI_circle J n (by linarith : 0 < 4 * t), hsplit, Jstar]
  have hI : ‖I‖ ≤ 1 := by simp
  have hg : IntervalIntegrable (fun σ : ℝ ↦ V189.gc I ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) volume (-lamB) lamB :=
    ((((V189.continuousOn_gc' hI).comp_continuous (by fun_prop) fun σ ↦ by
      change 0 < ((t : ℂ) * (1 + σ * I)).re; simpa using ht).mul (by fun_prop)).mul
      continuous_const).intervalIntegrable _ _
  have hS : IntervalIntegrable (fun σ : ℝ ↦ f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I))
      volume (-lamB) lamB := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ continuousOn_const)
    exact hd.continuousOn.comp (by fun_prop) fun σ _ ↦ (show 0 < ((t : ℂ) * (1 + σ * I)).re by
      simp; linarith)
  have e1 : (∫ σ in (-lamB)..lamB, (V189.gc I ((t : ℂ) * (1 + σ * I)) -
      SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) =
      (∫ σ in (-lamB)..lamB, V189.gc I ((t : ℂ) * (1 + σ * I)) *
        cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) -
      ∫ σ in (-lamB)..lamB, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub hg hS]
    congr 1; funext σ; simp only [f]; ring
  rw [e1]
  ring


/-! ### Pointwise bounds -/

lemma sum_bP_le {K ρ : ℝ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * ρ⁻¹ ^ j) (hρ : 0 < ρ)
    {t κ : ℝ} (ht : 0 < t) (hκρ : κ ≤ ρ / 16) {J : ℕ} (hJ : (J : ℝ) ≤ κ / t) {z : ℂ}
    (hz : ‖z‖ ≤ 4 * t) : ‖∑ j ∈ Finset.range J, V190.bP j * z ^ j‖ ≤ 2 * K := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0); simpa using this
  have hterm : ∀ j ∈ Finset.range J, ‖V190.bP j * z ^ j‖ ≤ K * (1 / 4) ^ j := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
    have hj4 : 4 * t * j / ρ ≤ 1 / 4 := by
      rw [div_le_iff₀ hρ]
      have : (j : ℝ) * t ≤ κ := by rw [le_div_iff₀ ht] at hJ; nlinarith
      linarith
    have hf : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    rw [norm_mul, norm_pow]
    calc ‖V190.bP j‖ * ‖z‖ ^ j ≤ K * j.factorial * ρ⁻¹ ^ j * (4 * t) ^ j := by
          gcongr; exact hK j
      _ ≤ K * (j : ℝ) ^ j * ρ⁻¹ ^ j * (4 * t) ^ j := by gcongr
      _ = K * (4 * t * j / ρ) ^ j := by rw [div_pow, mul_pow, inv_pow]; field_simp; ring
      _ ≤ K * (1 / 4) ^ j := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hg : ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 2 := by
    calc ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ j :=
          Summable.sum_le_tsum _ (fun j _ ↦ by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ ≤ 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc K * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ K * 2 := by gcongr
    _ = 2 * K := by ring

lemma re_A1_seg {t σ : ℝ} (ht : 0 < t) :
    (A1 / ((t : ℂ) * (1 + σ * I))).re = Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) := by
  rw [show A1 / ((t : ℂ) * (1 + σ * I)) = ((Vcl / 2 : ℝ) : ℂ) * (I * (1 / ((t : ℂ) *
    (1 + σ * I)))) by rw [A1]; push_cast; ring, re_ofReal_mul, mul_re, I_re, I_im, zero_mul,
    one_mul, zero_sub, SaddleData.im_inv_tau ht]
  ring

lemma re_A1_le_pos {t σ : ℝ} (ht : 0 < t) :
    (A1 / ((t : ℂ) * (1 + σ * I))).re ≤ Vcl / (4 * t) := by
  rw [re_A1_seg ht]
  have hV : 0 ≤ Vcl := by linarith [V210.Vcl_ge]
  have hw : 0 < 1 + σ ^ 2 := by positivity
  have h : σ * (1 / (t * (1 + σ ^ 2))) ≤ 1 / (2 * t) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (σ - 1)]
  calc Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) = Vcl / 2 * (σ * (1 / (t * (1 + σ ^ 2)))) := by
        ring
    _ ≤ Vcl / 2 * (1 / (2 * t)) := by gcongr
    _ = Vcl / (4 * t) := by field_simp; ring

lemma re_A1_le_neg {t σ : ℝ} (ht : 0 < t) (hσ : σ ≤ 0) :
    (A1 / ((t : ℂ) * (1 + σ * I))).re ≤ 0 := by
  rw [re_A1_seg ht]
  have hV : 0 ≤ Vcl := by linarith [V210.Vcl_ge]
  have : 0 ≤ 1 / (t * (1 + σ ^ 2)) := by positivity
  have h1 : Vcl / 2 * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hσ
  exact mul_nonpos_of_nonpos_of_nonneg h1 this

lemma re_A1_arc {t θ : ℝ} (ht : 0 < t) :
    (A1 / circleMap 0 (4 * t) θ).re ≤ Vcl / (8 * t) := by
  set τ := circleMap 0 (4 * t) θ
  have hτn : ‖τ‖ = 4 * t := by rw [norm_circleMap_zero, abs_of_pos (by linarith)]
  have hV : 0 ≤ Vcl := by linarith [V210.Vcl_ge]
  rw [show A1 / τ = ((Vcl / 2 : ℝ) : ℂ) * (I * τ⁻¹) by rw [A1]; push_cast; ring,
    re_ofReal_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, inv_im,
    Complex.normSq_eq_norm_sq, hτn]
  have him : τ.im ≤ 4 * t := (Complex.im_le_norm τ).trans hτn.le
  have h : -(-τ.im / (4 * t) ^ 2) ≤ 1 / (4 * t) := by
    rw [neg_div, neg_neg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc Vcl / 2 * -(-τ.im / (4 * t) ^ 2) ≤ Vcl / 2 * (1 / (4 * t)) := by gcongr
    _ = Vcl / (8 * t) := by field_simp; ring


/-! ### `𝔐_J` at the cut `J′ = ⌊κ/t⌋` -/

namespace BD

variable (B : BD)

/-- `Γ(x + ½)(ρϰ)^{−x}`. -/
def fG (κ x : ℝ) : ℝ := Real.Gamma (x + 1 / 2) * (B.ρ * κ) ^ (-x)

lemma fG_pos {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) : 0 < B.fG κ x :=
  mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (mul_pos B.ρ_pos hκ) _)

lemma fG_le_max {κ : ℝ} (hκ : 0 < κ) {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc a b) :
    B.fG κ x ≤ max (B.fG κ a) (B.fG κ b) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; exact le_max_left _ _
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · rw [h']; exact le_max_right _ _
  set l := (b - x) / (b - a)
  have hba : 0 < b - a := by linarith
  have hl0 : 0 < l := div_pos (by linarith) hba
  have hl1 : 0 < 1 - l := by
    simp only [l]; rw [sub_pos, div_lt_one hba]; linarith
  have hxl : x = l * a + (1 - l) * b := by simp only [l]; field_simp; ring
  have hp := mul_pos B.ρ_pos hκ
  have hG := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a + 1 / 2)
    (t := b + 1 / 2) (by linarith) (by linarith) hl0 hl1 (by ring)
  rw [show l * (a + 1 / 2) + (1 - l) * (b + 1 / 2) = x + 1 / 2 by rw [hxl]; ring] at hG
  have hr : (B.ρ * κ) ^ (-x) = ((B.ρ * κ) ^ (-a)) ^ l * ((B.ρ * κ) ^ (-b)) ^ (1 - l) := by
    rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, hxl]; ring_nf
  have hGa := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by linarith)
  have hGb := Real.Gamma_pos_of_pos (show 0 < b + 1 / 2 by linarith)
  have hfx : B.fG κ x ≤ (B.fG κ a) ^ l * (B.fG κ b) ^ (1 - l) := by
    rw [fG, fG, fG, hr, Real.mul_rpow hGa.le (Real.rpow_nonneg hp.le _),
      Real.mul_rpow hGb.le (Real.rpow_nonneg hp.le _)]
    calc Real.Gamma (x + 1 / 2) * (((B.ρ * κ) ^ (-a)) ^ l * ((B.ρ * κ) ^ (-b)) ^ (1 - l))
        ≤ Real.Gamma (a + 1 / 2) ^ l * Real.Gamma (b + 1 / 2) ^ (1 - l) *
          (((B.ρ * κ) ^ (-a)) ^ l * ((B.ρ * κ) ^ (-b)) ^ (1 - l)) := by
          gcongr
      _ = _ := by ring
  refine hfx.trans ((Real.geom_mean_le_arith_mean2_weighted hl0.le hl1.le
    (B.fG_pos hκ ha).le (B.fG_pos hκ (by linarith)).le (by ring)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (B.fG κ a) (B.fG κ b)) hl0.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (B.fG κ a) (B.fG κ b)) hl1.le
  linarith

lemma MJ_le_max {κ : ℝ} (hκ : 0 < κ) (J : ℕ) :
    B.MJ J κ ≤ max (B.fG κ (min (J : ℝ) (0.9 * B.s1 * κ))) (B.fG κ J) := by
  have hs1 := B.hs1
  have hm : 0 ≤ min (J : ℝ) (0.9 * B.s1 * κ) :=
    le_min (Nat.cast_nonneg J) (by positivity)
  refine csSup_le ⟨_, mem_image_of_mem _ ⟨min_le_left _ _, le_rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact B.fG_le_max hκ hm hx

/-- `fG ≤ e³(x + ½)²e^{−x}` for `½ ≤ x ≤ ρϰ` (Stirling). -/
lemma fG_le {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 1 / 2 ≤ x) (hxρ : x ≤ B.ρ * κ) :
    B.fG κ x ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (-x) := by
  have hp := mul_pos B.ρ_pos hκ
  have hx0 : 0 < x := by linarith
  have hl : Real.log (x / (B.ρ * κ)) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hp).2 hxρ)
  rw [fG, Real.rpow_def_of_pos hp]
  calc Real.Gamma (x + 1 / 2) * Real.exp (Real.log (B.ρ * κ) * -x)
      ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) *
          Real.exp (Real.log (B.ρ * κ) * -x) := by gcongr; exact gamma_stirling hx
    _ = Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log (x / (B.ρ * κ)) - x) := by
        rw [mul_assoc, ← Real.exp_add, Real.log_div hx0.ne' hp.ne']; congr 2; ring
    _ ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (-x) := by
        gcongr; nlinarith

/-- `J′𝔐_{J′}(ϰ) ≤ 4e⁴t^{−3}e^{−κ₃/t}`, `κ₃ = min(κ, 0.9σ₁/16)`, for `ϰ ≥ 1/(16t)`,
`κ/t − 1 ≤ J′ ≤ κ/t`, `κ ≤ min(ρ/16, 1)` and `t` small. -/
lemma JMJ_le {t κ ϰ : ℝ} (ht : 0 < t) (hκρ : κ ≤ B.ρ / 16) (hκ1 : κ ≤ 1)
    (ht1 : t ≤ 2 * κ / 3) (ht2 : t ≤ 0.9 * B.s1 / 8) (hϰ : 1 / (16 * t) ≤ ϰ) {J : ℕ}
    (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    J * B.MJ J ϰ ≤ 4 * Real.exp 4 * (1 / t) ^ 3 * Real.exp (-(min κ (0.9 * B.s1 / 16) / t)) := by
  have hs1 := B.hs1
  have hρ := B.ρ_pos
  have hϰ0 : 0 < ϰ := lt_of_lt_of_le (by positivity) hϰ
  set κ₃ := min κ (0.9 * B.s1 / 16)
  have hJρ : (J : ℝ) ≤ B.ρ * ϰ := by
    calc (J : ℝ) ≤ κ / t := hJ
      _ ≤ B.ρ / 16 / t := by gcongr
      _ = B.ρ * (1 / (16 * t)) := by field_simp
      _ ≤ B.ρ * ϰ := by gcongr
  have hJ2 : 1 / 2 ≤ (J : ℝ) := by
    have : 3 / 2 ≤ κ / t := by rw [le_div_iff₀ ht]; linarith
    linarith
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hJt : (J : ℝ) + 1 / 2 ≤ 2 * (1 / t) := by
    have : κ / t ≤ 1 / t := by gcongr
    linarith
  have hsq : ((J : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
    calc ((J : ℝ) + 1 / 2) ^ 2 ≤ (2 * (1 / t)) ^ 2 := pow_le_pow_left₀ (by positivity) hJt 2
      _ = 4 * (1 / t) ^ 2 := by ring
  -- the end point `J`
  have hfJ : B.fG ϰ J ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (-(κ₃ / t)) := by
    refine (B.fG_le hϰ0 hJ2 hJρ).trans ?_
    have he : Real.exp (-(J : ℝ)) ≤ Real.exp 1 * Real.exp (-(κ₃ / t)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : κ₃ / t ≤ κ / t := by gcongr; exact min_le_left _ _
      linarith
    calc Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * Real.exp (-(J : ℝ))
        ≤ Real.exp 3 * (4 * (1 / t) ^ 2) * (Real.exp 1 * Real.exp (-(κ₃ / t))) := by gcongr
      _ = 4 * (Real.exp 3 * Real.exp 1) * (1 / t) ^ 2 * Real.exp (-(κ₃ / t)) := by ring
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hfm : B.fG ϰ (min (J : ℝ) (0.9 * B.s1 * ϰ)) ≤
      4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (-(κ₃ / t)) := by
    rcases min_choice (J : ℝ) (0.9 * B.s1 * ϰ) with h | h <;> rw [h]
    · exact hfJ
    · have hle : 0.9 * B.s1 * ϰ ≤ J := h ▸ min_le_left _ _
      have ha : 0.9 * B.s1 / (16 * t) ≤ 0.9 * B.s1 * ϰ := by
        calc 0.9 * B.s1 / (16 * t) = 0.9 * B.s1 * (1 / (16 * t)) := by ring
          _ ≤ 0.9 * B.s1 * ϰ := by gcongr
      have ha2 : 1 / 2 ≤ 0.9 * B.s1 * ϰ := by
        refine le_trans ?_ ha
        rw [le_div_iff₀ (by positivity)]; linarith
      refine (B.fG_le hϰ0 ha2 (hle.trans hJρ)).trans ?_
      have hsq' : (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hsq
      have he : Real.exp (-(0.9 * B.s1 * ϰ)) ≤ Real.exp 1 * Real.exp (-(κ₃ / t)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have : κ₃ / t ≤ 0.9 * B.s1 / (16 * t) := by
          rw [show 0.9 * B.s1 / (16 * t) = 0.9 * B.s1 / 16 / t by ring]
          gcongr; exact min_le_right _ _
        linarith
      calc Real.exp 3 * (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 * Real.exp (-(0.9 * B.s1 * ϰ))
          ≤ Real.exp 3 * (4 * (1 / t) ^ 2) * (Real.exp 1 * Real.exp (-(κ₃ / t))) := by gcongr
        _ = 4 * (Real.exp 3 * Real.exp 1) * (1 / t) ^ 2 * Real.exp (-(κ₃ / t)) := by ring
        _ = _ := by rw [← Real.exp_add]; norm_num
  have hM : B.MJ J ϰ ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (-(κ₃ / t)) :=
    (B.MJ_le_max hϰ0 J).trans (max_le hfm hfJ)
  have hJ1 : (J : ℝ) ≤ 1 / t := hJ.trans (by gcongr)
  have hM0 := B.MJ_nonneg (J := J) hϰ0
  calc (J : ℝ) * B.MJ J ϰ ≤ (1 / t) * (4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (-(κ₃ / t))) :=
        mul_le_mul hJ1 hM hM0 (by positivity)
    _ = _ := by ring

end BD


/-! ### The segment and the arc -/

/-- The hypothesis of Lemma P247 (b) (`BD.P247_b`). -/
def H247 (B : BD) (t₀ κ₁ C : ℝ) : Prop :=
  ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
        cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
      C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
        (Real.exp (-(κ₁ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
          J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re)

/-- The hypothesis of Lemma P189 (b) of v189. -/
def H189 (C' : ℝ) : Prop :=
  ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → -√15 ≤ σ → σ ≤ 0 →
    ‖V189.gc I (t * (1 + σ * I))‖ ≤ C' / t ^ 2 * Real.exp (Vcl / (8 * t))

lemma norm_tau_le {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ √15) :
    ‖(t : ℂ) * (1 + σ * I)‖ ≤ 4 * t := by
  have h15 : σ ^ 2 ≤ 15 := by
    have := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
    rwa [sq_abs, Real.sq_sqrt (by norm_num)] at this
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_eq_sqrt_sq_add_sq]
  have : √((1 + σ * I).re ^ 2 + (1 + σ * I).im ^ 2) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; simp; nlinarith
  nlinarith

lemma one_le_exp_pos {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.exp x := Real.one_le_exp hx

/-- `‖g_i − S_J‖` on the segment. -/
lemma seg_gS (B : BD) {t₀ κ₁ C C' K κ t σ : ℝ} {J : ℕ} (hP : H247 B t₀ κ₁ C) (h189 : H189 C')
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j) (hκ₁ : 0 < κ₁)
    (hκρ : κ ≤ B.ρ / 16) (hκ1 : κ ≤ 1) (ht : 0 < t) (ht0 : t ≤ t₀) (ht12 : t ≤ 1 / 2)
    (ht1 : t ≤ 2 * κ / 3) (ht2 : t ≤ 0.9 * B.s1 / 8) (hJ : (J : ℝ) ≤ κ / t)
    (hJ' : κ / t - 1 ≤ J) (hσ : |σ| ≤ √15) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      (|C| * (1 + 4 * Real.exp 4) + |C'| + 2 * √(2 / √3) * K) * (1 / t) ^ 5 *
        Real.exp (Vcl / (4 * t) -
          min (min (κ₁ / 16) (min κ (0.9 * B.s1 / 16))) (Vcl / 8) / t) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set κ₃ := min κ (0.9 * B.s1 / 16)
  set κ₅ := min (min (κ₁ / 16) κ₃) (Vcl / 8)
  set Q := (1 / t) ^ 5
  set X := Real.exp (Vcl / (4 * t) - κ₅ / t)
  set A := |C| * (1 + 4 * Real.exp 4)
  set Bc := |C'|
  set D := 2 * √(2 / √3) * K
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hsq0 : 0 ≤ √(2 / √3) := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bc := abs_nonneg _
  have hD0 : 0 ≤ D := by positivity
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hQ2 : (1 / t) ^ 2 ≤ Q := pow_le_pow_right₀ h1t (by norm_num)
  have hQ1 : 1 ≤ Q := one_le_pow₀ h1t
  have hQ0 : 0 ≤ Q := by positivity
  have hV : 1 ≤ Vcl := V210.Vcl_ge
  have hκ₅V : κ₅ ≤ Vcl / 8 := min_le_right _ _
  have hX8 : Real.exp (Vcl / (8 * t)) ≤ X := by
    refine Real.exp_le_exp.2 ?_
    have : κ₅ / t ≤ Vcl / 8 / t := by gcongr
    have e : Vcl / (8 * t) = Vcl / (4 * t) - Vcl / 8 / t := by field_simp; ring
    linarith
  have hτn := norm_tau_le ht hσ
  have hS : ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤ 2 * K :=
    sum_bP_le hK B.ρ_pos ht hκρ hJ hτn
  have hsum : A * Q * X ≤ (A + Bc + D) * Q * X := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show A ≤ A + Bc + D by linarith) hQ0) hX0
    exact this
  rcases le_total 0 σ with hσ0 | hσ0
  · -- `σ ≥ 0`: Lemma P247 (b)
    have hσ1 : σ ≤ √15 := (le_abs_self σ).trans hσ
    have hJ1 : 1 ≤ J := by
      have h32 : 3 / 2 ≤ κ / t := by rw [le_div_iff₀ ht]; linarith
      have : (0 : ℝ) < J := by linarith
      exact_mod_cast this
    have h : ‖V189.gc I τ - SJI J τ‖ ≤ C / t ^ 2 * ‖cexp (A1 / τ)‖ *
        (Real.exp (-(κ₁ * (1 / τ).re)) + J * B.MJ J (1 / τ).re) := hP t σ J ht ht0 hσ0 hσ1 hJ1
    have hϰ : (1 / τ).re = 1 / (t * (1 + σ ^ 2)) := V210.re_inv_tau ht
    have h15 : σ ^ 2 ≤ 15 := by
      have := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
      rwa [sq_abs, Real.sq_sqrt (by norm_num)] at this
    have hϰ16 : 1 / (16 * t) ≤ (1 / τ).re := by
      rw [hϰ]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hJM := B.JMJ_le ht hκρ hκ1 ht1 ht2 hϰ16 hJ hJ'
    have hA : ‖cexp (A1 / τ)‖ ≤ Real.exp (Vcl / (4 * t)) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (re_A1_le_pos ht)
    have he1 : Real.exp (-(κ₁ * (1 / τ).re)) ≤ Real.exp (-(κ₅ / t)) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : κ₅ ≤ κ₁ / 16 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : κ₁ * (1 / (16 * t)) ≤ κ₁ * (1 / τ).re := mul_le_mul_of_nonneg_left hϰ16 hκ₁.le
      have e : κ₁ * (1 / (16 * t)) = κ₁ / 16 / t := by field_simp
      have h3 : κ₅ / t ≤ κ₁ / 16 / t := by gcongr
      linarith
    have he3 : Real.exp (-(κ₃ / t)) ≤ Real.exp (-(κ₅ / t)) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : κ₅ ≤ κ₃ := (min_le_left _ _).trans (min_le_right _ _)
      have : κ₅ / t ≤ κ₃ / t := by gcongr
      linarith
    have hE5 : 0 ≤ Real.exp (-(κ₅ / t)) := (Real.exp_pos _).le
    have hW : Real.exp (-(κ₁ * (1 / τ).re)) + J * B.MJ J (1 / τ).re ≤
        (1 + 4 * Real.exp 4) * (1 / t) ^ 3 * Real.exp (-(κ₅ / t)) := by
      have h13 : 1 ≤ (1 / t) ^ 3 := one_le_pow₀ h1t
      have i1 : Real.exp (-(κ₁ * (1 / τ).re)) ≤ (1 / t) ^ 3 * Real.exp (-(κ₅ / t)) := by
        calc Real.exp (-(κ₁ * (1 / τ).re)) ≤ 1 * Real.exp (-(κ₅ / t)) := by linarith
          _ ≤ (1 / t) ^ 3 * Real.exp (-(κ₅ / t)) := by gcongr
      have i2 : (J : ℝ) * B.MJ J (1 / τ).re ≤
          4 * Real.exp 4 * (1 / t) ^ 3 * Real.exp (-(κ₅ / t)) :=
        hJM.trans (by gcongr)
      linarith
    have hW0 : 0 ≤ Real.exp (-(κ₁ * (1 / τ).re)) + J * B.MJ J (1 / τ).re := by
      have := B.MJ_nonneg (J := J) (lt_of_lt_of_le (by positivity) hϰ16); positivity
    have hCt : C / t ^ 2 ≤ |C| * (1 / t) ^ 2 := by
      rw [one_div_pow, mul_one_div]; gcongr; exact le_abs_self _
    have hEX : Real.exp (Vcl / (4 * t)) * Real.exp (-(κ₅ / t)) = X := by
      rw [← Real.exp_add]; congr 1
    calc ‖V189.gc I τ - SJI J τ‖ ≤ C / t ^ 2 * ‖cexp (A1 / τ)‖ *
          (Real.exp (-(κ₁ * (1 / τ).re)) + J * B.MJ J (1 / τ).re) := h
      _ ≤ |C| * (1 / t) ^ 2 * ‖cexp (A1 / τ)‖ *
          (Real.exp (-(κ₁ * (1 / τ).re)) + J * B.MJ J (1 / τ).re) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt (norm_nonneg _)) hW0
      _ ≤ |C| * (1 / t) ^ 2 * Real.exp (Vcl / (4 * t)) *
          ((1 + 4 * Real.exp 4) * (1 / t) ^ 3 * Real.exp (-(κ₅ / t))) := by gcongr
      _ = A * Q * X := by rw [← hEX]; simp only [A, Q]; ring
      _ ≤ _ := hsum
  · -- `σ ≤ 0`: Lemma P189 (b) of v189
    have hσm : -√15 ≤ σ := (abs_le.1 hσ).1
    have hg : ‖V189.gc I τ‖ ≤ C' / t ^ 2 * Real.exp (Vcl / (8 * t)) :=
      h189 t σ ht ht12 hσm hσ0
    have hSn : ‖SJI J τ‖ ≤ D := by
      rw [SJI, norm_mul, norm_mul, sq3, Complex.norm_real, Real.norm_of_nonneg hsq0,
        Complex.norm_exp]
      have h1 : Real.exp (A1 / τ).re ≤ 1 := Real.exp_le_one_iff.2 (re_A1_le_neg ht hσ0)
      calc √(2 / √3) * Real.exp (A1 / τ).re * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
          ≤ √(2 / √3) * 1 * (2 * K) := by gcongr
        _ = D := by simp only [D]; ring
    have hC't : C' / t ^ 2 ≤ |C'| * Q := by
      calc C' / t ^ 2 ≤ |C'| * (1 / t) ^ 2 := by
            rw [one_div_pow, mul_one_div]; gcongr; exact le_abs_self _
        _ ≤ |C'| * Q := by gcongr
    have hE8 : 0 ≤ Real.exp (Vcl / (8 * t)) := (Real.exp_pos _).le
    have hgX : ‖V189.gc I τ‖ ≤ Bc * Q * X := by
      refine hg.trans ?_
      calc C' / t ^ 2 * Real.exp (Vcl / (8 * t)) ≤ |C'| * Q * Real.exp (Vcl / (8 * t)) :=
            mul_le_mul_of_nonneg_right hC't hE8
        _ ≤ Bc * Q * X := by gcongr
    have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hX8
    have hSX : ‖SJI J τ‖ ≤ D * Q * X := by
      refine hSn.trans ?_
      calc D = D * 1 * 1 := by ring
        _ ≤ D * Q * X := by gcongr
    have hA' : 0 ≤ A * Q * X := by positivity
    calc ‖V189.gc I τ - SJI J τ‖ ≤ ‖V189.gc I τ‖ + ‖SJI J τ‖ := norm_sub_le _ _
      _ ≤ Bc * Q * X + D * Q * X := add_le_add hgX hSX
      _ ≤ (A + Bc + D) * Q * X := by nlinarith


/-- `‖𝒥 − M_J‖` for `t` small and `κ/t − 1 ≤ J ≤ κ/t`. -/
lemma Jstar_bound (B : BD) {t₀ κ₁ C C' K κ t n : ℝ} {J : ℕ} (hP : H247 B t₀ κ₁ C)
    (h189 : H189 C') (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j)
    (hκ₁ : 0 < κ₁) (hκρ : κ ≤ B.ρ / 16) (hκ1 : κ ≤ 1) (ht : 0 < t) (ht0 : t ≤ t₀)
    (ht12 : t ≤ 1 / 2) (ht1 : t ≤ 2 * κ / 3) (ht2 : t ≤ 0.9 * B.s1 / 8) (hn : 0 ≤ n)
    (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    ‖Jstar t n - MJI J n‖ ≤ (2 * π)⁻¹ * (2 * √15 + 2 * π) *
      ((|C| * (1 + 4 * Real.exp 4) + |C'| + 2 * √(2 / √3) * K) +
        4 * (2 * √(2 / √3) * K)) * (1 / t) ^ 5 *
        Real.exp (Vcl / (4 * t) -
          min (min (κ₁ / 16) (min κ (0.9 * B.s1 / 16))) (Vcl / 8) / t) * Real.exp (n * t) := by
  set κ₅ := min (min (κ₁ / 16) (min κ (0.9 * B.s1 / 16))) (Vcl / 8)
  set Q := (1 / t) ^ 5
  set X := Real.exp (Vcl / (4 * t) - κ₅ / t)
  set En := Real.exp (n * t)
  set Ds := 2 * √(2 / √3) * K
  set Cs := |C| * (1 + 4 * Real.exp 4) + |C'| + Ds
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hsq0 : 0 ≤ √(2 / √3) := Real.sqrt_nonneg _
  have hDs : 0 ≤ Ds := by positivity
  have hCs : 0 ≤ Cs := by positivity
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hQ1 : 1 ≤ Q := one_le_pow₀ h1t
  have hV : 1 ≤ Vcl := V210.Vcl_ge
  have hκ₅V : κ₅ ≤ Vcl / 8 := min_le_right _ _
  have hX8 : Real.exp (Vcl / (8 * t)) ≤ X := by
    refine Real.exp_le_exp.2 ?_
    have : κ₅ / t ≤ Vcl / 8 / t := by gcongr
    have e : Vcl / (8 * t) = Vcl / (4 * t) - Vcl / 8 / t := by field_simp; ring
    linarith
  have hl : 0 ≤ lamB := Real.sqrt_nonneg _
  -- the segment
  have hseg : ‖∫ σ in (-lamB)..lamB, (V189.gc I ((t : ℂ) * (1 + σ * I)) -
      SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)‖ ≤
      Cs * Q * X * En * (2 * lamB) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -lamB) (b := lamB)
      (C := Cs * Q * X * En) (f := fun σ : ℝ ↦ (V189.gc I ((t : ℂ) * (1 + σ * I)) -
        SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I))
      (fun σ hσ ↦ ?_)
    · rwa [show |lamB - -lamB| = 2 * lamB by rw [abs_of_nonneg (by linarith)]; ring] at h
    · rw [uIoc_of_le (by linarith)] at hσ
      have hσ' : |σ| ≤ √15 := abs_le.2 ⟨hσ.1.le, hσ.2⟩
      have hp := seg_gS B hP h189 hK hκ₁ hκρ hκ1 ht ht0 ht12 ht1 ht2 hJ hJ' hσ'
      have hen : ‖cexp (n * ((t : ℂ) * (1 + σ * I)))‖ = En := by
        rw [Complex.norm_exp]; congr 1; simp
      have htI : ‖(t : ℂ) * I‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
        linarith
      rw [norm_mul, norm_mul, hen]
      calc ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ * En *
            ‖(t : ℂ) * I‖ ≤ Cs * Q * X * En * 1 := by gcongr
        _ = Cs * Q * X * En := mul_one _
  -- the arc
  have harc : ‖∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
      (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))‖ ≤
      4 * Ds * Q * X * En * (2 * π) := by
    have hth : th0 ≤ 2 * π - th0 := by linarith [th0_le_pi]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := th0) (b := 2 * π - th0)
      (C := 4 * Ds * Q * X * En) (f := fun θ : ℝ ↦ (circleMap 0 (4 * t) θ * I) *
        (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))) (fun θ hθ ↦ ?_)
    · refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_of_nonneg (by linarith)]; linarith [th0_nonneg]
    · rw [uIoc_of_le hth] at hθ
      set τ := circleMap 0 (4 * t) θ
      have hτn : ‖τ‖ = 4 * t := by rw [norm_circleMap_zero, abs_of_pos (by linarith)]
      have hre : τ.re = 4 * t * Real.cos θ := by
        simp only [τ, circleMap, zero_add]
        rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
        ring
      have hc := cos_arc ⟨hθ.1.le, hθ.2⟩
      have hret : τ.re ≤ t := by rw [hre]; nlinarith
      have hen : ‖cexp (n * τ)‖ ≤ En := by
        rw [Complex.norm_exp, re_ofReal_mul]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hret hn)
      have hS : ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤ 2 * K :=
        sum_bP_le hK B.ρ_pos ht hκρ hJ hτn.le
      have hA : Real.exp (A1 / τ).re ≤ Real.exp (Vcl / (8 * t)) :=
        Real.exp_le_exp.2 (re_A1_arc ht)
      have hSn : ‖SJI J τ‖ ≤ Ds * X := by
        rw [SJI, norm_mul, norm_mul, sq3, Complex.norm_real, Real.norm_of_nonneg hsq0,
          Complex.norm_exp]
        calc √(2 / √3) * Real.exp (A1 / τ).re * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
            ≤ √(2 / √3) * X * (2 * K) := by gcongr; exact hA.trans hX8
          _ = Ds * X := by simp only [Ds]; ring
      rw [norm_mul, norm_mul, hτn, Complex.norm_I, mul_one, norm_mul]
      have hX0 : 0 ≤ X := (Real.exp_pos _).le
      calc 4 * t * (‖SJI J τ‖ * ‖cexp (n * τ)‖) ≤ 4 * 1 * (Ds * X * En) := by
            gcongr; linarith
        _ = 4 * Ds * 1 * X * En := by ring
        _ ≤ 4 * Ds * Q * X * En := by gcongr
  rw [Jstar_sub ht n J, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  rw [h2]
  have hlam : lamB = √15 := rfl
  calc (2 * π)⁻¹ * ‖(∫ σ in (-lamB)..lamB, (V189.gc I ((t : ℂ) * (1 + σ * I)) -
          SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) *
          ((t : ℂ) * I)) - ∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
          (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))‖
      ≤ (2 * π)⁻¹ * (Cs * Q * X * En * (2 * lamB) + 4 * Ds * Q * X * En * (2 * π)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hseg harc)
    _ ≤ (2 * π)⁻¹ * ((Cs + 4 * Ds) * Q * X * En * (2 * lamB) +
          (Cs + 4 * Ds) * Q * X * En * (2 * π)) := by
        have hQXE : 0 ≤ Q * X * En := by positivity
        have : 0 ≤ (2 * π)⁻¹ := by positivity
        gcongr <;> nlinarith
    _ = _ := by rw [hlam]; ring


/-! ### Theorem 222 -/

/-- `J′(n) = ⌊κ/t_n⌋ = ⌊κ(4n/V)^{1/2}⌋`. -/
def Jpn (κ n : ℝ) : ℕ := ⌊κ / tn Vcl n⌋₊

lemma Vcl_pos : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge

lemma Wstar_sub {n : ℕ} (hn : 0 < n) (J : ℕ) :
    ‖Wstar Vcl n - (WJ V190.bP J n : ℂ)‖ ≤ 2 * ‖Jstar (tn Vcl n) n - MJI J n‖ := by
  rw [Wstar_eq Vcl_pos hn]
  set t := tn Vcl n
  have hJ : (((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * Jint t n)) = (1 + I) * Jstar t n := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hi : (∫ σ in (-lamB)..lamB, V189.gc I ((t : ℂ) * (1 + σ * I)) *
        cexp (((n : ℝ) : ℂ) * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) =
        Jint t n * ((t : ℂ) * I) := by
      rw [Jint, ← intervalIntegral.integral_mul_const]
      congr 1
    rw [Jstar, hi]
    push_cast
    field_simp
  have hW : WJ V190.bP J n = ((1 + I) * MJI J n).re := by
    rw [WJ, MJI, sq3, show I * ((Vcl / 2 : ℝ) : ℂ) = A1 by rw [A1]; push_cast; ring, mul_assoc]
  rw [hJ, hW, ← ofReal_sub, ← sub_re, ← mul_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have h1 : ‖(1 : ℂ) + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  gcongr

lemma tn_sq {n : ℝ} (hn : 0 < n) : tn Vcl n ^ 2 = Vcl / (4 * n) := by
  rw [tn, Real.sq_sqrt (by have := Vcl_pos; positivity)]

lemma n_mul_tn {n : ℝ} (hn : 0 < n) : n * tn Vcl n = Vcl / (4 * tn Vcl n) := by
  have ht := tn_pos Vcl_pos hn
  have h := tn_sq hn
  field_simp
  rw [h]; field_simp

lemma inv_two_tn {n : ℝ} (hn : 0 < n) : 1 / (2 * tn Vcl n) = √n / √Vcl := by
  have hV := Vcl_pos
  have ht : tn Vcl n = √Vcl / (2 * √n) := by
    rw [tn, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn := Real.sqrt_pos.2 hn
  have hsV := Real.sqrt_pos.2 hV
  rw [ht]; field_simp

/-- **Theorem 222** of v211, a soft form.

[formalises: v211 Theorem 222]

Scope: there is `κ* > 0` such that for every `0 < κ ≤ κ*` there are `c₂ < √V` and `C`, `N` with
`|W*(n) − W_{J′(n)}(n)| ≤ C·e^{c₂√n}` for `n ≥ N`, `J′(n) = ⌊κ/t_n⌋ = ⌊κ(4n/V)^{1/2}⌋` (`Jpn`),
`t_n = (V/(4n))^{1/2}`, `V = Cl₂(π/3)·…` the constant `Vcl`. `W*(n) = Wstar Vcl n` of Theorem
195 of v189, `W_J(n) = Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} b_jB_j(A₁, n)]` (`WJ bP`) with `b_j = bP j` of
Lemma P192 (a) of v190 and `B_j` the circle integral (the Bessel form is not formalised).
`κ* = min(ρ/16, 1)` with the radius `ρ` of Lemma P247 (soft form), and `c₂` is not explicit
(v211 gives neither explicitly; v212 Theorem 224 has `κ = √V/8`). -/
theorem theorem222 : ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
    ∃ c₂ : ℝ, c₂ < √Vcl ∧ ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖Wstar Vcl n - (WJ V190.bP (Jpn κ n) n : ℂ)‖ ≤ C * Real.exp (c₂ * √(n : ℝ)) := by
  obtain ⟨D⟩ := exists_saddleData
  obtain ⟨t₀, κ₀, ht₀, ht₀1, hκ₀, hF⟩ := D.hForm
  set B := D.bd
  obtain ⟨C, hC⟩ := B.P247_b ht₀ ht₀1 hκ₀ hF
  obtain ⟨K, hK⟩ := B.bP_bound ht₀ hκ₀ hF
  obtain ⟨C', hC'⟩ := V189.lemmaP189_b
  have hP : H247 B t₀ (min κ₀ B.s1) C := hC
  have h189 : H189 C' := hC'
  have hκ₁ : 0 < min κ₀ B.s1 := lt_min hκ₀ B.hs1
  have hρ := B.ρ_pos
  have hs1 := B.hs1
  have hV := Vcl_pos
  refine ⟨min (B.ρ / 16) 1, lt_min (by positivity) one_pos, fun κ hκ hκs ↦ ?_⟩
  have hκρ : κ ≤ B.ρ / 16 := hκs.trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 := hκs.trans (min_le_right _ _)
  set κ₁ := min κ₀ B.s1
  set κ₅ := min (min (κ₁ / 16) (min κ (0.9 * B.s1 / 16))) (Vcl / 8)
  have hκ₅ : 0 < κ₅ :=
    lt_min (lt_min (by positivity) (lt_min hκ (by positivity))) (by positivity)
  set c₂ := √Vcl - κ₅ / √Vcl
  have hsV := Real.sqrt_pos.2 hV
  refine ⟨c₂, by simp only [c₂]; have : 0 < κ₅ / √Vcl := by positivity
                 linarith, ?_⟩
  set δ := min (min t₀ (1 / 2)) (min (2 * κ / 3) (0.9 * B.s1 / 8))
  have hδ : 0 < δ := lt_min (lt_min ht₀ (by norm_num)) (lt_min (by positivity) (by positivity))
  set Cs := |C| * (1 + 4 * Real.exp 4) + |C'| + 2 * √(2 / √3) * K
  set K0 := (2 * π)⁻¹ * (2 * √15 + 2 * π) * (Cs + 4 * (2 * √(2 / √3) * K))
  refine ⟨2 * |K0| * (Nat.factorial 5 * (1 / (κ₅ / 2)) ^ 5), Vcl / (4 * δ ^ 2) + 1,
    fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn0' : 0 < n := by exact_mod_cast hn0
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have htδ : t ≤ δ := by
    rw [show t = √(Vcl / (4 * n)) from rfl, Real.sqrt_le_left hδ.le,
      div_le_iff₀ (by positivity)]
    have : Vcl / (4 * δ ^ 2) ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have ht0 : t ≤ t₀ := htδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht12 : t ≤ 1 / 2 := htδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 2 * κ / 3 := htδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht2 : t ≤ 0.9 * B.s1 / 8 := htδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  set J := Jpn κ n
  have hJ : (J : ℝ) ≤ κ / t := Nat.floor_le (by positivity)
  have hJ' : κ / t - 1 ≤ J := by
    have := Nat.lt_floor_add_one (κ / t); simp only [J, Jpn]; linarith
  have hb := Jstar_bound B hP h189 hK hκ₁ hκρ hκ1 ht ht0 ht12 ht1 ht2 hn0.le hJ hJ'
  -- the exponent
  have hnt := n_mul_tn hn0
  have hXE : Real.exp (Vcl / (4 * t) - κ₅ / t) * Real.exp (n * t) =
      Real.exp (-(κ₅ / 2 / t)) * Real.exp (c₂ * √(n : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hnt]
    congr 1
    have h2 := inv_two_tn hn0
    have hsq : √Vcl * √Vcl = Vcl := Real.mul_self_sqrt hV.le
    have e : c₂ * √(n : ℝ) = (Vcl - κ₅) * (1 / (2 * t)) := by
      rw [h2]
      calc c₂ * √(n : ℝ) = (√Vcl * √Vcl - κ₅) / √Vcl * √(n : ℝ) := by
            simp only [c₂]; field_simp
        _ = (Vcl - κ₅) * (√(n : ℝ) / √Vcl) := by rw [hsq]; ring
    rw [e]; ring
  have hQ : (1 / t) ^ 5 * Real.exp (-(κ₅ / 2 / t)) ≤ Nat.factorial 5 * (1 / (κ₅ / 2)) ^ 5 := by
    have h := V210.exp_neg_div_le (c := κ₅ / 2) (by positivity) ht 5
    calc (1 / t) ^ 5 * Real.exp (-(κ₅ / 2 / t))
        ≤ (1 / t) ^ 5 * (Nat.factorial 5 * (t / (κ₅ / 2)) ^ 5) := by gcongr
      _ = Nat.factorial 5 * (1 / (κ₅ / 2)) ^ 5 := by
          rw [div_pow, div_pow, one_pow]; field_simp
  have hK0 : K0 ≤ |K0| := le_abs_self _
  have hb' : ‖Jstar t n - MJI J n‖ ≤
      |K0| * (Nat.factorial 5 * (1 / (κ₅ / 2)) ^ 5) * Real.exp (c₂ * √(n : ℝ)) := by
    refine hb.trans ?_
    have e : K0 * (1 / t) ^ 5 * Real.exp (Vcl / (4 * t) - κ₅ / t) * Real.exp (n * t) =
        K0 * ((1 / t) ^ 5 * Real.exp (-(κ₅ / 2 / t))) * Real.exp (c₂ * √(n : ℝ)) := by
      rw [mul_assoc (K0 * (1 / t) ^ 5), hXE]; ring
    rw [e]
    have hE := (Real.exp_pos (c₂ * √(n : ℝ))).le
    have hq0 : 0 ≤ (1 / t) ^ 5 * Real.exp (-(κ₅ / 2 / t)) := by positivity
    calc K0 * ((1 / t) ^ 5 * Real.exp (-(κ₅ / 2 / t))) * Real.exp (c₂ * √(n : ℝ))
        ≤ |K0| * ((1 / t) ^ 5 * Real.exp (-(κ₅ / 2 / t))) * Real.exp (c₂ * √(n : ℝ)) := by
          gcongr
      _ ≤ |K0| * (Nat.factorial 5 * (1 / (κ₅ / 2)) ^ 5) * Real.exp (c₂ * √(n : ℝ)) := by
          gcongr
  refine (Wstar_sub hn0' J).trans ?_
  calc 2 * ‖Jstar t n - MJI J n‖ ≤ 2 * (|K0| * (Nat.factorial 5 * (1 / (κ₅ / 2)) ^ 5) *
        Real.exp (c₂ * √(n : ℝ))) := by gcongr
    _ = _ := by ring


/-- **Theorem 223** of v211 (Conjecture 1 with cut series), a soft form.

[formalises: v211 Theorem 223]

Scope: there is `κ* > 0` such that for every `0 < κ ≤ κ*` there are `c < √V` and `C`, `N` with
`|OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J′(n)}(n)| ≤ C·e^{c√n}` for `n ≥ N`, `J(n) = ⌊0.26(4n/V)^{1/2}⌋`
(`Jn`), `J′(n) = ⌊κ(4n/V)^{1/2}⌋` (`Jpn`). `M_J(n)` is `MJn` of v210 (the circle-integral form of
the first series), `W_J(n)` is `WJ bP` (Theorem 222); the Bessel forms are not formalised, and the
coefficients are those of the recipe (R) of v190 (`a_j = α_j`, `b_j = β_j` is Theorem 226 of v213).
`κ*`, `c` are not explicit, as in v211. -/
theorem theorem223 : ∃ κs : ℝ, 0 < κs ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κs →
    ∃ c : ℝ, c < √Vcl ∧ ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - V210.MJn (V210.Jn Vcl n) n - (-1) ^ n * (WJ V190.bP (Jpn κ n) n : ℂ)‖ ≤
        C * Real.exp (c * √(n : ℝ)) := by
  obtain ⟨κs, hκs, h222⟩ := theorem222
  refine ⟨κs, hκs, fun κ hκ hκ' ↦ ?_⟩
  obtain ⟨c₂, hc₂, C₂, N₂, h2⟩ := h222 κ hκ hκ'
  obtain ⟨C₁, N₁, h1⟩ := V210.corollary73_a_final
  have hV1 : 1 ≤ √Vcl := by rw [Real.one_le_sqrt]; exact V210.Vcl_ge
  refine ⟨max 0.994 c₂, max_lt (by linarith) hc₂, |C₁| + |C₂|, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 := h1 n ((le_max_left _ _).trans hn)
  have hn2 := h2 n ((le_max_right _ _).trans hn)
  have hs := Real.sqrt_nonneg (n : ℝ)
  have he1 : Real.exp (0.994 * √(n : ℝ)) ≤ Real.exp (max 0.994 c₂ * √(n : ℝ)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  have he2 : Real.exp (c₂ * √(n : ℝ)) ≤ Real.exp (max 0.994 c₂ * √(n : ℝ)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  have hpm : ‖((-1 : ℂ)) ^ n‖ = 1 := by simp
  have e : (V189.OE n : ℂ) - V210.MJn (V210.Jn Vcl n) n - (-1) ^ n * (WJ V190.bP (Jpn κ n) n : ℂ) =
      ((V189.OE n : ℂ) - V210.MJn (V210.Jn Vcl n) n - (-1) ^ n * Wstar Vcl n) +
        (-1) ^ n * (Wstar Vcl n - (WJ V190.bP (Jpn κ n) n : ℂ)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hpm, one_mul]
  have hE := (Real.exp_pos (max 0.994 c₂ * √(n : ℝ))).le
  calc _ ≤ C₁ * Real.exp (0.994 * √(n : ℝ)) + C₂ * Real.exp (c₂ * √(n : ℝ)) := add_le_add hn1 hn2
    _ ≤ |C₁| * Real.exp (max 0.994 c₂ * √(n : ℝ)) + |C₂| * Real.exp (max 0.994 c₂ * √(n : ℝ)) := by
        gcongr
        · exact le_abs_self _
        · exact le_abs_self _
    _ = _ := by ring

end MockTheta.V211
