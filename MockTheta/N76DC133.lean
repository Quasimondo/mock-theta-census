module

public import MockTheta.N76DC132
public import MockTheta.N53L6
import Mathlib.Tactic

/-!
# v265 Corollary 133: `K = O(|x|)` and the inequality `r_k ≤ 0`

Notation as in `N76DC132`; `W₁ = N46.n46_W1 a`, `w₁ = N53.n53_w1 a = Log W₁`,
`V_a = N53.n53_Va a`, `Vol(z) = N53.n53_Vol a` (`= Im V_a(w₁)`, `N53.n53_l_im_Vw1`), and

  `r_k(a, ε) = −cos ε·Vol(z) + sin ε·Re(V_a(w₁) + π²/12)`  (`n76_rk`).

* `n76_cor133_K`: if `ε < arctan(a/γ) < min(ε + 45°, 85°)`, then `K = O(|x|)` on `arg x = ε`;
* `n76_Tker_ge`: `|T_ker| ≥ c·e^{r_k/(2π|x|)}` for `|x| ≤ ¼`, `Re x > 0`;
* `n76_rk_neg`: `r_k < 0` under the hypothesis of `n76_cor133_K`;
* `n76_cor133` (tagged): v265 Corollary 133.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N53 MockTheta.N54

/-- `r_k(a, ε) = −cos ε·Vol(z) + sin ε·Re(V_a(w₁) + π²/12)`. -/
def n76_rk (a ε : ℝ) : ℝ :=
  -(Real.cos ε * n53_Vol a) + Real.sin ε * (n53_Va a (n53_w1 a) + (π : ℂ) ^ 2 / 12).re

/-- **`K = O(|x|)`** (Corollary 133, first statement). -/
theorem n76_cor133_K {a ε : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ π / 3)
    (h1 : ε < Real.arctan (a / n45_gamma))
    (h2 : Real.arctan (a / n45_gamma) < min (ε + π / 4) (17 * π / 36)) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ x : ℂ, x ≠ 0 → arg x = ε → ‖x‖ ≤ x₀ →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨θ1, hθ1⟩ := n76_g1_pos ha0 hε0 hε h2
  obtain ⟨θ2, hθ2⟩ := n76_g2_pos hε0 hε h1
  set η := min (n76_g1 (a, ε) θ1) (n76_g2 (a, ε) θ2)
  have hη : 0 < η := lt_min hθ1 hθ2
  obtain ⟨C, x₀, hC, hx₀, h298⟩ := n76_thm298 hη
  refine ⟨2 * C, x₀, by positivity, hx₀, fun x hx0 harg hx ↦ ?_⟩
  have g1 : η ≤ n76_g1 (a, ε) θ1 := min_le_left _ _
  have g2 : η ≤ n76_g2 (a, ε) θ2 := min_le_right _ _
  simp only [n76_g1, n76_g2, le_min_iff] at g1 g2
  obtain ⟨⟨c1, c2⟩, c3, c4, c5⟩ := g1
  obtain ⟨⟨d1, d2⟩, d3, d4, d5⟩ := g2
  subst harg
  have hA := (h298 x hx0 hx hε0 hε (θ1 - arg x) (by linarith) (by linarith) (by linarith) a
    ha0 ha1).1
  have hB := (h298 x hx0 hx hε0 hε (θ2 - arg x) (by linarith) (by linarith) (by linarith) a
    ha0 ha1).2
  rw [show θ1 - arg x + arg x = θ1 by ring] at hA
  rw [show θ2 - arg x + arg x = θ2 by ring] at hB
  have hA' := hA c1 c2
  have hB' := hB d1 d2
  set pre := I * n33_P x * cexp (-(π * I * a))
  set c := 1 / (1 - 2 * cexp (2 * π * I * a))
  have e : pre * n29_FI (π / 18) x (a / z9_b x) =
      (pre * n29_FJ (π / 18) x (a / z9_b x) - c) -
        (pre * (n29_FJ (π / 18) x (a / z9_b x) - n29_FI (π / 18) x (a / z9_b x)) - c) := by
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- `Re(i·e^{−iε}·V) = sin ε·Re V − cos ε·Im V`. -/
lemma n76_re_rot_I (ε : ℝ) (V : ℂ) :
    (I * cexp (-((ε : ℂ) * I)) * V).re = Real.sin ε * V.re - Real.cos ε * V.im := by
  have hre := MockTheta.N63.n63_e_u_re ε
  have him := MockTheta.N63.n63_e_u_im ε
  simp only [mul_re, mul_im, I_re, I_im, hre, him]
  ring

/-- The constant of the lower bound of `|T_ker|`. -/
def n76_cT (a : ℝ) : ℝ := √‖(1 + n46_W1 a) / (1 + 2 * n46_W1 a)‖ / 8

lemma n76_W1_eq (a : ℝ) : n46_W1 a ^ 2 + n46_W1 a = cexp (-(2 * π * I * a)) := by
  have h := n46_W_eq a
  rw [show -(2 * π * I * (a : ℂ)) = -(2 * π * a * I) by ring, ← h, n46_W1]
  ring

lemma n76_W1_ne {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    1 + n46_W1 a ≠ 0 ∧ 1 + 2 * n46_W1 a ≠ 0 := by
  constructor
  · rw [n46_W1, show 1 + (-1 - n46_W a) = -n46_W a by ring]
    exact neg_ne_zero.2 (n46_W_ne h0 h1)
  · rw [n46_W1, show 1 + 2 * (-1 - n46_W a) = -(1 + 2 * n46_W a) by ring]
    exact neg_ne_zero.2 (n46_one_add_two_W_ne a)

lemma n76_cT_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < n76_cT a := by
  obtain ⟨hA, hB⟩ := n76_W1_ne h0 h1
  unfold n76_cT
  have : 0 < ‖(1 + n46_W1 a) / (1 + 2 * n46_W1 a)‖ := norm_pos_iff.2 (div_ne_zero hA hB)
  positivity

/-- **The size of `T_ker`**: `|T_ker| ≥ c·e^{r_k/(2π|x|)}` for `|x| ≤ ¼`, `Re x > 0`. -/
theorem n76_Tker_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re)
    (hx4 : ‖x‖ ≤ 1 / 4) :
    n76_cT a * Real.exp (n76_rk a (arg x) / (2 * π * ‖x‖)) ≤
      ‖I * n33_P x * cexp (-(π * I * a)) * n54_s_M a (n46_W1 a) x‖ := by
  have hpi := Real.pi_pos
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hb := n29_b_ne hxr
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hb2 : ‖z9_b x‖ ^ 2 = ‖x‖ := n76_norm_b hxr
  obtain ⟨hA, hB⟩ := n76_W1_ne h0 h1
  set W := n46_W1 a
  set t : ℂ := -2 * π * I * x with ht
  set U := n53_Va a (n53_w1 a)
  set q := qOf (-x / 6)
  set S := (2 * π * t * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ)
  set E := cexp ((U + (π : ℂ) ^ 2 / 12) / t)
  have hq : 1 / 4 ≤ ‖q‖ := by
    have h := (n76_q_bounds hx4).1
    have h' := norm_sub_norm_le 1 q
    rw [norm_one, norm_sub_rev] at h'
    linarith
  -- the algebraic form
  have hQ : qOf (1 / (48 * x)) = cexp (π * I / (24 * x)) := by
    unfold qOf; congr 1; field_simp; ring
  have hE : cexp (π * I / (24 * x)) * cexp (N51.n51_dV a (Complex.log W) / t) = E := by
    rw [← Complex.exp_add]
    congr 1
    have hU : N51.n51_dV a (Complex.log W) = U := rfl
    rw [hU, ht]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hT : I * n33_P x * cexp (-(π * I * a)) * n54_s_M a W x =
      I * cexp (-(π * I * a)) * (q * S * E) / (((√2 : ℝ) : ℂ) * z9_b x * (2 * π * z9_b x)) := by
    rw [← hE]
    simp only [n33_P, n54_s_M, hQ, q, S, t]
    field_simp
  -- the norms
  have hnI : ‖I * cexp (-(π * I * a))‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul,
      show -(π * I * (a : ℂ)) = ((-(π * a) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  set κ := ‖(1 + W) / (1 + 2 * W)‖
  have hS : ‖S‖ = 2 * π * √‖x‖ * √κ := by
    simp only [S]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, show 2 * π * t * (1 + W) / (1 + 2 * W) =
        2 * π * t * ((1 + W) / (1 + 2 * W)) by ring, norm_mul, norm_mul, hnt,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    rw [show 2 * π * (2 * π * ‖x‖) * κ = (2 * π) ^ 2 * (‖x‖ * κ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (norm_nonneg _)]
    ring
  have hEn : ‖E‖ = Real.exp (n76_rk a (arg x) / (2 * π * ‖x‖)) := by
    simp only [E]
    rw [Complex.norm_exp, ht, n76_re_div_t hx0, n76_re_rot_I, n76_rk]
    congr 2
    have hV : (U + (π : ℂ) ^ 2 / 12).im = n53_Vol a := by
      rw [Complex.add_im, n53_l_im_Vw1 h0 h1]
      simp [← Complex.ofReal_pow]
    rw [hV]; ring
  have hden : ‖((√2 : ℝ) : ℂ) * z9_b x * (2 * π * z9_b x)‖ = √2 * (2 * π) * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hpi.le, ← hb2]
    ring
  rw [hT, norm_div, norm_mul, hnI, one_mul, norm_mul, norm_mul, hS, hEn, hden]
  -- `‖q‖·2π√|x|√κ·e/(√2·2π|x|) ≥ √κ·e/8`
  set ex := Real.exp (n76_rk a (arg x) / (2 * π * ‖x‖))
  have hex : 0 < ex := Real.exp_pos _
  have hsx : 0 < √‖x‖ := Real.sqrt_pos.2 hn
  have hsx1 : √‖x‖ ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsxx : √‖x‖ * √‖x‖ = ‖x‖ := Real.mul_self_sqrt hn.le
  have h2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2p : 0 < √2 := by positivity
  have hκ : 0 ≤ √κ := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity), n76_cT]
  have key : √κ * ex * (√2 * (2 * π) * ‖x‖) ≤ 8 * (‖q‖ * (2 * π * √‖x‖ * √κ) * ex) := by
    have : √2 * √‖x‖ ≤ 8 * ‖q‖ := by nlinarith
    have hc : 0 ≤ √κ * ex * (2 * π) * √‖x‖ := by positivity
    have e1 : √κ * ex * (√2 * (2 * π) * ‖x‖) = (√κ * ex * (2 * π) * √‖x‖) * (√2 * √‖x‖) := by
      linear_combination (-(√κ * ex * √2 * (2 * π))) * hsxx
    have e2 : 8 * (‖q‖ * (2 * π * √‖x‖ * √κ) * ex) = (√κ * ex * (2 * π) * √‖x‖) * (8 * ‖q‖) := by
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hc
  linarith

/-- A point `x = s·e^{iε}`. -/
lemma n76_ray {ε s : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ π / 3) (hs : 0 < s) :
    (s : ℂ) * cexp (ε * I) ≠ 0 ∧ arg ((s : ℂ) * cexp (ε * I)) = ε ∧
      ‖(s : ℂ) * cexp (ε * I)‖ = s ∧ 0 < ((s : ℂ) * cexp (ε * I)).re := by
  have hpi := Real.pi_pos
  refine ⟨mul_ne_zero (by exact_mod_cast hs.ne') (Complex.exp_ne_zero _), ?_, ?_, ?_⟩
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((Real.cos ε : ℝ) : ℂ) + (Real.sin ε : ℝ) * I =
      Complex.cos ε + Complex.sin ε * I by push_cast; ring]
    exact arg_mul_cos_add_sin_mul_I hs ⟨by linarith, by linarith⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hs (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- **`r_k < 0`** where both parts of Theorem 298 apply. -/
theorem n76_rk_neg {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 ≤ ε) (hε : ε ≤ π / 3)
    (h1 : ε < Real.arctan (a / n45_gamma))
    (h2 : Real.arctan (a / n45_gamma) < min (ε + π / 4) (17 * π / 36)) :
    n76_rk a ε < 0 := by
  have hpi := Real.pi_pos
  by_contra hr
  push Not at hr
  obtain ⟨C₂, x₀, hC₂, hx₀, hK⟩ := n76_cor133_K ha0 ha1.le hε0 hε h1 h2
  obtain ⟨C₁, x₁, hx₁, hM⟩ := n76_cor132_K ha0 ha1 (n76_W1_eq a) (n53_l_W1_im_neg ha0 ha1)
  have hc := n76_cT_pos ha0 ha1
  set s := min (min x₀ x₁) (min (1 / 4) (min (1 / (2 * (|C₁| + 1))) (n76_cT a / (4 * C₂))))
  have hs : 0 < s := lt_min (lt_min hx₀ hx₁) (lt_min (by norm_num) (lt_min (by positivity)
    (by positivity)))
  obtain ⟨hx0, harg, hxn, hxr⟩ := n76_ray hε0 hε hs
  set x := (s : ℂ) * cexp (ε * I)
  have hs0 : s ≤ x₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hs1 : s ≤ x₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hs4 : s ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hs5 : s ≤ 1 / (2 * (|C₁| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs6 : s ≤ n76_cT a / (4 * C₂) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKx := hK x hx0 harg (by rw [hxn]; exact hs0)
  have hMx := hM x hx0 (by rw [hxn]; exact hs1) (by rw [harg]; exact hε0) (by rw [harg]; exact hε)
  have hTx := n76_Tker_ge ha0 ha1 hx0 hxr (by rw [hxn]; exact hs4)
  rw [harg, hxn] at hTx
  rw [hxn] at hKx hMx
  set K := I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)
  set T := I * n33_P x * cexp (-(π * I * a)) * n54_s_M a (n46_W1 a) x
  -- `|T| ≥ c`, `|T|/2 ≤ |K| ≤ C₂ s < c/2`
  have hT1 : n76_cT a ≤ ‖T‖ := by
    refine le_trans ?_ hTx
    have : 1 ≤ Real.exp (n76_rk a ε / (2 * π * s)) := Real.one_le_exp (by positivity)
    nlinarith
  have hC1 : C₁ * s ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity)).1 hs5
    have : C₁ ≤ |C₁| := le_abs_self C₁
    nlinarith
  have hTK : ‖T‖ ≤ ‖K‖ + C₁ * s * ‖T‖ := by
    have := norm_sub_norm_le T K
    have h' : ‖T - K‖ = ‖K - T‖ := norm_sub_rev _ _
    linarith
  have hKs : C₂ * s ≤ n76_cT a / 4 := by
    rw [le_div_iff₀ (by positivity)] at hs6; linarith
  have hTn := norm_nonneg T
  nlinarith

/-- `arctan(a/γ) < 85°` for `a ≤ 1`. -/
lemma n76_arctan_lt85 {a : ℝ} (ha : a ≤ 1) : Real.arctan (a / n45_gamma) < 17 * π / 36 := by
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d4
  have hp3 := Real.pi_gt_d4
  have hg := n76_gamma_pos
  have hgl : 11 / 100 < n45_gamma := by
    unfold n45_gamma
    rw [lt_div_iff₀ (by positivity)]
    have := Real.log_two_gt_d9
    nlinarith
  -- `cos 85° = sin 5° ≤ π/36`, `sin 85° = cos 5° ≥ 1 − (π/36)²/2`
  have hc : Real.cos (17 * π / 36) = Real.sin (π / 36) := by
    rw [show 17 * π / 36 = π / 2 - π / 36 by ring, Real.cos_pi_div_two_sub]
  have hs : Real.sin (17 * π / 36) = Real.cos (π / 36) := by
    rw [show 17 * π / 36 = π / 2 - π / 36 by ring, Real.sin_pi_div_two_sub]
  have hsin := Real.sin_le (by positivity : 0 ≤ π / 36)
  have hcos := Real.one_sub_sq_div_two_le_cos (x := π / 36)
  have hcpos : 0 < Real.cos (17 * π / 36) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hkey : a / n45_gamma * Real.cos (17 * π / 36) < Real.sin (17 * π / 36) := by
    rw [hc, hs]
    have h1 : a / n45_gamma ≤ 100 / 11 := by
      rw [div_le_iff₀ hg]; nlinarith
    have hsp : 0 ≤ Real.sin (π / 36) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have h2 : a / n45_gamma * Real.sin (π / 36) ≤ 100 / 11 * (π / 36) := by
      rcases le_or_gt 0 (a / n45_gamma) with h | h
      · exact mul_le_mul h1 hsin hsp (by norm_num)
      · nlinarith
    nlinarith
  have htan : a / n45_gamma < Real.tan (17 * π / 36) := by
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcpos]; exact hkey
  calc Real.arctan (a / n45_gamma) < Real.arctan (Real.tan (17 * π / 36)) :=
        Real.arctan_strictMono htan
    _ = 17 * π / 36 := Real.arctan_tan (by linarith) (by linarith)

/-- **`r_k ≤ 0`** for `0 < a < 1`, `0 < ε ≤ 60°`, `tan ε < a/γ`. -/
theorem n76_rk_nonpos {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) (hε : ε ≤ π / 3)
    (htan : Real.tan ε < a / n45_gamma) : n76_rk a ε ≤ 0 := by
  have hpi := Real.pi_pos
  set A := Real.arctan (a / n45_gamma)
  have hεA : ε < A := by
    rw [← Real.arctan_tan (x := ε) (by linarith) (by linarith)]
    exact Real.arctan_strictMono htan
  have hA85 : A < 17 * π / 36 := n76_arctan_lt85 ha1.le
  have hA90 : A < π / 2 := Real.arctan_lt_pi_div_two _
  set ε' := max ε (min (π / 3) (A - π / 36))
  have he1 : ε ≤ ε' := le_max_left _ _
  have he2 : ε' ≤ π / 3 := max_le hε (min_le_left _ _)
  have he3 : ε' < A := max_lt hεA ((min_le_right _ _).trans_lt (by linarith))
  have he4 : A < ε' + π / 4 := by
    rcases min_choice (π / 3) (A - π / 36) with h | h
    · have : π / 3 ≤ ε' := h ▸ le_max_right _ _
      linarith
    · have : A - π / 36 ≤ ε' := h ▸ le_max_right _ _
      linarith
  have hneg := n76_rk_neg ha0 ha1 (by linarith) he2 he3 (lt_min he4 hA85)
  have hV := n53_vv_Vol_pos ha0 ha1
  unfold n76_rk at hneg ⊢
  set ρ := (n53_Va a (n53_w1 a) + (π : ℂ) ^ 2 / 12).re
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc' : 0 < Real.cos ε' := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsn : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
  rcases le_or_gt ρ 0 with hρ | hρ
  · nlinarith
  · -- `sin ε·cos ε′ ≤ sin ε′·cos ε`
    have hsub : 0 ≤ Real.sin (ε' - ε) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hsub
    have h1 : Real.sin ε * ρ * Real.cos ε' ≤ Real.sin ε' * Real.cos ε * ρ := by nlinarith
    have h2 : Real.sin ε' * ρ < Real.cos ε' * n53_Vol a := by linarith
    have h3 : Real.sin ε * ρ * Real.cos ε' < Real.cos ε * Real.cos ε' * n53_Vol a := by
      nlinarith
    have h4 : Real.sin ε * ρ < Real.cos ε * n53_Vol a := by
      by_contra h
      push Not at h
      nlinarith
    linarith

/-- **v265 Corollary 133.** If `ε < arctan(a/γ) < min(ε + 45°, 85°)`, with `0 ≤ ε ≤ 60°`, then
`K = i·P·e^{−πia}·I(a/b) = O(|x|)`. Consequently, for all `0 < a < 1` and `0 < ε ≤ 60°` with
`tan ε < a/γ`: `r_k(a, ε) = −cos ε·Vol(z) + sin ε·Re(V_a(w₁) + π²/12) ≤ 0`.

Scope: `x` with `arg x = ε`, `P = N33.n33_P x`, `I = n29_FI (π/18) x`, `0 < a ≤ 1` in the first
statement; `Vol(z) = N53.n53_Vol a = −Im V(w₀)`, `w₁ = N53.n53_w1 a`, `V_a = N53.n53_Va a`
(`r_k = n76_rk`). The proof gives `r_k < 0` where both parts of Theorem 298 apply.
[formalises: v265 Corollary 133] -/
theorem n76_cor133 :
    (∀ a ε : ℝ, 0 < a → a ≤ 1 → 0 ≤ ε → ε ≤ π / 3 → ε < Real.arctan (a / n45_gamma) →
      Real.arctan (a / n45_gamma) < min (ε + π / 4) (17 * π / 36) →
      ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ x : ℂ, x ≠ 0 → arg x = ε → ‖x‖ ≤ x₀ →
        ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖) ∧
    (∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε → ε ≤ π / 3 → Real.tan ε < a / n45_gamma →
      -(Real.cos ε * n53_Vol a) + Real.sin ε * (n53_Va a (n53_w1 a) + (π : ℂ) ^ 2 / 12).re ≤
        0) :=
  ⟨fun _ _ ha0 ha1 hε0 hε h1 h2 ↦ n76_cor133_K ha0 ha1 hε0 hε h1 h2,
    fun _ _ ha0 ha1 hε0 hε htan ↦ n76_rk_nonpos ha0 ha1 hε0 hε htan⟩

end MockTheta.N76
