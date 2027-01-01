module

public import MockTheta.N77S10Pt
public import MockTheta.N77S10Ray
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3c) on the radius: `|M_c| ≤ C·T^{−1/2}·e^{a/4 + g(a)/T}`

At `x = iT/(2π)`, `0 < T ≤ 1`, `c ≤ 0`, `a = −2cT`: Theorem 120 on the contour `C` with apex
`y₀ = w₊/(2πb)`, `w₊ = 2πi/3`, right ray of direction `e^{iπ/3}` and left ray of direction
`e^{7iπ/6}` (in the coordinate `w = 2πby`; `arg b = π/4`), the left ray rotated to the horizontal
(`integral_ray_rotate`; there are no poles in the sector and the integrand is `O(e^{−κR² + LR})`).
On the horizontal ray the exponent is `π²/12 + (ax/2 − I₂(x))` (`n77_s10_main`, `n77_s10_tail`),
on the right ray it is `f(s) ≤ π²/12` (`n77_s10_f_le`). Hence
`|M_c| ≤ C·T^{−1/2}·e^{a/4 + g(a)/T}` (`n77_s10_M_le`), `g(a) = sup_{x ≥ 0}(ax/2 − I₂(x))`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.V189 MockTheta.N74 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

/-! ### Geometry at `x = iT/(2π)` -/

lemma n77_s10_x_ne {T : ℝ} (hT : 0 < T) : n77_s10_x T ≠ 0 :=
  z9_ne_zero (n77_s10_x_im_pos hT)

lemma n77_s10_arg_x {T : ℝ} (hT : 0 < T) : arg (n77_s10_x T) = π / 2 := by
  rw [n77_s10_x_eq, arg_real_mul I (by positivity), arg_I]

lemma n77_s10_arg_b {T : ℝ} (hT : 0 < T) : arg (z9_b (n77_s10_x T)) = π / 4 := by
  have hx := n77_s10_x_ne hT
  rw [z9_b, _root_.sqrt_eq_exp hx, arg_exp]
  have h1 := neg_pi_lt_arg (n77_s10_x T)
  have h2 := arg_le_pi (n77_s10_x T)
  have hpi := Real.pi_pos
  have e : (Complex.log (n77_s10_x T) / 2).im = arg (n77_s10_x T) / 2 := by
    rw [div_ofNat_im, log_im]
  rw [e, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩, n77_s10_arg_x hT]
  ring

lemma n77_s10_norm_x {T : ℝ} (hT : 0 < T) : ‖n77_s10_x T‖ = T / (2 * π) := by
  rw [n77_s10_x_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- `ρ = 2π|b| = √(2πT)`. -/
def n77_s10_rho (T : ℝ) : ℝ := 2 * π * ‖z9_b (n77_s10_x T)‖

lemma n77_s10_rho_sq {T : ℝ} (hT : 0 < T) : n77_s10_rho T ^ 2 = 2 * π * T := by
  rw [n77_s10_rho, mul_pow, n74_f_norm_b_sq (n77_s10_x_im_pos hT), n77_s10_norm_x hT]
  field_simp

lemma n77_s10_rho_pos {T : ℝ} (hT : 0 < T) : 0 < n77_s10_rho T := by
  rw [n77_s10_rho]
  have := norm_pos_iff.2 (z9_b_ne_zero (n77_s10_x_im_pos hT))
  positivity

lemma n77_s10_sqrt_le_rho {T : ℝ} (hT : 0 < T) : √T ≤ n77_s10_rho T := by
  rw [Real.sqrt_le_left (n77_s10_rho_pos hT).le, n77_s10_rho_sq hT]
  nlinarith [Real.pi_gt_three]

lemma n77_s10_two_pi_b_exp {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    2 * π * z9_b (n77_s10_x T) * cexp (θ * I) =
      (n77_s10_rho T : ℂ) * cexp (((θ + π / 4 : ℝ) : ℂ) * I) := by
  have hb := norm_mul_exp_arg_mul_I (z9_b (n77_s10_x T))
  rw [n77_s10_arg_b hT] at hb
  rw [← hb, n77_s10_rho]
  push_cast
  rw [show (θ + π / 4 : ℂ) * I = (π / 4 : ℂ) * I + θ * I by ring, Complex.exp_add]
  ring

/-- The apex `y₀ = w₊/(2πb)`. -/
def n77_s10_y0 (T : ℝ) : ℂ := n77_s10_wp / (2 * π * z9_b (n77_s10_x T))

lemma n77_s10_two_pi_b_ne {T : ℝ} (hT : 0 < T) : (2 : ℂ) * π * z9_b (n77_s10_x T) ≠ 0 :=
  n74_f_two_pi_b_ne (n77_s10_x_im_pos hT)

lemma n77_s10_pt2 {T : ℝ} (hT : 0 < T) (θ φ a c : ℝ) :
    n77_s10_y0 T + a * cexp (θ * I) + c * cexp (φ * I) =
      (n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * cexp (((θ + π / 4 : ℝ) : ℂ) * I) +
        ((n77_s10_rho T * c : ℝ) : ℂ) * cexp (((φ + π / 4 : ℝ) : ℂ) * I)) /
        (2 * π * z9_b (n77_s10_x T)) := by
  have h := n77_s10_two_pi_b_ne hT
  rw [eq_div_iff h]
  have h1 := n77_s10_two_pi_b_exp hT θ
  have h2 := n77_s10_two_pi_b_exp hT φ
  calc (n77_s10_y0 T + a * cexp (θ * I) + c * cexp (φ * I)) * (2 * π * z9_b (n77_s10_x T)) =
      n77_s10_y0 T * (2 * π * z9_b (n77_s10_x T)) +
        a * (2 * π * z9_b (n77_s10_x T) * cexp (θ * I)) +
        c * (2 * π * z9_b (n77_s10_x T) * cexp (φ * I)) := by ring
    _ = _ := by rw [h1, h2, n77_s10_y0, div_mul_cancel₀ _ h]; push_cast; ring

lemma n77_s10_pt1 {T : ℝ} (hT : 0 < T) (θ r : ℝ) :
    n77_s10_y0 T + r * cexp (θ * I) =
      (n77_s10_wp + ((n77_s10_rho T * r : ℝ) : ℂ) * cexp (((θ + π / 4 : ℝ) : ℂ) * I)) /
        (2 * π * z9_b (n77_s10_x T)) := by
  have := n77_s10_pt2 hT θ 0 r 0
  simpa using this

/-- The three directions (in `w`): `e^{7iπ/6}`, `e^{iπ/3}`, `e^{iπ} = −1`. -/
def n77_s10_E1 : ℂ := -((√3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * I

lemma n77_s10_exp_t1 : cexp (((11 * π / 12 + π / 4 : ℝ) : ℂ) * I) = n77_s10_E1 := by
  rw [show 11 * π / 12 + π / 4 = π / 6 + π by ring, Complex.exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six,
    n77_s10_E1]
  push_cast; ring

lemma n77_s10_exp_t2 : cexp (((π / 12 + π / 4 : ℝ) : ℂ) * I) = n77_s10_e3 := by
  rw [show π / 12 + π / 4 = π / 3 by ring, Complex.exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three, n77_s10_e3]
  push_cast; ring

lemma n77_s10_exp_t3 : cexp (((3 * π / 4 + π / 4 : ℝ) : ℂ) * I) = -1 := by
  rw [show 3 * π / 4 + π / 4 = π by ring, Complex.exp_pi_mul_I]

/-! ### Poles -/

lemma n77_s10_poles {T : ℝ} (hT : 0 < T) (m n : ℕ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z9_pt (n77_s10_x T) (m + 1 / 2) (n + 1 / 2) =
      n77_s10_y0 T + s * cexp ((11 * π / 12 : ℝ) * I) + t * cexp ((π / 12 : ℝ) * I) := by
  have hρ := n77_s10_rho_pos hT
  have hpi := Real.pi_gt_three
  set X : ℝ := -((m + 1 / 2) * T) with hX
  set Y : ℝ := π * (2 * n + 1) - 2 * π / 3 with hY
  have hX0 : X < 0 := by rw [hX]; have := Nat.cast_nonneg (α := ℝ) m; nlinarith
  have hY0 : 0 < Y := by rw [hY]; have := Nat.cast_nonneg (α := ℝ) n; nlinarith
  have h3 := Real.sqrt_nonneg 3
  refine ⟨(Y - √3 * X) / n77_s10_rho T, (-X + √3 * Y) / n77_s10_rho T,
    div_pos (by nlinarith) hρ, div_pos (by nlinarith) hρ, ?_⟩
  rw [n77_s10_pt2 hT, n77_s10_exp_t1, n77_s10_exp_t2, eq_div_iff (n77_s10_two_pi_b_ne hT),
    mul_comm, z9_two_pi_b_pt (n77_s10_x_im_pos hT)]
  rw [mul_div_cancel₀ _ hρ.ne', mul_div_cancel₀ _ hρ.ne', n77_s10_E1, n77_s10_e3, n77_s10_wp]
  have ht := n77_s10_t T
  have hsq : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast n77_s10_sqrt3_sq
  rw [hX, hY]
  push_cast
  linear_combination (-((m : ℂ) + 1 / 2)) * ht -
    ((-(((m : ℂ) + 1 / 2) * T) + (π * (2 * n + 1) - 2 * π / 3) * I) / 2) * hsq

/-! ### The sector between the two left rays -/

lemma n77_s10_norm_li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖li2 z‖ ≤ π ^ 2 / 6 := by
  have hs := (MockTheta.N75.n75_m_li2_summable hz).norm
  have h1 : ‖li2 z‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 :=
    (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (MockTheta.N75.n75_m_norm_li2_term_le hz)
      summable_inv_sq')
  have h2 : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
    rw [← hasSum_Li2R_one.tsum_eq]; simp
  linarith

/-- The point `w₊ + ρ(a·e^{7iπ/6} − c)` of the sector. -/
lemma n77_s10_sector_re_im {T a c : ℝ} :
    (n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * n77_s10_E1 +
        ((n77_s10_rho T * c : ℝ) : ℂ) * -1).re = -(n77_s10_rho T * (a * (√3 / 2) + c)) ∧
    (n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * n77_s10_E1 +
        ((n77_s10_rho T * c : ℝ) : ℂ) * -1).im = 2 * π / 3 - n77_s10_rho T * a / 2 := by
  constructor <;> simp [n77_s10_wp, n77_s10_E1] <;> ring

/-- **The sector bound**: Gaussian decay of the integrand between the left rays. -/
lemma n77_s10_sector {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (c : ℝ) {a d : ℝ} (ha : 0 ≤ a)
    (hd : 0 ≤ d) :
    ‖z9_F (n77_s10_x T) (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        ((n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * n77_s10_E1 +
          ((n77_s10_rho T * d : ℝ) : ℂ) * -1) / (2 * π * z9_b (n77_s10_x T)))‖ ≤
      2 * Real.exp (5 / 4) * Real.exp ((π ^ 2 / 9 + π ^ 2 / 6) / T) *
        Real.exp (-(n77_s10_rho T ^ 2 / (8 * T) * (a + d) ^ 2) +
          |c| * n77_s10_rho T * (a + d)) := by
  set W := n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * n77_s10_E1 +
    ((n77_s10_rho T * d : ℝ) : ℂ) * -1 with hW
  obtain ⟨hre, him⟩ := n77_s10_sector_re_im (T := T) (a := a) (c := d)
  rw [← hW] at hre him
  have hρ := n77_s10_rho_pos hT
  have h3 : (1 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq := n77_s10_sqrt3_sq
  have hpi := Real.pi_pos
  have hWre : W.re ≤ 0 := by rw [hre]; have := mul_nonneg hρ.le (by positivity :
    (0 : ℝ) ≤ a * (√3 / 2) + d); linarith
  have hWim : W.im ≤ 2 * π / 3 := by rw [him]; have := mul_nonneg hρ.le ha; linarith
  refine (n77_s10_F_left hT hT1 c hWre hWim).trans ?_
  rw [mul_assoc (2 * Real.exp (5 / 4)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  -- the exponent
  have hz : ‖-cexp W‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hWre
  have hli := (abs_le.1 ((abs_re_le_norm _).trans (n77_s10_norm_li2_le hz))).1
  have hsqW : (W ^ 2).re = W.re ^ 2 - W.im ^ 2 := by rw [sq, mul_re]; ring
  have hq : (W ^ 2).re ≥ n77_s10_rho T ^ 2 * (a + d) ^ 2 / 2 - 4 * π ^ 2 / 9 := by
    rw [hsqW, hre, him]
    have e1 : 0 ≤ n77_s10_rho T * a := mul_nonneg hρ.le ha
    have e2 : 0 ≤ n77_s10_rho T ^ 2 * a * d * (√3 - 1) := by
      have := mul_nonneg (mul_nonneg (sq_nonneg (n77_s10_rho T)) ha) hd
      nlinarith
    nlinarith [sq_nonneg (n77_s10_rho T * d), mul_nonneg e1 hpi.le]
  have hc : c * W.re ≤ |c| * n77_s10_rho T * (a + d) := by
    rw [hre]
    have hp : 0 ≤ n77_s10_rho T * (a * (√3 / 2) + d) := by positivity
    have hp2 : n77_s10_rho T * (a * (√3 / 2) + d) ≤ n77_s10_rho T * (a + d) := by
      have : √3 / 2 ≤ 1 := by
        have : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      gcongr; nlinarith
    have := neg_abs_le c
    nlinarith [abs_nonneg c]
  have hT' : 0 < 8 * T := by positivity
  have key : (-(W ^ 2).re / 4 - (li2 (-cexp W)).re) / T ≤
      (π ^ 2 / 9 + π ^ 2 / 6) / T - n77_s10_rho T ^ 2 / (8 * T) * (a + d) ^ 2 := by
    rw [div_le_iff₀ hT, sub_mul, div_mul_cancel₀ _ hT.ne',
      show n77_s10_rho T ^ 2 / (8 * T) * (a + d) ^ 2 * T = n77_s10_rho T ^ 2 * (a + d) ^ 2 / 8 by
        field_simp]
    linarith
  linarith

lemma n77_s10_D_ne {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {W : ℂ} (him : W.im ≤ 2 * π / 3) :
    z9_D (n77_s10_x T) (W / (2 * π * z9_b (n77_s10_x T))) ≠ 0 := by
  have h := (n77_s10_D_bounds hT hT1 him).1
  rw [← n74_f_D_eq (n77_s10_x_im_pos hT), n74_f_D] at h
  intro h0; rw [h0, norm_zero] at h; linarith

lemma n77_s10_diff {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (u : ℂ) {W : ℂ} (him : W.im ≤ 2 * π / 3) :
    DifferentiableAt ℂ (z9_F (n77_s10_x T) u) (W / (2 * π * z9_b (n77_s10_x T))) := by
  have hx := n77_s10_x_im_pos hT
  have hD := n77_s10_D_ne hT hT1 him
  exact ((z9_differentiable_N hx _).div (z9_differentiable_D hx _) hD).mul
    (z9_differentiable_gauss u _)

/-- **The rotation**: the left ray of `C` may be replaced by the horizontal ray. -/
lemma n77_s10_rotate {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (c : ℝ) :
    ∫ r in Ioi (0 : ℝ), z9_F (n77_s10_x T)
        (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (n77_s10_y0 T + r * cexp ((11 * π / 12 : ℝ) * I)) * cexp ((11 * π / 12 : ℝ) * I) =
      ∫ r in Ioi (0 : ℝ), z9_F (n77_s10_x T)
        (c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T)))
        (n77_s10_y0 T + r * cexp ((3 * π / 4 : ℝ) * I)) * cexp ((3 * π / 4 : ℝ) * I) := by
  set u := c * z7_t (n77_s10_x T) / (2 * π * z9_b (n77_s10_x T))
  set v := cexp ((11 * π / 12 : ℝ) * I)
  set w := cexp ((3 * π / 4 : ℝ) * I)
  have hρ := n77_s10_rho_pos hT
  have hpi := Real.pi_pos
  have hpt : ∀ a d : ℝ, n77_s10_y0 T + a * v + d * w =
      (n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * n77_s10_E1 +
        ((n77_s10_rho T * d : ℝ) : ℂ) * -1) / (2 * π * z9_b (n77_s10_x T)) := fun a d ↦ by
    rw [n77_s10_pt2 hT, n77_s10_exp_t1, n77_s10_exp_t3]
  have him : ∀ a d : ℝ, 0 ≤ a → (n77_s10_wp + ((n77_s10_rho T * a : ℝ) : ℂ) * n77_s10_E1 +
      ((n77_s10_rho T * d : ℝ) : ℂ) * -1).im ≤ 2 * π / 3 := fun a d ha ↦ by
    rw [(n77_s10_sector_re_im (T := T) (a := a) (c := d)).2]
    have := mul_nonneg hρ.le ha; linarith
  have hdiff : ∀ a : ℝ, 0 ≤ a → ∀ d : ℝ, 0 ≤ d →
      DifferentiableAt ℂ (z9_F (n77_s10_x T) u) (n77_s10_y0 T + a * v + d * w) :=
    fun a ha d _ ↦ by rw [hpt]; exact n77_s10_diff hT hT1 u (him a d ha)
  set K := 2 * Real.exp (5 / 4) * Real.exp ((π ^ 2 / 9 + π ^ 2 / 6) / T)
  have hκ : 0 < n77_s10_rho T ^ 2 / (8 * T) := by positivity
  have hb : ∀ a d : ℝ, 0 ≤ a → 0 ≤ d →
      ‖z9_F (n77_s10_x T) u (n77_s10_y0 T + a * v + d * w)‖ ≤
        K * Real.exp (-(n77_s10_rho T ^ 2 / (8 * T) * (a + d) ^ 2) +
          |c| * n77_s10_rho T * (a + d)) := fun a d ha hd ↦ by
    rw [hpt]; exact n77_s10_sector hT hT1 c ha hd
  refine integral_ray_rotate hdiff ?_ ?_ ?_
  · refine tendsto_segInt_zero (C := K) (K := 2) (L := |c| * n77_s10_rho T) hκ ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      rw [show n77_s10_y0 T + R * w - (n77_s10_y0 T + R * v) = (R : ℂ) * (w - v) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
      have : ‖w - v‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
      nlinarith
    · filter_upwards [eventually_ge_atTop 0] with R hR
      intro t ht
      have e : n77_s10_y0 T + R * v + t * (n77_s10_y0 T + R * w - (n77_s10_y0 T + R * v)) =
          n77_s10_y0 T + ((R * (1 - t) : ℝ) : ℂ) * v + ((R * t : ℝ) : ℂ) * w := by
        push_cast; ring
      rw [e]
      have h := hb (R * (1 - t)) (R * t) (mul_nonneg hR (by linarith [ht.2]))
        (mul_nonneg hR ht.1)
      rw [show R * (1 - t) + R * t = R by ring] at h
      exact h
  · refine integrableOn_ray_of_bound (fun r hr ↦ ?_) hκ (C := K) (L := |c| * n77_s10_rho T)
      (r₀ := 0) fun r hr ↦ ?_
    · have := (hdiff r hr 0 le_rfl).continuousAt
      simpa using this
    · have := hb r 0 hr le_rfl
      simpa using this
  · refine integrableOn_ray_of_bound (fun r hr ↦ ?_) hκ (C := K) (L := |c| * n77_s10_rho T)
      (r₀ := 0) fun r hr ↦ ?_
    · have := (hdiff 0 le_rfl r hr).continuousAt
      simpa using this
    · have := hb 0 r le_rfl hr
      simpa using this

end MockTheta.N77
