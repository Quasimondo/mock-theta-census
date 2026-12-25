module

public import MockTheta.Z9C120
public import QSeries.Analytic.OneSubExp
import Mathlib.Tactic

/-!
# v110 Lemma P90 (ii) as stated: the bound of `F` in a sector, and the whole Lemma P90

Notation of v110, `MockTheta.Z9Phi`, `MockTheta.Z9Inv`: `b = x^{1/2}`, `β = arg b`,
`F(y) = Φ_b(y)e^{−πiy²/2 + 2πiuy}` (`z9_F`), `P = {c_b + i(mb + n/b) : m, n ≥ 0}` the poles of
`Φ_b` (`n4_P`), and `G` (`z9_G`) the integrand continued over the removable singularities
`c_b + i(mb + n/b)`, `m < 0 ≤ n`, where the Lean function `z9_F` is `0` (division by `0`).

The proof is that of v110, in the coordinates `y = i(μb + ν/b)` (`z9_cM`, `z9_cN`): with
`θ = arg y`, `μ = −|y||b|cos(θ + β)/Im x` and `ν = |y||b|³cos(θ − β)/Im x`, and the three
regions are (a) `μ < 0` (then `ψ ≤ θ < π/2 − β`), (c) `ν < 0` (then `π/2 + β < θ ≤ π − ψ`) and
(b) the cone `μ, ν ≥ 0`. In (a) and (c) the bounds `z9_norm_G_le_a`, `z9_norm_G_le_c` (the first
by the inversion relation) apply; in (b) the bound `z9_norm_F_le` from Lemma P90 (i), with
`δ ≥ c·ρ` from `|1 − e^ξ| ≥ e⁻¹·min(1, dist(ξ, 2πiℤ))`
(`QSeries.Analytic.exists_int_exp_neg_one_mul_min_le_norm_one_sub_exp`).

* `n4_lemmaP90_ii`: Lemma P90 (ii).
* `n4_lemmaP90`: the whole Lemma P90.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic

noncomputable section

namespace MockTheta.N4

open MockTheta.Z9 MockTheta.Z7
open scoped Real

variable {x : ℂ}

/-- The poles `P = {c_b + i(mb + n/b) : m, n ≥ 0}` of `Φ_b`, `c_b + i(mb + n/b)` being
`i((m + ½)b + (n + ½)/b)`. -/
def n4_P (x : ℂ) : Set ℂ := Set.range fun p : ℕ × ℕ ↦ z9_pt x (p.1 + 1 / 2) (p.2 + 1 / 2)

/-! ### Coordinates -/

lemma n4_cM_smul (r : ℝ) (w : ℂ) : z9_cM x (r * w) = r * z9_cM x w := by
  unfold z9_cM; rw [mul_left_comm, re_ofReal_mul]; ring

lemma n4_cN_smul (r : ℝ) (w : ℂ) : z9_cN x (r * w) = r * z9_cN x w := by
  unfold z9_cN
  rw [show (r : ℂ) * w / z9_b x = r * (w / z9_b x) by ring, re_ofReal_mul]; ring

lemma n4_cM_sub (w w' : ℂ) : z9_cM x (w - w') = z9_cM x w - z9_cM x w' := by
  unfold z9_cM; rw [mul_sub, sub_re]; ring

lemma n4_abs_cM_le (hx : 0 < x.im) (w : ℂ) : |z9_cM x w| ≤ ‖z9_b x‖ * ‖w‖ / x.im := by
  unfold z9_cM
  rw [abs_div, abs_neg, abs_of_pos hx, ← norm_mul]
  gcongr
  exact abs_re_le_norm _

lemma n4_abs_cN_le (hx : 0 < x.im) (w : ℂ) : |z9_cN x w| ≤ ‖w‖ * ‖z9_b x‖ ^ 3 / x.im := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  unfold z9_cN
  rw [abs_div, abs_mul, abs_of_pos hx, abs_of_nonneg (normSq_nonneg x), z9_normSq_eq hx]
  refine div_le_div_of_nonneg_right ?_ hx.le
  have h : |(w / z9_b x).re| ≤ ‖w‖ / ‖z9_b x‖ := (abs_re_le_norm _).trans_eq (norm_div _ _)
  calc |(w / z9_b x).re| * ‖z9_b x‖ ^ 4 ≤ ‖w‖ / ‖z9_b x‖ * ‖z9_b x‖ ^ 4 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = ‖w‖ * ‖z9_b x‖ ^ 3 := by field_simp

/-- `μ(y) = −|y||b|cos(θ + β)/Im x` and `ν(y) = |y||b|³cos(θ − β)/Im x`, `θ = arg y`. -/
lemma n4_polar (hx : 0 < x.im) (y : ℂ) :
    z9_cM x y = ‖y‖ * (-(‖z9_b x‖ * Real.cos (arg y + arg (z9_b x))) / x.im) ∧
      z9_cN x y = ‖y‖ * (‖z9_b x‖ ^ 3 * Real.cos (arg y - arg (z9_b x)) / x.im) := by
  have e := norm_mul_exp_arg_mul_I y
  constructor
  · conv_lhs => rw [← e]
    rw [n4_cM_smul, z9_cM_exp]
  · conv_lhs => rw [← e]
    rw [n4_cN_smul, z9_cN_exp hx]

/-- `Im x = |b|²·sin 2β`. -/
lemma n4_im_eq (hx : 0 < x.im) : x.im = ‖z9_b x‖ ^ 2 * Real.sin (2 * arg (z9_b x)) := by
  have h := z9_b_sq hx
  conv_lhs => rw [← h]
  rw [sq, mul_im, Real.sin_two_mul]
  have h1 := norm_mul_cos_arg (z9_b x)
  have h2 := norm_mul_sin_arg (z9_b x)
  rw [← h1, ← h2]; ring

lemma n4_sin_two_beta_pos (hx : 0 < x.im) : 0 < Real.sin (2 * arg (z9_b x)) := by
  obtain ⟨h0, h1⟩ := z9_arg_b hx
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- `(π/2)Im x·μ_θ² = (π/2)cos²(θ + β)/sin 2β`. -/
lemma n4_quadM (hx : 0 < x.im) (θ : ℝ) :
    π / 2 * x.im * (-(‖z9_b x‖ * Real.cos (θ + arg (z9_b x))) / x.im) ^ 2 =
      π / 2 * Real.cos (θ + arg (z9_b x)) ^ 2 / Real.sin (2 * arg (z9_b x)) := by
  have hS := n4_sin_two_beta_pos hx
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  rw [n4_im_eq hx]
  field_simp

/-- `(λ/4)ν_θ² = (π/2)cos²(θ − β)/sin 2β`. -/
lemma n4_quadN (hx : 0 < x.im) (θ : ℝ) :
    z9_lam x / 4 * (‖z9_b x‖ ^ 3 * Real.cos (θ - arg (z9_b x)) / x.im) ^ 2 =
      π / 2 * Real.cos (θ - arg (z9_b x)) ^ 2 / Real.sin (2 * arg (z9_b x)) := by
  have hS := n4_sin_two_beta_pos hx
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  rw [z9_lam, z9_normSq_eq hx, n4_im_eq hx]
  field_simp
  ring

/-! ### Trigonometric inequalities -/

/-- On `[a, c] ⊆ [0, π]` the sine is at least `min(sin a, sin c)`. -/
lemma n4_min_sin_le {a c t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htc : t ≤ c) (hc : c ≤ π) :
    min (Real.sin a) (Real.sin c) ≤ Real.sin t := by
  have hpi := Real.pi_pos
  rcases le_total t (π / 2) with h | h
  · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hat)
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub c, ← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- The cone: `cos(θ + β) ≤ 0 ≤ cos(θ − β)` gives
`(cos²(θ + β) + cos²(θ − β))/sin 2β ≥ min(sin 2β, tan β)`. -/
lemma n4_cone_ineq {θ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (hu : Real.cos (θ + β) ≤ 0)
    (hv : 0 ≤ Real.cos (θ - β)) :
    min (Real.sin (2 * β)) (Real.tan β) ≤
      (Real.cos (θ + β) ^ 2 + Real.cos (θ - β) ^ 2) / Real.sin (2 * β) := by
  have s := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have hS : Real.sin (2 * β) = 2 * Real.sin β * Real.cos β := Real.sin_two_mul β
  have hS0 : 0 < Real.sin (2 * β) := by rw [hS]; positivity
  have huv : Real.cos (θ + β) * Real.cos (θ - β) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu hv
  rw [Real.cos_add, Real.cos_sub] at huv ⊢
  set cθ := Real.cos θ
  set sθ := Real.sin θ
  set cβ := Real.cos β
  set sβ := Real.sin β
  have h1 : sθ ^ 2 + cθ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : sβ ^ 2 + cβ ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  rw [le_div_iff₀ hS0]
  rcases le_total sβ cβ with h | h
  · -- `min ≤ tan β = sβ/cβ`
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hS0.le).trans ?_
    rw [Real.tan_eq_sin_div_cos, hS]
    have e : sβ / cβ * (2 * sβ * cβ) = 2 * sβ ^ 2 := by field_simp
    rw [e]
    have : 0 ≤ cθ ^ 2 * (cβ ^ 2 - sβ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    nlinarith
  · -- `min ≤ sin 2β`
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hS0.le).trans ?_
    rw [hS]
    have hC : cθ ^ 2 ≤ sβ ^ 2 := by nlinarith
    have : cθ ^ 2 * (sβ ^ 2 - cβ ^ 2) ≤ sβ ^ 2 * (sβ ^ 2 - cβ ^ 2) :=
      mul_le_mul_of_nonneg_right hC (by nlinarith)
    nlinarith

/-! ### The bound of `δ` by `ρ` in the cone -/

/-- The constant `c_δ = e⁻¹·min(1, (2π/|b|)·min(1, Im x/(2|b|)))`. -/
def n4_cδ (x : ℂ) : ℝ :=
  Real.exp (-1) * min 1 (2 * π / ‖z9_b x‖ * min 1 (x.im / (2 * ‖z9_b x‖)))

lemma n4_cδ_pos (hx : 0 < x.im) : 0 < n4_cδ x := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  unfold n4_cδ
  have := Real.pi_pos
  have : 0 < min 1 (x.im / (2 * ‖z9_b x‖)) := lt_min one_pos (by positivity)
  have : 0 < min 1 (2 * π / ‖z9_b x‖ * min 1 (x.im / (2 * ‖z9_b x‖))) :=
    lt_min one_pos (by positivity)
  positivity

lemma n4_cδ_le_one (x : ℂ) : n4_cδ x ≤ 1 := by
  unfold n4_cδ
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h2 := min_le_left 1 (2 * π / ‖z9_b x‖ * min 1 (x.im / (2 * ‖z9_b x‖)))
  have h3 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  nlinarith

lemma n4_min_mul_le {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    min 1 a * ρ ≤ min 1 (a * ρ) := by
  refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ0)
  calc min 1 a * ρ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) hρ1 hρ0 zero_le_one
    _ = 1 := one_mul 1

/-- In the cone `μ ≥ 0`: `c_δ·ρ ≤ |1 − w̃Q̃ⁿ|` for every `n`, when `ρ ≤ min(1, dist(y, P))`. -/
lemma n4_delta_cone (hx : 0 < x.im) {M N ρ : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ρ ≤ Metric.infDist (z9_pt x M N) (n4_P x)) (n : ℕ) :
    n4_cδ x * ρ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ n‖ := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  have hpi := Real.pi_pos
  rw [z9_aD_mul_pow hx]
  set ξ := 2 * π * I * (M + 1 / 2) + 2 * π * I * (N - n - 1 / 2) / x
  obtain ⟨k, hk⟩ := exists_int_exp_neg_one_mul_min_le_norm_one_sub_exp ξ
  refine le_trans ?_ hk
  set w := z9_pt x (M + 1 / 2 - k) (N - n - 1 / 2) with hw
  have hξ : ξ - 2 * π * I * k = 2 * π * w / z9_b x := by
    rw [hw, z9_two_pi_pt_b hx]; simp only [ξ]; push_cast; ring
  have hnw : ‖ξ - 2 * π * I * k‖ = 2 * π / ‖z9_b x‖ * ‖w‖ := by
    rw [hξ, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    simp only [norm_ofNat]; ring
  have hwy : w = z9_pt x M N - z9_pt x (k - 1 / 2) (n + 1 / 2) := by
    simp only [hw, z9_pt]; push_cast; ring
  -- `|w| ≥ ρ·min(1, Im x/(2|b|))`
  have hwl : ρ * min 1 (x.im / (2 * ‖z9_b x‖)) ≤ ‖w‖ := by
    rcases le_or_gt 1 k with hk1 | hk1
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨(k - 1).toNat, by omega⟩
      have hmem : z9_pt x (k - 1 / 2) (n + 1 / 2) ∈ n4_P x :=
        ⟨(j, n), by simp only [hj]; push_cast; ring_nf⟩
      have h1 := Metric.infDist_le_dist_of_mem (x := z9_pt x M N) hmem
      rw [dist_eq_norm, ← hwy] at h1
      calc ρ * min 1 (x.im / (2 * ‖z9_b x‖)) ≤ ρ * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hρ0
        _ ≤ ‖w‖ := by rw [mul_one]; exact hρ.trans h1
    · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 (by simpa using hk1)
      have hc : z9_cM x w = M - (k - 1 / 2) := by
        rw [hwy, n4_cM_sub, z9_cM_pt hx, z9_cM_pt hx]
      have h1 := n4_abs_cM_le hx w
      rw [hc, abs_of_nonneg (by linarith)] at h1
      have h2 : x.im / (2 * ‖z9_b x‖) ≤ ‖w‖ := by
        rw [div_le_iff₀ (by positivity)]
        rw [le_div_iff₀ hx] at h1; nlinarith
      calc ρ * min 1 (x.im / (2 * ‖z9_b x‖)) ≤ 1 * (x.im / (2 * ‖z9_b x‖)) :=
            mul_le_mul hρ1 (min_le_right _ _) (le_min zero_le_one (by positivity))
              zero_le_one
        _ ≤ ‖w‖ := by rw [one_mul]; exact h2
  unfold n4_cδ
  rw [hnw, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (n4_min_mul_le hρ0 hρ1).trans (min_le_min_left _ ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hwl]) (by positivity)

/-! ### The three regions -/

/-- `|F| ≤ |G|`: they agree off the zeros of `D`, where the Lean function `F` is `0`. -/
lemma n4_norm_F_le_G (hx : 0 < x.im) (u y : ℂ) : ‖z9_F x u y‖ ≤ ‖z9_G x u y‖ := by
  by_cases hD : z9_D x y = 0
  · rw [z9_F, z9_Phi, hD, div_zero, zero_mul, norm_zero]; exact norm_nonneg _
  · rw [z9_G_eq_F hx u hD]

/-- `m₁ = min(sin 2ψ, sin 2β, tan β)`, so that `c₁ = (π/2)·m₁`. -/
def n4_m1 (x : ℂ) (ψ : ℝ) : ℝ :=
  min (min (Real.sin (2 * ψ)) (Real.sin (2 * arg (z9_b x)))) (Real.tan (arg (z9_b x)))

/-- `c₂ = L·(|b| + |b|³)/Im x`, `L = c₀ + 2π|u||b| + λ/2 + 2π|u|/|b|`. -/
def n4_c2 (x u : ℂ) : ℝ :=
  (z9_c0 x u + 2 * π * ‖u‖ * ‖z9_b x‖ + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖)) *
    ((‖z9_b x‖ + ‖z9_b x‖ ^ 3) / x.im)

lemma n4_K_pos (hx : 0 < x.im) : 0 < z9_K x := by
  have := qPochhammerInf_norm_pos (z9_norm_Qt_lt_one hx)
  have : 0 < Real.sqrt ‖z9_Qt x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Qt_ne_zero x))
  unfold z9_K; positivity

/-- **Lemma P90 (ii)** in the cone `μ, ν ≥ 0`, with `ρ = min(1, dist(y, P))`:
`|G(y)| ≤ K/(c_δρ)²·exp(−(π/2)Im x·μ² − (λ/4)ν² + c₁μ + c₂ν)`. -/
lemma n4_norm_G_le_cone (hx : 0 < x.im) (u : ℂ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hρ : 0 < min 1 (Metric.infDist (z9_pt x M N) (n4_P x))) :
    ‖z9_G x u (z9_pt x M N)‖ ≤ z9_K x / n4_cδ x ^ 2 /
      min 1 (Metric.infDist (z9_pt x M N) (n4_P x)) ^ 2 *
      Real.exp (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 +
        2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N) := by
  set ρ := min 1 (Metric.infDist (z9_pt x M N) (n4_P x)) with hρ_def
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hcδ := n4_cδ_pos hx
  have hδ := n4_delta_cone hx hM hρ.le hρ1 (min_le_right _ _)
  have hF := z9_norm_F_le hx u hM hN (by positivity)
    ((mul_le_mul (n4_cδ_le_one x) hρ1 hρ.le zero_le_one).trans_eq (one_mul 1)) hδ
  have hGF : z9_G x u (z9_pt x M N) = z9_F x u (z9_pt x M N) := by
    refine z9_G_eq_F hx u fun hD ↦ ?_
    obtain ⟨n, k, hn, hk⟩ := z9_D_eq_zero hx hD
    have hk1 : (1 : ℤ) ≤ k := by
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨(k - 1).toNat, by omega⟩
    have hmem : z9_pt x M N ∈ n4_P x := ⟨(j, n), by rw [hn, hk, hj]; push_cast; ring_nf⟩
    have : ρ = 0 := by rw [hρ_def, Metric.infDist_zero_of_mem hmem]; simp
    linarith
  rw [hGF]
  refine hF.trans_eq ?_
  rw [mul_pow, ← div_div]

/-- **Lemma P90 (ii)** for the holomorphic integrand `G`. -/
theorem n4_norm_G_le (hx : 0 < x.im) (u : ℂ) {ψ : ℝ} (hψ0 : 0 < ψ) :
    ∃ C > 0, ∀ y : ℂ, ψ ≤ arg y → arg y ≤ π - ψ →
      0 < min 1 (Metric.infDist y (n4_P x)) →
      ‖z9_G x u y‖ ≤ C / min 1 (Metric.infDist y (n4_P x)) ^ 2 *
        Real.exp (-(π / 2 * n4_m1 x ψ) * ‖y‖ ^ 2 + n4_c2 x u * ‖y‖) := by
  have hpi := Real.pi_pos
  obtain ⟨Ca, hCa, ha⟩ := z9_norm_G_le_a hx u (δ := 1 / 2) (by norm_num)
  obtain ⟨Cc, hCc, hc⟩ := z9_norm_G_le_c hx u (δ := 1 / 2) (by norm_num)
  have hcδ := n4_cδ_pos hx
  set Cb := z9_K x / n4_cδ x ^ 2 with hCb_def
  have hCb : 0 < Cb := div_pos (n4_K_pos hx) (by positivity)
  refine ⟨Ca + Cc + Cb, by positivity, fun y h1 h2 hρ ↦ ?_⟩
  set ρ := min 1 (Metric.infDist y (n4_P x)) with hρ_def
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρ21 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hy0 : y ≠ 0 := by rintro rfl; simp at h1; linarith
  have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨hβ0, hβ1⟩ := z9_arg_b hx
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  have hS := n4_sin_two_beta_pos hx
  obtain ⟨eM, eN⟩ := n4_polar hx y
  have hy : z9_pt x (z9_cM x y) (z9_cN x y) = y := z9_pt_coord hx y
  set M := z9_cM x y with hM_def
  set N := z9_cN x y with hN_def
  set θ := arg y with hθ
  set β := arg (z9_b x) with hβ
  set cu := Real.cos (θ + β) with hcu
  set cv := Real.cos (θ - β) with hcv
  set S := Real.sin (2 * β) with hS_def
  set m₁ := n4_m1 x ψ with hm₁
  have qM : π / 2 * x.im * M ^ 2 = ‖y‖ ^ 2 * (π / 2 * cu ^ 2 / S) := by
    rw [eM, ← n4_quadM hx θ]; ring
  have qN : z9_lam x / 4 * N ^ 2 = ‖y‖ ^ 2 * (π / 2 * cv ^ 2 / S) := by
    rw [eN, ← n4_quadN hx θ]; ring
  -- the linear terms
  set L := z9_c0 x u + 2 * π * ‖u‖ * ‖z9_b x‖ + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖)
    with hL
  have hc0 := z9_c0_nonneg x u
  have hlam := z9_lam_pos hx
  have hL0 : 0 ≤ L := by positivity
  have hMN : |M| + |N| ≤ (‖z9_b x‖ + ‖z9_b x‖ ^ 3) / x.im * ‖y‖ := by
    have := n4_abs_cM_le hx y
    have := n4_abs_cN_le hx y
    have e : (‖z9_b x‖ + ‖z9_b x‖ ^ 3) / x.im * ‖y‖ =
        ‖z9_b x‖ * ‖y‖ / x.im + ‖y‖ * ‖z9_b x‖ ^ 3 / x.im := by ring
    linarith
  have hlin : L * (|M| + |N|) ≤ n4_c2 x u * ‖y‖ := by
    rw [n4_c2, ← hL, mul_assoc]; exact mul_le_mul_of_nonneg_left hMN hL0
  have hlin0 : z9_c0 x u * (|M| + |N|) ≤ n4_c2 x u * ‖y‖ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlin
    have : 0 ≤ 2 * π * ‖u‖ * ‖z9_b x‖ + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) := by
      positivity
    linarith
  -- concluding from a bound `C'·exp E`
  have key : ∀ C' E : ℝ, 0 < C' → C' ≤ (Ca + Cc + Cb) / ρ ^ 2 →
      E ≤ -(π / 2 * m₁) * ‖y‖ ^ 2 + n4_c2 x u * ‖y‖ → ‖z9_G x u y‖ ≤ C' * Real.exp E →
      ‖z9_G x u y‖ ≤ (Ca + Cc + Cb) / ρ ^ 2 *
        Real.exp (-(π / 2 * m₁) * ‖y‖ ^ 2 + n4_c2 x u * ‖y‖) := by
    intro C' E hC' hC'le hE hG
    exact hG.trans (mul_le_mul hC'le (Real.exp_le_exp.2 hE) (Real.exp_pos _).le
      (by positivity))
  have hC1 : ∀ C' : ℝ, 0 < C' → C' ≤ Ca + Cc + Cb → C' ≤ (Ca + Cc + Cb) / ρ ^ 2 :=
    fun C' _ h ↦ h.trans (le_div_self (by positivity) hρ2 hρ21)
  have hcu_of : 0 ≤ M → cu ≤ 0 := fun h ↦ by
    by_contra hc'; push Not at hc'
    have : -(‖z9_b x‖ * cu) / x.im < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb hc')) hx
    have := mul_neg_of_pos_of_neg hy1 this
    linarith
  have hcv_of : 0 ≤ N → 0 ≤ cv := fun h ↦ by
    by_contra hc'; push Not at hc'
    have : ‖z9_b x‖ ^ 3 * cv / x.im < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hc') hx
    have := mul_neg_of_pos_of_neg hy1 this
    linarith
  have hd : cu ^ 2 - cv ^ 2 = -(Real.sin (2 * θ) * S) := by
    rw [hcu, hcv, z9_cos_sq_sub, hS_def, Real.sin_two_mul, Real.sin_two_mul]; ring
  have hθ0 : 0 < θ := by linarith
  have hd' : (cu ^ 2 - cv ^ 2) / S = -Real.sin (2 * θ) := by rw [hd]; field_simp
  rcases lt_or_ge M 0 with hMneg | hMnn
  · -- region (a): `ψ ≤ θ < π/2 − β`
    have hcu : 0 < cu := by
      by_contra hc'; push Not at hc'
      have : 0 ≤ -(‖z9_b x‖ * cu) / x.im := div_nonneg (by nlinarith) hx.le
      have := mul_nonneg hy1.le this
      linarith
    have hθβ : θ + β < π / 2 := by
      by_contra hc'; push Not at hc'
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hc' (by linarith)
      linarith
    have hcv : 0 < cv := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hN0 : 0 ≤ N := by rw [eN]; positivity
    have hsin : m₁ ≤ Real.sin (2 * θ) := by
      have := n4_min_sin_le (a := 2 * ψ) (c := π - 2 * β) (t := 2 * θ) (by linarith)
        (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at this
      exact (min_le_left _ _).trans this
    have hG := ha M N (by linarith) hN0
    rw [hy] at hG
    refine key Ca _ hCa (hC1 Ca hCa (by linarith)) ?_ hG
    have hq : π / 2 * x.im * M ^ 2 - z9_lam x / 4 * N ^ 2 =
        -(π / 2) * ‖y‖ ^ 2 * Real.sin (2 * θ) := by
      rw [qM, qN]; linear_combination (π / 2 * ‖y‖ ^ 2) * hd'
    have := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ π / 2 * ‖y‖ ^ 2)
    linarith
  rcases lt_or_ge N 0 with hNneg | hNnn
  · -- region (c): `π/2 + β < θ ≤ π − ψ`
    have hcv : cv < 0 := by
      by_contra hc'; push Not at hc'
      have : 0 ≤ ‖z9_b x‖ ^ 3 * cv / x.im := by positivity
      have := mul_nonneg hy1.le this
      linarith
    have hθβ : π / 2 < θ - β := by
      by_contra hc'; push Not at hc'
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hc'⟩
      linarith
    have hsin : m₁ ≤ -Real.sin (2 * θ) := by
      have := n4_min_sin_le (a := 2 * β) (c := π - 2 * ψ) (t := 2 * θ - π) (by linarith)
        (by linarith) (by linarith) (by linarith)
      rw [Real.sin_pi_sub, Real.sin_sub_pi, min_comm] at this
      exact (min_le_left _ _).trans this
    have hG := hc M N hMnn (by linarith)
    rw [hy] at hG
    refine key Cc _ hCc (hC1 Cc hCc (by linarith)) ?_ hG
    have hq : -(π / 2 * x.im * M ^ 2) + z9_lam x / 4 * N ^ 2 =
        π / 2 * ‖y‖ ^ 2 * Real.sin (2 * θ) := by
      rw [qM, qN]; linear_combination (-(π / 2 * ‖y‖ ^ 2)) * hd'
    have := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ π / 2 * ‖y‖ ^ 2)
    linarith
  · -- region (b): the cone `μ, ν ≥ 0`
    have hcone := n4_cone_ineq hβ0 hβ1 (hcu_of hMnn) (hcv_of hNnn)
    have hm : m₁ ≤ (cu ^ 2 + cv ^ 2) / S :=
      (min_le_min_right _ (min_le_right _ _)).trans hcone
    have hF := n4_norm_G_le_cone hx u hMnn hNnn (by rw [hy]; exact hρ)
    rw [hy] at hF
    refine key (Cb / ρ ^ 2) (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 +
      2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N)
      (by positivity) (div_le_div_of_nonneg_right (by linarith) hρ2.le) ?_ ?_
    · have hq : -(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 =
          -(π / 2) * ‖y‖ ^ 2 * ((cu ^ 2 + cv ^ 2) / S) := by
        rw [qM, qN]; ring
      have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ π / 2 * ‖y‖ ^ 2)
      have hl : 2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N ≤
          L * (|M| + |N|) := by
        rw [abs_of_nonneg hMnn, abs_of_nonneg hNnn]
        have h1 : 0 ≤ z9_c0 x u * (M + N) := mul_nonneg hc0 (by linarith)
        have h2 : 0 ≤ 2 * π * ‖u‖ * ‖z9_b x‖ * N := by positivity
        have h3 : 0 ≤ (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * M := by positivity
        have e : L * (M + N) = z9_c0 x u * (M + N) + 2 * π * ‖u‖ * ‖z9_b x‖ * N +
            (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * M +
            (2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N) := by
          rw [hL]; ring
        linarith
      linarith
    · exact hF

/-- **Lemma P90 (ii)** for `F`, from the bound for `G` (`|F| ≤ |G|`). -/
theorem n4_norm_F_le (hx : 0 < x.im) (u : ℂ) {ψ : ℝ} (hψ0 : 0 < ψ) :
    ∃ C > 0, ∀ y : ℂ, ψ ≤ arg y → arg y ≤ π - ψ →
      0 < min 1 (Metric.infDist y (n4_P x)) →
      ‖z9_F x u y‖ ≤ C / min 1 (Metric.infDist y (n4_P x)) ^ 2 *
        Real.exp (-(π / 2 * n4_m1 x ψ) * ‖y‖ ^ 2 + n4_c2 x u * ‖y‖) := by
  obtain ⟨C, hC, h⟩ := n4_norm_G_le hx u hψ0
  exact ⟨C, hC, fun y h1 h2 hρ ↦ (n4_norm_F_le_G hx u y).trans (h y h1 h2 hρ)⟩

/-! ### Lemma P90 -/

/-- **Lemma P90 (ii) of v110**: let `ψ > 0`, `β = arg b` and
`c₁ = (π/2)·min(sin 2ψ, sin 2β, tan β)`. There are constants `C > 0` and `c₂`, depending on
`x`, `u`, `ψ`, such that for all `y` with `ψ ≤ arg y ≤ π − ψ` and
`ρ = min(1, dist(y, P)) > 0`: `|F(y)| ≤ C·ρ⁻²·exp(−c₁|y|² + c₂|y|)`; the same bound holds for
the holomorphic integrand `G`.

[formalises: v110 Lemma P90 (ii)]

Scope: over `ℂ`, `Im x > 0`, `b = x^{1/2}` principal, `u ∈ ℂ`, `F(y) = Φ_b(y)e^{−πiy²/2+2πiuy}`
with `Φ_b` by its product formula (`z9_F`), `P = {c_b + i(mb + n/b) : m, n ≥ 0}` (`n4_P`),
`dist(y, P)` the infimum distance. The text's `ψ < π/2` is not needed: the statement holds
for every `ψ > 0`. The Lean function `z9_F = N·e^{…}/D` is `0` at the removable singularities
`c_b + i(mb + n/b)`, `m < 0 ≤ n`; the second conjunct gives the bound for `z9_G`, which agrees
with `z9_F` off these points and is the holomorphic continuation across them (`MockTheta.Z9Inv`).
The text's label "given the inversion relation" is discharged: the inversion relation is
proved (`MockTheta.Z9.z9_inversion`). -/
theorem n4_lemmaP90_ii (hx : 0 < x.im) (u : ℂ) {ψ : ℝ} (hψ0 : 0 < ψ) :
    ∃ C > 0, ∃ c₂ : ℝ, ∀ y : ℂ, ψ ≤ arg y → arg y ≤ π - ψ →
      0 < min 1 (Metric.infDist y (n4_P x)) →
      ‖z9_F x u y‖ ≤ C / min 1 (Metric.infDist y (n4_P x)) ^ 2 * Real.exp (-(π / 2 *
        min (min (Real.sin (2 * ψ)) (Real.sin (2 * arg (z9_b x)))) (Real.tan (arg (z9_b x)))) *
          ‖y‖ ^ 2 + c₂ * ‖y‖) ∧
      ‖z9_G x u y‖ ≤ C / min 1 (Metric.infDist y (n4_P x)) ^ 2 * Real.exp (-(π / 2 *
        min (min (Real.sin (2 * ψ)) (Real.sin (2 * arg (z9_b x)))) (Real.tan (arg (z9_b x)))) *
          ‖y‖ ^ 2 + c₂ * ‖y‖) := by
  obtain ⟨C, hC, h⟩ := n4_norm_G_le hx u hψ0
  exact ⟨C, hC, n4_c2 x u, fun y h1 h2 hρ ↦
    ⟨(n4_norm_F_le_G hx u y).trans (h y h1 h2 hρ), h y h1 h2 hρ⟩⟩

/-- **Lemma P90 of v110**, both parts: (i) for `0 < |q| < 1`, `v ∈ ℂ` and `0 < δ ≤ 1` below
every `|1 − vqⁿ|`, `|(v; q)∞| ≥ δ²|q|^{1/2}(|q|; |q|)∞²exp((log⁺|v|)²/(2 log(1/|q|)))`;
(ii) for `ψ > 0`, `|F(y)| ≤ C·ρ⁻²·exp(−c₁|y|² + c₂|y|)` for `ψ ≤ arg y ≤ π − ψ`,
`ρ = min(1, dist(y, P)) > 0`, `c₁ = (π/2)·min(sin 2ψ, sin 2β, tan β)` (and the same for `G`).

[formalises: v110 Lemma P90]

Scope: as in `MockTheta.Z9.z9_lemmaP90_i` and `n4_lemmaP90_ii`. -/
theorem n4_lemmaP90 :
    (∀ {q v : ℂ}, q ≠ 0 → ‖q‖ < 1 → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (∀ n : ℕ, δ ≤ ‖1 - v * q ^ n‖) →
      δ ^ 2 * Real.sqrt ‖q‖ * qPochhammerInf ‖q‖ ‖q‖ ^ 2 *
        Real.exp (max (Real.log ‖v‖) 0 ^ 2 / (2 * Real.log ‖q‖⁻¹)) ≤ ‖qPochhammerInf v q‖) ∧
    ∀ {x : ℂ}, 0 < x.im → ∀ (u : ℂ) {ψ : ℝ}, 0 < ψ →
      ∃ C > 0, ∃ c₂ : ℝ, ∀ y : ℂ, ψ ≤ arg y → arg y ≤ π - ψ →
        0 < min 1 (Metric.infDist y (n4_P x)) →
        ‖z9_F x u y‖ ≤ C / min 1 (Metric.infDist y (n4_P x)) ^ 2 * Real.exp (-(π / 2 *
          min (min (Real.sin (2 * ψ)) (Real.sin (2 * arg (z9_b x)))) (Real.tan (arg (z9_b x)))) *
            ‖y‖ ^ 2 + c₂ * ‖y‖) ∧
        ‖z9_G x u y‖ ≤ C / min 1 (Metric.infDist y (n4_P x)) ^ 2 * Real.exp (-(π / 2 *
          min (min (Real.sin (2 * ψ)) (Real.sin (2 * arg (z9_b x)))) (Real.tan (arg (z9_b x)))) *
            ‖y‖ ^ 2 + c₂ * ‖y‖) :=
  ⟨fun hq0 hq ↦ z9_lemmaP90_i hq0 hq,
    fun hx u _ hψ0 ↦ n4_lemmaP90_ii hx u hψ0⟩

end MockTheta.N4
