module

public import MockTheta.N53H286B
import Mathlib.Tactic

/-!
# v257 Theorem 286 (1): the dual sum in the endpoint sector `θ_c < |θ| ≤ π`

Notation of `N53H286A.lean` and `N53H286B.lean`. For `0 < θ ≤ π`, `v* = Im u₊(θ)`,
`t = |τ|`, `M = π/(3t)`, the sum `H = Σ_k f(k)` is written by Lemma P349 as

  `∫_{Γ(v*/t)} f + ∫_{Γ(M)} f·k₊ + ∫_{Γ(−M)} f·k₋`  (`n53_h_decomp`),

each path being a vertical segment from `−½` followed by a horizontal ray (heights in the
`κ`-plane; in the real-scaled variable `u° = t(κ + ½)` they are `v*` and `±π/3`).

* `n53_h_V0`, `n53_h_Vp`, `n53_h_Vm`: the three vertical integrals tend to `A₀`, `A₊`, `A₋`
  (dominated convergence with the majorants of v257 §4–5, from (3.1) and Lemma P347 (a));
* `n53_h_B0`, `n53_h_Bp`, `n53_h_Bm`: the three horizontal integrals tend to `0`; for `Γ₀` this
  needs `σ(θ) < 0` (the maximum of `ρ_{v*}` is `σ(θ)`, Lemma P347 (c)), for `Γ_±` it holds for
  all `θ ∈ [0, π]` (`ρ_{±π/3}` is decreasing, Lemma P347 (b));
* `n53_h286_one_nonneg`: `H → 1/(1 − 2e^{iθ})` for `0 ≤ θ ≤ π` with `σ(θ) < 0`, by (5.1);
* `n53_h_thetac`: the zero `θ_c ∈ (0, π)` of `σ` (Lemma P347 (d)), and **Theorem 286 (1)**
  (`n53_h286_1`) for `θ_c < |θ| ≤ π`, the case `θ < 0` by conjugation.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N45 MockTheta.N50 QSeries.Analytic

/-! ### Preliminaries -/

/-- `f` is continuous on the half-strip `{Re κ ≥ −½, |Im κ| ≤ 1.2/|τ|}`, eventually. -/
lemma n53_h_ev_cont {K : ℝ} (hK : 0 ≤ K) (θ : ℝ) (c : ℂ) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ κ : ℂ, -1 / 2 ≤ κ.re → |κ.im| ≤ 1.2 / ‖τ‖ →
      ContinuousAt (n50_p348_f θ c τ) κ := by
  have hε : (0 : ℝ) < 1 / (100 * (K + 1)) := by positivity
  filter_upwards [n53_h_ev_good hK, n53_h_ev_small K (by norm_num : (0 : ℝ) < 1 / 100),
    n53_h_ev_small K hε] with τ ⟨hτ, hIm, h1, h2⟩ hs1 hs2 κ hre him
  have h2' : K * ‖τ‖ ≤ 1 / 100 := by
    have : K * ‖τ‖ ≤ K * (1 / (100 * (K + 1))) := mul_le_mul_of_nonneg_left hs2.le hK
    refine this.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact ((n53_h_f_diff hτ hIm h2 θ c).differentiableAt ((n53_h_U_open τ).mem_nhds
    (n53_h_strip hτ hIm hs1.le h2' hre him))).continuousAt

lemma n53_h_tendsto_inv (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℂ ↦ a / ‖τ‖) (𝓝[n53_h_T K] 0) atTop := by
  have := (tendsto_inv_nhdsGT_zero.comp (n53_h_tendsto_norm K)).const_mul_atTop ha
  exact this.congr fun τ ↦ by simp [div_eq_mul_inv]

/-- `u° = |τ|(κ + ½)` on the vertical line `κ = −½ + iy`. -/
lemma n53_h_u0_vert (t y : ℝ) :
    (t : ℂ) * ((((-1 / 2 : ℝ) : ℂ) + y * I) + 1 / 2) = ((t * y : ℝ) : ℂ) * I := by
  push_cast; ring

/-- `u° = |τ|(κ + ½)` on the horizontal line `κ = −½ + x + ih`. -/
lemma n53_h_u0_horiz (t x h : ℝ) :
    (t : ℂ) * ((((-1 / 2 + x : ℝ) : ℂ) + h * I) + 1 / 2) = ((t * x : ℝ) : ℂ) + ((t * h : ℝ) : ℂ) * I
    := by
  push_cast; ring

/-- `exp(−t(x − ½)²/4) ≤ e^{5/16}·e^{−25/(8t)}·e^{−5x/8}` for `x − ½ ≥ 5/t`. -/
lemma n53_h_tail_exp {t x : ℝ} (ht : 0 < t) (hx : 5 / t ≤ -1 / 2 + x) :
    Real.exp (-(t * (-1 / 2 + x) ^ 2 / 4)) ≤
      Real.exp (5 / 16) * Real.exp (-(25 / 8 / t)) * Real.exp (-(5 / 8) * x) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set X := -1 / 2 + x with hX
  have htX : 5 ≤ t * X := by rwa [div_le_iff₀ ht, mul_comm] at hx
  have hX0 : 0 ≤ X := by
    by_contra h; push Not at h; nlinarith
  have h1 : 25 / t ≤ t * X ^ 2 := by
    rw [div_le_iff₀ ht]; have := mul_le_mul htX htX (by norm_num) (by linarith); linarith
  have h2 : 5 * X ≤ t * X ^ 2 := by
    have := mul_le_mul_of_nonneg_right htX hX0; linarith
  have h3 : 25 / 8 / t = (25 / t) / 8 := by ring
  rw [h3]
  have hx' : x = X + 1 / 2 := by rw [hX]; ring
  rw [hx']
  linarith

lemma n53_h_rho_max {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) {r : ℝ} (hr : 0 ≤ r) :
    n50_p347_rho θ (n50_p347_up θ).im r ≤ n50_p347_sigma θ := by
  refine (n50_p347_max h0 hπ hr).trans (le_of_eq ?_)
  rw [n50_p347_rho, n50_p347_sigma, Complex.re_add_im]

/-! ### The vertical integrals -/

/-- **The vertical part of `Γ₀`** tends to `A₀ = i^{−1}·(i∫_0^∞ e^{L(−½+iy)} dy)`, for
`0 < θ ≤ π`. -/
theorem n53_h_V0 {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    Tendsto (fun τ ↦ ∫ y in (0 : ℝ)..(n50_p347_up θ).im / ‖τ‖,
      n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)) (𝓝[n53_h_T K] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I)))) := by
  obtain ⟨-, hv1, hv2, hv3⟩ := n50_p347_up_bounds h0.le hπ
  set v := (n50_p347_up θ).im with hv
  have hvpos : 0 < v := by linarith
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ⟩
  obtain ⟨C, hC⟩ := n53_h_cmp hK (R := 2) (by norm_num) hθ c
  have hv12 : v ≤ 1.2 := by linarith [Real.pi_lt_d2]
  refine n53_h_dct (bd := fun y ↦ Real.exp C * Real.exp (-(θ / 4) * y))
    (n53_h_tendsto_inv K hvpos) ?_ ?_ (fun y ↦ by positivity)
    ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < θ / 4)).const_mul _) ?_
  · filter_upwards [n53_h_ev_cont hK θ c, n53_h_ev_T K] with τ hcont hT
    have ht := n53_h_norm_pos hT
    refine ⟨by positivity, fun y hy ↦ ?_⟩
    refine (ContinuousAt.comp (g := n50_p348_f θ c τ) (hcont _ (by simp) ?_)
      (by fun_prop)).continuousWithinAt
    have : y ≤ 1.2 / ‖τ‖ := hy.2.trans (div_le_div_of_nonneg_right hv12 ht.le)
    simpa [abs_of_nonneg hy.1] using this
  · filter_upwards [hC, n53_h_ev_T K] with τ hτ hT y hy
    have ht := n53_h_norm_pos hT
    have hty : ‖τ‖ * y ≤ v := by
      have := hy.2; rwa [le_div_iff₀ ht, mul_comm] at this
    have hty0 : 0 ≤ ‖τ‖ * y := mul_nonneg ht.le hy.1
    have h := hτ (((-1 / 2 : ℝ) : ℂ) + y * I)
    rw [n53_h_u0_vert] at h
    have hb := h (by simp) (by simp [abs_of_nonneg hty0]; linarith)
      (by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hty0]; linarith)
    refine hb.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, (n53_h_reS_axis θ hty0 (by linarith)).1]
    have key : 3 / 2 * (‖τ‖ * y) ^ 2 - θ * (‖τ‖ * y) ≤ -(θ / 4) * (‖τ‖ * y) := by
      have : 3 / 2 * (‖τ‖ * y) ≤ 3 / 4 * θ := by linarith
      nlinarith
    have : (3 / 2 * (‖τ‖ * y) ^ 2 - θ * (‖τ‖ * y)) / ‖τ‖ ≤ -(θ / 4) * y := by
      rw [div_le_iff₀ ht]; nlinarith
    linarith
  · intro y _
    exact n53_h_f_tendsto hK θ c (fun h ↦ by simpa using congrArg Complex.re h)

/-- **The vertical part of `Γ₊`** tends to `A₊`, for `0 ≤ θ ≤ π`. -/
theorem n53_h_Vp {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Tendsto (fun τ ↦ ∫ y in (0 : ℝ)..π / 3 / ‖τ‖,
      n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I) * n50_p349_kp (((-1 / 2 : ℝ) : ℂ) + y * I))
      (𝓝[n53_h_T K] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I)) *
        -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ))) := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ⟩
  obtain ⟨C, hC⟩ := n53_h_cmp hK (R := 2) (by norm_num) hθ c
  have hp12 : π / 3 ≤ 1.2 := by linarith [Real.pi_lt_d2]
  simp_rw [n53_h_kp_vert]
  refine n53_h_dct (bd := fun y ↦ Real.exp C * Real.exp (-(3 * π / 2) * y))
    (n53_h_tendsto_inv K (by positivity)) ?_ ?_ (fun y ↦ by positivity)
    ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 3 * π / 2)).const_mul _) ?_
  · filter_upwards [n53_h_ev_cont hK θ c, n53_h_ev_T K] with τ hcont hT
    have ht := n53_h_norm_pos hT
    refine ⟨by positivity, fun y hy ↦ ?_⟩
    refine ((ContinuousAt.comp (g := n50_p348_f θ c τ) (hcont _ (by simp) ?_)
      (by fun_prop)).mul n53_h_cont_kern.neg.continuousAt).continuousWithinAt
    have : y ≤ 1.2 / ‖τ‖ := hy.2.trans (div_le_div_of_nonneg_right hp12 ht.le)
    simpa [abs_of_nonneg hy.1] using this
  · filter_upwards [hC, n53_h_ev_T K] with τ hτ hT y hy
    have ht := n53_h_norm_pos hT
    have hty : ‖τ‖ * y ≤ π / 3 := by
      have := hy.2; rwa [le_div_iff₀ ht, mul_comm] at this
    have hty0 : 0 ≤ ‖τ‖ * y := mul_nonneg ht.le hy.1
    have h := hτ (((-1 / 2 : ℝ) : ℂ) + y * I)
    rw [n53_h_u0_vert] at h
    have hb := h (by simp) (by simp [abs_of_nonneg hty0]; linarith)
      (by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hty0]; linarith)
    rw [norm_mul, norm_neg]
    have hk := n53_h_kern_le y hy.1
    have hf : ‖n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        Real.exp C * Real.exp (π / 2 * y) := by
      refine hb.trans ?_
      rw [← Real.exp_add, Real.exp_le_exp, (n53_h_reS_axis θ hty0 hty).1]
      have : (3 / 2 * (‖τ‖ * y) ^ 2 - θ * (‖τ‖ * y)) / ‖τ‖ ≤ π / 2 * y := by
        rw [div_le_iff₀ ht]
        have h3 : 3 / 2 * (‖τ‖ * y) ≤ π / 2 := by linarith
        nlinarith
      linarith
    calc ‖n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ *
          ‖(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)‖
        ≤ (Real.exp C * Real.exp (π / 2 * y)) * Real.exp (-(2 * π) * y) :=
          mul_le_mul hf hk (norm_nonneg _) (by positivity)
      _ = Real.exp C * Real.exp (-(3 * π / 2) * y) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  · intro y _
    exact (n53_h_f_tendsto hK θ c (fun h ↦ by simpa using congrArg Complex.re h)).mul_const _

/-- **The vertical part of `Γ₋`**, after `y ↦ −y`, tends to `A₋`, for `0 ≤ θ ≤ π`. -/
theorem n53_h_Vm {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Tendsto (fun τ ↦ ∫ y in (0 : ℝ)..π / 3 / ‖τ‖,
      n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) *
        (((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ))
      (𝓝[n53_h_T K] 0) (𝓝 (∫ y in Ioi (0 : ℝ), n53_h_phi θ y)) := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ⟩
  obtain ⟨C, hC⟩ := n53_h_cmp hK (R := 2) (by norm_num) hθ c
  have hp12 : π / 3 ≤ 1.2 := by linarith [Real.pi_lt_d2]
  refine n53_h_dct (bd := fun y ↦ Real.exp C * Real.exp (-(π / 2) * y))
    (n53_h_tendsto_inv K (by positivity)) ?_ ?_ (fun y ↦ by positivity)
    ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < π / 2)).const_mul _) ?_
  · filter_upwards [n53_h_ev_cont hK θ c, n53_h_ev_T K] with τ hcont hT
    have ht := n53_h_norm_pos hT
    refine ⟨by positivity, fun y hy ↦ ?_⟩
    refine ((ContinuousAt.comp (g := n50_p348_f θ c τ) (hcont _ (by simp) ?_)
      (by fun_prop)).mul n53_h_cont_kern.continuousAt).continuousWithinAt
    have : y ≤ 1.2 / ‖τ‖ := hy.2.trans (div_le_div_of_nonneg_right hp12 ht.le)
    simpa [abs_of_nonneg hy.1] using this
  · filter_upwards [hC, n53_h_ev_T K] with τ hτ hT y hy
    have ht := n53_h_norm_pos hT
    have hty : ‖τ‖ * y ≤ π / 3 := by
      have := hy.2; rwa [le_div_iff₀ ht, mul_comm] at this
    have hty0 : 0 ≤ ‖τ‖ * y := mul_nonneg ht.le hy.1
    have h := hτ (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)
    rw [n53_h_u0_vert, show ‖τ‖ * -y = -(‖τ‖ * y) by ring, ofReal_neg, neg_mul] at h
    have hb := h (by simp) (by simp [abs_of_nonneg hty0]; linarith)
      (by rw [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hty0]; linarith)
    rw [norm_mul]
    have hk := n53_h_kern_le y hy.1
    have hf : ‖n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖ ≤
        Real.exp C * Real.exp (3 * π / 2 * y) := by
      refine hb.trans ?_
      rw [← Real.exp_add, Real.exp_le_exp, (n53_h_reS_axis θ hty0 hty).2]
      have : (3 / 2 * (‖τ‖ * y) ^ 2 + θ * (‖τ‖ * y)) / ‖τ‖ ≤ 3 * π / 2 * y := by
        rw [div_le_iff₀ ht]
        have h3 : 3 / 2 * (‖τ‖ * y) ≤ π / 2 := by linarith
        have h4 : θ * (‖τ‖ * y) ≤ π * (‖τ‖ * y) := mul_le_mul_of_nonneg_right hπ hty0
        nlinarith
      linarith
    calc ‖n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)‖ *
          ‖(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)‖
        ≤ (Real.exp C * Real.exp (3 * π / 2 * y)) * Real.exp (-(2 * π) * y) :=
          mul_le_mul hf hk (norm_nonneg _) (by positivity)
      _ = Real.exp C * Real.exp (-(π / 2) * y) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  · intro y _
    exact (n53_h_f_tendsto hK θ c (fun h ↦ by simpa using congrArg Complex.re h)).mul_const _

/-! ### The horizontal integrals -/

/-- **A horizontal ray at real-scaled height `v`** (`|v| ≤ π/3`), with a kernel `k` bounded by
`kb(|τ|) ≤ 1` on it: if `ρ_v ≤ P` on `[0, ∞)` and `e^{P/t}·kb(t) ≤ 2e^{−a/t}` with `a > 0`, then
`∫_0^∞ f(−½ + x + iv/t)·k(…) dx → 0`. -/
theorem n53_h_B_gen {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (hθ : |θ| ≤ π) {v : ℝ}
    (hv : |v| ≤ π / 3) {P a : ℝ} (ha : 0 < a) (hρ : ∀ r, 0 ≤ r → n50_p347_rho θ v r ≤ P)
    (k : ℂ → ℂ) (kb : ℝ → ℝ) (hkb0 : ∀ t, 0 ≤ kb t)
    (hkb : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ x : ℝ,
      ‖k (((-1 / 2 + x : ℝ) : ℂ) + ((v / ‖τ‖ : ℝ) : ℂ) * I)‖ ≤ kb ‖τ‖)
    (hkb1 : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), kb ‖τ‖ ≤ 1)
    (hPa : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), Real.exp (P / ‖τ‖) * kb ‖τ‖ ≤ 2 * Real.exp (-(a / ‖τ‖))) :
    Tendsto (fun τ ↦ ∫ x in Ioi (0 : ℝ),
      n50_p348_f θ c τ (((-1 / 2 + x : ℝ) : ℂ) + ((v / ‖τ‖ : ℝ) : ℂ) * I) *
        k (((-1 / 2 + x : ℝ) : ℂ) + ((v / ‖τ‖ : ℝ) : ℂ) * I)) (𝓝[n53_h_T K] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := n53_h_cmp hK (R := 7) (by norm_num) hθ c
  have hv12 : |v| ≤ 1.2 := hv.trans (by linarith [Real.pi_lt_d2])
  have key : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖∫ x in Ioi (0 : ℝ),
      n50_p348_f θ c τ (((-1 / 2 + x : ℝ) : ℂ) + ((v / ‖τ‖ : ℝ) : ℂ) * I) *
        k (((-1 / 2 + x : ℝ) : ℂ) + ((v / ‖τ‖ : ℝ) : ℂ) * I)‖ ≤
      2 * Real.exp C * ((5 / ‖τ‖ + 1 / 2) * Real.exp (-(a / ‖τ‖))) +
        8 / 5 * Real.exp (5 / 16) * Real.exp (-(25 / 8 / ‖τ‖)) := by
    filter_upwards [hC, n53_h_tail hK hθ c, n53_h_ev_T K, n53_h_ev_small K one_pos, hkb, hkb1,
      hPa] with τ hτ htail hT hs1 hk hk1 hPa'
    have ht := n53_h_norm_pos hT
    set t := ‖τ‖ with ht_def
    have hvt : t * (v / t) = v := by field_simp
    refine (n53_h_ray (x₀ := 5 / t + 1 / 2) (A := Real.exp C * (2 * Real.exp (-(a / t))))
      (D := Real.exp (5 / 16) * Real.exp (-(25 / 8 / t))) (by positivity) (by positivity)
      (by positivity) ?_ ?_).trans (le_of_eq (by ring))
    · intro x hx hxx
      have h := hτ (((-1 / 2 + x : ℝ) : ℂ) + ((v / t : ℝ) : ℂ) * I)
      rw [n53_h_u0_horiz, hvt] at h
      have htx : 0 ≤ t * x := by positivity
      have htx5 : t * x ≤ 5 + t / 2 := by
        have := mul_le_mul_of_nonneg_left hxx.le ht.le
        rw [mul_add, mul_div_cancel₀ _ ht.ne'] at this; linarith
      have hb := h (by simpa using htx) (by simpa using hv12) (by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        rw [abs_of_nonneg htx]; linarith)
      rw [norm_mul]
      have hρ' : (n50_p348_S θ (((t * x : ℝ) : ℂ) + (v : ℂ) * I)).re / t ≤ P / t :=
        div_le_div_of_nonneg_right (hρ _ htx) ht.le
      have hf : ‖n50_p348_f θ c τ (((-1 / 2 + x : ℝ) : ℂ) + ((v / t : ℝ) : ℂ) * I)‖ ≤
          Real.exp C * Real.exp (P / t) := by
        refine hb.trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]; linarith
      calc _ ≤ (Real.exp C * Real.exp (P / t)) * kb t :=
            mul_le_mul hf (hk x) (norm_nonneg _) (by positivity)
        _ = Real.exp C * (Real.exp (P / t) * kb t) := by ring
        _ ≤ Real.exp C * (2 * Real.exp (-(a / t))) :=
            mul_le_mul_of_nonneg_left hPa' (by positivity)
    · intro x hxx
      have hre : 5 / t ≤ (((-1 / 2 + x : ℝ) : ℂ) + ((v / t : ℝ) : ℂ) * I).re := by
        simp; linarith
      have him : |(((-1 / 2 + x : ℝ) : ℂ) + ((v / t : ℝ) : ℂ) * I).im| ≤ 1.2 / t := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [abs_div, abs_of_pos ht]
        exact div_le_div_of_nonneg_right hv12 ht.le
      have hf := (htail _ hre him).trans (by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        exact n53_h_tail_exp ht (by linarith))
      rw [norm_mul]
      calc _ ≤ (Real.exp (5 / 16) * Real.exp (-(25 / 8 / t)) * Real.exp (-(5 / 8) * x)) * 1 :=
            mul_le_mul hf ((hk x).trans hk1) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine squeeze_zero_norm' key ?_
  have l1 := ((n53_h_lim_exp ha).comp (n53_h_tendsto_norm K)).const_mul (2 * Real.exp C)
  have l2 := ((n53_h_lim_exp0 (by norm_num : (0 : ℝ) < 25 / 8)).comp
    (n53_h_tendsto_norm K)).const_mul (8 / 5 * Real.exp (5 / 16))
  have := l1.add l2
  simp only [mul_zero, add_zero] at this
  exact this

/-- **The horizontal part of `Γ₀`** tends to `0` if `σ(θ) < 0`. -/
theorem n53_h_B0 {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (hσ : n50_p347_sigma θ < 0) :
    Tendsto (fun τ ↦ ∫ x in Ioi (0 : ℝ), n50_p348_f θ c τ
      (((-1 / 2 + x : ℝ) : ℂ) + (((n50_p347_up θ).im / ‖τ‖ : ℝ) : ℂ) * I))
      (𝓝[n53_h_T K] 0) (𝓝 0) := by
  obtain ⟨-, hv1, hv2, hv3⟩ := n50_p347_up_bounds h0 hπ
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  have h := n53_h_B_gen hK c hθ (v := (n50_p347_up θ).im)
    (by rw [abs_of_nonneg (by linarith)]; exact hv3) (P := n50_p347_sigma θ)
    (a := -n50_p347_sigma θ) (by linarith) (fun r hr ↦ n53_h_rho_max h0 hπ hr)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (Eventually.of_forall fun τ x ↦ by simp)
    (Eventually.of_forall fun τ ↦ le_rfl) (Eventually.of_forall fun τ ↦ by
      rw [mul_one, neg_div, neg_neg]; linarith [Real.exp_pos (n50_p347_sigma θ / ‖τ‖)])
  simpa using h

lemma n53_h_kb_le {K : ℝ} : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
    1 ≤ 2 * π * (π / 3 / ‖τ‖) ∧ 2 * Real.exp (-(2 * π ^ 2 / 3 / ‖τ‖)) ≤ 1 := by
  filter_upwards [n53_h_ev_T K, n53_h_ev_small K one_pos] with τ hT hs
  have ht := n53_h_norm_pos hT
  have hpi := Real.pi_gt_three
  have h1 : 1 ≤ 2 * π ^ 2 / 3 / ‖τ‖ := by
    rw [le_div_iff₀ ht]; nlinarith
  refine ⟨by rw [show 2 * π * (π / 3 / ‖τ‖) = 2 * π ^ 2 / 3 / ‖τ‖ by ring]; exact h1, ?_⟩
  have := (Real.exp_le_exp.2 (neg_le_neg h1)).trans n50_p348_exp_neg_lt.2.le
  linarith

/-- **The horizontal part of `Γ₊`** tends to `0`, for `0 ≤ θ ≤ π`. -/
theorem n53_h_Bp {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Tendsto (fun τ ↦ ∫ x in Ioi (0 : ℝ),
      n50_p348_f θ c τ (((-1 / 2 + x : ℝ) : ℂ) + ((π / 3 / ‖τ‖ : ℝ) : ℂ) * I) *
        n50_p349_kp (((-1 / 2 + x : ℝ) : ℂ) + ((π / 3 / ‖τ‖ : ℝ) : ℂ) * I))
      (𝓝[n53_h_T K] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ⟩
  refine n53_h_B_gen hK c hθ (v := π / 3) (by rw [abs_of_pos (by positivity)])
    (P := π ^ 2 / 6) (a := π ^ 2 / 2) (by positivity) (fun r hr ↦ ?_) n50_p349_kp
    (fun t ↦ 2 * Real.exp (-(2 * π ^ 2 / 3 / t))) (fun t ↦ by positivity) ?_ ?_ ?_
  · refine (n53_h_rho_anti θ (by rw [abs_of_pos (by positivity)]) hr).trans ?_
    rw [(n53_h_rho_zero θ).1]; nlinarith
  · filter_upwards [n53_h_kb_le] with τ h x
    have h1 := h.1
    refine (n53_h_kp_horiz (by simpa using h1)).trans (le_of_eq ?_)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    congr 2; ring
  · filter_upwards [n53_h_kb_le] with τ h using h.2
  · refine Eventually.of_forall fun τ ↦ le_of_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **The horizontal part of `Γ₋`** tends to `0`, for `0 ≤ θ ≤ π`. -/
theorem n53_h_Bm {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Tendsto (fun τ ↦ ∫ x in Ioi (0 : ℝ),
      n50_p348_f θ c τ (((-1 / 2 + x : ℝ) : ℂ) + ((-(π / 3 / ‖τ‖) : ℝ) : ℂ) * I) *
        n50_p349_km (((-1 / 2 + x : ℝ) : ℂ) + ((-(π / 3 / ‖τ‖) : ℝ) : ℂ) * I))
      (𝓝[n53_h_T K] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ⟩
  have h := n53_h_B_gen hK c hθ (v := -(π / 3)) (by rw [abs_neg, abs_of_pos (by positivity)])
    (P := π ^ 2 / 2) (a := π ^ 2 / 6) (by positivity) (fun r hr ↦ ?_) n50_p349_km
    (fun t ↦ 2 * Real.exp (-(2 * π ^ 2 / 3 / t))) (fun t ↦ by positivity) ?_ ?_ ?_
  · simpa only [neg_div] using h
  · refine (n53_h_rho_anti θ (by rw [abs_neg, abs_of_pos (by positivity)]) hr).trans ?_
    rw [(n53_h_rho_zero θ).2]; nlinarith
  · filter_upwards [n53_h_kb_le] with τ h x
    have h1 := h.1
    refine (n53_h_km_horiz (by simpa [neg_div] using h1)).trans (le_of_eq ?_)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    congr 2; ring
  · filter_upwards [n53_h_kb_le] with τ h using h.2
  · refine Eventually.of_forall fun τ ↦ le_of_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ### Assembly -/

/-- The vertical part of `Γ₋`, rewritten with `y ↦ −y`. -/
lemma n53_h_vert_neg (g : ℂ → ℂ) (M : ℝ) :
    (∫ y in (0 : ℝ)..-M, g (((-1 / 2 : ℝ) : ℂ) + y * I) * n50_p349_km (((-1 / 2 : ℝ) : ℂ) + y * I))
      = ∫ y in (0 : ℝ)..M, g (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) *
        (((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) := by
  have h : ∀ y : ℝ, g (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) *
      (((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) =
      -(g (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) *
        n50_p349_km (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)) := fun y ↦ by
    rw [n53_h_km_vert]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (fun y : ℝ ↦ g (((-1 / 2 : ℝ) : ℂ) + y * I) *
      n50_p349_km (((-1 / 2 : ℝ) : ℂ) + y * I)), neg_zero, intervalIntegral.integral_symm]

/-- `H(θ, c; τ) → 1/(1 − 2e^{iθ})` for `0 < θ ≤ π` with `σ(θ) < 0`. -/
theorem n53_h286_pos {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π)
    (hσ : n50_p347_sigma θ < 0) :
    Tendsto (fun τ ↦ n53_h_H θ c τ) (𝓝[n53_h_T K] 0) (𝓝 (1 / (1 - 2 * cexp (θ * I)))) := by
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  obtain ⟨-, hv1, hv2, hv3⟩ := n50_p347_up_bounds h0.le hπ
  rw [← n53_h_endpoint h0 (by linarith [Real.pi_pos])]
  have hlim := ((((n53_h_V0 hK c h0 hπ).const_mul I).add (n53_h_B0 hK c h0.le hπ hσ)).add
    (((n53_h_Vp hK c h0.le hπ).const_mul I).add (n53_h_Bp hK c h0.le hπ))).add
    (((n53_h_Vm hK c h0.le hπ).const_mul I).add (n53_h_Bm hK c h0.le hπ))
  simp only [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [n53_h_decomp hK hθ c, n53_h_ev_T K] with τ hd hT
  have ht := n53_h_norm_pos hT
  have hh : |(n50_p347_up θ).im / ‖τ‖| ≤ π / 3 / ‖τ‖ := by
    rw [abs_div, abs_of_pos ht, abs_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right hv3 ht.le
  rw [hd _ hh]
  simp only [n50_p349_path]
  rw [n53_h_vert_neg (n50_p348_f θ c τ)]

/-- `θ_c ∈ (0, π)`: the zero of `σ` (Lemma P347 (d)). -/
def n53_h_thetac : ℝ := Classical.choose n50_p347_theta_c.2

lemma n53_h_thetac_spec : n53_h_thetac ∈ Ioo 0 π ∧ n50_p347_sigma n53_h_thetac = 0 ∧
    (∀ θ ∈ Icc 0 π, θ < n53_h_thetac → 0 < n50_p347_sigma θ) ∧
    (∀ θ ∈ Icc 0 π, n53_h_thetac < θ → n50_p347_sigma θ < 0) :=
  Classical.choose_spec n50_p347_theta_c.2

lemma n53_h_conj_T {K : ℝ} {τ : ℂ} : conj τ ∈ n53_h_T K ↔ τ ∈ n53_h_T K := by
  simp [n53_h_T]

/-- `H(θ, c; τ) = conj H(−θ, c̄; τ̄)`. -/
lemma n53_h_H_conj (θ : ℝ) (c τ : ℂ) :
    n53_h_H θ c τ = conj (n53_h_H (-θ) (conj c) (conj τ)) := by
  rw [n53_h_H, n53_h_H, Complex.conj_tsum]
  congr 1
  ext k
  rw [n53_h_term, n53_h_term, map_mul, map_prod, ← Complex.exp_conj]
  congr 1
  · congr 1
    simp only [map_sub, map_mul, map_add, map_pow, conj_I, Complex.conj_ofReal, map_natCast,
      Complex.conj_conj]
    push_cast; ring
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_add, map_one, ← Complex.exp_conj]
    simp only [map_neg, map_mul, map_add, map_ofNat, map_natCast, map_one, Complex.conj_conj]

/-- **Theorem 286 (1)**: `H(θ, c; τ) → 1/(1 − 2e^{iθ})` as `τ → 0` in `𝒯_K`, for
`θ_c < |θ| ≤ π`.

[formalises: v257 Theorem 286 (1)]

Scope: as stated, for every `c ∈ ℂ` and `K ≥ 0`; `θ_c` is `n53_h_thetac`, the zero of
`σ(θ) = Re S_θ(u₊(θ))` in `(0, π)` (Lemma P347 (d)). -/
theorem n53_h286_1 {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h1 : n53_h_thetac < |θ|)
    (h2 : |θ| ≤ π) :
    Tendsto (fun τ ↦ n53_h_H θ c τ) (𝓝[n53_h_T K] 0) (𝓝 (1 / (1 - 2 * cexp (θ * I)))) := by
  obtain ⟨⟨hc0, -⟩, -, -, hneg⟩ := n53_h_thetac_spec
  have key : ∀ φ : ℝ, n53_h_thetac < φ → φ ≤ π → ∀ c : ℂ,
      Tendsto (fun τ ↦ n53_h_H φ c τ) (𝓝[n53_h_T K] 0)
        (𝓝 (1 / (1 - 2 * cexp (φ * I)))) := fun φ hφ1 hφ2 c ↦
    n53_h286_pos hK c (by linarith) hφ2 (hneg φ ⟨by linarith, hφ2⟩ hφ1)
  rcases le_or_gt 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ] at h1 h2
    exact key θ h1 h2 c
  · rw [abs_of_neg hθ] at h1 h2
    have hk := key (-θ) h1 h2 (conj c)
    have hmap : Tendsto (fun τ : ℂ ↦ conj τ) (𝓝[n53_h_T K] 0) (𝓝[n53_h_T K] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_conj.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := n53_h_T K))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with τ hτ using n53_h_conj_T.2 hτ
    have := (Complex.continuous_conj.tendsto _).comp (hk.comp hmap)
    refine (this.congr fun τ ↦ ?_).trans_eq ?_
    · simp only [Function.comp_apply]; rw [n53_h_H_conj θ c τ]
    · rw [map_div₀, map_one, map_sub, map_one, map_mul, map_ofNat, ← Complex.exp_conj]
      congr 4
      simp [Complex.conj_ofReal]

end MockTheta.N53
