module

public import MockTheta.N59C
public import QSeries.Analytic.LaplaceMethod
import Mathlib.Tactic

/-!
# v257 Theorem 286 (2) for `0 ≤ θ < π`

Notation of `N59A.lean`–`N59C.lean`; `p = t·u₊/τ = u₊ + O(t)` is the real-scaled image of `κ₊`.

* `n59_gauss_lim`, `n59_B_lim`: the horizontal integral through `κ₊` is `𝔖(θ, c; τ)·(1 + o(1))`;
* `n59_arg_lt`: `Arg Y₊(θ) < 2π/3` for `0 ≤ θ < π`, so `v* < π/3` and the path `Γ₀` through
  `κ₊` lies below `Γ₊` (Lemma P349 applies with `Γ₀ = Γ(Im κ₊)`);
* `n59_V0_lim` (`θ > 0`): the vertical part of `Γ₀` up to `Im κ₊` tends to `A₀`;
  `n59_V0_bdd` (`θ = 0`): it is bounded;
* `n59_fS_norm`: `|𝔖| = (π/(|b|t))^{1/2}·e^{σ(θ)/t + O(1)}`;
* `n59_h286_2_nonneg`: Theorem 286 (2) for `0 ≤ θ < π`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.N45 MockTheta.N50 MockTheta.N53 QSeries.Analytic

/-- `|t·u₊/τ − u₊| ≤ 2K|u₊|·t` on `𝒯_K`. -/
lemma n59_p_near {K : ℝ} {τ : ℂ} (hT : τ ∈ n53_h_T K) (u : ℂ) :
    ‖(‖τ‖ : ℂ) * (u / τ) - u‖ ≤ 2 * K * ‖u‖ * ‖τ‖ := by
  rw [show (‖τ‖ : ℂ) * (u / τ) - u = u * ((‖τ‖ : ℂ) / τ - 1) by ring, norm_mul]
  have := n59_ratio hT
  calc ‖u‖ * ‖(‖τ‖ : ℂ) / τ - 1‖ ≤ ‖u‖ * (2 * K * ‖τ‖) := by gcongr
    _ = 2 * K * ‖u‖ * ‖τ‖ := by ring

/-- `|t·Im(u/τ) − Im u| ≤ 2K|u|·t`. -/
lemma n59_pim_near {K : ℝ} {τ : ℂ} (hT : τ ∈ n53_h_T K) (u : ℂ) :
    |‖τ‖ * (u / τ).im - u.im| ≤ 2 * K * ‖u‖ * ‖τ‖ := by
  have := (abs_im_le_norm _).trans (n59_p_near hT u)
  rwa [sub_im, im_ofReal_mul] at this

/-- `t/τ → 1` along `𝓝[𝒯_K] 0`. -/
lemma n59_tendsto_ratio (K : ℝ) :
    Tendsto (fun τ : ℂ ↦ (‖τ‖ : ℂ) / τ) (𝓝[n53_h_T K] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun τ ↦ 2 * K * ‖τ‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [n53_h_ev_T K] with τ hT using n59_ratio hT
  · have := ((continuous_norm (E := ℂ)).tendsto 0).const_mul (2 * K)
    rw [norm_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

/-! ### The Laplace step -/

/-- **`∫ g_τ → (π/b)^{1/2}`** (dominated convergence). -/
theorem n59_gauss_lim {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    Tendsto (fun τ ↦ ∫ w, n59_g θ c τ w) (𝓝[n53_h_T K] 0)
      (𝓝 ((π / n59_b θ) ^ (1 / 2 : ℂ))) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := n59_g_bound hK c h0 hπ
  obtain ⟨-, -, -, hv3⟩ := n50_p347_up_bounds h0 hπ.le
  have hv0 := (n50_p347_up_bounds h0 hπ.le).2.1
  rw [← integral_gaussian_complex (n59_b_re h0 hπ.le)]
  refine tendsto_integral_filter_of_dominated_convergence (n59_bd C) ?_ ?_ (n59_bd_int C) ?_
  · have hε : (0 : ℝ) < 1 / (20 * (2 * K * ‖n50_p347_up θ‖ + 1)) := by positivity
    filter_upwards [n53_h_ev_cont hK θ c, n53_h_ev_T K, n53_h_ev_small K hε] with τ hcont hT hsm
    have ht := n53_h_norm_pos hT
    have hs0 : 0 < Real.sqrt ‖τ‖ := Real.sqrt_pos.2 ht
    have hdiv : ∀ (f : ℝ → ℂ) (N : ℂ), AEStronglyMeasurable f volume →
        AEStronglyMeasurable (fun w ↦ f w / N) volume := fun f N h ↦ by
      simpa [div_eq_mul_inv] using h.mul_const N⁻¹
    unfold n59_g
    refine hdiv _ _ ?_
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 ?_
    refine ContinuousOn.aestronglyMeasurable (fun w hw ↦ ?_) measurableSet_Ioi
    have hpim := n59_pim_near hT (n50_p347_up θ)
    have hD : 2 * K * ‖n50_p347_up θ‖ * ‖τ‖ ≤ 1 / 20 := by
      rw [lt_div_iff₀ (by positivity)] at hsm; nlinarith [norm_nonneg (n50_p347_up θ)]
    refine (ContinuousAt.comp (g := n50_p348_f θ c τ) (hcont _ ?_ ?_)
      (by fun_prop)).continuousWithinAt
    · simp only [add_re, ofReal_re]
      have : -((n50_p347_up θ / τ).re + 1 / 2) < w / Real.sqrt ‖τ‖ := by
        rw [lt_div_iff₀ hs0]; simp only [mem_Ioi] at hw; linarith
      linarith
    · simp only [add_im, ofReal_im, add_zero]
      rw [le_div_iff₀ ht]
      have h1 : |(n50_p347_up θ / τ).im| * ‖τ‖ = |‖τ‖ * (n50_p347_up θ / τ).im| := by
        rw [abs_mul, abs_of_pos ht, mul_comm]
      rw [h1]
      have := abs_sub_abs_le_abs_sub (‖τ‖ * (n50_p347_up θ / τ).im) (n50_p347_up θ).im
      rw [abs_of_nonneg (by linarith : 0 ≤ (n50_p347_up θ).im)] at this
      linarith [Real.pi_lt_d2]
  · filter_upwards [hC] with τ h using Eventually.of_forall h
  · exact Eventually.of_forall fun w ↦ n59_g_tendsto hK c h0 hπ w

/-- `𝔖 = (π/(bτ))^{1/2}·N(τ)`. -/
lemma n59_fS_eq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) (c τ : ℂ) :
    n59_fS θ c τ = (π / (n59_b θ * τ)) ^ (1 / 2 : ℂ) * n59_N θ c τ := by
  have h1 := n59_Y1_ne h0 hπ
  have h2 := n59_Y2_ne h0 hπ
  rw [n59_fS, n59_N, n59_b, sub_eq_add_neg, Complex.exp_add, mul_assoc, mul_comm (cexp _)]
  congr 2
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · field_simp

/-- **The Laplace step**: `B(τ)/𝔖(θ, c; τ) → 1`. -/
theorem n59_B_lim {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    Tendsto (fun τ ↦ n59_B θ c τ / n59_fS θ c τ) (𝓝[n53_h_T K] 0) (𝓝 1) := by
  have hpi := Real.pi_pos
  have hb := n59_b_ne h0 hπ.le
  have hbre := n59_b_re h0 hπ.le
  set z : ℂ := π / n59_b θ with hz
  have hz0 : z ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hpi.ne') hb
  have hzs : z ∈ slitPlane := by
    left
    rw [hz, div_eq_mul_inv, re_ofReal_mul, inv_re]
    exact mul_pos hpi (div_pos hbre (normSq_pos.2 hb))
  have hden : Tendsto (fun τ : ℂ ↦ (z * ((‖τ‖ : ℂ) / τ)) ^ (1 / 2 : ℂ)) (𝓝[n53_h_T K] 0)
      (𝓝 (z ^ (1 / 2 : ℂ))) := by
    have := ((n59_tendsto_ratio K).const_mul z)
    rw [mul_one] at this
    exact (continuousAt_cpow_const hzs).tendsto.comp this
  have hlim := (n59_gauss_lim hK c h0 hπ).div hden (n59_cpow_half_ne hz0)
  rw [div_self (n59_cpow_half_ne hz0)] at hlim
  refine hlim.congr' ?_
  filter_upwards [n53_h_ev_T K] with τ hT
  have hτ0 := n53_h_T_ne hT
  have ht := n53_h_norm_pos hT
  have hs0 : 0 < Real.sqrt ‖τ‖ := Real.sqrt_pos.2 ht
  have hN := n59_N_ne θ c τ
  simp only [Pi.div_apply]
  rw [n59_g_integral θ c hτ0, n59_fS_eq h0 hπ.le]
  have e : z * ((‖τ‖ : ℂ) / τ) = (‖τ‖ : ℂ) * (π / (n59_b θ * τ)) := by
    rw [hz]; field_simp
  rw [e, n59_cpow_half_mul ht (div_ne_zero (ofReal_ne_zero.2 hpi.ne') (mul_ne_zero hb hτ0))]
  have hs0' : ((Real.sqrt ‖τ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hc := n59_cpow_half_ne (div_ne_zero (ofReal_ne_zero.2 hpi.ne') (mul_ne_zero hb hτ0))
  field_simp

/-! ### The height of `κ₊` -/

/-- `Arg Y₊(θ) < 2π/3` for `0 ≤ θ < π`: if `Arg Y₊ = 2π/3`, then `|Y₊|⁴ = |Y₊ + 1|² =
|Y₊|² − |Y₊| + 1` forces `|Y₊| = 1`, hence `θ = π` (Lemma P347 (c)). -/
theorem n59_arg_lt {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) : arg (n45_Yp θ) < 2 * π / 3 := by
  obtain ⟨hY0, -, -, ha3, -⟩ := n50_p347_arg h0 hπ.le
  rcases lt_or_eq_of_le ha3 with h | h
  · exact h
  exfalso
  set Y := n45_Yp θ with hY
  set ρ := ‖Y‖ with hρ
  have hρ1 : 1 ≤ ρ := n45_one_le_norm_Yp θ (abs_le.2 ⟨by linarith [Real.pi_pos], hπ.le⟩)
  have hcos : Real.cos (arg Y) = -(1 / 2) := by
    rw [h, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [Complex.cos_arg hY0] at hcos
  have hre : Y.re = -(ρ / 2) := by
    have hρ0 : 0 < ρ := by linarith
    field_simp at hcos; linarith
  have hn2 : ρ ^ 2 = Y.re ^ 2 + Y.im ^ 2 := by
    rw [hρ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq := n45_Yp_sq θ
  have hnorm : ρ ^ 2 = ‖Y + 1‖ := by
    have := congrArg norm hsq
    rwa [norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at this
  have hn1 : ‖Y + 1‖ ^ 2 = ρ ^ 2 - ρ + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero]
    nlinarith
  have h4 : ρ ^ 4 = ρ ^ 2 - ρ + 1 := by rw [← hn1, ← hnorm]; ring
  have h5 : ρ = 1 := by
    have : (ρ - 1) * (ρ ^ 3 + ρ ^ 2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h6 | h6
    · linarith
    · nlinarith
  have := n45_norm_Yp_eq_one h0 hπ.le h5
  linarith

/-- `v* = Im u₊ < π/3` for `0 ≤ θ < π`. -/
lemma n59_im_up_lt {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) : (n50_p347_up θ).im < π / 3 := by
  rw [n50_p347_up_im]; have := n59_arg_lt h0 hπ; linarith

/-- Eventually `|Im κ₊| ≤ π/(3t)`, so that Lemma P349 applies with `Γ₀ = Γ(Im κ₊)`. -/
lemma n59_ev_height {K : ℝ} {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), |(n50_p347_up θ / τ).im| ≤ π / 3 / ‖τ‖ := by
  have hv := n59_im_up_lt h0 hπ
  have hv0 := (n50_p347_up_bounds h0 hπ.le).2.1
  set u := n50_p347_up θ
  have hε : (0 : ℝ) < (π / 3 - u.im) / (2 * |K| * ‖u‖ + 1) := div_pos (by linarith) (by positivity)
  filter_upwards [n53_h_ev_T K, n53_h_ev_small K hε] with τ hT hsm
  have ht := n53_h_norm_pos hT
  have hK : 0 ≤ K := by
    by_contra hK; push Not at hK
    have := hT.2; nlinarith [abs_nonneg τ.im, sq_nonneg ‖τ‖, sq_pos_of_pos ht]
  have hp := n59_pim_near hT u
  rw [le_div_iff₀ ht, show |(u / τ).im| * ‖τ‖ = |‖τ‖ * (u / τ).im| by
    rw [abs_mul, abs_of_pos ht, mul_comm]]
  have h1 : 2 * K * ‖u‖ * ‖τ‖ ≤ π / 3 - u.im := by
    rw [lt_div_iff₀ (by positivity), abs_of_nonneg hK] at hsm
    nlinarith [norm_nonneg u]
  have := abs_sub_abs_le_abs_sub (‖τ‖ * (u / τ).im) u.im
  rw [abs_of_nonneg (by linarith : 0 ≤ u.im)] at this
  linarith

/-! ### The vertical part of `Γ₀` -/

set_option maxHeartbeats 800000 in
-- the bound on the segment needs several norm estimates
/-- **The gap** between the heights `v*/t` and `Im κ₊`:
`|∫_{v*/t}^{Im κ₊} f(−½ + iy) dy| ≤ e^{C + ((3/2)v*² − θv*)/t}`, `0 ≤ θ ≤ π`. -/
theorem n59_V0_gap {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∃ C : ℝ, ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
      ‖∫ y in (n50_p347_up θ).im / ‖τ‖..(n50_p347_up θ / τ).im,
        n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        Real.exp (C + (3 / 2 * (n50_p347_up θ).im ^ 2 - θ * (n50_p347_up θ).im) / ‖τ‖) := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ⟩
  obtain ⟨-, hv0, -, hv3⟩ := n50_p347_up_bounds h0 hπ
  set u := n50_p347_up θ with hu
  set vs := u.im with hvs
  set D₀ := 2 * K * ‖u‖ with hD₀
  set Lc := 2 * 2 + 2 * π + 2 with hLc
  obtain ⟨C, hC⟩ := n53_h_cmp hK (R := 2) (by norm_num) hθ c
  refine ⟨C + Lc * D₀ + D₀, ?_⟩
  have hε : (0 : ℝ) < 1 / (20 * (D₀ + 1)) := by positivity
  filter_upwards [hC, n53_h_ev_T K, n53_h_ev_small K hε] with τ hcmp hT hsm
  have ht := n53_h_norm_pos hT
  set T := ‖τ‖ with hTdef
  have hD₀T : (D₀ + 1) * T ≤ 1 / 20 := by
    rw [lt_div_iff₀ (by positivity)] at hsm; nlinarith
  have hp := n59_pim_near hT u
  rw [← hD₀] at hp
  -- the bound on the segment
  have hbd : ∀ y ∈ Set.uIoc (vs / T) (u / τ).im,
      ‖n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        Real.exp (C + Lc * D₀ + (3 / 2 * vs ^ 2 - θ * vs) / T) := by
    intro y hy
    have hy' : y ∈ Set.uIcc (vs / T) (u / τ).im := Set.uIoc_subset_uIcc hy
    have hTy : |T * y - vs| ≤ D₀ * T := by
      rw [Set.mem_uIcc] at hy'
      have e : T * (vs / T) = vs := by field_simp
      rcases hy' with ⟨a, b⟩ | ⟨a, b⟩
      · have := mul_le_mul_of_nonneg_left a ht.le
        have := mul_le_mul_of_nonneg_left b ht.le
        rw [abs_le] at hp ⊢; constructor <;> nlinarith
      · have := mul_le_mul_of_nonneg_left a ht.le
        have := mul_le_mul_of_nonneg_left b ht.le
        rw [abs_le] at hp ⊢; constructor <;> nlinarith
    have hTy12 : |T * y| ≤ 1.2 := by
      have := abs_sub_abs_le_abs_sub (T * y) vs
      rw [abs_of_nonneg (by linarith : 0 ≤ vs)] at this
      nlinarith [Real.pi_lt_d2]
    have hf := hcmp (((-1 / 2 : ℝ) : ℂ) + y * I)
    rw [n53_h_u0_vert] at hf
    have hf' := hf (by simp) (by simpa using hTy12) (by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith)
    refine hf'.trans (Real.exp_le_exp.2 ?_)
    have hlip := n59_lip hθ (R := 2) (a := ((T * y : ℝ) : ℂ) * I) (b := (vs : ℂ) * I)
      (by norm_num) (by simpa using hTy12.trans (by norm_num))
      (by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith)
      (by norm_num) (by simp; rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_d2])
      (by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_d2])
    rw [show ((T * y : ℝ) : ℂ) * I - (vs : ℂ) * I = ((T * y - vs : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hlip
    have hax := (n53_h_reS_axis θ (by linarith : 0 ≤ vs) hv3).1
    have h1 := (abs_re_le_norm _).trans hlip
    rw [sub_re, hax] at h1
    have h2 : (n50_p348_S θ (((T * y : ℝ) : ℂ) * I)).re ≤ 3 / 2 * vs ^ 2 - θ * vs + Lc * (D₀ * T)
      := by
      have : Lc * |T * y - vs| ≤ Lc * (D₀ * T) := mul_le_mul_of_nonneg_left hTy (by positivity)
      have : (2 * 2 + 2 * π + 2) = Lc := rfl
      linarith [le_abs_self ((n50_p348_S θ (((T * y : ℝ) : ℂ) * I)).re -
        (3 / 2 * vs ^ 2 - θ * vs))]
    have h3 : (n50_p348_S θ (((T * y : ℝ) : ℂ) * I)).re / T ≤
        (3 / 2 * vs ^ 2 - θ * vs) / T + Lc * D₀ := by
      rw [div_add' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]; linarith
    linarith
  have hlen : |(u / τ).im - vs / T| ≤ D₀ := by
    have e : (u / τ).im - vs / T = (T * (u / τ).im - vs) / T := by field_simp
    rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact hp
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
  have hD0 : 0 ≤ D₀ := by positivity
  calc Real.exp (C + Lc * D₀ + (3 / 2 * vs ^ 2 - θ * vs) / T) * |(u / τ).im - vs / T|
      ≤ Real.exp (C + Lc * D₀ + (3 / 2 * vs ^ 2 - θ * vs) / T) * Real.exp D₀ := by
        gcongr
        exact hlen.trans (by linarith [Real.add_one_le_exp D₀])
    _ = _ := by rw [← Real.exp_add]; ring_nf

end MockTheta.N59
