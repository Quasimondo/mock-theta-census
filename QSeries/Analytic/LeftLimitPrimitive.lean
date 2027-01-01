module

public import Mathlib
import Mathlib.Tactic

/-!
# Limits towards `Re w → −∞` of primitives with exponentially small derivative

Let `S ⊆ ℂ` be convex, in `Re w ≤ −1` and stable under `w ↦ w − u` (`u ≥ 0`), for example
`{Im w > 0, Re w ≤ −1}`. If `F' = g` on `S` with `g` continuous and
`‖g(w)‖ ≤ K·e^{n·Re w}·‖w‖^p` (`n > 0`, `p` real), then `F` has a limit `L` at the left end of
`S`: `F(w − X) → L` as `X → ∞` for every `w ∈ S`, and `‖F(w) − L‖ ≤ K′·e^{n·Re w}·‖w‖^p` on `S`
(`exists_left_limit_of_deriv_bound`). The bound is uniform also where `Im w → ∞`.

Also: a path `z` (continuous, differentiable off a countable set) with derivative integrable on
`(a, ∞)` converges (`exists_tendsto_of_integrableOn_deriv`).

Used for Hankel's contour integrals over arbitrary contours from `−∞` around `0` back to `−∞`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Interval

/-- `(1 + u)^q ≤ D·e^{nu/2}` for `u ≥ 0`, `q ≥ 0`, `n > 0`. -/
lemma exists_one_add_rpow_le_exp {q n : ℝ} (hq : 0 ≤ q) (hn : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ q ≤ D * Real.exp (n * u / 2) := by
  set r : ℝ := n / (2 * (q + 1))
  have hr : 0 < r := by positivity
  set k : ℝ := max 1 (1 / r)
  have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨k ^ q, Real.rpow_pos_of_pos hk q, fun u hu ↦ ?_⟩
  have h1 : 1 + u ≤ k * Real.exp (r * u) := by
    have he := Real.add_one_le_exp (r * u)
    have hkr : 1 ≤ k * r := by
      have : 1 / r ≤ k := le_max_right _ _
      rwa [div_le_iff₀ hr] at this
    nlinarith [le_max_left 1 (1 / r), mul_nonneg hu hr.le]
  calc (1 + u) ^ q ≤ (k * Real.exp (r * u)) ^ q :=
        Real.rpow_le_rpow (by linarith) h1 hq
    _ = k ^ q * Real.exp (r * u * q) := by
        rw [Real.mul_rpow hk.le (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ k ^ q * Real.exp (n * u / 2) := by
        gcongr
        have : r * q ≤ n / 2 := by
          simp only [r]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        nlinarith

/-- `‖w − u‖^p ≤ ‖w‖^p·(1 + u)^{max p 0}` for `Re w ≤ −1`, `u ≥ 0`. -/
lemma norm_sub_rpow_le {w : ℂ} (hw : w.re ≤ -1) {u : ℝ} (hu : 0 ≤ u) (p : ℝ) :
    ‖w - u‖ ^ p ≤ ‖w‖ ^ p * (1 + u) ^ max p 0 := by
  have hw1 : 1 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    rw [abs_of_neg (by linarith)] at this; linarith
  rcases le_or_gt 0 p with hp | hp
  · rw [max_eq_left hp, ← Real.mul_rpow (by positivity) (by linarith)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp
    calc ‖w - u‖ ≤ ‖w‖ + ‖(u : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + u := by rw [Complex.norm_real, Real.norm_of_nonneg hu]
      _ ≤ ‖w‖ * (1 + u) := by nlinarith
  · rw [max_eq_right hp.le, Real.rpow_zero, mul_one]
    refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ hp.le
    have h2 : ‖w‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **Limit at the left end** of a primitive with derivative `O(e^{n·Re w}‖w‖^p)` on a convex set
`S ⊆ {Re w ≤ −1}` stable under `w ↦ w − u` (`u ≥ 0`): there is `L` with `F(w − X) → L` as
`X → ∞` for every `w ∈ S`, and `‖F(w) − L‖ ≤ K′·e^{n·Re w}·‖w‖^p` on `S`. -/
theorem exists_left_limit_of_deriv_bound {F g : ℂ → ℂ} {S : Set ℂ} (hS : Convex ℝ S)
    (hSl : ∀ w ∈ S, ∀ u : ℝ, 0 ≤ u → w - u ∈ S) (hS1 : ∀ w ∈ S, w.re ≤ -1)
    (hF : ∀ w ∈ S, HasDerivAt F (g w) w) (hgc : ContinuousOn g S) {n K p : ℝ} (hn : 0 < n)
    (hK : 0 ≤ K) (hg : ∀ w ∈ S, ‖g w‖ ≤ K * Real.exp (n * w.re) * ‖w‖ ^ p) :
    ∃ L : ℂ, ∃ K₁ : ℝ, 0 ≤ K₁ ∧ (∀ w ∈ S, Tendsto (fun X : ℝ ↦ F (w - X)) atTop (𝓝 L)) ∧
      ∀ w ∈ S, ‖F w - L‖ ≤ K₁ * Real.exp (n * w.re) * ‖w‖ ^ p := by
  rcases S.eq_empty_or_nonempty with hSe | ⟨w₀, hw₀⟩
  · exact ⟨0, 0, le_rfl, by simp [hSe], by simp [hSe]⟩
  set q : ℝ := max p 0
  obtain ⟨D, hD, hDb⟩ := exists_one_add_rpow_le_exp (le_max_right p 0) hn
  have hn2 : 0 < n / 2 := by positivity
  -- the pointwise bound on horizontal rays
  have hpt : ∀ w ∈ S, ∀ u : ℝ, 0 ≤ u → ‖g (w - u)‖ ≤
      K * D * Real.exp (n * w.re) * ‖w‖ ^ p * Real.exp (-(n / 2) * u) := by
    intro w hw u hu
    have h1 := hg _ (hSl w hw u hu)
    have h2 := norm_sub_rpow_le (hS1 w hw) hu p
    have h3 := hDb u hu
    have hre : (w - u).re = w.re - u := by simp
    rw [hre] at h1
    have he : Real.exp (n * (w.re - u)) * Real.exp (n * u / 2) =
        Real.exp (n * w.re) * Real.exp (-(n / 2) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc ‖g (w - u)‖ ≤ K * Real.exp (n * (w.re - u)) * ‖w - u‖ ^ p := h1
      _ ≤ K * Real.exp (n * (w.re - u)) * (‖w‖ ^ p * (D * Real.exp (n * u / 2))) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = K * D * (Real.exp (n * (w.re - u)) * Real.exp (n * u / 2)) * ‖w‖ ^ p := by ring
      _ = _ := by rw [he]; ring
  -- continuity on horizontal rays
  have hcr : ∀ w ∈ S, ContinuousOn (fun u : ℝ ↦ g (w - u)) (Ici 0) := fun w hw ↦
    hgc.comp (by fun_prop) fun u hu ↦ hSl w hw u hu
  -- the fundamental theorem on horizontal segments
  have hftc : ∀ w ∈ S, ∀ X : ℝ, 0 ≤ X → ∫ u in (0 : ℝ)..X, g (w - u) = F w - F (w - X) := by
    intro w hw X hX
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -F (w - u))
      (f' := fun u : ℝ ↦ g (w - u)) (a := 0) (b := X) (fun u hu ↦ ?_) ?_
    · rw [h]; simp; ring
    · have hu0 : 0 ≤ u := by
        rw [uIcc_of_le hX] at hu; exact hu.1
      have hd : HasDerivAt (fun u : ℝ ↦ w - (u : ℂ)) (-1) u := by
        simpa using ((hasDerivAt_id (u : ℂ)).comp_ofReal).const_sub w
      exact (((hF _ (hSl w hw u hu0)).comp u hd).neg).congr_deriv (by simp)
    · refine ContinuousOn.intervalIntegrable ((hcr w hw).mono ?_)
      rw [uIcc_of_le hX]; exact Icc_subset_Ici_self
  have hexpint : ∀ X : ℝ, 0 ≤ X → ∫ u in (0 : ℝ)..X, Real.exp (-(n / 2) * u) ≤ 2 / n := by
    intro X hX
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -(2 / n) * Real.exp (-(n / 2) * u))
      (f' := fun u : ℝ ↦ Real.exp (-(n / 2) * u)) (a := 0) (b := X) (fun u _ ↦ ?_)
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(n / 2) * u)).intervalIntegrable _ _)
    · rw [h]
      have : 0 < Real.exp (-(n / 2) * X) := Real.exp_pos _
      simp only [mul_zero, Real.exp_zero, mul_one]
      nlinarith [div_pos two_pos hn]
    · have := (((hasDerivAt_id u).const_mul (-(n / 2))).exp).const_mul (-(2 / n))
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      field_simp
  set K₁ : ℝ := K * D * (2 / n)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hH : ∀ w ∈ S, ∀ X : ℝ, 0 ≤ X →
      ‖F w - F (w - X)‖ ≤ K₁ * Real.exp (n * w.re) * ‖w‖ ^ p := by
    intro w hw X hX
    rw [← hftc w hw X hX]
    set c : ℝ := K * D * Real.exp (n * w.re) * ‖w‖ ^ p
    have hc : 0 ≤ c := by positivity
    calc ‖∫ u in (0 : ℝ)..X, g (w - u)‖ ≤ ∫ u in (0 : ℝ)..X, c * Real.exp (-(n / 2) * u) :=
          intervalIntegral.norm_integral_le_of_norm_le hX
            (ae_of_all _ fun u hu ↦ hpt w hw u hu.1.le)
            ((by fun_prop : Continuous fun u : ℝ ↦ c * Real.exp (-(n / 2) * u)).intervalIntegrable
              _ _)
      _ = c * ∫ u in (0 : ℝ)..X, Real.exp (-(n / 2) * u) := intervalIntegral.integral_const_mul _ _
      _ ≤ c * (2 / n) := mul_le_mul_of_nonneg_left (hexpint X hX) hc
      _ = K₁ * Real.exp (n * w.re) * ‖w‖ ^ p := by simp only [c, K₁]; ring
  -- the limit along the ray from `w₀`
  have hint : IntegrableOn (fun u : ℝ ↦ g (w₀ - u)) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hn2).const_mul
      (K * D * Real.exp (n * w₀.re) * ‖w₀‖ ^ p)) (((hcr w₀ hw₀).mono Ioi_subset_Ici_self
      ).aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu ↦ hpt w₀ hw₀ u (le_of_lt hu))
  set L : ℂ := F w₀ - ∫ u in Ioi (0 : ℝ), g (w₀ - u)
  have hlim0 : Tendsto (fun X : ℝ ↦ F (w₀ - X)) atTop (𝓝 L) := by
    have h := tendsto_const_nhds (x := F w₀) |>.sub
      (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with X hX
    simp only [id, hftc w₀ hw₀ X hX]; ring
  -- the difference of two rays tends to zero
  have hdiff : ∀ w ∈ S, Tendsto (fun X : ℝ ↦ F (w - X) - F (w₀ - X)) atTop (𝓝 0) := by
    intro w hw
    set m : ℝ := max w.re w₀.re
    set c : ℝ := ‖w‖ + ‖w₀‖
    obtain ⟨D', hD', hD'b⟩ := exists_one_add_rpow_le_exp (le_max_right p 0) hn
    set M : ℝ := K * Real.exp (n * m) * (1 + c) ^ q * D' * ‖w - w₀‖
    have hb : ∀ X : ℝ, 0 ≤ X → ‖F (w - X) - F (w₀ - X)‖ ≤ M * Real.exp (-(n / 2) * X) := by
      intro X hX
      set s := segment ℝ (w₀ - X) (w - X)
      have hsS : s ⊆ S := hS.segment_subset (hSl w₀ hw₀ X hX) (hSl w hw X hX)
      have hsre : s ⊆ {x : ℂ | x.re ≤ m - X} := by
        refine (convex_halfSpace_re_le (r := m - X)).segment_subset ?_ ?_ <;>
          simp only [mem_ofPred_eq, sub_re, ofReal_re] <;> linarith [le_max_left w.re w₀.re,
            le_max_right w.re w₀.re]
      have hsb : s ⊆ Metric.closedBall 0 (c + X) := by
        refine (convex_closedBall 0 (c + X)).segment_subset ?_ ?_ <;>
          rw [mem_closedBall_zero_iff] <;>
          refine (norm_sub_le _ _).trans ?_ <;>
          rw [Complex.norm_real, Real.norm_of_nonneg hX] <;>
          linarith [norm_nonneg w, norm_nonneg w₀]
      have hbd : ∀ x ∈ s, ‖g x‖ ≤
          K * Real.exp (n * (m - X)) * ((1 + c) ^ q * (D' * Real.exp (n * X / 2))) := by
        intro x hx
        have hxS := hsS hx
        have hx1 : 1 ≤ ‖x‖ := by
          have := Complex.abs_re_le_norm x
          rw [abs_of_neg (by linarith [hS1 x hxS])] at this; linarith [hS1 x hxS]
        have hxr : x.re ≤ m - X := hsre hx
        have hxb : ‖x‖ ≤ c + X := mem_closedBall_zero_iff.1 (hsb hx)
        have hc0 : 0 ≤ c := by positivity
        calc ‖g x‖ ≤ K * Real.exp (n * x.re) * ‖x‖ ^ p := hg x hxS
          _ ≤ K * Real.exp (n * (m - X)) * ‖x‖ ^ q := by
              gcongr
              exact le_max_left p 0
          _ ≤ K * Real.exp (n * (m - X)) * ((1 + c) * (1 + X)) ^ q := by
              gcongr
              nlinarith
          _ = K * Real.exp (n * (m - X)) * ((1 + c) ^ q * (1 + X) ^ q) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ _ := by
              gcongr
              exact hD'b X hX
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hF x (hsS hx)).hasDerivWithinAt) hbd (convex_segment _ _)
        (left_mem_segment ℝ (w₀ - X) (w - X)) (right_mem_segment ℝ (w₀ - X) (w - X))
      refine h.trans (le_of_eq ?_)
      have he : Real.exp (n * (m - X)) * Real.exp (n * X / 2) =
          Real.exp (n * m) * Real.exp (-(n / 2) * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [show w - (X : ℂ) - (w₀ - X) = w - w₀ by ring]
      simp only [M]
      linear_combination (K * (1 + c) ^ q * D' * ‖w - w₀‖) * he
    have ht : Tendsto (fun X : ℝ ↦ M * Real.exp (-(n / 2) * X)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hn2))).const_mul M
      simpa using this
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop 0] with X hX using hb X hX
  have hlim : ∀ w ∈ S, Tendsto (fun X : ℝ ↦ F (w - X)) atTop (𝓝 L) := by
    intro w hw
    have := (hdiff w hw).add hlim0
    simpa using this
  refine ⟨L, K₁, hK₁, hlim, fun w hw ↦ ?_⟩
  have h1 : Tendsto (fun X : ℝ ↦ ‖F w - F (w - X)‖) atTop (𝓝 ‖F w - L‖) :=
    (tendsto_const_nhds.sub (hlim w hw)).norm
  exact le_of_tendsto h1 (by
    filter_upwards [eventually_ge_atTop 0] with X hX using hH w hw X hX)

/-- A path `z` (continuous, with derivative `z'` off a countable set) whose derivative is
integrable on `(a, ∞)` converges as `s → ∞`. -/
theorem exists_tendsto_of_integrableOn_deriv {z z' : ℝ → ℂ} (hzc : Continuous z) {C : Set ℝ}
    (hC : C.Countable) (hz : ∀ s ∉ C, HasDerivAt z (z' s) s) {a : ℝ}
    (hi : IntegrableOn z' (Ioi a)) : Tendsto z atTop (𝓝 (z a + ∫ s in Ioi a, z' s)) := by
  have h := tendsto_const_nhds (x := z a) |>.add (intervalIntegral_tendsto_integral_Ioi a hi
    tendsto_id)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop a] with s hs
  rw [id, integral_eq_of_hasDerivAt_off_countable_of_le z z' hs hC hzc.continuousOn
    (fun x hx ↦ hz x hx.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hi.mono_set Ioc_subset_Ioi_self))]
  ring

end QSeries.Analytic
