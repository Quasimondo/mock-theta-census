module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A root in a small disc from three numbers, and concave functions with non-negative ends

* `norm_sub_taylor_le`: if `f′ = f₁`, `f₁′ = f₂` and `‖f₂‖ ≤ M` on `|z − c| ≤ r`, then
  `‖f(z) − f(c) − f₁(c)(z − c)‖ ≤ M‖z − c‖²` there;
* `exists_root_of_ball`: if moreover `A ≤ ‖f(c + r) − f(c)‖` and `2‖v − f(c)‖ < A − 2Mr²`, then
  `f(z) = v` for some `z` with `|z − c| ≤ r` (the open mapping estimate
  `DiffContOnCl.ball_subset_image_closedBall`, with `|f(z) − f(c)| ≥ A − 2Mr²` on the circle). All
  three numbers (`f(c)`, `f(c + r) − f(c)` and a bound for `f″` on the disc) can be computed in
  ball arithmetic without a derivative of `f`;
* `nonneg_of_concave_ends`: a real function with `k(a), k(b) ≥ 0` and `k″ ≤ 0` on `[a, b]` is
  non-negative on `[a, b]`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- Taylor's formula of order one with the crude remainder `M‖z − c‖²`. -/
lemma norm_sub_taylor_le {f f1 f2 : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hf : ∀ z ∈ closedBall c r, HasDerivAt f (f1 z) z)
    (hf1 : ∀ z ∈ closedBall c r, HasDerivAt f1 (f2 z) z)
    (hM : ∀ z ∈ closedBall c r, ‖f2 z‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖f z - f c - f1 c * (z - c)‖ ≤ M * ‖z - c‖ ^ 2 := by
  have hc : c ∈ closedBall c r := mem_closedBall_self (le_trans dist_nonneg hz)
  have h1 : ∀ w ∈ closedBall c r, ‖f1 w - f1 c‖ ≤ M * ‖w - c‖ := fun w hw ↦
    (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hf1 x hx).hasDerivWithinAt) hM hc hw
  set ρ := ‖z - c‖
  have hρ : ρ ≤ r := by have := mem_closedBall.1 hz; rwa [dist_eq_norm] at this
  have hsub : closedBall c ρ ⊆ closedBall c r := closedBall_subset_closedBall hρ
  set g : ℂ → ℂ := fun w ↦ f w - f1 c * w
  have hg : ∀ w ∈ closedBall c ρ, HasDerivWithinAt g (f1 w - f1 c) (closedBall c ρ) w :=
    fun w hw ↦ ((hf w (hsub hw)).sub ((hasDerivAt_id w).const_mul (f1 c))).hasDerivWithinAt
      |>.congr_deriv (by simp)
  have hgb : ∀ w ∈ closedBall c ρ, ‖f1 w - f1 c‖ ≤ M * ρ := fun w hw ↦ by
    refine (h1 w (hsub hw)).trans ?_
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c hc)
    have : ‖w - c‖ ≤ ρ := by have := mem_closedBall.1 hw; rwa [dist_eq_norm] at this
    exact mul_le_mul_of_nonneg_left this hM0
  have := (convex_closedBall c ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hg hgb
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have e : g z - g c = f z - f c - f1 c * (z - c) := by simp only [g]; ring
  rw [e] at this
  calc _ ≤ M * ρ * ‖z - c‖ := this
    _ = M * ‖z - c‖ ^ 2 := by ring

/-- A root of `f(z) = v` in `|z − c| ≤ r` from `f(c)`, `f(c + r) − f(c)` and a bound for `f″`. -/
theorem exists_root_of_ball {f f1 f2 : ℂ → ℂ} {c v : ℂ} {r M A : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall c r, HasDerivAt f (f1 z) z)
    (hf1 : ∀ z ∈ closedBall c r, HasDerivAt f1 (f2 z) z)
    (hM : ∀ z ∈ closedBall c r, ‖f2 z‖ ≤ M) (hA : A ≤ ‖f (c + r) - f c‖)
    (hv : 2 * ‖v - f c‖ < A - 2 * M * r ^ 2) : ∃ z ∈ closedBall c r, f z = v := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM c hc)
  have hT := fun z hz ↦ norm_sub_taylor_le hf hf1 hM (z := z) hz
  -- `‖f₁(c)‖r ≥ A − Mr²`
  have hcr : c + r ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hD : A - M * r ^ 2 ≤ ‖f1 c‖ * r := by
    have h := hT _ hcr
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
    have h2 := norm_sub_norm_le (f (c + r) - f c) (f1 c * r)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2
    linarith
  -- the lower bound `‖f(z) − f(c)‖ ≥ ‖f₁(c)‖‖z − c‖ − M‖z − c‖²`
  have hlow : ∀ z ∈ closedBall c r, ‖f1 c‖ * ‖z - c‖ - M * ‖z - c‖ ^ 2 ≤ ‖f z - f c‖ := by
    intro z hz
    have h := hT z hz
    have h2 := norm_sub_norm_le (f1 c * (z - c)) (f z - f c)
    have e : f1 c * (z - c) - (f z - f c) = -(f z - f c - f1 c * (z - c)) := by ring
    rw [e, norm_neg, norm_mul] at h2
    linarith
  have hsph : ∀ z ∈ sphere c r, A - 2 * M * r ^ 2 ≤ ‖f z - f c‖ := by
    intro z hz
    have hz' : z ∈ closedBall c r := sphere_subset_closedBall hz
    have hn : ‖z - c‖ = r := by have := mem_sphere.1 hz; rwa [dist_eq_norm] at this
    have := hlow z hz'
    rw [hn] at this
    nlinarith
  have hpos : 0 < ‖f1 c‖ := by
    have h0 : 0 < A - M * r ^ 2 := by
      have := norm_nonneg (v - f c)
      nlinarith [sq_nonneg r]
    by_contra hn
    rw [not_lt] at hn
    have : ‖f1 c‖ = 0 := le_antisymm hn (norm_nonneg _)
    rw [this, zero_mul] at hD
    linarith
  have hfreq : ∃ᶠ z in 𝓝 c, f z ≠ f c := by
    rw [Filter.Frequently]
    intro hev
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set t := min (δ / 2) (min r (‖f1 c‖ / (2 * (M + 1))))
    have ht : 0 < t := lt_min (by linarith) (lt_min hr (by positivity))
    set z := c + (t : ℂ)
    have hzc : ‖z - c‖ = t := by
      simp only [z, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hzb : z ∈ ball c δ := by
      rw [mem_ball, dist_eq_norm, hzc]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hzr : z ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, hzc]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hl := hlow z hzr
    rw [hzc, not_not.1 (hball z hzb), sub_self, norm_zero] at hl
    have htM : t ≤ ‖f1 c‖ / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : M * t ≤ ‖f1 c‖ / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))] at htM
      nlinarith
    nlinarith
  have hdc : DiffContOnCl ℂ f (ball c r) := by
    refine ⟨fun z hz ↦ (hf z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      ?_⟩
    rw [closure_ball c hr.ne']
    exact fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have hsub := hdc.ball_subset_image_closedBall hr hsph hfreq
  have hvm : v ∈ ball (f c) ((A - 2 * M * r ^ 2) / 2) := by
    rw [mem_ball, dist_eq_norm]; linarith
  obtain ⟨z, hz, hfz⟩ := hsub hvm
  exact ⟨z, hz, hfz⟩

/-- A function with `k(a), k(b) ≥ 0` and `k″ ≤ 0` on `[a, b]` is non-negative on `[a, b]`. -/
lemma nonneg_of_concave_ends {k k1 k2 : ℝ → ℝ} {a b : ℝ}
    (hk : ∀ x ∈ Icc a b, HasDerivAt k (k1 x) x) (hk1 : ∀ x ∈ Icc a b, HasDerivAt k1 (k2 x) x)
    (hk2 : ∀ x ∈ Icc a b, k2 x ≤ 0) (ha : 0 ≤ k a) (hb : 0 ≤ k b) :
    ∀ x ∈ Icc a b, 0 ≤ k x := by
  intro x hx
  by_contra hneg
  rw [not_le] at hneg
  have hxa : a < x := lt_of_le_of_ne hx.1 (fun h ↦ by rw [← h] at hneg; linarith)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h ↦ by rw [h] at hneg; linarith)
  have hkc : ContinuousOn k (Icc a b) := fun t ht ↦ (hk t ht).continuousAt.continuousWithinAt
  have hk1c : ContinuousOn k1 (Icc a b) := fun t ht ↦ (hk1 t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k1 hxa (hkc.mono (Icc_subset_Icc le_rfl
    hxb.le)) fun t ht ↦ hk t ⟨ht.1.le, ht.2.le.trans hxb.le⟩
  obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope k k1 hxb (hkc.mono (Icc_subset_Icc hxa.le
    le_rfl)) fun t ht ↦ hk t ⟨hxa.le.trans ht.1.le, ht.2.le⟩
  have hξζ : ξ < ζ := hξ.2.trans hζ.1
  obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope k1 k2 hξζ
    (hk1c.mono (Icc_subset_Icc hξ.1.le (hζ.2.le)))
    fun t ht ↦ hk1 t ⟨hξ.1.le.trans ht.1.le, ht.2.le.trans hζ.2.le⟩
  have h2 := hk2 η ⟨hξ.1.le.trans hη.1.le, hη.2.le.trans hζ.2.le⟩
  have hd1 : k1 ξ < 0 := by
    rw [hξe]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hd2 : 0 < k1 ζ := by
    rw [hζe]; exact div_pos (by linarith) (by linarith)
  have : k1 ζ - k1 ξ ≤ 0 := by
    have h3 : (k1 ζ - k1 ξ) / (ζ - ξ) ≤ 0 := by rw [← hηe]; exact h2
    have := (div_le_iff₀ (sub_pos.2 hξζ)).1 h3
    linarith
  linarith

end QSeries.Analytic
