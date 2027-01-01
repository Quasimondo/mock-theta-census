module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# A Vitali-type limit theorem for bounded holomorphic functions

`n77_g9_vitali`: let `f_j` and `g` be holomorphic and bounded by `M` on `|y| < R`, and suppose that
for every `x` in a real interval `(a, b)` with `0 ≤ a < b < R` there are points `y_j → x` with
`f_j(y_j) − g(y_j) → 0`. Then `f_j(0) → g(0)`.

Proof: the Taylor coefficients of `h_j = f_j − g` at `0` on the circle of radius `R₁ ∈ (b, R)` are
bounded by `2M R₁^{−s}` (`norm_cauchyPowerSeries_le`); every subsequence has a further subsequence
along which the coefficient sequences converge in `ℕ → ℂ` (a product of closed balls is compact);
the limit power series `H` vanishes on `(a, b)` (Tannery's theorem and the Lipschitz bound from the
coefficient bound), hence everywhere (isolated zeros), so `h_j(0) → H(0) = 0`.
-/

@[expose] public section

open Filter Topology Metric Complex
open scoped NNReal Real

noncomputable section

namespace MockTheta.N77

/-- `‖yˢ − xˢ‖ ≤ s rˢ⁻¹ ‖y − x‖` for `‖x‖, ‖y‖ ≤ r`. -/
lemma n77_g9_pow_sub_pow_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (s : ℕ) :
    ‖y ^ s - x ^ s‖ ≤ s * r ^ (s - 1) * ‖y - x‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  rw [← (Commute.all y x).geom_sum₂_mul, norm_mul, mul_comm (s : ℝ)]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range s, ‖y ^ i * x ^ (s - 1 - i)‖
      ≤ ∑ i ∈ Finset.range s, r ^ (s - 1) := Finset.sum_le_sum fun i hi ↦ by
        have hi' : i ≤ s - 1 := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖y‖ ^ i * ‖x‖ ^ (s - 1 - i) ≤ r ^ i * r ^ (s - 1 - i) := by gcongr
          _ = r ^ (s - 1) := by rw [← pow_add]; congr 1; omega
    _ = _ := by simp; ring

/-- Cauchy's coefficient bound: `‖coeff_s‖ ≤ B R₁^{−s}` if `‖h‖ ≤ B` on `‖y‖ < R`, `R₁ < R`. -/
lemma n77_g9_coef_bound {h : ℂ → ℂ} {R B : ℝ} {R₁ : ℝ≥0} (hR₁0 : (0 : ℝ) < R₁) (hR₁R : (R₁ : ℝ) < R)
    (hb : ∀ y ∈ ball (0 : ℂ) R, ‖h y‖ ≤ B) (s : ℕ) :
    ‖(cauchyPowerSeries h 0 R₁).coeff s‖ ≤ B * (R₁ : ℝ)⁻¹ ^ s := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le _ _ _ s).trans ?_
  rw [abs_of_pos hR₁0]
  have hint : ∫ θ : ℝ in (0 : ℝ)..2 * π, ‖h (circleMap 0 R₁ θ)‖ ≤ B * (2 * π) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ ↦ ‖h (circleMap 0 R₁ θ)‖) (a := 0) (b := 2 * π) (C := B)
      fun θ _ ↦ by
        rw [norm_norm]
        refine hb _ ?_
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hR₁0]; exact hR₁R
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at this
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ this)
  have hB : 0 ≤ B := by
    have := hb 0 (mem_ball_self (hR₁0.trans hR₁R)); exact (norm_nonneg _).trans this
  calc (2 * π)⁻¹ * (∫ θ : ℝ in (0 : ℝ)..2 * π, ‖h (circleMap 0 R₁ θ)‖) * (R₁ : ℝ)⁻¹ ^ s
      ≤ (2 * π)⁻¹ * (B * (2 * π)) * (R₁ : ℝ)⁻¹ ^ s := by gcongr
    _ = B * (R₁ : ℝ)⁻¹ ^ s := by field_simp

/-- The Taylor series of `h` on `‖y‖ < R₁`. -/
lemma n77_g9_coef_series {h : ℂ → ℂ} {R₁ : ℝ≥0} (hR₁0 : (0 : ℝ) < R₁)
    (hd : DifferentiableOn ℂ h (closedBall 0 R₁)) {y : ℂ} (hy : ‖y‖ < R₁) :
    HasSum (fun s ↦ (cauchyPowerSeries h 0 R₁).coeff s * y ^ s) (h y) := by
  have hps := hd.hasFPowerSeriesOnBall (by exact_mod_cast hR₁0)
  have := hps.hasSum (y := y) (by rw [mem_eball, edist_zero_right]; exact_mod_cast hy)
  rw [zero_add] at this
  refine this.congr_fun fun s ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

lemma n77_g9_geom_sum {r R₁ : ℝ} (hr0 : 0 ≤ r) (hR₁0 : 0 < R₁) (hr : r < R₁) (C : ℝ) :
    Summable fun s : ℕ ↦ C * (s * (r / R₁) ^ (s - 1)) := by
  set x := r / R₁ with hxdef
  have hx0 : 0 ≤ x := div_nonneg hr0 hR₁0.le
  have hx1 : x < 1 := (div_lt_one hR₁0).mpr hr
  have hx : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0]; exact hx1
  have h1 : Summable fun s : ℕ ↦ ((s : ℝ) ^ 1 * x ^ s) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hx
  have h2 : Summable fun s : ℕ ↦ (((s + 1 : ℕ) : ℝ) * x ^ (s + 1 - 1)) := by
    refine (h1.add (summable_geometric_of_lt_one hx0 hx1)).congr fun s ↦ ?_
    rw [Nat.add_sub_cancel, Nat.cast_succ, pow_one]; ring
  exact ((summable_nat_add_iff 1).mp h2).mul_left C

/-- Lipschitz bound for a power series with coefficients `‖c_s‖ ≤ B R₁^{−s}` on `‖y‖ ≤ b < R₁`. -/
lemma n77_g9_lip {c : ℕ → ℂ} {B b R₁ : ℝ} (hb0 : 0 ≤ b) (hbR : b < R₁)
    (hcb : ∀ s, ‖c s‖ ≤ B * R₁⁻¹ ^ s) {x y : ℂ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b)
    {Hx Hy : ℂ} (hHx : HasSum (fun s ↦ c s * x ^ s) Hx) (hHy : HasSum (fun s ↦ c s * y ^ s) Hy) :
    ‖Hy - Hx‖ ≤ (∑' s : ℕ, B * R₁⁻¹ * (s * (b / R₁) ^ (s - 1))) * ‖y - x‖ := by
  have hR₁0 : 0 < R₁ := hb0.trans_lt hbR
  have hd := hHy.sub hHx
  rw [← hd.tsum_eq, ← tsum_mul_right]
  have hbd : ∀ s : ℕ, ‖c s * y ^ s - c s * x ^ s‖ ≤
      B * R₁⁻¹ * (s * (b / R₁) ^ (s - 1)) * ‖y - x‖ := fun s ↦ by
    rw [← mul_sub, norm_mul]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    calc ‖c s‖ * ‖y ^ s - x ^ s‖ ≤ B * R₁⁻¹ ^ s * (s * b ^ (s - 1) * ‖y - x‖) := by
          gcongr
          · exact (norm_nonneg _).trans (hcb s)
          · exact hcb s
          · exact n77_g9_pow_sub_pow_le hx hy s
      _ = B * R₁⁻¹ * (s * (b / R₁) ^ (s - 1)) * ‖y - x‖ := by
          rw [div_pow, div_eq_mul_inv _ (R₁ ^ (s - 1)), ← inv_pow]
          have : R₁⁻¹ ^ s = R₁⁻¹ * R₁⁻¹ ^ (s - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
  have hsum := (n77_g9_geom_sum hb0 hR₁0 hbR (B * R₁⁻¹)).mul_right ‖y - x‖
  have hs' : Summable fun s : ℕ ↦ B * R₁⁻¹ * (s * (b / R₁) ^ (s - 1)) * ‖y - x‖ :=
    hsum.congr fun s ↦ by ring
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hs')).trans
    (Summable.tsum_le_tsum hbd (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hs') hs')

/-- A power series with `‖γ_s‖ ≤ B R₁^{−s}` vanishing on `(a, b)`, `0 ≤ a < b < R₁`, has
`γ₀ = 0`. -/
lemma n77_g9_series_zero {γ : ℕ → ℂ} {B a b R₁ : ℝ} (hab : a < b) (ha : 0 ≤ a) (hbR : b < R₁)
    (hγb : ∀ s, ‖γ s‖ ≤ B * R₁⁻¹ ^ s)
    (hzero : ∀ x ∈ Set.Ioo a b, ∑' s, γ s * ((x : ℂ)) ^ s = 0) : γ 0 = 0 := by
  have hR₁0 : 0 < R₁ := (ha.trans_lt hab).trans hbR
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hγb 0); simpa using this
  set R₂ : ℝ≥0 := ⟨R₁, hR₁0.le⟩ with hR₂
  set P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ γ with hP
  have hPsum : ∀ y, P.sum y = ∑' s, γ s * y ^ s := fun y ↦ by
    simp only [FormalMultilinearSeries.sum, hP, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have hPrad : (R₂ : ENNReal) ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr' : (r : ℝ) < R₁ := by exact_mod_cast hr
    refine P.le_radius_of_bound B fun s ↦ ?_
    have hPs : ‖P s‖ ≤ ‖γ s‖ := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp [hP, FormalMultilinearSeries.ofScalars, norm_smul]
      · exact FormalMultilinearSeries.ofScalars_norm_le ℂ γ s hs
    calc ‖P s‖ * (r : ℝ) ^ s ≤ B * R₁⁻¹ ^ s * (r : ℝ) ^ s := by
          gcongr; exact hPs.trans (hγb s)
      _ = B * ((r : ℝ) / R₁) ^ s := by rw [div_pow, inv_pow]; ring
      _ ≤ B * 1 := by
          gcongr
          exact pow_le_one₀ (div_nonneg r.2 hR₁0.le) ((div_le_one hR₁0).mpr hr'.le)
      _ = B := mul_one _
  have hPan : AnalyticOnNhd ℂ P.sum (ball 0 R₁) := by
    have hpos : 0 < P.radius := lt_of_lt_of_le (by exact_mod_cast hR₁0) hPrad
    have := P.hasFPowerSeriesOnBall hpos
    intro y hy
    refine this.analyticAt_of_mem ?_
    rw [mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hPrad
    have : ‖y‖ < R₁ := mem_ball_zero_iff.mp hy
    exact_mod_cast this
  set z₀ : ℂ := (((a + b) / 2 : ℝ) : ℂ) with hz₀
  have hz₀b : z₀ ∈ ball (0 : ℂ) R₁ := by
    rw [mem_ball_zero_iff, hz₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, P.sum z = 0 := by
    set u : ℕ → ℂ := fun n ↦ ((((a + b) / 2 + (b - a) / (4 * (n + 1))) : ℝ) : ℂ) with hu
    have hpos : ∀ n : ℕ, 0 < (b - a) / (4 * ((n : ℝ) + 1)) := fun n ↦ by
      apply div_pos (by linarith); positivity
    have hut : Tendsto u atTop (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · rw [hz₀]
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have : Tendsto (fun n : ℕ ↦ (b - a) / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact Tendsto.const_mul_atTop (by norm_num)
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hu, hz₀]
        intro h0
        have h0' := Complex.ofReal_injective h0
        linarith [hpos n]
    refine hut.frequently (Frequently.of_forall fun n ↦ ?_)
    rw [hPsum]
    refine hzero _ ⟨by linarith [hpos n], ?_⟩
    have : (b - a) / (4 * ((n : ℝ) + 1)) ≤ (b - a) / 4 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    linarith
  have h0 := hPan.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 R₁).isPreconnected hz₀b hfreq (mem_ball_self hR₁0)
  rw [hPsum, tsum_eq_single 0 fun s hs ↦ by simp [zero_pow hs]] at h0
  simpa using h0

/-- **Vitali-type limit theorem.** -/
theorem n77_g9_vitali {R M : ℝ} (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ j, DifferentiableOn ℂ (f j) (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hfb : ∀ j, ∀ y ∈ ball (0 : ℂ) R, ‖f j y‖ ≤ M) (hgb : ∀ y ∈ ball (0 : ℂ) R, ‖g y‖ ≤ M)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hbR : b < R)
    (hpt : ∀ x ∈ Set.Ioo a b, ∃ yj : ℕ → ℂ, Tendsto yj atTop (𝓝 (x : ℂ)) ∧
      Tendsto (fun j ↦ f j (yj j) - g (yj j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ f j 0) atTop (𝓝 (g 0)) := by
  set h : ℕ → ℂ → ℂ := fun j y ↦ f j y - g y with hh
  have hb0 : 0 < b := ha.trans_lt hab
  set R₁ : ℝ≥0 := ⟨(b + R) / 2, by linarith⟩ with hR₁
  have hR₁v : (R₁ : ℝ) = (b + R) / 2 := rfl
  have hR₁b : b < R₁ := by rw [hR₁v]; linarith
  have hR₁R : (R₁ : ℝ) < R := by rw [hR₁v]; linarith
  have hR₁0 : (0 : ℝ) < R₁ := hb0.trans hR₁b
  have hhd : ∀ j, DifferentiableOn ℂ (h j) (closedBall 0 R₁) := fun j ↦
    ((hf j).sub hg).mono (closedBall_subset_ball hR₁R)
  have hhb : ∀ j, ∀ y ∈ ball (0 : ℂ) R, ‖h j y‖ ≤ 2 * M := fun j y hy ↦ by
    simp only [hh]; refine (norm_sub_le _ _).trans ?_; linarith [hfb j y hy, hgb y hy]
  set c : ℕ → ℕ → ℂ := fun j s ↦ (cauchyPowerSeries (h j) 0 R₁).coeff s with hc
  have hcb : ∀ j s, ‖c j s‖ ≤ 2 * M * (R₁ : ℝ)⁻¹ ^ s := fun j s ↦
    n77_g9_coef_bound hR₁0 hR₁R (hhb j) s
  have hser : ∀ j, ∀ y : ℂ, ‖y‖ < R₁ → HasSum (fun s ↦ c j s * y ^ s) (h j y) := fun j y hy ↦
    n77_g9_coef_series hR₁0 (hhd j) hy
  have hh0 : ∀ j, h j 0 = c j 0 := fun j ↦ by
    have := (hser j 0 (by simpa using hR₁0)).tsum_eq
    rw [← this, tsum_eq_single 0 fun s hs ↦ by simp [zero_pow hs]]
    simp
  have hcK : ∀ j, c j ∈ Set.univ.pi fun s ↦ closedBall (0 : ℂ) (2 * M * (R₁ : ℝ)⁻¹ ^ s) :=
    fun j ↦ Set.mem_univ_pi.mpr fun s ↦ mem_closedBall_zero_iff.mpr (hcb j s)
  have hK : IsCompact (Set.univ.pi fun s ↦ closedBall (0 : ℂ) (2 * M * (R₁ : ℝ)⁻¹ ^ s)) :=
    isCompact_univ_pi fun s ↦ isCompact_closedBall _ _
  have key : Tendsto (fun j ↦ h j 0) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨γ, hγK, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n ↦ hcK (ns n)
    have hJt : Tendsto (fun n ↦ ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
    have hcoord : ∀ s, Tendsto (fun n ↦ c (ns (φ n)) s) atTop (𝓝 (γ s)) := fun s ↦
      ((continuous_apply s).tendsto γ).comp hlim
    have hγb : ∀ s, ‖γ s‖ ≤ 2 * M * (R₁ : ℝ)⁻¹ ^ s := fun s ↦
      mem_closedBall_zero_iff.mp ((Set.mem_univ_pi.mp hγK) s)
    have hconv : ∀ x : ℂ, ‖x‖ < R₁ →
        Tendsto (fun n ↦ h (ns (φ n)) x) atTop (𝓝 (∑' s, γ s * x ^ s)) := fun x hx ↦ by
      have he : ∀ n, h (ns (φ n)) x = ∑' s, c (ns (φ n)) s * x ^ s := fun n ↦
        (hser _ x hx).tsum_eq.symm
      simp_rw [he]
      have hg := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg x) hR₁0.le)
        ((div_lt_one hR₁0).mpr hx)).mul_left (2 * M)
      refine tendsto_tsum_of_dominated_convergence hg
        (fun s ↦ (hcoord s).mul_const _) (Eventually.of_forall fun n s ↦ ?_)
      rw [norm_mul, norm_pow, div_pow, div_eq_mul_inv _ ((R₁ : ℝ) ^ s), ← inv_pow]
      calc ‖c (ns (φ n)) s‖ * ‖x‖ ^ s ≤ 2 * M * (R₁ : ℝ)⁻¹ ^ s * ‖x‖ ^ s := by
            gcongr; exact hcb _ s
        _ = _ := by ring
    set L := ∑' s : ℕ, 2 * M * (R₁ : ℝ)⁻¹ * (s * (b / R₁) ^ (s - 1)) with hL
    have hzero : ∀ x ∈ Set.Ioo a b, ∑' s, γ s * ((x : ℂ)) ^ s = 0 := fun x hx ↦ by
      obtain ⟨yj, hyj, hfy⟩ := hpt x hx
      have hxn : ‖(x : ℂ)‖ < b := by
        rw [Complex.norm_real, Real.norm_of_nonneg (ha.trans hx.1.le)]; exact hx.2
      have hyJ : Tendsto (fun n ↦ yj (ns (φ n))) atTop (𝓝 (x : ℂ)) := hyj.comp hJt
      have hev : ∀ᶠ n in atTop, ‖yj (ns (φ n))‖ ≤ b := by
        have : ∀ᶠ y in 𝓝 (x : ℂ), ‖y‖ < b := (continuous_norm.tendsto _).eventually
          (gt_mem_nhds hxn)
        exact (hyJ.eventually this).mono fun n hn ↦ hn.le
      have h1 : Tendsto (fun n ↦ h (ns (φ n)) (yj (ns (φ n)))) atTop (𝓝 0) := hfy.comp hJt
      have h2 : Tendsto (fun n ↦ h (ns (φ n)) (yj (ns (φ n))) - h (ns (φ n)) x) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          simpa using ((continuous_norm.tendsto _).comp
            (hyJ.sub_const (x : ℂ))).const_mul L)
        filter_upwards [hev] with n hn
        exact n77_g9_lip hb0.le hR₁b (hcb (ns (φ n))) hxn.le hn
          (hser _ x (hxn.trans hR₁b)) (hser _ _ (hn.trans_lt hR₁b))
      have h3 := hconv x (hxn.trans hR₁b)
      have := (h1.sub h2).congr fun n ↦ (by ring : h (ns (φ n)) (yj (ns (φ n))) -
        (h (ns (φ n)) (yj (ns (φ n))) - h (ns (φ n)) x) = h (ns (φ n)) x)
      rw [sub_zero] at this
      exact tendsto_nhds_unique h3 this
    have hγ0 := n77_g9_series_zero hab ha hR₁b hγb hzero
    refine ⟨φ, ?_⟩
    simp_rw [hh0]
    rw [← hγ0]
    exact hcoord 0
  have := key.add_const (g 0)
  simp only [zero_add, hh, sub_add_cancel] at this
  exact this

end MockTheta.N77
