module

public import MockTheta.N56T288
import Mathlib.Tactic

/-!
# The decaying term in the boundary layer `a = c/X` (the analytic part of v255 Corollary 116)

Notation of v252 §1 and `N53Base.lean`: `0 < a < 1`, `W = W(a)` (`N46.n46_W`), `r₀ = log|W|`
(`N46.n46_r0`), `Vol = N53.n53_Vol`, `κ = X·Vol(a)/(2π)` (`N53.n53_kappa`),
`T_dec = |W|·e^{−2κ}` (`N53.n53_Tdec`), `φ = (1 + √5)/2`, `L = log φ`, `k = 4π/3`.

* `n63_d_r0_le`, `n63_d_r0_ge`: `L − k·a ≤ r₀(a) ≤ L` (`r₀` decreases to the limit `L` at `0⁺`,
  and `|r₀′| = 2π·Im W/|1 + 2W|² ≤ 2π·φ/3 ≤ k`);
* `n63_d_Vol_le`, `n63_d_Vol_ge`: `2πLa − πka² ≤ Vol(a) ≤ 2πLa` (from `Vol′ = 2πr₀`, `Vol(0⁺) = 0`);
* `n63_d_Tdec_layer`: for `C > 0` there is `K` with `|T_dec(c/X, X) − φ^{1−2c}| ≤ K/X` for all
  `0 < c ≤ C` and real `X ≥ 1` with `c < X`;
* `n63_d_Tdec_layer_one`: the other side, `|T_dec(1 − c/X, X) − φ^{−1−2c}| ≤ K/X` (from
  `|W(1 − a)| = |W(a)|⁻¹`, `Vol(1 − a) = Vol(a)`; the proof of v263 Corollary 131).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N63

open MockTheta.N46 MockTheta.N53 MockTheta.N56

/-- `L = log φ`. -/
lemma n63_d_gold : Real.log ((1 + √5) / 2) = Real.log φ := rfl

lemma n63_d_r0_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n46_r0 a ≤ Real.log φ := by
  have hlim := n46_lemmaP342_1b.2.2.2.2.1
  rw [n63_d_gold] at hlim
  have hanti := n46_lemmaP342_1b.2.2.1
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT h0] with s hs
  exact (hanti ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2).le

/-- `|r₀′| ≤ 4π/3`. -/
lemma n63_d_r0_deriv_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -(4 * π / 3) ≤ -(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2 := by
  have hpi := Real.pi_pos
  have h3 := (n46_lemmaP342_1b.1 a).1
  have hs3 : (3 : ℝ) ≤ ‖1 + 2 * n46_W a‖ ^ 2 := by
    have : (√3) ^ 2 ≤ ‖1 + 2 * n46_W a‖ ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by norm_num)] at this
  have him : (n46_W a).im ≤ 2 := by
    have := n56_norm_W_le_gold a
    have hφ : φ < 2 := Real.goldenRatio_lt_two
    have := Complex.im_le_norm (n46_W a)
    linarith
  have himp := (n46_W_im_pos h0 h1).le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma n63_d_r0_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Real.log φ - 4 * π / 3 * a ≤ n46_r0 a := by
  have hlim := n46_lemmaP342_1b.2.2.2.2.1
  rw [n63_d_gold] at hlim
  -- `g(s) = r₀(s) + (4π/3)s` is monotone on `(0, 1)`
  set g : ℝ → ℝ := fun s ↦ n46_r0 s + 4 * π / 3 * s with hg
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt g
      (-(2 * π * (n46_W s).im) / ‖1 + 2 * n46_W s‖ ^ 2 + 4 * π / 3 * 1) s := fun s hs ↦
    (n46_hasDerivAt_r0 hs.1 hs.2).add ((hasDerivAt_id' s).const_mul _)
  have hmono : MonotoneOn g (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro s hs
      exact (hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hd s hs).deriv]
      have := n63_d_r0_deriv_ge hs.1 hs.2
      linarith
  have hglim : Tendsto g (𝓝[>] 0) (𝓝 (Real.log φ + 4 * π / 3 * 0)) := by
    refine hlim.add (Tendsto.const_mul _ ?_)
    exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have : Real.log φ + 4 * π / 3 * 0 ≤ g a := by
    refine le_of_tendsto hglim ?_
    filter_upwards [Ioo_mem_nhdsGT h0] with s hs
    exact hmono ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le
  simp only [hg] at this
  linarith

lemma n63_d_Volc_cont {a : ℝ} (h1 : a < 1) : ContinuousOn n53_vv_Volc (Icc 0 a) :=
  n53_vv_Volc_continuousOn.mono (Icc_subset_Icc le_rfl h1.le)

lemma n63_d_Vol_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Vol a ≤ 2 * π * Real.log φ * a := by
  set h : ℝ → ℝ := fun s ↦ n53_vv_Volc s - 2 * π * Real.log φ * s with hh
  have hd : ∀ s ∈ Ioo 0 a, HasDerivAt h (2 * π * n46_r0 s - 2 * π * Real.log φ * 1) s :=
    fun s hs ↦ (n53_vv_Volc_hasDerivAt ⟨hs.1, hs.2.trans h1⟩).sub
      ((hasDerivAt_id' s).const_mul _)
  have hanti : AntitoneOn h (Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a) ?_ ?_ ?_
    · exact (n63_d_Volc_cont h1).sub (continuousOn_const.mul continuousOn_id)
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      have := n63_d_r0_le hs.1 (hs.2.trans h1)
      have hpi := Real.pi_pos
      nlinarith
  have := hanti ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
  simp only [hh, n53_vv_Volc_zero, n53_vv_Volc_eq ⟨h0, h1⟩] at this
  linarith

lemma n63_d_Vol_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    2 * π * Real.log φ * a - π * (4 * π / 3) * a ^ 2 ≤ n53_Vol a := by
  set h : ℝ → ℝ := fun s ↦ n53_vv_Volc s - 2 * π * Real.log φ * s + π * (4 * π / 3) * s ^ 2
    with hh
  have hmono : MonotoneOn h (Icc 0 a) := by
    have hd : ∀ s ∈ Ioo 0 a, HasDerivAt h (2 * π * n46_r0 s - 2 * π * Real.log φ * 1 +
        π * (4 * π / 3) * (2 * s)) s := by
      intro s hs
      have e := ((n53_vv_Volc_hasDerivAt ⟨hs.1, hs.2.trans h1⟩).sub
        ((hasDerivAt_id' s).const_mul (2 * π * Real.log φ))).add
        (((hasDerivAt_id' s).pow 2).const_mul (π * (4 * π / 3)))
      convert e using 1
      push_cast; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) ?_ ?_ ?_
    · exact ((n63_d_Volc_cont h1).sub (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      have := n63_d_r0_ge hs.1 (hs.2.trans h1)
      have hpi := Real.pi_pos
      nlinarith
  have := hmono ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
  simp only [hh, n53_vv_Volc_zero, n53_vv_Volc_eq ⟨h0, h1⟩] at this
  linarith

/-- `T_dec(c/X, X)` is between `φ^{1−2c}·e^{−kc/X}` and `φ^{1−2c}·e^{kc²/X}`, `k = 4π/3`. -/
lemma n63_d_Tdec_bounds {c X : ℝ} (hc : 0 < c) (hX : 0 < X) (hcX : c < X) :
    φ ^ (1 - 2 * c) * Real.exp (-(4 * π / 3 * c / X)) ≤ n53_Tdec (c / X) X ∧
      n53_Tdec (c / X) X ≤ φ ^ (1 - 2 * c) * Real.exp (4 * π / 3 * c ^ 2 / X) := by
  have hpi := Real.pi_pos
  have ha0 : 0 < c / X := div_pos hc hX
  have ha1 : c / X < 1 := (div_lt_one hX).2 hcX
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hW : ‖n46_W (c / X)‖ = Real.exp (n46_r0 (c / X)) := by
    rw [n46_r0, Real.exp_log (norm_pos_iff.2 (n46_W_ne ha0 ha1))]
  have hpow : φ ^ (1 - 2 * c) = Real.exp (Real.log φ - 2 * (c * Real.log φ)) := by
    rw [Real.rpow_def_of_pos hφ]; ring_nf
  have hk : n53_kappa (c / X) X = X * n53_Vol (c / X) / (2 * π) := rfl
  have hV1 := n63_d_Vol_le ha0 ha1
  have hV2 := n63_d_Vol_ge ha0 ha1
  have hr1 := n63_d_r0_le ha0 ha1
  have hr2 := n63_d_r0_ge ha0 ha1
  have hkap1 : n53_kappa (c / X) X ≤ c * Real.log φ := by
    rw [hk, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hV1 hX.le
    calc X * n53_Vol (c / X) ≤ X * (2 * π * Real.log φ * (c / X)) := this
      _ = c * Real.log φ * (2 * π) := by field_simp
  have hkap2 : c * Real.log φ - 4 * π / 3 * c ^ 2 / X / 2 ≤ n53_kappa (c / X) X := by
    rw [hk, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hV2 hX.le
    calc (c * Real.log φ - 4 * π / 3 * c ^ 2 / X / 2) * (2 * π)
        = X * (2 * π * Real.log φ * (c / X) - π * (4 * π / 3) * (c / X) ^ 2) := by
          field_simp
      _ ≤ X * n53_Vol (c / X) := this
  unfold n53_Tdec
  rw [hW, ← Real.exp_add, hpow, ← Real.exp_add, ← Real.exp_add]
  have hcx : 4 * π / 3 * (c / X) = 4 * π / 3 * c / X := by ring
  constructor
  · apply Real.exp_le_exp.2
    nlinarith
  · apply Real.exp_le_exp.2
    nlinarith

/-- The decaying term in the layer: `|T_dec(c/X, X) − φ^{1−2c}| ≤ K/X`, uniformly in
`0 < c ≤ C` (for real `X ≥ 1`, `c < X`). -/
theorem n63_d_Tdec_layer {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, ∀ c X : ℝ, 0 < c → c ≤ C → 1 ≤ X → c < X →
      |n53_Tdec (c / X) X - φ ^ (1 - 2 * c)| ≤ K / X := by
  have hpi := Real.pi_pos
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  -- `φ^{1−2c} ≤ φ` for `c ≥ 0`
  set k : ℝ := 4 * π / 3
  set E : ℝ := Real.exp (k * C ^ 2)
  refine ⟨φ * (k * C + k * C ^ 2 * E), fun c X hc hcC hX hcX ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨hlo, hhi⟩ := n63_d_Tdec_bounds hc hX0 hcX
  rw [show 4 * π / 3 * c / X = k * c / X from rfl,
    show 4 * π / 3 * c ^ 2 / X = k * c ^ 2 / X from rfl] at *
  have hP : φ ^ (1 - 2 * c) ≤ φ := by
    calc φ ^ (1 - 2 * c) ≤ φ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
      _ = φ := Real.rpow_one φ
  have hP0 : 0 < φ ^ (1 - 2 * c) := Real.rpow_pos_of_pos hφ _
  have hk0 : 0 < k := by positivity
  -- lower deviation: `1 − e^{−y} ≤ y`
  have hl : 1 - Real.exp (-(k * c / X)) ≤ k * C / X := by
    have := Real.add_one_le_exp (-(k * c / X))
    have : k * c / X ≤ k * C / X := by gcongr
    linarith
  -- upper deviation: `e^y − 1 ≤ y·e^y` with `y = kc²/X ≤ kC²`
  have hy0 : 0 ≤ k * c ^ 2 / X := by positivity
  have hyC : k * c ^ 2 / X ≤ k * C ^ 2 := by
    rw [div_le_iff₀ hX0]
    have : c ^ 2 ≤ C ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hX (sq_nonneg C)]
  have hu : Real.exp (k * c ^ 2 / X) - 1 ≤ k * C ^ 2 * E / X := by
    have h1 : Real.exp (k * c ^ 2 / X) - 1 ≤ k * c ^ 2 / X * Real.exp (k * c ^ 2 / X) := by
      have := Real.add_one_le_exp (-(k * c ^ 2 / X))
      have he := Real.exp_pos (k * c ^ 2 / X)
      have hm : Real.exp (-(k * c ^ 2 / X)) * Real.exp (k * c ^ 2 / X) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have h2 : Real.exp (k * c ^ 2 / X) ≤ E := Real.exp_le_exp.2 hyC
    have h3 : k * c ^ 2 / X ≤ k * C ^ 2 / X := by
      have : c ^ 2 ≤ C ^ 2 := by gcongr
      gcongr
    calc Real.exp (k * c ^ 2 / X) - 1 ≤ k * c ^ 2 / X * Real.exp (k * c ^ 2 / X) := h1
      _ ≤ k * C ^ 2 / X * E := by gcongr
      _ = k * C ^ 2 * E / X := by ring
  rw [abs_le]
  have hKX : φ * (k * C + k * C ^ 2 * E) / X = φ * (k * C / X) + φ * (k * C ^ 2 * E / X) := by
    ring
  have hE0 : 0 < E := Real.exp_pos _
  have hA : 0 ≤ k * C / X := by positivity
  have hB : 0 ≤ k * C ^ 2 * E / X := by positivity
  constructor
  · have : φ ^ (1 - 2 * c) * (1 - Real.exp (-(k * c / X))) ≤ φ * (k * C / X) :=
      have hy : -(k * c / X) ≤ 0 := neg_nonpos.2 (by positivity)
      mul_le_mul hP hl (by linarith [Real.exp_le_one_iff.2 hy]) hφ.le
    nlinarith
  · have : φ ^ (1 - 2 * c) * (Real.exp (k * c ^ 2 / X) - 1) ≤ φ * (k * C ^ 2 * E / X) :=
      mul_le_mul hP hu (by linarith [Real.one_le_exp hy0]) hφ.le
    nlinarith

/-- The layer on the other side: `T_dec(1 − c/X, X) = T_dec(c/X, X)/|W(c/X)|²` lies between
`φ^{−1−2c}` and `φ^{−1−2c}·e^{k(c + c²)/X}`, `k = 4π/3`. -/
lemma n63_d_Tdec_bounds_one {c X : ℝ} (hc : 0 < c) (hX : 0 < X) (hcX : c < X) :
    φ ^ (-1 - 2 * c) ≤ n53_Tdec (1 - c / X) X ∧
      n53_Tdec (1 - c / X) X ≤ φ ^ (-1 - 2 * c) * Real.exp (4 * π / 3 * (c + c ^ 2) / X) := by
  have hpi := Real.pi_pos
  have ha0 : 0 < c / X := div_pos hc hX
  have ha1 : c / X < 1 := (div_lt_one hX).2 hcX
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hW : ‖n46_W (1 - c / X)‖ = Real.exp (-n46_r0 (c / X)) := by
    rw [(n46_lemmaP342_1a ha0 ha1).2.2.1, n46_r0, Real.exp_neg,
      Real.exp_log (norm_pos_iff.2 (n46_W_ne ha0 ha1))]
  have hpow : φ ^ (-1 - 2 * c) = Real.exp (-Real.log φ - 2 * (c * Real.log φ)) := by
    rw [Real.rpow_def_of_pos hφ]; ring_nf
  have hk : n53_kappa (1 - c / X) X = X * n53_Vol (c / X) / (2 * π) := by
    rw [n53_kappa, n53_vv_Vol_one_sub ha0 ha1]
  have hV1 := n63_d_Vol_le ha0 ha1
  have hV2 := n63_d_Vol_ge ha0 ha1
  have hr1 := n63_d_r0_le ha0 ha1
  have hr2 := n63_d_r0_ge ha0 ha1
  have hkap1 : n53_kappa (1 - c / X) X ≤ c * Real.log φ := by
    rw [hk, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hV1 hX.le
    calc X * n53_Vol (c / X) ≤ X * (2 * π * Real.log φ * (c / X)) := this
      _ = c * Real.log φ * (2 * π) := by field_simp
  have hkap2 : c * Real.log φ - 4 * π / 3 * c ^ 2 / X / 2 ≤ n53_kappa (1 - c / X) X := by
    rw [hk, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hV2 hX.le
    calc (c * Real.log φ - 4 * π / 3 * c ^ 2 / X / 2) * (2 * π)
        = X * (2 * π * Real.log φ * (c / X) - π * (4 * π / 3) * (c / X) ^ 2) := by
          field_simp
      _ ≤ X * n53_Vol (c / X) := this
  unfold n53_Tdec
  rw [hW, ← Real.exp_add, hpow, ← Real.exp_add]
  have hcx : 4 * π / 3 * (c / X) = 4 * π / 3 * c / X := by ring
  have hc2 : 4 * π / 3 * (c + c ^ 2) / X = 4 * π / 3 * c / X + 4 * π / 3 * c ^ 2 / X := by ring
  constructor
  · apply Real.exp_le_exp.2
    nlinarith
  · apply Real.exp_le_exp.2
    nlinarith

/-- The layer on the other side, `a = 1 − c/X`: `|T_dec(1 − c/X, X) − φ^{−1−2c}| ≤ K/X`,
uniformly in `0 < c ≤ C` (for real `X ≥ 1`, `c < X`). -/
theorem n63_d_Tdec_layer_one {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, ∀ c X : ℝ, 0 < c → c ≤ C → 1 ≤ X → c < X →
      |n53_Tdec (1 - c / X) X - φ ^ (-1 - 2 * c)| ≤ K / X := by
  have hpi := Real.pi_pos
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  set k : ℝ := 4 * π / 3
  set D : ℝ := k * (C + C ^ 2)
  refine ⟨D * Real.exp D, fun c X hc hcC hX hcX ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨hlo, hhi⟩ := n63_d_Tdec_bounds_one hc hX0 hcX
  rw [show 4 * π / 3 * (c + c ^ 2) / X = k * (c + c ^ 2) / X from rfl] at hhi
  have hP : φ ^ (-1 - 2 * c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hφ1.le (by linarith)
  have hP0 : 0 < φ ^ (-1 - 2 * c) := Real.rpow_pos_of_pos hφ _
  have hy0 : 0 ≤ k * (c + c ^ 2) / X := by positivity
  have hyD : k * (c + c ^ 2) / X ≤ D / X := by
    have : c + c ^ 2 ≤ C + C ^ 2 := by nlinarith
    have hk0 : 0 ≤ k := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hk0) hX0.le
  have hDX : D / X ≤ D := div_le_self (by positivity) hX
  have hu : Real.exp (k * (c + c ^ 2) / X) - 1 ≤ D * Real.exp D / X := by
    have h1 : Real.exp (k * (c + c ^ 2) / X) - 1 ≤
        k * (c + c ^ 2) / X * Real.exp (k * (c + c ^ 2) / X) := by
      have := Real.add_one_le_exp (-(k * (c + c ^ 2) / X))
      have he := Real.exp_pos (k * (c + c ^ 2) / X)
      have hm : Real.exp (-(k * (c + c ^ 2) / X)) * Real.exp (k * (c + c ^ 2) / X) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have h2 : Real.exp (k * (c + c ^ 2) / X) ≤ Real.exp D := Real.exp_le_exp.2 (hyD.trans hDX)
    calc _ ≤ k * (c + c ^ 2) / X * Real.exp (k * (c + c ^ 2) / X) := h1
      _ ≤ D / X * Real.exp D := by gcongr
      _ = D * Real.exp D / X := by ring
  rw [abs_le]
  have hE1 : 0 ≤ Real.exp (k * (c + c ^ 2) / X) - 1 := by linarith [Real.one_le_exp hy0]
  have hB : 0 ≤ D * Real.exp D / X := by positivity
  constructor
  · nlinarith
  · have : φ ^ (-1 - 2 * c) * (Real.exp (k * (c + c ^ 2) / X) - 1) ≤ 1 * (D * Real.exp D / X) :=
      mul_le_mul hP hu hE1 zero_le_one
    nlinarith

end MockTheta.N63
