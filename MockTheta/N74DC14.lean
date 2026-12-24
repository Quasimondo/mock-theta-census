module

public import MockTheta.N74DC12
import Mathlib.Tactic

/-!
# v121 Corollary 14 (given Theorem 124) and v115 Corollary 11 (given Observation M22)

Notation of v121 (`MockTheta.N74DG`, `MockTheta.N74DC12`): `x` in the upper half plane,
`t = −2πix`, `p = −e^{πix}` (`n74_d_p`), `S₊ = G(1)`, `S₋ = −G(−1)`, `G′(±1)` (`n74_d_G`,
`n74_d_Gp`), `ε₁ = arctan ½`, `κ = 2^{1/2}3^{−1/4}`, `Cl₂ = Cl₂(π/3)`.

* `n74_d_G_rad`, `n74_d_Gp_rad`: the bounds on the radius `x = iy` in the form of Lemma P101:
  `|G(±1)| ≤ (16/π²)·y^{−2}·exp((π²/6)/|t|)` and `|G′(±1)| ≤ (8/π²)·y^{−2}·exp(2/|t|)`
  (from `n74_d_G_radius`, `n74_d_Gp_radius`);
* `n74_d_not_modGrowth_P101`: a function holomorphic in the upper half plane near `0`, with
  `|f| ≤ C·y^{−B}·e^{K/|t|}` on the radius and `|f| ≥ exp((Cl₂·cos ε₁ − η)/|t|)` eventually on
  the ray `arg x = arctan ½` for every `η > 0`, where `K·sin ε₁ < Cl₂·cos ε₁`, has no modular
  growth (Lemma P101, `n74_d_lemmaP101`);
* `n74_d_thm124`: Theorem 124 of v121 (hypothesis); `n74_d_cor14` (part tag);
* `n74_d_M22law`: the law of Observation M22 (iv), (v) on the rays `0.9 ≤ α < π/2`
  (hypothesis); `n74_d_cor11` (part tag).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-! ### `Cl₂(π/3) > 1` and the ray `arctan ½` -/

lemma n74_d_Cl2_gt : 1.01 ≤ Cl2 (π / 3) := by
  rw [← MockTheta.V210.Vcl_eq]
  refine ge_of_tendsto MockTheta.V210.Vcl_tendsto (eventually_atTop.2 ⟨3, fun M hM ↦ ?_⟩)
  have h2 : ∑ m ∈ Finset.range 3, √3 / 2 * MockTheta.V210.gB m ≤
      ∑ m ∈ Finset.range M, √3 / 2 * MockTheta.V210.gB m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hM) fun m _ _ ↦
      mul_nonneg (by positivity) (MockTheta.V210.gB_nonneg m)
  refine le_trans ?_ h2
  have hs3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, MockTheta.V210.gB]
  norm_num
  nlinarith

lemma n74_d_sqrt54 : √(1 + (1 / 2 : ℝ) ^ 2) = √5 / 2 := by
  rw [show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma n74_d_sin_arctan : Real.sin (Real.arctan (1 / 2)) = 1 / √5 := by
  rw [Real.sin_arctan, n74_d_sqrt54]; field_simp

lemma n74_d_cos_arctan : Real.cos (Real.arctan (1 / 2)) = 2 / √5 := by
  rw [Real.cos_arctan, n74_d_sqrt54]; field_simp

/-! ### The bounds on the radius in the form of Lemma P101 -/

/-- `1 − e^{−u} ≥ u/2` for `0 ≤ u ≤ 1`. -/
lemma n74_d_one_sub_exp_half {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u / 2 ≤ 1 - Real.exp (-u) := by
  have h := n74_d_one_sub_exp_ge h0
  have h2 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    have := Real.add_one_le_exp (-(u / 2)); linarith
  nlinarith

lemma n74_d_p_radius {y : ℝ} : n74_d_p ((y : ℂ) * I) =
    -((Real.exp (-((2 * π * y) / 2)) : ℝ) : ℂ) := by
  rw [n74_d_p]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]; ring

lemma n74_d_rpow_neg_two {y : ℝ} (hy : 0 < y) : y ^ (-(2 : ℝ)) = 1 / y ^ 2 := by
  rw [Real.rpow_neg hy.le, Real.rpow_two, one_div]

/-- `|G(ε)| ≤ (16/π²)·y^{−2}·exp((π²/6)/(2πy))` on the radius `x = iy`, `0 < y ≤ 2/π`. -/
lemma n74_d_G_rad {ε : ℂ} (hε : ‖ε‖ ≤ 1) : ∃ C₁ B₁ r₁ : ℝ, 0 < r₁ ∧ ∀ y : ℝ, 0 < y →
    y ≤ r₁ → ‖n74_d_G ε (n74_d_p ((y : ℂ) * I))‖ ≤
      C₁ * y ^ (-B₁) * Real.exp ((π ^ 2 / 6) / (2 * π * y)) := by
  have hpi := Real.pi_pos
  refine ⟨16 / π ^ 2, 2, 2 / π, by positivity, fun y hy hyr ↦ ?_⟩
  rw [n74_d_p_radius, n74_d_rpow_neg_two hy]
  have h := n74_d_G_radius hε (ρ := 2 * π * y) (by positivity)
  refine h.trans ?_
  rw [show π ^ 2 / 6 / (2 * π * y) = π ^ 2 / (6 * (2 * π * y)) by rw [div_div]]
  have hu : 2 * π * y / 4 ≤ 1 := by
    rw [le_div_iff₀ hpi] at hyr; linarith
  have h1 := n74_d_one_sub_exp_half (u := 2 * π * y / 4) (by positivity) hu
  have h2 : (2 * π * y / 4 / 2) ^ 2 ≤ (1 - Real.exp (-(2 * π * y / 4))) ^ 2 := by gcongr
  have h3 : 0 < 1 - Real.exp (-(2 * π * y / 4)) := by
    have : 0 < 2 * π * y / 4 / 2 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (π ^ 2 / (6 * (2 * π * y))) = 16 / π ^ 2 * (1 / y ^ 2) *
        Real.exp (π ^ 2 / (6 * (2 * π * y))) * (2 * π * y / 4 / 2) ^ 2 := by
        field_simp; ring
    _ ≤ _ := by gcongr

/-- `|G′(ε)| ≤ (8/π²)·y^{−2}·exp(2/(2πy))` on the radius `x = iy`, `0 < y ≤ 1/π`. -/
lemma n74_d_Gp_rad {ε : ℂ} (hε : ‖ε‖ ≤ 1) : ∃ C₁ B₁ r₁ : ℝ, 0 < r₁ ∧ ∀ y : ℝ, 0 < y →
    y ≤ r₁ → ‖n74_d_Gp ε (n74_d_p ((y : ℂ) * I))‖ ≤
      C₁ * y ^ (-B₁) * Real.exp (2 / (2 * π * y)) := by
  have hpi := Real.pi_pos
  refine ⟨8 / π ^ 2, 2, 1 / π, by positivity, fun y hy hyr ↦ ?_⟩
  rw [n74_d_p_radius, n74_d_rpow_neg_two hy]
  have h := n74_d_Gp_radius hε (ρ := 2 * π * y) (by positivity)
  refine h.trans ?_
  have hu : 2 * π * y / 2 ≤ 1 := by
    rw [le_div_iff₀ hpi] at hyr; linarith
  have h1 := n74_d_one_sub_exp_half (u := 2 * π * y / 2) (by positivity) hu
  have h2 : (2 * π * y / 2 / 2) ^ 2 ≤ (1 - Real.exp (-(2 * π * y / 2))) ^ 2 := by gcongr
  have h3 : 0 < 1 - Real.exp (-(2 * π * y / 2)) := by
    have : 0 < 2 * π * y / 2 / 2 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc 2 * Real.exp (2 / (2 * π * y)) = 8 / π ^ 2 * (1 / y ^ 2) *
        Real.exp (2 / (2 * π * y)) * (2 * π * y / 2 / 2) ^ 2 := by
        field_simp; ring
    _ ≤ _ := by gcongr

/-! ### One ray against Lemma P101 -/

/-- A function holomorphic for `Im x > 0` near `0`, bounded by `C·y^{−B}·e^{K/|t|}` on the
radius, with `|f| ≥ exp((Cl₂·cos ε₁ − η)/|t|)` eventually on the ray `arg x = ε₁ = arctan ½` for
every `η > 0`, and `K·sin ε₁ < Cl₂·cos ε₁`, does not have modular growth at the cusp. -/
theorem n74_d_not_modGrowth_P101 {f : ℂ → ℂ} {r₀ K : ℝ} (hr₀ : 0 < r₀)
    (hf : ∀ x : ℂ, 0 < x.im → ‖x‖ < r₀ → DifferentiableAt ℂ f x)
    (hrad : ∃ C₁ B₁ r₁ : ℝ, 0 < r₁ ∧ ∀ y : ℝ, 0 < y → y ≤ r₁ →
      ‖f (y * I)‖ ≤ C₁ * y ^ (-B₁) * Real.exp (K / (2 * π * y)))
    (hK : K * Real.sin (Real.arctan (1 / 2)) < Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)))
    (hlow : ∀ η : ℝ, 0 < η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp ((Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) - η) / (2 * π * ρ)) ≤
        ‖f ((ρ : ℂ) * cexp (Real.arctan (1 / 2) * I))‖) :
    ¬ n74_d_modGrowth f := by
  intro hmg
  have hpi := Real.pi_pos
  set ε₁ := Real.arctan (1 / 2)
  have hε₁ : 0 < ε₁ := Real.arctan_pos.2 (by norm_num)
  set η := (Cl2 (π / 3) * Real.cos ε₁ - K * Real.sin ε₁) / 3
  have hη : 0 < η := by simp only [η]; linarith
  have h1 := n74_d_lemmaP101 hr₀ hf hmg hrad hε₁ n74_d_arctan_lt hη
  have h2 := hlow η hη
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ
  have h3 := Real.exp_le_exp.1 (hρ2.trans hρ1)
  rw [div_le_div_iff_of_pos_right (by positivity)] at h3
  simp only [η] at h3
  linarith

/-! ### Theorem 124 and Corollary 14 -/

/-- `w = ½·e^{−iπ/6}`. -/
def n74_d_w : ℂ := cexp (-(π * I / 6)) / 2

/-- `𝔄_ε = (κ/2)·[1/(1 − εw) − i/(1 + εw)]`, `ε = ±1` (v121: `𝔄_± = (κ/2)·[1/(1 ∓ ½e^{−iπ/6}) −
i/(1 ± ½e^{−iπ/6})]`). -/
def n74_d_A (ε : ℂ) : ℂ := n74_d_κ / 2 * (1 / (1 - ε * n74_d_w) - I / (1 + ε * n74_d_w))

lemma n74_d_w_norm : ‖n74_d_w‖ = 1 / 2 := by
  rw [n74_d_w, norm_div, norm_exp]; simp

/-- `𝔄_± ≠ 0`. -/
lemma n74_d_A_ne {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : n74_d_A ε ≠ 0 := by
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hw : ‖ε * n74_d_w‖ = 1 / 2 := by rw [norm_mul, hεn, n74_d_w_norm, one_mul]
  have h1 : (1 : ℂ) - ε * n74_d_w ≠ 0 := by
    intro h; have := congrArg norm (sub_eq_zero.1 h); rw [norm_one, hw] at this; norm_num at this
  have h2 : (1 : ℂ) + ε * n74_d_w ≠ 0 := by
    intro h; have := congrArg norm (neg_eq_of_add_eq_zero_right h)
    rw [norm_neg, norm_one, hw] at this; norm_num at this
  intro h0
  rw [n74_d_A, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · have := n74_d_κ_pos; have h3 : (n74_d_κ : ℂ) / 2 ≠ 0 := by
      have : (n74_d_κ : ℂ) ≠ 0 := by exact_mod_cast this.ne'
      exact div_ne_zero this two_ne_zero
    exact h3 h0
  · rw [sub_eq_zero, div_eq_div_iff h1 h2, one_mul] at h0
    -- `εw(1 + i) = i − 1`
    have h4 : ε * n74_d_w * (1 + I) = I - 1 := by linear_combination h0
    have h5 := congrArg norm h4
    rw [norm_mul, hw, n74_d_norm_one_add_I, show I - 1 = -(1 - I) by ring, norm_neg,
      n74_d_norm_one_sub_I] at h5
    have : 0 < √2 := by positivity
    linarith

/-- The ray `x = ρ·e^{iε₁}`, `ε₁ = arctan ½`. -/
def n74_d_xr (ρ : ℝ) : ℂ := (ρ : ℂ) * cexp (Real.arctan (1 / 2) * I)

/-- **Theorem 124 of v121** (used as a hypothesis): on the ray `arg x = arctan ½`, for
`ε = ±1`, `G(ε)·exp(i·Cl₂/t) → 𝔄_ε` and `G′(ε)·exp(i·Cl₂/t) → 𝔄_ε` as `x → 0`. -/
def n74_d_thm124 : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    Tendsto (fun ρ : ℝ ↦ n74_d_G ε (n74_d_p (n74_d_xr ρ)) * n74_d_eC (n74_d_xr ρ))
      (𝓝[>] 0) (𝓝 (n74_d_A ε)) ∧
    Tendsto (fun ρ : ℝ ↦ n74_d_Gp ε (n74_d_p (n74_d_xr ρ)) * n74_d_eC (n74_d_xr ρ))
      (𝓝[>] 0) (𝓝 (n74_d_A ε))

lemma n74_d_xr_ne {ρ : ℝ} (hρ : 0 < ρ) : n74_d_xr ρ ≠ 0 := by
  rw [← norm_pos_iff, n74_d_xr, n74_d_ray_norm hρ]; exact hρ

lemma n74_d_eC_xr {ρ : ℝ} (hρ : 0 < ρ) : ‖n74_d_eC (n74_d_xr ρ)‖ =
    Real.exp (-(Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) / (2 * π * ρ))) := by
  have ha : 0 < Real.arctan (1 / 2) := Real.arctan_pos.2 (by norm_num)
  rw [n74_d_eC_norm (n74_d_xr_ne hρ), n74_d_xr, n74_d_ray_norm hρ,
    n74_d_ray_arg hρ (by linarith [Real.pi_pos]) (by linarith [n74_d_arctan_lt, Real.pi_pos])]

/-- From `g·exp(i·Cl₂/t) → A ≠ 0` on the ray: `|g| ≥ exp((Cl₂·cos ε₁ − η)/|t|)` eventually. -/
lemma n74_d_low_of_tendsto {g : ℝ → ℂ} {A : ℂ} (hA : A ≠ 0)
    (hT : Tendsto (fun ρ : ℝ ↦ g ρ * n74_d_eC (n74_d_xr ρ)) (𝓝[>] 0) (𝓝 A)) (η : ℝ)
    (hη : 0 < η) : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp ((Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) - η) / (2 * π * ρ)) ≤ ‖g ρ‖ := by
  have hpi := Real.pi_pos
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hA
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ‖A‖ / 2 < ‖g ρ * n74_d_eC (n74_d_xr ρ)‖ :=
    (continuous_norm.tendsto A).comp hT |>.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < η / (2 * π * (2 / ‖A‖)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with ρ hρ1 hρ2 hρ0
  have hρ0 : 0 < ρ := hρ0
  rw [norm_mul, n74_d_eC_xr hρ0] at hρ1
  set a := Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2))
  have hbig : 2 / ‖A‖ ≤ η / (2 * π * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hρ2
    nlinarith
  have h3 : 2 / ‖A‖ ≤ Real.exp (η / (2 * π * ρ)) :=
    hbig.trans ((Real.add_one_le_exp _).trans' (by linarith))
  have h4 : Real.exp ((a - η) / (2 * π * ρ)) * Real.exp (η / (2 * π * ρ)) =
      Real.exp (a / (2 * π * ρ)) := by rw [← Real.exp_add]; congr 1; field_simp; ring
  have h5 : Real.exp (-(a / (2 * π * ρ))) * Real.exp (a / (2 * π * ρ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hg0 := norm_nonneg (g ρ)
  have he : 0 < Real.exp ((a - η) / (2 * π * ρ)) := Real.exp_pos _
  -- `|g|·e^{−a/|t|} > |A|/2`, so `|g| > (|A|/2)·e^{a/|t|} ≥ e^{(a − η)/|t|}`
  have h6 : ‖A‖ / 2 * Real.exp (a / (2 * π * ρ)) < ‖g ρ‖ := by
    have := mul_lt_mul_of_pos_right hρ1 (Real.exp_pos (a / (2 * π * ρ)))
    rwa [mul_assoc ‖g ρ‖, h5, mul_one] at this
  have h7 : Real.exp ((a - η) / (2 * π * ρ)) ≤ ‖A‖ / 2 * Real.exp (a / (2 * π * ρ)) := by
    rw [← h4]
    have : 1 ≤ ‖A‖ / 2 * Real.exp (η / (2 * π * ρ)) := by
      rw [div_le_iff₀ hA0] at h3; linarith
    nlinarith
  linarith

lemma n74_d_KG : π ^ 2 / 6 * Real.sin (Real.arctan (1 / 2)) <
    Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) := by
  rw [n74_d_sin_arctan, n74_d_cos_arctan]
  have h5 : 0 < √5 := by positivity
  have hpi := Real.pi_lt_d2
  have hCl := n74_d_Cl2_gt
  have hp2 : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
  rw [show π ^ 2 / 6 * (1 / √5) = (π ^ 2 / 6) / √5 by ring,
    show Cl2 (π / 3) * (2 / √5) = (2 * Cl2 (π / 3)) / √5 by ring]
  exact div_lt_div_of_pos_right (by linarith) h5

lemma n74_d_KGp : 2 * Real.sin (Real.arctan (1 / 2)) <
    Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) := by
  rw [n74_d_sin_arctan, n74_d_cos_arctan]
  have h5 : 0 < √5 := by positivity
  have hCl := n74_d_Cl2_gt
  rw [show 2 * (1 / √5) = 2 / √5 by ring,
    show Cl2 (π / 3) * (2 / √5) = (2 * Cl2 (π / 3)) / √5 by ring]
  exact div_lt_div_of_pos_right (by linarith) h5

lemma n74_d_diff_G {ε : ℂ} (hε : ‖ε‖ ≤ 1) : (∀ x : ℂ, 0 < x.im → ‖x‖ < 1 →
    DifferentiableAt ℂ (fun x ↦ n74_d_G ε (n74_d_p x)) x) ∧
    (∀ x : ℂ, 0 < x.im → ‖x‖ < 1 → DifferentiableAt ℂ (fun x ↦ n74_d_Gp ε (n74_d_p x)) x) :=
  ⟨fun _ hx _ ↦ (n74_d_G_comp_diff hε hx).1, fun _ hx _ ↦ (n74_d_G_comp_diff hε hx).2⟩

lemma n74_d_eps_norm {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : ‖ε‖ ≤ 1 := by
  rcases hε with rfl | rfl <;> simp

/-- The four functions of Corollary 14 lack modular growth, given lower bounds on the ray. -/
lemma n74_d_four {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hG : ∀ η : ℝ, 0 < η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp ((Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) - η) / (2 * π * ρ)) ≤
        ‖n74_d_G ε (n74_d_p (n74_d_xr ρ))‖)
    (hGp : ∀ η : ℝ, 0 < η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp ((Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) - η) / (2 * π * ρ)) ≤
        ‖n74_d_Gp ε (n74_d_p (n74_d_xr ρ))‖) :
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G ε (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ -n74_d_G ε (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp ε (n74_d_p x)) := by
  have hεn := n74_d_eps_norm hε
  obtain ⟨hd1, hd2⟩ := n74_d_diff_G hεn
  refine ⟨n74_d_not_modGrowth_P101 one_pos hd1 (n74_d_G_rad hεn) n74_d_KG hG, ?_,
    n74_d_not_modGrowth_P101 one_pos hd2 (n74_d_Gp_rad hεn) n74_d_KGp hGp⟩
  refine n74_d_not_modGrowth_P101 one_pos (fun x hx h1 ↦ (hd1 x hx h1).neg) ?_ n74_d_KG
    (fun η hη ↦ (hG η hη).mono fun ρ h ↦ by rwa [norm_neg])
  obtain ⟨C₁, B₁, r₁, hr₁, h⟩ := n74_d_G_rad hεn
  exact ⟨C₁, B₁, r₁, hr₁, fun y hy hyr ↦ by rw [norm_neg]; exact h y hy hyr⟩

/-- **v121 Corollary 14, given Theorem 124.** The functions `S₊ = G(1)`, `S₋ = −G(−1)`,
`G′(1)`, `G′(−1)` of `p` on the unit disc do not have modular growth at the cusp `p = −1`.

Scope: `p = −e^{πix}`, modular growth in the variable `x` is `n74_d_modGrowth` (v121 §2);
Theorem 124 is the hypothesis `n74_d_thm124` (on the ray `arg x = arctan ½`, `G(±1)` and
`G′(±1)` times `exp(i·Cl₂/t)` tend to `𝔄_± ≠ 0`). Lemma P101 is `n74_d_lemmaP101`. On the
radius the proof uses `|G′(±1)| ≤ C·y^{−2}·e^{2/|t|}` (`n74_d_Gp_radius`) in place of the exponent
`11π²/60` of Lemma P102 (iii); this suffices because `2·sin ε₁ = 0.894… < Cl₂·cos ε₁ = 0.9077…`
(`Cl₂(π/3) ≥ 1.01`). Not formalised: the conclusion about the classes of functions, which needs
the Lemma of v28.
[formalises: v121 Corollary 14 (the growth statement, given Theorem 124)] -/
theorem n74_d_cor14 (h : n74_d_thm124) :
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ -n74_d_G (-1) (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) := by
  have key : ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      ¬ n74_d_modGrowth (fun x ↦ n74_d_G ε (n74_d_p x)) ∧
      ¬ n74_d_modGrowth (fun x ↦ -n74_d_G ε (n74_d_p x)) ∧
      ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp ε (n74_d_p x)) := fun ε hε ↦
    n74_d_four hε (n74_d_low_of_tendsto (n74_d_A_ne hε) (h ε hε).1)
      (n74_d_low_of_tendsto (n74_d_A_ne hε) (h ε hε).2)
  exact ⟨(key 1 (Or.inl rfl)).1, (key (-1) (Or.inr rfl)).2.1, (key 1 (Or.inl rfl)).2.2,
    (key (-1) (Or.inr rfl)).2.2⟩

/-! ### Corollary 11 of v115 -/

/-- **The law of Observation M22 (iv), (v) of v115** (used as a hypothesis), on the rays
`0.9 ≤ α < π/2`: at `p = −e^{−t′}`, `t′ = |t′|·e^{−iα}` (`t′ = t/2 = −πix`, `α = π/2 − arg x`),
`|t′|·log|F| → (Cl₂/2)·sin α` for `F = G′(1), G′(−1), G(1), G(−1)`. In the variable `x`:
for `0 < ε ≤ π/2 − 0.9`, `π·ρ·log|F(ρe^{iε})| → (Cl₂/2)·cos ε` as `ρ → 0⁺`. -/
def n74_d_M22law : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ π / 2 - 0.9 → ∀ e : ℂ, (e = 1 ∨ e = -1) →
    Tendsto (fun ρ : ℝ ↦ π * ρ * Real.log ‖n74_d_G e (n74_d_p ((ρ : ℂ) * cexp (ε * I)))‖)
      (𝓝[>] 0) (𝓝 (Cl2 (π / 3) / 2 * Real.cos ε)) ∧
    Tendsto (fun ρ : ℝ ↦ π * ρ * Real.log ‖n74_d_Gp e (n74_d_p ((ρ : ℂ) * cexp (ε * I)))‖)
      (𝓝[>] 0) (𝓝 (Cl2 (π / 3) / 2 * Real.cos ε))

lemma n74_d_arctan_le_M22 : Real.arctan (1 / 2) ≤ π / 2 - 0.9 := by
  have h1 : Real.arctan (1 / 2) < 1 / 2 := by
    have := Real.arctan_lt_self (x := 1 / 2) (by norm_num); exact this
  have := Real.pi_gt_d2
  linarith

/-- From `πρ·log|g| → (Cl₂/2)·cos ε₁`: `|g| ≥ exp((Cl₂·cos ε₁ − η)/(2πρ))` eventually. -/
lemma n74_d_low_of_log {g : ℝ → ℂ}
    (hT : Tendsto (fun ρ : ℝ ↦ π * ρ * Real.log ‖g ρ‖) (𝓝[>] 0)
      (𝓝 (Cl2 (π / 3) / 2 * Real.cos (Real.arctan (1 / 2))))) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp ((Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) - η) / (2 * π * ρ)) ≤ ‖g ρ‖ := by
  have hpi := Real.pi_pos
  set a := Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2))
  have ha : 0 < a := by
    have := n74_d_Cl2_ge; have := Real.cos_arctan_pos (1 / 2); positivity
  set η' := min η (a / 2)
  have hη' : 0 < η' := lt_min hη (half_pos ha)
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), a / 2 - η' / 2 < π * ρ * Real.log ‖g ρ‖ :=
    hT.eventually (lt_mem_nhds (by simp only [a]; linarith))
  filter_upwards [h1, self_mem_nhdsWithin] with ρ hρ hρ0
  have hρ0 : 0 < ρ := hρ0
  have h2 : (a - η') / (2 * π * ρ) < Real.log ‖g ρ‖ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h3 : 0 < (a - η') / (2 * π * ρ) := by
    have : η' ≤ a / 2 := min_le_right _ _
    have : 0 < a - η' := by linarith
    positivity
  have hg : 0 < ‖g ρ‖ := by
    by_contra hc
    have : ‖g ρ‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this, Real.log_zero] at h2; linarith
  have h4 : Real.exp ((a - η') / (2 * π * ρ)) ≤ ‖g ρ‖ := by
    rw [← Real.exp_log hg]; exact Real.exp_le_exp.2 h2.le
  refine le_trans (Real.exp_le_exp.2 ?_) h4
  gcongr
  exact min_le_left _ _

/-- **v115 Corollary 11, given the law of Observation M22.** If the law of Observation M22
(iv), (v) holds on the rays `0.9 ≤ α < π/2`, then none of `G(1)`, `G(−1)`, `G′(1)`, `G′(−1)`
(as functions of `x`, `p = −e^{πix}` the nome) has modular growth at the cusp `p = −1`.

Scope: the law is the hypothesis `n74_d_M22law` (only the rays `0 < arg x ≤ π/2 − 0.9` are
used, and only the ray `arg x = arctan ½` in the proof); the derivation goes through Lemma P101
(`n74_d_not_modGrowth_P101`) as in Corollary 14 of v121, in place of the Lemma of v28 on rays
close to the real axis. Not formalised: the conclusion about the classes of functions (weakly
holomorphic modular forms, mock modular forms, false or partial theta functions, Hecke-type
double sums, Appell–Lerch sums), which needs the Lemma of v28.
[formalises: v115 Corollary 11 (the growth statement, given Observation M22)] -/
theorem n74_d_cor11 (h : n74_d_M22law) :
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G (-1) (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) := by
  have hε₁ : 0 < Real.arctan (1 / 2) := Real.arctan_pos.2 (by norm_num)
  have key : ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      ¬ n74_d_modGrowth (fun x ↦ n74_d_G ε (n74_d_p x)) ∧
      ¬ n74_d_modGrowth (fun x ↦ -n74_d_G ε (n74_d_p x)) ∧
      ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp ε (n74_d_p x)) := fun ε hε ↦
    n74_d_four hε (n74_d_low_of_log (h _ hε₁ n74_d_arctan_le_M22 ε hε).1)
      (n74_d_low_of_log (h _ hε₁ n74_d_arctan_le_M22 ε hε).2)
  exact ⟨(key 1 (Or.inl rfl)).1, (key (-1) (Or.inr rfl)).1, (key 1 (Or.inl rfl)).2.2,
    (key (-1) (Or.inr rfl)).2.2⟩

end MockTheta.N74
