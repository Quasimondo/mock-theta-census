module

public import QSeries.AppellLerch.Theta
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

/-!
# Holomorphic functions with a theta-type functional equation of negative degree vanish

For `0 < ‖Q‖ < 1`, `n ≥ 1` and `κ ∈ ℂ`: a holomorphic function `D` on `ℂ ∖ {0}` with
`D(Qx) = κ·xⁿ·D(x)` is identically zero (`eq_zero_of_mul_pow_dilation`).

Proof: for `κ ≠ 0` choose `β` with `βⁿ = κ⁻¹` and `α = −β⁻¹`; then `E(x) = D(x)·j(αx; Q)ⁿ`
satisfies `E(Qx) = E(x)` (`jTheta_mul_q`), so `E` is constant (`eq_of_mul_periodic`), and it
vanishes at `x = α⁻¹`; hence `D = 0` off the countable zero set of `j(αx; Q)` and everywhere by
continuity (`eq_of_eq_off_countable`).

`eq_zero_of_mul_pow_dilation_of_removable`: the same for a function `W` that is holomorphic on
`ℂ ∖ ({0} ∪ S)` for a countable set `S` without accumulation points in `ℂ ∖ {0}`, with
`(x − x₀)·W(x) → 0` at every `x₀ ∈ S` (removable singularities) and the functional equation off
`S`: then `W = 0` off `S`.

This is the uniqueness step of Hickerson–Mortenson's proof of their Theorem 0.3 (*Hecke-type
double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014), (5.18)–(5.22)).
-/

@[expose] public section

namespace QSeries.AppellLerch

noncomputable section

/-- **Negative degree forces vanishing**: a holomorphic `D` on `ℂ ∖ {0}` with
`D(Qx) = κ·xⁿ·D(x)`, `n ≥ 1`, `0 < ‖Q‖ < 1`, is zero. -/
theorem eq_zero_of_mul_pow_dilation {Q κ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {n : ℕ} (hn : 1 ≤ n)
    {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D {0}ᶜ)
    (hfe : ∀ x : ℂ, x ≠ 0 → D (Q * x) = κ * x ^ n * D x) {x : ℂ} (hx : x ≠ 0) : D x = 0 := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · have h := hfe (x / Q) (div_ne_zero hx hQ0)
    rwa [mul_div_cancel₀ x hQ0, zero_mul, zero_mul] at h
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq κ⁻¹ (n := n) (by omega)
  have hβ0 : β ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hβ; exact inv_ne_zero hκ hβ.symm
  set α : ℂ := -β⁻¹ with hα
  have hα0 : α ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hβ0)
  set E : ℂ → ℂ := fun x ↦ D x * jTheta Q (α * x) ^ n with hE
  have hEd : DifferentiableOn ℂ E {0}ᶜ :=
    hD.mul ((differentiableOn_jTheta_mul hQ hα0).pow n)
  have hper : ∀ x : ℂ, x ≠ 0 → E (Q * x) = E x := by
    intro x hx
    have hαx : α * x ≠ 0 := mul_ne_zero hα0 hx
    simp only [hE]
    rw [hfe x hx, show α * (Q * x) = Q * (α * x) by ring, jTheta_mul_q hQ0 hQ hαx]
    have h1 : (-(jTheta Q (α * x) / (α * x))) ^ n = jTheta Q (α * x) ^ n * (κ * x ^ n)⁻¹ := by
      have e : -(jTheta Q (α * x) / (α * x)) = jTheta Q (α * x) * (β / x) := by
        rw [hα]; field_simp
      rw [e, mul_pow, div_pow, hβ]
      field_simp
    have hκx : κ * x ^ n ≠ 0 := mul_ne_zero hκ (pow_ne_zero _ hx)
    rw [h1]
    field_simp
  have hE0 : ∀ x : ℂ, x ≠ 0 → E x = 0 := by
    intro x hx
    rw [eq_of_mul_periodic hQ0 hQ hEd hper hx,
      ← eq_of_mul_periodic hQ0 hQ hEd hper (inv_ne_zero hα0)]
    simp only [hE, mul_inv_cancel₀ hα0]
    rw [show (1 : ℂ) = Q ^ (0 : ℤ) by simp, jTheta_zpow hQ0 hQ 0, zero_pow (by omega), mul_zero]
  refine eq_of_eq_off_countable (countable_zpow_div Q hα0) hD.continuousOn continuousOn_const
    (fun y hy hyS ↦ ?_) hx
  have hj : jTheta Q (α * y) ≠ 0 := fun h ↦
    hyS ((jTheta_eq_zero_iff hQ0 hQ (mul_ne_zero hα0 hy)).mp h)
  have := hE0 y hy
  simp only [hE] at this
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hj)

open Filter Topology in
/-- **Negative degree with removable singularities**: if `W` is holomorphic at every
`x ∉ {0} ∪ S` (`S` countable, without accumulation points in `ℂ ∖ {0}`), `(x − x₀)·W(x) → 0` at
every `x₀ ∈ S ∖ {0}`, and `W(Qx) = κ·xⁿ·W(x)` for `x, Qx ∉ S`, `n ≥ 1`, then `W = 0` off `S`. -/
theorem eq_zero_of_mul_pow_dilation_of_removable {Q κ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) {W : ℂ → ℂ} {S : Set ℂ} (hS : S.Countable)
    (hiso : ∀ x : ℂ, x ≠ 0 → ∀ᶠ y in 𝓝[≠] x, y ∉ S)
    (hW : ∀ x : ℂ, x ≠ 0 → x ∉ S → DifferentiableAt ℂ W x)
    (hres : ∀ x₀ ∈ S, x₀ ≠ 0 → Tendsto (fun x ↦ (x - x₀) * W x) (𝓝[≠] x₀) (𝓝 0))
    (hfe : ∀ x : ℂ, x ≠ 0 → x ∉ S → Q * x ∉ S → W (Q * x) = κ * x ^ n * W x)
    {x : ℂ} (hx : x ≠ 0) (hxS : x ∉ S) : W x = 0 := by
  classical
  set V : ℂ → ℂ := fun y ↦ if y ∈ S then limUnder (𝓝[≠] y) W else W y with hV
  -- `W` is holomorphic on a punctured neighbourhood of every `y ≠ 0`
  have hpunct : ∀ y : ℂ, y ≠ 0 → ∀ᶠ z in 𝓝[≠] y, DifferentiableAt ℂ W z := fun y hy ↦ by
    have h0 : ∀ᶠ z in 𝓝[≠] y, z ≠ 0 :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy)
    filter_upwards [hiso y hy, h0] with z hz hz0 using hW z hz0 hz
  have hVeq : ∀ y : ℂ, y ≠ 0 → ∀ᶠ z in 𝓝[≠] y, V z = W z := fun y hy ↦ by
    filter_upwards [hiso y hy] with z hz using by simp [hV, hz]
  have hfull : ∀ z : ℂ, z ≠ 0 → z ∉ S → V =ᶠ[𝓝 z] W := fun z hz0 hzS ↦ by
    have h := hiso z hz0
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with y hy
    have hyS : y ∉ S := by
      by_cases hyz : y = z
      · rw [hyz]; exact hzS
      · exact hy hyz
    simp [hV, hyS]
  have hpunctV : ∀ y : ℂ, y ≠ 0 → ∀ᶠ z in 𝓝[≠] y, DifferentiableAt ℂ V z := fun y hy ↦ by
    have h0 : ∀ᶠ z in 𝓝[≠] y, z ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hy)
    filter_upwards [hiso y hy, h0] with z hz hz0
    exact (hW z hz0 hz).congr_of_eventuallyEq (hfull z hz0 hz)
  have hVd : DifferentiableOn ℂ V {0}ᶜ := by
    intro y hy
    have hy0 : y ≠ 0 := hy
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hyS : y ∈ S
    · have hlim : Tendsto W (𝓝[≠] y) (𝓝 (limUnder (𝓝[≠] y) W)) := by
        refine Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO
          (hpunct y hy0) ?_
        have hne : ∀ᶠ z in 𝓝[≠] y, (z - y)⁻¹ = 0 → W z - W y = 0 := by
          filter_upwards [self_mem_nhdsWithin] with z hz h
          exact absurd (inv_eq_zero.mp h) (sub_ne_zero.mpr hz)
        rw [Asymptotics.isLittleO_iff_tendsto' hne]
        have h1 := hres y hyS hy0
        have h2 : Tendsto (fun z ↦ (z - y) * W y) (𝓝[≠] y) (𝓝 0) := by
          have : Tendsto (fun z : ℂ ↦ z - y) (𝓝[≠] y) (𝓝 0) := by
            have h3 : Tendsto (fun z : ℂ ↦ z - y) (𝓝 y) (𝓝 (y - y)) :=
              (continuous_id.sub (continuous_const (y := y))).tendsto y
            rw [sub_self] at h3
            exact h3.mono_left nhdsWithin_le_nhds
          simpa using this.mul_const (W y)
        have h3 := h1.sub h2
        rw [sub_zero] at h3
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [div_inv_eq_mul]; ring
      have hc : ContinuousAt V y := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
        have hVy : V y = limUnder (𝓝[≠] y) W := by simp [hV, hyS]
        rw [hVy]
        exact hlim.congr' (EventuallyEq.symm (hVeq y hy0))
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (hpunctV y hy0) hc).differentiableAt
    · exact (hW y hy0 hyS).congr_of_eventuallyEq (hfull y hy0 hyS)
  have hS2 : (S ∪ (fun z ↦ Q * z) ⁻¹' S).Countable :=
    hS.union (hS.preimage (mul_right_injective₀ hQ0))
  have hfeV : ∀ y : ℂ, y ≠ 0 → V (Q * y) = κ * y ^ n * V y := fun y hy ↦ by
    refine eq_of_eq_off_countable (f := fun z ↦ V (Q * z)) (g := fun z ↦ κ * z ^ n * V z) hS2
      ?_ ?_ (fun z hz0 hz ↦ ?_) hy
    · exact hVd.continuousOn.comp (continuous_const_mul Q).continuousOn
        fun z hz ↦ mul_ne_zero hQ0 hz
    · exact (continuousOn_const.mul (continuousOn_id.pow n)).mul hVd.continuousOn
    · have hz1 : z ∉ S := fun h ↦ hz (Or.inl h)
      have hz2 : Q * z ∉ S := fun h ↦ hz (Or.inr h)
      simp only [hV, hz1, hz2, ite_false]
      exact hfe z hz0 hz1 hz2
  have h := eq_zero_of_mul_pow_dilation hQ0 hQ hn hVd hfeV hx
  simpa [hV, hxS] using h

end

end QSeries.AppellLerch
