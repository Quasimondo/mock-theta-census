module

public import QSeries.AppellLerch.JThetaDissect
public import QSeries.AppellLerch.Residue
import Mathlib.Tactic

/-!
# Simple poles of `1/j(c(ax)^N; P)` and of `m(c(ax)^N, Q, z)` in `x`

For `x₀ ≠ 0`, `a, c ≠ 0`, `N ∈ ℤ ∖ {0}`, `0 < ‖P‖ < 1`, in the punctured neighbourhood of `x₀`:

* `tendsto_sub_div_of_hasDerivAt`: `(x − x₀)/φ(x) → 1/φ′(x₀)` for `φ(x₀) = 0 ≠ φ′(x₀)`;
* `tendsto_sub_div_one_sub_pow`: `(x − x₀)/(1 − (x/x₀)^N) → −x₀/N`;
* `tendsto_sub_div_jTheta_pow`: if `c(ax₀)^N = P^ℓ`, then
  `(x − x₀)/j(c(ax)^N; P) → (−1)^ℓ P^{ℓ(ℓ−1)/2}·(−x₀)/(N·(P; P)³_∞)`;
* `tendsto_sub_mul_alSum_pow`: if `Q^{r−1}·c(ax₀)^N = 1`, then
  `(x − x₀)·Σ_n (−1)ⁿQ^{n(n−1)/2}zⁿ/(1 − Q^{n−1}·c(ax)^N) → (−1)^r Q^{r(r−1)/2} z^r·(−x₀/N)`
  (the Appell–Lerch numerator `alSum (c(ax)^N/z) Q z`).

These are the residues of Hickerson–Mortenson's Propositions 5.7 and Lemma 5.10 (*Hecke-type
double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014)).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Filter Topology

noncomputable section

/-- `(x − x₀)/φ(x) → 1/φ′(x₀)` at a simple zero. -/
theorem tendsto_sub_div_of_hasDerivAt {φ : ℂ → ℂ} {x₀ d : ℂ} (hφ : HasDerivAt φ d x₀)
    (h0 : φ x₀ = 0) (hd : d ≠ 0) :
    Tendsto (fun x ↦ (x - x₀) / φ x) (𝓝[≠] x₀) (𝓝 d⁻¹) := by
  have h := hφ.tendsto_slope
  refine (h.inv₀ hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, h0, sub_zero, inv_div]

/-- A simple zero is isolated. -/
theorem eventually_ne_zero_of_hasDerivAt {φ : ℂ → ℂ} {x₀ d : ℂ} (hφ : HasDerivAt φ d x₀)
    (_h0 : φ x₀ = 0) (hd : d ≠ 0) : ∀ᶠ x in 𝓝[≠] x₀, φ x ≠ 0 := by
  exact hφ.eventually_ne (c := 0) hd

lemma hasDerivAt_one_sub_pow {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (N : ℤ) :
    HasDerivAt (fun x ↦ 1 - (x / x₀) ^ N) (-(N / x₀)) x₀ := by
  have h1 : HasDerivAt (fun x ↦ x / x₀) (1 / x₀) x₀ := (hasDerivAt_id x₀).div_const x₀
  have h2 := HasDerivAt.comp (h := fun x ↦ x / x₀) (h₂ := fun u ↦ u ^ N) x₀
    (hasDerivAt_zpow N (x₀ / x₀) (Or.inl (by rw [div_self hx₀]; exact one_ne_zero))) h1
  have h3 := h2.const_sub 1
  convert h3 using 1
  · rfl
  · rw [div_self hx₀, one_zpow, mul_one]; ring

/-- `(x − x₀)/(1 − (x/x₀)^N) → −x₀/N`. -/
theorem tendsto_sub_div_one_sub_pow {x₀ : ℂ} (hx₀ : x₀ ≠ 0) {N : ℤ} (hN : N ≠ 0) :
    Tendsto (fun x ↦ (x - x₀) / (1 - (x / x₀) ^ N)) (𝓝[≠] x₀) (𝓝 (-(x₀ / N))) := by
  have hN' : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have h := tendsto_sub_div_of_hasDerivAt (hasDerivAt_one_sub_pow hx₀ N)
    (by simp [div_self hx₀]) (neg_ne_zero.mpr (div_ne_zero hN' hx₀))
  convert h using 2
  rw [inv_neg, inv_div]

theorem eventually_one_sub_pow_ne_zero {x₀ : ℂ} (hx₀ : x₀ ≠ 0) {N : ℤ} (hN : N ≠ 0) :
    ∀ᶠ x in 𝓝[≠] x₀, 1 - (x / x₀) ^ N ≠ 0 :=
  eventually_ne_zero_of_hasDerivAt (hasDerivAt_one_sub_pow hx₀ N) (by simp [div_self hx₀])
    (neg_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hN) hx₀))

lemma pow_div_pow_eq {a c x x₀ : ℂ} (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (N : ℤ) :
    c * (a * x) ^ N = c * (a * x₀) ^ N * (x / x₀) ^ N := by
  rw [mul_assoc, ← mul_zpow, show a * x₀ * (x / x₀) = a * x by field_simp]

/-- **The simple pole of `1/j(c(ax)^N; P)`** at `c(ax₀)^N = P^ℓ`. -/
theorem tendsto_sub_div_jTheta_pow {P a c x₀ : ℂ} (hP0 : P ≠ 0) (hP : ‖P‖ < 1) (ha : a ≠ 0)
    (_hc : c ≠ 0) (hx₀ : x₀ ≠ 0) {N : ℤ} (hN : N ≠ 0) {ℓ : ℤ} (hℓ : c * (a * x₀) ^ N = P ^ ℓ) :
    Tendsto (fun x ↦ (x - x₀) / jTheta P (c * (a * x) ^ N)) (𝓝[≠] x₀)
      (𝓝 ((-1) ^ ℓ * P ^ zChoose2 ℓ * (-(x₀ / N)) / qPochhammerInf P P ^ 3)) := by
  set w : ℂ → ℂ := fun x ↦ (x / x₀) ^ N with hw
  have hwc : ContinuousAt w x₀ := by
    refine ((continuous_id.div_const x₀).continuousAt).zpow₀ N (Or.inl ?_)
    simp [div_self hx₀]
  have hw1 : w x₀ = 1 := by simp [hw, div_self hx₀]
  -- the holomorphic factor `(−1)^ℓ P^{−ℓ(ℓ−1)/2} w^{−ℓ} ĵ(w)`
  set H : ℂ → ℂ := fun x ↦ (-1) ^ ℓ * P ^ (-zChoose2 ℓ) * w x ^ (-ℓ) * jThetaHat P (w x)
  have hHc : ContinuousAt H x₀ := by
    refine (continuousAt_const.mul ((hwc.zpow₀ (-ℓ) (Or.inl (by simp [hw1]))))).mul
      ?_
    exact (differentiableAt_jThetaHat hP (by simp [hw1])).continuousAt.comp_of_eq
      hwc hw1
  have hH0 : H x₀ = (-1) ^ ℓ * P ^ (-zChoose2 ℓ) * qPochhammerInf P P ^ 3 := by
    simp only [H, hw1, one_zpow, mul_one, jThetaHat_one]
  have hH0' : H x₀ ≠ 0 := by
    rw [hH0]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hP0))
      (pow_ne_zero _ (qPochhammerInf_self_ne_zero hP))
  have hj : ∀ x : ℂ, x ≠ 0 → jTheta P (c * (a * x) ^ N) = (1 - w x) * H x := fun x hx ↦ by
    have hwx : w x ≠ 0 := zpow_ne_zero _ (div_ne_zero hx hx₀)
    rw [pow_div_pow_eq ha hx₀, hℓ, jTheta_zpow_mul hP0 hP hwx, jTheta_eq hP]
    simp only [H]; ring
  have h1 := tendsto_sub_div_one_sub_pow hx₀ hN
  have h2 : Tendsto (fun x ↦ (H x)⁻¹) (𝓝[≠] x₀) (𝓝 (H x₀)⁻¹) :=
    ((hHc.inv₀ hH0').tendsto).mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  have e : (-1) ^ ℓ * P ^ zChoose2 ℓ * (-(x₀ / N)) / qPochhammerInf P P ^ 3 =
      -(x₀ / N) * (H x₀)⁻¹ := by
    rw [hH0]
    have hm : ((-1 : ℂ) ^ ℓ)⁻¹ = (-1) ^ ℓ := by
      rw [← inv_zpow, inv_neg, inv_one]
    rw [mul_inv, mul_inv, hm, ← zpow_neg, neg_neg]
    ring
  rw [e]
  refine h3.congr' ?_
  have h0 : ∀ᶠ x in 𝓝[≠] x₀, x ≠ 0 :=
    (continuousAt_id.eventually_ne hx₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [h0] with x hx
  rw [hj x hx, ← div_div, div_eq_mul_inv _ (H x)]

/-- **The simple pole of the Appell–Lerch numerator** at `Q^{r−1}·c(ax₀)^N = 1`. -/
theorem tendsto_sub_mul_alSum_pow {Q a c z x₀ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (ha : a ≠ 0)
    (_hc : c ≠ 0) (hz : z ≠ 0) (hx₀ : x₀ ≠ 0) {N : ℤ} (hN : N ≠ 0) {r : ℤ}
    (hr : Q ^ (r - 1) * (c * (a * x₀) ^ N) = 1) :
    Tendsto (fun x ↦ (x - x₀) * alSum (c * (a * x) ^ N / z) Q z) (𝓝[≠] x₀)
      (𝓝 ((-1) ^ r * Q ^ zChoose2 r * z ^ r * (-(x₀ / N)))) := by
  set A : ℂ → ℂ := fun x ↦ c * (a * x) ^ N / z with hA
  have hAx₀ : A x₀ = Q ^ (-(r - 1)) / z := by
    simp only [hA]
    congr 1
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hr
  have hlin : ∀ x : ℂ, x ≠ 0 → 1 - Q ^ (r - 1) * (A x * z) = 1 - (x / x₀) ^ N := fun x hx ↦ by
    simp only [hA]
    rw [div_mul_cancel₀ _ hz, pow_div_pow_eq ha hx₀ (x := x), ← mul_assoc, hr, one_mul]
  have hAc : ContinuousAt A x₀ := by
    refine (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).zpow₀ N
      (Or.inl (mul_ne_zero ha hx₀)))).div_const z
  -- `A x ≠ A x₀` near `x₀`
  have hne : ∀ᶠ x in 𝓝[≠] x₀, A x ≠ A x₀ := by
    have h0 : ∀ᶠ x in 𝓝[≠] x₀, x ≠ 0 :=
      (continuousAt_id.eventually_ne hx₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_one_sub_pow_ne_zero hx₀ hN, h0] with x hx hx0 h
    apply hx
    rw [← hlin x hx0, h, hAx₀, div_mul_cancel₀ _ hz, ← zpow_add₀ hQ0]; simp
  have hT : Tendsto A (𝓝[≠] x₀) (𝓝[≠] (Q ^ (-(r - 1)) / z)) := by
    rw [← hAx₀]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hAc.tendsto.mono_left nhdsWithin_le_nhds) hne
  have h1 := (tendsto_one_sub_mul_alSum hQ0 hQ hz r).comp hT
  have h2 := tendsto_sub_div_one_sub_pow hx₀ hN
  refine (h1.mul h2).congr' ?_
  have h0 : ∀ᶠ x in 𝓝[≠] x₀, x ≠ 0 :=
    (continuousAt_id.eventually_ne hx₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [h0, eventually_one_sub_pow_ne_zero hx₀ hN] with x hx hx1
  simp only [Function.comp_apply]
  rw [hlin x hx]
  field_simp
  simp only [hA, mul_comm x a]; ring

end

end QSeries.AppellLerch
