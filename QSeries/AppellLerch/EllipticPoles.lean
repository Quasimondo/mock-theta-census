module

public import QSeries.AppellLerch.ThetaLog
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

/-!
# The poles of `P(ζ; q)` and of `ℓ_x(ζ) = L(ζ) − L(xζ)`

For `0 < |q| < 1`:

* the zeros of `j(·; q)` are isolated in `ℂ ∖ {0}` (`eventually_jTheta_ne_zero`,
  `eventually_ne_zpow`, `eventually_mul_ne_zpow`) and simple
  (`meromorphicOrderAt_jTheta_zpow`, `meromorphicOrderAt_jTheta_le`);
* a function that is a quotient `N/D` of analytic functions near `z₀`, with `D` of order at most
  `n` at `z₀`, is meromorphic at `z₀` of order at least `−n`
  (`neg_le_meromorphicOrderAt_of_eq_div`);
* `P(·; q)` (`weierP`) is meromorphic on `ℂ ∖ {0}`, analytic off `q^ℤ`, with poles of order at
  most `2`, and `(1 − ζ)²·P(ζ) → −1` for `ζ → 1` (`meromorphicAt_weierP`, `analyticAt_weierP`,
  `tendsto_weierP_one`);
* `ℓ_x` (`thetaEll`), `x ∉ q^ℤ`, is meromorphic on `ℂ ∖ {0}`, analytic off `q^ℤ ∪ x⁻¹q^ℤ`, with
  poles of order at most `1`, and `(1 − ζ)·ℓ_x(ζ) → −1` for `ζ → 1` (`meromorphicAt_thetaEll`,
  `analyticAt_thetaEll`, `tendsto_thetaEll_one`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Set QSeries.Analytic

variable {q : ℂ}

/-- `j(·; q)` is analytic at every `z ≠ 0`. -/
theorem analyticAt_jTheta (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (jTheta q) z :=
  (differentiableOn_jTheta hq).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- `u ↦ j(au; q)` is analytic at every `z ≠ 0`, for `a ≠ 0`. -/
theorem analyticAt_jTheta_mul (hq : ‖q‖ < 1) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun u ↦ jTheta q (a * u)) z :=
  (differentiableOn_jTheta_mul hq ha).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- `P̂` is analytic at every `z ≠ 0`. -/
theorem analyticAt_weierPHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (weierPHat q) z :=
  (differentiableOn_weierPHat hq0 hq).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- `ℓ̂` is analytic at every `z ≠ 0`. -/
theorem analyticAt_thetaEllHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx : x ≠ 0)
    (hz : z ≠ 0) : AnalyticAt ℂ (thetaEllHat q x) z :=
  (differentiableOn_thetaEllHat hq0 hq hx).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- The zeros of `j(·; q)` are isolated in `ℂ ∖ {0}`. -/
theorem eventually_jTheta_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, jTheta q z ≠ 0 := by
  by_cases h : jTheta q z₀ = 0
  · obtain ⟨k, rfl⟩ := (jTheta_eq_zero_iff hq0 hq hz₀).mp h
    have hd := (differentiableAt_jTheta hq hz₀).hasDerivAt
    have := hd.eventually_ne (c := 0) (deriv_jTheta_zpow_ne_zero hq0 hq k)
    exact this
  · exact ((differentiableAt_jTheta hq hz₀).continuousAt.eventually_ne h).filter_mono
      nhdsWithin_le_nhds

/-- Near `z₀ ≠ 0`, the points `z ≠ z₀` are nonzero and not in `q^ℤ`. -/
theorem eventually_ne_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 ∧ ∀ k : ℤ, z ≠ q ^ k := by
  have h0 : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 :=
    (continuousAt_id.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_jTheta_ne_zero hq0 hq hz₀, h0] with z hz hz0
  exact ⟨hz0, fun k hk ↦ hz (hk ▸ jTheta_zpow hq0 hq k)⟩

/-- Near `z₀ ≠ 0`, the points `z ≠ z₀` have `xz ∉ q^ℤ`. -/
theorem eventually_mul_ne_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ : ℂ} (hx : x ≠ 0)
    (hz₀ : z₀ ≠ 0) : ∀ᶠ z in 𝓝[≠] z₀, ∀ k : ℤ, x * z ≠ q ^ k := by
  have ht : Tendsto (fun z ↦ x * z) (𝓝[≠] z₀) (𝓝[≠] (x * z₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz h
    exact hz (mul_left_cancel₀ hx h)
  exact (ht.eventually (eventually_ne_zpow hq0 hq (mul_ne_zero hx hz₀))).mono fun z hz ↦ hz.2

/-! ### Orders -/

/-- An analytic function that does not vanish at `z₀` has order `0` there. -/
theorem meromorphicOrderAt_eq_zero_of_ne {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (h : f z₀ ≠ 0) : meromorphicOrderAt f z₀ = 0 := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr h]
  rfl

/-- The zeros of `j(·; q)` are simple. -/
theorem meromorphicOrderAt_jTheta_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    meromorphicOrderAt (jTheta q) (q ^ k) = 1 := by
  have ha := analyticAt_jTheta hq (zpow_ne_zero k hq0)
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (jTheta_zpow hq0 hq k) (deriv_jTheta_zpow_ne_zero hq0 hq k)]
  rfl

/-- `j(·; q)` has order at most `1` at every `z₀ ≠ 0`. -/
theorem meromorphicOrderAt_jTheta_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    meromorphicOrderAt (jTheta q) z₀ ≤ 1 := by
  by_cases h : jTheta q z₀ = 0
  · obtain ⟨k, rfl⟩ := (jTheta_eq_zero_iff hq0 hq hz₀).mp h
    exact (meromorphicOrderAt_jTheta_zpow hq0 hq k).le
  · rw [meromorphicOrderAt_eq_zero_of_ne (analyticAt_jTheta hq hz₀) h]
    exact zero_le_one

/-- The order of `z ↦ j(xz; q)` at `z₀` is that of `j` at `xz₀`. -/
theorem meromorphicOrderAt_jTheta_mul {x : ℂ} (hx : x ≠ 0) (z₀ : ℂ) :
    meromorphicOrderAt (fun z ↦ jTheta q (x * z)) z₀ = meromorphicOrderAt (jTheta q) (x * z₀) := by
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ x * z) z₀ := analyticAt_const.mul analyticAt_id
  have hg' : deriv (fun z : ℂ ↦ x * z) z₀ ≠ 0 := by
    rw [deriv_const_mul_field, deriv_id'', mul_one]; exact hx
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (f := jTheta q) hg hg'

/-- A quotient `N/D` of analytic functions, `D` of order at most `n` at `z₀`, is meromorphic at
`z₀` of order at least `−n`. -/
theorem neg_le_meromorphicOrderAt_of_eq_div {f N D : ℂ → ℂ} {z₀ : ℂ} {n : ℕ}
    (hN : AnalyticAt ℂ N z₀) (hD : AnalyticAt ℂ D z₀) (hDo : meromorphicOrderAt D z₀ ≤ n)
    (h : f =ᶠ[𝓝[≠] z₀] fun z ↦ N z / D z) :
    MeromorphicAt f z₀ ∧ ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀ := by
  have hm : MeromorphicAt (fun z ↦ N z / D z) z₀ := hN.meromorphicAt.fun_div hD.meromorphicAt
  refine ⟨hm.congr h.symm, ?_⟩
  rw [meromorphicOrderAt_congr h, show (fun z ↦ N z / D z) = N / D from rfl,
    meromorphicOrderAt_div hN.meromorphicAt hD.meromorphicAt]
  have h0 := hN.meromorphicOrderAt_nonneg
  generalize meromorphicOrderAt N z₀ = a at h0
  generalize meromorphicOrderAt D z₀ = b at hDo
  induction b using WithTop.recTopCoe with
  | top => exact absurd hDo (by simp)
  | coe d =>
    induction a using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      have h1 : (0 : ℤ) ≤ m := by exact_mod_cast h0
      have h2 : d ≤ (n : ℤ) := by exact_mod_cast hDo
      have : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ ((m - d : ℤ) : WithTop ℤ) := by
        exact_mod_cast (by linarith : -(n : ℤ) ≤ m - d)
      simpa using this

/-! ### `P(ζ; q)` -/

/-- `P = P̂/j²` near every `z₀ ≠ 0`. -/
theorem eventuallyEq_weierP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    weierP q =ᶠ[𝓝[≠] z₀] fun z ↦ weierPHat q z / (jTheta q z * jTheta q z) := by
  filter_upwards [eventually_ne_zpow hq0 hq hz₀] with z hz
  have hj := jTheta_ne_zero hq0 hq hz.1 hz.2
  rw [weierPHat_eq hq0 hq hz.1 hz.2, sq, mul_div_cancel_right₀ _ (mul_ne_zero hj hj)]

/-- `P(·; q)` is meromorphic at every `z₀ ≠ 0`, with a pole of order at most `2`. -/
theorem meromorphicAt_weierP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    MeromorphicAt (weierP q) z₀ ∧ ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (weierP q) z₀ := by
  have hj := analyticAt_jTheta hq hz₀
  refine neg_le_meromorphicOrderAt_of_eq_div (n := 2) (analyticAt_weierPHat hq0 hq hz₀)
    (hj.fun_mul hj) ?_ (eventuallyEq_weierP hq0 hq hz₀)
  rw [show (fun z ↦ jTheta q z * jTheta q z) = jTheta q * jTheta q from rfl,
    meromorphicOrderAt_mul hj.meromorphicAt hj.meromorphicAt]
  have h := meromorphicOrderAt_jTheta_le hq0 hq hz₀
  exact (add_le_add h h).trans (by norm_num)

/-- `P(·; q)` is analytic off `q^ℤ`. -/
theorem analyticAt_weierP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (h : ∀ k : ℤ, z₀ ≠ q ^ k) : AnalyticAt ℂ (weierP q) z₀ := by
  have hj := jTheta_ne_zero hq0 hq hz₀ h
  have hev : ∀ᶠ z in 𝓝 z₀, z ≠ 0 ∧ jTheta q z ≠ 0 :=
    (continuousAt_id.eventually_ne hz₀).and
      ((differentiableAt_jTheta hq hz₀).continuousAt.eventually_ne hj)
  have ha : AnalyticAt ℂ (fun z ↦ weierPHat q z / jTheta q z ^ 2) z₀ :=
    (analyticAt_weierPHat hq0 hq hz₀).fun_div ((analyticAt_jTheta hq hz₀).fun_pow 2)
      (pow_ne_zero 2 hj)
  refine ha.congr ?_
  filter_upwards [hev] with z hz
  have hzk : ∀ k : ℤ, z ≠ q ^ k := fun k hk ↦ hz.2 (hk ▸ jTheta_zpow hq0 hq k)
  rw [weierPHat_eq hq0 hq hz.1 hzk, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz.2)]

/-- `(1 − ζ)²·P(ζ; q) → −1` for `ζ → 1`. -/
theorem tendsto_weierP_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Tendsto (fun z ↦ (1 - z) ^ 2 * weierP q z) (𝓝[≠] 1) (𝓝 (-1)) := by
  have hJ := qPochhammerInf_self_ne_zero hq
  have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) := isOpen_compl_singleton.mem_nhds one_ne_zero
  have hc : ContinuousAt (fun z ↦ weierPHat q z / jDiv q 0 z ^ 2) 1 :=
    ((differentiableOn_weierPHat hq0 hq).differentiableAt hmem).continuousAt.div
      (((differentiableOn_jDiv hq 0).differentiableAt hmem).continuousAt.pow 2)
      (by rw [jDiv_zero_one]; exact pow_ne_zero 2 (pow_ne_zero 3 hJ))
  have hv : weierPHat q 1 / jDiv q 0 1 ^ 2 = -1 := by
    rw [weierPHat_one hq0 hq, jDiv_zero_one]; field_simp
  rw [← hv]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_ne_zpow hq0 hq one_ne_zero] with z hz
  have h1 := one_sub_mul_jDiv hq0 hq 0 hz.1
  rw [zpow_zero, one_mul] at h1
  have hj := jTheta_ne_zero hq0 hq hz.1 hz.2
  have h1z : 1 - z ≠ 0 := left_ne_zero_of_mul (h1 ▸ hj)
  have hd : jDiv q 0 z ≠ 0 := right_ne_zero_of_mul (h1 ▸ hj)
  have hP : weierP q z = weierPHat q z / jTheta q z ^ 2 := by
    rw [weierPHat_eq hq0 hq hz.1 hz.2, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
  rw [hP, ← h1]
  field_simp

/-! ### `ℓ_x(ζ)` -/

/-- `ℓ_x = ℓ̂/(j(ζ)j(xζ))` near every `z₀ ≠ 0`. -/
theorem eventuallyEq_thetaEll (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ : ℂ} (hx : x ≠ 0)
    (hz₀ : z₀ ≠ 0) :
    thetaEll q x =ᶠ[𝓝[≠] z₀] fun z ↦ thetaEllHat q x z / (jTheta q z * jTheta q (x * z)) := by
  filter_upwards [eventually_ne_zpow hq0 hq hz₀, eventually_mul_ne_zpow hq0 hq hx hz₀] with z hz
    hxz
  have hj := jTheta_ne_zero hq0 hq hz.1 hz.2
  have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx hz.1) hxz
  rw [thetaEllHat_eq hq0 hq hx hz.1 hz.2 hxz, mul_div_cancel_right₀ _ (mul_ne_zero hj hjx)]

/-- `j(ζ)·j(xζ)` has order at most `1` at every `z₀ ≠ 0`, for `x ∉ q^ℤ`. -/
theorem meromorphicOrderAt_jTheta_mul_jTheta_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ : ℂ}
    (hx : x ≠ 0) (hxq : ∀ k : ℤ, x ≠ q ^ k) (hz₀ : z₀ ≠ 0) :
    meromorphicOrderAt (fun z ↦ jTheta q z * jTheta q (x * z)) z₀ ≤ 1 := by
  have hj := analyticAt_jTheta hq hz₀
  have hjx := analyticAt_jTheta_mul hq hx hz₀
  rw [show (fun z ↦ jTheta q z * jTheta q (x * z)) = jTheta q * fun z ↦ jTheta q (x * z) from rfl,
    meromorphicOrderAt_mul hj.meromorphicAt hjx.meromorphicAt]
  by_cases h : jTheta q z₀ = 0
  · obtain ⟨k, rfl⟩ := (jTheta_eq_zero_iff hq0 hq hz₀).mp h
    have hne : jTheta q (x * q ^ k) ≠ 0 :=
      jTheta_ne_zero hq0 hq (mul_ne_zero hx hz₀) fun m hm ↦ hxq (m - k) (by
        rw [zpow_sub₀ hq0, ← hm]; field_simp)
    rw [meromorphicOrderAt_jTheta_zpow hq0 hq k, meromorphicOrderAt_eq_zero_of_ne hjx hne,
      add_zero]
  · rw [meromorphicOrderAt_eq_zero_of_ne hj h, zero_add, meromorphicOrderAt_jTheta_mul hx]
    exact meromorphicOrderAt_jTheta_le hq0 hq (mul_ne_zero hx hz₀)

/-- `ℓ_x`, `x ∉ q^ℤ`, is meromorphic at every `z₀ ≠ 0`, with a pole of order at most `1`. -/
theorem meromorphicAt_thetaEll (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ : ℂ} (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) (hz₀ : z₀ ≠ 0) :
    MeromorphicAt (thetaEll q x) z₀ ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (thetaEll q x) z₀ := by
  refine neg_le_meromorphicOrderAt_of_eq_div (n := 1) (analyticAt_thetaEllHat hq0 hq hx hz₀)
    ((analyticAt_jTheta hq hz₀).fun_mul (analyticAt_jTheta_mul hq hx hz₀)) ?_
    (eventuallyEq_thetaEll hq0 hq hx hz₀)
  exact (meromorphicOrderAt_jTheta_mul_jTheta_le hq0 hq hx hxq hz₀).trans (by norm_num)

/-- `ℓ_x` is analytic off `q^ℤ ∪ x⁻¹q^ℤ`. -/
theorem analyticAt_thetaEll (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ : ℂ} (hx : x ≠ 0)
    (hz₀ : z₀ ≠ 0) (h : ∀ k : ℤ, z₀ ≠ q ^ k) (hxz : ∀ k : ℤ, x * z₀ ≠ q ^ k) :
    AnalyticAt ℂ (thetaEll q x) z₀ := by
  have hj := jTheta_ne_zero hq0 hq hz₀ h
  have hjx := jTheta_ne_zero hq0 hq (mul_ne_zero hx hz₀) hxz
  have hev : ∀ᶠ z in 𝓝 z₀, z ≠ 0 ∧ jTheta q z ≠ 0 ∧ jTheta q (x * z) ≠ 0 :=
    (continuousAt_id.eventually_ne hz₀).and
      (((differentiableAt_jTheta hq hz₀).continuousAt.eventually_ne hj).and
        ((analyticAt_jTheta_mul hq hx hz₀).continuousAt.eventually_ne hjx))
  have ha : AnalyticAt ℂ (fun z ↦ thetaEllHat q x z / (jTheta q z * jTheta q (x * z))) z₀ :=
    (analyticAt_thetaEllHat hq0 hq hx hz₀).fun_div
      ((analyticAt_jTheta hq hz₀).fun_mul (analyticAt_jTheta_mul hq hx hz₀)) (mul_ne_zero hj hjx)
  refine ha.congr ?_
  filter_upwards [hev] with z hz
  have hzk : ∀ k : ℤ, z ≠ q ^ k := fun k hk ↦ hz.2.1 (hk ▸ jTheta_zpow hq0 hq k)
  have hxzk : ∀ k : ℤ, x * z ≠ q ^ k := fun k hk ↦ hz.2.2 (hk ▸ jTheta_zpow hq0 hq k)
  rw [thetaEllHat_eq hq0 hq hx hz.1 hzk hxzk, mul_div_cancel_right₀ _ (mul_ne_zero hz.2.1 hz.2.2)]

/-- `(1 − ζ)·ℓ_x(ζ) → −1` for `ζ → 1`, `x ∉ q^ℤ`. -/
theorem tendsto_thetaEll_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) :
    Tendsto (fun z ↦ (1 - z) * thetaEll q x z) (𝓝[≠] 1) (𝓝 (-1)) := by
  have hJ := qPochhammerInf_self_ne_zero hq
  have hjx := jTheta_ne_zero hq0 hq hx hxq
  have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) := isOpen_compl_singleton.mem_nhds one_ne_zero
  have hc : ContinuousAt (fun z ↦ thetaEllHat q x z / (jDiv q 0 z * jTheta q (x * z))) 1 :=
    ((differentiableOn_thetaEllHat hq0 hq hx).differentiableAt hmem).continuousAt.div
      (((differentiableOn_jDiv hq 0).differentiableAt hmem).continuousAt.mul
        (analyticAt_jTheta_mul hq hx one_ne_zero).continuousAt)
      (by rw [jDiv_zero_one, mul_one]; exact mul_ne_zero (pow_ne_zero 3 hJ) hjx)
  have hv : thetaEllHat q x 1 / (jDiv q 0 1 * jTheta q (x * 1)) = -1 := by
    rw [thetaEllHat_one hq0 hq hx, jDiv_zero_one, mul_one]; field_simp
  rw [← hv]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_ne_zpow hq0 hq one_ne_zero,
    eventually_mul_ne_zpow hq0 hq hx one_ne_zero] with z hz hxz
  have h1 := one_sub_mul_jDiv hq0 hq 0 hz.1
  rw [zpow_zero, one_mul] at h1
  have hj := jTheta_ne_zero hq0 hq hz.1 hz.2
  have hjxz := jTheta_ne_zero hq0 hq (mul_ne_zero hx hz.1) hxz
  have h1z : 1 - z ≠ 0 := left_ne_zero_of_mul (h1 ▸ hj)
  have hd : jDiv q 0 z ≠ 0 := right_ne_zero_of_mul (h1 ▸ hj)
  have hP : thetaEll q x z = thetaEllHat q x z / (jTheta q z * jTheta q (x * z)) := by
    rw [thetaEllHat_eq hq0 hq hx hz.1 hz.2 hxz, mul_div_cancel_right₀ _ (mul_ne_zero hj hjxz)]
  rw [hP, ← h1]
  field_simp

end QSeries.AppellLerch
