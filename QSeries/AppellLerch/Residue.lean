module

public import QSeries.AppellLerch.EllipticPoles
public import QSeries.AppellLerch.ZChange
import Mathlib.Tactic

/-!
# The poles of the Appell–Lerch sum in `x`

For `q ∈ ℂ`, `0 < |q| < 1`, `z ≠ 0`, the series
`S(x) = Σ_r (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz) = j(z; q)·m(x, q, z)` (`alSum`) has simple poles
at `xz = q^{1−r}`, `r ∈ ℤ`, and the singular part there is its term `r`:

* `one_sub_mul_alSum`: `(1 − q^{r−1}xz)·S(x) = Ŝ(xz)/ĵ_r(xz)` for `xz ∉ q^ℤ`, with the
  holomorphic functions `Ŝ = alHat q z` and `ĵ_r(u) = j(u)/(1 − q^{r−1}u)` (`jDiv q (r − 1)`);
* `jDiv_zpow_neg_ne_zero`: `ĵ_r(q^{1−r}) ≠ 0` (the zeros of `j` are simple);
* `alHat_zpow_neg`: `Ŝ(q^{1−r}) = (−1)ʳq^{r(r−1)/2}zʳ·ĵ_r(q^{1−r})`;
* `tendsto_alHat_div_jDiv`: `Ŝ(u)/ĵ_r(u) → (−1)ʳq^{r(r−1)/2}zʳ` for `u → q^{1−r}`;
* `tendsto_one_sub_mul_alSum`: `(1 − q^{r−1}xz)·S(x) → (−1)ʳq^{r(r−1)/2}zʳ` for
  `x → q^{1−r}/z`, `x ≠ q^{1−r}/z`;
* `continuousAt_alSum`: `S` is continuous at every `x ≠ 0` with `xz ∉ q^ℤ`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Set QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- `j(u)/(1 − q^m u)` does not vanish at `u = q^{−m}`: the zeros of `j` are simple. -/
theorem jDiv_zpow_neg_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    jDiv q m (q ^ (-m)) ≠ 0 := by
  intro h0
  have hu : q ^ (-m) ≠ 0 := zpow_ne_zero _ hq0
  have hd : DifferentiableAt ℂ (jDiv q m) (q ^ (-m)) :=
    (differentiableOn_jDiv hq m).differentiableAt (isOpen_compl_singleton.mem_nhds hu)
  have h1 : HasDerivAt (fun u ↦ (1 - q ^ m * u) * jDiv q m u)
      (-(q ^ m * 1) * jDiv q m (q ^ (-m)) +
        (1 - q ^ m * q ^ (-m)) * deriv (jDiv q m) (q ^ (-m))) (q ^ (-m)) :=
    (((hasDerivAt_id (q ^ (-m))).const_mul (q ^ m)).const_sub 1).mul hd.hasDerivAt
  have hev : jTheta q =ᶠ[𝓝 (q ^ (-m))] fun u ↦ (1 - q ^ m * u) * jDiv q m u :=
    (isOpen_compl_singleton.eventually_mem (show q ^ (-m) ∈ ({0}ᶜ : Set ℂ) from hu)).mono
      fun u hu ↦ (one_sub_mul_jDiv hq0 hq m hu).symm
  have h2 := (h1.congr_of_eventuallyEq hev).deriv
  rw [h0, mul_zero, zero_add, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, sub_self,
    zero_mul] at h2
  exact deriv_jTheta_zpow_ne_zero hq0 hq (-m) h2

/-- `j(u)/(1 − q^k u)` vanishes at `u = q^{−m}` for `k ≠ m`. -/
theorem jDiv_zpow_neg_of_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k m : ℤ} (hkm : k ≠ m) :
    jDiv q k (q ^ (-m)) = 0 := by
  have h := one_sub_mul_jDiv hq0 hq k (zpow_ne_zero (-m) hq0)
  rw [jTheta_zpow hq0 hq, ← zpow_add₀ hq0] at h
  refine (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun h1 ↦ ?_)
  exact zpow_ne_one_of_norm_lt hq (m := k + -m) (by omega) h1.symm

/-- `Ŝ(q^{1−r}) = (−1)ʳq^{r(r−1)/2}zʳ·ĵ_r(q^{1−r})`: only the term `r` survives. -/
theorem alHat_zpow_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) (r : ℤ) :
    alHat q z (q ^ (-(r - 1))) =
      (-1) ^ r * q ^ zChoose2 r * z ^ r * jDiv q (r - 1) (q ^ (-(r - 1))) := by
  rw [alHat, tsum_eq_single r fun s hs ↦ by
    rw [jDiv_zpow_neg_of_ne hq0 hq (by omega : s - 1 ≠ r - 1), mul_zero]]

/-- `Ŝ(u)/ĵ_r(u) → (−1)ʳq^{r(r−1)/2}zʳ` for `u → q^{1−r}`. -/
theorem tendsto_alHat_div_jDiv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    Tendsto (fun u ↦ alHat q z u / jDiv q (r - 1) u) (𝓝 (q ^ (-(r - 1))))
      (𝓝 ((-1) ^ r * q ^ zChoose2 r * z ^ r)) := by
  have hu : q ^ (-(r - 1)) ∈ ({0}ᶜ : Set ℂ) := zpow_ne_zero _ hq0
  have hne := jDiv_zpow_neg_ne_zero hq0 hq (r - 1)
  have h1 : ContinuousAt (alHat q z) (q ^ (-(r - 1))) :=
    (continuousOn_alHat hq0 hq hz0).continuousAt (isOpen_compl_singleton.mem_nhds hu)
  have h2 : ContinuousAt (jDiv q (r - 1)) (q ^ (-(r - 1))) :=
    ((differentiableOn_jDiv hq (r - 1)).continuousOn).continuousAt
      (isOpen_compl_singleton.mem_nhds hu)
  have h := h1.div h2 hne
  have e : alHat q z (q ^ (-(r - 1))) / jDiv q (r - 1) (q ^ (-(r - 1))) =
      (-1) ^ r * q ^ zChoose2 r * z ^ r := by
    rw [alHat_zpow_neg hq0 hq, mul_div_assoc, div_self hne, mul_one]
  rw [← e]
  exact h

/-- `(1 − q^{r−1}xz)·S(x) = Ŝ(xz)/ĵ_r(xz)` for `xz ∉ q^ℤ`. -/
theorem one_sub_mul_alSum (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (r : ℤ) :
    (1 - q ^ (r - 1) * (x * z)) * alSum x q z = alHat q z (x * z) / jDiv q (r - 1) (x * z) := by
  have hu : x * z ≠ 0 := mul_ne_zero hx0 hz0
  have hj := jTheta_ne_zero hq0 hq hu hxz
  have h1 := one_sub_mul_jDiv hq0 hq (r - 1) hu
  rw [← h1] at hj
  rw [alHat_eq hq0 hq hx0 hz0 hxz, ← h1, eq_div_iff (right_ne_zero_of_mul hj)]
  ring

/-- The singular part of `S` at `x = q^{1−r}/z` is its term `r`:
`(1 − q^{r−1}xz)·S(x) → (−1)ʳq^{r(r−1)/2}zʳ`. -/
theorem tendsto_one_sub_mul_alSum (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    Tendsto (fun x ↦ (1 - q ^ (r - 1) * (x * z)) * alSum x q z) (𝓝[≠] (q ^ (-(r - 1)) / z))
      (𝓝 ((-1) ^ r * q ^ zChoose2 r * z ^ r)) := by
  have hx₀ : q ^ (-(r - 1)) / z ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) hz0
  have hc : Tendsto (fun x : ℂ ↦ x * z) (𝓝[≠] (q ^ (-(r - 1)) / z)) (𝓝 (q ^ (-(r - 1)))) := by
    have : Tendsto (fun x : ℂ ↦ x * z) (𝓝 (q ^ (-(r - 1)) / z)) (𝓝 (q ^ (-(r - 1)) / z * z)) :=
      (continuous_id.mul continuous_const).continuousAt
    rw [div_mul_cancel₀ _ hz0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ x in 𝓝[≠] (q ^ (-(r - 1)) / z), x ≠ 0 :=
    (continuousAt_id.eventually_ne hx₀).filter_mono nhdsWithin_le_nhds
  refine ((tendsto_alHat_div_jDiv hq0 hq hz0 r).comp hc).congr' ?_
  filter_upwards [eventually_mul_ne_zpow hq0 hq hz0 hx₀, h0] with x hx hx0
  have hxz : ∀ k : ℤ, x * z ≠ q ^ k := fun k ↦ by rw [mul_comm]; exact hx k
  exact (one_sub_mul_alSum hq0 hq hx0 hz0 hxz r).symm

/-- `S` is continuous at every `x ≠ 0` with `xz ∉ q^ℤ`. -/
theorem continuousAt_alSum (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) : ContinuousAt (fun x ↦ alSum x q z) x := by
  have hu : x * z ≠ 0 := mul_ne_zero hx0 hz0
  have hj := jTheta_ne_zero hq0 hq hu hxz
  have hm : ContinuousAt (fun x : ℂ ↦ x * z) x := (continuous_id.mul continuous_const).continuousAt
  have h1 : ContinuousAt (fun x ↦ alHat q z (x * z)) x :=
    ((continuousOn_alHat hq0 hq hz0).continuousAt
      (isOpen_compl_singleton.mem_nhds hu)).comp_of_eq hm rfl
  have h2 : ContinuousAt (fun x ↦ jTheta q (x * z)) x :=
    ((differentiableAt_jTheta hq hu).continuousAt).comp_of_eq hm rfl
  refine (h1.div h2 hj).congr ?_
  have h0 : ∀ᶠ y in 𝓝 x, y ≠ 0 := continuousAt_id.eventually_ne hx0
  have hne : ∀ᶠ y in 𝓝 x, jTheta q (y * z) ≠ 0 := h2.eventually_ne hj
  filter_upwards [h0, hne] with y hy0 hy
  have hyz : ∀ k : ℤ, y * z ≠ q ^ k := fun k hk ↦ hy (by rw [hk, jTheta_zpow hq0 hq])
  simp only [Pi.div_apply]
  rw [alHat_eq hq0 hq hy0 hz0 hyz, mul_div_assoc, div_self hy, mul_one]

end QSeries.AppellLerch
