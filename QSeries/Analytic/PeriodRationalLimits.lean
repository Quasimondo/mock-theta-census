module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Non-tangential limits at the rationals from a period relation

Let `F = (F_k)_{k ∈ ι}` (`ι` finite) be defined off the real axis with
`F(z) = Ψ(z) + z⁻¹ N F(−1/z)` (`N² = 1`), `F(z + 1) = D F(z)` with `D` diagonal and invertible,
`F(z) = O(e^{−c|Im z|})` for `|Im z| ≥ 1`, where `Ψ` is continuous on the positive reals and has
a limit at `0` inside every double cone `|Re z| ≤ K|Im z|`. Then at every rational `x₀` the
function `F` has a limit inside every double cone `|Re z − x₀| ≤ K|Im z|`, `Im z ≠ 0`; in
particular the non-tangential limits from above and from below exist and are equal
(Lewis–Zagier; the argument of v97 Theorem 104 (a)).

* `ntCone`, `HasNTLimit`: the cones and limits inside all of them;
* `ntlim_zero`: the limit at `0` is the limit of `Ψ`;
* `ntP_add_one_iff`, `ntP_inv`: translation and inversion;
* `ntlim_rational`: the limits at every rational point.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology

/-- The double cone `{z : Im z ≠ 0, |Re z − x₀| ≤ K|Im z|}`. -/
def ntCone (K x₀ : ℝ) : Set ℂ := {z | z.im ≠ 0 ∧ |z.re - x₀| ≤ K * |z.im|}

/-- `f(z) → ℓ` as `z → x₀` inside every double cone `|Re z − x₀| ≤ K|Im z|`. -/
def HasNTLimit (f : ℂ → ℂ) (x₀ : ℝ) (ℓ : ℂ) : Prop :=
  ∀ K : ℝ, Tendsto f (𝓝[ntCone K x₀] (x₀ : ℂ)) (𝓝 ℓ)

/-- All components of `F` have limits inside the cones at `x₀`. -/
def NTP {ι : Type*} (F : ι → ℂ → ℂ) (x₀ : ℝ) : Prop :=
  ∃ ℓ : ι → ℂ, ∀ k, HasNTLimit (F k) x₀ (ℓ k)

lemma ntCone_mono {K K' x₀ : ℝ} (h : K ≤ K') : ntCone K x₀ ⊆ ntCone K' x₀ := fun z hz ↦
  ⟨hz.1, hz.2.trans (by gcongr)⟩

lemma ne_zero_of_mem_ntCone {K x₀ : ℝ} {z : ℂ} (hz : z ∈ ntCone K x₀) : z ≠ 0 := fun h ↦
  hz.1 (by rw [h]; simp)

lemma hasNTLimit_iff_nonneg {f : ℂ → ℂ} {x₀ : ℝ} {ℓ : ℂ} :
    HasNTLimit f x₀ ℓ ↔ ∀ K : ℝ, 0 ≤ K → Tendsto f (𝓝[ntCone K x₀] (x₀ : ℂ)) (𝓝 ℓ) :=
  ⟨fun h K _ ↦ h K, fun h K ↦ (h (max K 0) (le_max_right _ _)).mono_left
    (nhdsWithin_mono _ (ntCone_mono (le_max_left _ _)))⟩

lemma tendsto_nhdsWithin_of_map {f : ℂ → ℂ} {s t : Set ℂ} {a b : ℂ} (hf : ContinuousAt f a)
    (hab : f a = b) (hst : ∀ᶠ z in 𝓝[s] a, f z ∈ t) : Tendsto f (𝓝[s] a) (𝓝[t] b) :=
  tendsto_nhdsWithin_iff.2 ⟨hab ▸ hf.tendsto.mono_left nhdsWithin_le_nhds, hst⟩

/-! ### Translation -/

section Trans

variable {ι : Type*} {F : ι → ℂ → ℂ} {d : ι → ℂ}

lemma tendsto_add_ntCone (K x c : ℝ) :
    Tendsto (fun z : ℂ ↦ z + (c : ℂ)) (𝓝[ntCone K x] (x : ℂ))
      (𝓝[ntCone K (x + c)] ((x + c : ℝ) : ℂ)) :=
  tendsto_nhdsWithin_of_map (by fun_prop) (by push_cast; ring)
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        exact ⟨by simpa using hz.1, by simpa [show z.re + c - (x + c) = z.re - x by ring]
          using hz.2⟩)

lemma ntP_add_one (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z) {x : ℝ} :
    NTP F x → NTP F (x + 1) := by
  rintro ⟨ℓ, hℓ⟩
  refine ⟨fun k ↦ d k * ℓ k, fun k K ↦ ?_⟩
  have ht := tendsto_add_ntCone K (x + 1) (-1)
  rw [show x + 1 + -1 = x by ring] at ht
  have h := ((hℓ k K).comp ht).const_mul (d k)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have := hper k (z + ((-1 : ℝ) : ℂ)) (by simpa using hz.1)
  simp only [Function.comp, ofReal_neg, ofReal_one] at this ⊢
  rw [← this]; ring_nf

lemma ntP_sub_one (hd : ∀ k, d k ≠ 0) (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z)
    {x : ℝ} : NTP F (x + 1) → NTP F x := by
  rintro ⟨ℓ, hℓ⟩
  refine ⟨fun k ↦ (d k)⁻¹ * ℓ k, fun k K ↦ ?_⟩
  have h := ((hℓ k K).comp (tendsto_add_ntCone K x 1)).const_mul (d k)⁻¹
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have := hper k z hz.1
  simp only [Function.comp, ofReal_one, this]
  field_simp [hd k]

lemma ntP_add_one_iff (hd : ∀ k, d k ≠ 0) (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z)
    {x : ℝ} : NTP F x ↔ NTP F (x + 1) :=
  ⟨ntP_add_one hper, ntP_sub_one hd hper⟩

lemma ntP_add_int (hd : ∀ k, d k ≠ 0) (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z)
    {x : ℝ} (n : ℤ) : NTP F x ↔ NTP F (x + n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [ih, ntP_add_one_iff hd hper]; push_cast; ring_nf
  | pred n ih =>
    rw [ih, ntP_add_one_iff hd hper (x := x + ((-(n : ℤ) - 1 : ℤ) : ℝ))]; push_cast; ring_nf

end Trans

/-! ### Inversion -/

/-- The key inequality: a cone condition is preserved by multiplication with `a + ib`,
`|b| ≤ ca`, `c = (K + 1)/(2K² + K + 1)`, with the constant `2K + 1`. -/
lemma cone_mul_ineq {u1 u2 a b K : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hu : |u1| ≤ K * |u2|)
    (hb : |b| ≤ (K + 1) / (2 * K ^ 2 + K + 1) * a) :
    |u1 * a - u2 * b| ≤ (2 * K + 1) * |u1 * b + u2 * a| := by
  set c := (K + 1) / (2 * K ^ 2 + K + 1)
  have hD : 0 < 2 * K ^ 2 + K + 1 := by positivity
  have hcK : c * (2 * K ^ 2 + K + 1) = K + 1 := by simp only [c]; field_simp
  have h1 : |u1 * a - u2 * b| ≤ |u1| * a + |u2| * |b| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos ha]
  have h2 : |u2| * a - |u1| * |b| ≤ |u1 * b + u2 * a| := by
    have := abs_sub (u1 * b + u2 * a) (u1 * b)
    rw [show u1 * b + u2 * a - u1 * b = u2 * a by ring, abs_mul, abs_mul, abs_of_pos ha] at this
    linarith
  have h3 : |u1| * |b| ≤ K * |u2| * (c * a) := mul_le_mul hu hb (abs_nonneg _) (by positivity)
  have hu2 := abs_nonneg u2
  calc |u1 * a - u2 * b| ≤ |u1| * a + |u2| * |b| := h1
    _ ≤ K * |u2| * a + |u2| * (c * a) := by gcongr
    _ = (2 * K + 1) * (|u2| * a - K * |u2| * (c * a)) := by linear_combination (|u2| * a) * hcK
    _ ≤ (2 * K + 1) * (|u2| * a - |u1| * |b|) := by gcongr
    _ ≤ (2 * K + 1) * |u1 * b + u2 * a| := by gcongr

/-- `z ↦ −1/z` maps the cone of aperture `K` at `x ≠ 0` locally into the cone of aperture
`2K + 1` at `−1/x`. -/
lemma eventually_neg_inv_mem_ntCone {x : ℝ} (hx : x ≠ 0) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ z in 𝓝[ntCone K x] (x : ℂ), -1 / z ∈ ntCone (2 * K + 1) (-1 / x) := by
  set c := (K + 1) / (2 * K ^ 2 + K + 1)
  have hc : 0 < c := by positivity
  set v : ℂ → ℂ := fun z ↦ 1 / (z * x)
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  have hvc : ContinuousAt v x := by
    refine continuousAt_const.div (by fun_prop) ?_; exact mul_ne_zero hx' hx'
  have hvx : v x = ((1 / (x * x) : ℝ) : ℂ) := by simp only [v]; push_cast; ring
  have hpos : 0 < 1 / (x * x) := by have := mul_self_pos.2 hx; positivity
  have e1 : ∀ᶠ z in 𝓝 (x : ℂ), 0 < (v z).re :=
    continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hvc)
      (by simp only [Function.comp, hvx, ofReal_re]; exact hpos)
  have e2 : ∀ᶠ z in 𝓝 (x : ℂ), |(v z).im| < c * (v z).re := by
    refine ContinuousAt.eventually_lt (f := fun z ↦ |(v z).im|) (g := fun z ↦ c * (v z).re)
      (by fun_prop) (by fun_prop) ?_
    simp only [hvx, ofReal_im, abs_zero, ofReal_re]; positivity
  filter_upwards [(e1.and e2).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z ⟨h1, h2⟩ hz
  have hz0 := ne_zero_of_mem_ntCone hz
  have key : -1 / z - ((-1 / x : ℝ) : ℂ) = (z - x) * v z := by
    simp only [v]; push_cast; field_simp; ring
  have him : (-1 / z).im = ((z - x) * v z).im := by
    rw [← key]; simp
  have hre : (-1 / z).re - (-1 / x) = ((z - x) * v z).re := by
    rw [← key]; simp
  refine ⟨?_, ?_⟩
  · have : (-1 / z).im = z.im / Complex.normSq z := by
      simp [div_eq_mul_inv, Complex.inv_im]
    rw [this]; exact div_ne_zero hz.1 (Complex.normSq_pos.2 hz0).ne'
  · rw [hre, him]
    simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    exact cone_mul_ineq hK h1 hz.2 h2.le

lemma tendsto_neg_inv_ntCone {x : ℝ} (hx : x ≠ 0) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun z : ℂ ↦ -1 / z) (𝓝[ntCone K x] (x : ℂ))
      (𝓝[ntCone (2 * K + 1) (-1 / x)] ((-1 / x : ℝ) : ℂ)) :=
  tendsto_nhdsWithin_of_map (continuousAt_const.div continuousAt_id (ofReal_ne_zero.2 hx))
    (by push_cast; rfl) (eventually_neg_inv_mem_ntCone hx hK)

/-! ### The period relation -/

section Period

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F Ψ : ι → ℂ → ℂ} {N : Matrix ι ι ℂ}

lemma sum_mul_sum_of_sq (hN : N * N = 1) (f : ι → ℂ) (k : ι) :
    ∑ j, N k j * ∑ l, N j l * f l = f k := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, hN, Matrix.one_apply]
  simp

/-- `‖z‖⁻¹ e^{−a/‖z‖} → 0` as `z → 0`. -/
lemma tendsto_inv_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℂ ↦ ‖z‖⁻¹ * Real.exp (-(a * ‖z‖⁻¹))) (𝓝[≠] 0) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun z ↦ ?_
  simp only [Function.comp, pow_one, norm_inv]
  field_simp

/-- **The limit at `0`**: the limit of `Ψ` inside the cones. -/
theorem ntlim_zero (hrel : ∀ k z, z.im ≠ 0 → F k z = Ψ k z + z⁻¹ * ∑ j, N k j * F j (-1 / z))
    {L : ι → ℂ} (hΨ0 : ∀ k, HasNTLimit (Ψ k) 0 (L k))
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| → ‖F k z‖ ≤ C * Real.exp (-(c * |z.im|)))
    (k : ι) : HasNTLimit (F k) 0 (L k) := by
  obtain ⟨C, c, hc, hC⟩ := hdec
  rw [hasNTLimit_iff_nonneg]
  intro K hK
  set A := 1 / (1 + K ^ 2)
  have hA : 0 < A := by positivity
  set S := ∑ j, ‖N k j‖
  have hsub : ntCone K 0 ⊆ {0}ᶜ := fun z hz ↦ ne_zero_of_mem_ntCone hz
  have hE : Tendsto (fun z ↦ z⁻¹ * ∑ j, N k j * F j (-1 / z)) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ))
      (𝓝 0) := by
    have ht := ((tendsto_inv_mul_exp (mul_pos hc hA)).const_mul (|C| * S)).mono_left
      (nhdsWithin_mono _ hsub)
    rw [mul_zero, ofReal_zero] at *
    refine squeeze_zero_norm' ?_ ht
    have hball : ∀ᶠ z in 𝓝[ntCone K 0] (0 : ℂ), ‖z‖ ≤ A :=
      Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.closedBall_mem_nhds (0 : ℂ) hA)) fun z hz ↦ by simpa using hz
    filter_upwards [hball, self_mem_nhdsWithin] with z hzA hz
    have hz0 := ne_zero_of_mem_ntCone hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    -- `|Im(−1/z)| ≥ A/‖z‖ ≥ 1`
    have hre : |z.re| ≤ K * |z.im| := by simpa using hz.2
    have hsq : ‖z‖ ^ 2 ≤ (1 + K ^ 2) * |z.im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have : z.re * z.re ≤ K ^ 2 * |z.im| ^ 2 := by
        rw [← abs_mul_abs_self z.re]; nlinarith [abs_nonneg z.re]
      nlinarith [abs_mul_abs_self z.im]
    have him : (-1 / z).im = z.im / ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [div_eq_mul_inv, Complex.inv_im]
    have hzi : |z.im| ≤ ‖z‖ := abs_im_le_norm z
    have hI : A * ‖z‖⁻¹ ≤ |(-1 / z).im| := by
      rw [him, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2)]
      have hzi0 : 0 < |z.im| := abs_pos.2 hz.1
      rw [show A * ‖z‖⁻¹ = 1 / ((1 + K ^ 2) * ‖z‖) by simp only [A]; field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hI1 : 1 ≤ |(-1 / z).im| := by
      refine le_trans ?_ hI
      rw [le_mul_inv_iff₀ hn]; linarith
    have hb : ∀ j, ‖F j (-1 / z)‖ ≤ |C| * Real.exp (-(c * (A * ‖z‖⁻¹))) := fun j ↦
      (hC j _ hI1).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith))
        (Real.exp_pos _).le (abs_nonneg _))
    rw [norm_mul, norm_inv]
    calc ‖z‖⁻¹ * ‖∑ j, N k j * F j (-1 / z)‖
        ≤ ‖z‖⁻¹ * ∑ j, ‖N k j‖ * (|C| * Real.exp (-(c * (A * ‖z‖⁻¹)))) := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_mul]; gcongr; exact hb j
      _ = |C| * S * (‖z‖⁻¹ * Real.exp (-(c * A * ‖z‖⁻¹))) := by
          rw [← Finset.sum_mul]; simp only [S]; ring_nf
  have h := (hΨ0 k K).add hE
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hrel k z hz.1).symm

/-- **Inversion**: the limits at `−1/x` give those at `x ≠ 0`. -/
theorem ntP_inv (hN : N * N = 1)
    (hrel : ∀ k z, z.im ≠ 0 → F k z = Ψ k z + z⁻¹ * ∑ j, N k j * F j (-1 / z))
    (hΨc : ∀ k (x : ℝ), 0 < x → ContinuousAt (Ψ k) x) {x : ℝ} (hx : x ≠ 0) :
    NTP F (-1 / x) → NTP F x := by
  rintro ⟨ℓ, hℓ⟩
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  rcases hx.lt_or_gt with hneg | hpos
  · -- `x < 0`: `F(z) = −z⁻¹ N (F(−1/z) − Ψ(−1/z))`
    have hy : 0 < -1 / x := by
      rw [neg_div, neg_pos]; exact div_neg_of_pos_of_neg one_pos hneg
    refine ⟨fun k ↦ -(x : ℂ)⁻¹ * ∑ j, N k j * (ℓ j - Ψ j ((-1 / x : ℝ) : ℂ)), fun k ↦ ?_⟩
    rw [hasNTLimit_iff_nonneg]
    intro K hK
    have hw := tendsto_neg_inv_ntCone hx hK
    have hF : ∀ j, Tendsto (fun z ↦ F j (-1 / z)) (𝓝[ntCone K x] (x : ℂ)) (𝓝 (ℓ j)) :=
      fun j ↦ (hℓ j (2 * K + 1)).comp hw
    have hP : ∀ j, Tendsto (fun z ↦ Ψ j (-1 / z)) (𝓝[ntCone K x] (x : ℂ))
        (𝓝 (Ψ j ((-1 / x : ℝ) : ℂ))) :=
      fun j ↦ ((hΨc j _ hy).tendsto.comp (hw.mono_right nhdsWithin_le_nhds))
    have hinv : Tendsto (fun z : ℂ ↦ -z⁻¹) (𝓝[ntCone K x] (x : ℂ)) (𝓝 (-(x : ℂ)⁻¹)) :=
      ((continuousAt_inv₀ hx').tendsto.neg).mono_left nhdsWithin_le_nhds
    have h := hinv.mul (tendsto_finsetSum Finset.univ fun j _ ↦
      ((hF j).sub (hP j)).const_mul (N k j))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 := ne_zero_of_mem_ntCone hz
    have hwim : (-1 / z).im ≠ 0 := by
      have : (-1 / z).im = z.im / Complex.normSq z := by
        simp [div_eq_mul_inv, Complex.inv_im]
      rw [this]; exact div_ne_zero hz.1 (Complex.normSq_pos.2 hz0).ne'
    have e : ∀ j, F j (-1 / z) - Ψ j (-1 / z) = -z * ∑ l, N j l * F l z := by
      intro j
      rw [hrel j _ hwim, show -1 / (-1 / z) = z by field_simp,
        show (-1 / z)⁻¹ = -z by rw [inv_div]; ring]
      ring
    simp_rw [e]
    have : ∑ j, N k j * (-z * ∑ l, N j l * F l z) = -z * ∑ j, N k j * ∑ l, N j l * F l z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this, sum_mul_sum_of_sq hN]
    field_simp
  · refine ⟨fun k ↦ Ψ k x + (x : ℂ)⁻¹ * ∑ j, N k j * ℓ j, fun k ↦ ?_⟩
    rw [hasNTLimit_iff_nonneg]
    intro K hK
    have hw := tendsto_neg_inv_ntCone hx hK
    have hF : ∀ j, Tendsto (fun z ↦ F j (-1 / z)) (𝓝[ntCone K x] (x : ℂ)) (𝓝 (ℓ j)) :=
      fun j ↦ (hℓ j (2 * K + 1)).comp hw
    have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[ntCone K x] (x : ℂ)) (𝓝 (x : ℂ)⁻¹) :=
      (continuousAt_inv₀ hx').tendsto.mono_left nhdsWithin_le_nhds
    have h := ((hΨc k x hpos).tendsto.mono_left nhdsWithin_le_nhds).add
      (hinv.mul (tendsto_finsetSum Finset.univ fun j _ ↦ (hF j).const_mul (N k j)))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hrel k z hz.1).symm

/-- **Limits at the rationals.** Under the period relation `F(z) = Ψ(z) + z⁻¹NF(−1/z)`
(`N² = 1`, `Ψ` continuous on the positive reals with a limit at `0` inside the cones),
`F(z + 1) = DF(z)` (`D` diagonal, invertible) and `F = O(e^{−c|Im z|})` for `|Im z| ≥ 1`, at
every rational `p/q` all components of `F` have limits inside every double cone. -/
theorem ntlim_rational {d : ι → ℂ} (hd : ∀ k, d k ≠ 0)
    (hper : ∀ k z, z.im ≠ 0 → F k (z + 1) = d k * F k z) (hN : N * N = 1)
    (hrel : ∀ k z, z.im ≠ 0 → F k z = Ψ k z + z⁻¹ * ∑ j, N k j * F j (-1 / z))
    (hΨc : ∀ k (x : ℝ), 0 < x → ContinuousAt (Ψ k) x) {L : ι → ℂ}
    (hΨ0 : ∀ k, HasNTLimit (Ψ k) 0 (L k))
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| → ‖F k z‖ ≤ C * Real.exp (-(c * |z.im|)))
    (x : ℚ) : NTP F x := by
  have h0 : NTP F 0 := ⟨L, ntlim_zero hrel hΨ0 hdec⟩
  have hint : ∀ a : ℤ, NTP F a := fun a ↦ by
    have := (ntP_add_int hd hper (x := 0) a).1 h0; simpa using this
  suffices H : ∀ q : ℕ, ∀ p : ℤ, 0 < q → NTP F ((p : ℝ) / q) by
    have := H x.den x.num x.pos
    rwa [show ((x.num : ℝ) / x.den) = ((x : ℚ) : ℝ) by
      rw [Rat.cast_def]] at this
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hdec' : p % q + q * (p / q) = p := by
      have := Int.mul_ediv_add_emod p q; linarith
    set r := p % q
    set a := p / q
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hrq : r < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    have hx : (p : ℝ) / q = (r : ℝ) / q + a := by
      rw [← hdec']; push_cast; field_simp
    rw [hx, ← ntP_add_int hd hper a]
    rcases hr0.lt_or_eq with hr | hr
    · have hrx : (r : ℝ) / q ≠ 0 := by
        have : (0 : ℝ) < r := by exact_mod_cast hr
        positivity
      refine ntP_inv hN hrel hΨc hrx ?_
      have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have := ih r.toNat (by omega) (-(q : ℤ)) (by omega)
      rwa [show ((-(q : ℤ) : ℤ) : ℝ) / (r.toNat : ℕ) = -1 / ((r : ℝ) / q) by
        rw [show ((r.toNat : ℕ) : ℝ) = (r : ℝ) by exact_mod_cast hrn]
        have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
        push_cast; field_simp] at this
    · rw [← hr]; simpa using h0

end Period

end QSeries.Analytic
