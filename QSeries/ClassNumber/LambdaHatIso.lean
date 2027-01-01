module

public import QSeries.Indefinite.ErrorFunction
public import QSeries.Indefinite.GaussPoisson
public import QSeries.IndefTwo.Factor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# The isotropic line of the completed `min`-series: `Σ_a |a| erfc` and `ζ(2)`

For `s > 0` let `k_s(a) = |a|(1 − E(s|a|)) − e^{−πs²a²}/(πs)` (`isoTerm`, `E = erfE`). This is the
contribution of the isotropic line `b = 0` in the limit `Ψ̂_ε → Ψ̂` (`LambdaHatLimit`).
The derivative trick `∂_s k_s(a) = e^{−πs²a²}/(πs²)` (`hasDerivAt_isoTerm`) and Jacobi's theta
inversion give

* `tsum_isoTerm`: `Σ_{a∈ℤ} k_s(a) = −1/(2πs²) − Σ_{n≥1} (1 − e^{−πn²/s²})/(π²n²)`;
* `tendsto_tsum_isoTerm`: `Σ_a k_s(a) + 1/(2πs²) → −1/6` as `s → 0⁺` (from `ζ(2) = π²/6`);
* `tendsto_theta_sub`: `(Σ_a e^{−πs²a²} − 1/s)/s → 0` as `s → 0⁺`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology QSeries.Indefinite

namespace QSeries.ClassNumber

/-- `k_s(a) = |a|(1 − E(s|a|)) − e^{−πs²a²}/(πs)`. -/
def isoTerm (s : ℝ) (a : ℤ) : ℝ :=
  |(a : ℝ)| * (1 - erfE (s * |(a : ℝ)|)) - rexp (-π * s ^ 2 * (a : ℝ) ^ 2) / (π * s)

/-- `(1 − e^{−π(n+1)²/s²})/(π²(n+1)²)`. -/
def isoTail (s : ℝ) (n : ℕ) : ℝ :=
  (1 - rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2)) / (π ^ 2 * ((n : ℝ) + 1) ^ 2)

/-- The closed form `−1/(2πs²) − Σ_{n≥1} (1 − e^{−πn²/s²})/(π²n²)` of `Σ_a k_s(a)`. -/
def isoRHS (s : ℝ) : ℝ := -1 / (2 * π * s ^ 2) - ∑' n, isoTail s n

lemma summable_exp_int_sq {c : ℝ} (hc : 0 < c) : Summable fun a : ℤ ↦ rexp (-c * (a : ℝ) ^ 2) := by
  have := summable_gauss1 (div_pos hc pi_pos) one_ne_zero 0
  refine this.congr fun a ↦ ?_
  congr 1; field_simp; ring

lemma summable_abs_mul_exp_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun a : ℤ ↦ |(a : ℝ)| * rexp (-c * (a : ℝ) ^ 2) := by
  have := QSeries.IndefTwo.summable_abs_gauss1 (div_pos hc pi_pos) 0
  refine this.congr fun a ↦ ?_
  simp only [zero_add]
  congr 2; field_simp

lemma summable_exp_nat_succ_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ rexp (-c * ((n : ℝ) + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (exp_pos (-c)).le
      ((Real.exp_lt_exp.2 (show -c < 0 by linarith)).trans_eq Real.exp_zero))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

lemma summable_inv_sq_succ : Summable fun n : ℕ ↦ 1 / (π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (hasSum_zeta_two.summable)
  refine (h.mul_left (1 / π ^ 2)).congr fun n ↦ ?_
  push_cast
  field_simp

lemma hasSum_inv_sq_succ : HasSum (fun n : ℕ ↦ 1 / (π ^ 2 * ((n : ℝ) + 1) ^ 2)) (1 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have := h.mul_left (1 / π ^ 2)
  have hπ : π ≠ 0 := pi_ne_zero
  convert this using 1
  · funext n; field_simp
  · field_simp

/-! ### Derivatives -/

lemma hasDerivAt_isoTerm (a : ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ isoTerm s a) (rexp (-π * s ^ 2 * (a : ℝ) ^ 2) / (π * s ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ erfE (s * |(a : ℝ)|))
      (2 * rexp (-π * (s * |(a : ℝ)|) ^ 2) * |(a : ℝ)|) s :=
    (hasDerivAt_erfE _).comp s ((hasDerivAt_id s).mul_const _ |>.congr_deriv (by simp))
  have h2 : HasDerivAt (fun s : ℝ ↦ rexp (-π * s ^ 2 * (a : ℝ) ^ 2))
      (rexp (-π * s ^ 2 * (a : ℝ) ^ 2) * (-π * (2 * s) * (a : ℝ) ^ 2)) s := by
    have := ((((hasDerivAt_pow 2 s).const_mul (-π)).mul_const ((a : ℝ) ^ 2))).exp
    convert this using 1; push_cast; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ π * s) π s := by
    simpa using (hasDerivAt_id s).const_mul π
  have hps : π * s ≠ 0 := (mul_pos pi_pos hs).ne'
  have h := ((h1.const_sub 1).const_mul |(a : ℝ)|).sub (h2.div h3 hps)
  refine h.congr_deriv ?_
  have ha : |(a : ℝ)| ^ 2 = (a : ℝ) ^ 2 := sq_abs _
  have e1 : rexp (-π * (s * |(a : ℝ)|) ^ 2) = rexp (-π * s ^ 2 * (a : ℝ) ^ 2) := by
    rw [mul_pow, ha]; ring_nf
  have e2 : |(a : ℝ)| * -(2 * rexp (-π * s ^ 2 * (a : ℝ) ^ 2) * |(a : ℝ)|) =
      -(2 * rexp (-π * s ^ 2 * (a : ℝ) ^ 2) * (a : ℝ) ^ 2) := by rw [← ha]; ring
  rw [e1, e2]
  field_simp
  ring

lemma hasDerivAt_isoTail (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ isoTail s n) (-(2 * rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2) / (π * s ^ 3)))
      s := by
  set m : ℝ := (n : ℝ) + 1
  have hs2 : s ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ -π * m ^ 2 / s ^ 2) (2 * π * m ^ 2 / s ^ 3) s := by
    have := (hasDerivAt_pow 2 s).inv hs2
    have := this.const_mul (-π * m ^ 2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · field_simp; push_cast; ring
    · simp [div_eq_mul_inv]
  have h := (h1.exp.const_sub 1).div_const (π ^ 2 * m ^ 2)
  refine h.congr_deriv ?_
  have hm : m ≠ 0 := by positivity
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp

/-! ### Bounds and summability -/

lemma abs_isoTerm_le (a : ℤ) {s₀ s : ℝ} (h₀ : 0 < s₀) (hs : s₀ ≤ s) :
    |isoTerm s a| ≤ |(a : ℝ)| * rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) +
      rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) / (π * s₀) := by
  have hs0 : 0 < s := h₀.trans_le hs
  have hx : 0 ≤ s * |(a : ℝ)| := by positivity
  have he : rexp (-π * (s * |(a : ℝ)|) ^ 2) ≤ rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    rw [mul_pow, sq_abs]
    have : s₀ ^ 2 ≤ s ^ 2 := by gcongr
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (a : ℝ)))
      pi_pos.le
    linarith
  have he2 : rexp (-π * s ^ 2 * (a : ℝ) ^ 2) ≤ rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : s₀ ^ 2 ≤ s ^ 2 := by gcongr
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (a : ℝ)))
      pi_pos.le
    linarith
  have h1 : 0 ≤ 1 - erfE (s * |(a : ℝ)|) := by linarith [erfE_le_one (s * |(a : ℝ)|)]
  have h2 : 1 - erfE (s * |(a : ℝ)|) ≤ rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) :=
    (one_sub_erfE_le hx).trans he
  have h3 : rexp (-π * s ^ 2 * (a : ℝ) ^ 2) / (π * s) ≤
      rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) / (π * s₀) := by
    gcongr
  have h4 : 0 ≤ rexp (-π * s ^ 2 * (a : ℝ) ^ 2) / (π * s) := by positivity
  rw [isoTerm, abs_le]
  constructor
  · have : 0 ≤ |(a : ℝ)| * (1 - erfE (s * |(a : ℝ)|)) := mul_nonneg (abs_nonneg _) h1
    have : 0 ≤ |(a : ℝ)| * rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) := by positivity
    linarith
  · have : |(a : ℝ)| * (1 - erfE (s * |(a : ℝ)|)) ≤
        |(a : ℝ)| * rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith

lemma summable_isoBound {s₀ : ℝ} (h₀ : 0 < s₀) :
    Summable fun a : ℤ ↦ |(a : ℝ)| * rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) +
      rexp (-(π * s₀ ^ 2) * (a : ℝ) ^ 2) / (π * s₀) :=
  (summable_abs_mul_exp_int_sq (by positivity)).add
    ((summable_exp_int_sq (by positivity)).div_const _)

lemma summable_isoTerm {s : ℝ} (hs : 0 < s) : Summable fun a : ℤ ↦ isoTerm s a :=
  Summable.of_norm_bounded (summable_isoBound hs) fun a ↦ by
    rw [Real.norm_eq_abs]; exact abs_isoTerm_le a hs le_rfl

lemma isoTail_le (s : ℝ) (n : ℕ) : |isoTail s n| ≤ 1 / (π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  have he := exp_pos (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2)
  have he1 : rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ π * ((n : ℝ) + 1) ^ 2 / s ^ 2 := by positivity
    rw [neg_mul, neg_div]; linarith
  rw [isoTail, abs_div, abs_of_pos (by positivity : (0 : ℝ) < π ^ 2 * ((n : ℝ) + 1) ^ 2)]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma summable_isoTail (s : ℝ) : Summable fun n ↦ isoTail s n :=
  Summable.of_norm_bounded summable_inv_sq_succ fun n ↦ by
    rw [Real.norm_eq_abs]; exact isoTail_le s n

/-! ### The theta inversion -/

/-- `Σ_{a∈ℤ} e^{−πs²a²} = s⁻¹(1 + 2Σ_{n≥1} e^{−πn²/s²})`. -/
theorem tsum_exp_int_sq_eq {s : ℝ} (hs : 0 < s) :
    ∑' a : ℤ, rexp (-π * s ^ 2 * (a : ℝ) ^ 2) =
      (1 + 2 * ∑' n : ℕ, rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2)) / s := by
  have h := Real.tsum_exp_neg_mul_int_sq (pow_pos hs 2)
  have hr : (s ^ 2) ^ (1 / 2 : ℝ) = s := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  rw [hr] at h
  rw [h]
  have hsum : Summable fun n : ℤ ↦ rexp (-π / s ^ 2 * (n : ℝ) ^ 2) := by
    have := summable_exp_int_sq (c := π / s ^ 2) (by positivity)
    refine this.congr fun n ↦ ?_; congr 1; ring
  have h1 : Summable fun n : ℕ ↦ rexp (-π / s ^ 2 * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
    hsum.comp_injective (fun x y hxy ↦ by simpa using hxy)
  have h2 : Summable fun n : ℕ ↦ rexp (-π / s ^ 2 * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) :=
    hsum.comp_injective (fun x y hxy ↦ by simpa using hxy)
  rw [tsum_of_add_one_of_neg_add_one (by exact_mod_cast h1) (by exact_mod_cast h2)]
  have e : ∀ n : ℕ, rexp (-π / s ^ 2 * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) =
      rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2) := fun n ↦ by push_cast; ring_nf
  have e' : ∀ n : ℕ, rexp (-π / s ^ 2 * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
      rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2) := fun n ↦ by push_cast; ring_nf
  simp only [e, e']
  simp
  ring

/-! ### The closed form -/

lemma hasDerivAt_tsum_isoTerm {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ ∑' a, isoTerm s a)
      ((∑' a : ℤ, rexp (-π * s ^ 2 * (a : ℝ) ^ 2)) / (π * s ^ 2)) s := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hu : Summable fun a : ℤ ↦ rexp (-(π * (s / 2) ^ 2) * (a : ℝ) ^ 2) / (π * (s / 2) ^ 2) :=
    (summable_exp_int_sq (by positivity)).div_const _
  have := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (g := fun a s ↦ isoTerm s a) (g' := fun a s ↦ rexp (-π * s ^ 2 * (a : ℝ) ^ 2) / (π * s ^ 2))
    (fun a y hy ↦ hasDerivAt_isoTerm a (hs2.trans hy)) (fun a y hy ↦ ?_)
    (show s ∈ Set.Ioi (s / 2) by simp; linarith) (summable_isoTerm hs)
    (show s ∈ Set.Ioi (s / 2) by simp; linarith)
  · rw [tsum_div_const] at this; exact this
  · have hy' : s / 2 < y := hy
    have hy0 : 0 < y := hs2.trans hy'
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : (s / 2) ^ 2 ≤ y ^ 2 := by gcongr
    gcongr
    have := mul_le_mul_of_nonneg_left hle pi_pos.le
    linarith

lemma hasDerivAt_isoRHS {s : ℝ} (hs : 0 < s) :
    HasDerivAt isoRHS ((1 + 2 * ∑' n : ℕ, rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2)) / (π * s ^ 3))
      s := by
  have hs2 : 0 < s / 2 := half_pos hs
  set U := Set.Ioo (s / 2) (2 * s)
  have hu : Summable fun n : ℕ ↦
      2 * rexp (-(π / (2 * s) ^ 2) * ((n : ℝ) + 1) ^ 2) / (π * (s / 2) ^ 3) :=
    ((summable_exp_nat_succ_sq (by positivity)).mul_left 2).div_const _
  have hT := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun n s ↦ isoTail s n)
    (g' := fun n s ↦ -(2 * rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2) / (π * s ^ 3)))
    (fun n y hy ↦ hasDerivAt_isoTail n (hs2.trans hy.1)) (fun n y hy ↦ ?_)
    (show s ∈ U by simp [U]; constructor <;> linarith) (summable_isoTail s)
    (show s ∈ U by simp [U]; constructor <;> linarith)
  · have h1 : HasDerivAt (fun s : ℝ ↦ -1 / (2 * π * s ^ 2)) (1 / (π * s ^ 3)) s := by
      have hs2' : (2 * π * s ^ 2) ≠ 0 := by positivity
      have := ((hasDerivAt_pow 2 s).const_mul (2 * π)).inv hs2'
      have := this.neg
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      · field_simp; push_cast; ring
      · simp [div_eq_mul_inv]
    have h := h1.sub hT
    refine h.congr_deriv ?_
    rw [tsum_neg, tsum_div_const, tsum_mul_left]
    field_simp
    ring
  · obtain ⟨hy1, hy2⟩ := hy
    have hy0 : 0 < y := hs2.trans hy1
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    · have h4 : y ^ 2 ≤ (2 * s) ^ 2 := by gcongr
      have hm : 0 ≤ π * ((n : ℝ) + 1) ^ 2 := by positivity
      rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, mul_comm]
      gcongr

lemma tendsto_exp_div_atTop (c : ℝ) :
    Tendsto (fun s : ℝ ↦ rexp (-π * s ^ 2 * c ^ 2) / (π * s)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun s : ℝ ↦ 1 / (π * s)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop pi_pos)).congr fun s ↦ ?_
    simp [one_div]
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_gt_atTop 0] with s hs
    positivity
  · filter_upwards [eventually_gt_atTop 0] with s hs
    gcongr
    rw [Real.exp_le_one_iff]
    have := sq_nonneg s; have := sq_nonneg c
    have : 0 ≤ π * s ^ 2 * c ^ 2 := by positivity
    linarith

lemma tendsto_isoTerm_atTop (a : ℤ) : Tendsto (fun s ↦ isoTerm s a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ |(a : ℝ)| * (1 - erfE (s * |(a : ℝ)|))) atTop (𝓝 0) := by
    by_cases ha : a = 0
    · simp [ha]
    · have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
      have : Tendsto (fun s : ℝ ↦ erfE (s * |(a : ℝ)|)) atTop (𝓝 1) :=
        tendsto_erfE_atTop.comp (tendsto_id.atTop_mul_const hpos)
      simpa using (this.const_sub 1).const_mul |(a : ℝ)|
  simpa [isoTerm] using h1.sub (tendsto_exp_div_atTop (a : ℝ))

lemma tendsto_tsum_isoTerm_atTop : Tendsto (fun s ↦ ∑' a, isoTerm s a) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (summable_isoBound one_pos)
    (f := fun s a ↦ isoTerm s a) (g := fun _ ↦ (0 : ℝ)) tendsto_isoTerm_atTop ?_
  · simpa using h
  · filter_upwards [eventually_ge_atTop 1] with s hs a
    rw [Real.norm_eq_abs]
    exact abs_isoTerm_le a one_pos hs

lemma tendsto_isoRHS_atTop : Tendsto isoRHS atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ -1 / (2 * π * s ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun s : ℝ ↦ 2 * π * s ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp this).const_mul (-1)
  have h2 : Tendsto (fun s ↦ ∑' n, isoTail s n) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) summable_inv_sq_succ
      (f := fun s n ↦ isoTail s n) (g := fun _ ↦ (0 : ℝ)) (fun n ↦ ?_)
      (Eventually.of_forall fun s n ↦ by rw [Real.norm_eq_abs]; exact isoTail_le s n)
    · simpa using h
    · have hq : Tendsto (fun s : ℝ ↦ -π * ((n : ℝ) + 1) ^ 2 / s ^ 2) atTop (𝓝 0) := by
        have : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
        have h' := this.const_mul (-π * ((n : ℝ) + 1) ^ 2)
        rw [mul_zero] at h'
        exact h'.congr fun s ↦ by simp [div_eq_mul_inv]
      have he : Tendsto (fun s : ℝ ↦ rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2)) atTop (𝓝 1) := by
        have := (Real.continuous_exp.tendsto 0).comp hq
        rw [Real.exp_zero] at this
        exact this
      have := (he.const_sub 1).div_const (π ^ 2 * ((n : ℝ) + 1) ^ 2)
      rw [sub_self, zero_div] at this
      exact this
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

/-- **The closed form of the isotropic line sum**:
`Σ_{a∈ℤ} k_s(a) = −1/(2πs²) − Σ_{n≥1} (1 − e^{−πn²/s²})/(π²n²)` for `s > 0`. -/
theorem tsum_isoTerm {s : ℝ} (hs : 0 < s) : ∑' a, isoTerm s a = isoRHS s := by
  set F : ℝ → ℝ := fun s ↦ ∑' a, isoTerm s a - isoRHS s
  have hF : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F 0 x := fun x hx ↦ by
    have hx' : 0 < x := hx
    have h := (hasDerivAt_tsum_isoTerm hx').sub (hasDerivAt_isoRHS hx')
    refine h.congr_deriv ?_
    rw [tsum_exp_int_sq_eq hx']
    field_simp
    ring
  have hconst : ∀ x ∈ Set.Ioi (0 : ℝ), F x = F s := fun x hx ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy ↦ (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hF y hy).deriv) hx hs
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_tsum_isoTerm_atTop.sub tendsto_isoRHS_atTop
  have hlim' : Tendsto F atTop (𝓝 (F s)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact (hconst x hx).symm)
  have := tendsto_nhds_unique hlim' hlim
  simp only [F] at this
  linarith

/-! ### The limit `s → 0⁺` -/

lemma tendsto_exp_neg_div_sq_nhdsGT (m : ℝ) (hm : 0 < m) :
    Tendsto (fun s : ℝ ↦ rexp (-m / s ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact pow_pos hs 2
  have h2 : Tendsto (fun s : ℝ ↦ -m / s ^ 2) (𝓝[>] 0) atBot := by
    have := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hm
    have := tendsto_neg_atTop_atBot.comp this
    refine this.congr fun s ↦ ?_
    simp [div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp h2

/-- `Σ_{n≥1} (1 − e^{−πn²/s²})/(π²n²) → 1/6` as `s → 0⁺`. -/
lemma tendsto_tsum_isoTail : Tendsto (fun s ↦ ∑' n, isoTail s n) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  rw [← hasSum_inv_sq_succ.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence summable_inv_sq_succ (fun n ↦ ?_)
    (Eventually.of_forall fun s n ↦ by rw [Real.norm_eq_abs]; exact isoTail_le s n)
  have h := tendsto_exp_neg_div_sq_nhdsGT (π * ((n : ℝ) + 1) ^ 2) (by positivity)
  have := (h.const_sub 1).div_const (π ^ 2 * ((n : ℝ) + 1) ^ 2)
  simpa [isoTail, neg_mul, neg_div] using this

/-- **The isotropic line sum as `s → 0⁺`**: `Σ_a k_s(a) + 1/(2πs²) → −1/6`. -/
theorem tendsto_tsum_isoTerm :
    Tendsto (fun s ↦ ∑' a, isoTerm s a + 1 / (2 * π * s ^ 2)) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  have h := tendsto_tsum_isoTail.neg
  refine (h.congr' ?_).trans (by norm_num)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [tsum_isoTerm hs, isoRHS]
  ring

/-- `(1/s²)·e^{−πm/s²} ≤ (2/π)·e^{−πm/2}` for `0 < s ≤ 1`, `m ≥ 1`. -/
lemma inv_sq_mul_exp_le {s m : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hm : 1 ≤ m) :
    rexp (-π * m / s ^ 2) / s ^ 2 ≤ 2 / π * rexp (-π * m / 2) := by
  set u := 1 / s ^ 2 with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity), one_mul]; nlinarith
  have e1 : rexp (-π * m / s ^ 2) / s ^ 2 = u * rexp (-π * m * u) := by
    rw [hu]; field_simp
  rw [e1]
  have h1 : rexp (-π * m * u) ≤ rexp (-π * u / 2) * rexp (-π * m / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have h0 : 0 ≤ m * u - u / 2 - m / 2 := by nlinarith
    have := mul_nonneg pi_pos.le h0
    nlinarith
  have h2 : u * rexp (-π * u / 2) ≤ 2 / π := by
    have := Real.add_one_le_exp (π * u / 2)
    have hpos := exp_pos (π * u / 2)
    rw [show -π * u / 2 = -(π * u / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ hpos pi_pos]
    nlinarith [pi_pos]
  calc u * rexp (-π * m * u) ≤ u * (rexp (-π * u / 2) * rexp (-π * m / 2)) := by gcongr
    _ = (u * rexp (-π * u / 2)) * rexp (-π * m / 2) := by ring
    _ ≤ 2 / π * rexp (-π * m / 2) := by gcongr

/-- **Theta inversion at the cusp**: `(Σ_{a∈ℤ} e^{−πs²a²} − 1/s)/s → 0` as `s → 0⁺`. -/
theorem tendsto_theta_sub :
    Tendsto (fun s ↦ (∑' a : ℤ, rexp (-π * s ^ 2 * (a : ℝ) ^ 2) - 1 / s) / s) (𝓝[>] 0)
      (𝓝 0) := by
  have hb : Summable fun n : ℕ ↦ 2 * (2 / π * rexp (-π * ((n : ℝ) + 1) ^ 2 / 2)) := by
    refine ((summable_exp_nat_succ_sq (c := π / 2) (by positivity)).mul_left (2 / π)).mul_left 2
      |>.congr fun n ↦ ?_
    congr 3; ring
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ)) hb
    (f := fun (s : ℝ) (n : ℕ) ↦ 2 * (rexp (-π * ((n : ℝ) + 1) ^ 2 / s ^ 2) / s ^ 2))
    (g := fun _ ↦ (0 : ℝ)) (fun n ↦ ?_) ?_
  · simp only [tsum_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [tsum_exp_int_sq_eq hs, tsum_mul_left, tsum_div_const]
    field_simp
    ring
  · -- pointwise
    have hm : 0 < π * ((n : ℝ) + 1) ^ 2 := by positivity
    have h1 : Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        exact pow_pos hs 2
    have h2 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (h1.const_mul_atTop hm)
    have h3 := (h2.const_mul (2 / (π * ((n : ℝ) + 1) ^ 2)))
    simp only [mul_zero] at h3
    refine h3.congr fun s ↦ ?_
    simp only [Function.comp, pow_one]
    rw [div_eq_mul_inv (rexp _)]
    field_simp
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs n
    obtain ⟨hs0, hs1⟩ := hs
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    have hm : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := inv_sq_mul_exp_le hs0 hs1.le hm
    convert this using 2

end QSeries.ClassNumber
