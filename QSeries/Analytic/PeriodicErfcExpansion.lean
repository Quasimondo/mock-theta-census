module

public import QSeries.Analytic.PeriodicGaussExpansion
public import QSeries.Indefinite.ErfcComplex
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# All-orders expansions of periodic sums `Σ σ_k f(√t(k+1))` for entire `f`; the erfc case

For `σ` of period `P > 0` with `Σ_{r<P} σ_r = 0`:

* `periodicL_odd_eq_zero`: if `σ` is odd (`σ_{P−1} = 0`, `σ_{P−2−r} = −σ_r`, i.e.
  `χ(P − n) = −χ(n)` for `χ(n) = σ_{n−1}`), then `L(−(2j+1), σ) = 0` (`periodicL`; Bernoulli
  reflection `B_m(1 − x) = (−1)ᵐB_m(x)`);
* `periodic_entire_expansion`: for entire `f` with `ExpDecayDisc f C` and `L(−(2j+1), σ) = 0`,
  `Σ_{k≥0} σ_k f(√t(k+1)) = Σ_{j<K} L(−2j, σ)f⁽²ʲ⁾(0)/(2j)!·tʲ + O(t^K)` on `0 < t ≤ 1`
  (the proof of `periodic_gauss_expansion` with a general `f`);
* `erfcGauss z = e^{z²}·erfcC(√(2/π)z)` (`= e^{z²}erfc(√2 z)`) is entire, decays like
  `2e^{π+4}e^{−X}` on the discs `|z − X| ≤ 1` (`erfcGauss_decay`), and its even derivatives at
  `0` are those of `e^{z²}` (`erfcGauss + erfcGauss(−·) = 2e^{z²}`);
* `periodic_erfc_expansion`: for odd `σ`,
  `Σ_{k≥0} σ_k e^{t(k+1)²}erfcC(√(2t/π)(k+1)) = Σ_{j<K} L(−2j, σ)tʲ/j! + O(t^K)`.

The last sum is the erfc series of the non-holomorphic part of a Zwegers completion at the cusp
(its expansion has the signs of `Σ σ_k e^{+t(k+1)²}`, opposite to `periodic_gauss_expansion`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Finset QSeries.Indefinite
open scoped Nat Real

noncomputable section

namespace QSeries.Analytic

/-- For odd `σ` (`σ_{P−1} = 0`, `σ_{P−2−r} = −σ_r`), `L(−(2j+1), σ) = 0`. -/
theorem periodicL_odd_eq_zero {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (h0 : σ (P - 1) = 0)
    (hneg : ∀ r, r < P - 1 → σ (P - 2 - r) = -σ r) (j : ℕ) : periodicL σ P (2 * j + 1) = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, P = N + 1 := ⟨P - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 hneg
  rw [periodicL]
  set g : ℕ → ℂ := fun r ↦
    σ r * ((bernoulliFun (2 * j + 1 + 1) ((r + 1 : ℝ) / (N + 1 : ℕ)) : ℝ) : ℂ)
  have hS : ∑ r ∈ range (N + 1), g r = ∑ r ∈ range N, g r := by
    rw [sum_range_succ, show g N = 0 by simp [g, h0], add_zero]
  have hR : ∑ r ∈ range N, g r = -∑ r ∈ range N, g r := by
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr' := mem_range.1 hr
    simp only [g]
    have hn := hneg r hr'
    rw [show N + 1 - 2 - r = N - 1 - r by omega] at hn
    rw [hn]
    have hx : (((N - 1 - r : ℕ) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) =
        1 - ((r : ℝ) + 1) / ((N + 1 : ℕ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    rw [hx, bernoulliFun_eval_one_sub, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]
    simp
  have : ∑ r ∈ range N, g r = 0 := by linear_combination hR / 2
  rw [hS, this, mul_zero]

/-- **All-orders expansion of `Σ σ_k f(√t(k+1))`.** For `σ` of period `P > 0` with
`Σ_{r<P} σ_r = 0` and `L(−(2j+1), σ) = 0` for all `j`, and entire `f` with `ExpDecayDisc f C₀`,
for every `K` there is `C` with, for `0 < t ≤ 1`,
`|Σ_{k≥0} σ_k f(√t(k+1)) − Σ_{j<K} L(−2j, σ)f⁽²ʲ⁾(0)/(2j)!·tʲ| ≤ C·t^K`. -/
theorem periodic_entire_expansion {f : ℂ → ℂ} {C₀ : ℝ} (hf : Differentiable ℂ f)
    (hC : ExpDecayDisc f C₀) {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, σ (k + P) = σ k) (hmean : ∑ r ∈ range P, σ r = 0)
    (hodd : ∀ j, periodicL σ P (2 * j + 1) = 0) (K : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' k : ℕ, σ k * f ((√t * ((k : ℝ) + 1) : ℝ) : ℂ) -
        ∑ j ∈ range K, periodicL σ P (2 * j) * iteratedDeriv (2 * j) f 0 / ((2 * j)! : ℂ) *
          (t : ℂ) ^ j‖ ≤ C * t ^ K := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨M, hM0, hEM⟩ := hasSum_eulerMaclaurin_entire (K := 2 * K + 1) (by omega)
  set α : ℕ → ℝ := fun r ↦ min 1 ((r + 1 : ℝ) / P) with hα
  have hαI : ∀ r, α r ∈ Icc (0 : ℝ) 1 := fun r ↦ ⟨le_min zero_le_one (by positivity),
    min_le_left _ _⟩
  have hαr : ∀ r ∈ range P, α r = (r + 1 : ℝ) / P := by
    intro r hr
    have : (r + 1 : ℝ) ≤ P := by exact_mod_cast Finset.mem_range.1 hr
    exact min_eq_right ((div_le_one (by exact_mod_cast hP)).2 this)
  set S : ℝ := ∑ r ∈ range P, ‖σ r‖
  set c : ℕ → ℂ := fun j ↦ periodicL σ P (2 * j) * iteratedDeriv (2 * j) f 0 / ((2 * j)! : ℂ)
    with hc
  refine ⟨‖c K‖ + S * (M * C₀ * (P : ℝ) ^ (2 * K)), fun t ht ht1 ↦ ?_⟩
  set h : ℝ := P * √t with hh
  have hh0 : 0 < h := by positivity
  have hsq : h ^ 2 = (P : ℝ) ^ 2 * t := by rw [hh, mul_pow, Real.sq_sqrt ht.le]
  have H := fun r ↦ hEM f C₀ hf hC (α r) (hαI r) h hh0
  choose ρ hρ hS using H
  have hsum0 : Summable fun k : ℕ ↦ σ k * f ((√t * ((k : ℝ) + 1) : ℝ) : ℂ) := by
    have hs := summable_of_decay hC (α := 1) zero_le_one (Real.sqrt_pos.2 ht)
    refine Summable.of_norm_bounded (hs.norm.mul_left S) fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (periodicGauss_norm_le hP hper k) le_rfl (norm_nonneg _)
      (Finset.sum_nonneg fun r _ ↦ norm_nonneg _)
  have hsplit : ∑' k : ℕ, σ k * f ((√t * ((k : ℝ) + 1) : ℝ) : ℂ) =
      ∑ r ∈ range P, σ r * ((h : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x) - ∑ k ∈ range (2 * K + 1),
        ((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) * ((h : ℂ) ^ k * iteratedDeriv k f 0)
        + ρ r) := by
    rw [Nat.sumByResidueClasses hsum0 P, sum_zmod_val (fun r ↦ ∑' m : ℕ, σ (r + P * m) *
        f ((√t * (((r + P * m : ℕ) : ℝ) + 1) : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← (hS r).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [periodicGauss_mod hper]
    have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    have e : √t * (((r + P * m : ℕ) : ℝ) + 1) = h * (m + α r) := by
      rw [hαr r hr, hh]; push_cast; field_simp; ring
    rw [e]
  have hcoef : ∑ r ∈ range P, σ r * -(∑ k ∈ range (2 * K + 1),
      ((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) * ((h : ℂ) ^ k * iteratedDeriv k f 0)) =
      ∑ j ∈ range (K + 1), c j * (t : ℂ) ^ j := by
    simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    have key : ∀ k, -∑ r ∈ range P, σ r * (((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) *
        ((h : ℂ) ^ k * iteratedDeriv k f 0)) =
        periodicL σ P k * iteratedDeriv k f 0 / (k ! : ℂ) * ((√t : ℝ) : ℂ) ^ k := by
      intro k
      rw [periodicL]
      have hpow : (h : ℂ) ^ k = (P : ℂ) ^ k * ((√t : ℝ) : ℂ) ^ k := by
        rw [hh]; push_cast; ring
      rw [hpow]
      have f2 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have f3 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
      rw [← Finset.sum_neg_distrib]
      simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hαr r hr, Nat.factorial_succ]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl fun k _ ↦ key k]
    rw [sum_range_odd_zero _ (fun j ↦ by rw [hodd j]; simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc, pow_mul, ← ofReal_pow, Real.sq_sqrt ht.le]
  have hmain : ∑' k : ℕ, σ k * f ((√t * ((k : ℝ) + 1) : ℝ) : ℂ) -
      ∑ j ∈ range K, c j * (t : ℂ) ^ j = c K * (t : ℂ) ^ K + ∑ r ∈ range P, σ r * ρ r := by
    rw [hsplit]
    have e1 : ∀ r ∈ range P, σ r * ((h : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x) -
        ∑ k ∈ range (2 * K + 1), ((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) *
          ((h : ℂ) ^ k * iteratedDeriv k f 0) + ρ r) =
        σ r * ((h : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x)) + σ r * -(∑ k ∈ range (2 * K + 1),
          ((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) *
            ((h : ℂ) ^ k * iteratedDeriv k f 0)) + σ r * ρ r := fun r _ ↦ by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hmean, zero_mul, zero_add, hcoef, Finset.sum_range_succ]
    ring
  change ‖_ - ∑ j ∈ range K, c j * (t : ℂ) ^ j‖ ≤ _
  rw [hmain]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le]
  have hρb : ∀ r, ‖ρ r‖ ≤ M * C₀ * (P : ℝ) ^ (2 * K) * t ^ K := by
    intro r
    refine (hρ r).trans (le_of_eq ?_)
    rw [show 2 * K + 1 - 1 = 2 * K by omega, pow_mul, hsq]; ring
  have hsum : ‖∑ r ∈ range P, σ r * ρ r‖ ≤ S * (M * C₀ * (P : ℝ) ^ (2 * K) * t ^ K) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hρb r) (norm_nonneg _)
  nlinarith [hsum]

/-! ### The erfc Gaussian `e^{z²}erfc(√2 z)` -/

/-- `erfcGauss z = e^{z²}·erfcC(√(2/π)·z)`, i.e. `e^{z²}erfc(√2 z)`. -/
def erfcGauss (z : ℂ) : ℂ := cexp (z ^ 2) * erfcC (((√(2 / π) : ℝ) : ℂ) * z)

lemma differentiable_erfcGauss : Differentiable ℂ erfcGauss :=
  (Differentiable.cexp (differentiable_id.pow 2)).mul
    (differentiable_erfcC.comp (differentiable_id.const_mul _))

lemma erfcGauss_add_neg (z : ℂ) : erfcGauss z + erfcGauss (-z) = 2 * cexp (1 * z ^ 2) := by
  have h := erfcC_add_neg (((√(2 / π) : ℝ) : ℂ) * z)
  rw [erfcGauss, erfcGauss, neg_sq, mul_neg, one_mul]
  linear_combination cexp (z ^ 2) * h

/-- `|e^{z²}erfc(√2 z)| ≤ 2e^{π+4}e^{−X}` on the discs `|z − X| ≤ 1`, `X ≥ 0`. -/
theorem erfcGauss_decay : ExpDecayDisc erfcGauss (2 * Real.exp (π + 4)) := by
  intro X hX z hz
  have hπ := Real.pi_pos
  have hre : |z.re - X| ≤ 1 := by
    have := abs_re_le_norm (z - X); simpa using this.trans hz
  have him : |z.im| ≤ 1 := by
    have := abs_im_le_norm (z - X); simpa using this.trans hz
  obtain ⟨a1, a2⟩ := abs_le.1 hre
  set c : ℝ := √(2 / π) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hc1 : c ≤ 1 := by
    rw [hcdef, Real.sqrt_le_one]
    rw [div_le_one hπ]; linarith [Real.pi_gt_three]
  have hxre : (((c : ℝ) : ℂ) * z).re = c * z.re := by simp
  have hxim : (((c : ℝ) : ℂ) * z).im = c * z.im := by simp
  have hM : -1 ≤ (((c : ℝ) : ℂ) * z).re := by
    rw [hxre]
    rcases le_total 0 z.re with h | h
    · nlinarith
    · nlinarith
  have h1 := norm_erfcC_le hM
  rw [hxre, hxim] at h1
  have h2 : ‖cexp (z ^ 2)‖ = Real.exp (z.re ^ 2 - z.im ^ 2) := by
    rw [Complex.norm_exp]; congr 1; simp [sq]
  rw [erfcGauss, norm_mul, h2]
  have e : π * 1 ^ 2 + π * (c * z.im) ^ 2 - π * (c * z.re) ^ 2 =
      π + 2 * z.im ^ 2 - 2 * z.re ^ 2 := by
    have : π * c ^ 2 = 2 := by rw [hc2]; field_simp
    linear_combination (z.im ^ 2 - z.re ^ 2) * this
  rw [e] at h1
  calc Real.exp (z.re ^ 2 - z.im ^ 2) * ‖erfcC (((c : ℝ) : ℂ) * z)‖
      ≤ Real.exp (z.re ^ 2 - z.im ^ 2) * (2 * Real.exp (π + 2 * z.im ^ 2 - 2 * z.re ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 2 * Real.exp (π + z.im ^ 2 - z.re ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (π + 4 + -X) := by
        gcongr
        have : z.im ^ 2 ≤ 1 := by nlinarith [abs_le.1 him]
        nlinarith [sq_nonneg (z.re - 1)]
    _ = 2 * Real.exp (π + 4) * Real.exp (-X) := by rw [Real.exp_add]; ring

/-- The even derivatives of `erfcGauss` at `0` are those of `e^{z²}`: `(2j)!/j!`. -/
theorem iteratedDeriv_erfcGauss_even (j : ℕ) :
    iteratedDeriv (2 * j) erfcGauss 0 = ((2 * j)! : ℂ) / (j ! : ℂ) := by
  have hd := differentiable_erfcGauss
  have hcd : ContDiff ℂ ⊤ erfcGauss := hd.contDiff
  have hcn : ContDiff ℂ ⊤ fun z ↦ erfcGauss (-z) := hcd.comp contDiff_neg
  have h1 : iteratedDeriv (2 * j) (fun z ↦ erfcGauss z + erfcGauss (-z)) 0 =
      iteratedDeriv (2 * j) erfcGauss 0 + iteratedDeriv (2 * j) erfcGauss 0 := by
    rw [iteratedDeriv_fun_add (hcd.contDiffAt.of_le le_top) (hcn.contDiffAt.of_le le_top),
      iteratedDeriv_comp_neg, neg_zero, pow_mul]
    simp
  have h2 : (fun z ↦ erfcGauss z + erfcGauss (-z)) = fun z ↦ 2 * cexp (1 * z ^ 2) :=
    funext erfcGauss_add_neg
  rw [h2, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_sq_even] at h1
  simp only [one_pow, one_mul] at h1
  linear_combination -h1 / 2

/-- **All-orders expansion of a periodic erfc series.** For odd `σ` of period `P > 0`
(`σ_{P−1} = 0`, `σ_{P−2−r} = −σ_r`) and every `K` there is `C` with, for `0 < t ≤ 1`,
`|Σ_{k≥0} σ_k e^{t(k+1)²}erfcC(√(2t/π)(k+1)) − Σ_{j<K} L(−2j, σ)tʲ/j!| ≤ C·t^K`
(`erfcC(x) = erfc(√π x)`, so the terms are `σ_k e^{t(k+1)²}erfc((k+1)√(2t))`). -/
theorem periodic_erfc_expansion {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, σ (k + P) = σ k) (h0 : σ (P - 1) = 0)
    (hneg : ∀ r, r < P - 1 → σ (P - 2 - r) = -σ r) (K : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' k : ℕ, σ k * (cexp (t * ((k : ℂ) + 1) ^ 2) *
          erfcC (((√(2 * t / π) : ℝ) : ℂ) * ((k : ℂ) + 1))) -
        ∑ j ∈ range K, periodicL σ P (2 * j) / (j ! : ℂ) * (t : ℂ) ^ j‖ ≤ C * t ^ K := by
  have hmean : ∑ r ∈ range P, σ r = 0 := by
    have h := periodicL_odd_eq_zero hP h0 hneg
    obtain ⟨N, rfl⟩ : ∃ N, P = N + 1 := ⟨P - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h0 hneg
    have hR : ∑ r ∈ range N, σ r = -∑ r ∈ range N, σ r := by
      conv_lhs => rw [← sum_range_reflect]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun r hr ↦ ?_
      have hn := hneg r (mem_range.1 hr)
      rw [show N + 1 - 2 - r = N - 1 - r by omega] at hn
      exact hn
    rw [sum_range_succ, h0, add_zero]
    linear_combination hR / 2
  obtain ⟨C, hC⟩ := periodic_entire_expansion differentiable_erfcGauss erfcGauss_decay hP hper
    hmean (periodicL_odd_eq_zero hP h0 hneg) K
  refine ⟨C, fun t ht ht1 ↦ ?_⟩
  have e1 : ∀ k : ℕ, erfcGauss ((√t * ((k : ℝ) + 1) : ℝ) : ℂ) =
      cexp (t * ((k : ℂ) + 1) ^ 2) * erfcC (((√(2 * t / π) : ℝ) : ℂ) * ((k : ℂ) + 1)) := by
    intro k
    rw [erfcGauss]
    congr 2
    · push_cast
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le]
    · rw [show √(2 * t / π) = √(2 / π) * √t by
        rw [← Real.sqrt_mul (by positivity)]; ring_nf]
      push_cast; ring
  have e2 : ∀ j : ℕ, periodicL σ P (2 * j) * iteratedDeriv (2 * j) erfcGauss 0 /
      ((2 * j)! : ℂ) = periodicL σ P (2 * j) / (j ! : ℂ) := by
    intro j
    rw [iteratedDeriv_erfcGauss_even]
    have : ((2 * j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
  have h := hC t ht ht1
  simp_rw [e1, e2] at h
  exact h

end QSeries.Analytic
