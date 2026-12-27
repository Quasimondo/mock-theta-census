module

public import QSeries.Analytic.EulerMaclaurinEntire
public import QSeries.Analytic.GaussTaylor
public import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic

/-!
# All-orders expansion of periodic Gaussian sums

For `σ` of period `P > 0` with `Σ_{r<P} σ_r = 0` and `t → 0⁺`,
`Σ_{k≥0} σ_k e^{−t(k+1)²} = Σ_{j<K} (−1)ʲ L(−2j, σ) tʲ/j! + O(t^K)` for every `K`
(`periodic_gauss_expansion`), where `L(−k, σ) = −Pᵏ/(k + 1)·Σ_{r<P} σ_r B_{k+1}((r + 1)/P)`
(`periodicL`, the value at `s = −k` of `Σ_{n≥1} σ_{n−1}n^{−s}`; here it is a definition).

Proof: split `k = r + Pm` by residues, so that `t(k + 1)² = (h(m + α_r))²` with `h = P√t`,
`α_r = (r + 1)/P`, and apply `hasSum_eulerMaclaurin_entire` to `f(z) = e^{−z²}` (which satisfies
`ExpDecayDisc f e³`, `exp_neg_sq_decay`) with `2K + 1` terms; the integral terms cancel by
`Σσ_r = 0`, the odd derivatives of `f` vanish at `0` and `f⁽²ʲ⁾(0) = (−1)ʲ(2j)!/j!`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Finset
open scoped Nat

noncomputable section

namespace QSeries.Analytic

/-- `L(−k, σ) = −Pᵏ/(k + 1)·Σ_{r<P} σ_r B_{k+1}((r + 1)/P)`. -/
def periodicL (σ : ℕ → ℂ) (P k : ℕ) : ℂ :=
  -((P : ℂ) ^ k / (k + 1)) *
    ∑ r ∈ range P, σ r * ((bernoulliFun (k + 1) ((r + 1 : ℝ) / P) : ℝ) : ℂ)

/-- `e^{−z²}` decays like `e³e^{−X}` on the discs `|z − X| ≤ 1`. -/
lemma exp_neg_sq_decay : ExpDecayDisc (fun z ↦ cexp ((-1) * z ^ 2)) (Real.exp 3) := by
  intro X hX z hz
  have hre : |z.re - X| ≤ 1 := by
    have := abs_re_le_norm (z - X); simpa using this.trans hz
  have him : |z.im| ≤ 1 := by
    have := abs_im_le_norm (z - X); simpa using this.trans hz
  rw [norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ((-1) * z ^ 2).re = z.im ^ 2 - z.re ^ 2 := by
    simp [sq, mul_re]
  rw [h1]
  have hy : z.im ^ 2 ≤ 1 := by nlinarith [abs_le.1 him]
  have hx : X - 2 ≤ z.re ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hre
    nlinarith [sq_nonneg (z.re), sq_nonneg (z.re - 1 / 2)]
  linarith

lemma periodicGauss_mod {σ : ℕ → ℂ} {P : ℕ} (hper : ∀ k, σ (k + P) = σ k) (r m : ℕ) :
    σ (r + P * m) = σ r := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]

lemma periodicGauss_norm_le {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (hper : ∀ k, σ (k + P) = σ k) (k : ℕ) :
    ‖σ k‖ ≤ ∑ r ∈ range P, ‖σ r‖ := by
  have hk : σ k = σ (k % P) := by
    conv_lhs => rw [← Nat.mod_add_div k P]
    exact periodicGauss_mod hper _ _
  rw [hk]
  exact Finset.single_le_sum (f := fun r ↦ ‖σ r‖) (fun r _ ↦ norm_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt _ hP))

lemma sum_zmod_val {P : ℕ} [NeZero P] (G : ℕ → ℂ) :
    ∑ j : ZMod P, G j.val = ∑ r ∈ range P, G r := by
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne P)
  exact Fin.sum_univ_eq_sum_range G (n + 1)

lemma sum_range_odd_zero (g : ℕ → ℂ) (hg : ∀ j, g (2 * j + 1) = 0) (K : ℕ) :
    ∑ k ∈ range (2 * K + 1), g k = ∑ j ∈ range (K + 1), g (2 * j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hg, add_zero, sum_range_succ (n := K + 1), show 2 * K + 1 + 1 = 2 * (K + 1) by ring]

lemma summable_periodic_gauss {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (hper : ∀ k, σ (k + P) = σ k)
    {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ σ k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (∑ r ∈ range P, ‖σ r‖)) fun k ↦ ?_
  rw [norm_mul]
  refine mul_le_mul (periodicGauss_norm_le hP hper k) ?_ (norm_nonneg _)
    (Finset.sum_nonneg fun r _ ↦ norm_nonneg _)
  rw [norm_exp, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have : (-(t : ℂ) * ((k : ℂ) + 1) ^ 2).re = -(t * ((k : ℝ) + 1) ^ 2) := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_pow,
      ← ofReal_neg, ← ofReal_mul, ofReal_re]; ring
  rw [this]
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith

/-- **All-orders expansion of a periodic Gaussian sum.** For `σ` of period `P > 0` with
`Σ_{r<P} σ_r = 0` and every `K` there is `C` with, for `0 < t ≤ 1`,
`|Σ_{k≥0} σ_k e^{−t(k+1)²} − Σ_{j<K} (−1)ʲL(−2j, σ)tʲ/j!| ≤ C·t^K`. -/
theorem periodic_gauss_expansion {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, σ (k + P) = σ k) (hmean : ∑ r ∈ range P, σ r = 0) (K : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' k : ℕ, σ k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2) -
        ∑ j ∈ range K, (-1) ^ j * periodicL σ P (2 * j) / (j ! : ℂ) * (t : ℂ) ^ j‖ ≤
          C * t ^ K := by
  have : NeZero P := ⟨hP.ne'⟩
  set f : ℂ → ℂ := fun z ↦ cexp ((-1) * z ^ 2) with hf
  have hfd : Differentiable ℂ f := differentiable_cexp_sq (-1)
  obtain ⟨M, hM0, hEM⟩ := hasSum_eulerMaclaurin_entire (K := 2 * K + 1) (by omega)
  set α : ℕ → ℝ := fun r ↦ min 1 ((r + 1 : ℝ) / P) with hα
  have hαI : ∀ r, α r ∈ Icc (0 : ℝ) 1 := fun r ↦ ⟨le_min zero_le_one (by positivity),
    min_le_left _ _⟩
  have hαr : ∀ r ∈ range P, α r = (r + 1 : ℝ) / P := by
    intro r hr
    have : (r + 1 : ℝ) ≤ P := by exact_mod_cast Finset.mem_range.1 hr
    exact min_eq_right ((div_le_one (by exact_mod_cast hP)).2 this)
  set S : ℝ := ∑ r ∈ range P, ‖σ r‖
  refine ⟨‖(-1 : ℂ) ^ K * periodicL σ P (2 * K) / (K ! : ℂ)‖ +
    S * (M * Real.exp 3 * (P : ℝ) ^ (2 * K)), fun t ht ht1 ↦ ?_⟩
  set h : ℝ := P * √t with hh
  have hh0 : 0 < h := by positivity
  have hsq : h ^ 2 = (P : ℝ) ^ 2 * t := by rw [hh, mul_pow, Real.sq_sqrt ht.le]
  have H := fun r ↦ hEM f (Real.exp 3) hfd exp_neg_sq_decay (α r) (hαI r) h hh0
  choose ρ hρ hS using H
  -- the residue split
  have hsplit : ∑' k : ℕ, σ k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2) =
      ∑ r ∈ range P, σ r * ((h : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x) - ∑ k ∈ range (2 * K + 1),
        ((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) * ((h : ℂ) ^ k * iteratedDeriv k f 0)
        + ρ r) := by
    rw [Nat.sumByResidueClasses (summable_periodic_gauss hP hper ht) P,
      sum_zmod_val (fun r ↦ ∑' m : ℕ, σ (r + P * m) *
        cexp (-(t : ℂ) * (((r + P * m : ℕ) : ℂ) + 1) ^ 2))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← (hS r).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [periodicGauss_mod hper]
    congr 1
    simp only [hf]
    congr 1
    rw [hαr r hr]
    have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have e : (((h * (m + (r + 1 : ℝ) / P) : ℝ) : ℂ)) ^ 2 = ((h ^ 2 : ℝ) : ℂ) *
        ((m : ℂ) + ((r : ℂ) + 1) / P) ^ 2 := by push_cast; ring
    rw [e, hsq]
    push_cast
    field_simp
    ring
  -- the coefficients
  have hcoef : ∑ r ∈ range P, σ r * -(∑ k ∈ range (2 * K + 1),
      ((bernoulliFun (k + 1) (α r) / (k + 1)! : ℝ) : ℂ) * ((h : ℂ) ^ k * iteratedDeriv k f 0)) =
      ∑ j ∈ range (K + 1), (-1) ^ j * periodicL σ P (2 * j) / (j ! : ℂ) * (t : ℂ) ^ j := by
    simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    rw [sum_range_odd_zero _ (fun j ↦ by
      simp only [hf, iteratedDeriv_cexp_sq_odd]; simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_cexp_sq_even, periodicL]
    have hpow : (h : ℂ) ^ (2 * j) = (P : ℂ) ^ (2 * j) * (t : ℂ) ^ j := by
      rw [pow_mul, ← ofReal_pow, hsq]; push_cast; ring
    rw [hpow]
    have f1 : ((2 * j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have f2 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have f3 : ((2 * j : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
    rw [← Finset.sum_neg_distrib]
    simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hαr r hr, Nat.factorial_succ]
    push_cast
    field_simp
  -- assemble
  have hmain : ∑' k : ℕ, σ k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2) -
      ∑ j ∈ range K, (-1) ^ j * periodicL σ P (2 * j) / (j ! : ℂ) * (t : ℂ) ^ j =
      (-1) ^ K * periodicL σ P (2 * K) / (K ! : ℂ) * (t : ℂ) ^ K + ∑ r ∈ range P, σ r * ρ r := by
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
  rw [hmain]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le]
  have hρb : ∀ r, ‖ρ r‖ ≤ M * Real.exp 3 * (P : ℝ) ^ (2 * K) * t ^ K := by
    intro r
    refine (hρ r).trans (le_of_eq ?_)
    rw [show 2 * K + 1 - 1 = 2 * K by omega, pow_mul, hsq]; ring
  have hsum : ‖∑ r ∈ range P, σ r * ρ r‖ ≤ S * (M * Real.exp 3 * (P : ℝ) ^ (2 * K) * t ^ K) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hρb r) (norm_nonneg _)
  nlinarith [hsum]

end QSeries.Analytic
