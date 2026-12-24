module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Evaluating formal Laurent series at a point

For a complete normed field `𝕜`, a formal Laurent series `f ∈ 𝕜⸨X⸩` and `Q ∈ 𝕜`,
`LEv f Q v B` says: `f` has no terms of negative degree, `Σ_k [X^k]f·Q^k` converges absolutely
with value `v`, and `Σ_k ‖[X^k]f·Q^k‖ ≤ B`. This is compatible with the ring operations
(`LEv.add`, `LEv.mul`, …) and with `X`-adic sums whose terms have summable bounds `B_i`
(`LEv.hasSum`), so an identity in `𝕜⸨X⸩` between such expressions gives the identity between
their values (`LEv.unique`). Typical use: an identity in `ℂ⸨X⸩` between `q`-series and cone sums,
proved formally, gives the identity of the analytic functions for `|q| < 1`.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Filter Topology
open scoped LaurentSeries

variable {𝕜 : Type*} [NormedField 𝕜]

/-- `f` evaluated at `Q`: no negative terms, `Σ_k [X^k]f Q^k = v` absolutely, with norm sum
`≤ B`. -/
def LEv (f : 𝕜⸨X⸩) (Q v : 𝕜) (B : ℝ) : Prop :=
  (∀ k : ℤ, k < 0 → f.coeff k = 0) ∧ Summable (fun k : ℕ ↦ ‖f.coeff k * Q ^ k‖) ∧
    ∑' k : ℕ, ‖f.coeff k * Q ^ k‖ ≤ B ∧ HasSum (fun k : ℕ ↦ f.coeff k * Q ^ k) v

namespace LEv

variable {f g : 𝕜⸨X⸩} {Q v w : 𝕜} {B B' : ℝ}

theorem unique (hv : LEv f Q v B) (hw : LEv f Q w B') : v = w :=
  hv.2.2.2.unique hw.2.2.2

theorem mono (hv : LEv f Q v B) (h : B ≤ B') : LEv f Q v B' :=
  ⟨hv.1, hv.2.1, hv.2.2.1.trans h, hv.2.2.2⟩

theorem nonneg (hv : LEv f Q v B) : 0 ≤ B :=
  (tsum_nonneg fun _ ↦ norm_nonneg _).trans hv.2.2.1

theorem norm_le (hv : LEv f Q v B) : ‖v‖ ≤ B := by
  rw [← hv.2.2.2.tsum_eq]
  exact (norm_tsum_le_tsum_norm hv.2.1).trans hv.2.2.1

/-- A series without negative terms is the image of a power series. -/
theorem eq_coe (h : ∀ k : ℤ, k < 0 → f.coeff k = 0) :
    f = ((PowerSeries.mk fun k : ℕ ↦ f.coeff k : PowerSeries 𝕜) : 𝕜⸨X⸩) := by
  ext i
  rw [PowerSeries.coeff_coe]
  split_ifs with hi
  · exact h i hi
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

theorem add (hf : LEv f Q v B) (hg : LEv g Q w B') : LEv (f + g) Q (v + w) (B + B') := by
  have hs : Summable fun k : ℕ ↦ ‖f.coeff k * Q ^ k‖ + ‖g.coeff k * Q ^ k‖ :=
    hf.2.1.add hg.2.1
  refine ⟨fun k hk ↦ by simp [hf.1 k hk, hg.1 k hk], ?_, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs
    simp only [HahnSeries.coeff_add, add_mul]
    exact norm_add_le _ _
  · refine (Summable.tsum_le_tsum (fun k ↦ ?_) ?_ hs).trans ?_
    · simp only [HahnSeries.coeff_add, add_mul]
      exact norm_add_le _ _
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs
      simp only [HahnSeries.coeff_add, add_mul]
      exact norm_add_le _ _
    · rw [hf.2.1.tsum_add hg.2.1]
      exact add_le_add hf.2.2.1 hg.2.2.1
  · simpa [add_mul] using hf.2.2.2.add hg.2.2.2

theorem neg (hf : LEv f Q v B) : LEv (-f) Q (-v) B := by
  refine ⟨fun k hk ↦ by simp [hf.1 k hk], ?_, ?_, ?_⟩
  · simpa using hf.2.1
  · simpa using hf.2.2.1
  · simpa using hf.2.2.2.neg

theorem sub (hf : LEv f Q v B) (hg : LEv g Q w B') : LEv (f - g) Q (v - w) (B + B') := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul [CompleteSpace 𝕜] (hf : LEv f Q v B) (hg : LEv g Q w B') :
    LEv (f * g) Q (v * w) (B * B') := by
  obtain ⟨F, rfl⟩ : ∃ F : PowerSeries 𝕜, f = F := ⟨_, eq_coe hf.1⟩
  obtain ⟨G, rfl⟩ : ∃ G : PowerSeries 𝕜, g = G := ⟨_, eq_coe hg.1⟩
  set a : ℕ → 𝕜 := fun k ↦ PowerSeries.coeff k F * Q ^ k
  set b : ℕ → 𝕜 := fun k ↦ PowerSeries.coeff k G * Q ^ k
  have ha : ∀ k : ℕ, (F : 𝕜⸨X⸩).coeff k * Q ^ k = a k := fun k ↦ by
    rw [LaurentSeries.coeff_coe_powerSeries]
  have hb : ∀ k : ℕ, (G : 𝕜⸨X⸩).coeff k * Q ^ k = b k := fun k ↦ by
    rw [LaurentSeries.coeff_coe_powerSeries]
  unfold LEv at hf hg
  simp only [ha, hb] at hf hg
  have hc : ∀ n : ℕ, ((F : 𝕜⸨X⸩) * G).coeff n * Q ^ n =
      ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2 := by
    intro n
    rw [← PowerSeries.coe_mul, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
      sum_mul]
    refine sum_congr rfl fun kl hkl ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    simp only [a, b, ← hkl, pow_add]
    ring
  have hna : Summable fun k ↦ ‖‖a k‖‖ := by simpa only [norm_norm] using hf.2.1
  have hnb : Summable fun k ↦ ‖‖b k‖‖ := by simpa only [norm_norm] using hg.2.1
  have hR := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hnb
  have hRs : Summable fun n ↦ ∑ kl ∈ antidiagonal n, ‖a kl.1‖ * ‖b kl.2‖ := by
    have := summable_norm_sum_mul_antidiagonal_of_summable_norm hna hnb
    refine this.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
  have hle : ∀ n : ℕ, ‖((F : 𝕜⸨X⸩) * G).coeff n * Q ^ n‖ ≤
      ∑ kl ∈ antidiagonal n, ‖a kl.1‖ * ‖b kl.2‖ := fun n ↦ by
    rw [hc]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ (norm_mul_le _ _))
  have hS : Summable fun n : ℕ ↦ ‖((F : 𝕜⸨X⸩) * G).coeff n * Q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hRs
  refine ⟨fun k hk ↦ ?_, hS, ?_, ?_⟩
  · rw [← PowerSeries.coe_mul, PowerSeries.coeff_coe]; simp [hk]
  · refine (Summable.tsum_le_tsum hle hS hRs).trans ?_
    rw [← hR]
    exact mul_le_mul hf.2.2.1 hg.2.2.1 (tsum_nonneg fun _ ↦ norm_nonneg _)
      ((tsum_nonneg fun _ ↦ norm_nonneg _).trans hf.2.2.1)
  · have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.2.1 hg.2.1
    rw [hf.2.2.2.tsum_eq, hg.2.2.2.tsum_eq] at h
    rw [h]
    have hsum : Summable fun n ↦ ∑ kl ∈ antidiagonal n, a kl.1 * b kl.2 :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hf.2.1 hg.2.1).of_norm
    simp_rw [hc]
    exact hsum.hasSum

theorem C (c : 𝕜) (Q : 𝕜) : LEv (HahnSeries.C c : 𝕜⸨X⸩) Q c ‖c‖ := by
  have hz : ∀ k : ℕ, k ≠ 0 → (HahnSeries.C c : 𝕜⸨X⸩).coeff k * Q ^ k = 0 := fun k hk ↦ by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by exact_mod_cast hk), zero_mul]
  have hs : HasSum (fun k : ℕ ↦ (HahnSeries.C c : 𝕜⸨X⸩).coeff k * Q ^ k) c := by
    convert hasSum_single 0 hz using 1
    simp
  have hn : HasSum (fun k : ℕ ↦ ‖(HahnSeries.C c : 𝕜⸨X⸩).coeff k * Q ^ k‖) ‖c‖ := by
    convert hasSum_single (f := fun k : ℕ ↦ ‖(HahnSeries.C c : 𝕜⸨X⸩).coeff k * Q ^ k‖) 0
      (fun k hk ↦ by simp only [hz k hk, norm_zero]) using 1
    simp
  refine ⟨fun k hk ↦ ?_, hn.summable, hn.tsum_eq.le, hs⟩
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hk.ne]

theorem one (Q : 𝕜) : LEv (1 : 𝕜⸨X⸩) Q 1 1 := by
  simpa using C (1 : 𝕜) Q

theorem X_pow (Q : 𝕜) (n : ℕ) :
    LEv ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ n) Q (Q ^ n) (‖Q‖ ^ n) := by
  have hX : (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ n = HahnSeries.single (n : ℤ) 1 := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [hX]
  have hz : ∀ k : ℕ, k ≠ n → (HahnSeries.single (n : ℤ) (1 : 𝕜)).coeff k * Q ^ k = 0 :=
    fun k hk ↦ by rw [HahnSeries.coeff_single_of_ne (by exact_mod_cast hk), zero_mul]
  have hs : HasSum (fun k : ℕ ↦ (HahnSeries.single (n : ℤ) (1 : 𝕜)).coeff k * Q ^ k) (Q ^ n) := by
    convert hasSum_single n hz using 1
    simp
  have hn : HasSum (fun k : ℕ ↦ ‖(HahnSeries.single (n : ℤ) (1 : 𝕜)).coeff k * Q ^ k‖)
      (‖Q‖ ^ n) := by
    convert hasSum_single
      (f := fun k : ℕ ↦ ‖(HahnSeries.single (n : ℤ) (1 : 𝕜)).coeff k * Q ^ k‖) n
      (fun k hk ↦ by simp only [hz k hk, norm_zero]) using 1
    simp
  refine ⟨fun k hk ↦ ?_, hn.summable, hn.tsum_eq.le, hs⟩
  rw [HahnSeries.coeff_single_of_ne (by omega)]

theorem pow [CompleteSpace 𝕜] (hf : LEv f Q v B) (n : ℕ) : LEv (f ^ n) Q (v ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using one Q
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- The coefficients of an `X`-adic sum are the sums of the coefficients. -/
theorem hasSum_coeff {ι : Type*} {g : ι → 𝕜⸨X⸩} {f : 𝕜⸨X⸩} (h : HasSum g f) (d : ℤ) :
    HasSum (fun i ↦ (g i).coeff d) (f.coeff d) := by
  have hc : Continuous fun f : 𝕜⸨X⸩ ↦ f.coeff d :=
    (LaurentSeries.uniformContinuous_coeff d).continuous
  exact h.map (HahnSeries.coeff.addMonoidHom d) hc

/-- **Sums.** If `f = Σ_i g_i` `X`-adically, each `g_i` evaluates to `v_i` with norm sum `≤ B_i`,
and `Σ_i B_i` converges, then `f` evaluates to `Σ_i v_i`, which converges absolutely. -/
theorem hasSum [CompleteSpace 𝕜] {ι : Type*} {g : ι → 𝕜⸨X⸩} {v : ι → 𝕜} {B : ι → ℝ}
    (h : HasSum g f) (hg : ∀ i, LEv (g i) Q (v i) (B i)) (hB : Summable B) :
    LEv f Q (∑' i, v i) (∑' i, B i) ∧ HasSum v (∑' i, v i) ∧ Summable fun i ↦ ‖v i‖ := by
  set F : ι × ℕ → 𝕜 := fun x ↦ (g x.1).coeff x.2 * Q ^ x.2
  have hrow : ∀ i, Summable fun k ↦ ‖F (i, k)‖ := fun i ↦ (hg i).2.1
  have hFn : Summable fun x ↦ ‖F x‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨hrow, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ (hg i).2.2.1) hB⟩
  have hFs : Summable F := hFn.of_norm
  have h1 := hFs.hasSum.prod_fiberwise fun i ↦ (hg i).2.2.2
  have hcol : ∀ k : ℕ, HasSum (fun i ↦ F (i, k)) (f.coeff k * Q ^ k) :=
    fun k ↦ (hasSum_coeff h k).mul_right (Q ^ k)
  have h2 := ((Equiv.prodComm ℕ ι).hasSum_iff.mpr hFs.hasSum).prod_fiberwise hcol
  rw [← h1.tsum_eq] at h2
  have hFn' : Summable fun x : ℕ × ι ↦ ‖F (x.2, x.1)‖ :=
    (Equiv.prodComm ℕ ι).summable_iff.mpr hFn
  have hle : ∀ k : ℕ, ‖f.coeff k * Q ^ k‖ ≤ ∑' i, ‖F (i, k)‖ := fun k ↦ by
    rw [← (hcol k).tsum_eq]
    exact norm_tsum_le_tsum_norm (hFn'.prod_factor k)
  have hS : Summable fun k : ℕ ↦ ‖f.coeff k * Q ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hFn'.prod
  have hvle : ∀ i, ‖v i‖ ≤ B i := fun i ↦ (hg i).norm_le
  refine ⟨⟨fun k hk ↦ ?_, hS, ?_, h2⟩, h1.summable.hasSum,
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hvle hB⟩
  · rw [← (hasSum_coeff h k).tsum_eq]
    simp [(hg _).1 k hk]
  · calc ∑' k : ℕ, ‖f.coeff k * Q ^ k‖ ≤ ∑' k, ∑' i, ‖F (i, k)‖ :=
          Summable.tsum_le_tsum hle hS hFn'.prod
      _ = ∑' x : ℕ × ι, ‖F (x.2, x.1)‖ := (hFn'.tsum_prod' hFn'.prod_factor).symm
      _ = ∑' x : ι × ℕ, ‖F x‖ := (Equiv.prodComm ℕ ι).tsum_eq (fun x ↦ ‖F x‖)
      _ = ∑' i, ∑' k, ‖F (i, k)‖ := hFn.tsum_prod' hrow
      _ ≤ ∑' i, B i := Summable.tsum_le_tsum (fun i ↦ (hg i).2.2.1) hFn.prod hB

end LEv

end QSeries.Analytic
