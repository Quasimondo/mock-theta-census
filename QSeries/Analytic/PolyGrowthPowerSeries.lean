module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Power series with polynomially bounded coefficients

`PolyGrowth b`: `|b n| ≤ C·(n + 1)ᵖ` for some `C`, `p`. Such a power series `Σ b n·uⁿ` converges
on the unit disc, and there:

* `PolyGrowth.theta`: `u·(d/du) Σ b n·uⁿ = Σ n·b n·uⁿ` (termwise differentiation);
* `PolyGrowth.mul_self`: `u·Σ b n·uⁿ = Σ b (n − 1)·uⁿ` (with `b (−1) = 0`);
* closure of `PolyGrowth` under shifts, multiplication by `nʲ`, sums and scalar multiples.
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology

/-- Polynomially bounded coefficients. -/
def PolyGrowth (b : ℕ → ℂ) : Prop := ∃ C : ℝ, ∃ p : ℕ, ∀ n, ‖b n‖ ≤ C * ((n : ℝ) + 1) ^ p

/-- The shifted sequence `b (n − 1)`, `0` at `n = 0` (coefficients of `u·Σ b n·uⁿ`). -/
def seqShift (b : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else b (n - 1)

namespace PolyGrowth

variable {b c : ℕ → ℂ}

lemma summable_real (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ p * r ^ n := by
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) p hr'
  have h2 := summable_geometric_of_lt_one hr0 hr
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((h1.add h2).mul_left (2 ^ p))
  have hb : ((n : ℝ) + 1) ^ p ≤ 2 ^ p * ((n : ℝ) ^ p + 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
      cases p <;> simp_all
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
      calc ((n : ℝ) + 1) ^ p ≤ (2 * n) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 2 ^ p * (n : ℝ) ^ p := mul_pow _ _ _
        _ ≤ 2 ^ p * ((n : ℝ) ^ p + 1) := by gcongr; linarith
  have : 0 ≤ r ^ n := by positivity
  calc ((n : ℝ) + 1) ^ p * r ^ n ≤ 2 ^ p * ((n : ℝ) ^ p + 1) * r ^ n := by gcongr
    _ = 2 ^ p * ((n : ℝ) ^ p * r ^ n + r ^ n) := by ring

lemma summable_bound (hb : PolyGrowth b) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ u : ℂ, ‖u‖ ≤ r → ‖b n * u ^ n‖ ≤ M n := by
  obtain ⟨C, p, hC⟩ := hb
  refine ⟨fun n ↦ C * (((n : ℝ) + 1) ^ p * r ^ n), (summable_real p hr0 hr).mul_left C,
    fun n u hu ↦ ?_⟩
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  rw [norm_mul, norm_pow]
  change _ ≤ C * (((n : ℝ) + 1) ^ p * r ^ n)
  rw [← mul_assoc]
  exact mul_le_mul (hC n) (pow_le_pow_left₀ (norm_nonneg _) hu n) (by positivity) (by positivity)

lemma summable (hb : PolyGrowth b) {u : ℂ} (hu : ‖u‖ < 1) : Summable fun n ↦ b n * u ^ n := by
  obtain ⟨M, hM, hle⟩ := hb.summable_bound (norm_nonneg u) hu
  exact Summable.of_norm_bounded hM fun n ↦ hle n u le_rfl

lemma shift (hb : PolyGrowth b) : PolyGrowth (seqShift b) := by
  obtain ⟨C, p, hC⟩ := hb
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨C, p, fun n ↦ ?_⟩
  unfold seqShift
  split_ifs with h
  · simp only [norm_zero]; positivity
  · refine (hC (n - 1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p)
      hC0)
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    linarith

lemma mul_pow (hb : PolyGrowth b) (j : ℕ) : PolyGrowth fun n ↦ (n : ℂ) ^ j * b n := by
  obtain ⟨C, p, hC⟩ := hb
  refine ⟨C, p + j, fun n ↦ ?_⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  have h1 : (n : ℝ) ^ j ≤ ((n : ℝ) + 1) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
  calc (n : ℝ) ^ j * ‖b n‖ ≤ ((n : ℝ) + 1) ^ j * (C * ((n : ℝ) + 1) ^ p) :=
        mul_le_mul h1 (hC n) (norm_nonneg _) (by positivity)
    _ = C * (((n : ℝ) + 1) ^ p * ((n : ℝ) + 1) ^ j) := by ring

lemma const_mul (hb : PolyGrowth b) (a : ℂ) : PolyGrowth fun n ↦ a * b n := by
  obtain ⟨C, p, hC⟩ := hb
  refine ⟨‖a‖ * C, p, fun n ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

lemma add (hb : PolyGrowth b) (hc : PolyGrowth c) : PolyGrowth fun n ↦ b n + c n := by
  obtain ⟨C, p, hC⟩ := hb
  obtain ⟨D, q, hD⟩ := hc
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0)
  refine ⟨C + D, p + q, fun n ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have hp : ((n : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ (p + q) := pow_le_pow_right₀ h1 (by omega)
  have hq : ((n : ℝ) + 1) ^ q ≤ ((n : ℝ) + 1) ^ (p + q) := pow_le_pow_right₀ h1 (by omega)
  calc ‖b n + c n‖ ≤ ‖b n‖ + ‖c n‖ := norm_add_le _ _
    _ ≤ C * ((n : ℝ) + 1) ^ p + D * ((n : ℝ) + 1) ^ q := add_le_add (hC n) (hD n)
    _ ≤ C * ((n : ℝ) + 1) ^ (p + q) + D * ((n : ℝ) + 1) ^ (p + q) := by gcongr
    _ = (C + D) * ((n : ℝ) + 1) ^ (p + q) := by ring

lemma zero : PolyGrowth fun _ ↦ 0 := ⟨0, 0, fun n ↦ by simp⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℂ} (hF : ∀ i ∈ s, PolyGrowth (F i)) :
    PolyGrowth fun n ↦ ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

lemma single (a : ℂ) : PolyGrowth fun n ↦ if n = 0 then a else 0 := by
  refine ⟨‖a‖, 0, fun n ↦ ?_⟩
  change ‖if n = 0 then a else 0‖ ≤ _
  split_ifs <;> simp

/-- `u·Σ b n·uⁿ = Σ b (n − 1)·uⁿ`. -/
lemma mul_self (hb : PolyGrowth b) {u : ℂ} (hu : ‖u‖ < 1) :
    u * ∑' n, b n * u ^ n = ∑' n, seqShift b n * u ^ n := by
  rw [(hb.shift.summable hu).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [seqShift, ite_true, zero_mul, zero_add, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel]
  exact tsum_congr fun n ↦ by ring

/-- **Termwise differentiation**: `u·(d/du) Σ b n·uⁿ = Σ n·b n·uⁿ` on the unit disc. -/
lemma theta (hb : PolyGrowth b) {u : ℂ} (hu : ‖u‖ < 1) :
    u * deriv (fun v ↦ ∑' n, b n * v ^ n) u = ∑' n : ℕ, (n : ℂ) * b n * u ^ n := by
  set r := (‖u‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hur : u ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; simp only [r]; linarith
  obtain ⟨M, hM, hle⟩ := hb.summable_bound hr0 hr1
  have hs := Complex.hasSum_deriv_of_summable_norm (F := fun n v ↦ b n * v ^ n) hM
    (fun n ↦ by fun_prop) isOpen_ball
    (fun n w hw ↦ hle n w (by rw [mem_ball, dist_zero_right] at hw; exact hw.le)) hur
  have hs' := hs.mul_left u
  rw [← hs'.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [deriv_const_mul_field', deriv_pow_field]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

end PolyGrowth

end QSeries.Analytic
