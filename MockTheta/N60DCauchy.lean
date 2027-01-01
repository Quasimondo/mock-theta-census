module

public import MockTheta.N55ACor52
public import MockTheta.N26P198
import Mathlib.Tactic

/-!
# Cauchy's formula for `c(n)`, the coefficients of `θ₄(q)·𝒪(q)` (v192)

`c(n) = Σ_{j∈ℤ} (−1)ʲOE(n − j²)` (`MockTheta.N55.n55_c`) and, for every `t > 0` and `a`,

  `c(n) = (1/2π)∫_a^{a+2π} θ₄(q)𝒪(q)q^{−n}dθ`,   `q = e^{−t+iθ}`   (`n60d_c_eq_integral`),

with `θ₄(q) = θ₃(−q)` the series `MockTheta.N14.n14_phi (−q)` and `𝒪(e^{−τ}) = g₁(τ)`. The proof
integrates the series of `θ₄` termwise (dominated convergence over `k ∈ ℤ`); the term
`q^{k²}𝒪(q)q^{−n}` gives `OE(n − k²)` for `k² ≤ n` and `0` otherwise.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N60

open MockTheta.V189

/-- `(1/2π)∫ g₁(τ)e^{−pτ}e^{qτ}dθ = OE(q − p)` for `p ≤ q`, else `0` (`τ = t − iθ`). -/
lemma n60d_int_shift {t : ℝ} (ht : 0 < t) (a : ℝ) (p q : ℕ) :
    (2 * π)⁻¹ * ∫ θ in a..a + 2 * π, gc 1 ((t : ℂ) - θ * I) * cexp (-((t : ℂ) - θ * I)) ^ p *
      cexp (q * ((t : ℂ) - θ * I)) = if p ≤ q then (OE (q - p) : ℂ) else 0 := by
  split_ifs with hpq
  · rw [OE_eq_integral ht a (q - p)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast [Nat.cast_sub hpq]
    ring_nf
  · have hre : ∀ θ : ℝ, 0 < ((t : ℂ) - θ * I).re := fun θ ↦ by simpa using ht
    set F : ℕ → ℝ → ℂ := fun m θ ↦ (OE m : ℂ) * cexp (-(m : ℂ) * ((t : ℂ) - θ * I)) *
      (cexp (-((t : ℂ) - θ * I)) ^ p * cexp (q * ((t : ℂ) - θ * I)))
    have hlim : ∀ θ : ℝ, HasSum (fun m ↦ F m θ) (gc 1 ((t : ℂ) - θ * I) *
        cexp (-((t : ℂ) - θ * I)) ^ p * cexp (q * ((t : ℂ) - θ * I))) := fun θ ↦ by
      rw [mul_assoc]; exact (hasSum_OE_gc (hre θ)).mul_right _
    have hnorm : ∀ m θ, ‖F m θ‖ = (OE m : ℝ) * Real.exp (-(m * t)) *
        (Real.exp (-t) ^ p * Real.exp (q * t)) := fun m θ ↦ by
      simp only [F, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp]
      congr 4 <;> simp
    have hbs : Summable fun m : ℕ ↦ (OE m : ℝ) * Real.exp (-(m * t)) *
        (Real.exp (-t) ^ p * Real.exp (q * t)) := by
      have h := (hasSum_OE_gc (τ := (t : ℂ)) (by simpa using ht)).summable.norm
      refine (h.mul_right (Real.exp (-t) ^ p * Real.exp (q * t))).congr fun m ↦ ?_
      simp only [norm_mul, Complex.norm_natCast, Complex.norm_exp]
      congr 2; simp
    have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := a) (b := a + 2 * π) (F := F)
      (fun m _ ↦ (OE m : ℝ) * Real.exp (-(m * t)) * (Real.exp (-t) ^ p * Real.exp (q * t)))
      (fun m ↦ (by simp only [F]; fun_prop : Continuous (F m)).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun θ _ ↦ (hnorm m θ).le)
      (Eventually.of_forall fun _ _ ↦ hbs) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦ hlim θ)
    have hz : ∀ m, ∫ θ in a..a + 2 * π, F m θ = 0 := fun m ↦ by
      have e : ∀ θ : ℝ, F m θ = (OE m : ℂ) * cexp (((q : ℂ) - p - m) * t) *
          cexp ((((m + p : ℕ) : ℤ) - q : ℤ) * I * θ) := fun θ ↦ by
        simp only [F, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [e]
      rw [intervalIntegral.integral_const_mul, integral_exp_period]
      have : (((m + p : ℕ) : ℤ) - q : ℤ) ≠ 0 := by omega
      rw [if_neg this, mul_zero]
    simp only [hz] at hs
    rw [← hs.tsum_eq, tsum_zero, mul_zero]

lemma n60d_neg_one_pow_sq (m : ℕ) : (-1 : ℂ) ^ (m ^ 2) = (-1) ^ m := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, (Nat.even_pow.2 ⟨h, two_ne_zero⟩).neg_one_pow]
  · rw [h.neg_one_pow, (h.pow).neg_one_pow]

/-- **Cauchy's formula for `c(n)`**. -/
theorem n60d_c_eq_integral {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) :
    (N55.n55_c n : ℂ) = (2 * π)⁻¹ * ∫ θ in a..a + 2 * π,
      N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * gc 1 ((t : ℂ) - θ * I) *
        cexp (n * ((t : ℂ) - θ * I)) := by
  set G : ℝ → ℂ := fun θ ↦ gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))
  have hG : Continuous G := by
    have h : Continuous fun θ : ℝ ↦ gc 1 ((t : ℂ) - θ * I) :=
      (continuousOn_gc' (by simp)).comp_continuous (by fun_prop) fun θ ↦ by
        change 0 < ((t : ℂ) - θ * I).re; simpa using ht
    simp only [G]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := a + 2 * π)).exists_bound_of_continuousOn
    hG.continuousOn
  set F : ℤ → ℝ → ℂ := fun k θ ↦ (-cexp (-((t : ℂ) - θ * I))) ^ k.natAbs ^ 2 * G θ
  have hsum := (N26.n26_p198_summable_phi (τ := (t : ℂ)) (by simpa using ht)).1.norm
  have hnF : ∀ (k : ℤ) (θ : ℝ), ‖(-cexp (-((t : ℂ) - θ * I))) ^ k.natAbs ^ 2‖ =
      ‖cexp (-(t : ℂ)) ^ k.natAbs ^ 2‖ := fun k θ ↦ by
    simp only [norm_pow, norm_neg, Complex.norm_exp]; congr 2; simp
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := a + 2 * π) (F := F)
    (f := fun θ ↦ N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * G θ)
    (fun (k : ℤ) _ ↦ ‖cexp (-(t : ℂ)) ^ k.natAbs ^ 2‖ * M)
    (fun k ↦ (by simp only [F]; exact (by fun_prop : Continuous fun θ : ℝ ↦
      (-cexp (-((t : ℂ) - θ * I))) ^ k.natAbs ^ 2).mul hG : Continuous (F k)).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun θ hθ ↦ by
      simp only [F, norm_mul]; rw [hnF]
      exact mul_le_mul_of_nonneg_left (hM θ (uIoc_subset_uIcc hθ)) (norm_nonneg _))
    (Eventually.of_forall fun _ _ ↦ hsum.mul_right M) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ by
      have h := (N26.n26_p198_summable_phi (τ := (t : ℂ) - θ * I) (by simpa using ht)).2
      simp only [F, N14.n14_phi]
      exact h.hasSum.mul_right (G θ))
  have hk : ∀ k : ℤ, (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in a..a + 2 * π, F k θ =
      if k.natAbs ^ 2 ≤ n then (-1 : ℂ) ^ k.natAbs * (OE (n - k.natAbs ^ 2) : ℂ) else 0 := by
    intro k
    have e : ∀ θ : ℝ, F k θ = (-1 : ℂ) ^ (k.natAbs ^ 2) * (gc 1 ((t : ℂ) - θ * I) *
        cexp (-((t : ℂ) - θ * I)) ^ (k.natAbs ^ 2) * cexp (n * ((t : ℂ) - θ * I))) := fun θ ↦ by
      simp only [F, G]; rw [neg_pow]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, mul_left_comm, n60d_int_shift ht a,
      n60d_neg_one_pow_sq]
    split_ifs <;> simp
  have hs2 := hs.mul_left (((2 * π)⁻¹ : ℝ) : ℂ)
  simp only [hk] at hs2
  have e2 : (∫ θ in a..a + 2 * π, N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) *
      gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))) =
      ∫ θ in a..a + 2 * π, N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * G θ := by
    simp only [G, mul_assoc]
  rw [e2, ← hs2.tsum_eq]
  have hsupp : ∀ k ∉ Finset.Icc (-(n : ℤ)) n,
      (if k.natAbs ^ 2 ≤ n then (-1 : ℂ) ^ k.natAbs * (OE (n - k.natAbs ^ 2) : ℂ) else 0) = 0 := by
    intro k hk
    rw [if_neg]
    intro h
    apply hk
    rw [Finset.mem_Icc]
    have : k.natAbs ≤ n := le_trans (Nat.le_self_pow two_ne_zero _) h
    omega
  rw [tsum_eq_sum hsupp, N55.n55_c]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

end MockTheta.N60
