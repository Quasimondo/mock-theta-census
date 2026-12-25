module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The totient sums of v239 §3

* `Σ_{d ≤ k} ⌊k/d⌋ φ(d) = k(k+1)/2` (from `Σ_{d | n} φ(d) = n`);
* `Σ_{d ≤ n} φ(d) / n² → 3/π²` (v239 uses `Σ_{d ≤ x} φ(d) = 3x²/π² + O(x log x)`; only the main
  term is needed): `2 Σ_{d ≤ n} φ(d) = Σ_{a ≤ n} μ(a) ⌊n/a⌋ (⌊n/a⌋ + 1)` by induction on `n`,
  dominated convergence, and `Σ μ(a)/a² = 1/ζ(2) = 6/π²`.
-/

@[expose] public section

open Finset Filter Topology ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace MockTheta.V239

lemma totient_moebius {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ n.divisors, (μ a : ℤ) * ((n / a : ℕ) : ℤ) = n.totient := by
  have h := (sum_eq_iff_sum_smul_moebius_eq (f := fun n ↦ (n.totient : ℤ))
    (g := fun n ↦ (n : ℤ))).1 (fun n _ ↦ by exact_mod_cast Nat.sum_totient n) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ μ a • (b : ℤ))] at h
  simpa [smul_eq_mul] using h

lemma sum_Icc_dvd {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ a ∈ Icc 1 (n + 1), (if a ∣ n + 1 then f a else 0) = ∑ a ∈ (n + 1).divisors, f a := by
  rw [← sum_filter, Nat.divisors]
  rfl

/-- `2 Σ_{d ≤ n} φ(d) = Σ_{a ≤ n} μ(a) ⌊n/a⌋ (⌊n/a⌋ + 1)`. -/
lemma sum_moebius_tri : ∀ n : ℕ, ∑ a ∈ Icc 1 n, (μ a : ℤ) * ((n / a : ℕ) * ((n / a : ℕ) + 1)) =
    2 * ∑ d ∈ Icc 1 n, (d.totient : ℤ)
  | 0 => by simp
  | n + 1 => by
    have ih := sum_moebius_tri n
    have hstep : ∀ a, (((n + 1) / a : ℕ) : ℤ) * ((((n + 1) / a : ℕ) : ℤ) + 1) =
        ((n / a : ℕ) : ℤ) * (((n / a : ℕ) : ℤ) + 1) +
          if a ∣ n + 1 then 2 * (((n + 1) / a : ℕ) : ℤ) else 0 := by
      intro a
      by_cases h : a ∣ n + 1
      · rw [ite_eq_left h, Nat.succ_div, ite_eq_left h]; push_cast; ring
      · rw [ite_eq_right h, Nat.succ_div, ite_eq_right h]; simp
    have hd : ∑ a ∈ (n + 1).divisors, (μ a : ℤ) * (2 * (((n + 1) / a : ℕ) : ℤ)) =
        2 * (n + 1).totient := by
      rw [← totient_moebius (n := n + 1) (by omega), mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    calc ∑ a ∈ Icc 1 (n + 1), (μ a : ℤ) * ((((n + 1) / a : ℕ) : ℤ) * ((((n + 1) / a : ℕ) : ℤ) + 1))
        = ∑ a ∈ Icc 1 (n + 1), ((μ a : ℤ) * (((n / a : ℕ) : ℤ) * (((n / a : ℕ) : ℤ) + 1)) +
            if a ∣ n + 1 then (μ a : ℤ) * (2 * (((n + 1) / a : ℕ) : ℤ)) else 0) :=
          sum_congr rfl fun a _ ↦ by rw [hstep a, mul_add, mul_ite, mul_zero]
      _ = 2 * ∑ d ∈ Icc 1 n, (d.totient : ℤ) + 2 * (n + 1).totient := by
          rw [sum_add_distrib, sum_Icc_dvd, hd, sum_Icc_succ_top (by omega),
            Nat.div_eq_of_lt (by omega : n < n + 1), ih]
          simp
      _ = 2 * ∑ d ∈ Icc 1 (n + 1), (d.totient : ℤ) := by
          rw [sum_Icc_succ_top (by omega)]; ring

/-- `Σ_{d ≤ k} ⌊k/d⌋ φ(d) = k(k+1)/2`, as `2 Σ = k(k+1)`. -/
lemma sum_div_totient : ∀ k : ℕ, 2 * ∑ d ∈ Icc 1 k, k / d * d.totient = k * (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := sum_div_totient k
    have hstep : ∀ d, (k + 1) / d * d.totient =
        k / d * d.totient + if d ∣ k + 1 then d.totient else 0 := by
      intro d; rw [Nat.succ_div]; split_ifs <;> ring
    simp_rw [hstep, sum_add_distrib]
    rw [sum_Icc_dvd k (fun d ↦ d.totient), Nat.sum_totient, sum_Icc_succ_top (by omega),
      Nat.div_eq_of_lt (by omega : k < k + 1), zero_mul, add_zero, mul_add, ih]
    ring

/-- `Σ μ(a)/a² = 6/π²`. -/
lemma tsum_moebius_div_sq : ∑' a : ℕ, (μ a : ℝ) / (a : ℝ) ^ 2 = 6 / π ^ 2 := by
  have h := LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  have hL : L ↗μ 2 = 6 / (π : ℂ) ^ 2 := by
    field_simp at h ⊢; linear_combination h
  have e : ((∑' a : ℕ, (μ a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) = L ↗μ 2 := by
    rw [Complex.ofReal_tsum, LSeries]
    congr 1; ext n
    rw [LSeries.term_def]
    split_ifs with hn
    · simp [hn]
    · rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
  have := e.trans hL
  exact_mod_cast this

lemma tendsto_div_div {a : ℕ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ ((n / a : ℕ) : ℝ) / n) atTop (𝓝 (1 / a)) := by
  have hl : Tendsto (fun n : ℕ ↦ 1 / (a : ℝ) - 1 / n) atTop (𝓝 (1 / a)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have h1 : (n : ℝ) < ((n / a : ℕ) + 1) * a := by
      have := Nat.lt_div_mul_add (a := n) ha
      exact_mod_cast (by linarith [Nat.lt_succ_iff.2 (le_refl (n / a))] : n < (n / a + 1) * a)
    rw [div_sub_div _ _ ha'.ne' hn'.ne', div_le_div_iff₀ (by positivity) hn']
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    rw [div_le_div_iff₀ hn' ha', one_mul]
    have := Nat.div_mul_le_self n a
    exact_mod_cast this

/-- `Σ_{d ≤ n} φ(d) / n² → 3/π²`. -/
theorem tendsto_sum_totient :
    Tendsto (fun n : ℕ ↦ (∑ d ∈ Icc 1 n, (d.totient : ℝ)) / (n : ℝ) ^ 2) atTop (𝓝 (3 / π ^ 2)) := by
  set F : ℕ → ℕ → ℝ := fun n a ↦ if a ∈ Icc 1 n then
    (μ a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1)) / (n : ℝ) ^ 2 else 0
  have hF : ∀ n, ∑' a, F n a = 2 * (∑ d ∈ Icc 1 n, (d.totient : ℝ)) / (n : ℝ) ^ 2 := by
    intro n
    rw [tsum_eq_sum (s := Icc 1 n) fun a ha ↦ ite_eq_right ha]
    have := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_tri n)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_ofNat] at this
    rw [← this, sum_div]
    exact sum_congr rfl fun a ha ↦ ite_eq_left ha
  have hlim : Tendsto (fun n ↦ ∑' a, F n a) atTop (𝓝 (∑' a : ℕ, (μ a : ℝ) / (a : ℝ) ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun a : ℕ ↦ 2 * (1 / (a : ℝ) ^ 2))
      ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left 2) (fun a ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [F]
      have hu := tendsto_div_div ha
      have hv : Tendsto (fun n : ℕ ↦ ((n / a : ℕ) : ℝ) / n * (((n / a : ℕ) : ℝ) / n + 1 / n))
          atTop (𝓝 (1 / a * (1 / a + 0))) :=
        hu.mul (hu.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have := hv.const_mul (μ a : ℝ)
      have e : (μ a : ℝ) * (1 / a * (1 / a + 0)) = (μ a : ℝ) / (a : ℝ) ^ 2 := by
        rw [add_zero]; field_simp
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop a] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        have : 0 < n := by omega
        exact_mod_cast this.ne'
      have hFa : F n a = (μ a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1)) / (n : ℝ) ^ 2 :=
        ite_eq_left (mem_Icc.2 ⟨ha, hn⟩)
      rw [hFa]
      field_simp
    · refine Eventually.of_forall fun n a ↦ ?_
      simp only [F]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := mem_Icc.1 h
        have ha : (0 : ℝ) < a := by exact_mod_cast h1
        have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hq1 : (1 : ℝ) ≤ ((n / a : ℕ) : ℝ) := by
          exact_mod_cast (Nat.one_le_div_iff (by omega)).2 h2
        have hq : ((n / a : ℕ) : ℝ) * a ≤ n := by exact_mod_cast Nat.div_mul_le_self n a
        have hμ : |(μ a : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < ((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1)),
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2), div_le_iff₀ (by positivity)]
        have h3 : ((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) ≤ 2 * ((n : ℝ) / a) ^ 2 := by
          rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
          have h4 : (((n / a : ℕ) : ℝ) * a) ^ 2 ≤ (n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq 2
          nlinarith [sq_nonneg (a : ℝ)]
        calc |(μ a : ℝ)| * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1)) ≤
              1 * (2 * ((n : ℝ) / a) ^ 2) := by gcongr
          _ = 2 * (1 / (a : ℝ) ^ 2) * (n : ℝ) ^ 2 := by field_simp
      · simp only [norm_zero]; positivity
  rw [tsum_moebius_div_sq] at hlim
  have := hlim.const_mul (1 / 2)
  rw [show 1 / 2 * (6 / π ^ 2) = 3 / π ^ 2 by ring] at this
  refine this.congr fun n ↦ ?_
  rw [hF]; ring

end MockTheta.V239
