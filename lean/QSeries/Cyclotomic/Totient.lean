module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Totient sums

Sums of Euler's `φ` that give the degrees of products of cyclotomic polynomials.

* `sum_div_mul_totient` (Gauss): `Σ_{d ≤ k} ⌊k/d⌋ φ(d) = k(k + 1)/2`, stated as `2 Σ = k(k + 1)`;
* `tendsto_sum_totient`: `Σ_{d ≤ n} φ(d) / n² → 3/π²`, via
  `2 Σ_{d ≤ n} φ(d) = Σ_{a ≤ n} μ(a) ⌊n/a⌋ (⌊n/a⌋ + 1)` (`sum_moebius_mul_tri`), dominated
  convergence and `Σ μ(a)/a² = 6/π²` (`tsum_moebius_div_sq`);
* `sum_oddMultCount_mul_totient`: `Σ_{d odd} ν_d(k) φ(d) = k²`, where `ν_d(k) = ⌊(2k + d − 1)/(2d)⌋`
  is the number of odd multiples of the odd number `d` in `[1, 2k − 1]`;
* `tendsto_sumTotientOdd`: `Σ_{d ≤ n, d odd} φ(d) / n² → 2/π²`, from
  `Φ_odd(n) = Φ(n) − 2Φ(⌊n/2⌋) + Φ_odd(⌊n/2⌋)` (`sumTotientOdd_rec`).

Only the main terms are proved, not error terms such as `O(n log n)`.
-/

@[expose] public section

open Finset Filter Topology ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace QSeries.Cyclotomic

lemma sum_moebius_mul_div_eq_totient {n : ℕ} (hn : 0 < n) :
    ∑ a ∈ n.divisors, (μ a : ℤ) * ((n / a : ℕ) : ℤ) = n.totient := by
  have h := (sum_eq_iff_sum_smul_moebius_eq (f := fun n ↦ (n.totient : ℤ))
    (g := fun n ↦ (n : ℤ))).1 (fun n _ ↦ by exact_mod_cast Nat.sum_totient n) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ μ a • (b : ℤ))] at h
  simpa [smul_eq_mul] using h

lemma sum_Icc_ite_dvd {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ a ∈ Icc 1 (n + 1), (if a ∣ n + 1 then f a else 0) = ∑ a ∈ (n + 1).divisors, f a := by
  rw [← sum_filter, Nat.divisors]
  rfl

/-- `2 Σ_{d ≤ n} φ(d) = Σ_{a ≤ n} μ(a) ⌊n/a⌋ (⌊n/a⌋ + 1)`. -/
lemma sum_moebius_mul_tri : ∀ n : ℕ, ∑ a ∈ Icc 1 n, (μ a : ℤ) * ((n / a : ℕ) * ((n / a : ℕ) + 1)) =
    2 * ∑ d ∈ Icc 1 n, (d.totient : ℤ)
  | 0 => by simp
  | n + 1 => by
    have ih := sum_moebius_mul_tri n
    have hstep : ∀ a, (((n + 1) / a : ℕ) : ℤ) * ((((n + 1) / a : ℕ) : ℤ) + 1) =
        ((n / a : ℕ) : ℤ) * (((n / a : ℕ) : ℤ) + 1) +
          if a ∣ n + 1 then 2 * (((n + 1) / a : ℕ) : ℤ) else 0 := by
      intro a
      by_cases h : a ∣ n + 1
      · rw [ite_eq_left h, Nat.succ_div, ite_eq_left h]; push_cast; ring
      · rw [ite_eq_right h, Nat.succ_div, ite_eq_right h]; simp
    have hd : ∑ a ∈ (n + 1).divisors, (μ a : ℤ) * (2 * (((n + 1) / a : ℕ) : ℤ)) =
        2 * (n + 1).totient := by
      rw [← sum_moebius_mul_div_eq_totient (n := n + 1) (by omega), mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    calc ∑ a ∈ Icc 1 (n + 1), (μ a : ℤ) * ((((n + 1) / a : ℕ) : ℤ) * ((((n + 1) / a : ℕ) : ℤ) + 1))
        = ∑ a ∈ Icc 1 (n + 1), ((μ a : ℤ) * (((n / a : ℕ) : ℤ) * (((n / a : ℕ) : ℤ) + 1)) +
            if a ∣ n + 1 then (μ a : ℤ) * (2 * (((n + 1) / a : ℕ) : ℤ)) else 0) :=
          sum_congr rfl fun a _ ↦ by rw [hstep a, mul_add, mul_ite, mul_zero]
      _ = 2 * ∑ d ∈ Icc 1 n, (d.totient : ℤ) + 2 * (n + 1).totient := by
          rw [sum_add_distrib, sum_Icc_ite_dvd, hd, sum_Icc_succ_top (by omega),
            Nat.div_eq_of_lt (by omega : n < n + 1), ih]
          simp
      _ = 2 * ∑ d ∈ Icc 1 (n + 1), (d.totient : ℤ) := by
          rw [sum_Icc_succ_top (by omega)]; ring

/-- `Σ_{d ≤ k} ⌊k/d⌋ φ(d) = k(k+1)/2`, as `2 Σ = k(k+1)`. -/
lemma sum_div_mul_totient : ∀ k : ℕ, 2 * ∑ d ∈ Icc 1 k, k / d * d.totient = k * (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := sum_div_mul_totient k
    have hstep : ∀ d, (k + 1) / d * d.totient =
        k / d * d.totient + if d ∣ k + 1 then d.totient else 0 := by
      intro d; rw [Nat.succ_div]; split_ifs <;> ring
    simp_rw [hstep, sum_add_distrib]
    rw [sum_Icc_ite_dvd k (fun d ↦ d.totient), Nat.sum_totient, sum_Icc_succ_top (by omega),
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

lemma tendsto_natDiv_div {a : ℕ} (ha : 0 < a) :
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
    have := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_mul_tri n)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_ofNat] at this
    rw [← this, sum_div]
    exact sum_congr rfl fun a ha ↦ ite_eq_left ha
  have hlim : Tendsto (fun n ↦ ∑' a, F n a) atTop (𝓝 (∑' a : ℕ, (μ a : ℝ) / (a : ℝ) ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun a : ℕ ↦ 2 * (1 / (a : ℝ) ^ 2))
      ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left 2) (fun a ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [F]
      have hu := tendsto_natDiv_div ha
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


/-- `ν_d(k)`: the number of odd multiples of `d` in `[1, 2k − 1]` (for odd `d`). -/
def oddMultCount (d k : ℕ) : ℕ := (2 * k + d - 1) / (2 * d)

lemma oddMultCount_succ {d : ℕ} (hd : Odd d) (k : ℕ) :
    oddMultCount d (k + 1) = oddMultCount d k + if d ∣ 2 * k + 1 then 1 else 0 := by
  have hd1 : 1 ≤ d := hd.pos
  unfold oddMultCount
  rw [show 2 * (k + 1) + d - 1 = 2 * k + d - 1 + 1 + 1 by omega, Nat.succ_div, Nat.succ_div]
  have h1 : ¬ 2 * d ∣ 2 * k + d - 1 + 1 := by
    intro h
    have := dvd_trans (dvd_mul_right 2 d) h
    obtain ⟨r, hr⟩ := hd
    omega
  have h2 : 2 * d ∣ 2 * k + d - 1 + 1 + 1 ↔ d ∣ 2 * k + 1 := by
    rw [show 2 * k + d - 1 + 1 + 1 = 2 * k + 1 + d by omega]
    constructor
    · intro h
      have := Nat.dvd_sub (dvd_trans (dvd_mul_left d 2) h) (dvd_refl d)
      simpa using this
    · rintro ⟨t, ht⟩
      have ho : Odd (d * t) := by rw [← ht]; exact odd_two_mul_add_one k
      obtain ⟨s, hs⟩ := (Nat.odd_mul.1 ho).2
      exact ⟨s + 1, by rw [ht, hs]; ring⟩
  rw [ite_eq_right h1, add_zero]
  simp only [h2]

lemma oddMultCount_eq_zero {d k : ℕ} (h : 2 * k < d) : oddMultCount d k = 0 :=
  Nat.div_eq_of_lt (by omega)

/-- `Σ_{d odd} ν_d(k) φ(d) = k²`. -/
lemma sum_oddMultCount_mul_totient (k : ℕ) :
    ∑ d ∈ (Icc 1 (2 * k)).filter Odd, oddMultCount d k * d.totient = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : ∑ d ∈ (Icc 1 (2 * k)).filter Odd, oddMultCount d k * d.totient =
        ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd, oddMultCount d k * d.totient := by
      refine sum_subset (fun d hd ↦ ?_) fun d hd hd' ↦ ?_
      · simp only [mem_filter, mem_Icc] at hd ⊢
        exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
      · simp only [mem_filter, mem_Icc] at hd hd'
        have : ¬ d ≤ 2 * k := fun h ↦ hd' ⟨⟨hd.1.1, h⟩, hd.2⟩
        rw [oddMultCount_eq_zero (by omega), zero_mul]
    have hdiv : ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd,
        (if d ∣ 2 * k + 1 then d.totient else 0) = 2 * k + 1 := by
      rw [← sum_filter]
      have hset : ((Icc 1 (2 * (k + 1))).filter Odd).filter (· ∣ 2 * k + 1) =
          (2 * k + 1).divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨-, h4⟩; exact ⟨h4, by omega⟩
        · rintro ⟨h4, -⟩
          have := Nat.le_of_dvd (by omega) h4
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h4 (by omega), by omega⟩,
            Odd.of_dvd_nat (odd_two_mul_add_one k) h4⟩, h4⟩
      rw [hset, Nat.sum_totient]
    calc ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd, oddMultCount d (k + 1) * d.totient
        = ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd,
            (oddMultCount d k * d.totient + if d ∣ 2 * k + 1 then d.totient else 0) :=
          sum_congr rfl fun d hd ↦ by
            rw [oddMultCount_succ (mem_filter.1 hd).2 k, add_mul]
            split_ifs <;> simp
      _ = k ^ 2 + (2 * k + 1) := by rw [sum_add_distrib, ← hsub, ih, hdiv]
      _ = (k + 1) ^ 2 := by ring

/-- `Φ_odd(n) = Σ_{d ≤ n, d odd} φ(d)`. -/
noncomputable def sumTotientOdd (n : ℕ) : ℝ := ∑ d ∈ (Icc 1 n).filter Odd, (d.totient : ℝ)

/-- `Φ(n) = Σ_{d ≤ n} φ(d)`. -/
noncomputable def sumTotient (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, (d.totient : ℝ)

lemma totient_two_mul_real (m : ℕ) :
    ((2 * m).totient : ℝ) = 2 * m.totient - if Odd m then (m.totient : ℝ) else 0 := by
  rcases Nat.even_or_odd m with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), sub_zero,
      Nat.totient_mul_of_dvd (even_iff_two_dvd.1 h)]
    push_cast; ring
  · rw [ite_eq_left h, Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two]
    push_cast; ring

lemma sumTotientOdd_rec (n : ℕ) :
    sumTotientOdd n = sumTotient n - 2 * sumTotient (n / 2) + sumTotientOdd (n / 2) := by
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 n) Odd fun d ↦ (d.totient : ℝ)
  have himg : (Icc 1 n).filter (fun d ↦ ¬ Odd d) = (Icc 1 (n / 2)).image (2 * ·) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image, Nat.not_odd_iff_even]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, even_two_mul m⟩
  have heven : ∑ d ∈ (Icc 1 n).filter (fun d ↦ ¬ Odd d), (d.totient : ℝ) =
      2 * sumTotient (n / 2) - sumTotientOdd (n / 2) := by
    rw [himg, sum_image fun a _ b _ h ↦ by simpa using h]
    simp only [totient_two_mul_real, sum_sub_distrib, ← mul_sum, sumTotient, sumTotientOdd,
      sum_filter]
  rw [sumTotient, ← hsplit, heven]
  unfold sumTotientOdd
  ring

lemma sumTotient_zero : sumTotient 0 = 0 := by simp [sumTotient]

lemma sumTotientOdd_zero : sumTotientOdd 0 = 0 := by simp [sumTotientOdd]

lemma sumTotient_nonneg (n : ℕ) : 0 ≤ sumTotient n := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

lemma sumTotient_le (n : ℕ) : sumTotient n ≤ (n : ℝ) ^ 2 := by
  have h : ∀ d ∈ Icc 1 n, (d.totient : ℝ) ≤ n := fun d hd ↦ by
    have := (Nat.totient_le d).trans (mem_Icc.1 hd).2
    exact_mod_cast this
  calc sumTotient n ≤ ∑ _d ∈ Icc 1 n, (n : ℝ) := sum_le_sum h
    _ = (n : ℝ) ^ 2 := by simp; ring

/-- `e(m) = Φ(m) − 2Φ(⌊m/2⌋) − (2/π²)(m² − ⌊m/2⌋²)`. -/
noncomputable def errTotientOdd (m : ℕ) : ℝ :=
  sumTotient m - 2 * sumTotient (m / 2) - 2 / π ^ 2 * ((m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2)

lemma errTotientOdd_zero : errTotientOdd 0 = 0 := by simp [errTotientOdd, sumTotient_zero]

lemma two_div_pi_sq_le_one : 2 / π ^ 2 ≤ 1 := by
  have := pi_gt_three
  rw [div_le_one (by positivity)]; nlinarith

lemma abs_errTotientOdd_le (m : ℕ) : |errTotientOdd m| ≤ 4 * (m : ℝ) ^ 2 := by
  have h1 := sumTotient_le m; have h2 := sumTotient_le (m / 2)
  have h3 := sumTotient_nonneg m; have h4 := sumTotient_nonneg (m / 2)
  have hm : ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 2
  have hm2 : ((m / 2 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
  have hc := two_div_pi_sq_le_one
  have hc0 : 0 ≤ 2 / π ^ 2 := by positivity
  have hd0 : 0 ≤ (m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2 := by linarith
  have hd1 : 2 / π ^ 2 * ((m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m / 2 : ℕ) : ℝ)]
  have hd2 : 0 ≤ 2 / π ^ 2 * ((m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2) := mul_nonneg hc0 hd0
  rw [errTotientOdd, abs_le]; constructor <;> linarith

lemma div_sq_eq_div_sq_mul (x a b : ℝ) (h : a = 0 → x = 0) :
    x / b ^ 2 = x / a ^ 2 * (a / b) ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [h rfl]
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · field_simp

lemma tendsto_errTotientOdd :
    Tendsto (fun m : ℕ ↦ errTotientOdd m / (m : ℝ) ^ 2) atTop (𝓝 0) := by
  have hΦ : Tendsto (fun m : ℕ ↦ sumTotient m / (m : ℝ) ^ 2) atTop (𝓝 (3 / π ^ 2)) :=
    tendsto_sum_totient
  have hu : Tendsto (fun m : ℕ ↦ ((m / 2 : ℕ) : ℝ) / m) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_natDiv_div (a := 2) (by norm_num)
  have hΦ2 : Tendsto (fun m : ℕ ↦ sumTotient (m / 2) / ((m / 2 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (3 / π ^ 2)) := hΦ.comp (Nat.tendsto_div_const_atTop (by norm_num))
  have hlim := (hΦ.sub ((hΦ2.mul (hu.pow 2)).const_mul 2)).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.pow 2)).const_mul (2 / π ^ 2))
  have e : 3 / π ^ 2 - 2 * (3 / π ^ 2 * (1 / 2) ^ 2) - 2 / π ^ 2 * (1 - (1 / 2) ^ 2) = 0 := by
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [errTotientOdd, sub_div, sub_div, mul_div_assoc,
    div_sq_eq_div_sq_mul (sumTotient (m / 2)) ((m / 2 : ℕ) : ℝ) (m : ℝ) fun h ↦ by
      rw [show m / 2 = 0 by exact_mod_cast h, sumTotient_zero]]
  field_simp

/-- `Σ_{d ≤ n, d odd} φ(d) / n² → 2/π²`. -/
theorem tendsto_sumTotientOdd :
    Tendsto (fun n : ℕ ↦ sumTotientOdd n / (n : ℝ) ^ 2) atTop (𝓝 (2 / π ^ 2)) := by
  set h : ℕ → ℝ := fun n ↦ sumTotientOdd n - 2 / π ^ 2 * (n : ℝ) ^ 2
  have hrec : ∀ n, h n = errTotientOdd n + h (n / 2) := fun n ↦ by
    simp only [h, errTotientOdd]; rw [sumTotientOdd_rec n]; ring
  have hunroll : ∀ J n, h n = ∑ j ∈ range J, errTotientOdd (n / 2 ^ j) + h (n / 2 ^ J) := by
    intro J
    induction J with
    | zero => intro n; simp
    | succ J ih =>
      intro n
      rw [ih n, hrec (n / 2 ^ J), sum_range_succ, Nat.div_div_eq_div_mul, ← pow_succ]
      ring
  have hz : ∀ n j, n < j → n / 2 ^ j = 0 := fun n j hj ↦
    Nat.div_eq_of_lt ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) hj))
  have hsum : ∀ n, h n = ∑ j ∈ range (n + 1), errTotientOdd (n / 2 ^ j) := fun n ↦ by
    rw [hunroll (n + 1) n, hz n (n + 1) (by omega)]
    simp [h, sumTotientOdd_zero]
  set F : ℕ → ℕ → ℝ := fun n j ↦ errTotientOdd (n / 2 ^ j) / (n : ℝ) ^ 2
  have hF : ∀ n, ∑' j, F n j = h n / (n : ℝ) ^ 2 := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1)) fun j hj ↦ by
      simp only [F]
      rw [hz n j (by simp only [mem_range] at hj; omega), errTotientOdd_zero, zero_div],
      hsum n, sum_div]
  have hlim : Tendsto (fun n ↦ ∑' j, F n j) atTop (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ ↦ 4 * (1 / 4 : ℝ) ^ j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4) (fun j ↦ ?_) ?_
    · have hpos : 0 < 2 ^ j := by positivity
      have hu := tendsto_natDiv_div hpos
      have he := tendsto_errTotientOdd.comp (Nat.tendsto_div_const_atTop hpos.ne')
      have := he.mul (hu.pow 2)
      rw [zero_mul] at this
      refine this.congr fun n ↦ ?_
      simp only [Function.comp_apply, F]
      rw [div_sq_eq_div_sq_mul (errTotientOdd (n / 2 ^ j)) ((n / 2 ^ j : ℕ) : ℝ) (n : ℝ) fun h0 ↦ by
        rw [show n / 2 ^ j = 0 by exact_mod_cast h0, errTotientOdd_zero]]
    · refine Eventually.of_forall fun n j ↦ ?_
      simp only [F, norm_div, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hm : ((n / 2 ^ j : ℕ) : ℝ) * 2 ^ j ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n (2 ^ j)
      have hm2 : ((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 4 ^ j ≤ (n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hm 2
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul] at this
        norm_num at this
        exact this
      rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2), div_le_iff₀ (by positivity)]
      have := abs_errTotientOdd_le (n / 2 ^ j)
      have e : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
      calc |errTotientOdd (n / 2 ^ j)| ≤ 4 * ((n / 2 ^ j : ℕ) : ℝ) ^ 2 := this
        _ = 4 * (1 / 4 : ℝ) ^ j * (((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 4 ^ j) := by
            rw [show 4 * (1 / 4 : ℝ) ^ j * (((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 4 ^ j) =
              4 * ((n / 2 ^ j : ℕ) : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ j * 4 ^ j) by ring, e, mul_one]
        _ ≤ 4 * (1 / 4 : ℝ) ^ j * (n : ℝ) ^ 2 := by gcongr
  rw [tsum_zero] at hlim
  have := hlim.add_const (2 / π ^ 2)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hF]
  simp only [h]
  field_simp
  ring

end QSeries.Cyclotomic
