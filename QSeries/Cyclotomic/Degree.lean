module

public import QSeries.Cyclotomic.Totient
public import QSeries.Cyclotomic.Product
import Mathlib.Tactic

/-!
# Degrees of the window divisors `∏_d Φ_d^{⌊M/d⌋}`

The window divisors of `QSeries.Cyclotomic.QPochhammer` have the shape
`∏_{d ∈ S, d ≤ M} Φ_d^{⌊M/d⌋}`. Their degrees are the sums `Σ_{d ∈ S, d ≤ M} ⌊M/d⌋ φ(d)`:

* all `d` (`prod_cyclotomic_pow_div_eq`): `∏_{d ≤ M} Φ_d^{⌊M/d⌋} = ∏_{n ≤ M} (Xⁿ − 1)`, of degree
  `M(M + 1)/2`;
* odd `d` (`sumOddDivMulTotient`): `T(M) = Σ_{d ≤ M odd} ⌊M/d⌋ φ(d)` satisfies
  `T(M) = ⌈M/2⌉² + T(⌊M/2⌋)` and `M² ≤ 3T(M) ≤ M² + 2M`, so `T(M)/M² → 1/3`;
* even `d`: `Σ_{d ≤ M even} ⌊M/d⌋ φ(d) = M(M + 1)/2 − T(M)`, so the ratio tends to `1/6`.

The corresponding statements for the polynomials are `natDegree_prod_cyclotomic_pow_div_odd`,
`tendsto_natDegree_prod_cyclotomic_pow_div_odd` and the `even` versions.
-/

@[expose] public section

open Finset Polynomial Filter Topology

namespace QSeries.Cyclotomic

/-- `∏_{d ≤ M} Φ_d^{⌊M/d⌋} = ∏_{n ≤ M} (Xⁿ − 1)`, over any commutative ring. -/
theorem prod_cyclotomic_pow_div_eq (R : Type*) [CommRing R] (M : ℕ) :
    ∏ d ∈ Icc 1 M, cyclotomic d R ^ (M / d) = ∏ n ∈ Icc 1 M, ((X : R[X]) ^ n - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep : ∀ d ∈ Icc 1 (M + 1), cyclotomic d R ^ ((M + 1) / d) =
        cyclotomic d R ^ (M / d) * (if d ∣ M + 1 then cyclotomic d R else 1) := by
      intro d _
      rw [Nat.succ_div]
      split_ifs <;> simp [pow_succ]
    rw [prod_congr rfl hstep, prod_mul_distrib, prod_ite, prod_const_one, mul_one,
      ← insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp),
      Nat.div_eq_of_lt (by omega : M < M + 1), pow_zero, one_mul, ih,
      prod_insert (by simp), mul_comm (X ^ (M + 1) - 1)]
    congr 1
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega) R]
    refine prod_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [mem_filter, mem_insert, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      have := Nat.le_of_dvd (by omega) h
      refine ⟨?_, h⟩
      rcases Nat.lt_or_ge d (M + 1) with h' | h'
      · exact Or.inr ⟨Nat.pos_of_dvd_of_pos h (by omega), by omega⟩
      · exact Or.inl (by omega)

/-- `deg ∏_{d ≤ M} Φ_d^{⌊M/d⌋} = M(M + 1)/2`, as `2 deg = M(M + 1)`. -/
theorem natDegree_prod_cyclotomic_pow_div (R : Type*) [CommRing R] [Nontrivial R] (M : ℕ) :
    2 * (∏ d ∈ Icc 1 M, cyclotomic d R ^ (M / d)).natDegree = M * (M + 1) := by
  have := natDegree_prod_cyclotomic_pow R (Icc 1 M) id fun d ↦ M / d
  simp only [id] at this
  rw [this]
  exact sum_div_mul_totient M

/-- `T(M) = Σ_{d ≤ M, d odd} ⌊M/d⌋ φ(d)`. -/
def sumOddDivMulTotient (M : ℕ) : ℕ := ∑ d ∈ (Icc 1 M).filter Odd, M / d * d.totient

/-- `⌊M/d⌋ = ν_d(⌈M/2⌉) + ⌊⌊M/2⌋/d⌋` for odd `d`. -/
lemma div_eq_oddMultCount_add {d : ℕ} (hd : Odd d) (M : ℕ) :
    M / d = oddMultCount d ((M + 1) / 2) + M / 2 / d := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨t, e, s, he, hs, hM⟩ : ∃ t e s, e < 2 ∧ s < 2 * c + 1 ∧
      M = (2 * c + 1) * (2 * t + e) + s :=
    ⟨M / (2 * c + 1) / 2, M / (2 * c + 1) % 2, M % (2 * c + 1), Nat.mod_lt _ (by norm_num),
      Nat.mod_lt _ (by omega), by
        rw [Nat.div_add_mod (M / (2 * c + 1)) 2, Nat.div_add_mod]⟩
  have h0 : M / (2 * c + 1) = 2 * t + e := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
  have h2 : M / 2 / (2 * c + 1) = t := by
    rw [Nat.div_div_eq_div_mul]
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> interval_cases e <;> nlinarith
  set k := (M + 1) / 2 with hkdef
  have hk : M ≤ 2 * k ∧ 2 * k ≤ M + 1 := by omega
  have hpar : e = 1 → s = 0 → 2 * k = M + 1 := by
    intro he1 hs0
    have hodd : Odd M := by
      rw [hM, he1, hs0, add_zero]
      exact (odd_two_mul_add_one c).mul (odd_two_mul_add_one t)
    obtain ⟨r, hr⟩ := hodd
    omega
  have h1 : oddMultCount (2 * c + 1) k = t + e := by
    unfold oddMultCount
    rw [show 2 * k + (2 * c + 1) - 1 = 2 * k + 2 * c by omega]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · interval_cases e
      · nlinarith
      · rcases Nat.eq_zero_or_pos s with hs0 | hs0
        · have := hpar rfl hs0
          nlinarith
        · nlinarith
    · interval_cases e <;> nlinarith
  rw [h0, h1, h2]; ring

/-- `T(M) = ⌈M/2⌉² + T(⌊M/2⌋)`. -/
lemma sumOddDivMulTotient_rec (M : ℕ) :
    sumOddDivMulTotient M = ((M + 1) / 2) ^ 2 + sumOddDivMulTotient (M / 2) := by
  set k := (M + 1) / 2
  have hS : (Icc 1 M).filter Odd = (Icc 1 (2 * k)).filter Odd := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.odd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have e1 : sumOddDivMulTotient M = ∑ p ∈ (Icc 1 M).filter Odd, oddMultCount p k * p.totient +
      ∑ p ∈ (Icc 1 M).filter Odd, M / 2 / p * p.totient := by
    rw [sumOddDivMulTotient, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [div_eq_oddMultCount_add (mem_filter.1 hp).2 M, add_mul]
  have e2 : ∑ p ∈ (Icc 1 M).filter Odd, M / 2 / p * p.totient =
      sumOddDivMulTotient (M / 2) := by
    rw [sumOddDivMulTotient]
    symm
    refine sum_subset (fun p hp ↦ ?_) fun p hp hp' ↦ ?_
    · simp only [mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    · simp only [mem_filter, mem_Icc] at hp hp'
      have : M / 2 < p := by
        by_contra h; exact hp' ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      rw [Nat.div_eq_of_lt this, zero_mul]
  rw [e1, e2, hS, sum_oddMultCount_mul_totient]

/-- `M² ≤ 3T(M) ≤ M² + 2M`. -/
theorem sumOddDivMulTotient_bounds (M : ℕ) :
    M ^ 2 ≤ 3 * sumOddDivMulTotient M ∧ 3 * sumOddDivMulTotient M ≤ M ^ 2 + 2 * M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [sumOddDivMulTotient]
    obtain ⟨h1, h2⟩ := ih (M / 2) (by omega)
    rw [sumOddDivMulTotient_rec M]
    have hk : (M + 1) / 2 + M / 2 = M := by omega
    have hk2 : M / 2 ≤ (M + 1) / 2 ∧ (M + 1) / 2 ≤ M / 2 + 1 := by omega
    set k := (M + 1) / 2
    set h := M / 2
    rw [← hk]
    constructor <;> nlinarith

/-- `Σ_{d ≤ M even} ⌊M/d⌋ φ(d) + T(M) = M(M + 1)/2`, as `2(Σ + T) = M(M + 1)`. -/
theorem sum_even_div_mul_totient_add (M : ℕ) :
    2 * (∑ d ∈ (Icc 1 M).filter Even, M / d * d.totient + sumOddDivMulTotient M) =
      M * (M + 1) := by
  have hodd : (Icc 1 M).filter (fun p ↦ ¬Even p) = (Icc 1 M).filter Odd := by
    ext p; simp [Nat.not_even_iff_odd]
  rw [sumOddDivMulTotient, ← hodd, sum_filter_add_sum_filter_not]
  exact sum_div_mul_totient M

/-- From `|f(M) − cM²| ≤ C·M` to `f(M)/M² → c`. -/
lemma tendsto_div_sq_of_abs_sub_le (f : ℕ → ℝ) (c C : ℝ)
    (h : ∀ M : ℕ, |f M - c * (M : ℝ) ^ 2| ≤ C * M) :
    Tendsto (fun M : ℕ ↦ f M / (M : ℝ) ^ 2) atTop (𝓝 c) := by
  have h0 : Tendsto (fun M : ℕ ↦ C * (1 / (M : ℝ))) atTop (𝓝 (C * 0)) :=
    tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at h0
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (h0.congr fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Real.norm_eq_abs, show f M / (M : ℝ) ^ 2 - c = (f M - c * (M : ℝ) ^ 2) / (M : ℝ) ^ 2 by
    field_simp, abs_div, abs_of_pos (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity),
    div_le_iff₀ (by positivity)]
  calc |f M - c * (M : ℝ) ^ 2| ≤ C * M := h M
    _ = C * (1 / M) * M ^ 2 := by field_simp

/-- `T(M)/M² → 1/3`. -/
theorem tendsto_sumOddDivMulTotient :
    Tendsto (fun M : ℕ ↦ (sumOddDivMulTotient M : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 3)) := by
  refine tendsto_div_sq_of_abs_sub_le _ _ 1 fun M ↦ ?_
  obtain ⟨h1, h2⟩ := sumOddDivMulTotient_bounds M
  have h1' : ((M : ℝ)) ^ 2 ≤ 3 * sumOddDivMulTotient M := by exact_mod_cast h1
  have h2' : 3 * (sumOddDivMulTotient M : ℝ) ≤ (M : ℝ) ^ 2 + 2 * M := by exact_mod_cast h2
  rw [abs_le]; constructor <;> nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]

/-- `deg ∏_{d ≤ M odd} Φ_d^{⌊M/d⌋} = T(M)`. -/
theorem natDegree_prod_cyclotomic_pow_div_odd (R : Type*) [CommRing R] [Nontrivial R] (M : ℕ) :
    (∏ d ∈ (Icc 1 M).filter Odd, cyclotomic d R ^ (M / d)).natDegree =
      sumOddDivMulTotient M :=
  by simpa [sumOddDivMulTotient] using
    natDegree_prod_cyclotomic_pow R ((Icc 1 M).filter Odd) id fun d ↦ M / d

/-- `deg ∏_{d ≤ M odd} Φ_d^{⌊M/d⌋} / M² → 1/3`. -/
theorem tendsto_natDegree_prod_cyclotomic_pow_div_odd (R : Type*) [CommRing R] [Nontrivial R] :
    Tendsto (fun M : ℕ ↦
      ((∏ d ∈ (Icc 1 M).filter Odd, cyclotomic d R ^ (M / d)).natDegree : ℝ) / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 3)) := by
  simp_rw [natDegree_prod_cyclotomic_pow_div_odd]
  exact tendsto_sumOddDivMulTotient

/-- `deg ∏_{d ≤ M even} Φ_d^{⌊M/d⌋} + T(M) = M(M + 1)/2`, as `2(deg + T) = M(M + 1)`. -/
theorem natDegree_prod_cyclotomic_pow_div_even (R : Type*) [CommRing R] [Nontrivial R]
    (M : ℕ) :
    2 * ((∏ d ∈ (Icc 1 M).filter Even, cyclotomic d R ^ (M / d)).natDegree +
      sumOddDivMulTotient M) = M * (M + 1) := by
  have := natDegree_prod_cyclotomic_pow R ((Icc 1 M).filter Even) id fun d ↦ M / d
  simp only [id] at this
  rw [this]
  exact sum_even_div_mul_totient_add M

/-- `deg ∏_{d ≤ M even} Φ_d^{⌊M/d⌋} / M² → 1/6`. -/
theorem tendsto_natDegree_prod_cyclotomic_pow_div_even (R : Type*) [CommRing R]
    [Nontrivial R] :
    Tendsto (fun M : ℕ ↦
      ((∏ d ∈ (Icc 1 M).filter Even, cyclotomic d R ^ (M / d)).natDegree : ℝ) / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 6)) := by
  refine tendsto_div_sq_of_abs_sub_le _ _ 1 fun M ↦ ?_
  have e : 2 * (((∏ d ∈ (Icc 1 M).filter Even, cyclotomic d R ^ (M / d)).natDegree : ℝ) +
      sumOddDivMulTotient M) = M * (M + 1) := by
    exact_mod_cast natDegree_prod_cyclotomic_pow_div_even R M
  obtain ⟨h1, h2⟩ := sumOddDivMulTotient_bounds M
  have h1' : ((M : ℝ)) ^ 2 ≤ 3 * sumOddDivMulTotient M := by exact_mod_cast h1
  have h2' : 3 * (sumOddDivMulTotient M : ℝ) ≤ (M : ℝ) ^ 2 + 2 * M := by exact_mod_cast h2
  rw [abs_le]; constructor <;> nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]

end QSeries.Cyclotomic
