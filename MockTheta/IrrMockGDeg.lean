module

public import MockTheta.IrrMockDefs
public import MockTheta.IrrTotientOdd
public import MockTheta.IrrCyclo
import Mathlib.Tactic

/-!
# v240 Theorem 255: degrees and sizes of the divisors `gZp`, `gZm`, `gZ2`

* `T(M) = Σ_{p ≤ M odd} φ(p)⌊M/p⌋` (`= Σ_{n ≤ M} odd(n)`) satisfies
  `T(M) = ⌈M/2⌉² + T(⌊M/2⌋)` (from `⌊M/p⌋ = ν_p(⌈M/2⌉) + ⌊⌊M/2⌋/p⌋` and `sum_nuO_totient`), so
  `M² ≤ 3T(M) ≤ M² + 2M`;
* `deg gZp = deg gZm = T(M)` (`φ(2p) = φ(p)`, `p` odd), and `deg gZ2 = M(M + 1) − 2T(M)`
  (`φ(2p) = 2φ(p)`, `p` even, and `Σ_{p ≤ M} φ(p)⌊M/p⌋ = M(M + 1)/2` by Gauss's identity);
* all three degrees are `M²/3 + O(M)`, and `|log |g(x)|| ≤ 8M (1 + log M)` for `|x| ≤ 1/2`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- `T(M) = Σ_{p ≤ M odd} ⌊M/p⌋ φ(p)`. -/
def gd_T (M : ℕ) : ℕ := ∑ p ∈ (Icc 1 M).filter Odd, M / p * p.totient

/-- `⌊M/p⌋ = ν_p(⌈M/2⌉) + ⌊⌊M/2⌋/p⌋` for odd `p`. -/
lemma gd_div_split {p : ℕ} (hp : Odd p) (M : ℕ) :
    M / p = nuO p ((M + 1) / 2) + M / 2 / p := by
  obtain ⟨c, rfl⟩ := hp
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
  have h1 : nuO (2 * c + 1) k = t + e := by
    unfold nuO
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
lemma gd_T_rec (M : ℕ) : gd_T M = ((M + 1) / 2) ^ 2 + gd_T (M / 2) := by
  set k := (M + 1) / 2
  have hS : (Icc 1 M).filter Odd = (Icc 1 (2 * k)).filter Odd := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.odd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have e1 : gd_T M = ∑ p ∈ (Icc 1 M).filter Odd, nuO p k * p.totient +
      ∑ p ∈ (Icc 1 M).filter Odd, M / 2 / p * p.totient := by
    rw [gd_T, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [gd_div_split (mem_filter.1 hp).2 M, add_mul]
  have e2 : ∑ p ∈ (Icc 1 M).filter Odd, M / 2 / p * p.totient = gd_T (M / 2) := by
    rw [gd_T]
    symm
    refine sum_subset (fun p hp ↦ ?_) fun p hp hp' ↦ ?_
    · simp only [mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    · simp only [mem_filter, mem_Icc] at hp hp'
      have : M / 2 < p := by
        by_contra h; exact hp' ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      rw [Nat.div_eq_of_lt this, zero_mul]
  rw [e1, e2, hS, sum_nuO_totient]

/-- `M² ≤ 3T(M) ≤ M² + 2M`. -/
lemma gd_T_bounds (M : ℕ) : M ^ 2 ≤ 3 * gd_T M ∧ 3 * gd_T M ≤ M ^ 2 + 2 * M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [gd_T]
    obtain ⟨h1, h2⟩ := ih (M / 2) (by omega)
    rw [gd_T_rec M]
    have hk : (M + 1) / 2 + M / 2 = M := by omega
    have hk2 : M / 2 ≤ (M + 1) / 2 ∧ (M + 1) / 2 ≤ M / 2 + 1 := by omega
    set k := (M + 1) / 2
    set h := M / 2
    rw [← hk]
    constructor <;> nlinarith

/-- `Σ_{p ≤ M} ⌊M/p⌋ φ(p) = M(M + 1)/2` (Gauss's identity). -/
lemma gd_total (M : ℕ) : 2 * ∑ p ∈ Icc 1 M, M / p * p.totient = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e1 : ∑ p ∈ Icc 1 (M + 1), (M + 1) / p * p.totient =
        ∑ p ∈ Icc 1 (M + 1), M / p * p.totient +
          ∑ p ∈ Icc 1 (M + 1), if p ∣ M + 1 then p.totient else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Nat.succ_div]
      split_ifs <;> ring
    have e2 : ∑ p ∈ Icc 1 (M + 1), M / p * p.totient = ∑ p ∈ Icc 1 M, M / p * p.totient := by
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp),
        Nat.div_eq_of_lt (by omega), zero_mul, zero_add]
    have e3 : ∑ p ∈ Icc 1 (M + 1), (if p ∣ M + 1 then p.totient else 0) = M + 1 := by
      rw [← sum_filter]
      have : (Icc 1 (M + 1)).filter (· ∣ M + 1) = (M + 1).divisors := by
        ext p
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
        · rintro ⟨h, -⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
      rw [this, Nat.sum_totient]
    rw [e1, e2, e3, mul_add, ih]; ring

lemma gZp_monic (M : ℕ) : (gZp M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

lemma gZm_monic (M : ℕ) : (gZm M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

lemma gZ2_monic (M : ℕ) : (gZ2 M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

lemma gd_natDegree_gZp (M : ℕ) : (gZp M).natDegree = gd_T M := by
  rw [gZp, natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _, gd_T]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]

lemma gd_natDegree_gZm (M : ℕ) : (gZm M).natDegree = gd_T M := by
  rw [gZm, natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _, gd_T]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic, Nat.totient_mul, Nat.totient_two, one_mul]
  exact Nat.coprime_two_left.2 (mem_filter.1 hp).2

lemma gd_natDegree_gZ2 (M : ℕ) : (gZ2 M).natDegree + 2 * gd_T M = M * (M + 1) := by
  have hodd : (Icc 1 M).filter (fun p ↦ ¬Even p) = (Icc 1 M).filter Odd := by
    ext p; simp [Nat.not_even_iff_odd]
  have hsplit : ∑ p ∈ (Icc 1 M).filter Even, M / p * p.totient + gd_T M =
      ∑ p ∈ Icc 1 M, M / p * p.totient := by
    rw [gd_T, ← hodd]; exact sum_filter_add_sum_filter_not _ _ _
  have hev : (gZ2 M).natDegree = 2 * ∑ p ∈ (Icc 1 M).filter Even, M / p * p.totient := by
    rw [gZ2, natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [natDegree_pow, natDegree_cyclotomic,
      Nat.totient_mul_of_dvd (even_iff_two_dvd.1 (mem_filter.1 hp).2)]
    ring
  have ht := gd_total M
  rw [hev]; omega

/-- From `|f(M) − M²/3| ≤ 2M` to `f(M)/M² → 1/3`. -/
lemma gd_squeeze (f : ℕ → ℝ) (h : ∀ M : ℕ, abs (f M - (M : ℝ) ^ 2 / 3) ≤ 2 * (M : ℝ)) :
    Tendsto (fun M : ℕ ↦ f M / (M : ℝ) ^ 2) atTop (𝓝 (1 / 3)) := by
  have h0 : Tendsto (fun M : ℕ ↦ 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun M : ℕ ↦ 1 / 3 - 2 * (1 / (M : ℝ))) atTop (𝓝 (1 / 3 - 2 * 0)) :=
    tendsto_const_nhds.sub (h0.const_mul 2)
  have hhi : Tendsto (fun M : ℕ ↦ 1 / 3 + 2 * (1 / (M : ℝ))) atTop (𝓝 (1 / 3 + 2 * 0)) :=
    tendsto_const_nhds.add (h0.const_mul 2)
  rw [mul_zero, sub_zero] at hlo
  rw [mul_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hb := abs_le.1 (h M)
    have e : f M / (M : ℝ) ^ 2 = 1 / 3 + (f M - (M : ℝ) ^ 2 / 3) / (M : ℝ) ^ 2 := by
      field_simp; ring
    have e2 : 2 * (1 / (M : ℝ)) = 2 * M / (M : ℝ) ^ 2 := by field_simp
    rw [e, e2]
    first
    | (have := (div_le_div_iff_of_pos_right (c := (M : ℝ) ^ 2) (by positivity)).2 hb.1
       rw [neg_div] at this; linarith)
    | (have := (div_le_div_iff_of_pos_right (c := (M : ℝ) ^ 2) (by positivity)).2 hb.2
       linarith)

lemma gd_T_real (M : ℕ) : abs ((gd_T M : ℝ) - (M : ℝ) ^ 2 / 3) ≤ 2 * (M : ℝ) := by
  obtain ⟨h1, h2⟩ := gd_T_bounds M
  have h1' : ((M : ℝ)) ^ 2 ≤ 3 * gd_T M := by exact_mod_cast h1
  have h2' : 3 * (gd_T M : ℝ) ≤ (M : ℝ) ^ 2 + 2 * M := by exact_mod_cast h2
  rw [abs_le]; constructor <;> nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]

theorem tendsto_gZp :
    Tendsto (fun M : ℕ ↦ ((gZp M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 3)) :=
  gd_squeeze _ fun M ↦ by rw [gd_natDegree_gZp]; exact gd_T_real M

theorem tendsto_gZm :
    Tendsto (fun M : ℕ ↦ ((gZm M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 3)) :=
  gd_squeeze _ fun M ↦ by rw [gd_natDegree_gZm]; exact gd_T_real M

theorem tendsto_gZ2 :
    Tendsto (fun M : ℕ ↦ ((gZ2 M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 (1 / 3)) := by
  refine gd_squeeze _ fun M ↦ ?_
  have e : ((gZ2 M).natDegree : ℝ) + 2 * gd_T M = M * (M + 1) := by
    exact_mod_cast gd_natDegree_gZ2 M
  obtain ⟨h1, h2⟩ := gd_T_bounds M
  have h1' : ((M : ℝ)) ^ 2 ≤ 3 * gd_T M := by exact_mod_cast h1
  have h2' : 3 * (gd_T M : ℝ) ≤ (M : ℝ) ^ 2 + 2 * M := by exact_mod_cast h2
  rw [abs_le]; constructor <;> nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]

/-- `|log |∏_{p ∈ S} Φ_{f(p)}(x)^{⌊M/p⌋}|| ≤ 8M (1 + log M)` for `S ⊆ [1, M]`, `f(p) ≥ 1`. -/
lemma gd_abs_log_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 M)
    (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p) :
    (∏ p ∈ S, cyclotomic (f p) ℤ ^ (M / p)).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((∏ p ∈ S, cyclotomic (f p) ℤ ^ (M / p)).eval₂ (Int.castRingHom ℝ) x))|
        ≤ 8 * M * (1 + Real.log M) := by
  have e : (∏ p ∈ S, cyclotomic (f p) ℤ ^ (M / p)).eval₂ (Int.castRingHom ℝ) x =
      ∏ p ∈ S, ((cyclotomic (f p) ℝ).eval x) ^ (M / p) := by
    rw [eval₂_eq_eval_map, Polynomial.map_prod, eval_prod]
    simp [Polynomial.map_pow, map_cyclotomic]
  have hpos : ∀ p ∈ S, 0 < p := fun p hp ↦ (mem_Icc.1 (hS hp)).1
  have hne : ∀ p ∈ S, (cyclotomic (f p) ℝ).eval x ≠ 0 := fun p hp ↦
    eval_cyc_ne_zero hx (hf p hp)
  refine ⟨by rw [e]; exact prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hne p hp), ?_⟩
  rw [e, abs_prod, Real.log_prod fun p hp ↦ by
    rw [abs_pow]; exact pow_ne_zero _ (abs_ne_zero.2 (hne p hp))]
  simp_rw [abs_pow, Real.log_pow]
  have hl : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc |∑ p ∈ S, ((M / p : ℕ) : ℝ) * Real.log (abs ((cyclotomic (f p) ℝ).eval x))|
      ≤ ∑ p ∈ S, ((M / p : ℕ) : ℝ) * 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        rw [abs_mul, Nat.abs_cast]
        gcongr
        exact abs_log_cyc_le hx (hf p hp)
    _ ≤ ∑ p ∈ Icc 1 M, (M : ℝ) * (p : ℝ)⁻¹ * 2 := by
        refine (sum_le_sum fun p hp ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity)
        gcongr
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = 2 * M * (harmonic M : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * M * (1 + Real.log M) := by
        gcongr; exact harmonic_le_one_add_log M
    _ ≤ 8 * M * (1 + Real.log M) := by
        have : (0 : ℝ) ≤ M := M.cast_nonneg
        nlinarith

theorem abs_log_gZp_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gZp M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gZp M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) id fun _ hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1

theorem abs_log_gZm_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gZm M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gZm M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) (2 * ·) fun p hp ↦ by
    have := (mem_Icc.1 (mem_filter.1 hp).1).1; omega

theorem abs_log_gZ2_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gZ2 M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((gZ2 M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + Real.log M) :=
  gd_abs_log_le hx M _ (filter_subset _ _) (2 * ·) fun p hp ↦ by
    have := (mem_Icc.1 (mem_filter.1 hp).1).1; omega

end MockTheta.V239
