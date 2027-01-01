module

public import MockTheta.IrrMaassWindow
import Mathlib.Tactic

/-!
# v240: degree and size of the sharp window divisor `g_M^{(0,♯)}`

`n₀^♯(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 1) = 1 + #{3 ≤ k ≤ 2M : p ≤ ⌊2M/k⌋}` for `1 ≤ p ≤ M`, so
`deg g_M^{(0,♯)} = S(M) + Σ_{3 ≤ k ≤ 2M} S(⌊2M/k⌋)` and
`deg g_M^{(0,♯)}/M² → (2/π²)(1 + 4 Σ_{k ≥ 3} k⁻²) = 4/3 − 8/π²`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real Function

namespace MockTheta.V239

lemma g0s_monic (s M : ℕ) : (g0s s M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _

lemma sd_natDegree_g0s (s M : ℕ) : (g0s s M).natDegree =
    ∑ p ∈ (Icc 1 M).filter (fun p ↦ p % 2 = s % 2), n0s M p * (2 * p).totient := by
  rw [g0s, natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ ℤ).pow _]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]


/-- `|log |g_M^{(0,♯)}(x)|| ≤ 4M (1 + log M)`. -/
theorem abs_log_g0s_le {x : ℝ} (hx : |x| ≤ 1 / 2) (s M : ℕ) :
    (g0s s M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |Real.log (abs ((g0s s M).eval₂ (Int.castRingHom ℝ) x))| ≤ 4 * M * (1 + Real.log M) := by
  set S := (Icc 1 M).filter (fun p ↦ p % 2 = s % 2)
  have e : (g0s s M).eval₂ (Int.castRingHom ℝ) x =
      ∏ p ∈ S, ((cyclotomic (2 * p) ℝ).eval x) ^ n0s M p := by
    rw [eval₂_eq_eval_map, g0s, Polynomial.map_prod, eval_prod]
    simp [Polynomial.map_pow, map_cyclotomic, S]
  have hpos : ∀ p ∈ S, 0 < p := fun p hp ↦ (mem_Icc.1 (mem_filter.1 hp).1).1
  have hne : ∀ p ∈ S, (cyclotomic (2 * p) ℝ).eval x ≠ 0 := fun p hp ↦
    eval_cyc_ne_zero hx (by have := hpos p hp; omega)
  refine ⟨by rw [e]; exact prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hne p hp), ?_⟩
  rw [e, abs_prod, Real.log_prod fun p hp ↦ by
    rw [abs_pow]; exact pow_ne_zero _ (abs_ne_zero.2 (hne p hp))]
  simp_rw [abs_pow, Real.log_pow]
  calc |∑ p ∈ S, ((n0s M p : ℕ) : ℝ) * Real.log (abs ((cyclotomic (2 * p) ℝ).eval x))|
      ≤ ∑ p ∈ S, ((n0s M p : ℕ) : ℝ) * 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        rw [abs_mul, Nat.abs_cast]
        gcongr
        exact abs_log_cyc_le hx (by have := hpos p hp; omega)
    _ ≤ ∑ p ∈ Icc 1 M, 2 * (M : ℝ) * (p : ℝ)⁻¹ * 2 := by
        refine (sum_le_sum fun p hp ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦ by positivity)
        gcongr
        calc ((n0s M p : ℕ) : ℝ) ≤ ((2 * M / p : ℕ) : ℝ) := by
              have : M / p ≤ 2 * M / p := Nat.div_le_div_right (by omega)
              exact_mod_cast (show n0s M p ≤ 2 * M / p from max_le this (Nat.sub_le _ _))
          _ ≤ 2 * (M : ℝ) * (p : ℝ)⁻¹ := by
              rw [← div_eq_mul_inv]
              exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 2 * M) (n := p))
    _ = 4 * M * (harmonic M : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * M * (1 + Real.log M) := by
        gcongr; exact harmonic_le_one_add_log M


/-- The sharp window divisor (even cyclotomic indices) is coprime to the odd divisor. -/
theorem isCoprime_g0s_gM2 (s M : ℕ) :
    IsCoprime ((g0s s M).map (Int.castRingHom ℚ)) ((gM2 M M).map (Int.castRingHom ℚ)) := by
  rw [g0s, gM2, Polynomial.map_prod, Polynomial.map_prod]
  refine IsCoprime.prod_left fun p _ ↦ IsCoprime.prod_right fun d hd ↦ ?_
  simp only [Polynomial.map_pow, map_cyclotomic]
  refine (cyclotomic.isCoprime_rat ?_).pow
  intro h
  have hodd := (mem_filter.1 hd).2
  rw [← h] at hodd
  exact Nat.not_even_iff_odd.2 hodd (even_two_mul p)

/-- `n₀^♯(p) = 1 + #{3 ≤ k ≤ 2M : p ≤ ⌊2M/k⌋}` for `1 ≤ p ≤ M`. -/
lemma sd_n0s_eq {M p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ M) :
    n0s M p = 1 + ((Icc 3 (2 * M)).filter (fun k ↦ p ≤ 2 * M / k)).card := by
  have hp : 0 < p := h1
  have hset : (Icc 3 (2 * M)).filter (fun k ↦ p ≤ 2 * M / k) = Icc 3 (2 * M / p) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk4, -⟩, hk⟩
      refine ⟨hk4, (Nat.le_div_iff_mul_le hp).2 ?_⟩
      have := (Nat.le_div_iff_mul_le (by omega)).1 hk
      linarith
    · rintro ⟨hk4, hk⟩
      have hkp := (Nat.le_div_iff_mul_le hp).1 hk
      refine ⟨⟨hk4, by nlinarith⟩, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩
  rw [hset, Nat.card_Icc]
  have hu : 1 ≤ M / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hv1 : 2 * (M / p) ≤ 2 * M / p :=
    (Nat.le_div_iff_mul_le hp).2 (by have := Nat.div_mul_le_self M p; linarith)
  have hv2 : 2 * M / p < 2 * (M / p) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have := Nat.lt_mul_div_succ M hp
    linarith
  unfold n0s
  generalize M / p = u at *
  generalize 2 * M / p = v at *
  omega

lemma sd_natDegree_g0s_eq (s M : ℕ) : ((g0s s M).natDegree : ℝ) =
    Sw s M + ∑ k ∈ Icc 3 (2 * M), Sw s (2 * M / k) := by
  set S := (Icc 1 M).filter (fun p ↦ p % 2 = s % 2)
  have h1 : ((g0s s M).natDegree : ℝ) = ∑ p ∈ S, ((2 * p).totient : ℝ) +
      ∑ p ∈ S, ∑ k ∈ Icc 3 (2 * M), if p ≤ 2 * M / k then ((2 * p).totient : ℝ) else 0 := by
    rw [sd_natDegree_g0s, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨a1, a2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    rw [sd_n0s_eq a1 a2, ← sum_filter, sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [h1, sum_comm]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hk4 := (mem_Icc.1 hk).1
  rw [← sum_filter, Sw]
  congr 1
  ext p
  simp only [S, mem_filter, mem_Icc]
  have : 2 * M / k ≤ M := (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by nlinarith)
  constructor
  · rintro ⟨⟨⟨a, -⟩, b⟩, c⟩; exact ⟨⟨a, c⟩, b⟩
  · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨⟨a, by omega⟩, b⟩, c⟩

lemma sd_hasSum_tail_zeta :
    HasSum (fun n : ℕ ↦ if 3 ≤ n then 1 / (n : ℝ) ^ 2 else 0) (π ^ 2 / 6 - 5 / 4) := by
  have h2 : HasSum (fun n : ℕ ↦ if n < 3 then 1 / (n : ℝ) ^ 2 else 0) (5 / 4) := by
    have : HasSum (fun n : ℕ ↦ if n < 3 then 1 / (n : ℝ) ^ 2 else 0)
        (∑ n ∈ range 3, if n < 3 then 1 / (n : ℝ) ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [ite_eq_right (by simpa using hn)]
    convert this using 1
    simp [sum_range_succ]; norm_num
  convert hasSum_zeta_two.sub h2 using 1
  ext n
  split_ifs <;> first | omega | ring

theorem tendsto_g0s {s : ℕ} (hs : s = 3 ∨ s = 4) :
    Tendsto (fun M : ℕ ↦ ((g0s s M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop
      (𝓝 (4 / 3 - 8 / π ^ 2)) := by
  set F : ℕ → ℕ → ℝ := fun M k ↦ if 3 ≤ k then Sw s (2 * M / k) / (M : ℝ) ^ 2 else 0
  set f : ℕ → ℝ := fun k ↦ if 3 ≤ k then 2 / π ^ 2 * (2 / (k : ℝ)) ^ 2 else 0
  have hF : ∀ M, ∑ k ∈ Icc 3 (2 * M), Sw s (2 * M / k) / (M : ℝ) ^ 2 = ∑' k, F M k := by
    intro M
    rw [tsum_eq_sum (f := F M) (s := Icc 3 (2 * M)) fun k hk ↦ by
      simp only [F]
      split_ifs with h4
      · have : 2 * M / k = 0 := Nat.div_eq_of_lt (by simp [mem_Icc] at hk; omega)
        rw [this, Sw_zero, zero_div]
      · rfl]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [F, ite_eq_left (mem_Icc.1 hk).1]
  have hlimk : ∀ k, Tendsto (fun M ↦ F M k) atTop (𝓝 (f k)) := by
    intro k
    simp only [F, f]
    split_ifs with h4
    · have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hb : ∀ M, |((2 * M / k : ℕ) : ℝ) - 2 / k * M| ≤ 1 := fun M ↦ by
        have e1 : ((2 * M / k : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) / k := Nat.cast_div_le
        have e2 := Nat.lt_mul_div_succ (2 * M) (show 0 < k by omega)
        have e3 : ((2 * M : ℕ) : ℝ) < k * (((2 * M / k : ℕ) : ℝ) + 1) := by exact_mod_cast e2
        have e4 : ((2 * M : ℕ) : ℝ) / k < ((2 * M / k : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hk]; linarith
        push_cast at e1 e4
        rw [abs_le, show 2 / (k : ℝ) * M = 2 * M / k by ring]
        constructor <;> linarith
      exact tendsto_Sw_comp hs _ _ (tendsto_of_abs_le _ (by positivity) hb)
        (tendsto_div_of_abs_le _ _ _ hb)
    · exact tendsto_const_nhds
  have hsum : Summable fun k : ℕ ↦ 8 * ((k : ℝ) ^ 2)⁻¹ :=
    (summable_nat_pow_inv.2 (by norm_num)).mul_left 8
  have hbound : ∀ M k, ‖F M k‖ ≤ 8 * ((k : ℝ) ^ 2)⁻¹ := by
    intro M k
    simp only [F]
    split_ifs with h4
    · rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hv : ((2 * M / k : ℕ) : ℝ) * k ≤ 2 * M := by
        exact_mod_cast Nat.div_mul_le_self (2 * M) k
      have hv0 : (0 : ℝ) ≤ ((2 * M / k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Sw_nonneg _ _) (by positivity)),
        div_le_iff₀ (by positivity)]
      have h1 := Sw_le s (2 * M / k)
      have h2 : (((2 * M / k : ℕ) : ℝ) * k) ^ 2 ≤ (2 * M) ^ 2 := by gcongr
      have h4 : 2 * ((2 * M / k : ℕ) : ℝ) ^ 2 ≤ 8 * ((k : ℝ) ^ 2)⁻¹ * (M : ℝ) ^ 2 := by
        rw [show 8 * ((k : ℝ) ^ 2)⁻¹ * (M : ℝ) ^ 2 = 8 * (M : ℝ) ^ 2 / k ^ 2 by ring,
          le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · simp
  have hT := tendsto_tsum_of_dominated_convergence hsum hlimk
    (Eventually.of_forall hbound)
  have hf : ∑' k, f k = 8 / π ^ 2 * (π ^ 2 / 6 - 5 / 4) := by
    have := sd_hasSum_tail_zeta.mul_left (8 / π ^ 2)
    rw [← this.tsum_eq]
    congr 1; ext k
    simp only [f]; split_ifs <;> ring
  rw [hf] at hT
  have hS := tendsto_Sw_comp hs (fun M ↦ M) 1 tendsto_id (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp)
  have hlim := hS.add hT
  have e : 2 / π ^ 2 * 1 ^ 2 + 8 / π ^ 2 * (π ^ 2 / 6 - 5 / 4) = 4 / 3 - 8 / π ^ 2 := by
    have : π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hlim
  refine hlim.congr fun M ↦ ?_
  rw [sd_natDegree_g0s_eq, add_div, sum_div, hF]


end MockTheta.V239
