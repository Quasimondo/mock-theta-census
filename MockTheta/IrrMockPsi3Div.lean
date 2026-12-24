module

public import MockTheta.IrrMockDiv
public import MockTheta.IrrMockPade
public import MockTheta.IrrTotientOdd
public import MockTheta.IrrCyclo
import Mathlib.Tactic

/-!
# v240 Theorem 256: the cyclotomic divisor `g_M = ∏_{d odd} Φ_d^{ν_d(M)}` for `Ψ₃`

`g_M` divides `A_{M,M}` and `B_{M,M}` at `Q = X²`, `u = z = X`, has degree exactly `M²`
(Gauss's identity, `sum_nuO_totient`), and `|log |g_M(x)|| ≤ 8M (1 + log M)` for `|x| ≤ 1/2`.
-/

@[expose] public section

open Finset Polynomial Real Function

namespace MockTheta.V239

/-- `g_M = ∏_{d ≤ 2M odd} Φ_d^{ν_d(M)}`, `ν_d(M) = ⌊(2M + d − 1)/(2d)⌋`. -/
noncomputable def gPsi (M : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 (2 * M)).filter Odd, cyclotomic d ℤ ^ nuO d M

lemma gPsi_monic (M : ℕ) : (gPsi M).Monic :=
  monic_prod_of_monic _ _ fun d _ ↦ (cyclotomic.monic d ℤ).pow _

/-- `deg g_M = M²`. -/
lemma natDegree_gPsi (M : ℕ) : (gPsi M).natDegree = M ^ 2 := by
  rw [gPsi, natDegree_prod_of_monic _ _ fun d _ ↦ (cyclotomic.monic d ℤ).pow _,
    ← sum_nuO_totient M]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]

/-- `g_M` divides `A_{M,M}` and `B_{M,M}` at `Q = X²`, `u = z = X`. -/
theorem gPsi_dvd (M : ℕ) :
    gPsi M ∣ AH ((X : ℤ[X]) ^ 2) X X M M ∧ gPsi M ∣ BH ((X : ℤ[X]) ^ 2) X X M M := by
  have hcop : (↑((Icc 1 (2 * M)).filter Odd) : Set ℕ).Pairwise
      (IsCoprime on fun d ↦ (cyclotomic d ℤ ^ nuO d M).map (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat hde).pow
  have hmap : ∀ p : ℤ[X], (∀ d ∈ (Icc 1 (2 * M)).filter Odd, cyclotomic d ℤ ^ nuO d M ∣ p) →
      gPsi M ∣ p := by
    intro p hp
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (gPsi_monic M), gPsi,
      Polynomial.map_prod]
    exact prod_dvd_of_coprime hcop fun d hd ↦ Polynomial.map_dvd _ (hp d hd)
  have hdiv : ∀ d ∈ (Icc 1 (2 * M)).filter Odd,
      cyclotomic d ℤ ^ nuO d M ∣ AH (X ^ 2) X X M M ∧
        cyclotomic d ℤ ^ nuO d M ∣ BH (X ^ 2) X X M M := fun d hd ↦
    cyc_pow_dvd_AH_BH (mem_filter.1 hd).2 le_rfl fun Q u _ _ hm ↦ rH_eq Q u hm
  exact ⟨hmap _ fun d hd ↦ (hdiv d hd).1, hmap _ fun d hd ↦ (hdiv d hd).2⟩

/-- `|log |g_M(x)|| ≤ 8M (1 + log M)` for `|x| ≤ 1/2`. -/
theorem abs_log_gPsi_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gPsi M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((gPsi M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + log M) := by
  set S := (Icc 1 (2 * M)).filter Odd
  have e : (gPsi M).eval₂ (Int.castRingHom ℝ) x =
      ∏ d ∈ S, ((cyclotomic d ℝ).eval x) ^ nuO d M := by
    rw [eval₂_eq_eval_map, gPsi, Polynomial.map_prod, eval_prod]
    simp [Polynomial.map_pow, map_cyclotomic, S]
  have hpos : ∀ d ∈ S, 0 < d := fun d hd ↦ (mem_Icc.1 (mem_filter.1 hd).1).1
  have hne : ∀ d ∈ S, (cyclotomic d ℝ).eval x ≠ 0 := fun d hd ↦
    eval_cyc_ne_zero hx (hpos d hd)
  refine ⟨by rw [e]; exact prod_ne_zero_iff.2 fun d hd ↦ pow_ne_zero _ (hne d hd), ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [S, e]
  rw [e, abs_prod, log_prod fun d hd ↦ by
    rw [abs_pow]; exact pow_ne_zero _ (abs_ne_zero.2 (hne d hd))]
  simp_rw [abs_pow, log_pow]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  calc |∑ d ∈ S, ((nuO d M : ℕ) : ℝ) * log (abs ((cyclotomic d ℝ).eval x))|
      ≤ ∑ d ∈ S, ((nuO d M : ℕ) : ℝ) * 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
        rw [abs_mul, Nat.abs_cast]
        gcongr
        exact abs_log_cyc_le hx (hpos d hd)
    _ ≤ ∑ d ∈ Icc 1 (2 * M), ((M : ℝ) * (d : ℝ)⁻¹ + 1) * 2 := by
        refine (sum_le_sum fun d hd ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ ↦ by positivity)
        gcongr
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hpos d hd
        have h1 : nuO d M * (2 * d) ≤ 2 * M + d := by
          unfold nuO; exact (Nat.div_mul_le_self _ _).trans (by omega)
        have h2 : ((nuO d M : ℕ) : ℝ) * (2 * d) ≤ 2 * M + d := by exact_mod_cast h1
        rw [← div_eq_mul_inv, div_add_one hd0.ne', le_div_iff₀ hd0]
        nlinarith
    _ = 2 * M * (harmonic (2 * M) : ℝ) + 4 * M := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        simp only [add_mul, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_sum]
        push_cast
        congr 1
        · exact sum_congr rfl fun _ _ ↦ by ring
        · ring
    _ ≤ 2 * M * (1 + log (2 * M)) + 4 * M := by
        gcongr
        exact_mod_cast harmonic_le_one_add_log (2 * M)
    _ ≤ 8 * M * (1 + log M) := by
        rw [log_mul (by norm_num) (by positivity)]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        have := log_nonneg hM1
        nlinarith

end MockTheta.V239
