module

public import MockTheta.IrrMockThm
import Mathlib.Tactic

/-!
# v240 Theorem 256 at negative bases: `μ(Ψ₃(−1/b)) ≤ 7/3`

`Ψ₃(−q) = H_{−q}(−q; q²)`. Substituting `q ↦ −q` in the polynomials of the case `u₀ = z₀ = q`
gives those of `u₀ = z₀ = −q`, and the divisor `g_M(q)` of `gPsi` becomes `±g_M(−q)`, monic up to
the sign `(−1)^{M²}`, of the same degree `M²` and the same size at `|q| ≤ 1/2`. So `irr_of_H`
applies as for `Ψ₃(1/b)`. Together with v240 Theorem 256 this is v243 Theorem 261 (d) for every
integer `b` with `|b| ≥ 2`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- `(−1)^{M²} g_M(−q)`, the divisor for `u₀ = z₀ = −q`. -/
noncomputable def gPsiN (M : ℕ) : ℤ[X] := C ((-1) ^ (M ^ 2)) * (gPsi M).comp (-X)

lemma t256n_natDegree_comp (M : ℕ) : ((gPsi M).comp (-X)).natDegree = M ^ 2 := by
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_gPsi]

lemma gPsiN_monic (M : ℕ) : (gPsiN M).Monic := by
  have hlc : ((gPsi M).comp (-X)).leadingCoeff = (-1) ^ (M ^ 2) := by
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact one_ne_zero),
      (gPsi_monic M).leadingCoeff, natDegree_gPsi, leadingCoeff_neg, leadingCoeff_X, one_mul]
  rw [Monic, gPsiN, leadingCoeff_mul, leadingCoeff_C, hlc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma natDegree_gPsiN (M : ℕ) : (gPsiN M).natDegree = M ^ 2 := by
  rw [gPsiN, natDegree_C_mul (pow_ne_zero _ (by norm_num)), t256n_natDegree_comp]

lemma gPsiN_dvd (M : ℕ) :
    gPsiN M ∣ AH ((X : ℤ[X]) ^ 2) (C (-1) * X ^ 1) (C (-1) * X ^ 1) M M ∧
      gPsiN M ∣ BH ((X : ℤ[X]) ^ 2) (C (-1) * X ^ 1) (C (-1) * X ^ 1) M M := by
  set f : ℤ[X] →+* ℤ[X] := compRingHom (-X)
  have hX : C (-1) * (X : ℤ[X]) ^ 1 = f X := by simp [f]
  have hX2 : (X : ℤ[X]) ^ 2 = f (X ^ 2) := by simp [f]
  have hu : IsUnit (C ((-1 : ℤ) ^ (M ^ 2))) :=
    isUnit_C.2 ((isUnit_neg_one (α := ℤ)).pow _)
  obtain ⟨hA, hB⟩ := gPsi_dvd M
  rw [hX, hX2, ← map_AH, ← map_BH, gPsiN]
  exact ⟨hu.mul_left_dvd.2 (map_dvd f hA), hu.mul_left_dvd.2 (map_dvd f hB)⟩

lemma abs_log_gPsiN_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M : ℕ) :
    (gPsiN M).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((gPsiN M).eval₂ (Int.castRingHom ℝ) x))| ≤ 8 * M * (1 + log M) := by
  have e : (gPsiN M).eval₂ (Int.castRingHom ℝ) x =
      (-1) ^ (M ^ 2) * (gPsi M).eval₂ (Int.castRingHom ℝ) (-x) := by
    simp only [gPsiN, eval₂_mul, eval₂_C, eval₂_comp, eval₂_neg, eval₂_X]
    simp
  have h := abs_log_gPsi_le (x := -x) (by rwa [abs_neg]) M
  have ha : |((-1 : ℝ) ^ (M ^ 2) * (gPsi M).eval₂ (Int.castRingHom ℝ) (-x))| =
      |(gPsi M).eval₂ (Int.castRingHom ℝ) (-x)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [e, ha]
  exact ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) h.1, h.2⟩

/-- **v240 Theorem 256 at negative bases**: for every integer `b ≥ 2`, `Ψ₃(−1/b)` is irrational
with `μ ≤ 7/3`. [formalises: v243 Theorem 261 (d, negative base)] -/
theorem theorem256_neg {b : ℤ} (hb : 2 ≤ b) :
    Irrational (Psi3 (-(b : ℝ)⁻¹)) ∧ IrrExpLe (Psi3 (-(b : ℝ)⁻¹)) (7 / 3) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : 0 < (b : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx : (b : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbR
  have hxa : |-(b : ℝ)⁻¹| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos hx0]; exact hx
  have hdeg : Tendsto (fun M : ℕ ↦ ((gPsiN M).natDegree : ℝ) / (M : ℝ) ^ 2) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [natDegree_gPsiN]; push_cast; field_simp
  have h := irr_of_H hb (us := -1) (zs := -1) (up := 1) (zp := 1) (Or.inr rfl) (Or.inr rfl)
    (Or.inl rfl) (Or.inl rfl) gPsiN gPsiN_monic (fun M ↦ gPsiN_dvd M)
    (fun hx M ↦ abs_log_gPsiN_le hx M) hdeg zero_le_one (by norm_num) 1 1 0 one_ne_zero
    one_ne_zero (ξ' := Psi3 (-(b : ℝ)⁻¹))
    (by rw [ms_Psi3_gen hxa]; simp)
  convert h using 2; norm_num

/-- **v243 Theorem 261 (d)**: for every integer `b` with `|b| ≥ 2`, `Ψ₃(1/b)` is irrational with
`μ ≤ 7/3` (v240 Theorem 256 and its negative-base form). -/
theorem theorem256_abs {b : ℤ} (hb : 2 ≤ |b|) :
    Irrational (Psi3 (b : ℝ)⁻¹) ∧ IrrExpLe (Psi3 (b : ℝ)⁻¹) (7 / 3) := by
  rcases le_or_gt 0 b with h | h
  · exact theorem256 (by rwa [abs_of_nonneg h] at hb)
  · have h2 : 2 ≤ -b := by rwa [abs_of_neg h] at hb
    have := theorem256_neg h2
    rwa [Int.cast_neg, inv_neg, neg_neg] at this

end MockTheta.V239
