module

public import QSeries.AppellLerch.HeckeTheta
import Mathlib.Tactic

/-!
# The `m`-dissection of `j(z; q)`

For `0 < ‖q‖ < 1`, `z ≠ 0` and `m ≥ 1` (Hickerson–Mortenson, *Hecke-type double sums,
Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014), (1.2f)):

`j(z; q) = Σ_{k=0}^{m−1} (−1)ᵏ q^{k(k−1)/2} zᵏ j((−1)^{m+1} q^{m(m−1)/2 + km} z^m; q^{m²})`

(`jTheta_dissect`, from Jacobi's triple product `hasSum_jTheta` by splitting `n = k + ml`).
The summand `F_k` (`jDissectTerm`) is `m`-periodic in `k ∈ ℤ` (`jDissectTerm_add`), so any `m`
consecutive `k` may be used (`jTheta_dissect_shift`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex

noncomputable section

variable {q z : ℂ}

/-- The summand `(−1)ᵏ q^{k(k−1)/2} zᵏ j((−1)^{m+1} q^{m(m−1)/2 + km} z^m; q^{m²})` of (1.2f). -/
def jDissectTerm (q z : ℂ) (m k : ℤ) : ℂ :=
  (-1) ^ k * q ^ zChoose2 k * z ^ k *
    jTheta (q ^ (m ^ 2)) ((-1) ^ (m + 1) * q ^ (zChoose2 m + k * m) * z ^ m)

lemma jDissect_exp (m k l : ℤ) :
    zChoose2 (l * m + k) = m ^ 2 * zChoose2 l + l * (zChoose2 m + k * m) + zChoose2 k := by
  have h1 := zChoose2_mul_two (l * m + k); have h2 := zChoose2_mul_two l
  have h3 := zChoose2_mul_two m; have h4 := zChoose2_mul_two k
  have : zChoose2 (l * m + k) * 2 =
      (m ^ 2 * zChoose2 l + l * (zChoose2 m + k * m) + zChoose2 k) * 2 := by
    linear_combination h1 - m ^ 2 * h2 - l * h3 - h4
  omega

/-- The fibre of the Jacobi triple product over the residue `k` mod `m`. -/
theorem hasSum_jDissect (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) {m : ℤ} (hm : 1 ≤ m)
    (k : ℤ) :
    HasSum (fun l : ℤ ↦ (-1) ^ (l * m + k) * q ^ zChoose2 (l * m + k) * z ^ (l * m + k))
      (jDissectTerm q z m k) := by
  have hQ0 : q ^ (m ^ 2) ≠ 0 := zpow_ne_zero _ hq0
  have hQ : ‖q ^ (m ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have hw : (-1) ^ (m + 1) * q ^ (zChoose2 m + k * m) * z ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0))
      (zpow_ne_zero _ hz)
  have h := (hasSum_jTheta hQ0 hQ hw).mul_left ((-1) ^ k * q ^ zChoose2 k * z ^ k)
  unfold jDissectTerm
  refine h.congr_fun fun l ↦ ?_
  rw [jDissect_exp]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hz
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  rw [hπ]
  ht_mono_with h2 (-l)

/-- **The `m`-dissection (H–M (1.2f))**: `j(z; q) = Σ_{k<m} F_k`. -/
theorem jTheta_dissect (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) {m : ℤ} (hm : 1 ≤ m) :
    jTheta q z = ∑ k ∈ range m.toNat, jDissectTerm q z m k := by
  have hmn : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have : NeZero m.toNat := ⟨by omega⟩
  set g : ℤ → ℂ := fun n ↦ (-1) ^ n * q ^ zChoose2 n * z ^ n with hg
  have h1 : HasSum g (jTheta q z) := hasSum_jTheta hq0 hq hz
  have h2 := (Int.divModEquiv m.toNat).symm.hasSum_iff.mpr h1
  have h3 : HasSum (fun p : Fin m.toNat × ℤ ↦ g ((Int.divModEquiv m.toNat).symm p.swap))
      (jTheta q z) := (Equiv.prodComm _ _).hasSum_iff.mpr h2
  have h4 := h3.prod_fiberwise fun k ↦ by
    have := hasSum_jDissect hq0 hq hz hm (k : ℤ)
    simp only [Prod.swap_prod_mk, Int.divModEquiv_symm_apply, hmn]
    exact this
  rw [h4.unique (hasSum_fintype _), ← Fin.sum_univ_eq_sum_range (fun k ↦ jDissectTerm q z m k)]

/-- The summand of (1.2f) is `m`-periodic in `k`. -/
theorem jDissectTerm_add (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) {m : ℤ} (hm : 1 ≤ m)
    (k : ℤ) : jDissectTerm q z m (k + m) = jDissectTerm q z m k := by
  have hw : (-1) ^ (m + 1) * z ^ m ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hz)
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  unfold jDissectTerm
  have e : (-1) ^ (m + 1) * q ^ (zChoose2 m + (k + m) * m) * z ^ m =
      q ^ (m ^ 2 + (zChoose2 m + k * m)) * ((-1) ^ (m + 1) * z ^ m) := by
    rw [show zChoose2 m + (k + m) * m = m ^ 2 + (zChoose2 m + k * m) by ring]; ring
  have e2 : (-1) ^ (m + 1) * q ^ (zChoose2 m + k * m) * z ^ m =
      q ^ (zChoose2 m + k * m) * ((-1) ^ (m + 1) * z ^ m) := by ring
  rw [e, e2, jTheta_shift_one hq0 hq hm2 _ hw]
  rw [← mul_assoc]
  congr 1
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hz
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  rw [hπ]
  ht_simp
  rw [neg_eq_neg_one_mul, hπ, ← exp_add]
  refine ht_exp_eq_of h2 0 ?_
  push_cast [ht_zc2_cast]
  ring

/-- (1.2f) over any `m` consecutive indices: `j(z; q) = Σ_{k<m} F_{k+c}`. -/
theorem jTheta_dissect_shift (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) {m : ℤ} (hm : 1 ≤ m)
    (c : ℤ) : jTheta q z = ∑ k ∈ range m.toNat, jDissectTerm q z m (k + c) := by
  rw [ht_sum_periodic (f := fun k ↦ jDissectTerm q z m k) (by omega)
    (jDissectTerm_add hq0 hq hz hm) c, jTheta_dissect hq0 hq hz hm]

end

end QSeries.AppellLerch
