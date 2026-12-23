module

public import MockTheta.N14AppellLerch
public import MockTheta.V76T72d
import Mathlib.Tactic

/-!
# Theorem 74 (a) of v77: the generating function of the signed sums `Ψ_i`

`α_n = Σ_{m=0}^{n} (−1)ᵐq^{−m(m+1)/2}`, `α₋₁ = 0`, `α_{−n−2} = α_n` (`n14_alpha`) and
`Ψ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}α_{j+i−1}/(q; q)_j` (`n14_Psi`). For `|q| < |z| < 1`

`Σ_{i∈ℤ} zⁱq^{i(i−1)/2}Ψ_i = z(q/z; q)∞·Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 + zqʳ) = E(z)·m(1, q, −z)`,

`E(z) = (q/z; q)∞·j(−z; q)` (`n14_theorem74_a`). The proof is that of Theorem 72 (c) of v76
(`MockTheta.V76C.theorem72_c`) with `α` in place of `β`: the two double series are those of
`MockTheta.V76T72d` with a sign.
-/

@[expose] public section

namespace MockTheta.N14

open MockTheta.V76C QSeries.AppellLerch QSeries.Analytic QSeries.Identities Finset

variable {q : ℂ}

/-- `α_n = Σ_{m=0}^{n} (−1)ᵐq^{−m(m+1)/2}` for `n ≥ −1`, `α_{−N−2} = α_N` (v76). -/
noncomputable def n14_alpha (q : ℂ) (n : ℤ) : ℂ :=
  if -1 ≤ n then ∑ m ∈ range (n + 1).toNat, (-1) ^ m * q ^ (-zTri m)
  else ∑ m ∈ range (-n - 1).toNat, (-1) ^ m * q ^ (-zTri m)

/-- `zⁿq^{n(n+1)/2}α_n`. -/
noncomputable def n14_sA (q z : ℂ) (n : ℤ) : ℂ := z ^ n * q ^ zTri n * n14_alpha q n

lemma n14_alpha_nat (n : ℕ) :
    n14_alpha q n = ∑ m ∈ range (n + 1), (-1) ^ m * q ^ (-zTri m) := by
  rw [n14_alpha]
  simp only [show (-1 : ℤ) ≤ n by omega, ↓reduceIte]
  rw [show ((n : ℤ) + 1).toNat = n + 1 by omega]

lemma n14_alpha_neg (N : ℕ) : n14_alpha q (-((N + 2 : ℕ) : ℤ)) =
    ∑ m ∈ range (N + 1), (-1) ^ m * q ^ (-zTri m) := by
  rw [n14_alpha]
  simp only [show ¬((-1 : ℤ) ≤ -((N + 2 : ℕ) : ℤ)) by omega, ↓reduceIte]
  rw [show (-(-((N + 2 : ℕ) : ℤ)) - 1).toNat = N + 1 by omega]

/-- `α_{−n−2} = α_n` for `n ≥ 0`. -/
lemma n14_alpha_symm (n : ℕ) : n14_alpha q (-(n : ℤ) - 2) = n14_alpha q n := by
  rw [show -(n : ℤ) - 2 = -((n + 2 : ℕ) : ℤ) by push_cast; ring, n14_alpha_neg, n14_alpha_nat]

/-- The term `zʳq^{r(r+1)/2}/(1 + zqʳ)`. -/
noncomputable def n14_sLt (q z : ℂ) (r : ℤ) : ℂ := z ^ r * q ^ zTri r / (1 + z * q ^ r)

/-- `(−1)ˢz^{r+s}q^{r(r+1)/2+rs}`. -/
noncomputable def n14_sP (q z : ℂ) (x : ℕ × ℕ) : ℂ := (-1) ^ x.2 * cP q z x

/-- `(−1)ˢz^{−a−s−2}q^{a(a+1)/2+(a+1)(s+1)}`. -/
noncomputable def n14_sN (q z : ℂ) (x : ℕ × ℕ) : ℂ := -((-1) ^ x.2 * cN q z x)

lemma n14_summable_sP (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) : Summable (n14_sP q z) :=
  Summable.of_norm_bounded (summable_cP hq hz).norm fun x ↦ le_of_eq (by simp [n14_sP])

lemma n14_summable_sN (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) : Summable (n14_sN q z) :=
  Summable.of_norm_bounded (summable_cN hq hqz).norm fun x ↦ le_of_eq (by simp [n14_sN])

lemma n14_hasSum_sP_row (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (r : ℕ) :
    HasSum (fun s ↦ n14_sP q z (r, s)) (n14_sLt q z r) := by
  have hzq : ‖-(z * q ^ r)‖ < 1 := by
    rw [norm_neg, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  have h := (hasSum_geometric_of_norm_lt_one hzq).mul_left (z ^ r * q ^ (r + 1).choose 2)
  rw [sub_neg_eq_add] at h
  rw [n14_sLt, zTri_nat, zpow_natCast, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  refine h.congr_fun fun s ↦ ?_
  rw [neg_eq_neg_one_mul (z * q ^ r), mul_pow]
  simp only [n14_sP, cP]; ring

lemma n14_sum_sP_antidiag (hq0 : q ≠ 0) (z : ℂ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, n14_sP q z x = n14_sA q z n := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n14_sP q z (Prod.swap (i, j))),
    n14_sA, n14_alpha_nat, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, hj⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  have e : q ^ (((j + 1).choose 2 + j * k : ℕ) : ℤ) =
      q ^ zTri ((j + k : ℕ) : ℤ) * q ^ (-zTri (k : ℤ)) := by
    rw [← zpow_add₀ hq0]
    congr 1
    have e := zTri_nat j
    push_cast at e ⊢
    rw [zTri_add]
    linear_combination -e
  simp only [Prod.swap, n14_sP, cP]
  rw [show n - k = j by omega, hj, ← zpow_natCast q, e, ← zpow_natCast z]
  ring

lemma n14_sLt_neg (hq0 : q ≠ 0) {z : ℂ} (hz0 : z ≠ 0) {a : ℕ} (hd : 1 + q ^ (a + 1) / z ≠ 0) :
    n14_sLt q z (-((a : ℤ) + 1)) =
      (z ^ (a + 2))⁻¹ * q ^ ((a + 1).choose 2 + (a + 1)) * (1 + q ^ (a + 1) / z)⁻¹ := by
  have e1 : zTri (-((a : ℤ) + 1)) = ((a + 1).choose 2 : ℕ) := by
    rw [show -((a : ℤ) + 1) = -(a : ℤ) - 1 by ring, zTri_neg_sub_one, zTri_nat]
  have hq1 : q ^ (a + 1) ≠ 0 := pow_ne_zero _ hq0
  have hd' : q ^ (a + 1) + z ≠ 0 := fun h ↦ hd (by field_simp; linear_combination h)
  rw [n14_sLt, e1, zpow_natCast, show -((a : ℤ) + 1) = -((a + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    show (1 : ℂ) + z * (q ^ (a + 1))⁻¹ = (q ^ (a + 1) + z) / q ^ (a + 1) by field_simp,
    show (1 : ℂ) + q ^ (a + 1) / z = (q ^ (a + 1) + z) / z by field_simp; ring]
  field_simp
  ring

lemma n14_hasSum_sN_row (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (a : ℕ) :
    HasSum (fun s ↦ n14_sN q z (a, s)) (n14_sLt q z (-((a : ℤ) + 1))) := by
  have hz : 0 < ‖z‖ := (norm_nonneg q).trans_lt hqz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  have hzq : ‖-(q ^ (a + 1) / z)‖ < 1 := by
    rw [norm_neg, norm_div, norm_pow, div_lt_one hz]
    exact (pow_le_of_le_one (norm_nonneg q) hq.le (by omega)).trans_lt hqz
  have hd : 1 + q ^ (a + 1) / z ≠ 0 := fun h ↦ by
    have h1 : -(q ^ (a + 1) / z) = 1 := by linear_combination -h
    rw [h1, norm_one] at hzq
    exact lt_irrefl _ hzq
  have h := (hasSum_geometric_of_norm_lt_one hzq).mul_left
    ((z ^ (a + 2))⁻¹ * q ^ ((a + 1).choose 2 + (a + 1)))
  rw [sub_neg_eq_add] at h
  rw [n14_sLt_neg hq0 hz0 hd]
  refine h.congr_fun fun s ↦ ?_
  rw [neg_eq_neg_one_mul (q ^ (a + 1) / z), mul_pow]
  simp only [n14_sN, cN, div_pow]
  field_simp
  ring

lemma n14_sum_sN_antidiag (hq0 : q ≠ 0) (z : ℂ) (N : ℕ) :
    ∑ x ∈ antidiagonal N, n14_sN q z x = n14_sA q z (-((N + 2 : ℕ) : ℤ)) := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ n14_sN q z (Prod.swap (i, j))),
    n14_sA, n14_alpha_neg, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, hj⟩ : ∃ j, N = j + k := ⟨N - k, by omega⟩
  have e : q ^ (((j + 1).choose 2 + (j + 1) * (k + 1) : ℕ) : ℤ) =
      q ^ zTri (-((j + k + 2 : ℕ) : ℤ)) * q ^ (-zTri (k : ℤ)) := by
    rw [← zpow_add₀ hq0]
    congr 1
    have e := zTri_nat j
    have e1 : zTri (1 : ℤ) = 1 := by norm_num [zTri]
    push_cast at e ⊢
    rw [show -((j : ℤ) + k + 2) = -((j : ℤ) + 1 + k) - 1 by ring,
      zTri_neg_sub_one, zTri_add, zTri_add]
    linear_combination -e - e1
  simp only [Prod.swap, n14_sN, cN]
  rw [show N - k = j by omega, hj, ← zpow_natCast q, e, ← zpow_natCast z, ← zpow_neg]
  ring

/-- `Σ_{n∈ℤ} zⁿq^{n(n+1)/2}α_n = Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 + zqʳ)` for `|q| < |z| < 1`. -/
theorem n14_hasSum_sA (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (n14_sA q z) (∑' r : ℤ, n14_sLt q z r) ∧ Summable (n14_sLt q z) := by
  have hP := n14_summable_sP hq hz
  have hN := n14_summable_sN hq hqz
  have hAp : HasSum (fun n : ℕ ↦ n14_sA q z n) (∑' x, n14_sP q z x) :=
    (hasSum_antidiag hP).congr_fun fun n ↦ (n14_sum_sP_antidiag hq0 z n).symm
  have hLp := hP.hasSum.prod_fiberwise fun r ↦ n14_hasSum_sP_row hq hz r
  have hAn' : HasSum (fun N : ℕ ↦ n14_sA q z (-((N + 2 : ℕ) : ℤ))) (∑' x, n14_sN q z x) :=
    (hasSum_antidiag hN).congr_fun fun n ↦ (n14_sum_sN_antidiag hq0 z n).symm
  have hAn : HasSum (fun a : ℕ ↦ n14_sA q z (-((a : ℤ) + 1))) (∑' x, n14_sN q z x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, sum_singleton, Nat.cast_zero, zero_add]
    have h0 : n14_sA q z (-1) = 0 := by simp [n14_sA, n14_alpha]
    rw [h0, sub_zero]
    refine hAn'.congr_fun fun N ↦ ?_
    push_cast; ring_nf
  have hLn := hN.hasSum.prod_fiberwise fun a ↦ n14_hasSum_sN_row hq0 hq hqz a
  have hA := HasSum.of_nat_of_neg_add_one hAp hAn
  have hL := HasSum.of_nat_of_neg_add_one hLp hLn
  rw [hL.tsum_eq]
  exact ⟨hA, hL.summable⟩

lemma n14_summable_norm_sA (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) : Summable fun n ↦ ‖n14_sA q z n‖ := by
  have hP := (hasSum_antidiag (n14_summable_sP hq hz).norm).summable
  have hN := (hasSum_antidiag (n14_summable_sN hq hqz).norm).summable
  refine Summable.of_nat_of_neg_add_one (hP.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    ((summable_nat_add_iff 1).mp (hN.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_))
  · rw [← n14_sum_sP_antidiag hq0 z n]; exact norm_sum_le _ _
  · rw [show -(((N + 1 : ℕ) : ℤ) + 1) = -((N + 2 : ℕ) : ℤ) by push_cast; ring,
      ← n14_sum_sN_antidiag hq0 z N]
    exact norm_sum_le _ _

/-! ### The sums `Ψ_i` -/

/-- The terms `(−1)ʲq^{j²+ij}α_{j+i−1}/(q; q)_j` of `Ψ_i`. -/
noncomputable def n14_Psit (q : ℂ) (i : ℤ) (j : ℕ) : ℂ :=
  (-1) ^ j * q ^ ((j : ℤ) ^ 2 + i * j) * n14_alpha q (j + i - 1) / qPochhammer q q j

/-- `Ψ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}α_{j+i−1}/(q; q)_j` (v76). -/
noncomputable def n14_Psi (q : ℂ) (i : ℤ) : ℂ := ∑' j, n14_Psit q i j

lemma n14_Psit_eq (hq0 : q ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (i : ℤ) (j : ℕ) :
    z ^ i * q ^ zChoose2 i * n14_Psit q i j =
      z * n14_sA q z (i + j - 1) * (eulerCoeff q j * (q / z) ^ j) := by
  have e1 : z ^ i = z * z ^ (i + j - 1) * (z ^ (j : ℤ))⁻¹ := by
    rw [zpow_sub₀ hz0, zpow_add₀ hz0, zpow_one]; field_simp
  have e2 : q ^ zChoose2 i * q ^ ((j : ℤ) ^ 2 + i * j) =
      q ^ zTri (i + j - 1) * q ^ ((j.choose 2 : ℕ) : ℤ) * q ^ (j : ℤ) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    have h1 := zChoose2_mul_two i
    have h2 := zTri_mul_two (i + j - 1)
    have h3 := zChoose2_natCast j
    have h4 := zChoose2_mul_two (j : ℤ)
    have : (zChoose2 i + ((j : ℤ) ^ 2 + i * j) - (zTri (i + j - 1) +
        ((j.choose 2 : ℕ) : ℤ) + j)) * 2 = 0 := by
      rw [← h3]; linear_combination h1 - h2 - h4
    linarith [(mul_eq_zero.mp this).resolve_right two_ne_zero]
  simp only [n14_Psit, n14_sA, eulerCoeff, div_pow]
  rw [e1, show (j : ℤ) + i - 1 = i + j - 1 by ring, ← zpow_natCast q (j.choose 2),
    ← zpow_natCast q j, ← zpow_natCast z j]
  linear_combination (z * z ^ (i + j - 1) * (z ^ (j : ℤ))⁻¹ * (-1) ^ j *
    n14_alpha q (i + j - 1) / qPochhammer q q j) * e2

/-- `Σ_i zⁱq^{i(i−1)/2}Ψ_i = z(q/z; q)∞·Σ_r zʳq^{r(r+1)/2}/(1 + zqʳ)` for `|q| < |z| < 1`. -/
theorem n14_hasSum_Psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * n14_Psi q i)
      (z * qPochhammerInf (q / z) q * ∑' r : ℤ, n14_sLt q z r) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  set E : ℕ → ℂ := fun j ↦ eulerCoeff q j * (q / z) ^ j
  have hEs : Summable fun j ↦ ‖E j‖ := (summable_eulerCoeff_mul hq0 hq (q / z)).norm
  have hAs := n14_summable_norm_sA hq0 hq hqz hz
  have hprod : Summable fun x : ℤ × ℕ ↦ n14_sA q z x.1 * E x.2 :=
    Summable.of_norm ((hAs.mul_of_nonneg hEs (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_nonneg _).congr fun x ↦ (norm_mul _ _).symm)
  have hU : HasSum (fun x : ℤ × ℕ ↦ z * (n14_sA q z x.1 * E x.2))
      (z * ((∑' r : ℤ, n14_sLt q z r) * qPochhammerInf (q / z) q)) :=
    ((n14_hasSum_sA hq0 hq hqz hz).1.mul (hasSum_qPochhammerInf_euler' hq (q / z)) hprod).mul_left z
  set e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun x ↦ (x.1 + x.2 - 1, x.2)
      invFun := fun x ↦ (x.1 - x.2 + 1, x.2)
      left_inv := fun x ↦ Prod.ext (by simp only; ring) rfl
      right_inv := fun x ↦ Prod.ext (by simp only; ring) rfl }
  have hT : HasSum (fun x : ℤ × ℕ ↦ z ^ x.1 * q ^ zChoose2 x.1 * n14_Psit q x.1 x.2)
      (z * ((∑' r : ℤ, n14_sLt q z r) * qPochhammerInf (q / z) q)) := by
    rw [← e.hasSum_iff] at hU
    refine hU.congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [n14_Psit_eq hq0 hz0]; ring
  have hrow := hT.prod_fiberwise fun i ↦ (hT.summable.prod_factor i).hasSum
  rw [show z * ((∑' r : ℤ, n14_sLt q z r) * qPochhammerInf (q / z) q) =
    z * qPochhammerInf (q / z) q * ∑' r : ℤ, n14_sLt q z r by ring] at hrow
  refine hrow.congr_fun fun i ↦ ?_
  simp only [n14_Psi]
  rw [tsum_mul_left]

lemma n14_summable_norm_Psit (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) :
    Summable fun x : ℤ × ℕ ↦ ‖z ^ x.1 * q ^ zChoose2 x.1 * n14_Psit q x.1 x.2‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  have hEs : Summable fun j ↦ ‖eulerCoeff q j * (q / z) ^ j‖ :=
    (summable_eulerCoeff_mul hq0 hq (q / z)).norm
  have hAs := n14_summable_norm_sA hq0 hq hqz hz
  have h := ((hAs.mul_of_nonneg hEs (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).mul_left ‖z‖)
  rw [← shiftE.summable_iff] at h
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_apply, shiftE, Equiv.coe_fn_mk]
  rw [n14_Psit_eq hq0 hz0]; simp only [norm_mul]; ring

/-- The generating function of the `Ψ_i` converges absolutely for `|q| < |z| < 1`. -/
lemma n14_summable_norm_Psi (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) : Summable fun i : ℤ ↦ ‖z ^ i * q ^ zChoose2 i * n14_Psi q i‖ := by
  have h := n14_summable_norm_Psit hq0 hq hqz hz
  refine (h.prod).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [n14_Psi, ← tsum_mul_left]
  exact norm_tsum_le_tsum_norm (h.prod_factor i)

/-- `−z ∉ q^ℤ` for `|q| < |z| < 1`. -/
lemma n14_neg_ne_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1)
    (k : ℤ) : -z ≠ q ^ k := fun h ↦ by
  have hqp := norm_pos_iff.mpr hq0
  have hn : ‖z‖ = ‖q‖ ^ k := by rw [← norm_zpow, ← h, norm_neg]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · linarith [one_le_zpow_of_nonpos₀ hqp hq.le hk.le]
  · rw [zpow_zero] at hn; linarith
  · have := zpow_le_zpow_right_of_le_one₀ hqp hq.le (show (1 : ℤ) ≤ k by omega)
    rw [zpow_one] at this
    linarith

/-- **Theorem 74 (a)** (v77): for `|q| < |z| < 1`,
`Σ_{i∈ℤ} zⁱq^{i(i−1)/2}Ψ_i = z(q/z; q)∞·Σ_{r∈ℤ} zʳq^{r(r+1)/2}/(1 + zqʳ) = E(z)·m(1, q, −z)`.

Scope: `q, z ∈ ℂ`, `0 < |q|`; `Ψ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}α_{j+i−1}/(q; q)_j` (`n14_Psi`) with
the numbers `α_n` of v76 (`n14_alpha`); `i(i−1)/2` is `zChoose2 i`, `r(r+1)/2` is `zTri r`;
`E(z) = (q/z; q)∞·j(−z; q)`; the sums over `ℤ` as `HasSum` and as `∑'` of a summable family.
[formalises: v77 Theorem 74 (a)] -/
theorem n14_theorem74_a (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * n14_Psi q i)
      (z * qPochhammerInf (q / z) q * ∑' r : ℤ, z ^ r * q ^ zTri r / (1 + z * q ^ r)) ∧
    Summable (fun r : ℤ ↦ z ^ r * q ^ zTri r / (1 + z * q ^ r)) ∧
    z * qPochhammerInf (q / z) q * ∑' r : ℤ, z ^ r * q ^ zTri r / (1 + z * q ^ r) =
      qPochhammerInf (q / z) q * n14_j (-z) q * n14_m 1 q (-z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  have hj := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hz0) (n14_neg_ne_zpow hq0 hq hqz hz)
  refine ⟨n14_hasSum_Psi hq0 hq hqz hz, (n14_hasSum_sA hq0 hq hqz hz).2, ?_⟩
  change _ = qPochhammerInf (q / z) q * jTheta q (-z) * appellLerch 1 q (-z)
  rw [appellLerch_eq_tri (neg_ne_zero.mpr hz0)]
  have e : ∑' r : ℤ, (-1) ^ r * q ^ zTri r * (-z) ^ r / (1 - 1 * -z * q ^ r) =
      ∑' r : ℤ, z ^ r * q ^ zTri r / (1 + z * q ^ r) := tsum_congr fun r ↦ by
    have h1 : (-1 : ℂ) ^ r * (-z) ^ r = z ^ r := by rw [← mul_zpow]; simp
    rw [show (1 : ℂ) - 1 * -z * q ^ r = 1 + z * q ^ r by ring, ← h1]
    ring
  rw [e]
  field_simp

end MockTheta.N14
