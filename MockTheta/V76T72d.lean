module

public import MockTheta.V76T72c
import Mathlib.Tactic

/-!
# Theorem 72 (c), (d) of v76 over `ℂ`

For `0 < |q| < 1` and `|q| < |z| < 1`: `B(z) = Σ_{n∈ℤ} zⁿq^{n(n+1)/2}β_n` with the partial theta
sums `β_n` (`hasSum_cA`); then the generating function of the weighted sums `Υ_i` (Theorem 72
(c)) and their closed form (Theorem 72 (d)).
-/

@[expose] public section

namespace MockTheta.V76C

open QSeries.Analytic QSeries.Identities Finset Filter Topology Set

variable {q : ℂ}

/-- `β_n = Σ_{m=0}^{n} q^{−m(m+1)/2}` for `n ≥ −1`, `β_{−N−2} = −Σ_{m=0}^{N} q^{−m(m+1)/2}`. -/
noncomputable def cbeta (q : ℂ) (n : ℤ) : ℂ :=
  if -1 ≤ n then ∑ m ∈ range (n + 1).toNat, q ^ (-zTri m)
  else -∑ m ∈ range (-n - 1).toNat, q ^ (-zTri m)

/-- `zⁿq^{n(n+1)/2}β_n`. -/
noncomputable def cA (q z : ℂ) (n : ℤ) : ℂ := z ^ n * q ^ zTri n * cbeta q n

lemma zTri_add (a b : ℤ) : zTri (a + b) = zTri a + zTri b + a * b := by
  have h1 := zTri_mul_two (a + b); have h2 := zTri_mul_two a; have h3 := zTri_mul_two b
  have : (zTri (a + b) - zTri a - zTri b - a * b) * 2 = 0 := by linear_combination h1 - h2 - h3
  linarith [(mul_eq_zero.mp this).resolve_right two_ne_zero]

lemma cbeta_nat (n : ℕ) : cbeta q n = ∑ m ∈ range (n + 1), q ^ (-zTri m) := by
  rw [cbeta]
  simp only [show (-1 : ℤ) ≤ n by omega, ↓reduceIte]
  rw [show ((n : ℤ) + 1).toNat = n + 1 by omega]

lemma cbeta_neg (N : ℕ) : cbeta q (-((N + 1 + 1 : ℕ) : ℤ)) =
    -∑ m ∈ range (N + 1), q ^ (-zTri m) := by
  rw [cbeta]
  simp only [show ¬((-1 : ℤ) ≤ -((N + 1 + 1 : ℕ) : ℤ)) by omega, ↓reduceIte]
  rw [show (-(-((N + 1 + 1 : ℕ) : ℤ)) - 1).toNat = N + 1 by omega]

lemma cA_neg_one (z : ℂ) : cA q z (-((0 : ℕ) + 1 : ℕ)) = 0 := by
  simp [cA, cbeta]

lemma summable_of_le_pow_add {f : ℕ × ℕ → ℂ} {C m : ℝ} (hm0 : 0 ≤ m) (hm : m < 1)
    (h : ∀ p, ‖f p‖ ≤ C * m ^ (p.1 + p.2)) : Summable f := by
  have hg := summable_geometric_of_lt_one hm0 hm
  refine Summable.of_norm_bounded ((hg.mul_of_nonneg hg (fun _ ↦ by positivity)
    fun _ ↦ by positivity).mul_left C) fun p ↦ (h p).trans_eq ?_
  simp only [pow_add]

/-! ### The part `n ≥ 0` -/

/-- `z^{r+s}q^{r(r+1)/2+rs}`. -/
noncomputable def cP (q z : ℂ) (x : ℕ × ℕ) : ℂ :=
  z ^ (x.1 + x.2) * q ^ ((x.1 + 1).choose 2 + x.1 * x.2)

lemma summable_cP (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) : Summable (cP q z) := by
  refine summable_of_le_pow_add (C := 1) (norm_nonneg z) hz fun x ↦ ?_
  rw [cP, norm_mul, norm_pow, norm_pow, one_mul]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)

lemma hasSum_cP_row (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (r : ℕ) :
    HasSum (fun s ↦ cP q z (r, s)) (cALt q z r) := by
  have hzq : ‖z * q ^ r‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  have h := (hasSum_geometric_of_norm_lt_one hzq).mul_left (z ^ r * q ^ (r + 1).choose 2)
  rw [cALt, zTri_nat, zpow_natCast, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  refine h.congr_fun fun s ↦ ?_
  simp only [cP]; ring

lemma sum_cP_antidiag (hq0 : q ≠ 0) (z : ℂ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, cP q z x = cA q z n := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cP q z (Prod.swap (i, j))),
    cA, cbeta_nat, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, hj⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  simp only [Prod.swap, cP]
  rw [show n - k = j by omega, hj, ← zpow_natCast z, ← zpow_natCast q, mul_assoc,
    ← zpow_add₀ hq0]
  congr 2
  have e := zTri_nat j
  push_cast at e ⊢
  rw [zTri_add]
  linear_combination -e

/-! ### The part `n ≤ −2` -/

/-- `−z^{−a−s−2}q^{a(a+1)/2+(a+1)(s+1)}`. -/
noncomputable def cN (q z : ℂ) (x : ℕ × ℕ) : ℂ :=
  -((z ^ (x.1 + x.2 + 2))⁻¹ * q ^ ((x.1 + 1).choose 2 + (x.1 + 1) * (x.2 + 1)))

lemma summable_cN (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) : Summable (cN q z) := by
  have hz : 0 < ‖z‖ := (norm_nonneg q).trans_lt hqz
  have hρ : ‖q‖ / ‖z‖ < 1 := (div_lt_one hz).mpr hqz
  refine summable_of_le_pow_add (C := ‖q‖ / ‖z‖ ^ 2) (by positivity) hρ fun x ↦ ?_
  rw [cN, norm_neg, norm_mul, norm_inv, norm_pow, norm_pow]
  have h1 : ‖q‖ ^ ((x.1 + 1).choose 2 + (x.1 + 1) * (x.2 + 1)) ≤ ‖q‖ ^ (x.1 + x.2 + 1) := by
    refine (pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_)
    nlinarith [Nat.zero_le ((x.1 + 1).choose 2), Nat.zero_le (x.1 * x.2)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  generalize x.1 + x.2 = n
  rw [div_pow, pow_add, pow_add, pow_one]
  field_simp

lemma hasSum_cN_row (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (a : ℕ) :
    HasSum (fun s ↦ cN q z (a, s)) (cALt q z (-((a : ℤ) + 1))) := by
  have hz : 0 < ‖z‖ := (norm_nonneg q).trans_lt hqz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  have hzq : ‖q ^ (a + 1) / z‖ < 1 := by
    rw [norm_div, norm_pow, div_lt_one hz]
    exact (pow_le_of_le_one (norm_nonneg q) hq.le (by omega)).trans_lt hqz
  have hd : 1 - q ^ (a + 1) / z ≠ 0 := fun h ↦ by
    rw [← sub_eq_zero.mp h, norm_one] at hzq; exact lt_irrefl _ hzq
  have h := ((hasSum_geometric_of_norm_lt_one hzq).mul_left
    ((z ^ (a + 2))⁻¹ * q ^ ((a + 1).choose 2 + (a + 1)))).neg
  rw [cALt_neg hq0 hz0 hd, choose_two_succ' (a + 1), ← mul_div_assoc, div_eq_mul_inv,
    mul_comm (q ^ _)]
  refine h.congr_fun fun s ↦ ?_
  simp only [cN]
  rw [div_pow]
  field_simp
  ring

lemma sum_cN_antidiag (hq0 : q ≠ 0) (z : ℂ) (N : ℕ) :
    ∑ x ∈ antidiagonal N, cN q z x = cA q z (-((N + 1 + 1 : ℕ) : ℤ)) := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cN q z (Prod.swap (i, j))),
    cA, cbeta_neg, mul_neg, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, hj⟩ : ∃ j, N = j + k := ⟨N - k, by omega⟩
  simp only [Prod.swap, cN]
  rw [show N - k = j by omega, hj, ← zpow_natCast z, ← zpow_neg, ← zpow_natCast q, mul_assoc,
    ← zpow_add₀ hq0]
  congr 3
  have e := zTri_nat j
  have e1 : zTri (1 : ℤ) = 1 := by norm_num [zTri]
  push_cast at e ⊢
  rw [show -((j : ℤ) + k + 1 + 1) = -((j : ℤ) + 1 + k) - 1 by ring,
    zTri_neg_sub_one, zTri_add, zTri_add]
  linear_combination -e - e1

/-! ### `B(z) = Σ_n zⁿq^{n(n+1)/2}β_n` -/

lemma hasSum_antidiag {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    {f : ℕ × ℕ → M} (hf : Summable f) :
    HasSum (fun n ↦ ∑ x ∈ antidiagonal n, f x) (∑' x, f x) :=
  ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hf.hasSum).sigma
    fun m ↦ by
      convert hasSum_fintype (fun c : antidiagonal m ↦ f c) using 1
      exacts [rfl, (Finset.sum_coe_sort (antidiagonal m) f).symm]

/-- `B(z) = Σ_{n∈ℤ} zⁿq^{n(n+1)/2}β_n` for `|q| < |z| < 1`. -/
theorem hasSum_cA (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (cA q z) (cB q z) := by
  have hP := summable_cP hq hz
  have hN := summable_cN hq hqz
  have hAp : HasSum (fun n : ℕ ↦ cA q z n) (∑' x, cP q z x) :=
    (hasSum_antidiag hP).congr_fun fun n ↦ (sum_cP_antidiag hq0 z n).symm
  have hLp := hP.hasSum.prod_fiberwise fun r ↦ hasSum_cP_row hq hz r
  have hAn' : HasSum (fun N : ℕ ↦ cA q z (-((N + 1 + 1 : ℕ) : ℤ))) (∑' x, cN q z x) :=
    (hasSum_antidiag hN).congr_fun fun n ↦ (sum_cN_antidiag hq0 z n).symm
  have hAn : HasSum (fun a : ℕ ↦ cA q z (-((a : ℤ) + 1))) (∑' x, cN q z x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, sum_singleton, Nat.cast_zero, zero_add]
    have h0 : cA q z (-1) = 0 := by simp [cA, cbeta]
    rw [h0, sub_zero]
    refine hAn'.congr_fun fun N ↦ ?_
    push_cast; ring_nf
  have hLn := hN.hasSum.prod_fiberwise fun a ↦ hasSum_cN_row hq0 hq hqz a
  have hA := HasSum.of_nat_of_neg_add_one hAp hAn
  have hL := HasSum.of_nat_of_neg_add_one hLp hLn
  have hmem : z ∈ annulusQ q := ⟨hqz, hz.trans (one_lt_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq)⟩
  have e := (hasSum_cALt hq0 hq hmem).unique hL
  change HasSum _ (1 / (1 - z) + cB0 q z)
  rw [e]
  exact hA

lemma summable_norm_cA (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    Summable fun n ↦ ‖cA q z n‖ := by
  have hP := (hasSum_antidiag (summable_cP hq hz).norm).summable
  have hN := (hasSum_antidiag (summable_cN hq hqz).norm).summable
  refine Summable.of_nat_of_neg_add_one (hP.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    ((summable_nat_add_iff 1).mp (hN.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_))
  · rw [← sum_cP_antidiag hq0 z n]; exact norm_sum_le _ _
  · rw [show -(((N + 1 : ℕ) : ℤ) + 1) = -((N + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      ← sum_cN_antidiag hq0 z N]
    exact norm_sum_le _ _

/-! ### Theorem 72 (c) -/

/-- The terms `(−1)ʲq^{j²+ij}β_{i+j−1}/(q;q)_j` of `Υ_i`. -/
noncomputable def cUt (q : ℂ) (i : ℤ) (j : ℕ) : ℂ :=
  (-1) ^ j * q ^ ((j : ℤ) ^ 2 + i * j) * cbeta q (j + i - 1) / qPochhammer q q j

/-- `Υ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}β_{i+j−1}/(q;q)_j`. -/
noncomputable def cUps (q : ℂ) (i : ℤ) : ℂ := ∑' j, cUt q i j

lemma cUt_eq (hq0 : q ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (i : ℤ) (j : ℕ) :
    z ^ i * q ^ zChoose2 i * cUt q i j =
      z * cA q z (i + j - 1) * (eulerCoeff q j * (q / z) ^ j) := by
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
  simp only [cUt, cA, eulerCoeff, div_pow]
  rw [e1, show (j : ℤ) + i - 1 = i + j - 1 by ring, ← zpow_natCast q (j.choose 2),
    ← zpow_natCast q j, ← zpow_natCast z j]
  have hP := qPochhammer_self_ne_zero (q := q)
  linear_combination (z * z ^ (i + j - 1) * (z ^ (j : ℤ))⁻¹ * (-1) ^ j *
    cbeta q (i + j - 1) / qPochhammer q q j) * e2

/-- The shear `(i, j) ↦ (i + j − 1, j)`. -/
def shiftE : ℤ × ℕ ≃ ℤ × ℕ where
  toFun x := (x.1 + x.2 - 1, x.2)
  invFun x := (x.1 - x.2 + 1, x.2)
  left_inv x := Prod.ext (by simp only; ring) rfl
  right_inv x := Prod.ext (by simp only; ring) rfl

lemma summable_norm_cT (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    Summable fun x : ℤ × ℕ ↦ ‖z ^ x.1 * q ^ zChoose2 x.1 * cUt q x.1 x.2‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  have hEs : Summable fun j ↦ ‖eulerCoeff q j * (q / z) ^ j‖ :=
    (summable_eulerCoeff_mul hq0 hq (q / z)).norm
  have hAs := summable_norm_cA hq0 hq hqz hz
  have h := ((hAs.mul_of_nonneg hEs (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).mul_left ‖z‖)
  rw [← shiftE.summable_iff] at h
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_apply, shiftE, Equiv.coe_fn_mk]
  rw [cUt_eq hq0 hz0]; simp only [norm_mul]; ring

lemma summable_norm_Ups (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    Summable fun i : ℤ ↦ ‖z ^ i * q ^ zChoose2 i * cUps q i‖ := by
  have h := summable_norm_cT hq0 hq hqz hz
  refine (h.prod).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  rw [cUps, ← tsum_mul_left]
  exact norm_tsum_le_tsum_norm (h.prod_factor i)

/-- **Theorem 72 (c)**, first equality: `Σ_i zⁱq^{i(i−1)/2}Υ_i = z(q/z;q)∞B(z)`. -/
theorem hasSum_cUps (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * cUps q i)
      (z * cB q z * qPochhammerInf (q / z) q) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  set E : ℕ → ℂ := fun j ↦ eulerCoeff q j * (q / z) ^ j
  have hEs : Summable fun j ↦ ‖E j‖ := (summable_eulerCoeff_mul hq0 hq (q / z)).norm
  have hAs := summable_norm_cA hq0 hq hqz hz
  have hprod : Summable fun x : ℤ × ℕ ↦ cA q z x.1 * E x.2 :=
    Summable.of_norm ((hAs.mul_of_nonneg hEs (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_nonneg _).congr fun x ↦ (norm_mul _ _).symm)
  have hU : HasSum (fun x : ℤ × ℕ ↦ z * (cA q z x.1 * E x.2))
      (z * (cB q z * qPochhammerInf (q / z) q)) :=
    ((hasSum_cA hq0 hq hqz hz).mul (hasSum_qPochhammerInf_euler' hq (q / z)) hprod).mul_left z
  set e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun x ↦ (x.1 + x.2 - 1, x.2)
      invFun := fun x ↦ (x.1 - x.2 + 1, x.2)
      left_inv := fun x ↦ Prod.ext (by simp only; ring) rfl
      right_inv := fun x ↦ Prod.ext (by simp only; ring) rfl }
  have hT : HasSum (fun x : ℤ × ℕ ↦ z ^ x.1 * q ^ zChoose2 x.1 * cUt q x.1 x.2)
      (z * (cB q z * qPochhammerInf (q / z) q)) := by
    rw [← e.hasSum_iff] at hU
    refine hU.congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [cUt_eq hq0 hz0]; ring
  have hrow := hT.prod_fiberwise fun i ↦ (hT.summable.prod_factor i).hasSum
  rw [← mul_assoc] at hrow
  refine hrow.congr_fun fun i ↦ ?_
  simp only [cUps]
  rw [tsum_mul_left]

/-- **Theorem 72 (c)** (v76): for `|q| < |z| < 1`,
`Σ_{i∈ℤ} zⁱq^{i(i−1)/2}Υ_i = z(q/z;q)∞B(z) = (q²;q²)∞·z·j(qz²;q²)/(z;q)∞`.

Scope: `q, z ∈ ℂ`, `0 < |q| < 1`, `|q| < |z| < 1`; `Υ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}β_{i+j−1}/(q;q)_j`
(`cUps`) with the numbers `β_n` of v76 (`cbeta`: `β_n − β_{n−1} = q^{−n(n+1)/2}`, `β_{−1} = 0`);
`i(i−1)/2` is `zChoose2 i`; `B(z) = Σ_r zʳq^{r(r+1)/2}/(1 − zqʳ)` (`cB`, `hasSum_cALt`);
`j(qz²;q²)` is `cg q z`; the sum over `i` as `HasSum` over `ℤ`.
[formalises: v76 Theorem 72 (c)] -/
theorem theorem72_c (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * cUps q i)
      (z * qPochhammerInf (q / z) q * cB q z) ∧
    z * qPochhammerInf (q / z) q * cB q z =
      qPochhammerInf (q ^ 2) (q ^ 2) * z * cg q z / qPochhammerInf z q := by
  have hmem : z ∈ annulusQ q :=
    ⟨hqz, hz.trans (one_lt_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq)⟩
  have hz1 : z ≠ 1 := by rintro rfl; rw [norm_one] at hz; exact lt_irrefl _ hz
  refine ⟨by convert hasSum_cUps hq0 hq hqz hz using 1; ring, ?_⟩
  obtain ⟨hs, hj⟩ := lemmaP45_a hq0 hq hmem hz1
  have hB : cB q z = _ := (hasSum_cALt hq0 hq hmem).unique hs
  rw [hB]
  unfold cj at hj ⊢
  have h1 : qPochhammerInf z q ≠ 0 := fun h ↦ hj (by rw [h]; ring)
  have h2 : qPochhammerInf (q / z) q ≠ 0 := fun h ↦ hj (by rw [h]; ring)
  have h3 : qPochhammerInf q q ≠ 0 := fun h ↦ hj (by rw [h]; ring)
  field_simp

end MockTheta.V76C
