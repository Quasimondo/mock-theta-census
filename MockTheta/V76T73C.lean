module

public import MockTheta.V76P45b
public import MockTheta.V76T72d
public import MockTheta.V76T72aC
public import MockTheta.T2V76
import Mathlib.Tactic

/-!
# Theorem 73 (a), (b) of v76 over `ℂ`: the generating functions on the half-integer lattice

For `q = t²`, `0 < |t| < 1`:

* (a) for `z ≠ 0`: `Σ_{I∈ℤ} z^I t^{I²}·𝔑_I = (q/z;q)∞·j(−tz; q)`, with
  `𝔑_I = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}/(q;q)_j` (`theorem73_a_gen`);
* (b) for `|q| < |z| < 1`: `Σ_{I∈ℤ} z^I t^{I²}·Θ^{(I)} = (q/z;q)∞·K(z)`, with
  `Θ^{(I)} = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}θ_{j+I}/(q;q)_j`, `θ_k = Σ_{|n|≤k} t^{−n²}` (`k ≥ 0`),
  `θ_{−k−1} = −θ_k`, and `K` the Appell–Lerch sum of `V76P45b.lean` (`theorem73_b`).

The proofs are v76's: with `k = I + j` the double series is a product with Euler's
`Σ_j (−1)ʲq^{j(j+1)/2}z^{−j}/(q;q)_j = (q/z;q)∞`; for (b), `Σ_k z^k t^{k²}θ_k = K(z)` by
summing geometric series (`hasSum_cCK`).
-/

@[expose] public section

open scoped QTheory LaurentSeries

namespace MockTheta.V76C

open QSeries.Analytic QSeries.Identities Finset Filter Topology Set

variable {t : ℂ}

/-! ### Theorem 73 (a), the generating function -/

/-- `𝔑_I = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}/(q;q)_j` over `ℂ` (`q = t²`). -/
noncomputable def cN73 (t : ℂ) (I : ℤ) : ℂ :=
  ∑' j : ℕ, (-1) ^ j * t ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) / qPochhammer (t ^ 2) (t ^ 2) j

lemma shear_term (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ≠ 0) (n : ℤ) (j : ℕ) (c : ℂ) :
    z ^ (n - j) * t ^ ((n - j) ^ 2) * ((-1) ^ j * t ^ (2 * (j : ℤ) ^ 2 + (2 * (n - j) + 1) * j) *
      c / qPochhammer (t ^ 2) (t ^ 2) j) =
      z ^ n * t ^ (n ^ 2) * c * (eulerCoeff (t ^ 2) j * (t ^ 2 / z) ^ j) := by
  have hP := qPochhammer_self_ne_zero (norm_sq_lt ht) j
  simp only [eulerCoeff, div_pow]
  rw [zpow_sub₀ hz, ← zpow_natCast z j]
  have e : t ^ ((n - j) ^ 2) * t ^ (2 * (j : ℤ) ^ 2 + (2 * (n - j) + 1) * j) =
      t ^ (n ^ 2) * (t ^ 2) ^ j.choose 2 * (t ^ 2) ^ j := by
    rw [← pow_mul, ← pow_mul, ← zpow_natCast t (2 * j.choose 2), ← zpow_natCast t (2 * j),
      ← zpow_add₀ ht0, ← zpow_add₀ ht0, ← zpow_add₀ ht0]
    congr 1
    have h3 := zChoose2_natCast j
    have h4 := zChoose2_mul_two (j : ℤ)
    push_cast
    rw [← h3]
    linear_combination -h4
  have hzj := zpow_ne_zero (j : ℤ) hz
  calc _ = (-1) ^ j * z ^ n * c * (t ^ ((n - j) ^ 2) *
        t ^ (2 * (j : ℤ) ^ 2 + (2 * (n - j) + 1) * j)) /
        (z ^ (j : ℤ) * qPochhammer (t ^ 2) (t ^ 2) j) := by field_simp
    _ = _ := by rw [e]; field_simp

lemma theta_term (ht0 : t ≠ 0) (z : ℂ) (n : ℤ) :
    (t ^ 2) ^ zChoose2 n * (t * z) ^ n = z ^ n * t ^ (n ^ 2) := by
  rw [sq_zpow', mul_zpow, ← mul_assoc, ← zpow_add₀ ht0]
  have h := zChoose2_mul_two n
  rw [show 2 * zChoose2 n + n = n ^ 2 by linear_combination h]
  ring

/-- **Theorem 73 (a)** (v76), the generating function: for `q = t²`, `0 < |t| < 1` and `z ≠ 0`,
`Σ_{I∈ℤ} z^I t^{I²}·𝔑_I = (q/z;q)∞·j(−tz; q)`; the double series converges absolutely. -/
theorem theorem73_a_gen (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun p : ℤ × ℕ ↦ ‖z ^ p.1 * t ^ (p.1 ^ 2) *
      ((-1) ^ p.2 * t ^ (2 * (p.2 : ℤ) ^ 2 + (2 * p.1 + 1) * p.2) /
        qPochhammer (t ^ 2) (t ^ 2) p.2)‖) ∧
    HasSum (fun I : ℤ ↦ z ^ I * t ^ (I ^ 2) * cN73 t I)
      (qPochhammerInf (t ^ 2 / z) (t ^ 2) * cθ (t ^ 2) (t * z)) := by
  set q := t ^ 2 with hqd
  have hq0 : q ≠ 0 := pow_ne_zero 2 ht0
  have hq : ‖q‖ < 1 := norm_sq_lt ht
  set F : ℤ × ℕ → ℂ := fun p ↦ z ^ p.1 * t ^ (p.1 ^ 2) *
    ((-1) ^ p.2 * t ^ (2 * (p.2 : ℤ) ^ 2 + (2 * p.1 + 1) * p.2) / qPochhammer q q p.2) with hF
  set a : ℤ → ℂ := fun n ↦ q ^ zChoose2 n * (t * z) ^ n
  set b : ℕ → ℂ := fun j ↦ eulerCoeff q j * (q / z) ^ j
  have hab : ∀ p : ℤ × ℕ, F (p.1 - p.2, p.2) = a p.1 * b p.2 := by
    rintro ⟨n, j⟩
    have h := shear_term ht0 ht hz n j 1
    rw [mul_one, mul_one] at h
    simp only [hF, a, b]
    rw [h, hqd, theta_term ht0]
  have hr := norm_pos_iff.mpr hq0
  have hbn : Summable fun j ↦ ‖b j‖ :=
    ((summable_pow_choose_two_mul_pow hr hq ‖q / z‖).div_const _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ norm_eulerCoeff_mul_le hq le_rfl j
  have htz : t * z ≠ 0 := mul_ne_zero ht0 hz
  have hab' : Summable fun p : ℤ × ℕ ↦ ‖a p.1 * b p.2‖ := by
    exact ((summable_norm_theta hq0 hq htz).mul_of_nonneg hbn
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
  let e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp }
  have hcomp : (F ∘ e) = fun p ↦ a p.1 * b p.2 := funext hab
  have hFn : Summable fun p ↦ ‖F p‖ := by
    rw [← e.summable_iff]
    exact hab'.congr fun p ↦ by
      change ‖a p.1 * b p.2‖ = ‖(F ∘ e) p‖
      rw [hcomp]
  have hA : HasSum a (cθ q (t * z)) := (summable_norm_theta hq0 hq htz).of_norm.hasSum
  have hprod := hA.mul (hasSum_qPochhammerInf_euler hq0 hq (q / z)) hab'.of_norm
  rw [← hcomp, e.hasSum_iff] at hprod
  refine ⟨hFn, ?_⟩
  rw [mul_comm]
  refine hprod.prod_fiberwise fun i ↦ ?_
  have := (hFn.of_norm.prod_factor i).hasSum
  rwa [show ∑' j, F (i, j) = z ^ i * t ^ (i ^ 2) * cN73 t i by
    simp only [hF, cN73]; exact tsum_mul_left] at this

/-! ### `Σ_k z^k t^{k²}θ_k = K(z)` -/

/-- `θ_k = Σ_{|n|≤k} t^{−n²}` for `k ∈ ℕ`. -/
noncomputable def cthn (t : ℂ) (k : ℕ) : ℂ := ∑ n ∈ Icc (-(k : ℤ)) k, t ^ (-(n ^ 2))

/-- `θ_k` for `k ∈ ℤ`: `θ_{−k−1} = −θ_k`. -/
noncomputable def cth (t : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then cthn t k.toNat else -cthn t (-k - 1).toNat

/-- `z^k t^{k²}θ_k`. -/
noncomputable def cCK (t z : ℂ) (k : ℤ) : ℂ := z ^ k * t ^ (k ^ 2) * cth t k

lemma cthn_eq (k : ℕ) : cthn t k = 1 + 2 * ∑ s ∈ range k, t ^ (-(((s : ℤ) + 1) ^ 2)) := by
  induction k with
  | zero => simp [cthn]
  | succ k ih =>
    have e : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [cthn, e, sum_insert (by simp; omega), sum_insert (by simp), ← cthn, ih, neg_sq,
      sum_range_succ]
    ring

lemma cth_nat (k : ℕ) : cth t k = cthn t k := by simp [cth]

lemma cth_neg (a : ℕ) : cth t (-((a : ℤ) + 1)) = -cthn t a := by
  simp only [cth, show ¬ (0 ≤ -((a : ℤ) + 1)) by omega, ↓reduceIte,
    show (-(-((a : ℤ) + 1)) - 1).toNat = a by omega]

/-- `z^{r+s+1}t^{r²+2r(s+1)}`. -/
noncomputable def cKP (t z : ℂ) (x : ℕ × ℕ) : ℂ :=
  z ^ (x.1 + x.2 + 1) * t ^ (x.1 ^ 2 + 2 * x.1 * (x.2 + 1))

/-- `z^{−a−b−2}t^{(a+1)²+2(a+1)(b+1)}`. -/
noncomputable def cKN (t z : ℂ) (x : ℕ × ℕ) : ℂ :=
  (z ^ (x.1 + x.2 + 2))⁻¹ * t ^ ((x.1 + 1) ^ 2 + 2 * (x.1 + 1) * (x.2 + 1))

lemma summable_cKP (ht : ‖t‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) : Summable (cKP t z) := by
  refine summable_of_le_pow_add (C := 1) (norm_nonneg z) hz fun x ↦ ?_
  rw [cKP, norm_mul, norm_pow, norm_pow, one_mul, pow_succ]
  have h1 := pow_le_one₀ (n := x.1 ^ 2 + 2 * x.1 * (x.2 + 1)) (norm_nonneg t) ht.le
  have h2 := pow_nonneg (norm_nonneg z) (x.1 + x.2)
  have h3 : ‖z‖ * ‖t‖ ^ (x.1 ^ 2 + 2 * x.1 * (x.2 + 1)) ≤ 1 :=
    (mul_le_mul hz.le h1 (by positivity) zero_le_one).trans_eq (one_mul 1)
  calc ‖z‖ ^ (x.1 + x.2) * ‖z‖ * ‖t‖ ^ (x.1 ^ 2 + 2 * x.1 * (x.2 + 1))
      = ‖z‖ ^ (x.1 + x.2) * (‖z‖ * ‖t‖ ^ (x.1 ^ 2 + 2 * x.1 * (x.2 + 1))) := by ring
    _ ≤ ‖z‖ ^ (x.1 + x.2) * 1 := mul_le_mul_of_nonneg_left h3 h2
    _ = _ := mul_one _

lemma summable_cKN (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hqz : ‖t ^ 2‖ < ‖z‖) :
    Summable (cKN t z) := by
  have hz : 0 < ‖z‖ := (norm_nonneg _).trans_lt hqz
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  rw [norm_pow] at hqz
  have hρ : ‖t‖ ^ 2 / ‖z‖ < 1 := (div_lt_one hz).mpr hqz
  refine summable_of_le_pow_add (C := ‖t‖ ^ 3 / ‖z‖ ^ 2) (by positivity) hρ fun x ↦ ?_
  rw [cKN, norm_mul, norm_inv, norm_pow, norm_pow]
  have h1 : ‖t‖ ^ ((x.1 + 1) ^ 2 + 2 * (x.1 + 1) * (x.2 + 1)) ≤ ‖t‖ ^ (2 * (x.1 + x.2) + 3) := by
    refine pow_le_pow_of_le_one (norm_nonneg t) ht.le ?_
    nlinarith [Nat.zero_le (x.1 * x.2), Nat.zero_le (x.1 * x.1)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  generalize x.1 + x.2 = n
  rw [div_pow, pow_add ‖z‖, pow_add ‖t‖, ← pow_mul]
  field_simp

lemma hasSum_cKP_row (ht : ‖t‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) (r : ℕ) :
    HasSum (fun s ↦ cKP t z (r, s))
      (z ^ (r + 1) * t ^ (r ^ 2 + 2 * r) / (1 - z * (t ^ 2) ^ r)) := by
  have hzq : ‖z * (t ^ 2) ^ r‖ < 1 := by
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg t) ht.le))).trans_lt hz
  have h := (hasSum_geometric_of_norm_lt_one hzq).mul_left (z ^ (r + 1) * t ^ (r ^ 2 + 2 * r))
  rw [div_eq_mul_inv]
  refine h.congr_fun fun s ↦ ?_
  simp only [cKP]
  rw [mul_pow, ← pow_mul, ← pow_mul]
  ring

lemma hasSum_cKN_row (ht : ‖t‖ < 1) {z : ℂ} (hqz : ‖t ^ 2‖ < ‖z‖) (a : ℕ) :
    HasSum (fun b ↦ cKN t z (a, b))
      ((z ^ (a + 2))⁻¹ * t ^ ((a + 1) ^ 2 + 2 * (a + 1)) / (1 - (t ^ 2) ^ (a + 1) / z)) := by
  have hz : 0 < ‖z‖ := (norm_nonneg _).trans_lt hqz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz
  have hzq : ‖(t ^ 2) ^ (a + 1) / z‖ < 1 := by
    rw [norm_div, norm_pow, div_lt_one hz]
    exact (pow_le_of_le_one (norm_nonneg _) (norm_sq_lt ht).le (by omega)).trans_lt hqz
  have h := (hasSum_geometric_of_norm_lt_one hzq).mul_left
    ((z ^ (a + 2))⁻¹ * t ^ ((a + 1) ^ 2 + 2 * (a + 1)))
  rw [div_eq_mul_inv]
  refine h.congr_fun fun b ↦ ?_
  simp only [cKN]
  rw [div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

lemma sum_cKP_antidiag (ht0 : t ≠ 0) (z : ℂ) (N : ℕ) :
    ∑ x ∈ antidiagonal N, cKP t z x =
      z ^ ((N : ℤ) + 1) * t ^ (((N : ℤ) + 1) ^ 2) *
        ∑ s ∈ range (N + 1), t ^ (-(((s : ℤ) + 1) ^ 2)) := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cKP t z (Prod.swap (i, j))),
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, hj⟩ : ∃ j, N = j + k := ⟨N - k, by omega⟩
  simp only [Prod.swap, cKP]
  rw [show N - k = j by omega, hj, ← zpow_natCast z, ← zpow_natCast t,
    mul_assoc _ (t ^ _), ← zpow_add₀ ht0]
  congr 2
  push_cast; ring

lemma sum_cKN_antidiag (ht0 : t ≠ 0) (z : ℂ) (N : ℕ) :
    ∑ x ∈ antidiagonal N, cKN t z x =
      z ^ (-((N : ℤ) + 2)) * t ^ (((N : ℤ) + 2) ^ 2) *
        ∑ s ∈ range (N + 1), t ^ (-(((s : ℤ) + 1) ^ 2)) := by
  rw [← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cKN t z (Prod.swap (i, j))),
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, hj⟩ : ∃ j, N = j + k := ⟨N - k, by omega⟩
  simp only [Prod.swap, cKN]
  rw [show N - k = j by omega, hj, ← zpow_natCast z, ← zpow_neg, ← zpow_natCast t,
    mul_assoc _ (t ^ _), ← zpow_add₀ ht0]
  congr 2
  push_cast; ring

lemma cCK_succ (ht0 : t ≠ 0) (z : ℂ) (N : ℕ) :
    cCK t z ((N + 1 : ℕ) : ℤ) = z ^ (N + 1) * t ^ ((N + 1) ^ 2) +
      2 * ∑ x ∈ antidiagonal N, cKP t z x := by
  rw [cCK, cth_nat, cthn_eq, sum_cKP_antidiag ht0]
  push_cast
  rw [show ((N : ℤ) + 1) ^ 2 = (((N + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
    show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  ring

lemma cCK_zero (z : ℂ) : cCK t z ((0 : ℕ) : ℤ) = z ^ 0 * t ^ (0 ^ 2) := by
  simp [cCK, cth, cthn]

lemma cCK_neg_succ (ht0 : t ≠ 0) (z : ℂ) (N : ℕ) :
    cCK t z (-(((N + 1 : ℕ) : ℤ) + 1)) = -((z ^ (N + 1 + 1))⁻¹ * t ^ ((N + 1 + 1) ^ 2)) -
      2 * ∑ x ∈ antidiagonal N, cKN t z x := by
  rw [cCK, cth_neg, cthn_eq, sum_cKN_antidiag ht0]
  push_cast
  rw [show -((N : ℤ) + 1 + 1) = -(((N + 2 : ℕ) : ℤ)) by push_cast; ring,
    show ((N : ℤ) + 2) ^ 2 = (((N + 2) ^ 2 : ℕ) : ℤ) by push_cast; ring,
    show -((N : ℤ) + 2) = -(((N + 2 : ℕ) : ℤ)) by push_cast; ring,
    show (-(((N + 2 : ℕ) : ℤ))) ^ 2 = (((N + 2) ^ 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, zpow_natCast]
  ring

lemma cCK_neg_zero (z : ℂ) :
    cCK t z (-(((0 : ℕ) : ℤ) + 1)) = -((z ^ (0 + 1))⁻¹ * t ^ ((0 + 1) ^ 2)) := by
  simp [cCK, cth, cthn]

lemma cKr_split_pos {z : ℂ} (r : ℕ) (hd : 1 - z * (t ^ 2) ^ r ≠ 0) :
    cKr t z (r : ℤ) = z ^ r * t ^ (r ^ 2) +
      2 * (z ^ (r + 1) * t ^ (r ^ 2 + 2 * r) / (1 - z * (t ^ 2) ^ r)) := by
  rw [cKr, show ((r : ℤ)) ^ 2 = ((r ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
    zpow_natCast]
  rw [pow_add t, pow_mul, pow_succ z]
  field_simp
  ring

lemma cKr_split_neg (ht0 : t ≠ 0) {z : ℂ} (hz0 : z ≠ 0) (a : ℕ)
    (hd : 1 - (t ^ 2) ^ (a + 1) / z ≠ 0) :
    cKr t z (-((a : ℤ) + 1)) = -((z ^ (a + 1))⁻¹ * t ^ ((a + 1) ^ 2)) -
      2 * ((z ^ (a + 2))⁻¹ * t ^ ((a + 1) ^ 2 + 2 * (a + 1)) / (1 - (t ^ 2) ^ (a + 1) / z)) := by
  have hu : (z ^ (a + 2))⁻¹ * t ^ ((a + 1) ^ 2 + 2 * (a + 1)) =
      (z ^ (a + 1))⁻¹ * t ^ ((a + 1) ^ 2) * ((t ^ 2) ^ (a + 1) / z) := by
    rw [pow_add t ((a + 1) ^ 2), pow_mul, show a + 2 = a + 1 + 1 by ring, pow_succ z (a + 1)]
    field_simp
  rw [cKr_neg ht0 hz0 hd, hu]
  set u := (t ^ 2) ^ (a + 1) / z
  field_simp
  ring

/-- `Σ_{k∈ℤ} z^k t^{k²}θ_k = K(z)` for `|q| < |z| < 1`, absolutely convergent. -/
theorem hasSum_cCK (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hqz : ‖t ^ 2‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (cCK t z) (cK t z) ∧ Summable fun k ↦ ‖cCK t z k‖ := by
  have hzp : 0 < ‖z‖ := (norm_nonneg _).trans_lt hqz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hq := norm_sq_lt ht
  have hmem : z ∈ annulusQ (t ^ 2) :=
    ⟨hqz, hz.trans (one_lt_inv₀ (norm_pos_iff.mpr (pow_ne_zero 2 ht0)) |>.mpr hq)⟩
  set fP : ℕ → ℂ := fun n ↦ z ^ n * t ^ (n ^ 2) with hfP
  set gN : ℕ → ℂ := fun a ↦ (z ^ (a + 1))⁻¹ * t ^ ((a + 1) ^ 2) with hgN
  have hfn : Summable fun n ↦ ‖fP n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    simp only [hfP, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg t) ht.le)
  have hρ : ‖t‖ ^ 2 / ‖z‖ < 1 := by rw [div_lt_one hzp]; rwa [norm_pow] at hqz
  have hgn : Summable fun a ↦ ‖gN a‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hρ).mul_left
      (‖t‖⁻¹ * (‖t‖ ^ 2 / ‖z‖))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun a ↦ ?_
    simp only [hgN, norm_mul, norm_inv, norm_pow]
    have h1 : ‖t‖ ^ ((a + 1) ^ 2) ≤ ‖t‖ ^ (2 * a + 1) :=
      pow_le_pow_of_le_one (norm_nonneg t) ht.le (by nlinarith)
    calc (‖z‖ ^ (a + 1))⁻¹ * ‖t‖ ^ ((a + 1) ^ 2) ≤ (‖z‖ ^ (a + 1))⁻¹ * ‖t‖ ^ (2 * a + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖t‖⁻¹ * (‖t‖ ^ 2 / ‖z‖) * (‖t‖ ^ 2 / ‖z‖) ^ a := by
          rw [div_pow, ← pow_mul, pow_succ ‖z‖, pow_succ ‖t‖ (2 * a)]
          field_simp
  have hP := summable_cKP ht hz
  have hN := summable_cKN ht0 ht hqz
  have hdP : ∀ r : ℕ, 1 - z * (t ^ 2) ^ r ≠ 0 := fun r ↦ (den_ne (q := t ^ 2) (a := ‖t ^ 2‖ / 2 +
    ‖z‖ / 2) (b := (‖z‖ + 1) / 2) (pow_ne_zero 2 ht0) hq (by linarith) (by
      nlinarith [norm_nonneg (t ^ 2)]) ⟨by linarith, by linarith⟩ (r - 1)).2.1 |> fun h ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [pow_zero, mul_one]; intro e
      have : z = 1 := by linear_combination -e
      rw [this, norm_one] at hz; exact lt_irrefl _ hz
    · rwa [show r - 1 + 1 = r by omega] at h
  have hdN : ∀ a : ℕ, 1 - (t ^ 2) ^ (a + 1) / z ≠ 0 := fun a ↦ (den_ne (q := t ^ 2)
    (a := ‖t ^ 2‖ / 2 + ‖z‖ / 2) (b := (‖z‖ + 1) / 2) (pow_ne_zero 2 ht0) hq (by linarith) (by
      nlinarith [norm_nonneg (t ^ 2)]) ⟨by linarith, by linarith⟩ a).2.2
  -- the series of `K`, positive and negative half
  have hKp : HasSum (fun r : ℕ ↦ cKr t z r) (∑' n, fP n + 2 * ∑' x, cKP t z x) :=
    (hfn.of_norm.hasSum.add ((hP.hasSum.prod_fiberwise fun r ↦
      hasSum_cKP_row ht hz r).mul_left 2)).congr_fun fun r ↦ cKr_split_pos r (hdP r)
  have hKn : HasSum (fun a : ℕ ↦ cKr t z (-((a : ℤ) + 1)))
      (-∑' a, gN a - 2 * ∑' x, cKN t z x) :=
    (hgn.of_norm.hasSum.neg.sub ((hN.hasSum.prod_fiberwise fun a ↦
      hasSum_cKN_row ht hqz a).mul_left 2)).congr_fun fun a ↦ cKr_split_neg ht0 hz0 a (hdN a)
  -- the series `Σ z^k t^{k²}θ_k`, positive and negative half
  have hCp : HasSum (fun n : ℕ ↦ cCK t z n) (∑' n, fP n + 2 * ∑' x, cKP t z x) := by
    rw [← hasSum_nat_add_iff' 1]
    have h := ((hasSum_nat_add_iff' 1).mpr hfn.of_norm.hasSum).add
      ((hasSum_antidiag hP).mul_left 2)
    convert h using 1
    · funext N; exact cCK_succ ht0 z N
    · simp only [Finset.range_one, sum_singleton, cCK_zero, hfP]; ring
  have hCn : HasSum (fun a : ℕ ↦ cCK t z (-((a : ℤ) + 1))) (-∑' a, gN a - 2 * ∑' x, cKN t z x) := by
    rw [← hasSum_nat_add_iff' 1]
    have h := ((hasSum_nat_add_iff' 1).mpr hgn.of_norm.hasSum).neg.sub
      ((hasSum_antidiag hN).mul_left 2)
    convert h using 1
    · funext N; exact cCK_neg_succ ht0 z N
    · simp only [Finset.range_one, sum_singleton, cCK_neg_zero, hgN]; ring
  have hK := HasSum.of_nat_of_neg_add_one hKp hKn
  have hC := HasSum.of_nat_of_neg_add_one hCp hCn
  refine ⟨(hasSum_cKr ht0 ht hmem).unique hK ▸ hC, ?_⟩
  -- absolute convergence
  have hPa := (hasSum_antidiag hP.norm).summable
  have hNa := (hasSum_antidiag hN.norm).summable
  refine Summable.of_nat_of_neg_add_one ((summable_nat_add_iff 1).mp
    ((((summable_nat_add_iff 1).mpr hfn).add (hPa.mul_left 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_))
    ((summable_nat_add_iff 1).mp ((((summable_nat_add_iff 1).mpr hgn).add
      (hNa.mul_left 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_))
  · rw [show ((N + 1 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) from rfl, cCK_succ ht0 z N]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two
  · rw [show -(((N + 1 : ℕ) : ℤ) + 1) = -(((N + 1 : ℕ) : ℤ) + 1) from rfl, cCK_neg_succ ht0 z N]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]) ?_)
    rw [norm_mul, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two

/-! ### Theorem 73 (b) -/

/-- `Θ^{(I)} = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}θ_{j+I}/(q;q)_j` over `ℂ` (`q = t²`). -/
noncomputable def cTh73 (t : ℂ) (I : ℤ) : ℂ :=
  ∑' j : ℕ, (-1) ^ j * t ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) * cth t (j + I) /
    qPochhammer (t ^ 2) (t ^ 2) j

lemma cTh73_term (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hz : z ≠ 0) (I : ℤ) (j : ℕ) :
    z ^ I * t ^ (I ^ 2) * ((-1) ^ j * t ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) * cth t (j + I) /
      qPochhammer (t ^ 2) (t ^ 2) j) =
      cCK t z (I + j) * (eulerCoeff (t ^ 2) j * (t ^ 2 / z) ^ j) := by
  have h := shear_term ht0 ht hz (I + j) j (cth t (j + I))
  rw [add_sub_cancel_right, show (j : ℤ) + I = I + j by ring] at h
  rw [show (j : ℤ) + I = I + j by ring, h, cCK]

/-- **Theorem 73 (b)** (v76): for `q = t²`, `0 < |t| < 1` and `|q| < |z| < 1`,
`Σ_{I∈ℤ} z^I t^{I²}·Θ^{(I)} = (q/z;q)∞·K(z)`.

Scope: `t, z ∈ ℂ`; `Θ^{(I)} = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}θ_{j+I}/(q;q)_j` (`cTh73`) with
`θ_k = Σ_{|n|≤k} t^{−n²}` for `k ≥ 0`, `θ_{−k−1} = −θ_k` (`cth`);
`K(z) = Σ_{r∈ℤ} zʳt^{r²}(1 + zqʳ)/(1 − zqʳ)` (`cK`, `hasSum_cKr`); the sum over `I` as `HasSum`
over `ℤ`; the double series converges absolutely.
[formalises: v76 Theorem 73 (b)] -/
theorem theorem73_b (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {z : ℂ} (hqz : ‖t ^ 2‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun I : ℤ ↦ z ^ I * t ^ (I ^ 2) * cTh73 t I)
      (qPochhammerInf (t ^ 2 / z) (t ^ 2) * cK t z) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hqz)
  have hq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq := norm_sq_lt ht
  set E : ℕ → ℂ := fun j ↦ eulerCoeff (t ^ 2) j * (t ^ 2 / z) ^ j
  have hEs : Summable fun j ↦ ‖E j‖ := (summable_eulerCoeff_mul hq0 hq (t ^ 2 / z)).norm
  obtain ⟨hC, hCs⟩ := hasSum_cCK ht0 ht hqz hz
  have hprod : Summable fun x : ℤ × ℕ ↦ cCK t z x.1 * E x.2 :=
    Summable.of_norm ((hCs.mul_of_nonneg hEs (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_nonneg _).congr fun x ↦ (norm_mul _ _).symm)
  have hU : HasSum (fun x : ℤ × ℕ ↦ cCK t z x.1 * E x.2)
      (cK t z * qPochhammerInf (t ^ 2 / z) (t ^ 2)) :=
    hC.mul (hasSum_qPochhammerInf_euler' hq (t ^ 2 / z)) hprod
  set e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun x ↦ (x.1 + x.2, x.2)
      invFun := fun x ↦ (x.1 - x.2, x.2)
      left_inv := fun x ↦ Prod.ext (by simp only; ring) rfl
      right_inv := fun x ↦ Prod.ext (by simp only; ring) rfl }
  have hT : HasSum (fun x : ℤ × ℕ ↦ z ^ x.1 * t ^ (x.1 ^ 2) *
      ((-1) ^ x.2 * t ^ (2 * (x.2 : ℤ) ^ 2 + (2 * x.1 + 1) * x.2) * cth t (x.2 + x.1) /
        qPochhammer (t ^ 2) (t ^ 2) x.2)) (cK t z * qPochhammerInf (t ^ 2 / z) (t ^ 2)) := by
    rw [← e.hasSum_iff] at hU
    refine hU.congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [cTh73_term ht0 ht hz0]
  have hrow := hT.prod_fiberwise fun i ↦ (hT.summable.prod_factor i).hasSum
  rw [mul_comm]
  refine hrow.congr_fun fun i ↦ ?_
  simp only [cTh73]
  rw [tsum_mul_left]

/-! ### Theorem 73 as a whole -/

open MockTheta.V73 MockTheta.T2 in
/-- **Theorem 73 (a)** (v76): for `q = t²`, the generating function
`Σ_{I∈ℤ} z^I t^{I²}·𝔑_I = (q/z;q)∞·j(−tz; q)` for `z ≠ 0`, and the closed form
`𝔑(t^{2I+1}) = (t^{−I²}/Π)·Σ_{m≥0} ε′_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m` for all `I ∈ ℤ`.

Scope: the generating function over `ℂ` with `0 < |t| < 1` (`theorem73_a_gen`; `𝔑_I` is
`cN73 t I`, `j(−tz; q)` its series `Σ_n q^{n(n−1)/2}(tz)ⁿ`, `cθ`); the closed form in Laurent
series over a field `K` in a base `t = Q` (`IsBase`), as `MockTheta.T2.theorem73_a` (an
identity of Laurent series; there not read off the generating function).
[formalises: v76 Theorem 73 (a)] -/
theorem theorem73_a (K : Type*) [Field K] {Q : K⸨X⸩} {d : ℤ} (hB : IsBase Q d) :
    (∀ t z : ℂ, t ≠ 0 → ‖t‖ < 1 → z ≠ 0 → HasSum (fun I : ℤ ↦ z ^ I * t ^ (I ^ 2) * cN73 t I)
      (qPochhammerInf (t ^ 2 / z) (t ^ 2) * cθ (t ^ 2) (t * z))) ∧
    ∀ I : ℤ, t2v_N Q I = Q ^ (-(I ^ 2)) / (-Q; Q ^ 2)_∞ *
      ∑' m : ℕ, t2v_ε' (I - m) * Q ^ V76.tri (I - m) / (Q ^ 2; Q ^ 2)_m :=
  ⟨fun _ _ ht0 ht hz ↦ (theorem73_a_gen ht0 ht hz).2, T2.theorem73_a hB⟩

open MockTheta.V73 MockTheta.T2 in
/-- **Theorem 73** (v76), all three parts: for `q = t²`, (a) `Σ_I z^I t^{I²}𝔑_I =
(q/z;q)∞·j(−tz; q)` for `z ≠ 0` and the closed form of `𝔑(t^{2I+1})`; (b)
`Σ_I z^I t^{I²}Θ^{(I)} = (q/z;q)∞·K(z)` for `|q| < |z| < 1`; (c) the closed form
`Θ^{(I)} = (φ·t^{−I²}/Π)·Σ_{m≥0} ε_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m` for all `I ∈ ℤ`.

Scope: the generating functions over `ℂ` with `0 < |t| < 1` (`theorem73_a_gen`, `theorem73_b`);
the closed forms in Laurent series over a field `K` with `2 ≠ 0` in a base `t = Q` (`IsBase`),
as `MockTheta.T2.theorem73_a` and `MockTheta.T2.theorem73_c` (identities of Laurent series; there
not read off the generating functions).
[formalises: v76 Theorem 73] -/
theorem theorem73 (K : Type*) [Field K] {Q : K⸨X⸩} {d : ℤ} (hB : IsBase Q d) (h2 : (2 : K) ≠ 0) :
    ((∀ t z : ℂ, t ≠ 0 → ‖t‖ < 1 → z ≠ 0 → HasSum (fun I : ℤ ↦ z ^ I * t ^ (I ^ 2) * cN73 t I)
      (qPochhammerInf (t ^ 2 / z) (t ^ 2) * cθ (t ^ 2) (t * z))) ∧
    ∀ I : ℤ, t2v_N Q I = Q ^ (-(I ^ 2)) / (-Q; Q ^ 2)_∞ *
      ∑' m : ℕ, t2v_ε' (I - m) * Q ^ V76.tri (I - m) / (Q ^ 2; Q ^ 2)_m) ∧
    (∀ t z : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖t ^ 2‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun I : ℤ ↦ z ^ I * t ^ (I ^ 2) * cTh73 t I)
        (qPochhammerInf (t ^ 2 / z) (t ^ 2) * cK t z)) ∧
    ∀ I : ℤ, t2v_Θ Q I = t2v_φ Q * Q ^ (-(I ^ 2)) / (-Q; Q ^ 2)_∞ *
      ∑' m : ℕ, t2v_ε (I - m) * Q ^ V76.tri (I - m) / (Q ^ 2; Q ^ 2)_m :=
  ⟨theorem73_a K hB, fun _ _ ht0 ht hqz hz ↦ theorem73_b ht0 ht hqz hz, T2.theorem73_c hB h2⟩

end MockTheta.V76C
