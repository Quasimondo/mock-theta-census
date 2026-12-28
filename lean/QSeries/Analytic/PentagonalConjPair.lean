module

public import QSeries.Analytic.EulerSwap
public import QSeries.Identities.Pade
public import QSeries.Identities.PentagonalQBinomial
import Mathlib.Tactic

/-!
# The q-binomial theorem, a Heine sum, and Garvan's pentagonal conjugate Bailey pair

Over `ℂ` with `0 < ‖q‖ < 1`:

* `hasSum_qbinomial`: the q-binomial theorem `Σ_m (a; q)_m z^m/(q; q)_m = (az; q)_∞/(z; q)_∞`
  for `‖z‖ < 1` (Cauchy product of Euler's two expansions and Rothe's identity);
* `hasSum_heine`: `Σ_k q^k (b; q)_k (b²q^k; q)_∞/(q; q)_k = (b; q)_∞/(q; q)_∞ · Σ_m (b; q)_m b^m`
  for `‖b‖ < 1` (Heine's transformation (III.1) in this case);
* `pcH_eq`: `q^n Σ_m (q^{n+1}; q)_m q^{(n+1)m} = γ_n`,
  `γ_n = Σ_{t≥0} (−1)^t q^{n+3nt+3t(t−1)/2+4t}(1 + q^{n+1+t})` (`pcG`), i.e. Andrews' Exercise 10
  of *The Theory of Partitions*, Ch. 2, at `x = q^n`: both sides satisfy
  `u_n + q^{3n+3}u_{n+1} = q^n(1 + q^{n+1})` and are bounded;
* `hasSum_conj`: **Garvan's conjugate Bailey pair** (arXiv:1907.04803, Theorem 2.4) relative to
  `a = q`: `Σ_{k≥0} δ_{r+k}/((q; q)_k (q²; q)_{2r+k}) = (1 − q)γ_r/(q; q)_∞` with `δ_n = qⁿ(q; q)_n`
  (`γ_r` is Garvan's `Σ_{j>r} (−1)^{j+r+1}q^{j(3j−1)/2−3r(r+1)/2−1}(1 + q^j)`, `j = r+1+t`);
* `hasSum_bailey_transform`: Bailey's transform `Σ αₙγₙ = Σ βₙδₙ` for a Bailey pair `(α, β)` and
  a conjugate pair `(γ, δ)`, given absolute convergence of the double sum.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.PentConj

open QSeries.Analytic QSeries.Identities

variable {q : ℂ}

lemma norm_inv_qq_le (hq : ‖q‖ < 1) (n : ℕ) :
    ‖((q; q)_n)⁻¹‖ ≤ (qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (qPochhammerInf_norm_pos hq) (qPochhammerInf_norm_le_norm_qPochhammer hq n)

lemma norm_pow_lt_one (hq : ‖q‖ < 1) (n : ℕ) : ‖q ^ (n + 1)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)

lemma qPochhammerInf_ne_zero_of_norm (hq : ‖q‖ < 1) {b : ℂ} (hb : ‖b‖ < 1) :
    (b; q)_∞ ≠ 0 := by
  refine qPochhammerInf_ne_zero b hq fun i h ↦ ?_
  have : ‖b * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hq.le)) hb
  rw [h, norm_one] at this; exact lt_irrefl _ this

/-! ### The q-binomial theorem -/

lemma coeff_rothe (hq : ‖q‖ < 1) (a z : ℂ) (m : ℕ) :
    ∑ kl ∈ antidiagonal m, eulerCoeff q kl.1 * (a * z) ^ kl.1 * (z ^ kl.2 / (q; q)_kl.2) =
      (a; q)_m * z ^ m / (q; q)_m := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hR := rothe_homogeneous q 1 m a
  have hP : (a; q)_m = ∏ i ∈ range m, (1 - q ^ i * a) := by
    simp only [qPochhammer]; exact prod_congr rfl fun i _ ↦ by ring
  rw [hP, hR, sum_mul, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hQ := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) hkm
  have h1 := qPochhammer_self_ne_zero hq k
  have h2 := qPochhammer_self_ne_zero hq (m - k)
  have h3 : qChoose q m k ≠ 0 := fun h0 ↦ qPochhammer_self_ne_zero hq m (by rw [← hQ, h0]; ring)
  simp only [eulerCoeff]
  rw [← hQ, show z ^ m = z ^ k * z ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm]]
  field_simp
  ring

/-- **The q-binomial theorem**: `Σ_m (a; q)_m z^m/(q; q)_m = (az; q)_∞/(z; q)_∞`. -/
theorem hasSum_qbinomial (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m ↦ (a; q)_m * z ^ m / (q; q)_m) ((a * z; q)_∞ * ((z; q)_∞)⁻¹) := by
  set f : ℕ → ℂ := fun i ↦ eulerCoeff q i * (a * z) ^ i
  set g : ℕ → ℂ := fun j ↦ z ^ j / (q; q)_j
  have hf : Summable fun i ↦ ‖f i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_eulerCoeff_mul_le hq le_rfl k)
      ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hq0) hq ‖a * z‖).div_const _)
  have hg : Summable fun j ↦ ‖g j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_pow_div_qPochhammer_le hq le_rfl n)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).div_const _)
  have hC := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [(hasSum_qPochhammerInf_euler hq0 hq (a * z)).tsum_eq,
    (hasSum_inv_qPochhammerInf hq hz).tsum_eq] at hC
  rw [hC]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum.congr_fun
    fun m ↦ ?_
  exact (coeff_rothe hq a z m).symm

/-! ### A case of Heine's transformation -/

/-- `Σ_k q^k (b; q)_k (b²q^k; q)_∞/(q; q)_k = (b; q)_∞/(q; q)_∞ · Σ_m (b; q)_m b^m`. -/
theorem hasSum_heine (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {b : ℂ} (hb : ‖b‖ < 1) :
    HasSum (fun k ↦ q ^ k * (b; q)_k * (b * b * q ^ k; q)_∞ / (q; q)_k)
      ((b; q)_∞ * ((q; q)_∞)⁻¹ * ∑' m, (b; q)_m * b ^ m) := by
  set c := qPochhammerInf ‖q‖ ‖q‖ with hc
  have hc0 : 0 < c := qPochhammerInf_norm_pos hq
  set E := Real.exp (‖b‖ / (1 - ‖q‖))
  set D : ℕ × ℕ → ℂ := fun p ↦
    (b; q)_∞ * (q ^ p.1 / (q; q)_p.1) * ((b; q)_p.2 * (b * q ^ p.1) ^ p.2 / (q; q)_p.2) with hD
  have hbound : ∀ p : ℕ × ℕ, ‖D p‖ ≤ ‖(b; q)_∞‖ * E * c⁻¹ * c⁻¹ * (‖q‖ ^ p.1 * ‖b‖ ^ p.2) := by
    intro p
    simp only [hD, norm_mul, norm_pow, div_eq_mul_inv]
    have h1 := norm_inv_qq_le hq p.1
    have h2 := norm_inv_qq_le hq p.2
    have h3 := norm_qPochhammer_le b hq p.2
    have h4 : (‖b‖ * ‖q‖ ^ p.1) ^ p.2 ≤ ‖b‖ ^ p.2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le))
    calc ‖(b; q)_∞‖ * (‖q‖ ^ p.1 * ‖((q; q)_p.1)⁻¹‖) *
          (‖(b; q)_p.2‖ * (‖b‖ * ‖q‖ ^ p.1) ^ p.2 * ‖((q; q)_p.2)⁻¹‖)
        ≤ ‖(b; q)_∞‖ * (‖q‖ ^ p.1 * c⁻¹) * (E * ‖b‖ ^ p.2 * c⁻¹) := by gcongr
      _ = _ := by ring
  have hsum : Summable D := by
    refine Summable.of_norm_bounded ((Summable.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (summable_geometric_of_lt_one (norm_nonneg b) hb) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left _) hbound
  have hDs := hsum.hasSum
  -- summing over `m` first: the q-binomial theorem
  have hk : ∀ k : ℕ, HasSum (fun m ↦ D (k, m))
      (q ^ k * (b; q)_k * (b * b * q ^ k; q)_∞ / (q; q)_k) := by
    intro k
    have hz : ‖b * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)) hb
    have h := (hasSum_qbinomial hq0 hq b hz).mul_left ((b; q)_∞ * (q ^ k / (q; q)_k))
    have hne := qPochhammerInf_ne_zero_of_norm hq hz
    have hsplit := qPochhammerInf_eq_qPochhammer_mul b hq k
    have hne' : (q ^ k * b; q)_∞ ≠ 0 := by rwa [mul_comm]
    convert h using 1
    rw [show b * (b * q ^ k) = b * b * q ^ k by ring, hsplit]
    field_simp
  have hm : ∀ m : ℕ, HasSum (fun k ↦ D (k, m)) ((b; q)_∞ * ((q; q)_∞)⁻¹ * ((b; q)_m * b ^ m)) := by
    intro m
    have hy : ‖q * q ^ m‖ < 1 := by rw [← pow_succ']; exact norm_pow_lt_one hq m
    have h := (hasSum_inv_qPochhammerInf hq hy).mul_left ((b; q)_∞ * ((b; q)_m * b ^ m /
      (q; q)_m))
    have hsplit := qPochhammerInf_eq_qPochhammer_mul q hq m
    have hne := qPochhammerInf_ne_zero_of_norm hq hy
    have hm0 := qPochhammer_self_ne_zero hq m
    convert h using 1
    · ext k
      simp only [hD]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      field_simp
      ring
    · rw [hsplit]
      field_simp
  have h1 := hDs.prod_fiberwise hk
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hDs).prod_fiberwise fun m ↦ hm m
  have hs2 : Summable fun m : ℕ ↦ (b; q)_m * b ^ m :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left E)
      fun m ↦ by rw [norm_mul, norm_pow]; gcongr; exact norm_qPochhammer_le b hq m
  rw [h2.unique ((hs2.hasSum).mul_left _)] at h1
  exact h1

/-! ### Andrews' Exercise 10 at `x = qⁿ` -/

/-- `F(a, t) = Σ_j (a; q)_j t^j`. -/
def pcF (q a t : ℂ) : ℂ := ∑' j : ℕ, (a; q)_j * t ^ j

lemma summable_pcF (hq : ‖q‖ < 1) (a : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun j : ℕ ↦ (a; q)_j * t ^ j :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left
    (Real.exp (‖a‖ / (1 - ‖q‖)))) fun m ↦ by
      rw [norm_mul, norm_pow]; gcongr; exact norm_qPochhammer_le a hq m

lemma pcF_eq1 (hq : ‖q‖ < 1) (a : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    (1 - t) * pcF q a t = 1 - a * t * pcF q a (t * q) := by
  have htq : ‖t * q‖ < 1 := norm_mul_lt_one ht hq.le
  have h0 := (summable_pcF hq a ht).hasSum
  have hs := (hasSum_nat_add_iff' 1).mpr h0
  have h1 := (h0.mul_left t).sub ((summable_pcF hq a htq).hasSum.mul_left (a * t))
  have e : (fun j : ℕ ↦ (a; q)_(j + 1) * t ^ (j + 1)) =
      fun j ↦ t * ((a; q)_j * t ^ j) - a * t * ((a; q)_j * (t * q) ^ j) := by
    ext j; rw [qPochhammer_succ']; ring
  rw [e] at hs
  have := hs.unique h1
  simp only [range_one, sum_singleton, qPochhammer_zero, pow_zero, mul_one] at this
  simp only [pcF]
  linear_combination this

lemma pcF_eq2 (hq : ‖q‖ < 1) (a : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    pcF q a t = 1 + (1 - a) * t * pcF q (a * q) t := by
  have h0 := (summable_pcF hq a ht).hasSum
  have hs := (hasSum_nat_add_iff' 1).mpr h0
  have h1 := (summable_pcF hq (a * q) ht).hasSum.mul_left ((1 - a) * t)
  have e : (fun j : ℕ ↦ (a; q)_(j + 1) * t ^ (j + 1)) =
      fun j ↦ (1 - a) * t * ((a * q; q)_j * t ^ j) := by
    ext j; rw [qPochhammer_succ]; ring
  rw [e] at hs
  have := hs.unique h1
  simp only [range_one, sum_singleton, qPochhammer_zero, pow_zero, mul_one] at this
  simp only [pcF]
  linear_combination this

/-- `H_n = Σ_m (q^{n+1}; q)_m q^{(n+1)m}`. -/
def pcH (q : ℂ) (n : ℕ) : ℂ := pcF q (q ^ (n + 1)) (q ^ (n + 1))

lemma pcH_rec (hq : ‖q‖ < 1) (n : ℕ) :
    pcH q n + q ^ (3 * n + 4) * pcH q (n + 1) = 1 + q ^ (n + 1) := by
  set b := q ^ (n + 1) with hb
  have hb1 : ‖b‖ < 1 := norm_pow_lt_one hq n
  have hbq : ‖b * q‖ < 1 := norm_mul_lt_one hb1 hq.le
  have e1 := pcF_eq1 hq b hb1
  have e2 := pcF_eq2 hq b hbq
  have hn1 : pcH q (n + 1) = pcF q (b * q) (b * q) := by
    simp only [pcH, hb, ← pow_succ]
  have hne : 1 - b ≠ 0 := by
    intro h0; rw [show b = 1 by linear_combination -h0, norm_one] at hb1; exact lt_irrefl _ hb1
  have h3 : q ^ (3 * n + 4) = b ^ 3 * q := by rw [hb, ← pow_mul, ← pow_succ]; ring_nf
  rw [hn1, h3]
  simp only [pcH, ← hb]
  apply mul_left_cancel₀ hne
  linear_combination e1 - b * b * e2

/-- Garvan's `γ_n = Σ_{t≥0} (−1)^t q^{n+3nt+3t(t−1)/2+4t}(1 + q^{n+1+t})`. -/
def pcGt (q : ℂ) (n t : ℕ) : ℂ :=
  (-1) ^ t * q ^ (n + 3 * n * t + 3 * t.choose 2 + 4 * t) * (1 + q ^ (n + 1 + t))

/-- `γ_n = Σ_t pcGt n t`. -/
def pcG (q : ℂ) (n : ℕ) : ℂ := ∑' t, pcGt q n t

lemma norm_pcGt_le (hq : ‖q‖ < 1) (n t : ℕ) : ‖pcGt q n t‖ ≤ 2 * ‖q‖ ^ t := by
  simp only [pcGt, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h1 : ‖q‖ ^ (n + 3 * n * t + 3 * t.choose 2 + 4 * t) ≤ ‖q‖ ^ t :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
  have h2 : ‖1 + q ^ (n + 1 + t)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (n := n + 1 + t) (norm_nonneg q) hq.le]
  calc ‖q‖ ^ (n + 3 * n * t + 3 * t.choose 2 + 4 * t) * ‖1 + q ^ (n + 1 + t)‖
      ≤ ‖q‖ ^ t * 2 := by gcongr
    _ = _ := by ring

lemma summable_pcGt (hq : ‖q‖ < 1) (n : ℕ) : Summable (pcGt q n) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
    (norm_pcGt_le hq n)

lemma pcG_rec (hq : ‖q‖ < 1) (n : ℕ) :
    pcG q n + q ^ (3 * n + 3) * pcG q (n + 1) = q ^ n * (1 + q ^ (n + 1)) := by
  have h0 := (summable_pcGt hq n).hasSum
  have hs := (hasSum_nat_add_iff' 1).mpr h0
  have h1 := (summable_pcGt hq (n + 1)).hasSum.mul_left (-q ^ (3 * n + 3))
  have e : (fun t ↦ pcGt q n (t + 1)) = fun t ↦ -q ^ (3 * n + 3) * pcGt q (n + 1) t := by
    ext t
    simp only [pcGt]
    rw [choose_two_succ']
    ring
  rw [e] at hs
  have := hs.unique h1
  rw [range_one, sum_singleton] at this
  have h00 : pcGt q n 0 = q ^ n * (1 + q ^ (n + 1)) := by simp [pcGt]
  simp only [pcG]
  linear_combination this + h00

/-- A bounded sequence with `‖d n‖ ≤ r‖d (n + 1)‖`, `0 ≤ r < 1`, vanishes. -/
lemma eq_zero_of_norm_le_mul {d : ℕ → ℂ} {B r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hB : ∀ n, ‖d n‖ ≤ B) (hd : ∀ n, ‖d n‖ ≤ r * ‖d (n + 1)‖) (n : ℕ) : d n = 0 := by
  have hk : ∀ k n, ‖d n‖ ≤ r ^ k * B := by
    intro k
    induction k with
    | zero => intro n; simpa using hB n
    | succ k ih =>
      intro n
      calc ‖d n‖ ≤ r * ‖d (n + 1)‖ := hd n
        _ ≤ r * (r ^ k * B) := by gcongr; exact ih (n + 1)
        _ = r ^ (k + 1) * B := by ring
  have ht : Tendsto (fun k ↦ r ^ k * B) atTop (𝓝 (0 * B)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const B
  rw [zero_mul] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht fun k ↦ hk k n)

/-- **Andrews' Exercise 10 at `x = qⁿ`**: `qⁿH_n = γ_n`. -/
theorem pcH_eq (hq : ‖q‖ < 1) (n : ℕ) : q ^ n * pcH q n = pcG q n := by
  set d : ℕ → ℂ := fun n ↦ q ^ n * pcH q n - pcG q n with hd
  set E := Real.exp (1 / (1 - ‖q‖))
  have hq1 : 0 < 1 - ‖q‖ := by linarith
  have hH : ∀ n, ‖pcH q n‖ ≤ E * (1 - ‖q‖)⁻¹ := by
    intro n
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left E)
      fun j ↦ ?_
    have hb := norm_pow_lt_one hq n
    rw [norm_mul, norm_pow]
    gcongr
    · refine (norm_qPochhammer_le _ hq j).trans (Real.exp_le_exp.mpr ?_)
      gcongr
    · rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
  have hG : ∀ n, ‖pcG q n‖ ≤ 2 * (1 - ‖q‖)⁻¹ := fun n ↦
    tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
      (norm_pcGt_le hq n)
  have hB : ∀ n, ‖d n‖ ≤ E * (1 - ‖q‖)⁻¹ + 2 * (1 - ‖q‖)⁻¹ := by
    intro n
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hG n))
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans
      (hH n)
  have hrec : ∀ n, d n = -q ^ (3 * n + 3) * d (n + 1) := by
    intro n
    have h1 := pcH_rec hq n
    have h2 := pcG_rec hq n
    simp only [hd]
    linear_combination q ^ n * h1 - h2
  have hle : ∀ n, ‖d n‖ ≤ ‖q‖ * ‖d (n + 1)‖ := by
    intro n
    rw [hrec n, norm_mul, norm_neg, norm_pow]
    gcongr
    exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
  have := eq_zero_of_norm_le_mul (norm_nonneg q) hq hB hle n
  simp only [hd] at this
  linear_combination this

/-! ### Garvan's conjugate Bailey pair -/

/-- **Garvan's conjugate Bailey pair** relative to `a = q`, `δ_n = qⁿ(q; q)_n`:
`Σ_k δ_{r+k}/((q; q)_k (q²; q)_{2r+k}) = (1 − q)γ_r/(q; q)_∞`. -/
theorem hasSum_conj (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    HasSum (fun k ↦ q ^ (r + k) * (q; q)_(r + k) * bInv (q; q)_k * bInv (q * q; q)_(2 * r + k))
      ((1 - q) * ((q; q)_∞)⁻¹ * pcG q r) := by
  set b := q ^ (r + 1) with hb
  have hb1 : ‖b‖ < 1 := norm_pow_lt_one hq r
  have hQ := qPochhammerInf_self_ne_zero hq
  set K := (1 - q) * ((q; q)_∞)⁻¹ * q ^ r * (q; q)_r
  have h := (hasSum_heine hq0 hq hb1).mul_left K
  have hsplit : (q; q)_∞ = (q; q)_r * (b; q)_∞ := by
    rw [qPochhammerInf_eq_qPochhammer_mul q hq r, hb, pow_succ']
  have hval : K * ((b; q)_∞ * ((q; q)_∞)⁻¹ * ∑' m, (b; q)_m * b ^ m) =
      (1 - q) * ((q; q)_∞)⁻¹ * pcG q r := by
    rw [← pcH_eq hq r]
    simp only [K, pcH, pcF, ← hb]
    have hr0 := qPochhammer_self_ne_zero hq r
    rw [hsplit] at hQ ⊢
    field_simp
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  have hk0 := qPochhammer_self_ne_zero hq k
  have hn0 := qPochhammer_self_ne_zero hq (2 * r + k + 1)
  have hqq : (q; q)_(2 * r + k + 1) = (1 - q) * (q * q; q)_(2 * r + k) := qPochhammer_succ
  have hqq0 : (q * q; q)_(2 * r + k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hqq; exact hn0 hqq
  have hinf : (q; q)_∞ = (q; q)_(2 * r + k + 1) * (b * b * q ^ k; q)_∞ := by
    rw [qPochhammerInf_eq_qPochhammer_mul q hq (2 * r + k + 1), hb]; ring_nf
  have hadd : (q; q)_(r + k) = (q; q)_r * (b; q)_k := by
    rw [qPochhammer_add', hb, pow_succ']
  rw [PentagonalQBinomial.binv_eq hk0, PentagonalQBinomial.binv_eq hqq0, hadd]
  have hY : (b * b * q ^ k; q)_∞ ≠ 0 := by
    refine qPochhammerInf_ne_zero_of_norm hq ?_
    rw [show b * b * q ^ k = q ^ ((2 * r + k + 1) + 1) by rw [hb]; ring]
    exact norm_pow_lt_one hq _
  have h1q : (1 : ℂ) - q ≠ 0 := by
    intro h0
    have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h0, norm_one]
    linarith
  simp only [K]
  rw [hinf, hqq]
  set X := (q * q; q)_(2 * r + k)
  set Y := (b * b * q ^ k; q)_∞
  field_simp
  ring

/-! ### Bailey's transform -/

/-- **Bailey's transform**: for a Bailey pair `(α, β)` relative to `a` and
`γ_r = Σ_k δ_{r+k}/((q; q)_k (aq; q)_{2r+k})`, if the double series converges (unconditionally)
to `S`, then `Σ α_r γ_r = S = Σ β_n δ_n`. -/
theorem hasSum_bailey_transform {a q : ℂ} {α β δ γ : ℕ → ℂ} {S : ℂ}
    (h : Bailey.IsBaileyPair a q α β)
    (hS : HasSum (fun p : ℕ × ℕ ↦
      α p.1 * (δ (p.1 + p.2) * bInv (q; q)_p.2 * bInv (a * q; q)_(2 * p.1 + p.2))) S)
    (hγ : ∀ r, HasSum (fun k ↦ δ (r + k) * bInv (q; q)_k * bInv (a * q; q)_(2 * r + k)) (γ r)) :
    HasSum (fun r ↦ α r * γ r) S ∧ HasSum (fun n ↦ β n * δ n) S := by
  refine ⟨hS.prod_fiberwise fun r ↦ (hγ r).mul_left (α r), ?_⟩
  set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have h1 := (e.hasSum_iff).mpr hS
  refine h1.sigma fun n ↦ ?_
  have key : β n * δ n = ∑ c : ↥(antidiagonal n), α c.1.1 * (δ (c.1.1 + c.1.2) *
      bInv (q; q)_c.1.2 * bInv (a * q; q)_(2 * c.1.1 + c.1.2)) := by
    rw [Finset.sum_coe_sort (antidiagonal n) (fun x : ℕ × ℕ ↦
        α x.1 * (δ (x.1 + x.2) * bInv (q; q)_x.2 * bInv (a * q; q)_(2 * x.1 + x.2))),
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, h n, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    dsimp only
    rw [show k + (n - k) = n by omega, show 2 * k + (n - k) = n + k by omega]
    ring
  rw [key]
  exact hasSum_fintype _

end QSeries.Analytic.PentConj
