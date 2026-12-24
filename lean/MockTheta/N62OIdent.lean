module

public import MockTheta.N21Z
public import QSeries.Analytic.InvQPochhammerPF
public import QSeries.AppellLerch.InvJTheta
public import QSeries.AppellLerch.PsiProduct
import Mathlib.Tactic

/-!
# Identities (V) and (VI) of addendum v4 §1

For `0 < ‖q‖ < 1`, with `W(q) = 𝒲(1; q)`, `W₃(q) = 𝒲(q²; q)` (`N21.n21_W`), `F_a`, `F_b`
(`N21.n21_Fa`, `N21.n21_Fb`), `ψ(q) = Σ q^{n(n+1)/2}` and
`P_±(q) = Σ_k q^{2k²±k}/(q²; q²)_k`:

* `n62_o_identV` (V): `W(q) + F_a(q) = ψ(q)·P₊(q)`;
* `n62_o_identVI` (VI): `q·W₃(q) + F_b(q) = ψ(q)·P₋(q)`.

Proof (`Q = q²`, `D(j) = (q^{2j+1}; Q)_∞` for `j ∈ ℤ`, `n62_o_D`): with
`c(j) = (−1)^j q^{j(j+1)}`, the bilateral series `Σ_{j∈ℤ} c(j)(q; Q)_∞/D(j)` has non-negative
part `W(q)` and negative part `F_a(q)` (`n62_o_term_nat`, `n62_o_term_neg`); for (VI) the same
holds with `c₃(j) = (−1)^j q^{j(j+3)}`, after multiplication by `q`. The partial fractions of
`1/D(j)` (`QSeries.Analytic.hasSum_inv_qPochhammerInf_pf`) and a swap of the absolutely
convergent double sum (`n62_o_bilateral`) reduce everything to the inner sums
`S(k) = Σ_j c(j)/(1 − q^{2(j+k)+1})`, which satisfy `S(k+1) = −q^{2k+1}S(k)`
(`n62_o_S_succ`, using `Σ_j c(j) = 0`), `S(0) = (Q; Q)_∞²/(q; Q)_∞²` (the partial fractions of
`1/j(q; q²)`, `QSeries.AppellLerch.hasSum_inv_jTheta`), and `S₃(k) = q^{−2k−1}S(k)`
(`n62_o_S3`). Gauss's `ψ(q) = (q²; q²)_∞/(q; q²)_∞` concludes.
-/

@[expose] public section

open QSeries.Analytic QSeries.AppellLerch QSeries.Identities MockTheta.N21
open scoped QTheory

noncomputable section

namespace MockTheta.N62

variable {q : ℂ}

/-- `‖1 − q^{2m+1}‖ ≥ 1 − ‖q‖` for every `m ∈ ℤ`. -/
lemma n62_o_norm_one_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    1 - ‖q‖ ≤ ‖1 - q ^ (2 * m + 1)‖ := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    have e : q ^ (2 * (m : ℤ) + 1) = q ^ (2 * m + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [e]
    have h1 : ‖q ^ (2 * m + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one hr.le hq.le (by omega)
    have := norm_sub_norm_le (1 : ℂ) (q ^ (2 * m + 1))
    rw [norm_one] at this
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n + 1) := ⟨(-m - 1).toNat, by omega⟩
    have e : q ^ (2 * (-((n : ℤ) + 1)) + 1) = (q ^ (2 * n + 1))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1
    rw [e]
    have ht : 0 < ‖q‖ ^ (2 * n + 1) := pow_pos hr _
    have h1 : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ := pow_le_of_le_one hr.le hq.le (by omega)
    have h2 : ‖q‖⁻¹ ≤ (‖q‖ ^ (2 * n + 1))⁻¹ := inv_anti₀ ht h1
    have h3 : 1 - ‖q‖ ≤ ‖q‖⁻¹ - 1 := by
      have : ‖q‖⁻¹ * ‖q‖ = 1 := inv_mul_cancel₀ hr.ne'
      nlinarith [sq_nonneg (1 - ‖q‖), inv_pos.mpr hr]
    have := norm_sub_norm_le ((q ^ (2 * n + 1))⁻¹) (1 : ℂ)
    rw [norm_one, norm_sub_rev, norm_inv, norm_pow] at this
    linarith

lemma n62_o_one_sub_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) : 1 - q ^ (2 * m + 1) ≠ 0 := by
  intro h
  have := n62_o_norm_one_sub hq0 hq m
  rw [h, norm_zero] at this
  linarith

lemma n62_o_mul_pow (hq0 : q ≠ 0) (j : ℤ) (k : ℕ) :
    q ^ (2 * j + 1) * (q ^ 2) ^ k = q ^ (2 * (j + k) + 1) := by
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq0]; congr 1; push_cast; ring

/-- `D(j) = (q^{2j+1}; q²)_∞`. -/
def n62_o_D (q : ℂ) (j : ℤ) : ℂ := (q ^ (2 * j + 1); q ^ 2)_∞

lemma n62_o_D_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℤ) : n62_o_D q j ≠ 0 :=
  qPochhammerInf_ne_zero _ (QSeries.Analytic.norm_sq_lt_one hq) fun k h ↦ by
    rw [n62_o_mul_pow hq0] at h
    exact n62_o_one_sub_ne hq0 hq (j + k) (by rw [h, sub_self])

lemma n62_o_D_nat (hq : ‖q‖ < 1) (n : ℕ) :
    (q; q ^ 2)_∞ = (q; q ^ 2)_n * n62_o_D q n := by
  rw [qPochhammerInf_eq_qPochhammer_mul q (QSeries.Analytic.norm_sq_lt_one hq) n, n62_o_D]
  congr 2
  rw [← pow_mul, ← pow_succ', ← zpow_natCast]; push_cast; ring_nf

lemma n62_o_D_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℤ) :
    n62_o_D q (j - 1) = (1 - q ^ (2 * (j - 1) + 1)) * n62_o_D q j := by
  have e := n62_o_mul_pow hq0 (j - 1) 1
  rw [pow_one] at e
  rw [n62_o_D, qPochhammerInf_eq_one_sub_mul _ (QSeries.Analytic.norm_sq_lt_one hq), e, n62_o_D]
  congr 3
  push_cast; ring

lemma n62_o_D_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    n62_o_D q (-(n + 1)) * q ^ ((n + 1) ^ 2) =
      (-1) ^ (n + 1) * (q; q ^ 2)_(n + 1) * (q; q ^ 2)_∞ := by
  have h0 : n62_o_D q 0 = (q; q ^ 2)_∞ := by simp [n62_o_D]
  induction n with
  | zero =>
    have := n62_o_D_sub hq0 hq 0
    simp only [zero_sub, h0] at this
    rw [show -((0 : ℕ) + 1 : ℤ) = -1 by simp, this]
    rw [qPochhammer, Finset.prod_range_one, pow_zero, mul_one]
    have e : q ^ (2 * (-1 : ℤ) + 1) = q⁻¹ := by norm_num
    rw [e]; field_simp; ring
  | succ n ih =>
    have := n62_o_D_sub hq0 hq (-(n + 1))
    rw [show (-((n : ℤ) + 1) - 1) = -(((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at this
    rw [this]
    have e : q ^ (2 * -(((n + 1 : ℕ) : ℤ) + 1) + 1) = (q ^ (2 * n + 3))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]; congr 1
    rw [e, qPochhammer, Finset.prod_range_succ, ← qPochhammer]
    have hy : q ^ (2 * n + 3) ≠ 0 := pow_ne_zero _ hq0
    have e2 : q ^ ((n + 1 + 1) ^ 2) = q ^ ((n + 1) ^ 2) * q ^ (2 * n + 3) := by
      rw [← pow_add]; congr 1; ring
    have e3 : q * (q ^ 2) ^ (n + 1) = q ^ (2 * n + 3) := by
      rw [← pow_mul, ← pow_succ']; congr 1
    rw [e2, e3]
    field_simp
    linear_combination (q ^ (2 * n + 3) - 1) * ih

/-- The partial fractions of `1/D(j)`. -/
lemma n62_o_pf (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℤ) :
    HasSum (fun k : ℕ ↦ eulerCoeff (q ^ 2) k * (q ^ 2) ^ k / (1 - q ^ (2 * (j + k) + 1)))
      ((q ^ 2; q ^ 2)_∞ / n62_o_D q j) := by
  have h := hasSum_inv_qPochhammerInf_pf (pow_ne_zero 2 hq0)
    (QSeries.Analytic.norm_sq_lt_one hq) (w := q ^ (2 * j + 1)) fun k h ↦ by
      rw [n62_o_mul_pow hq0] at h
      exact n62_o_one_sub_ne hq0 hq (j + k) (by rw [h, sub_self])
  refine h.congr_fun fun k ↦ ?_
  rw [pfTerm, n62_o_mul_pow hq0]

lemma n62_o_term_nat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c : ℂ) (n : ℕ) :
    c * (q; q ^ 2)_∞ / n62_o_D q n = c * (q; q ^ 2)_n := by
  rw [n62_o_D_nat hq n, mul_div_assoc, mul_div_assoc, div_self (n62_o_D_ne hq0 hq n), mul_one]

lemma n62_o_term_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c : ℂ) (n : ℕ) :
    c * (q; q ^ 2)_∞ / n62_o_D q (-(n + 1)) =
      c * q ^ ((n + 1) ^ 2) * (-1) ^ (n + 1) / (q; q ^ 2)_(n + 1) := by
  have h := n62_o_D_neg hq0 hq n
  have h1 := n62_o_D_ne hq0 hq (-(n + 1))
  have h2 := qPochhammer_self_sq_ne_zero hq (n + 1)
  have h3 := qPochhammerInf_self_sq_ne_zero hq
  have hs : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [div_eq_div_iff h1 h2]
  linear_combination (-c * (-1) ^ (n + 1)) * h + (-c * (q; q ^ 2)_∞ * (q; q ^ 2)_(n + 1)) * hs

/-- The inner sums `S_c(k) = Σ_{j∈ℤ} c(j)/(1 − q^{2(j+k)+1})`. -/
def n62_o_S (q : ℂ) (c : ℤ → ℂ) (k : ℤ) : ℂ := ∑' j : ℤ, c j / (1 - q ^ (2 * (j + k) + 1))

lemma n62_o_summable_div (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {c : ℤ → ℂ}
    (hc : Summable fun j ↦ ‖c j‖) (k : ℤ) :
    Summable fun j : ℤ ↦ c j / (1 - q ^ (2 * (j + k) + 1)) := by
  have hr : 0 < 1 - ‖q‖ := by linarith
  refine (hc.div_const (1 - ‖q‖)).of_norm_bounded fun j ↦ ?_
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hr (n62_o_norm_one_sub hq0 hq _)

/-- `Σ_j c(j)·(q; q²)_∞/D(j) = ((q; q²)_∞/(q²; q²)_∞)·Σ_k e_k·q^{2k}·S_c(k)`. -/
lemma n62_o_bilateral (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {c : ℤ → ℂ}
    (hc : Summable fun j ↦ ‖c j‖) :
    Summable (fun j ↦ c j * (q; q ^ 2)_∞ / n62_o_D q j) ∧
    ∑' j : ℤ, c j * (q; q ^ 2)_∞ / n62_o_D q j =
      (q; q ^ 2)_∞ / (q ^ 2; q ^ 2)_∞ *
        ∑' k : ℕ, eulerCoeff (q ^ 2) k * (q ^ 2) ^ k * n62_o_S q c k := by
  set g : ℤ × ℕ → ℂ := fun x ↦ c x.1 * (eulerCoeff (q ^ 2) x.2 * (q ^ 2) ^ x.2 /
    (1 - q ^ (2 * (x.1 + x.2) + 1))) with hg
  have hr : 0 < 1 - ‖q‖ := by linarith
  have hQ := QSeries.Analytic.norm_sq_lt_one hq
  have hgs : Summable g := by
    have := Summable.mul_of_nonneg hc
      ((summable_norm_eulerCoeff_mul_pow (pow_ne_zero 2 hq0) hQ (q ^ 2)).div_const (1 - ‖q‖))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ div_nonneg (norm_nonneg _) hr.le)
    refine this.of_norm_bounded fun x ↦ ?_
    rw [hg]
    dsimp only
    rw [norm_mul, norm_div]
    gcongr
    exact n62_o_norm_one_sub hq0 hq _
  have hE : (q ^ 2; q ^ 2)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hQ
  have hrow : ∀ j : ℤ, c j * (q; q ^ 2)_∞ / n62_o_D q j =
      (q; q ^ 2)_∞ / (q ^ 2; q ^ 2)_∞ * ∑' k : ℕ, g (j, k) := by
    intro j
    rw [hg]
    dsimp only
    rw [tsum_mul_left, (n62_o_pf hq0 hq j).tsum_eq]
    field_simp
  refine ⟨?_, ?_⟩
  · simp_rw [hrow]
    exact hgs.prod.mul_left _
  · simp_rw [hrow]
    rw [tsum_mul_left, ← hgs.tsum_comm (f := fun j k ↦ g (j, k))]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [n62_o_S, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [hg]
    ring

/-- `c(j) = (−1)^j q^{j(j+1)}`. -/
def n62_o_c (q : ℂ) (j : ℤ) : ℂ := (-1) ^ j * q ^ (j * (j + 1))

/-- `c₃(j) = (−1)^j q^{j(j+3)}`. -/
def n62_o_c3 (q : ℂ) (j : ℤ) : ℂ := (-1) ^ j * q ^ (j * (j + 3))

lemma n62_o_negone_neg (n : ℕ) : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = (-1) ^ (n + 1) := by
  rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow, inv_neg, inv_one]

lemma n62_o_c_nat (n : ℕ) : n62_o_c q n = (-1) ^ n * q ^ (n ^ 2 + n) := by
  rw [n62_o_c, zpow_natCast, show (n : ℤ) * (n + 1) = ((n ^ 2 + n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

lemma n62_o_c_neg (n : ℕ) : n62_o_c q (-(n + 1)) = (-1) ^ (n + 1) * q ^ (n ^ 2 + n) := by
  rw [n62_o_c, show (-((n : ℤ) + 1)) * (-(n + 1) + 1) = ((n ^ 2 + n : ℕ) : ℤ) by
    push_cast; ring, zpow_natCast, n62_o_negone_neg]

lemma n62_o_summable_c (hq : ‖q‖ < 1) : Summable fun j ↦ ‖n62_o_c q j‖ := by
  have hr0 := norm_nonneg q
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine (summable_geometric_of_lt_one hr0 hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    rw [n62_o_c_nat, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one hr0 hq.le (by nlinarith)
  · refine (summable_geometric_of_lt_one hr0 hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    rw [n62_o_c_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one hr0 hq.le (by nlinarith)

lemma n62_o_c_reflect (j : ℤ) : n62_o_c q (-j - 1) = -n62_o_c q j := by
  have hs : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_zpow]; norm_num
  have hi : ((-1 : ℂ) ^ j)⁻¹ = (-1) ^ j := inv_eq_of_mul_eq_one_right hs
  rw [n62_o_c, n62_o_c, show (-j - 1) * (-j - 1 + 1) = j * (j + 1) by ring,
    show -j - 1 = -(j + 1) by ring, zpow_neg, zpow_add_one₀ (by norm_num), mul_inv, hi]
  norm_num

lemma n62_o_tsum_c : ∑' j : ℤ, n62_o_c q j = 0 := by
  have e := ((Equiv.neg ℤ).trans (Equiv.subRight 1)).tsum_eq (n62_o_c q)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, n62_o_c_reflect,
    tsum_neg] at e
  linear_combination (-1 / 2 : ℂ) * e

lemma n62_o_S_succ (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    n62_o_S q (n62_o_c q) (k + 1) = -q ^ (2 * k + 1) * n62_o_S q (n62_o_c q) k := by
  have hc := n62_o_summable_c hq
  have e := (Equiv.subRight (1 : ℤ)).tsum_eq
    (fun j ↦ n62_o_c q j / (1 - q ^ (2 * (j + (k + 1)) + 1)))
  have pt : ∀ i : ℤ, n62_o_c q (i - 1) / (1 - q ^ (2 * ((i - 1) + (k + 1)) + 1)) =
      -q ^ (2 * k + 1) * (n62_o_c q i / (1 - q ^ (2 * (i + k) + 1))) + n62_o_c q (i - 1) := by
    intro i
    rw [show 2 * ((i - 1) + (k + 1)) + 1 = 2 * (i + k) + 1 by ring]
    have hx := n62_o_one_sub_ne hq0 hq (i + k)
    have hqq : q ^ ((i - 1) * (i - 1 + 1)) * q ^ (2 * (i + k) + 1) =
        q ^ (i * (i + 1)) * q ^ (2 * k + 1) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have key : n62_o_c q (i - 1) * q ^ (2 * (i + k) + 1) = -(q ^ (2 * k + 1) * n62_o_c q i) := by
      rw [n62_o_c, n62_o_c, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_assoc, hqq]
      norm_num
      ring
    field_simp
    linear_combination key
  rw [n62_o_S, ← e]
  simp only [Equiv.subRight_apply, pt]
  have hsh : Summable fun i : ℤ ↦ n62_o_c q (i - 1) :=
    hc.of_norm.comp_injective (sub_left_injective (b := 1))
  have hsh2 : ∑' i : ℤ, n62_o_c q (i - 1) = ∑' i : ℤ, n62_o_c q i :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (n62_o_c q)
  rw [((n62_o_summable_div hq0 hq hc k).mul_left _).tsum_add hsh, tsum_mul_left,
    hsh2, n62_o_tsum_c, add_zero, n62_o_S]

lemma n62_o_c3_eq (hq0 : q ≠ 0) (j : ℤ) :
    n62_o_c3 q j = -(q ^ (-2 : ℤ)) * n62_o_c q (j + 1) := by
  have h : q ^ (-2 : ℤ) * q ^ ((j + 1) * (j + 1 + 1)) = q ^ (j * (j + 3)) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  rw [n62_o_c3, n62_o_c, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), ← h]
  ring

lemma n62_o_summable_c3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : Summable fun j ↦ ‖n62_o_c3 q j‖ := by
  have h := ((n62_o_summable_c hq).comp_injective (add_left_injective (1 : ℤ))).mul_left
    ‖q ^ (-2 : ℤ)‖
  refine h.congr fun j ↦ ?_
  rw [n62_o_c3_eq hq0, norm_mul, norm_neg]
  rfl

lemma n62_o_S3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    n62_o_S q (n62_o_c3 q) k = q ^ (-(2 * k + 1)) * n62_o_S q (n62_o_c q) k := by
  have hc := n62_o_summable_c hq
  have pt : ∀ j : ℤ, n62_o_c3 q j / (1 - q ^ (2 * (j + k) + 1)) =
      q ^ (-(2 * k + 1)) * (n62_o_c q j / (1 - q ^ (2 * (j + k) + 1))) -
        q ^ (-(2 * k + 1)) * n62_o_c q j := by
    intro j
    have hx := n62_o_one_sub_ne hq0 hq (j + k)
    have h3 : q ^ (j * (j + 3)) =
        q ^ (-(2 * k + 1)) * q ^ (j * (j + 1)) * q ^ (2 * (j + k) + 1) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    have key : n62_o_c3 q j =
        q ^ (-(2 * k + 1)) * n62_o_c q j * q ^ (2 * (j + k) + 1) := by
      rw [n62_o_c3, n62_o_c, h3]; ring
    field_simp
    linear_combination key
  rw [n62_o_S]
  simp only [pt]
  rw [((n62_o_summable_div hq0 hq hc k).mul_left _).tsum_sub (hc.of_norm.mul_left _),
    tsum_mul_left, tsum_mul_left, n62_o_tsum_c, mul_zero, sub_zero, n62_o_S]

lemma n62_o_sq_zpow (m : ℤ) : (q ^ 2) ^ m = q ^ (2 * m) := by
  rw [zpow_mul]; norm_cast

lemma n62_o_S_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n62_o_S q (n62_o_c q) 0 = (q ^ 2; q ^ 2)_∞ ^ 2 / (q; q ^ 2)_∞ ^ 2 := by
  have hQ := QSeries.Analytic.norm_sq_lt_one hq
  have hxq : ∀ k : ℤ, q ≠ (q ^ 2) ^ k := by
    intro k h
    apply n62_o_one_sub_ne hq0 hq (-k)
    rw [zpow_add_one₀ hq0, ← n62_o_sq_zpow, zpow_neg, ← h, inv_mul_cancel₀ hq0, sub_self]
  have h := hasSum_inv_jTheta (pow_ne_zero 2 hq0) hQ hq0 hxq
  have hE : (q ^ 2; q ^ 2)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hQ
  have hP := qPochhammerInf_self_sq_ne_zero hq
  have hj : jTheta (q ^ 2) q = (q; q ^ 2)_∞ * (q; q ^ 2)_∞ * (q ^ 2; q ^ 2)_∞ := by
    rw [jTheta, pow_two, mul_div_cancel_right₀ _ hq0]
  rw [hj] at h
  have hv : (q ^ 2; q ^ 2)_∞ ^ 2 / (q; q ^ 2)_∞ ^ 2 =
      (q ^ 2; q ^ 2)_∞ ^ 3 / ((q; q ^ 2)_∞ * (q; q ^ 2)_∞ * (q ^ 2; q ^ 2)_∞) := by
    field_simp
  rw [n62_o_S, hv, ← h.tsum_eq]
  congr 1
  ext r
  have e1 : (q ^ 2) ^ zTri r = q ^ (r * (r + 1)) := by
    rw [n62_o_sq_zpow, zTri, Int.mul_ediv_cancel' (even_iff_two_dvd.mp
      (Int.even_mul_succ_self r))]
  have e2 : q * (q ^ 2) ^ r = q ^ (2 * (r + 0) + 1) := by
    rw [n62_o_sq_zpow, ← zpow_one_add₀ hq0]; congr 1; ring
  rw [n62_o_c, e1, e2]

lemma n62_o_S_nat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    n62_o_S q (n62_o_c q) n = (-1) ^ n * q ^ (n ^ 2) * n62_o_S q (n62_o_c q) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, n62_o_S_succ hq0 hq, ih,
      show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add]
    ring

lemma n62_o_choose (k : ℕ) : 2 * k.choose 2 + 2 * k + k ^ 2 = 2 * k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

lemma n62_o_coef (k : ℕ) :
    eulerCoeff (q ^ 2) k * (q ^ 2) ^ k * ((-1) ^ k * q ^ (k ^ 2)) =
      q ^ (2 * k ^ 2 + k) / (q ^ 2; q ^ 2)_k := by
  have hs : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [eulerCoeff]
  calc _ = ((-1 : ℂ) ^ k) ^ 2 * q ^ (2 * k.choose 2 + 2 * k + k ^ 2) / (q ^ 2; q ^ 2)_k := by
        rw [pow_add, pow_add, pow_mul, pow_mul]; ring
    _ = _ := by rw [hs, one_mul, n62_o_choose]

/-- ψ(q) = Σ_{n≥0} q^{n(n+1)/2}. -/
def n62_o_psi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)

/-- P₊(q) = Σ_k q^{2k²+k}/(q²; q²)_k. -/
def n62_o_Pp (q : ℂ) : ℂ := ∑' k : ℕ, q ^ (2 * k ^ 2 + k) / (q ^ 2; q ^ 2)_k

/-- P₋(q) = Σ_k q^{2k²−k}/(q²; q²)_k. -/
def n62_o_Pm (q : ℂ) : ℂ := ∑' k : ℕ, q ^ (2 * k ^ 2 - k) / (q ^ 2; q ^ 2)_k

lemma n62_o_psi_eq (hq : ‖q‖ < 1) : n62_o_psi q = (q ^ 2; q ^ 2)_∞ / (q; q ^ 2)_∞ :=
  tsum_psi_eq_qPochhammerInf_div two_ne_zero hq

lemma n62_o_neg_inj : Function.Injective fun n : ℕ ↦ -((n : ℤ) + 1) :=
  fun a b h ↦ by simpa using h

lemma n62_o_alg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) :
    b / a * (a ^ 2 / b ^ 2 * c) = a / b * c := by
  field_simp

/-- Identity (V): `W(q) + F_a(q) = ψ(q)·P₊(q)`. -/
theorem n62_o_identV {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n21_W q 1 + n21_Fa q = n62_o_psi q * n62_o_Pp q := by
  obtain ⟨hs, he⟩ := n62_o_bilateral hq0 hq (n62_o_summable_c hq)
  have hs1 : Summable fun n : ℕ ↦ n62_o_c q n * (q; q ^ 2)_∞ / n62_o_D q n :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ ↦
      n62_o_c q (-(n + 1)) * (q; q ^ 2)_∞ / n62_o_D q (-(n + 1)) :=
    hs.comp_injective n62_o_neg_inj
  rw [tsum_of_nat_of_neg_add_one hs1 hs2] at he
  clear hs hs1 hs2
  have hW : n21_W q 1 = ∑' n : ℕ, n62_o_c q n * (q; q ^ 2)_∞ / n62_o_D q n := by
    rw [n21_W]
    refine tsum_congr fun n ↦ ?_
    rw [n62_o_term_nat hq0 hq, n62_o_c_nat]
  have hF : n21_Fa q =
      ∑' n : ℕ, n62_o_c q (-(n + 1)) * (q; q ^ 2)_∞ / n62_o_D q (-(n + 1)) := by
    rw [n21_Fa]
    refine tsum_congr fun n ↦ ?_
    rw [n62_o_term_neg hq0 hq, n62_o_c_neg,
      div_left_inj₀ (qPochhammer_self_sq_ne_zero hq (n + 1)),
      show 2 * n ^ 2 + 3 * n + 1 = (n ^ 2 + n) + (n + 1) ^ 2 by ring, pow_add]
    have hs : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    linear_combination (-(q ^ (n ^ 2 + n) * q ^ ((n + 1) ^ 2))) * hs
  have hR : ∑' k : ℕ, eulerCoeff (q ^ 2) k * (q ^ 2) ^ k * n62_o_S q (n62_o_c q) k =
      (q ^ 2; q ^ 2)_∞ ^ 2 / (q; q ^ 2)_∞ ^ 2 * n62_o_Pp q := by
    rw [n62_o_Pp, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [n62_o_S_nat hq0 hq, n62_o_S_zero hq0 hq, ← n62_o_coef]
    ring
  have hE := QSeries.Analytic.qPochhammerInf_self_ne_zero (QSeries.Analytic.norm_sq_lt_one hq)
  have hP := qPochhammerInf_self_sq_ne_zero hq
  rw [hW, hF, he, hR, n62_o_psi_eq hq]
  exact n62_o_alg hE hP _

lemma n62_o_c3_nat (n : ℕ) : n62_o_c3 q n = (-1) ^ n * q ^ (n ^ 2 + 3 * n) := by
  rw [n62_o_c3, zpow_natCast,
    show (n : ℤ) * (n + 3) = ((n ^ 2 + 3 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

lemma n62_o_c3_neg (hq0 : q ≠ 0) (n : ℕ) :
    q * n62_o_c3 q (-(n + 1)) * q ^ ((n + 1) ^ 2) = (-1) ^ (n + 1) * q ^ (2 * n ^ 2 + n) := by
  have h : q * q ^ ((-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 3)) * q ^ ((n + 1) ^ 2) =
      q ^ (2 * n ^ 2 + n) := by
    rw [(zpow_natCast q ((n + 1) ^ 2)).symm, (zpow_natCast q (2 * n ^ 2 + n)).symm,
      ← zpow_one_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    push_cast; ring
  rw [n62_o_c3, n62_o_negone_neg, ← h]
  ring

lemma n62_o_coef3 (hq0 : q ≠ 0) (k : ℕ) :
    q * q ^ (-(2 * (k : ℤ) + 1)) * (q ^ (2 * k ^ 2 + k) / (q ^ 2; q ^ 2)_k) =
      q ^ (2 * k ^ 2 - k) / (q ^ 2; q ^ 2)_k := by
  have h1 : q ^ (2 * k ^ 2 + k) = q ^ (2 * k ^ 2 - k) * q ^ (2 * k) := by
    rw [← pow_add]
    congr 1
    have : k ≤ 2 * k ^ 2 := by nlinarith
    omega
  have h2 : q ^ (-(2 * (k : ℤ) + 1)) = (q * q ^ (2 * k))⁻¹ := by
    rw [← pow_succ', zpow_neg, ← zpow_natCast]
    push_cast; ring_nf
  have h3 : q * q ^ (2 * k) ≠ 0 := mul_ne_zero hq0 (pow_ne_zero _ hq0)
  rw [h1, h2]
  field_simp

/-- Identity (VI): `q·W₃(q) + F_b(q) = ψ(q)·P₋(q)`. -/
theorem n62_o_identVI {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q * n21_W q (q ^ 2) + n21_Fb q = n62_o_psi q * n62_o_Pm q := by
  obtain ⟨hs, he⟩ := n62_o_bilateral hq0 hq (n62_o_summable_c3 hq0 hq)
  have hs1 : Summable fun n : ℕ ↦ n62_o_c3 q n * (q; q ^ 2)_∞ / n62_o_D q n :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ ↦
      n62_o_c3 q (-(n + 1)) * (q; q ^ 2)_∞ / n62_o_D q (-(n + 1)) :=
    hs.comp_injective n62_o_neg_inj
  rw [tsum_of_nat_of_neg_add_one hs1 hs2] at he
  clear hs hs1 hs2
  have hW : n21_W q (q ^ 2) = ∑' n : ℕ, n62_o_c3 q n * (q; q ^ 2)_∞ / n62_o_D q n := by
    rw [n21_W]
    refine tsum_congr fun n ↦ ?_
    rw [n62_o_term_nat hq0 hq, n62_o_c3_nat, neg_pow, ← pow_mul,
      show n ^ 2 + 3 * n = 2 * n + (n ^ 2 + n) by ring, pow_add]
    ring
  have hF : n21_Fb q =
      q * ∑' n : ℕ, n62_o_c3 q (-(n + 1)) * (q; q ^ 2)_∞ / n62_o_D q (-(n + 1)) := by
    rw [n21_Fb, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hc := n62_o_c3_neg hq0 (q := q) n
    have hs : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    rw [n62_o_term_neg hq0 hq, mul_div_assoc',
      div_left_inj₀ (qPochhammer_self_sq_ne_zero hq (n + 1))]
    linear_combination (-(q ^ (2 * n ^ 2 + n))) * hs - (-1) ^ (n + 1) * hc
  have hR : q * ∑' k : ℕ, eulerCoeff (q ^ 2) k * (q ^ 2) ^ k * n62_o_S q (n62_o_c3 q) k =
      (q ^ 2; q ^ 2)_∞ ^ 2 / (q; q ^ 2)_∞ ^ 2 * n62_o_Pm q := by
    rw [n62_o_Pm, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [n62_o_S3 hq0 hq, n62_o_S_nat hq0 hq, n62_o_S_zero hq0 hq, ← n62_o_coef3 hq0,
      ← n62_o_coef]
    ring
  have hE := QSeries.Analytic.qPochhammerInf_self_ne_zero (QSeries.Analytic.norm_sq_lt_one hq)
  have hP := qPochhammerInf_self_sq_ne_zero hq
  rw [hW, hF, ← mul_add, he, mul_left_comm, hR, n62_o_psi_eq hq]
  exact n62_o_alg hE hP _

end MockTheta.N62
