module

public import MockTheta.V92CF
public import QSeries.Identities.SeriesInT
import Mathlib.Tactic

/-!
# v92 Theorem 96 over `ℂ`: the series `G`

For `q ∈ ℂ`, `0 < |q| < 1`: the coefficients
`f_k = (−1)ᵏq^{−k(k+1)/2}·Σ_{m>k} q^{m²}(q^{m+1};q)∞` satisfy `|f_k| ≤ C·|q|^{(k+1)(k+2)/2}`, so
`G(x) = Σ_{k≥0} f_k(x^k − x^{−k−1})` converges at every `x ≠ 0`, is holomorphic on the annulus
`|q| < |x| < |q|⁻¹`, and satisfies `G(xq) + x·G(x) = (q)∞·[(1/x;q)∞ − (xq;q)∞]`,
`G(1/x) = −x·G(x)`, `G(1) = 0`, `G(q^{i+1}) = (−1)^{i+1}q^{i(i+1)/2}(q)∞²·H_i`, and
`G′(1) = Σ_k (2k+1)f_k = (q)∞·Σ_{m≥1} q^{m²}J_m/(q)_m`.

The formal counterparts (in `K⸨X⸩`) are in `MockTheta.V92T96cd`.
-/

@[expose] public section

namespace MockTheta.V92C

open QSeries.Analytic Finset Filter Topology Set

variable {q : ℂ}

/-- `q^{m²}(q^{m+1};q)∞` at `m = k + 1 + i`, written `q^{m²}(q)∞/(q)_m`. -/
noncomputable def cρt (q : ℂ) (k i : ℕ) : ℂ :=
  q ^ ((k + 1 + i) ^ 2) * (cE q / qPochhammer q q (k + 1 + i))

/-- `ρ_k = Σ_{m>k} q^{m²}(q^{m+1};q)∞`. -/
noncomputable def cρ (q : ℂ) (k : ℕ) : ℂ := ∑' i, cρt q k i

/-- `f_k = (−1)ᵏq^{−k(k+1)/2}·ρ_k`. -/
noncomputable def cfk (q : ℂ) (k : ℕ) : ℂ := (-1) ^ k * (q ^ ((k + 1).choose 2))⁻¹ * cρ q k

/-- The terms `f_k·(x^k − x^{−k−1})` of `G`. -/
noncomputable def cGk (q x : ℂ) (k : ℕ) : ℂ := cfk q k * (x ^ (k : ℤ) - x ^ (-(k : ℤ) - 1))

/-- `G(x) = Σ_{k≥0} f_k·(x^k − x^{−k−1})`. -/
noncomputable def cG (q x : ℂ) : ℂ := ∑' k, cGk q x k

/-- The bound `B = e^{1/(1−|q|)}` of `|(qⁿ;q)∞|`. -/
noncomputable def cB (q : ℂ) : ℝ := Real.exp (1 / (1 - ‖q‖))

lemma choose2 (k : ℕ) : 2 * (k + 1).choose 2 = k * (k + 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd]
  simp [mul_comm]

lemma choose2_succ (k : ℕ) : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring

lemma sq_choose2 (k : ℕ) : (k + 1) ^ 2 = (k + 1).choose 2 + (k + 2).choose 2 := by
  have := choose2 k; rw [choose2_succ]; nlinarith

lemma norm_cρt_le (hq : ‖q‖ < 1) (k i : ℕ) :
    ‖cρt q k i‖ ≤ cB q * ‖q‖ ^ ((k + 1) ^ 2) * ‖q‖ ^ i := by
  have hr0 := norm_nonneg q
  rw [cρt, ← pinf hq, norm_mul, norm_pow, mul_comm, mul_assoc]
  refine mul_le_mul (norm_pinf_le hq _) ?_ (by positivity) (Real.exp_pos _).le
  rw [← pow_add]
  have e : (k + 1 + i) ^ 2 = (k + 1) ^ 2 + i + (2 * k * i + i + i * i) := by ring
  exact pow_le_pow_of_le_one hr0 hq.le (by omega)

lemma hasSum_cρ (hq : ‖q‖ < 1) (k : ℕ) : HasSum (cρt q k) (cρ q k) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
    (cB q * ‖q‖ ^ ((k + 1) ^ 2))) (norm_cρt_le hq k)).hasSum

lemma norm_cρ_le (hq : ‖q‖ < 1) (k : ℕ) :
    ‖cρ q k‖ ≤ cB q * ‖q‖ ^ ((k + 1) ^ 2) * (1 - ‖q‖)⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)
    (norm_cρt_le hq k)

lemma norm_cfk_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖cfk q k‖ ≤ cB q * (1 - ‖q‖)⁻¹ * ‖q‖ ^ ((k + 2).choose 2) := by
  have hr := norm_pos_iff.mpr hq0
  rw [cfk, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
    norm_pow]
  have h := norm_cρ_le hq k
  rw [sq_choose2, pow_add] at h
  have hc : 0 < ‖q‖ ^ (k + 1).choose 2 := by positivity
  rw [inv_mul_le_iff₀ hc]
  linarith

/-- `‖x^g‖ ≤ max(|x|, |x|⁻¹)ⁿ` for `|g| ≤ n`. -/
lemma norm_zpow_le_max {x : ℂ} (hx : x ≠ 0) {g : ℤ} {n : ℕ} (hg : |g| ≤ n) :
    ‖x ^ g‖ ≤ max ‖x‖ ‖x‖⁻¹ ^ n := by
  have ht := norm_pos_iff.mpr hx
  have hR : 1 ≤ max ‖x‖ ‖x‖⁻¹ := by
    rcases le_total 1 ‖x‖ with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ ht |>.mpr h).trans (le_max_right _ _)
  obtain ⟨n0, rfl | rfl⟩ := Int.eq_nat_or_neg g
  · rw [zpow_natCast, norm_pow]
    have : n0 ≤ n := by simpa using hg
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) n0).trans
      (pow_le_pow_right₀ hR this)
  · rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
    have : n0 ≤ n := by simpa using hg
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n0).trans
      (pow_le_pow_right₀ hR this)

lemma summable_shift (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (R : ℝ) :
    Summable fun k : ℕ ↦ ‖q‖ ^ ((k + 1).choose 2) * R ^ (k + 1) :=
  (summable_nat_add_iff 1).mpr
    (summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hq0) hq R)

lemma norm_cfk_mul_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {y : ℂ} {R : ℝ} (k : ℕ)
    (hy : ‖y‖ ≤ R ^ (k + 1)) :
    ‖cfk q k * y‖ ≤ cB q * (1 - ‖q‖)⁻¹ * (‖q‖ ^ ((k + 1).choose 2) * R ^ (k + 1)) := by
  rw [norm_mul, ← mul_assoc]
  have h1 : 0 < 1 - ‖q‖ := by linarith
  have hB : 0 ≤ cB q := (Real.exp_pos _).le
  refine mul_le_mul ((norm_cfk_le hq0 hq k).trans ?_) hy (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (by rw [choose2_succ]; omega)) (by positivity)

lemma summable_fz (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) (g : ℕ → ℤ)
    (hg : ∀ k, |g k| ≤ k + 1) : Summable fun k ↦ cfk q k * x ^ g k :=
  Summable.of_norm_bounded ((summable_shift hq0 hq (max ‖x‖ ‖x‖⁻¹)).mul_left _) fun k ↦
    norm_cfk_mul_le hq0 hq k (norm_zpow_le_max hx (by exact_mod_cast hg k))

lemma norm_cGk_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) {R : ℝ}
    (hR : max ‖x‖ ‖x‖⁻¹ ≤ R) (k : ℕ) :
    ‖cGk q x k‖ ≤ 2 * (cB q * (1 - ‖q‖)⁻¹ * (‖q‖ ^ ((k + 1).choose 2) * R ^ (k + 1))) := by
  have hR0 : 0 ≤ R := (le_max_of_le_left (norm_nonneg x)).trans hR
  have hz : ∀ g : ℤ, |g| ≤ ((k + 1 : ℕ) : ℤ) → ‖x ^ g‖ ≤ R ^ (k + 1) := fun g hg ↦
    (norm_zpow_le_max hx hg).trans (pow_le_pow_left₀ (by positivity) hR _)
  rw [cGk, mul_sub, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_cfk_mul_le hq0 hq k (hz _ (by rw [abs_of_nonneg (by positivity)]; omega))
  · exact norm_cfk_mul_le hq0 hq k (hz _ (by rw [abs_le]; constructor <;> push_cast <;> omega))

lemma hasSum_cG (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) : HasSum (cGk q x) (cG q x) :=
  (Summable.of_norm_bounded (((summable_shift hq0 hq _).mul_left _).mul_left 2)
    (norm_cGk_le hq0 hq hx le_rfl)).hasSum

/-! ### The functional equations of `G` -/

lemma cρ_succ (hq : ‖q‖ < 1) (k : ℕ) : cρ q k = cρt q k 0 + cρ q (k + 1) := by
  have h := hasSum_cρ hq k
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton] at h
  have e := h.unique ((hasSum_cρ hq (k + 1)).congr_fun fun i ↦ by
    simp only [cρt]; rw [show k + 1 + (i + 1) = k + 1 + 1 + i by ring])
  linear_combination e

/-- `q^{k+1}f_{k+1} + f_k = −(q)∞(−1)^{k+1}q^{(k+1)(k+2)/2}/(q)_{k+1}`. -/
lemma cfk_rec (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℕ) : q ^ (k + 1) * cfk q (k + 1) + cfk q k =
    -cE q * ((-1) ^ (k + 1) * q ^ ((k + 2).choose 2) / qPochhammer q q (k + 1)) := by
  have hc := qPochhammer_self_ne_zero hq (k + 1)
  have hr := cρ_succ hq k
  have e1 := choose2_succ k
  have e2 := sq_choose2 k
  rw [cfk, cfk, show k + 1 + 1 = k + 2 by ring, hr, cρt, add_zero, e2]
  simp only [e1, pow_add]
  field_simp
  ring

/-- Euler: `(a;q)∞ = Σ_k (−1)ᵏaᵏq^{k(k−1)/2}/(q)_k`. -/
lemma ceuler (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℂ) : HasSum (fun k : ℕ ↦ (-1) ^ k * a ^ k *
    q ^ (k.choose 2) / qPochhammer q q k) (qPochhammerInf a q) :=
  (hasSum_qPochhammerInf_euler hq0 hq a).congr_fun fun k ↦ by rw [eulerCoeff]; ring

lemma qPochhammer_zero' (a : ℂ) : qPochhammer a q 0 = 1 := by simp [qPochhammer]

/-- `G(xq) + x·G(x) = (q)∞·[(1/x;q)∞ − (xq;q)∞]` for every `x ≠ 0`. -/
theorem cG_fe (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    cG q (x * q) + x * cG q x = cE q * (qPochhammerInf x⁻¹ q - qPochhammerInf (x * q) q) := by
  set y := x * q with hyd
  have hy : y ≠ 0 := mul_ne_zero hx hq0
  have h1 := (summable_fz hq0 hq hy (fun k ↦ (k : ℤ)) fun k ↦ by simp).hasSum
  have h2 := (summable_fz hq0 hq hy (fun k ↦ -(k : ℤ) - 1) fun k ↦ by
    rw [abs_le]; constructor <;> omega).hasSum
  have h3 := (summable_fz hq0 hq hx (fun k ↦ (k : ℤ) + 1) fun k ↦ by
    rw [abs_of_nonneg (by positivity)]).hasSum
  have h4 := (summable_fz hq0 hq hx (fun k ↦ -(k : ℤ)) fun k ↦ by simp).hasSum
  set S1 := ∑' k, cfk q k * y ^ (k : ℤ)
  set S2 := ∑' k, cfk q k * y ^ (-(k : ℤ) - 1)
  set S3 := ∑' k, cfk q k * x ^ ((k : ℤ) + 1)
  set S4 := ∑' k, cfk q k * x ^ (-(k : ℤ))
  have eG1 : cG q y = S1 - S2 :=
    (hasSum_cG hq0 hq hy).unique ((h1.sub h2).congr_fun fun k ↦ by rw [cGk]; ring)
  have eG2 : x * cG q x = S3 - S4 :=
    ((hasSum_cG hq0 hq hx).mul_left x).unique ((h3.sub h4).congr_fun fun k ↦ by
      rw [cGk, zpow_add_one₀ hx, show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring,
        zpow_add₀ hx, zpow_neg_one]
      field_simp)
  -- the positive powers
  have hP : S1 - cfk q 0 + S3 = -cE q * (qPochhammerInf y q - 1) := by
    have a1 := h1
    rw [← hasSum_nat_add_iff' 1] at a1
    have a2 := ceuler hq0 hq y
    rw [← hasSum_nat_add_iff' 1] at a2
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zpow_zero, mul_one,
      pow_zero, Nat.choose_zero_succ, qPochhammer_zero', div_one] at a1 a2
    refine (a1.add h3).unique ((a2.mul_left (-cE q)).congr_fun fun k ↦ ?_)
    have r := cfk_rec hq0 hq k
    rw [choose2_succ, pow_add] at r
    rw [zpow_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hyd,
      mul_pow]
    linear_combination x ^ (k + 1) * r
  -- the negative powers
  have hN : S2 - cfk q 0 + S4 = -cE q * (qPochhammerInf x⁻¹ q - 1) := by
    have a4 := h4
    rw [← hasSum_nat_add_iff' 1] at a4
    have a2 := ceuler hq0 hq x⁻¹
    rw [← hasSum_nat_add_iff' 1] at a2
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, zpow_zero,
      mul_one, pow_zero, Nat.choose_zero_succ, qPochhammer_zero', div_one] at a4 a2
    have := (h2.add a4).unique ((a2.mul_left (-cE q)).congr_fun fun k ↦ ?_)
    · linear_combination this
    have r := cfk_rec hq0 hq k
    rw [choose2_succ, pow_add] at r
    have hQk : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    have hc := qPochhammer_self_ne_zero hq (k + 1)
    have r' : cfk q (k + 1) + (q ^ (k + 1))⁻¹ * cfk q k = -cE q * ((-1) ^ (k + 1) *
        q ^ ((k + 1).choose 2) / qPochhammer q q (k + 1)) := by
      field_simp; field_simp at r; linear_combination r
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring, hyd,
      show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg, mul_zpow,
      zpow_natCast, zpow_natCast, inv_pow, mul_inv]
    linear_combination (x⁻¹ ^ (k + 1)) * r'
  have := eG1
  rw [hyd] at this
  rw [this, eG2]
  linear_combination hP - hN

/-- `G(1/x) = −x·G(x)` for every `x ≠ 0`. -/
theorem cG_inv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) : cG q x⁻¹ = -x * cG q x :=
  (hasSum_cG hq0 hq (inv_ne_zero hx)).unique (((hasSum_cG hq0 hq hx).mul_left (-x)).congr_fun
    fun k ↦ by
      rw [cGk, cGk, inv_zpow', inv_zpow',
        show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring, zpow_add_one₀ hx,
        show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring, zpow_add₀ hx, zpow_neg_one]
      field_simp
      ring)

/-! ### (d): the values `G(qⁱ)` -/

/-- `h_j = (−1)ʲq^{−j(j+1)/2}/(q)_j`. -/
noncomputable def ch (q : ℂ) (j : ℕ) : ℂ :=
  (-1) ^ j * (q ^ ((j + 1).choose 2))⁻¹ / qPochhammer q q j

/-- `H_k = Σ_{j≤k} h_j`. -/
noncomputable def cH (q : ℂ) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), ch q j

theorem cG_one : cG q 1 = 0 := by
  rw [cG]; simp [cGk]

lemma inf_Qneg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℕ) : qPochhammerInf (q ^ i)⁻¹ q = 0 :=
  (qPochhammerInf_eq_zero_iff _ hq).mpr ⟨i, inv_mul_cancel₀ (pow_ne_zero _ hq0)⟩

/-- `G(q^{i+1}) = (−1)^{i+1}q^{i(i+1)/2}(q)∞²·H_i`. -/
theorem cG_Qpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℕ) : cG q (q ^ (i + 1)) =
    (-1) ^ (i + 1) * q ^ ((i + 1).choose 2) * cE q ^ 2 * cH q i := by
  have hfe : ∀ j : ℕ, cG q (q ^ (j + 1)) + q ^ j * cG q (q ^ j) =
      -(cE q ^ 2 / qPochhammer q q j) := fun j ↦ by
    have h := cG_fe hq0 hq (pow_ne_zero j hq0)
    rw [← pow_succ, inf_Qneg hq0 hq, pinf hq] at h
    rw [h]; ring
  induction i with
  | zero =>
    have h := hfe 0
    simp only [pow_zero, cG_one, mul_zero, add_zero, qPochhammer_zero', div_one] at h
    rw [h, cH]
    simp [ch, qPochhammer_zero']
  | succ i ih =>
    have h := hfe (i + 1)
    rw [ih] at h
    have hc := qPochhammer_self_ne_zero hq (i + 1)
    have e1 := choose2_succ i
    have hG : cG q (q ^ (i + 1 + 1)) = -(cE q ^ 2 / qPochhammer q q (i + 1)) -
        q ^ (i + 1) * ((-1) ^ (i + 1) * q ^ ((i + 1).choose 2) * cE q ^ 2 * cH q i) := by
      linear_combination h
    have eH : cH q (i + 1) = cH q i + ch q (i + 1) := by
      simp only [cH, Finset.sum_range_succ]
    rw [hG, eH, ch, show i + 1 + 1 = i + 2 by ring, e1,
      pow_add q ((i + 1).choose 2) (i + 1), pow_succ (-1 : ℂ) (i + 1)]
    have hs : ((-1 : ℂ) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
      rw [← mul_pow]; norm_num
    generalize cH q i = H
    generalize (-1 : ℂ) ^ (i + 1) = sg at hs ⊢
    field_simp
    linear_combination cE q ^ 2 * hs

/-! ### `Σ (2k+1)f_k`: the exchange of sums -/

/-- `J_m = Σ_{k=0}^{m−1} (−1)ᵏ(2k+1)q^{−k(k+1)/2}`. -/
noncomputable def cJ (q : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range m, (-1) ^ k * ((2 * k + 1 : ℕ) : ℂ) * (q ^ ((k + 1).choose 2))⁻¹

/-- The terms `(2k+1)(−1)ᵏq^{−k(k+1)/2}·q^{m²}(q^{m+1};q)∞` at `m = k + 1 + i`. -/
noncomputable def cvt (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((2 * p.1 + 1 : ℕ) : ℂ) * ((-1) ^ p.1 * (q ^ ((p.1 + 1).choose 2))⁻¹ * cρt q p.1 p.2)

lemma norm_cvt_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (p : ℕ × ℕ) :
    ‖cvt q p‖ ≤ cB q * (((2 * p.1 + 1 : ℕ) : ℝ) * ‖q‖ ^ p.1) * ‖q‖ ^ p.2 := by
  have hr := norm_pos_iff.mpr hq0
  have hB : 0 < cB q := Real.exp_pos _
  rw [cvt, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_inv, norm_pow, Complex.norm_natCast]
  have h := norm_cρt_le hq p.1 p.2
  rw [sq_choose2, pow_add] at h
  have hc : 0 < ‖q‖ ^ (p.1 + 1).choose 2 := by positivity
  have h2 : ‖q‖ ^ (p.1 + 2).choose 2 ≤ ‖q‖ ^ p.1 :=
    pow_le_pow_of_le_one hr.le hq.le (by rw [choose2_succ]; omega)
  calc ((2 * p.1 + 1 : ℕ) : ℝ) * ((‖q‖ ^ (p.1 + 1).choose 2)⁻¹ * ‖cρt q p.1 p.2‖)
      ≤ ((2 * p.1 + 1 : ℕ) : ℝ) * ((‖q‖ ^ (p.1 + 1).choose 2)⁻¹ *
        (cB q * (‖q‖ ^ (p.1 + 1).choose 2 * ‖q‖ ^ (p.1 + 2).choose 2) * ‖q‖ ^ p.2)) := by
        gcongr
    _ = cB q * (((2 * p.1 + 1 : ℕ) : ℝ) * ‖q‖ ^ (p.1 + 2).choose 2) * ‖q‖ ^ p.2 := by
        field_simp
    _ ≤ _ := by gcongr

lemma summable_cvt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : Summable (cvt q) := by
  have hr0 := norm_nonneg q
  have hg := summable_geometric_of_lt_one hr0 hq
  have h1 : Summable fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * ‖q‖ ^ k := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ‖q‖)
      (by rw [Real.norm_of_nonneg hr0]; exact hq)
    refine ((this.mul_left 2).add hg).congr fun k ↦ ?_
    push_cast; ring
  refine Summable.of_norm_bounded ((h1.mul_of_nonneg hg (fun _ ↦ by positivity)
    fun _ ↦ by positivity).mul_left (cB q)) fun p ↦ (norm_cvt_le hq0 hq p).trans_eq ?_
  ring

/-- `Σ_k (2k+1)f_k = (q)∞·Σ_{m≥1} q^{m²}J_m/(q)_m`. -/
theorem cexchange (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) * cfk q k)
      (cE q * ∑' m : ℕ, q ^ ((m + 1) ^ 2) * cJ q (m + 1) / qPochhammer q q (m + 1)) := by
  have hs := summable_cvt hq0 hq
  have h1 := hs.hasSum.prod_fiberwise fun k ↦ ((hasSum_cρ hq k).mul_left
    (((2 * k + 1 : ℕ) : ℂ) * ((-1) ^ k * (q ^ ((k + 1).choose 2))⁻¹))).congr_fun
      fun i ↦ by simp only [cvt]; ring
  have h2 : HasSum (fun x : ℕ × ℕ ↦ cvt q x.swap) (∑' p, cvt q p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  have h3 := QSeries.Identities.hasSum_regroup 1 one_pos h2
  have e : ∀ m : ℕ, ∑ j ∈ Finset.range (m / 1 + 1), cvt q (m - 1 * j, j).swap =
      cE q * (q ^ ((m + 1) ^ 2) * cJ q (m + 1) / qPochhammer q q (m + 1)) := fun m ↦ by
    rw [Nat.div_one, cJ, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj
    simp only [Prod.swap_prod_mk, cvt, cρt, one_mul]
    rw [show j + 1 + (m - j) = m + 1 by omega]
    ring
  have h4 := h3.congr_fun fun m ↦ (e m).symm
  have hE : cE q ≠ 0 := qinf_ne hq hq
  have hsum : Summable fun m : ℕ ↦ q ^ ((m + 1) ^ 2) * cJ q (m + 1) / qPochhammer q q (m + 1) :=
    (h4.summable.mul_left (cE q)⁻¹).congr fun m ↦ by field_simp
  have h5 := hsum.hasSum.mul_left (cE q)
  rw [h4.unique h5] at h1
  simp only [cfk] at h1 ⊢
  exact h1.congr_fun fun k ↦ by ring

/-! ### Holomorphy and `G′(1)` -/

lemma norm_le_inv_of_mem {x : ℂ} (hx : x ∈ annulusQ q) (hq0 : q ≠ 0) :
    max ‖x‖ ‖x‖⁻¹ ≤ ‖q‖⁻¹ := by
  have hr := norm_pos_iff.mpr hq0
  have ht := norm_pos_iff.mpr (mem_annulus_ne hx)
  refine max_le hx.2.le ?_
  exact (inv_le_inv₀ ht hr).mpr hx.1.le

lemma differentiableOn_cGk (k : ℕ) : DifferentiableOn ℂ (fun x ↦ cGk q x k) (annulusQ q) := by
  have h0 : (0 : ℂ) ∉ annulusQ q := fun h ↦ (mem_annulus_ne h) rfl
  exact (differentiableOn_const _).mul ((differentiableOn_zpow _ _ (Or.inl h0)).sub
    (differentiableOn_zpow _ _ (Or.inl h0)))

lemma summable_bound (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : Summable fun k : ℕ ↦
    2 * (cB q * (1 - ‖q‖)⁻¹ * (‖q‖ ^ ((k + 1).choose 2) * ‖q‖⁻¹ ^ (k + 1))) :=
  ((summable_shift hq0 hq _).mul_left _).mul_left 2

/-- `G` is holomorphic on the annulus `|q| < |x| < |q|⁻¹`. -/
theorem differentiableOn_cG (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cG q) (annulusQ q) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_bound hq0 hq) differentiableOn_cGk
    (isOpen_annulusQ q) fun k _ hx ↦
      norm_cGk_le hq0 hq (mem_annulus_ne hx) (norm_le_inv_of_mem hx hq0) k

lemma one_mem_annulus (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : (1 : ℂ) ∈ annulusQ q :=
  ⟨by simpa using hq, by rw [norm_one]; exact one_lt_inv₀ (norm_pos_iff.mpr hq0) |>.mpr hq⟩

/-- `G′(1) = Σ_k (2k+1)f_k`. -/
theorem hasSum_deriv_cG (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℂ) * cfk q k) (deriv (cG q) 1) := by
  have h := Complex.hasSum_deriv_of_summable_norm (summable_bound hq0 hq)
    (F := fun k x ↦ cGk q x k) differentiableOn_cGk (isOpen_annulusQ q)
    (fun k _ hx ↦ norm_cGk_le hq0 hq (mem_annulus_ne hx) (norm_le_inv_of_mem hx hq0) k)
    (one_mem_annulus hq0 hq)
  refine h.congr_fun fun k ↦ ?_
  have hd : HasDerivAt (fun x ↦ cGk q x k)
      (cfk q k * ((k : ℤ) * (1 : ℂ) ^ ((k : ℤ) - 1) -
        ((-(k : ℤ) - 1 : ℤ) : ℂ) * (1 : ℂ) ^ ((-(k : ℤ) - 1) - 1))) 1 :=
    ((hasDerivAt_zpow _ _ (Or.inl one_ne_zero)).sub
      (hasDerivAt_zpow _ _ (Or.inl one_ne_zero))).const_mul _
  rw [hd.deriv]
  simp only [one_zpow, mul_one]
  push_cast
  ring

end MockTheta.V92C
