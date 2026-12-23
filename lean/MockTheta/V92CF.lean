module

public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.PeriodicAnnulus
import Mathlib.Tactic

/-!
# v92 Theorem 96 over `ℂ`: the function `F`

For `q ∈ ℂ`, `0 < |q| < 1`, and `x` in the annulus `|q| < |x| < |q|⁻¹`:
`F(x) = Σ_{a,b≥1} x^{a−b}q^{ab}(q^{a+b};q)∞` converges absolutely, is holomorphic in `x`,
`F(1/x) = F(x)`, `F(1) = 𝔐`, and for `1 < |x| < |q|⁻¹`
`F(xq) = q·x²·F(x) + q·x·(q)∞·[1/(1/x;q)∞ − 1/(xq;q)∞]` (Theorem 96 (a), (b)).

The formal counterparts (in `K⸨X⸩`) are in `MockTheta.V92T96`.
-/

@[expose] public section

namespace MockTheta.V92C

open QSeries.Analytic Finset Filter Topology Set

/-! ### Summability over `ℕ × ℕ` -/

lemma summable_of_le_pow_add {f : ℕ × ℕ → ℂ} {C m : ℝ} (hm0 : 0 ≤ m) (hm : m < 1)
    (h : ∀ p, ‖f p‖ ≤ C * m ^ (p.1 + p.2)) : Summable f := by
  have hg := summable_geometric_of_lt_one hm0 hm
  refine Summable.of_norm_bounded ((hg.mul_of_nonneg hg (fun _ ↦ by positivity)
    fun _ ↦ by positivity).mul_left C) fun p ↦ (h p).trans_eq ?_
  rw [pow_add]

lemma summable_of_le_pow_max {f : ℕ × ℕ → ℂ} {C m : ℝ} (hC : 0 ≤ C) (hm0 : 0 ≤ m) (hm : m < 1)
    (h : ∀ p, ‖f p‖ ≤ C * m ^ max p.1 p.2) : Summable f := by
  set s := Real.sqrt m
  have hs0 : 0 ≤ s := Real.sqrt_nonneg m
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hm.le
  have hs1' : s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hm
  refine summable_of_le_pow_add (C := C) hs0 hs1' fun p ↦ (h p).trans ?_
  gcongr
  calc m ^ max p.1 p.2 = s ^ max p.1 p.2 * s ^ max p.1 p.2 := by
        rw [← mul_pow, Real.mul_self_sqrt hm0]
    _ ≤ s ^ p.1 * s ^ p.2 :=
        mul_le_mul (pow_le_pow_of_le_one hs0 hs1 (le_max_left _ _))
          (pow_le_pow_of_le_one hs0 hs1 (le_max_right _ _)) (by positivity) (by positivity)
    _ = s ^ (p.1 + p.2) := (pow_add _ _ _).symm

lemma split_row (f : ℕ × ℕ → ℂ) (hf : Summable f) :
    ∑' p, f p = ∑' b, f (0, b) + ∑' p : ℕ × ℕ, f (p.1 + 1, p.2) := by
  have h1 := hf.hasSum.prod_fiberwise fun a ↦ (hf.prod_factor a).hasSum
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  have hs : Summable fun p : ℕ × ℕ ↦ f (p.1 + 1, p.2) :=
    hf.comp_injective (i := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) fun p p' h ↦ by
      simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
  have h3 := hs.hasSum.prod_fiberwise fun a ↦ (hs.prod_factor a).hasSum
  have := h2.unique h3
  simp only [range_one, sum_singleton] at this
  rw [← this]; ring

lemma split_col (f : ℕ × ℕ → ℂ) (hf : Summable f) :
    ∑' p, f p = ∑' a, f (a, 0) + ∑' p : ℕ × ℕ, f (p.1, p.2 + 1) := by
  have h := split_row (fun p ↦ f (p.2, p.1))
    (hf.comp_injective (i := Prod.swap) Prod.swap_injective)
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq, ← (Equiv.prodComm ℕ ℕ).tsum_eq
    (fun p : ℕ × ℕ ↦ f (p.1, p.2 + 1))]
  simpa [Prod.swap] using h

/-! ### Real inequalities for the terms -/

lemma norm_term_F_le {x q : ℂ} (hx : x ≠ 0) (hr : ‖q‖ ≤ 1) {m : ℝ} (h1 : ‖x‖ * ‖q‖ ≤ m)
    (h2 : ‖q‖ / ‖x‖ ≤ m) (h3 : ‖q‖ ≤ m) (a b : ℕ) :
    ‖x ^ ((a : ℤ) - b) * q ^ ((a + 1) * (b + 1))‖ ≤ m ^ (a + b) := by
  have hr0 := norm_nonneg q
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hm0 : 0 ≤ m := hr0.trans h3
  rcases le_total b a with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((b + j : ℕ) : ℤ) - b = (j : ℤ) by push_cast; ring, zpow_natCast, norm_mul,
      norm_pow, norm_pow]
    calc ‖x‖ ^ j * ‖q‖ ^ ((b + j + 1) * (b + 1)) ≤ ‖x‖ ^ j * ‖q‖ ^ (j + b + b) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr (by nlinarith)) (by positivity)
      _ = (‖x‖ * ‖q‖) ^ j * (‖q‖ ^ b * ‖q‖ ^ b) := by ring
      _ ≤ m ^ j * (m ^ b * m ^ b) := by
          have := pow_nonneg hm0 b; have := pow_nonneg hm0 j; gcongr
      _ = m ^ (b + j + b) := by ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (a : ℤ) - ((a + j : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      norm_mul, norm_inv, norm_pow, norm_pow]
    calc (‖x‖ ^ j)⁻¹ * ‖q‖ ^ ((a + 1) * (a + j + 1)) ≤ (‖x‖ ^ j)⁻¹ * ‖q‖ ^ (j + a + a) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr (by nlinarith)) (by positivity)
      _ = (‖q‖ / ‖x‖) ^ j * (‖q‖ ^ a * ‖q‖ ^ a) := by rw [div_pow]; ring
      _ ≤ m ^ j * (m ^ a * m ^ a) := by
          have := pow_nonneg hm0 a; have := pow_nonneg hm0 j; gcongr
      _ = m ^ (a + (a + j)) := by ring

lemma norm_term_G_le {x q : ℂ} (hx : 1 ≤ ‖x‖) (hr : ‖q‖ ≤ 1) {m : ℝ} (h1 : ‖x‖ * ‖q‖ ≤ m)
    (h2 : ‖x‖⁻¹ ≤ m) (a b : ℕ) :
    ‖x ^ ((a : ℤ) - (b + 1 : ℕ)) * q ^ (a * (b + 1))‖ ≤ m ^ max a b := by
  have hr0 := norm_nonneg q
  have hx0 : 0 < ‖x‖ := by linarith
  have hm0 : 0 ≤ m := (by positivity : (0 : ℝ) ≤ ‖x‖⁻¹).trans h2
  have hrm : ‖q‖ ≤ m := le_trans (by nlinarith) h1
  rcases lt_or_ge b a with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show ((b + j + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = (j : ℤ) by push_cast; ring, zpow_natCast,
      norm_mul, norm_pow, norm_pow, max_eq_left h.le]
    calc ‖x‖ ^ j * ‖q‖ ^ ((b + j + 1) * (b + 1)) ≤ ‖x‖ ^ (b + j + 1) * ‖q‖ ^ (b + j + 1) :=
          mul_le_mul (pow_le_pow_right₀ hx (by omega)) (pow_le_pow_of_le_one hr0 hr (by nlinarith))
            (by positivity) (by positivity)
      _ = (‖x‖ * ‖q‖) ^ (b + j + 1) := by ring
      _ ≤ m ^ (b + j + 1) := by gcongr
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (a : ℤ) - ((a + j + 1 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, norm_mul, norm_inv, norm_pow, norm_pow, max_eq_right h]
    have hxi : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    calc (‖x‖ ^ (j + 1))⁻¹ * ‖q‖ ^ (a * (a + j + 1)) ≤ ‖x‖⁻¹ ^ j * ‖q‖ ^ a := by
          rw [← inv_pow]
          exact mul_le_mul (pow_le_pow_of_le_one (by positivity) hxi (by omega))
            (pow_le_pow_of_le_one hr0 hr (by nlinarith)) (by positivity) (by positivity)
      _ ≤ m ^ j * m ^ a := by gcongr
      _ = m ^ (a + j) := by ring

/-! ### The definitions -/

/-- `(q)∞`. -/
noncomputable def cE (q : ℂ) : ℂ := qPochhammerInf q q

/-- The summand `x^{a−b}q^{ab}(q^{a+b};q)∞` at `a + 1`, `b + 1`. -/
noncomputable def cFt (q x : ℂ) (p : ℕ × ℕ) : ℂ :=
  x ^ ((p.1 : ℤ) - p.2) * q ^ ((p.1 + 1) * (p.2 + 1)) * qPochhammerInf (q ^ (p.1 + p.2 + 2)) q

/-- `F(x) = Σ_{a,b≥1} x^{a−b}q^{ab}(q^{a+b};q)∞`. -/
noncomputable def cF (q x : ℂ) : ℂ := ∑' p, cFt q x p

/-- `q^{ab}/(q)_{a+b−1}` at `a + 1`, `b + 1`. -/
noncomputable def cg (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ ((p.1 + 1) * (p.2 + 1)) / qPochhammer q q (p.1 + p.2 + 1)

/-- `𝔐 = (q)∞·Σ_{a,b≥1} q^{ab}/(q)_{a+b−1}`. -/
noncomputable def cM (q : ℂ) : ℂ := cE q * ∑' p, cg q p

/-- The summand `x^{a−b}q^{ab}(q^{a+b};q)∞` for all `a, b ≥ 0`. -/
noncomputable def cGt (q x : ℂ) (p : ℕ × ℕ) : ℂ :=
  x ^ ((p.1 : ℤ) - p.2) * q ^ (p.1 * p.2) * qPochhammerInf (q ^ (p.1 + p.2)) q

variable {q : ℂ}

/-- `(q^{m+1};q)∞ = (q)∞/(q)_m`. -/
lemma pinf (hq : ‖q‖ < 1) (m : ℕ) : qPochhammerInf (q ^ (m + 1)) q = cE q / qPochhammer q q m := by
  rw [cE, qPochhammerInf_eq_qPochhammer_mul q hq m, ← pow_succ']
  field_simp [qPochhammer_self_ne_zero hq m]

/-- `|(qⁿ;q)∞| ≤ B = e^{1/(1−|q|)}`. -/
lemma norm_pinf_le (hq : ‖q‖ < 1) (n : ℕ) :
    ‖qPochhammerInf (q ^ n) q‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
  refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr ?_)
  have : 0 < 1 - ‖q‖ := by linarith
  gcongr
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le

lemma norm_cFt_le (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) {m : ℝ} (h1 : ‖x‖ * ‖q‖ ≤ m)
    (h2 : ‖q‖ / ‖x‖ ≤ m) (h3 : ‖q‖ ≤ m) (p : ℕ × ℕ) :
    ‖cFt q x p‖ ≤ Real.exp (1 / (1 - ‖q‖)) * m ^ (p.1 + p.2) := by
  rw [cFt, norm_mul, mul_comm]
  have hm0 : 0 ≤ m := (norm_nonneg q).trans h3
  gcongr
  · exact norm_pinf_le hq _
  · exact norm_term_F_le hx hq.le h1 h2 h3 p.1 p.2

lemma mem_annulus_ne {x : ℂ} (hx : x ∈ annulusQ q) : x ≠ 0 := by
  intro h; have := hx.1; rw [h, norm_zero] at this; exact (norm_nonneg q).not_gt this

lemma summable_cFt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ∈ annulusQ q) :
    Summable (cFt q x) := by
  have hx0 := mem_annulus_ne hx
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set m := max (max (‖x‖ * ‖q‖) (‖q‖ / ‖x‖)) ‖q‖
  have hm : m < 1 := by
    refine max_lt (max_lt ?_ ?_) hq
    · have := hx.2; rw [lt_inv_comm₀ ht hr] at this
      calc ‖x‖ * ‖q‖ < ‖x‖ * ‖x‖⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ ht.ne'
    · rw [div_lt_one ht]; exact hx.1
  exact summable_of_le_pow_add (by positivity) hm (norm_cFt_le hq hx0
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _))

/-! ### (a) -/

lemma cFt_eq (hq : ‖q‖ < 1) (x : ℂ) (p : ℕ × ℕ) :
    cFt q x p = x ^ ((p.1 : ℤ) - p.2) * (cE q * cg q p) := by
  rw [cFt, show p.1 + p.2 + 2 = (p.1 + p.2 + 1) + 1 by ring, pinf hq, cg]
  ring

lemma cF_inv (x : ℂ) : cF q x⁻¹ = cF q x := by
  rw [cF, cF, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, cFt, inv_zpow', neg_sub]
  rw [mul_comm (p.2 + 1), add_comm p.2 p.1]

lemma cF_one (hq : ‖q‖ < 1) : cF q 1 = cM q := by
  rw [cF, cM, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [cFt_eq hq, one_zpow, one_mul]

/-! ### Holomorphy -/

lemma differentiableOn_cF (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cF q) (annulusQ q) := by
  intro x hx
  have hx0 := mem_annulus_ne hx
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set t := ‖x‖
  set r := ‖q‖
  have hrt : r < t := hx.1
  have hrt' : r < t⁻¹ := (lt_inv_comm₀ ht hr).mp hx.2
  set ρ := (r + min t t⁻¹) / 2
  have hmin : min t t⁻¹ ≤ 1 := by
    rcases le_total t 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  have hrm : r < min t t⁻¹ := lt_min hrt hrt'
  have hρ1 : r < ρ := by simp only [ρ]; linarith
  have hρ2 : ρ < min t t⁻¹ := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := hr.trans hρ1
  have hρ3 : ρ ≤ 1 := by linarith
  set U : Set ℂ := {y | ρ < ‖y‖ ∧ ‖y‖ < ρ⁻¹}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxU : x ∈ U := ⟨hρ2.trans_le (min_le_left _ _), by
    exact (lt_inv_comm₀ hρ0 ht).mp (hρ2.trans_le (min_le_right _ _))⟩
  have hm : r / ρ < 1 := by rw [div_lt_one hρ0]; exact hρ1
  have hd : DifferentiableOn ℂ (fun y ↦ ∑' p, cFt q y p) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun p : ℕ × ℕ ↦
      Real.exp (1 / (1 - r)) * (r / ρ) ^ (p.1 + p.2)) ?_ (fun p ↦ ?_) hUo fun p y hy ↦ ?_
    · have hg := summable_geometric_of_lt_one (by positivity) hm
      refine ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left
        (Real.exp (1 / (1 - r)))).congr fun p ↦ ?_
      rw [pow_add]
    · refine DifferentiableOn.mul (DifferentiableOn.mul ?_ (differentiableOn_const _))
        (differentiableOn_const _)
      exact differentiableOn_zpow _ U (Or.inl fun h ↦ by
        have := h.1; rw [norm_zero] at this; linarith)
    · have hy0 : 0 < ‖y‖ := hρ0.trans hy.1
      refine norm_cFt_le hq (norm_pos_iff.mp hy0) ?_ ?_ ?_ p
      · have := hy.2
        calc ‖y‖ * r ≤ ρ⁻¹ * r := by gcongr
          _ = r / ρ := by ring
      · exact div_le_div_of_nonneg_left hr.le hρ0 hy.1.le
      · exact le_div_self hr.le hρ0 hρ3
  exact (hd.differentiableAt (hUo.mem_nhds hxU)).differentiableWithinAt

/-! ### (b) -/

lemma summable_cGt1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx1 : 1 < ‖x‖) (hx2 : ‖x‖ < ‖q‖⁻¹) :
    Summable fun p : ℕ × ℕ ↦ cGt q x (p.1, p.2 + 1) := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have ht : 0 < ‖x‖ := by linarith
  set m := max (‖x‖ * ‖q‖) ‖x‖⁻¹
  have hm : m < 1 := by
    refine max_lt ?_ (inv_lt_one_of_one_lt₀ hx1)
    calc ‖x‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hr.ne'
  refine summable_of_le_pow_max (C := Real.exp (1 / (1 - ‖q‖))) (by positivity) (by positivity) hm
    fun p ↦ ?_
  rw [cGt, norm_mul, mul_comm]
  have hm0 : 0 ≤ m := (by positivity : (0 : ℝ) ≤ ‖x‖⁻¹).trans (le_max_right _ _)
  gcongr
  · exact norm_pinf_le hq _
  · exact norm_term_G_le hx1.le hq.le (le_max_left _ _) (le_max_right _ _) p.1 p.2

/-- **Theorem 96 (b)** over `ℂ`: for `1 < |x| < |q|⁻¹`,
`F(xq) = q·x²·F(x) + q·x·(q)∞·[1/(1/x;q)∞ − 1/(xq;q)∞]`. -/
theorem cF_fe (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx1 : 1 < ‖x‖) (hx2 : ‖x‖ < ‖q‖⁻¹) :
    cF q (x * q) = q * x ^ 2 * cF q x +
      q * x * cE q * ((qPochhammerInf x⁻¹ q)⁻¹ - (qPochhammerInf (x * q) q)⁻¹) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx1; linarith
  have hs := summable_cGt1 hq0 hq hx1 hx2
  have hr := split_row _ hs
  have hc := split_col _ hs
  have eF : ∑' p : ℕ × ℕ, cGt q x (p.1 + 1, p.2 + 1) = cF q x := tsum_congr fun p ↦ by
    simp only [cGt, cFt]; push_cast
    rw [show (p.1 : ℤ) + 1 - (p.2 + 1) = p.1 - p.2 by ring,
      show p.1 + 1 + (p.2 + 1) = p.1 + p.2 + 2 by ring]
  have eFQ : cF q (x * q) = q * x ^ 2 * ∑' p : ℕ × ℕ, cGt q x (p.1, p.2 + 1 + 1) := by
    rw [cF, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [cFt, cGt]
    rw [show p.1 + (p.2 + 1 + 1) = p.1 + p.2 + 2 by ring, mul_zpow]
    have e1 : q ^ ((p.1 : ℤ) - p.2) * q ^ ((p.1 + 1) * (p.2 + 1)) =
        q * q ^ (p.1 * (p.2 + 1 + 1)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0, ← zpow_one_add₀ hq0]
      congr 1; push_cast; ring
    have e2 : x ^ ((p.1 : ℤ) - p.2) = x ^ 2 * x ^ ((p.1 : ℤ) - (p.2 + 1 + 1 : ℕ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hx0]; congr 1; push_cast; ring
    rw [e2]
    linear_combination x ^ 2 * x ^ ((p.1 : ℤ) - (p.2 + 1 + 1 : ℕ)) *
      qPochhammerInf (q ^ (p.1 + p.2 + 2)) q * e1
  have hR : ∑' b, cGt q x (0, b + 1) = cE q * x⁻¹ * (qPochhammerInf x⁻¹ q)⁻¹ := by
    have hy : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx1
    rw [← ((hasSum_inv_qPochhammerInf hq hy).mul_left (cE q * x⁻¹)).tsum_eq]
    refine tsum_congr fun b ↦ ?_
    simp only [cGt, zero_mul, pow_zero, mul_one, zero_add]
    rw [pinf hq]
    rw [show ((0 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]
    ring
  have hC : ∑' a, cGt q x (a, 0 + 1) = cE q * x⁻¹ * (qPochhammerInf (x * q) q)⁻¹ := by
    have hy : ‖x * q‖ < 1 := by
      rw [norm_mul]
      calc ‖x‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ (norm_pos_iff.mpr hq0).ne'
    rw [← ((hasSum_inv_qPochhammerInf hq hy).mul_left (cE q * x⁻¹)).tsum_eq]
    refine tsum_congr fun a ↦ ?_
    simp only [cGt, zero_add, mul_one]
    rw [pinf hq, show (a : ℤ) - ((1 : ℕ) : ℤ) = (a : ℤ) + (-1) by push_cast; ring,
      zpow_add₀ hx0, zpow_natCast, zpow_neg_one, mul_pow]
    ring
  rw [eF, hR] at hr
  rw [hC] at hc
  rw [eFQ]
  have key : ∑' p : ℕ × ℕ, cGt q x (p.1, p.2 + 1 + 1) =
      cE q * x⁻¹ * (qPochhammerInf x⁻¹ q)⁻¹ + cF q x -
        cE q * x⁻¹ * (qPochhammerInf (x * q) q)⁻¹ := by
    rw [← hr, hc]; ring
  rw [key]
  field_simp
  ring

/-! ### `F̃(x) = (1/x;q)∞(xq;q)∞F(x)` -/

/-- `F̃(x) = (1/x;q)∞(xq;q)∞F(x)`. -/
noncomputable def cFtl (q x : ℂ) : ℂ :=
  qPochhammerInf x⁻¹ q * qPochhammerInf (x * q) q * cF q x

lemma qinf_ne (hq : ‖q‖ < 1) {a : ℂ} (ha : ‖a‖ < 1) : qPochhammerInf a q ≠ 0 :=
  qPochhammerInf_ne_zero a hq fun i h ↦ by
    have : ‖a * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      nlinarith [pow_le_one₀ (n := i) (norm_nonneg q) hq.le, norm_nonneg a,
        pow_nonneg (norm_nonneg q) i]
    rw [h, norm_one] at this; exact lt_irrefl _ this

/-- `(a;q)∞ = (1 − a)(aq;q)∞`. -/
lemma inf_succ (hq : ‖q‖ < 1) (a : ℂ) : qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q :=
  qPochhammerInf_eq_one_sub_mul a hq

/-- (c) over `ℂ`, first relation, for `1 < |x| < |q|⁻¹`:
`F̃(xq) + x·F̃(x) = (q)∞·[(1/x;q)∞ − (xq;q)∞]`. -/
theorem cFtl_fe (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx1 : 1 < ‖x‖) (hx2 : ‖x‖ < ‖q‖⁻¹) :
    cFtl q (x * q) + x * cFtl q x =
      cE q * (qPochhammerInf x⁻¹ q - qPochhammerInf (x * q) q) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx1; linarith
  have hvi : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx1
  have hvq : ‖x * q‖ < 1 := by
    rw [norm_mul]
    calc ‖x‖ * ‖q‖ < ‖q‖⁻¹ * ‖q‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_pos_iff.mpr hq0).ne'
  have hA := qinf_ne hq hvi
  have hB := qinf_ne hq hvq
  have h1 : (1 : ℂ) - x * q ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hvq; exact lt_irrefl _ hvq
  have eA : qPochhammerInf (x * q)⁻¹ q = (1 - (x * q)⁻¹) * qPochhammerInf x⁻¹ q := by
    rw [inf_succ hq, show (x * q)⁻¹ * q = x⁻¹ by field_simp]
  have eB : qPochhammerInf (x * q) q = (1 - x * q) * qPochhammerInf (x * q * q) q :=
    inf_succ hq _
  rw [cFtl, cFtl, cF_fe hq0 hq hx1 hx2, eA]
  generalize qPochhammerInf x⁻¹ q = A at hA ⊢
  generalize qPochhammerInf (x * q * q) q = C at eB ⊢
  rw [eB] at hB ⊢
  have hC : C ≠ 0 := right_ne_zero_of_mul hB
  field_simp
  ring

/-- (c) over `ℂ`, second relation: `F̃(1/x) = −x·F̃(x)` for `x ≠ 0`. -/
theorem cFtl_inv (hq : ‖q‖ < 1) {x : ℂ} (hx0 : x ≠ 0) : cFtl q x⁻¹ = -x * cFtl q x := by
  rw [cFtl, cFtl, inv_inv, cF_inv, inf_succ hq x, inf_succ hq x⁻¹]
  field_simp
  ring

lemma differentiable_qinf_comp (hq : ‖q‖ < 1) {f : ℂ → ℂ} {s : Set ℂ}
    (hf : DifferentiableOn ℂ f s) : DifferentiableOn ℂ (fun x ↦ qPochhammerInf (f x) q) s :=
  (differentiable_qPochhammerInf hq).comp_differentiableOn hf

lemma differentiableOn_cFtl (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (cFtl q) (annulusQ q) := by
  have h0 : ∀ x ∈ annulusQ q, x ≠ 0 := fun x hx ↦ mem_annulus_ne hx
  refine DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) (differentiableOn_cF hq0 hq)
  · exact differentiable_qinf_comp hq (differentiableOn_inv.mono fun x hx ↦ h0 x hx)
  · exact differentiable_qinf_comp hq (differentiableOn_id.mul_const q)

end MockTheta.V92C
