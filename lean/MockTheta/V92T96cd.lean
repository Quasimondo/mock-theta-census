module

public import MockTheta.V92T96
public import QSeries.Identities.SeriesInT
import Mathlib.Tactic

/-!
# v92 Theorem 96 (c), (d) and Theorem 95 (v): the formal part

Setting of `MockTheta/V92T96.lean`: `Q = X⁴` in `K⸨X⸩`, the annulus `v(x) = e^t`, `|t| ≤ 3`.
`F̃(x) = (1/x;Q)∞(xQ;Q)∞·F(x)` (`ve_Ftl`) and the series
`G(x) = Σ_{k≥0} f_k·(x^k − x^{−k−1})` (`ve_Gs`), which converges at every `x ≠ 0`. That `F̃ = G`
on the annulus (the continuation of `F̃`) is the analytic input of the text; it is not proved here.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85 QSeries.Identities

variable {K : Type*} [Field K]

/-! ### (c): the functional equations of `F̃` on the annulus -/

/-- `F̃(x) = (1/x;Q)∞(xQ;Q)∞·F(x)`. -/
noncomputable def ve_Ftl (x : K⸨X⸩) : K⸨X⸩ :=
  (x⁻¹; (ve_Q : K⸨X⸩))_∞ * (x * ve_Q; (ve_Q : K⸨X⸩))_∞ * ve_F x

/-- `(a;Q)∞ = (1 − a)(aQ;Q)∞`. -/
lemma ve_inf_succ (a : K⸨X⸩) :
    (a; (ve_Q : K⸨X⸩))_∞ = (1 - a) * (a * ve_Q; (ve_Q : K⸨X⸩))_∞ := by
  have h := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := a) 1 (ve_tn (K := K))
  rw [qPochhammer_one, pow_one] at h
  exact h

lemma ve_unit_of_v {a : K⸨X⸩} (ha : Valued.v a ≤ exp (-1)) :
    (a; (ve_Q : K⸨X⸩))_∞ ≠ 0 :=
  (isUnit_qPochhammerInf (isTopologicallyNilpotent_of_valuation_le ha) ve_tn).ne_zero

lemma ve_x_ne {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) : x ≠ 0 := by
  intro h; rw [h, map_zero] at hx; exact exp_ne_zero hx.symm

/-- (c), first relation on the overlap `1 ≤ t ≤ 3`:
`F̃(xQ) + x·F̃(x) = (Q)∞·[(1/x;Q)∞ − (xQ;Q)∞]`. -/
lemma ve_Ftl_fe {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    ve_Ftl (x * ve_Q) + x * ve_Ftl x =
      ve_E * ((x⁻¹; (ve_Q : K⸨X⸩))_∞ - (x * ve_Q; (ve_Q : K⸨X⸩))_∞) := by
  have hx0 := ve_x_ne hx
  have hQ := ve_pp4_ne (K := K)
  have hp := pp_ne_zero (K := K)
  have hvi : Valued.v x⁻¹ ≤ exp (-1) := by
    rw [map_inv₀, hx, ← exp_neg, exp_le_exp]; omega
  have hvq : Valued.v (x * ve_Q) ≤ exp (-1) := by
    rw [map_mul, hx, ve_Q, v_pp_pow, ← exp_add, exp_le_exp]; push_cast; omega
  have hA := ve_unit_of_v hvi
  have hB := ve_unit_of_v hvq
  have h1 : (1 : K⸨X⸩) - x * ve_Q ≠ 0 := by
    intro h
    have := Valuation.map_one_sub_of_lt (Valued.v (R := K⸨X⸩)) (x := x * ve_Q)
      (hvq.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num))
    rw [h, map_zero] at this; exact zero_ne_one this
  have eA : ((x * ve_Q)⁻¹; (ve_Q : K⸨X⸩))_∞ = (1 - (x * ve_Q)⁻¹) * (x⁻¹; (ve_Q : K⸨X⸩))_∞ := by
    rw [ve_inf_succ, show (x * ve_Q)⁻¹ * ve_Q = x⁻¹ by field_simp]
  have eB : (x * ve_Q; (ve_Q : K⸨X⸩))_∞ = (1 - x * ve_Q) * (x * ve_Q * ve_Q; (ve_Q : K⸨X⸩))_∞ :=
    ve_inf_succ _
  rw [ve_Ftl, ve_Ftl, theorem96_b hx ht1 ht3, eA]
  generalize (x⁻¹; (ve_Q : K⸨X⸩))_∞ = A at hA ⊢
  generalize (x * ve_Q * ve_Q; (ve_Q : K⸨X⸩))_∞ = C at eB ⊢
  rw [eB] at hB ⊢
  have hC : C ≠ 0 := right_ne_zero_of_mul hB
  field_simp
  ring

/-- (c), second relation on the annulus: `F̃(1/x) = −x·F̃(x)`. -/
lemma ve_Ftl_inv {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht : |t| ≤ 3) :
    ve_Ftl x⁻¹ = -x * ve_Ftl x := by
  have hx0 := ve_x_ne hx
  have hF := (theorem96_a hx ht).2.1
  rw [ve_Ftl, ve_Ftl, inv_inv, hF, ve_inf_succ x, ve_inf_succ x⁻¹]
  field_simp
  ring

/-! ### The coefficients `f_k` and the series `G` -/

/-- `Q^{m²}(Q^{m+1};Q)∞` at `m = k + 1 + i`. -/
noncomputable def ve_ρt (k i : ℕ) : K⸨X⸩ :=
  ve_Q ^ ((k + 1 + i) ^ 2) * (ve_E / (ve_Q; ve_Q)_(k + 1 + i))

/-- `ρ_k = Σ_{m>k} Q^{m²}(Q^{m+1};Q)∞`. -/
noncomputable def ve_ρ (k : ℕ) : K⸨X⸩ := ∑' i, ve_ρt k i

/-- `f_k = (−1)ᵏQ^{−k(k+1)/2}·ρ_k`. -/
noncomputable def ve_fk (k : ℕ) : K⸨X⸩ := (-1) ^ k * (ve_Q ^ ((k + 1).choose 2))⁻¹ * ve_ρ k

lemma ve_v_ρt (k i : ℕ) :
    Valued.v (ve_ρt (K := K) k i) ≤ exp (-((4 * (k + 1 + i) ^ 2 : ℕ) : ℤ)) := by
  rw [ve_ρt, map_mul, map_div₀, v_qPoch, div_one, ve_v_Qpow]
  calc _ ≤ exp (-((4 * (k + 1 + i) ^ 2 : ℕ) : ℤ)) * 1 := by gcongr; exact ve_v_E
    _ = _ := mul_one _

lemma ve_hasSum_ρ (k : ℕ) : HasSum (ve_ρt (K := K) k) (ve_ρ k) :=
  (LaurentSeries.summable_of_valuation_le 0 fun i ↦ (ve_v_ρt k i).trans (exp_le_exp.mpr (by
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i), (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]))).hasSum

lemma ve_v_ρ (k : ℕ) : Valued.v (ve_ρ (K := K) k) ≤ exp (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) :=
  LaurentSeries.valuation_le_of_hasSum (ve_hasSum_ρ k) _ fun i ↦ (ve_v_ρt k i).trans
    (exp_le_exp.mpr (by
      push_cast; nlinarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i), (Nat.cast_nonneg k : (0 : ℤ) ≤ k)]))

/-- `ρ_k = Q^{(k+1)²}(Q^{k+2};Q)∞ + ρ_{k+1}`. -/
lemma ve_ρ_succ (k : ℕ) : ve_ρ (K := K) k = ve_ρt k 0 + ve_ρ (k + 1) := by
  have h := ve_hasSum_ρ (K := K) k
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton] at h
  have e := h.unique ((ve_hasSum_ρ (k + 1)).congr_fun fun i ↦ by
    simp only [ve_ρt]; rw [show k + 1 + (i + 1) = k + 1 + 1 + i by ring])
  linear_combination e

lemma ve_choose2 (k : ℕ) : 2 * (k + 1).choose 2 = k * (k + 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd]
  simp [mul_comm]

lemma ve_v_fk (k : ℕ) : Valued.v (ve_fk (K := K) k) ≤ exp (-(2 * ((k : ℤ) + 1) * (k + 2))) := by
  rw [ve_fk, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_inv₀,
    ve_v_Qpow, ← exp_neg]
  calc _ ≤ exp (-(-((4 * (k + 1).choose 2 : ℕ) : ℤ))) * exp (-((4 * (k + 1) ^ 2 : ℕ) : ℤ)) := by
        gcongr; exact ve_v_ρ k
    _ = _ := by
      rw [← exp_add]; congr 1
      have := ve_choose2 k
      have h2 : ((2 * (k + 1).choose 2 : ℕ) : ℤ) = ((k * (k + 1) : ℕ) : ℤ) := by rw [this]
      push_cast at h2 ⊢
      nlinarith

/-- The terms `f_k·(x^k − x^{−k−1})` of `G`. -/
noncomputable def ve_Gt (x : K⸨X⸩) (k : ℕ) : K⸨X⸩ :=
  ve_fk k * (x ^ (k : ℤ) - x ^ (-(k : ℤ) - 1))

/-- `G(x) = Σ_{k≥0} f_k·(x^k − x^{−k−1})`. -/
noncomputable def ve_Gs (x : K⸨X⸩) : K⸨X⸩ := ∑' k, ve_Gt x k

lemma ve_v_fk_zpow {x : K⸨X⸩} {s : ℤ} (hx : Valued.v x = exp s) (k : ℕ) (m : ℤ)
    (hm : |m| ≤ k + 1) : Valued.v (ve_fk (K := K) k * x ^ m) ≤ exp (-(k : ℤ) + s ^ 2) := by
  rw [map_mul, map_zpow₀, hx, ← exp_zsmul, smul_eq_mul]
  calc _ ≤ exp (-(2 * ((k : ℤ) + 1) * (k + 2))) * exp (m * s) := by gcongr; exact ve_v_fk k
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have h1 : m * s ≤ (k + 1) * |s| := by
        calc m * s ≤ |m * s| := le_abs_self _
          _ = |m| * |s| := abs_mul _ _
          _ ≤ (k + 1) * |s| := by gcongr
      have h2 : (0 : ℤ) ≤ k := by positivity
      nlinarith [sq_abs s, abs_nonneg s, sq_nonneg (|s| - ((k : ℤ) + 1))]

lemma ve_v_Gt {x : K⸨X⸩} {s : ℤ} (hx : Valued.v x = exp s) (k : ℕ) :
    Valued.v (ve_Gt x k) ≤ exp (-(k : ℤ) + s ^ 2) := by
  rw [ve_Gt, mul_sub]
  refine Valuation.map_sub_le _ (ve_v_fk_zpow hx k _ ?_) (ve_v_fk_zpow hx k _ ?_)
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_le]; constructor <;> omega

lemma ve_exists_v {x : K⸨X⸩} (hx : x ≠ 0) : ∃ s : ℤ, Valued.v x = exp s :=
  ⟨log (Valued.v x), (exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩

/-- `G` converges at every `x ≠ 0`: the formal counterpart of "holomorphic on `ℂ ∖ {0}`". -/
lemma ve_hasSum_Gs {x : K⸨X⸩} (hx : x ≠ 0) : HasSum (ve_Gt x) (ve_Gs x) := by
  obtain ⟨s, hs⟩ := ve_exists_v hx
  exact (LaurentSeries.summable_of_valuation_le _ (ve_v_Gt hs)).hasSum

/-! ### The functional equations of `G` -/

/-- `Q^{k+1}f_{k+1} + f_k = −(Q)∞(−1)^{k+1}Q^{(k+1)(k+2)/2}/(Q)_{k+1}`. -/
lemma ve_fk_rec (k : ℕ) : ve_Q ^ (k + 1) * ve_fk (K := K) (k + 1) + ve_fk k =
    -ve_E * ((-1) ^ (k + 1) * ve_Q ^ ((k + 2).choose 2) / (ve_Q; ve_Q)_(k + 1)) := by
  have hQ := ve_pp4_ne (K := K)
  have hp := pp_ne_zero (K := K)
  have hc := qPoch_ne_zero (K := K) (k + 1)
  have hr := ve_ρ_succ (K := K) k
  have e1 : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have e2 : (k + 1) ^ 2 = (k + 1).choose 2 + (k + 2).choose 2 := by
    have := ve_choose2 k; rw [e1]; nlinarith
  rw [ve_fk, ve_fk, show k + 1 + 1 = k + 2 by ring, hr, ve_ρt, add_zero, e2]
  simp only [e1, pow_add]
  field_simp
  ring

/-- Euler: `(a;Q)∞ = Σ_k (−1)ᵏaᵏQ^{k(k−1)/2}/(Q)_k`. -/
lemma ve_euler (a : K⸨X⸩) : HasSum (fun k : ℕ ↦ (-1) ^ k * a ^ k * ve_Q ^ (k.choose 2) /
    (ve_Q; ve_Q)_k) ((a; (ve_Q : K⸨X⸩))_∞) := by
  refine (hasSum_qPochhammerInf a ve_tn).congr_fun fun k ↦ ?_
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr (qPoch_ne_zero (K := K) k)).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  rw [neg_pow]
  ring

lemma ve_summ_fz {x : K⸨X⸩} (hx : x ≠ 0) (g : ℕ → ℤ) (hg : ∀ k, |g k| ≤ k + 1) :
    Summable fun k ↦ ve_fk (K := K) k * x ^ g k := by
  obtain ⟨s, hs⟩ := ve_exists_v hx
  exact LaurentSeries.summable_of_valuation_le _ fun k ↦ ve_v_fk_zpow hs k _ (hg k)

/-- `G(xQ) + x·G(x) = (Q)∞·[(1/x;Q)∞ − (xQ;Q)∞]` for every `x ≠ 0`. -/
lemma ve_Gs_fe {x : K⸨X⸩} (hx : x ≠ 0) :
    ve_Gs (x * ve_Q) + x * ve_Gs x =
      ve_E * ((x⁻¹; (ve_Q : K⸨X⸩))_∞ - (x * ve_Q; (ve_Q : K⸨X⸩))_∞) := by
  have hQ := ve_pp4_ne (K := K)
  have hp := pp_ne_zero (K := K)
  set y := x * ve_Q with hyd
  have hy : y ≠ 0 := mul_ne_zero hx hQ
  have h1 := (ve_summ_fz hy (fun k ↦ (k : ℤ)) fun k ↦ by simp).hasSum
  have h2 := (ve_summ_fz hy (fun k ↦ -(k : ℤ) - 1) fun k ↦ by
    rw [abs_le]; constructor <;> omega).hasSum
  have h3 := (ve_summ_fz hx (fun k ↦ (k : ℤ) + 1) fun k ↦ by
    rw [abs_of_nonneg (by positivity)]).hasSum
  have h4 := (ve_summ_fz hx (fun k ↦ -(k : ℤ)) fun k ↦ by simp).hasSum
  set S1 := ∑' k, ve_fk (K := K) k * y ^ (k : ℤ)
  set S2 := ∑' k, ve_fk (K := K) k * y ^ (-(k : ℤ) - 1)
  set S3 := ∑' k, ve_fk (K := K) k * x ^ ((k : ℤ) + 1)
  set S4 := ∑' k, ve_fk (K := K) k * x ^ (-(k : ℤ))
  have eG1 : ve_Gs y = S1 - S2 :=
    (ve_hasSum_Gs hy).unique ((h1.sub h2).congr_fun fun k ↦ by rw [ve_Gt]; ring)
  have eG2 : x * ve_Gs x = S3 - S4 :=
    ((ve_hasSum_Gs hx).mul_left x).unique ((h3.sub h4).congr_fun fun k ↦ by
      rw [ve_Gt, zpow_add_one₀ hx, show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring,
        zpow_add₀ hx, zpow_neg_one]
      field_simp)
  -- the positive powers
  have hP : S1 - ve_fk 0 + S3 = -ve_E * ((y; (ve_Q : K⸨X⸩))_∞ - 1) := by
    have a1 := h1
    rw [← hasSum_nat_add_iff' 1] at a1
    have a2 := ve_euler y
    rw [← hasSum_nat_add_iff' 1] at a2
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zpow_zero, mul_one,
      pow_zero, Nat.choose_zero_succ, qPochhammer_zero, div_one] at a1 a2
    refine (a1.add h3).unique ((a2.mul_left (-ve_E)).congr_fun fun k ↦ ?_)
    have r := ve_fk_rec (K := K) k
    rw [show (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring, pow_add] at r
    rw [zpow_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hyd,
      mul_pow]
    linear_combination x ^ (k + 1) * r
  -- the negative powers
  have hN : S2 - ve_fk 0 + S4 = -ve_E * ((x⁻¹; (ve_Q : K⸨X⸩))_∞ - 1) := by
    have a4 := h4
    rw [← hasSum_nat_add_iff' 1] at a4
    have a2 := ve_euler x⁻¹
    rw [← hasSum_nat_add_iff' 1] at a2
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, zpow_zero,
      mul_one, pow_zero, Nat.choose_zero_succ, qPochhammer_zero, div_one] at a4 a2
    have := (h2.add a4).unique ((a2.mul_left (-ve_E)).congr_fun fun k ↦ ?_)
    · linear_combination this
    have r := ve_fk_rec (K := K) k
    have e1 : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [e1, pow_add] at r
    have hQk : (ve_Q : K⸨X⸩) ^ (k + 1) ≠ 0 := pow_ne_zero _ hQ
    have r' : ve_fk (K := K) (k + 1) + (ve_Q ^ (k + 1))⁻¹ * ve_fk k = -ve_E * ((-1) ^ (k + 1) *
        ve_Q ^ ((k + 1).choose 2) / (ve_Q; ve_Q)_(k + 1)) := by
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
lemma ve_Gs_inv {x : K⸨X⸩} (hx : x ≠ 0) : ve_Gs x⁻¹ = -x * ve_Gs x :=
  (ve_hasSum_Gs (inv_ne_zero hx)).unique (((ve_hasSum_Gs hx).mul_left (-x)).congr_fun fun k ↦ by
    rw [ve_Gt, ve_Gt, inv_zpow', inv_zpow',
      show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring, zpow_add_one₀ hx,
      show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring, zpow_add₀ hx, zpow_neg_one]
    field_simp
    ring)

/-! ### (d): the values `G(Qⁱ)` -/

lemma ve_Gs_one : ve_Gs (1 : K⸨X⸩) = 0 := by
  rw [ve_Gs]; simp [ve_Gt]

lemma ve_inf_Qneg (i : ℕ) : (((ve_Q : K⸨X⸩) ^ i)⁻¹; (ve_Q : K⸨X⸩))_∞ = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (i + 1) ve_tn, qPochhammer_succ',
    inv_mul_cancel₀ (pow_ne_zero _ ve_pp4_ne), sub_self, mul_zero, zero_mul]

/-- (d): `G(Q^{i+1}) = (−1)^{i+1}Q^{i(i+1)/2}(Q)∞²·H_i` for `i ≥ 0` (the text's `F̃(Qⁱ)`,
`i ≥ 1`). -/
lemma ve_Gs_Qpow (i : ℕ) : ve_Gs ((ve_Q : K⸨X⸩) ^ (i + 1)) =
    (-1) ^ (i + 1) * ve_Q ^ ((i + 1).choose 2) * ve_E ^ 2 * ve_H i := by
  have hQ := ve_pp4_ne (K := K)
  have hp := pp_ne_zero (K := K)
  have hfe : ∀ j : ℕ, ve_Gs ((ve_Q : K⸨X⸩) ^ (j + 1)) + ve_Q ^ j * ve_Gs (ve_Q ^ j) =
      -(ve_E ^ 2 / (ve_Q; ve_Q)_j) := fun j ↦ by
    have h := ve_Gs_fe (pow_ne_zero j hQ)
    rw [← pow_succ, ve_inf_Qneg, ve_pinf] at h
    rw [h]; ring
  induction i with
  | zero =>
    have h := hfe 0
    simp only [pow_zero, ve_Gs_one, mul_zero, add_zero, qPochhammer_zero, div_one] at h
    rw [h, ve_H]
    simp [ve_h]
  | succ i ih =>
    have h := hfe (i + 1)
    rw [ih] at h
    have hc := qPoch_ne_zero (K := K) (i + 1)
    have e1 : (i + 1 + 1).choose 2 = (i + 1).choose 2 + (i + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hG : ve_Gs ((ve_Q : K⸨X⸩) ^ (i + 1 + 1)) = -(ve_E ^ 2 / (ve_Q; ve_Q)_(i + 1)) -
        ve_Q ^ (i + 1) * ((-1) ^ (i + 1) * ve_Q ^ ((i + 1).choose 2) * ve_E ^ 2 * ve_H i) := by
      linear_combination h
    have eH : ve_H (K := K) (i + 1) = ve_H i + ve_h (i + 1) := by
      simp only [ve_H, Finset.sum_range_succ]
    rw [hG, eH, ve_h, e1,
      pow_add (ve_Q : K⸨X⸩) ((i + 1).choose 2) (i + 1), pow_succ (-1 : K⸨X⸩) (i + 1)]
    have hs : ((-1 : K⸨X⸩) ^ (i + 1)) * (-1) ^ (i + 1) = 1 := by
      rw [← mul_pow]; norm_num
    generalize ve_H (K := K) i = H
    generalize (-1 : K⸨X⸩) ^ (i + 1) = sg at hs ⊢
    field_simp
    linear_combination ve_E ^ 2 * hs

/-! ### Form (v) of Theorem 95: the exchange of sums -/

/-- `J_m = Σ_{k=0}^{m−1} (−1)ᵏ(2k+1)Q^{−k(k+1)/2}`. -/
noncomputable def ve_J (m : ℕ) : K⸨X⸩ :=
  ∑ k ∈ Finset.range m, (-1) ^ k * ((2 * k + 1 : ℕ) : K⸨X⸩) * (ve_Q ^ ((k + 1).choose 2))⁻¹

lemma ve_v_nat (n : ℕ) : Valued.v ((n : ℕ) : K⸨X⸩) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact Valuation.map_add_le _ ih (by simp)

/-- The terms `(2k+1)(−1)ᵏQ^{−k(k+1)/2}·Q^{m²}(Q^{m+1};Q)∞` at `m = k + 1 + i`. -/
noncomputable def ve_vt (p : ℕ × ℕ) : K⸨X⸩ :=
  ((2 * p.1 + 1 : ℕ) : K⸨X⸩) * ((-1) ^ p.1 * (ve_Q ^ ((p.1 + 1).choose 2))⁻¹ * ve_ρt p.1 p.2)

lemma ve_v_vt (p : ℕ × ℕ) : Valued.v (ve_vt (K := K) p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ)) := by
  rw [ve_vt, map_mul, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    map_inv₀, ve_v_Qpow, ← exp_neg]
  calc _ ≤ 1 * (exp (-(-((4 * (p.1 + 1).choose 2 : ℕ) : ℤ))) *
        exp (-((4 * (p.1 + 1 + p.2) ^ 2 : ℕ) : ℤ))) := by
        gcongr
        · exact ve_v_nat _
        · exact ve_v_ρt _ _
    _ ≤ _ := by
      rw [one_mul, ← exp_add, exp_le_exp]
      have := ve_choose2 p.1
      have h2 : ((2 * (p.1 + 1).choose 2 : ℕ) : ℤ) = ((p.1 * (p.1 + 1) : ℕ) : ℤ) := by rw [this]
      push_cast at h2 ⊢
      nlinarith [(Nat.cast_nonneg p.1 : (0 : ℤ) ≤ p.1), (Nat.cast_nonneg p.2 : (0 : ℤ) ≤ p.2)]

/-- `Σ_k (2k+1)f_k = (Q)∞·Σ_{m≥1} Q^{m²}J_m/(Q)_m` (the step "inserting `f_k` and exchanging the
sums" of the proof of (d)). -/
lemma ve_exchange :
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : K⸨X⸩) * ve_fk k)
      (ve_E * ∑' m : ℕ, ve_Q ^ ((m + 1) ^ 2) * ve_J (m + 1) / (ve_Q; ve_Q)_(m + 1)) := by
  have hs : Summable (ve_vt (K := K)) := ve_summable_prod ve_v_vt
  have h1 := hs.hasSum.prod_fiberwise fun k ↦ ((ve_hasSum_ρ (K := K) k).mul_left
    (((2 * k + 1 : ℕ) : K⸨X⸩) * ((-1) ^ k * (ve_Q ^ ((k + 1).choose 2))⁻¹))).congr_fun
      fun i ↦ by simp only [ve_vt]; ring
  have h2 : HasSum (fun x : ℕ × ℕ ↦ ve_vt (K := K) x.swap) (∑' p, ve_vt (K := K) p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  have h3 := hasSum_regroup 1 one_pos h2
  have e : ∀ m : ℕ, ∑ j ∈ Finset.range (m / 1 + 1), ve_vt (K := K) (m - 1 * j, j).swap =
      ve_E * (ve_Q ^ ((m + 1) ^ 2) * ve_J (m + 1) / (ve_Q; ve_Q)_(m + 1)) := fun m ↦ by
    rw [Nat.div_one, ve_J, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj
    simp only [Prod.swap_prod_mk, ve_vt, ve_ρt, one_mul]
    rw [show j + 1 + (m - j) = m + 1 by omega]
    ring
  have h4 := h3.congr_fun fun m ↦ (e m).symm
  have hsum : Summable fun m : ℕ ↦ ve_Q ^ ((m + 1) ^ 2) * ve_J (K := K) (m + 1) /
      (ve_Q; ve_Q)_(m + 1) := by
    by_cases hE : (ve_E : K⸨X⸩) = 0
    · exact absurd hE (isUnit_qPochhammerInf ve_tn ve_tn).ne_zero
    · exact (h4.summable.mul_left ve_E⁻¹).congr fun m ↦ by field_simp
  have h5 := (hsum.hasSum.mul_left ve_E)
  rw [h4.unique h5] at h1
  simp only [ve_fk] at h1 ⊢
  exact h1.congr_fun fun k ↦ by ring

/-! ### The tagged statements -/

/-- **Theorem 96 (c)** (v92), formal part: `F̃(xQ) + x·F̃(x) = (Q)∞·[(1/x;Q)∞ − (xQ;Q)∞]` on the
overlap `1 < |x| < |Q|⁻¹` of the annulus with its image under `x ↦ xQ`, `F̃(1/x) = −x·F̃(x)` on
the annulus; the series `G(x) = Σ_{k≥0} f_k·(x^k − x^{−k−1})` with
`f_k = (−1)ᵏQ^{−k(k+1)/2}·Σ_{m>k} Q^{m²}(Q^{m+1};Q)∞` converges at every `x ≠ 0` and satisfies
both relations there.

Scope: in `K⸨X⸩`, `Q = X⁴`; the annulus `v(x) = e^t`, `|t| ≤ 3`, the overlap `1 ≤ t ≤ 3`;
`F̃` is `ve_Ftl`, `G` is `ve_Gs`, `f_k` is `ve_fk`. Not included: that `G = F̃` on the annulus,
i.e. that `G` is the continuation of `F̃` (the text reads `f_k` off the Laurent expansion of the
holomorphic function `F̃`; there is no Laurent expansion in the element `x` here).
[formalises: v92 Theorem 96 (c, formal functional equations and the series G)] -/
theorem theorem96_c_formal :
    (∀ (x : K⸨X⸩) (t : ℤ), Valued.v x = exp t → 1 ≤ t → t ≤ 3 →
      ve_Ftl (x * ve_Q) + x * ve_Ftl x =
        ve_E * ((x⁻¹; (ve_Q : K⸨X⸩))_∞ - (x * ve_Q; (ve_Q : K⸨X⸩))_∞)) ∧
    (∀ (x : K⸨X⸩) (t : ℤ), Valued.v x = exp t → |t| ≤ 3 → ve_Ftl x⁻¹ = -x * ve_Ftl x) ∧
    (∀ x : K⸨X⸩, x ≠ 0 → HasSum (ve_Gt x) (ve_Gs x)) ∧
    (∀ x : K⸨X⸩, x ≠ 0 → ve_Gs (x * ve_Q) + x * ve_Gs x =
      ve_E * ((x⁻¹; (ve_Q : K⸨X⸩))_∞ - (x * ve_Q; (ve_Q : K⸨X⸩))_∞)) ∧
    (∀ x : K⸨X⸩, x ≠ 0 → ve_Gs x⁻¹ = -x * ve_Gs x) :=
  ⟨fun _ _ hx h1 h3 ↦ ve_Ftl_fe hx h1 h3, fun _ _ hx ht ↦ ve_Ftl_inv hx ht,
    fun _ hx ↦ ve_hasSum_Gs hx, fun _ hx ↦ ve_Gs_fe hx, fun _ hx ↦ ve_Gs_inv hx⟩

/-- **Theorem 96 (d)** (v92), formal part, for the series `G` of (c): `G(1) = 0`,
`G(Qⁱ) = (−1)ⁱQ^{i(i−1)/2}(Q)∞²·H_{i−1}` for `i ≥ 1`, and
`Σ_{k≥0} (2k+1)·f_k = (Q)∞·Σ_{m≥1} Q^{m²}J_m/(Q)_m` with
`J_m = Σ_{k<m} (−1)ᵏ(2k+1)Q^{−k(k+1)/2}`.

Scope: in `K⸨X⸩`, `Q = X⁴`; `i` written `i + 1`, `m` written `m + 1`; `H` is `ve_H`, `J` is `ve_J`.
`Σ (2k+1)f_k` is `G′(1)` (term-by-term derivative). Not included: that `G` is the continuation
of `F̃` (see `theorem96_c_formal`), the meromorphy of `F`, and `𝔐 = F̃′(1)/(Q)∞²`.
[formalises: v92 Theorem 96 (d, values of G at powers of Q and the sum of (2k+1)f_k)] -/
theorem theorem96_d_formal :
    ve_Gs (1 : K⸨X⸩) = 0 ∧
    (∀ i : ℕ, ve_Gs ((ve_Q : K⸨X⸩) ^ (i + 1)) =
      (-1) ^ (i + 1) * ve_Q ^ ((i + 1).choose 2) * ve_E ^ 2 * ve_H i) ∧
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : K⸨X⸩) * ve_fk k)
      (ve_E * ∑' m : ℕ, ve_Q ^ ((m + 1) ^ 2) * ve_J (m + 1) / (ve_Q; ve_Q)_(m + 1)) :=
  ⟨ve_Gs_one, ve_Gs_Qpow, ve_exchange⟩

/-- **Theorem 95 (v)** (v92), given `𝔐 = F̃′(1)/(Q)∞²`:
`𝔐 = (Q)∞⁻¹·Σ_{m≥1} Q^{m²}J_m/(Q)_m`.

Scope: in `K⸨X⸩`, `Q = X⁴`; the hypothesis is `𝔐·(Q)∞² = Σ_k (2k+1)f_k`, the last clause of
Theorem 96 (d) (`F̃′(1) = G′(1) = Σ (2k+1)f_k` and `F(1) = F̃′(1)/(Q)∞²`), which rests on the
continuation `F̃ = G`; it is not proved here.
[formalises: v92 Theorem 95 (v, given the last clause of Theorem 96 (d))] -/
theorem theorem95_v_of (hM : ve_M * ve_E ^ 2 = ∑' k : ℕ, ((2 * k + 1 : ℕ) : K⸨X⸩) * ve_fk k) :
    ve_M = ve_E⁻¹ * ∑' m : ℕ, ve_Q ^ ((m + 1) ^ 2) * ve_J (K := K) (m + 1) /
      (ve_Q; ve_Q)_(m + 1) := by
  have hE : (ve_E : K⸨X⸩) ≠ 0 := (isUnit_qPochhammerInf ve_tn ve_tn).ne_zero
  rw [ve_exchange.tsum_eq] at hM
  field_simp
  exact mul_left_cancel₀ hE (by linear_combination hM)

end MockTheta.V92
