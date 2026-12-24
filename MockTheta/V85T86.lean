module

public import MockTheta.Theorem31
public import QSeries.Identities.QGauss
public import MockTheta.ForMathlib.ValuedStrong
public import MockTheta.ForMathlib.PowerSeriesHasSum
import Mathlib.Tactic

/-!
# v85 Theorem 86: the termwise image of Theorem 32 at `q = 1/Q`

The member `𝒢(z; q) = Σ zⁿ q^{n(n+1)/2} (q;q)ₙ` of the family (`y = q`) on the other side
`Q = 1/q`. We work in `K⸨X⸩` with `Q^{1/4} = X` (`pp`), so `Q = X⁴`; powers of `ζ` are formal
(power series in `ζ` over `K⸨X⸩`) for (a), (b), and `ζ ∈ K⸨X⸩` for (c). Notation of v85:

* `Hi(ζ) = Σ (−ζ)ⁿ Q^{(n²+2n)/4}/(Q;Q)ₙ` (`ve_Hi`);
* `t_n = Σ_{j>n} (−1)ʲ Q^{j(j+1)/2}/(Q;Q)_j` (`ve_t`), tails of Euler's series for `(Q;Q)∞`;
* `Tt(ζ) = Σ ζⁿ Q^{−n(n+2)/4} t_n` (`ve_Tt`), `Θ(ζ) = Σ ζⁿ Q^{−n(n+2)/4}` (`ve_Theta`);
* `𝒯°(ζ) = (Q;Q)∞·Θ(ζ) − Tt(ζ)` (`ve_To`).

(a) and (b) are Theorem 32 at `p = 1/Q^{1/4}`, `y = q = 1/Q` (`MockTheta/Theorem32.lean`), with
Euler's identity for the partial sums. (c) is the algebra of v85 from the evaluated (b).
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V85

open MockTheta.Theorem31

variable {K : Type*} [Field K]

/-! ### `(1/q; 1/q)ₙ` -/

lemma ve_poch_inv {q : K⸨X⸩} (hq : q ≠ 0) (n : ℕ) :
    (q⁻¹; q⁻¹)_n = (-1) ^ n * (q ^ ((n + 1).choose 2))⁻¹ * (q; q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ih, Nat.choose_succ_succ' (n + 1),
      Nat.choose_one_right]
    have : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq
    simp only [inv_pow]
    field_simp
    ring

/-! ### The series -/

/-- `Q = X⁴`, with `X = Q^{1/4}`. -/
noncomputable abbrev ve_Q : K⸨X⸩ := (pp : K⸨X⸩) ^ 4

/-- `Hi(ζ) = Σ (−ζ)ⁿ Q^{(n²+2n)/4}/(Q;Q)ₙ`. -/
noncomputable def ve_Hi : K⸨X⸩⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + 2 * n) / (ve_Q; ve_Q)_n

/-- The terms `(−1)ʲ Q^{j(j+1)/2}/(Q;Q)_j` of Euler's series for `(Q;Q)∞`. -/
noncomputable def ve_eu (j : ℕ) : K⸨X⸩ :=
  (-1) ^ j * ve_Q ^ ((j + 1).choose 2) / (ve_Q; ve_Q)_j

/-- The tails `t_n = Σ_{j>n} (−1)ʲ Q^{j(j+1)/2}/(Q;Q)_j`. -/
noncomputable def ve_t (n : ℕ) : K⸨X⸩ := ∑' k : ℕ, ve_eu (k + (n + 1))

/-- `Θ(ζ) = Σ ζⁿ Q^{−n(n+2)/4}`, formal. -/
noncomputable def ve_Theta : K⸨X⸩⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((pp : K⸨X⸩) ^ (n * (n + 2)))⁻¹

/-- `Tt(ζ) = Σ ζⁿ Q^{−n(n+2)/4} t_n`. -/
noncomputable def ve_Tt : K⸨X⸩⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((pp : K⸨X⸩) ^ (n * (n + 2)))⁻¹ * ve_t n

/-- `(Q;Q)∞`. -/
noncomputable abbrev ve_E : K⸨X⸩ := (ve_Q; ve_Q)_∞

/-- `𝒯°(ζ) = (Q;Q)∞·Θ(ζ) − Tt(ζ)`. -/
noncomputable def ve_To : K⸨X⸩⟦X⟧ := C ve_E * ve_Theta - ve_Tt

/-- `Σ_{n≥0} (−z)ⁿ Q^{−n(n+1)} (Q;Q)ₙ` at `z = −ζ²`, as a power series in `ζ`. -/
noncomputable def ve_lhs : K⸨X⸩⟦X⟧ :=
  PowerSeries.mk fun N ↦
    if Even N then (ve_Q ^ ((N / 2) * (N / 2 + 1)))⁻¹ * (ve_Q; ve_Q)_(N / 2) else 0

/-! ### Euler's identity and the partial sums -/

lemma ve_hasSum_eu : HasSum (ve_eu (K := K)) ve_E := by
  have hq : IsTopologicallyNilpotent (ve_Q : K⸨X⸩) :=
    QSeries.Identities.isTopologicallyNilpotent_of_valuation_le
      (by rw [v_pp_pow, exp_le_exp]; norm_num)
  have h := hasSum_qPochhammerInf (ve_Q : K⸨X⸩) hq
  refine h.congr_fun fun k ↦ ?_
  have hk := qPoch_ne_zero (K := K) k
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr hk).bInv_eq_inv_unit, ve_eu,
    Nat.choose_succ_succ', Nat.choose_one_right]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  rw [neg_pow, pow_add]
  field_simp
  rw [neg_pow]
  ring

lemma ve_E_sub_t (n : ℕ) : (ve_E : K⸨X⸩) - ve_t n = ∑ j ∈ range (n + 1), ve_eu j := by
  have h := (hasSum_nat_add_iff' (n + 1)).mpr (ve_hasSum_eu (K := K))
  rw [ve_t, h.tsum_eq]
  ring

/-! ### Theorem 32 at `p = Q^{−1/4}`, `y = 1/Q` -/

lemma ve_pinv4 : ((pp : K⸨X⸩)⁻¹) ^ 4 = ve_Q⁻¹ := by rw [inv_pow]

lemma ve_pp4_ne : (ve_Q : K⸨X⸩) ≠ 0 := pow_ne_zero 4 pp_ne_zero

lemma ve_hq : ∀ m, (((pp : K⸨X⸩)⁻¹) ^ 4; ((pp : K⸨X⸩)⁻¹) ^ 4)_m ≠ 0 := by
  intro m
  rw [ve_pinv4, ve_poch_inv ve_pp4_ne]
  have := qPoch_ne_zero (K := K) m
  have := pow_ne_zero ((m + 1).choose 2) (ve_pp4_ne (K := K))
  simp_all

lemma ve_two_choose (m : ℕ) : 4 * (m + 1).choose 2 = 2 * m ^ 2 + 2 * m := by
  have := two_mul_choose_two_succ m; omega

lemma ve_nahmH : nahmH ((pp : K⸨X⸩)⁻¹) = ve_Hi := by
  refine PowerSeries.ext fun m ↦ ?_
  simp only [nahmH, ve_Hi, coeff_mk]
  rw [ve_pinv4, ve_poch_inv ve_pp4_ne, ← pow_mul, ve_two_choose]
  have hp := pp_ne_zero (K := K)
  have hq := qPoch_ne_zero (K := K) m
  have hneg : ((-1 : K⸨X⸩)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  rw [show 2 * m ^ 2 + 2 * m = (m ^ 2 + 2 * m) + m ^ 2 by ring, pow_add, inv_pow]
  field_simp
  linear_combination (-1 : K⸨X⸩) * hneg

lemma ve_one_sub_ne (n : ℕ) : (1 : K⸨X⸩) - ve_Q * ve_Q ^ n ≠ 0 := by
  have := qPoch_ne_zero (K := K) (n + 1)
  rw [qPochhammer_succ'] at this
  exact right_ne_zero_of_mul this

lemma ve_inv_poch (j : ℕ) : (((ve_Q : K⸨X⸩)⁻¹; ve_Q⁻¹)_j)⁻¹ = ve_eu j := by
  rw [ve_poch_inv ve_pp4_ne, ve_eu]
  have := qPoch_ne_zero (K := K) j
  have := pow_ne_zero ((j + 1).choose 2) (ve_pp4_ne (K := K))
  have hneg : ((-1 : K⸨X⸩)) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  field_simp
  linear_combination (-1 : K⸨X⸩) * hneg

lemma ve_partialT (n : ℕ) : partialT ((pp : K⸨X⸩)⁻¹) (((pp : K⸨X⸩)⁻¹) ^ 4) n =
    (ve_Q⁻¹) ^ n * (ve_E - ve_t n) := by
  rw [ve_E_sub_t, partialT, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [ve_pinv4, ← ve_inv_poch, div_eq_mul_inv, mul_assoc, ← mul_assoc _ (_ ^ j),
    pow_sub_mul_pow _ (by omega : j ≤ n)]

lemma ve_calT : calT ((pp : K⸨X⸩)⁻¹) (((pp : K⸨X⸩)⁻¹) ^ 4) = ve_To := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [calT, ve_To, ve_Theta, ve_Tt, coeff_mk, map_sub, coeff_C_mul, ve_partialT]
  have hp := pp_ne_zero (K := K)
  simp only [inv_pow]
  field_simp
  ring

lemma ve_famZeta : famZeta ((pp : K⸨X⸩)⁻¹) (((pp : K⸨X⸩)⁻¹) ^ 4) = ve_lhs := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [famZeta, ve_lhs, coeff_mk]
  split_ifs with hN
  · set m := N / 2
    rw [ve_pinv4, ve_poch_inv ve_pp4_ne]
    have hc : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have he : m * (m + 1) = (m + 1).choose 2 + (m + 1).choose 2 := by
      have := two_mul_choose_two_succ m; rw [← two_mul, this]; ring
    have hneg : ((-1 : K⸨X⸩)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have hQ := ve_pp4_ne (K := K)
    rw [he, hc]
    simp only [inv_pow]
    field_simp
    linear_combination (ve_Q ^ (m.choose 2 + m + (m.choose 2 + m)) * (ve_Q; ve_Q)_m : K⸨X⸩) *
      hneg
  · rfl

/-! ### Theorem 86 (a), (b) -/

/-- **Theorem 86 (a)** (v85): `Σ (−z)ⁿ Q^{−n(n+1)} (Q;Q)ₙ = ½[Hi(−ζ)𝒯°(ζ) + Hi(ζ)𝒯°(−ζ)]` at
`z = −ζ²`, as formal power series in `ζ` (stated without the `½`).

Scope: power series in `ζ` over `K⸨X⸩`, `Q = X⁴`, `Q^{1/4} = X`; `Θ` is the formal (divergent)
partial theta series, `t_n` the tails of Euler's series (`X`-adically convergent).

[formalises: v85 Theorem 86 (a)] -/
theorem theorem86_a :
    C 2 * (ve_lhs : K⸨X⸩⟦X⟧) = rescale (-1) ve_Hi * ve_To + ve_Hi * rescale (-1) ve_To := by
  have h := theorem32_a ((pp : K⸨X⸩)⁻¹) (((pp : K⸨X⸩)⁻¹) ^ 4) (inv_ne_zero pp_ne_zero) ve_hq
  rwa [ve_famZeta, ve_nahmH, ve_calT] at h

/-- `c = ζ Q^{−3/4}` and `ζ′ = ζ Q^{−1/2}`: `Θ(ζ) − c·Θ(ζ′) = 1`. -/
lemma ve_Theta_rel :
    (ve_Theta : K⸨X⸩⟦X⟧) - C (((pp : K⸨X⸩)⁻¹) ^ 3) * X *
      rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Theta = 1 := by
  have hp := pp_ne_zero (K := K)
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · simp [ve_Theta, mul_assoc]
  · rw [map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_rescale]
    simp only [ve_Theta, coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte, inv_pow, ← pow_mul]
    rw [sub_eq_zero, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
    congr 2
    ring

/-- **Theorem 86 (b)** (v85): `Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2`,
`Tt(ζ) − c·Tt(ζ′) = (Q;Q)∞ − Hi(ζ′)` and, formally, `Θ(ζ) − c·Θ(ζ′) = 1`, with `ζ′ = ζQ^{−1/2}`,
`c = ζQ^{−3/4}`.

Scope: as Theorem 86 (a).

[formalises: v85 Theorem 86 (b)] -/
theorem theorem86_b :
    (ve_Hi : K⸨X⸩⟦X⟧) * rescale (-1) (rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi) +
        rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi * rescale (-1) ve_Hi = C 2 ∧
      ve_Tt - C (((pp : K⸨X⸩)⁻¹) ^ 3) * X * rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Tt =
        C ve_E - rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi ∧
      (ve_Theta : K⸨X⸩⟦X⟧) - C (((pp : K⸨X⸩)⁻¹) ^ 3) * X *
        rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Theta = 1 := by
  have hp := pp_ne_zero (K := K)
  refine ⟨?_, ?_, ve_Theta_rel⟩
  · have h := theorem32_c ((pp : K⸨X⸩)⁻¹) (inv_ne_zero hp) ve_hq
    rwa [ve_nahmH] at h
  · have h := theorem32_d ((pp : K⸨X⸩)⁻¹) (((pp : K⸨X⸩)⁻¹) ^ 4) (inv_ne_zero hp)
    rw [ve_calT, ve_nahmH, show ((pp : K⸨X⸩)⁻¹) ^ 4 * (pp⁻¹)⁻¹ = (pp⁻¹) ^ 3 by
      field_simp] at h
    have ht := ve_Theta_rel (K := K)
    have e : (ve_Tt : K⸨X⸩⟦X⟧) = C ve_E * ve_Theta - ve_To := by rw [ve_To]; ring
    rw [e, map_sub, map_mul, rescale_C']
    linear_combination C ve_E * ht - h

/-! ### The relation `H(x) − H(xQ) = xQ^{1/4}H(xQ^{1/2})` of v42 for `Hi` -/

/-- `Hi(ζ) − Hi(ζ/Q) = ζQ^{−1/4}·Hi(ζQ^{−1/2})`, formally. -/
lemma ve_Hi_rel : (ve_Hi : K⸨X⸩⟦X⟧) - rescale (((pp : K⸨X⸩)⁻¹) ^ 4) ve_Hi =
    C ((pp : K⸨X⸩)⁻¹) * X * rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi := by
  have hp := pp_ne_zero (K := K)
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · rw [map_sub, coeff_rescale, pow_zero, one_mul, sub_self]
    simp [mul_assoc]
  · rw [map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_rescale, coeff_rescale]
    simp only [ve_Hi, coeff_mk]
    have hq := qPoch_ne_zero (K := K) n
    have h1 := ve_one_sub_ne (K := K) n
    rw [qPochhammer_succ']
    simp only [inv_pow]
    field_simp
    ring

/-! ### Evaluation at `ζ ∈ K⸨X⸩` -/

lemma ve_exists_le (ζ : K⸨X⸩) : ∃ a : ℤ, Valued.v ζ ≤ exp a := by
  rcases eq_or_ne (Valued.v ζ) 0 with h | h
  · exact ⟨0, by rw [h]; exact zero_le⟩
  · exact ⟨log (Valued.v ζ), (exp_log h).ge⟩

/-- Coefficients with `v ≤ e^{−n²}` give a series that converges at every `ζ`. -/
lemma ve_summ {f : ℕ → K⸨X⸩} (h : ∀ n, Valued.v (f n) ≤ exp (-((n : ℤ) ^ 2))) (ζ : K⸨X⸩) :
    Summable fun n ↦ f n * ζ ^ n := by
  obtain ⟨a, ha⟩ := ve_exists_le ζ
  refine LaurentSeries.summable_of_valuation_le ((|a| + 1) ^ 2) fun n ↦ ?_
  rw [map_mul, map_pow]
  calc Valued.v (f n) * Valued.v ζ ^ n ≤ exp (-((n : ℤ) ^ 2)) * exp a ^ n := by gcongr; exact h n
    _ ≤ _ := by
      rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
      rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
        nlinarith [sq_nonneg (2 * (n : ℤ) - a - 1), sq_nonneg (2 * (n : ℤ) + a - 1)]

lemma ve_v_eu (j : ℕ) : Valued.v (ve_eu j : K⸨X⸩) = exp (-(4 * ((j + 1).choose 2 : ℕ) : ℤ)) := by
  rw [ve_eu, map_div₀, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    v_qPoch, div_one, ← pow_mul, v_pp_pow]
  push_cast; ring_nf

lemma ve_v_t (n : ℕ) : Valued.v (ve_t n : K⸨X⸩) ≤ exp (-(2 * (n + 1) * (n + 2) : ℤ)) := by
  have h := ((hasSum_nat_add_iff' (n + 1)).mpr (ve_hasSum_eu (K := K))).summable.hasSum
  refine LaurentSeries.valuation_le_of_hasSum h _ fun k ↦ ?_
  rw [ve_v_eu, exp_le_exp]
  have := two_mul_choose_two_succ (k + (n + 1))
  have h2 : (((k + (n + 1) + 1).choose 2 : ℕ) : ℤ) * 2 = (k + n + 1) ^ 2 + (k + n + 1) := by
    exact_mod_cast (by rw [mul_comm]; omega : ((k + (n + 1) + 1).choose 2) * 2 =
      (k + n + 1) ^ 2 + (k + n + 1))
  nlinarith

lemma ve_v_Hi (n : ℕ) : Valued.v (coeff n (ve_Hi : K⸨X⸩⟦X⟧)) ≤ exp (-((n : ℤ) ^ 2)) := by
  rw [ve_Hi, coeff_mk, map_div₀, map_mul, map_pow, Valuation.map_neg, map_one, one_pow,
    one_mul, v_qPoch, div_one, v_pp_pow, exp_le_exp]
  push_cast; nlinarith

lemma ve_v_Tt (n : ℕ) : Valued.v (coeff n (ve_Tt : K⸨X⸩⟦X⟧)) ≤ exp (-((n : ℤ) ^ 2)) := by
  rw [ve_Tt, coeff_mk, map_mul, map_inv₀, v_pp_pow]
  calc _ ≤ (exp (-((n * (n + 2) : ℕ) : ℤ)))⁻¹ * exp (-(2 * (n + 1) * (n + 2) : ℤ)) := by
        gcongr; exact ve_v_t n
    _ ≤ _ := by
      rw [← exp_neg, ← exp_add, exp_le_exp]; push_cast; nlinarith

/-- `Hi(ζ)` for `ζ ∈ K⸨X⸩`. -/
noncomputable def ve_HiE (ζ : K⸨X⸩) : K⸨X⸩ := ∑' n, coeff n (ve_Hi : K⸨X⸩⟦X⟧) * ζ ^ n

/-- `Tt(ζ)` for `ζ ∈ K⸨X⸩`. -/
noncomputable def ve_TtE (ζ : K⸨X⸩) : K⸨X⸩ := ∑' n, coeff n (ve_Tt : K⸨X⸩⟦X⟧) * ζ ^ n

lemma ve_hasSum_Hi (ζ : K⸨X⸩) :
    HasSum (fun n ↦ coeff n (ve_Hi : K⸨X⸩⟦X⟧) * ζ ^ n) (ve_HiE ζ) :=
  (ve_summ ve_v_Hi ζ).hasSum

lemma ve_hasSum_Tt (ζ : K⸨X⸩) :
    HasSum (fun n ↦ coeff n (ve_Tt : K⸨X⸩⟦X⟧) * ζ ^ n) (ve_TtE ζ) :=
  (ve_summ ve_v_Tt ζ).hasSum

/-! ### (b) and the relation of v42 at `ζ ∈ K⸨X⸩` -/

/-- `ζ′ = ζQ^{−1/2}` is `b·ζ`. -/
noncomputable abbrev ve_b : K⸨X⸩ := ((pp : K⸨X⸩)⁻¹) ^ 2

/-- `c = ζQ^{−3/4}` is `a₃·ζ`. -/
noncomputable abbrev ve_a3 : K⸨X⸩ := ((pp : K⸨X⸩)⁻¹) ^ 3

lemma ve_F1 (ζ : K⸨X⸩) :
    ve_HiE ζ * ve_HiE (-(ve_b * ζ)) + ve_HiE (ve_b * ζ) * ve_HiE (-ζ) = 2 := by
  have key := (theorem86_b (K := K)).1
  have e1 := ve_hasSum_Hi ζ
  have e2 := hasSum_coeff_rescale_mul_pow_iff.mpr <| hasSum_coeff_rescale_mul_pow_iff.mpr
    (by rw [show ve_b * (-1 * ζ) = -(ve_b * ζ) by ring]; exact ve_hasSum_Hi (-(ve_b * ζ)))
  have e3 := hasSum_coeff_rescale_mul_pow_iff.mpr (ve_hasSum_Hi (ve_b * ζ))
  have e4 := hasSum_coeff_rescale_mul_pow_iff.mpr
    (by rw [show (-1 : K⸨X⸩) * ζ = -ζ by ring]; exact ve_hasSum_Hi (-ζ))
  have lhs := hasSum_coeff_mul_pow_add (hasSum_coeff_mul_pow_mul e1 e2)
    (hasSum_coeff_mul_pow_mul e3 e4)
  rw [key] at lhs
  exact lhs.unique (hasSum_coeff_mul_pow_C 2 ζ)

lemma ve_F2 (ζ : K⸨X⸩) :
    ve_TtE ζ - ve_a3 * ζ * ve_TtE (ve_b * ζ) = ve_E - ve_HiE (ve_b * ζ) := by
  have key := (theorem86_b (K := K)).2.1
  have lhs := hasSum_coeff_mul_pow_sub (ve_hasSum_Tt ζ)
    (hasSum_coeff_mul_pow_mul (hasSum_coeff_mul_pow_mul (hasSum_coeff_mul_pow_C ve_a3 ζ)
      (hasSum_coeff_mul_pow_X ζ)) (hasSum_coeff_rescale_mul_pow_iff.mpr (ve_hasSum_Tt (ve_b * ζ))))
  rw [key] at lhs
  exact lhs.unique (hasSum_coeff_mul_pow_sub (hasSum_coeff_mul_pow_C _ ζ)
    (hasSum_coeff_rescale_mul_pow_iff.mpr (ve_hasSum_Hi (ve_b * ζ))))

lemma ve_F3 (ζ : K⸨X⸩) :
    ve_HiE ζ - ve_HiE (ve_b * (ve_b * ζ)) = (pp : K⸨X⸩)⁻¹ * ζ * ve_HiE (ve_b * ζ) := by
  have key := ve_Hi_rel (K := K)
  have lhs := hasSum_coeff_mul_pow_sub (ve_hasSum_Hi ζ)
    (hasSum_coeff_rescale_mul_pow_iff.mpr (by
      rw [show ((pp : K⸨X⸩)⁻¹) ^ 4 * ζ = ve_b * (ve_b * ζ) by ring]
      exact ve_hasSum_Hi (ve_b * (ve_b * ζ))))
  rw [key] at lhs
  exact lhs.unique (hasSum_coeff_mul_pow_mul (hasSum_coeff_mul_pow_mul
    (hasSum_coeff_mul_pow_C _ ζ) (hasSum_coeff_mul_pow_X ζ))
    (hasSum_coeff_rescale_mul_pow_iff.mpr (ve_hasSum_Hi (ve_b * ζ))))

/-! ### Theorem 86 (c) -/

/-- `𝒯̂ = (Q;Q)∞·Θr − Tt`. -/
noncomputable def ve_That (Θr : K⸨X⸩ → K⸨X⸩) (ζ : K⸨X⸩) : K⸨X⸩ := ve_E * Θr ζ - ve_TtE ζ

/-- `Ĝ = ½[Hi(−ζ)·𝒯̂(ζ) + Hi(ζ)·𝒯̂(−ζ)]`, as a function of `ζ` (`z = −ζ²`). -/
noncomputable def ve_Ghat (Θr : K⸨X⸩ → K⸨X⸩) (ζ : K⸨X⸩) : K⸨X⸩ :=
  (ve_HiE (-ζ) * ve_That Θr ζ + ve_HiE ζ * ve_That Θr (-ζ)) / 2

lemma ve_Ghat_neg (Θr : K⸨X⸩ → K⸨X⸩) (ζ : K⸨X⸩) : ve_Ghat Θr (-ζ) = ve_Ghat Θr ζ := by
  simp only [ve_Ghat, neg_neg]; ring

/-- **Theorem 86 (c)** (v85): if `Λ` is closed under `ζ ↦ −ζ` and `ζ ↦ ζQ^{−1/2}` and
`Θr(ζ) − ζQ^{−3/4}·Θr(ζQ^{−1/2}) = 1` on `Λ`, then
`Ĝ(z) = 1 + (z/Q)·Ĝ(z/Q) − (z/Q²)·Ĝ(z/Q²)` for `ζ ∈ Λ`, `z = −ζ²` (`z/Q` is the value at
`ζQ^{−1/2}`, `z/Q²` at `ζ/Q`).

Scope: `ζ ∈ K⸨X⸩` (where `Hi` and `Tt` converge for every `ζ`) instead of `ζ ∈ ℂ^×`, over a
field `K` with `2 ≠ 0`, `Q = X⁴`; `Λ` any subset of `K⸨X⸩` with the two closure properties.

[formalises: v85 Theorem 86 (c)] -/
theorem theorem86_c (hK : (2 : K) ≠ 0) (Λ : Set K⸨X⸩) (hneg : ∀ ζ ∈ Λ, -ζ ∈ Λ)
    (hsh : ∀ ζ ∈ Λ, ve_b * ζ ∈ Λ) (Θr : K⸨X⸩ → K⸨X⸩)
    (hΘ : ∀ ζ ∈ Λ, Θr ζ - ve_a3 * ζ * Θr (ve_b * ζ) = 1) {ζ : K⸨X⸩} (hζ : ζ ∈ Λ) :
    ve_Ghat Θr ζ = 1 + (-ζ ^ 2 / ve_Q) * ve_Ghat Θr (ve_b * ζ) -
      (-ζ ^ 2 / ve_Q ^ 2) * ve_Ghat Θr (ve_b * (ve_b * ζ)) := by
  have h2 : (2 : K⸨X⸩) ≠ 0 := by
    intro h; apply hK; apply HahnSeries.C_injective (Γ := ℤ); rw [map_ofNat, map_zero]; exact h
  have hp := pp_ne_zero (K := K)
  set A := ve_HiE (K := K)
  set T := ve_That Θr
  set G := ve_Ghat Θr
  -- `𝒯̂(ζ) − c·𝒯̂(ζ′) = Hi(ζ′)`
  have F2 : ∀ x ∈ Λ, T x - ve_a3 * x * T (ve_b * x) = A (ve_b * x) := by
    intro x hx
    simp only [T, ve_That]
    linear_combination ve_E * hΘ x hx - ve_F2 x
  -- `Hi(ζ′)·Ĝ(ζ) + c·Hi(ζ)·Ĝ(ζ′) = 𝒯̂(ζ)`
  have S1 : ∀ x ∈ Λ, A (ve_b * x) * G x + ve_a3 * x * A x * G (ve_b * x) = T x := by
    intro x hx
    have f1 := ve_F1 x
    have f2 := F2 x hx
    have f2m := F2 (-x) (hneg x hx)
    rw [show ve_b * -x = -(ve_b * x) by ring] at f2m
    simp only [G, ve_Ghat]
    linear_combination (norm := (field_simp; ring))
      (-(A x * A (-(ve_b * x))) / 2) * f2 + (A x * A (ve_b * x) / 2) * f2m + (T x / 2) * f1
  -- `Hi(ζ′)` times the equation
  have S2 : ∀ x ∈ Λ, A (ve_b * x) * (G x - (1 + (-x ^ 2 / ve_Q) * G (ve_b * x) -
      (-x ^ 2 / ve_Q ^ 2) * G (ve_b * (ve_b * x)))) = 0 := by
    intro x hx
    have s1 := S1 x hx
    have s1' := S1 (ve_b * x) (hsh x hx)
    have f2 := F2 x hx
    have f3 := ve_F3 x
    linear_combination (norm := (field_simp; ring))
      s1 - ve_a3 * x * s1' + f2 - ve_a3 * x * G (ve_b * x) * f3
  have e1 := S2 ζ hζ
  have e2 := S2 (-ζ) (hneg ζ hζ)
  rw [show ve_b * -ζ = -(ve_b * ζ) by ring, show ve_b * -(ve_b * ζ) = -(ve_b * (ve_b * ζ)) by ring,
    neg_sq] at e2
  simp only [G, ve_Ghat_neg] at e2
  have f1 := ve_F1 ζ
  have : (2 : K⸨X⸩) * (G ζ - (1 + (-ζ ^ 2 / ve_Q) * G (ve_b * ζ) -
      (-ζ ^ 2 / ve_Q ^ 2) * G (ve_b * (ve_b * ζ)))) = 0 := by
    linear_combination A ζ * e2 + A (-ζ) * e1 - (G ζ - (1 + (-ζ ^ 2 / ve_Q) * G (ve_b * ζ) -
      (-ζ ^ 2 / ve_Q ^ 2) * G (ve_b * (ve_b * ζ)))) * f1
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)

/-- **Theorem 86** (v85), all three parts: (a) `theorem86_a`, (b) `theorem86_b`,
(c) `theorem86_c`.

Scope: as in the parts: power series in `ζ` over `K⸨X⸩` for (a), (b), `ζ ∈ K⸨X⸩` for (c),
`Q = X⁴`, `2 ≠ 0` in `K`.

[formalises: v85 Theorem 86] -/
theorem theorem86 (hK : (2 : K) ≠ 0) :
    (C 2 * (ve_lhs : K⸨X⸩⟦X⟧) = rescale (-1) ve_Hi * ve_To + ve_Hi * rescale (-1) ve_To) ∧
    ((ve_Hi : K⸨X⸩⟦X⟧) * rescale (-1) (rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi) +
        rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi * rescale (-1) ve_Hi = C 2 ∧
      ve_Tt - C (((pp : K⸨X⸩)⁻¹) ^ 3) * X * rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Tt =
        C ve_E - rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Hi ∧
      (ve_Theta : K⸨X⸩⟦X⟧) - C (((pp : K⸨X⸩)⁻¹) ^ 3) * X *
        rescale (((pp : K⸨X⸩)⁻¹) ^ 2) ve_Theta = 1) ∧
    ∀ (Λ : Set K⸨X⸩), (∀ ζ ∈ Λ, -ζ ∈ Λ) → (∀ ζ ∈ Λ, ve_b * ζ ∈ Λ) →
      ∀ Θr : K⸨X⸩ → K⸨X⸩, (∀ ζ ∈ Λ, Θr ζ - ve_a3 * ζ * Θr (ve_b * ζ) = 1) →
        ∀ ζ ∈ Λ, ve_Ghat Θr ζ = 1 + (-ζ ^ 2 / ve_Q) * ve_Ghat Θr (ve_b * ζ) -
          (-ζ ^ 2 / ve_Q ^ 2) * ve_Ghat Θr (ve_b * (ve_b * ζ)) :=
  ⟨theorem86_a, theorem86_b, fun Λ hn hs Θr hΘ _ hζ ↦ theorem86_c hK Λ hn hs Θr hΘ hζ⟩

end MockTheta.V85
