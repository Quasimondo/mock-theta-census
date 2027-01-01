module

public import MockTheta.T325
public import MockTheta.Z2Cyclic
import Mathlib.Tactic

/-!
# v234 Observation M97 (a): the roots of `T_m(x; ζ)/x`, and the extra zero at `m = 3`

* `n77_f_T_deg`: `T_m(x; q) = P_{m+1}` (`t3_Pp q 1 0 (m + 1)`) has degree `(m + 1)/2` for odd `m`
  and
  `q ≠ 0` (leading coefficient `q^{k(k−1)}`, `k = (m + 1)/2`) and no constant term, so
  `T_m(x; ζ)/x` has `(m − 1)/2` roots in `ℂ` (with multiplicity); over the fractions with odd
  `3 ≤ m ≤ 27` these are `1356` roots (`n77_f_T_roots`).
* `n77_f_m3_extra`: at `m = 3`, `ζ = e^{2πi/3}`, the point `z = −ζ² = e^{iπ/3}` (`z³ = −1`) with
  `w = ζ²` (`|w| = 1`, `w² + w = z^{−3}`) is a zero of `A(1/3; z)` for every `y` with `y³ = w`.
-/

@[expose] public section

open Polynomial Finset Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.T3 MockTheta.Z2

lemma n77_f_Pp_two {A : Type*} [CommRing A] (q a b : A) (n : ℕ) :
    t3_Pp q a b (n + 2) = t3_Pp q a b (n + 1) + X * C q ^ n * t3_Pp q a b n := rfl

lemma n77_f_P_degle {K : Type*} [Field K] (q : K) (n : ℕ) :
    (t3_Pp q 1 0 n).natDegree ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [t3_Pp, t3_P]
    | 1, _ => simp [t3_Pp, t3_P]
    | n + 2, ih =>
      rw [n77_f_Pp_two]
      refine natDegree_add_le_of_degree_le ((ih (n + 1) (by omega)).trans (by omega)) ?_
      rw [show (X * C q ^ n * t3_Pp q 1 0 n : K[X]) = C (q ^ n) * (X * t3_Pp q 1 0 n) by
        rw [C_pow]; ring]
      refine (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_mul_le.trans ?_
      have := ih n (by omega)
      have hX : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
      omega

lemma n77_f_P_lead {K : Type*} [Field K] (q : K) :
    ∀ k, (t3_Pp q 1 0 (2 * k)).coeff k = q ^ (k * (k - 1))
  | 0 => by simp [t3_Pp, t3_P]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, n77_f_Pp_two, coeff_add]
    have hd : (t3_Pp q 1 0 (2 * k + 1)).natDegree < k + 1 := by
      have := n77_f_P_degle q (2 * k + 1); omega
    rw [coeff_eq_zero_of_natDegree_lt hd, zero_add,
      show (X * C q ^ (2 * k) * t3_Pp q 1 0 (2 * k) : K[X]) =
        X * (C (q ^ (2 * k)) * t3_Pp q 1 0 (2 * k)) by rw [C_pow]; ring,
      coeff_X_mul, coeff_C_mul, n77_f_P_lead q k, ← pow_add]
    congr 1
    cases k <;> simp <;> ring

lemma n77_f_P_const {K : Type*} [Field K] (q : K) :
    ∀ n, (t3_Pp q 1 0 (n + 1)).coeff 0 = 0
  | 0 => by simp [t3_Pp, t3_P]
  | n + 1 => by
    rw [n77_f_Pp_two, coeff_add, n77_f_P_const q n, mul_assoc, coeff_X_mul_zero]; simp

/-- `T_m(x; q)` has degree `(m + 1)/2` for odd `m`, `q ≠ 0`, and no constant term. -/
lemma n77_f_T_deg {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {m : ℕ} (hm : Odd m) :
    (t3_Pp q 1 0 (m + 1)).natDegree = (m + 1) / 2 ∧ (t3_Pp q 1 0 (m + 1)).coeff 0 = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
  rw [e]
  refine ⟨?_, by rw [← e]; exact n77_f_P_const q (2 * k + 1)⟩
  have hd := n77_f_P_degle q (2 * (k + 1))
  have hl := n77_f_P_lead q (k + 1)
  rw [show 2 * (k + 1) / 2 = k + 1 by omega] at hd ⊢
  refine le_antisymm hd (le_natDegree_of_ne_zero ?_)
  rw [hl]; exact pow_ne_zero _ hq

/-- `T_m(x; ζ)/x` has `(m − 1)/2` roots (with multiplicity) for odd `m`, `ζ ≠ 0`. -/
lemma n77_f_T_card {ζ : ℂ} (hζ : ζ ≠ 0) {m : ℕ} (hm : Odd m) :
    (divX (t3_Pp ζ 1 0 (m + 1))).roots.card = (m - 1) / 2 := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_divX_eq_natDegree_tsub_one,
    (n77_f_T_deg hζ hm).1]
  obtain ⟨k, rfl⟩ := hm
  omega

/-- The `1356` roots of `T_m(x; ζ)/x`, `ζ = e^{2πih/m}`, over the fractions `h/m`
(`0 < h < m`, `gcd(h, m) = 1`) with odd `3 ≤ m ≤ 27`. -/
theorem n77_f_T_roots :
    ∑ m ∈ (range 28).filter (fun m ↦ m % 2 = 1 ∧ 3 ≤ m),
      ∑ h ∈ (range m).filter (fun h ↦ h.Coprime m),
        (divX (t3_Pp (cexp (2 * Real.pi * I * (h / m))) 1 0 (m + 1))).roots.card = 1356 := by
  rw [sum_congr rfl fun m hm ↦ sum_congr rfl fun h _ ↦ n77_f_T_card (Complex.exp_ne_zero _)
    (Nat.odd_iff.2 (mem_filter.1 hm).2.1)]
  decide

/-- The extra zero at `m = 3` with `|w| = 1`. -/
theorem n77_f_m3_extra {y : ℂ} (hy : y ^ 3 = cexp (2 * Real.pi * I / 3) ^ 2) :
    ‖-cexp (2 * Real.pi * I / 3) ^ 2‖ = 1 ∧ (-cexp (2 * Real.pi * I / 3) ^ 2) ^ 3 = -1 ∧
      ‖cexp (2 * Real.pi * I / 3) ^ 2‖ = 1 ∧
      (cexp (2 * Real.pi * I / 3) ^ 2) ^ 2 + cexp (2 * Real.pi * I / 3) ^ 2 =
        ((-cexp (2 * Real.pi * I / 3) ^ 2) ^ 3)⁻¹ ∧
      zf_Wc 3 (cexp (2 * Real.pi * I / 3)) (-cexp (2 * Real.pi * I / 3) ^ 2) y 0 = 0 := by
  set ζ := cexp (2 * Real.pi * I / 3)
  have hp : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h3 : ζ ^ 3 = 1 := hp.pow_eq_one
  have hs : ζ ^ 2 + ζ + 1 = 0 := by
    have := hp.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ, add_comm, add_left_comm, add_assoc] using this
  have hn : ‖ζ‖ = 1 := hp.norm'_eq_one (by norm_num)
  refine ⟨by simp [hn], by linear_combination (-ζ ^ 3 - 1) * h3, by simp [hn], ?_, ?_⟩
  · have : (-ζ ^ 2) ^ 3 = -1 := by linear_combination (-ζ ^ 3 - 1) * h3
    rw [this, inv_neg, inv_one]; linear_combination ζ * h3 + hs
  · simp only [zf_Wc, zf_cc, sum_range_succ, range_zero, sum_empty, Int.cast_zero, zero_mul,
      zpow_zero, mul_one, Nat.cast_ofNat]
    linear_combination (y * ζ ^ 10 + ζ ^ 9 + ζ ^ 8) * hy +
      ((y * ζ ^ 10 + ζ ^ 9 + ζ ^ 8) +
        (y ^ 2 * ζ ^ 5 - y ^ 2 * ζ ^ 4 - y * ζ ^ 9 + y * ζ ^ 7 - y * ζ ^ 6 + y * ζ ^ 4 -
          y * ζ ^ 3 - ζ ^ 8 - ζ ^ 7 + ζ ^ 6 - ζ ^ 4 + ζ ^ 3 - ζ + 1)) * hs

end MockTheta.N77
