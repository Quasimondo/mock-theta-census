module

public import MockTheta.R185
import Mathlib.Tactic

/-!
# v186: a tail of the false theta series (Lemma P182) and a single sum (Theorem 192)

`A(z) = Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q)_m = rk_FF z`, `a_m = rk_Ft 1 m`, `R_n = Σ_{m≥n} a_m`.
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

lemma rk_summable_Ft_zpow (k : ℤ) : Summable (rk_Ft (K := K) (pp ^ k)) := by
  refine rk_summable_nat (fun m ↦ k * m + (((m + 1).choose 2 : ℕ) : ℤ)) (k ^ 2 + 1)
    (fun m ↦ ?_) fun m ↦ ?_
  · rw [rk_Ft, map_div₀, map_mul, rk_p, rk_v_poch, div_one, map_pow, Valuation.map_neg,
      ← zpow_natCast (pp : K⸨X⸩), rk_v_pp_zpow, rk_v_pp_zpow, ← exp_nsmul, ← exp_add]
    exact exp_le_exp.2 (by simp only [nsmul_eq_mul]; linarith)
  · have := rk_two_choose m
    have h2 : (2 : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ) = ((m + 1) * m : ℕ) := by exact_mod_cast this
    push_cast at h2
    nlinarith [sq_nonneg (2 * (m : ℤ) + 2 * k - 1), sq_nonneg (2 * k + 1)]

/-- `R_n = Σ_{m≥n} a_m`. -/
noncomputable def rk_Rn (n : ℕ) : K⸨X⸩ := ∑' m : ℕ, rk_Ft 1 (m + n)

lemma rk_Rn_succ (n : ℕ) : rk_Rn (K := K) n = rk_Ft 1 n + rk_Rn (n + 1) := by
  have hs := (summable_nat_add_iff n).2 (rk_summable_Ft (K := K) (z := 1) (by simp))
  rw [rk_Rn, hs.tsum_eq_zero_add, rk_Rn, zero_add]
  congr 1; exact tsum_congr fun m ↦ by ring_nf

/-- **Lemma P182**: `A(q^{−n}) = 2(−1)^n q^{−n(n−1)/2}(−q)_{n−1}·Σ_{m≥n} a_m` (`n = k + 1`). -/
lemma rk_P182 (k : ℕ) : rk_FF ((pp : K⸨X⸩) ^ (-((k : ℤ) + 1))) =
    2 * (-1) ^ (k + 1) * ((pp : K⸨X⸩) ^ (k + 1).choose 2)⁻¹ * rk_p k * rk_Rn (k + 1) := by
  induction k with
  | zero =>
    have h := rk_FF_eq' (rk_summable_Ft_zpow (K := K) (-1))
      (by rw [show (pp : K⸨X⸩) ^ (-1 : ℤ) * pp = pp ^ (0 : ℤ) by
        rw [zpow_neg_one, inv_mul_cancel₀ pp_ne_zero, zpow_zero]]; exact rk_summable_Ft_zpow 0)
    rw [zpow_neg_one, inv_mul_cancel₀ pp_ne_zero] at h
    have h1 : rk_FF (K := K) 1 = 1 + rk_Rn 1 := by
      rw [rk_FF, (rk_summable_Ft (K := K) (z := 1) (by simp)).tsum_eq_zero_add, rk_Rn]
      simp [rk_Ft, rk_p, qPochhammer_zero]
    simp only [Nat.cast_zero, zero_add, zpow_neg_one, rk_p, qPochhammer_zero]
    simp
    linear_combination h - 2 * h1
  | succ k ih =>
    have hw : (pp : K⸨X⸩) ^ (-((k + 1 : ℕ) : ℤ) - 1) * pp = pp ^ (-((k : ℤ) + 1)) := by
      rw [← zpow_add_one₀ pp_ne_zero]; congr 1
    have h := rk_FF_eq' (rk_summable_Ft_zpow (K := K) (-((k + 1 : ℕ) : ℤ) - 1))
      (by rw [hw]; exact rk_summable_Ft_zpow _)
    rw [hw, ih, show -((k + 1 : ℕ) : ℤ) - 1 = -(((k + 1 : ℕ) : ℤ) + 1) by ring] at h
    have hR := rk_Rn_succ (K := K) (k + 1)
    have hx : (pp : K⸨X⸩) ^ (k + 1) ≠ 0 := pow_ne_zero _ pp_ne_zero
    have hy : (pp : K⸨X⸩) ^ (k + 1).choose 2 ≠ 0 := pow_ne_zero _ pp_ne_zero
    have hp := rk_poch_ne (K := K) k
    have h1 := rk_one_add_ne (K := K) k
    rw [← rk_p] at hp
    have hneg : (pp : K⸨X⸩) ^ (-((k : ℤ) + 1)) = ((pp : K⸨X⸩) ^ (k + 1))⁻¹ := by
      rw [zpow_neg, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [hneg] at h
    rw [hR] at h
    have hc : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    rw [rk_Ft, rk_p_succ, hc, pow_add (pp : K⸨X⸩) ((k + 1).choose 2) (k + 1)] at h
    rw [rk_p_succ, hc, pow_add (pp : K⸨X⸩) ((k + 1).choose 2) (k + 1), pow_succ (-1 : K⸨X⸩) (k + 1)]
    have hs : ((-1 : K⸨X⸩) ^ (k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    generalize rk_FF ((pp : K⸨X⸩) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) = A at h ⊢
    generalize (-1 : K⸨X⸩) ^ (k + 1) = σ at h hs ⊢
    generalize (pp : K⸨X⸩) ^ (k + 1) = x at h hx h1 ⊢
    generalize (pp : K⸨X⸩) ^ (k + 1).choose 2 = y at h hy ⊢
    generalize rk_p (K := K) k = P at h hp ⊢
    generalize rk_Rn (K := K) (k + 1 + 1) = R at h ⊢
    have e1 : (1 + x⁻¹) * (2 * σ * y⁻¹ * P * (σ * (y * x) / (P * (1 + x)))) = 2 := by
      field_simp; linear_combination (2 + 2 * x) * hs
    have e2 : (1 + x⁻¹) * (2 * σ * y⁻¹ * P * R) =
        -(2 * (σ * -1) * (y * x)⁻¹ * (P * (1 + x)) * R) := by
      field_simp; ring
    linear_combination h - e1 - e2

/-! ## Theorem 192 -/

/-- Summing over `m` first in the class `(1, b, c; s₁, +)`. -/
lemma rk_F1c {b c : ℤ} (hbc : b ^ 2 < c) (s₁ : K) {d e : ℤ} (hd : Even (d - 1))
    (he : Even (e - c)) :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((c * (n : ℤ) ^ 2 + e * n) / 2) / rk_p n *
      rk_Φ 1 s₁ (d + 2 * b * n)) (rk_F 1 b c s₁ 1 d e) := by
  have hS := rk_summable (K := K) (a := 1) (b := b) (c := c) one_pos (by linarith) s₁ 1
    (d := d) (e := e) hd he
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS.hasSum).prod_fiberwise
    (g := fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((c * (n : ℤ) ^ 2 + e * n) / 2) / rk_p n *
      rk_Φ 1 s₁ (d + 2 * b * n)) fun n ↦ ?_
  have hφ := rk_summable_φ (K := K) (a := 1) (b := 0) one_pos one_pos s₁
    (e := d + 2 * b * n) (c := 1) (by
      rw [show d + 2 * b * n - 1 = (d - 1) + 2 * (b * n) by ring]; exact hd.add (even_two_mul _))
  convert hφ.hasSum.mul_left ((pp : K⸨X⸩) ^ ((c * (n : ℤ) ^ 2 + e * n) / 2) / rk_p n) using 1
  · funext m
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    have h1 : (2 : ℤ) ∣ 1 * (m : ℤ) ^ 2 + (d + 2 * b * n) * m := by
      rw [← even_iff_two_dvd, show 1 * (m : ℤ) ^ 2 + (d + 2 * b * n) * m =
        (m : ℤ) * (m + 1) + ((d - 1) * m + 2 * (b * n * m)) by ring]
      exact (Int.even_mul_succ_self _).add ((hd.mul_right _).add (even_two_mul _))
    have hE : rk_E 1 b c d e m n = (1 * (m : ℤ) ^ 2 + (d + 2 * b * n) * m) / 2 +
        (c * (n : ℤ) ^ 2 + e * n) / 2 := by
      rw [rk_E, ← Int.add_ediv_of_dvd_left h1]; congr 1; ring
    simp only [rk_t, rk_φ, map_one, one_pow, mul_one, hE, zpow_add₀ pp_ne_zero, rk_p]
    ring
  · rfl

/-- `Φ_{1,−1}(1 − 2n) = A(q^{−n})`. -/
lemma rk_Φ_eq_FF (n : ℕ) :
    rk_Φ 1 (-1 : K) (1 + 2 * (-1) * n) = rk_FF ((pp : K⸨X⸩) ^ (-(n : ℤ))) := by
  rw [rk_Φ, rk_FF]
  refine tsum_congr fun m ↦ ?_
  have h2 := rk_two_choose m
  have hE : (1 * (m : ℤ) ^ 2 + (1 + 2 * (-1) * n) * m) / 2 =
      (((m + 1).choose 2 : ℕ) : ℤ) + (-(n : ℤ)) * m := by
    have : (2 : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ) = ((m + 1) * m : ℕ) := by exact_mod_cast h2
    push_cast at this
    rw [show 1 * (m : ℤ) ^ 2 + (1 + 2 * (-1) * n) * m =
      2 * ((((m + 1).choose 2 : ℕ) : ℤ) + (-(n : ℤ)) * m) by linarith]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  rw [rk_φ, rk_Ft, hE, zpow_add₀ pp_ne_zero, zpow_natCast, zpow_mul, map_neg, map_one, neg_pow,
    neg_pow ((pp : K⸨X⸩) ^ (-(n : ℤ))), zpow_natCast, rk_p]
  ring

/-- The `n`-th term of `V_e` (`e = 2k − 1`), for `n = j + 1`:
`2(−1)^n q^{n² + kn}/(1 + q^n)`. -/
noncomputable def rk_c (k : ℤ) (j : ℕ) : K⸨X⸩ :=
  2 * (-1) ^ (j + 1) * (pp : K⸨X⸩) ^ (((j : ℤ) + 1) ^ 2 + k * ((j : ℤ) + 1)) /
    (1 + pp ^ (j + 1))

/-- The partial sum `V_e^{(m)} = 1 + Σ_{n=1}^{m} 2(−1)^n q^{n² + kn}/(1 + q^n)` (`e = 2k − 1`). -/
noncomputable def rk_V (k : ℤ) (m : ℕ) : K⸨X⸩ := 1 + ∑ j ∈ range m, rk_c k j

lemma rk_v_c (k : ℤ) (j : ℕ) :
    Valued.v (rk_c (K := K) k j) ≤ exp (-(((j : ℤ) + 1) ^ 2 + k * ((j : ℤ) + 1))) := by
  rw [rk_c, map_div₀, rk_v_one_add, div_one, map_mul, map_mul, rk_v_neg_one_pow, mul_one,
    rk_v_pp_zpow]
  calc _ ≤ 1 * exp (-(((j : ℤ) + 1) ^ 2 + k * ((j : ℤ) + 1))) := by
        gcongr
        rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) by rw [map_ofNat]]; exact rk_v_C 2
    _ = _ := one_mul _

/-- The term with index `n = j + 1` of the sum over `n` in `f_e`. -/
lemma rk_T192_term (k : ℤ) (j : ℕ) :
    (pp : K⸨X⸩) ^ ((3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((j + 1 : ℕ) : ℤ)) / 2) /
      rk_p (j + 1) * rk_FF ((pp : K⸨X⸩) ^ (-((j + 1 : ℕ) : ℤ))) =
      rk_c k j * rk_Rn (j + 1) := by
  have h2 := rk_two_choose j
  have hC : (2 : ℤ) * (((j + 1).choose 2 : ℕ) : ℤ) = ((j + 1) * j : ℕ) := by exact_mod_cast h2
  push_cast at hC
  have hE : (3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((j + 1 : ℕ) : ℤ)) / 2 =
      (((j : ℤ) + 1) ^ 2 + k * ((j : ℤ) + 1)) + (((j + 1).choose 2 : ℕ) : ℤ) := by
    rw [show 3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((j + 1 : ℕ) : ℤ) =
      2 * ((((j : ℤ) + 1) ^ 2 + k * ((j : ℤ) + 1)) + (((j + 1).choose 2 : ℕ) : ℤ)) by
        push_cast; linarith]
    exact Int.mul_ediv_cancel_left _ two_ne_zero
  have hP := rk_P182 (K := K) j
  rw [show -((j + 1 : ℕ) : ℤ) = -((j : ℤ) + 1) by push_cast; ring, hP, hE,
    zpow_add₀ pp_ne_zero, zpow_natCast, rk_p_succ, rk_c]
  have hp := rk_poch_ne (K := K) j
  rw [← rk_p] at hp
  have h1 := rk_one_add_ne (K := K) j
  have hy : (pp : K⸨X⸩) ^ (j + 1).choose 2 ≠ 0 := pow_ne_zero _ pp_ne_zero
  field_simp

/-- The double sum: `Σ_{n≥1} c_n R_n = Σ_m a_m (V^{(m)} − 1)`. -/
lemma rk_T192_swap (k : ℤ) :
    HasSum (fun m : ℕ ↦ rk_Ft (1 : K⸨X⸩) m * (rk_V k m - 1))
      (∑' j : ℕ, rk_c k j * rk_Rn (j + 1)) := by
  let h : ℕ × ℕ → K⸨X⸩ := fun p ↦ if p.2 < p.1 then rk_Ft 1 p.1 * rk_c k p.2 else 0
  have hs : Summable h := by
    refine rk_summable_prod (fun p ↦ (((p.1 + 1).choose 2 : ℕ) : ℤ) +
      (((p.2 : ℤ) + 1) ^ 2 + k * ((p.2 : ℤ) + 1))) (k ^ 2 + 2) (fun p ↦ ?_) fun p ↦ ?_
    · simp only [h]
      split_ifs
      · rw [map_mul, neg_add, exp_add]
        gcongr
        · exact (rk_v_Ft (z := 1) (by simp) p.1)
        · exact rk_v_c k p.2
      · simp
    · have := rk_two_choose p.1
      have h2 : (2 : ℤ) * (((p.1 + 1).choose 2 : ℕ) : ℤ) = ((p.1 + 1) * p.1 : ℕ) := by
        exact_mod_cast this
      push_cast at h2
      nlinarith [sq_nonneg (2 * (p.2 : ℤ) + k), sq_nonneg ((p.1 : ℤ) - 1)]
  -- fibres over `m`
  have hm : ∀ m : ℕ, HasSum (fun j ↦ h (m, j)) (rk_Ft 1 m * (rk_V k m - 1)) := fun m ↦ by
    have H : HasSum (fun j ↦ h (m, j)) (∑ j ∈ range m, h (m, j)) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ by
        have : ¬ j < m := by simpa using hj
        simp [h, this]
    convert H using 1
    rw [rk_V, add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have : j < m := by simpa using hj
    simp [h, this]
  -- fibres over `j`
  have hj : ∀ j : ℕ, HasSum (fun m ↦ h (m, j)) (rk_c k j * rk_Rn (j + 1)) := fun j ↦ by
    have hsR := (summable_nat_add_iff (j + 1)).2 (rk_summable_Ft (K := K) (z := 1) (by simp))
    refine (hasSum_nat_add_iff' (f := fun m ↦ h (m, j)) (j + 1)).1 ?_
    rw [sum_eq_zero fun i hi ↦ by
      have : ¬ j < i := by simp at hi; omega
      simp [h, this], sub_zero, rk_Rn, ← tsum_mul_left]
    refine (hsR.mul_left (rk_c k j)).hasSum.congr_fun fun i ↦ ?_
    have : j < i + (j + 1) := by omega
    simp only [h, this, ite_true]
    rw [mul_comm]
  have H1 := hs.hasSum.prod_fiberwise hm
  have H2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise
    (g := fun j ↦ rk_c k j * rk_Rn (j + 1)) fun j ↦ hj j
  rw [H2.tsum_eq]
  exact H1.congr_fun fun _ ↦ rfl

/-- **Theorem 192**: `f_e = Σ_{m≥0} a_m·V_e^{(m)}`, `e = 2k − 1`. -/
lemma rk_T192 (k : ℤ) :
    HasSum (fun m : ℕ ↦ rk_Ft (1 : K⸨X⸩) m * rk_V k m)
      (rk_F 1 (-1) 3 (-1 : K) 1 1 (2 * k - 1)) := by
  have H := rk_F1c (K := K) (b := -1) (c := 3) (by norm_num) (-1 : K) (d := 1) (e := 2 * k - 1)
    (by simp) (by rw [show 2 * k - 1 - 3 = 2 * (k - 2) by ring]; exact even_two_mul _)
  have H' := (hasSum_nat_add_iff' 1).2 H
  have hterm : ∀ j : ℕ, (pp : K⸨X⸩) ^ ((3 * ((j + 1 : ℕ) : ℤ) ^ 2 +
      (2 * k - 1) * ((j + 1 : ℕ) : ℤ)) / 2) / rk_p (j + 1) *
      rk_Φ 1 (-1 : K) (1 + 2 * (-1) * ((j + 1 : ℕ) : ℤ)) = rk_c k j * rk_Rn (j + 1) := fun j ↦ by
    rw [rk_Φ_eq_FF, rk_T192_term]
  simp only [range_one, sum_singleton] at H'
  have H'' := H'.congr_fun fun j ↦ (hterm j).symm
  rw [rk_Φ_eq_FF] at H''
  have hS := rk_T192_swap (K := K) k
  rw [H''.tsum_eq] at hS
  have hA := (rk_summable_Ft (K := K) (z := 1) (by simp)).hasSum
  convert hA.add hS using 1
  · funext m; ring
  · rw [rk_FF]; norm_num

/-- **Lemma P182** (v186), a tail of the false theta series: for `n ≥ 1`,
`A(q^{−n}) = 2·(−1)^n·q^{−n(n−1)/2}·(−q)_{n−1}·Σ_{m≥n} a_m`, where
`A(z) = Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q)_m` and `a_m = (−1)^m q^{m(m+1)/2}/(−q)_m`.

Scope: in `K((q))`, `K` any field, with `n = k + 1` (`k : ℕ`); `A = rk_FF`, `a_m = rk_Ft 1 m`,
`q^{n(n−1)/2} = q^{C(n, 2)}`, `(−q)_m = rk_p m`.

[formalises: v186 Lemma P182] -/
theorem lemmaP182 (k : ℕ) :
    ∑' m : ℕ, (-((pp : K⸨X⸩) ^ (-((k : ℤ) + 1)))) ^ m * (pp : K⸨X⸩) ^ (m + 1).choose 2 /
        rk_p m =
      2 * (-1) ^ (k + 1) * ((pp : K⸨X⸩) ^ (k + 1).choose 2)⁻¹ * rk_p k *
        ∑' m : ℕ, (-1) ^ (m + (k + 1)) * (pp : K⸨X⸩) ^ (m + (k + 1) + 1).choose 2 /
          rk_p (m + (k + 1)) := by
  have h := rk_P182 (K := K) k
  simp only [rk_FF, rk_Ft, rk_Rn] at h
  simpa using h

/-- **Theorem 192** (v186), a single sum: for `e = −1, 1, 3, 5` (here every odd `e = 2k − 1`),
`f_e = Σ_{m≥0} a_m·V_e^{(m)}` with `f_e = Σ_{m,n≥0} (−1)^m q^{(m²+m)/2 − mn + (3n²+en)/2}/
((−q)_m(−q)_n)`, `a_m = (−1)^m q^{m(m+1)/2}/(−q)_m` and
`V_e^{(m)} = 1 + 2·Σ_{n=1}^{m} (−1)^n q^{n² + (e+1)n/2}/(1 + q^n)`.

Scope: in `K((q))`, `K` any field, as a `HasSum`; `f_e = rk_F 1 (−1) 3 (−1) 1 1 e`,
`a_m = rk_Ft 1 m`, `V_e^{(m)} = rk_V k m` with `k = (e + 1)/2`.

[formalises: v186 Theorem 192] -/
theorem theorem192 (k : ℤ) :
    HasSum (fun m : ℕ ↦ (-1) ^ m * (pp : K⸨X⸩) ^ (m + 1).choose 2 / rk_p m *
      (1 + ∑ j ∈ range m, 2 * (-1) ^ (j + 1) *
        (pp : K⸨X⸩) ^ (((j : ℤ) + 1) ^ 2 + k * ((j : ℤ) + 1)) / (1 + pp ^ (j + 1))))
      (rk_F 1 (-1) 3 (-1 : K) 1 1 (2 * k - 1)) := by
  simpa [rk_Ft, rk_V, rk_c] using rk_T192 (K := K) k

end MockTheta.RK
