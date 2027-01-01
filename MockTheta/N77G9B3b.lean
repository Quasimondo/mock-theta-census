module

public import MockTheta.N77G9B3
import Mathlib.Tactic

/-!
# The uniform bound for `G₃(q, y)` near a root of unity

`T³_r W₃(q, y; r) = π₃(r)h₃(r) + O((r+1) t e^{−tr²/4})` uniformly (`n77_g9_err3`), hence
`|G₃(e^{−t}ξ, y)| ≤ M` for `0 < t ≤ 1`, `|y| ≤ R` (`n77_g9_bd3`).
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- The algebraic identity behind `n77_g9_err3`. -/
lemma n77_g9_T3W_id {k ℓ : ℕ} (h2 : ℓ ≤ k) {t : ℝ} {ξ y : ℂ}
    (hq1 : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ < 1) {r : ℕ} (hWx : n77_g9_W3 ξ y r ≠ 0) :
    n77_g9_T3 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) r *
        n77_g9_W3 (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r -
        n77_g9_pi3 k ℓ ξ y r * n77_g9_h3 k ℓ t ξ y r =
      ((-1) ^ r * ξ ^ n77_v7_A3 k (r + 1) * ((Real.exp (-(t * n77_v7_A3 k (r + 1))) : ℝ) : ℂ) *
        n77_g9_W3 (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r) *
        ((1 + (((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (r + 1)) *
            n77_g9_I3 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) (r + 1) -
          (1 + ξ ^ (r + 1)) * (n77_g9_S3 (n77_g9_cz k ℓ ξ) r *
            ((Real.exp (t * n77_v7_Em k ℓ (r + 1)) : ℝ) : ℂ))) := by
  have hA : (n77_v7_A3 k (r + 1) : ℝ) = n77_v7_Em k ℓ (r + 1) + (n77_g9_g3 k ℓ r : ℝ) := by
    rw [n77_v7_A3_Em h2 (r + 1)]; simp only [n77_g9_g3]; push_cast; ring
  have hg : ((Real.exp (-(t * (n77_g9_g3 k ℓ r : ℝ))) : ℝ) : ℂ) =
      ((Real.exp (-(t * n77_v7_A3 k (r + 1))) : ℝ) : ℂ) *
        ((Real.exp (t * n77_v7_Em k ℓ (r + 1)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, hA]; congr 2; ring
  rw [n77_g9_T3_eq h2 hq1, n77_g9_qpow]
  simp only [n77_g9_pi3, n77_g9_h3]
  rw [hg]
  field_simp

/-- The constant of the error terms of `G₃`. -/
def n77_g9_Ce3 (k ℓ : ℕ) (ξ : ℂ) (R : ℝ) (m : ℕ) : ℝ :=
  (4 * (2 * k + 1 + ℓ) * (n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m) +
      n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (-1 - (i : ℤ))) (2 * m)) +
    2 * ‖n77_g9_cb (fun i ↦ n77_g9_cz k ℓ ξ (-1 - (i : ℤ))) (2 * m)‖ * ℓ +
    4 * n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m) * ℓ +
    ∑ i ∈ range m, ‖n77_g9_S3 (n77_g9_cz k ℓ ξ) i‖) * (n77_g9_CW R m * (1 + R)) *
    Real.exp ((R * m / (1 - R) + 1 + 1 + 1) ^ 2 + 1)

lemma n77_g9_Ce3_nonneg (k ℓ : ℕ) (ξ : ℂ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (m : ℕ) :
    0 ≤ n77_g9_Ce3 k ℓ ξ R m := by
  have h1R : 0 < 1 - R := by linarith
  have := n77_g9_KD_nonneg (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m)
  have := n77_g9_KD_nonneg (fun i ↦ n77_g9_cz k ℓ ξ (-1 - (i : ℤ))) (2 * m)
  have : 0 ≤ ∑ i ∈ range m, ‖n77_g9_S3 (n77_g9_cz k ℓ ξ) i‖ :=
    sum_nonneg fun _ _ ↦ norm_nonneg _
  simp only [n77_g9_Ce3, n77_g9_CW]; positivity

/-- **The error terms of `G₃`.** -/
lemma n77_g9_err3 {k ℓ m : ℕ} (h2 : ℓ ≤ k) (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y : ℂ}
    (hy : ‖y‖ ≤ R) (r : ℕ) :
    ‖n77_g9_T3 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) r *
        n77_g9_W3 (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r -
        n77_g9_pi3 k ℓ ξ y r * n77_g9_h3 k ℓ t ξ y r‖ ≤
      n77_g9_Ce3 k ℓ ξ R m * (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hy1 : ‖y‖ < 1 := hy.trans_lt hR
  have h1R : 0 < 1 - R := by linarith
  have hρ0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hρ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqn : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ = Real.exp (-t) := by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hq1 : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ < 1 := by rw [hqn]; exact hρ1
  have hWx0 : n77_g9_W3 ξ y r ≠ 0 := by
    rw [n77_g9_W3_eq]
    refine mul_ne_zero ?_ ?_
    · rw [← norm_pos_iff]
      exact (by positivity : (0 : ℝ) < ((1 - R) / (1 + R)) ^ m).trans_le
        (n77_g9_wlow hm hξ hξ1 hy hR r)
    · rw [← norm_pos_iff]
      refine lt_of_lt_of_le ?_ n77_g9_norm_one_sub_ge
      rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
  -- bound of `W₃(q, y; r)` before rewriting
  have hW3q : ‖n77_g9_W3 (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r‖ ≤
      n77_g9_CW R m * (1 + R) *
        Real.exp (t * ((r : ℝ) * (r + 1) / 2 + (R * m / (1 - R) + 1) * r + 1)) := by
    rw [n77_g9_W3_eq, norm_mul]
    have hW := n77_g9_Wq_le hm hξ hξ1 hy hR ht.le ht1 r
    have hnum : ‖1 - y / (((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (r + 1)‖ ≤
        (1 + R) * Real.exp (t * (r + 1)) := by
      refine n77_g9_norm_one_sub_le.trans ?_
      rw [norm_div, norm_pow, hqn, ← Real.exp_nat_mul]
      push_cast
      have h1 : 1 ≤ Real.exp (t * ((r : ℝ) + 1)) := Real.one_le_exp (by positivity)
      have h2 : ‖y‖ / Real.exp (((r : ℝ) + 1) * -t) ≤ R * Real.exp (t * ((r : ℝ) + 1)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, show -(((r : ℝ) + 1) * -t) = t * ((r : ℝ) + 1) by
          ring]
        exact mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
      nlinarith
    have hCW : 0 ≤ n77_g9_CW R m := by simp only [n77_g9_CW]; positivity
    calc _ ≤ (n77_g9_CW R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r))) *
          ((1 + R) * Real.exp (t * (r + 1))) :=
          mul_le_mul hW hnum (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  rw [n77_g9_T3W_id h2 hq1 hWx0]
  set ρ := Real.exp (-t) with hρ
  set q : ℂ := (ρ : ℂ) * ξ with hq
  set A := n77_v7_A3 k (r + 1)
  set fp := Real.exp (t * n77_v7_Ep k ℓ r)
  set f2 := Real.exp (t * n77_v7_Em k ℓ (r + 1))
  set el := Real.exp (t * ℓ)
  set c := n77_g9_cz k ℓ ξ
  set S := n77_g9_S3 c r
  set cp : ℕ → ℂ := fun i ↦ c (i : ℤ) with hcp
  set c2 : ℕ → ℂ := fun i ↦ c (-1 - (i : ℤ)) with hc2
  set Bp := n77_g9_Cs cp r - n77_g9_cb cp (2 * m)
  set cb2 := n77_g9_cb c2 (2 * m)
  set KDp := n77_g9_KD cp (2 * m)
  set KD2 := n77_g9_KD c2 (2 * m)
  set KS := ∑ i ∈ range m, ‖n77_g9_S3 c i‖
  set I := n77_g9_I3 k ℓ q (r + 1)
  set Z : ℂ := S * f2 + cb2 * ((el : ℂ) - 1) + Bp * ((fp : ℂ) - f2)
  have hI := n77_g9_I3_approx h2 hm hp ht.le r
  have hKDp := n77_g9_KD_nonneg cp (2 * m)
  have hKD2 := n77_g9_KD_nonneg c2 (2 * m)
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hSb : ‖S‖ ≤ KS := n77_g9_per_le hm (f := fun r ↦ ‖n77_g9_S3 c r‖)
    (fun i ↦ by rw [n77_g9_S3_shift hc, norm_neg]) (fun _ ↦ norm_nonneg _) r
  obtain ⟨hcpP, hcp0⟩ := n77_g9_anti_facts (u := cp) (m := m) (n77_g9_cp_anti hm hp)
  have hBp : ‖Bp‖ ≤ KDp := n77_g9_B_le (by omega) hcpP hcp0 r
  have hKS0 : 0 ≤ KS := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hf20 : 0 < f2 := Real.exp_pos _
  have hEmS := n77_v7_Em_succ_Ep h2 r
  have hfp : fp ≤ f2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
    exact_mod_cast (show n77_v7_Ep k ℓ r ≤ n77_v7_Em k ℓ (r + 1) by omega)) ht.le)
  have hdiff : f2 - fp ≤ f2 * (t * (ℓ * (2 * r + 1))) := by
    refine n77_g9_dexp ht.le (show n77_v7_Ep k ℓ r ≤ n77_v7_Em k ℓ (r + 1) by omega) ?_
    rw [hEmS]; push_cast; linarith
  have hlE : ℓ ≤ n77_v7_Em k ℓ (r + 1) := by rw [n77_v7_Em_succ]; omega
  have hel : el ≤ f2 := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hlE) ht.le)
  have hel1 : el - 1 ≤ f2 * (t * ℓ) := by
    have := n77_g9_dexp ht.le (Nat.zero_le ℓ) (C := ℓ) (by simp)
    rw [Nat.cast_zero, mul_zero, Real.exp_zero] at this
    refine this.trans ?_
    have : 0 ≤ t * ℓ := by positivity
    exact mul_le_mul_of_nonneg_right hel this
  have hel0 : 1 ≤ el := Real.one_le_exp (by positivity)
  have hX : ‖(1 : ℂ) + q ^ (r + 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, hq, hqn]; linarith [pow_le_one₀ hρ0.le hρ1.le (n := r + 1)]
  have hY : ‖q ^ (r + 1) - ξ ^ (r + 1)‖ ≤ (r + 1) * t := by
    rw [hq, mul_pow, show (ρ : ℂ) ^ (r + 1) * ξ ^ (r + 1) - ξ ^ (r + 1) =
      -(ξ ^ (r + 1) * ((1 - ρ ^ (r + 1) : ℝ) : ℂ)) by push_cast; ring, norm_neg, norm_mul,
      norm_pow, hξ1, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [pow_le_one₀ hρ0.le hρ1.le (n := r + 1)])]
    have := n77_g9_one_sub_pow_le hρ0.le hρ1.le (r + 1)
    have h1ρ : 1 - ρ ≤ t := by linarith [Real.add_one_le_exp (-t)]
    push_cast at this
    nlinarith
  have key : (1 + q ^ (r + 1)) * I - (1 + ξ ^ (r + 1)) * (S * f2) =
      (1 + q ^ (r + 1)) * (I - Z) +
        (1 + q ^ (r + 1)) * (cb2 * ((el : ℂ) - 1) + Bp * ((fp : ℂ) - f2)) +
          (q ^ (r + 1) - ξ ^ (r + 1)) * (S * f2) := by
    simp only [Z]; ring
  rw [key, norm_mul]
  have hpre : ‖(-1) ^ r * ξ ^ A * ((Real.exp (-(t * A)) : ℝ) : ℂ) * n77_g9_W3 q y r‖ ≤
      Real.exp (-(t * A)) * (n77_g9_CW R m * (1 + R) *
        Real.exp (t * ((r : ℝ) * (r + 1) / 2 + (R * m / (1 - R) + 1) * r + 1))) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      hξ1, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hW3q (Real.exp_pos _).le
  set C3 := 4 * (2 * k + 1 + ℓ) * (KDp + KD2) + 2 * ‖cb2‖ * ℓ + 4 * KDp * ℓ + KS with hC3
  have hbr : ‖(1 + q ^ (r + 1)) * (I - Z) +
      (1 + q ^ (r + 1)) * (cb2 * ((el : ℂ) - 1) + Bp * ((fp : ℂ) - f2)) +
      (q ^ (r + 1) - ξ ^ (r + 1)) * (S * f2)‖ ≤ f2 * (((r : ℝ) + 1) * t) * C3 := by
    have hfd : ‖(fp : ℂ) - f2‖ = f2 - fp := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    have hel' : ‖(el : ℂ) - 1‖ = el - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have hSf : ‖S * f2‖ ≤ KS * f2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hf20.le]
      exact mul_le_mul_of_nonneg_right hSb hf20.le
    have ht0 := ht.le
    have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
    have hl0 : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
    have hcb0 := norm_nonneg cb2
    calc _ ≤ ‖(1 + q ^ (r + 1)) * (I - Z)‖ +
            ‖(1 + q ^ (r + 1)) * (cb2 * ((el : ℂ) - 1) + Bp * ((fp : ℂ) - f2))‖ +
            ‖(q ^ (r + 1) - ξ ^ (r + 1)) * (S * f2)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * (2 * (KDp + KD2) * (f2 * (t * ((2 * k + 1 + ℓ) * r)))) +
            2 * (‖cb2‖ * (f2 * (t * ℓ)) + KDp * (f2 * (t * (ℓ * (2 * r + 1))))) +
            (r + 1) * t * (KS * f2) := by
          rw [norm_mul, norm_mul, norm_mul]
          refine add_le_add (add_le_add (mul_le_mul hX hI (norm_nonneg _) (by norm_num))
            (mul_le_mul hX ?_ (norm_nonneg _) (by norm_num))) (mul_le_mul hY hSf
            (norm_nonneg _) (by positivity))
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, hel']; exact mul_le_mul_of_nonneg_left hel1 hcb0
          · rw [norm_mul, hfd]; exact mul_le_mul hBp hdiff (by linarith) hKDp
      _ ≤ _ := by
          have hA0 : 0 ≤ 4 * (2 * k + 1 + ℓ) * (KDp + KD2) * f2 * t := by positivity
          have h1 : 2 * (2 * (KDp + KD2) * (f2 * (t * ((2 * k + 1 + ℓ) * r)))) ≤
              f2 * (((r : ℝ) + 1) * t) * (4 * (2 * k + 1 + ℓ) * (KDp + KD2)) := by
            calc _ = (4 * (2 * k + 1 + ℓ) * (KDp + KD2) * f2 * t) * r := by ring
              _ ≤ (4 * (2 * k + 1 + ℓ) * (KDp + KD2) * f2 * t) * (r + 1) := by gcongr; linarith
              _ = _ := by ring
          have hB0 : 0 ≤ 2 * ‖cb2‖ * ℓ * f2 * t := by positivity
          have h2' : 2 * (‖cb2‖ * (f2 * (t * ℓ))) ≤ f2 * (((r : ℝ) + 1) * t) * (2 * ‖cb2‖ * ℓ) := by
            calc _ = (2 * ‖cb2‖ * ℓ * f2 * t) * 1 := by ring
              _ ≤ (2 * ‖cb2‖ * ℓ * f2 * t) * (r + 1) := by gcongr; linarith
              _ = _ := by ring
          have hC0 : 0 ≤ 2 * KDp * ℓ * f2 * t := by positivity
          have h3 : 2 * (KDp * (f2 * (t * (ℓ * (2 * r + 1))))) ≤
              f2 * (((r : ℝ) + 1) * t) * (4 * KDp * ℓ) := by
            calc _ = (2 * KDp * ℓ * f2 * t) * (2 * r + 1) := by ring
              _ ≤ (2 * KDp * ℓ * f2 * t) * (2 * (r + 1)) := by gcongr; linarith
              _ = _ := by ring
          have h4 : (r + 1) * t * (KS * f2) = f2 * (((r : ℝ) + 1) * t) * KS := by ring
          calc _ ≤ f2 * (((r : ℝ) + 1) * t) * (4 * (2 * k + 1 + ℓ) * (KDp + KD2)) +
                f2 * (((r : ℝ) + 1) * t) * (2 * ‖cb2‖ * ℓ) +
                f2 * (((r : ℝ) + 1) * t) * (4 * KDp * ℓ) + f2 * (((r : ℝ) + 1) * t) * KS := by
                linarith
            _ = _ := by rw [hC3]; ring
  have hgg : (r : ℝ) ^ 2 ≤ (n77_g9_g3 k ℓ r : ℝ) := by
    simp only [n77_g9_g3]; push_cast
    nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r), ((k - ℓ : ℕ).cast_nonneg : (0 : ℝ) ≤ (k - ℓ : ℕ))]
  have hfin := n77_g9_exp_final ht.le ht1 (by positivity : 0 ≤ R * m / (1 - R) + 1) zero_le_one
    r hgg
  have hA : (A : ℝ) = n77_v7_Em k ℓ (r + 1) + (n77_g9_g3 k ℓ r : ℝ) := by
    simp only [A]; rw [n77_v7_A3_Em h2 (r + 1)]; simp only [n77_g9_g3]; push_cast; ring
  have hAf : Real.exp (-(t * A)) * f2 = Real.exp (-(t * (n77_g9_g3 k ℓ r : ℝ))) := by
    simp only [f2]; rw [← Real.exp_add, hA]; congr 1; ring
  have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
  have hCW : 0 ≤ n77_g9_CW R m * (1 + R) := by simp only [n77_g9_CW]; positivity
  calc _ ≤ (Real.exp (-(t * A)) * (n77_g9_CW R m * (1 + R) *
        Real.exp (t * ((r : ℝ) * (r + 1) / 2 + (R * m / (1 - R) + 1) * r + 1)))) *
        (f2 * (((r : ℝ) + 1) * t) * C3) := mul_le_mul hpre hbr (norm_nonneg _) (by positivity)
    _ = C3 * (n77_g9_CW R m * (1 + R)) *
        (Real.exp (t * ((r : ℝ) * (r + 1) / 2 + (R * m / (1 - R) + 1) * r + 1)) *
          Real.exp (-(t * (n77_g9_g3 k ℓ r : ℝ)))) * (((r : ℝ) + 1) * t) := by
        rw [← hAf]; ring
    _ ≤ C3 * (n77_g9_CW R m * (1 + R)) *
        (Real.exp ((R * m / (1 - R) + 1 + 1 + 1) ^ 2 + 1) * Real.exp (-(t * r ^ 2 / 4))) *
          (((r : ℝ) + 1) * t) := by gcongr
    _ = _ := by simp only [n77_g9_Ce3, hC3]; ring

/-- **The uniform bound for `G₃`**: `|G₃(e^{−t}ξ, y)| ≤ M` for `0 < t ≤ 1`, `|y| ≤ R`. -/
theorem n77_g9_bd3 {k ℓ : ℕ} (h2 : ℓ ≤ k) {m : ℕ} (hm : 0 < m) {ξ : ℂ}
    (hp : IsPrimitiveRoot ξ m) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : ℂ, ‖y‖ ≤ R →
      ‖n77_g9_G3 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) y‖ ≤ M := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have h1R : 0 < 1 - R := by linarith
  set KS := ∑ i ∈ range m, ‖n77_g9_S3 (n77_g9_cz k ℓ ξ) i‖
  set CV := n77_g9_CV3 R m
  have hCV := n77_g9_CV3_nonneg hR0 hR m
  set Ch := CV * (2 * R / (1 - R) ^ 2 * (2 * Real.exp 1) + ((k - ℓ : ℕ) + 3)) *
    Real.exp ((R * m / (1 - R) + 1 + 2) ^ 2 + 1) + CV
  have hCh : 0 ≤ Ch := by positivity
  set Kπ := m * (2 * KS * (((1 + R) / (1 - R)) ^ m * (1 + R)))
  refine ⟨Kπ * (19 * Ch) + 9 * n77_g9_Ce3 k ℓ ξ R m, fun t ht ht1 y hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := hy.trans_lt hR
  set q : ℂ := ((Real.exp (-t) : ℝ) : ℂ) * ξ with hq
  have hqn : ‖q‖ = Real.exp (-t) := by
    rw [hq, norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : q ≠ 0 := by rw [← norm_pos_iff, hqn]; exact Real.exp_pos _
  have hsum : Summable fun r ↦ n77_g9_T3 k ℓ q r * n77_g9_W3 q y r := by
    refine Summable.of_norm_bounded (g := fun r : ℕ ↦ 8 * Real.exp (R / ((1 - R) * (1 - ‖q‖))) *
      (((r : ℝ) + 3) * 4 ^ r * ‖q‖ ^ (r.choose 2))) ?_
      fun r ↦ n77_g9_G3_term_le h2 hq0 hq1 hy hR r
    exact (n77_g9_summable_aux (norm_pos_iff.mpr hq0) hq1).mul_left _
  refine n77_g9_tsum_le hsum fun N ↦ ?_
  have hdec : ∑ r ∈ range N, n77_g9_T3 k ℓ q r * n77_g9_W3 q y r =
      ∑ r ∈ range N, (n77_g9_pi3 k ℓ ξ y r * n77_g9_h3 k ℓ t ξ y r +
        (n77_g9_T3 k ℓ q r * n77_g9_W3 q y r - n77_g9_pi3 k ℓ ξ y r * n77_g9_h3 k ℓ t ξ y r)) :=
    sum_congr rfl fun r _ ↦ by ring
  rw [hdec]
  refine n77_g9_sum_bound hm (n77_g9_pi3_per hm hp hy1) (n77_g9_pi3_sum hm hp hy1) ht.le ht1
    ?_ hCh (n77_g9_Ce3_nonneg k ℓ ξ hR0 hR m) ?_ ?_
    (fun r ↦ n77_g9_err3 h2 hm hp hR0 hR ht ht1 hy r) N
  · calc ∑ j ∈ range m, ‖n77_g9_pi3 k ℓ ξ y j‖
        ≤ ∑ _j ∈ range m, 2 * KS * (((1 + R) / (1 - R)) ^ m * (1 + R)) :=
          sum_le_sum fun j hj ↦ n77_g9_pi3_le hm hp hy hR (mem_range.mp hj)
      _ = Kπ := by rw [sum_const, card_range, nsmul_eq_mul]
  · have h0 := n77_g9_V3_le hm hξ hξ1 hy hR ht.le ht1 0
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_div, add_zero,
      Real.exp_zero, mul_one] at h0
    have hg0 : ‖((Real.exp (-(t * (n77_g9_g3 k ℓ 0 : ℝ))) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ n77_g9_g3 k ℓ 0 := Nat.cast_nonneg _
      nlinarith
    simp only [n77_g9_h3]
    rw [norm_mul]
    have : 0 ≤ CV * (2 * R / (1 - R) ^ 2 * (2 * Real.exp 1) + ((k - ℓ : ℕ) + 3)) *
      Real.exp ((R * m / (1 - R) + 1 + 2) ^ 2 + 1) := by positivity
    calc _ ≤ 1 * CV := mul_le_mul hg0 h0 (norm_nonneg _) zero_le_one
      _ ≤ Ch := by linarith
  · intro r
    refine (n77_g9_h3_diff k ℓ hm hξ hξ1 hy hR ht ht1 r).trans ?_
    have hE : 0 ≤ ((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hE

end MockTheta.N77
