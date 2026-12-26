module

public import MockTheta.N77G9B1
import Mathlib.Tactic

/-!
# The uniform bound for `G₁(q, y)` near a root of unity

`T_r W(q, y; r) = π(r)h(r) + O((r+1) t e^{−tr²/4})` uniformly (`n77_g9_err1`), hence
`|G₁(e^{−t}ξ, y)| ≤ M` for `0 < t ≤ 1`, `|y| ≤ R` (`n77_g9_bd1`).
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- The constant of the error terms of `G₁`. -/
def n77_g9_Ce1 (k ℓ : ℕ) (ξ : ℂ) (R : ℝ) (m : ℕ) : ℝ :=
  (4 * (2 * k + 1) * (n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m) +
      n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ))) (2 * m)) +
    2 * (2 * k + 1) * n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ))) (2 * m) +
    2 * ∑ i ∈ range m, ‖n77_g9_S (n77_g9_cz k ℓ ξ) i‖) * n77_g9_CW R m *
    Real.exp ((R * m / (1 - R) + 0 + 1) ^ 2 + 0)

lemma n77_g9_Ce1_nonneg (k ℓ : ℕ) (ξ : ℂ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (m : ℕ) :
    0 ≤ n77_g9_Ce1 k ℓ ξ R m := by
  have h1R : 0 < 1 - R := by linarith
  have := n77_g9_KD_nonneg (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m)
  have := n77_g9_KD_nonneg (fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ))) (2 * m)
  have : 0 ≤ ∑ i ∈ range m, ‖n77_g9_S (n77_g9_cz k ℓ ξ) i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  simp only [n77_g9_Ce1, n77_g9_CW]; positivity

/-- The algebraic identity behind `n77_g9_err1`. -/
lemma n77_g9_T1W_id {k ℓ : ℕ} (h2 : ℓ ≤ k) {t : ℝ} {ξ y : ℂ}
    (hq1 : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ < 1) {r : ℕ} (hWx : n77_g9_W ξ y r ≠ 0) :
    n77_g9_T1 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) r *
        n77_g9_W (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r -
        n77_g9_pi1 k ℓ ξ y r * n77_g9_h1 ℓ t ξ y r =
      ((-1) ^ r * ξ ^ n77_v7_A k r * ((Real.exp (-(t * n77_v7_A k r)) : ℝ) : ℂ) *
        n77_g9_W (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r) *
        ((1 - (((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (2 * r + 1)) *
            n77_g9_I1 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) r -
          (1 - ξ ^ (2 * r + 1)) * (n77_g9_S (n77_g9_cz k ℓ ξ) r *
            ((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ))) := by
  have hA : (n77_v7_A k r : ℝ) = n77_v7_Ep k ℓ r + ((r ^ 2 + ℓ * r : ℕ) : ℝ) := by
    rw [n77_v7_A_Ep h2 r]; push_cast; ring
  have hg : ((Real.exp (-(t * ((r ^ 2 + ℓ * r : ℕ) : ℝ))) : ℝ) : ℂ) =
      ((Real.exp (-(t * n77_v7_A k r)) : ℝ) : ℂ) *
        ((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, hA]; congr 2; ring
  rw [n77_g9_T1_eq h2 hq1, n77_g9_qpow]
  simp only [n77_g9_pi1, n77_g9_h1]
  rw [hg]
  field_simp

/-- **The error terms of `G₁`.** -/
lemma n77_g9_err1 {k ℓ m : ℕ} (h2 : ℓ ≤ k) (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y : ℂ}
    (hy : ‖y‖ ≤ R) (r : ℕ) :
    ‖n77_g9_T1 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) r *
        n77_g9_W (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r -
        n77_g9_pi1 k ℓ ξ y r * n77_g9_h1 ℓ t ξ y r‖ ≤
      n77_g9_Ce1 k ℓ ξ R m * (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hy1 : ‖y‖ < 1 := hy.trans_lt hR
  have h1R : 0 < 1 - R := by linarith
  have hρ0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hρ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqn : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ = Real.exp (-t) := by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hq1 : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ < 1 := by rw [hqn]; exact hρ1
  have hWx0 : n77_g9_W ξ y r ≠ 0 := by
    rw [← norm_pos_iff]
    exact (by positivity : (0 : ℝ) < ((1 - R) / (1 + R)) ^ m).trans_le
      (n77_g9_wlow hm hξ hξ1 hy hR r)
  rw [n77_g9_T1W_id h2 hq1 hWx0]
  set ρ := Real.exp (-t) with hρ
  set q : ℂ := (ρ : ℂ) * ξ with hq
  set A := n77_v7_A k r
  set Ep := n77_v7_Ep k ℓ r
  set Em := n77_v7_Em k ℓ r
  set fp := Real.exp (t * Ep)
  set fm := Real.exp (t * Em)
  set S := n77_g9_S (n77_g9_cz k ℓ ξ) r
  set cm : ℕ → ℂ := fun i ↦ n77_g9_cz k ℓ ξ (-(i : ℤ)) with hcm
  set Bm := n77_g9_Cs cm r - n77_g9_cb cm (2 * m)
  set KDp := n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m)
  set KDm := n77_g9_KD cm (2 * m)
  set KS := ∑ i ∈ range m, ‖n77_g9_S (n77_g9_cz k ℓ ξ) i‖
  set I := n77_g9_I1 k ℓ q r
  set Z : ℂ := S * fp + Bm * ((fm : ℂ) - fp)
  have hI := n77_g9_I1_approx h2 hm hp ht.le r
  -- bounds of the pieces
  have hKDp := n77_g9_KD_nonneg (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m)
  have hKDm := n77_g9_KD_nonneg cm (2 * m)
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hSb : ‖S‖ ≤ KS := n77_g9_per_le hm (f := fun r ↦ ‖n77_g9_S (n77_g9_cz k ℓ ξ) r‖)
    (fun i ↦ by rw [n77_g9_S_shift hc, norm_neg]) (fun _ ↦ norm_nonneg _) r
  obtain ⟨hcmP, hcm0⟩ := n77_g9_anti_facts (u := cm) (m := m) (n77_g9_cm_anti hm hp)
  have hBm : ‖Bm‖ ≤ KDm := n77_g9_B_le (by omega) hcmP hcm0 r
  have hfp0 : 0 < fp := Real.exp_pos _
  have hfm : fm ≤ fp := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast n77_g9_Em_le_Ep h2 r) ht.le)
  have hdiff : fp - fm ≤ fp * (t * ((2 * k + 1) * r)) := by
    refine n77_g9_dexp ht.le (n77_g9_Em_le_Ep h2 r) ?_
    simp only [n77_v7_Ep, n77_v7_Em]
    have : 2 * k + 1 - ℓ ≤ 2 * k + 1 := Nat.sub_le _ _
    have h' : ((2 * k + 1 - ℓ : ℕ) : ℝ) ≤ 2 * k + 1 := by exact_mod_cast this
    push_cast; nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r), (ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]
  have hX : ‖(1 : ℂ) - q ^ (2 * r + 1)‖ ≤ 2 := by
    refine n77_g9_norm_one_sub_le.trans ?_
    rw [norm_pow, hqn]; linarith [pow_le_one₀ hρ0.le hρ1.le (n := 2 * r + 1)]
  have hY : ‖ξ ^ (2 * r + 1) - q ^ (2 * r + 1)‖ ≤ (2 * r + 1) * t := by
    rw [hq, mul_pow, show ξ ^ (2 * r + 1) - (ρ : ℂ) ^ (2 * r + 1) * ξ ^ (2 * r + 1) =
      ξ ^ (2 * r + 1) * ((1 - ρ ^ (2 * r + 1) : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_pow,
      hξ1, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [pow_le_one₀ hρ0.le hρ1.le (n := 2 * r + 1)])]
    have := n77_g9_one_sub_pow_le hρ0.le hρ1.le (2 * r + 1)
    have h1ρ : 1 - ρ ≤ t := by linarith [Real.add_one_le_exp (-t)]
    push_cast at this
    nlinarith
  have hA : (A : ℝ) = Ep + ((r ^ 2 + ℓ * r : ℕ) : ℝ) := by
    simp only [A, Ep]; rw [n77_v7_A_Ep h2 r]; push_cast; ring
  have key : (1 - q ^ (2 * r + 1)) * I - (1 - ξ ^ (2 * r + 1)) * (S * fp) =
      (1 - q ^ (2 * r + 1)) * (I - Z) + (1 - q ^ (2 * r + 1)) * (Bm * ((fm : ℂ) - fp)) +
          (ξ ^ (2 * r + 1) - q ^ (2 * r + 1)) * (S * fp) := by
    simp only [Z]; ring
  rw [key, norm_mul]
  have hpre : ‖(-1) ^ r * ξ ^ A * ((Real.exp (-(t * A)) : ℝ) : ℂ) * n77_g9_W q y r‖ ≤
      Real.exp (-(t * A)) * (n77_g9_CW R m *
        Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r + 0))) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      hξ1, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      add_zero]
    exact mul_le_mul_of_nonneg_left (n77_g9_Wq_le hm hξ hξ1 hy hR ht.le ht1 r)
      (Real.exp_pos _).le
  have hbr : ‖(1 - q ^ (2 * r + 1)) * (I - Z) + (1 - q ^ (2 * r + 1)) * (Bm * ((fm : ℂ) - fp)) +
      (ξ ^ (2 * r + 1) - q ^ (2 * r + 1)) * (S * fp)‖ ≤
      fp * (((r : ℝ) + 1) * t) * (4 * (2 * k + 1) * (KDp + KDm) + 2 * (2 * k + 1) * KDm +
        2 * KS) := by
    have hfmfp : ‖(fm : ℂ) - fp‖ = fp - fm := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    have hSfp : ‖S * fp‖ ≤ KS * fp := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfp0.le]
      exact mul_le_mul_of_nonneg_right hSb hfp0.le
    have hr : (r : ℝ) ≤ r + 1 := by linarith
    have ht0 := ht.le
    have hrt : 0 ≤ (r : ℝ) * t := by positivity
    calc _ ≤ ‖(1 - q ^ (2 * r + 1)) * (I - Z)‖ + ‖(1 - q ^ (2 * r + 1)) * (Bm * ((fm : ℂ) - fp))‖
            + ‖(ξ ^ (2 * r + 1) - q ^ (2 * r + 1)) * (S * fp)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * (2 * (KDp + KDm) * (fp * (t * ((2 * k + 1) * r)))) +
            2 * (KDm * (fp * (t * ((2 * k + 1) * r)))) + (2 * r + 1) * t * (KS * fp) := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, hfmfp]
          gcongr
      _ ≤ _ := by
          have hX0 : 0 ≤ 4 * (2 * k + 1) * (KDp + KDm) * fp * t := by positivity
          have h1 : 2 * (2 * (KDp + KDm) * (fp * (t * ((2 * k + 1) * r)))) ≤
              fp * (((r : ℝ) + 1) * t) * (4 * (2 * k + 1) * (KDp + KDm)) := by
            calc 2 * (2 * (KDp + KDm) * (fp * (t * ((2 * k + 1) * r))))
                = (4 * (2 * k + 1) * (KDp + KDm) * fp * t) * r := by ring
              _ ≤ (4 * (2 * k + 1) * (KDp + KDm) * fp * t) * (r + 1) := by gcongr
              _ = _ := by ring
          have hY0 : 0 ≤ 2 * (2 * k + 1) * KDm * fp * t := by positivity
          have h2' : 2 * (KDm * (fp * (t * ((2 * k + 1) * r)))) ≤
              fp * (((r : ℝ) + 1) * t) * (2 * (2 * k + 1) * KDm) := by
            calc 2 * (KDm * (fp * (t * ((2 * k + 1) * r))))
                = (2 * (2 * k + 1) * KDm * fp * t) * r := by ring
              _ ≤ (2 * (2 * k + 1) * KDm * fp * t) * (r + 1) := by gcongr
              _ = _ := by ring
          have hKS0 : 0 ≤ KS := sum_nonneg fun _ _ ↦ norm_nonneg _
          have hZ0 : 0 ≤ fp * t * KS := by positivity
          have h3 : (2 * r + 1) * t * (KS * fp) ≤ fp * (((r : ℝ) + 1) * t) * (2 * KS) := by
            calc (2 * r + 1) * t * (KS * fp) = (fp * t * KS) * (2 * r + 1) := by ring
              _ ≤ (fp * t * KS) * (2 * (r + 1)) := by gcongr; linarith
              _ = _ := by ring
          linarith
  have hgg : (r : ℝ) ^ 2 ≤ ((r ^ 2 + ℓ * r : ℕ) : ℝ) := by
    push_cast; nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r), (ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]
  have hfin := n77_g9_exp_final ht.le ht1 (by positivity : 0 ≤ R * m / (1 - R)) le_rfl r hgg
  have hAfp : Real.exp (-(t * A)) * fp = Real.exp (-(t * ((r ^ 2 + ℓ * r : ℕ) : ℝ))) := by
    simp only [fp]; rw [← Real.exp_add, hA]; congr 1; ring
  have hCerr : 0 ≤ 4 * (2 * k + 1) * (KDp + KDm) + 2 * (2 * k + 1) * KDm + 2 * KS := by
    have : 0 ≤ KS := sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  have hCW : 0 ≤ n77_g9_CW R m := by simp only [n77_g9_CW]; positivity
  calc _ ≤ (Real.exp (-(t * A)) * (n77_g9_CW R m *
        Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r + 0)))) *
        (fp * (((r : ℝ) + 1) * t) * (4 * (2 * k + 1) * (KDp + KDm) + 2 * (2 * k + 1) * KDm +
          2 * KS)) := mul_le_mul hpre hbr (norm_nonneg _) (by positivity)
    _ = (4 * (2 * k + 1) * (KDp + KDm) + 2 * (2 * k + 1) * KDm + 2 * KS) * n77_g9_CW R m *
        (Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r + 0)) *
          Real.exp (-(t * ((r ^ 2 + ℓ * r : ℕ) : ℝ)))) * (((r : ℝ) + 1) * t) := by
        rw [← hAfp]; ring
    _ ≤ (4 * (2 * k + 1) * (KDp + KDm) + 2 * (2 * k + 1) * KDm + 2 * KS) * n77_g9_CW R m *
        (Real.exp ((R * m / (1 - R) + 0 + 1) ^ 2 + 0) * Real.exp (-(t * r ^ 2 / 4))) *
          (((r : ℝ) + 1) * t) := by gcongr
    _ = _ := by simp only [n77_g9_Ce1]; ring

/-- **The uniform bound for `G₁`**: `|G₁(e^{−t}ξ, y)| ≤ M` for `0 < t ≤ 1`, `|y| ≤ R`. -/
theorem n77_g9_bd1 {k ℓ : ℕ} (h2 : ℓ ≤ k) {m : ℕ} (hm : 0 < m) {ξ : ℂ}
    (hp : IsPrimitiveRoot ξ m) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : ℂ, ‖y‖ ≤ R →
      ‖n77_g9_G1 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) y‖ ≤ M := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have h1R : 0 < 1 - R := by linarith
  set KS := ∑ i ∈ range m, ‖n77_g9_S (n77_g9_cz k ℓ ξ) i‖
  set CV := n77_g9_CV R m
  have hCV := n77_g9_CV_nonneg hR0 hR m
  set Ch := CV * (2 * R / (1 - R) ^ 2 + (ℓ + 2)) * Real.exp ((R * m / (1 - R) + 2) ^ 2 + 1) + CV
  have hCh : 0 ≤ Ch := by positivity
  set Kπ := m * (2 * KS * ((1 + R) / (1 - R)) ^ m)
  refine ⟨Kπ * (19 * Ch) + 9 * n77_g9_Ce1 k ℓ ξ R m, fun t ht ht1 y hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := hy.trans_lt hR
  set q : ℂ := ((Real.exp (-t) : ℝ) : ℂ) * ξ with hq
  have hqn : ‖q‖ = Real.exp (-t) := by
    rw [hq, norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : q ≠ 0 := by rw [← norm_pos_iff, hqn]; exact Real.exp_pos _
  have hsum : Summable fun r ↦ n77_g9_T1 k ℓ q r * n77_g9_W q y r :=
    Summable.of_norm_bounded
      ((n77_g9_summable_aux (norm_pos_iff.mpr hq0) hq1).mul_left
        (4 * Real.exp (R / ((1 - R) * (1 - ‖q‖)))))
      fun r ↦ n77_g9_G1_term_le h2 hq0 hq1 hy hR r
  refine n77_g9_tsum_le hsum fun N ↦ ?_
  have hdec : ∑ r ∈ range N, n77_g9_T1 k ℓ q r * n77_g9_W q y r =
      ∑ r ∈ range N, (n77_g9_pi1 k ℓ ξ y r * n77_g9_h1 ℓ t ξ y r +
        (n77_g9_T1 k ℓ q r * n77_g9_W q y r - n77_g9_pi1 k ℓ ξ y r * n77_g9_h1 ℓ t ξ y r)) :=
    sum_congr rfl fun r _ ↦ by ring
  rw [hdec]
  refine n77_g9_sum_bound hm (n77_g9_pi1_per hm hp hy1) (n77_g9_pi1_sum hm hp hy1) ht.le ht1
    ?_ hCh (n77_g9_Ce1_nonneg k ℓ ξ hR0 hR m) ?_ ?_
    (fun r ↦ n77_g9_err1 h2 hm hp hR0 hR ht ht1 hy r) N
  · calc ∑ j ∈ range m, ‖n77_g9_pi1 k ℓ ξ y j‖
        ≤ ∑ _j ∈ range m, 2 * KS * ((1 + R) / (1 - R)) ^ m :=
          sum_le_sum fun j hj ↦ n77_g9_pi1_le hm hp hy hR (mem_range.mp hj)
      _ = Kπ := by rw [sum_const, card_range, nsmul_eq_mul]
  · have h0 := n77_g9_V_le hm hξ hξ1 hy hR ht.le ht1 0
    simp only [n77_g9_h1, CharP.cast_eq_zero, zero_mul, mul_zero, zero_div, add_zero,
      Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.cast_zero, neg_zero, Complex.ofReal_one, one_mul] at h0 ⊢
    refine h0.trans ?_
    have : 0 ≤ CV * (2 * R / (1 - R) ^ 2 + (ℓ + 2)) * Real.exp ((R * m / (1 - R) + 2) ^ 2 + 1) :=
      by positivity
    linarith
  · intro r
    refine (n77_g9_h1_diff ℓ hm hξ hξ1 hy hR ht ht1 r).trans ?_
    have hE : 0 ≤ ((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4)) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hE

end MockTheta.N77
