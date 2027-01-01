module

public import MockTheta.N77LVoB
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# `V_{±1}°(e(−1/N)) = ∓N/2 + O(N^{1/2})`, `N` odd

A sharpening of `N77LVoB.lean` (`n77_ll_Vo_size`, error `O(N^{3/4})`). In the summation by
parts of `Σ_{j<M} ((−1)^j e(−u_j²/N) − (−1)^j)·cot(πu_j/N)` the partial sums `D_k` of
`a_j − (−1)^j` are used in three ranges: `|D_k| ≤ 4πk²/N` for `k ≤ J₀ ≈ N^{1/2}`
(`n77_ll_D_le`), `|D_k| ≤ 6` for `k ≤ N/8`, where the phase step `θ_j` of `a_j` is at least `1/4`
(Kusmin–Landau, `n77_ll_ga_block`), and `|D_k| ≤ 20N^{1/2} + 1` beyond (`n77_ll_S_le`), where the
cotangent weights are `O(1)`. So `|V_{−1}° + N/2| ≤ 64N^{1/2}` and `|V_1° − N/2| ≤ 65N^{1/2}`
for `N ≥ 257`. (Numerically `|V_{−1}° + N/2| ≈ 0.707·N^{1/2}`: the order is right.)
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75 QSeries.Analytic

/-- The partial sums of `a_j − (−1)^j` are at most `6` up to `k ≤ N/8`. -/
lemma n77_h8_D_mid (M k : ℕ) (hk : k ≤ M) (h8 : 8 * k ≤ 2 * M + 1) :
    ‖∑ j ∈ range k, (n77_ll_ga M j - (-1) ^ j)‖ ≤ 6 := by
  have hp := Real.pi_gt_three
  have hb := n77_ll_ga_block M 0 k (δ := 1 / 4) (by norm_num) (by omega) (Or.inl fun j hj ↦ by
    have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
    have hj8 : 8 * (j : ℝ) + 8 ≤ (2 * M + 1 : ℕ) := by
      have : 8 * j + 8 ≤ 2 * M + 1 := by omega
      exact_mod_cast this
    rw [zero_add, n77_ll_th]
    have : (2 * (j : ℝ) + 2) / (2 * M + 1 : ℕ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hN]; linarith
    linarith)
  simp only [zero_add] at hb
  rw [sum_sub_distrib]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_sum_neg_one_pow_le_complex k
  have h2 : 3 / (Real.pi * (1 / 4)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The error of `V_{−1}° ≈ −N/2` for cuts `J₀ ≤ A`, `8A ≤ N`. -/
theorem n77_h8_Vo_bound (M J0 A : ℕ) (h1 : 1 ≤ J0) (h2 : J0 ≤ A) (h3 : A + 1 ≤ M)
    (h8 : 8 * A ≤ 2 * M + 1) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      4 + 8 * J0 + 6 * ((2 * M + 1 : ℕ) / (Real.pi * J0)) +
        (20 * Real.sqrt (2 * M + 1 : ℕ) + 1) * ((2 * M + 1 : ℕ) / (Real.pi * n77_ll_u A)) := by
  have hp := Real.pi_pos
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  set Nr : ℝ := ((2 * M + 1 : ℕ) : ℝ) with hNr
  set Smax : ℝ := 20 * Real.sqrt (2 * M + 1 : ℕ) + 1 with hSmax
  set f : ℕ → ℂ := fun j ↦ n77_ll_ga M j - (-1) ^ j with hf
  set E : ℂ := ∑ j ∈ range M, f j * (n77_ll_w M j : ℂ) with hE
  set R : ℝ := ∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_w M j with hR
  have hsum : ∑ j ∈ range M, n77_ll_ga M j * (n77_ll_w M j : ℂ) = (R : ℂ) + E := by
    rw [hE, hR, hf]; push_cast
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [n77_ll_Vo_eq, hsum]
  have hmain := n77_ll_main M (by omega)
  rw [← hR] at hmain
  have hDS : ∀ k ≤ M, ‖∑ j ∈ range k, f j‖ ≤ Smax := by
    intro k hk
    rw [hf, sum_sub_distrib]
    refine (norm_sub_le _ _).trans ?_
    have := n77_ll_S_le M k (by omega) hk
    have := norm_sum_neg_one_pow_le_complex k
    linarith
  have hDm : ∀ k ≤ A, ‖∑ j ∈ range k, f j‖ ≤ 6 := fun k hk ↦
    n77_h8_D_mid M k (by omega) (by omega)
  have hDs : ∀ k, ‖∑ j ∈ range k, f j‖ ≤ 4 * Real.pi * k ^ 2 / Nr := fun k ↦ n77_ll_D_le M k
  have hwp : ∀ j < M, 0 < n77_ll_w M j := fun j hj ↦ (n77_ll_w_pos_le M j hj).1
  have hwa : ∀ i < M - 1, |n77_ll_w M (i + 1) - n77_ll_w M i| =
      n77_ll_w M i - n77_ll_w M (i + 1) := by
    intro i hi
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (n77_ll_w_anti M i (by omega)))]
  have hanti : ∀ B n : ℕ, B + n ≤ M - 1 →
      ∑ i ∈ range n, |n77_ll_w M (B + i + 1) - n77_ll_w M (B + i)| =
        n77_ll_w M B - n77_ll_w M (B + n) := by
    intro B n hBn
    have := sum_abs_sub_of_antitone (fun i ↦ n77_ll_w M (B + i)) n
      (fun i hi ↦ by
        rw [show B + (i + 1) = B + i + 1 by ring]
        exact n77_ll_w_anti M _ (by omega))
    simp only [show ∀ i, B + (i + 1) = B + i + 1 from fun i ↦ by ring, add_zero] at this
    exact this
  have hEb : ‖E‖ ≤ 8 * J0 + 6 * (Nr / (Real.pi * J0)) +
      Smax * (Nr / (Real.pi * n77_ll_u A)) := by
    refine (norm_sum_mul_ofReal_le f (n77_ll_w M) M).trans ?_
    rw [sum_range_split _ (show J0 ≤ M - 1 by omega),
      sum_range_split _ (show A - J0 ≤ M - 1 - J0 by omega)]
    -- part a: `k ≤ J₀`
    have ha : ∑ i ∈ range J0, |n77_ll_w M (i + 1) - n77_ll_w M i| *
        ‖∑ j ∈ range (i + 1), f j‖ ≤ 8 * J0 := by
      calc _ ≤ ∑ i ∈ range J0, (n77_ll_w M i - n77_ll_w M (i + 1)) *
            (4 * Real.pi / Nr * ((i : ℝ) + 1) ^ 2) := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [hwa i (by have := mem_range.1 hi; omega)]
            refine mul_le_mul_of_nonneg_left ((hDs _).trans (le_of_eq ?_)) ?_
            · push_cast; ring
            · exact sub_nonneg.2 (n77_ll_w_anti M i (by have := mem_range.1 hi; omega))
        _ = 4 * Real.pi / Nr * ∑ i ∈ range J0, (n77_ll_w M i - n77_ll_w M (i + 1)) *
            ((i : ℝ) + 1) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
        _ ≤ 4 * Real.pi / Nr * ∑ i ∈ range J0, (2 * Nr / Real.pi) := by
            rw [n77_ll_parts_sq]
            gcongr
            have : 0 ≤ (J0 : ℝ) ^ 2 * n77_ll_w M J0 := by
              have := hwp J0 (by omega); positivity
            refine (sub_le_self _ this).trans (sum_le_sum fun i hi ↦ ?_)
            have hi' := mem_range.1 hi
            have hw := (n77_ll_w_pos_le M i (by omega)).2
            have hu := n77_ll_u_pos i
            calc (2 * (i : ℝ) + 1) * n77_ll_w M i ≤
                (2 * (i : ℝ) + 1) * (Nr / (Real.pi * n77_ll_u i)) :=
                  by gcongr
              _ = 2 * Nr / Real.pi := by
                  unfold n77_ll_u at hu ⊢; field_simp
        _ = 8 * J0 := by
            rw [sum_const, card_range, nsmul_eq_mul]; field_simp; ring
    -- part b: `J₀ < k ≤ A`
    have hb : ∑ i ∈ range (A - J0), |n77_ll_w M (J0 + i + 1) - n77_ll_w M (J0 + i)| *
        ‖∑ j ∈ range (J0 + i + 1), f j‖ ≤ 6 * (n77_ll_w M J0 - n77_ll_w M A) := by
      calc _ ≤ ∑ i ∈ range (A - J0), |n77_ll_w M (J0 + i + 1) - n77_ll_w M (J0 + i)| * 6 := by
            refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hDm _ ?_) (abs_nonneg _)
            have := mem_range.1 hi; omega
        _ = 6 * (n77_ll_w M J0 - n77_ll_w M A) := by
            rw [← sum_mul, mul_comm, hanti J0 (A - J0) (by omega),
              show J0 + (A - J0) = A by omega]
    -- part c: `k > A`
    have hc : ∑ i ∈ range (M - 1 - J0 - (A - J0)),
        |n77_ll_w M (J0 + (A - J0 + i) + 1) - n77_ll_w M (J0 + (A - J0 + i))| *
        ‖∑ j ∈ range (J0 + (A - J0 + i) + 1), f j‖ ≤
          Smax * (n77_ll_w M A - n77_ll_w M (M - 1)) := by
      have e : ∀ i, J0 + (A - J0 + i) = A + i := fun i ↦ by omega
      simp only [e]
      calc _ ≤ ∑ i ∈ range (M - 1 - J0 - (A - J0)),
            |n77_ll_w M (A + i + 1) - n77_ll_w M (A + i)| * Smax := by
            refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hDS _ ?_) (abs_nonneg _)
            have := mem_range.1 hi; omega
        _ = Smax * (n77_ll_w M A - n77_ll_w M (M - 1)) := by
            rw [← sum_mul, mul_comm, hanti A _ (by omega),
              show A + (M - 1 - J0 - (A - J0)) = M - 1 by omega]
    have hbd : |n77_ll_w M (M - 1)| * ‖∑ j ∈ range M, f j‖ ≤ Smax * n77_ll_w M (M - 1) := by
      rw [abs_of_pos (hwp _ (by omega)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hDS M le_rfl) (hwp _ (by omega)).le
    have hwJ : n77_ll_w M J0 ≤ Nr / (Real.pi * J0) := by
      refine (n77_ll_w_pos_le M J0 (by omega)).2.trans ?_
      gcongr
      unfold n77_ll_u; linarith
    have hwA : n77_ll_w M A ≤ Nr / (Real.pi * n77_ll_u A) := (n77_ll_w_pos_le M A (by omega)).2
    have hwA0 := hwp A (by omega)
    have hS0 : 0 ≤ Smax := by positivity
    have := mul_le_mul_of_nonneg_left hwA hS0
    nlinarith
  have e : (1 / 2 : ℂ) - ((R : ℂ) + E) + ((2 * M + 1 : ℕ) : ℂ) / 2 =
      ((1 / 2 - (R - Nr / 2) : ℝ) : ℂ) - E := by rw [hNr]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have : |1 / 2 - (R - Nr / 2)| ≤ 1 / 2 + 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  linarith

/-- `V_{−1}°(e(−1/N)) = −N/2 + O(N^{1/2})`: for `N = 2M + 1 ≥ 257`, `|V_{−1}° + N/2| ≤ 64√N`. -/
theorem n77_h8_Vo_size (M : ℕ) (hM : 128 ≤ M) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      64 * Real.sqrt (2 * M + 1 : ℕ) := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  set N := 2 * M + 1 with hNdef
  set Nr : ℝ := (N : ℝ) with hNr
  have hN257 : (257 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast (by omega : 257 ≤ N)
  set s := Real.sqrt Nr with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s * s = Nr := Real.mul_self_sqrt (by linarith)
  have hs16 : 16 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  set J0 := Nat.sqrt N + 1 with hJ0
  set A := N / 8 with hA
  have hJs : s < J0 := by
    rw [hJ0, hs, hNr]; push_cast; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hJs1 : (J0 : ℝ) ≤ s + 1 := by
    rw [hJ0, hs, hNr]; push_cast
    linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
  have hA8 : (Nr - 7) / 8 ≤ A := by
    have : N ≤ 8 * A + 7 := by omega
    have : Nr ≤ 8 * (A : ℝ) + 7 := by rw [hNr]; exact_mod_cast this
    linarith
  have hJA : J0 ≤ A := by
    have : (J0 : ℝ) ≤ A := by nlinarith
    exact_mod_cast this
  have hAM : A + 1 ≤ M := by omega
  have hJ1 : 1 ≤ J0 := by omega
  refine (n77_h8_Vo_bound M J0 A hJ1 hJA hAM (by omega)).trans ?_
  rw [← hNdef, ← hNr, ← hs]
  have hJ0r : (0 : ℝ) < J0 := by linarith
  have hu : (Nr - 3) / 8 ≤ n77_ll_u A := by unfold n77_ll_u; linarith
  have hu0 : 0 < n77_ll_u A := n77_ll_u_pos A
  have h1 : 6 * (Nr / (Real.pi * J0)) ≤ 2 * s := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 3 * s ≤ Real.pi * J0 := by nlinarith
    nlinarith
  have h2 : Nr / (Real.pi * n77_ll_u A) ≤ 13 / 5 := by
    have hpd := Real.pi_gt_d2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : (20 * s + 1) * (Nr / (Real.pi * n77_ll_u A)) ≤ (20 * s + 1) * (13 / 5) := by
    gcongr
  linarith

/-- `V_1°(e(−1/N)) = N/2 + O(N^{1/2})`, from `V_1° = 1 − V_{−1}°` (Lemma P183 (b)). -/
theorem n77_h8_Vo1_size (M : ℕ) (hM : 128 ≤ M) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 - ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      65 * Real.sqrt (2 * M + 1 : ℕ) := by
  have hodd : Odd (2 * M + 1) := ⟨M, rfl⟩
  have hprim : IsPrimitiveRoot (n77_ll_zeta (2 * M + 1)) (2 * M + 1) := by
    rw [n77_ll_zeta, Complex.exp_neg]
    exact (Complex.isPrimitiveRoot_exp (2 * M + 1) (by omega)).inv
  have hsum := rk_P183b_sum hprim hodd (two_ne_zero) (k := 0)
    (n75_VZ_zero (n77_ll_zeta (2 * M + 1)) 0) (n75_VZ_rec (n77_ll_zeta (2 * M + 1)) 0)
    (n75_VZ_zero (n77_ll_zeta (2 * M + 1)) 1)
    (fun m ↦ by simpa using n75_VZ_rec (n77_ll_zeta (2 * M + 1)) 1 m)
  rw [sub_zero] at hsum
  have h := n77_h8_Vo_size M hM
  have hx : 1 ≤ Real.sqrt (2 * M + 1 : ℕ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ 2 * M + 1)
  rw [show rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 - ((2 * M + 1 : ℕ) : ℂ) / 2 =
    1 - (rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2) by
    rw [← hsum]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith

end MockTheta.N77
