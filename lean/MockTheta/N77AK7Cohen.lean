module

public import MockTheta.N77AK7AFricke
public import MockTheta.N77AK7FrickeN
import Mathlib.Tactic

/-!
# Cohen's Fricke symmetry `n77_ak2_Cohen`

`n77_ak7_B_eq`: `B(V) = Σ_n n T(n) K₀(π|n|V/12) = ∫₀^L Θ₀[N](V, u) du`, by the unfolding of
`N77AK7AFricke` with the weight `h(N) = N`. With `n77_ak7_FrickeN` this gives
`B(1/(2V)) = 2√2·V³·B(V)` (`n77_ak7_B_fricke`), hence `u_x(1/(2y)) = 2y²u_x(y)`
(`n77_ak7_ux_fricke`). Together with `n77_ak7_u_fricke` this proves the hypothesis
`n77_ak2_Cohen` (`n77_ak7_Cohen`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-- `h⁺(n)·n`. -/
def n77_ak7_hpN (n : ℤ) : ℝ := n77_ak7_hp n * n

lemma n77_ak7_HW_hpN : n77_ak7_HW n77_ak7_hpN := ⟨1, fun n ↦ by
  unfold n77_ak7_hpN n77_ak7_hp
  split_ifs <;> simp only [one_mul, zero_mul, abs_zero, one_mul] <;>
    linarith [abs_nonneg (n : ℝ)]⟩

theorem n77_ak7_B_pos {V : ℝ} (hV : 0 < V) :
    HasSum (fun n ↦ ((if 0 < n then (N75.n75_q_T n : ℝ) else 0) * n) * n77_ak7_Kr V n)
      (∫ u in 0..n77_ak7_L, n77_ak7_Th0 n77_ak7_hpN V u) := by
  refine n77_ak7_pipeline hV (g := n77_ak7_g0) (fun q ↦ (n77_ak7_l0_g0 q).1)
    (fun q ↦ (n77_ak7_l0_g0 q).2) n77_ak7_phi0_g0 n77_ak7_N0_g0 n77_ak7_l0_mul n77_ak7_nz0
    (n77_ak7_maj0 n77_ak7_HW_hpN hV _) fun n ↦
      ((n77_ak7_C0 n).mul_right (n : ℝ)).congr_fun fun q ↦ ?_
  unfold n77_ak7_hpN n77_ak7_hp
  by_cases hp : 0 < n77_ak7_N0 q
  · simp only [hp, ite_true, one_mul, n77_ak7_cone0 q hp, and_true]
    split_ifs with h
    · rw [h.1]
    · simp
  · simp [hp]

theorem n77_ak7_B_neg {V : ℝ} (hV : 0 < V) :
    HasSum (fun n ↦ ((if n < 0 then (N75.n75_q_T n : ℝ) else 0) * n) * n77_ak7_Kr V n)
      (-∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ n77_ak7_hpN (-n)) V u) := by
  have hD : HasSum (fun N ↦ ((if 0 < N then 2 * (N75.n75_q_T (-N) : ℝ) else 0) * N) *
      n77_ak7_Kr V N) (∫ u in 0..n77_ak7_L, n77_ak7_ThD n77_ak7_hpN V u) := by
    refine n77_ak7_pipeline hV (g := n77_ak7_gD) (fun q ↦ (n77_ak7_lD_gD q).1)
      (fun q ↦ (n77_ak7_lD_gD q).2) n77_ak7_chi_gD n77_ak7_ND_gD n77_ak7_lD_mul n77_ak7_nzD
      (n77_ak7_majD n77_ak7_HW_hpN hV _) fun n ↦
        ((n77_ak7_CD n).mul_right (n : ℝ)).congr_fun fun q ↦ ?_
    unfold n77_ak7_hpN n77_ak7_hp
    by_cases hp : 0 < n77_ak7_ND q
    · simp only [hp, ite_true, one_mul, n77_ak7_coneD q hp, and_true]
      split_ifs with h
      · rw [h.1]
      · simp
    · simp [hp]
  rw [n77_ak7_int_ThD n77_ak7_HW_hpN hV] at hD
  have h2 := ((Equiv.neg ℤ).hasSum_iff.2 hD).mul_left (-1 / 2)
  convert h2 using 1
  · funext n
    simp only [Function.comp_apply, Equiv.neg_apply, n77_ak7_Kr_neg, neg_neg]
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · ring

lemma n77_ak7_HW_neg_id : n77_ak7_HW fun n ↦ -(n : ℝ) := ⟨1, fun n ↦ by
  rw [abs_neg, one_mul]; linarith [abs_nonneg (n : ℝ)]⟩

/-- **`B` as a theta integral.** -/
theorem n77_ak7_B_eq {V : ℝ} (hV : 0 < V) :
    n77_ak2_B V = ((∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ (n : ℝ)) V u : ℝ) : ℂ) := by
  have hs := (n77_ak7_B_pos hV).add (n77_ak7_B_neg hV)
  have hint : ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ (n : ℝ)) V u =
      (∫ u in 0..n77_ak7_L, n77_ak7_Th0 n77_ak7_hpN V u) +
        -∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ n77_ak7_hpN (-n)) V u := by
    rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub
      ((n77_ak7_Th0_cont n77_ak7_HW_hpN hV).intervalIntegrable _ _)
      ((n77_ak7_Th0_cont (n77_ak7_HW_neg n77_ak7_HW_hpN) hV).intervalIntegrable _ _)]
    congr 1; funext u
    unfold n77_ak7_Th0
    rw [← (n77_ak7_summable0 n77_ak7_HW_hpN hV u).tsum_sub
      (n77_ak7_summable0 (n77_ak7_HW_neg n77_ak7_HW_hpN) hV u)]
    congr 1; funext q
    have h0 : n77_ak7_N0 q ≠ 0 := by have := n77_ak7_N0_mod q; omega
    unfold n77_ak7_hpN n77_ak7_hp
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [if_neg (by omega), if_pos (by omega)]; push_cast; ring
    · rw [if_pos h, if_neg (by omega)]; push_cast; ring
  rw [hint]
  have hs' : HasSum (fun n : ℤ ↦ ((((n : ℝ) * N75.n75_q_T n : ℝ) * n77_ak7_Kr V n : ℝ) : ℂ))
      (((∫ u in 0..n77_ak7_L, n77_ak7_Th0 n77_ak7_hpN V u) +
        -∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ n77_ak7_hpN (-n)) V u : ℝ) : ℂ) := by
    refine Complex.hasSum_ofReal.2 (hs.congr_fun fun n ↦ ?_)
    rcases lt_trichotomy n 0 with h | h | h
    · rw [if_neg (by omega), if_pos h]; ring
    · subst h; simp
    · rw [if_pos h, if_neg (by omega)]; ring
  rw [← hs'.tsum_eq, n77_ak2_B]
  congr 1; funext n
  rw [n77_ak2_T, n77_ak7_besselK_ofReal, n77_ak7_Kr]
  push_cast
  ring_nf

/-! ### The Fricke law for `B` -/

theorem n77_ak7_B_fricke {V : ℝ} (hV : 0 < V) :
    n77_ak2_B (1 / (2 * V)) = ((2 * √2 * V ^ 3 : ℝ) : ℂ) * n77_ak2_B V := by
  have hw : (0 : ℝ) < 1 / (2 * V) := by positivity
  rw [n77_ak7_B_eq hw, n77_ak7_B_eq hV]
  have e : ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ (n : ℝ)) (1 / (2 * V)) u =
      -(√2 * V ^ 3) * ∫ u in 0..n77_ak7_L, n77_ak7_ThD (fun n ↦ (n : ℝ)) V u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u; exact n77_ak7_FrickeN hV u
  rw [e, n77_ak7_int_ThD n77_ak7_HW_id hV]
  have hneg : ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ ((-n : ℤ) : ℝ)) V u =
      -∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ (n : ℝ)) V u := by
    rw [← intervalIntegral.integral_neg]
    congr 1; funext u
    unfold n77_ak7_Th0
    rw [← tsum_neg]
    congr 1; funext q; push_cast; ring
  rw [hneg, ← Complex.ofReal_mul]
  congr 1
  ring

/-- **The `u_x` half of Cohen's identity**: `u_x(1/(2y)) = 2y²u_x(y)`. -/
theorem n77_ak7_ux_fricke {y : ℝ} (hy : 0 < y) :
    n77_ak2_ux (1 / (2 * y)) = 2 * y ^ 2 * n77_ak2_ux y := by
  rw [n77_ak2_ux, n77_ak2_ux, n77_ak7_B_fricke hy, ← mul_assoc]
  have hs : √(1 / (2 * y)) * (2 * √2 * y ^ 3) = 2 * y ^ 2 * √y := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * y), Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 0 < √2 := by positivity
    have hy' : 0 < √y := Real.sqrt_pos.2 hy
    field_simp
    rw [Real.sq_sqrt hy.le]
  have : ((π / 12 * √(1 / (2 * y)) : ℝ) : ℂ) * ((2 * √2 * y ^ 3 : ℝ) : ℂ) =
      2 * (y : ℂ) ^ 2 * ((π / 12 * √y : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    rw [show π / 12 * √(1 / (2 * y)) * (2 * √2 * y ^ 3) =
      π / 12 * (√(1 / (2 * y)) * (2 * √2 * y ^ 3)) by ring, hs]
    push_cast; ring
  rw [this]; ring

/-- **Cohen's Fricke symmetry on the imaginary axis** (the hypothesis `n77_ak2_Cohen`). -/
theorem n77_ak7_Cohen : n77_ak2_Cohen := fun _ hy ↦
  ⟨n77_ak7_u_fricke hy, n77_ak7_ux_fricke hy⟩

end MockTheta.N77
