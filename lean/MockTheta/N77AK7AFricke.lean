module

public import MockTheta.N77AK7Coef
public import MockTheta.N77AK7Fricke
import Mathlib.Tactic

/-!
# `A(V) = ∫₀^L Θ₀[1](V, u) du` and the Fricke law `A(1/(2V)) = √2·V·A(V)`

`n77_ak7_A_eq`: the series `A(V) = Σ_n T(n) K₀(π|n|V/12)` of `N77AK2Maass` is the integral of
the Siegel theta function `Θ₀[1](V, ·)` over one period. The positive `n` come from unfolding
`Θ₀` over the cone `Λ₀⁺` (`n77_ak7_C0`), the negative `n` from unfolding `Θ_D` over the cone
`D⁺` (`n77_ak7_CD`) and `∫Θ_D = 2∫Θ₀` (`n77_ak7_int_ThD`). With the Fricke law
`Θ₀[1](1/(2V), u) = (V/√2)Θ_D[1](V, u)` (`n77_ak7_Fricke`) this gives `n77_ak7_A_fricke`
and `n77_ak7_u_fricke`: `u(1/(2y)) = u(y)`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-- `K₀(π|n|V/12)`, as a real number. -/
def n77_ak7_Kr (V : ℝ) (n : ℤ) : ℝ := 1 / 2 * ∫ t, rexp (-(π * |(n : ℝ)| * V / 12 * cosh t))

lemma n77_ak7_Kr_neg (V : ℝ) (n : ℤ) : n77_ak7_Kr V (-n) = n77_ak7_Kr V n := by
  simp [n77_ak7_Kr]

/-! ### The unfolding pipeline -/

/-- Unfolding followed by regrouping by the norm. -/
theorem n77_ak7_pipeline {V : ℝ} (hV : 0 < V) {a b φ : ℤ × ℤ → ℝ} {Nf : ℤ × ℤ → ℤ}
    {g : Equiv.Perm (ℤ × ℤ)}
    (ha : ∀ q, a (g q) = a q * rexp n77_ak7_L) (hb : ∀ q, b (g q) = b q * rexp (-n77_ak7_L))
    (hφ : ∀ q, φ (g q) = φ q) (hN : ∀ q, Nf (g q) = Nf q) (hab : ∀ q, a q * b q = Nf q)
    (hnz : ∀ q, a q ≠ 0 ∧ b q ≠ 0 ∧ a q ^ 2 + b q ^ 2 - 14 * |a q * b q| ≠ 0) {h : ℤ → ℝ}
    (hmaj : ∃ G : ℤ × ℤ → ℝ, Summable G ∧ ∀ q u, |u| ≤ n77_ak7_L →
      |φ q * h (Nf q) * n77_ak7_f V u (a q) (b q)| ≤ G q)
    {t : ℤ → ℝ} (ht : ∀ n, HasSum (fun q ↦ if Nf q = n ∧
      a q ^ 2 + b q ^ 2 - 14 * |a q * b q| < 0 then φ q * h (Nf q) else 0) (t n)) :
    HasSum (fun n ↦ t n * n77_ak7_Kr V n)
      (∫ u in 0..n77_ak7_L, ∑' q, φ q * h (Nf q) * n77_ak7_f V u (a q) (b q)) := by
  obtain ⟨G, hG, hGb⟩ := hmaj
  have hL := n77_ak7_L_pos
  have hU := n77_ak7_unfold (w := fun q ↦ φ q * h (Nf q)) hV ha hb
    (fun q ↦ by simp only [hφ, hN]) (fun q _ ↦ hnz q) hG (fun q u hu ↦ by
      have := hGb q u (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
      rwa [abs_mul (φ q * h (Nf q)), abs_of_pos (n77_ak7_f_pos _ _ _ _)] at this)
  refine n77_ak7_fiber hU (k := n77_ak7_Kr V) (fun q ↦ ?_) ht
  split_ifs with hc
  · rw [n77_ak7_integral_f (hnz q).1 (hnz q).2.1, hab q, n77_ak7_Kr]
    congr 3; funext t; congr 3; ring
  · simp

/-! ### The symmetry `g_D` of `D` -/

/-- Multiplication by `η² = 7 + 4√3` on `D`. -/
def n77_ak7_gD : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (7 * p.1 + 4 * p.2 + 3, 12 * p.1 + 7 * p.2 + 5)
  invFun p := (7 * p.1 - 4 * p.2 - 1, -12 * p.1 + 7 * p.2 + 1)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

lemma n77_ak7_gD_apply (p : ℤ × ℤ) :
    n77_ak7_gD p = (7 * p.1 + 4 * p.2 + 3, 12 * p.1 + 7 * p.2 + 5) := rfl

lemma n77_ak7_chi_gD (p : ℤ × ℤ) : n77_ak7_chi (n77_ak7_gD p).1 = n77_ak7_chi p.1 := by
  rw [n77_ak7_gD_apply]; unfold n77_ak7_chi; dsimp only
  rcases (by omega : p.1 % 4 = 0 ∨ p.1 % 4 = 1 ∨ p.1 % 4 = 2 ∨ p.1 % 4 = 3) with h | h | h | h <;>
    split_ifs <;> first | omega | norm_num

lemma n77_ak7_ND_gD (p : ℤ × ℤ) : n77_ak7_ND (n77_ak7_gD p) = n77_ak7_ND p := by
  simp only [n77_ak7_gD_apply, n77_ak7_ND]; ring

lemma n77_ak7_lD_gD (p : ℤ × ℤ) :
    n77_ak7_lD (n77_ak7_gD p) = n77_ak7_lD p * rexp n77_ak7_L ∧
      n77_ak7_lDc (n77_ak7_gD p) = n77_ak7_lDc p * rexp (-n77_ak7_L) := by
  rw [n77_ak7_exp_L, n77_ak7_exp_neg_L]
  simp only [n77_ak7_gD_apply, n77_ak7_lD, n77_ak7_lDc]; push_cast
  constructor <;> rw [div_mul_eq_mul_div] <;> congr 1 <;>
    first
    | linear_combination (4 * (2 * (p.2 : ℝ) + 1)) * n77_ak7_s3
    | linear_combination (-4 * (2 * (p.2 : ℝ) + 1)) * n77_ak7_s3

/-! ### The two halves of `A` -/

/-- `h⁺ = 1_{n > 0}`. -/
def n77_ak7_hp (n : ℤ) : ℝ := if 0 < n then 1 else 0

lemma n77_ak7_HW_hp : n77_ak7_HW n77_ak7_hp := ⟨1, fun n ↦ by
  unfold n77_ak7_hp
  split_ifs <;> (simp only [abs_one, abs_zero, one_mul]; linarith [abs_nonneg (n : ℝ)])⟩

lemma n77_ak7_HW_one : n77_ak7_HW fun _ ↦ (1 : ℝ) := ⟨1, fun n ↦ by
  rw [abs_one, one_mul]; linarith [abs_nonneg (n : ℝ)]⟩

theorem n77_ak7_A_pos {V : ℝ} (hV : 0 < V) :
    HasSum (fun n ↦ (if 0 < n then (N75.n75_q_T n : ℝ) else 0) * n77_ak7_Kr V n)
      (∫ u in 0..n77_ak7_L, n77_ak7_Th0 n77_ak7_hp V u) := by
  refine n77_ak7_pipeline hV (g := n77_ak7_g0) (fun q ↦ (n77_ak7_l0_g0 q).1)
    (fun q ↦ (n77_ak7_l0_g0 q).2) n77_ak7_phi0_g0 n77_ak7_N0_g0 n77_ak7_l0_mul n77_ak7_nz0
    (n77_ak7_maj0 n77_ak7_HW_hp hV _) fun n ↦ (n77_ak7_C0 n).congr_fun fun q ↦ ?_
  unfold n77_ak7_hp
  by_cases hp : 0 < n77_ak7_N0 q
  · simp only [hp, ite_true, mul_one, n77_ak7_cone0 q hp, and_true]
  · simp [hp]

theorem n77_ak7_A_neg {V : ℝ} (hV : 0 < V) :
    HasSum (fun n ↦ (if n < 0 then (N75.n75_q_T n : ℝ) else 0) * n77_ak7_Kr V n)
      (∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ n77_ak7_hp (-n)) V u) := by
  have hD : HasSum (fun N ↦ (if 0 < N then 2 * (N75.n75_q_T (-N) : ℝ) else 0) *
      n77_ak7_Kr V N) (∫ u in 0..n77_ak7_L, n77_ak7_ThD n77_ak7_hp V u) := by
    refine n77_ak7_pipeline hV (g := n77_ak7_gD) (fun q ↦ (n77_ak7_lD_gD q).1)
      (fun q ↦ (n77_ak7_lD_gD q).2) n77_ak7_chi_gD n77_ak7_ND_gD n77_ak7_lD_mul n77_ak7_nzD
      (n77_ak7_majD n77_ak7_HW_hp hV _) fun n ↦ (n77_ak7_CD n).congr_fun fun q ↦ ?_
    unfold n77_ak7_hp
    by_cases hp : 0 < n77_ak7_ND q
    · simp only [hp, ite_true, mul_one, n77_ak7_coneD q hp, and_true]
    · simp [hp]
  rw [n77_ak7_int_ThD n77_ak7_HW_hp hV] at hD
  have h2 := ((Equiv.neg ℤ).hasSum_iff.2 hD).mul_left (1 / 2)
  convert h2 using 1
  · funext n
    simp only [Function.comp_apply, Equiv.neg_apply, n77_ak7_Kr_neg, neg_neg]
    split_ifs <;> first | (exfalso; omega) | ring
  · ring

/-- **`A` as a theta integral.** -/
theorem n77_ak7_A_eq {V : ℝ} (hV : 0 < V) :
    n77_ak2_A V = ((∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun _ ↦ 1) V u : ℝ) : ℂ) := by
  have hs := (n77_ak7_A_pos hV).add (n77_ak7_A_neg hV)
  have hint : ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun _ ↦ 1) V u =
      (∫ u in 0..n77_ak7_L, n77_ak7_Th0 n77_ak7_hp V u) +
        ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ n77_ak7_hp (-n)) V u := by
    rw [← intervalIntegral.integral_add
      ((n77_ak7_Th0_cont n77_ak7_HW_hp hV).intervalIntegrable _ _)
      ((n77_ak7_Th0_cont (n77_ak7_HW_neg n77_ak7_HW_hp) hV).intervalIntegrable _ _)]
    congr 1; funext u
    unfold n77_ak7_Th0
    rw [← (n77_ak7_summable0 n77_ak7_HW_hp hV u).tsum_add
      (n77_ak7_summable0 (n77_ak7_HW_neg n77_ak7_HW_hp) hV u)]
    congr 1; funext q
    have h0 : n77_ak7_N0 q ≠ 0 := by have := n77_ak7_N0_mod q; omega
    unfold n77_ak7_hp
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [if_neg (by omega), if_pos (by omega)]; ring
    · rw [if_pos h, if_neg (by omega)]; ring
  rw [hint]
  have hs' : HasSum (fun n : ℤ ↦ (((N75.n75_q_T n : ℝ) * n77_ak7_Kr V n : ℝ) : ℂ))
      (((∫ u in 0..n77_ak7_L, n77_ak7_Th0 n77_ak7_hp V u) +
        ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun n ↦ n77_ak7_hp (-n)) V u : ℝ) : ℂ) := by
    refine Complex.hasSum_ofReal.2 (hs.congr_fun fun n ↦ ?_)
    rcases lt_trichotomy n 0 with h | h | h
    · rw [if_neg (by omega), if_pos h]; ring
    · subst h; simp [n77_ak7_T_zero (show (0 : ℤ) % 24 ≠ 1 by norm_num)]
    · rw [if_pos h, if_neg (by omega)]; ring
  rw [← hs'.tsum_eq, n77_ak2_A]
  congr 1; funext n
  rw [n77_ak2_T, n77_ak7_besselK_ofReal, n77_ak7_Kr]
  push_cast
  ring_nf

/-! ### The Fricke law -/

theorem n77_ak7_A_fricke {V : ℝ} (hV : 0 < V) :
    n77_ak2_A (1 / (2 * V)) = ((√2 * V : ℝ) : ℂ) * n77_ak2_A V := by
  have hw : (0 : ℝ) < 1 / (2 * V) := by positivity
  rw [n77_ak7_A_eq hw, n77_ak7_A_eq hV]
  have e : ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun _ ↦ 1) (1 / (2 * V)) u =
      V / √2 * ∫ u in 0..n77_ak7_L, n77_ak7_ThD (fun _ ↦ 1) V u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u; exact n77_ak7_Fricke hV u
  rw [e, n77_ak7_int_ThD n77_ak7_HW_one hV]
  set I := ∫ u in 0..n77_ak7_L, n77_ak7_Th0 (fun _ ↦ 1) V u
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← Complex.ofReal_mul]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff h2]
  linear_combination (-V * I) * hs

/-- **The `u` half of Cohen's identity**: `u(1/(2y)) = u(y)`. -/
theorem n77_ak7_u_fricke {y : ℝ} (hy : 0 < y) : n77_ak2_u (1 / (2 * y)) = n77_ak2_u y := by
  rw [n77_ak2_u, n77_ak2_u, n77_ak7_A_fricke hy, ← mul_assoc]
  congr 1
  have hs : √(1 / (2 * y)) * (√2 * y) = √y := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * y), Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 0 < √2 := by positivity
    have hy' : 0 < √y := Real.sqrt_pos.2 hy
    field_simp
    rw [Real.sq_sqrt hy.le]
  rw [← hs]; push_cast; ring

end MockTheta.N77
