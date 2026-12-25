module

public import MockTheta.N73FU
import Mathlib.Tactic

/-!
# The two halves of the `K₀`-series and their decay; v99 Theorem 109

For a class `a` as in `MockTheta.N73FU` the holomorphic halves of Lemma P71 (`n65fF`, `s = ½`)
of the regrouped series are the cone sums of the double series:

`F⁺(z) = Σ_{Q(r)>0} w(r)(−1)^{n+ν}e(Q(r)z)` (`Im z > 0`),
`F⁻(z) = −Σ_{Q(r)<0} w(r)(−1)^{n+ν}e(Q(r)z)` (`Im z < 0`),

and `|F(z)| ≤ C·e^{−2πμ|Im z|}` for `|Im z| ≥ 1` (Lemma P74 (v) for the halves). With
`MockTheta.N73FT104` and `MockTheta.N73FT106` this gives v99 Theorem 109 for every `k`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N60
open scoped Real

noncomputable section

namespace MockTheta.N73

lemma n73f_norm_cexp (Q : ℝ) (z : ℂ) :
    ‖cexp (2 * π * I * (Q : ℂ) * z)‖ = Real.exp (-(2 * π * Q * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

section Coset

variable {k : ℕ} {a : ℝ × ℝ} {κ μ : ℝ}

/-- The terms of the positive half: `w(r)(−1)^{n+ν}e(Q(r)z)` for `Q(r) > 0`. -/
def n73f_gp (k : ℕ) (a : ℝ × ℝ) (z : ℂ) (n : ℤ × ℤ) : ℂ :=
  if 0 < n60f_Q k (n60f_pt a n) then
    n65e_lW k a n * cexp (2 * π * I * (n60f_Q k (n60f_pt a n) : ℂ) * z) else 0

/-- The terms of the negative half: `w(r)(−1)^{n+ν}e(Q(r)z)` for `Q(r) < 0`. -/
def n73f_gm (k : ℕ) (a : ℝ × ℝ) (z : ℂ) (n : ℤ × ℤ) : ℂ :=
  if n60f_Q k (n60f_pt a n) < 0 then
    n65e_lW k a n * cexp (2 * π * I * (n60f_Q k (n60f_pt a n) : ℂ) * z) else 0

/-- The Gaussian majorant `|W_n|·e^{−2π|Q_n|y}`, `y > 0`. -/
lemma n73f_sumB {y : ℝ} (hy : 0 < y) :
    Summable fun n ↦ ‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * y)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((ZwegersS.summable_gauss2 (δ := y / 4) (by positivity) one_ne_zero one_ne_zero
      a.1 a.2).mul_left 2)
  rw [n65e_norm_lW]
  by_cases hw : n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n) = 0
  · rw [hw, zero_mul]; positivity
  have hQ := n60f_Q_ge_of_w (n60f_pt a n) hw
  rw [n60f_pt_sq] at hQ
  refine mul_le_mul (n60f_w_le_two _) (Real.exp_le_exp.2 ?_) (by positivity) (by norm_num)
  have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * π * y)
  nlinarith

lemma n73f_gp_le {z : ℂ} (hz : 0 < z.im) (n : ℤ × ℤ) :
    ‖n73f_gp k a z n‖ ≤
      ‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * |z.im|)) := by
  rw [n73f_gp]
  split_ifs with h
  · rw [norm_mul, n73f_norm_cexp, abs_of_pos h, abs_of_pos hz]
  · rw [norm_zero]; positivity

lemma n73f_gm_le {z : ℂ} (hz : z.im < 0) (n : ℤ × ℤ) :
    ‖n73f_gm k a z n‖ ≤
      ‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * |z.im|)) := by
  rw [n73f_gm]
  split_ifs with h
  · rw [norm_mul, n73f_norm_cexp, abs_of_neg h, abs_of_neg hz]
    exact le_of_eq (by ring_nf)
  · rw [norm_zero]; positivity

lemma n73f_gp_summable {z : ℂ} (hz : 0 < z.im) : Summable (n73f_gp k a z) :=
  Summable.of_norm_bounded (n73f_sumB (abs_pos.2 hz.ne')) (n73f_gp_le hz)

lemma n73f_gm_summable {z : ℂ} (hz : z.im < 0) : Summable (n73f_gm k a z) :=
  Summable.of_norm_bounded (n73f_sumB (abs_pos.2 hz.ne)) (n73f_gm_le hz)

/-- **The positive half** of the regrouped series is the cone sum over `Q(r) > 0`. -/
lemma n73f_half_pos (hκ : ∀ n, ∃ z : ℤ, n60f_Q k (n60f_pt a n) = κ + z) {z : ℂ}
    (hz : 0 < z.im) :
    (∑' m : ℤ, if 0 < (m : ℝ) + κ then
      (((m : ℝ) + κ : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1 / 2) * n73f_A k a κ m *
        cexp (2 * π * I * (((m : ℝ) + κ : ℝ) : ℂ) * z) else 0) = ∑' n, n73f_gp k a z n := by
  rw [n73f_regroup hκ (n73f_gp_summable hz)]
  refine tsum_congr fun m ↦ ?_
  split_ifs with h
  · rw [sub_self, cpow_zero, one_mul, n73f_A, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [n73f_gp, n.2, h, ↓reduceIte]
  · symm
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    simp only [n73f_gp, n.2, h, ↓reduceIte]

/-- **The negative half** of the regrouped series is the cone sum over `Q(r) < 0`. -/
lemma n73f_half_neg (hκ : ∀ n, ∃ z : ℤ, n60f_Q k (n60f_pt a n) = κ + z) {z : ℂ}
    (hz : z.im < 0) :
    (∑' m : ℤ, if (m : ℝ) + κ < 0 then
      ((|(m : ℝ) + κ| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1 / 2) * n73f_A k a κ m *
        cexp (2 * π * I * (((m : ℝ) + κ : ℝ) : ℂ) * z) else 0) = ∑' n, n73f_gm k a z n := by
  rw [n73f_regroup hκ (n73f_gm_summable hz)]
  refine tsum_congr fun m ↦ ?_
  split_ifs with h
  · rw [sub_self, cpow_zero, one_mul, n73f_A, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [n73f_gm, n.2, h, ↓reduceIte]
  · symm
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    simp only [n73f_gm, n.2, h, ↓reduceIte]

/-- Exponential decay of a family dominated by `|W_n|e^{−2π|Q_n||y|}`, for `|y| ≥ 1`. -/
lemma n73f_gen_decay (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ) (g : ℤ × ℤ → ℂ), 1 ≤ |y| →
      (∀ n, ‖g n‖ ≤ ‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * |y|))) →
      ‖∑' n, g n‖ ≤ C * Real.exp (-(2 * π * μ * |y|)) := by
  set S := ∑' n, ‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * 1))
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨Real.exp (2 * π * μ) * S, by positivity, fun y g hy hg ↦ ?_⟩
  have hy0 : 0 < |y| := by linarith
  have hsg : Summable fun n ↦ ‖g n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg (n73f_sumB hy0)
  refine (norm_tsum_le_tsum_norm hsg).trans ?_
  calc ∑' n, ‖g n‖ ≤ ∑' n, Real.exp (2 * π * μ) * Real.exp (-(2 * π * μ * |y|)) *
        (‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * 1))) := by
        refine Summable.tsum_le_tsum (fun n ↦ (hg n).trans ?_) hsg
          ((n73f_sumB one_pos).mul_left _)
        rw [show Real.exp (2 * π * μ) * Real.exp (-(2 * π * μ * |y|)) *
            (‖n65e_lW k a n‖ * Real.exp (-(2 * π * |n60f_Q k (n60f_pt a n)| * 1))) =
            ‖n65e_lW k a n‖ * Real.exp (2 * π * μ + -(2 * π * μ * |y|) +
              -(2 * π * |n60f_Q k (n60f_pt a n)| * 1)) by
          rw [Real.exp_add, Real.exp_add]; ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h1 := ha n
        have : 0 ≤ (|n60f_Q k (n60f_pt a n)| - μ) * (|y| - 1) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [Real.pi_pos]
    _ = Real.exp (2 * π * μ) * S * Real.exp (-(2 * π * μ * |y|)) := by
        rw [tsum_mul_left]; ring

end Coset

/-! ### The vector `U_k` -/

section Vector

variable {k : ℕ}

/-- The halves of `U_k` (`n65fF` with `s = ½`) above the axis: `F⁺_a(z) = Σ_{Q(r)>0} w(r)(−1)^{n+ν}
e(Q(r)z)`. -/
lemma n73f_FU_pos (x : Fin (k + 1) × Fin k) {z : ℂ} (hz : 0 < z.im) :
    n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x z = ∑' n, n73f_gp k (n73f_cls k x) z n := by
  simp only [n65fF, hz, ↓reduceIte, n73f_AU]
  exact n73f_half_pos (n73f_hk x) hz

/-- Below the axis: `F⁻_a(z) = −Σ_{Q(r)<0} w(r)(−1)^{n+ν}e(Q(r)z)`. -/
lemma n73f_FU_neg (x : Fin (k + 1) × Fin k) {z : ℂ} (hz : z.im < 0) :
    n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x z = -∑' n, n73f_gm k (n73f_cls k x) z n := by
  simp only [n65fF, not_lt.2 hz.le, ↓reduceIte, n73f_AU]
  rw [n73f_half_neg (n73f_hk x) hz]

/-- **The decay of the halves** (Lemma P74 (v) for `F`): `|F(z)| ≤ C·e^{−2πμ|Im z|}` for
`|Im z| ≥ 1`, `μ = 1/(4pp′)`. -/
theorem n73f_hdec_U : ∃ C c : ℝ, 0 < c ∧ ∀ x z, 1 ≤ |z.im| →
    ‖n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x z‖ ≤ C * Real.exp (-(c * |z.im|)) := by
  choose C hC0 hC using fun x : Fin (k + 1) × Fin k ↦
    n73f_gen_decay (a := n73f_cls k x) (n73f_ha x)
  refine ⟨∑ x, C x, 2 * π * n73f_mu k, by have := n73f_mu_pos (k := k); positivity,
    fun x z hz ↦ ?_⟩
  have hCx : C x ≤ ∑ x, C x :=
    Finset.single_le_sum (fun x _ ↦ hC0 x) (Finset.mem_univ x)
  have hz0 : z.im ≠ 0 := by intro h; rw [h, abs_zero] at hz; linarith
  have key : ‖n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x z‖ ≤
      C x * Real.exp (-(2 * π * n73f_mu k * |z.im|)) := by
    rcases hz0.lt_or_gt with hneg | hpos
    · rw [n73f_FU_neg x hneg, norm_neg]
      exact hC x z.im _ hz (n73f_gm_le hneg)
    · rw [n73f_FU_pos x hpos]
      exact hC x z.im _ hz (n73f_gp_le hpos)
  refine key.trans (mul_le_mul_of_nonneg_right hCx (Real.exp_pos _).le) |>.trans_eq ?_
  ring_nf

end Vector

end MockTheta.N73
