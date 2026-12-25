module

public import MockTheta.N73CT58
public import MockTheta.N73CBound
public import MockTheta.N73AThm28
import Mathlib.Tactic

/-!
# v69 Theorem 58 (c): `Φ̃` is the only solution of its law of its shape below the rate `π²/30`

`Φ̃ = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ` has the shape of `Φ̃` (`φ₀`, `φ₁/r` are holomorphic
in the unit disc), satisfies the law of Theorem 28 (in the form (ii), `N73.n73a_thm28_ii`) and
the bound of Theorem 58 (b) with `κ = π²/30` (from Theorem 58 (a)); every pair of the shape with
the law and such a bound is `Φ̃` (Theorem 58 (b) applied to the difference).
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology MockTheta.N65 MockTheta.N6
  MockTheta.N26
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

lemma n73c_differentiable_poch (n : ℕ) : Differentiable ℂ (fun r : ℂ ↦ (-r; r ^ 2)_n) := by
  unfold qPochhammer; fun_prop

/-- `Σ r^{e(n)}(−r; r²)_n` is holomorphic in the unit disc when `e(n) ≥ n²`. -/
lemma n73c_differentiableOn_series (e : ℕ → ℕ) (he : ∀ n, n ^ 2 ≤ e n) :
    DifferentiableOn ℂ (fun r : ℂ ↦ ∑' n : ℕ, r ^ (e n) * (-r; r ^ 2)_n) (ball 0 1) := by
  intro r hr
  rw [mem_ball_zero_iff] at hr
  set R : ℝ := (‖r‖ + 1) / 2
  have hR0 : 0 < R := by positivity
  have hR1 : R < 1 := by simp only [R]; linarith
  have hrR : ‖r‖ < R := by simp only [R]; linarith
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hnR : ‖((R : ℝ) : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hε : 0 < Real.log ‖((R : ℝ) : ℂ)‖⁻¹ := by
    rw [hnR]; exact Real.log_pos (one_lt_inv_iff₀.2 ⟨hR0, hR1⟩)
  have hs := (QSeries.Analytic.tsum_exp_quad_le hε (Real.log 2)).1
  simp_rw [← n73c_term_eq hRc, hnR] at hs
  have hD : DifferentiableOn ℂ (fun r : ℂ ↦ ∑' n : ℕ, r ^ (e n) * (-r; r ^ 2)_n) (ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hs
      (fun n ↦ ((differentiable_pow _).mul (n73c_differentiable_poch n)).differentiableOn)
      isOpen_ball fun n w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]
    have h1 : ‖w‖ ≤ 1 := by linarith
    gcongr
    · calc ‖w‖ ^ e n ≤ R ^ e n := by gcongr
        _ ≤ R ^ (n ^ 2) := pow_le_pow_of_le_one hR0.le hR1.le (he n)
    · exact n73c_norm_poch_le h1 n
  exact (hD.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hrR))).differentiableWithinAt

lemma n73c_differentiableOn_phi0 : DifferentiableOn ℂ n6_c101_phi0 (ball 0 1) :=
  n73c_differentiableOn_series (fun n ↦ n ^ 2) fun _ ↦ le_rfl

lemma n73c_differentiableOn_phi1 : DifferentiableOn ℂ n6_c101_phi1 (ball 0 1) :=
  n73c_differentiableOn_series (fun n ↦ (n + 1) ^ 2) fun n ↦ Nat.pow_le_pow_left (by omega) 2

lemma n73c_phi1_zero : n6_c101_phi1 0 = 0 := by
  simp [n6_c101_phi1]

/-- `Φ̃` has the shape of `Φ̃`. -/
lemma n73c_Phi_shape : n73c_PhiShape n73a_Phi := by
  refine ⟨n6_c101_phi0, dslope n6_c101_phi1 0, n73c_differentiableOn_phi0,
    n73c_differentiableOn_dslope n73c_differentiableOn_phi1, fun τ _ ↦ ⟨?_, ?_⟩⟩
  · simp only [n73a_Phi, Matrix.cons_val_zero]
    rw [n65a_qOf_half, qOf]; congr 2; push_cast; ring
  · simp only [n73a_Phi, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [n65a_qOf_half, n73c_dslope_eq n73c_phi1_zero, qOf, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- `(1 + √(π/ε))·e^{(log 2)²/(4ε)} ≤ (2 + 10π)·e^{(π²/30)/ε}`. -/
lemma n73c_rate_le {ε : ℝ} (hε : 0 < ε) :
    (1 + √(π / ε)) * Real.exp (Real.log 2 ^ 2 / (4 * ε)) ≤
      (2 + 10 * π) * Real.exp (π ^ 2 / 30 / ε) := by
  set x := 1 / ε
  have hx : 0 < x := by positivity
  have hs : √(π / ε) ≤ 1 + π * x := by
    have h0 : 0 ≤ π / ε := by positivity
    have := Real.sqrt_le_sqrt (show π / ε ≤ (1 + π / ε) ^ 2 by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at this
    simp only [x]; rw [mul_one_div]; exact this
  have he : 1 + x / 10 ≤ Real.exp (x / 10) := by
    have := Real.add_one_le_exp (x / 10); linarith
  have h1 : 1 + √(π / ε) ≤ (2 + 10 * π) * Real.exp (x / 10) := by
    have := Real.exp_pos (x / 10)
    nlinarith [Real.pi_pos]
  have hl : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h2 : x / 10 + Real.log 2 ^ 2 / (4 * ε) ≤ π ^ 2 / 30 / ε := by
    simp only [x]
    rw [← sub_nonneg]
    have : π ^ 2 / 30 / ε - (1 / ε / 10 + Real.log 2 ^ 2 / (4 * ε)) =
        (π ^ 2 / 30 - 1 / 10 - Real.log 2 ^ 2 / 4) / ε := by field_simp; ring
    rw [this]
    apply div_nonneg _ hε.le
    nlinarith
  calc (1 + √(π / ε)) * Real.exp (Real.log 2 ^ 2 / (4 * ε))
      ≤ (2 + 10 * π) * Real.exp (x / 10) * Real.exp (Real.log 2 ^ 2 / (4 * ε)) := by gcongr
    _ = (2 + 10 * π) * Real.exp (x / 10 + Real.log 2 ^ 2 / (4 * ε)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- The bound of Theorem 58 (b) for `Φ̃`, with `κ = π²/30`. -/
lemma n73c_Phi_bound (τ : ℂ) (hτ : 0 < τ.im) :
    ‖cexp (π * I * (1 / 120 : ℝ) * τ) * n73a_Phi τ 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * n73a_Phi τ 1‖ ≤
        2 * (2 + 10 * π) * Real.exp (π ^ 2 / 30 / (π * τ.im)) := by
  set r := cexp (π * I * τ)
  have hr : ‖r‖ = Real.exp (-(π * τ.im)) := n73c_norm_s τ
  have hr1 : ‖r‖ < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hε : Real.log ‖r‖⁻¹ = π * τ.im := by
    rw [hr, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨h0, h1⟩ := n73c_theorem58_a hr1
  rw [hε] at h0 h1
  have hb := n73c_rate_le (show 0 < π * τ.im by positivity)
  have e0 : cexp (π * I * (1 / 120 : ℝ) * τ) * n73a_Phi τ 0 = n6_c101_phi0 r := by
    simp only [n73a_Phi, Matrix.cons_val_zero]
    rw [n65a_qOf_half, qOf, ← mul_assoc, ← Complex.exp_add,
      show π * I * ((1 / 120 : ℝ) : ℂ) * τ + 2 * π * I * (-τ / 240) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (π * I * (-71 / 120 : ℝ) * τ) * n73a_Phi τ 1 = n6_c101_phi1 r / r := by
    simp only [n73a_Phi, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [n65a_qOf_half, qOf, ← mul_assoc, ← Complex.exp_add, eq_div_iff hr0, mul_comm _ r,
      ← mul_assoc]
    simp only [r]
    rw [← Complex.exp_add,
      show π * I * τ + (π * I * ((-71 / 120 : ℝ) : ℂ) * τ + 2 * π * I * (-49 * τ / 240)) = 0 by
        push_cast; ring, Complex.exp_zero, one_mul]
  rw [e0, e1]
  linarith

/-- **Theorem 58 (c)** of v69. `Φ̃` has the shape of `Φ̃`, satisfies the law of Theorem 28 and
the bound of (b) with `κ = π²/30`; it is the only pair of its shape that satisfies the law of
Theorem 28 and the bound of (b) with some `κ ≤ π²/30`.

Scope: the law of Theorem 28 is taken in the form (ii) (`n73a_thm28_ii`, proved in Lean), so
Theorem 28 (i) of v36 is not needed; `Φ̃ = n73a_Phi`, the shape is `n73c_PhiShape`, and the
bound is that of `n73c_theorem58_b` (`r = e^{πiτ}`, `ε = π·Im τ`).
[formalises: v69 Theorem 58 (c)] -/
theorem n73c_theorem58_c :
    n73c_PhiShape n73a_Phi ∧
    (∀ τ : ℂ, 0 < τ.im → n73a_Phi τ =
      (-I * τ) ^ (-(1 / 2 : ℂ)) • Matrix.mulVec n26_p4_S (n73a_Phi (-1 / τ)) + n73a_N2 τ) ∧
    (∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * n73a_Phi τ 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * n73a_Phi τ 1‖ ≤
        2 * (2 + 10 * π) * Real.exp (π ^ 2 / 30 / (π * τ.im))) ∧
    ∀ v : ℂ → Fin 2 → ℂ, n73c_PhiShape v →
      (∀ τ : ℂ, 0 < τ.im → v τ =
        (-I * τ) ^ (-(1 / 2 : ℂ)) • Matrix.mulVec n26_p4_S (v (-1 / τ)) + n73a_N2 τ) →
      ∀ C κ : ℝ, κ ≤ π ^ 2 / 30 →
      (∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0‖ +
        ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1‖ ≤ C * Real.exp (κ / (π * τ.im))) →
      ∀ τ : ℂ, 0 < τ.im → v τ = n73a_Phi τ := by
  refine ⟨n73c_Phi_shape, fun τ hτ ↦ n73a_thm28_ii hτ, n73c_Phi_bound, ?_⟩
  intro v hs hlaw C κ hκ hb
  set w : ℂ → Fin 2 → ℂ := fun τ ↦ v τ - n73a_Phi τ
  have hws : n73c_PhiShape w := by
    obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := hs
    obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := n73c_Phi_shape
    refine ⟨fun r ↦ c₁ r - d₁ r, fun r ↦ c₂ r - d₂ r, hc₁.sub hd₁, hc₂.sub hd₂, fun τ hτ ↦ ?_⟩
    simp only [w, Pi.sub_apply, (hc τ hτ).1, (hc τ hτ).2, (hd τ hτ).1, (hd τ hτ).2]
    constructor <;> ring
  have hwl : n73c_HLaw w := by
    intro τ hτ
    have h1 := hlaw τ hτ
    have h2 := n73a_thm28_ii hτ
    simp only [w]
    rw [← n73a_rrS] at h1 h2
    rw [h1, h2, Matrix.mulVec_sub, smul_sub]
    change _ = _ • Matrix.mulVec rrSMat _ - _ • Matrix.mulVec rrSMat _
    abel
  have hwb : ∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * w τ 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * w τ 1‖ ≤
        (max C 0 + 2 * (2 + 10 * π)) * Real.exp (π ^ 2 / 30 / (π * τ.im)) := by
    intro τ hτ
    have h1 := hb τ hτ
    have h2 := n73c_Phi_bound τ hτ
    have hk : Real.exp (κ / (π * τ.im)) ≤ Real.exp (π ^ 2 / 30 / (π * τ.im)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hκ (by positivity))
    have hC : C * Real.exp (κ / (π * τ.im)) ≤ max C 0 * Real.exp (π ^ 2 / 30 / (π * τ.im)) := by
      calc C * Real.exp (κ / (π * τ.im)) ≤ max C 0 * Real.exp (κ / (π * τ.im)) := by
            gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    simp only [w, Pi.sub_apply, mul_sub]
    have t0 := norm_sub_le (cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0)
      (cexp (π * I * (1 / 120 : ℝ) * τ) * n73a_Phi τ 0)
    have t1 := norm_sub_le (cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1)
      (cexp (π * I * (-71 / 120 : ℝ) * τ) * n73a_Phi τ 1)
    nlinarith
  have h0 := n73c_theorem58_b hws hwl le_rfl hwb
  intro τ hτ
  exact sub_eq_zero.1 (h0 τ hτ)

/-- **Theorem 58** of v69, all parts: (a) `|φ₀(r)|, |φ₁(r)/r| ≤ (1 + √(π/ε))e^{(log 2)²/(4ε)}`;
(b) a solution of (H) of the shape of `Φ̃` with `|r^{1/120}v₁| + |r^{−71/120}v₂| ≤ Ce^{κ/ε}`,
`κ ≤ π²/30`, is `0`; (c) `Φ̃` is the only pair of its shape with the law of Theorem 28 and such
a bound.

Scope: as in `n73c_theorem58_a`, `n73c_theorem58_b`, `n73c_theorem58_c` (the law of Theorem 28
in the form (ii), proved in Lean).
[formalises: v69 Theorem 58] -/
theorem n73c_theorem58 :
    (∀ r : ℂ, ‖r‖ < 1 → ‖n6_c101_phi0 r‖ ≤ (1 + √(π / Real.log ‖r‖⁻¹)) *
        Real.exp (Real.log 2 ^ 2 / (4 * Real.log ‖r‖⁻¹)) ∧
      ‖n6_c101_phi1 r / r‖ ≤ (1 + √(π / Real.log ‖r‖⁻¹)) *
        Real.exp (Real.log 2 ^ 2 / (4 * Real.log ‖r‖⁻¹))) ∧
    (∀ v : ℂ → Fin 2 → ℂ, n73c_PhiShape v → n73c_HLaw v → ∀ C κ : ℝ, κ ≤ π ^ 2 / 30 →
      (∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0‖ +
        ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1‖ ≤ C * Real.exp (κ / (π * τ.im))) →
      ∀ τ : ℂ, 0 < τ.im → v τ = 0) ∧
    (∀ v : ℂ → Fin 2 → ℂ, n73c_PhiShape v →
      (∀ τ : ℂ, 0 < τ.im → v τ =
        (-I * τ) ^ (-(1 / 2 : ℂ)) • Matrix.mulVec n26_p4_S (v (-1 / τ)) + n73a_N2 τ) →
      ∀ C κ : ℝ, κ ≤ π ^ 2 / 30 →
      (∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0‖ +
        ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1‖ ≤ C * Real.exp (κ / (π * τ.im))) →
      ∀ τ : ℂ, 0 < τ.im → v τ = n73a_Phi τ) :=
  ⟨fun _ hr ↦ n73c_theorem58_a hr, fun _ hs hv _ _ hκ hb ↦ n73c_theorem58_b hs hv hκ hb,
    n73c_theorem58_c.2.2.2⟩

end MockTheta.N73
