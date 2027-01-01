module

public import MockTheta.N77EH2AEven
public import MockTheta.N77EHReal
public import QSeries.Analytic.SignPersist
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 1: `Λ_R = u([0, y*]·e^{iθ*/2})` ends at `p`, in `Im u > 0`, `Re u > x₀`

For `e = ±e^{iθ*/2}` and `0 < y ≤ y*`, `f(u(ye)) = (y²/2)e^{iθ*}` has the argument `θ* ≈ π/3`,
while for real `x ∈ G_i ∖ {x₀}` the argument of `f(x)` is `< π/4` or `≤ π/6` (fact (i)), and
`f(x₀) = 0`: so `u(ye)` is never real (`n77_e_hgp2a_lift_im_ne`). Its derivative at `y = 0` is
`u′(0)e = ±c·e^{i(θ*/2 − π/12)}` (`c = (2/√3)^{1/2}`, angle `≈ 15°`), so by the sign persistence
lemma `QSeries.Analytic.pos_of_hasDerivWithinAt_of_ne_zero` the `+` lift stays in `Im > 0` and the
`−` lift in `Im < 0`. `σ(p)² = 2Ξ* = (y*e^{iθ*/2})²` and `u(σ(p)) = p` (`N71GP2AEven`), and
`Im p > 0` excludes the `−` sign: `u(y*e^{iθ*/2}) = p`. By fact (iii) `Re(e^{−iθ*}f(x₀ + it)) < 0`
for `0 < t ≤ 1`, while `e^{−iθ*}f = y²/2 ≥ 0` on the lift: `Re u(ye^{iθ*/2}) ≠ x₀`, and the
direction at `0` gives `Re > x₀` (`n77_e_hgp2a_LamR`).
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

lemma n77_e_hgp2a_Xi_bounds : 0.469 < ‖n77_e_Xi‖ ∧ ‖n77_e_Xi‖ < 0.4801 ∧
    |n76_ss_th - π / 3| ≤ 1 / 10 ^ 6 := by
  have h1 := n77_e_hXi_norm
  have h2 := n77_e_hth_bounds
  rw [abs_lt] at h1 h2
  norm_num at h1 h2
  refine ⟨by linarith [h1.1], by linarith [h1.2], ?_⟩
  rw [abs_le]; constructor <;> norm_num <;> linarith [h2.1, h2.2]

lemma n77_e_hgp2a_th_eq : n76_ss_th = arg n77_e_Xi := rfl

lemma n77_e_hgp2a_Xi_ne : n77_e_Xi ≠ 0 := by
  intro h; have := n77_e_hgp2a_Xi_bounds.1; rw [h, norm_zero] at this; linarith

lemma n77_e_hgp2a_eh_norm : ‖n77_e_eh‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma n77_e_hgp2a_eh_sq : n77_e_eh ^ 2 = cexp (n76_ss_th * I) := by
  rw [n77_e_eh, sq, ← Complex.exp_add]; congr 1; push_cast; ring

lemma n77_e_hgp2a_ys_lt {ρ : ℝ} (hρ : 0.482 ≤ ρ) : n77_e_ys < √(2 * ρ) := by
  rw [n77_e_ys]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [n77_e_hgp2a_Xi_bounds.2.1])

lemma n77_e_hgp2a_ys_pos : 0 < n77_e_ys :=
  Real.sqrt_pos.2 (by linarith [n77_e_hgp2a_Xi_bounds.1])

lemma n77_e_hgp2a_mem_ball {ρ : ℝ} (hρ : 0.482 ≤ ρ) {e : ℂ} (he : ‖e‖ = 1) {y : ℝ}
    (hy : y ∈ Icc 0 n77_e_ys) : (y : ℂ) * e ∈ ball (0 : ℂ) √(2 * ρ) := by
  rw [mem_ball_zero_iff, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.1]
  exact lt_of_le_of_lt hy.2 (n77_e_hgp2a_ys_lt hρ)

/-- `f(u(ye)) = (y²/(2|Ξ*|))·Ξ*` for `e² = e^{iθ*}`. -/
lemma n77_e_hgp2a_f_lift {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {e : ℂ} (he : ‖e‖ = 1)
    (he2 : e ^ 2 = cexp (n76_ss_th * I)) {y : ℝ} (hy : y ∈ Icc 0 n77_e_ys) :
    n71_fi (M.u (y * e)) = ((y ^ 2 / (2 * ‖n77_e_Xi‖) : ℝ) : ℂ) * n77_e_Xi := by
  rw [M.eq _ (n77_e_hgp2a_mem_ball hρ he hy), mul_pow, he2]
  have hX : (‖n77_e_Xi‖ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [n77_e_hgp2a_Xi_bounds.1]
  conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I n77_e_Xi]
  rw [n77_e_hgp2a_th_eq]
  push_cast
  field_simp

/-- The lifts `y ↦ u(ye)` (`e² = e^{iθ*}`) do not meet the real axis for `0 < y ≤ y*`. -/
lemma n77_e_hgp2a_lift_im_ne {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {e : ℂ}
    (he : ‖e‖ = 1) (he2 : e ^ 2 = cexp (n76_ss_th * I)) {y : ℝ} (hy : y ∈ Ioc 0 n77_e_ys) :
    (M.u (y * e)).im ≠ 0 := by
  intro him
  have hyI : y ∈ Icc 0 n77_e_ys := ⟨hy.1.le, hy.2⟩
  have hmem := M.mapsTo (n77_e_hgp2a_mem_ball hρ he hyI)
  set z := M.u (y * e) with hz
  set x := z.re
  have hzx : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  have hf := n77_e_hgp2a_f_lift hρ M he he2 hyI
  rw [← hz, hzx] at hf
  rw [hzx] at hmem
  have hr : 0 < y ^ 2 / (2 * ‖n77_e_Xi‖) := by
    have := hy.1; have := n77_e_hgp2a_Xi_bounds.1; positivity
  have harg : arg (n71_fi x) = n76_ss_th := by
    rw [hf, arg_real_mul _ hr, n77_e_hgp2a_th_eq]
  have hth := abs_le.1 n77_e_hgp2a_Xi_bounds.2.2
  have hp := Real.pi_gt_three
  rcases lt_trichotomy x (-(π / 6)) with hlt | heq | hgt
  · have h1 : -(π / 2) + 0.03 ≤ x := by
      have := hmem.1; simp only [ofReal_re] at this; linarith [Real.pi_gt_d2]
    have := (n77_e_harg_left h1 hlt).2; rw [harg] at this; linarith
  · have h0 : n71_fi x = 0 := by rw [heq]; exact n71_b_fi_zero_x0
    rw [h0] at hf
    exact n77_e_hgp2a_Xi_ne ((mul_eq_zero.1 hf.symm).resolve_left
      (Complex.ofReal_ne_zero.2 hr.ne'))
  · have h2 : x ≤ 0.76 := by
      have := hmem.2.1; simp only [ofReal_re] at this; linarith
    have := (n77_e_harg_right hgt h2).2; rw [harg] at this; linarith

lemma n77_e_hgp2a_im_hasDerivAt {F : ℝ → ℂ} {F' : ℂ} {x : ℝ} (h : HasDerivAt F F' x) :
    HasDerivAt (fun t ↦ (F t).im) F'.im x := by
  convert (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

/-- The derivative of `y ↦ u(ye)` at `0`. -/
lemma n77_e_hgp2a_lift_deriv {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) (e : ℂ) :
    HasDerivAt (fun y : ℝ ↦ M.u (y * e)) (deriv M.u 0 * e) 0 := by
  have hR : 0 < √(2 * ρ) := Real.sqrt_pos.2 (by linarith)
  have hu := (M.diff.differentiableAt (ball_mem_nhds 0 hR)).hasDerivAt
  have hu0 : HasDerivAt M.u (deriv M.u 0) ((fun z : ℂ ↦ z * e) ((0 : ℝ) : ℂ)) := by
    simp only [ofReal_zero, zero_mul]; exact hu
  have hl : HasDerivAt (fun z : ℂ ↦ z * e) e ((0 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const e
  exact (HasDerivAt.comp (h := fun z : ℂ ↦ z * e) ((0 : ℝ) : ℂ) hu0 hl).comp_ofReal

lemma n77_e_hgp2a_lift_cont {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {e : ℂ}
    (he : ‖e‖ = 1) : ContinuousOn (fun y : ℝ ↦ M.u (y * e)) (Icc 0 n77_e_ys) := by
  refine M.diff.continuousOn.comp (by fun_prop) fun y hy ↦ n77_e_hgp2a_mem_ball hρ he hy

/-- `u′(0)e^{iθ*/2} = c·e^{i(θ*/2 − π/12)}`. -/
lemma n77_e_hgp2a_deriv_eh {ρ : ℝ} (M : n77_e_MorseInv ρ) :
    deriv M.u 0 * n77_e_eh =
      ((√(2 / √3) : ℝ) : ℂ) * cexp (((n76_ss_th / 2 - π / 12 : ℝ) : ℂ) * I) := by
  rw [M.deriv_zero, n77_e_eh, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n77_e_hgp2a_angle : 0 < n76_ss_th / 2 - π / 12 ∧ n76_ss_th / 2 - π / 12 < π / 2 := by
  have hth := abs_le.1 n77_e_hgp2a_Xi_bounds.2.2
  have hp := Real.pi_gt_three
  constructor <;> linarith [hth.1, hth.2]

lemma n77_e_hgp2a_deriv_eh_im {ρ : ℝ} (M : n77_e_MorseInv ρ) : 0 < (deriv M.u 0 * n77_e_eh).im := by
  rw [n77_e_hgp2a_deriv_eh, im_ofReal_mul, exp_ofReal_mul_I_im]
  obtain ⟨h1, h2⟩ := n77_e_hgp2a_angle
  have := Real.pi_gt_three
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))

lemma n77_e_hgp2a_deriv_eh_re {ρ : ℝ} (M : n77_e_MorseInv ρ) : 0 < (deriv M.u 0 * n77_e_eh).re := by
  rw [n77_e_hgp2a_deriv_eh, re_ofReal_mul, exp_ofReal_mul_I_re]
  obtain ⟨h1, h2⟩ := n77_e_hgp2a_angle
  exact mul_pos (Real.sqrt_pos.2 (by positivity))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)

/-- The `+` lift lies in `Im > 0`. -/
lemma n77_e_hgp2a_upper {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    ∀ y ∈ Ioc (0 : ℝ) n77_e_ys, 0 < (M.u (y * n77_e_eh)).im := by
  refine QSeries.Analytic.pos_of_hasDerivWithinAt_of_ne_zero
    (h := fun y : ℝ ↦ (M.u (y * n77_e_eh)).im)
    (continuous_im.comp_continuousOn (n77_e_hgp2a_lift_cont hρ M n77_e_hgp2a_eh_norm)) ?_
    (n77_e_hgp2a_im_hasDerivAt (n77_e_hgp2a_lift_deriv hρ M n77_e_eh)).hasDerivWithinAt
    (n77_e_hgp2a_deriv_eh_im M)
    (fun y hy ↦ n77_e_hgp2a_lift_im_ne hρ M n77_e_hgp2a_eh_norm n77_e_hgp2a_eh_sq hy)
  simp only [ofReal_zero, zero_mul, M.zero, ofReal_im]

/-- The `−` lift lies in `Im < 0`. -/
lemma n77_e_hgp2a_lower_lift {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    ∀ y ∈ Ioc (0 : ℝ) n77_e_ys, (M.u (y * -n77_e_eh)).im < 0 := by
  have hn : ‖-n77_e_eh‖ = 1 := by rw [norm_neg, n77_e_hgp2a_eh_norm]
  have hs : (-n77_e_eh) ^ 2 = cexp (n76_ss_th * I) := by rw [neg_sq, n77_e_hgp2a_eh_sq]
  refine QSeries.Analytic.neg_of_hasDerivWithinAt_of_ne_zero
    (h := fun y : ℝ ↦ (M.u (y * -n77_e_eh)).im)
    (continuous_im.comp_continuousOn (n77_e_hgp2a_lift_cont hρ M hn)) ?_
    (n77_e_hgp2a_im_hasDerivAt (n77_e_hgp2a_lift_deriv hρ M (-n77_e_eh))).hasDerivWithinAt ?_
    (fun y hy ↦ n77_e_hgp2a_lift_im_ne hρ M hn hs hy)
  · simp only [ofReal_zero, zero_mul, M.zero, ofReal_im]
  · rw [mul_neg, neg_im]; linarith [n77_e_hgp2a_deriv_eh_im M]

/-- **`Λ_R` ends at `p` and lies in `Im u > 0`, `Re u > x₀`** (Lemma P286, step 1), for any
Morse coordinate with `ρ ≥ 0.482`: `u(y*e^{iθ*/2}) = p`, and `Im u(ye^{iθ*/2}) > 0`,
`Re u(ye^{iθ*/2}) > x₀` for `0 < y ≤ y*`. -/
theorem n77_e_hgp2a_LamR {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    M.u (n77_e_ys * n77_e_eh) = n76_kk_p ∧ ∀ y ∈ Ioc (0 : ℝ) n77_e_ys,
      0 < (M.u (y * n77_e_eh)).im ∧ n71_gp_x0 < (M.u (y * n77_e_eh)).re := by
  have hup := n77_e_hgp2a_upper hρ M
  refine ⟨?_, fun y hy ↦ ⟨hup y hy, ?_⟩⟩
  · -- the end point
    have hpf : ‖n71_fi n76_kk_p‖ < ρ := by
      change ‖n77_e_Xi‖ < ρ; linarith [n77_e_hgp2a_Xi_bounds.2.1]
    obtain ⟨-, hup2⟩ := n77_e_hgp2a_u_sg M n76_lemP285_b.2.2.2.2.2.1 hpf
    have hsq : n75_c2_sg n76_kk_p ^ 2 = ((n77_e_ys : ℂ) * n77_e_eh) ^ 2 := by
      rw [n75_c2_sg_sq, mul_pow, n77_e_hgp2a_eh_sq, ← ofReal_pow, n77_e_ys,
        Real.sq_sqrt (by positivity), n77_e_hgp2a_th_eq]
      conv_lhs => rw [show n71_fi n76_kk_p = n77_e_Xi from rfl,
        ← Complex.norm_mul_exp_arg_mul_I n77_e_Xi]
      push_cast; ring
    have hfac : (n75_c2_sg n76_kk_p - n77_e_ys * n77_e_eh) *
        (n75_c2_sg n76_kk_p + n77_e_ys * n77_e_eh) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 hfac with h | h
    · rw [← sub_eq_zero.1 h]; exact hup2
    · exfalso
      have he : n75_c2_sg n76_kk_p = (n77_e_ys : ℂ) * -n77_e_eh := by linear_combination h
      have := n77_e_hgp2a_lower_lift hρ M n77_e_ys ⟨n77_e_hgp2a_ys_pos, le_rfl⟩
      rw [← he, hup2] at this
      simp only [n76_kk_p] at this
      norm_num at this
  · -- `Re > x₀`
    have hyI : y ∈ Icc 0 n77_e_ys := ⟨hy.1.le, hy.2⟩
    have hne : ∀ y ∈ Ioc (0 : ℝ) n77_e_ys, (M.u (y * n77_e_eh)).re - n71_gp_x0 ≠ 0 := by
      intro y hy hre
      have hyI : y ∈ Icc 0 n77_e_ys := ⟨hy.1.le, hy.2⟩
      have hmem := M.mapsTo (n77_e_hgp2a_mem_ball hρ n77_e_hgp2a_eh_norm hyI)
      have hzx : M.u (y * n77_e_eh) = ((-(π / 6) : ℝ) : ℂ) +
          ((M.u (y * n77_e_eh)).im : ℂ) * I := by
        apply Complex.ext
        · simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero,
            mul_one, add_zero]
          rw [n71_gp_x0] at hre; linarith
        · simp
      have hf := n77_e_hgp2a_f_lift hρ M n77_e_hgp2a_eh_norm n77_e_hgp2a_eh_sq hyI
      rw [hzx] at hf
      have h3 := n71_c2_vert n77_e_hgp2a_Xi_bounds.2.2 (hup y hy)
      rw [hf] at h3
      have e : cexp (-(n76_ss_th : ℂ) * I) * (((y ^ 2 / (2 * ‖n77_e_Xi‖) : ℝ) : ℂ) * n77_e_Xi) =
          ((y ^ 2 / 2 : ℝ) : ℂ) := by
        have hX : (‖n77_e_Xi‖ : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; linarith [n77_e_hgp2a_Xi_bounds.1]
        have hE : cexp (-(n76_ss_th : ℂ) * I) * n77_e_Xi = (‖n77_e_Xi‖ : ℂ) := by
          conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I n77_e_Xi]
          rw [n77_e_hgp2a_th_eq, mul_left_comm, ← Complex.exp_add]
          simp
        rw [mul_left_comm, hE]
        push_cast
        field_simp
      rw [e, ofReal_re] at h3
      nlinarith
    have hpos := QSeries.Analytic.pos_of_hasDerivWithinAt_of_ne_zero
      (h := fun y : ℝ ↦ (M.u (y * n77_e_eh)).re - n71_gp_x0)
      ((continuous_re.comp_continuousOn (n77_e_hgp2a_lift_cont hρ M n77_e_hgp2a_eh_norm)).sub
        continuousOn_const) (by simp [M.zero, n71_gp_x0])
      ((n71_c2_re_hasDerivAt (n77_e_hgp2a_lift_deriv hρ M n77_e_eh)).sub_const
        n71_gp_x0).hasDerivWithinAt
      (n77_e_hgp2a_deriv_eh_re M) hne y hy
    linarith

end MockTheta.N77
