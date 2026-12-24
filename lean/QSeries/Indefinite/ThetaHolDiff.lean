module

public import QSeries.Indefinite.ShadowCancel
public import QSeries.Indefinite.ThetaLaws
import Mathlib.Tactic

/-!
# Holomorphy of the indefinite theta functions `ϑ^{c₁,c₂}_{a,b}`

For `c₁, c₂` in the negative cone `{Q(c) < 0, c₂ > 0}` the terms of `ϑ^{c₁,c₂}_{a,b}` vanish
unless `Q(r) ≥ 0` (`qf_nonneg_of_sign_ne`: if `sgn B(c₁, r) ≠ sgn B(c₂, r)` then a positive
combination `c` of `c₁, c₂` has `B(c, r) = 0`, and `2Q(r) + B(c, r)²/(−Q(c)) > 0`). Hence
`‖term(τ)‖ ≤ ‖term(iε)‖` for `Im τ ≥ ε`, a summable majorant, and `ϑ^{c₁,c₂}_{a,b}` is
holomorphic on `ℍ` (`thetaHol_differentiableOn`). Consequences: holomorphy of `θ₃`, `θ₄`,
`Θ_u`, `F_u`, `U_u(τ/2)`, `U_u((τ + 1)/2)`, `R_u` and `L_{u,ε}`.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

variable {N1 N2 : ℝ}

/-- `B(c₁, c₂) < 0` for `c₁, c₂` in the negative cone. -/
lemma bf_neg_of_negCone (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) : Bf N1 N2 c1 c2 < 0 := by
  obtain ⟨q1, p1⟩ := h1
  obtain ⟨q2, p2⟩ := h2
  simp only [Qf] at q1 q2
  simp only [Bf]
  have hy : 0 < N2 * c1.2 * c2.2 := by positivity
  have hsq : (N1 * c1.1 * c2.1) ^ 2 < (N2 * c1.2 * c2.2) ^ 2 := by
    have a1 : N1 * c1.1 ^ 2 < N2 * c1.2 ^ 2 := by linarith
    have a2 : N1 * c2.1 ^ 2 < N2 * c2.2 ^ 2 := by linarith
    have e1 : (N1 * c1.1 * c2.1) ^ 2 = (N1 * c1.1 ^ 2) * (N1 * c2.1 ^ 2) := by ring
    have e2 : (N2 * c1.2 * c2.2) ^ 2 = (N2 * c1.2 ^ 2) * (N2 * c2.2 ^ 2) := by ring
    rw [e1, e2]
    exact mul_lt_mul'' a1 a2 (by positivity) (by positivity)
  nlinarith [abs_lt_of_sq_lt_sq hsq hy.le]

/-- If `sgn B(c₁, r) ≠ sgn B(c₂, r)` for `c₁, c₂` in the negative cone, then `Q(r) ≥ 0`. -/
lemma qf_nonneg_of_sign_ne (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) {r : ℝ × ℝ}
    (h : Real.sign (Bf N1 N2 c1 r) ≠ Real.sign (Bf N1 N2 c2 r)) : 0 ≤ Qf N1 N2 r := by
  have key : ∀ c, Qf N1 N2 c < 0 → Bf N1 N2 c r = 0 → 0 ≤ Qf N1 N2 r := by
    intro c hc hb
    obtain ⟨δ, hδ, hq⟩ := corr_quad_lower hN1 hN2 hc
    have h' := hq r
    rw [hb] at h'
    have : 0 ≤ δ * (r.1 ^ 2 + r.2 ^ 2) := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at h'
    linarith
  rcases eq_or_ne (Bf N1 N2 c1 r) 0 with hx | hx
  · exact key c1 h1.1 hx
  rcases eq_or_ne (Bf N1 N2 c2 r) 0 with hy | hy
  · exact key c2 h2.1 hy
  set x := Bf N1 N2 c1 r with hxd
  set y := Bf N1 N2 c2 r with hyd
  have hB := bf_neg_of_negCone hN1 hN2 h1 h2
  have hp : 0 < |y| := abs_pos.2 hy
  have hq : 0 < |x| := abs_pos.2 hx
  have hBc : Bf N1 N2 (|y| * c1.1 + |x| * c2.1, |y| * c1.2 + |x| * c2.2) r =
      |y| * x + |x| * y := by
    simp only [hxd, hyd, Bf]; ring
  have hQc : Qf N1 N2 (|y| * c1.1 + |x| * c2.1, |y| * c1.2 + |x| * c2.2) =
      |y| ^ 2 * Qf N1 N2 c1 + |x| ^ 2 * Qf N1 N2 c2 + |y| * |x| * Bf N1 N2 c1 c2 := by
    simp only [Qf, Bf]; ring
  refine key (|y| * c1.1 + |x| * c2.1, |y| * c1.2 + |x| * c2.2) ?_ ?_
  · rw [hQc]
    have := mul_pos (pow_pos hp 2) (neg_pos.2 h1.1)
    have := mul_pos (pow_pos hq 2) (neg_pos.2 h2.1)
    have := mul_pos (mul_pos hp hq) (neg_pos.2 hB)
    linarith
  · rw [hBc]
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · exact absurd (by rw [Real.sign_of_neg hx', Real.sign_of_neg hy']) h
    · rw [abs_of_neg hx', abs_of_pos hy']; ring
    · rw [abs_of_pos hx', abs_of_neg hy']; ring
    · exact absurd (by rw [Real.sign_of_pos hx', Real.sign_of_pos hy']) h

lemma norm_thetaHolTerm (c1 c2 a b : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) :
    ‖thetaHolTerm N1 N2 c1 c2 a b τ n‖ =
      |Real.sign (Bf N1 N2 c1 (lpt a n)) - Real.sign (Bf N1 N2 c2 (lpt a n))| *
        rexp (-2 * π * τ.im * Qf N1 N2 (lpt a n)) := by
  rw [thetaHolTerm, norm_mul, norm_mul, norm_cexp_two_pi_I_real, norm_cexp_tau_real, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- `‖term(τ)‖ ≤ ‖term(iε)‖` for `ε ≤ Im τ`. -/
lemma norm_thetaHolTerm_le (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) {τ : ℂ} {ε : ℝ}
    (hε : ε ≤ τ.im) (n : ℤ × ℤ) :
    ‖thetaHolTerm N1 N2 c1 c2 a b τ n‖ ≤ ‖thetaHolTerm N1 N2 c1 c2 a b (ε * I) n‖ := by
  rw [norm_thetaHolTerm, norm_thetaHolTerm]
  by_cases h : Real.sign (Bf N1 N2 c1 (lpt a n)) = Real.sign (Bf N1 N2 c2 (lpt a n))
  · simp [h]
  · have hq := qf_nonneg_of_sign_ne hN1 hN2 h1 h2 h
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    have := mul_le_mul_of_nonneg_right hε hq
    nlinarith [pi_pos]

/-- **Holomorphy of `ϑ^{c₁,c₂}_{a,b}`** on `ℍ` for `c₁, c₂` in the negative cone. -/
theorem thetaHol_differentiableOn (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) :
    DifferentiableOn ℂ (thetaHol N1 N2 c1 c2 a b) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < ((τ.im / 2 : ℝ) * I : ℂ).im := by simpa using hτ'
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hterm : ∀ n, Differentiable ℂ fun w ↦ thetaHolTerm N1 N2 c1 c2 a b w n := by
    intro n; unfold thetaHolTerm; fun_prop
  have hd : DifferentiableOn ℂ (fun w ↦ ∑' n, thetaHolTerm N1 N2 c1 c2 a b w n)
      {w : ℂ | τ.im / 2 < w.im} :=
    differentiableOn_tsum_of_summable_norm
      (summable_norm_thetaHolTerm hN1 hN2 h1 h2 a b _ hε) (fun n ↦ (hterm n).differentiableOn)
      hU (fun n w hw ↦ norm_thetaHolTerm_le hN1 hN2 h1 h2 a b (le_of_lt hw) n)
  have hmem : τ ∈ {w : ℂ | τ.im / 2 < w.im} := by change τ.im / 2 < τ.im; linarith
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

/-! ### Consequences -/

theorem th3_differentiableOn : DifferentiableOn ℂ th3 {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [show th3 = fun τ ↦ jacobiTheta (2 * τ) from funext th3_eq_jacobiTheta]
  refine (DifferentiableAt.comp τ (differentiableAt_jacobiTheta ?_) (by fun_prop)
    ).differentiableWithinAt
  simpa using hτ'

theorem th4_differentiableOn : DifferentiableOn ℂ th4 {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [show th4 = fun τ ↦ jacobiTheta (2 * τ + 1) from funext th4_eq_jacobiTheta]
  refine (DifferentiableAt.comp τ (differentiableAt_jacobiTheta ?_) (by fun_prop)
    ).differentiableWithinAt
  simpa using hτ'

theorem Th5hol_differentiableOn (u : ℤ) : DifferentiableOn ℂ (Th5hol u) {τ : ℂ | 0 < τ.im} :=
  ((thetaHol_differentiableOn (by norm_num) (by norm_num) negCone5₁ negCone5₂ _ _).sub
    (thetaHol_differentiableOn (by norm_num) (by norm_num) negCone5₁ negCone5₂ _ _)).div_const 2

theorem F10hol_differentiableOn (u : ℤ) : DifferentiableOn ℂ (F10hol u) {τ : ℂ | 0 < τ.im} :=
  ((thetaHol_differentiableOn (by norm_num) (by norm_num) negCone10₁ negCone10₂ _ _).sub
    (thetaHol_differentiableOn (by norm_num) (by norm_num) negCone10₁ negCone10₂ _ _)).div_const 2

theorem Uhol_differentiableOn (u : ℤ) : DifferentiableOn ℂ (Uhol u) {τ : ℂ | 0 < τ.im} :=
  th3_differentiableOn.mul (Th5hol_differentiableOn u)

/-- `τ ↦ f(τ/2)` is holomorphic on `ℍ` if `f` is. -/
lemma differentiableOn_comp_half {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {τ : ℂ | 0 < τ.im}) :
    DifferentiableOn ℂ (fun τ ↦ f (τ / 2)) {τ : ℂ | 0 < τ.im} := by
  refine hf.comp (by fun_prop) fun τ hτ ↦ ?_
  have hτ' : 0 < τ.im := hτ
  change 0 < (τ / 2).im
  simpa using hτ'

/-- `τ ↦ f((τ + 1)/2)` is holomorphic on `ℍ` if `f` is. -/
lemma differentiableOn_comp_half1 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {τ : ℂ | 0 < τ.im}) :
    DifferentiableOn ℂ (fun τ ↦ f ((τ + 1) / 2)) {τ : ℂ | 0 < τ.im} := by
  refine hf.comp (by fun_prop) fun τ hτ ↦ ?_
  have hτ' : 0 < τ.im := hτ
  change 0 < ((τ + 1) / 2).im
  simpa using hτ'

theorem Uhol_half_differentiableOn (u : ℤ) :
    DifferentiableOn ℂ (fun τ ↦ Uhol u (τ / 2)) {τ : ℂ | 0 < τ.im} :=
  differentiableOn_comp_half (Uhol_differentiableOn u)

theorem Uhol_half1_differentiableOn (u : ℤ) :
    DifferentiableOn ℂ (fun τ ↦ Uhol u ((τ + 1) / 2)) {τ : ℂ | 0 < τ.im} :=
  differentiableOn_comp_half1 (Uhol_differentiableOn u)

theorem Rhol_differentiableOn (u : ℤ) : DifferentiableOn ℂ (Rhol u) {τ : ℂ | 0 < τ.im} :=
  th4_differentiableOn.mul (F10hol_differentiableOn u)

theorem Lhol_differentiableOn (u ε : ℤ) : DifferentiableOn ℂ (Lhol u ε) {τ : ℂ | 0 < τ.im} :=
  ((Uhol_half_differentiableOn u).add
    ((differentiableOn_const _).mul (Uhol_half1_differentiableOn u))).div_const 2

end QSeries.Indefinite
