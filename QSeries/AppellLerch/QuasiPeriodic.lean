module

public import QSeries.AppellLerch.Theta
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-!
# Entire functions with a theta-type quasi-periodicity of negative degree vanish

`eq_zero_of_quasi_periodic`: an entire function `F` with `F(z + 1) = F(z)` and
`F(z + ω) = e^{2πi(z + c)}F(z)` (`Im ω > 0`) is identically zero. (Multiply by the theta function
`j(∓e^{2πi(z + c)}; e^{2πiω})`: the product is entire with doubly periodic absolute value, hence
constant by Liouville's theorem, and it vanishes at a zero of the theta function.)

This is the uniqueness step in Zwegers' proofs of the transformation laws of the Mordell
integral and of the Appell–Lerch sums (*Mock theta functions*, thesis, Utrecht 2002,
Propositions 1.2 and 1.4).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace QSeries.AppellLerch

lemma norm_add_int_mul {E : ℂ → ℂ} {p : ℂ} (h : ∀ z, ‖E (z + p)‖ = ‖E z‖) (n : ℤ) (z : ℂ) :
    ‖E (z + n * p)‖ = ‖E z‖ := by
  induction n using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    rw [show z + ((n + 1 : ℤ) : ℂ) * p = (z + n * p) + p by push_cast; ring, h]
    exact_mod_cast ih z
  | pred n ih =>
    have := h (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * p)
    rw [← this, show z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * p + p = z + ((-(n : ℤ) : ℤ) : ℂ) * p by
      push_cast; ring]
    exact ih z

/-- A continuous function on `ℂ` whose absolute value has the periods `1` and `ω`
(`Im ω > 0`) is bounded. -/
lemma bounded_of_norm_periodic {E : ℂ → ℂ} (hE : Continuous E) {ω : ℂ} (hω : 0 < ω.im)
    (h1 : ∀ z, ‖E (z + 1)‖ = ‖E z‖) (h2 : ∀ z, ‖E (z + ω)‖ = ‖E z‖) :
    ∃ C, ∀ z, ‖E z‖ ≤ C := by
  set K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * ω) '' (Icc 0 1 ×ˢ Icc 0 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hE.continuousOn
  refine ⟨C, fun z ↦ ?_⟩
  set t : ℝ := z.im / ω.im with ht
  set s : ℝ := z.re - t * ω.re with hs
  have hz : z = (s : ℂ) + t * ω := by
    apply Complex.ext
    · simp [hs]
    · simp [ht, hω.ne']
  have e1 := norm_add_int_mul h1 (-⌊s⌋) (z + ((-⌊t⌋ : ℤ) : ℂ) * ω)
  have e2 := norm_add_int_mul h2 (-⌊t⌋) z
  rw [← e2, ← e1]
  refine hC _ ⟨(Int.fract s, Int.fract t), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  simp only [Int.fract]
  conv_rhs => rw [hz]
  push_cast
  ring

/-- **Uniqueness.** An entire function with `F(z + 1) = F(z)` and
`F(z + ω) = e^{2πi(z + c)}F(z)`, `Im ω > 0`, vanishes identically. -/
theorem eq_zero_of_quasi_periodic {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ω c : ℂ}
    (hω : 0 < ω.im) (h1 : ∀ z, F (z + 1) = F z)
    (h2 : ∀ z, F (z + ω) = cexp (2 * π * I * (z + c)) * F z) (z : ℂ) : F z = 0 := by
  set q : ℂ := cexp (2 * π * I * ω) with hq
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    have e : (2 * π * I * ω).re = -(2 * π * ω.im) := by simp [mul_assoc]
    rw [hq, Complex.norm_exp, e, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have key : ∀ a : ℂ, (a = -cexp (2 * π * I * c) ∨ a = cexp (2 * π * I * c)) →
      ∀ w, F w * jTheta q (a * cexp (2 * π * I * w)) = 0 := by
    intro a ha
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> simp [Complex.exp_ne_zero]
    set E : ℂ → ℂ := fun w ↦ F w * jTheta q (a * cexp (2 * π * I * w)) with hE
    have hEd : Differentiable ℂ E := by
      intro w
      refine (hF w).mul ?_
      have hd := differentiableAt_jTheta hq1 (z := a * cexp (2 * π * I * w))
        (mul_ne_zero ha0 (Complex.exp_ne_zero _))
      exact DifferentiableAt.comp w hd
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ a * cexp (2 * π * I * w)) w)
    have hE1 : ∀ w, E (w + 1) = E w := by
      intro w
      simp only [hE, h1]
      rw [show 2 * π * I * (w + 1) = 2 * π * I * w + 2 * π * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    have hE2 : ∀ w, ‖E (w + ω)‖ = ‖E w‖ := by
      intro w
      have hy : a * cexp (2 * π * I * w) ≠ 0 := mul_ne_zero ha0 (Complex.exp_ne_zero _)
      have e : a * cexp (2 * π * I * (w + ω)) = q * (a * cexp (2 * π * I * w)) := by
        rw [hq, mul_add, Complex.exp_add]; ring
      have e3 : cexp (2 * π * I * (w + c)) = cexp (2 * π * I * c) * cexp (2 * π * I * w) := by
        rw [mul_add, Complex.exp_add]; ring
      have hw := Complex.exp_ne_zero (2 * π * I * w)
      have hc := Complex.exp_ne_zero (2 * π * I * c)
      have hval : E (w + ω) = E w ∨ E (w + ω) = -E w := by
        simp only [hE, h2, e]
        rw [jTheta_mul_q hq0 hq1 hy, e3]
        rcases ha with rfl | rfl
        · left; field_simp
        · right; field_simp
      rcases hval with h | h
      · rw [h]
      · rw [h, norm_neg]
    obtain ⟨C, hC⟩ := bounded_of_norm_periodic hEd.continuous hω (fun w ↦ by rw [hE1]) hE2
    have hconst : ∀ w w', E w = E w' := hEd.apply_eq_apply_of_bounded (by
      rw [isBounded_iff_forall_norm_le]
      exact ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩)
    intro w
    set w₀ : ℂ := Complex.log a⁻¹ / (2 * π * I) with hw₀
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e0 : 2 * π * I * w₀ = Complex.log a⁻¹ := by
      rw [hw₀]; field_simp [I_ne_zero]
    have h10 : a * cexp (2 * π * I * w₀) = q ^ (0 : ℤ) := by
      rw [e0, Complex.exp_log (inv_ne_zero ha0), mul_inv_cancel₀ ha0, zpow_zero]
    have := hconst w w₀
    simp only [hE] at this
    rw [this, h10, jTheta_zpow hq0 hq1, mul_zero]
  by_contra hne
  have j1 := (mul_eq_zero.1 (key _ (Or.inl rfl) z)).resolve_left hne
  have j2 := (mul_eq_zero.1 (key _ (Or.inr rfl) z)).resolve_left hne
  have hy : cexp (2 * π * I * c) * cexp (2 * π * I * z) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq1 (by rw [neg_mul]; exact neg_ne_zero.2 hy)).1 j1
  obtain ⟨m, hm⟩ := (jTheta_eq_zero_iff hq0 hq1 hy).1 j2
  have hn : ‖q‖ ^ k = ‖q‖ ^ m := by
    rw [← norm_zpow, ← norm_zpow, ← hk, ← hm, neg_mul, norm_neg]
  have hkm : k = m := zpow_right_injective₀ (norm_pos_iff.2 hq0) hq1.ne hn
  subst hkm
  exact hy (by linear_combination (hm - hk) / 2)

end QSeries.AppellLerch
