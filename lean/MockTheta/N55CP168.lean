module

public import MockTheta.Dilog
public import QSeries.Analytic.ConvexMidpoint
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# v174 Lemma P168: the maximum `π²/15` of `H_even` for `(−q)_m, 1/(−q)_n`, `c = 2`

`A(V) = ∫₀^V −log(1 − e^{−s}) ds = π²/6 − Li₂(e^{−V})` (`V ≥ 0`) and
`H_even(U, V) = −aU²/2 − bUV − V² − A(U) + A(V)`. For `a ≥ 1`, `b ≥ −1`, `U, V ≥ 0`:
`H_even(U, V) ≤ π²/15 − D(U)` with an increasing `D`, `D(0) = 0`, `D(U) > 0` and
`D(U) ≥ U·log(1/U)` for `U > 0`; and `H_even(U, V) < π²/15` unless `(U, V) = (0, log φ)`.

The proof here is shorter than the text's (which uses the implicit maximiser `v(U)`):
`K(V) = A(V) − V²` has `K″ ≤ −2` and its maximum `π²/15` at `log φ` (from
`Li₂(1/φ) = π²/10 − log²φ`, `V189.Li2R_inv_gold`), so `K(V) ≤ π²/15 − (V − log φ)²`; with
`−bUV ≤ UV` and `UV − (V − L)² ≤ UL + U²/4` this gives `D(U) = A(U) + U²/4 − U·log φ`.
`D′(U) = −log(1 − e^{−U}) + U/2 − log φ > 0`, and `A(U) ≥ U + U·log(1/U)`.
-/

@[expose] public section

open Real Set
open MockTheta.V189 QSeries.Analytic

noncomputable section

namespace MockTheta.N55

/-- `A(V) = π²/6 − Li₂(e^{−V}) = ∫₀^V −log(1 − e^{−s}) ds` for `V ≥ 0`. -/
def n55c_A (V : ℝ) : ℝ := π ^ 2 / 6 - Li2R (rexp (-V))

/-- `H_even(U, V) = −aU²/2 − bUV − V² − A(U) + A(V)` (v174 §4, `c = 2`). -/
def n55c_H (a b U V : ℝ) : ℝ := -a * U ^ 2 / 2 - b * U * V - V ^ 2 - n55c_A U + n55c_A V

/-- The function `D(U) = A(U) + U²/4 − U·log φ`. -/
def n55c_D (U : ℝ) : ℝ := n55c_A U + U ^ 2 / 4 - U * log goldenRatio

lemma n55c_A_zero : n55c_A 0 = 0 := by simp [n55c_A, Li2R_one]

lemma n55c_hasDerivAt_A {V : ℝ} (hV : 0 < V) :
    HasDerivAt n55c_A (-log (1 - rexp (-V))) V := by
  have hx : |rexp (-V)| < 1 := by
    rw [abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.2 (by linarith)
  have h := ((hasDerivAt_Li2R hx).comp V ((hasDerivAt_neg V).exp)).const_sub (π ^ 2 / 6)
  refine h.congr_deriv ?_
  have := mul_Li2d hx
  linear_combination this

lemma n55c_continuousOn_A : ContinuousOn n55c_A (Ici 0) := by
  refine continuousOn_const.sub (continuousOn_Li2R.comp (by fun_prop) fun V hV ↦ ?_)
  have : rexp (-V) ≤ 1 := exp_le_one_iff.2 (by simp at hV ⊢; linarith [mem_Ici.1 hV])
  exact ⟨by linarith [exp_pos (-V)], this⟩

/-! ### The golden ratio -/

lemma n55c_exp_neg_L : rexp (-log goldenRatio) = goldenRatio⁻¹ := by
  rw [exp_neg, exp_log goldenRatio_pos]

lemma n55c_one_sub_inv : 1 - goldenRatio⁻¹ = goldenRatio⁻¹ ^ 2 := by
  set φ := goldenRatio
  have hsq : φ ^ 2 = φ + 1 := goldenRatio_sq
  have h0 : φ ≠ 0 := goldenRatio_pos.ne'
  field_simp
  nlinarith

lemma n55c_L_pos : 0 < log goldenRatio := log_pos one_lt_goldenRatio

lemma n55c_L_lt_one : log goldenRatio < 1 := by
  have h := log_le_sub_one_of_pos goldenRatio_pos
  linarith [goldenRatio_lt_two]

/-- `−log(1 − e^{−V}) ≥ 2·log φ` for `0 < V ≤ log φ`, `≤` for `V ≥ log φ`. -/
lemma n55c_dA_cmp {V : ℝ} (hV : 0 < V) :
    (V ≤ log goldenRatio → 2 * log goldenRatio ≤ -log (1 - rexp (-V))) ∧
    (log goldenRatio ≤ V → -log (1 - rexp (-V)) ≤ 2 * log goldenRatio) := by
  have hp : 0 < 1 - rexp (-V) := by linarith [exp_lt_one_iff.2 (show -V < 0 by linarith)]
  have h2 : 2 * log goldenRatio = -log (goldenRatio⁻¹ ^ 2) := by
    rw [log_pow, log_inv]; ring
  have hg : 0 < goldenRatio⁻¹ ^ 2 := by have := goldenRatio_pos; positivity
  rw [h2, ← n55c_one_sub_inv, ← n55c_exp_neg_L]
  constructor
  · intro h
    have : rexp (-log goldenRatio) ≤ rexp (-V) := exp_le_exp.2 (by linarith)
    exact neg_le_neg (log_le_log hp (by linarith))
  · intro h
    have : rexp (-V) ≤ rexp (-log goldenRatio) := exp_le_exp.2 (by linarith)
    exact neg_le_neg (log_le_log (by rw [n55c_exp_neg_L, n55c_one_sub_inv]; exact hg)
      (by linarith))

/-- `K(log φ) = A(log φ) − log²φ = π²/15`. -/
lemma n55c_K_max : n55c_A (log goldenRatio) - log goldenRatio ^ 2 = π ^ 2 / 15 := by
  rw [n55c_A, n55c_exp_neg_L, Li2R_inv_gold]; ring

/-- `K(V) = A(V) − V² ≤ π²/15 − (V − log φ)²` for `V ≥ 0`. -/
lemma n55c_K_le {V : ℝ} (hV : 0 ≤ V) :
    n55c_A V - V ^ 2 ≤ π ^ 2 / 15 - (V - log goldenRatio) ^ 2 := by
  set L := log goldenRatio
  set ψ : ℝ → ℝ := fun V ↦ n55c_A V - V ^ 2 + (V - L) ^ 2
  have hψc : ContinuousOn ψ (Ici 0) :=
    (n55c_continuousOn_A.sub (by fun_prop)).add (by fun_prop)
  have hψd : ∀ x, 0 < x → HasDerivAt ψ (-log (1 - rexp (-x)) - 2 * L) x := fun x hx ↦ by
    have := ((n55c_hasDerivAt_A hx).sub (hasDerivAt_pow 2 x)).add
      (((hasDerivAt_id x).sub_const L).pow 2)
    refine this.congr_deriv ?_
    simp; ring
  have hψL : ψ L = π ^ 2 / 15 := by simp only [ψ, sub_self]; rw [← n55c_K_max]; ring
  suffices ψ V ≤ ψ L by simp only [ψ] at this; rw [← hψL]; linarith
  rcases le_total V L with h | h
  · refine le_of_hasDerivAt_nonneg_Ioo h
      (hψc.mono fun x (hx : x ∈ Icc V L) ↦ mem_Ici.2 (le_trans hV hx.1))
      (fun x hx ↦ hψd x (by linarith [hx.1])) fun x hx ↦ ?_
    linarith [(n55c_dA_cmp (show 0 < x by linarith [hx.1])).1 hx.2.le]
  · have := le_of_hasDerivAt_nonneg_Ioo (f := fun x ↦ -ψ x) h
      ((hψc.mono fun x (hx : x ∈ Icc L V) ↦ mem_Ici.2 (le_trans n55c_L_pos.le hx.1)).neg)
      (fun x hx ↦ (hψd x (by linarith [hx.1, n55c_L_pos])).neg) fun x hx ↦ ?_
    · linarith
    · linarith [(n55c_dA_cmp (show 0 < x by linarith [hx.1, n55c_L_pos])).2 hx.1.le]

/-- `A(U) ≥ U + U·log(1/U)` for `U ≥ 0` (`∫₀^U −log(1 − e^{−s}) ds ≥ ∫₀^U −log s ds`). -/
lemma n55c_A_ge {U : ℝ} (hU : 0 ≤ U) : U - U * log U ≤ n55c_A U := by
  set f : ℝ → ℝ := fun x ↦ n55c_A x - x + x * log x
  have hfc : ContinuousOn f (Icc 0 U) :=
    ((n55c_continuousOn_A.mono Icc_subset_Ici_self).sub continuousOn_id).add
      (Real.continuous_mul_log).continuousOn
  have := le_of_hasDerivAt_nonneg_Ioo (f' := fun x ↦ log x - log (1 - rexp (-x))) hU hfc
    (fun x hx ↦ by
      have hx0 : 0 < x := hx.1
      have := ((n55c_hasDerivAt_A hx0).sub (hasDerivAt_id x)).add
        ((hasDerivAt_id x).mul (hasDerivAt_log hx0.ne'))
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring)
    fun x hx ↦ by
      have hx0 : 0 < x := hx.1
      have hp : 0 < 1 - rexp (-x) := by linarith [exp_lt_one_iff.2 (show -x < 0 by linarith)]
      have : 1 - rexp (-x) ≤ x := by linarith [add_one_le_exp (-x)]
      linarith [log_le_log hp this]
  simp only [f, n55c_A_zero, log_zero, mul_zero, sub_zero, add_zero] at this
  linarith

/-- `D` is strictly increasing on `[0, ∞)`. -/
lemma n55c_D_strictMonoOn : StrictMonoOn n55c_D (Ici 0) := by
  intro x hx y hy hxy
  set L := log goldenRatio
  have hc : ContinuousOn n55c_D (Icc x y) :=
    (((n55c_continuousOn_A.mono fun z (hz : z ∈ Icc x y) ↦
      mem_Ici.2 (le_trans (mem_Ici.1 hx) hz.1))).add
      (by fun_prop)).sub (by fun_prop)
  refine lt_of_hasDerivAt_pos_Ioo (f' := fun z ↦ -log (1 - rexp (-z)) + z / 2 - L) hxy hc
    (fun z hz ↦ ?_) fun z hz ↦ ?_
  · have hz0 : 0 < z := lt_of_le_of_lt (mem_Ici.1 hx) hz.1
    have := ((n55c_hasDerivAt_A hz0).add ((hasDerivAt_pow 2 z).div_const 4)).sub
      ((hasDerivAt_id z).mul_const L)
    refine this.congr_deriv ?_
    simp; ring
  · have hz0 : 0 < z := lt_of_le_of_lt (mem_Ici.1 hx) hz.1
    have hp : 0 < 1 - rexp (-z) := by linarith [exp_lt_one_iff.2 (show -z < 0 by linarith)]
    have hp1 : 1 - rexp (-z) < 1 := by linarith [exp_pos (-z)]
    rcases le_or_gt (2 * L) z with h | h
    · have := log_neg hp hp1
      linarith
    · -- `e^{−z} > e^{−2L} = φ⁻²`, so `1 − e^{−z} < φ⁻¹` and `−log(1 − e^{−z}) > L`
      have h2 : rexp (-(2 * L)) = goldenRatio⁻¹ ^ 2 := by
        rw [show -(2 * L) = -L + -L by ring, exp_add, n55c_exp_neg_L]; ring
      have h3 : rexp (-(2 * L)) < rexp (-z) := exp_lt_exp.2 (by linarith)
      have h4 : 1 - rexp (-z) < goldenRatio⁻¹ := by
        have := n55c_one_sub_inv; rw [h2] at h3; linarith
      have h5 : log (1 - rexp (-z)) < -L := by
        rw [← log_inv]; exact log_lt_log hp h4
      linarith

lemma n55c_D_zero : n55c_D 0 = 0 := by simp [n55c_D, n55c_A_zero]

lemma n55c_D_ge {U : ℝ} (hU : 0 < U) : U * log (1 / U) ≤ n55c_D U := by
  have h1 := n55c_A_ge hU.le
  have h2 := n55c_L_lt_one
  rw [one_div, log_inv]
  simp only [n55c_D]
  nlinarith [sq_nonneg U]

/-- The main inequality `H_even(U, V) ≤ π²/15 − D(U)`. -/
lemma n55c_H_le {a b U V : ℝ} (ha : 1 ≤ a) (hb : -1 ≤ b) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    n55c_H a b U V ≤ π ^ 2 / 15 - n55c_D U := by
  have hK := n55c_K_le hV
  have h1 : -a * U ^ 2 / 2 ≤ -U ^ 2 / 2 := by nlinarith [sq_nonneg U]
  have h2 : -b * U * V ≤ U * V := by nlinarith [mul_nonneg hU hV]
  have h3 := sq_nonneg (V - log goldenRatio - U / 2)
  simp only [n55c_H, n55c_D]
  nlinarith

/-- [formalises: v174 Lemma P168]

For `a ≥ 1`, `b ≥ −1`: there is a function `D`, strictly increasing on `[0, ∞)`, with `D(0) = 0`,
`D(U) > 0` and `D(U) ≥ U·log(1/U)` for `U > 0`, such that `H_even(U, V) ≤ π²/15 − D(U)` for all
`U, V ≥ 0`; `H_even(log φ) = π²/15` at `(0, log φ)`; and `H_even(U, V) < π²/15` for every other
`(U, V)` with `U, V ≥ 0` (in particular `H_even(0, V) < π²/15` for `V ≠ log φ`).

Scope: `a`, `b` real (the text: integers); `A(V)` is `π²/6 − Li₂(e^{−V})` (`V189.Li2R`), which is
`∫₀^V −log(1 − e^{−s}) ds` (only its derivative `−log(1 − e^{−V})` and `A(0) = 0` are used); the
`D` given is `A(U) + U²/4 − U·log φ` (not the text's `∫₀^U (w − v)`), independent of `a`, `b`.
The consequence `κ_term = 1/60` is not formalised. -/
theorem n55c_lemmaP168 :
    StrictMonoOn n55c_D (Ici 0) ∧ n55c_D 0 = 0 ∧
    (∀ U, 0 < U → 0 < n55c_D U ∧ U * log (1 / U) ≤ n55c_D U) ∧
    (∀ a b U V, 1 ≤ a → -1 ≤ b → 0 ≤ U → 0 ≤ V → n55c_H a b U V ≤ π ^ 2 / 15 - n55c_D U) ∧
    (∀ a b, n55c_H a b 0 (log goldenRatio) = π ^ 2 / 15) ∧
    (∀ a b U V, 1 ≤ a → -1 ≤ b → 0 ≤ U → 0 ≤ V → (U, V) ≠ (0, log goldenRatio) →
      n55c_H a b U V < π ^ 2 / 15) := by
  have hpos : ∀ U, 0 < U → 0 < n55c_D U := fun U hU ↦ by
    have := n55c_D_strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 hU.le) hU
    rwa [n55c_D_zero] at this
  refine ⟨n55c_D_strictMonoOn, n55c_D_zero, fun U hU ↦ ⟨hpos U hU, n55c_D_ge hU⟩,
    fun a b U V ha hb hU hV ↦ n55c_H_le ha hb hU hV, fun a b ↦ ?_, ?_⟩
  · simp only [n55c_H, n55c_A_zero]; linarith [n55c_K_max]
  · intro a b U V ha hb hU hV hne
    rcases eq_or_lt_of_le hU with h | h
    · subst h
      have hV' : V ≠ log goldenRatio := fun e ↦ hne (by rw [e])
      have hK := n55c_K_le hV
      have : 0 < (V - log goldenRatio) ^ 2 := by
        have := sub_ne_zero.2 hV'; positivity
      simp only [n55c_H, n55c_A_zero]
      nlinarith
    · linarith [n55c_H_le ha hb hU hV, hpos U h]

end MockTheta.N55
