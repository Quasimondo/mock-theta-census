module

public import MockTheta.N57CSum
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# v180 Lemma P174 (a): `|(−q)_g| ≤ C·t^{−1/2}·exp(−A(Ntg)/(N²t))` at `q = ζe^{−t}`

`ζ` a primitive root of unity of even order `N = 2M`, `A(V) = π²/6 − Li₂(e^{−V})`
`= ∫₀^V −log(1 − e^{−s}) ds`. From the residue-class comparison `n57c_upper` of `N57CSum`
and `A(x) ≤ x(1 − log x) + x²/2`, which bounds the term `A(Mt)/(Nt)` of the first point
`j = M` of the class `j ≡ M` by `½·log(1/t) + ½ + M/4`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Set

noncomputable section

namespace MockTheta.N57

open MockTheta.V189 MockTheta.N55

/-- `A(x) ≤ x(1 − log x) + x²/2` for `x ≥ 0` (from `−log(1 − e^{−s}) ≤ log(1/s) + s`). -/
lemma n57c_A_le {x : ℝ} (hx : 0 ≤ x) : n57c_A x ≤ x * (1 - Real.log x) + x ^ 2 / 2 := by
  set Φ : ℝ → ℝ := fun y ↦ y - y * Real.log y + y ^ 2 / 2 - Real.pi ^ 2 / 6 +
    Li2R (Real.exp (-y)) with hΦ
  have hc : ContinuousOn Φ (Ici 0) := by
    refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub
      continuousOn_id Real.continuous_mul_log.continuousOn) (by fun_prop)) continuousOn_const)
      n57c_continuousOn_LiM
  have hd : ∀ y, 0 < y → HasDerivAt Φ (-Real.log y + y + Real.log (1 - Real.exp (-y))) y := by
    intro y hy
    have := (((((hasDerivAt_id y).sub (Real.hasDerivAt_mul_log hy.ne')).add
      ((hasDerivAt_pow 2 y).div_const 2)).sub_const (Real.pi ^ 2 / 6)).add
      (n57c_hasDerivAt_LiM hy))
    refine this.congr_deriv ?_
    push_cast; ring
  have hnn : ∀ y, 0 < y → 0 ≤ -Real.log y + y + Real.log (1 - Real.exp (-y)) := by
    intro y hy
    have he := Real.add_one_le_exp y
    have hey : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos (-y)
    have h1 : y * Real.exp (-y) ≤ 1 - Real.exp (-y) := by nlinarith
    have h2 := Real.log_le_log (mul_pos hy hpos) h1
    rw [Real.log_mul hy.ne' hpos.ne', Real.log_exp] at h2
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hc
    (f' := fun y ↦ -Real.log y + y + Real.log (1 - Real.exp (-y)))
    (fun y hy ↦ by rw [interior_Ici] at hy; exact (hd y hy).hasDerivWithinAt)
    (fun y hy ↦ by rw [interior_Ici] at hy; exact hnn y hy)
    (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show x ∈ Set.Ici 0 from hx) hx
  have h0 : Φ 0 = 0 := by simp [hΦ, Li2R_one]
  rw [h0] at hmono
  simp only [hΦ] at hmono
  unfold n57c_A
  nlinarith

/-- `A(Mt) ≤ Nt·(½ − ½·log t + M/4)` for `0 < t ≤ 1`, `N = 2M`. -/
lemma n57c_A_Mt {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    n57c_A (M * t) ≤ (2 * M * t) * (1 / 2 - Real.log t / 2 + M / 4) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMt : 0 < (M : ℝ) * t := by positivity
  have h1 := n57c_A_le hMt.le
  have hlog : Real.log t ≤ Real.log (M * t) := Real.log_le_log ht (by nlinarith)
  have h2 : (M : ℝ) * t * (1 - Real.log (M * t)) ≤ M * t * (1 - Real.log t) :=
    mul_le_mul_of_nonneg_left (by linarith) hMt.le
  have h3 : ((M : ℝ) * t) ^ 2 / 2 ≤ (M : ℝ) ^ 2 * t / 2 := by
    have : t ^ 2 ≤ t := by nlinarith
    have : (M : ℝ) ^ 2 * t ^ 2 ≤ (M : ℝ) ^ 2 * t := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  nlinarith

/-- `∫₀^x log(1 − e^{−cs}) ds = (Li₂(e^{−cx}) − π²/6)/c` for `c > 0`, `x ≥ 0`. -/
lemma n57c_integral_log {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    ∫ s in (0 : ℝ)..x, Real.log (1 - Real.exp (-(c * s))) =
      (Li2R (Real.exp (-(c * x))) - Real.pi ^ 2 / 6) / c := by
  set g : ℝ → ℝ := fun s ↦ -Li2R (Real.exp (-(c * s))) / c with hg
  have hgc : ContinuousOn g (Icc 0 x) :=
    ((n57c_continuousOn_Li2 hc.le).neg.div_const c).mono Icc_subset_Ici_self
  have hgd : ∀ s ∈ Ioo 0 x, HasDerivAt g (-Real.log (1 - Real.exp (-(c * s)))) s := by
    intro s hs
    have := ((n57c_hasDerivAt_Li2 (c := c) (x := s) (mul_pos hc hs.1)).neg.div_const c)
    refine this.congr_deriv ?_
    field_simp
  have hgpos : ∀ s ∈ Ioo 0 x, 0 ≤ -Real.log (1 - Real.exp (-(c * s))) := fun s hs ↦
    neg_nonneg.2 (n57c_log_one_sub_exp_nonpos (mul_pos hc hs.1))
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hgc hgd hgpos
  have hii : IntervalIntegrable (fun s ↦ -Real.log (1 - Real.exp (-(c * s))))
      MeasureTheory.volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 hint
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hgc hgd hii
  rw [intervalIntegral.integral_neg] at this
  have e0 : g 0 = -(Real.pi ^ 2 / 6) / c := by simp [hg, Li2R_one]
  rw [e0] at this
  simp only [hg] at this
  field_simp at this ⊢
  linarith

/-- `A(V) = ∫₀^V −log(1 − e^{−s}) ds` for `V ≥ 0`. -/
lemma n57c_A_eq_integral {V : ℝ} (hV : 0 ≤ V) :
    n57c_A V = ∫ s in (0 : ℝ)..V, -Real.log (1 - Real.exp (-s)) := by
  rw [intervalIntegral.integral_neg]
  have := n57c_integral_log (c := 1) one_pos hV
  simp only [one_mul, div_one] at this
  rw [this, n57c_A]; ring

/-- The bound of P174 (a) with explicit data: for `m` as in `n57c_Hm`. -/
lemma n57c_P174a_core {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {m : ℝ}
    (hm : n57c_Hm ζ m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g : ℕ) :
    Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
      -n57c_A (2 * M * t * g) / ((2 * M) ^ 2 * t) +
        (1 / 2 - Real.log t / 2 + M / 4 + (2 * M / m + 2 * (2 * M) * n57c_B m)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : 0 < 2 * M * t := by positivity
  have hU := n57c_upper hζ hM hm ht g
  have hA := n57c_A_Mt hM ht ht1
  have e1 : (2 * M * t) * (-n57c_A (2 * M * t * g) / ((2 * M) ^ 2 * t)) =
      (Li2R (Real.exp (-(2 * M * (g * t)))) - Real.pi ^ 2 / 6) / (2 * M) := by
    rw [n57c_A, show (2 : ℝ) * M * (g * t) = 2 * M * t * g by ring]
    field_simp; ring
  refine le_of_mul_le_mul_left ?_ hh
  rw [mul_add, e1]
  nlinarith

/-- **Lemma P174 (a)** of v180: at `q = ζe^{−t}`, `ζ` a primitive root of unity of even order
`N = 2M`, there is `C` with `|(−q)_g| ≤ C·t^{−1/2}·exp(−A(Ntg)/(N²t))` for all `g ≥ 0` and
`0 < t ≤ 1`, where `A(V) = π²/6 − Li₂(e^{−V}) = ∫₀^V −log(1 − e^{−s}) ds`.

[formalises: v180 Lemma P174 (a)]

Scope: `(−q)_g = qPochhammer (−q) q g`; `Li₂ = V189.Li2R` (the power series on `[0, 1]`);
`A = n57c_A`, and its integral form is included for `V ≥ 0`. `C > 0` depends on `ζ` only:
`C = exp(1/2 + M/4 + N/m + 2N(log 2 − log m))` with `m > 0` a lower bound of `|1 + ζ^c y|`,
`y ≥ 0`, over the `c` with `ζ^c ≠ −1` (the text: `C` depends on `N`). The proof follows the
text (residue classes; the class `c = M` with the antiderivative `Li₂(e^{−s})`; for the other
classes the integrals `∫₀^x F_c` and the bound `|F_c(x) − F_c(y)| ≤ (e^{−x} − e^{−y})/m` in place
of the monotonicity on at most two intervals), see `N57CSum`. -/
theorem n57c_lemmaP174a {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g : ℕ,
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-n57c_A (2 * M * t * g) / ((2 * M) ^ 2 * t))) ∧
    (∀ V : ℝ, 0 ≤ V → n57c_A V = ∫ s in (0 : ℝ)..V, -Real.log (1 - Real.exp (-s))) := by
  refine ⟨?_, fun V hV ↦ n57c_A_eq_integral hV⟩
  obtain ⟨m, hm0, hm1, hmj⟩ := n57c_exists_m hζ hM
  have hm : n57c_Hm ζ m := ⟨hm0, hm1, hmj⟩
  set E := 2 * M / m + 2 * (2 * M) * n57c_B m with hE
  refine ⟨Real.exp (1 / 2 + M / 4 + E), Real.exp_pos _, fun t ht ht1 g ↦ ?_⟩
  have hcore := n57c_P174a_core hζ hM hm ht ht1 g
  rcases (norm_nonneg (qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  rw [← Real.exp_log hpos, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 (hcore.trans (le_of_eq ?_))
  ring

end MockTheta.N57
