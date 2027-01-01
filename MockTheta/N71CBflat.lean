module

public import MockTheta.N71CB
public import MockTheta.N71C2Cl2
public import MockTheta.N71C2Left
public import MockTheta.N71C3E
import Mathlib.Tactic

/-!
# Lemma P269 (b) of v218: the point `x_♭ = −π/2 + 0.19`

`f(x_♭) = (3/8)(0.19 − π/3)² + (i/2)(V − Cl₂(0.19))` (fact (i)). With
`Cl₂(y) ≥ y − y log y + y³/72` (`n71_c2_Cl2_ge`), `log 0.19 ≤ −1.660731205` (a ball of
`e^{−1.660731205}`) and `V ≤ 1.01494160642`: `|f(x_♭)| ≤ 0.3752` (the value is `0.3751983`). With
`Cl₂(y) ≤ y(1 − log(2 sin(y/2)))` and `log 0.189714 ≥ −1.66224`: `Re f(x_♭) ≥ 0.27554`,
`Im f(x_♭) ≥ 0.25455`, which gives (e1) at `x_♭` and with it fact (iv).
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall V189

/-- `x_♭ = −π/2 + 0.19`. -/
def n71_c_xflat : ℝ := -(Real.pi / 2) + 0.19

lemma n71_c_xflat_mem : (n71_c_xflat : ℂ) ∈ n71_Gi := by
  have h1 := Real.pi_gt_three; have h2 := Real.pi_lt_d2
  simp only [n71_Gi, n71_c_xflat, Set.mem_ofPred_eq, ofReal_re, ofReal_im]
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

lemma n71_c_xflat_re_im : (n71_fi n71_c_xflat).re = 3 / 8 * (0.19 - Real.pi / 3) ^ 2 ∧
    (n71_fi n71_c_xflat).im = (V210.Vcl - Cl2 0.19) / 2 := by
  rw [n71_c2_fi_real n71_c_xflat_mem]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, n71_c_xflat]
  constructor
  · ring_nf
  · ring_nf

/-- `exp` of a rational from a ball. -/
lemma n71_c_exp_rat {p q : ℤ} (hq : 0 < q) {y : CBall} (h : expB8 (ofRat p q) = some y) :
    ((y.re - y.rad : ℤ) : ℝ) / S ≤ Real.exp (p / q) ∧
      Real.exp (p / q) ≤ ((y.re + y.rad : ℤ) : ℝ) / S := by
  have hm := mem_expB8 (mem_ofRat p hq) h
  rw [show (p : ℂ) / q = (((p : ℝ) / q : ℝ) : ℂ) by push_cast; rfl, ← ofReal_exp] at hm
  obtain ⟨h1, h2, -, -⟩ := n71_c_re_im_bounds hm
  rw [ofReal_re] at h1 h2
  exact ⟨h1, h2⟩

lemma n71_c_eL1 : n71_c_eqB (expB8 (ofRat (-1660731205) 1000000000)) 3504881380389485139 0 380 =
    true := by decide +kernel

lemma n71_c_eL2 : n71_c_eqB (expB8 (ofRat (-166224) 100000)) 3499597220246794226 0 380 =
    true := by decide +kernel

lemma n71_c_log019 : Real.log 0.19 ≤ -1.660731205 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := (n71_c_exp_rat (by norm_num) (n71_c_eqB_spec n71_c_eL1)).1
  push_cast at h
  refine le_trans ?_ (le_of_le_of_eq h (by norm_num))
  norm_num [S]

lemma n71_c_log_sin : -1.66224 ≤ Real.log (2 * Real.sin (0.19 / 2)) := by
  have hs := Real.sin_gt_sub_cube (x := 0.19 / 2) (by norm_num)
  have h1 : (0.189714 : ℝ) ≤ 2 * Real.sin (0.19 / 2) := by norm_num at hs ⊢; linarith
  refine le_trans ?_ (Real.log_le_log (by norm_num) h1)
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := (n71_c_exp_rat (by norm_num) (n71_c_eqB_spec n71_c_eL2)).2
  push_cast at h
  refine le_trans (le_of_eq_of_le (by norm_num) h) ?_
  norm_num [S]

/-- Rational bounds for `f(x_♭)`. -/
lemma n71_c_xflat_bounds : 0.27554 ≤ (n71_fi n71_c_xflat).re ∧
    (n71_fi n71_c_xflat).re ≤ 0.2755454 ∧ 0.25455 ≤ (n71_fi n71_c_xflat).im ∧
    (n71_fi n71_c_xflat).im ≤ 0.2546538 := by
  obtain ⟨hre, him⟩ := n71_c_xflat_re_im
  obtain ⟨v1, v2⟩ := n71_c_V_bounds
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have c1 := n71_c2_Cl2_ge (y := 0.19) (by norm_num) (by norm_num)
  have c2 := Cl2_le_small (y := 0.19) (by norm_num) (by linarith)
  have l1 := n71_c_log019
  have l2 := n71_c_log_sin
  rw [hre, him]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **`|f(x_♭)| ≤ 0.3752`** (Lemma P269 (b)). -/
theorem n71_c_xflat_norm : ‖n71_fi n71_c_xflat‖ ≤ 0.3752 := by
  obtain ⟨a1, a2, b1, b2⟩ := n71_c_xflat_bounds
  have h : ‖n71_fi n71_c_xflat‖ ^ 2 ≤ 0.3752 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h

/-- (e1) at `x_♭`: the hypothesis `n71_c2_E1` of fact (iv). -/
theorem n71_c_E1 : n71_c2_E1 := by
  intro σ hσ
  obtain ⟨a1, -, b1, -⟩ := n71_c_xflat_bounds
  exact n71_c3_e1 hσ a1 b1

end MockTheta.N71
