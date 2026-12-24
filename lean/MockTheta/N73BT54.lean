module

public import MockTheta.N73BT53
import Mathlib.Tactic

/-!
# v67 Theorem 54: growth selects `W`

Notation as in `MockTheta.N73BT53`: `R` in the punctured unit disc, `ϱ = |R|`, `ε = log(1/ϱ)`,
`W = n18_W`, `s^h = n18_sh`, `Z = weberZR R`. (a) is Lemma P27 of v67; (b) is Theorem 55 (d) of
v68 with `λ = −1/6`, `σ = −1`, `e = 5/12`; (c) combines them with Theorem 53.
-/

@[expose] public section

open Complex Finset Filter Topology Metric QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N55
  MockTheta.N60 MockTheta.N65

/-- Every `R` with `0 < |R| < 1` is `e^{−πiτ}` with `Im τ < 0`. -/
lemma n73b_R_surj {R : ℂ} (hR0 : R ≠ 0) (hR : ‖R‖ < 1) : ∃ τ : ℂ, τ.im < 0 ∧ n27_R τ = R := by
  refine ⟨I * Complex.log R / π, ?_, ?_⟩
  · have hpi : (0 : ℝ) < π := Real.pi_pos
    have h : (I * Complex.log R / π).im = Real.log ‖R‖ / π := by
      simp [Complex.div_ofReal_im, Complex.log_re]
    rw [h]
    exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.2 hR0) hR) hpi
  · rw [n27_R]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have : -(π * I * (I * Complex.log R / π)) = Complex.log R := by
      field_simp; rw [I_sq]; ring
    rw [this, Complex.exp_log hR0]

lemma n73b_log_pos {R : ℂ} (hR0 : R ≠ 0) (hR : ‖R‖ < 1) : 0 < Real.log (1 / ‖R‖) :=
  Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hR0, hR⟩)

lemma n73b_exp_mono {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    Real.exp (a / ε) ≤ Real.exp (b / ε) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right hab hε.le)

/-- `|W(R)| ≤ 6e^{(2+π²/12)/ε}`. -/
lemma n73b_W_bound {R : ℂ} (hR0 : R ≠ 0) (hR : ‖R‖ < 1) :
    ‖n18_W R‖ ≤ 6 * Real.exp ((2 + π ^ 2 / 12) / Real.log (1 / ‖R‖)) := by
  obtain ⟨h1, h2⟩ := n60_lemmaP27 hR0 hR
  have hε := n73b_log_pos hR0 hR
  set ε := Real.log (1 / ‖R‖)
  have h4 := n65a_inv_one_sub_sq_le (norm_pos_iff.2 hR0) hR
  have hz : (1 - ‖R‖) ^ (-2 : ℤ) = 1 / (1 - ‖R‖) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  rw [hz] at h2
  have e1 : Real.exp (1 / ε) * Real.exp ((1 + π ^ 2 / 12) / ε) =
      Real.exp ((2 + π ^ 2 / 12) / ε) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (2 / ε) ≤ Real.exp ((2 + π ^ 2 / 12) / ε) :=
    n73b_exp_mono (by nlinarith [Real.pi_pos]) hε
  have hp := Real.exp_pos ((1 + π ^ 2 / 12) / ε)
  have h5 : ‖qPochhammerInf (-R) (R ^ 2) * n14_frakm (-R)‖ ≤
      5 * Real.exp ((2 + π ^ 2 / 12) / ε) := by
    refine h2.trans ?_
    calc 5 / 4 * (1 / (1 - ‖R‖) ^ 2) * Real.exp ((1 + π ^ 2 / 12) / ε) ≤
        5 / 4 * (4 * Real.exp (1 / ε)) * Real.exp ((1 + π ^ 2 / 12) / ε) := by gcongr
      _ = _ := by rw [← e1]; ring
  rw [n18_W]
  refine (norm_add_le _ _).trans ?_
  linarith

lemma n73b_kappa_lt : 2 + π ^ 2 / 12 < 5 * π ^ 2 / 12 := by
  nlinarith [Real.pi_gt_three]

/-- (b) of Theorem 54 in the variable `R`. -/
theorem n73b_T54_b {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C κ : ℝ} (hκ : κ ≤ 5 * π ^ 2 / 12)
    (hb : ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 →
      ‖E (weberZR R) * n18_sh R‖ ≤ C * Real.exp (κ / Real.log (1 / ‖R‖))) : E = 0 := by
  have hb' : ∀ u : ℂ, 0 < u.im → Real.exp (π * (-1 / 6 : ℝ) * u.im) *
      ‖E (weberZ u) * n65a_y (-1 / 6) 1 u‖ ≤ C * Real.exp (κ / (π * u.im)) := by
    intro u hu
    have hR0 : cexp (π * I * u) ≠ 0 := Complex.exp_ne_zero _
    have hR := n73b_norm_cexp hu
    have hnR : ‖cexp (π * I * u)‖ = Real.exp (-(π * u.im)) := by
      rw [Complex.norm_exp]; congr 1; simp
    have hε : Real.log (1 / ‖cexp (π * I * u)‖) = π * u.im := by
      rw [hnR, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hn6 : ‖cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * u)‖ = Real.exp (π * u.im / 6) := by
      rw [Complex.norm_exp]; congr 1; simp; ring
    have h := hb _ hR0 hR
    rw [hε] at h
    rw [n73b_y_eq hu, (n65a_lemmaP25).2.2.2.1, norm_mul, norm_mul, hn6]
    rw [norm_mul] at h
    have e : Real.exp (π * (-1 / 6 : ℝ) * u.im) * Real.exp (π * u.im / 6) = 1 := by
      rw [← Real.exp_add, show π * (-1 / 6 : ℝ) * u.im + π * u.im / 6 = 0 by ring,
        Real.exp_zero]
    calc Real.exp (π * (-1 / 6 : ℝ) * u.im) * (‖E (weberZR (cexp (π * I * u)))‖ *
          (Real.exp (π * u.im / 6) * ‖n18_sh (cexp (π * I * u))‖)) =
        (Real.exp (π * (-1 / 6 : ℝ) * u.im) * Real.exp (π * u.im / 6)) *
          (‖E (weberZR (cexp (π * I * u)))‖ * ‖n18_sh (cexp (π * I * u))‖) := by ring
      _ ≤ _ := by rw [e, one_mul]; exact h
  refine (n65a_theorem55_d (-1 / 6) 1 hE hb').2 ?_
  have : π ^ 2 * (((1 : ℕ) : ℝ) - 1 / 4 + 2 * (-1 / 6 : ℝ)) = 5 * π ^ 2 / 12 := by
    push_cast; ring
  rw [this]; exact hκ

/-- **Theorem 54** (v67). With `ϱ = |R|`, `ε = log(1/ϱ)`:
(a) `|W(R)| ≤ e^{2/ε} + (5/4)(1 − ϱ)^{−2}e^{(1+π²/12)/ε}` for `0 < |R| < 1`;
(b) if `E` is entire and `|E(Z)·s^h(R)| ≤ C·e^{κ/ε}` for all `0 < |R| < 1` with `κ ≤ 5π²/12`,
then `E = 0`;
(c) a function `W₁` holomorphic in `|R| < 1` makes `½𝔱V₋ + ½W₁V₊` a solution of the continued
law with `|W₁(R)| ≤ C·e^{κ/ε}` for some `C` and some `κ < 5π²/12` if and only if `W₁ = W` (on
`0 < |R| < 1`).

Scope: notation as in `n73b_theorem53` (below the axis, `R = e^{−πiτ}`, `Im τ < 0`; `W`, `s^h`,
`Z` are `n18_W`, `n18_sh`, `weberZR`; the continued law for `n73b_G1 W₁`). The bounds are for
`R ≠ 0` (`ε = ∞` at `R = 0`). (b) is proved for `κ ≤ 5π²/12`, slightly more than the text's
`κ < 5π²/12`. In (c) the converse direction is included: `W` itself solves the law and satisfies
the bound with `κ = 2 + π²/12` (`n73b_W_bound`). The text's Remarks are not included.
[formalises: v67 Theorem 54] -/
theorem n73b_theorem54 :
    (∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → ‖n18_W R‖ ≤ Real.exp (2 / Real.log (1 / ‖R‖)) +
      5 / 4 * (1 - ‖R‖) ^ (-2 : ℤ) * Real.exp ((1 + π ^ 2 / 12) / Real.log (1 / ‖R‖))) ∧
    (∀ E : ℂ → ℂ, Differentiable ℂ E → ∀ C κ : ℝ, κ ≤ 5 * π ^ 2 / 12 →
      (∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 →
        ‖E (weberZR R) * n18_sh R‖ ≤ C * Real.exp (κ / Real.log (1 / ‖R‖))) → E = 0) ∧
    (∀ W₁ : ℂ → ℂ, DifferentiableOn ℂ W₁ (ball 0 1) →
      (((∀ τ : ℂ, τ.im < 0 → n73b_G1 W₁ τ = n27_N τ + n27_M τ (n73b_G1 W₁ (-1 / τ))) ∧
        ∃ C κ : ℝ, κ < 5 * π ^ 2 / 12 ∧ ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 →
          ‖W₁ R‖ ≤ C * Real.exp (κ / Real.log (1 / ‖R‖))) ↔
      ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R)) := by
  refine ⟨fun R hR0 hR ↦ ?_, fun E hE C κ hκ hb ↦ n73b_T54_b hE hκ hb, fun W₁ hW ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := n60_lemmaP27 hR0 hR
    rw [n18_W]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  constructor
  · rintro ⟨hlaw, C, κ, hκ, hb⟩
    obtain ⟨E, hE, hWE⟩ := (n73b_theorem53 W₁ hW).1 hlaw
    have hWE' : ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R + E (weberZR R) * n18_sh R := by
      intro R hR0 hR
      obtain ⟨τ, hτ, rfl⟩ := n73b_R_surj hR0 hR
      exact hWE τ hτ
    set κ' := max κ (2 + π ^ 2 / 12)
    have hκ' : κ' ≤ 5 * π ^ 2 / 12 := max_le hκ.le n73b_kappa_lt.le
    have hE0 : E = 0 := by
      refine n73b_T54_b hE hκ' (C := max C 0 + 6) fun R hR0 hR ↦ ?_
      have hε := n73b_log_pos hR0 hR
      have h1 := hb R hR0 hR
      have h2 := n73b_W_bound hR0 hR
      have e1 := n73b_exp_mono (le_max_left κ (2 + π ^ 2 / 12)) hε
      have e2 := n73b_exp_mono (le_max_right κ (2 + π ^ 2 / 12)) hε
      have hp := Real.exp_pos (κ / Real.log (1 / ‖R‖))
      have hd : E (weberZR R) * n18_sh R = W₁ R - n18_W R := by rw [hWE' R hR0 hR]; ring
      rw [hd]
      refine (norm_sub_le _ _).trans ?_
      have h3 : C * Real.exp (κ / Real.log (1 / ‖R‖)) ≤
          max C 0 * Real.exp (κ' / Real.log (1 / ‖R‖)) :=
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hp.le).trans
          (mul_le_mul_of_nonneg_left e1 (le_max_right C 0))
      nlinarith
    intro R hR0 hR
    rw [hWE' R hR0 hR, hE0]; simp
  · intro h
    refine ⟨(n73b_theorem53 W₁ hW).2 ⟨0, differentiable_const 0, fun τ hτ ↦ ?_⟩,
      6, 2 + π ^ 2 / 12, n73b_kappa_lt, fun R hR0 hR ↦ ?_⟩
    · rw [h _ (n27_g_R_ne τ) (n27_g_norm_R hτ)]; simp
    · rw [h R hR0 hR]; exact n73b_W_bound hR0 hR

end MockTheta.N73
