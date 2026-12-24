module

public import MockTheta.N73GLemma2
import Mathlib.Tactic

/-!
# v15 Lemma 2′, left form on the left half of the whole sector of Theorem 2

Notation of `MockTheta.N73GLemma2`. The left half of the contour is `w = −ρe^{iα}`,
`α = arg x/2 − 10°` (`N49.n49_wL`).

* `n73g_re_div_x`: `Re(w/x) ≤ 0` on the left half, for `−120° ≤ arg x ≤ 100°`;
* `n73g_left_hyp`: on the sector `n73g_Sec ε` the left-half paths satisfy the hypotheses of
  Lemma 1′ with the uniform `η_ε` (`n73g_eta ε`);
* `n73g_dual_ne`: the dual product of `D` does not vanish there (`|p₁w′| < 1`);
* `n73g_lemma2_left`: **Lemma 2′, left form (2.1′), on the left half**, uniformly on the sector
  (the wedge of `N69.n69_a_lemma2` extended to `|arg t + 90°| ≥ ε`).
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N73

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N62 MockTheta.N66 MockTheta.N67 MockTheta.N69

/-- `Re(v/x) ≤ 0` for `v = −ρe^{iα}`, `α = arg x/2 − 10°`, when `−120° ≤ arg x ≤ 100°`. -/
lemma n73g_re_div_x {x : ℂ} (hx0 : x ≠ 0) (h1 : -(2 * π / 3) ≤ arg x) (h2 : arg x ≤ 5 * π / 9)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : (n49_wL ρ (arg x / 2 - π / 18) / x).re ≤ 0 := by
  have hn := norm_pos_iff.2 hx0
  have hxe := Complex.norm_mul_exp_arg_mul_I x
  have hpi := Real.pi_pos
  set θ := arg x with hθ
  set r := ‖x‖ with hr
  have e : n49_wL ρ (θ / 2 - π / 18) / x =
      ((-(ρ / r) : ℝ) : ℂ) * cexp (((-(θ / 2 + π / 18)) : ℝ) * I) := by
    rw [n49_wL, div_eq_iff hx0]
    conv_rhs => rw [← hxe]
    have hn' : (r : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    rw [show -(ρ / (r : ℂ)) * cexp (-(↑θ / 2 + ↑π / 18) * I) * (↑r * cexp (↑θ * I))
        = -(ρ : ℂ) * (cexp (-(↑θ / 2 + ↑π / 18) * I) * cexp (↑θ * I)) by
      field_simp, ← Complex.exp_add]
    congr 2; ring
  have hc : 1 / 2 ≤ Real.cos (θ / 2 + π / 18) := by
    have h : |θ / 2 + π / 18| ≤ π / 3 := by rw [abs_le]; constructor <;> linarith
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  rw [e, Complex.exp_mul_I]
  simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, zero_mul, sub_zero]
  rw [← ofReal_cos, ← ofReal_sin]
  simp only [ofReal_re, ofReal_im, mul_zero, mul_one, sub_zero, Real.cos_neg]
  have : 0 ≤ ρ / ‖x‖ := div_nonneg hρ hn.le
  nlinarith

/-- On the sector the left-half paths satisfy the hypotheses of Lemma 1′ with `η_ε`. -/
lemma n73g_left_hyp {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ n73g_Sec ε) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n69_a_hyp (n73g_eta ε) (n69_a_t1 (n62_s_t x)) (n49_wL ρ (arg x / 2 - π / 18)) := by
  have hx0 := hx.1
  have hs := n73g_sin_pos hε
  have hn := norm_pos_iff.2 hx0
  have him := n73g_Sec_im hε hx
  have hi : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him; exact absurd him (not_le.2 (by positivity))
  have hre : (n62_s_t x).re ≠ 0 := by rw [n66_t_re]; have := Real.pi_pos; positivity
  have ht := n69_a_t1_re hre
  have hc := n73g_Sec_cos_alpha hx
  have hα : 0 < Real.cos (arg x / 2 - π / 18) := by linarith
  have hP := n69_a_path hρ hα ht
  have hle : n73g_eta ε ≤ π * min (Real.cos (arg x / 2 - π / 18))
      ((n69_a_t1 (n62_s_t x)).re / ‖n69_a_t1 (n62_s_t x)‖) := by
    rw [← n69_a_cos_t1 hre]; exact n73g_eta_le hε hx
  have hη := n73g_eta_pos hε
  intro y hy
  obtain ⟨hd, -⟩ := hP y hy
  refine ⟨fun m ↦ hle.trans (hd m), ?_⟩
  have hcone := n69_a_cone hρ hy hα ht
  have : 0 ≤ min (Real.cos (arg x / 2 - π / 18))
      ((n69_a_t1 (n62_s_t x)).re / ‖n69_a_t1 (n62_s_t x)‖) *
      ‖-(ρ : ℂ) * cexp ((arg x / 2 - π / 18 : ℝ) * I) - n69_a_t1 (n62_s_t x) * y‖ := by
    have h0 : 0 ≤ (n69_a_t1 (n62_s_t x)).re / ‖n69_a_t1 (n62_s_t x)‖ :=
      div_nonneg ht.le (norm_nonneg _)
    have := le_min hα.le h0
    positivity
  simp only [n49_wL]
  linarith

/-- For `Im x < 0` the dual product `(−p₁w′; p₁²)_∞` on the left half does not vanish. -/
lemma n73g_dual_ne {x : ℂ} (hx0 : x ≠ 0) (hi : x.im < 0) {v : ℂ} (hv : (v / x).re ≤ 0) :
    qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x)) ≠ 0 := by
  have hN : 0 < Complex.normSq x := Complex.normSq_pos.2 hx0
  have hpi := Real.pi_pos
  have hre1 : (π * I / x).re = π * x.im / Complex.normSq x := by
    rw [div_re]; simp
  have hre2 : (2 * π * I / x).re = 2 * π * x.im / Complex.normSq x := by
    rw [div_re]; simp
  have hneg1 : π * x.im / Complex.normSq x < 0 := div_neg_of_neg_of_pos (by nlinarith) hN
  have hneg2 : 2 * π * x.im / Complex.normSq x < 0 := div_neg_of_neg_of_pos (by nlinarith) hN
  have hq : ‖cexp (2 * π * I / x)‖ < 1 := by
    rw [Complex.norm_exp, hre2]; exact Real.exp_lt_one_iff.2 hneg2
  have ha : ‖-cexp (π * I / x) * cexp (v / x)‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, hre1]
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have : ‖-cexp (π * I / x) * cexp (v / x) * cexp (2 * π * I / x) ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc _ ≤ ‖-cexp (π * I / x) * cexp (v / x)‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ < 1 := by rw [mul_one]; exact ha
  rw [h, norm_one] at this
  exact lt_irrefl _ this

/-- **v15 Lemma 2′, left form (2.1′), on the left half of the sector of Theorem 2.** For `ε > 0`
and `K ≥ 1` there is `C` such that for all `x ∈ n73g_Sec ε` and `w = −ρe^{iα}` (`ρ ≥ 0`,
`α = arg x/2 − 10°`):
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/24 − S + E}·D`,
`S = Σ_{k=2}^{K} B_k(½)(−t)^{k−1}Li_{2−k}(−e^w)/k!`, `|E| ≤ C|t|^K`, `D = (−p₁w′; p₁²)_∞^{±1}`.

Scope: the sector is `n73g_Sec ε` (`|t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`, `|arg t + 90°| ≥ ε`,
`δ = 10°`), the constant of Lemma 1′ is taken for the uniform `η_ε` of `n73g_lemma2_disc`;
`G = n73g_G` (principal `Li₂`), the sum is `n69_a_S K t w` (with the vanishing term `k = 1`);
`D = n73g_D x w`, which for `Im x < 0` is the inverse of a non-vanishing product
(`n73g_dual_ne`). The right form is not formalised here.

[formalises: v15 Lemma 2′ (left form on the left half, sector of Theorem 2)] -/
theorem n73g_lemma2_left {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(n49_wL ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n73g_G (n49_wL ρ (arg x / 2 - π / 18)) / n62_s_t x -
            ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) (n49_wL ρ (arg x / 2 - π / 18)) + E) *
            n73g_D x (n49_wL ρ (arg x / 2 - π / 18)) := by
  have hη := n73g_eta_pos hε
  obtain ⟨C, hC, hcore⟩ := n73g_core hK hη
  have hs := n73g_sin_pos hε
  refine ⟨C * (1 / Real.sin (n73g_e1 ε) + 1), by positivity, fun x hx ρ hρ ↦ ?_⟩
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have him := n73g_Sec_im hε hx
  have hi : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him; exact absurd him (not_le.2 (by positivity))
  have hyp := n73g_left_hyp hε hx hρ
  have hNd : x.im < 0 → qPochhammerInf (-cexp (π * I / x) *
      cexp (n49_wL ρ (arg x / 2 - π / 18) / x)) (cexp (2 * π * I / x)) ≠ 0 := fun hneg ↦
    n73g_dual_ne hx0 hneg (n73g_re_div_x hx0 hx.2.2.1 hx.2.2.2.1 hρ)
  obtain ⟨E, hE, heq⟩ := hcore x hi _ hyp hNd
  refine ⟨E, hE.trans ?_, heq⟩
  have hdiv : ‖n62_s_t x‖ ^ K / (|x.im| / ‖x‖) ≤ ‖n62_s_t x‖ ^ K * (1 / Real.sin (n73g_e1 ε)) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_div, div_le_iff₀ (abs_pos.2 hi), one_div, inv_mul_eq_div, le_div_iff₀ hs]
    linarith
  calc C * (‖n62_s_t x‖ ^ K / (|x.im| / ‖x‖) + ‖n62_s_t x‖ ^ K)
      ≤ C * (‖n62_s_t x‖ ^ K * (1 / Real.sin (n73g_e1 ε)) + ‖n62_s_t x‖ ^ K) := by gcongr
    _ = _ := by ring

end MockTheta.N73

end
