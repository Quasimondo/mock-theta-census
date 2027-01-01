module

public import MockTheta.N73GLemma2R
import Mathlib.Tactic

/-!
# v15 Lemma 2′ without the non-vanishing hypothesis

Notation of `MockTheta.N73GLemma2` and `MockTheta.N73GLemma2R`.

* `n73g_dual_ne_gen`: the dual product `(−e^{πi/x}e^{v/x}; e^{2πi/x})_∞` (`Im x < 0`) does not
  vanish when `Re(πi/x) + Re(v/x) < 0`;
* `n73g_dual_ne_disc`: this holds on the sector for `|w| ≤ η_ε/4`, because
  `|Im x|/|x| ≥ sin min(ε, 60°)` there;
* `n73g_lemma2_disc_full`: the left form near `0` without the hypothesis;
* `n73g_lemma2_whole`: **v15 Lemma 2′** on the sector of Theorem 2.
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N73

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N62 MockTheta.N66 MockTheta.N67 MockTheta.N69

/-- For `Im x < 0` the dual product `(−e^{πi/x}e^{v/x}; e^{2πi/x})_∞` does not vanish when
`Re(πi/x) + Re(v/x) < 0`. -/
lemma n73g_dual_ne_gen {x : ℂ} (hx0 : x ≠ 0) (hi : x.im < 0) {v : ℂ}
    (hv : (π * I / x).re + (v / x).re < 0) :
    qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x)) ≠ 0 := by
  have hN : 0 < Complex.normSq x := Complex.normSq_pos.2 hx0
  have hpi := Real.pi_pos
  have hre2 : (2 * π * I / x).re = 2 * π * x.im / Complex.normSq x := by
    rw [div_re]; simp
  have hneg2 : 2 * π * x.im / Complex.normSq x < 0 := div_neg_of_neg_of_pos (by nlinarith) hN
  have hq : ‖cexp (2 * π * I / x)‖ < 1 := by
    rw [Complex.norm_exp, hre2]; exact Real.exp_lt_one_iff.2 hneg2
  have ha : ‖-cexp (π * I / x) * cexp (v / x)‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    exact Real.exp_lt_one_iff.2 hv
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have : ‖-cexp (π * I / x) * cexp (v / x) * cexp (2 * π * I / x) ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc _ ≤ ‖-cexp (π * I / x) * cexp (v / x)‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ < 1 := by rw [mul_one]; exact ha
  rw [h, norm_one] at this
  exact lt_irrefl _ this

/-- On the sector, for `Im x < 0` and `|w| ≤ η_ε/4`, the dual product of `D` does not vanish. -/
lemma n73g_dual_ne_disc {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ n73g_Sec ε) (hi : x.im < 0)
    {w : ℂ} (hw : ‖w‖ ≤ n73g_eta ε / 4) :
    qPochhammerInf (-cexp (π * I / x) * cexp (w / x)) (cexp (2 * π * I / x)) ≠ 0 := by
  have hx0 := hx.1
  refine n73g_dual_ne_gen hx0 hi ?_
  have hn := norm_pos_iff.2 hx0
  have hs := n73g_sin_pos hε
  have him := n73g_Sec_im hε hx
  rw [abs_of_neg hi] at him
  have hpi := Real.pi_pos
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have hre1 : (π * I / x).re = π * x.im / ‖x‖ ^ 2 := by
    rw [div_re, hns]; simp
  have hre2 : (w / x).re ≤ ‖w‖ / ‖x‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div]
  have heta : n73g_eta ε ≤ π * Real.sin (n73g_e1 ε) := by
    unfold n73g_eta; gcongr; exact min_le_right _ _
  have h1 : π * x.im / ‖x‖ ^ 2 ≤ -(π * Real.sin (n73g_e1 ε)) / ‖x‖ := by
    rw [div_le_div_iff₀ (by positivity) hn]
    have := mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ π * ‖x‖)
    nlinarith
  have h2 : ‖w‖ / ‖x‖ ≤ (π * Real.sin (n73g_e1 ε) / 4) / ‖x‖ := by
    gcongr; linarith
  have h3 : -(π * Real.sin (n73g_e1 ε)) / ‖x‖ + (π * Real.sin (n73g_e1 ε) / 4) / ‖x‖ < 0 := by
    rw [← add_div]; exact div_neg_of_neg_of_pos (by nlinarith) hn
  rw [hre1]; linarith

/-- **v15 Lemma 2′, left form near `0`**, without hypotheses: for `ε > 0`, `K ≥ 1` there is `C`
such that for `x ∈ n73g_Sec ε` and `|w| ≤ η_ε/4`:
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/24 − S_K(t, w) + E}·D`, `|E| ≤ C|t|^K`. -/
theorem n73g_lemma2_disc_full {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ w : ℂ, ‖w‖ ≤ n73g_eta ε / 4 →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x)) =
          cexp (n73g_G w / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) w + E) * n73g_D x w := by
  obtain ⟨C, hC, h⟩ := n73g_lemma2_disc hε hK
  exact ⟨C, hC, fun x hx w hw ↦ h x hx w hw fun hi ↦ n73g_dual_ne_disc hε hx hi hw⟩

/-- **v15 Lemma 2′ (two forms).** On the sector of Theorem 2 (`ε > 0`, `K ≥ 1`):
(1) the left form (2.1′) for `|w| ≤ η_ε/4` (`n73g_lemma2_disc_full`); (2) the left form on the
left half (`n73g_lemma2_left`); (3) the right form on the right half, exactly with the error of
the left form at `−w` (`n73g_lemma2_right_exact`), and (4) with `O(1)` (`n73g_lemma2_right`).

Scope: the sector is `n73g_Sec ε` (`|t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`, `|arg t + 90°| ≥ ε`,
contour `δ = 10°`), `η` is the uniform `η_ε`; the left `G` is `n73g_G` (principal `Li₂`), the
right `G` is `n49_GR`, related by `G(w) + G(−w) = −3w²/2` (`n73g_GR_reflect`).
[formalises: v15 Lemma 2′] -/
theorem n73g_lemma2_whole {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ w : ℂ, ‖w‖ ≤ n73g_eta ε / 4 →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x)) =
          cexp (n73g_G w / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) w + E) * n73g_D x w) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(n49_wL ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n73g_G (n49_wL ρ (arg x / 2 - π / 18)) / n62_s_t x -
            ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) (n49_wL ρ (arg x / 2 - π / 18)) + E) *
            n73g_D x (n49_wL ρ (arg x / 2 - π / 18))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x -
            ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 12 +
            n69_a_S K (n62_s_t x) (-n49_wR ρ (arg x / 2 - π / 18)) - E) *
            (n73g_D x (-n49_wR ρ (arg x / 2 - π / 18)))⁻¹) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ ρ : ℝ, 0 ≤ ρ →
      ∃ R : ℂ, ‖R‖ ≤ C ∧
        n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
            n34_e_iPhi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
          cexp (n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x + R) *
            (n73g_D x (-n49_wR ρ (arg x / 2 - π / 18)))⁻¹) :=
  ⟨n73g_lemma2_disc_full hε hK, n73g_lemma2_left hε hK, n73g_lemma2_right_exact hε hK,
    n73g_lemma2_right hε⟩

end MockTheta.N73

end
