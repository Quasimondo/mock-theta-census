module

public import MockTheta.N67AProp2
public import MockTheta.N66CBound
import Mathlib.Tactic

/-!
# v15 Lemma 3′ by the product formulas on the wedge `60° ≤ |arg x|`, `−120° ≤ arg x ≤ 100°`

Notation of `MockTheta.N67APsi`: `x = b²`, `t = −2πix`, `1/Φ_b = n34_e_iPhi x` (product formulas,
`Im x ≠ 0`), `β = arg x/2`, `δ = 10°`, `α = β − δ`, `γ = β + δ`. The wedge `n67_a_W` is
`0 < |x| ≤ 1/(200π)`, `|x| ≤ 2|Im x|`, `−120° ≤ arg x ≤ 100°` (so `|q| ≠ 1`); with the cone
`|arg x| ≤ 60°` of v16 §4 it covers the text's sector `−210° ≤ arg t ≤ 10°`, including the
parts `Re x ≤ 0` (`arg t ∈ [−210°, −180°] ∪ [0°, 10°]`) and the thin wedges `Re x > 0`,
`Re(1/x) ≤ ½` next to the imaginary `x`-axis that `N66.n66_S` leaves out.

This is `MockTheta.N66BWedge` and `MockTheta.N66CBound` with `1/Φ_b` taken from the product
formulas directly (no Faddeev integral, so no `Re x > 0`) and with the cone constant `3/10` of
Lemma 1′ in place of `½` (here `|α|` reaches `70°`, `cos 70° > 3/10`).

* `n67_a_Psi_form`: on the half line `v = −ρe^{iα}`, `(1/Φ_b)(v/(2πb)) = e^{Li₂(−e^v)/t + E}·D`
  with `|E| ≤ 2/c_{3/10}`, `e^{−2} ≤ |D| ≤ e²` (v15 Lemma 1′ on the path of Lemma A, and the
  dual product);
* `n67_a_left`, `n67_a_right`: `|C₀·e^{−w²/(2t)}·(1/Φ_b)(w/(2πb))| ≤ K·e^{Re(G(w)/t)}` on the two
  halves (the right half by the inversion relation `N39.n39_inversion`);
* `n67_a_bound_W`: **the uniform bound** `|H(r·e^{−iγ})| ≤ C_W·e^{−0.185|r|}` on the wedge.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N49
  MockTheta.N54 MockTheta.N62 MockTheta.N66 MockTheta.V189

/-- The wedge `0 < |x| ≤ 1/(200π)`, `|x| ≤ 2|Im x|`, `−120° ≤ arg x ≤ 100°`. -/
def n67_a_W : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ 1 / (200 * π) ∧ ‖x‖ ≤ 2 * |x.im| ∧ -(2 * π / 3) ≤ arg x ∧
    arg x ≤ 5 * π / 9}

/-- The error bound `2/c_{3/10}` of the `q`-products on the wedge. -/
def n67_a_B0 : ℝ := 2 / n66_c (3 / 10)

/-- The constant `e^{7 + 3B₀}` of the bounds on the two halves. -/
def n67_a_K : ℝ := Real.exp (7 + 3 * n67_a_B0)

lemma n67_a_B0_nonneg : 0 ≤ n67_a_B0 := div_nonneg (by norm_num) (n66_c_pos (by norm_num)).le

variable {x : ℂ}

lemma n67_a_W_im {x : ℂ} (hx : x ∈ n67_a_W) : x.im ≠ 0 := fun h ↦ by
  have := hx.2.2.1; rw [h, abs_zero, mul_zero] at this
  exact hx.1 (norm_le_zero_iff.1 this)

lemma n67_a_W_small {x : ℂ} (hx : x ∈ n67_a_W) : ‖x‖ ≤ 1 / 400 := by
  have := hx.2.1
  have hpi := Real.pi_gt_three
  refine this.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma n67_a_W_t_le {x : ℂ} (hx : x ∈ n67_a_W) : ‖n62_s_t x‖ ≤ 1 / 100 := by
  rw [n62_s_norm_t]
  have hpi := Real.pi_pos
  calc 2 * π * ‖x‖ ≤ 2 * π * (1 / (200 * π)) := by gcongr; exact hx.2.1
    _ = 1 / 100 := by field_simp; ring

lemma n67_a_W_beta {x : ℂ} (hx : x ∈ n67_a_W) : -(π / 3) ≤ arg x / 2 ∧ arg x / 2 ≤ 5 * π / 18 :=
  ⟨by linarith [hx.2.2.2.1], by linarith [hx.2.2.2.2]⟩

/-- The wedge satisfies the standing hypotheses of Proposition 2 with `δ = 10°`. -/
lemma n67_a_W_adm {x : ℂ} (hx : x ∈ n67_a_W) : n67_a_adm x (π / 18) ∧ ‖n62_s_t x‖ ≤ 1 / 100 := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := n67_a_W_beta hx
  have hab : |arg x / 2| ≤ π / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨n67_a_W_im hx, (n67_a_W_small hx).trans (by norm_num), by positivity, by linarith,
    abs_le.2 ⟨by linarith, by linarith⟩⟩, n67_a_W_t_le hx⟩

lemma n67_a_W_cos_alpha {x : ℂ} (hx : x ∈ n67_a_W) : 3 / 10 ≤ Real.cos (arg x / 2 - π / 18) := by
  obtain ⟨h1, h2⟩ := n67_a_W_beta hx
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hc := MockTheta.N43.n43_pi_cos70
  have h : |arg x / 2 - π / 18| ≤ 7 * π / 18 := by rw [abs_le]; constructor <;> linarith
  have : Real.cos (7 * π / 18) ≤ Real.cos (arg x / 2 - π / 18) := by
    rw [← Real.cos_abs (arg x / 2 - π / 18)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  nlinarith

lemma n67_a_W_cos_gam {x : ℂ} (hx : x ∈ n67_a_W) : 1 / 2 ≤ Real.cos (arg x / 2 + π / 18) := by
  obtain ⟨h1, h2⟩ := n67_a_W_beta hx
  have hpi := Real.pi_pos
  have h : |arg x / 2 + π / 18| ≤ π / 3 := by rw [abs_le]; constructor <;> linarith
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h

/-- The cone condition on the wedge, for `t₁ = ±t` with `Re t₁ > 0`. -/
lemma n67_a_W_cone {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) {t₁ : ℂ} (ht : 0 < t₁.re)
    (ht2 : ‖t₁‖ ≤ 2 * t₁.re) :
    n66_cone (3 / 10) t₁ (n49_wL ρ (arg x / 2 - π / 18)) := by
  have hc := n67_a_W_cos_alpha hx
  have h := n66_lemmaA hρ (by linarith) ht
  refine n66_cone_mono h (le_min hc ?_)
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  rw [le_div_iff₀ ht0]; linarith

/-- `Re(v/x) ≤ 0` for `v = −ρe^{iα}`. -/
lemma n67_a_re_div_x {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (n49_wL ρ (arg x / 2 - π / 18) / x).re ≤ 0 := by
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have hxe := Complex.norm_mul_exp_arg_mul_I x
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
  rw [e, Complex.exp_mul_I]
  have hc := n67_a_W_cos_gam hx
  simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, zero_mul, sub_zero]
  rw [← ofReal_cos, ← ofReal_sin]
  simp only [ofReal_re, ofReal_im, mul_zero, mul_one, sub_zero, Real.cos_neg]
  have : 0 ≤ ρ / ‖x‖ := div_nonneg hρ hn.le
  nlinarith

/-! ### The dual products -/

lemma n67_a_dual_nome_le {x : ℂ} (hx : x ∈ n67_a_W) :
    Real.exp (-(π * |x.im| / Complex.normSq x)) ≤ 1 / 2 := by
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have h1 : 1 ≤ π * |x.im| / Complex.normSq x := by
    rw [hns, le_div_iff₀ (by positivity)]
    have h2 := hx.2.2.1
    have h3 := n67_a_W_small hx
    have hpi := Real.pi_gt_three
    nlinarith
  calc Real.exp (-(π * |x.im| / Complex.normSq x)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith

/-- **The dual product** for `Im x > 0`: `e^{−2} ≤ |(−Q̃^{1/2}e^{v/x}; Q̃)_∞| ≤ e` when
`Re(v/x) ≤ 0`, `Q̃ = e^{−2πi/x}`. -/
lemma n67_a_dual_upper {x : ℂ} (hx : x ∈ n67_a_W) (hi : 0 < x.im) {v : ℂ} (hv : (v / x).re ≤ 0) :
    Real.exp (-2) ≤
      ‖qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x)))‖ ∧
    ‖qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x)))‖ ≤
      Real.exp 1 := by
  have hd := n67_a_dual_nome_le hx
  rw [abs_of_pos hi] at hd
  have hns := Complex.normSq_pos.2 hx.1
  have ha : ‖-cexp (-(π * I / x)) * cexp (v / x)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_neg, show -(π * I / x) = ((-π : ℝ) : ℂ) * I / x by push_cast; ring,
      n66_norm_exp_I_div, Complex.norm_exp]
    have : Real.exp (v / x).re ≤ 1 := Real.exp_le_one_iff.2 hv
    have e : -π * x.im / Complex.normSq x = -(π * x.im / Complex.normSq x) := by ring
    rw [e]
    nlinarith [Real.exp_pos (-(π * x.im / Complex.normSq x)), Real.exp_pos (v / x).re]
  have hq : ‖cexp (-(2 * π * I / x))‖ ≤ 1 / 2 := by
    rw [show -(2 * π * I / x) = ((-(2 * π)) : ℝ) * I / x by push_cast; ring, n66_norm_exp_I_div]
    refine le_trans (Real.exp_le_exp.2 ?_) hd
    rw [show -(2 * π) * x.im / Complex.normSq x = -(2 * (π * x.im / Complex.normSq x)) by ring]
    have : 0 ≤ π * x.im / Complex.normSq x := by have := Real.pi_pos; positivity
    linarith
  constructor
  · have := norm_qPochhammerInf_ge_exp_of_le ha (by norm_num) hq (by norm_num)
    norm_num at this ⊢; exact this
  · have := norm_qPochhammerInf_le_exp_of_le ha hq (by norm_num)
    norm_num at this ⊢; exact this

/-- **The dual product** for `Im x < 0`: `e^{−2} ≤ |(−e^{πi/x}e^{v/x}; e^{2πi/x})_∞| ≤ e` when
`Re(v/x) ≤ 0`. -/
lemma n67_a_dual_lower {x : ℂ} (hx : x ∈ n67_a_W) (hi : x.im < 0) {v : ℂ} (hv : (v / x).re ≤ 0) :
    Real.exp (-2) ≤ ‖qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x))‖ ∧
    ‖qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x))‖ ≤
      Real.exp 1 := by
  have hd := n67_a_dual_nome_le hx
  rw [abs_of_neg hi] at hd
  have ha : ‖-cexp (π * I / x) * cexp (v / x)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_neg, show π * I / x = ((π : ℝ) : ℂ) * I / x from rfl,
      n66_norm_exp_I_div, Complex.norm_exp]
    have : Real.exp (v / x).re ≤ 1 := Real.exp_le_one_iff.2 hv
    have e : π * x.im / Complex.normSq x = -(π * -x.im / Complex.normSq x) := by ring
    rw [e]
    nlinarith [Real.exp_pos (-(π * -x.im / Complex.normSq x)), Real.exp_pos (v / x).re]
  have hq : ‖cexp (2 * π * I / x)‖ ≤ 1 / 2 := by
    rw [show 2 * π * I / x = ((2 * π) : ℝ) * I / x by push_cast; ring, n66_norm_exp_I_div]
    refine le_trans (Real.exp_le_exp.2 ?_) hd
    rw [show 2 * π * x.im / Complex.normSq x = -(2 * (π * -x.im / Complex.normSq x)) by ring]
    have hns := Complex.normSq_pos.2 hx.1
    have : 0 ≤ π * -x.im / Complex.normSq x := by
      have := Real.pi_pos; exact div_nonneg (by nlinarith) hns.le
    linarith
  constructor
  · have := norm_qPochhammerInf_ge_exp_of_le ha (by norm_num) hq (by norm_num)
    norm_num at this ⊢; exact this
  · have := norm_qPochhammerInf_le_exp_of_le ha hq (by norm_num)
    norm_num at this ⊢; exact this

/-! ### The `q`-products -/

/-- The `q`-product for `Im x > 0` by Lemma 1′:
`(−e^{v − t/2}; e^{−t})_∞ = e^{−Li₂(−e^v)/t + E}`. -/
lemma n67_a_qprod_upper {x : ℂ} (hx : x ∈ n67_a_W) (hi : 0 < x.im) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ E : ℂ, ‖E‖ ≤ n67_a_B0 ∧
      qPochhammerInf (-cexp (n49_wL ρ (arg x / 2 - π / 18) - n62_s_t x / 2))
        (cexp (-n62_s_t x)) =
      cexp (-(Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x) + E) := by
  have hpi := Real.pi_pos
  have hre : 0 < (n62_s_t x).re := by rw [n66_t_re]; positivity
  have hle : (n62_s_t x).re ≤ 1 :=
    (re_le_norm _).trans ((n67_a_W_t_le hx).trans (by norm_num))
  have h2 : ‖n62_s_t x‖ ≤ 2 * (n62_s_t x).re := by
    rw [n62_s_norm_t, n66_t_re]; have := hx.2.2.1; rw [abs_of_pos hi] at this; nlinarith
  obtain ⟨E, hE, -, hq⟩ := n66_lemma1 (μ := 3 / 10) (by norm_num) hre (n67_a_W_cone hx hρ hre h2)
  exact ⟨E, hE.trans (n66_bound_le (by norm_num) hre hle h2), hq⟩

/-- The `q`-product for `Im x < 0` by Lemma 1′ with `t₁ = −t`:
`(−e^{v + t/2}; e^{t})_∞ = e^{Li₂(−e^v)/t + E}`. -/
lemma n67_a_qprod_lower {x : ℂ} (hx : x ∈ n67_a_W) (hi : x.im < 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ E : ℂ, ‖E‖ ≤ n67_a_B0 ∧
      qPochhammerInf (-cexp (n49_wL ρ (arg x / 2 - π / 18) + n62_s_t x / 2))
        (cexp (n62_s_t x)) =
      cexp (Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x + E) := by
  have hpi := Real.pi_pos
  have hre : 0 < (-n62_s_t x).re := by rw [neg_re, n66_t_re]; nlinarith
  have hle : (-n62_s_t x).re ≤ 1 :=
    (re_le_norm _).trans (by rw [norm_neg]; exact (n67_a_W_t_le hx).trans (by norm_num))
  have h2 : ‖-n62_s_t x‖ ≤ 2 * (-n62_s_t x).re := by
    rw [norm_neg, n62_s_norm_t, neg_re, n66_t_re]; have := hx.2.2.1
    rw [abs_of_neg hi] at this; nlinarith
  obtain ⟨E, hE, -, hq⟩ := n66_lemma1 (μ := 3 / 10) (by norm_num) hre (n67_a_W_cone hx hρ hre h2)
  refine ⟨E, hE.trans (n66_bound_le (by norm_num) hre hle h2), ?_⟩
  rw [neg_neg] at hq
  have e1 : n49_wL ρ (arg x / 2 - π / 18) - -n62_s_t x / 2 =
      n49_wL ρ (arg x / 2 - π / 18) + n62_s_t x / 2 := by ring
  have e2 : -(Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / -n62_s_t x) =
      Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x := by rw [div_neg, neg_neg]
  rw [e1, e2] at hq
  exact hq

/-! ### `Ψ` on the half line `v = −ρe^{iα}` -/

lemma n67_a_W_b (hx : x ∈ n67_a_W) : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx.1

lemma n67_a_w_div (hx : x ∈ n67_a_W) (v : ℂ) :
    2 * π * z9_b x * (v / (2 * π * z9_b x)) = v := by
  have hb := n67_a_W_b hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

lemma n67_a_y_div_b (hx : x ∈ n67_a_W) (v : ℂ) :
    2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / x := by
  have hb := n67_a_W_b hx
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx.1
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  calc 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / z9_b x ^ 2 := by field_simp
    _ = v / x := by rw [hb2]

/-- **`Ψ` on the half line** `v = −ρe^{iα}`, `ρ ≥ 0`, on the wedge:
`Ψ(v/(2πb)) = e^{Li₂(−e^v)/t + E}·D` with `|E| ≤ 2/c_{1/2}` and `e^{−2} ≤ |D| ≤ e²`. -/
theorem n67_a_Psi_form {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ E D : ℂ, ‖E‖ ≤ n67_a_B0 ∧ Real.exp (-2) ≤ ‖D‖ ∧ ‖D‖ ≤ Real.exp 2 ∧
      n34_e_iPhi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
        cexp (Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x + E) * D := by
  set v := n49_wL ρ (arg x / 2 - π / 18)
  set y := v / (2 * π * z9_b x)
  have hv := n67_a_re_div_x hx hρ
  have hb := n67_a_W_b hx
  rcases lt_or_gt_of_ne (n67_a_W_im hx) with hi | hi
  · -- `Im x < 0`: `Ψ = 1/Φ_{1/b} = D_{1/x}/N_{1/x}`
    obtain ⟨E, hE, hq⟩ := n67_a_qprod_lower hx hi hρ
    obtain ⟨hd1, hd2⟩ := n67_a_dual_lower hx hi hv
    have hbi : z9_b x⁻¹ = (z9_b x)⁻¹ := n33_b_inv (Or.inr (n67_a_W_im hx))
    have hD : z9_D x⁻¹ y = qPochhammerInf (-cexp (v + n62_s_t x / 2)) (cexp (n62_s_t x)) := by
      unfold z9_D z9_aD z9_Qt
      congr 1
      · rw [hbi, neg_mul, ← Complex.exp_add]
        congr 2
        have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
        rw [n62_s_t]; simp only [y]; field_simp; ring
      · rw [n62_s_t, div_inv_eq_mul]; congr 1; ring
    have hN : z9_N x⁻¹ y = qPochhammerInf (-cexp (π * I / x) * cexp (v / x))
        (cexp (2 * π * I / x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [hbi, show 2 * π * (z9_b x)⁻¹ * y = 2 * π * y / z9_b x by ring, n67_a_y_div_b hx]
        simp only [div_eq_mul_inv]
    set Nd := z9_N x⁻¹ y
    have hNd0 : Nd ≠ 0 := by
      intro h; rw [hN] at h; rw [h, norm_zero] at hd1; linarith [Real.exp_pos (-2)]
    have hpsi := n34_e_iPhi_lower hi (y := y) hNd0
    refine ⟨E, Nd⁻¹, hE, ?_, ?_, ?_⟩
    · rw [norm_inv, hN]
      refine le_trans (Real.exp_le_exp.2 (by norm_num : (-2 : ℝ) ≤ -1)) ?_
      rw [show Real.exp (-1) = (Real.exp 1)⁻¹ by rw [Real.exp_neg]]
      exact inv_anti₀ (by linarith [Real.exp_pos (-2)]) hd2
    · rw [norm_inv, hN, show Real.exp 2 = (Real.exp (-2))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (Real.exp_pos _) hd1
    · rw [hpsi, z9_Phi, inv_div, hD, hq]
      rfl
  · -- `Im x > 0`: `Ψ = 1/Φ_b = D/N`
    obtain ⟨E, hE, hq⟩ := n67_a_qprod_upper hx hi hρ
    obtain ⟨hd1, hd2⟩ := n67_a_dual_upper hx hi hv
    have hN : z9_N x y = qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [neg_mul, ← Complex.exp_add, n67_a_w_div hx]
        congr 2; rw [n62_s_t]; ring
      · rw [n62_s_t]; congr 1; ring
    have hD : z9_D x y = qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x))
        (cexp (-(2 * π * I / x))) := by
      unfold z9_D z9_aD z9_Qt
      rw [n67_a_y_div_b hx]
    have hN0 : z9_N x y ≠ 0 := by rw [hN, hq]; exact Complex.exp_ne_zero _
    have hpsi := n34_e_iPhi_upper hi hN0
    refine ⟨-E, z9_D x y, by rwa [norm_neg], ?_, ?_, ?_⟩
    · rw [hD]; exact hd1
    · rw [hD]; exact hd2.trans (Real.exp_le_exp.2 (by norm_num))
    · rw [hpsi, z9_Phi, inv_div, hN, hq, div_eq_mul_inv, ← Complex.exp_neg,
        mul_comm]
      congr 2; ring

lemma n67_a_W_t_div {x : ℂ} (hx : x ∈ n67_a_W) : ‖n62_s_t x / 24‖ ≤ 1 :=
  n62_s_norm_t_div ((n67_a_W_small hx).trans (by norm_num))

lemma n67_a_wL_re_nonpos {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (n49_wL ρ (arg x / 2 - π / 18)).re ≤ 0 := by
  rw [n49_wL_re]; have := n67_a_W_cos_alpha hx; nlinarith

/-- **The left half on the wedge**: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`,
`w = −ρe^{iα}`, `G = n49_GL`. -/
theorem n67_a_left {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wL ρ (arg x / 2 - π / 18)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x))‖ ≤
      n67_a_K * Real.exp ((n49_GL w / n62_s_t x).re) := by
  intro w
  obtain ⟨E, D, hE, -, hD2, hPsi⟩ := n67_a_Psi_form hx hρ
  have ht := n62_s_t_ne hx.1
  have hL := n66_Li2_eq (n67_a_wL_re_nonpos hx hρ)
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x))
      = cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 + E)) * (D / ((√2 : ℝ) : ℂ)) := by
    rw [hPsi, n62_s_C0, hL]
    have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
        (V210.Li2 (-cexp w) / n62_s_t x + E) = n49_GL w / n62_s_t x + (n62_s_t x / 24 + E) := by
      simp only [n49_GL]; field_simp; ring
    rw [← he]
    simp only [Complex.exp_add]
    ring
  rw [hkey, norm_mul]
  have hb := n49_norm_exp_le_of (a := n49_GL w / n62_s_t x + (n62_s_t x / 24 + E))
    (b := n49_GL w / n62_s_t x) (E := n62_s_t x / 24 + E) rfl (M := 1 + n67_a_B0)
    ((norm_add_le _ _).trans (by linarith [n67_a_W_t_div hx]))
  rw [Complex.norm_exp (n49_GL w / n62_s_t x)] at hb
  have hs : ‖D / ((√2 : ℝ) : ℂ)‖ ≤ Real.exp 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact (div_le_self (norm_nonneg _) this).trans hD2
  have hB := n67_a_B0_nonneg
  calc ‖cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 + E))‖ * ‖D / ((√2 : ℝ) : ℂ)‖
      ≤ (Real.exp (1 + n67_a_B0) * Real.exp ((n49_GL w / n62_s_t x).re)) * Real.exp 2 := by
        gcongr
    _ = Real.exp (3 + n67_a_B0) * Real.exp ((n49_GL w / n62_s_t x).re) := by
        rw [mul_comm _ (Real.exp 2), ← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        gcongr
        exact Real.exp_le_exp.2 (by linarith)

/-- The point `w/(2πb)` for `w = ρe^{iα}` lies on the line `e^{−iδ}ℝ`, `δ = 10°`. -/
lemma n67_a_y_line {x : ℂ} (hx : x ∈ n67_a_W) (ρ : ℝ) :
    n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x) =
      ((ρ / (2 * π * ‖z9_b x‖) : ℝ) : ℂ) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := by
  have hb : z9_b x ≠ 0 := n67_a_W_b hx
  have hbn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
  have hbe := Complex.norm_mul_exp_arg_mul_I (z9_b x)
  rw [n54_s_arg_b hx.1] at hbe
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have he : cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I) =
      cexp (((arg x / 2 : ℝ) : ℂ) * I) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [n49_wR, he]
  conv_lhs => rw [← hbe]
  have := Complex.exp_ne_zero (((arg x / 2 : ℝ) : ℂ) * I)
  push_cast
  field_simp

/-- **The right half on the wedge**: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`,
`w = ρe^{iα}`, `G = n49_GR` (inversion relation on the line `e^{−iδ}ℝ`). -/
theorem n67_a_right {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wR ρ (arg x / 2 - π / 18)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x))‖ ≤
      n67_a_K * Real.exp ((n49_GR w / n62_s_t x).re) := by
  intro w
  have hpi := Real.pi_pos
  have hb := n67_a_W_b hx
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx.1
  have hs : x ∈ slitPlane := Or.inr (n67_a_W_im hx)
  obtain ⟨hadm, -⟩ := n67_a_W_adm hx
  set b := z9_b x with hbdef
  set y := w / (2 * π * b) with hydef
  set v := n49_wL ρ (arg x / 2 - π / 18) with hvdef
  have hwv : w = -v := by simp only [w, v, n49_wR, n49_wL]; ring
  have hy := n67_a_y_line hx ρ
  rw [← hbdef] at hy
  have hgl : ∀ r : ℝ, n29_good x ((r : ℂ) * cexp (-(((π / 18 : ℝ) : ℂ) * I))) := fun r ↦ by
    have := n67_a_good_strip hadm (N := 0) (by simp) le_rfl r
    simpa [n62_s_pt] using this
  have hy' : y = ((ρ / (2 * π * ‖b‖) : ℝ) : ℂ) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := hy
  have hgy : n29_good x y := by rw [hy']; exact hgl _
  have hgmy : n29_good x (-y) := by
    rw [hy', ← neg_mul, ← ofReal_neg]; exact hgl _
  have hg0 : n29_good x 0 := by simpa using hgl 0
  have hinv := n39_inversion hs hgy hgmy
  have hinv0 := n39_inversion hs hg0 (by simpa using hg0)
  rw [neg_zero] at hinv0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.exp_zero, mul_one] at hinv0
  -- the factors at `−y = v/(2πb)` and at `0`
  obtain ⟨E₁, D₁, hE₁, hD₁, -, hP1⟩ := n67_a_Psi_form hx hρ
  obtain ⟨E₀, D₀, hE₀, -, hD₀, hP0⟩ := n67_a_Psi_form hx (le_refl (0 : ℝ))
  have hv0 : n49_wL 0 (arg x / 2 - π / 18) = 0 := by simp [n49_wL]
  rw [hv0, zero_div, Complex.exp_zero] at hP0
  have hmy : -y = v / (2 * π * b) := by rw [hydef, hwv]; ring
  rw [← hbdef, ← hmy] at hP1
  have hD₁0 : D₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hD₁; linarith [Real.exp_pos (-2)]
  have hQ : n34_e_iPhi x (-y) ≠ 0 := by
    rw [hP1]; exact mul_ne_zero (Complex.exp_ne_zero _) hD₁0
  have hPsiy : n34_e_iPhi x y = n34_e_iPhi x 0 ^ 2 * cexp (-(π * I * y ^ 2)) /
      n34_e_iPhi x (-y) := by
    rw [eq_div_iff hQ]
    have hE : cexp (π * I * y ^ 2) * cexp (-(π * I * y ^ 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hKE : n39_K0 x * cexp (π * I * y ^ 2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hinv; exact one_ne_zero hinv.symm
    have key : (n34_e_iPhi x y * n34_e_iPhi x (-y) -
        n34_e_iPhi x 0 ^ 2 * cexp (-(π * I * y ^ 2))) * (n39_K0 x * cexp (π * I * y ^ 2)) = 0 := by
      linear_combination hinv - hinv0 - (n34_e_iPhi x 0 ^ 2 * n39_K0 x) * hE
    have := (mul_eq_zero.1 key).resolve_right hKE
    linear_combination this
  have hy2 : π * I * y ^ 2 = w ^ 2 / (2 * n62_s_t x) := by
    rw [hydef, n62_s_t, ← hb2]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have ht := n62_s_t_ne hx.1
  have hL1 := n66_Li2_eq (n67_a_wL_re_nonpos hx hρ)
  have hL0 : Li2c (-1) = -((π : ℂ) ^ 2 / 12) := by
    have := n66_Li2_eq (v := 0) le_rfl
    rw [Complex.exp_zero] at this; rw [this, MockTheta.Z8.z8_Li2_neg_one]
  rw [← hvdef] at hL1
  have hvw : -cexp v = -cexp (-w) := by rw [hwv, neg_neg]
  set Er := n62_s_t x / 24 + 2 * E₀ - E₁
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x y =
      cexp (n49_GR w / n62_s_t x + Er) * (D₀ ^ 2 / (((√2 : ℝ) : ℂ) * D₁)) := by
    rw [hPsiy, hy2, hP1, hP0, n62_s_C0, hL1, hL0, hvw]
    have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hsplit : cexp ((π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24) *
        cexp (-(w ^ 2 / (2 * n62_s_t x))) * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
        cexp (-((π : ℂ) ^ 2 / 12) / n62_s_t x + E₀) *
        cexp (-((π : ℂ) ^ 2 / 12) / n62_s_t x + E₀) /
        cexp (V210.Li2 (-cexp (-w)) / n62_s_t x + E₁) = cexp (n49_GR w / n62_s_t x + Er) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_sub]
      congr 1
      simp only [Er, n49_GR]; field_simp; ring
    rw [← hsplit]
    have h1 := Complex.exp_ne_zero (V210.Li2 (-cexp (-w)) / n62_s_t x + E₁)
    generalize cexp ((π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24) = X1 at *
    generalize cexp (-(w ^ 2 / (2 * n62_s_t x))) = X2 at *
    generalize cexp (-((π : ℂ) ^ 2 / 12) / n62_s_t x + E₀) = X3 at *
    generalize cexp (V210.Li2 (-cexp (-w)) / n62_s_t x + E₁) = X4 at *
    field_simp
  rw [hkey, norm_mul]
  have hB := n67_a_B0_nonneg
  have hEr : ‖Er‖ ≤ 1 + 3 * n67_a_B0 := by
    have h1 := norm_sub_le (n62_s_t x / 24 + 2 * E₀) E₁
    have h2 := norm_add_le (n62_s_t x / 24) (2 * E₀)
    rw [norm_mul, Complex.norm_ofNat] at h2
    linarith [n67_a_W_t_div hx]
  have hb' := n49_norm_exp_le_of (a := n49_GR w / n62_s_t x + Er) (b := n49_GR w / n62_s_t x)
    (E := Er) rfl hEr
  rw [Complex.norm_exp (n49_GR w / n62_s_t x)] at hb'
  have hs : ‖D₀ ^ 2 / (((√2 : ℝ) : ℂ) * D₁)‖ ≤ Real.exp 6 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have h1 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    have hD1p : 0 < ‖D₁‖ := lt_of_lt_of_le (Real.exp_pos _) hD₁
    rw [div_le_iff₀ (by positivity)]
    have e6 : Real.exp 6 = Real.exp 2 ^ 2 * Real.exp 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have k1 : ‖D₀‖ ^ 2 ≤ Real.exp 2 ^ 2 := by gcongr
    have k2 : 1 ≤ Real.exp 2 * ‖D₁‖ := by
      have : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 2]
    have k3 : 1 ≤ √2 * (Real.exp 2 * ‖D₁‖) := by nlinarith
    rw [e6]
    nlinarith [Real.exp_pos 2, sq_nonneg (Real.exp 2), sq_nonneg ‖D₀‖]
  calc ‖cexp (n49_GR w / n62_s_t x + Er)‖ * ‖D₀ ^ 2 / (((√2 : ℝ) : ℂ) * D₁)‖
      ≤ (Real.exp (1 + 3 * n67_a_B0) * Real.exp ((n49_GR w / n62_s_t x).re)) * Real.exp 6 := by
        gcongr
    _ = n67_a_K * Real.exp ((n49_GR w / n62_s_t x).re) := by
        rw [n67_a_K, show (7 : ℝ) + 3 * n67_a_B0 = (1 + 3 * n67_a_B0) + 6 by ring,
          Real.exp_add (1 + 3 * n67_a_B0) 6]; ring

/-! ### The kernel and the descent -/

/-- Proposition 1 (iii), (iv) of v15 for `|arg x| < 90°`: `ψ(ρ) ≤ −0.185ρ` on both halves. -/
lemma n67_a_psi_le {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n49_psi (arg x / 2) (π / 18) ρ (n49_GL (n49_wL ρ (arg x / 2 - π / 18))) ≤
      -(37 / 200 * ρ) ∧
    n49_psi (arg x / 2) (π / 18) ρ (n49_GR (n49_wR ρ (arg x / 2 - π / 18))) ≤
      -(37 / 200 * ρ) := by
  have hpi := Real.pi_pos
  obtain ⟨ha1, ha2⟩ := n67_a_W_beta hx
  have hadm : n49_adm (arg x / 2) (π / 18) := by
    refine ⟨by positivity, ?_⟩
    have : |arg x / 2| ≤ π / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hκ := n49_prop1_iv (β := arg x / 2) (by linarith) (by linarith)
  norm_num at hκ
  have hs : 0 ≤ Real.sin (2 * (π / 18)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hκ hρ
  have h2 : 0 ≤ ρ ^ 2 * Real.sin (2 * (π / 18)) := by positivity
  constructor
  · have := n49_prop1_iii_left hadm hρ; nlinarith
  · have := n49_prop1_iii_right hadm hρ; nlinarith

/-- The constant of the wedge bound. -/
def n67_a_CW : ℝ := (n66_c (1 / 2))⁻¹ * n67_a_K

/-- **The uniform bound on the wedge** (v15 Lemma 3′ there): for `x ∈ n67_a_W` and every real `r`,
`|H(r·e^{−iγ})| ≤ C_W·e^{−0.185|r|}`, `γ = arg x/2 + 10°`. -/
theorem n67_a_bound_W {x : ℂ} (hx : x ∈ n67_a_W) (r : ℝ) :
    ‖n67_a_H x (r * cexp (-(n62_s_gam x (π / 18) * I)))‖ ≤
      n67_a_CW * Real.exp (-(37 / 200 * |r|)) := by
  have hpi := Real.pi_pos
  have hx0 := hx.1
  set γ := n62_s_gam x (π / 18) with hγdef
  set s : ℂ := (r : ℂ) * cexp (-(γ * I))
  have hK : 0 ≤ n67_a_K := (Real.exp_pos _).le
  have hγ : 1 / 2 ≤ Real.cos γ := n67_a_W_cos_gam hx
  set w := 2 * π * x * s with hwdef
  have hw := n62_s_w_eq x (π / 18) r
  rw [← hγdef, ← hwdef] at hw
  have hH : n67_a_H x s = (n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
      n34_e_iPhi x (w / (2 * π * z9_b x))) * (2 * Complex.cosh (π * s))⁻¹ := by
    have hbs : z9_b x * s = 2 * π * x * s / (2 * π * z9_b x) := by
      have hb := n67_a_W_b hx
      have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
      have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      calc z9_b x * s = 2 * π * z9_b x ^ 2 * s / (2 * π * z9_b x) := by field_simp
        _ = _ := by rw [hb2]
    rw [n67_a_H, n62_s_gauss hx0, hbs, div_eq_mul_inv]
  obtain ⟨G, hG, hψ⟩ : ∃ G : ℂ,
      ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x))‖ ≤
        n67_a_K * Real.exp ((G / n62_s_t x).re) ∧
      n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|) G ≤
        -(37 / 200 * (2 * π * ‖x‖ * |r|)) := by
    have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
    rcases le_total r 0 with hr | hr
    · have hwL : w = n49_wL (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18) := by
        rw [hw, n49_wL, abs_of_nonpos hr]; push_cast; ring
      refine ⟨n49_GL w, ?_, by rw [hwL]; exact (n67_a_psi_le hx hρ).1⟩
      have h := n67_a_left hx hρ
      rwa [← hwL] at h
    · have hwR : w = n49_wR (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18) := by
        rw [hw, n49_wR, abs_of_nonneg hr]
      refine ⟨n49_GR w, ?_, by rw [hwR]; exact (n67_a_psi_le hx hρ).2⟩
      have h := n67_a_right hx hρ
      rwa [← hwR] at h
  have hk := n66_kernel hγ r
  have he := n62_s_expo hx0 hψ
  rw [← hγdef] at he
  rw [hH, norm_mul]
  calc _ ≤ (n67_a_K * Real.exp ((G / n62_s_t x).re)) *
        ((n66_c (1 / 2))⁻¹ * Real.exp (-(π * |r| * Real.cos γ))) := by gcongr
    _ = n67_a_CW * Real.exp ((G / n62_s_t x).re - π * |r| * Real.cos γ) := by
        rw [n67_a_CW, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
        have : 0 ≤ n67_a_CW := mul_nonneg (inv_nonneg.2 (n66_c_pos (by norm_num)).le) hK
        gcongr


end MockTheta.N67
