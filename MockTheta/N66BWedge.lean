module

public import MockTheta.N66AEM
public import MockTheta.N62SThm4
public import QSeries.Analytic.QPochhammerExpLower
import Mathlib.Tactic

/-!
# v15 §2: `1/Φ_b` by the product formulas on the wedge `30° ≤ |arg x| < 90°`

Notation of `MockTheta.N62SDefs`: `x = b²`, `t = −2πix`, `Ψ = n62_s_Psi x = 1/Φ_b`,
`α = arg x/2 − 10°`. The wedge `n66_W` is `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` and
`|x| ≤ 2|Im x|` (`|arg x| ≥ 30°`), so `Im x ≠ 0` and `|q| ≠ 1`.

* `n66_Psi_form`: for `v = −ρe^{iα}` (`ρ ≥ 0`),
  `Ψ(v/(2πb)) = e^{Li₂(−e^{v})/t + E}·D` with `|E| ≤ 2/c_{1/2}` and `e^{−2} ≤ |D| ≤ e²`: the
  `q`-product (`(−q^{1/2}e^{v}; q)_∞` in the denominator for `Im x > 0`,
  `(−q^{−1/2}e^{v}; q^{−1})_∞` in the numerator for `Im x < 0`) by Lemma 1′ (`n66_lemma1`) on
  the path of Lemma A (`n66_lemmaA`), the dual product `D` by the elementary bounds for
  `(a; Q̃)_∞` with `|a|, |Q̃| ≤ ½` (this is v15 Lemma 2′ with `K = 1` in the form of bounds).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N66

open MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N62 MockTheta.V189

/-- The wedge `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½`, `|x| ≤ 2|Im x|`. -/
def n66_W : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ 1 / (200 * π) ∧ 0 < x.re ∧ (1 / 2 : ℝ) < (x⁻¹).re ∧ ‖x‖ ≤ 2 * |x.im|}

/-- The error bound `2/c_{1/2}` of the `q`-products on the wedge. -/
def n66_B0 : ℝ := 2 / n66_c (1 / 2)

/-! ### Elementary facts -/

lemma n66_cone_mono {μ μ' : ℝ} {t₁ ζ₀ : ℂ} (h : n66_cone μ t₁ ζ₀) (h1 : μ' ≤ μ) :
    n66_cone μ' t₁ ζ₀ := fun y hy ↦
  (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (h y hy)

lemma n66_one_sub_exp_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u / 2 ≤ 1 - Real.exp (-u) := by
  have h := Real.add_one_le_exp u
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-u)
  nlinarith

/-- With `‖t₁‖ ≤ 2·Re t₁ ≤ 2`, the bound of Lemma 1′ is at most `2/c_μ`. -/
lemma n66_bound_le {t₁ : ℂ} {μ : ℝ} (hμ : 0 < μ) (h1 : 0 < t₁.re) (h2 : t₁.re ≤ 1)
    (h3 : ‖t₁‖ ≤ 2 * t₁.re) :
    ‖t₁‖ / n66_c μ / (2 * (1 - Real.exp (-t₁.re))) ≤ 2 / n66_c μ := by
  have hc := n66_c_pos hμ
  have hg := n66_one_sub_exp_ge h1.le h2
  have hd : 0 < 2 * (1 - Real.exp (-t₁.re)) := by linarith
  rw [div_div, div_le_div_iff₀ (by positivity) hc]
  nlinarith

lemma n66_W_re {x : ℂ} (hx : x ∈ n66_W) : 0 < x.re := hx.2.2.1

lemma n66_W_im {x : ℂ} (hx : x ∈ n66_W) : x.im ≠ 0 := fun h ↦ by
  have := hx.2.2.2.2; rw [h, abs_zero, mul_zero] at this
  exact hx.1 (norm_le_zero_iff.1 this)

lemma n66_W_arg {x : ℂ} (hx : x ∈ n66_W) : |arg x| < π / 2 :=
  abs_arg_lt_pi_div_two_iff.2 (Or.inl (n66_W_re hx))

lemma n66_W_small {x : ℂ} (hx : x ∈ n66_W) : ‖x‖ ≤ 1 / 400 := by
  have := hx.2.1
  have hpi := Real.pi_gt_three
  refine this.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma n66_W_t_le {x : ℂ} (hx : x ∈ n66_W) : ‖n62_s_t x‖ ≤ 1 / 100 := by
  rw [n62_s_norm_t]
  have hpi := Real.pi_pos
  calc 2 * π * ‖x‖ ≤ 2 * π * (1 / (200 * π)) := by gcongr; exact hx.2.1
    _ = 1 / 100 := by field_simp; ring

lemma n66_t_re (x : ℂ) : (n62_s_t x).re = 2 * π * x.im := by simp [n62_s_t]

lemma n66_cos_alpha {x : ℂ} (hx : x ∈ n66_W) : 1 / 2 ≤ Real.cos (arg x / 2 - π / 18) := by
  have ha := abs_lt.1 (n66_W_arg hx)
  have hpi := Real.pi_pos
  have h : |arg x / 2 - π / 18| ≤ π / 3 := by rw [abs_le]; constructor <;> linarith
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h

lemma n66_cos_gam {x : ℂ} (hx : x ∈ n66_W) : 1 / 2 ≤ Real.cos (arg x / 2 + π / 18) := by
  have ha := abs_lt.1 (n66_W_arg hx)
  have hpi := Real.pi_pos
  have h : |arg x / 2 + π / 18| ≤ π / 3 := by rw [abs_le]; constructor <;> linarith
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h

/-- The cone condition on the wedge, for `t₁ = ±t` with `Re t₁ > 0`. -/
lemma n66_W_cone {x : ℂ} (hx : x ∈ n66_W) {ρ : ℝ} (hρ : 0 ≤ ρ) {t₁ : ℂ} (ht : 0 < t₁.re)
    (ht2 : ‖t₁‖ ≤ 2 * t₁.re) :
    n66_cone (1 / 2) t₁ (n49_wL ρ (arg x / 2 - π / 18)) := by
  have hc := n66_cos_alpha hx
  have h := n66_lemmaA hρ (by linarith) ht
  refine n66_cone_mono h (le_min hc ?_)
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  rw [le_div_iff₀ ht0]; linarith

/-- `Re(v/x) ≤ 0` for `v = −ρe^{iα}`. -/
lemma n66_re_div_x {x : ℂ} (hx : x ∈ n66_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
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
  have hc := n66_cos_gam hx
  simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, zero_mul, sub_zero]
  rw [← ofReal_cos, ← ofReal_sin]
  simp only [ofReal_re, ofReal_im, mul_zero, mul_one, sub_zero, Real.cos_neg]
  have : 0 ≤ ρ / ‖x‖ := div_nonneg hρ hn.le
  nlinarith

/-! ### The dual products -/

lemma n66_dual_nome_le {x : ℂ} (hx : x ∈ n66_W) :
    Real.exp (-(π * |x.im| / Complex.normSq x)) ≤ 1 / 2 := by
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have h1 : 1 ≤ π * |x.im| / Complex.normSq x := by
    rw [hns, le_div_iff₀ (by positivity)]
    have h2 := hx.2.2.2.2
    have h3 := n66_W_small hx
    have hpi := Real.pi_gt_three
    nlinarith
  calc Real.exp (-(π * |x.im| / Complex.normSq x)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 2 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith

lemma n66_norm_exp_I_div {x : ℂ} (c : ℝ) :
    ‖cexp (c * I / x)‖ = Real.exp (c * x.im / Complex.normSq x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [div_eq_mul_inv, Complex.inv_re, Complex.inv_im]
  ring

/-- **The dual product** for `Im x > 0`: `e^{−2} ≤ |(−Q̃^{1/2}e^{v/x}; Q̃)_∞| ≤ e` when
`Re(v/x) ≤ 0`, `Q̃ = e^{−2πi/x}`. -/
lemma n66_dual_upper {x : ℂ} (hx : x ∈ n66_W) (hi : 0 < x.im) {v : ℂ} (hv : (v / x).re ≤ 0) :
    Real.exp (-2) ≤
      ‖qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x)))‖ ∧
    ‖qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x)) (cexp (-(2 * π * I / x)))‖ ≤
      Real.exp 1 := by
  have hd := n66_dual_nome_le hx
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
lemma n66_dual_lower {x : ℂ} (hx : x ∈ n66_W) (hi : x.im < 0) {v : ℂ} (hv : (v / x).re ≤ 0) :
    Real.exp (-2) ≤ ‖qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x))‖ ∧
    ‖qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x))‖ ≤
      Real.exp 1 := by
  have hd := n66_dual_nome_le hx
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
lemma n66_qprod_upper {x : ℂ} (hx : x ∈ n66_W) (hi : 0 < x.im) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ E : ℂ, ‖E‖ ≤ n66_B0 ∧
      qPochhammerInf (-cexp (n49_wL ρ (arg x / 2 - π / 18) - n62_s_t x / 2))
        (cexp (-n62_s_t x)) =
      cexp (-(Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x) + E) := by
  have hpi := Real.pi_pos
  have hre : 0 < (n62_s_t x).re := by rw [n66_t_re]; positivity
  have hle : (n62_s_t x).re ≤ 1 :=
    (re_le_norm _).trans ((n66_W_t_le hx).trans (by norm_num))
  have h2 : ‖n62_s_t x‖ ≤ 2 * (n62_s_t x).re := by
    rw [n62_s_norm_t, n66_t_re]; have := hx.2.2.2.2; rw [abs_of_pos hi] at this; nlinarith
  obtain ⟨E, hE, -, hq⟩ := n66_lemma1 (by norm_num) hre (n66_W_cone hx hρ hre h2)
  exact ⟨E, hE.trans (n66_bound_le (by norm_num) hre hle h2), hq⟩

/-- The `q`-product for `Im x < 0` by Lemma 1′ with `t₁ = −t`:
`(−e^{v + t/2}; e^{t})_∞ = e^{Li₂(−e^v)/t + E}`. -/
lemma n66_qprod_lower {x : ℂ} (hx : x ∈ n66_W) (hi : x.im < 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ E : ℂ, ‖E‖ ≤ n66_B0 ∧
      qPochhammerInf (-cexp (n49_wL ρ (arg x / 2 - π / 18) + n62_s_t x / 2))
        (cexp (n62_s_t x)) =
      cexp (Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x + E) := by
  have hpi := Real.pi_pos
  have hre : 0 < (-n62_s_t x).re := by rw [neg_re, n66_t_re]; nlinarith
  have hle : (-n62_s_t x).re ≤ 1 :=
    (re_le_norm _).trans (by rw [norm_neg]; exact (n66_W_t_le hx).trans (by norm_num))
  have h2 : ‖-n62_s_t x‖ ≤ 2 * (-n62_s_t x).re := by
    rw [norm_neg, n62_s_norm_t, neg_re, n66_t_re]; have := hx.2.2.2.2
    rw [abs_of_neg hi] at this; nlinarith
  obtain ⟨E, hE, -, hq⟩ := n66_lemma1 (by norm_num) hre (n66_W_cone hx hρ hre h2)
  refine ⟨E, hE.trans (n66_bound_le (by norm_num) hre hle h2), ?_⟩
  rw [neg_neg] at hq
  have e1 : n49_wL ρ (arg x / 2 - π / 18) - -n62_s_t x / 2 =
      n49_wL ρ (arg x / 2 - π / 18) + n62_s_t x / 2 := by ring
  have e2 : -(Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / -n62_s_t x) =
      Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x := by rw [div_neg, neg_neg]
  rw [e1, e2] at hq
  exact hq

/-! ### `Ψ` on the half line `v = −ρe^{iα}` -/

lemma n66_W_b (hx : x ∈ n66_W) : z9_b x ≠ 0 := n29_b_ne (n66_W_re hx)

lemma n66_w_div (hx : x ∈ n66_W) (v : ℂ) :
    2 * π * z9_b x * (v / (2 * π * z9_b x)) = v := by
  have hb := n66_W_b hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

lemma n66_y_div_b (hx : x ∈ n66_W) (v : ℂ) :
    2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / x := by
  have hb := n66_W_b hx
  have hb2 := n29_b_sq (n66_W_re hx)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  calc 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / z9_b x ^ 2 := by field_simp
    _ = v / x := by rw [hb2]

/-- **`Ψ` on the half line** `v = −ρe^{iα}`, `ρ ≥ 0`, on the wedge:
`Ψ(v/(2πb)) = e^{Li₂(−e^v)/t + E}·D` with `|E| ≤ 2/c_{1/2}` and `e^{−2} ≤ |D| ≤ e²`. -/
theorem n66_Psi_form {x : ℂ} (hx : x ∈ n66_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ E D : ℂ, ‖E‖ ≤ n66_B0 ∧ Real.exp (-2) ≤ ‖D‖ ∧ ‖D‖ ≤ Real.exp 2 ∧
      n62_s_Psi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
        cexp (Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x + E) * D := by
  set v := n49_wL ρ (arg x / 2 - π / 18)
  set y := v / (2 * π * z9_b x)
  have hxr := n66_W_re hx
  have hcx := hx.2.2.2.1
  have hv := n66_re_div_x hx hρ
  have hb := n66_W_b hx
  rcases lt_or_gt_of_ne (n66_W_im hx) with hi | hi
  · -- `Im x < 0`: `Ψ = 1/Φ_{1/b} = D_{1/x}/N_{1/x}`
    obtain ⟨E, hE, hq⟩ := n66_qprod_lower hx hi hρ
    obtain ⟨hd1, hd2⟩ := n66_dual_lower hx hi hv
    have hbi := n29_b_inv hxr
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
      · rw [hbi, show 2 * π * (z9_b x)⁻¹ * y = 2 * π * y / z9_b x by ring, n66_y_div_b hx]
        simp only [div_eq_mul_inv]
    set Nd := z9_N x⁻¹ y
    have hNd0 : Nd ≠ 0 := by
      intro h; rw [hN] at h; rw [h, norm_zero] at hd1; linarith [Real.exp_pos (-2)]
    have hpsi := n29_inv_Phi_lower hi hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx
      (y := y) hNd0
    refine ⟨E, Nd⁻¹, hE, ?_, ?_, ?_⟩
    · rw [norm_inv, hN]
      refine le_trans (Real.exp_le_exp.2 (by norm_num : (-2 : ℝ) ≤ -1)) ?_
      rw [show Real.exp (-1) = (Real.exp 1)⁻¹ by rw [Real.exp_neg]]
      exact inv_anti₀ (by linarith [Real.exp_pos (-2)]) hd2
    · rw [norm_inv, hN, show Real.exp 2 = (Real.exp (-2))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (Real.exp_pos _) hd1
    · rw [n62_s_Psi, ← hpsi, z9_Phi, inv_div, hD, hq]
      rfl
  · -- `Im x > 0`: `Ψ = 1/Φ_b = D/N`
    obtain ⟨E, hE, hq⟩ := n66_qprod_upper hx hi hρ
    obtain ⟨hd1, hd2⟩ := n66_dual_upper hx hi hv
    have hN : z9_N x y = qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [neg_mul, ← Complex.exp_add, n66_w_div hx]
        congr 2; rw [n62_s_t]; ring
      · rw [n62_s_t]; congr 1; ring
    have hD : z9_D x y = qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x))
        (cexp (-(2 * π * I / x))) := by
      unfold z9_D z9_aD z9_Qt
      rw [n66_y_div_b hx]
    have hN0 : z9_N x y ≠ 0 := by rw [hN, hq]; exact Complex.exp_ne_zero _
    have hpsi := n29_inv_Phi_upper hi hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx hN0
    refine ⟨-E, z9_D x y, by rwa [norm_neg], ?_, ?_, ?_⟩
    · rw [hD]; exact hd1
    · rw [hD]; exact hd2.trans (Real.exp_le_exp.2 (by norm_num))
    · rw [n62_s_Psi, ← hpsi, z9_Phi, inv_div, hN, hq, div_eq_mul_inv, ← Complex.exp_neg,
        mul_comm]
      congr 2; ring

end MockTheta.N66
