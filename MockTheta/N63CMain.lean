module

public import MockTheta.N63CCase
public import MockTheta.N51T15Pre
import Mathlib.Tactic

/-!
# v252 Theorem 279, Steps 1–2: the main terms in the four cases

Notation of `N63CCore`, `N63CCase`: real `0 < x`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`
(`0 < δ < π/4`), `W = n46_W a`, `W₁ = −1 − W`, `w₀ = Log W`, `w₁ = Log W₁`, `d = e^{−iπ/4}`.

* `n63_c_sqrt_rot`: `(−iY)^{1/2} = d·Y^{1/2}` and `(iY)^{1/2} = i·d·Y^{1/2}` for `Re Y > 0`;
* `n63_c_mainA`, `n63_c_mainB`: the main term of `n63_c_core` at a saddle with
  `V2 = −q`, `q = (1 + 2Z)/(1 + Z)`, `Re q > 0`, in the two forms
  `(1/β)(−i)(2πt/(−q))^{1/2}e^{V/t}` (v22 Theorem 13, `N51.n51_M13`) and
  `(1/β)(2πt/q)^{1/2}e^{V/t}` (v19 Theorem 7, `n63_c_Mdec`);
* `n63_c_Mdec a x`: the saddle-point expression of v19 Theorem 7 for `I(a/b)`
  (`(1/β)(2πt(1 + W₁)/(1 + 2W₁))^{1/2}e^{V_a(w₁)/t}`, as in `N53.n53_lemmaP351_one`);
* the uniform estimates of Cases A–D (`a₀ = 0.01`), with absolute `K`, `x₁`:
  `n63_c_asymA`: `|I((a + 1)/b) − M₁₃e^{−4π²a/t}| ≤ Kx|M₁₃|` for `0 < a ≤ a₀`;
  `n63_c_asymC`: `|I((a − 1)/b) − M₁₃| ≤ Kx|M₁₃|` for `1 − a₀ ≤ a < 1`;
  `n63_c_asymBD`: `|I(a/b) − M_dec| ≤ Kx|M_dec|` for `a ∈ (0, a₀] ∪ [1 − a₀, 1)`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53

lemma n63_c_sq_eq {u v : ℂ} (h : u ^ 2 = v ^ 2) (hu : 0 < u.re) (hv : 0 < v.re) : u = v := by
  have h2 : (u - v) * (u + v) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · have := congrArg Complex.re h3; simp at this; linarith

lemma n63_c_sqrt_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow z two_ne_zero

lemma n63_c_sqrt_re_pos {z : ℂ} (hz : z ≠ 0) (h : ¬ (z.re < 0 ∧ z.im = 0)) :
    0 < (z ^ (1 / 2 : ℂ)).re := by
  have hpi := Real.pi_pos
  rw [cpow_def_of_ne_zero hz, Complex.exp_re]
  have ha : arg z ≠ π := fun e ↦ h (arg_eq_pi_iff.1 e)
  have ha1 : arg z < π := lt_of_le_of_ne (arg_le_pi z) ha
  have ha2 := neg_pi_lt_arg z
  have e : (Complex.log z * (1 / 2)).im = arg z / 2 := by
    simp [Complex.log_im, div_eq_mul_inv]
  rw [e]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- Rotation of square roots on the right half-plane. -/
theorem n63_c_sqrt_rot {Y : ℂ} (hY : 0 < Y.re) :
    (-I * Y) ^ (1 / 2 : ℂ) = n63_c_d * Y ^ (1 / 2 : ℂ) ∧
    (I * Y) ^ (1 / 2 : ℂ) = I * n63_c_d * Y ^ (1 / 2 : ℂ) := by
  have hY0 : Y ≠ 0 := fun h ↦ by rw [h] at hY; simp at hY
  set v := Y ^ (1 / 2 : ℂ) with hv
  have hv2 : v ^ 2 = Y := n63_c_sqrt_sq Y
  have hvre : 0 < v.re := n63_c_sqrt_re_pos hY0 (fun h ↦ by linarith [h.1])
  have hsq : v.im ^ 2 < v.re ^ 2 := by
    have := congrArg Complex.re hv2
    rw [sq, Complex.mul_re] at this
    nlinarith
  have him : |v.im| < v.re := by
    have := sq_lt_sq.1 hsq; rwa [abs_of_pos hvre] at this
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  have hd2 := n63_c_d_sq
  constructor
  · refine n63_c_sq_eq ?_ ?_ ?_
    · rw [n63_c_sqrt_sq, mul_pow, hd2, hv2]
    · refine n63_c_sqrt_re_pos (mul_ne_zero (by simp) hY0) fun h ↦ ?_
      have := h.2; simp at this; linarith
    · rw [mul_re, n63_c_d_re, n63_c_d_im]
      nlinarith [neg_abs_le v.im]
  · refine n63_c_sq_eq ?_ ?_ ?_
    · rw [n63_c_sqrt_sq, mul_pow, mul_pow, hd2, hv2, I_sq]; ring
    · refine n63_c_sqrt_re_pos (mul_ne_zero I_ne_zero hY0) fun h ↦ ?_
      have := h.2; simp at this; linarith
    · rw [mul_re, mul_re, mul_im, I_re, I_im, n63_c_d_re, n63_c_d_im]
      nlinarith [le_abs_self v.im]

lemma n63_c_Y {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : 0 < q.re) :
    0 < ((4 * π ^ 2 * x : ℝ) / q).re ∧
    2 * π * (-2 * π * I * x) / (-(-q * n63_c_d ^ 2)) = (4 * π ^ 2 * x : ℝ) / q := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h] at hq; simp at hq
  constructor
  · rw [Complex.div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    have : 0 < normSq q := Complex.normSq_pos.2 hq0
    positivity
  · rw [n63_c_d_sq]
    push_cast
    field_simp
    ring

/-- The main term in the form of v22 Theorem 13. -/
theorem n63_c_mainA {x : ℝ} (hx : 0 < x) {Z : ℂ} (hq : 0 < ((1 + 2 * Z) / (1 + Z)).re) (V : ℂ) :
    1 / (2 * π * z9_b x) * n63_c_d *
        ((2 * π * (-2 * π * I * x) / (-(-((1 + 2 * Z) / (1 + Z)) * n63_c_d ^ 2))) ^ (1 / 2 : ℂ) *
          cexp (V / (-2 * π * I * x))) =
      1 / (2 * π * z9_b x) * (-I) *
        (2 * π * (-2 * π * I * x) / (-(1 + 2 * Z) / (1 + Z))) ^ (1 / 2 : ℂ) *
          cexp (V / (-2 * π * I * x)) := by
  set q := (1 + 2 * Z) / (1 + Z) with hqd
  have hq0 : q ≠ 0 := fun h ↦ by rw [h] at hq; simp at hq
  have h1 : 1 + Z ≠ 0 := fun h ↦ hq0 (by rw [hqd, h, div_zero])
  have h2 : 1 + 2 * Z ≠ 0 := fun h ↦ hq0 (by rw [hqd, h, zero_div])
  obtain ⟨hY, hYe⟩ := n63_c_Y hx hq
  rw [hYe]
  have e : 2 * π * (-2 * π * I * x) / (-(1 + 2 * Z) / (1 + Z)) = I * ((4 * π ^ 2 * x : ℝ) / q) := by
    rw [hqd]; push_cast; field_simp; ring
  rw [e, (n63_c_sqrt_rot hY).2]
  linear_combination (1 / (2 * π * z9_b x) * n63_c_d * ((4 * π ^ 2 * x : ℝ) / q) ^ (1 / 2 : ℂ) *
    cexp (V / (-2 * π * I * x))) * I_sq

/-- The main term in the form of v19 Theorem 7. -/
theorem n63_c_mainB {x : ℝ} (hx : 0 < x) {Z : ℂ} (hq : 0 < ((1 + 2 * Z) / (1 + Z)).re) (V : ℂ) :
    1 / (2 * π * z9_b x) * n63_c_d *
        ((2 * π * (-2 * π * I * x) / (-(-((1 + 2 * Z) / (1 + Z)) * n63_c_d ^ 2))) ^ (1 / 2 : ℂ) *
          cexp (V / (-2 * π * I * x))) =
      1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + Z) / (1 + 2 * Z)) ^ (1 / 2 : ℂ) *
          cexp (V / (-2 * π * I * x)) := by
  set q := (1 + 2 * Z) / (1 + Z) with hqd
  have hq0 : q ≠ 0 := fun h ↦ by rw [h] at hq; simp at hq
  have h1 : 1 + Z ≠ 0 := fun h ↦ hq0 (by rw [hqd, h, div_zero])
  have h2 : 1 + 2 * Z ≠ 0 := fun h ↦ hq0 (by rw [hqd, h, zero_div])
  obtain ⟨hY, hYe⟩ := n63_c_Y hx hq
  rw [hYe]
  have e : 2 * π * (-2 * π * I * x) * (1 + Z) / (1 + 2 * Z) = -I * ((4 * π ^ 2 * x : ℝ) / q) := by
    rw [hqd]; push_cast; field_simp; ring_nf
  rw [e, (n63_c_sqrt_rot hY).1]
  ring

/-- `Re q > 0` at the saddles: `q = −V2`. -/
lemma n63_c_q_pos {α : ℝ} {w Z : ℂ} (hadm : n63_c_adm α w)
    (hV2 : n63_c_V2 w = -((1 + 2 * Z) / (1 + Z))) : 0 < ((1 + 2 * Z) / (1 + Z)).re := by
  obtain ⟨-, h1, h2, -, -, -, -⟩ := hadm
  have hl := (n63_c_line_adm h1 h2 0).2.1
  simp only [ofReal_zero, zero_mul, add_zero] at hl
  unfold n63_c_V2 at hV2
  split_ifs at hV2 with hr
  · have := n63_c_V2_left hr (hl hr)
    rw [hV2, neg_re] at this; linarith
  · have := n63_c_V2_right (not_le.1 hr)
    rw [hV2, neg_re] at this; linarith

/-- The saddle-point expression of v19 Theorem 7 for `I(a/b)`. -/
def n63_c_Mdec (a x : ℝ) : ℂ :=
  1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + n46_W1 a) / (1 + 2 * n46_W1 a)) ^
    (1 / 2 : ℂ) * cexp (n53_Va a (n53_w1 a) / (-2 * π * I * x))

lemma n63_c_M13_eq {a x : ℝ} (hx : 0 < x) :
    n51_M13 a (n46_W a) x = 1 / (2 * π * z9_b x) * (-I) *
      (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
        cexp (n53_V a (n53_w0 a) / (-2 * π * I * x)) := by
  rw [n51_M13, n29_b_real hx, n51_t]
  congr 3
  simp only [n51_V13, n53_V, n53_Va, n53_w0]; push_cast; ring

/-- **Case C**: the growing integral near `a = 1`. -/
theorem n63_c_asymC :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, 0.99 ≤ a → a < 1 → ∀ δ : ℝ, 0 < δ → δ < π / 4 →
      ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n51_M13 a (n46_W a) x‖ ≤
          K * x * ‖n51_M13 a (n46_W a) x‖ := by
  obtain ⟨K, x₁, hx₁, hK⟩ := n63_c_core
  refine ⟨K, x₁, hx₁, fun a h0 h1 δ hδ hδ4 x hx hxx ↦ ?_⟩
  obtain ⟨hadm, hV, hV2⟩ := n63_c_caseC h0 h1
  have hq := n63_c_q_pos hadm hV2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hadm
  have h := hK _ _ b1 b2 b3 b4 b5 b6 b7 δ hδ hδ4 x hx hxx
  rw [hV2, hV, n63_c_mainA hx hq] at h
  rw [n63_c_M13_eq hx]
  have e : (((a - 1 : ℝ) : ℂ) / z9_b x) = ((a : ℂ) - 1) / z9_b x := by push_cast; ring
  rwa [e] at h

/-- **Case A**: `I((a + 1)/b)` near `a = 0`, with the factor `e^{−4π²a/t}`. -/
theorem n63_c_asymA :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, 0 < a → a ≤ 0.01 → ∀ δ : ℝ, 0 < δ → δ < π / 4 →
      ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((a + 1) / z9_b x) -
            n51_M13 a (n46_W a) x * cexp (-(4 * π ^ 2 * a) / (-2 * π * I * x))‖ ≤
          K * x * ‖n51_M13 a (n46_W a) x * cexp (-(4 * π ^ 2 * a) / (-2 * π * I * x))‖ := by
  obtain ⟨K, x₁, hx₁, hK⟩ := n63_c_core
  refine ⟨K, x₁, hx₁, fun a h0 h1 δ hδ hδ4 x hx hxx ↦ ?_⟩
  obtain ⟨hadm, hV, hV2⟩ := n63_c_caseA h0 h1
  have hq := n63_c_q_pos hadm hV2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hadm
  have h := hK _ _ b1 b2 b3 b4 b5 b6 b7 δ hδ hδ4 x hx hxx
  rw [hV2, hV, n63_c_mainA hx hq] at h
  have eM : 1 / (2 * π * z9_b x) * (-I) *
      (2 * π * (-2 * π * I * x) / (-(1 + 2 * n46_W a) / (1 + n46_W a))) ^ (1 / 2 : ℂ) *
        cexp ((n53_V a (n53_w0 a) - 4 * π ^ 2 * a) / (-2 * π * I * x)) =
      n51_M13 a (n46_W a) x * cexp (-(4 * π ^ 2 * a) / (-2 * π * I * x)) := by
    rw [n63_c_M13_eq hx, mul_assoc _ (cexp _), ← Complex.exp_add]
    congr 2; ring
  have e : (((a + 1 : ℝ) : ℂ) / z9_b x) = ((a : ℂ) + 1) / z9_b x := by push_cast; ring
  rwa [e, eM] at h

/-- **Cases B and D**: the decaying integral near `a = 0` and `a = 1`. -/
theorem n63_c_asymBD :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, 0 < a → a < 1 → (a ≤ 0.01 ∨ 0.99 ≤ a) →
      ∀ δ : ℝ, 0 < δ → δ < π / 4 → ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x (a / z9_b x) - n63_c_Mdec a x‖ ≤ K * x * ‖n63_c_Mdec a x‖ := by
  obtain ⟨K, x₁, hx₁, hK⟩ := n63_c_core
  refine ⟨K, x₁, hx₁, fun a h0 h1 ha δ hδ hδ4 x hx hxx ↦ ?_⟩
  obtain ⟨hadm, hV, hV2⟩ : n63_c_adm a (n53_w1 a) ∧ n63_c_Veff a (n53_w1 a) =
      n53_Va a (n53_w1 a) ∧ n63_c_V2 (n53_w1 a) = -((1 + 2 * n46_W1 a) / (1 + n46_W1 a)) := by
    rcases ha with ha | ha
    · exact n63_c_caseD h0 ha
    · exact n63_c_caseB ha h1
  have hq := n63_c_q_pos hadm hV2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hadm
  have h := hK _ _ b1 b2 b3 b4 b5 b6 b7 δ hδ hδ4 x hx hxx
  rw [hV2, hV, n63_c_mainB hx hq] at h
  exact h

end MockTheta.N63
