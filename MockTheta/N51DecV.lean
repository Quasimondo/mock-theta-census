module

public import MockTheta.N49Li2
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# v19 §4: the exponent `V` on the horizontal line through the decaying saddle

Notation of v19 §1, §4: `0 < a < 1`, `W` the root of `W² + W = e^{−2πia}` with `Im W < 0`,
`w₁ = Log W`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)` (`n51_dV`, `Li₂ = V189.Li2c`), and
`V′(w) = −w − 2πia − log(1 + e^w)` (`n51_dV1`) in the strip `|Im w| < π`.

* `n51_dw_crit`: `w₁ + 2πia + Log(1 + W) = 0`, so `V′(w₁) = 0`;
* `n51_dw_eta`: `−π < −2πa < η₁ < −πa < 0` for `η₁ = Im w₁ = arg W`;
* `n51_dv_L1`: `Im V(w₁ + s) − Im V(w₁) ≥ c·min(s², |s|)` for all real `s` ((L1) at real `x`).
  The derivative of `s ↦ Im V′(w₁ + s)` is `−e^s·Im W/|1 + e^sW|² > 0`, so `Im V′(w₁ + s)`
  increases through its zero at `s = 0` (this is the monotonicity of `arg(1 + λW)` in v19 §4);
* `n51_dv_taylor`: `V(w₁ + s) = V(w₁) + V″(w₁)s²/2 + A₃s³ + O(s⁴)` for small real `s`, with
  `V″(w₁) = −(1 + 2W)/(1 + W)`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.N47 MockTheta.N49 QSeries.Analytic

/-- `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`. -/
def n51_dV (a : ℝ) (w : ℂ) : ℂ := -(w ^ 2 / 2) - 2 * π * I * a * w + Li2c (-cexp w)

/-- `V′(w) = −w − 2πia − log(1 + e^w)`. -/
def n51_dV1 (a : ℝ) (w : ℂ) : ℂ := -w - 2 * π * I * a - Complex.log (1 + cexp w)

lemma n51_dv_hasDeriv (a : ℝ) {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt (n51_dV a) (n51_dV1 a w) w := by
  have h1 := (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hw)).comp w (hasDerivAt_exp w).neg
  have h2 : HasDerivAt (fun z : ℂ ↦ -(z ^ 2 / 2) - 2 * π * I * a * z) (-w - 2 * π * I * a) w := by
    have := (((hasDerivAt_pow 2 w).div_const 2).neg).sub
      ((hasDerivAt_id w).const_mul (2 * π * I * a))
    convert this using 1
    · funext z; simp
    · simp
  refine (h2.add h1).congr_deriv ?_
  have hne : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  rw [fL_eq hne, sub_neg_eq_add, n51_dV1]
  field_simp
  ring

lemma n51_dv1_hasDeriv (a : ℝ) {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt (n51_dV1 a) (-1 - cexp w / (1 + cexp w)) w := by
  have h := ((hasDerivAt_exp w).const_add 1).clog (one_add_exp_mem_slitPlane hw)
  have h2 := ((hasDerivAt_id w).neg.sub_const (2 * π * I * a)).sub h
  convert h2 using 1
  funext z; simp [n51_dV1]

/-! ### The root `W` -/

section W

variable {a : ℝ} {W : ℂ}

lemma n51_dw_ne (hWi : W.im < 0) : W ≠ 0 := fun h ↦ by simp [h] at hWi

lemma n51_dw_one_ne (hWi : W.im < 0) : 1 + W ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h; simp at this; linarith

lemma n51_dw_arg (hWi : W.im < 0) : -π < arg W ∧ arg W < 0 :=
  ⟨neg_pi_lt_arg W, arg_neg_iff.2 hWi⟩

lemma n51_dw_arg1 (hWi : W.im < 0) : -π < arg (1 + W) ∧ arg (1 + W) < 0 :=
  ⟨neg_pi_lt_arg _, arg_neg_iff.2 (by simpa using hWi)⟩

/-- **The critical point**: `Log W + 2πia + Log(1 + W) = 0`. -/
lemma n51_dw_crit (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) : Complex.log W + 2 * π * I * a + Complex.log (1 + W) = 0 := by
  have h0 := n51_dw_ne hWi
  have h1 := n51_dw_one_ne hWi
  have he : cexp (Complex.log W + Complex.log (1 + W)) = cexp (-(2 * π * I * a)) := by
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_log h1, ← hW]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have e : -(2 * π * I * a) + n * (2 * π * I) = ((-(2 * π * a) + n * (2 * π) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e] at hn
  have him := congrArg Complex.im hn
  simp only [add_im, log_im, mul_I_im, ofReal_re] at him
  have hA := n51_dw_arg hWi
  have hB := n51_dw_arg1 hWi
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    have hlo : (-1 : ℝ) < n := by
      by_contra hc; push Not at hc; nlinarith
    have hhi : (n : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have : (-1 : ℤ) < n := by exact_mod_cast hlo
    have : n < (1 : ℤ) := by exact_mod_cast hhi
    omega
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  rw [show Complex.log W + 2 * π * I * a + Complex.log (1 + W) =
    Complex.log W + Complex.log (1 + W) + 2 * π * I * a by ring, hn]
  push_cast; ring

/-- **The valley conditions** `−2πa < η₁ < −πa` (and `−π < η₁`). -/
lemma n51_dw_eta (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) : -π < arg W ∧ -(2 * π * a) < arg W ∧ arg W < -(π * a) := by
  have hc0 := n51_dw_crit ha0 ha1 hW hWi
  rw [show 2 * π * I * a = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring] at hc0
  have hc := congrArg Complex.im hc0
  simp only [add_im, log_im, mul_I_im, ofReal_re, zero_im] at hc
  have hA := n51_dw_arg hWi
  have hB := n51_dw_arg1 hWi
  refine ⟨hA.1, by nlinarith, ?_⟩
  -- `arg W < arg (1 + W)`: `1 + W = W·(1 + 1/W)` with `Im(1 + 1/W) > 0`
  set q : ℂ := 1 + W⁻¹
  have hq : 0 < q.im := by
    simp only [q, add_im, one_im, inv_im, zero_add]
    exact div_pos (by linarith) (normSq_pos.2 (n51_dw_ne hWi))
  have hqa : 0 < arg q := by
    by_contra hc'
    push Not at hc'
    rcases hc'.lt_or_eq with h | h
    · linarith [arg_neg_iff.1 h]
    · linarith [(arg_eq_zero_iff.1 h).2]
  have hqpi : arg q < π := by
    rcases (arg_le_pi q).lt_or_eq with h | h
    · exact h
    · exfalso; rw [arg_eq_pi_iff] at h; linarith [h.2]
  have hmul : 1 + W = W * q := by
    simp only [q]; field_simp [n51_dw_ne hWi]; ring
  have hsum : arg (W * q) = arg W + arg q := by
    rw [arg_mul_eq_add_arg_iff (n51_dw_ne hWi) (fun h ↦ by simp [h] at hq)]
    constructor <;> linarith
  rw [← hmul] at hsum
  nlinarith

end W

/-! ### Monotonicity from derivatives -/

lemma n51_dv_monoOn {k k' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hd : ∀ s, HasDerivAt k (k' s) s) (hnn : ∀ s ∈ interior D, 0 ≤ k' s) : MonotoneOn k D :=
  monotoneOn_of_deriv_nonneg hD (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd s).deriv]; exact hnn s hs)

/-- `g(0) = 0`, `g′ ≥ 0`, `g′ ≥ m` on `[−1, 1]`: `g(s) ≥ m·min(s, 1)` for `s ≥ 0`. -/
lemma n51_dv_g_pos {g g' : ℝ → ℝ} {m : ℝ} (hd : ∀ s, HasDerivAt g (g' s) s) (h0 : g 0 = 0)
    (hnn : ∀ s, 0 ≤ g' s) (hm : ∀ s, |s| ≤ 1 → m ≤ g' s) {s : ℝ} (hs : 0 ≤ s) :
    m * min s 1 ≤ g s := by
  have h1 : ∀ σ ∈ Icc (0 : ℝ) 1, m * σ ≤ g σ := by
    intro σ hσ
    have hmo := n51_dv_monoOn (k := fun σ ↦ g σ - m * σ) (k' := fun σ ↦ g' σ - m)
      (convex_Icc 0 1) (fun σ ↦ ((hd σ).sub ((hasDerivAt_id' σ).const_mul m)).congr_deriv
        (by ring)) (fun σ hσ ↦ by
        rw [interior_Icc] at hσ
        have := hm σ (by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]); linarith)
    have := hmo ⟨le_rfl, zero_le_one⟩ hσ hσ.1
    simp only [h0] at this; linarith
  rcases le_total s 1 with h | h
  · rw [min_eq_left h]; exact h1 s ⟨hs, h⟩
  · rw [min_eq_right h, mul_one]
    have hmo := n51_dv_monoOn (k := g) (k' := g') (convex_Ici 1) hd (fun σ _ ↦ hnn σ)
    have := hmo (show (1 : ℝ) ∈ Ici 1 from le_rfl) h h
    have h11 := h1 1 ⟨zero_le_one, le_rfl⟩
    linarith

lemma n51_dv_g_neg {g g' : ℝ → ℝ} {m : ℝ} (hd : ∀ s, HasDerivAt g (g' s) s) (h0 : g 0 = 0)
    (hnn : ∀ s, 0 ≤ g' s) (hm : ∀ s, |s| ≤ 1 → m ≤ g' s) {s : ℝ} (hs : s ≤ 0) :
    g s ≤ -(m * min (-s) 1) := by
  have := n51_dv_g_pos (g := fun σ ↦ -g (-σ)) (g' := fun σ ↦ g' (-σ))
    (fun σ ↦ ((hd (-σ)).comp σ (hasDerivAt_neg σ)).neg.congr_deriv (by ring))
    (by simp [h0]) (fun σ ↦ hnn _) (fun σ hσ ↦ hm _ (by rwa [abs_neg])) (neg_nonneg.2 hs)
  simp only [neg_neg] at this; linarith

/-- `φ′ = g ≥ m·min(s, 1)` on `s ≥ 0`: `φ(s) − φ(0) ≥ (m/2)·min(s², |s|)`. -/
lemma n51_dv_phi_pos {φ g : ℝ → ℝ} {m : ℝ} (hm0 : 0 ≤ m) (hd : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, 0 ≤ s → m * min s 1 ≤ g s) {s : ℝ} (hs : 0 ≤ s) :
    m / 2 * min (s ^ 2) |s| ≤ φ s - φ 0 := by
  have h1 : ∀ σ ∈ Icc (0 : ℝ) 1, m / 2 * σ ^ 2 ≤ φ σ - φ 0 := by
    intro σ hσ
    have hmo := n51_dv_monoOn (k := fun σ ↦ φ σ - m / 2 * σ ^ 2) (k' := fun σ ↦ g σ - m * σ)
      (convex_Icc 0 1) (fun σ ↦ ((hd σ).sub ((hasDerivAt_pow 2 σ).const_mul (m / 2))).congr_deriv
        (by norm_num; ring)) (fun σ hσ ↦ by
        rw [interior_Icc] at hσ
        have := hg σ hσ.1.le; rw [min_eq_left hσ.2.le] at this; linarith)
    have := hmo ⟨le_rfl, zero_le_one⟩ hσ hσ.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at this
    linarith
  rw [abs_of_nonneg hs]
  rcases le_total s 1 with h | h
  · have h2 := h1 s ⟨hs, h⟩
    have : min (s ^ 2) s ≤ s ^ 2 := min_le_left _ _
    nlinarith
  · rw [min_eq_right (by nlinarith)]
    have hmo := n51_dv_monoOn (k := fun σ ↦ φ σ - m * σ) (k' := fun σ ↦ g σ - m)
      (convex_Ici 1) (fun σ ↦ ((hd σ).sub ((hasDerivAt_id' σ).const_mul m)).congr_deriv
        (by ring)) (fun σ hσ ↦ by
        rw [interior_Ici] at hσ
        have hσ' : (1 : ℝ) < σ := hσ
        have := hg σ (by linarith); rw [min_eq_right hσ'.le] at this; linarith)
    have := hmo (show (1 : ℝ) ∈ Ici 1 from le_rfl) h h
    have h11 := h1 1 ⟨zero_le_one, le_rfl⟩
    simp only at this
    nlinarith

/-- **(L1) from the derivatives**: `φ′ = g`, `g′ ≥ 0`, `g(0) = 0`, `g′ ≥ m > 0` on `[−1, 1]`:
`φ(s) − φ(0) ≥ (m/2)·min(s², |s|)`. -/
lemma n51_dv_L1_gen {φ g g' : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (h0 : g 0 = 0) (hnn : ∀ s, 0 ≤ g' s)
    (hm1 : ∀ s, |s| ≤ 1 → m ≤ g' s) (s : ℝ) : m / 2 * min (s ^ 2) |s| ≤ φ s - φ 0 := by
  rcases le_total 0 s with hs | hs
  · exact n51_dv_phi_pos hm.le hφ (fun σ hσ ↦ n51_dv_g_pos hg h0 hnn hm1 hσ) hs
  · have := n51_dv_phi_pos (φ := fun σ ↦ φ (-σ)) (g := fun σ ↦ -g (-σ)) hm.le
      (fun σ ↦ ((hφ (-σ)).comp σ (hasDerivAt_neg σ)).congr_deriv (by ring))
      (fun σ hσ ↦ by
        have := n51_dv_g_neg hg h0 hnn hm1 (neg_nonpos.2 hσ)
        rw [neg_neg] at this; linarith) (neg_nonneg.2 hs)
    simpa only [neg_neg, neg_sq, abs_neg, neg_zero] using this

/-! ### (L1) on the line `Im w = η₁` -/

lemma n51_dv_im_line {F : ℂ → ℂ} {D w₀ : ℂ} {s : ℝ} (h : HasDerivAt F D (w₀ + s)) :
    HasDerivAt (fun σ : ℝ ↦ (F (w₀ + σ)).im) D.im s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ F (w₀ + z)) D (s : ℂ) := by
    have := h.comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add w₀)
    rw [mul_one] at this; exact this
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1.comp_ofReal

lemma n51_dv_div_im (z : ℂ) : (z / (1 + z)).im = z.im / normSq (1 + z) := by
  rw [div_im]; simp only [add_re, one_re, add_im, one_im, zero_add]
  field_simp; ring

section W2

variable {a : ℝ} {W : ℂ}

lemma n51_dw_strip (hWi : W.im < 0) (s : ℝ) : |(Complex.log W + s).im| < π := by
  have h := n51_dw_arg hWi
  rw [add_im, log_im, ofReal_im, add_zero, abs_lt]; constructor <;> linarith

lemma n51_dw_exp (hWi : W.im < 0) (s : ℝ) :
    cexp (Complex.log W + s) = ((Real.exp s : ℝ) : ℂ) * W := by
  rw [Complex.exp_add, Complex.exp_log (n51_dw_ne hWi), ofReal_exp]; ring

/-- **(L1) at real `x`**: `Im V(w₁ + s) − Im V(w₁) ≥ c·min(s², |s|)`. -/
theorem n51_dv_L1 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) :
    ∃ c > 0, ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im := by
  set g' : ℝ → ℝ := fun σ ↦
    (-1 - cexp (Complex.log W + σ) / (1 + cexp (Complex.log W + σ))).im
  have hg'e : ∀ σ : ℝ, g' σ = Real.exp σ * (-W.im) / normSq (1 + Real.exp σ * W) := by
    intro σ
    simp only [g', sub_im, neg_im, one_im, neg_zero, zero_sub, n51_dv_div_im, n51_dw_exp hWi]
    rw [im_ofReal_mul]; ring
  set m : ℝ := 1 / 3 * (-W.im) / (1 + 3 * ‖W‖) ^ 2
  have hm : 0 < m := by
    have : 0 < -W.im := by linarith
    positivity
  refine ⟨m / 2, by positivity, fun s ↦ ?_⟩
  have h := n51_dv_L1_gen (φ := fun σ ↦ (n51_dV a (Complex.log W + σ)).im)
    (g := fun σ ↦ (n51_dV1 a (Complex.log W + σ)).im) (g' := g') hm
    (fun σ ↦ n51_dv_im_line (n51_dv_hasDeriv a (n51_dw_strip hWi σ)))
    (fun σ ↦ n51_dv_im_line (n51_dv1_hasDeriv a (n51_dw_strip hWi σ)))
    (by
      have hc := n51_dw_crit ha0 ha1 hW hWi
      simp only [ofReal_zero, add_zero, n51_dV1]
      rw [Complex.exp_log (n51_dw_ne hWi), show -Complex.log W - 2 * π * I * a -
        Complex.log (1 + W) = -(Complex.log W + 2 * π * I * a + Complex.log (1 + W)) by ring,
        hc]; simp)
    (fun σ ↦ by
      rw [hg'e]
      have : 0 < -W.im := by linarith
      have : 0 ≤ normSq (1 + Real.exp σ * W) := normSq_nonneg _
      positivity)
    (fun σ hσ ↦ by
      rw [hg'e]
      rw [abs_le] at hσ
      have hW0 : 0 < -W.im := by linarith
      have he1 : 1 / 3 ≤ Real.exp σ := by
        have h1 : Real.exp (-1) ≤ Real.exp σ := Real.exp_le_exp.2 hσ.1
        have h2 : 1 / 3 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
        linarith
      have he3 : Real.exp σ ≤ 3 := by
        have h1 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.2 hσ.2
        linarith [Real.exp_one_lt_three]
      have hN : normSq (1 + Real.exp σ * W) ≤ (1 + 3 * ‖W‖) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        have : ‖1 + (Real.exp σ : ℂ) * W‖ ≤ 1 + 3 * ‖W‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos σ).le]
          gcongr
        gcongr
      have hNp : 0 < normSq (1 + Real.exp σ * W) := by
        refine normSq_pos.2 fun h0 ↦ ?_
        have := congrArg Complex.im h0
        simp only [add_im, one_im, zero_add, im_ofReal_mul, zero_im] at this
        have : 0 < Real.exp σ * (-W.im) := by positivity
        linarith
      simp only [m]
      rw [div_le_div_iff₀ (by positivity) hNp]
      have : 1 / 3 * -W.im * normSq (1 + Real.exp σ * W) ≤
          1 / 3 * -W.im * (1 + 3 * ‖W‖) ^ 2 := by gcongr
      have : 1 / 3 * -W.im * (1 + 3 * ‖W‖) ^ 2 ≤ Real.exp σ * -W.im * (1 + 3 * ‖W‖) ^ 2 := by
        gcongr
      linarith) s
  simpa only [ofReal_zero, add_zero] using h

end W2

/-! ### Taylor expansion at the saddle -/

section W3

variable {a : ℝ} {W : ℂ}

/-- **Taylor at `w₁`**: `|V(w₁ + s) − V(w₁) − V″(w₁)s²/2 − A₃s³| ≤ C₄s⁴` for `|s| ≤ r`, with
`V″(w₁) = −(1 + 2W)/(1 + W)`. -/
theorem n51_dv_taylor (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) :
    ∃ r > 0, ∃ C₄ ≥ 0, ∃ A3 : ℂ, ∀ s : ℝ, |s| ≤ r →
      ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
  have hA := n51_dw_arg hWi
  set R : ℝ := (π + arg W) / 2 with hRdef
  have hR : 0 < R := by simp only [R]; linarith
  set f : ℂ → ℂ := fun z ↦ n51_dV a (Complex.log W + z) with hf
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) R, |(Complex.log W + z).im| < π := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_im_le_norm z
    rw [abs_le] at h1
    rw [add_im, log_im, abs_lt]; constructor <;> linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R,
      HasDerivAt f (n51_dV1 a (Complex.log W + z)) z := fun z hz ↦ by
    have := (n51_dv_hasDeriv a (hstrip z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hdiff.continuousOn
  -- the derivatives at `0`
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n51_dV1 a (Complex.log W + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, n51_dV1,
      Complex.exp_log (n51_dw_ne hWi), show -Complex.log W - 2 * π * I * a -
        Complex.log (1 + W) = -(Complex.log W + 2 * π * I * a + Complex.log (1 + W)) by ring,
      n51_dw_crit ha0 ha1 hW hWi, neg_zero]
  have hD2 : iteratedDeriv 2 f 0 = -(1 + 2 * W) / (1 + W) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n51_dv1_hasDeriv a (hstrip 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      (Complex.log W))
    rw [mul_one] at this
    rw [show (fun z ↦ n51_dV1 a (Complex.log W + z)) = n51_dV1 a ∘ HAdd.hAdd (Complex.log W)
      from rfl, this.deriv]
    simp only [add_zero, Complex.exp_log (n51_dw_ne hWi)]
    have := n51_dw_one_ne hWi
    field_simp; ring
  refine ⟨R / 2, by positivity, 2 * |B| / R ^ 4, by positivity,
    iteratedDeriv 3 f 0 / 6, fun s hs ↦ ?_⟩
  have hz : ‖(s : ℂ)‖ ≤ R / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hT := norm_sub_taylor_le_of_sphere hR hdiff
    (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
    zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
    add_zero] at hT
  have e : f s - (f 0 + -(1 + 2 * W) / (1 + W) / ((Nat.succ 1 * 1 : ℕ) : ℂ) * s ^ 2 +
      iteratedDeriv 3 f 0 / ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) * s ^ 3) =
      n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - iteratedDeriv 3 f 0 / 6 * s ^ 3 := by
    simp only [hf, add_zero]; push_cast; ring
  rw [e] at hT
  refine hT.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, div_pow, show |s| ^ 4 = s ^ 4 by
    rw [pow_abs]; exact abs_of_nonneg (by positivity)]
  have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
  have hR4 : 0 < R ^ 4 := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr

end W3

end MockTheta.N51
