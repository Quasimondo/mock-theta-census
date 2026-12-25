module

public import MockTheta.N53VLi2
import Mathlib.Tactic

/-!
# v252 Lemma P342 (1a) (the volume), (1c), (1d): the volume `Vol(a)`

Notation of v252 §1 (`N53Base`): `W = W(a)` (`n46_W`), `w₀ = Log W = r₀ + iη₀`,
`V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`, `Vol(a) = −Im V(w₀(a))`, `φ = (1 + √5)/2`,
`L = log φ`, `Cl₂` the Clausen function (`V189.Cl2`).

* `n53_vv_log_sum`: `Log W + Log(1 + W) = 2πi(1 − a)`, hence `V′(w₀) = 0` (`n53_vv_crit`);
* `n53_vv_hasDerivAt_Vw0`: `d/da V(w₀(a)) = −2πi·w₀(a) = 2πη₀ − 2πi·r₀`, so `Vol′ = 2πr₀`,
  `(Re V(w₀))′ = 2πη₀`;
* `n53_vv_Vol_eq_BW`: `Vol(a) = −D(−W(a))`, `D(z) = Im Li₂(z) + arg(1 − z)·log|z|`
  (Bloch–Wigner);
* `n53_vv_V_half`: `V(w₀(½)) = −5π²/12 − i·Cl₂(π/3)`; the limits `V(w₀(a)) → −19π²/15`
  (`a → 0⁺`, through the reflection formula) and `→ −π²/15` (`a → 1⁻`);
* `n53_vv_Vol_one_sub`: `Vol(1 − a) = Vol(a)`;
* `n53_vv_Volc`: `Vol` extended by `0` at `0` and `1`; it is continuous and strictly concave on
  `[0, 1]`;
* `n53_vv_lemmaP342_1a`, `n53_vv_lemmaP342_1c`, `n53_vv_lemmaP342_1d`, `n53_vv_lemmaP342_1`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46

/-! ### Real-variable helpers -/

lemma n53_vv_monotoneOn {f f' : ℝ → ℝ} {p q : ℝ}
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo p q, 0 ≤ f' x) :
    MonotoneOn f (Ioo p q) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo p q)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (by rwa [interior_Ioo] at hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ioo] at hx; rw [(hd x hx).deriv]; exact hn x hx

lemma n53_vv_antitoneOn {f f' : ℝ → ℝ} {p q : ℝ}
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo p q, f' x ≤ 0) :
    AntitoneOn f (Ioo p q) := by
  have := n53_vv_monotoneOn (f := -f) (f' := -f') (fun x hx ↦ (hd x hx).neg)
    (fun x hx ↦ by simpa using hn x hx)
  intro x hx y hy hxy; simpa using this hx hy hxy

lemma n53_vv_strictMonoOn {f f' : ℝ → ℝ} {p q : ℝ}
    (hd : ∀ x ∈ Ioo p q, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Ioo p q, 0 < f' x) :
    StrictMonoOn f (Ioo p q) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo p q)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
  rw [interior_Ioo] at hx; rw [(hd x hx).deriv]; exact hn x hx

lemma n53_vv_ge_lim {f : ℝ → ℝ} {b c x : ℝ} (hf : MonotoneOn f (Ioo 0 b))
    (hl : Tendsto f (𝓝[>] 0) (𝓝 c)) (hx : x ∈ Ioo 0 b) : c ≤ f x := by
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  exact hf ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le

lemma n53_vv_le_lim {f : ℝ → ℝ} {b c x : ℝ} (hf : AntitoneOn f (Ioo 0 b))
    (hl : Tendsto f (𝓝[>] 0) (𝓝 c)) (hx : x ∈ Ioo 0 b) : f x ≤ c := by
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
  exact hf ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le

lemma n53_vv_const {f : ℝ → ℝ} {p q : ℝ} (hd : ∀ x ∈ Ioo p q, HasDerivAt f 0 x) {x y : ℝ}
    (hx : x ∈ Ioo p q) (hy : y ∈ Ioo p q) : f x = f y := by
  have h1 := n53_vv_monotoneOn (f' := fun _ ↦ 0) hd (fun _ _ ↦ le_rfl)
  have h2 := n53_vv_antitoneOn (f' := fun _ ↦ 0) hd (fun _ _ ↦ le_rfl)
  rcases le_total x y with h | h
  · exact le_antisymm (h1 hx hy h) (h2 hx hy h)
  · exact le_antisymm (h2 hy hx h) (h1 hy hx h)

/-! ### Real and imaginary parts of `V` -/

lemma n53_vv_im_V (a : ℝ) (w : ℂ) : (n53_V a w).im =
    -(w.re * w.im) - 2 * π * (a - 1) * w.re + (Li2c (-cexp w)).im := by
  rw [n53_V_eq]; simp [pow_two]; ring

lemma n53_vv_re_V (a : ℝ) (w : ℂ) : (n53_V a w).re =
    -((w.re ^ 2 - w.im ^ 2) / 2) + 2 * π * (a - 1) * w.im + (Li2c (-cexp w)).re := by
  rw [n53_V_eq]; simp [pow_two]

/-! ### The saddle `w₀` -/

lemma n53_vv_w0_eq (a : ℝ) : n53_w0 a = (n46_r0 a : ℂ) + (n46_eta0 a : ℂ) * I := by
  apply Complex.ext <;> simp [n53_w0, n46_r0, n46_eta0, Complex.log_re, Complex.log_im]

lemma n53_vv_w0_re (a : ℝ) : (n53_w0 a).re = n46_r0 a := by simp [n53_vv_w0_eq]

lemma n53_vv_w0_im (a : ℝ) : (n53_w0 a).im = n46_eta0 a := by simp [n53_vv_w0_eq]

lemma n53_vv_eta0_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < n46_eta0 a := by
  have him := n46_W_im_pos h0 h1
  have hn : 0 ≤ n46_eta0 a := Complex.arg_nonneg_iff.2 him.le
  have hne : n46_eta0 a ≠ 0 := fun h ↦ by
    have := (Complex.arg_eq_zero_iff.1 h).2; linarith
  exact lt_of_le_of_ne hn hne.symm

lemma n53_vv_eta0_lt {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n46_eta0 a < π :=
  lt_of_le_of_ne (Complex.arg_le_pi _) fun h ↦ by
    have := Complex.arg_eq_pi_iff.1 h; linarith [n46_W_im_pos h0 h1]

lemma n53_vv_one_add_W_im (a : ℝ) : (1 + n46_W a).im = (n46_W a).im := by simp

lemma n53_vv_one_add_W_slit {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 1 + n46_W a ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (by rw [n53_vv_one_add_W_im]; exact (n46_W_im_pos h0 h1).ne'))

/-- `Log W + Log(1 + W) = 2πi(1 − a)`. -/
theorem n53_vv_log_sum {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Complex.log (n46_W a) + Complex.log (1 + n46_W a) = 2 * π * (1 - a) * I := by
  have hW := n46_W_ne h0 h1
  have hW1 : 1 + n46_W a ≠ 0 := slitPlane_ne_zero (n53_vv_one_add_W_slit h0 h1)
  have hexp : cexp (Complex.log (n46_W a) + Complex.log (1 + n46_W a)) =
      cexp (2 * π * (1 - a) * I) := by
    rw [Complex.exp_add, Complex.exp_log hW, Complex.exp_log hW1,
      show n46_W a * (1 + n46_W a) = n46_W a ^ 2 + n46_W a by ring, n46_W_eq,
      show (2 * π * (1 - a) * I : ℂ) = -(2 * π * a * I) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him : (n46_W a).arg + (1 + n46_W a).arg = 2 * π * (1 - a) + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa [Complex.log_im] using this
  have hp1 := n53_vv_eta0_pos h0 h1
  have hp2 := n53_vv_eta0_lt h0 h1
  have hq1 : 0 < (1 + n46_W a).arg := by
    have := n53_vv_eta0_pos h0 h1
    have h' : 0 ≤ (1 + n46_W a).arg :=
      Complex.arg_nonneg_iff.2 (by rw [n53_vv_one_add_W_im]; exact (n46_W_im_pos h0 h1).le)
    refine lt_of_le_of_ne h' fun h ↦ ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    rw [n53_vv_one_add_W_im] at this; linarith [n46_W_im_pos h0 h1]
  have hq2 : (1 + n46_W a).arg < π :=
    lt_of_le_of_ne (Complex.arg_le_pi _) fun h ↦ by
      have := (Complex.arg_eq_pi_iff.1 h).2
      rw [n53_vv_one_add_W_im] at this; linarith [n46_W_im_pos h0 h1]
  have hpi := Real.pi_pos
  unfold n46_eta0 at hp1 hp2
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk, hk0]; simp

/-- `V′(w₀) = 0`. -/
theorem n53_vv_crit {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -n53_w0 a - 2 * π * I * (a - 1) - Complex.log (1 + cexp (n53_w0 a)) = 0 := by
  rw [n53_exp_w0 h0 h1]
  have := n53_vv_log_sum h0 h1
  unfold n53_w0
  linear_combination -this

lemma n53_vv_hasDerivAt_V_w0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt (n53_V a) 0 (n53_w0 a) := by
  have h := n53_vl_hasDerivAt_V a (w := n53_w0 a)
    (by rw [n53_exp_w0 h0 h1]; exact n53_vv_one_add_W_slit h0 h1)
  rwa [n53_vv_crit h0 h1] at h

/-- `d/da V(w₀(a)) = −2πi·w₀(a)`. -/
theorem n53_vv_hasDerivAt_Vw0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt (fun t ↦ n53_V t (n53_w0 t)) (-(2 * π * I * n53_w0 a)) a := by
  have hw : HasDerivAt n53_w0 (-(2 * π * I) * (1 + n46_W a) / (1 + 2 * n46_W a)) a :=
    n46_hasDerivAt_logW h0 h1
  have hA := (n53_vv_hasDerivAt_V_w0 h0 h1).comp a hw
  have hl : HasDerivAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ)) 1 a := by
    have := ((hasDerivAt_id' a).sub_const a).ofReal_comp
    simpa using this
  have hB := (hl.const_mul (2 * π * I)).mul hw
  have h := hA.sub hB
  have e : (fun t ↦ n53_V t (n53_w0 t)) =
      (n53_V a ∘ n53_w0) - fun t ↦ 2 * π * I * ((t - a : ℝ) : ℂ) * n53_w0 t := by
    funext t; simp only [Function.comp_apply, Pi.sub_apply, n53_V_eq]; push_cast; ring
  rw [e]; convert h using 1; simp

/-- `Vol′(a) = 2π·r₀(a)`. -/
theorem n53_vv_hasDerivAt_Vol {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt n53_Vol (2 * π * n46_r0 a) a := by
  have h := (n46_hasDerivAt_im (n53_vv_hasDerivAt_Vw0 h0 h1)).neg
  have e : -(-(2 * π * I * n53_w0 a)).im = 2 * π * n46_r0 a := by simp [n53_vv_w0_re]
  rw [e] at h
  exact h

/-- `(Re V(w₀(a)))′ = 2π·η₀(a)`. -/
theorem n53_vv_hasDerivAt_reV {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt (fun t ↦ (n53_V t (n53_w0 t)).re) (2 * π * n46_eta0 a) a := by
  have h := n46_hasDerivAt_re (n53_vv_hasDerivAt_Vw0 h0 h1)
  have e : (-(2 * π * I * n53_w0 a)).re = 2 * π * n46_eta0 a := by simp [n53_vv_w0_im]
  rw [e] at h
  exact h

/-- The Bloch–Wigner form: `Vol(a) = −D(−W)`, `D(z) = Im Li₂(z) + arg(1 − z)·log|z|`. -/
theorem n53_vv_Vol_eq_BW {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Vol a = -((Li2c (-n46_W a)).im +
      (1 - -n46_W a).arg * Real.log ‖-n46_W a‖) := by
  have hs : (n46_W a).arg + (1 + n46_W a).arg = 2 * π * (1 - a) := by
    have := congrArg Complex.im (n53_vv_log_sum h0 h1)
    simpa [Complex.log_im] using this
  rw [n53_Vol, n53_vv_im_V, n53_exp_w0 h0 h1, n53_vv_w0_re, n53_vv_w0_im, sub_neg_eq_add,
    norm_neg]
  unfold n46_r0 n46_eta0 at *
  have : (1 + n46_W a).arg = 2 * π * (1 - a) - (n46_W a).arg := by linarith
  rw [this]; ring

/-! ### Values -/

lemma n53_vv_w0_half : n53_w0 (1 / 2) = ((2 * π / 3 : ℝ) : ℂ) * I := by
  have h := n46_lemmaP342_1b
  rw [n53_vv_w0_eq, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2]; simp

/-- `V(w₀(½)) = −5π²/12 − i·Cl₂(π/3)`. -/
theorem n53_vv_V_half :
    n53_V (1 / 2) (n53_w0 (1 / 2)) = -(5 * π ^ 2 / 12 : ℝ) - (Cl2 (π / 3) : ℂ) * I := by
  have hx0 : (0 : ℝ) < 5 * π / 3 := by positivity
  have hx2 : 5 * π / 3 < 2 * π := by linarith [Real.pi_pos]
  have he : -cexp (((2 * π / 3 : ℝ) : ℂ) * I) = cexp (((5 * π / 3 : ℝ) : ℂ) * I) := by
    rw [show (((5 * π / 3 : ℝ) : ℂ) * I) = ((2 * π / 3 : ℝ) : ℂ) * I + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hL : Li2c (cexp (((5 * π / 3 : ℝ) : ℂ) * I)) =
      Cc2 (5 * π / 3) + Cl2 (5 * π / 3) * I := by
    rw [Li2c_eq_Li2 (by rw [Complex.norm_exp_ofReal_mul_I]) (exp_ne_one hx0 hx2), Li2_exp]
  have hC : Cc2 (5 * π / 3) = π ^ 2 / 36 := by
    rw [Cc2_eq hx0.le hx2.le]; ring
  have hS : Cl2 (5 * π / 3) = -Cl2 (π / 3) := by
    rw [show 5 * π / 3 = -(π / 3) + 2 * π by ring, Cl2_periodic, Cl2_neg]
  rw [n53_V_eq, n53_vv_w0_half, he, hL, hC, hS]
  push_cast
  ring_nf; rw [I_sq]; ring

/-- `Vol(½) = Cl₂(π/3)`. -/
theorem n53_vv_Vol_half : n53_Vol (1 / 2) = Cl2 (π / 3) := by
  rw [n53_Vol, n53_vv_V_half]
  simp only [sub_im, neg_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]; ring

theorem n53_vv_reV_half : (n53_V (1 / 2) (n53_w0 (1 / 2))).re = -(5 * π ^ 2 / 12) := by
  rw [n53_vv_V_half]
  simp only [sub_re, neg_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring

/-! ### Limits at `0⁺` and `1⁻` -/

lemma n53_vv_gold_eq : ((1 + √5) / 2 : ℝ) = Real.goldenRatio := rfl

/-- The reflected form `V(w₀) = −w₀² − 2πi(a − 1)w₀ − π²/6 − Li₂(−1/W)`. -/
lemma n53_vv_V_reflect {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_V a (n53_w0 a) = -(n53_w0 a) ^ 2 - 2 * π * I * (a - 1) * n53_w0 a - π ^ 2 / 6 -
      Li2c (-(n46_W a)⁻¹) := by
  have hw : |(n53_w0 a).im| < π := by
    rw [n53_vv_w0_im, abs_of_pos (n53_vv_eta0_pos h0 h1)]; exact n53_vv_eta0_lt h0 h1
  have h := MockTheta.N49.n49_Li2c_reflect hw
  rw [Complex.exp_neg, n53_exp_w0 h0 h1] at h
  rw [n53_V_eq, n53_exp_w0 h0 h1]; linear_combination h

lemma n53_vv_tendsto_w0_zero :
    Tendsto n53_w0 (𝓝[>] 0) (𝓝 ((Real.log Real.goldenRatio : ℂ) + π * I)) := by
  have h := n46_lemmaP342_1b
  have hr := h.2.2.2.2.1
  have he := h.2.2.2.2.2.2.1
  rw [n53_vv_gold_eq] at hr
  have : Tendsto (fun a ↦ (n46_r0 a : ℂ) + (n46_eta0 a : ℂ) * I) (𝓝[>] 0)
      (𝓝 ((Real.log Real.goldenRatio : ℂ) + π * I)) :=
    ((continuous_ofReal.tendsto _).comp hr).add
      (((continuous_ofReal.tendsto _).comp he).mul_const I)
  exact this.congr fun a ↦ (n53_vv_w0_eq a).symm

lemma n53_vv_tendsto_w0_one :
    Tendsto n53_w0 (𝓝[<] 1) (𝓝 (-(Real.log Real.goldenRatio : ℂ))) := by
  have h := n46_lemmaP342_1b
  have hr := h.2.2.2.2.2.1
  have he := h.2.2.2.2.2.2.2.1
  rw [n53_vv_gold_eq] at hr
  have : Tendsto (fun a ↦ (n46_r0 a : ℂ) + (n46_eta0 a : ℂ) * I) (𝓝[<] 1)
      (𝓝 ((-Real.log Real.goldenRatio : ℝ) + ((0 : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto _).comp hr).add
      (((continuous_ofReal.tendsto _).comp he).mul_const I)
  simp only [ofReal_neg, ofReal_zero, zero_mul, add_zero] at this
  exact this.congr fun a ↦ (n53_vv_w0_eq a).symm

/-- `V(w₀(a)) → −19π²/15` as `a → 0⁺`. -/
theorem n53_vv_tendsto_V_zero :
    Tendsto (fun a ↦ n53_V a (n53_w0 a)) (𝓝[>] 0) (𝓝 ((-(19 * π ^ 2 / 15) : ℝ) : ℂ)) := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφi : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ1
  -- `−1/W → 1/φ`
  have hW : Tendsto (fun a ↦ -(n46_W a)⁻¹) (𝓝[>] 0) (𝓝 ((Real.goldenRatio⁻¹ : ℝ) : ℂ)) := by
    have h := n46_W_tendsto_zero
    rw [show ((-1 - √5) / 2 : ℝ) = -Real.goldenRatio by rw [← n53_vv_gold_eq]; ring] at h
    have h2 := (h.inv₀ (by rw [Complex.ofReal_ne_zero]; linarith)).neg
    convert h2 using 2; push_cast; rw [inv_neg, neg_neg]
  have hc : ContinuousAt Li2c ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    refine n53_vl_continuousAt (mem_slitPlane_iff.2 (Or.inl ?_))
    simp only [sub_re, one_re, ofReal_re, sub_pos]; exact hφi
  have hab : |Real.goldenRatio⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.2 hφ)]; exact hφi.le
  have hL : Li2c ((Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((π ^ 2 / 10 - Real.log Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
    rw [n53_vl_ofReal hab, Li2R_inv_gold]
  have hlim := (((n53_vv_tendsto_w0_zero.pow 2).neg.sub
      (((tendsto_const_nhds (x := 2 * π * I)).mul
        (((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).sub_const 1)).mul
        n53_vv_tendsto_w0_zero)).sub_const ((π : ℂ) ^ 2 / 6)).sub (hc.tendsto.comp hW)
  rw [hL] at hlim
  have hev : (fun a ↦ n53_V a (n53_w0 a)) =ᶠ[𝓝[>] 0] fun a ↦ -(n53_w0 a) ^ 2 -
      2 * π * I * ((a : ℂ) - 1) * n53_w0 a - π ^ 2 / 6 - Li2c (-(n46_W a)⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact n53_vv_V_reflect ha.1 ha.2
  refine (hlim.congr' ?_).trans_eq ?_
  · filter_upwards [hev] with a h
    simp only [Function.comp_apply]; exact h.symm
  · push_cast; ring_nf; rw [I_sq]; ring

/-- `V(w₀(a)) → −π²/15` as `a → 1⁻`. -/
theorem n53_vv_tendsto_V_one :
    Tendsto (fun a ↦ n53_V a (n53_w0 a)) (𝓝[<] 1) (𝓝 ((-(π ^ 2 / 15) : ℝ) : ℂ)) := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφi : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ1
  have hW : Tendsto (fun a ↦ -n46_W a) (𝓝[<] 1) (𝓝 ((-Real.goldenRatio⁻¹ : ℝ) : ℂ)) := by
    have h := n46_W_tendsto_one
    rw [show ((√5 - 1) / 2 : ℝ) = Real.goldenRatio⁻¹ by
      rw [Real.inv_goldenRatio, Real.goldenConj]; ring] at h
    have := h.neg
    convert this using 2; push_cast; ring
  have hc : ContinuousAt Li2c ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    refine n53_vl_continuousAt (mem_slitPlane_iff.2 (Or.inl ?_))
    simp only [sub_re, one_re, ofReal_re]; linarith [inv_pos.2 hφ]
  have hab : |-Real.goldenRatio⁻¹| ≤ 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.2 hφ)]; exact hφi.le
  have hL : Li2c ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((Real.log Real.goldenRatio ^ 2 / 2 - π ^ 2 / 15 : ℝ) : ℂ) := by
    rw [n53_vl_ofReal hab, MockTheta.Z8.z8_Li2R_neg_inv_gold]
  have hlim := (((n53_vv_tendsto_w0_one.pow 2).div_const 2).neg.sub
      (((tendsto_const_nhds (x := 2 * π * I)).mul
        (((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).sub_const 1)).mul
        n53_vv_tendsto_w0_one)).add (hc.tendsto.comp hW)
  rw [hL] at hlim
  have hev : (fun a ↦ n53_V a (n53_w0 a)) =ᶠ[𝓝[<] 1] fun a ↦ -(n53_w0 a ^ 2 / 2) -
      2 * π * I * ((a : ℂ) - 1) * n53_w0 a + Li2c (-n46_W a) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
    rw [n53_V_eq, n53_exp_w0 ha.1 ha.2]
  refine (hlim.congr' ?_).trans_eq ?_
  · filter_upwards [hev] with a h
    simp only [Function.comp_apply]; exact h.symm
  · push_cast; ring

lemma n53_vv_tendsto_Vol_zero : Tendsto n53_Vol (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_im.tendsto _).comp n53_vv_tendsto_V_zero).neg
  rw [Complex.ofReal_im, neg_zero] at h
  exact h

lemma n53_vv_tendsto_Vol_one : Tendsto n53_Vol (𝓝[<] 1) (𝓝 0) := by
  have h := ((continuous_im.tendsto _).comp n53_vv_tendsto_V_one).neg
  rw [Complex.ofReal_im, neg_zero] at h
  exact h

lemma n53_vv_tendsto_reV_zero :
    Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[>] 0) (𝓝 (-(19 * π ^ 2 / 15))) := by
  have h := (continuous_re.tendsto _).comp n53_vv_tendsto_V_zero
  rw [Complex.ofReal_re] at h
  exact h

lemma n53_vv_tendsto_reV_one :
    Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[<] 1) (𝓝 (-(π ^ 2 / 15))) := by
  have h := (continuous_re.tendsto _).comp n53_vv_tendsto_V_one
  rw [Complex.ofReal_re] at h
  exact h

/-! ### Monotonicity facts for `r₀`, `η₀` -/

lemma n53_vv_r0_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n46_r0 a ≤ Real.log Real.goldenRatio := by
  have h := n46_lemmaP342_1b
  have hl := h.2.2.2.2.1
  rw [n53_vv_gold_eq] at hl
  exact n53_vv_le_lim (b := 1) (fun x hx y hy hxy ↦ h.2.2.1.antitoneOn hx hy hxy) hl
    ⟨h0, h1⟩

lemma n53_vv_r0_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -Real.log Real.goldenRatio ≤ n46_r0 a := by
  have := n53_vv_r0_le (a := 1 - a) (by linarith) (by linarith)
  rw [(n46_lemmaP342_1a h0 h1).2.2.2.1] at this; linarith

lemma n53_vv_r0_nonneg {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 2) : 0 ≤ n46_r0 a := by
  have h := n46_lemmaP342_1b
  rw [← h.2.2.2.2.2.2.2.2.1]
  exact h.2.2.1.antitoneOn ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1

lemma n53_vv_r0_nonpos {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1) : n46_r0 a ≤ 0 := by
  have h := n46_lemmaP342_1b
  rw [← h.2.2.2.2.2.2.2.2.1]
  exact h.2.2.1.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h0

lemma n53_vv_eta0_ge {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 2) : 2 * π / 3 ≤ n46_eta0 a := by
  have h := n46_lemmaP342_1b
  rw [← h.2.2.2.2.2.2.2.2.2]
  exact h.2.2.2.1.antitoneOn ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1

lemma n53_vv_eta0_le {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1) : n46_eta0 a ≤ 2 * π / 3 := by
  have h := n46_lemmaP342_1b
  rw [← h.2.2.2.2.2.2.2.2.2]
  exact h.2.2.2.1.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h0

lemma n53_vv_norm_W_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ‖n46_W a‖ ≤ Real.goldenRatio := by
  have := Real.exp_le_exp.2 (n53_vv_r0_le h0 h1)
  rwa [n46_r0, Real.exp_log (norm_pos_iff.2 (n46_W_ne h0 h1)),
    Real.exp_log Real.goldenRatio_pos] at this

/-! ### Symmetry and the extension to `[0, 1]` -/

/-- `Vol(1 − a) = Vol(a)`. -/
theorem n53_vv_Vol_one_sub {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n53_Vol (1 - a) = n53_Vol a := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ n53_Vol (1 - t) - n53_Vol t) 0 x := by
    intro x hx
    have h1 := (n53_vv_hasDerivAt_Vol (a := 1 - x) (by linarith [hx.2]) (by linarith [hx.1])).comp
      x ((hasDerivAt_id' x).const_sub 1)
    have h2 : HasDerivAt (fun t ↦ n53_Vol (1 - t) - n53_Vol t) _ x :=
      h1.sub (n53_vv_hasDerivAt_Vol hx.1 hx.2)
    convert h2 using 1
    rw [(n46_lemmaP342_1a hx.1 hx.2).2.2.2.1]; ring
  have := n53_vv_const hd ⟨h0, h1⟩ (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
  norm_num at this; linarith

/-- `Vol` extended by `0` at the end points. -/
def n53_vv_Volc (a : ℝ) : ℝ := if a ∈ Ioo 0 1 then n53_Vol a else 0

lemma n53_vv_Volc_eq {a : ℝ} (h : a ∈ Ioo 0 1) : n53_vv_Volc a = n53_Vol a := ite_eq_left h

lemma n53_vv_Volc_zero : n53_vv_Volc 0 = 0 := ite_eq_right (by simp)

lemma n53_vv_Volc_one : n53_vv_Volc 1 = 0 := ite_eq_right (by simp)

lemma n53_vv_Volc_hasDerivAt {a : ℝ} (h : a ∈ Ioo 0 1) :
    HasDerivAt n53_vv_Volc (2 * π * n46_r0 a) a := by
  refine (n53_vv_hasDerivAt_Vol h.1 h.2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds h] with x hx using n53_vv_Volc_eq hx

lemma n53_vv_Volc_continuousOn : ContinuousOn n53_vv_Volc (Icc 0 1) := by
  intro x hx
  rcases hx.1.lt_or_eq with h0 | h0
  · rcases hx.2.lt_or_eq with h1 | h1
    · exact (n53_vv_Volc_hasDerivAt ⟨h0, h1⟩).continuousAt.continuousWithinAt
    · subst h1
      rw [continuousWithinAt_Icc_iff_Iic (by norm_num), ← continuousWithinAt_Iio_iff_Iic,
        ContinuousWithinAt, n53_vv_Volc_one]
      refine n53_vv_tendsto_Vol_one.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
      exact (n53_vv_Volc_eq ha).symm
  · subst h0
    rw [continuousWithinAt_Icc_iff_Ici (by norm_num), ← continuousWithinAt_Ioi_iff_Ici,
      ContinuousWithinAt, n53_vv_Volc_zero]
    refine n53_vv_tendsto_Vol_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact (n53_vv_Volc_eq ha).symm

/-- `Vol` is strictly concave on `[0, 1]`. -/
theorem n53_vv_Volc_strictConcaveOn : StrictConcaveOn ℝ (Icc 0 1) n53_vv_Volc := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) n53_vv_Volc_continuousOn ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(n53_vv_Volc_hasDerivAt hx).deriv, (n53_vv_Volc_hasDerivAt hy).deriv]
  have := n46_lemmaP342_1b.2.2.1 hx hy hxy
  nlinarith [Real.pi_pos]

/-! ### The bounds -/

lemma n53_vv_Cl2_pos : 1 ≤ Cl2 (π / 3) := by
  rw [← MockTheta.V210.Vcl_eq]; exact MockTheta.V210.Vcl_ge

lemma n53_vv_Cl2_le : Cl2 (π / 3) ≤ 1.01496 := by
  rw [← MockTheta.V210.Vcl_eq]; exact MockTheta.V210.Vcl_le'

/-- `2Cl₂(π/3)·min(a, 1 − a) ≤ Vol(a)`. -/
theorem n53_vv_Vol_lower {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    2 * Cl2 (π / 3) * min a (1 - a) ≤ n53_Vol a := by
  have hc := n53_vv_Volc_strictConcaveOn.concaveOn
  have hh : n53_vv_Volc (1 / 2) = Cl2 (π / 3) := by
    rw [n53_vv_Volc_eq (by norm_num), n53_vv_Vol_half]
  rw [← n53_vv_Volc_eq ⟨h0, h1⟩]
  rcases le_total a (1 / 2) with h | h
  · have := hc.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
      (show 0 ≤ 1 - 2 * a by linarith) (show 0 ≤ 2 * a by linarith)
      (show 1 - 2 * a + 2 * a = 1 by ring)
    simp only [smul_eq_mul, n53_vv_Volc_zero, hh] at this
    rw [min_eq_left (by linarith)]
    convert this using 2 <;> ring
  · have := hc.2 (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (show 0 ≤ 2 * (1 - a) by linarith) (show 0 ≤ 2 * a - 1 by linarith)
      (show 2 * (1 - a) + (2 * a - 1) = 1 by ring)
    simp only [smul_eq_mul, n53_vv_Volc_one, hh] at this
    rw [min_eq_right (by linarith)]
    convert this using 2 <;> ring

lemma n53_vv_Vol_upper_aux {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Vol a ≤ 2 * π * Real.log Real.goldenRatio * a := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ n53_Vol t - 2 * π * Real.log
      Real.goldenRatio * t) (2 * π * n46_r0 x - 2 * π * Real.log Real.goldenRatio) x :=
    fun x hx ↦ by
      have := (n53_vv_hasDerivAt_Vol hx.1 hx.2).sub ((hasDerivAt_id' x).const_mul
        (2 * π * Real.log Real.goldenRatio))
      convert this using 1; ring
  have hanti := n53_vv_antitoneOn hd fun x hx ↦ by
    nlinarith [n53_vv_r0_le hx.1 hx.2, Real.pi_pos]
  have hl : Tendsto (fun t ↦ n53_Vol t - 2 * π * Real.log Real.goldenRatio * t) (𝓝[>] 0)
      (𝓝 (0 - 2 * π * Real.log Real.goldenRatio * 0)) :=
    n53_vv_tendsto_Vol_zero.sub (((continuous_id.tendsto 0).mono_left
      nhdsWithin_le_nhds).const_mul _)
  have := n53_vv_le_lim hanti hl ⟨h0, h1⟩
  simp at this; linarith

/-- `Vol(a) ≤ 2π·log φ·min(a, 1 − a)`. -/
theorem n53_vv_Vol_upper {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Vol a ≤ 2 * π * Real.log Real.goldenRatio * min a (1 - a) := by
  rcases le_total a (1 - a) with h | h
  · rw [min_eq_left h]; exact n53_vv_Vol_upper_aux h0 h1
  · rw [min_eq_right h, ← n53_vv_Vol_one_sub h0 h1]
    exact n53_vv_Vol_upper_aux (by linarith) (by linarith)

lemma n53_vv_Vol_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < n53_Vol a := by
  have := n53_vv_Vol_lower h0 h1
  have : 0 < min a (1 - a) := lt_min h0 (by linarith)
  nlinarith [n53_vv_Cl2_pos]

/-- `Vol(a) ≤ Vol(½) = Cl₂(π/3)`. -/
theorem n53_vv_Vol_le_half {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n53_Vol a ≤ Cl2 (π / 3) := by
  have hc := n53_vv_Volc_strictConcaveOn.concaveOn
  have key : ∀ x, 0 < x → x ≤ 1 / 2 → n53_Vol x ≤ Cl2 (π / 3) := by
    intro x hx0 hx1
    have hmono : MonotoneOn n53_Vol (Ioc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
        (fun y hy ↦ (n53_vv_hasDerivAt_Vol hy.1 (by linarith [hy.2])).continuousAt
          |>.continuousWithinAt) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [interior_Ioc] at hy
        exact (n53_vv_hasDerivAt_Vol hy.1 (by linarith [hy.2])).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Ioc] at hy
        rw [(n53_vv_hasDerivAt_Vol hy.1 (by linarith [hy.2])).deriv]
        nlinarith [n53_vv_r0_nonneg hy.1 hy.2.le, Real.pi_pos]
    have := hmono ⟨hx0, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
    rwa [n53_vv_Vol_half] at this
  rcases le_total a (1 / 2) with h | h
  · exact key a h0 h
  · rw [← n53_vv_Vol_one_sub h0 h1]; exact key (1 - a) (by linarith) (by linarith)

/-- `Re V(w₀(a))` is strictly increasing on `(0, 1)`. -/
theorem n53_vv_reV_strictMonoOn :
    StrictMonoOn (fun a ↦ (n53_V a (n53_w0 a)).re) (Ioo 0 1) :=
  n53_vv_strictMonoOn (fun x hx ↦ n53_vv_hasDerivAt_reV hx.1 hx.2)
    fun x hx ↦ by nlinarith [n53_vv_eta0_pos hx.1 hx.2, Real.pi_pos]

lemma n53_vv_reV_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -(19 * π ^ 2 / 15) ≤ (n53_V a (n53_w0 a)).re :=
  n53_vv_ge_lim (f := fun a ↦ (n53_V a (n53_w0 a)).re) n53_vv_reV_strictMonoOn.monotoneOn
    n53_vv_tendsto_reV_zero ⟨h0, h1⟩

lemma n53_vv_reV_ge_half {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1) :
    -(5 * π ^ 2 / 12) ≤ (n53_V a (n53_w0 a)).re := by
  rw [← n53_vv_reV_half]
  exact n53_vv_reV_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h0

/-- `Re V(w₀(¼)) ≥ −14π²/15`. -/
theorem n53_vv_reV_quarter : -(14 * π ^ 2 / 15) ≤ (n53_V (1 / 4) (n53_w0 (1 / 4))).re := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun t ↦ (n53_V t (n53_w0 t)).re -
      4 * π ^ 2 / 3 * t) (2 * π * n46_eta0 x - 4 * π ^ 2 / 3) x := fun x hx ↦ by
    have := (n53_vv_hasDerivAt_reV hx.1 (by linarith [hx.2])).sub
      ((hasDerivAt_id' x).const_mul (4 * π ^ 2 / 3))
    convert this using 1; ring
  have hmono := n53_vv_monotoneOn hd fun x hx ↦ by
    nlinarith [n53_vv_eta0_ge hx.1 hx.2.le, Real.pi_pos]
  have hl : Tendsto (fun t ↦ (n53_V t (n53_w0 t)).re - 4 * π ^ 2 / 3 * t) (𝓝[>] 0)
      (𝓝 (-(19 * π ^ 2 / 15) - 4 * π ^ 2 / 3 * 0)) :=
    n53_vv_tendsto_reV_zero.sub (((continuous_id.tendsto 0).mono_left
      nhdsWithin_le_nhds).const_mul _)
  have := n53_vv_ge_lim hmono hl (show (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) by norm_num)
  linarith

lemma n53_vv_reV_ge_quarter {a : ℝ} (h0 : 1 / 4 ≤ a) (h1 : a < 1) :
    -(14 * π ^ 2 / 15) ≤ (n53_V a (n53_w0 a)).re :=
  n53_vv_reV_quarter.trans
    (n53_vv_reV_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h0)

/-! ### (1d) -/

lemma n53_vv_im_W_one_sub {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (n46_W (1 - a)).im = (n46_W a).im := by
  rw [(n46_lemmaP342_1a h0 h1).1]; simp

lemma n53_vv_ImW_small {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 4) :
    0.59 * n53_Vol a ≤ (n46_W a).im := by
  have h1' : a < 1 := by linarith
  have him := n46_W_im_pos h0 h1'
  have hs : 4 * a ≤ Real.sin (2 * π * a) := by
    have := Real.mul_le_sin (x := 2 * π * a) (by positivity) (by nlinarith [Real.pi_pos])
    have e : 2 / π * (2 * π * a) = 4 * a := by field_simp; ring
    linarith
  have hrel : (1 + 2 * (n46_W a).re) * (n46_W a).im = -Real.sin (2 * π * a) := by
    have := congrArg Complex.im (n46_W_eq a)
    rw [n46_e_im] at this
    simp only [add_im, pow_two, mul_im] at this
    linarith
  have hre : |1 + 2 * (n46_W a).re| ≤ √5 := by
    have := (abs_re_le_norm (1 + 2 * n46_W a)).trans (n46_norm_one_add_two_W a).2
    simpa using this
  have h4 : 4 * a ≤ √5 * (n46_W a).im := by
    have : Real.sin (2 * π * a) = |1 + 2 * (n46_W a).re| * (n46_W a).im := by
      rw [← abs_of_pos him, ← abs_mul, hrel, abs_neg, abs_of_nonneg (by linarith)]
    rw [this] at hs
    nlinarith
  have hV := n53_vv_Vol_upper h0 h1'
  rw [min_eq_left (by linarith)] at hV
  have hL := MockTheta.V189.log_gold_le
  have hL0 : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have h5 := MockTheta.V189.sqrt5_bounds
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hprod : π * Real.log Real.goldenRatio * √5 ≤ 3.1416 * 0.48133 * 2.2362 := by
    have := mul_le_mul hpi.le hL hL0.le (by norm_num)
    exact mul_le_mul this h5.2 (by positivity) (by norm_num)
  have h5p : 0 < √5 := by positivity
  have : 0.59 * n53_Vol a * √5 ≤ √5 * (n46_W a).im := by
    have : 0.59 * n53_Vol a * √5 ≤ 0.59 * (2 * π * Real.log Real.goldenRatio * a) * √5 := by
      gcongr
    nlinarith
  nlinarith

lemma n53_vv_ImW_mid {a : ℝ} (h0 : 1 / 4 ≤ a) (h1 : a ≤ 3 / 4) : 0.6 ≤ (n46_W a).im := by
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have him := n46_W_im_pos ha0 ha1
  set c := Real.cos (2 * π * a)
  have hc0 : c ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  set ζ := 1 + 2 * n46_W a
  have hsq : ζ ^ 2 = 1 + 4 * cexp (-(2 * π * a * I)) := n46_one_add_two_W_sq a
  set n := ‖1 + 4 * cexp (-(2 * π * a * I))‖
  have hn0 : 0 ≤ n := norm_nonneg _
  have hn2 : n ^ 2 = 17 + 8 * c := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_im, one_im,
      mul_im, zero_add, n46_e_re, n46_e_im]
    have := Real.sin_sq_add_cos_sq (2 * π * a)
    simp only [c]; nlinarith
  have hnz : ‖ζ‖ ^ 2 = n := by rw [← norm_pow, hsq]
  have hre2 : (ζ ^ 2).re = 1 + 4 * c := by
    rw [hsq]; simp [n46_e_re, c]
  have hzim : ζ.im = 2 * (n46_W a).im := by simp [ζ]
  have hnorm : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2' : (ζ ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 := by simp [pow_two]
  have key : 2 * ζ.im ^ 2 = n - 1 - 4 * c := by nlinarith
  have hb : 3.12 ≤ n - 1 - 4 * c := by nlinarith
  rw [hzim] at key
  nlinarith

lemma n53_vv_ImW_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0.59 * n53_Vol a ≤ (n46_W a).im := by
  rcases le_total a (1 / 4) with h | h
  · exact n53_vv_ImW_small h0 h
  rcases le_total a (3 / 4) with h' | h'
  · have := n53_vv_ImW_mid h h'
    have := n53_vv_Vol_le_half h0 h1
    have := n53_vv_Cl2_le
    linarith
  · have := n53_vv_ImW_small (a := 1 - a) (by linarith) (by linarith)
    rwa [n53_vv_Vol_one_sub h0 h1, n53_vv_im_W_one_sub h0 h1] at this

lemma n53_vv_log_gold_lt_one : Real.log Real.goldenRatio < 1 := by
  have := MockTheta.V189.log_gold_le; linarith

/-- `dist(w₀(a), Q) ≥ log φ`, `Q = {Re w ≤ 0, Im w ≥ π}`. -/
theorem n53_vv_dist_Q {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {q : ℂ} (hq1 : q.re ≤ 0)
    (hq2 : π ≤ q.im) : Real.log Real.goldenRatio ≤ ‖n53_w0 a - q‖ := by
  have hL := MockTheta.V189.log_gold_le
  rcases le_total (1 / 2) a with h | h
  · have he := n53_vv_eta0_le h h1
    have := abs_im_le_norm (n53_w0 a - q)
    rw [sub_im, n53_vv_w0_im] at this
    have h3 : π / 3 ≤ |n46_eta0 a - q.im| := by
      rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
    linarith [Real.pi_gt_three]
  · have hr := n53_vv_r0_nonneg h0 h
    have hη := n53_vv_eta0_lt h0 h1
    -- `|w₀ − q| ≥ |w₀ − iπ|`
    have hsq : ‖n53_w0 a - π * I‖ ^ 2 ≤ ‖n53_w0 a - q‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, sub_im, n53_vv_w0_re, n53_vv_w0_im, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im]
      nlinarith
    have hle : ‖n53_w0 a - π * I‖ ≤ ‖n53_w0 a - q‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    refine le_trans ?_ hle
    -- `e^{|z|} − 1 ≥ |e^z − 1| = |1 + W| ≥ 1/φ`
    have hz := n53_vl_norm_exp_sub_one (n53_w0 a - π * I)
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, n53_exp_w0 h0 h1,
      show n46_W a / -1 - 1 = -(1 + n46_W a) by ring, norm_neg] at hz
    have hW := n53_vv_norm_W_le h0 h1
    have hm := n46_norm_W_mul a
    have hWp : 0 < ‖n46_W a‖ := norm_pos_iff.2 (n46_W_ne h0 h1)
    have hφ := Real.goldenRatio_pos
    have h1W : Real.goldenRatio⁻¹ ≤ ‖1 + n46_W a‖ := by
      rw [show ‖1 + n46_W a‖ = ‖n46_W a‖⁻¹ by field_simp; linarith]
      exact inv_anti₀ hWp hW
    have hgold : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
      rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
    rw [Real.log_le_iff_le_exp hφ]
    linarith

/-! ### The tagged statements -/

/-- **v252 Lemma P342 (1a)**, with the volume. For `0 < a < 1`: `W(1 − a) = −1 − conj W(a)`
`= conj W₁(a)`, `|W(1 − a)| = |W(a)|⁻¹`, `r₀(1 − a) = −r₀(a)`, `w₁(a) = conj w₀(1 − a)`,
`r₁(a) = −r₀(a)`, `η₁(a) = −η₀(1 − a)`, and `Vol(1 − a) = Vol(a)`.

[formalises: v252 Lemma P342 (1a)]

Scope: `W = n46_W`, `w₀ = Log W`, `w₁ = Log W₁`, `r₁ = log|W₁|`, `η₁ = arg W₁`,
`Vol = n53_Vol = −Im V(w₀)` (equal to `−D(−W)`, `n53_vv_Vol_eq_BW`). The symmetry of the volume
is proved through `Vol′ = 2πr₀` and `r₀(1 − a) = −r₀(a)` instead of the Bloch–Wigner identity
`D(1 − z) = −D(z)`. -/
theorem n53_vv_lemmaP342_1a {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (n46_W (1 - a) = -1 - conj (n46_W a) ∧ n46_W (1 - a) = conj (n46_W1 a) ∧
    ‖n46_W (1 - a)‖ = ‖n46_W a‖⁻¹ ∧ n46_r0 (1 - a) = -n46_r0 a ∧
    Complex.log (n46_W1 a) = conj (Complex.log (n46_W (1 - a))) ∧
    Real.log ‖n46_W1 a‖ = -n46_r0 a ∧ (n46_W1 a).arg = -n46_eta0 (1 - a)) ∧
    n53_Vol (1 - a) = n53_Vol a :=
  ⟨n46_lemmaP342_1a h0 h1, n53_vv_Vol_one_sub h0 h1⟩

/-- **v252 Lemma P342 (1c).** For `0 < a < 1`: `d/da V(w₀(a)) = 2πη₀(a) − 2πi·r₀(a)`,
`Vol′(a) = 2πr₀(a)`, `Vol″(a) = 2πr₀′(a) < 0`; `Vol → 0` at `0⁺` and `1⁻`, `Vol′ → 2π log φ` at
`0⁺`; `Vol` extended by `0` (`n53_vv_Volc`) is continuous and strictly concave on `[0, 1]`;
`Vol(½) = Cl₂(π/3)`; `2Cl₂(π/3)·min(a, 1 − a) ≤ Vol(a) ≤ 2π log φ·min(a, 1 − a)`;
`Re V(w₀(a))` increases strictly from `−19π²/15` (`a → 0⁺`) to `−π²/15` (`a → 1⁻`), with
`Re V(w₀(½)) = −5π²/12` and `Re V(w₀(¼)) ≥ −14π²/15`.

[formalises: v252 Lemma P342 (1c)]

Scope: `V = n53_V a`, `w₀ = n53_w0`, `Vol = n53_Vol`, `Cl₂ = V189.Cl2`, `φ = goldenRatio`;
`Vol″` is the derivative of `deriv n53_Vol`; the end values are one-sided limits, and
concavity on `[0, 1]` is stated for the extension `n53_vv_Volc`. -/
theorem n53_vv_lemmaP342_1c :
    (∀ a : ℝ, 0 < a → a < 1 →
      HasDerivAt (fun t ↦ n53_V t (n53_w0 t)) (2 * π * n46_eta0 a - 2 * π * n46_r0 a * I) a ∧
      HasDerivAt n53_Vol (2 * π * n46_r0 a) a ∧
      HasDerivAt (deriv n53_Vol)
        (2 * π * (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2)) a ∧
      2 * π * (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) < 0 ∧
      2 * Cl2 (π / 3) * min a (1 - a) ≤ n53_Vol a ∧
      n53_Vol a ≤ 2 * π * Real.log Real.goldenRatio * min a (1 - a)) ∧
    Tendsto n53_Vol (𝓝[>] 0) (𝓝 0) ∧ Tendsto n53_Vol (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (deriv n53_Vol) (𝓝[>] 0) (𝓝 (2 * π * Real.log Real.goldenRatio)) ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, n53_vv_Volc a = n53_Vol a) ∧ n53_vv_Volc 0 = 0 ∧
    n53_vv_Volc 1 = 0 ∧ ContinuousOn n53_vv_Volc (Icc 0 1) ∧
    StrictConcaveOn ℝ (Icc 0 1) n53_vv_Volc ∧ n53_Vol (1 / 2) = Cl2 (π / 3) ∧
    StrictMonoOn (fun a ↦ (n53_V a (n53_w0 a)).re) (Ioo 0 1) ∧
    Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[>] 0) (𝓝 (-(19 * π ^ 2 / 15))) ∧
    Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[<] 1) (𝓝 (-(π ^ 2 / 15))) ∧
    (n53_V (1 / 2) (n53_w0 (1 / 2))).re = -(5 * π ^ 2 / 12) ∧
    -(14 * π ^ 2 / 15) ≤ (n53_V (1 / 4) (n53_w0 (1 / 4))).re := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv n53_Vol x = 2 * π * n46_r0 x := fun x hx ↦
    (n53_vv_hasDerivAt_Vol hx.1 hx.2).deriv
  refine ⟨fun a h0 h1 ↦ ⟨?_, n53_vv_hasDerivAt_Vol h0 h1, ?_, ?_, n53_vv_Vol_lower h0 h1,
    n53_vv_Vol_upper h0 h1⟩, n53_vv_tendsto_Vol_zero, n53_vv_tendsto_Vol_one, ?_,
    fun a ha ↦ n53_vv_Volc_eq ha, n53_vv_Volc_zero, n53_vv_Volc_one, n53_vv_Volc_continuousOn,
    n53_vv_Volc_strictConcaveOn, n53_vv_Vol_half, n53_vv_reV_strictMonoOn,
    n53_vv_tendsto_reV_zero, n53_vv_tendsto_reV_one, n53_vv_reV_half, n53_vv_reV_quarter⟩
  · convert n53_vv_hasDerivAt_Vw0 h0 h1 using 1
    rw [n53_vv_w0_eq]; ring_nf; rw [I_sq]; ring
  · refine ((n46_hasDerivAt_r0 h0 h1).const_mul (2 * π)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h0, h1⟩] with x hx using hderiv x hx
  · have := (n46_lemmaP342_1b.2.1 a h0 h1).2.1
    nlinarith [Real.pi_pos]
  · have hl := n46_lemmaP342_1b.2.2.2.2.1
    rw [n53_vv_gold_eq] at hl
    have := hl.const_mul (2 * π)
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hderiv x hx).symm

/-- **v252 Lemma P342 (1d).** For `0 < a < 1`: `Im W(a) ≥ 0.59·Vol(a)`, and every point `q` of
`Q = {Re w ≤ 0, Im w ≥ π}` has `|w₀(a) − q| ≥ log φ`.

[formalises: v252 Lemma P342 (1d)]

Scope: `W = n46_W`, `w₀ = n53_w0`, `Vol = n53_Vol`, `φ = goldenRatio`; the distance to the
closed set `Q` is stated pointwise. -/
theorem n53_vv_lemmaP342_1d {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    0.59 * n53_Vol a ≤ (n46_W a).im ∧
    ∀ q : ℂ, q.re ≤ 0 → π ≤ q.im → Real.log Real.goldenRatio ≤ ‖n53_w0 a - q‖ :=
  ⟨n53_vv_ImW_ge h0 h1, fun _ hq1 hq2 ↦ n53_vv_dist_Q h0 h1 hq1 hq2⟩

/-- **v252 Lemma P342 (1)**, all parts: (1a) with the symmetry of the volume
(`n53_vv_lemmaP342_1a`), (1b) (`n46_lemmaP342_1b`), (1c) (`n53_vv_lemmaP342_1c`) and (1d)
(`n53_vv_lemmaP342_1d`).

[formalises: v252 Lemma P342 (1)]

Scope: as in the four parts; the conditions `0 < a < 1` are hypotheses of the parts that need
them, end values are one-sided limits, concavity on `[0, 1]` is for the extension
`n53_vv_Volc`. -/
theorem n53_vv_lemmaP342_1 :
    (∀ a : ℝ, 0 < a → a < 1 →
      (n46_W (1 - a) = -1 - conj (n46_W a) ∧ n46_W (1 - a) = conj (n46_W1 a) ∧
      ‖n46_W (1 - a)‖ = ‖n46_W a‖⁻¹ ∧ n46_r0 (1 - a) = -n46_r0 a ∧
      Complex.log (n46_W1 a) = conj (Complex.log (n46_W (1 - a))) ∧
      Real.log ‖n46_W1 a‖ = -n46_r0 a ∧ (n46_W1 a).arg = -n46_eta0 (1 - a)) ∧
      n53_Vol (1 - a) = n53_Vol a) ∧
    ((∀ a : ℝ, √3 ≤ ‖1 + 2 * n46_W a‖ ∧ ‖1 + 2 * n46_W a‖ ≤ √5) ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        HasDerivAt n46_r0 (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) a ∧
        -(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2 < 0 ∧
        HasDerivAt n46_eta0 (-(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
          ‖1 + 2 * n46_W a‖ ^ 2) a ∧
        -(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
          ‖1 + 2 * n46_W a‖ ^ 2 < 0) ∧
      StrictAntiOn n46_r0 (Ioo 0 1) ∧ StrictAntiOn n46_eta0 (Ioo 0 1) ∧
      Tendsto n46_r0 (𝓝[>] 0) (𝓝 (Real.log ((1 + √5) / 2))) ∧
      Tendsto n46_r0 (𝓝[<] 1) (𝓝 (-Real.log ((1 + √5) / 2))) ∧
      Tendsto n46_eta0 (𝓝[>] 0) (𝓝 π) ∧ Tendsto n46_eta0 (𝓝[<] 1) (𝓝 0) ∧
      n46_r0 (1 / 2) = 0 ∧ n46_eta0 (1 / 2) = 2 * π / 3) ∧
    ((∀ a : ℝ, 0 < a → a < 1 →
        HasDerivAt (fun t ↦ n53_V t (n53_w0 t)) (2 * π * n46_eta0 a - 2 * π * n46_r0 a * I) a ∧
        HasDerivAt n53_Vol (2 * π * n46_r0 a) a ∧
        HasDerivAt (deriv n53_Vol)
          (2 * π * (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2)) a ∧
        2 * π * (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) < 0 ∧
        2 * Cl2 (π / 3) * min a (1 - a) ≤ n53_Vol a ∧
        n53_Vol a ≤ 2 * π * Real.log Real.goldenRatio * min a (1 - a)) ∧
      Tendsto n53_Vol (𝓝[>] 0) (𝓝 0) ∧ Tendsto n53_Vol (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (deriv n53_Vol) (𝓝[>] 0) (𝓝 (2 * π * Real.log Real.goldenRatio)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, n53_vv_Volc a = n53_Vol a) ∧ n53_vv_Volc 0 = 0 ∧
      n53_vv_Volc 1 = 0 ∧ ContinuousOn n53_vv_Volc (Icc 0 1) ∧
      StrictConcaveOn ℝ (Icc 0 1) n53_vv_Volc ∧ n53_Vol (1 / 2) = Cl2 (π / 3) ∧
      StrictMonoOn (fun a ↦ (n53_V a (n53_w0 a)).re) (Ioo 0 1) ∧
      Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[>] 0) (𝓝 (-(19 * π ^ 2 / 15))) ∧
      Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[<] 1) (𝓝 (-(π ^ 2 / 15))) ∧
      (n53_V (1 / 2) (n53_w0 (1 / 2))).re = -(5 * π ^ 2 / 12) ∧
      -(14 * π ^ 2 / 15) ≤ (n53_V (1 / 4) (n53_w0 (1 / 4))).re) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      0.59 * n53_Vol a ≤ (n46_W a).im ∧
      ∀ q : ℂ, q.re ≤ 0 → π ≤ q.im → Real.log Real.goldenRatio ≤ ‖n53_w0 a - q‖) :=
  ⟨fun _ h0 h1 ↦ n53_vv_lemmaP342_1a h0 h1, n46_lemmaP342_1b, n53_vv_lemmaP342_1c,
    fun _ h0 h1 ↦ n53_vv_lemmaP342_1d h0 h1⟩

end MockTheta.N53
