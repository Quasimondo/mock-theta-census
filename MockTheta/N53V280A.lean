module

public import MockTheta.N53VVol
import Mathlib.Tactic

/-!
# v252 Theorem 280, the piece `C₄`: the vertical segment through the saddle

Notation of v252 §4: `V = n53_V a`, `w₀ = r₀ + iη₀` (`n53_w0`), `Vol = n53_Vol a`,
`D(w) = Im V(w) + Vol(a)` (`n53_vc_D`), `R(w) = Re V(w) − Re V(w₀)` (`n53_vc_R`),
`d = |w − w₀|`, `m(w) = min(d², d)` (`n53_vc_m`). `C₄ = {r₀ + iη : 0 ≤ η ≤ π}`.

Along `C₄`, with `u = e^{r₀ + iη}`, `g(η) = D(r₀ + iη)`, `h(η) = R(r₀ + iη)`:
`g(η₀) = g′(η₀) = 0`, `g″ = Im u/|1 + u|²`, `h(η₀) = h′(η₀) = 0`, `h″ = 1 + Re(u/(1 + u))`,
`h′ = η − 2π(1 − a) + arg(1 + u)`.

* `n53_vc_C4_D`: `D(r₀ + iη) ≥ Im W/(3(1 + |W|)²)·(η − η₀)²` on `[0, π]` (comparison with a
  cubic, through the concavity of `sin`);
* `n53_vc_C4_R`: `R ≤ 25·m` on `C₄`; `n53_vc_C4_R_half`: `R ≤ 2.4·m` for `a ≥ ½`;
  `n53_vc_C4_R_quarter`: `R ≤ 9·m` for `a ≤ ¼`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46

/-- `D(w) = Im V(w) − Im V(w₀) = Im V(w) + Vol(a)`. -/
def n53_vc_D (a : ℝ) (w : ℂ) : ℝ := (n53_V a w).im + n53_Vol a

/-- `R(w) = Re V(w) − Re V(w₀)`. -/
def n53_vc_R (a : ℝ) (w : ℂ) : ℝ := (n53_V a w).re - (n53_V a (n53_w0 a)).re

/-- `m(w) = min(d², d)`, `d = |w − w₀|`. -/
def n53_vc_m (a : ℝ) (w : ℂ) : ℝ := min (‖w - n53_w0 a‖ ^ 2) ‖w - n53_w0 a‖

/-- `V′(w) = −w − 2πi(a − 1) − log(1 + e^w)`. -/
def n53_vc_Vp (a : ℝ) (w : ℂ) : ℂ := -w - 2 * π * I * (a - 1) - Complex.log (1 + cexp w)

/-- `V″(w) = −1 − e^w/(1 + e^w)`. -/
def n53_vc_V2 (w : ℂ) : ℂ := -1 - cexp w / (1 + cexp w)

/-! ### Generic real-variable lemmas -/

lemma n53_vc_monoOn_Icc {f f' : ℝ → ℝ} {p q : ℝ}
    (hd : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (hn : ∀ t ∈ Icc p q, 0 ≤ f' t) :
    MonotoneOn f (Icc p q) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [(hd t (interior_subset ht)).deriv]; exact hn t (interior_subset ht)

/-- Comparison of second derivatives: `q(x₀) ≤ f(x₀)`, `f′(x₀) = q′(x₀)` and `q″ ≤ f″` between
`x₀` and `x` give `q(x) ≤ f(x)`. -/
theorem n53_vc_compare {f f1 f2 q q1 q2 : ℝ → ℝ} {x₀ x : ℝ}
    (hf : ∀ t ∈ uIcc x₀ x, HasDerivAt f (f1 t) t) (hf1 : ∀ t ∈ uIcc x₀ x, HasDerivAt f1 (f2 t) t)
    (hq : ∀ t ∈ uIcc x₀ x, HasDerivAt q (q1 t) t) (hq1 : ∀ t ∈ uIcc x₀ x, HasDerivAt q1 (q2 t) t)
    (h0 : q x₀ ≤ f x₀) (h1 : f1 x₀ = q1 x₀) (h2 : ∀ t ∈ uIcc x₀ x, q2 t ≤ f2 t) : q x ≤ f x := by
  have hk : ∀ t ∈ uIcc x₀ x, HasDerivAt (fun t ↦ f t - q t) (f1 t - q1 t) t :=
    fun t ht ↦ (hf t ht).sub (hq t ht)
  have hk1 : ∀ t ∈ uIcc x₀ x, HasDerivAt (fun t ↦ f1 t - q1 t) (f2 t - q2 t) t :=
    fun t ht ↦ (hf1 t ht).sub (hq1 t ht)
  rcases le_total x₀ x with h | h
  · rw [uIcc_of_le h] at hk hk1 h2
    have m1 := n53_vc_monoOn_Icc hk1 fun t ht ↦ by linarith [h2 t ht]
    have hp : ∀ t ∈ Icc x₀ x, 0 ≤ f1 t - q1 t := fun t ht ↦ by
      have := m1 ⟨le_rfl, h⟩ ht ht.1; linarith
    have m0 := n53_vc_monoOn_Icc hk hp
    have := m0 ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only at this; linarith
  · rw [uIcc_of_ge h] at hk hk1 h2
    have m1 := n53_vc_monoOn_Icc hk1 fun t ht ↦ by linarith [h2 t ht]
    have hp : ∀ t ∈ Icc x x₀, f1 t - q1 t ≤ 0 := fun t ht ↦ by
      have := m1 ht ⟨h, le_rfl⟩ ht.2; linarith
    have m0 := n53_vc_monoOn_Icc (f := fun t ↦ -(f t - q t)) (f' := fun t ↦ -(f1 t - q1 t))
      (fun t ht ↦ (hk t ht).neg) fun t ht ↦ by linarith [hp t ht]
    have := m0 ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    simp only at this; linarith

/-- An inequality between functions continuous on `[0, π]` that holds on `(0, π)` holds on
`[0, π]`. -/
theorem n53_vc_extend {F G : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 π)) (hG : ContinuousOn G (Icc 0 π))
    (h : ∀ x ∈ Ioo 0 π, F x ≤ G x) {x : ℝ} (hx : x ∈ Icc 0 π) : F x ≤ G x := by
  have hpi := Real.pi_pos
  rcases hx.1.lt_or_eq with h0 | h0
  · rcases hx.2.lt_or_eq with h1 | h1
    · exact h x ⟨h0, h1⟩
    · subst h1
      have hm : Icc 0 π ∈ 𝓝[<] π :=
        mem_of_superset (Ioo_mem_nhdsLT hpi) Ioo_subset_Icc_self
      refine le_of_tendsto_of_tendsto ((hF π hx).mono_of_mem_nhdsWithin hm)
        ((hG π hx).mono_of_mem_nhdsWithin hm) ?_
      filter_upwards [Ioo_mem_nhdsLT hpi] with y hy using h y hy
  · subst h0
    have hm : Icc 0 π ∈ 𝓝[>] 0 := mem_of_superset (Ioo_mem_nhdsGT hpi) Ioo_subset_Icc_self
    refine le_of_tendsto_of_tendsto ((hF 0 hx).mono_of_mem_nhdsWithin hm)
      ((hG 0 hx).mono_of_mem_nhdsWithin hm) ?_
    filter_upwards [Ioo_mem_nhdsGT hpi] with y hy using h y hy

/-- `d² ≤ K·min(d², d)` for `0 ≤ d ≤ K`, `K ≥ 1`. -/
lemma n53_vc_sq_le_min {d K : ℝ} (h0 : 0 ≤ d) (hd : d ≤ K) (hK : 1 ≤ K) :
    d ^ 2 ≤ K * min (d ^ 2) d := by
  rcases le_total d 1 with h | h
  · rw [min_eq_left (by nlinarith)]; nlinarith
  · rw [min_eq_right (by nlinarith)]; nlinarith

lemma n53_vc_min_mono {d e : ℝ} (h0 : 0 ≤ d) (h : d ≤ e) : min (d ^ 2) d ≤ min (e ^ 2) e :=
  min_le_min (pow_le_pow_left₀ h0 h 2) h

lemma n53_vc_min_le {d : ℝ} : min (d ^ 2) d ≤ d := min_le_right _ _

lemma n53_vc_min_nonneg {d : ℝ} (h : 0 ≤ d) : 0 ≤ min (d ^ 2) d := le_min (by positivity) h

/-! ### Derivatives along vertical lines -/

/-- The vertical line `r + iη`. -/
def n53_vc_vt (r η : ℝ) : ℂ := (r : ℂ) + (η : ℂ) * I

lemma n53_vc_vt_re (r η : ℝ) : (n53_vc_vt r η).re = r := by simp [n53_vc_vt]

lemma n53_vc_vt_im (r η : ℝ) : (n53_vc_vt r η).im = η := by simp [n53_vc_vt]

lemma n53_vc_hasDerivAt_vt (r η : ℝ) : HasDerivAt (n53_vc_vt r) I η := by
  have := (((hasDerivAt_id' η).ofReal_comp).mul_const I).const_add (r : ℂ)
  unfold n53_vc_vt
  convert this using 1; simp

lemma n53_vc_exp_vt_im (r η : ℝ) : (cexp (n53_vc_vt r η)).im = Real.exp r * Real.sin η := by
  rw [Complex.exp_im, n53_vc_vt_re, n53_vc_vt_im]

lemma n53_vc_norm_exp_vt (r η : ℝ) : ‖cexp (n53_vc_vt r η)‖ = Real.exp r := by
  rw [Complex.norm_exp, n53_vc_vt_re]

lemma n53_vc_slit {r η : ℝ} (h0 : 0 < η) (h1 : η < π) : 1 + cexp (n53_vc_vt r η) ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  rw [add_im, one_im, zero_add, n53_vc_exp_vt_im]
  exact (mul_pos (Real.exp_pos r) (Real.sin_pos_of_pos_of_lt_pi h0 h1)).ne'

lemma n53_vc_hasDerivAt_Vp (a : ℝ) {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (n53_vc_Vp a) (n53_vc_V2 w) w := by
  have hl := ((Complex.hasDerivAt_exp w).const_add 1).clog hw
  have h := ((hasDerivAt_id' w).fun_neg.sub_const (2 * π * I * (a - 1))).fun_sub hl
  unfold n53_vc_Vp n53_vc_V2
  convert h using 1

lemma n53_vc_vert_V (a r : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    HasDerivAt (fun t ↦ n53_V a (n53_vc_vt r t)) (n53_vc_Vp a (n53_vc_vt r η) * I) η := by
  have := (n53_vl_hasDerivAt_V a (n53_vc_slit (r := r) h0 h1)).comp η (n53_vc_hasDerivAt_vt r η)
  exact this

lemma n53_vc_vert_Vp (a r : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    HasDerivAt (fun t ↦ n53_vc_Vp a (n53_vc_vt r t)) (n53_vc_V2 (n53_vc_vt r η) * I) η :=
  (n53_vc_hasDerivAt_Vp a (n53_vc_slit (r := r) h0 h1)).comp η (n53_vc_hasDerivAt_vt r η)

/-- `(d/dη) Im V(r + iη) = Re V′`. -/
lemma n53_vc_g1 (a r : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    HasDerivAt (fun t ↦ (n53_V a (n53_vc_vt r t)).im) (n53_vc_Vp a (n53_vc_vt r η)).re η := by
  have := n46_hasDerivAt_im (n53_vc_vert_V a r h0 h1)
  simpa using this

/-- `(d/dη) Re V′(r + iη) = −Im V″`. -/
lemma n53_vc_g2 (a r : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    HasDerivAt (fun t ↦ (n53_vc_Vp a (n53_vc_vt r t)).re) (-(n53_vc_V2 (n53_vc_vt r η)).im) η := by
  have := n46_hasDerivAt_re (n53_vc_vert_Vp a r h0 h1)
  simpa using this

/-- `(d/dη) Re V(r + iη) = −Im V′`. -/
lemma n53_vc_h1 (a r : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    HasDerivAt (fun t ↦ (n53_V a (n53_vc_vt r t)).re) (-(n53_vc_Vp a (n53_vc_vt r η)).im) η := by
  have := n46_hasDerivAt_re (n53_vc_vert_V a r h0 h1)
  simpa using this

/-- `(d/dη) (−Im V′(r + iη)) = −Re V″`. -/
lemma n53_vc_h2 (a r : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η < π) :
    HasDerivAt (fun t ↦ -(n53_vc_Vp a (n53_vc_vt r t)).im) (-(n53_vc_V2 (n53_vc_vt r η)).re) η := by
  have := (n46_hasDerivAt_im (n53_vc_vert_Vp a r h0 h1)).fun_neg
  convert this using 1; simp

lemma n53_vc_V2_im (w : ℂ) : -(n53_vc_V2 w).im = (cexp w).im / ‖1 + cexp w‖ ^ 2 := by
  rw [n53_vc_V2, Complex.sq_norm]
  simp only [sub_im, neg_im, one_im, Complex.div_im, add_re, add_im, one_re]
  ring

lemma n53_vc_V2_re (w : ℂ) : -(n53_vc_V2 w).re = 1 + (cexp w / (1 + cexp w)).re := by
  simp [n53_vc_V2]; ring

lemma n53_vc_re_frac_le {u : ℂ} (hu : 1 + u ≠ 0) : (u / (1 + u)).re ≤ 1 + 1 / ‖1 + u‖ := by
  have e : u / (1 + u) = 1 - 1 / (1 + u) := by field_simp; ring
  rw [e, sub_re, one_re]
  have := Complex.re_le_norm (-(1 / (1 + u)))
  rw [neg_re, norm_neg, norm_div, norm_one] at this
  linarith

lemma n53_vc_re_frac_le_half {u : ℂ} (hu : 1 + u ≠ 0) (h1 : ‖u‖ ≤ 1) :
    (u / (1 + u)).re ≤ 1 / 2 := by
  rw [Complex.div_re]
  have hn : 0 < Complex.normSq (1 + u) := Complex.normSq_pos.2 hu
  have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hN : Complex.normSq (1 + u) = (1 + u.re) ^ 2 + u.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [← add_div, div_le_iff₀ hn, hN]
  simp only [add_re, one_re, add_im, one_im, zero_add]
  nlinarith [norm_nonneg u]

/-- `Im V′(w)` in terms of `arg(1 + e^w)`. -/
lemma n53_vc_Vp_im (a : ℝ) (w : ℂ) :
    -(n53_vc_Vp a w).im = w.im + 2 * π * (a - 1) + (1 + cexp w).arg := by
  simp [n53_vc_Vp, Complex.log_im]; ring

lemma n53_vc_Vp_re (a : ℝ) (w : ℂ) : (n53_vc_Vp a w).re = -w.re - Real.log ‖1 + cexp w‖ := by
  simp [n53_vc_Vp, Complex.log_re]

/-! ### The saddle on `C₄` -/

lemma n53_vc_vt_w0 (a : ℝ) : n53_vc_vt (n46_r0 a) (n46_eta0 a) = n53_w0 a := by
  rw [n53_vv_w0_eq, n53_vc_vt]

lemma n53_vc_Vp_w0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n53_vc_Vp a (n53_w0 a) = 0 :=
  n53_vv_crit h0 h1

lemma n53_vc_D_w0 (a : ℝ) : n53_vc_D a (n53_w0 a) = 0 := by
  simp [n53_vc_D, n53_Vol]

lemma n53_vc_R_w0 (a : ℝ) : n53_vc_R a (n53_w0 a) = 0 := by simp [n53_vc_R]

lemma n53_vc_dist_vt (a η : ℝ) : ‖n53_vc_vt (n46_r0 a) η - n53_w0 a‖ = |η - n46_eta0 a| := by
  rw [← n53_vc_vt_w0, n53_vc_vt, n53_vc_vt,
    show (n46_r0 a : ℂ) + η * I - ((n46_r0 a : ℂ) + (n46_eta0 a : ℂ) * I) =
      ((η - n46_eta0 a : ℝ) : ℂ) * I by push_cast; ring,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma n53_vc_exp_vt_eq (a η : ℝ) {h0 : 0 < a} {h1 : a < 1} :
    cexp (n53_vc_vt (n46_r0 a) η) = n46_W a * cexp (I * ((η - n46_eta0 a : ℝ) : ℂ)) := by
  rw [← n53_exp_w0 h0 h1, ← n53_vc_vt_w0, ← Complex.exp_add, n53_vc_vt, n53_vc_vt]
  congr 1; push_cast; ring

lemma n53_vc_norm_W (a : ℝ) {h0 : 0 < a} {h1 : a < 1} : ‖n46_W a‖ = Real.exp (n46_r0 a) := by
  rw [n46_r0, Real.exp_log (norm_pos_iff.2 (n46_W_ne h0 h1))]

lemma n53_vc_im_W (a : ℝ) {h0 : 0 < a} {h1 : a < 1} :
    (n46_W a).im = Real.exp (n46_r0 a) * Real.sin (n46_eta0 a) := by
  rw [← n53_vc_norm_W a (h0 := h0) (h1 := h1), n46_eta0, Complex.norm_mul_sin_arg]

lemma n53_vc_continuousOn_V (a r : ℝ) :
    ContinuousOn (fun η ↦ n53_V a (n53_vc_vt r η)) (Icc 0 π) := by
  have h := n53_vl_continuousOn_vert r
  have hp : Continuous fun η : ℝ ↦ -(n53_vc_vt r η ^ 2 / 2) - 2 * π * I * (a - 1) *
      n53_vc_vt r η := by unfold n53_vc_vt; fun_prop
  refine (hp.continuousOn.add h).congr fun η _ ↦ ?_
  simp only [n53_V_eq, n53_vc_vt]; rfl

lemma n53_vc_continuousOn_m (a : ℝ) :
    ContinuousOn (fun η ↦ n53_vc_m a (n53_vc_vt (n46_r0 a) η)) (Icc 0 π) := by
  have : Continuous fun η ↦ n53_vc_m a (n53_vc_vt (n46_r0 a) η) := by
    unfold n53_vc_m n53_vc_vt; fun_prop
  exact this.continuousOn

lemma n53_vc_m_vt (a η : ℝ) :
    n53_vc_m a (n53_vc_vt (n46_r0 a) η) = min ((η - n46_eta0 a) ^ 2) |η - n46_eta0 a| := by
  rw [n53_vc_m, n53_vc_dist_vt, sq_abs]

/-! ### The lower bound for `D` on `C₄` -/

lemma n53_vc_C4_D_open {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Ioo 0 π) :
    (n46_W a).im / (3 * (1 + ‖n46_W a‖) ^ 2) * (η - n46_eta0 a) ^ 2 ≤
      n53_vc_D a (n53_vc_vt (n46_r0 a) η) := by
  set x₀ := n46_eta0 a
  set r₀ := n46_r0 a
  set ρ := Real.exp r₀
  have hx0 : x₀ ∈ Ioo 0 π := ⟨n53_vv_eta0_pos h0 h1, n53_vv_eta0_lt h0 h1⟩
  have hρW : ‖n46_W a‖ = ρ := n53_vc_norm_W a (h0 := h0) (h1 := h1)
  have hImW : (n46_W a).im = ρ * Real.sin x₀ := n53_vc_im_W a (h0 := h0) (h1 := h1)
  have hρ : 0 < ρ := Real.exp_pos _
  rcases eq_or_ne η x₀ with he | hne
  · rw [he, n53_vc_vt_w0, n53_vc_D_w0]; simp
  set s := η - x₀
  have hs : s ≠ 0 := sub_ne_zero.2 hne
  set κ := (n46_W a).im / (1 + ρ) ^ 2
  have hsub : uIcc x₀ η ⊆ Ioo 0 π := (Set.OrdConnected.uIcc_subset (ordConnected_Ioo) hx0 hη)
  -- the comparison cubic
  set q : ℝ → ℝ := fun t ↦ κ * ((t - x₀) ^ 2 / 2 - (t - x₀) ^ 3 / (6 * s))
  set q1 : ℝ → ℝ := fun t ↦ κ * ((t - x₀) - (t - x₀) ^ 2 / (2 * s))
  set q2 : ℝ → ℝ := fun t ↦ κ * (1 - (t - x₀) / s)
  have hq : ∀ t, HasDerivAt q (q1 t) t := fun t ↦ by
    have h := ((((hasDerivAt_id' t).sub_const x₀).pow 2).div_const 2).sub
      ((((hasDerivAt_id' t).sub_const x₀).pow 3).div_const (6 * s))
    convert h.const_mul κ using 1
    simp only [q1]; congr 1; field_simp; ring
  have hq1 : ∀ t, HasDerivAt q1 (q2 t) t := fun t ↦ by
    have h := ((hasDerivAt_id' t).sub_const x₀).sub
      ((((hasDerivAt_id' t).sub_const x₀).pow 2).div_const (2 * s))
    convert h.const_mul κ using 1
    simp only [q2]; congr 1; field_simp; ring
  have key := n53_vc_compare (x₀ := x₀) (x := η)
    (f := fun t ↦ n53_vc_D a (n53_vc_vt r₀ t)) (f1 := fun t ↦ (n53_vc_Vp a (n53_vc_vt r₀ t)).re)
    (f2 := fun t ↦ -(n53_vc_V2 (n53_vc_vt r₀ t)).im) (q := q) (q1 := q1) (q2 := q2)
    (fun t ht ↦ (n53_vc_g1 a r₀ (hsub ht).1 (hsub ht).2).add_const _)
    (fun t ht ↦ n53_vc_g2 a r₀ (hsub ht).1 (hsub ht).2)
    (fun t _ ↦ hq t) (fun t _ ↦ hq1 t)
    (by simp only [q, sub_self]; rw [n53_vc_vt_w0, n53_vc_D_w0]; simp)
    (by simp only [q1, sub_self]; rw [n53_vc_vt_w0, n53_vc_Vp_w0 h0 h1]; simp)
    (fun t ht ↦ by
      have ht' := hsub ht
      simp only [q2]
      rw [n53_vc_V2_im, n53_vc_exp_vt_im]
      set lam := (t - x₀) / s
      have hl0 : 0 ≤ lam := by
        rcases le_total x₀ η with h | h
        · rw [uIcc_of_le h] at ht
          exact div_nonneg (by linarith [ht.1]) (by simp only [s]; linarith)
        · rw [uIcc_of_ge h] at ht
          exact div_nonneg_of_nonpos (by linarith [ht.2]) (by simp only [s]; linarith)
      have hl1 : lam ≤ 1 := by
        rcases le_total x₀ η with h | h
        · rw [uIcc_of_le h] at ht
          rw [div_le_one (lt_of_le_of_ne (by simp only [s]; linarith) hs.symm)]; linarith [ht.2]
        · rw [uIcc_of_ge h] at ht
          have hs' : s < 0 := lt_of_le_of_ne (by simp only [s]; linarith) hs
          rw [div_le_one_of_neg hs']; linarith [ht.1]
      have htl : t = (1 - lam) • x₀ + lam • η := by
        simp only [smul_eq_mul, lam]; field_simp; simp only [s]; ring
      have hsin : (1 - lam) * Real.sin x₀ ≤ Real.sin t := by
        have hc := strictConcaveOn_sin_Icc.concaveOn.2 (Ioo_subset_Icc_self hx0)
          (Ioo_subset_Icc_self hη) (by linarith : (0 : ℝ) ≤ 1 - lam) hl0 (by ring)
        rw [← htl] at hc
        simp only [smul_eq_mul] at hc
        nlinarith [Real.sin_pos_of_pos_of_lt_pi hη.1 hη.2]
      have hst := Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2
      have hn1 : ‖1 + cexp (n53_vc_vt r₀ t)‖ ≤ 1 + ρ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_one, n53_vc_norm_exp_vt]
      have hn0 : 0 < ‖1 + cexp (n53_vc_vt r₀ t)‖ :=
        norm_pos_iff.2 (slitPlane_ne_zero (n53_vc_slit ht'.1 ht'.2))
      have hnum : 0 ≤ ρ * Real.sin t := by positivity
      calc κ * (1 - lam) = (1 - lam) * (ρ * Real.sin x₀) / (1 + ρ) ^ 2 := by
            simp only [κ, hImW]; ring
        _ ≤ ρ * Real.sin t / (1 + ρ) ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ ρ * Real.sin t / ‖1 + cexp (n53_vc_vt r₀ t)‖ ^ 2 := by
            gcongr)
  have hqη : q η = κ * s ^ 2 / 3 := by
    simp only [q]; field_simp; ring
  rw [hqη] at key
  rw [hρW]
  calc (n46_W a).im / (3 * (1 + ρ) ^ 2) * s ^ 2 = κ * s ^ 2 / 3 := by simp only [κ]; field_simp
    _ ≤ _ := key

/-- On `C₄`: `D(r₀ + iη) ≥ Im W/(3(1 + |W|)²)·(η − η₀)²` for `0 ≤ η ≤ π`. -/
theorem n53_vc_C4_D {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Icc 0 π) :
    (n46_W a).im / (3 * (1 + ‖n46_W a‖) ^ 2) * (η - n46_eta0 a) ^ 2 ≤
      n53_vc_D a (n53_vc_vt (n46_r0 a) η) := by
  refine n53_vc_extend (F := fun η ↦ (n46_W a).im / (3 * (1 + ‖n46_W a‖) ^ 2) *
    (η - n46_eta0 a) ^ 2) (G := fun η ↦ n53_vc_D a (n53_vc_vt (n46_r0 a) η)) ?_ ?_
    (fun x hx ↦ n53_vc_C4_D_open h0 h1 hx) hη
  · exact (by fun_prop : Continuous fun η : ℝ ↦ (n46_W a).im / (3 * (1 + ‖n46_W a‖) ^ 2) *
      (η - n46_eta0 a) ^ 2).continuousOn
  · exact ((continuous_im.comp_continuousOn (n53_vc_continuousOn_V a (n46_r0 a))).add
      continuousOn_const)

/-- The constant: `Im W/(3(1 + |W|)²) ≥ Vol/36`. -/
lemma n53_vc_c4_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_Vol a / 36 ≤ (n46_W a).im / (3 * (1 + ‖n46_W a‖) ^ 2) := by
  have hW := n53_vv_norm_W_le h0 h1
  have hg := MockTheta.V189.gold_bounds
  have hI := n53_vv_ImW_ge h0 h1
  have hV := n53_vv_Vol_pos h0 h1
  have hn := norm_nonneg (n46_W a)
  have h3 : 3 * (1 + ‖n46_W a‖) ^ 2 ≤ 20.6 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### The upper bounds for `R` on `C₄` -/

lemma n53_vc_C4_R_quad {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η B : ℝ} (hη : η ∈ Ioo 0 π)
    (hB : ∀ t ∈ uIcc (n46_eta0 a) η, -(n53_vc_V2 (n53_vc_vt (n46_r0 a) t)).re ≤ B) :
    n53_vc_R a (n53_vc_vt (n46_r0 a) η) ≤ B / 2 * (η - n46_eta0 a) ^ 2 := by
  set x₀ := n46_eta0 a
  set r₀ := n46_r0 a
  have hx0 : x₀ ∈ Ioo 0 π := ⟨n53_vv_eta0_pos h0 h1, n53_vv_eta0_lt h0 h1⟩
  have hsub : uIcc x₀ η ⊆ Ioo 0 π := (Set.OrdConnected.uIcc_subset (ordConnected_Ioo) hx0 hη)
  refine n53_vc_compare (x₀ := x₀) (x := η) (f := fun t ↦ B / 2 * (t - x₀) ^ 2)
    (f1 := fun t ↦ B * (t - x₀)) (f2 := fun _ ↦ B)
    (q := fun t ↦ n53_vc_R a (n53_vc_vt r₀ t)) (q1 := fun t ↦ -(n53_vc_Vp a (n53_vc_vt r₀ t)).im)
    (q2 := fun t ↦ -(n53_vc_V2 (n53_vc_vt r₀ t)).re)
    (fun t _ ↦ by
      have := (((hasDerivAt_id' t).sub_const x₀).pow 2).const_mul (B / 2)
      convert this using 1; ring)
    (fun t _ ↦ by
      have := ((hasDerivAt_id' t).sub_const x₀).const_mul B
      convert this using 1; ring)
    (fun t ht ↦ (n53_vc_h1 a r₀ (hsub ht).1 (hsub ht).2).sub_const _)
    (fun t ht ↦ n53_vc_h2 a r₀ (hsub ht).1 (hsub ht).2)
    (by simp only [x₀]; rw [n53_vc_vt_w0, n53_vc_R_w0]; simp)
    (by simp only [x₀, r₀]; rw [n53_vc_vt_w0, n53_vc_Vp_w0 h0 h1]; simp) hB

lemma n53_vc_C4_R_lip {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Ioo 0 π) :
    n53_vc_R a (n53_vc_vt (n46_r0 a) η) ≤ 2 * π * |η - n46_eta0 a| := by
  have hx0 : n46_eta0 a ∈ Ioo 0 π := ⟨n53_vv_eta0_pos h0 h1, n53_vv_eta0_lt h0 h1⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun t ↦ (n53_V a (n53_vc_vt (n46_r0 a) t)).re)
    (f' := fun t ↦ -(n53_vc_Vp a (n53_vc_vt (n46_r0 a) t)).im) (C := 2 * π) (s := Ioo 0 π)
    (fun t ht ↦ (n53_vc_h1 a (n46_r0 a) ht.1 ht.2).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [n53_vc_Vp_im, n53_vc_vt_im, Real.norm_eq_abs]
      have harg0 : 0 ≤ (1 + cexp (n53_vc_vt (n46_r0 a) t)).arg := by
        rw [Complex.arg_nonneg_iff, add_im, one_im, zero_add, n53_vc_exp_vt_im]
        exact (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)).le
      have harg1 := Complex.arg_le_pi (1 + cexp (n53_vc_vt (n46_r0 a) t))
      rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2])
    (convex_Ioo 0 π) hx0 hη
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have := le_abs_self ((n53_V a (n53_vc_vt (n46_r0 a) η)).re -
    (n53_V a (n53_vc_vt (n46_r0 a) (n46_eta0 a))).re)
  unfold n53_vc_R; rw [← n53_vc_vt_w0]; linarith

/-- `|1 + e^{r₀ + it}| ≥ 0.19` for `|t − η₀| ≤ 0.26`. -/
lemma n53_vc_norm_one_add_ge {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {t : ℝ}
    (ht : |t - n46_eta0 a| ≤ 0.26) : 0.19 ≤ ‖1 + cexp (n53_vc_vt (n46_r0 a) t)‖ := by
  have hW := n53_vv_norm_W_le h0 h1
  have hWp : 0 < ‖n46_W a‖ := norm_pos_iff.2 (n46_W_ne h0 h1)
  have hg := MockTheta.V189.gold_bounds
  have hm := n46_norm_W_mul a
  have h1W : ‖1 + n46_W a‖ = ‖n46_W a‖⁻¹ := by field_simp; linarith
  rw [n53_vc_exp_vt_eq a t (h0 := h0) (h1 := h1)]
  have hd : ‖n46_W a * cexp (I * ((t - n46_eta0 a : ℝ) : ℂ)) - n46_W a‖ ≤ ‖n46_W a‖ * 0.26 := by
    rw [show n46_W a * cexp (I * ((t - n46_eta0 a : ℝ) : ℂ)) - n46_W a =
      n46_W a * (cexp (I * ((t - n46_eta0 a : ℝ) : ℂ)) - 1) by ring, norm_mul]
    gcongr
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rwa [Real.norm_eq_abs])
  have htri := norm_sub_norm_le (1 + n46_W a)
    (n46_W a - n46_W a * cexp (I * ((t - n46_eta0 a : ℝ) : ℂ)))
  rw [show 1 + n46_W a - (n46_W a - n46_W a * cexp (I * ((t - n46_eta0 a : ℝ) : ℂ))) =
    1 + n46_W a * cexp (I * ((t - n46_eta0 a : ℝ) : ℂ)) by ring, norm_sub_rev] at htri
  have hinv : 0.618 ≤ ‖n46_W a‖⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hWp]; linarith [show (1.6181 : ℝ) ≤ 0.618⁻¹ by norm_num]
  nlinarith

/-- On `C₄`: `R ≤ 25·min(d², d)` (`η ∈ (0, π)`). -/
lemma n53_vc_C4_R_open {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Ioo 0 π) :
    n53_vc_R a (n53_vc_vt (n46_r0 a) η) ≤ 25 * n53_vc_m a (n53_vc_vt (n46_r0 a) η) := by
  rw [n53_vc_m_vt, ← sq_abs]
  have hd0 : 0 ≤ |η - n46_eta0 a| := abs_nonneg _
  rcases le_total |η - n46_eta0 a| 0.26 with hd | hd
  · have hB : ∀ t ∈ uIcc (n46_eta0 a) η, -(n53_vc_V2 (n53_vc_vt (n46_r0 a) t)).re ≤ 7.3 := by
      intro t ht
      have htd : |t - n46_eta0 a| ≤ 0.26 := (Set.abs_sub_left_of_mem_uIcc ht).trans hd
      have hn := n53_vc_norm_one_add_ge h0 h1 htd
      have hne : 1 + cexp (n53_vc_vt (n46_r0 a) t) ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hn; norm_num at hn
      rw [n53_vc_V2_re]
      have h2 := n53_vc_re_frac_le hne
      rw [one_div] at h2
      have h3 : ‖1 + cexp (n53_vc_vt (n46_r0 a) t)‖⁻¹ ≤ 0.19⁻¹ := inv_anti₀ (by norm_num) hn
      norm_num at h3 ⊢; linarith
    have h := n53_vc_C4_R_quad h0 h1 hη hB
    rw [← sq_abs] at h
    rw [min_eq_left (by nlinarith)]
    nlinarith
  · have h := n53_vc_C4_R_lip h0 h1 hη
    have hpi := Real.pi_lt_d4
    rcases le_total |η - n46_eta0 a| 1 with h' | h'
    · rw [min_eq_left (by nlinarith)]
      nlinarith [mul_nonneg hd0 (show 0 ≤ 25 * |η - n46_eta0 a| - 2 * π by nlinarith)]
    · rw [min_eq_right (by nlinarith)]
      nlinarith

lemma n53_vc_C4_cont {a : ℝ} (M : ℝ) :
    ContinuousOn (fun η ↦ M * n53_vc_m a (n53_vc_vt (n46_r0 a) η)) (Icc 0 π) :=
  continuousOn_const.mul (n53_vc_continuousOn_m a)

lemma n53_vc_C4_contR (a : ℝ) :
    ContinuousOn (fun η ↦ n53_vc_R a (n53_vc_vt (n46_r0 a) η)) (Icc 0 π) :=
  (continuous_re.comp_continuousOn (n53_vc_continuousOn_V a (n46_r0 a))).sub continuousOn_const

lemma n53_vc_C4_contD (a : ℝ) :
    ContinuousOn (fun η ↦ n53_vc_D a (n53_vc_vt (n46_r0 a) η)) (Icc 0 π) :=
  (continuous_im.comp_continuousOn (n53_vc_continuousOn_V a (n46_r0 a))).add continuousOn_const

/-- On `C₄`: `R ≤ 25·min(d², d)`. -/
theorem n53_vc_C4_R {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Icc 0 π) :
    n53_vc_R a (n53_vc_vt (n46_r0 a) η) ≤ 25 * n53_vc_m a (n53_vc_vt (n46_r0 a) η) :=
  n53_vc_extend (n53_vc_C4_contR a) (n53_vc_C4_cont 25) (fun _ hx ↦ n53_vc_C4_R_open h0 h1 hx) hη

/-- On `C₄`, for `a ≥ ½`: `R ≤ 2.4·min(d², d)`. -/
theorem n53_vc_C4_R_half {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1) {η : ℝ} (hη : η ∈ Icc 0 π) :
    n53_vc_R a (n53_vc_vt (n46_r0 a) η) ≤ 2.4 * n53_vc_m a (n53_vc_vt (n46_r0 a) η) := by
  have ha0 : 0 < a := by linarith
  refine n53_vc_extend (n53_vc_C4_contR a) (n53_vc_C4_cont 2.4) (fun x hx ↦ ?_) hη
  have hr := n53_vv_r0_nonpos h0 h1
  have hx0 : n46_eta0 a ∈ Ioo 0 π := ⟨n53_vv_eta0_pos ha0 h1, n53_vv_eta0_lt ha0 h1⟩
  have hsub : uIcc (n46_eta0 a) x ⊆ Ioo 0 π :=
    (Set.OrdConnected.uIcc_subset (ordConnected_Ioo) hx0 hx)
  have hB : ∀ t ∈ uIcc (n46_eta0 a) x, -(n53_vc_V2 (n53_vc_vt (n46_r0 a) t)).re ≤ 3 / 2 := by
    intro t ht
    rw [n53_vc_V2_re]
    have hn : ‖cexp (n53_vc_vt (n46_r0 a) t)‖ ≤ 1 := by
      rw [n53_vc_norm_exp_vt]; exact Real.exp_le_one_iff.2 hr
    have hne : 1 + cexp (n53_vc_vt (n46_r0 a) t) ≠ 0 :=
      slitPlane_ne_zero (n53_vc_slit (hsub ht).1 (hsub ht).2)
    have := n53_vc_re_frac_le_half hne hn
    linarith
  have h := n53_vc_C4_R_quad (by linarith) h1 hx hB
  rw [n53_vc_m_vt]
  have hd : |x - n46_eta0 a| ≤ π := by
    have := n53_vv_eta0_pos ha0 h1; have := n53_vv_eta0_lt ha0 h1
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hs := n53_vc_sq_le_min (abs_nonneg _) hd (by linarith [Real.pi_gt_three])
  rw [sq_abs] at hs
  have hm := n53_vc_min_nonneg (abs_nonneg (x - n46_eta0 a))
  rw [sq_abs] at hm
  nlinarith [Real.pi_lt_d4]

lemma n53_vc_par (W : ℂ) : ‖1 + 2 * W‖ ^ 2 = 2 * ‖W‖ ^ 2 + 2 * ‖1 + W‖ ^ 2 - 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, one_re, one_im, mul_re,
    mul_im, re_ofNat, im_ofNat]
  ring

/-- `|W(¼)| ≥ 1.43`. -/
lemma n53_vc_normW_quarter : 1.43 ≤ ‖n46_W (1 / 4)‖ := by
  have hsq := n46_one_add_two_W_sq (1 / 4)
  have he : cexp (-(2 * π * ((1 / 4 : ℝ) : ℂ) * I)) = -I := by
    rw [show -(2 * π * ((1 / 4 : ℝ) : ℂ) * I) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [he] at hsq
  set y := ‖1 + 2 * n46_W (1 / 4)‖ ^ 2
  have hy : y ^ 2 = 17 := by
    simp only [y]
    rw [← pow_mul, show 2 * 2 = 2 * 2 by rfl, pow_mul, ← norm_pow, hsq, Complex.sq_norm,
      Complex.normSq_apply]
    simp; norm_num
  have hy0 : 0 ≤ y := by positivity
  have hpar := n53_vc_par (n46_W (1 / 4))
  have hW0 := n46_W_ne (a := 1 / 4) (by norm_num) (by norm_num)
  have hWp : 0 < ‖n46_W (1 / 4)‖ := norm_pos_iff.2 hW0
  have hm := n46_norm_W_mul (1 / 4)
  have hr := n53_vv_r0_nonneg (a := 1 / 4) (by norm_num) (by norm_num)
  have hW1 : 1 ≤ ‖n46_W (1 / 4)‖ := by
    have := Real.exp_le_exp.2 hr
    rwa [Real.exp_zero, ← n53_vc_norm_W (1 / 4) (h0 := by norm_num) (h1 := by norm_num)] at this
  set x := ‖n46_W (1 / 4)‖
  have h1W : ‖1 + n46_W (1 / 4)‖ = x⁻¹ := by field_simp; linarith
  rw [h1W] at hpar
  have hy1 : 4.12 ≤ y := by nlinarith
  have hx2 : 2.05 ≤ x ^ 2 := by
    have e : 2 * x ^ 2 + 2 * x⁻¹ ^ 2 - 1 = y := hpar.symm
    have hxi : x ^ 2 * x⁻¹ ^ 2 = 1 := by field_simp
    have hzw : 2.56 ≤ x ^ 2 + x⁻¹ ^ 2 := by linarith
    have hq : 2.56 * x ^ 2 ≤ (x ^ 2) ^ 2 + 1 := by
      have := mul_le_mul_of_nonneg_left hzw (sq_nonneg x)
      nlinarith
    by_contra! hc
    have hx1 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_pos (show 0 < 2.05 - x ^ 2 by linarith) (show 0 < x ^ 2 - 0.49 by linarith)]
  nlinarith

/-- On `C₄`, for `a ≤ ¼`: `R ≤ 9·min(d², d)`. -/
theorem n53_vc_C4_R_quarter {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 4) {η : ℝ} (hη : η ∈ Icc 0 π) :
    n53_vc_R a (n53_vc_vt (n46_r0 a) η) ≤ 9 * n53_vc_m a (n53_vc_vt (n46_r0 a) η) := by
  have ha1 : a < 1 := by linarith
  refine n53_vc_extend (n53_vc_C4_contR a) (n53_vc_C4_cont 9) (fun x hx ↦ ?_) hη
  have hx0 : n46_eta0 a ∈ Ioo 0 π := ⟨n53_vv_eta0_pos h0 ha1, n53_vv_eta0_lt h0 ha1⟩
  have hsub : uIcc (n46_eta0 a) x ⊆ Ioo 0 π :=
    (Set.OrdConnected.uIcc_subset (ordConnected_Ioo) hx0 hx)
  have hρ : 1.43 ≤ Real.exp (n46_r0 a) := by
    have h := n46_lemmaP342_1b.2.2.1.antitoneOn (show a ∈ Ioo (0 : ℝ) 1 from ⟨h0, ha1⟩)
      (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num) h1
    have := Real.exp_le_exp.2 h
    rw [← n53_vc_norm_W (1 / 4) (h0 := by norm_num) (h1 := by norm_num)] at this
    linarith [n53_vc_normW_quarter]
  have hB : ∀ t ∈ uIcc (n46_eta0 a) x, -(n53_vc_V2 (n53_vc_vt (n46_r0 a) t)).re ≤ 4.33 := by
    intro t ht
    rw [n53_vc_V2_re]
    have hne : 1 + cexp (n53_vc_vt (n46_r0 a) t) ≠ 0 :=
      slitPlane_ne_zero (n53_vc_slit (hsub ht).1 (hsub ht).2)
    have hn : 0.43 ≤ ‖1 + cexp (n53_vc_vt (n46_r0 a) t)‖ := by
      have := norm_sub_norm_le (cexp (n53_vc_vt (n46_r0 a) t)) (-1)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, n53_vc_norm_exp_vt] at this
      linarith
    have h2 := n53_vc_re_frac_le hne
    rw [one_div] at h2
    have h3 : ‖1 + cexp (n53_vc_vt (n46_r0 a) t)‖⁻¹ ≤ 0.43⁻¹ := inv_anti₀ (by norm_num) hn
    norm_num at h3 ⊢; linarith
  have h := n53_vc_C4_R_quad h0 ha1 hx hB
  rw [n53_vc_m_vt]
  have hd : |x - n46_eta0 a| ≤ π := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx0.1, hx0.2]
  have hs := n53_vc_sq_le_min (abs_nonneg _) hd (by linarith [Real.pi_gt_three])
  rw [sq_abs] at hs
  have hm := n53_vc_min_nonneg (abs_nonneg (x - n46_eta0 a))
  rw [sq_abs] at hm
  nlinarith [Real.pi_lt_d4]

end MockTheta.N53
