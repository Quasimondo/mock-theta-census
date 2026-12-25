module

public import MockTheta.N76RP365
import Mathlib.Tactic

/-!
# Analytic lemmas for the contour certificates of v267–v269

`V(w) = n51_gV a w`, `V′ = n51_gV1 a`, `V″ = n76_r_V2`, `D(w) = V(w) − V(w₀)`. The lemmas used by
the kernel-checked certificates of Lemmas P362–P364 (`MockTheta.N77CWalk`), for a contour that moves
rigidly with the saddle, `C_a = w₀(a) + Γ`:

* `n77_c_hasDerivAt_V`, `n77_c_hasDerivAt_V1`: the derivatives off the cuts `1 + e^w ∉ (−∞, 0]`;
* `n77_c_shift`: `D(w₀ + c; a) = V(w₀ + c; a_c) − V(w₀; a_c) − 2πi(a − a_c)c`;
* `n77_c_bp`: the value at an offset `c`, uniformly for `|w₀ − z*| ≤ δ` and `|a − a_c| ≤ r_a`, from
  the value at `(z*, a_c)` and a bound for `V′(z + c) − V′(z)`;
* `n77_c_Gstep`: such bounds from bounds for `V″` on discs (mean value theorem);
* `n77_c_interp`: `Im f(t) ≥ min(Im f(0), Im f(1)) − K/8` if `|f″| ≤ K` on `[0, 1]`;
* `n77_c_rayL`, `n77_c_rayR`: monotonicity along the horizontal end rays.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N51 MockTheta.N53 MockTheta.N76

/-- `V′` off the cuts. -/
lemma n77_c_hasDerivAt_V (a : ℝ) {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (n51_gV a) (n51_gV1 a w) w := by
  have h := n53_vl_hasDerivAt_V a hw
  have e : n53_V a = n51_gV a := funext fun w ↦ by rw [n53_V_eq, n51_gV]
  rw [e] at h
  exact h

/-- `V″` off the cuts. -/
lemma n77_c_hasDerivAt_V1 (a : ℝ) {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (n51_gV1 a) (n76_r_V2 w) w := by
  have h := ((Complex.hasDerivAt_exp w).const_add 1).clog hw
  have h2 := ((hasDerivAt_id w).neg.sub_const (2 * π * I * (a - 1))).sub h
  convert h2 using 1
  · funext z; simp [n51_gV1]
  · simp [n76_r_V2]

/-- The mean value inequality on a convex set. -/
lemma n77_c_lip {f f' : ℂ → ℂ} {s : Set ℂ} {M : ℝ} (hs : Convex ℝ s)
    (hd : ∀ z ∈ s, HasDerivAt f (f' z) z) (hb : ∀ z ∈ s, ‖f' z‖ ≤ M) {x y : ℂ} (hx : x ∈ s)
    (hy : y ∈ s) : ‖f y - f x‖ ≤ M * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz ↦ (hd z hz).hasDerivWithinAt) hb hx hy

/-- Moving `a` to `a_c`: the term `−2πi(a − 1)w` of `V` is linear in `w`. -/
lemma n77_c_shift (a ac : ℝ) (w c : ℂ) :
    n51_gV a (w + c) - n51_gV a w =
      n51_gV ac (w + c) - n51_gV ac w - 2 * π * I * ((a : ℂ) - ac) * c := by
  unfold n51_gV; ring

/-- **The value at an offset `c`.** -/
lemma n77_c_bp {a ac δ G : ℝ} {zs w0 c : ℂ} (hw0 : ‖w0 - zs‖ ≤ δ)
    (hsl : ∀ z ∈ closedBall zs δ, 1 + cexp z ∈ slitPlane ∧ 1 + cexp (z + c) ∈ slitPlane)
    (hG : ∀ z ∈ closedBall zs δ, ‖n51_gV1 ac (z + c) - n51_gV1 ac z‖ ≤ G) :
    ‖(n51_gV a (w0 + c) - n51_gV a w0) - (n51_gV ac (zs + c) - n51_gV ac zs)‖ ≤
      δ * G + 2 * π * |a - ac| * ‖c‖ := by
  have hpi := Real.pi_pos
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hw0
  have hzs : zs ∈ closedBall zs δ := mem_closedBall_self hδ
  have hw : w0 ∈ closedBall zs δ := by rw [mem_closedBall, dist_eq_norm]; exact hw0
  have hF := n77_c_lip (f := fun z ↦ n51_gV ac (z + c) - n51_gV ac z)
    (f' := fun z ↦ n51_gV1 ac (z + c) - n51_gV1 ac z) (convex_closedBall zs δ)
    (fun z hz ↦ by
      have h1 : HasDerivAt (fun z ↦ n51_gV ac (z + c)) (n51_gV1 ac (z + c)) z := by
        have := (n77_c_hasDerivAt_V ac (hsl z hz).2).comp z ((hasDerivAt_id' z).add_const c)
        simpa [Function.comp_def] using this
      have h2 := n77_c_hasDerivAt_V ac (hsl z hz).1
      exact h1.fun_sub h2) hG hzs hw
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG zs hzs)
  rw [n77_c_shift a ac w0 c]
  have e : n51_gV ac (w0 + c) - n51_gV ac w0 - 2 * π * I * ((a : ℂ) - ac) * c -
      (n51_gV ac (zs + c) - n51_gV ac zs) =
      ((n51_gV ac (w0 + c) - n51_gV ac w0) - (n51_gV ac (zs + c) - n51_gV ac zs)) -
        2 * π * I * ((a : ℂ) - ac) * c := by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · refine hF.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw0 hG0
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    ring

/-- **One step of the bound for `V′(z + c) − V′(z)`**: on a disc `K` off the cuts with `|V″| ≤ M`
containing `z + p` and `z + q`. -/
lemma n77_c_Gstep {ac M ρ : ℝ} {m p q z : ℂ}
    (hK : ∀ w ∈ closedBall m ρ, 1 + cexp w ∈ slitPlane ∧ ‖n76_r_V2 w‖ ≤ M)
    (hp : z + p ∈ closedBall m ρ) (hq : z + q ∈ closedBall m ρ) :
    ‖n51_gV1 ac (z + q) - n51_gV1 ac (z + p)‖ ≤ M * ‖q - p‖ := by
  have := n77_c_lip (f := n51_gV1 ac) (f' := n76_r_V2) (convex_closedBall m ρ)
    (fun w hw ↦ n77_c_hasDerivAt_V1 ac (hK w hw).1) (fun w hw ↦ (hK w hw).2) hp hq
  rwa [show z + q - (z + p) = q - p by ring] at this

/-- **Interpolation**: `|f″| ≤ K` on `[0, 1]` gives `Im f(t) ≥ min(Im f(0), Im f(1)) − K/8`. -/
lemma n77_c_interp {f f1 f2 : ℝ → ℂ} {K : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖f2 t‖ ≤ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min (f 0).im (f 1).im - K / 8 ≤ (f t).im := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  set g : ℝ → ℝ := fun t ↦ (f t).im + K / 2 * (t - t ^ 2)
  set g1 : ℝ → ℝ := fun t ↦ (f1 t).im + K / 2 * (1 - 2 * t)
  set g2 : ℝ → ℝ := fun t ↦ (f2 t).im - K
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 t) t := fun t ht ↦ by
    have h1 := n76_r_hasDerivAt_im (hf t ht)
    have h2 := (((hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)).const_mul (K / 2))
    have h3 := h1.fun_add h2
    simp only [g, g1]
    convert h3 using 1
    push_cast; ring
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 t) t := fun t ht ↦ by
    have h1 := n76_r_hasDerivAt_im (hf1 t ht)
    have h2 := (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)).const_mul
      (K / 2))
    have h3 := h1.fun_add h2
    simp only [g1, g2]
    convert h3 using 1
    ring
  have hcc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt) (f' := g1) (f'' := g2)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (hg t (interior_subset ht)).hasDerivWithinAt
    · exact (hg1 t (interior_subset ht)).hasDerivWithinAt
    · have := (Complex.abs_im_le_norm _).trans (hK t (interior_subset ht))
      simp only [g2]; linarith [(abs_le.1 this).2]
  have h := hcc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1 (show 1 - t + t = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have e0 : g 0 = (f 0).im := by simp [g]
  have e1 : g 1 = (f 1).im := by simp [g]
  rw [e0, e1] at h
  have hq : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hm := min_le_left (f 0).im (f 1).im
  have hm' := min_le_right (f 0).im (f 1).im
  simp only [g] at h
  nlinarith [ht.1, ht.2]

/-- Along a ray with `Im h′ ≥ μ`, `Re h′ ≤ 0`: `Im(h(t) − h(0)) ≥ μt`, `Re(h(t) − h(0)) ≤ 0`. -/
lemma n77_c_ray {h h1 : ℝ → ℂ} {μ : ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt h (h1 t) t)
    (him : ∀ t, 0 ≤ t → μ ≤ (h1 t).im) (hre : ∀ t, 0 ≤ t → (h1 t).re ≤ 0) :
    ∀ t, 0 ≤ t → μ * t ≤ (h t - h 0).im ∧ (h t - h 0).re ≤ 0 := by
  have hI : MonotoneOn (fun t ↦ (h t).im - μ * t) (Ici 0) := by
    have hd' : ∀ t, 0 ≤ t → HasDerivAt (fun t ↦ (h t).im - μ * t) ((h1 t).im - μ) t :=
      fun t ht ↦ by
        have := (n76_r_hasDerivAt_im (hd t ht)).fun_sub ((hasDerivAt_id' t).const_mul μ)
        simpa using this
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht ↦ (hd' t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd' t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd' t (le_of_lt ht)).deriv]
      linarith [him t (le_of_lt ht)]
  have hR : AntitoneOn (fun t ↦ (h t).re) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht ↦ (n76_r_hasDerivAt_re (hd t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (n76_r_hasDerivAt_re (hd t (le_of_lt ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(n76_r_hasDerivAt_re (hd t (le_of_lt ht))).deriv]
      exact hre t (le_of_lt ht)
  intro t ht
  have h1 := hI (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have h2 := hR (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, sub_zero] at h1 h2
  rw [sub_im, sub_re]
  constructor <;> linarith

lemma n77_c_V1_im (a : ℝ) (w : ℂ) :
    (n51_gV1 a w).im = -w.im - 2 * π * (a - 1) - (Complex.log (1 + cexp w)).im := by
  simp [n51_gV1]

lemma n77_c_V1_re (a : ℝ) (w : ℂ) :
    (n51_gV1 a w).re = -w.re - (Complex.log (1 + cexp w)).re := by
  simp [n51_gV1]

/-- **The left ray** `P − r`, `r ≥ 0`: for `Re P ≤ −1` and `Im P − 2π(1 − a) − 0.56 ≥ μ`,
`Im V(P − r)` grows at least at the rate `μ` and `Re V(P − r)` does not grow. -/
lemma n77_c_rayL {a μ : ℝ} {P : ℂ} (hre : P.re ≤ -1)
    (hrate : μ ≤ P.im - 2 * π * (1 - a) - 0.56) {r : ℝ} (hr : 0 ≤ r) :
    μ * r ≤ (n51_gV a (P - r) - n51_gV a P).im ∧ (n51_gV a (P - r) - n51_gV a P).re ≤ 0 := by
  have hpi := Real.pi_gt_three
  have hw : ∀ t : ℝ, (P - t).re = P.re - t ∧ (P - t).im = P.im := fun t ↦ by simp
  have hlog : ∀ t : ℝ, 0 ≤ t → ‖cexp (P - t)‖ ≤ 0.37 ∧
      ‖Complex.log (1 + cexp (P - t))‖ ≤ 3 / 2 * ‖cexp (P - t)‖ := by
    intro t ht
    have he : ‖cexp (P - t)‖ ≤ 0.37 := by
      rw [Complex.norm_exp, (hw t).1]
      have : Real.exp (P.re - t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      refine this.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.exp_one_gt_d9
      norm_num at this ⊢; linarith
    exact ⟨he, Complex.norm_log_one_add_half_le_self (by linarith)⟩
  have hsl : ∀ t : ℝ, 0 ≤ t → 1 + cexp (P - t) ∈ slitPlane := by
    intro t ht
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have := (Complex.abs_re_le_norm (cexp (P - t))).trans (hlog t ht).1
    rw [add_re, one_re]; linarith [(abs_le.1 this).1]
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a (P - t))
      (-n51_gV1 a (P - t)) t := by
    intro t ht
    have hc : HasDerivAt (fun z : ℂ ↦ P - z) (-1) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_sub P
    have := ((n77_c_hasDerivAt_V a (hsl t ht)).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hray := n77_c_ray (μ := μ) hderiv
    (fun t ht ↦ by
      obtain ⟨he, hl⟩ := hlog t ht
      have hl2 := (Complex.abs_im_le_norm _).trans hl
      rw [abs_le] at hl2
      rw [neg_im, n77_c_V1_im, (hw t).2]
      have : 3 / 2 * ‖cexp (P - t)‖ ≤ 0.555 := by linarith
      linarith [hl2.1])
    (fun t ht ↦ by
      obtain ⟨he, hl⟩ := hlog t ht
      have hl2 := (Complex.abs_re_le_norm _).trans hl
      rw [abs_le] at hl2
      rw [neg_re, n77_c_V1_re, (hw t).1]
      have : 3 / 2 * ‖cexp (P - t)‖ ≤ 0.555 := by linarith
      linarith [hl2.2])
    r hr
  simpa using hray

/-- **The right ray** `P + r`, `r ≥ 0`: for `Re P ≥ 0`, `−3/2 ≤ Im P ≤ 0` and `μ ≤ 2π(1 − a)`,
`Im V(P + r)` grows at least at the rate `μ` and `Re V(P + r)` does not grow. -/
lemma n77_c_rayR {a μ : ℝ} {P : ℂ} (hre : 0 ≤ P.re) (him0 : -3 / 2 ≤ P.im) (him1 : P.im ≤ 0)
    (hrate : μ ≤ 2 * π * (1 - a)) {r : ℝ} (hr : 0 ≤ r) :
    μ * r ≤ (n51_gV a (P + r) - n51_gV a P).im ∧ (n51_gV a (P + r) - n51_gV a P).re ≤ 0 := by
  have hpi := Real.pi_gt_three
  have hw : ∀ t : ℝ, (P + t).re = P.re + t ∧ (P + t).im = P.im := fun t ↦ by simp
  have hcos : 0 ≤ Real.cos P.im :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin : Real.sin P.im ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le him1 (by linarith)
  have hre1 : ∀ t : ℝ, 1 ≤ (1 + cexp (P + t)).re := by
    intro t
    rw [add_re, one_re, Complex.exp_re, (hw t).2]
    nlinarith [Real.exp_pos (P + t).re]
  have hsl : ∀ t : ℝ, 1 + cexp (P + t) ∈ slitPlane := fun t ↦
    Complex.mem_slitPlane_iff.2 <| Or.inl <| (by linarith [hre1 t])
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a (P + t))
      (n51_gV1 a (P + t)) t := by
    intro t _
    have hc : HasDerivAt (fun z : ℂ ↦ P + z) 1 (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_add P
    have := ((n77_c_hasDerivAt_V a (hsl t)).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hray := n77_c_ray (μ := μ) hderiv
    (fun t ht ↦ by
      have harg : arg (1 + cexp (P + t)) ≤ 0 := by
        have him : (1 + cexp (P + t)).im ≤ 0 := by
          rw [add_im, one_im, Complex.exp_im, (hw t).2]
          nlinarith [Real.exp_pos (P + t).re]
        rcases him.lt_or_eq with h | h
        · exact (Complex.arg_neg_iff.2 h).le
        · rw [Complex.arg_eq_zero_iff.2 ⟨by linarith [hre1 t], h⟩]
      rw [n77_c_V1_im, (hw t).2, Complex.log_im]
      nlinarith)
    (fun t ht ↦ by
      have hn : 1 ≤ ‖1 + cexp (P + t)‖ := (hre1 t).trans (Complex.re_le_norm _)
      have hl : 0 ≤ Real.log ‖1 + cexp (P + t)‖ := Real.log_nonneg hn
      rw [n77_c_V1_re, (hw t).1, Complex.log_re]
      nlinarith)
    r hr
  simpa using hray

end MockTheta.N77
