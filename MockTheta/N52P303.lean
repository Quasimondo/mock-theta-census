module

public import MockTheta.N48EP303
public import MockTheta.Z6P240bc
public import QSeries.Analytic.RealImplicit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# Lemma P303 (b), (c), (d) of v232, and the whole lemma

`y(x)` (`n52_ift_y`) is the unique `y > 0` with `Im Φ(x + iy) = 0` (`0 < x < π`) of
Lemma P303 (a) (`N48.n48_eP303_a`).

* (b) `F(x, y) = Im Φ_c(x + iy)` (`Φ_c = N48.n48_ePhic`, the continuation, analytic on the strip)
  is real-analytic on `(0, π) × ℝ` with `∂F/∂y = Re Φ′ < 0`; the real-analytic implicit function
  theorem (`QSeries.Analytic.exists_analyticAt_implicit`) and the uniqueness of (a) make `y`
  analytic at every `x₀ ∈ (0, π)`. Near `0`: instead of `G = Im Φ/x` we use the function `u(𝗌)`
  of Lemma P240 of v210: for real `𝗌` near `0`, `u(𝗌)` is a zero of `Im Φ` with `Im u > 0`,
  so `Im u(𝗌) = y(|Re u(𝗌)|)`, and `Re u(𝗌)` has derivative `u′(0) > 0`; so the even extension
  `Y(x) = y(|x|)`, `Y(0) = log φ`, satisfies `Y ∘ Re u = Im u` near `0`, and is analytic at `0`
  (`analyticAt_comp_iff_of_deriv_ne_zero`). The limits follow: `y → log φ` from the continuity
  of `Y`, `y → 0` from `y(x) ≤ (π − x)·log 2/(2x)`.
* (c) differentiating `Im Φ(x + iy(x)) = 0` gives `y′ = −Im Φ′/Re Φ′` and
  `Φ_c′ = |Φ′|²/Re Φ′ < 0`; the end values from the continuity of `Φ` at `u₀` (Lemma P240 (a))
  and on the closed disc at `π` (`Re Li₂(−1) = −π²/12`).
* (d) `r = A₀ − Φ_c` is a strictly increasing analytic bijection of `(0, π)` onto
  `(0, 71π²/120)`; its inverse is analytic
  (`QSeries.Analytic.analyticAt_of_eventually_leftInverse`);
  `u_±` and the identification with `u(±(2r)^{1/2})` for every `u` with `Hyp240 u`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N52

open MockTheta.V189

/-! ### The function `y(x)` -/

lemma n52_ift_exU {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    ∃! y : ℝ, 0 < y ∧ (V210.Phi (x + y * I)).im = 0 :=
  N48.n48_eP303_a.2.1 x h0 hπ

/-- `y(x)`: the unique `y > 0` with `Im Φ(x + iy) = 0` for `0 < x < π` (`0` elsewhere). -/
def n52_ift_y (x : ℝ) : ℝ :=
  if h : 0 < x ∧ x < π then Classical.choose (n52_ift_exU h.1 h.2).exists else 0

lemma n52_ift_y_spec {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    0 < n52_ift_y x ∧ (V210.Phi (x + n52_ift_y x * I)).im = 0 := by
  have h : 0 < x ∧ x < π := ⟨h0, hπ⟩
  simp only [n52_ift_y, h, and_self, ↓reduceDIte]
  exact Classical.choose_spec (n52_ift_exU h.1 h.2).exists

lemma n52_ift_y_unique {x y : ℝ} (h0 : 0 < x) (hπ : x < π) (hy : 0 < y)
    (hz : (V210.Phi (x + y * I)).im = 0) : y = n52_ift_y x :=
  (n52_ift_exU h0 hπ).unique ⟨hy, hz⟩ (n52_ift_y_spec h0 hπ)

/-! ### Part (b) -/

lemma n52_ift_Phic_analyticAt {u : ℂ} (hu : cexp (I * u) ∈ Uslit) :
    AnalyticAt ℂ N48.n48_ePhic u := by
  have hS : IsOpen {u : ℂ | cexp (I * u) ∈ Uslit} := isOpen_Ud.preimage (by fun_prop)
  have hd : DifferentiableOn ℂ N48.n48_ePhic {u : ℂ | cexp (I * u) ∈ Uslit} :=
    fun v hv ↦ (N48.n48_e_hasDerivAt_Phic hv).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (hS.mem_nhds hu)

/-- `F(x, y) = Im Φ_c(x + iy)`. -/
def n52_ift_F (p : ℝ × ℝ) : ℝ := (N48.n48_ePhic (p.1 + p.2 * I)).im

lemma n52_ift_line_analyticAt (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + q.2 * I) p :=
  ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).add
    (((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd).mul analyticAt_const)

lemma n52_ift_F_analyticAt {p : ℝ × ℝ} (h0 : 0 < p.1) (hπ : p.1 < π) :
    AnalyticAt ℝ n52_ift_F p := by
  have hΦ := (n52_ift_Phic_analyticAt (N48.n48_e_mem_Uslit h0 hπ p.2)).restrictScalars
    (𝕜 := ℝ)
  exact (Complex.imCLM.analyticAt _).comp
    (AnalyticAt.comp (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + q.2 * I) hΦ (n52_ift_line_analyticAt p))

/-- `y` is real-analytic at every point of `(0, π)`. -/
theorem n52_ift_y_analyticAt {x₀ : ℝ} (h0 : 0 < x₀) (hπ : x₀ < π) :
    AnalyticAt ℝ n52_ift_y x₀ := by
  obtain ⟨hy0, hz0⟩ := n52_ift_y_spec h0 hπ
  set y₀ := n52_ift_y x₀
  have hd : HasDerivAt (fun y ↦ n52_ift_F (x₀, y)) (N48.n48_ePhiD (x₀ + y₀ * I)).re y₀ :=
    N48.n48_e_hasDerivAt_line h0 hπ y₀
  have hc0 : (N48.n48_ePhiD (x₀ + y₀ * I)).re ≠ 0 :=
    ((N48.n48_e_PhiD_re_lt h0 hπ y₀).trans (by linarith)).ne
  obtain ⟨ψ, hψa, hψ0, hψF⟩ :=
    QSeries.Analytic.exists_analyticAt_implicit (n52_ift_F_analyticAt (p := (x₀, y₀)) h0 hπ)
      hd hc0
  have hF0 : n52_ift_F (x₀, y₀) = 0 := by
    simp only [n52_ift_F]; rw [N48.n48_e_Phic_eq h0 hπ hy0.le]; exact hz0
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < ψ x :=
    Filter.Tendsto.eventually hψa.continuousAt (lt_mem_nhds (by rw [hψ0]; exact hy0))
  refine hψa.congr ?_
  filter_upwards [hψF, hpos, Ioo_mem_nhds h0 hπ] with x hx1 hx2 hx3
  rw [hF0] at hx1
  refine n52_ift_y_unique hx3.1 hx3.2 hx2 ?_
  rw [← N48.n48_e_Phic_eq hx3.1 hx3.2 hx2.le]; exact hx1

/-- The even extension `Y(x) = y(|x|)`, `Y(0) = log φ`. -/
def n52_ift_Y (x : ℝ) : ℝ := if x = 0 then Real.log Real.goldenRatio else n52_ift_y |x|

lemma n52_ift_Y_neg (x : ℝ) : n52_ift_Y (-x) = n52_ift_Y x := by
  simp [n52_ift_Y, abs_neg]

lemma n52_ift_Y_of_pos {x : ℝ} (hx : 0 < x) : n52_ift_Y x = n52_ift_y x := by
  simp [n52_ift_Y, hx.ne', abs_of_pos hx]

lemma n52_ift_RG_pos : 0 < V210.RG := by
  unfold V210.RG; positivity

/-- `Y` is real-analytic at `0`. -/
theorem n52_ift_Y_analyticAt_zero : AnalyticAt ℝ n52_ift_Y 0 := by
  obtain ⟨u, hu, ⟨σ, -, -, -, -, -, -, -, -, -, -, -, hsymm, hsign⟩, -⟩ := Z6.lemmaP240bc
  have hua : AnalyticAt ℂ u ((0 : ℝ) : ℂ) := by
    rw [ofReal_zero]; exact hu.diff.analyticAt (ball_mem_nhds 0 n52_ift_RG_pos)
  set a : ℝ → ℝ := fun s ↦ (u s).re
  set b : ℝ → ℝ := fun s ↦ (u s).im
  have ha : AnalyticAt ℝ a 0 := AnalyticAt.re_ofReal hua
  have hb : AnalyticAt ℝ b 0 := AnalyticAt.im_ofReal hua
  obtain ⟨c, hc, hdc⟩ := hu.deriv0
  have hda : HasDerivAt a c 0 := by
    have h := (hua.differentiableAt.hasDerivAt).real_of_complex
    rw [ofReal_zero, hdc] at h
    simpa using h
  have ha0 : a 0 = 0 := by simp [a, hu.zero]
  have hb0 : b 0 = Real.log Real.goldenRatio := by simp [b, hu.zero]
  -- `Y ∘ a = b` near `0`
  have hkey : ∀ᶠ s in 𝓝 (0 : ℝ), n52_ift_Y (a s) = b s := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 n52_ift_RG_pos) n52_ift_RG_pos] with s hs
    have hsb : (s : ℂ) ∈ ball (0 : ℂ) V210.RG := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact hs
    have habs : |s| < V210.RG := abs_lt.2 hs
    have hG := hu.mapsTo s hsb
    obtain ⟨hGre, hGim, -⟩ := hG
    have hphi := hu.phi s hsb
    have him0 : (V210.Phi (u s)).im = 0 := by
      rw [hphi]; simp [← ofReal_pow]
    have hπ8 : (0.8 : ℝ) < π := by linarith [Real.pi_gt_three]
    have hbpos : 0 < b s := by simp only [b]; linarith
    rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
    · -- `s < 0`: use `u(−s) = −conj u(s)`
      have has : a s < 0 := (hsign s habs).2 hs0
      have hm := hsymm s hsb
      have hmb : ((-s : ℝ) : ℂ) ∈ ball (0 : ℂ) V210.RG := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_neg, abs_lt]; exact hs
      have hphi' := hu.phi (-s : ℝ) hmb
      have e1 : -conj (s : ℂ) = ((-s : ℝ) : ℂ) := by simp
      rw [e1] at hm
      have hw : u ((-s : ℝ) : ℂ) = ((-a s : ℝ) : ℂ) + (b s : ℂ) * I := by
        rw [hm]; apply Complex.ext <;> simp [a, b]
      have him1 : (V210.Phi (((-a s : ℝ) : ℂ) + (b s : ℂ) * I)).im = 0 := by
        rw [← hw, hphi']; simp [← ofReal_pow]
      have e2 := n52_ift_y_unique (by linarith) (by linarith [abs_lt.1 hGre]) hbpos him1
      simp only [n52_ift_Y, has.ne, ↓reduceIte, abs_of_neg has, ← e2]
    · subst hs0; rw [ha0, hb0]; simp [n52_ift_Y]
    · have has : 0 < a s := (hsign s habs).1 hs0
      have hw : u s = ((a s : ℝ) : ℂ) + (b s : ℂ) * I := (Complex.re_add_im _).symm
      have him1 : (V210.Phi (((a s : ℝ) : ℂ) + (b s : ℂ) * I)).im = 0 := by rw [← hw]; exact him0
      have e2 := n52_ift_y_unique has (by linarith [abs_lt.1 hGre]) hbpos him1
      rw [n52_ift_Y_of_pos has, ← e2]
  have hcomp : AnalyticAt ℝ (n52_ift_Y ∘ a) 0 := hb.congr (hkey.mono fun s hs ↦ hs.symm)
  have hd0 : deriv a 0 ≠ 0 := by rw [hda.deriv]; exact hc.ne'
  rw [analyticAt_comp_iff_of_deriv_ne_zero ha hd0, ha0] at hcomp
  exact hcomp

/-- `Y` is real-analytic on `(−π, π)`. -/
theorem n52_ift_Y_analyticOnNhd : AnalyticOnNhd ℝ n52_ift_Y (Ioo (-π) π) := by
  intro x hx
  rcases lt_trichotomy x 0 with h | h | h
  · have ha : AnalyticAt ℝ (fun x ↦ n52_ift_y (-x)) x :=
      AnalyticAt.comp (g := n52_ift_y) (f := fun x : ℝ ↦ -x)
        (n52_ift_y_analyticAt (by linarith) (by linarith [hx.1])) (analyticAt_id.neg)
    refine ha.congr ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [← n52_ift_Y_neg, n52_ift_Y_of_pos (by linarith [show z < 0 from hz])]
  · subst h; exact n52_ift_Y_analyticAt_zero
  · refine (n52_ift_y_analyticAt h hx.2).congr ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    rw [n52_ift_Y_of_pos hz]

lemma n52_ift_y_le {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    n52_ift_y x ≤ (π - x) * Real.log 2 / (2 * x) := by
  obtain ⟨hy, hz⟩ := n52_ift_y_spec h0 hπ
  obtain ⟨h1, h2⟩ := N48.n48_eP303_a.2.2 x _ h0 hπ hy hz
  exact h1.trans h2

theorem n52_ift_y_tendsto_zero :
    Tendsto n52_ift_y (𝓝[>] 0) (𝓝 (Real.log Real.goldenRatio)) := by
  have h := (n52_ift_Y_analyticAt_zero.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [show n52_ift_Y 0 = Real.log Real.goldenRatio by simp [n52_ift_Y]] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact n52_ift_Y_of_pos hx

theorem n52_ift_y_tendsto_pi : Tendsto n52_ift_y (𝓝[<] π) (𝓝 0) := by
  have hc : Tendsto (fun x : ℝ ↦ (π - x) * Real.log 2 / (2 * x)) (𝓝[<] π) (𝓝 0) := by
    have : Tendsto (fun x : ℝ ↦ (π - x) * Real.log 2 / (2 * x)) (𝓝 π)
        (𝓝 ((π - π) * Real.log 2 / (2 * π))) :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousAt.div
        (continuous_const.mul continuous_id).continuousAt (by positivity)
    rw [sub_self, zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ x in 𝓝[<] π, x ∈ Ioo 0 π :=
    Ioo_mem_nhdsLT (by linarith [Real.pi_gt_three])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards [hmem] with x hx; exact (n52_ift_y_spec hx.1 hx.2).1.le
  · filter_upwards [hmem] with x hx; exact n52_ift_y_le hx.1 hx.2

/-- **Lemma P303 (b)** of v232: `y` is real-analytic on `(0, π)`, `y(x) → log φ` as `x → 0`,
`y(x) → 0` as `x → π`, and `y` extends to an even real-analytic function near `0`.

[formalises: v232 Lemma P303 (b)]

Scope: `y(x)` is `n52_ift_y`, the unique `y > 0` with `Im Φ(x + iy) = 0` of part (a);
"real-analytic" is `AnalyticAt ℝ` at every point; the even extension is `Y(x) = y(|x|)`,
`Y(0) = log φ` (`n52_ift_Y`), analytic on all of `(−π, π)`. The proof near `0` uses the
function `u(𝗌)` of Lemma P240 of v210 (`Z6.lemmaP240bc`) in place of `G = Im Φ/x`. -/
theorem n52_ift_P303_b :
    (∀ x : ℝ, 0 < x → x < π → AnalyticAt ℝ n52_ift_y x) ∧
    Tendsto n52_ift_y (𝓝[>] 0) (𝓝 (Real.log Real.goldenRatio)) ∧
    Tendsto n52_ift_y (𝓝[<] π) (𝓝 0) ∧
    (∀ x : ℝ, n52_ift_Y (-x) = n52_ift_Y x) ∧ (∀ x : ℝ, 0 < x → n52_ift_Y x = n52_ift_y x) ∧
    n52_ift_Y 0 = Real.log Real.goldenRatio ∧ AnalyticOnNhd ℝ n52_ift_Y (Ioo (-π) π) :=
  ⟨fun _ h0 hπ ↦ n52_ift_y_analyticAt h0 hπ, n52_ift_y_tendsto_zero, n52_ift_y_tendsto_pi,
    n52_ift_Y_neg, fun _ h ↦ n52_ift_Y_of_pos h, by simp [n52_ift_Y], n52_ift_Y_analyticOnNhd⟩

/-! ### Part (c) -/

/-- `Φ_c(x) = Φ(x + iy(x))`. -/
def n52_ift_Phic (x : ℝ) : ℂ := V210.Phi (x + n52_ift_y x * I)

/-- `Φ′(x + iy(x))`. -/
def n52_ift_D (x : ℝ) : ℂ := N48.n48_ePhiD (x + n52_ift_y x * I)

lemma n52_ift_hasDerivAt_path {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) + n52_ift_y x * I) (1 + deriv n52_ift_y x * I) x := by
  have hy := (n52_ift_y_analyticAt h0 hπ).differentiableAt.hasDerivAt
  have := (hasDerivAt_id x).ofReal_comp.fun_add (hy.ofReal_comp.mul_const I)
  simpa using this

lemma n52_ift_hasDerivAt_c {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    HasDerivAt (fun x : ℝ ↦ N48.n48_ePhic (x + n52_ift_y x * I))
      (n52_ift_D x * (1 + deriv n52_ift_y x * I)) x :=
  HasDerivAt.comp (h₂ := N48.n48_ePhic) x
    (N48.n48_e_hasDerivAt_Phic (N48.n48_e_mem_Uslit h0 hπ _)) (n52_ift_hasDerivAt_path h0 hπ)

lemma n52_ift_ev_eq {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    (fun x : ℝ ↦ V210.Phi (x + n52_ift_y x * I)) =ᶠ[𝓝 x]
      fun x : ℝ ↦ N48.n48_ePhic (x + n52_ift_y x * I) := by
  filter_upwards [Ioo_mem_nhds h0 hπ] with z hz
  exact (N48.n48_e_Phic_eq hz.1 hz.2 (n52_ift_y_spec hz.1 hz.2).1.le).symm

lemma n52_ift_D_re_neg {x : ℝ} (h0 : 0 < x) (hπ : x < π) : (n52_ift_D x).re < 0 :=
  (N48.n48_e_PhiD_re_lt h0 hπ _).trans (by linarith)

/-- `Im(Φ′·(1 + iy′)) = 0`, that is `Im Φ′ + y′·Re Φ′ = 0`. -/
lemma n52_ift_im_zero {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    (n52_ift_D x).im + deriv n52_ift_y x * (n52_ift_D x).re = 0 := by
  have h1 := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x (n52_ift_hasDerivAt_c h0 hπ)
  have hev : (fun z : ℝ ↦ (N48.n48_ePhic (z + n52_ift_y z * I)).im) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h0 hπ] with z hz
    rw [N48.n48_e_Phic_eq hz.1 hz.2 (n52_ift_y_spec hz.1 hz.2).1.le]
    exact (n52_ift_y_spec hz.1 hz.2).2
  have h2 := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  have h3 := h1.unique h2
  simp only [Complex.imCLM_apply, mul_im, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_zero, add_im, one_im, zero_add] at h3
  linarith

lemma n52_ift_deriv_value {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    n52_ift_D x * (1 + deriv n52_ift_y x * I) =
      ((‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re : ℝ) : ℂ) := by
  have h := n52_ift_im_zero h0 hπ
  have ha := (n52_ift_D_re_neg h0 hπ).ne
  have hn : ‖n52_ift_D x‖ ^ 2 = (n52_ift_D x).re ^ 2 + (n52_ift_D x).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [mul_re, add_re, one_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_im, one_im, zero_add, hn]
    field_simp
    linear_combination (-(n52_ift_D x).im) * h
  · simp only [mul_im, add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_im, one_im, zero_add]
    linarith

/-- `Φ_c′ = |Φ′|²/Re Φ′`. -/
theorem n52_ift_hasDerivAt_Phic {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    HasDerivAt n52_ift_Phic ((‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re : ℝ) : ℂ) x := by
  rw [← n52_ift_deriv_value h0 hπ]
  exact (n52_ift_hasDerivAt_c h0 hπ).congr_of_eventuallyEq (n52_ift_ev_eq h0 hπ)

lemma n52_ift_deriv_neg {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    ‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re < 0 := by
  have ha := n52_ift_D_re_neg h0 hπ
  have hD : n52_ift_D x ≠ 0 := fun h ↦ by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  exact div_neg_of_pos_of_neg (by positivity) ha

lemma n52_ift_hasDerivAt_Phic_re {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    HasDerivAt (fun x ↦ (n52_ift_Phic x).re) (‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re) x := by
  have h := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x (n52_ift_hasDerivAt_Phic h0 hπ)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h

theorem n52_ift_Phic_strictAntiOn : StrictAntiOn (fun x ↦ (n52_ift_Phic x).re) (Ioo 0 π) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 π)
    (fun x hx ↦ (n52_ift_hasDerivAt_Phic_re hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ioo] at hx
  rw [(n52_ift_hasDerivAt_Phic_re hx.1 hx.2).deriv]
  exact n52_ift_deriv_neg hx.1 hx.2

theorem n52_ift_Phic_tendsto_zero :
    Tendsto n52_ift_Phic (𝓝[>] 0) (𝓝 (V210.A0 : ℂ)) := by
  have hpath : Tendsto (fun x : ℝ ↦ (x : ℂ) + n52_ift_y x * I) (𝓝[>] 0) (𝓝 V210.u0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp n52_ift_y_tendsto_zero).mul_const I
    have := h1.add h2
    have e : V210.u0 = ((0 : ℝ) : ℂ) + (Real.log Real.goldenRatio : ℂ) * I := by
      rw [show V210.u0 = I * Real.log Real.goldenRatio from rfl]; push_cast; ring
    rw [e]; exact this
  have hpos : 0 < V210.u0.im := by
    rw [show V210.u0 = I * Real.log Real.goldenRatio from rfl]
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    exact Real.log_pos Real.one_lt_goldenRatio
  have hc : ContinuousAt V210.Phi V210.u0 := by
    have hF := (Z6.lemmaP240a.2.2.1 V210.u0 hpos).continuousAt
    have e : V210.Phi = fun u ↦ (V210.A0 : ℂ) - V210.fF u := by
      funext u; simp [V210.fF]
    rw [e]; exact continuousAt_const.sub hF
  have hv : V210.Phi V210.u0 = V210.A0 := by
    have := V210.fF_u0; rw [V210.fF] at this; linear_combination -this
  rw [← hv]
  exact hc.tendsto.comp hpath

lemma n52_ift_Phi_pi : V210.Phi (π : ℂ) = ((-13 * π ^ 2 / 24 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := Phi_re_im π
  rw [Cc2_eq Real.pi_pos.le (by linarith [Real.pi_pos])] at h1
  rw [Cl2_pi] at h2
  apply Complex.ext
  · rw [h1, ofReal_re]; ring
  · rw [h2, ofReal_im]; ring

theorem n52_ift_Phic_tendsto_pi :
    Tendsto n52_ift_Phic (𝓝[<] π) (𝓝 ((-13 * π ^ 2 / 24 : ℝ) : ℂ)) := by
  have hmem : ∀ᶠ x in 𝓝[<] π, x ∈ Ioo 0 π :=
    Ioo_mem_nhdsLT (by linarith [Real.pi_gt_three])
  have hpath : Tendsto (fun x : ℝ ↦ (x : ℂ) + n52_ift_y x * I) (𝓝[<] π) (𝓝 (π : ℂ)) := by
    have h1 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] π) (𝓝 (π : ℂ)) :=
      (Complex.continuous_ofReal.tendsto π).mono_left nhdsWithin_le_nhds
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp n52_ift_y_tendsto_pi).mul_const I
    have := h1.add h2
    simpa using this
  have hw : Tendsto (fun x : ℝ ↦ cexp (I * ((x : ℂ) + n52_ift_y x * I))) (𝓝[<] π)
      (𝓝[closedBall 0 1] (cexp (I * π))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _).comp
        hpath
    · filter_upwards [hmem] with x hx
      rw [mem_closedBall_zero_iff, (N48.n48_e_exp_line x _).2, Real.exp_le_one_iff]
      linarith [(n52_ift_y_spec hx.1 hx.2).1]
  have hmemπ : cexp (I * π) ∈ closedBall (0 : ℂ) 1 := by
    rw [mul_comm, Complex.exp_pi_mul_I, mem_closedBall_zero_iff, norm_neg, norm_one]
  have hL := ((continuousOn_Li2 _ hmemπ).tendsto).comp hw
  have hlim : Tendsto n52_ift_Phic (𝓝[<] π) (𝓝 (V210.Phi π)) := by
    unfold n52_ift_Phic V210.Phi
    exact ((hpath.pow 2).neg.div_const 2).add (hL.div_const 2)
  rwa [n52_ift_Phi_pi] at hlim

/-- **Lemma P303 (c)** of v232: `Φ_c(x) = Φ(x + iy(x))` is real and strictly decreasing on
`(0, π)`, with `Φ_c′ = |Φ′|²/Re Φ′ < 0` (and `y′ = −Im Φ′/Re Φ′`), `Φ_c(0⁺) = A₀` and
`Φ_c(π⁻) = −13π²/24`.

[formalises: v232 Lemma P303 (c)]

Scope: `Φ` is `V210.Phi` (series of `Li₂`), `Φ′ = N48.n48_ePhiD` (`−u − (i/2)·log(1 − e^{iu})`),
`y = n52_ift_y`, `A₀ = π²/20` (`V210.A0`); "strictly decreasing" for the real-valued `Re Φ_c`;
the derivative is the complex derivative of `x ↦ Φ_c(x)` (it is real); the end values are
one-sided limits of `Φ_c` in `ℂ`. -/
theorem n52_ift_P303_c :
    (∀ x : ℝ, 0 < x → x < π → (n52_ift_Phic x).im = 0) ∧
    (∀ x : ℝ, 0 < x → x < π →
      HasDerivAt n52_ift_y (-(n52_ift_D x).im / (n52_ift_D x).re) x ∧
      HasDerivAt n52_ift_Phic ((‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re : ℝ) : ℂ) x ∧
      ‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re < 0) ∧
    StrictAntiOn (fun x ↦ (n52_ift_Phic x).re) (Ioo 0 π) ∧
    Tendsto n52_ift_Phic (𝓝[>] 0) (𝓝 (V210.A0 : ℂ)) ∧
    Tendsto n52_ift_Phic (𝓝[<] π) (𝓝 ((-13 * π ^ 2 / 24 : ℝ) : ℂ)) := by
  refine ⟨fun x h0 hπ ↦ (n52_ift_y_spec h0 hπ).2, fun x h0 hπ ↦ ⟨?_, n52_ift_hasDerivAt_Phic h0 hπ,
    n52_ift_deriv_neg h0 hπ⟩, n52_ift_Phic_strictAntiOn, n52_ift_Phic_tendsto_zero,
    n52_ift_Phic_tendsto_pi⟩
  have hy := (n52_ift_y_analyticAt h0 hπ).differentiableAt.hasDerivAt
  have e : deriv n52_ift_y x = -(n52_ift_D x).im / (n52_ift_D x).re := by
    have := n52_ift_im_zero h0 hπ
    have ha := (n52_ift_D_re_neg h0 hπ).ne
    field_simp
    linarith
  rwa [e] at hy

/-! ### Part (d) -/

/-- `r(x) = A₀ − Φ_c(x)`. -/
def n52_ift_r (x : ℝ) : ℝ := V210.A0 - (n52_ift_Phic x).re

/-- The inverse `x(r)` of `r` on `(0, π)`. -/
def n52_ift_xr : ℝ → ℝ := Function.invFunOn n52_ift_r (Ioo 0 π)

/-- `u₊(r) = x(r) + i·y(x(r))`. -/
def n52_ift_up (r : ℝ) : ℂ := n52_ift_xr r + n52_ift_y (n52_ift_xr r) * I

/-- `u₋(r) = −\overline{u₊(r)}`. -/
def n52_ift_um (r : ℝ) : ℂ := -conj (n52_ift_up r)

lemma n52_ift_A0 : V210.A0 = π ^ 2 / 20 := rfl

lemma n52_ift_r_strictMonoOn : StrictMonoOn n52_ift_r (Ioo 0 π) := fun a ha b hb hab ↦ by
  have := n52_ift_Phic_strictAntiOn ha hb hab
  simp only [n52_ift_r]; linarith

lemma n52_ift_hasDerivAt_r {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    HasDerivAt n52_ift_r (-(‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re)) x := by
  have := (hasDerivAt_const x V210.A0).fun_sub (n52_ift_hasDerivAt_Phic_re h0 hπ)
  rw [zero_sub] at this
  exact this

lemma n52_ift_r_continuousOn : ContinuousOn n52_ift_r (Ioo 0 π) :=
  fun _ hx ↦ (n52_ift_hasDerivAt_r hx.1 hx.2).continuousAt.continuousWithinAt

lemma n52_ift_r_tendsto_zero : Tendsto n52_ift_r (𝓝[>] 0) (𝓝 0) := by
  have h := ((Complex.continuous_re.tendsto _).comp n52_ift_Phic_tendsto_zero).const_sub
    V210.A0
  simp only [Function.comp_def, ofReal_re, sub_self] at h
  exact h

lemma n52_ift_r_tendsto_pi : Tendsto n52_ift_r (𝓝[<] π) (𝓝 (71 * π ^ 2 / 120)) := by
  have h := ((Complex.continuous_re.tendsto _).comp n52_ift_Phic_tendsto_pi).const_sub V210.A0
  have e : V210.A0 - ((-13 * π ^ 2 / 24 : ℝ) : ℂ).re = 71 * π ^ 2 / 120 := by
    rw [ofReal_re, n52_ift_A0]; ring
  rw [e] at h
  simp only [Function.comp_def] at h
  exact h

lemma n52_ift_r_mem {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    n52_ift_r x ∈ Ioo 0 (71 * π ^ 2 / 120) := by
  constructor
  · have hx1 : (0 : ℝ) < x / 2 := by linarith
    have hle : 0 ≤ n52_ift_r (x / 2) := by
      refine le_of_tendsto n52_ift_r_tendsto_zero ?_
      filter_upwards [Ioo_mem_nhdsGT hx1] with z hz
      exact (n52_ift_r_strictMonoOn ⟨hz.1, by linarith [hz.2]⟩ ⟨hx1, by linarith⟩ hz.2).le
    linarith [n52_ift_r_strictMonoOn ⟨hx1, by linarith⟩ ⟨h0, hπ⟩ (by linarith : x / 2 < x)]
  · have hx2 : (x + π) / 2 < π := by linarith
    have hle : n52_ift_r ((x + π) / 2) ≤ 71 * π ^ 2 / 120 := by
      refine ge_of_tendsto n52_ift_r_tendsto_pi ?_
      filter_upwards [Ioo_mem_nhdsLT hx2] with z hz
      exact (n52_ift_r_strictMonoOn ⟨by linarith, hx2⟩ ⟨by linarith [hz.1], hz.2⟩ hz.1).le
    linarith [n52_ift_r_strictMonoOn ⟨h0, hπ⟩ ⟨by linarith, hx2⟩ (by linarith : x < (x + π) / 2)]

lemma n52_ift_r_surj {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    ∃ x ∈ Ioo 0 π, n52_ift_r x = r := by
  have hp := Real.pi_pos
  obtain ⟨a, ha1, ha2⟩ := ((n52_ift_r_tendsto_zero.eventually (gt_mem_nhds hr.1)).and
    (Ioo_mem_nhdsGT hp)).exists
  obtain ⟨b, hb1, hb2⟩ := ((n52_ift_r_tendsto_pi.eventually (lt_mem_nhds hr.2)).and
    (Ioo_mem_nhdsLT hp)).exists
  have hab : a ≤ b := by
    by_contra h
    have := n52_ift_r_strictMonoOn hb2 ha2 (lt_of_not_ge h)
    linarith
  have hsub : Icc a b ⊆ Ioo 0 π := fun z hz ↦ ⟨by linarith [ha2.1, hz.1], by linarith [hb2.2, hz.2]⟩
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hab (n52_ift_r_continuousOn.mono hsub)
    ⟨ha1.le, hb1.le⟩
  exact ⟨x, hsub hx, hxr⟩

lemma n52_ift_r_bijOn : BijOn n52_ift_r (Ioo 0 π) (Ioo 0 (71 * π ^ 2 / 120)) :=
  ⟨fun _ hx ↦ n52_ift_r_mem hx.1 hx.2, n52_ift_r_strictMonoOn.injOn,
    fun _ hr ↦ n52_ift_r_surj hr⟩

lemma n52_ift_path_analyticAt {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    AnalyticAt ℝ (fun x : ℝ ↦ (x : ℂ) + n52_ift_y x * I) x :=
  (Complex.ofRealCLM.analyticAt x).add
    (((Complex.ofRealCLM.analyticAt _).comp (n52_ift_y_analyticAt h0 hπ)).mul analyticAt_const)

lemma n52_ift_r_analyticAt {x : ℝ} (h0 : 0 < x) (hπ : x < π) : AnalyticAt ℝ n52_ift_r x := by
  have hΦ := (n52_ift_Phic_analyticAt
    (N48.n48_e_mem_Uslit h0 hπ (n52_ift_y x))).restrictScalars (𝕜 := ℝ)
  have hc : AnalyticAt ℝ (fun x : ℝ ↦ N48.n48_ePhic (x + n52_ift_y x * I)) x :=
    AnalyticAt.comp (f := fun x : ℝ ↦ (x : ℂ) + n52_ift_y x * I) hΦ
      (n52_ift_path_analyticAt h0 hπ)
  have hc' : AnalyticAt ℝ n52_ift_Phic x := hc.congr (n52_ift_ev_eq h0 hπ).symm
  exact analyticAt_const.sub ((Complex.reCLM.analyticAt _).comp hc')

lemma n52_ift_xr_spec {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    n52_ift_xr r ∈ Ioo 0 π ∧ n52_ift_r (n52_ift_xr r) = r :=
  ⟨Function.invFunOn_mem (n52_ift_r_surj hr), Function.invFunOn_eq (n52_ift_r_surj hr)⟩

lemma n52_ift_xr_r {x : ℝ} (hx : x ∈ Ioo 0 π) : n52_ift_xr (n52_ift_r x) = x :=
  n52_ift_r_strictMonoOn.injOn.leftInvOn_invFunOn hx

lemma n52_ift_xr_analyticAt {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    AnalyticAt ℝ n52_ift_xr r := by
  obtain ⟨hx, hxr⟩ := n52_ift_xr_spec hr
  set x := n52_ift_xr r
  have hd : deriv n52_ift_r x ≠ 0 := by
    rw [(n52_ift_hasDerivAt_r hx.1 hx.2).deriv, neg_ne_zero]
    exact (n52_ift_deriv_neg hx.1 hx.2).ne
  have h := QSeries.Analytic.analyticAt_of_eventually_leftInverse (g := n52_ift_xr)
    (n52_ift_r_analyticAt hx.1 hx.2) hd
    (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz; exact n52_ift_xr_r hz)
  rwa [hxr] at h

lemma n52_ift_up_analyticAt {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    AnalyticAt ℝ n52_ift_up r := by
  obtain ⟨hx, -⟩ := n52_ift_xr_spec hr
  have h1 := n52_ift_xr_analyticAt hr
  have h2 : AnalyticAt ℝ (fun r ↦ n52_ift_y (n52_ift_xr r)) r :=
    AnalyticAt.comp (g := n52_ift_y) (n52_ift_y_analyticAt hx.1 hx.2) h1
  exact ((Complex.ofRealCLM.analyticAt _).comp h1).add
    (((Complex.ofRealCLM.analyticAt _).comp h2).mul analyticAt_const)

lemma n52_ift_um_analyticAt {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    AnalyticAt ℝ n52_ift_um r :=
  ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (n52_ift_up_analyticAt hr)).neg

lemma n52_ift_Phi_up {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    V210.Phi (n52_ift_up r) = V210.A0 - r := by
  obtain ⟨hx, hxr⟩ := n52_ift_xr_spec hr
  have him := (n52_ift_y_spec hx.1 hx.2).2
  simp only [n52_ift_r, n52_ift_Phic] at hxr
  apply Complex.ext
  · simp only [n52_ift_up, sub_re, ofReal_re]; linarith
  · simp only [n52_ift_up, sub_im, ofReal_im, sub_zero]; exact him

lemma n52_ift_Phi_um {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    V210.Phi (n52_ift_um r) = V210.A0 - r := by
  rw [n52_ift_um, V210.Phi_neg_conj, n52_ift_Phi_up hr, map_sub, Complex.conj_ofReal,
    Complex.conj_ofReal]

/-- The identification with `u(±(2r)^{1/2})` of Lemma P240 of v210. -/
lemma n52_ift_u240 {u : ℂ → ℂ} (hu : V210.Hyp240 u) {r : ℝ} (hr0 : 0 < r) (hr : r < 0.27) :
    u (√(2 * r) : ℝ) = n52_ift_up r ∧ u ((-√(2 * r) : ℝ) : ℂ) = n52_ift_um r := by
  obtain ⟨σ, -, -, -, -, -, -, -, -, -, -, -, hsymm, hsign⟩ := Z6.z6_P240b hu
  set s := √(2 * r)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsR : s < V210.RG := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hss : s ^ 2 = 2 * r := Real.sq_sqrt (by linarith)
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) V210.RG := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hs0.le]; exact hsR
  set w := u s
  obtain ⟨hGre, hGim, -⟩ := hu.mapsTo s hsb
  have hre : 0 < w.re := (hsign s (by rw [abs_of_pos hs0]; exact hsR)).1 hs0
  have hphi : V210.Phi w = V210.A0 - r := by
    rw [hu.phi s hsb, ← ofReal_pow, hss]; push_cast; ring
  have hπ8 : (0.8 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hreπ : w.re < π := by linarith [abs_lt.1 hGre]
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im _).symm
  have hy : w.im = n52_ift_y w.re := by
    refine n52_ift_y_unique hre hreπ (by linarith) ?_
    rw [← hw, hphi]; simp
  have hrr : n52_ift_r w.re = r := by
    simp only [n52_ift_r, n52_ift_Phic]
    rw [← hy, ← hw, hphi]; simp
  have hrmem : r ∈ Ioo 0 (71 * π ^ 2 / 120) := by
    rw [← hrr]; exact n52_ift_r_mem hre hreπ
  have hx : n52_ift_xr r = w.re := by rw [← hrr]; exact n52_ift_xr_r ⟨hre, hreπ⟩
  have hup : w = n52_ift_up r := by
    rw [n52_ift_up, hx, ← hy]; exact hw
  refine ⟨hup, ?_⟩
  have hm := hsymm s hsb
  rw [show -conj (s : ℂ) = ((-s : ℝ) : ℂ) by simp] at hm
  rw [hm, n52_ift_um, ← hup]

/-- **Lemma P303 (d)** of v232: `r = A₀ − Φ_c(x)` maps `(0, π)` analytically and one-to-one onto
`(0, 71π²/120)` (`71π²/120 = A₀ + 13π²/24`), with analytic inverse `x(r)`; `u₊(r) = x(r) +
i·y(x(r))` and `u₋(r) = −\overline{u₊(r)}` satisfy `Φ(u_±(r)) = A₀ − r`; for `0 < r < ρ_G = 0.27`,
`u_±(r) = u(±(2r)^{1/2})` for the function `u` of Lemma P240 of v210.

[formalises: v232 Lemma P303 (d)]

Scope: `r = n52_ift_r` (with the real part of `Φ_c`, which is real by (c)), `x(r) = n52_ift_xr`
(`Function.invFunOn` on `(0, π)`), "analytic" is `AnalyticAt ℝ` at every point (also for `u_±`
as maps `ℝ → ℂ`); the function `u` of Lemma P240 is any `u` with `V210.Hyp240 u` (the inverse
of `𝗌` of `Z6.lemmaP240bc`, which is an existence statement), and the identification is proved
for every such `u`. -/
theorem n52_ift_P303_d :
    StrictMonoOn n52_ift_r (Ioo 0 π) ∧ BijOn n52_ift_r (Ioo 0 π) (Ioo 0 (71 * π ^ 2 / 120)) ∧
    (∀ x ∈ Ioo 0 π, AnalyticAt ℝ n52_ift_r x ∧ n52_ift_xr (n52_ift_r x) = x) ∧
    (∀ r ∈ Ioo 0 (71 * π ^ 2 / 120), n52_ift_xr r ∈ Ioo 0 π ∧ n52_ift_r (n52_ift_xr r) = r ∧
      AnalyticAt ℝ n52_ift_xr r ∧ AnalyticAt ℝ n52_ift_up r ∧ AnalyticAt ℝ n52_ift_um r ∧
      V210.Phi (n52_ift_up r) = V210.A0 - r ∧ V210.Phi (n52_ift_um r) = V210.A0 - r) ∧
    (71 * π ^ 2 / 120 = V210.A0 + 13 * π ^ 2 / 24) ∧
    ∀ u : ℂ → ℂ, V210.Hyp240 u → ∀ r : ℝ, 0 < r → r < 0.27 →
      u (√(2 * r) : ℝ) = n52_ift_up r ∧ u ((-√(2 * r) : ℝ) : ℂ) = n52_ift_um r :=
  ⟨n52_ift_r_strictMonoOn, n52_ift_r_bijOn,
    fun x hx ↦ ⟨n52_ift_r_analyticAt hx.1 hx.2, n52_ift_xr_r hx⟩,
    fun r hr ↦ ⟨(n52_ift_xr_spec hr).1, (n52_ift_xr_spec hr).2, n52_ift_xr_analyticAt hr,
      n52_ift_up_analyticAt hr, n52_ift_um_analyticAt hr, n52_ift_Phi_up hr, n52_ift_Phi_um hr⟩,
    by rw [n52_ift_A0]; ring, fun _ hu _ hr0 hr ↦ n52_ift_u240 hu hr0 hr⟩

/-- **Lemma P303** of v232, whole: (a) `N48.n48_eP303_a`, (b) `n52_ift_P303_b`, (c)
`n52_ift_P303_c`, (d) `n52_ift_P303_d`, and (e) `N48.n48_eP303_e` at `y₃ = y(14/5)`.

[formalises: v232 Lemma P303]

Scope: as in the parts. `y(x)` is `n52_ift_y` (the unique zero of part (a)), `Φ` is `V210.Phi`,
`Φ′ = N48.n48_ePhiD`, `Φ_c = n52_ift_Phic`, `A₀ = V210.A0 = π²/20`, `H = V210.Hf`,
`V = V210.Vcl`; "real-analytic" is `AnalyticAt ℝ` at every point; the even extension of (b) is
`Y(x) = y(|x|)`, `Y(0) = log φ`, and is proved analytic via the function `u(𝗌)` of Lemma P240
of v210 instead of `G = Im Φ/x`; the `u` of Lemma P240 in (d) is any `u` with `V210.Hyp240 u`;
in (e) `X_Λ = 4Λ + 4`. -/
theorem n52_ift_P303_whole :
    ((∀ x y : ℝ, 0 < x → x < π → 0 ≤ y →
      HasDerivWithinAt (fun y' : ℝ ↦ (V210.Phi (x + y' * I)).im)
        (N48.n48_ePhiD (x + y * I)).re (Ici 0) y ∧
      (N48.n48_ePhiD (x + y * I)).re = -x + Complex.arg (1 - cexp (I * (x + y * I))) / 2 ∧
      (N48.n48_ePhiD (x + y * I)).re < -x) ∧
    (∀ x : ℝ, 0 < x → x < π → ∃! y : ℝ, 0 < y ∧ (V210.Phi (x + y * I)).im = 0) ∧
    (∀ x y : ℝ, 0 < x → x < π → 0 < y → (V210.Phi (x + y * I)).im = 0 →
      y ≤ Cl2 x / (2 * x) ∧ Cl2 x / (2 * x) ≤ (π - x) * Real.log 2 / (2 * x))) ∧
    ((∀ x : ℝ, 0 < x → x < π → AnalyticAt ℝ n52_ift_y x) ∧
    Tendsto n52_ift_y (𝓝[>] 0) (𝓝 (Real.log Real.goldenRatio)) ∧
    Tendsto n52_ift_y (𝓝[<] π) (𝓝 0) ∧
    (∀ x : ℝ, n52_ift_Y (-x) = n52_ift_Y x) ∧ (∀ x : ℝ, 0 < x → n52_ift_Y x = n52_ift_y x) ∧
    n52_ift_Y 0 = Real.log Real.goldenRatio ∧ AnalyticOnNhd ℝ n52_ift_Y (Ioo (-π) π)) ∧
    ((∀ x : ℝ, 0 < x → x < π → (n52_ift_Phic x).im = 0) ∧
    (∀ x : ℝ, 0 < x → x < π →
      HasDerivAt n52_ift_y (-(n52_ift_D x).im / (n52_ift_D x).re) x ∧
      HasDerivAt n52_ift_Phic ((‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re : ℝ) : ℂ) x ∧
      ‖n52_ift_D x‖ ^ 2 / (n52_ift_D x).re < 0) ∧
    StrictAntiOn (fun x ↦ (n52_ift_Phic x).re) (Ioo 0 π) ∧
    Tendsto n52_ift_Phic (𝓝[>] 0) (𝓝 (V210.A0 : ℂ)) ∧
    Tendsto n52_ift_Phic (𝓝[<] π) (𝓝 ((-13 * π ^ 2 / 24 : ℝ) : ℂ))) ∧
    (StrictMonoOn n52_ift_r (Ioo 0 π) ∧ BijOn n52_ift_r (Ioo 0 π) (Ioo 0 (71 * π ^ 2 / 120)) ∧
    (∀ x ∈ Ioo 0 π, AnalyticAt ℝ n52_ift_r x ∧ n52_ift_xr (n52_ift_r x) = x) ∧
    (∀ r ∈ Ioo 0 (71 * π ^ 2 / 120), n52_ift_xr r ∈ Ioo 0 π ∧ n52_ift_r (n52_ift_xr r) = r ∧
      AnalyticAt ℝ n52_ift_xr r ∧ AnalyticAt ℝ n52_ift_up r ∧ AnalyticAt ℝ n52_ift_um r ∧
      V210.Phi (n52_ift_up r) = V210.A0 - r ∧ V210.Phi (n52_ift_um r) = V210.A0 - r) ∧
    (71 * π ^ 2 / 120 = V210.A0 + 13 * π ^ 2 / 24) ∧
    ∀ u : ℂ → ℂ, V210.Hyp240 u → ∀ r : ℝ, 0 < r → r < 0.27 →
      u (√(2 * r) : ℝ) = n52_ift_up r ∧ u ((-√(2 * r) : ℝ) : ℂ) = n52_ift_um r) ∧
    (n52_ift_y (14 / 5) < 0.0424 ∧
    (∀ x : ℝ, 14 / 5 ≤ x → (V210.Phi (x + n52_ift_y (14 / 5) * I)).re < 0 ∧
      V210.Hf (x + n52_ift_y (14 / 5) * I) ≤ N48.n48_e_h (n52_ift_y (14 / 5)) x ∧
      N48.n48_e_h (n52_ift_y (14 / 5)) x ≤ N48.n48_e_h (n52_ift_y (14 / 5)) (14 / 5)) ∧
    N48.n48_e_h (n52_ift_y (14 / 5)) (14 / 5) < 0.032 ∧
    (∀ Λ x : ℝ, 4 * Λ + 4 ≤ x → ∀ t σ : ℝ, 0 < t → |σ| ≤ Λ →
      t * (V210.Phi (x + n52_ift_y (14 / 5) * I) / (t * (1 + σ * I))).re ≤
        -x ^ 2 / (4 * (1 + Λ ^ 2)))) := by
  obtain ⟨hy, hz⟩ := n52_ift_y_spec (x := 14 / 5) (by norm_num) (by linarith [Real.pi_gt_three])
  exact ⟨N48.n48_eP303_a, n52_ift_P303_b, n52_ift_P303_c, n52_ift_P303_d,
    N48.n48_eP303_e _ hy (by exact_mod_cast hz)⟩

end MockTheta.N52
