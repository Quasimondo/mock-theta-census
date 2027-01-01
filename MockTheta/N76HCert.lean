module

public import MockTheta.N76HLap
public import MockTheta.N76DP364
import Mathlib.Tactic

/-!
# The certificates of Lemmas P362–P365 as propositions, and their use

The interval-arithmetic certificates of v267–v270 (`certify_contour.py`, `certify_contour2.py`,
`certify_window.py`, `certify_high.py`, `certify_z1.py`) are not formalised. Each is stated here
as a proposition about contours `C_a` (`n76_h_P362`, `n76_h_P363`, `n76_h_P364b`,
`n76_h_P364c`, `n76_h_P365`).

**The form of the propositions.** A contour is given by points `p 0, …, p n` (`n ≤ 10`): the
horizontal ray from `−∞` to `p 0`, the segments `[p i, p (i+1)]`, the horizontal ray from `p n` to
`+∞` (`n76_h_onC`). The pieces of the text are cut at the two points `w₀ ± d/50` of the line
through `w₀` (direction `d`), so that `[p j, p (j+1)] = [w₀ + d/50, w₀ − d/50]` (the text has
`|s| ≥ 0.45`, `0.25`, `0.09`, `2.2` on both sides). Every point `w` of the contour satisfies the
inequalities of part (i) of the lemma (for `D = V(w) − V(w₀)`, `m = min(|w − w₀|², |w − w₀|)`)
and the geometric facts of part (ii) in the form used by the theorems: `−π < Im w < 3π`, and
`π ≤ Im w` implies `Re w ≤ 0` and `λ(w) = Re(e^{−iε_m}(w − iπ)) ≤ 0`.

**Additions to the text** (`n76_h_shape`), facts of the contours not stated in the lemmas:
`|w₀| ≤ 10`, `|p i − w₀| ≤ 10`, at most 10 segments, `d` in the closed second quadrant
(136.9°–153.5° in `contours.json`, `high.json`, `z1.json`; 124.1°–170.2° in `contours2.json`,
`windows.json`), the heights of the end rays (`Im p 0 ≥ 0`, `Im p n ≤ 0`), and that the contour
does not come back near the saddle: every point off the core segment has `|w − w₀| ≥ 1/50`.
These hold for the contours of the JSON tables in floating point (largest vertex distance 8.06,
largest `|w₀|` 3.09, smallest distance off the core `1/50`, attained at the ends of the core).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-- The points of the contour `p`: the segments and the two horizontal end rays. -/
def n76_h_onC (n : ℕ) (p : ℕ → ℂ) (w : ℂ) : Prop :=
  (∃ i < n, ∃ τ ∈ Icc (0 : ℝ) 1, w = p i + τ * (p (i + 1) - p i)) ∨
    ∃ r : ℝ, 0 ≤ r ∧ (w = p 0 - r ∨ w = p n + r)

/-- The points of the contour off the core segment `[p j, p (j+1)]`. -/
def n76_h_offC (n j : ℕ) (p : ℕ → ℂ) (w : ℂ) : Prop :=
  (∃ i < n, i ≠ j ∧ ∃ τ ∈ Icc (0 : ℝ) 1, w = p i + τ * (p (i + 1) - p i)) ∨
    ∃ r : ℝ, 0 ≤ r ∧ (w = p 0 - r ∨ w = p n + r)

/-- The shape of a contour through `w₀ = log W` (see the module docstring). -/
def n76_h_shape (W d : ℂ) (n j : ℕ) (p : ℕ → ℂ) : Prop :=
  n ≤ 10 ∧ j < n ∧ p j = Complex.log W + ((1 / 50 : ℝ) : ℂ) * d ∧
    p (j + 1) = Complex.log W - ((1 / 50 : ℝ) : ℂ) * d ∧ ‖d‖ = 1 ∧ d.re ≤ 0 ∧ 0 ≤ d.im ∧
    0 ≤ (p 0).im ∧ (p n).im ≤ 0 ∧ ‖Complex.log W‖ ≤ 10 ∧ (∀ i ≤ n, ‖p i - Complex.log W‖ ≤ 10) ∧
    ∀ w, n76_h_offC n j p w → 1 / 50 ≤ ‖w - Complex.log W‖

/-- Part (ii) of the lemmas at a point: the strip, and outside the wedge of the angle `εm`. -/
def n76_h_geo (εm : ℝ) (w : ℂ) : Prop :=
  -π < w.im ∧ w.im < 3 * π ∧
    (π ≤ w.im → w.re ≤ 0 ∧ (cexp (-((εm : ℂ) * I)) * (w - π * I)).re ≤ 0)

/-- A certified contour of the kind of Lemmas P362, P363, P364 (c), P365: on `C_a`,
`Im D ≥ c·m`, `Re D ≤ 0`, the geometry of part (ii) for the angle `εm`, and
`π − |Im w₀| ≥ 2/25`. -/
def n76_h_cert (a c εm : ℝ) (W : ℂ) : Prop :=
  |(Complex.log W).im| ≤ π - 2 / 25 ∧ ∃ n j : ℕ, ∃ p : ℕ → ℂ, ∃ d : ℂ, n76_h_shape W d n j p ∧
    ∀ w, n76_h_onC n p w → n76_h_geo εm w ∧
      c * min (‖w - Complex.log W‖ ^ 2) ‖w - Complex.log W‖ ≤
        (n51_gV a w - n51_gV a (Complex.log W)).im ∧
      (n51_gV a w - n51_gV a (Complex.log W)).re ≤ 0

/-- A certified window contour of Lemma P364 (b): `Im(e^{−iε₁}D) ≥ c·m` and `Im(e^{−iε₂}D) ≥ c·m`
on `C_a`, with the geometry of part (ii) for the angle `ε₂`. -/
def n76_h_certW (a c ε₁ ε₂ : ℝ) (W : ℂ) : Prop :=
  |(Complex.log W).im| ≤ π - 2 / 25 ∧ ∃ n j : ℕ, ∃ p : ℕ → ℂ, ∃ d : ℂ, n76_h_shape W d n j p ∧
    ∀ w, n76_h_onC n p w → n76_h_geo ε₂ w ∧
      c * min (‖w - Complex.log W‖ ^ 2) ‖w - Complex.log W‖ ≤
        (cexp (-((ε₁ : ℂ) * I)) * (n51_gV a w - n51_gV a (Complex.log W))).im ∧
      c * min (‖w - Complex.log W‖ ^ 2) ‖w - Complex.log W‖ ≤
        (cexp (-((ε₂ : ℂ) * I)) * (n51_gV a w - n51_gV a (Complex.log W))).im

/-- **Lemma P362** of v267 (certificate `certify_contour.py`, not formalised): for
`0.30 ≤ a ≤ 0.95` a contour with `c = 0.05`, outside the wedge of `60°`. -/
def n76_h_P362 : Prop :=
  ∀ a ∈ Icc (0.30 : ℝ) 0.95, n76_h_cert a (1 / 20) (π / 3) (n46_W a)

/-- The staircase `ε₁(a)` of Lemma P363: `15°, 20°, 30°, 40°, 50°` on
`[0.05, 0.10), [0.10, 0.15), [0.15, 0.20), [0.20, 0.25), [0.25, 0.30]` (the steps of the text are
closed; at a shared end both are certified, and the larger angle is taken). -/
def n76_h_eps1 (a : ℝ) : ℝ :=
  if a < 0.10 then π / 12 else if a < 0.15 then π / 9 else if a < 0.20 then π / 6
    else if a < 0.25 then 2 * π / 9 else 5 * π / 18

/-- **Lemma P363** of v268 (certificate `certify_contour2.py`, not formalised): for
`0.05 ≤ a ≤ 0.30` a contour with `c = 0.02`, outside the wedge of `ε₁(a)`. -/
def n76_h_P363 : Prop :=
  ∀ a ∈ Icc (0.05 : ℝ) 0.30, n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a)

/-- **Lemma P364 (b)** of v269 (certificate `certify_window.py`, not formalised): for
`0.05 ≤ a ≤ 0.30` window contours for `[15°, 30°]` and `[30°, 60°]` with `c = 0.05`. -/
def n76_h_P364b : Prop :=
  ∀ a ∈ Icc (0.05 : ℝ) 0.30, n76_h_certW a (1 / 20) (π / 12) (π / 6) (n46_W a) ∧
    n76_h_certW a (1 / 20) (π / 6) (π / 3) (n46_W a)

/-- **Lemma P364 (c)** of v269 (certificate `certify_high.py`, not formalised): the statements of
Lemma P362 for `0.95 ≤ a ≤ 0.99`. -/
def n76_h_P364c : Prop :=
  ∀ a ∈ Icc (0.95 : ℝ) 0.99, n76_h_cert a (1 / 20) (π / 3) (n46_W a)

/-- The analytic branch `W₀(a) = (−1 + (1 + 4e^{−2πia})^{1/2})/2` of v270. -/
def n76_h_W1 (a : ℝ) : ℂ := (-1 + (1 + 4 * cexp (-(2 * π * I * a))) ^ (1 / 2 : ℂ)) / 2

/-- **Lemma P365** of v270 (certificate `certify_z1.py`, not formalised): for `0.95 ≤ a ≤ 1` a
contour with `c = 0.05` through `w₀ = log W₀` for the analytic branch `W₀`. -/
def n76_h_P365 : Prop :=
  ∀ a ∈ Icc (0.95 : ℝ) 1, n76_h_cert a (1 / 20) (π / 3) (n76_h_W1 a)

/-! ### From the certificates to the engine -/

/-- `|t|/t = i·e^{−i arg x}` for `t = −2πix`. -/
lemma n76_h_kt {x : ℂ} (hx0 : x ≠ 0) :
    (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x)) = I * cexp (-((arg x : ℂ) * I)) := by
  have hpi := Real.pi_pos
  have hx := norm_mul_exp_arg_mul_I x
  have hn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]; ring
  have hden : -2 * π * I * x ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [hx0, this, I_ne_zero]
  have he : cexp (arg x * I) * cexp (-(arg x * I)) = 1 := by rw [← Complex.exp_add]; simp
  rw [hn, div_eq_iff hden]
  push_cast
  linear_combination (2 * π * cexp (-(arg x * I))) * hx - (2 * π * (‖x‖ : ℂ)) * he +
    (2 * π * cexp (-(arg x * I)) * x) * I_sq

/-- From a certified contour (form of P362) to the engine's contour, at `0 ≤ arg x ≤ εm`. -/
lemma n76_h_path_of_cert {a c εm : ℝ} {W x : ℂ} (hc : 0 ≤ c) (hx0 : x ≠ 0)
    (h0 : 0 ≤ arg x) (hm : arg x ≤ εm) (hεm : εm ≤ π / 3) (h : n76_h_cert a c εm W) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ d.re ≤ 0 ∧ 0 ≤ d.im ∧ ‖Complex.log W‖ ≤ 10 ∧
      n76_h_path a (c / 2) x 10 (1 / 50) 10 W d := by
  have hpi := Real.pi_pos
  obtain ⟨-, n, j, p, d, ⟨hn, hj, hpj, hpj1, hd1, hdre, hdim, hp0, hpn, hw0, hpB, hoff⟩, hC⟩ := h
  have hgood : ∀ w, n76_h_onC n p w → n76_h_good a (c / 2) x (Complex.log W) w := by
    intro w hw
    obtain ⟨⟨g1, g2, g3⟩, hI, hR⟩ := hC w hw
    refine ⟨g1, g2, fun hπ ↦ ⟨(g3 hπ).1, n76_h_lam hx0 h0 hm (by linarith) (g3 hπ).1 hπ
      (g3 hπ).2⟩, ?_⟩
    rw [n76_h_kt hx0, mul_comm, n76_E_eq, n76_im_rot]
    set D := n51_gV a w - n51_gV a (Complex.log W)
    set m := min (‖w - Complex.log W‖ ^ 2) ‖w - Complex.log W‖
    have hm0 : 0 ≤ m := le_min (by positivity) (norm_nonneg _)
    have hcos : 1 / 2 ≤ Real.cos (arg x) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
    have hsin : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have h1 : c * m * (1 / 2) ≤ D.im * Real.cos (arg x) := by
      have : 0 ≤ c * m := mul_nonneg hc hm0
      nlinarith
    have h2 : D.re * Real.sin (arg x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hR hsin
    nlinarith
  refine ⟨d, hd1, hdre, hdim, hw0, n, j, p, hn, hj, ?_, ?_, hp0, hpn, hpB, ?_, ?_, ?_, ?_⟩
  · rw [hpj]
  · rw [hpj1]
  · exact fun i hi τ hτ ↦ hgood _ (Or.inl ⟨i, hi, τ, hτ, rfl⟩)
  · exact fun r hr ↦ ⟨hgood _ (Or.inr ⟨r, hr, Or.inl rfl⟩), hgood _ (Or.inr ⟨r, hr, Or.inr rfl⟩)⟩
  · intro i hi hij τ hτ
    have := hoff _ (Or.inl ⟨i, hi, hij, τ, hτ, rfl⟩)
    linarith
  · intro r hr
    exact ⟨by have := hoff _ (Or.inr ⟨r, hr, Or.inl rfl⟩); linarith,
      by have := hoff _ (Or.inr ⟨r, hr, Or.inr rfl⟩); linarith⟩

/-- From a certified window contour (form of P364 (b)) to the engine's contour, at
`ε₁ ≤ arg x ≤ ε₂`. -/
lemma n76_h_path_of_certW {a c ε₁ ε₂ : ℝ} {W x : ℂ} (hc : 0 ≤ c) (hx0 : x ≠ 0)
    (h0 : 0 ≤ ε₁) (h12 : ε₁ < ε₂) (h2 : ε₂ ≤ π / 3) (hm1 : ε₁ ≤ arg x) (hm2 : arg x ≤ ε₂)
    (h : n76_h_certW a c ε₁ ε₂ W) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ d.re ≤ 0 ∧ 0 ≤ d.im ∧ ‖Complex.log W‖ ≤ 10 ∧
      n76_h_path a c x 10 (1 / 50) 10 W d := by
  have hpi := Real.pi_pos
  obtain ⟨-, n, j, p, d, ⟨hn, hj, hpj, hpj1, hd1, hdre, hdim, hp0, hpn, hw0, hpB, hoff⟩, hC⟩ := h
  have hgood : ∀ w, n76_h_onC n p w → n76_h_good a c x (Complex.log W) w := by
    intro w hw
    obtain ⟨⟨g1, g2, g3⟩, hI1, hI2⟩ := hC w hw
    refine ⟨g1, g2, fun hπ ↦ ⟨(g3 hπ).1, n76_h_lam hx0 (by linarith) hm2 (by linarith) (g3 hπ).1
      hπ (g3 hπ).2⟩, ?_⟩
    rw [n76_h_kt hx0, mul_comm]
    exact n76_lemmaP364a hc (le_min (by positivity) (norm_nonneg _)) h0 h12 (by linarith) hI1 hI2
      hm1 hm2
  refine ⟨d, hd1, hdre, hdim, hw0, n, j, p, hn, hj, ?_, ?_, hp0, hpn, hpB, ?_, ?_, ?_, ?_⟩
  · rw [hpj]
  · rw [hpj1]
  · exact fun i hi τ hτ ↦ hgood _ (Or.inl ⟨i, hi, τ, hτ, rfl⟩)
  · exact fun r hr ↦ ⟨hgood _ (Or.inr ⟨r, hr, Or.inl rfl⟩), hgood _ (Or.inr ⟨r, hr, Or.inr rfl⟩)⟩
  · intro i hi hij τ hτ
    have := hoff _ (Or.inl ⟨i, hi, hij, τ, hτ, rfl⟩)
    linarith
  · intro r hr
    exact ⟨by have := hoff _ (Or.inr ⟨r, hr, Or.inl rfl⟩); linarith,
      by have := hoff _ (Or.inr ⟨r, hr, Or.inr rfl⟩); linarith⟩

/-- **The theorems at complex `x`, given certified contours** (form of P362): uniformly for
`a ∈ [a₁, a₂]` and `0 < arg x ≤ εm(a) ≤ 60°`, `I((a − 1)/b) = n67_u_M a W(a) x·(1 + O(|x|))`. -/
theorem n76_h_main {a₁ a₂ c : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hc : 0 < c) (εm : ℝ → ℝ)
    (hεm : ∀ a, εm a ≤ π / 3) (Wf : ℝ → ℂ)
    (hW : ∀ a ∈ Icc a₁ a₂, Wf a ≠ 0 ∧ 0 ≤ (Wf a).im ∧ 1 + Wf a ≠ 0 ∧ 1 + 2 * Wf a ≠ 0 ∧
      n53_vc_Vp a (Complex.log (Wf a)) = 0)
    (hcert : ∀ a ∈ Icc a₁ a₂, n76_h_cert a c (εm a) (Wf a)) :
    ∃ x₁ K : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, 0 < x.im → arg x ≤ εm a → ‖x‖ ≤ x₁ →
      ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (Wf a) x‖ ≤
        K * ‖x‖ * ‖n67_u_M a (Wf a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨x₁, K, hx₁, hK⟩ := n76_h_engine (c := c / 2) (ρ := 1 / 25) (B := 10) (s₀ := 1 / 50) 10
    (by positivity) (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨x₁, K, hx₁, fun a ha x hxi hxm hxx δ hδ hδ3 ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have h0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  obtain ⟨hW0, hWi, h1W, h2W, hcrit⟩ := hW a ha
  have himw := (hcert a ha).1
  obtain ⟨d, hd1, hdre, hdim, hwB, hpath⟩ :=
    n76_h_path_of_cert hc.le hx0 h0 hxm (hεm a) (hcert a ha)
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg h0]; exact hxm.trans (hεm a)
  exact hK a (by linarith [ha.1]) (by linarith [ha.2]) (Wf a) d x δ hxi harg hxx hδ hδ3 hW0 hWi
    h1W h2W hcrit hwB (by linarith) hd1 hdre hdim hpath

/-- The same with window contours (form of P364 (b)), for `ε₁ ≤ arg x ≤ ε₂`. -/
theorem n76_h_mainW {a₁ a₂ c ε₁ ε₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 1) (hc : 0 < c)
    (h0 : 0 ≤ ε₁) (h12 : ε₁ < ε₂) (h2 : ε₂ ≤ π / 3) (Wf : ℝ → ℂ)
    (hW : ∀ a ∈ Icc a₁ a₂, Wf a ≠ 0 ∧ 0 ≤ (Wf a).im ∧ 1 + Wf a ≠ 0 ∧ 1 + 2 * Wf a ≠ 0 ∧
      n53_vc_Vp a (Complex.log (Wf a)) = 0)
    (hcert : ∀ a ∈ Icc a₁ a₂, n76_h_certW a c ε₁ ε₂ (Wf a)) :
    ∃ x₁ K : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, 0 < x.im → ε₁ ≤ arg x → arg x ≤ ε₂ →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (Wf a) x‖ ≤
        K * ‖x‖ * ‖n67_u_M a (Wf a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨x₁, K, hx₁, hK⟩ := n76_h_engine (c := c) (ρ := 1 / 25) (B := 10) (s₀ := 1 / 50) 10
    hc (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨x₁, K, hx₁, fun a ha x hxi hx1 hx2 hxx δ hδ hδ3 ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  obtain ⟨hW0, hWi, h1W, h2W, hcrit⟩ := hW a ha
  have himw := (hcert a ha).1
  obtain ⟨d, hd1, hdre, hdim, hwB, hpath⟩ :=
    n76_h_path_of_certW hc.le hx0 h0 h12 h2 hx1 hx2 (hcert a ha)
  have harg : |arg x| ≤ π / 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  exact hK a (by linarith [ha.1]) (by linarith [ha.2]) (Wf a) d x δ hxi harg hxx hδ hδ3 hW0 hWi
    h1W h2W hcrit hwB (by linarith) hd1 hdre hdim hpath

/-- The facts on `W(a) = n46_W a` used by the engine, for `0 < a < 1`. -/
lemma n76_h_W_facts {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n46_W a ≠ 0 ∧ 0 ≤ (n46_W a).im ∧ 1 + n46_W a ≠ 0 ∧ 1 + 2 * n46_W a ≠ 0 ∧
      n53_vc_Vp a (Complex.log (n46_W a)) = 0 := by
  have him := n46_W_im_pos h0 h1
  refine ⟨n46_W_ne h0 h1, him.le, fun h ↦ ?_, n46_one_add_two_W_ne a, n53_vc_Vp_w0 h0 h1⟩
  have := congrArg Complex.im h
  simp at this; linarith

end MockTheta.N76
