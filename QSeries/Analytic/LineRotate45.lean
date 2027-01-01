module

public import QSeries.Analytic.RaySectorExp
public import QSeries.Analytic.LineStrip
public import QSeries.Analytic.SegPrimitiveRay
import Mathlib.Tactic

/-!
# Rotating a line through `0` onto a `−45°` line

Let `v` be a direction with `Re v > 0`, `Im v < 0`, `Re v + Im v > 0` (an angle strictly
between `−45°` and `0°`), `d` a direction with `Re d > 0`, `Im d = −Re d` (angle `−45°`),
`h ≤ 0`, and

  `R(h) = {w : Re w ≤ 0, Im w ≥ h} ∪ {w : Re w ≥ 0, Re w + Im w ≥ h}`.

* `lr45_line_integrable`: a line integral is absolutely convergent if both ray integrals from a
  point of the line are;
* `lr45_decay`: the elementary estimate turning a Gaussian bound `e^{C|w| + μ·Re w·Im w}` with a
  quadratic upper bound for `Re w·Im w` into exponential decay `e^{−S}`;
* `lr45_rotate`: **the rotation**. If `G` is holomorphic on `R(h)` and
  `|G(w)| ≤ C·e^{C|w| + μ·Re w·Im w}` (`μ > 0`) at the points of `R(h)` with `Re w·Im w ≤ 0`, then
  for every `w₀` with `h ≤ Re w₀ + Im w₀ < 0` both line integrals converge absolutely and
  `∫ G(rv)v dr = ∫ G(w₀ + sd)d ds`. The two lines meet at `P = ρv` (`ρ < 0`, so `P` lies in the
  open upper left quadrant); the two halves of `ℝv` are rotated about `P` onto the two halves of
  `P + ℝd` (`ray_rotate_of_sector_bound_exp`), and the base points are moved by
  `integral_line_base`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace QSeries.Analytic

/-- The region `R(h)`. -/
def lr45_R (h : ℝ) : Set ℂ := {w | (w.re ≤ 0 ∧ h ≤ w.im) ∨ (0 ≤ w.re ∧ h ≤ w.re + w.im)}

/-- A line integral converges absolutely if both ray integrals from `g` do. -/
theorem lr45_line_integrable {f : ℂ → ℂ} {g e : ℂ}
    (h1 : IntegrableOn (fun r : ℝ ↦ f (g + r * e) * e) (Ioi 0))
    (h2 : IntegrableOn (fun r : ℝ ↦ f (g + r * (-e)) * (-e)) (Ioi 0)) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  refine (integrableOn_Iic_of_comp_sub ?_).union h1
  have e : ∀ r : ℝ, f (g + ((0 - r : ℝ) : ℂ) * e) * e = -(f (g + r * (-e)) * (-e)) := by
    intro r; rw [show g + ((0 - r : ℝ) : ℂ) * e = g + r * (-e) by push_cast; ring]; ring
  simp only [e]; exact h2.neg

/-- Gaussian bound with a quadratic bound for `Re w·Im w` gives exponential decay. -/
theorem lr45_decay {C μ p q K₀ K₁ k S : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hk : 0 < k) (hS : 0 ≤ S)
    (hSR : (C * q + μ * K₁ + 1) / (μ * k) ≤ S) {w : ℂ} (hw : ‖w‖ ≤ p + S * q)
    (hri : w.re * w.im ≤ K₀ + K₁ * S - k * S ^ 2) :
    C * Real.exp (C * ‖w‖ + μ * (w.re * w.im)) ≤
      C * Real.exp (C * p + μ * K₀) * Real.exp (-(1 * S)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h1 : C * ‖w‖ ≤ C * (p + S * q) := mul_le_mul_of_nonneg_left hw hC
  have h2 : μ * (w.re * w.im) ≤ μ * (K₀ + K₁ * S - k * S ^ 2) :=
    mul_le_mul_of_nonneg_left hri hμ.le
  have hμk : 0 < μ * k := mul_pos hμ hk
  have h3 : C * q + μ * K₁ + 1 ≤ μ * k * S := by
    rw [div_le_iff₀ hμk] at hSR; linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hS
  nlinarith

/-- The coordinates of the sector points: `A = a·Re v + c·Re d`, `B = −a·Im v + c·Re d` lie
between `m(a + c)` and `M(a + c)`. -/
lemma lr45_AB {v d : ℂ} (hv0 : 0 < v.re) (hv1 : v.im < 0) (hd0 : 0 < d.re) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      m * (a + c) ≤ a * v.re + c * d.re ∧ a * v.re + c * d.re ≤ M * (a + c) ∧
      m * (a + c) ≤ a * (-v.im) + c * d.re ∧ a * (-v.im) + c * d.re ≤ M * (a + c) := by
  refine ⟨min (min v.re d.re) (-v.im), v.re + (-v.im) + d.re, by
    refine lt_min (lt_min hv0 hd0) (by linarith), by linarith, fun a c ha hc ↦ ?_⟩
  have h1 := min_le_left (min v.re d.re) (-v.im)
  have h2 := min_le_right (min v.re d.re) (-v.im)
  have h3 := min_le_left v.re d.re
  have h4 := min_le_right v.re d.re
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The norm of a sector point. -/
lemma lr45_norm {P v d : ℂ} {a c s : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : |s| = 1) :
    ‖P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)‖ ≤ ‖P‖ + (a + c) * (‖v‖ + ‖d‖) := by
  calc ‖P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)‖ ≤
        ‖P‖ + ‖(a : ℂ) * (s * v)‖ + ‖(c : ℂ) * (s * d)‖ := norm_add₃_le
    _ = ‖P‖ + a * ‖v‖ + c * ‖d‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
          Real.norm_eq_abs s, hs, one_mul, one_mul]
    _ ≤ ‖P‖ + (a + c) * (‖v‖ + ‖d‖) := by
        have := norm_nonneg v; have := norm_nonneg d
        nlinarith

/-- **Decay on a sector** `P + a·(sv) + c·(sd)`, `s = ±1`, from the Gaussian bound, given a
quadratic bound `Re w·Im w ≤ K₀ + K₁(a + c) − k(a + c)²` beyond some `R₁`. -/
lemma lr45_sector {G : ℂ → ℂ} {P v d : ℂ} {s C μ k K₀ K₁ R₁ : ℝ} (hs : |s| = 1) (hC : 0 ≤ C)
    (hμ : 0 < μ) (hk : 0 < k)
    (hq : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₁ ≤ a + c →
      (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).re *
        (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).im ≤
          min 0 (K₀ + K₁ * (a + c) - k * (a + c) ^ 2))
    (hb : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).re *
        (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).im ≤ 0 →
      ‖G (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d))‖ ≤
        C * Real.exp (C * ‖P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)‖ +
          μ * ((P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).re *
            (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).im))) :
    ∃ C' R₀ : ℝ, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₀ ≤ a + c →
      ‖G (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d))‖ ≤ C' * Real.exp (-(1 * (a + c))) := by
  refine ⟨C * Real.exp (C * ‖P‖ + μ * K₀),
    max R₁ ((C * (‖v‖ + ‖d‖) + μ * K₁ + 1) / (μ * k)), fun a c ha hc hS ↦ ?_⟩
  have hS0 : 0 ≤ a + c := by positivity
  have h1 := hq a c ha hc ((le_max_left _ _).trans hS)
  exact (hb a c ha hc (h1.trans (min_le_left _ _))).trans
    (lr45_decay hC hμ hk hS0 ((le_max_right _ _).trans hS) (lr45_norm ha hc hs)
      (h1.trans (min_le_right _ _)))

lemma lr45_coord {P v d : ℂ} (hd1 : d.im = -d.re) (s a c : ℝ) :
    (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).re = P.re + s * (a * v.re + c * d.re) ∧
    (P + (a : ℂ) * (s * v) + (c : ℂ) * (s * d)).im = P.im - s * (a * (-v.im) + c * d.re) := by
  constructor
  · simp; ring
  · simp [hd1]; ring

section rotate

variable {G : ℂ → ℂ} {v d w₀ : ℂ} {h C μ : ℝ}

set_option maxHeartbeats 1000000 in
-- two ray rotations and a parametrisation change in one proof
/-- **Rotating `ℝv` onto `w₀ + ℝd`.** -/
theorem lr45_rotate (hv0 : 0 < v.re) (hv1 : v.im < 0) (hv2 : 0 < v.re + v.im)
    (hd0 : 0 < d.re) (hd1 : d.im = -d.re) (hh : h ≤ 0) (hη : h ≤ w₀.re + w₀.im)
    (hη0 : w₀.re + w₀.im < 0) (hC : 0 ≤ C) (hμ : 0 < μ)
    (hdiff : ∀ w ∈ lr45_R h, DifferentiableAt ℂ G w)
    (hb : ∀ w ∈ lr45_R h, w.re * w.im ≤ 0 →
      ‖G w‖ ≤ C * Real.exp (C * ‖w‖ + μ * (w.re * w.im))) :
    Integrable (fun r : ℝ ↦ G (r * v) * v) ∧ Integrable (fun s : ℝ ↦ G (w₀ + s * d) * d) ∧
      ∫ r : ℝ, G (r * v) * v = ∫ s : ℝ, G (w₀ + s * d) * d := by
  obtain ⟨η, hηdef⟩ : ∃ η, η = w₀.re + w₀.im := ⟨_, rfl⟩
  rw [← hηdef] at hη hη0
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = η / (v.re + v.im) := ⟨_, rfl⟩
  have hρ0 : ρ < 0 := hρ ▸ div_neg_of_neg_of_pos hη0 hv2
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = (ρ : ℂ) * v := ⟨_, rfl⟩
  have hPre : P.re = ρ * v.re := by simp [hP]
  have hPim : P.im = ρ * v.im := by simp [hP]
  have hPre0 : P.re < 0 := by rw [hPre]; exact mul_neg_of_neg_of_pos hρ0 hv0
  have hPim0 : 0 < P.im := by rw [hPim]; exact mul_pos_of_neg_of_neg hρ0 hv1
  have hPs : P.re + P.im = η := by
    rw [hPre, hPim, ← mul_add, hρ]; field_simp
  -- `w₀ = P + σd`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (w₀ - P).re / d.re := ⟨_, rfl⟩
  have hw₀ : w₀ = P + σ * d := by
    apply Complex.ext
    · simp only [add_re, re_ofReal_mul, sub_re, hσ]; field_simp; ring
    · simp only [add_im, im_ofReal_mul, sub_re, hσ, hd1]; field_simp; linarith
  obtain ⟨m, M, hm0, hM0, hAB⟩ := lr45_AB hv0 hv1 hd0
  -- membership
  have memR : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d) ∈ lr45_R h := by
    intro a c ha hc
    obtain ⟨e1, e2⟩ := lr45_coord (P := P) (v := v) hd1 1 a c
    have hs : (P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d)).re +
        (P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d)).im =
        η + a * (v.re + v.im) := by rw [e1, e2, ← hPs]; ring
    have : 0 ≤ a * (v.re + v.im) := mul_nonneg ha hv2.le
    rcases le_total (P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d)).re 0 with h0 | h0
    · left; refine ⟨h0, ?_⟩; linarith
    · right; refine ⟨h0, ?_⟩; linarith
  have memL : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      P + (a : ℂ) * ((-1 : ℝ) * v) + (c : ℂ) * ((-1 : ℝ) * d) ∈ lr45_R h := by
    intro a c ha hc
    obtain ⟨e1, e2⟩ := lr45_coord (P := P) (v := v) hd1 (-1) a c
    obtain ⟨h1, -, h3, -⟩ := hAB a c ha hc
    have hS : 0 ≤ a + c := by positivity
    left
    constructor
    · rw [e1]; nlinarith
    · rw [e2]; nlinarith
  -- the quadratic bounds
  set K₀ : ℝ := |P.re| * |P.im| with hK₀
  set K₁ : ℝ := (|P.re| + |P.im|) * M with hK₁
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  have qR : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → (|P.re| + |P.im|) / m + 1 ≤ a + c →
      (P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d)).re *
        (P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d)).im ≤
        min 0 (K₀ + K₁ * (a + c) - (m * m) * (a + c) ^ 2) := by
    intro a c ha hc hS
    obtain ⟨e1, e2⟩ := lr45_coord (P := P) (v := v) hd1 1 a c
    obtain ⟨h1, h2, h3, h4⟩ := hAB a c ha hc
    rw [e1, e2]
    set S := a + c
    set A := a * v.re + c * d.re
    set B := a * (-v.im) + c * d.re
    have hmS : |P.re| + |P.im| < m * S := by
      have : (|P.re| + |P.im|) / m < S := by linarith
      rwa [div_lt_iff₀ hm0, mul_comm] at this
    have hre : 0 ≤ P.re + 1 * A := by nlinarith [neg_abs_le P.re, abs_nonneg P.im]
    have him : P.im - 1 * B ≤ 0 := by nlinarith [le_abs_self P.im, abs_nonneg P.re]
    refine le_min (mul_nonpos_of_nonneg_of_nonpos hre him) ?_
    have hS0 : 0 ≤ S := by positivity
    have hA0 : 0 ≤ A := le_trans (by positivity) h1
    have hABq : m * m * S ^ 2 ≤ A * B := by
      have := mul_le_mul h1 h3 (by positivity) hA0
      nlinarith
    have e1' : P.re * P.im ≤ |P.re| * |P.im| := by rw [← abs_mul]; exact le_abs_self _
    have e2' : -(P.re * B) ≤ |P.re| * (M * S) := by
      have hB0 : 0 ≤ B := le_trans (by positivity) h3
      nlinarith [neg_abs_le P.re, abs_nonneg P.re]
    have e3' : A * P.im ≤ |P.im| * (M * S) := by
      nlinarith [le_abs_self P.im, abs_nonneg P.im]
    rw [hK₀, hK₁]
    nlinarith
  have qL : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → 0 ≤ a + c →
      (P + (a : ℂ) * ((-1 : ℝ) * v) + (c : ℂ) * ((-1 : ℝ) * d)).re *
        (P + (a : ℂ) * ((-1 : ℝ) * v) + (c : ℂ) * ((-1 : ℝ) * d)).im ≤
        min 0 (K₀ + K₁ * (a + c) - (m * m) * (a + c) ^ 2) := by
    intro a c ha hc _
    obtain ⟨e1, e2⟩ := lr45_coord (P := P) (v := v) hd1 (-1) a c
    obtain ⟨h1, h2, h3, h4⟩ := hAB a c ha hc
    rw [e1, e2]
    set S := a + c
    set A := a * v.re + c * d.re
    set B := a * (-v.im) + c * d.re
    have hS0 : 0 ≤ S := by positivity
    have hA0 : 0 ≤ A := le_trans (by positivity) h1
    have hB0 : 0 ≤ B := le_trans (by positivity) h3
    have hABq : m * m * S ^ 2 ≤ A * B := by
      have := mul_le_mul h1 h3 (by positivity) hA0
      nlinarith
    have hre : P.re + -1 * A ≤ 0 := by linarith
    have him : 0 ≤ P.im - -1 * B := by linarith
    refine le_min (mul_nonpos_of_nonpos_of_nonneg hre him) ?_
    have hK₁S : 0 ≤ K₁ * S := by positivity
    nlinarith [mul_nonneg hB0 (le_of_lt (neg_pos.2 hPre0)), mul_nonneg hA0 hPim0.le,
      mul_nonneg (le_of_lt (neg_pos.2 hPre0)) hPim0.le]
  have hmm : 0 < m * m := mul_pos hm0 hm0
  obtain ⟨CR, RR, bR⟩ := lr45_sector (G := G) (by simp) hC hμ hmm qR
    (fun a c ha hc h0 ↦ hb _ (memR a c ha hc) h0)
  obtain ⟨CL, RL, bL⟩ := lr45_sector (G := G) (by simp) hC hμ hmm qL
    (fun a c ha hc h0 ↦ hb _ (memL a c ha hc) h0)
  -- the rotations
  have e1v : ∀ a c : ℝ, P + (a : ℂ) * ((1 : ℝ) * v) + (c : ℂ) * ((1 : ℝ) * d) =
      P + a * v + c * d := fun a c ↦ by push_cast; ring
  have e2v : ∀ a c : ℝ, P + (a : ℂ) * ((-1 : ℝ) * v) + (c : ℂ) * ((-1 : ℝ) * d) =
      P + a * (-v) + c * (-d) := fun a c ↦ by push_cast; ring
  have hdR : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ G (P + a * v + c * d) :=
    fun a ha c hc ↦ by rw [← e1v]; exact hdiff _ (memR a c ha hc)
  have hdL : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ G (P + a * (-v) + c * (-d)) :=
    fun a ha c hc ↦ by rw [← e2v]; exact hdiff _ (memL a c ha hc)
  have rotR := ray_rotate_of_sector_bound_exp hdR one_pos (C := CR) (R₀ := RR)
    (fun a c ha hc hS ↦ by rw [← e1v]; exact bR a c ha hc hS)
  have rotL := ray_rotate_of_sector_bound_exp hdL one_pos (C := CL) (R₀ := RL)
    (fun a c ha hc hS ↦ by rw [← e2v]; exact bL a c ha hc hS)
  have iPv := lr45_line_integrable rotR.1 rotL.1
  have iPd := lr45_line_integrable rotR.2.1 rotL.2.1
  -- moving the base points
  have eL : ∫ r : ℝ, G (r * v) * v = ∫ r : ℝ, G (P + r * v) * v := by
    have := integral_line_base G 0 v ρ
    simp only [zero_add] at this
    rw [hP]; exact this.symm
  have iv : Integrable (fun r : ℝ ↦ G (r * v) * v) := by
    have := iPv.comp_sub_right ρ
    refine this.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [hP]; push_cast; ring_nf
  have ew : ∀ r : ℝ, P + σ * d + r * d = w₀ + r * d := fun r ↦ by rw [hw₀]
  have eD : ∫ s : ℝ, G (w₀ + s * d) * d = ∫ r : ℝ, G (P + r * d) * d := by
    have := integral_line_base G P d σ
    simp only [ew] at this
    exact this
  have idd : Integrable (fun s : ℝ ↦ G (w₀ + s * d) * d) := by
    have := iPd.comp_add_right σ
    refine this.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [hw₀]; push_cast; ring_nf
  refine ⟨iv, idd, ?_⟩
  rw [eL, eD, integral_line_eq_rays iPv, integral_line_eq_rays iPd, rotR.2.2, rotL.2.2]

end rotate

end QSeries.Analytic
