module

public import MockTheta.N76KP285b
public import MockTheta.N71CD
public import MockTheta.N71C3Core
public import MockTheta.N71GP270Defs
import Mathlib.Tactic

/-!
# v225 §1: notation for Lemma P285 (c) to (f)

`f = n71_fi`, `û = u + π/2`, `φ = arctan σ`, `m = (1 + σ²)^{1/2}`, `V = V210.Vcl`:

* `n76_ss_gam σ = γ(σ) = m·(max(0, need(σ)) + δ₀)`, `need(σ) = Vσ/(2m²) − V/36`, `δ₀ = 0.0007`;
* `n76_ss_th = θ* = arg Ξ*`, `Ξ* = f(p)` (`p = n76_kk_p` of Lemma P285 (b));
* `n76_ss_Y1 σ`, `n76_ss_Y2 σ`: the sets `Y⁽¹⁾_φ`, `Y⁽²⁾_φ` (the latter empty for `φ < θ*`);
* `n76_ss_ell σ u = ℓ_φ(u) = Re û·sin φ − Im û·cos φ`.

Proved here: `γ·m = max(0, Vσ/2 − m²V/36) + δ₀m²`; `γ < 0.3975` on `[0.35, 20]`; both sets lie in
`|Ξ| ≤ 0.46`; the triangles `Q_j` (`n76_ss_Q`) that contain the sets for `σ ∈ [σ_a, σ_b]`
(`n76_ss_cover`); and the two half-plane bounds of Lemma P285 (f).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.N71

/-- `γ(σ) = m·(max(0, Vσ/(2m²) − V/36) + 0.0007)`, `m = (1 + σ²)^{1/2}` (v225). -/
def n76_ss_gam (σ : ℝ) : ℝ :=
  √(1 + σ ^ 2) * (max 0 (V210.Vcl * σ / (2 * (1 + σ ^ 2)) - V210.Vcl / 36) + 0.0007)

/-- `θ* = arg Ξ*`, `Ξ* = f(p)`. -/
def n76_ss_th : ℝ := arg (n71_fi n76_kk_p)

/-- `Re(e^{−iφ}Ξ)`, `φ = arctan σ`. -/
def n76_ss_rot (σ : ℝ) (Ξ : ℂ) : ℝ := (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re

/-- `Y⁽¹⁾_φ = {Ξ ≠ 0 : φ ≤ arg Ξ ≤ 90°, Re(e^{−iφ}Ξ) ≤ γ(σ)}`. -/
def n76_ss_Y1 (σ : ℝ) : Set ℂ :=
  {Ξ | Ξ ≠ 0 ∧ Real.arctan σ ≤ arg Ξ ∧ arg Ξ ≤ π / 2 ∧ n76_ss_rot σ Ξ ≤ n76_ss_gam σ}

/-- `Y⁽²⁾_φ = {Ξ ≠ 0 : θ* ≤ arg Ξ ≤ φ, Re(e^{−iφ}Ξ) ≤ γ(σ)}` (empty for `φ < θ*`). -/
def n76_ss_Y2 (σ : ℝ) : Set ℂ :=
  {Ξ | Ξ ≠ 0 ∧ n76_ss_th ≤ arg Ξ ∧ arg Ξ ≤ Real.arctan σ ∧ n76_ss_rot σ Ξ ≤ n76_ss_gam σ}

/-- `ℓ_φ(u) = Re û·sin φ − Im û·cos φ = −Im(û·e^{−iφ})`. -/
def n76_ss_ell (σ : ℝ) (u : ℂ) : ℝ :=
  (u + π / 2).re * Real.sin (Real.arctan σ) - (u + π / 2).im * Real.cos (Real.arctan σ)

/-! ### Elementary facts -/

lemma n76_ss_m_pos (σ : ℝ) : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)

lemma n76_ss_m_sq (σ : ℝ) : √(1 + σ ^ 2) ^ 2 = 1 + σ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma n76_ss_rot_eq (σ : ℝ) (Ξ : ℂ) : n76_ss_rot σ Ξ = (Ξ.re + σ * Ξ.im) / √(1 + σ ^ 2) :=
  n71_c3_rot_re σ Ξ

lemma n76_ss_ell_eq (σ : ℝ) (u : ℂ) :
    n76_ss_ell σ u = ((u.re + π / 2) * σ - u.im) / √(1 + σ ^ 2) := by
  rw [n76_ss_ell, Real.sin_arctan, Real.cos_arctan]
  simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im]
  field_simp
  ring

lemma n76_ss_V : (1.01494160640 : ℝ) ≤ V210.Vcl ∧ V210.Vcl ≤ 1.01494160642 := n71_c_V_bounds

/-- `γ·m = max(0, Vσ/2 − m²V/36) + δ₀m²`. -/
lemma n76_ss_gam_mul (σ : ℝ) : n76_ss_gam σ * √(1 + σ ^ 2) =
    max 0 (V210.Vcl * σ / 2 - (1 + σ ^ 2) * V210.Vcl / 36) + 0.0007 * (1 + σ ^ 2) := by
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  have hp : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  rw [n76_ss_gam]
  set M := max 0 (V210.Vcl * σ / (2 * (1 + σ ^ 2)) - V210.Vcl / 36)
  have e1 : √(1 + σ ^ 2) * (M + 0.0007) * √(1 + σ ^ 2) =
      (1 + σ ^ 2) * M + 0.0007 * (1 + σ ^ 2) := by
    rw [show √(1 + σ ^ 2) * (M + 0.0007) * √(1 + σ ^ 2) = √(1 + σ ^ 2) ^ 2 * (M + 0.0007) by
      ring, hs]; ring
  rw [e1, mul_max_of_nonneg _ _ hp.le, mul_zero]
  congr 2
  field_simp

lemma n76_ss_gam_nonneg (σ : ℝ) : 0 ≤ n76_ss_gam σ := by
  rw [n76_ss_gam]
  have := le_max_left (0 : ℝ) (V210.Vcl * σ / (2 * (1 + σ ^ 2)) - V210.Vcl / 36)
  have := n76_ss_m_pos σ
  positivity

/-- **Lemma P285 (f), first clause**: `γ < 0.3975` on `[0.35, 20]` (the text's maximum is
`0.397152` at `σ = 2.517`). With `m ≥ a + bσ`, `a² + b² ≤ 1` (tangent at `σ = 2.4937`). -/
theorem n76_ss_gam_lt {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) : n76_ss_gam σ < 0.3975 := by
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  obtain ⟨v1, v2⟩ := n76_ss_V
  have hlin : 0.3722 + 0.9281 * σ ≤ √(1 + σ ^ 2) := by
    rw [Real.le_sqrt (by nlinarith) (by positivity)]
    nlinarith [sq_nonneg (0.9281 - 0.3722 * σ)]
  have key : n76_ss_gam σ * √(1 + σ ^ 2) < 0.3975 * √(1 + σ ^ 2) := by
    rw [n76_ss_gam_mul]
    rcases le_total (V210.Vcl * σ / 2 - (1 + σ ^ 2) * V210.Vcl / 36) 0 with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]
      have hc : 0 ≤ σ / 2 - (1 + σ ^ 2) / 36 := by nlinarith
      have hV : V210.Vcl * (σ / 2 - (1 + σ ^ 2) / 36) ≤
          1.01494160642 * (σ / 2 - (1 + σ ^ 2) / 36) := mul_le_mul_of_nonneg_right v2 hc
      nlinarith [sq_nonneg (σ - 2.519)]
  exact lt_of_mul_lt_mul_right key hm.le

/-- `γ·m/σ ≤ 0.4525` on `[0.35, 20]`. -/
lemma n76_ss_gam_div {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) :
    n76_ss_gam σ * √(1 + σ ^ 2) ≤ 0.4525 * σ := by
  rw [n76_ss_gam_mul]
  obtain ⟨v1, v2⟩ := n76_ss_V
  rcases le_total (V210.Vcl * σ / 2 - (1 + σ ^ 2) * V210.Vcl / 36) 0 with h | h
  · rw [max_eq_left h]; nlinarith
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (σ - 1)]

/-- `θ*` is within `10⁻⁹` of `π/3`. -/
lemma n76_ss_th_near : |n76_ss_th - π / 3| < 1e-9 := n76_lemP285_b.2.2.2.2.2.2.2.1

/-- `arg Ξ ∈ [a, π/2]` gives `Re Ξ, Im Ξ ≥ 0` and `Re Ξ·sin a ≤ Im Ξ·cos a`. -/
lemma n76_ss_sector {w : ℂ} (hw : w ≠ 0) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ arg w)
    (hb : arg w ≤ π / 2) : 0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re * Real.sin a ≤ w.im * Real.cos a :=
  n71_c_arg_sector hw ha0 ha hb

/-- A point of `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` (`σ > 0`): `Re Ξ ≥ 0`, `Im Ξ ≥ min(σ, 1.732)·Re Ξ`,
`Re Ξ + σ·Im Ξ ≤ γm`. -/
lemma n76_ss_Y_coord {σ : ℝ} (hσ : 0 < σ) {Ξ : ℂ} (hΞ : Ξ ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ) :
    0 ≤ Ξ.re ∧ 0 ≤ Ξ.im ∧ min σ 1.732 * Ξ.re ≤ Ξ.im ∧
      Ξ.re + σ * Ξ.im ≤ n76_ss_gam σ * √(1 + σ ^ 2) := by
  have hm := n76_ss_m_pos σ
  have hat0 : 0 ≤ Real.arctan σ := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hσ.le
  have hat := Real.arctan_lt_pi_div_two σ
  have hg : ∀ {Ξ : ℂ}, n76_ss_rot σ Ξ ≤ n76_ss_gam σ →
      Ξ.re + σ * Ξ.im ≤ n76_ss_gam σ * √(1 + σ ^ 2) := fun h ↦ by
    rw [n76_ss_rot_eq, div_le_iff₀ hm] at h; exact h
  rcases hΞ with ⟨hw0, ha, hb, hr⟩ | ⟨hw0, ha, hb, hr⟩
  · obtain ⟨r0, i0, hsc⟩ := n76_ss_sector hw0 hat0 ha hb
    rw [Real.sin_arctan, Real.cos_arctan] at hsc
    have e1 : Ξ.re * (σ / √(1 + σ ^ 2)) = Ξ.re * σ / √(1 + σ ^ 2) := by ring
    have e2 : Ξ.im * (1 / √(1 + σ ^ 2)) = Ξ.im / √(1 + σ ^ 2) := by ring
    rw [e1, e2, div_le_div_iff_of_pos_right hm] at hsc
    refine ⟨r0, i0, ?_, hg hr⟩
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left σ 1.732) r0]
  · obtain ⟨t1, -⟩ := abs_lt.1 n76_ss_th_near
    have hp := Real.pi_gt_three
    have ha0 : π / 3 - 1 / 10 ^ 9 ≤ arg Ξ := by norm_num at t1 ⊢; linarith
    obtain ⟨r0, i0, hsc⟩ := n76_ss_sector hw0 (by linarith) ha0 (by linarith)
    have ht := n71_c_tan_a0
    have hc : 0 < Real.cos (π / 3 - 1 / 10 ^ 9) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    refine ⟨r0, i0, ?_, hg hr⟩
    have : 1732 / 1000 * Ξ.re ≤ Ξ.im := by
      have a := mul_le_mul_of_nonneg_left ht r0
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right σ 1.732) r0]

/-- **Lemma P285 (f), second clause**: for `0.35 ≤ σ ≤ 20` the sets `Y⁽¹⁾_φ`, `Y⁽²⁾_φ` lie in
`|Ξ| ≤ 0.46`. -/
theorem n76_ss_Y_norm {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) {Ξ : ℂ}
    (hΞ : Ξ ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ) : ‖Ξ‖ ≤ 0.46 := by
  have hσ : 0 < σ := by linarith
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  obtain ⟨r0, i0, hsa, hK⟩ := n76_ss_Y_coord hσ hΞ
  have hn : ‖Ξ‖ ^ 2 = Ξ.re ^ 2 + Ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hγ := n76_ss_gam_lt h0 h1
  have hγ0 := n76_ss_gam_nonneg σ
  suffices h : ‖Ξ‖ ^ 2 ≤ 0.46 ^ 2 from
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h
  rw [hn]
  rcases hΞ with ⟨hw0, ha, hb, hr⟩ | ⟨hw0, ha, hb, hr⟩
  · -- `Im Ξ ≥ σ·Re Ξ`: the largest norm is `γm/σ`, at the vertex on the imaginary axis
    have hat0 : 0 ≤ Real.arctan σ := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hσ.le
    obtain ⟨-, -, hsc⟩ := n76_ss_sector hw0 hat0 ha hb
    rw [Real.sin_arctan, Real.cos_arctan] at hsc
    have e1 : Ξ.re * (σ / √(1 + σ ^ 2)) = Ξ.re * σ / √(1 + σ ^ 2) := by ring
    have e2 : Ξ.im * (1 / √(1 + σ ^ 2)) = Ξ.im / √(1 + σ ^ 2) := by ring
    rw [e1, e2, div_le_div_iff_of_pos_right hm] at hsc
    set K := n76_ss_gam σ * √(1 + σ ^ 2)
    have hKd := n76_ss_gam_div h0 h1
    have hb' : σ * Ξ.im ≤ K - Ξ.re := by linarith
    have hKa : 0 ≤ K - Ξ.re := by nlinarith
    have hsq : (σ * Ξ.im) ^ 2 ≤ (K - Ξ.re) ^ 2 := pow_le_pow_left₀ (by positivity) hb' 2
    have ha2 : Ξ.re * (1 + σ ^ 2) ≤ K := by nlinarith
    -- `σ²(a² + b²) ≤ K²`
    have hmain : σ ^ 2 * (Ξ.re ^ 2 + Ξ.im ^ 2) ≤ K ^ 2 := by nlinarith
    have hK2 : K ^ 2 ≤ (0.4525 * σ) ^ 2 := pow_le_pow_left₀ (by positivity) hKd 2
    nlinarith
  · -- the angle between `Ξ` and `e^{iφ}` is at most `30° + 10⁻⁹`
    have hrot : n76_ss_rot σ Ξ = ‖Ξ‖ * Real.cos (arg Ξ - Real.arctan σ) := by
      rw [n76_ss_rot_eq, Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
      have e1 := Complex.norm_mul_cos_arg Ξ
      have e2 := Complex.norm_mul_sin_arg Ξ
      field_simp
      rw [← e1, ← e2]; ring
    obtain ⟨t1, -⟩ := abs_lt.1 n76_ss_th_near
    have hp := Real.pi_gt_d6
    have hat := Real.arctan_lt_pi_div_two σ
    have hd0 : 0 ≤ Real.arctan σ - arg Ξ := by linarith
    have hd1 : Real.arctan σ - arg Ξ ≤ π / 6 + 1e-9 := by linarith
    have hcos : Real.cos (π / 6 + 1e-9) ≤ Real.cos (arg Ξ - Real.arctan σ) := by
      rw [← Real.cos_neg (arg Ξ - Real.arctan σ), neg_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hd0 (by linarith) hd1
    have hc6 : (0.866 : ℝ) ≤ Real.cos (π / 6 + 1e-9) := by
      rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
      have hs := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1e-9)
      have hc := Real.one_sub_sq_div_two_le_cos (x := 1e-9)
      have h3 : (1.7320508 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
      have a := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ √3 / 2)
      have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1e-9)
        (by linarith)
      nlinarith
    have hN : ‖Ξ‖ * 0.866 ≤ n76_ss_gam σ := by
      have := mul_le_mul_of_nonneg_left (hc6.trans hcos) (norm_nonneg Ξ)
      rw [← hrot] at this; linarith
    have hN' : ‖Ξ‖ ≤ 0.46 := by nlinarith
    have := pow_le_pow_left₀ (norm_nonneg _) hN' 2
    rw [hn] at this; exact this

/-! ### The triangles `Q_j` -/

/-- `Q = {Ξ : Re Ξ ≥ 0, Im Ξ ≥ 0, Im Ξ ≥ s·Re Ξ, Re Ξ + σ_a·Im Ξ ≤ G, |Ξ| ≤ 0.46}`. -/
def n76_ss_Q (σa s G : ℚ) : Set ℂ :=
  {Ξ | 0 ≤ Ξ.re ∧ 0 ≤ Ξ.im ∧ (s : ℝ) * Ξ.re ≤ Ξ.im ∧ Ξ.re + (σa : ℝ) * Ξ.im ≤ (G : ℝ) ∧
    ‖Ξ‖ ≤ 0.46}

/-- The conditions on the data of a triangle for `σ ∈ [σ_a, σ_b]`. -/
def n76_ss_qOK (σa σb s G : ℚ) : Bool :=
  decide (35 / 100 ≤ σa ∧ σa ≤ σb ∧ σb ≤ 20 ∧ 0 ≤ s ∧ s ≤ σa ∧ s ≤ 1732 / 1000 ∧
    max 0 (101494160642 / 10 ^ 11 * σb / 2 - (1 + σa ^ 2) * (101494160640 / 10 ^ 11) / 36) +
      7 / 10000 * (1 + σb ^ 2) ≤ G)

/-- **The cover**: for `σ ∈ [σ_a, σ_b]`, `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ ⊆ Q`. -/
theorem n76_ss_cover {σa σb s G : ℚ} (hq : n76_ss_qOK σa σb s G = true) {σ : ℝ}
    (h1 : (σa : ℝ) ≤ σ) (h2 : σ ≤ σb) {Ξ : ℂ} (hΞ : Ξ ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ) :
    Ξ ∈ n76_ss_Q σa s G := by
  simp only [n76_ss_qOK, decide_eq_true_eq] at hq
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hq
  have q1 : (35 / 100 : ℝ) ≤ σa := by
    have := (Rat.cast_le (K := ℝ)).2 p1; push_cast at this; linarith
  have q3 : (σb : ℝ) ≤ 20 := by
    have := (Rat.cast_le (K := ℝ)).2 p3; push_cast at this; linarith
  have q4 : (0 : ℝ) ≤ s := by
    have := (Rat.cast_le (K := ℝ)).2 p4; push_cast at this; linarith
  have q5 : (s : ℝ) ≤ σa := (Rat.cast_le (K := ℝ)).2 p5
  have q6 : (s : ℝ) ≤ 1732 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 p6; push_cast at this; linarith
  have q7 := (Rat.cast_le (K := ℝ)).2 p7
  push_cast at q7
  have hσ : 0 < σ := by linarith
  obtain ⟨r0, i0, hsa, hK⟩ := n76_ss_Y_coord hσ hΞ
  refine ⟨r0, i0, ?_, ?_, n76_ss_Y_norm (by linarith) (by linarith) hΞ⟩
  · have : (s : ℝ) ≤ min σ 1.732 := le_min (by linarith) (by norm_num at q6 ⊢; linarith)
    nlinarith
  · obtain ⟨v1, v2⟩ := n76_ss_V
    rw [n76_ss_gam_mul] at hK
    have hmx : max 0 (V210.Vcl * σ / 2 - (1 + σ ^ 2) * V210.Vcl / 36) ≤
        max 0 (101494160642 / 10 ^ 11 * (σb : ℝ) / 2 -
          (1 + (σa : ℝ) ^ 2) * (101494160640 / 10 ^ 11) / 36) := by
      refine max_le_max le_rfl ?_
      have a1 : V210.Vcl * σ ≤ 101494160642 / 10 ^ 11 * σb := by
        have := mul_le_mul v2 h2 hσ.le (by norm_num); norm_num at this ⊢; linarith
      have a2 : (1 + (σa : ℝ) ^ 2) * (101494160640 / 10 ^ 11) ≤ (1 + σ ^ 2) * V210.Vcl := by
        have : (1 + (σa : ℝ) ^ 2) ≤ 1 + σ ^ 2 := by nlinarith
        have := mul_le_mul this v1 (by norm_num) (by positivity); norm_num at this ⊢; linarith
      linarith
    have hb2 : 7 / 10000 * (1 + σ ^ 2) ≤ 7 / 10000 * (1 + (σb : ℝ) ^ 2) := by nlinarith
    have : Ξ.re + (σa : ℝ) * Ξ.im ≤ Ξ.re + σ * Ξ.im := by nlinarith
    linarith

/-- `Q` is star-shaped about `0`. -/
lemma n76_ss_Q_smul {σa s G : ℚ} {Ξ : ℂ} (h : Ξ ∈ n76_ss_Q σa s G) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) (hG : (0 : ℝ) ≤ G) : (l : ℂ) * Ξ ∈ n76_ss_Q σa s G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [n76_ss_Q, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hl0]
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, by nlinarith [norm_nonneg Ξ]⟩

/-! ### Lemma P285 (f), the two half-plane bounds -/

/-- **Lemma P285 (f), third clause**: on `Ḡ″` and for `σ ≥ 0.35`,
`Im((û − 2π)e^{−iφ}) ≥ 0.17`. -/
theorem n76_ss_f3 {σ : ℝ} (h0 : 0.35 ≤ σ) {u : ℂ} (hu : u ∈ n76_kk_Gppc) :
    0.17 ≤ ((u + π / 2 - 2 * π) * cexp (-((Real.arctan σ : ℝ) * I))).im := by
  obtain ⟨-, h2, h3, -⟩ := hu
  rw [n71_gp_im_rot]
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  have hp := Real.pi_gt_d2
  have hp' := Real.pi_lt_d2
  have key : 0.17 * √(1 + σ ^ 2) ≤ -1.2 + 3.962 * σ := by
    by_contra hc; push_neg at hc
    nlinarith
  have key2 : 0.17 ≤ (u.im + σ * (3 * π / 2 - u.re)) / √(1 + σ ^ 2) := by
    rw [le_div_iff₀ hm]; nlinarith
  convert key2 using 1
  simp only [sub_re, add_re, sub_im, add_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im,
    mul_re, mul_im, re_ofNat, im_ofNat]
  field_simp
  ring

/-- **Lemma P285 (f), fourth clause** (the text: `≥ 0.0102`; the value is `0.0307·sin φ ≥
0.01017`): `ℓ_φ(u) ≥ 0.0101` for `u ∈ Ḡ″` with `Im û ≤ 0` and `σ ≥ 0.35`. -/
theorem n76_ss_f4 {σ : ℝ} (h0 : 0.35 ≤ σ) {u : ℂ} (hu : u ∈ n76_kk_Gppc) (him : u.im ≤ 0) :
    0.0101 ≤ n76_ss_ell σ u := by
  obtain ⟨h1, -, -, -⟩ := hu
  rw [n76_ss_ell_eq]
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  have hp := Real.pi_gt_d6
  rw [le_div_iff₀ hm]
  -- `σ/m ≥ 0.35/1.0595` for `σ ≥ 0.35`
  have hσm : 0.33 * √(1 + σ ^ 2) ≤ σ := by
    by_contra hc; push_neg at hc
    nlinarith
  have hx : 0.0307 ≤ u.re + π / 2 := by linarith
  nlinarith

end MockTheta.N76
