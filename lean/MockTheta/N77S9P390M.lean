module

public import MockTheta.N77S9P390C
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# Centred-form enclosures of `g₁`, `g₂` on a ball of directions (v281 Lemma P390)

The direct ball evaluation of `MockTheta.N77S9P390B` on a ball `zB` of directions overestimates
the variation of `g₁`, `g₂` several times. Here the mean value theorem is used instead: with

  `F₁(w) = (π²/6 − Li₂(e^{−bw}))/w`,  `F₂(w) = (−π²/12 − Li₂(−e^{−bw}))/w`

(`g₁(b) = Re F₁(z)`, `g₂(b) = Re F₂(z)` for `Re z > 0`, `MockTheta.N74KG`) and their derivatives
`F₁′(w) = b·(−log(1 − e^{−bw}))/w − (π²/6 − Li₂(e^{−bw}))/w²` (`n77_s9_hasDeriv_F1`) and the
analogue for `F₂`, `Re F(z) ≤ Re F(c) + sup_{zB}|F′|·r` on the ball `zB` of centre `c`, radius
`r` (`n77_s9_mvt_re`); `F(c)` is evaluated on the exact ball of `c` and `sup|F′|` by one ball
evaluation on `zB` (`n77_s9_okC1_spec`, `n77_s9_okC2_spec`).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set Metric QSeries.Ball QSeries.Ball.CBall
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N74

/-- `w·fL(w) = −log(1 − w)` for `w ≠ 0`. -/
lemma n77_s9_wfL {W : ℂ} (hW : W ≠ 0) : W * MockTheta.V189.fL W = -Complex.log (1 - W) := by
  unfold MockTheta.V189.fL
  rw [dslope_of_ne _ hW, slope_def_field]
  simp only [sub_zero, Complex.log_one, neg_zero]
  field_simp

/-- `F₁(w) = (π²/6 − Li₂(e^{−bw}))/w`. -/
def n77_s9_F1 (b : ℝ) (w : ℂ) : ℂ := ((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((b : ℂ) * w)))) / w

/-- `F₁′(w) = b·(−log(1 − e^{−bw}))/w − (π²/6 − Li₂(e^{−bw}))/w²`. -/
def n77_s9_F1d (b : ℝ) (w : ℂ) : ℂ :=
  (b : ℂ) * (-Complex.log (1 - cexp (-((b : ℂ) * w)))) / w -
    ((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((b : ℂ) * w)))) / w ^ 2

/-- `F₂(w) = (−π²/12 − Li₂(−e^{−bw}))/w`. -/
def n77_s9_F2 (b : ℝ) (w : ℂ) : ℂ := (-((π : ℂ) ^ 2 / 12) - Li2 (-cexp (-((b : ℂ) * w)))) / w

/-- `F₂′(w) = b·(−log(1 + e^{−bw}))/w − (−π²/12 − Li₂(−e^{−bw}))/w²`. -/
def n77_s9_F2d (b : ℝ) (w : ℂ) : ℂ :=
  (b : ℂ) * (-Complex.log (1 - -cexp (-((b : ℂ) * w)))) / w -
    (-((π : ℂ) ^ 2 / 12) - Li2 (-cexp (-((b : ℂ) * w)))) / w ^ 2

lemma n77_s9_norm_W {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) :
    ‖cexp (-((b : ℂ) * w))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith

lemma n77_s9_hasDeriv_W (b : ℝ) (w : ℂ) :
    HasDerivAt (fun w : ℂ ↦ cexp (-((b : ℂ) * w))) (cexp (-((b : ℂ) * w)) * (-(b : ℂ))) w := by
  have := (((hasDerivAt_id w).const_mul (b : ℂ)).neg).cexp
  simpa using this

lemma n77_s9_hasDeriv_F1 {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (n77_s9_F1 b) (n77_s9_F1d b w) w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hWn := n77_s9_norm_W hb hw
  have hW0 : cexp (-((b : ℂ) * w)) ≠ 0 := Complex.exp_ne_zero _
  have h2 := (MockTheta.V189.hasDerivAt_Li2_series hWn).comp w (n77_s9_hasDeriv_W b w)
  have h3 : HasDerivAt (fun w : ℂ ↦ ((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((b : ℂ) * w)))) / w)
      (((0 - MockTheta.V189.fL (cexp (-((b : ℂ) * w))) * (cexp (-((b : ℂ) * w)) * (-(b : ℂ)))) *
        w - ((π : ℂ) ^ 2 / 6 - Li2 (cexp (-((b : ℂ) * w)))) * 1) / w ^ 2) w :=
    ((hasDerivAt_const w ((π : ℂ) ^ 2 / 6)).sub h2).div (hasDerivAt_id' w) hw0
  have key := n77_s9_wfL hW0
  unfold n77_s9_F1
  refine h3.congr_deriv ?_
  rw [n77_s9_F1d, ← key]
  field_simp
  ring

lemma n77_s9_hasDeriv_F2 {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (n77_s9_F2 b) (n77_s9_F2d b w) w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hWn : ‖-cexp (-((b : ℂ) * w))‖ < 1 := by rw [norm_neg]; exact n77_s9_norm_W hb hw
  have hW0 : -cexp (-((b : ℂ) * w)) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have h2 := (MockTheta.V189.hasDerivAt_Li2_series hWn).comp w (n77_s9_hasDeriv_W b w).neg
  have h3 : HasDerivAt (fun w : ℂ ↦ (-((π : ℂ) ^ 2 / 12) - Li2 (-cexp (-((b : ℂ) * w)))) / w)
      (((0 - MockTheta.V189.fL (-cexp (-((b : ℂ) * w))) *
        (-(cexp (-((b : ℂ) * w)) * (-(b : ℂ))))) * w -
        (-((π : ℂ) ^ 2 / 12) - Li2 (-cexp (-((b : ℂ) * w)))) * 1) / w ^ 2) w :=
    ((hasDerivAt_const w (-((π : ℂ) ^ 2 / 12))).sub h2).div (hasDerivAt_id' w) hw0
  have key := n77_s9_wfL hW0
  unfold n77_s9_F2
  refine h3.congr_deriv ?_
  rw [n77_s9_F2d, ← key]
  field_simp
  ring

/-- **Mean value bound** on a closed ball. -/
lemma n77_s9_mvt_re {F Fd : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 ≤ r)
    (hF : ∀ w ∈ closedBall c r, HasDerivAt F (Fd w) w)
    (hC : ∀ w ∈ closedBall c r, ‖Fd w‖ ≤ C) {z : ℂ} (hz : z ∈ closedBall c r) :
    (F z).re ≤ (F c).re + C * r := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have h := (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hF w hw).hasDerivWithinAt) hC hc hz
  have h1 : (F z).re - (F c).re ≤ ‖F z - F c‖ := by
    rw [← Complex.sub_re]; exact Complex.re_le_norm _
  have h2 : ‖z - c‖ ≤ r := by rw [← dist_eq_norm]; exact hz
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC c hc)
  nlinarith [mul_le_mul_of_nonneg_left h2 hC0]

/-! ### The ball checks -/

/-- The exact ball of the centre of `zB`. -/
def n77_s9_c0 (zB : CBall) : CBall := ⟨zB.re, zB.im, 0⟩

lemma n77_s9_mem_c0 (zB : CBall) : Mem zB.c (n77_s9_c0 zB) := by
  unfold Mem; simp [n77_s9_c0, c]

/-- The ball of `F₁` at `b = n/U` on `X`. -/
def n77_s9_F1B (X : CBall) (n : ℤ) (k N : ℕ) : Option CBall :=
  (invB X).bind fun iX ↦ (n77_s9_eB X n k).bind fun W ↦
    (n77_s9_serB W N 2).map fun L ↦ mul (add n77_s9_P6 (neg L)) iX

/-- The ball of `F₁′` at `b = n/U` on `X`. -/
def n77_s9_F1dB (X : CBall) (n : ℤ) (k N : ℕ) : Option CBall :=
  (invB X).bind fun iX ↦ (n77_s9_eB X n k).bind fun W ↦ (n77_s9_serB W N 2).bind fun L ↦
    (n77_s9_serB W N 1).map fun G ↦
      add (mul (mul (ofRat n n77_s9_U) G) iX) (neg (mul (add n77_s9_P6 (neg L)) (mul iX iX)))

/-- The ball of `F₂` at `b = n/U` on `X`. -/
def n77_s9_F2B (X : CBall) (n : ℤ) (k N : ℕ) : Option CBall :=
  (invB X).bind fun iX ↦ (n77_s9_eB X n k).bind fun W ↦
    (n77_s9_serB (neg W) N 2).map fun L ↦ mul (add (neg n77_s9_P12) (neg L)) iX

/-- The ball of `F₂′` at `b = n/U` on `X`. -/
def n77_s9_F2dB (X : CBall) (n : ℤ) (k N : ℕ) : Option CBall :=
  (invB X).bind fun iX ↦ (n77_s9_eB X n k).bind fun W ↦ (n77_s9_serB (neg W) N 2).bind fun L ↦
    (n77_s9_serB (neg W) N 1).map fun G ↦
      add (mul (mul (ofRat n n77_s9_U) G) iX)
        (neg (mul (add (neg n77_s9_P12) (neg L)) (mul iX iX)))

/-- The check `Re F(c) + sup|F′|·r ≤ hi/S` from a ball `T` of `F(c)` and a ball `D` of `F′` on
`zB`, `r = rad/S`; also `Re > 0` on `zB`. -/
def n77_s9_okC (zB : CBall) (o od : Option CBall) (hi : ℤ) : Bool :=
  match o, od with
  | some T, some D => decide (0 < zB.re - zB.rad ∧ 0 ≤ zB.rad ∧ 0 ≤ D.rad ∧
      T.re + T.rad + (normHi D + D.rad) * zB.rad / S + 1 ≤ hi)
  | _, _ => false

lemma n77_s9_mem_closedBall {z : ℂ} {zB : CBall} (h : Mem z zB) :
    z ∈ closedBall zB.c ((zB.rad : ℝ) / S) := by
  rw [mem_closedBall, dist_eq_norm]; exact h

lemma n77_s9_re_pos_of_mem {zB : CBall} (h : 0 < zB.re - zB.rad) {w : ℂ} (hw : Mem w zB) :
    0 < w.re := by
  have h1 := (n77_s9_re_of_mem hw).1
  have h2 : (0 : ℝ) < ((zB.re - zB.rad : ℤ) : ℝ) / S :=
    div_pos (by exact_mod_cast h) S_pos
  linarith

/-- The general step: from the two balls to the bound on `Re F(z)`. -/
lemma n77_s9_okC_spec {zB : CBall} {F Fd : ℂ → ℂ} {o od : Option CBall} {hi : ℤ}
    (h : n77_s9_okC zB o od hi = true)
    (hF : 0 < zB.re - zB.rad → ∀ w, Mem w zB → HasDerivAt F (Fd w) w)
    (ho : ∀ T, o = some T → Mem (F zB.c) T) (hod : ∀ D, od = some D → ∀ w, Mem w zB →
      Mem (Fd w) D) {z : ℂ} (hz : Mem z zB) : (F z).re ≤ (hi : ℝ) / S := by
  cases o with
  | none => simp [n77_s9_okC] at h
  | some T =>
  cases od with
  | none => simp [n77_s9_okC] at h
  | some D =>
    have eo : (some T : Option CBall) = some T := rfl
    have eod : (some D : Option CBall) = some D := rfl
    simp only [n77_s9_okC, decide_eq_true_eq] at h
    obtain ⟨hpos, hr0, hD0, hle⟩ := h
    have hS := S_pos
    have hr : (0 : ℝ) ≤ (zB.rad : ℝ) / S := div_nonneg (by exact_mod_cast hr0) hS.le
    set C : ℝ := ((normHi D + D.rad : ℤ) : ℝ) / S
    have hC : ∀ w ∈ closedBall zB.c ((zB.rad : ℝ) / S), ‖Fd w‖ ≤ C := by
      intro w hw
      have hm := hod D eod w (by rw [mem_closedBall, dist_eq_norm] at hw; exact hw)
      unfold Mem at hm
      have h1 := norm_c_le_normHi D
      have : ‖Fd w‖ ≤ ‖Fd w - D.c‖ + ‖D.c‖ := by
        have := norm_add_le (Fd w - D.c) D.c; simpa using this
      simp only [C]; push_cast; rw [add_div]; linarith
    have hmv := n77_s9_mvt_re hr (fun w hw ↦ hF hpos w (by
      rw [mem_closedBall, dist_eq_norm] at hw; exact hw)) hC (n77_s9_mem_closedBall hz)
    have hT := (n77_s9_re_of_mem (ho T eo)).2
    have hfl : C * ((zB.rad : ℝ) / S) ≤
        ((((normHi D + D.rad) * zB.rad / S + 1 : ℤ)) : ℝ) / S := by
      have hX : ((normHi D + D.rad) * zB.rad : ℤ) < ((normHi D + D.rad) * zB.rad / S + 1) * S := by
        have := Int.lt_ediv_add_one_mul_self ((normHi D + D.rad) * zB.rad) S_pos'
        linarith
      have hX' : (((normHi D + D.rad) * zB.rad : ℤ) : ℝ) ≤
          ((((normHi D + D.rad) * zB.rad / S + 1 : ℤ)) : ℝ) * S := by
        exact_mod_cast hX.le
      simp only [C]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
      push_cast at hX' ⊢
      nlinarith
    have hle' : (((T.re + T.rad : ℤ) : ℝ) / S) + ((((normHi D + D.rad) * zB.rad / S + 1 : ℤ)) : ℝ)
        / S ≤ (hi : ℝ) / S := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by linarith : (T.re + T.rad) +
        ((normHi D + D.rad) * zB.rad / S + 1) ≤ hi)) hS.le
    linarith

/-- The check of a `g₁` entry. -/
def n77_s9_okC1 (zB : CBall) (n : ℕ) (k N : ℕ) (hi : ℤ) : Bool :=
  decide (0 < n) && decide (0 < k) &&
    n77_s9_okC zB (n77_s9_F1B (n77_s9_c0 zB) n k N) (n77_s9_F1dB zB n k N) hi

/-- The check of a `g₂` entry. -/
def n77_s9_okC2 (zB : CBall) (n : ℕ) (k N : ℕ) (hi : ℤ) : Bool :=
  decide (0 < n) && decide (0 < k) &&
    n77_s9_okC zB (n77_s9_F2B (n77_s9_c0 zB) n k N) (n77_s9_F2dB zB n k N) hi

lemma n77_s9_pt_cast (n : ℕ) :
    (((n77_s9_pt n : ℝ)) : ℂ) = ((((n : ℤ) : ℝ) / n77_s9_U : ℝ) : ℂ) := by
  simp [n77_s9_pt]

theorem n77_s9_okC1_spec {zB : CBall} {n k N : ℕ} {hi : ℤ}
    (h : n77_s9_okC1 zB n k N hi = true) {z : ℂ} (hz : Mem z zB) :
    n74_k_g1 z (n77_s9_pt n) ≤ (hi : ℝ) / S := by
  simp only [n77_s9_okC1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hk⟩, h⟩ := h
  have hb : 0 < n77_s9_pt n := n77_s9_pt_pos hn
  have hpos0 : 0 < z.re := by
    unfold n77_s9_okC at h
    split at h
    · simp only [decide_eq_true_eq] at h; exact n77_s9_re_pos_of_mem h.1 hz
    · simp at h
  rw [n74_k_g1_eq hpos0 (n77_s9_pt_nonneg n)]
  refine n77_s9_okC_spec (F := n77_s9_F1 (n77_s9_pt n)) (Fd := n77_s9_F1d (n77_s9_pt n)) h
    (fun hp w hw ↦ n77_s9_hasDeriv_F1 hb (n77_s9_re_pos_of_mem hp hw)) ?_ ?_ hz
  · intro T hT
    obtain ⟨iX, hiX, hT⟩ := Option.bind_eq_some_iff.1 hT
    obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
    have h0 := (mem_invB (n77_s9_mem_c0 zB) hiX).1
    have h1 := n77_s9_mem_eB (n77_s9_mem_c0 zB) (n := (n : ℤ)) hk hW
    have h2 := mem_serB_polylog h1 hL
    rw [n77_s9_polylog_two] at h2
    have h3 := mem_mul (mem_add n77_s9_mem_P6 (mem_neg h2)) h0
    unfold n77_s9_F1
    rw [n77_s9_pt_cast, div_eq_mul_inv]
    convert h3 using 2
  · intro D hD w hw
    obtain ⟨iX, hiX, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨W, hW, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨L, hL, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hD
    have h0 := (mem_invB hw hiX).1
    have h1 := n77_s9_mem_eB hw (n := (n : ℤ)) hk hW
    have h2 := mem_serB_polylog h1 hL
    rw [n77_s9_polylog_two] at h2
    have h4 := mem_serB_neg_log h1 hG
    have h5 := mem_add (mem_mul (mem_mul (mem_ofRat (n : ℤ) n77_s9_U_pos) h4) h0)
      (mem_neg (mem_mul (mem_add n77_s9_mem_P6 (mem_neg h2)) (mem_mul h0 h0)))
    unfold n77_s9_F1d
    rw [n77_s9_pt_cast]
    convert h5 using 1
    push_cast
    ring

theorem n77_s9_okC2_spec {zB : CBall} {n k N : ℕ} {hi : ℤ}
    (h : n77_s9_okC2 zB n k N hi = true) {z : ℂ} (hz : Mem z zB) :
    n74_k_g2 z (n77_s9_pt n) ≤ (hi : ℝ) / S := by
  simp only [n77_s9_okC2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hk⟩, h⟩ := h
  have hb : 0 < n77_s9_pt n := n77_s9_pt_pos hn
  have hpos0 : 0 < z.re := by
    unfold n77_s9_okC at h
    split at h
    · simp only [decide_eq_true_eq] at h; exact n77_s9_re_pos_of_mem h.1 hz
    · simp at h
  rw [n74_k_g2_eq hpos0 (n77_s9_pt_nonneg n)]
  refine n77_s9_okC_spec (F := n77_s9_F2 (n77_s9_pt n)) (Fd := n77_s9_F2d (n77_s9_pt n)) h
    (fun hp w hw ↦ n77_s9_hasDeriv_F2 hb (n77_s9_re_pos_of_mem hp hw)) ?_ ?_ hz
  · intro T hT
    obtain ⟨iX, hiX, hT⟩ := Option.bind_eq_some_iff.1 hT
    obtain ⟨W, hW, hT⟩ := Option.bind_eq_some_iff.1 hT
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hT
    have h0 := (mem_invB (n77_s9_mem_c0 zB) hiX).1
    have h1 := mem_neg (n77_s9_mem_eB (n77_s9_mem_c0 zB) (n := (n : ℤ)) hk hW)
    have h2 := mem_serB_polylog h1 hL
    rw [n77_s9_polylog_two] at h2
    have h3 := mem_mul (mem_add (mem_neg n77_s9_mem_P12) (mem_neg h2)) h0
    unfold n77_s9_F2
    rw [n77_s9_pt_cast, div_eq_mul_inv]
    convert h3 using 2
  · intro D hD w hw
    obtain ⟨iX, hiX, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨W, hW, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨L, hL, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.1 hD
    have h0 := (mem_invB hw hiX).1
    have h1 := mem_neg (n77_s9_mem_eB hw (n := (n : ℤ)) hk hW)
    have h2 := mem_serB_polylog h1 hL
    rw [n77_s9_polylog_two] at h2
    have h4 := mem_serB_neg_log h1 hG
    have h5 := mem_add (mem_mul (mem_mul (mem_ofRat (n : ℤ) n77_s9_U_pos) h4) h0)
      (mem_neg (mem_mul (mem_add (mem_neg n77_s9_mem_P12) (mem_neg h2)) (mem_mul h0 h0)))
    unfold n77_s9_F2d
    rw [n77_s9_pt_cast]
    convert h5 using 1
    push_cast
    ring

/-- The check of a `g₁` table by centred forms on `zB`. -/
def n77_s9_okM1 (zB : CBall) (L : List n77_s9_Ent) : Bool :=
  L.all fun e ↦ n77_s9_okC1 zB e.1 e.2.1 e.2.2.1 e.2.2.2.2

/-- The check of a `g₂` table by centred forms on `zB`. -/
def n77_s9_okM2 (zB : CBall) (L : List n77_s9_Ent) : Bool :=
  L.all fun e ↦ n77_s9_okC2 zB e.1 e.2.1 e.2.2.1 e.2.2.2.2

lemma n77_s9_okM1_spec {zB : CBall} {L : List n77_s9_Ent} (h : n77_s9_okM1 zB L = true)
    {z : ℂ} (hz : Mem z zB) : n77_s9_V1 z L :=
  fun e he ↦ n77_s9_okC1_spec (List.all_eq_true.1 h e he) hz

lemma n77_s9_okM2_spec {zB : CBall} {L : List n77_s9_Ent} (h : n77_s9_okM2 zB L = true)
    {z : ℂ} (hz : Mem z zB) : n77_s9_V2 z L :=
  fun e he ↦ n77_s9_okC2_spec (List.all_eq_true.1 h e he) hz

end MockTheta.N77
