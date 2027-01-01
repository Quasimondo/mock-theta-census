module

public import MockTheta.N76QPts
import Mathlib.Tactic

/-!
# v229 Lemma P296 (c): the phase on a ray, general part

For a ray `u = P + rd` (`r ≥ 0`) with `f(P) = v₀` that stays in `Im u > 0` or in `Im u < 0`, and
`e = e^{−iφ}`: `g(r) = Re[e(f(P + rd) − v₀)]` has `g(0) = 0`, `g′(r) = Re[e(u − D(û)/2)d]`,
`g″(r) = Re[e(1 − S(û)/2)d²]` (the derivatives of the two pieces of the continuation `n69_f_L`).

* the interval checks (`n76_q_rayFirst`, `n76_q_rayBox`): with `M ≥ max(0, sup g″)` on the
  interval, `g(b) ≥ 0.01b + Mb²/2` on `[0, b]`, and `g − 0.01r ≥ M(b − a)²/8` at both ends of
  `[a, b]`; then `g ≥ 0.01r` on the interval (`g − 0.01r` minus a parabola is concave,
  `QSeries.Analytic.nonneg_of_concave_ends`);
* the tail: `g″ ≥ 0` where `|Im û| ≥ 4` (`|e^{iû}| ≤ e^{−4}` or `≥ e⁴`) when `Re(ed²) ≥ 0.36` and
  `|ed²| = 1`, so `g(6) ≥ 0.06` and `g(6) − g(5) ≥ 0.01` give `g(r) ≥ 0.01r` for `r ≥ 6`
  (convexity);
* `n76_q_ray_ok`: `g(r) ≥ 0.01r` for all `r ≥ 0` from a certificate on `[0, 6]` and the tail.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 QSeries.Ball
  QSeries.Ball.CBall

/-! ### The derivatives along a ray -/

lemma n76_q_hasDerivAt_LD {w : ℂ} (hw : w.im ≠ 0) :
    HasDerivAt n69_f_L (n69_f_D w) w ∧ HasDerivAt n69_f_D (n69_f_S w) w := by
  rcases lt_or_gt_of_ne hw with h | h
  · have hU : {v : ℂ | v.im < 0} ∈ 𝓝 w := (isOpen_lt continuous_im continuous_const).mem_nhds h
    have e1 : n69_f_A2 =ᶠ[𝓝 w] n69_f_L :=
      Filter.eventually_of_mem hU fun v hv ↦ (n69_f_eq2 hv).1.symm
    have e2 : n69_f_D2 =ᶠ[𝓝 w] n69_f_D :=
      Filter.eventually_of_mem hU fun v hv ↦ (n69_f_eq2 hv).2.symm
    have hz1 : cexp (I * w) ≠ 1 := by
      intro h1
      have := congrArg norm h1
      rw [n69_f_norm_eI, norm_one, Real.exp_eq_one_iff] at this
      linarith
    refine ⟨?_, ?_⟩
    · rw [(n69_f_eq2 h).2]
      exact (n69_f_hasDerivAt_A2 (n69_f_mem_of_im_neg h)).congr_of_eventuallyEq e1.symm
    · exact (n69_f_hasDerivAt_D2 (n69_f_mem_of_im_neg h) hz1).congr_of_eventuallyEq e2.symm
  · have hU : {v : ℂ | 0 < v.im} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_im).mem_nhds h
    have e1 : n69_f_A1 =ᶠ[𝓝 w] n69_f_L := Filter.eventually_of_mem hU fun v hv ↦
      (n69_f_eq1 (Or.inl (le_of_lt hv)) (n69_f_mem_of_im_pos hv)).1.symm
    have e2 : n69_f_D1 =ᶠ[𝓝 w] n69_f_D := Filter.eventually_of_mem hU fun v hv ↦
      (n69_f_eq1 (Or.inl (le_of_lt hv)) (n69_f_mem_of_im_pos hv)).2.symm
    have hz := n69_f_mem_of_im_pos h
    refine ⟨?_, ?_⟩
    · rw [(n69_f_eq1 (Or.inl h.le) hz).2]
      exact (n69_f_hasDerivAt_A1 hz).congr_of_eventuallyEq e1.symm
    · exact (n69_f_hasDerivAt_D1 hz).congr_of_eventuallyEq e2.symm

/-- `f(P + rd)`. -/
def n76_q_F (P d : ℂ) (r : ℝ) : ℂ := n76_o_fc (P + r * d)

/-- `(u − D(û)/2)d`. -/
def n76_q_F1 (P d : ℂ) (r : ℝ) : ℂ := (P + r * d - n69_f_D (P + r * d + π / 2) / 2) * d

/-- `(1 − S(û)/2)d²`. -/
def n76_q_F2 (P d : ℂ) (r : ℝ) : ℂ := (1 - n69_f_S (P + r * d + π / 2) / 2) * d ^ 2

lemma n76_q_hasDerivAt_u (P d : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ P + s * d + π / 2) d r := by
  have h := ((((hasDerivAt_id (r : ℂ)).mul_const d).const_add P).add_const
    ((π : ℂ) / 2)).comp_ofReal
  simpa using h

lemma n76_q_hasDerivAt_F {P d : ℂ} {r : ℝ} (h : (P + r * d).im ≠ 0) :
    HasDerivAt (n76_q_F P d) (n76_q_F1 P d r) r := by
  have hw : (P + r * d + π / 2).im ≠ 0 := by simpa using h
  have hL := ((n76_q_hasDerivAt_LD hw).1).comp r (n76_q_hasDerivAt_u P d r)
  have hu : HasDerivAt (fun s : ℝ ↦ P + s * d) d r := by
    have := ((hasDerivAt_id (r : ℂ)).mul_const d).const_add P |>.comp_ofReal
    simpa using this
  have key := (((hu.fun_pow 2).div_const 2).neg.add (hL.div_const 2)).const_sub V211.A1
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · simp only [n76_q_F1]
    push_cast
    ring
  · simp only [n76_q_F, n76_o_fc, n76_gp_Phi, Function.comp_def, Pi.add_apply, Pi.neg_apply]
    ring

lemma n76_q_hasDerivAt_F1 {P d : ℂ} {r : ℝ} (h : (P + r * d).im ≠ 0) :
    HasDerivAt (n76_q_F1 P d) (n76_q_F2 P d r) r := by
  have hw : (P + r * d + π / 2).im ≠ 0 := by simpa using h
  have hD := ((n76_q_hasDerivAt_LD hw).2).comp r (n76_q_hasDerivAt_u P d r)
  have hu : HasDerivAt (fun s : ℝ ↦ P + s * d) d r := by
    have := ((hasDerivAt_id (r : ℂ)).mul_const d).const_add P |>.comp_ofReal
    simpa using this
  have key := (hu.sub (hD.div_const 2)).mul_const d
  refine key.congr_deriv ?_
  simp only [n76_q_F2]
  ring

/-- `g(r) = Re[e(f(P + rd) − v₀)]`. -/
def n76_q_g (e P d : ℂ) (r : ℝ) : ℝ := (e * (n76_q_F P d r - n76_o_v0)).re

/-- `g′`. -/
def n76_q_g1 (e P d : ℂ) (r : ℝ) : ℝ := (e * n76_q_F1 P d r).re

/-- `g″`. -/
def n76_q_g2 (e P d : ℂ) (r : ℝ) : ℝ := (e * n76_q_F2 P d r).re

lemma n76_q_hasDerivAt_g {e P d : ℂ} {r : ℝ} (h : (P + r * d).im ≠ 0) :
    HasDerivAt (n76_q_g e P d) (n76_q_g1 e P d r) r := by
  have := n76_gp_hasDerivAt_re (((n76_q_hasDerivAt_F h).sub_const n76_o_v0).const_mul e)
  exact this

lemma n76_q_hasDerivAt_g1 {e P d : ℂ} {r : ℝ} (h : (P + r * d).im ≠ 0) :
    HasDerivAt (n76_q_g1 e P d) (n76_q_g2 e P d r) r :=
  n76_gp_hasDerivAt_re ((n76_q_hasDerivAt_F1 h).const_mul e)

/-! ### Balls -/

/-- `e(f(P + rd) − v₀)` on `r ∈ [A/D, B/D]`. -/
def n76_q_gB (eB PB dB : CBall) (D A B ρ : ℤ) (N : ℕ) : Option CBall :=
  (n76_q_fcB (add PB (mulH (n52_cb_ivB A B D) dB)) ρ N).map fun F ↦
    mulH eB (add F (neg n76_q_v0B))

/-- `e(1 − S(û)/2)d²` on `r ∈ [A/D, B/D]`. -/
def n76_q_g2B (eB PB dB d2B : CBall) (D A B : ℤ) : Option CBall :=
  (n76_q_f2B (add (add PB (mulH (n52_cb_ivB A B D) dB)) n76_kk_hpB)).map fun F ↦
    mulH (mulH eB d2B) F

section balls

variable {e P d : ℂ} {eB PB dB d2B : CBall} (he : Mem e eB) (hP : Mem P PB) (hd : Mem d dB)
  (hd2 : Mem (d ^ 2) d2B)
include he hP hd

lemma n76_q_mem_gB {D A B ρ : ℤ} {N : ℕ} (hD : 0 < D) {r : ℝ} (h1 : (A : ℝ) / D ≤ r)
    (h2 : r ≤ (B : ℝ) / D) {y : CBall} (h : n76_q_gB eB PB dB D A B ρ N = some y) :
    Mem (e * (n76_q_F P d r - n76_o_v0)) y := by
  unfold n76_q_gB at h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 h
  have mu := mem_add hP (mem_mulH (n52_cb_mem_ivB hD h1 h2) hd)
  have := mem_mulH he (mem_add (n76_q_mem_fcB mu hF) (mem_neg n76_q_mem_v0))
  simpa [n76_q_F, sub_eq_add_neg] using this

include hd2 in
lemma n76_q_mem_g2B {D A B : ℤ} (hD : 0 < D) {r : ℝ} (h1 : (A : ℝ) / D ≤ r)
    (h2 : r ≤ (B : ℝ) / D) {y : CBall} (h : n76_q_g2B eB PB dB d2B D A B = some y) :
    Mem (e * n76_q_F2 P d r) y := by
  unfold n76_q_g2B at h
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 h
  have mu := mem_add (mem_add hP (mem_mulH (n52_cb_mem_ivB hD h1 h2) hd)) n76_kk_mem_hp
  have := mem_mulH (mem_mulH he hd2) (n76_q_mem_f2B mu hF)
  convert this using 1
  simp only [n76_q_F2]; ring

end balls

/-! ### The interval checks -/

/-- `M = max(0, upper bound of g″)` in units of `1/S`. -/
def n76_q_Mp (o : Option CBall) : Option ℤ := o.map fun y ↦ max 0 (y.re + y.rad)

/-- The first interval `[0, b]`: `g(b) ≥ 0.01b + Mb²/2`. -/
def n76_q_rayFirst (eB PB dB d2B : CBall) (D b ρ : ℤ) (N : ℕ) : Bool :=
  match n76_q_gB eB PB dB D b b ρ N, n76_q_Mp (n76_q_g2B eB PB dB d2B D 0 b) with
  | some gb, some M => decide (2 * S * b * D + 100 * M * b * b ≤ 200 * D * D * (gb.re - gb.rad))
  | _, _ => false

/-- An interval `[a, b]`: `g − 0.01r ≥ M(b − a)²/8` at both ends. -/
def n76_q_rayBox (eB PB dB d2B : CBall) (D : ℤ) (a b : ℤ) (p : ℤ × ℕ) : Bool :=
  match n76_q_gB eB PB dB D a a p.1 p.2, n76_q_gB eB PB dB D b b p.1 p.2,
      n76_q_Mp (n76_q_g2B eB PB dB d2B D a b) with
  | some ga, some gb, some M => decide (0 ≤ a) &&
    decide (8 * S * a * D + 100 * M * (b - a) ^ 2 ≤ 800 * D * D * (ga.re - ga.rad)) &&
      decide (8 * S * b * D + 100 * M * (b - a) ^ 2 ≤ 800 * D * D * (gb.re - gb.rad))
  | _, _, _ => false

/-- The values at `5` and `6`: `g(6) ≥ 0.06`, `g(6) − g(5) ≥ 0.01`. -/
def n76_q_rayTwo (eB PB dB : CBall) (D ρ : ℤ) (N : ℕ) : Bool :=
  match n76_q_gB eB PB dB D (5 * D) (5 * D) ρ N, n76_q_gB eB PB dB D (6 * D) (6 * D) ρ N with
  | some g5, some g6 => decide (6 * S ≤ 100 * (g6.re - g6.rad)) &&
      decide (S ≤ 100 * ((g6.re - g6.rad) - (g5.re + g5.rad)))
  | _, _ => false

lemma n76_q_Mp_spec {o : Option CBall} {M : ℤ} (h : n76_q_Mp o = some M) :
    ∃ y, o = some y ∧ (0 : ℝ) ≤ M ∧ ((y.re + y.rad : ℤ) : ℝ) ≤ M := by
  unfold n76_q_Mp at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y, hy, by exact_mod_cast le_max_left _ _, by exact_mod_cast le_max_right _ _⟩

section sound

variable {e P d : ℂ} {eB PB dB d2B : CBall} (he : Mem e eB) (hP : Mem P PB) (hd : Mem d dB)
  (hd2 : Mem (d ^ 2) d2B) (him : ∀ r : ℝ, 0 ≤ r → (P + r * d).im ≠ 0)
include he hP hd hd2 him

lemma n76_q_rayFirst_sound (hfP : n76_o_fc P = n76_o_v0) {D b ρ : ℤ} {N : ℕ} (hD : 0 < D)
    (h : n76_q_rayFirst eB PB dB d2B D b ρ N = true) (r : ℝ) (h1 : 0 ≤ r)
    (h2 : r ≤ (b : ℝ) / D) : 0.01 * r ≤ n76_q_g e P d r := by
  have hS := S_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold n76_q_rayFirst at h
  split at h
  · next gb Mz hgb hM =>
    obtain ⟨y2, hy2, hM0, hMy⟩ := n76_q_Mp_spec hM
    simp only [decide_eq_true_eq] at h
    set bb : ℝ := (b : ℝ) / D
    set M : ℝ := (Mz : ℝ) / S
    have hM0' : 0 ≤ M := div_nonneg hM0 hS.le
    have hgb' := n76_gp_re_ge (n76_q_mem_gB he hP hd hD le_rfl le_rfl hgb)
    have hg2 : ∀ x ∈ Icc (0 : ℝ) bb, n76_q_g2 e P d x ≤ M := fun x hx ↦ by
      have hx1 : ((0 : ℤ) : ℝ) / D ≤ x := by simp [hx.1]
      have := n76_gp_re_le (n76_q_mem_g2B he hP hd hd2 hD hx1 hx.2 hy2)
      exact this.trans (div_le_div_of_nonneg_right hMy hS.le)
    -- `k = g − 0.01x − Mx²/2` is concave with `k(0) = 0`, `k(b) ≥ 0`
    have hk := QSeries.Analytic.nonneg_of_concave_ends
      (k := fun x ↦ n76_q_g e P d x - 0.01 * x - M * x ^ 2 / 2)
      (k1 := fun x ↦ n76_q_g1 e P d x - 0.01 - M * x)
      (k2 := fun x ↦ n76_q_g2 e P d x - M) (a := 0) (b := bb)
      (fun x hx ↦ by
        have := ((n76_q_hasDerivAt_g (e := e) (him x hx.1)).sub
          ((hasDerivAt_id x).const_mul 0.01)).sub (((hasDerivAt_pow 2 x).const_mul M).div_const 2)
        refine this.congr_deriv ?_; simp; ring)
      (fun x hx ↦ by
        have := ((n76_q_hasDerivAt_g1 (e := e) (him x hx.1)).sub_const 0.01).sub
          ((hasDerivAt_id x).const_mul M)
        refine this.congr_deriv ?_; simp)
      (fun x hx ↦ by have := hg2 x hx; linarith)
      (by simp [n76_q_g, n76_q_F, hfP])
      (by
        have hh : ((2 * S * b * D + 100 * Mz * b * b : ℤ) : ℝ) ≤
            ((200 * D * D * (gb.re - gb.rad) : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at hh hgb'
        have e1 : 0.01 * bb + M * bb ^ 2 / 2 = (2 * S * b * D + 100 * Mz * b * b) /
            (200 * D * D * S) := by simp only [bb, M]; field_simp; ring
        have e2 : ((gb.re : ℝ) - gb.rad) / S = 200 * D * D * (gb.re - gb.rad) /
            (200 * D * D * S) := by field_simp
        have : 0.01 * bb + M * bb ^ 2 / 2 ≤ n76_q_g e P d bb := by
          rw [e1]; refine le_trans ?_ (e2 ▸ hgb')
          exact div_le_div_of_nonneg_right hh (by positivity)
        change 0 ≤ n76_q_g e P d bb - 0.01 * bb - M * bb ^ 2 / 2
        linarith)
      r ⟨h1, h2⟩
    have hk' : 0 ≤ n76_q_g e P d r - 0.01 * r - M * r ^ 2 / 2 := hk
    nlinarith [sq_nonneg r]
  · cases h

lemma n76_q_rayBox_sound {D a b : ℤ} {p : ℤ × ℕ} (hD : 0 < D)
    (h : n76_q_rayBox eB PB dB d2B D a b p = true) (r : ℝ) (h1 : (a : ℝ) / D ≤ r)
    (h2 : r ≤ (b : ℝ) / D) : 0.01 * r ≤ n76_q_g e P d r := by
  have hS := S_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold n76_q_rayBox at h
  split at h
  · next ga gb Mz hga hgb hM =>
    obtain ⟨y2, hy2, hM0, hMy⟩ := n76_q_Mp_spec hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, ka⟩, kb⟩ := h
    set aa : ℝ := (a : ℝ) / D
    set bb : ℝ := (b : ℝ) / D
    set M : ℝ := (Mz : ℝ) / S
    have haa : 0 ≤ aa := div_nonneg (by exact_mod_cast ha) hD'.le
    have hM0' : 0 ≤ M := div_nonneg hM0 hS.le
    have hga' := n76_gp_re_ge (n76_q_mem_gB he hP hd hD le_rfl le_rfl hga)
    have hgb' := n76_gp_re_ge (n76_q_mem_gB he hP hd hD le_rfl le_rfl hgb)
    have hg2 : ∀ x ∈ Icc aa bb, n76_q_g2 e P d x ≤ M := fun x hx ↦ by
      have := n76_gp_re_le (n76_q_mem_g2B he hP hd hd2 hD hx.1 hx.2 hy2)
      exact this.trans (div_le_div_of_nonneg_right hMy hS.le)
    set c0 : ℝ := M * (bb - aa) ^ 2 / 8
    have hend : ∀ x z : ℤ, x = a ∨ x = b → (z = ga.re - ga.rad ∨ z = gb.re - gb.rad) →
        ((8 * S * x * D + 100 * Mz * (b - a) ^ 2 : ℤ) : ℝ) ≤ ((800 * D * D * z : ℤ) : ℝ) →
        0.01 * ((x : ℝ) / D) + c0 ≤ (z : ℝ) / S := by
      intro x z _ _ hh
      push_cast at hh
      have e1 : 0.01 * ((x : ℝ) / D) + c0 = (8 * S * x * D + 100 * Mz * (b - a) ^ 2) /
          (800 * D * D * S) := by simp only [c0, bb, aa, M]; field_simp; ring
      have e2 : (z : ℝ) / S = 800 * D * D * z / (800 * D * D * S) := by field_simp
      rw [e1, e2]; exact div_le_div_of_nonneg_right hh (by positivity)
    have hA := hend a (ga.re - ga.rad) (Or.inl rfl) (Or.inl rfl) (by exact_mod_cast ka)
    have hB := hend b (gb.re - gb.rad) (Or.inr rfl) (Or.inr rfl) (by exact_mod_cast kb)
    push_cast at hga' hgb' hA hB
    have hk := QSeries.Analytic.nonneg_of_concave_ends
      (k := fun x ↦ n76_q_g e P d x - 0.01 * x - c0 + M * (x - aa) * (bb - x) / 2)
      (k1 := fun x ↦ n76_q_g1 e P d x - 0.01 + M * (aa + bb - 2 * x) / 2)
      (k2 := fun x ↦ n76_q_g2 e P d x - M) (a := aa) (b := bb)
      (fun x hx ↦ by
        have hx0 : 0 ≤ x := haa.trans hx.1
        have := (((n76_q_hasDerivAt_g (e := e) (him x hx0)).sub
          ((hasDerivAt_id x).const_mul 0.01)).sub_const c0).add
          (((((hasDerivAt_id x).sub_const aa).mul ((hasDerivAt_id x).const_sub bb)).const_mul
            M).div_const 2)
        refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
        · simp; ring_nf; simp
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]; ring)
      (fun x hx ↦ by
        have hx0 : 0 ≤ x := haa.trans hx.1
        have := ((n76_q_hasDerivAt_g1 (e := e) (him x hx0)).sub_const 0.01).add
          ((((hasDerivAt_id x).const_mul 2).const_sub (aa + bb)).const_mul M |>.div_const 2)
        refine this.congr_deriv ?_; simp; ring)
      (fun x hx ↦ by have := hg2 x hx; linarith)
      (by have : 0.01 * aa + c0 ≤ n76_q_g e P d aa := hA.trans hga'
          linarith [show M * (aa - aa) * (bb - aa) / 2 = 0 by ring])
      (by have : 0.01 * bb + c0 ≤ n76_q_g e P d bb := hB.trans hgb'
          linarith [show M * (bb - aa) * (bb - bb) / 2 = 0 by ring])
      r ⟨h1, h2⟩
    have hk' : 0 ≤ n76_q_g e P d r - 0.01 * r - c0 + M * (r - aa) * (bb - r) / 2 := hk
    have hq : (r - aa) * (bb - r) ≤ (bb - aa) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * r - aa - bb)]
    have : M * (r - aa) * (bb - r) / 2 ≤ c0 := by
      simp only [c0]; nlinarith [mul_le_mul_of_nonneg_left hq hM0']
    linarith
  · cases h

omit hd2 him in
lemma n76_q_rayTwo_sound {D ρ : ℤ} {N : ℕ} (hD : 0 < D) (h : n76_q_rayTwo eB PB dB D ρ N = true) :
    0.06 ≤ n76_q_g e P d 6 ∧ 0.01 ≤ n76_q_g e P d 6 - n76_q_g e P d 5 := by
  have hS := S_pos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold n76_q_rayTwo at h
  split at h
  · next g5 g6 h5 h6 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k1, k2⟩ := h
    have e5 : (((5 * D : ℤ) : ℝ)) / D = 5 := by push_cast; field_simp
    have e6 : (((6 * D : ℤ) : ℝ)) / D = 6 := by push_cast; field_simp
    have m5 := n76_q_mem_gB he hP hd hD le_rfl le_rfl h5
    have m6 := n76_q_mem_gB he hP hd hD le_rfl le_rfl h6
    rw [e5] at m5
    rw [e6] at m6
    have u5 := n76_gp_re_le m5
    have l6 := n76_gp_re_ge m6
    have k1' : ((6 * S : ℤ) : ℝ) ≤ ((100 * (g6.re - g6.rad) : ℤ) : ℝ) := by exact_mod_cast k1
    have k2' : ((S : ℤ) : ℝ) ≤ ((100 * ((g6.re - g6.rad) - (g5.re + g5.rad)) : ℤ) : ℝ) := by
      exact_mod_cast k2
    push_cast at k1' k2' u5 l6
    have a1 : 0.06 ≤ ((g6.re : ℝ) - g6.rad) / S := by rw [le_div_iff₀ hS]; linarith
    have a2 : 0.01 ≤ ((g6.re : ℝ) - g6.rad) / S - ((g5.re : ℝ) + g5.rad) / S := by
      rw [← sub_div, le_div_iff₀ hS]; linarith
    simp only [n76_q_g]
    constructor <;> linarith
  · cases h

end sound

end MockTheta.N76
