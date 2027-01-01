module

public import MockTheta.N71Defs
public import QSeries.Ball.Series
public import QSeries.Ball.RatPoly
import Mathlib.Tactic

/-!
# Lemma P269 (e) of v218: reduction of the inequalities in `σ` to polynomial checks

With `m = (1 + σ²)^{1/2}`, `φ = arctan σ`: `cos φ = 1/m`, `sin φ = σ/m`, so
`Re(e^{−iφ}Ξ) = (Re Ξ + σ·Im Ξ)/m` (`n71_c3_rot_re`), and
`γ(σ)·m = max(0, V(8σ − 1 − σ²)/16) + 0.02m` (`n71_c3_gam_eq`). An inequality
`γ(σ) + c ≤ (a + bσ)/m` with `a ≥ A`, `b ≥ B` (rationals) follows from the positivity on
`[0.4, 8]` of `A + Bσ`, `(A + Bσ)² − k²(1 + σ²)`, `T = A + Bσ − V⁺(8σ − 1 − σ²)/16` and
`T² − k²(1 + σ²)`, `k = c + 0.02`, `V⁺ = 1.01496 ≥ V` (`n71_c3_ok_spec`); these four checks are
`QSeries.Ball.RatPoly.check` (exact rational arithmetic, `decide +kernel`).

* `n71_c3_gam_ge`, `n71_c3_gam_le`: `0.02 ≤ γ(σ) ≤ 0.3331` on `[0.4, 8]`;
* `n71_c3_ok_spec`: the reduction above;
* `n71_c3_reIn`, `n71_c3_imIn`, `n71_c3_cos_of_check`: rational enclosures from balls.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly

/-! ### The rotation and `γ` -/

/-- `Re(e^{−iφ}Ξ) = (Re Ξ + σ·Im Ξ)/m` for `φ = arctan σ`, `m = (1 + σ²)^{1/2}`. -/
lemma n71_c3_rot_re (σ : ℝ) (Ξ : ℂ) :
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re = (Ξ.re + σ * Ξ.im) / √(1 + σ ^ 2) := by
  have e : -((Real.arctan σ : ℝ) : ℂ) * I = ((-Real.arctan σ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
  ring

/-- `γ(σ) = max(0, V(8σ − 1 − σ²)/(16m)) + 0.02`. -/
lemma n71_c3_gam_eq (σ : ℝ) : n71_gam σ =
    max 0 (V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * √(1 + σ ^ 2))) + 0.02 := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)
  rw [n71_gam]
  congr 2
  field_simp
  rw [hs]
  ring

/-- `0.02 ≤ γ(σ)`. -/
theorem n71_c3_gam_ge (σ : ℝ) : 0.02 ≤ n71_gam σ := by
  rw [n71_gam]; linarith [le_max_left (0 : ℝ) (V210.Vcl * σ / (2 * √(1 + σ ^ 2)) -
    V210.Vcl * √(1 + σ ^ 2) / 16)]

/-- `(0.3131²(1 + σ²) − (1.01496(8σ − 1 − σ²)/16)²)` as a list. -/
def n71_c3_Pgam : List ℚ :=
  let a : ℚ := 3131 / 10000 * (3131 / 10000)
  let c : ℚ := 12687 / 200000 * (12687 / 200000)
  [a - c, 16 * c, a - 66 * c, 16 * c, -c]

lemma n71_c3_Pgam_eval (σ : ℝ) : evalR n71_c3_Pgam σ =
    (3131 / 10000 : ℝ) ^ 2 * (1 + σ ^ 2) - (1.01496 * (8 * σ - 1 - σ ^ 2) / 16) ^ 2 := by
  simp only [n71_c3_Pgam, evalR_cons, evalR_nil]; push_cast; ring

/-- `γ(σ) ≤ 0.3331` on `[0.4, 8]` (the maximum is `0.33304` at `σ = 1.834`). -/
theorem n71_c3_gam_le {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) : n71_gam σ ≤ 0.3331 := by
  obtain ⟨h1, h2⟩ := hσ
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)
  have hP := check_spec (cs := n71_c3_Pgam) (l := 2 / 5) (r := 8) (n := 12) (by decide +kernel)
    (x := σ) (by push_cast; linarith) (by push_cast; linarith)
  rw [n71_c3_Pgam_eval] at hP
  rw [n71_c3_gam_eq]
  suffices h : V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * √(1 + σ ^ 2)) ≤ 0.3131 by
    have := max_le (show (0 : ℝ) ≤ 0.3131 by norm_num) h; linarith
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (8 * σ - 1 - σ ^ 2) 0 with hP0 | hP0
  · nlinarith [V210.Vcl_ge]
  · have hV := mul_le_mul_of_nonneg_right V210.Vcl_le' hP0
    have : 1.01496 * (8 * σ - 1 - σ ^ 2) / 16 ≤ 0.3131 * √(1 + σ ^ 2) := by
      by_contra hc; push Not at hc
      have h0 : 0 ≤ 0.3131 * √(1 + σ ^ 2) := by positivity
      have := mul_lt_mul'' hc hc h0 h0
      nlinarith
    linarith

/-! ### The reduction to four polynomial checks -/

/-- `V⁺ = 1.01496`. -/
def n71_c3_vu : ℚ := 12687 / 12500

/-- `(A + Bσ)² − k²(1 + σ²)`. -/
def n71_c3_P1 (A B k : ℚ) : List ℚ := [A * A - k * k, 2 * A * B, B * B - k * k]

/-- `T = A + Bσ − V⁺(8σ − 1 − σ²)/16`. -/
def n71_c3_T (A B : ℚ) : List ℚ := [A + n71_c3_vu / 16, B - n71_c3_vu / 2, n71_c3_vu / 16]

/-- `T² − k²(1 + σ²)`. -/
def n71_c3_P2 (A B k : ℚ) : List ℚ :=
  let t0 := A + n71_c3_vu / 16
  let t1 := B - n71_c3_vu / 2
  let t2 := n71_c3_vu / 16
  [t0 * t0 - k * k, 2 * t0 * t1, t1 * t1 + 2 * t0 * t2 - k * k, 2 * t1 * t2, t2 * t2]

/-- The four checks on `[0.4, 8]` with at most `n` bisections. -/
def n71_c3_ok (A B k : ℚ) (n : ℕ) : Bool :=
  decide (0 ≤ k) && check [A, B] (2 / 5) 8 n && check (n71_c3_P1 A B k) (2 / 5) 8 n &&
    check (n71_c3_T A B) (2 / 5) 8 n && check (n71_c3_P2 A B k) (2 / 5) 8 n

/-- **The reduction**: if the checks succeed, then `γ(σ) + (k − 0.02) ≤ (a + bσ)/m` for
`σ ∈ [0.4, 8]`, `a ≥ A`, `b ≥ B`. -/
theorem n71_c3_ok_spec {A B k : ℚ} {n : ℕ} (h : n71_c3_ok A B k n = true) {σ : ℝ}
    (hσ : σ ∈ Icc (0.4 : ℝ) 8) {a b : ℝ} (ha : (A : ℝ) ≤ a) (hb : (B : ℝ) ≤ b) :
    n71_gam σ + ((k : ℝ) - 0.02) ≤ (a + b * σ) / √(1 + σ ^ 2) := by
  simp only [n71_c3_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, h0⟩, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨hl, hr⟩ := hσ
  have hl' : ((2 / 5 : ℚ) : ℝ) ≤ σ := by push_cast; linarith
  have hr' : σ ≤ ((8 : ℚ) : ℝ) := by push_cast; linarith
  have e0 := check_spec h0 hl' hr'
  have e1 := check_spec h1 hl' hr'
  have e2 := check_spec h2 hl' hr'
  have e3 := check_spec h3 hl' hr'
  simp only [n71_c3_P1, n71_c3_T, n71_c3_P2, n71_c3_vu, evalR_cons, evalR_nil] at e0 e1 e2 e3
  push_cast at e0 e1 e2 e3 hk
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)
  set m := √(1 + σ ^ 2)
  have hS : (A : ℝ) + B * σ ≤ a + b * σ := by
    have := mul_le_mul_of_nonneg_right hb (by linarith : (0 : ℝ) ≤ σ); linarith
  -- `k·m < A + Bσ` and `k·m < T`
  have hk1 : (k : ℝ) * m < A + B * σ := by
    by_contra hc; push Not at hc
    have h0' : 0 ≤ (A : ℝ) + B * σ := by linarith
    have := mul_le_mul hc hc h0' (by positivity)
    nlinarith
  have hk2 : (k : ℝ) * m < A + B * σ - 1.01496 * (8 * σ - 1 - σ ^ 2) / 16 := by
    by_contra hc; push Not at hc
    have h0' : 0 ≤ (A : ℝ) + B * σ - 1.01496 * (8 * σ - 1 - σ ^ 2) / 16 := by
      norm_num at e2 ⊢; nlinarith
    have := mul_le_mul hc hc h0' (by positivity)
    norm_num at e3 this; nlinarith
  rw [n71_c3_gam_eq, le_div_iff₀ hm]
  rcases le_total (V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * m)) 0 with hW | hW
  · rw [max_eq_left hW]; nlinarith
  · rw [max_eq_right hW]
    have hP : 0 ≤ 8 * σ - 1 - σ ^ 2 := by
      by_contra hc; push Not at hc
      have : V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * m) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [V210.Vcl_ge]) hc)
          (by positivity)
      linarith
    have hV := mul_le_mul_of_nonneg_right V210.Vcl_le' hP
    have e : (V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * m) + 0.02 + (k - 0.02)) * m =
        V210.Vcl * (8 * σ - 1 - σ ^ 2) / 16 + k * m := by
      field_simp; ring
    rw [e]; linarith

/-! ### Rational enclosures from balls -/

/-- `pl/ql ≤ Re w ≤ ph/qh` for every `w` of the ball. -/
def n71_c3_reIn (o : Option CBall) (pl ql ph qh : ℤ) : Bool :=
  o.elim false fun y ↦
    decide (pl * S ≤ ql * (y.re - y.rad)) && decide (qh * (y.re + y.rad) ≤ ph * S)

/-- `pl/ql ≤ Im w ≤ ph/qh` for every `w` of the ball. -/
def n71_c3_imIn (o : Option CBall) (pl ql ph qh : ℤ) : Bool :=
  n71_c3_reIn (o.map fun y ↦ ⟨y.im, -y.re, y.rad⟩) pl ql ph qh

lemma n71_c3_reIn_spec {w : ℂ} {y : CBall} (hw : Mem w y) {pl ql ph qh : ℤ} (hql : 0 < ql)
    (hqh : 0 < qh) (h : n71_c3_reIn (some y) pl ql ph qh = true) :
    (pl : ℝ) / ql ≤ w.re ∧ w.re ≤ (ph : ℝ) / qh := by
  simp only [n71_c3_reIn, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at h
  have hre : |w.re - (y.re : ℝ) / S| ≤ (y.rad : ℝ) / S := by
    have := Complex.abs_re_le_norm (w - y.c)
    simp only [Complex.sub_re] at this
    exact this.trans hw
  have hS := S_pos
  have h1 : (pl : ℝ) * S ≤ ql * (y.re - y.rad) := by exact_mod_cast h.1
  have h2 : (qh : ℝ) * (y.re + y.rad) ≤ ph * S := by exact_mod_cast h.2
  have hql' : (0 : ℝ) < ql := by exact_mod_cast hql
  have hqh' : (0 : ℝ) < qh := by exact_mod_cast hqh
  rw [abs_le] at hre
  have e3 : ((y.re : ℝ) - y.rad) / S ≤ w.re := by rw [sub_div]; linarith
  have e4 : w.re ≤ ((y.re : ℝ) + y.rad) / S := by rw [add_div]; linarith
  constructor
  · rw [div_le_iff₀ hql']
    have : (pl : ℝ) ≤ ql * ((y.re - y.rad) / S) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; linarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hql'.le]
  · rw [le_div_iff₀ hqh']
    have : (qh : ℝ) * ((y.re + y.rad) / S) ≤ ph := by
      rw [mul_div_assoc', div_le_iff₀ hS]; linarith
    nlinarith [mul_le_mul_of_nonneg_left e4 hqh'.le]

lemma n71_c3_imIn_spec {w : ℂ} {y : CBall} (hw : Mem w y) {pl ql ph qh : ℤ} (hql : 0 < ql)
    (hqh : 0 < qh) (h : n71_c3_imIn (some y) pl ql ph qh = true) :
    (pl : ℝ) / ql ≤ w.im ∧ w.im ≤ (ph : ℝ) / qh := by
  have hw' : Mem (-I * w) ⟨y.im, -y.re, y.rad⟩ := by
    unfold Mem at hw ⊢
    have e : -I * w - (⟨y.im, -y.re, y.rad⟩ : CBall).c = -I * (w - y.c) := by
      apply Complex.ext <;> simp [CBall.c]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hw
  have := n71_c3_reIn_spec hw' hql hqh h
  simpa using this

/-- `cos(πr)` from a ball check of `e^{iπr}`, `r = n/d`. -/
lemma n71_c3_cos_of_check {n d pl ql ph qh : ℤ} (hd : 0 < d) (hql : 0 < ql) (hqh : 0 < qh)
    (h : n71_c3_reIn (expB8 (mulI (mul piB (ofRat n d)))) pl ql ph qh = true) :
    (pl : ℝ) / ql ≤ Real.cos (π * (n / d)) ∧ Real.cos (π * (n / d)) ≤ (ph : ℝ) / qh := by
  have hm : Mem (I * (π * ((n : ℂ) / d))) (mulI (mul piB (ofRat n d))) :=
    mem_mulI (mem_mul mem_pi (mem_ofRat n hd))
  cases he : expB8 (mulI (mul piB (ofRat n d))) with
  | none => rw [he] at h; cases h
  | some y =>
    rw [he] at h
    have := n71_c3_reIn_spec (mem_expB8 hm he) hql hqh h
    have e : I * (π * ((n : ℂ) / d)) = ((π * (n / d) : ℝ) : ℂ) * I := by push_cast; ring
    rwa [e, Complex.exp_ofReal_mul_I_re] at this

end MockTheta.N71
