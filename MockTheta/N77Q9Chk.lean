module

public import MockTheta.N77Q9Eng
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic

/-!
# v280 Lemma P387: the ball checker of one box

A block (`n77_q9_Blk`) fixes `A`, `B` (balls), `k_A, k_B ∈ {0, 1}`, `2q`, `σ = ±1`, `a`, `κ` and
the offset; a box is `ε ∈ [πn₀/D_ε, πn₁/D_ε]`, `p ∈ [p₀/D_p, p₁/D_p]` (`D_ε = 360·2¹²`,
`D_p = 2¹⁶`). The check `n77_q9_leaf` evaluates at the centre `e^{iε_c}`, `W₀`, `e^{σW₀}`,
`Li₂(−e^{σW₀})` (series, `N` terms and tail; needs `|e^{σW₀}| ≤ 1`), `log(1 + e^{σW₀})` (about
the candidate `l`), `K(W₀)`, `K₁(W₀)`, the value and the gradient of `f`, the disc data of
`n77_q9_Disc` and the bounds of `n77_q9_box`, and checks that the bound is negative.
Soundness: `n77_q9_leaf_sound` (`f < 0` on the box).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 QSeries.Ball QSeries.Ball.CBall

/-- The denominator of `ε/π`: `360·2¹²`. -/
def n77_q9_De : ℤ := 1474560

/-- `S/(2D_p) = 2⁴⁷` (`D_p = 2¹⁶`). -/
def n77_q9_Sp : ℤ := 140737488355328

/-- `S/D_p = 2⁴⁸`. -/
def n77_q9_So : ℤ := 281474976710656

/-- `D_p = 2¹⁶`. -/
def n77_q9_Dp : ℤ := 65536

/-- The data of a block. -/
structure n77_q9_Blk where
  A : CBall
  B : CBall
  ka : Bool
  kb : Bool
  tq : ℤ
  sg : Bool
  apn : ℤ
  apd : ℤ
  kn : ℤ
  kd : ℤ
  off : ℤ

/-- The point ball at `(x.re + x.rad)/S`. -/
def n77_q9_up (x : CBall) : CBall := ptB (x.re + x.rad) 0

/-- The point ball at an upper bound of the norm. -/
def n77_q9_nup (x : CBall) : CBall := ptB (normHi x + x.rad) 0

/-- The point ball at an upper bound of `|Re|`. -/
def n77_q9_aup (x : CBall) : CBall := ptB (nab x.re + x.rad) 0

/-- `e^{ikε}` for `k ∈ {0, 1}`. -/
def n77_q9_bit (b : Bool) (x : CBall) : CBall := if b then x else one

/-- `k·e^{ikε}` for `k ∈ {0, 1}`. -/
def n77_q9_bz (b : Bool) (x : CBall) : CBall := if b then x else zero

/-- `σ·x`. -/
def n77_q9_sgn (b : Bool) (x : CBall) : CBall := if b then x else neg x

/-- `k ∈ {0, 1}` as a ball. -/
def n77_q9_kB (b : Bool) : CBall := if b then one else zero

/-- `2πia`. -/
def n77_q9_tpia (bl : n77_q9_Blk) : CBall := mulI (mul (add piB piB) (ofRat bl.apn bl.apd))

/-- The ball of `K(W₀)`. -/
def n77_q9_K0B (bl : n77_q9_Blk) (W0 Li : CBall) : CBall :=
  add (add (neg (divInt (mul (ptB (bl.tq * S) 0) (mul W0 W0)) 2))
    (n77_q9_sgn bl.sg (add Li (divInt (mul piB piB) 12)))) (neg (mul (n77_q9_tpia bl) W0))

/-- The ball of `K₁(W₀)`. -/
def n77_q9_K1B (bl : n77_q9_Blk) (W0 L0 : CBall) : CBall :=
  add (add (neg (mul (ptB (bl.tq * S) 0) W0)) (neg L0)) (neg (n77_q9_tpia bl))

/-- The final part of the check. -/
def n77_q9_fin (bl : n77_q9_Blk) (n0 n1 p0 p1 : ℤ) (eC W0 Z0 Li L0 : CBall) : Bool :=
  let eM := conjB eC
  let U0 := mulI eM
  let pc := ptB ((p0 + p1) * n77_q9_Sp) 0
  let K0 := n77_q9_K0B bl W0 Li
  let K1 := n77_q9_K1B bl W0 L0
  let F0 := add (mul U0 K0) (mul (ofRat bl.kn bl.kd) (add pc (ptB (bl.off * n77_q9_So) 0)))
  let GE := add (mul eM K0) (mul (mul U0 K1) (mulI (add (mul pc (mul bl.A (n77_q9_bz bl.ka eC)))
    (mul bl.B (n77_q9_bz bl.kb eC)))))
  let GP := add (mul (mul (mul U0 K1) bl.A) (n77_q9_bit bl.ka eC)) (ofRat bl.kn bl.kd)
  let he := n77_q9_up (divInt (mul piB (ptB ((n1 - n0) * S) 0)) (2 * n77_q9_De))
  let hp := ptB ((p1 - p0) * n77_q9_Sp) 0
  let nA := n77_q9_nup bl.A
  let nB := n77_q9_nup bl.B
  let kA := n77_q9_kB bl.ka
  let kB := n77_q9_kB bl.kb
  let W1 := n77_q9_up (add (add (mul nA hp) (mul (mul (mul (add pc hp) nA) kA) he))
    (mul (mul nB kB) he))
  let E := n77_q9_up (add W1 (mul W1 W1))
  let nZ := n77_q9_nup Z0
  let R := n77_q9_up (mul nZ E)
  let C := add one Z0
  let mI := normLo C - C.rad - R.re
  match invB (ptB mI 0) with
  | none => false
  | some mi =>
    let K1b := n77_q9_up (add (add (add (mul (ptB (bl.tq * S) 0) (add (n77_q9_nup W0) W1))
      (n77_q9_nup L0)) (mul (mul nZ E) mi)) (mul (add piB piB) (ofRat (nab bl.apn) bl.apd)))
    let K2b := n77_q9_up (add (ptB (bl.tq * S) 0) (mul (mul nZ (add one E)) mi))
    let Kb := n77_q9_up (add (n77_q9_nup K0) (mul W1 K1b))
    let W2 := n77_q9_up (add (add (mul (mul (mul (add hp hp) nA) kA) he)
      (mul (mul (mul (add pc hp) nA) kA) (mul he he))) (mul (mul nB kB) (mul he he)))
    let M := add (add (add (mul (mul he he) Kb) (mul (mul (add he he) K1b) W1))
      (mul K2b (mul W1 W1))) (mul K1b W2)
    let T := add (add (add (n77_q9_up F0) (mul (n77_q9_aup GE) he)) (mul (n77_q9_aup GP) hp))
      (divInt M 2)
    decide (W1.re ≤ S ∧ (C.rad + R.re < C.re ∨ C.rad + R.re < nab C.im) ∧ 0 < mI ∧
      T.re + T.rad < 0)

/-- `Li₂` on a ball: `N = 2N′` the series with the geometric tail (`li2Bauto`), `N = 2N′ + 1` the
series with the tail of summation by parts (`li2AbelB`), `N′` terms. -/
def n77_q9_li2 (x : CBall) (N : ℕ) : Option CBall :=
  if N % 2 = 1 then li2AbelB x (N / 2) else li2Bauto x (N / 2)

/-- The check of one box (see the module docstring). -/
def n77_q9_leaf (bl : n77_q9_Blk) (n0 n1 p0 p1 : ℤ) (N : ℕ) (l : ℤ × ℤ) : Bool :=
  decide (n0 ≤ n1 ∧ 0 ≤ p0 ∧ p0 ≤ p1) &&
  match expA (mulI (divInt (mul piB (ptB ((n0 + n1) * S) 0)) (2 * n77_q9_De))) with
  | none => false
  | some eC =>
    match expA (n77_q9_sgn bl.sg (add (mul (mul (ptB ((p0 + p1) * n77_q9_Sp) 0) bl.A)
        (n77_q9_bit bl.ka eC)) (mul bl.B (n77_q9_bit bl.kb eC)))) with
    | none => false
    | some Z0 =>
      inDisc (neg Z0) &&
      match n77_q9_li2 (neg Z0) N, logB (add one Z0) l with
      | some Li, some L0 => n77_q9_fin bl n0 n1 p0 p1 eC (add (mul (mul (ptB ((p0 + p1) *
          n77_q9_Sp) 0) bl.A) (n77_q9_bit bl.ka eC)) (mul bl.B (n77_q9_bit bl.kb eC))) Z0 Li L0
      | _, _ => false

/-! ### Small lemmas on balls -/

lemma n77_q9_ptc (v : ℤ) : (ptB v 0).c = (((v : ℝ) / S : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [ptB, c]

lemma n77_q9_mem_pt (v : ℤ) : Mem (((v : ℝ) / S : ℝ) : ℂ) (ptB v 0) := by
  rw [← n77_q9_ptc]; exact mem_ptB v 0

lemma n77_q9_mem_ptS (v : ℤ) : Mem ((v : ℝ) : ℂ) (ptB (v * S) 0) := by
  have h := n77_q9_mem_pt (v * S)
  have hS := S_pos
  have : ((v * S : ℤ) : ℝ) / S = v := by push_cast; field_simp
  rwa [this] at h

lemma n77_q9_le_up {x : ℝ} {X : CBall} (h : Mem (x : ℂ) X) : x ≤ ((X.re + X.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  simp only [sub_re, ofReal_re, c] at h1
  push_cast
  rw [add_div]
  linarith [(abs_le.1 h1).2]

lemma n77_q9_norm_le_nup {z : ℂ} {X : CBall} (h : Mem z X) :
    ‖z‖ ≤ ((normHi X + X.rad : ℤ) : ℝ) / S := by
  have h1 := norm_c_le_normHi X
  have := norm_le_insert' z X.c
  unfold Mem at h
  push_cast; rw [add_div]; linarith

lemma n77_q9_abs_re_le_aup {z : ℂ} {X : CBall} (h : Mem z X) :
    |z.re| ≤ ((nab X.re + X.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  simp only [sub_re, c] at h1
  push_cast [nab_cast]
  rw [add_div]
  have : |z.re| ≤ |(X.re : ℝ) / S| + (X.rad : ℝ) / S := by
    have := abs_sub_abs_le_abs_sub z.re ((X.re : ℝ) / S); linarith
  rwa [abs_div, abs_of_pos hS] at this

lemma n77_q9_re_le_up {z : ℂ} {X : CBall} (h : Mem z X) : z.re ≤ ((X.re + X.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  simp only [sub_re, c] at h1
  push_cast; rw [add_div]
  linarith [(abs_le.1 h1).2]

lemma n77_q9_slit_of_mem {ζ : ℂ} {X : CBall} (h : Mem ζ X)
    (hc : X.rad < X.re ∨ X.rad < nab X.im) : ζ ∈ slitPlane := by
  have hS := S_pos
  unfold Mem at h
  rcases hc with hc | hc
  · left
    have h1 := (Complex.abs_re_le_norm _).trans h
    simp only [sub_re, c] at h1
    have : (X.rad : ℝ) < X.re := by exact_mod_cast hc
    have := (abs_le.1 h1).1
    have e : (X.rad : ℝ) / S < (X.re : ℝ) / S := div_lt_div_of_pos_right ‹_› hS
    linarith
  · right
    intro h0
    have h1 := (Complex.abs_im_le_norm _).trans h
    simp only [sub_im, c, h0, zero_sub, abs_neg] at h1
    have : (X.rad : ℝ) < |(X.im : ℝ)| := by rw [← nab_cast]; exact_mod_cast hc
    rw [abs_div, abs_of_pos hS] at h1
    have e : (X.rad : ℝ) / S < |(X.im : ℝ)| / S := div_lt_div_of_pos_right this hS
    linarith

lemma n77_q9_mem_bit {b : Bool} {x : ℝ} {X : CBall} (h : Mem (cexp (I * x)) X) :
    Mem (cexp (((if b then 1 else 0 : ℝ) : ℂ) * (x : ℂ) * I)) (n77_q9_bit b X) := by
  cases b
  · simp only [n77_q9_bit, Bool.false_eq_true, ↓reduceIte, ofReal_zero, zero_mul,
      Complex.exp_zero]
    exact mem_one
  · simp only [n77_q9_bit, ↓reduceIte, ofReal_one, one_mul]
    rwa [mul_comm]

lemma n77_q9_mem_bz {b : Bool} {x : ℝ} {X : CBall} (h : Mem (cexp (I * x)) X) :
    Mem (((if b then 1 else 0 : ℝ) : ℂ) * cexp (((if b then 1 else 0 : ℝ) : ℂ) * (x : ℂ) * I))
      (n77_q9_bz b X) := by
  cases b
  · simp only [n77_q9_bz, Bool.false_eq_true, ↓reduceIte, ofReal_zero, zero_mul]
    exact mem_zero
  · simp only [n77_q9_bz, ↓reduceIte, ofReal_one, one_mul]
    rwa [mul_comm]

lemma n77_q9_mem_kB (b : Bool) : Mem (((if b then 1 else 0 : ℝ) : ℝ) : ℂ) (n77_q9_kB b) := by
  cases b
  · simpa [n77_q9_kB] using mem_zero
  · simpa [n77_q9_kB] using mem_one

lemma n77_q9_mem_sgn {b : Bool} {z : ℂ} {X : CBall} (h : Mem z X) :
    Mem (((if b then 1 else -1 : ℝ) : ℂ) * z) (n77_q9_sgn b X) := by
  cases b
  · simpa [n77_q9_sgn] using mem_neg h
  · simpa [n77_q9_sgn] using h

lemma n77_q9_conj_exp (x : ℝ) : (starRingEnd ℂ) (cexp (I * x)) = cexp (-((x : ℂ) * I)) := by
  rw [← Complex.exp_conj]; congr 1; simp [mul_comm]

lemma n77_q9_mem_li2 {z : ℂ} {x y : CBall} (hz : Mem z x) (hz1 : ‖z‖ ≤ 1) {N : ℕ}
    (h : n77_q9_li2 x N = some y) : Mem (QSeries.Analytic.li2 z) y := by
  unfold n77_q9_li2 at h
  split_ifs at h
  · exact (mem_li2AbelB hz hz1 h).1
  · exact mem_li2B hz hz1 h

lemma n77_q9_kR_abs (b : Bool) : |(if b then 1 else 0 : ℝ)| = (if b then 1 else 0 : ℝ) := by
  cases b <;> simp

lemma n77_q9_kR_sq (b : Bool) : (if b then 1 else 0 : ℝ) ^ 2 = (if b then 1 else 0 : ℝ) := by
  cases b <;> simp

lemma n77_q9_kR_nonneg (b : Bool) : 0 ≤ (if b then 1 else 0 : ℝ) := by
  cases b <;> simp

lemma n77_q9_sR_sq (b : Bool) : (if b then 1 else -1 : ℝ) ^ 2 = 1 := by
  cases b <;> simp

lemma n77_q9_mem_eq {z w : ℂ} {X : CBall} (h : Mem w X) (e : z = w) : Mem z X := e ▸ h

/-- The value of a point ball `ptB v 0`. -/
def n77_q9_v (v : ℤ) : ℝ := (v : ℝ) / S

lemma n77_q9_v_up {x : ℝ} {X : CBall} (h : Mem (x : ℂ) X) : x ≤ n77_q9_v (X.re + X.rad) :=
  n77_q9_le_up h

lemma n77_q9_mem_v (v : ℤ) : Mem ((n77_q9_v v : ℝ) : ℂ) (ptB v 0) := n77_q9_mem_pt v

lemma n77_q9_nup_le {z : ℂ} {X : CBall} (h : Mem z X) : ‖z‖ ≤ n77_q9_v (normHi X + X.rad) :=
  n77_q9_norm_le_nup h

lemma n77_q9_aup_le {z : ℂ} {X : CBall} (h : Mem z X) : |z.re| ≤ n77_q9_v (nab X.re + X.rad) :=
  n77_q9_abs_re_le_aup h

lemma n77_q9_reup_le {z : ℂ} {X : CBall} (h : Mem z X) : z.re ≤ n77_q9_v (X.re + X.rad) :=
  n77_q9_re_le_up h

lemma n77_q9_neg_of_mem {x : ℝ} {X : CBall} (h : Mem (x : ℂ) X) (hX : X.re + X.rad < 0) :
    x < 0 := by
  have := n77_q9_le_up h
  have hS := S_pos
  have : ((X.re + X.rad : ℤ) : ℝ) < 0 := by exact_mod_cast hX
  have : ((X.re + X.rad : ℤ) : ℝ) / S < 0 := div_neg_of_neg_of_pos this hS
  linarith

set_option maxHeartbeats 2000000 in
-- the proof elaborates many ball expressions
/-- **Soundness of the box check**: `f < 0` on the box. -/
theorem n77_q9_leaf_sound {bl : n77_q9_Blk} {Av Bv : ℂ} (hA : Mem Av bl.A) (hB : Mem Bv bl.B)
    (htq : 0 < bl.tq) (hapd : 0 < bl.apd) (hkd : 0 < bl.kd)
    {n0 n1 p0 p1 : ℤ} {N : ℕ} {l : ℤ × ℤ} (h : n77_q9_leaf bl n0 n1 p0 p1 N l = true)
    {ε p : ℝ} (hε1 : π * n0 / n77_q9_De ≤ ε) (hε2 : ε ≤ π * n1 / n77_q9_De)
    (hp1 : (p0 : ℝ) / n77_q9_Dp ≤ p) (hp2 : p ≤ (p1 : ℝ) / n77_q9_Dp) :
    n77_q9_f (bl.tq / 2) (if bl.sg then 1 else -1) (bl.apn / bl.apd) (bl.kn / bl.kd)
      (bl.off / n77_q9_Dp) Av Bv (if bl.ka then 1 else 0) (if bl.kb then 1 else 0) ε p < 0 := by
  have hS := S_pos
  have hpi := Real.pi_pos
  have hDe : (0 : ℝ) < n77_q9_De := by norm_num [n77_q9_De]
  have hDp : (0 : ℝ) < n77_q9_Dp := by norm_num [n77_q9_Dp]
  unfold n77_q9_leaf at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn01, hp00, hp01⟩, h⟩ := h
  set q : ℝ := bl.tq / 2
  set σ : ℝ := if bl.sg then 1 else -1
  set a : ℝ := bl.apn / bl.apd
  set κ : ℝ := bl.kn / bl.kd
  set off : ℝ := bl.off / n77_q9_Dp
  set kA : ℝ := if bl.ka then 1 else 0
  set kB : ℝ := if bl.kb then 1 else 0
  set ec : ℝ := π * ((n0 + n1 : ℤ) : ℝ) / ((2 * n77_q9_De : ℤ) : ℝ)
  set pc : ℝ := ((p0 + p1 : ℤ) : ℝ) / ((2 * n77_q9_Dp : ℤ) : ℝ)
  have hecB : Mem (ec : ℂ) (divInt (mul piB (ptB ((n0 + n1) * S) 0)) (2 * n77_q9_De)) := by
    have := mem_divInt (mem_mul mem_pi (n77_q9_mem_ptS (n0 + n1))) (d := 2 * n77_q9_De)
      (by norm_num [n77_q9_De])
    refine n77_q9_mem_eq this ?_
    simp only [ec]; push_cast; ring
  have hpcB : Mem (pc : ℂ) (ptB ((p0 + p1) * n77_q9_Sp) 0) := by
    have := n77_q9_mem_pt ((p0 + p1) * n77_q9_Sp)
    convert this using 2
    simp only [pc, n77_q9_Sp, n77_q9_Dp, S]; push_cast; ring
  split at h
  · simp at h
  rename_i eC hC
  have heC : Mem (cexp (I * ec)) eC := mem_expA (mem_mulI hecB) hC
  set W0 := n77_q9_Wf Av Bv kA kB ec pc
  have hW : Mem W0 (add (mul (mul (ptB ((p0 + p1) * n77_q9_Sp) 0) bl.A) (n77_q9_bit bl.ka eC))
      (mul bl.B (n77_q9_bit bl.kb eC))) :=
    mem_add (mem_mul (mem_mul hpcB hA) (n77_q9_mem_bit heC)) (mem_mul hB (n77_q9_mem_bit heC))
  split at h
  · simp at h
  rename_i Z0 hZ0
  set Z0v := cexp ((σ : ℂ) * W0)
  have hZ : Mem Z0v Z0 := mem_expA (n77_q9_mem_sgn hW) hZ0
  rw [Bool.and_eq_true] at h
  obtain ⟨hdisc, h⟩ := h
  have hZ1 : ‖-Z0v‖ ≤ 1 := norm_le_one_of_inDisc (mem_neg hZ) hdisc
  split at h
  swap
  · simp at h
  rename_i Li L0 hLi hL0
  have hLiM := n77_q9_mem_li2 (mem_neg hZ) hZ1 hLi
  obtain ⟨hL0M, hC0⟩ := mem_logB (mem_add mem_one hZ) hL0
  have hLi2c : Li2c (-Z0v) = QSeries.Analytic.li2 (-Z0v) := by
    refine Li2c_eq_Li2 hZ1 ?_
    intro h1; apply hC0; rw [neg_eq_iff_eq_neg] at h1; rw [h1]; ring
  -- the centre balls
  have heM : Mem (cexp (-((ec : ℂ) * I))) (conjB eC) := by
    have := mem_conj heC; rwa [n77_q9_conj_exp] at this
  have hU0 : Mem (I * cexp (-((ec : ℂ) * I))) (mulI (conjB eC)) := mem_mulI heM
  have htpia : Mem (2 * π * I * a) (n77_q9_tpia bl) := by
    have := mem_mulI (mem_mul (mem_add mem_pi mem_pi) (mem_ofRat bl.apn hapd))
    refine n77_q9_mem_eq this ?_
    simp only [a]; push_cast; ring
  have hK0 : Mem (n77_q9_K q σ a W0) (n77_q9_K0B bl (add (mul (mul (ptB ((p0 + p1) * n77_q9_Sp)
      0) bl.A) (n77_q9_bit bl.ka eC)) (mul bl.B (n77_q9_bit bl.kb eC))) Li) := by
    have := mem_add (mem_add (mem_neg (mem_divInt (mem_mul (n77_q9_mem_ptS bl.tq)
      (mem_mul hW hW)) (d := 2) (by norm_num))) (n77_q9_mem_sgn (b := bl.sg)
      (mem_add hLiM (mem_divInt (mem_mul mem_pi mem_pi) (d := 12) (by norm_num)))))
      (mem_neg (mem_mul htpia hW))
    refine n77_q9_mem_eq this ?_
    unfold n77_q9_K
    rw [hLi2c]
    simp only [q, Z0v]
    push_cast
    ring
  have hK1 : Mem (n77_q9_K1 q σ a W0) (n77_q9_K1B bl (add (mul (mul (ptB ((p0 + p1) * n77_q9_Sp)
      0) bl.A) (n77_q9_bit bl.ka eC)) (mul bl.B (n77_q9_bit bl.kb eC))) L0) := by
    have := mem_add (mem_add (mem_neg (mem_mul (n77_q9_mem_ptS bl.tq) hW)) (mem_neg hL0M))
      (mem_neg htpia)
    refine n77_q9_mem_eq this ?_
    unfold n77_q9_K1
    simp only [q, Z0v]
    push_cast
    ring
  -- the final part
  set Wb := add (mul (mul (ptB ((p0 + p1) * n77_q9_Sp) 0) bl.A) (n77_q9_bit bl.ka eC))
    (mul bl.B (n77_q9_bit bl.kb eC))
  unfold n77_q9_fin at h
  dsimp only at h
  split at h
  · simp at h
  rename_i mi hmi
  rw [decide_eq_true_eq] at h
  obtain ⟨hW1S, hsl, hm0, hT⟩ := h
  -- real values of the balls
  set heE : ℝ := π * ((n1 - n0 : ℤ) : ℝ) / ((2 * n77_q9_De : ℤ) : ℝ)
  set heB := divInt (mul piB (ptB ((n1 - n0) * S) 0)) (2 * n77_q9_De)
  have hheB : Mem (heE : ℂ) heB := by
    have := mem_divInt (mem_mul mem_pi (n77_q9_mem_ptS (n1 - n0))) (d := 2 * n77_q9_De)
      (by norm_num [n77_q9_De])
    refine n77_q9_mem_eq this ?_
    simp only [heE]; push_cast; ring
  set heU := n77_q9_v (heB.re + heB.rad)
  have hheU : heE ≤ heU := n77_q9_v_up hheB
  have hheE0 : 0 ≤ heE := by
    simp only [heE]
    have : (0 : ℝ) ≤ ((n1 - n0 : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hn01
    exact div_nonneg (mul_nonneg hpi.le this) (by norm_num [n77_q9_De])
  set hpv := n77_q9_v ((p1 - p0) * n77_q9_Sp)
  have hhp : hpv = ((p1 - p0 : ℤ) : ℝ) / ((2 * n77_q9_Dp : ℤ) : ℝ) := by
    simp only [hpv, n77_q9_v, n77_q9_Sp, n77_q9_Dp, S]; push_cast; ring
  have hhp0 : 0 ≤ hpv := by
    rw [hhp]
    have : (0 : ℝ) ≤ ((p1 - p0 : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hp01
    exact div_nonneg this (by norm_num [n77_q9_Dp])
  have hpc0 : 0 ≤ pc := by
    simp only [pc]
    have : (0 : ℝ) ≤ ((p0 + p1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ p0 + p1)
    exact div_nonneg this (by norm_num [n77_q9_Dp])
  have hεc : |ε - ec| ≤ heU := by
    refine le_trans ?_ hheU
    rw [abs_le]
    simp only [ec, heE]
    push_cast
    constructor
    · have : π * n0 / n77_q9_De = π * ((n0 : ℝ) + n1) / (2 * n77_q9_De) -
          π * ((n1 : ℝ) - n0) / (2 * n77_q9_De) := by field_simp; ring
      linarith
    · have : π * n1 / n77_q9_De = π * ((n0 : ℝ) + n1) / (2 * n77_q9_De) +
          π * ((n1 : ℝ) - n0) / (2 * n77_q9_De) := by field_simp; ring
      linarith
  have hpcc : |p - pc| ≤ hpv := by
    rw [hhp, abs_le]
    simp only [pc]
    push_cast
    constructor
    · have : (p0 : ℝ) / n77_q9_Dp = ((p0 : ℝ) + p1) / (2 * n77_q9_Dp) -
          ((p1 : ℝ) - p0) / (2 * n77_q9_Dp) := by field_simp; ring
      linarith
    · have : (p1 : ℝ) / n77_q9_Dp = ((p0 : ℝ) + p1) / (2 * n77_q9_Dp) +
          ((p1 : ℝ) - p0) / (2 * n77_q9_Dp) := by field_simp; ring
      linarith
  set nAv := n77_q9_v (normHi bl.A + bl.A.rad)
  set nBv := n77_q9_v (normHi bl.B + bl.B.rad)
  have hnA : ‖Av‖ ≤ nAv := n77_q9_nup_le hA
  have hnB : ‖Bv‖ ≤ nBv := n77_q9_nup_le hB
  have hkA := n77_q9_kR_nonneg bl.ka
  have hkB := n77_q9_kR_nonneg bl.kb
  have mkA := n77_q9_mem_kB bl.ka
  have mkB := n77_q9_mem_kB bl.kb
  have mhe : Mem (heU : ℂ) (n77_q9_up heB) := n77_q9_mem_v _
  have mhp : Mem (hpv : ℂ) (ptB ((p1 - p0) * n77_q9_Sp) 0) := n77_q9_mem_v _
  have mnA : Mem (nAv : ℂ) (n77_q9_nup bl.A) := n77_q9_mem_v _
  have mnB : Mem (nBv : ℂ) (n77_q9_nup bl.B) := n77_q9_mem_v _
  -- `W₁`
  set W1in := add (add (mul (n77_q9_nup bl.A) (ptB ((p1 - p0) * n77_q9_Sp) 0))
    (mul (mul (mul (add (ptB ((p0 + p1) * n77_q9_Sp) 0) (ptB ((p1 - p0) * n77_q9_Sp) 0))
      (n77_q9_nup bl.A)) (n77_q9_kB bl.ka)) (n77_q9_up heB)))
    (mul (mul (n77_q9_nup bl.B) (n77_q9_kB bl.kb)) (n77_q9_up heB))
  set W1v := n77_q9_v (W1in.re + W1in.rad)
  have hX1 : nAv * hpv + (pc + hpv) * nAv * kA * heU + nBv * kB * heU ≤ W1v := by
    refine n77_q9_v_up (n77_q9_mem_eq (mem_add (mem_add (mem_mul mnA mhp)
      (mem_mul (mem_mul (mem_mul (mem_add hpcB mhp) mnA) mkA) mhe))
      (mem_mul (mem_mul mnB mkB) mhe)) ?_)
    push_cast; ring
  have hheU0 : 0 ≤ heU := hheE0.trans hheU
  have hnA0 : 0 ≤ nAv := (norm_nonneg _).trans hnA
  have hnB0 : 0 ≤ nBv := (norm_nonneg _).trans hnB
  have hW1hyp : ‖Av‖ * hpv + (|pc| + hpv) * ‖Av‖ * |kA| * heU + ‖Bv‖ * |kB| * heU ≤ W1v := by
    rw [abs_of_nonneg hpc0, n77_q9_kR_abs, n77_q9_kR_abs]
    refine le_trans ?_ hX1
    gcongr
  have hW10 : 0 ≤ W1v := le_trans (by positivity) hW1hyp
  have hW11 : W1v ≤ 1 := by
    simp only [W1v, n77_q9_v]
    rw [div_le_one hS]
    exact_mod_cast hW1S
  have mW1 : Mem (W1v : ℂ) (n77_q9_up W1in) := n77_q9_mem_v _
  -- `E`
  set Ein := add (n77_q9_up W1in) (mul (n77_q9_up W1in) (n77_q9_up W1in))
  set Ev := n77_q9_v (Ein.re + Ein.rad)
  have hE : W1v + W1v ^ 2 ≤ Ev :=
    n77_q9_v_up (n77_q9_mem_eq (mem_add mW1 (mem_mul mW1 mW1)) (by push_cast; ring))
  have mE : Mem (Ev : ℂ) (n77_q9_up Ein) := n77_q9_mem_v _
  have hE0 : 0 ≤ Ev := le_trans (by positivity) hE
  -- `|e^{σW₀}|`, `R`, `m`
  set nZv := n77_q9_v (normHi Z0 + Z0.rad)
  have hnZ : ‖Z0v‖ ≤ nZv := n77_q9_nup_le hZ
  have mnZ : Mem (nZv : ℂ) (n77_q9_nup Z0) := n77_q9_mem_v _
  set Rin := mul (n77_q9_nup Z0) (n77_q9_up Ein)
  have hR : nZv * Ev ≤ n77_q9_v (Rin.re + Rin.rad) :=
    n77_q9_v_up (n77_q9_mem_eq (mem_mul mnZ mE) (by push_cast; ring))
  set C := add one Z0
  have mC : Mem (1 + Z0v) C := mem_add mem_one hZ
  set mI := normLo C - C.rad - (n77_q9_up Rin).re
  have hmI : mI = normLo C - C.rad - (Rin.re + Rin.rad) := rfl
  set m := n77_q9_v mI
  have hRZ : ‖Z0v‖ * Ev ≤ n77_q9_v (Rin.re + Rin.rad) :=
    le_trans (mul_le_mul_of_nonneg_right hnZ hE0) hR
  have D : n77_q9_Disc σ W0 W1v Ev m := by
    refine ⟨n77_q9_sR_sq bl.sg, hW10, hW11, hE, ?_, ?_, ?_⟩
    · intro ζ hζ
      refine n77_q9_slit_of_mem (X := ⟨C.re, C.im, C.rad + (n77_q9_up Rin).re⟩) ?_ hsl
      unfold Mem at mC ⊢
      have e : (⟨C.re, C.im, C.rad + (n77_q9_up Rin).re⟩ : CBall).c = C.c := rfl
      rw [e]
      have := norm_sub_le_norm_sub_add_norm_sub ζ (1 + Z0v) C.c
      simp only [n77_q9_up, ptB, n77_q9_v] at hRZ ⊢
      push_cast at hRZ ⊢
      rw [add_div]
      linarith
    · simp only [m, n77_q9_v]
      exact div_pos (by exact_mod_cast hm0) hS
    · have h1 := norm_ge_of_mem mC
      simp only [m, n77_q9_v, hmI]
      simp only [n77_q9_v] at hRZ
      push_cast at h1 hRZ ⊢
      rw [sub_div, sub_div] at *
      linarith
  have hm : 0 < m := D.hm
  -- `1/m`
  have mmi : Mem ((m⁻¹ : ℝ) : ℂ) mi := by
    have := (mem_invB (n77_q9_mem_v mI) hmi).1
    rwa [← Complex.ofReal_inv] at this
  -- `K₁_b`, `K₂_b`, `K_b`, `W₂`
  set nW0v := n77_q9_v (normHi Wb + Wb.rad)
  have hnW0 : ‖W0‖ ≤ nW0v := n77_q9_nup_le hW
  set nL0v := n77_q9_v (normHi L0 + L0.rad)
  have hnL0 : ‖Complex.log (1 + Z0v)‖ ≤ nL0v := n77_q9_nup_le hL0M
  set K1in := add (add (add (mul (ptB (bl.tq * S) 0) (add (n77_q9_nup Wb) (n77_q9_up W1in)))
    (n77_q9_nup L0)) (mul (mul (n77_q9_nup Z0) (n77_q9_up Ein)) mi))
    (mul (add piB piB) (ofRat (nab bl.apn) bl.apd))
  set K1bv := n77_q9_v (K1in.re + K1in.rad)
  have hK1in : (bl.tq : ℝ) * (nW0v + W1v) + nL0v + nZv * Ev * m⁻¹ +
      (π + π) * ((nab bl.apn : ℤ) / (bl.apd : ℝ)) ≤ K1bv := by
    refine n77_q9_v_up (n77_q9_mem_eq (mem_add (mem_add (mem_add (mem_mul (n77_q9_mem_ptS bl.tq)
      (mem_add (n77_q9_mem_v (normHi Wb + Wb.rad)) mW1)) (n77_q9_mem_v (normHi L0 + L0.rad)))
      (mem_mul (mem_mul mnZ mE) mmi))
      (mem_mul (mem_add mem_pi mem_pi) (mem_ofRat (nab bl.apn) hapd))) ?_)
    push_cast; ring
  have htq' : (0 : ℝ) < bl.tq := by exact_mod_cast htq
  have hapd' : (0 : ℝ) < bl.apd := by exact_mod_cast hapd
  have hq2 : 2 * |q| = bl.tq := by
    simp only [q]; rw [abs_of_pos (by positivity)]; ring
  have ha2 : |a| = ((nab bl.apn : ℤ) : ℝ) / bl.apd := by
    simp only [a]; rw [abs_div, abs_of_pos hapd', nab_cast]
  have hK1hyp : 2 * |q| * (‖W0‖ + W1v) + ‖Complex.log (1 + cexp ((σ : ℂ) * W0))‖ +
      ‖cexp ((σ : ℂ) * W0)‖ * Ev / m + 2 * π * |a| ≤ K1bv := by
    refine le_trans ?_ hK1in
    rw [hq2, ha2]
    have e1 : ‖cexp ((σ : ℂ) * W0)‖ * Ev / m ≤ nZv * Ev * m⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
    have e2 : (bl.tq : ℝ) * (‖W0‖ + W1v) ≤ bl.tq * (nW0v + W1v) := by gcongr
    have e3 : 2 * π * (((nab bl.apn : ℤ) : ℝ) / bl.apd) = (π + π) * ((nab bl.apn : ℤ) /
      (bl.apd : ℝ)) := by ring
    linarith
  have mK1b : Mem (K1bv : ℂ) (n77_q9_up K1in) := n77_q9_mem_v _
  set K2in := add (ptB (bl.tq * S) 0) (mul (mul (n77_q9_nup Z0) (add one (n77_q9_up Ein))) mi)
  set K2bv := n77_q9_v (K2in.re + K2in.rad)
  have hK2hyp : 2 * |q| + ‖cexp ((σ : ℂ) * W0)‖ * (1 + Ev) / m ≤ K2bv := by
    have := n77_q9_v_up (n77_q9_mem_eq (mem_add (n77_q9_mem_ptS bl.tq)
      (mem_mul (mem_mul mnZ (mem_add mem_one mE)) mmi))
      (z := (((bl.tq : ℝ) + nZv * (1 + Ev) * m⁻¹ : ℝ) : ℂ)) (by push_cast; ring))
    refine le_trans ?_ this
    rw [hq2, div_eq_mul_inv]
    gcongr
  have mK2b : Mem (K2bv : ℂ) (n77_q9_up K2in) := n77_q9_mem_v _
  set nK0v := n77_q9_v (normHi (n77_q9_K0B bl Wb Li) + (n77_q9_K0B bl Wb Li).rad)
  have hnK0 : ‖n77_q9_K q σ a W0‖ ≤ nK0v := n77_q9_nup_le hK0
  set Kbin := add (n77_q9_nup (n77_q9_K0B bl Wb Li)) (mul (n77_q9_up W1in) (n77_q9_up K1in))
  set Kbv := n77_q9_v (Kbin.re + Kbin.rad)
  have hKhyp : ‖n77_q9_K q σ a W0‖ + W1v * K1bv ≤ Kbv := by
    have : nK0v + W1v * K1bv ≤ Kbv := n77_q9_v_up (n77_q9_mem_eq (mem_add
      (n77_q9_mem_v (normHi (n77_q9_K0B bl Wb Li) +
      (n77_q9_K0B bl Wb Li).rad)) (mem_mul mW1 mK1b))
      (z := ((nK0v + W1v * K1bv : ℝ) : ℂ)) (by push_cast; ring))
    linarith
  have mKb : Mem (Kbv : ℂ) (n77_q9_up Kbin) := n77_q9_mem_v _
  set W2in := add (add (mul (mul (mul (add (ptB ((p1 - p0) * n77_q9_Sp) 0)
    (ptB ((p1 - p0) * n77_q9_Sp) 0)) (n77_q9_nup bl.A)) (n77_q9_kB bl.ka)) (n77_q9_up heB))
    (mul (mul (mul (add (ptB ((p0 + p1) * n77_q9_Sp) 0) (ptB ((p1 - p0) * n77_q9_Sp) 0))
      (n77_q9_nup bl.A)) (n77_q9_kB bl.ka)) (mul (n77_q9_up heB) (n77_q9_up heB))))
    (mul (mul (n77_q9_nup bl.B) (n77_q9_kB bl.kb)) (mul (n77_q9_up heB) (n77_q9_up heB)))
  set W2v := n77_q9_v (W2in.re + W2in.rad)
  have hW2hyp : 2 * hpv * ‖Av‖ * |kA| * heU + (|pc| + hpv) * ‖Av‖ * kA ^ 2 * heU ^ 2 +
      ‖Bv‖ * kB ^ 2 * heU ^ 2 ≤ W2v := by
    have := n77_q9_v_up (n77_q9_mem_eq (mem_add (mem_add (mem_mul (mem_mul (mem_mul (mem_add mhp
      mhp) mnA) mkA) mhe) (mem_mul (mem_mul (mem_mul (mem_add hpcB mhp) mnA) mkA)
      (mem_mul mhe mhe))) (mem_mul (mem_mul mnB mkB) (mem_mul mhe mhe)))
      (z := (((hpv + hpv) * nAv * kA * heU + (pc + hpv) * nAv * kA * (heU * heU) +
        nBv * kB * (heU * heU) : ℝ) : ℂ)) (by push_cast; ring))
    refine le_trans ?_ this
    rw [abs_of_nonneg hpc0, n77_q9_kR_abs, n77_q9_kR_sq, n77_q9_kR_sq]
    have e1 : 2 * hpv * ‖Av‖ * kA * heU ≤ (hpv + hpv) * nAv * kA * heU := by
      rw [show (hpv + hpv) = 2 * hpv by ring]; gcongr
    have e2 : (pc + hpv) * ‖Av‖ * kA * heU ^ 2 ≤ (pc + hpv) * nAv * kA * (heU * heU) := by
      rw [← sq]; gcongr
    have e3 : ‖Bv‖ * kB * heU ^ 2 ≤ nBv * kB * (heU * heU) := by
      rw [← sq]; gcongr
    linarith
  have mW2 : Mem (W2v : ℂ) (n77_q9_up W2in) := n77_q9_mem_v _
  -- the box bound
  have hbox := n77_q9_box (off := off) (κ := κ) D hK1hyp hK2hyp hKhyp hW1hyp le_rfl hW2hyp
    hεc hpcc
  -- the value and the gradient at the centre
  have hF0 : Mem ((I * cexp (-((ec : ℂ) * I)) * n77_q9_K q σ a W0) + ((κ * (pc + off) : ℝ) : ℂ))
      (add (mul (mulI (conjB eC)) (n77_q9_K0B bl Wb Li)) (mul (ofRat bl.kn bl.kd)
        (add (ptB ((p0 + p1) * n77_q9_Sp) 0) (ptB (bl.off * n77_q9_So) 0)))) := by
    refine n77_q9_mem_eq (mem_add (mem_mul hU0 hK0) (mem_mul (mem_ofRat bl.kn hkd)
      (mem_add hpcB (n77_q9_mem_v (bl.off * n77_q9_So))))) ?_
    simp only [κ, off, n77_q9_So, n77_q9_Dp, n77_q9_v, S]; push_cast; ring
  have hF0u := n77_q9_reup_le hF0
  have hGE := n77_q9_aup_le (z := cexp (-((ec : ℂ) * I)) * n77_q9_K q σ a W0 +
        I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a W0 *
        (I * ((pc : ℂ) * Av * kA * cexp ((kA : ℂ) * (ec : ℂ) * I) +
          Bv * kB * cexp ((kB : ℂ) * (ec : ℂ) * I))))
    (n77_q9_mem_eq (mem_add (mem_mul heM hK0) (mem_mul (mem_mul hU0 hK1) (mem_mulI (mem_add
      (mem_mul hpcB (mem_mul hA (n77_q9_mem_bz (b := bl.ka) heC)))
      (mem_mul hB (n77_q9_mem_bz (b := bl.kb) heC)))))) (by ring))
  have hGP := n77_q9_aup_le (z := I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a W0 * Av *
        cexp ((kA : ℂ) * (ec : ℂ) * I) + ((κ : ℝ) : ℂ))
    (n77_q9_mem_eq (mem_add (mem_mul (mem_mul (mem_mul hU0 hK1) hA) (n77_q9_mem_bit heC))
      (mem_ofRat bl.kn hkd)) (by simp only [κ]; push_cast; ring))
  rw [Complex.add_re, Complex.ofReal_re] at hGP
  rw [Complex.add_re, Complex.ofReal_re] at hF0u
  -- the final inequality
  set F0b := add (mul (mulI (conjB eC)) (n77_q9_K0B bl Wb Li))
    (mul (ofRat bl.kn bl.kd) (add (ptB ((p0 + p1) * n77_q9_Sp) 0) (ptB (bl.off * n77_q9_So) 0)))
  set GEb := add (mul (conjB eC) (n77_q9_K0B bl Wb Li))
      (mul (mul (mulI (conjB eC)) (n77_q9_K1B bl Wb L0)) (mulI (add (mul (ptB ((p0 + p1) *
        n77_q9_Sp) 0) (mul bl.A (n77_q9_bz bl.ka eC))) (mul bl.B (n77_q9_bz bl.kb eC)))))
  set GPb := add (mul (mul (mul (mulI (conjB eC)) (n77_q9_K1B bl Wb L0)) bl.A)
    (n77_q9_bit bl.ka eC)) (ofRat bl.kn bl.kd)
  set F0u := n77_q9_v (F0b.re + F0b.rad)
  set GEu := n77_q9_v (nab GEb.re + GEb.rad)
  set GPu := n77_q9_v (nab GPb.re + GPb.rad)
  have mF0u : Mem (F0u : ℂ) (n77_q9_up F0b) := n77_q9_mem_v _
  have mGEu : Mem (GEu : ℂ) (n77_q9_aup GEb) := n77_q9_mem_v _
  have mGPu : Mem (GPu : ℂ) (n77_q9_aup GPb) := n77_q9_mem_v _
  have mM := mem_add (mem_add (mem_add (mem_mul (mem_mul mhe mhe) mKb)
    (mem_mul (mem_mul (mem_add mhe mhe) mK1b) mW1)) (mem_mul mK2b (mem_mul mW1 mW1)))
    (mem_mul mK1b mW2)
  have mT := mem_add (mem_add (mem_add mF0u (mem_mul mGEu mhe)) (mem_mul mGPu mhp))
    (mem_divInt mM (d := 2) (by norm_num))
  have hTneg : F0u + GEu * heU + GPu * hpv + (heU * heU * Kbv + (heU + heU) * K1bv * W1v +
      K2bv * (W1v * W1v) + K1bv * W2v) / 2 < 0 :=
    n77_q9_neg_of_mem (n77_q9_mem_eq mT (by push_cast; ring)) hT
  refine lt_of_le_of_lt hbox (lt_of_le_of_lt ?_ hTneg)
  have hK1b0 : 0 ≤ K1bv := le_trans (by positivity) hK1hyp
  have hK2b0 : 0 ≤ K2bv := le_trans (by positivity) hK2hyp
  have hKb0 : 0 ≤ Kbv := le_trans (by positivity) hKhyp
  have hW20 : 0 ≤ W2v := le_trans (by positivity) hW2hyp
  have e1 := mul_le_mul_of_nonneg_right hGE hheU0
  have e2 := mul_le_mul_of_nonneg_right hGP hhp0
  have hf0 : n77_q9_f q σ a κ off Av Bv kA kB ec pc =
      (I * cexp (-((ec : ℂ) * I)) * n77_q9_K q σ a W0).re + κ * (pc + off) := rfl
  have hM : (heU ^ 2 * Kbv + 2 * heU * K1bv * W1v + K2bv * W1v ^ 2 + K1bv * W2v) / 2 =
      (heU * heU * Kbv + (heU + heU) * K1bv * W1v + K2bv * (W1v * W1v) + K1bv * W2v) / 2 := by
    ring
  rw [hf0, hM]
  linarith

/-! ### The tree check -/

/-- The base `2³⁶` of the data stream. -/
def n77_q9_B : ℕ := 68719476736

/-- A candidate from a base-`2³⁶` digit (zigzag, times `2³⁴`). -/
def n77_q9_dz (k : ℕ) : ℤ :=
  (if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -(((k / 2 : ℕ) : ℤ) + 1)) * 17179869184

/-- The tree check: base-3 digits `0` a leaf (data: `N`, two candidate digits), `1` a split of the
`ε`-interval, `2` a split of the `p`-interval; returns the rest of both streams. -/
def n77_q9_tchk (bl : n77_q9_Blk) : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | f + 1, n, cs, n0, n1, p0, p1 =>
    if n % 3 = 0 then
      (if n77_q9_leaf bl n0 n1 p0 p1 (cs % n77_q9_B)
          (n77_q9_dz (cs / n77_q9_B % n77_q9_B), n77_q9_dz (cs / n77_q9_B ^ 2 % n77_q9_B))
        then some (n / 3, cs / n77_q9_B ^ 3) else none)
    else if n % 3 = 1 then
      match n77_q9_tchk bl f (n / 3) cs n0 ((n0 + n1) / 2) p0 p1 with
      | some (m, cs') => n77_q9_tchk bl f m cs' ((n0 + n1) / 2) n1 p0 p1
      | none => none
    else
      match n77_q9_tchk bl f (n / 3) cs n0 n1 p0 ((p0 + p1) / 2) with
      | some (m, cs') => n77_q9_tchk bl f m cs' n0 n1 ((p0 + p1) / 2) p1
      | none => none

/-- The function certified on a block, with the block's real parameters. -/
def n77_q9_fB (bl : n77_q9_Blk) (Av Bv : ℂ) (ε p : ℝ) : ℝ :=
  n77_q9_f (bl.tq / 2) (if bl.sg then 1 else -1) (bl.apn / bl.apd) (bl.kn / bl.kd)
    (bl.off / n77_q9_Dp) Av Bv (if bl.ka then 1 else 0) (if bl.kb then 1 else 0) ε p

theorem n77_q9_tchk_sound {bl : n77_q9_Blk} {Av Bv : ℂ} (hA : Mem Av bl.A) (hB : Mem Bv bl.B)
    (htq : 0 < bl.tq) (hapd : 0 < bl.apd) (hkd : 0 < bl.kd) :
    ∀ (f n cs : ℕ) (n0 n1 p0 p1 : ℤ) (m : ℕ × ℕ),
    n77_q9_tchk bl f n cs n0 n1 p0 p1 = some m → ∀ ε p : ℝ, π * n0 / n77_q9_De ≤ ε →
      ε ≤ π * n1 / n77_q9_De → (p0 : ℝ) / n77_q9_Dp ≤ p → p ≤ (p1 : ℝ) / n77_q9_Dp →
      n77_q9_fB bl Av Bv ε p < 0 := by
  intro f
  induction f with
  | zero => intro n cs n0 n1 p0 p1 m h; simp [n77_q9_tchk] at h
  | succ f ih =>
    intro n cs n0 n1 p0 p1 m h ε p he1 he2 hp1 hp2
    unfold n77_q9_tchk at h
    split_ifs at h with h0 hl h1
    · exact n77_q9_leaf_sound hA hB htq hapd hkd hl he1 he2 hp1 hp2
    · split at h
      · rename_i m1 cs1 hm1
        rcases le_total ε (π * ((n0 + n1) / 2 : ℤ) / n77_q9_De) with hε | hε
        · exact ih _ _ _ _ _ _ _ hm1 ε p he1 hε hp1 hp2
        · exact ih _ _ _ _ _ _ _ h ε p hε he2 hp1 hp2
      · simp at h
    · split at h
      · rename_i m1 cs1 hm1
        rcases le_total p (((p0 + p1) / 2 : ℤ) / n77_q9_Dp : ℝ) with hp | hp
        · exact ih _ _ _ _ _ _ _ hm1 ε p he1 he2 hp1 hp
        · exact ih _ _ _ _ _ _ _ h ε p he1 he2 hp hp2
      · simp at h

/-- A tree that passes the check certifies `f < 0` on its root box. -/
theorem n77_q9_tree_sound {bl : n77_q9_Blk} {Av Bv : ℂ} (hA : Mem Av bl.A) (hB : Mem Bv bl.B)
    (htq : 0 < bl.tq) (hapd : 0 < bl.apd) (hkd : 0 < bl.kd) {n cs : ℕ} {n0 n1 p0 p1 : ℤ}
    (h : (n77_q9_tchk bl 60 n cs n0 n1 p0 p1).isSome = true) {ε p : ℝ}
    (he1 : π * n0 / n77_q9_De ≤ ε) (he2 : ε ≤ π * n1 / n77_q9_De)
    (hp1 : (p0 : ℝ) / n77_q9_Dp ≤ p) (hp2 : p ≤ (p1 : ℝ) / n77_q9_Dp) :
    n77_q9_fB bl Av Bv ε p < 0 := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
  exact n77_q9_tchk_sound hA hB htq hapd hkd _ _ _ _ _ _ _ _ hm ε p he1 he2 hp1 hp2

/-! ### Straight blocks -/

/-- Packing of base-`2¹²⁰` digits. -/
def n77_q9_comb : List ℕ → ℕ
  | [] => 0
  | c :: l => c + 1329227995784915872903807060280344576 * n77_q9_comb l

/-- The ball of the angle `πg/360` (`g` in half-degrees). -/
def n77_q9_gB (g : ℤ) : CBall := divInt (mul piB (ptB (g * S) 0)) 360

/-- `y ⊆ x` for balls. -/
def n77_q9_sub (y x : CBall) : Bool :=
  decide (0 ≤ y.rad ∧ nab (y.re - x.re) + nab (y.im - x.im) + y.rad ≤ x.rad)

lemma n77_q9_mem_sub {z : ℂ} {x y : CBall} (hz : Mem z y) (h : n77_q9_sub y x = true) :
    Mem z x := by
  simp only [n77_q9_sub, decide_eq_true_eq] at h
  have hS := S_pos
  unfold Mem at *
  have e : ‖y.c - x.c‖ ≤ ((nab (y.re - x.re) + nab (y.im - x.im) : ℤ) : ℝ) / S := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [sub_re, sub_im, c]
    push_cast [nab_cast]
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hS, add_div]
  have h3 := norm_sub_le_norm_sub_add_norm_sub z y.c x.c
  have h2 : ((nab (y.re - x.re) + nab (y.im - x.im) + y.rad : ℤ) : ℝ) ≤ x.rad := by
    exact_mod_cast h.2
  have h4 : ((nab (y.re - x.re) + nab (y.im - x.im) + y.rad : ℤ) : ℝ) / S ≤ (x.rad : ℝ) / S :=
    div_le_div_of_nonneg_right h2 hS.le
  have h5 : ((nab (y.re - x.re) + nab (y.im - x.im) + y.rad : ℤ) : ℝ) / S =
      ((nab (y.re - x.re) + nab (y.im - x.im) : ℤ) : ℝ) / S + (y.rad : ℝ) / S := by
    push_cast; ring
  linarith

lemma n77_q9_mem_gB (g : ℤ) : Mem (((π * g / 360 : ℝ)) : ℂ) (n77_q9_gB g) := by
  have := mem_divInt (mem_mul mem_pi (n77_q9_mem_ptS g)) (d := 360) (by norm_num)
  refine n77_q9_mem_eq this ?_
  push_cast; ring

/-- `A ∋ ∓e^{−iγ}`, `γ = πg/360`, from `y = expA(−iγ)` and `±y ⊆ A`. -/
lemma n77_q9_Aok_sound {neg' : Bool} {g : ℤ} {A y : CBall}
    (hy : expA (neg (mulI (n77_q9_gB g))) = some y)
    (h : n77_q9_sub (if neg' then neg y else y) A = true) :
    Mem ((if neg' then -1 else 1) * cexp (-(((π * g / 360 : ℝ) : ℂ) * I))) A := by
  have hm := mem_expA (mem_neg (mem_mulI (n77_q9_mem_gB g))) hy
  rw [show -(I * ((π * g / 360 : ℝ) : ℂ)) = -(((π * g / 360 : ℝ) : ℂ) * I) by ring] at hm
  cases neg'
  · have := n77_q9_mem_sub hm h
    simpa using this
  · have := n77_q9_mem_sub (mem_neg hm) h
    simpa using this

/-- A straight left block: `A = −e^{−iγ}`, `B = 0`, `k_A = 1`, `(q, σ) = (½, 1)`, `a′ = c`. -/
def n77_q9_sL (A : CBall) (cn cd kn kd : ℤ) : n77_q9_Blk :=
  ⟨A, zero, true, false, 1, true, cn, cd, kn, kd, 0⟩

/-- A straight right block: `A = e^{−iγ}`, `B = 0`, `k_A = 1`, `(q, σ) = (1, −1)`, `a′ = −c`. -/
def n77_q9_sR (A : CBall) (cn cd kn kd : ℤ) : n77_q9_Blk :=
  ⟨A, zero, true, false, 2, false, -cn, cd, kn, kd, 0⟩

end MockTheta.N77
