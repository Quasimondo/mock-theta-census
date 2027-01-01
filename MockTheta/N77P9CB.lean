module

public import MockTheta.N52CBP290Ball
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# v279 Lemma P384 at `60°`: the ball-arithmetic checker

For `W = u + iv` on the Cassini oval `|W|·|1 + W| = 1`, parametrised by `x = |W|²`
(`u = (1/x − 1 − x)/2`, `v = (x − u²)^{1/2}`), and `λ > 0`:
`h(x, λ) = 2xλ² + (3u − v/√3)λ + 1` (the numerator of `f′_{60°}`) and
`f(x, λ) = (√3/2)(log λ + log|1 + λW| − log|1 + W|) − (arg(1 + λW) − arg(1 + W))/2`
(`f_{60°}` at `λ = e^{r − r₀}`).

The checker `n77_p9_cb_tchk` walks a tree of boxes `x ∈ [Ax, Bx]/2²⁰`, `λ ∈ [Al, Bl]/2²⁰`
(base-4 digits: `1` a leaf with `h > 0`, `0` a leaf with `f ≤ −1/200`, which takes five
candidates for the logarithms from a second stream of base-`2³⁶` digits, `2` a split in `x`,
`3` a split in `λ`). Soundness: `n77_p9_cb_tree_sound`. On a leaf `0`, `f` is bounded by its
value at the midpoint `λ_c` of the `λ`-interval (balls of `log(−i(1 + λ_cW))`, `log(−i(1 + W))`,
`log λ_c` about the candidates: `n77_p9_cb_logE`, as `logB` with the exponential
`n52_cb_expK` of the candidate and the centre moved by `z·e^{−l} − 1`) plus half the width
times a bound of `∂f/∂λ = (√3/2)·h/(λ|1 + λW|²)` on the box (`n77_p9_f_deriv`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N52 QSeries.Ball QSeries.Ball.CBall

/-! ### The functions -/

/-- `u(x) = (1/x − 1 − x)/2`. -/
def n77_p9_u (x : ℝ) : ℝ := (x⁻¹ - 1 - x) / 2

/-- `v(x) = (x − u(x)²)^{1/2}`. -/
def n77_p9_v (x : ℝ) : ℝ := Real.sqrt (x - n77_p9_u x ^ 2)

/-- `W(x) = u(x) + i·v(x)`. -/
def n77_p9_W (x : ℝ) : ℂ := n77_p9_u x + n77_p9_v x * I

/-- `h(x, λ) = 2xλ² + (3u − v/√3)λ + 1`. -/
def n77_p9_h (x l : ℝ) : ℝ :=
  2 * x * l ^ 2 + (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3) * l + 1

/-- `f(x, λ) = (√3/2)(log λ + log|1 + λW| − log|1 + W|) − (arg(1 + λW) − arg(1 + W))/2`. -/
def n77_p9_f (x l : ℝ) : ℝ :=
  Real.sqrt 3 / 2 * (Real.log l + Real.log ‖1 + (l : ℂ) * n77_p9_W x‖ -
    Real.log ‖1 + n77_p9_W x‖) - (arg (1 + (l : ℂ) * n77_p9_W x) - arg (1 + n77_p9_W x)) / 2

/-! ### The balls -/

/-- The denominator `2²⁰` of the boxes. -/
def n77_p9_cb_D : ℤ := 1048576

/-- A ball of `√3`. -/
def n77_p9_cb_s3 : CBall := ⟨31950697969885030203, 0, 2⟩

/-- `log z` about the candidate `l`, given a ball `e ∋ e^{−l}`: with `v = z·e^{−l} − 1` in the
ball `u`, `|u| ≤ E ≤ 1/2`, `log z = l + log(1 + v)`, `|log(1 + v) − v| ≤ |v|²`. -/
def n77_p9_cb_logU (u : CBall) (l : ℤ × ℤ) : Option CBall :=
  if 2 * (nab u.re + nab u.im + u.rad) ≤ S ∧ nab l.2 ≤ 2 * S then
    some ⟨l.1 + u.re, l.2 + u.im,
      u.rad + (nab u.re + nab u.im + u.rad) * (nab u.re + nab u.im + u.rad) / S + 1⟩
  else none

/-- `log z` for `z` in `w` about the candidate `l`, given a ball `e ∋ e^{−l}`. -/
def n77_p9_cb_logE (w : CBall) (l : ℤ × ℤ) (e : CBall) : Option CBall :=
  n77_p9_cb_logU (add (mul w e) (neg one)) l

/-- The ball of `e^{−l}` for a candidate `l`. -/
def n77_p9_cb_expN (a b : ℤ) : CBall := n52_cb_expK (ptB (-a) (-b)) 5 32

/-- The condition of `n77_p9_cb_expN`. -/
def n77_p9_cb_expOK (a b : ℤ) : Bool := n52_cb_small (divInt (ptB (-a) (-b)) 32)

/-- The ball of `u = (1/x − 1 − x)/2` from balls `X ∋ x`, `Xi ∋ 1/x`. -/
def n77_p9_cb_U (X Xi : CBall) : CBall := divInt (add (add Xi (neg one)) (neg X)) 2

/-- The ball of `x − u²`. -/
def n77_p9_cb_Q (X U : CBall) : CBall := add X (neg (n52_cb_mul U U))

/-- The balls `U ∋ u(x)`, `V ∋ v(x)` from a ball `X ∋ x`. -/
def n77_p9_cb_evW (X : CBall) : Option (CBall × CBall) :=
  match invB X with
  | none => none
  | some Xi =>
    match sqrtB (n77_p9_cb_Q X (n77_p9_cb_U X Xi))
        (sqrtNewton (n77_p9_cb_Q X (n77_p9_cb_U X Xi)).re 0 8 (S, 0)) with
    | none => none
    | some V => some (n77_p9_cb_U X Xi, V)

/-- The ball of `h`. -/
def n77_p9_cb_H (X L U V : CBall) : CBall :=
  add (add (n52_cb_mul (n52_cb_mul (add X X) L) L)
    (n52_cb_mul (add (n52_cb_mul (ofRat 3 1) U) (neg (divInt (n52_cb_mul V n77_p9_cb_s3) 3))) L))
    one

/-- The ball of `x ∈ [Ax, Bx]/D`. -/
def n77_p9_cb_X (Ax Bx : ℤ) : CBall := n52_cb_ivB Ax Bx n77_p9_cb_D

/-- The basic conditions on a box. -/
def n77_p9_cb_pre (Ax Bx Al Bl : ℤ) : Bool :=
  decide (0 < Ax) && decide (Ax ≤ Bx) && decide (0 < Al) && decide (Al ≤ Bl) &&
    decide (Bl ≤ n77_p9_cb_D)

/-- A leaf with `h > 0`. -/
def n77_p9_cb_boxH (Ax Bx Al Bl : ℤ) : Bool :=
  n77_p9_cb_pre Ax Bx Al Bl &&
    match n77_p9_cb_evW (n77_p9_cb_X Ax Bx) with
    | none => false
    | some (U, V) =>
      decide ((n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V).rad <
        (n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V).re)

/-- The ball of `f` from the balls of the three logarithms. -/
def n77_p9_cb_F (G1 G0 Gl : CBall) : CBall :=
  add (divInt (n52_cb_mul n77_p9_cb_s3 (n52_cb_reB (add (add Gl G1) (neg G0)))) 2)
    (neg (divInt (n52_cb_imB (add G1 (neg G0))) 2))

/-- The ball of `∂f/∂λ = (√3/2)·h·(λ|1 + λW|²)⁻¹` from `H ∋ h` and `R ∋ (λ|1 + λW|²)⁻¹`. -/
def n77_p9_cb_Dl (H R : CBall) : CBall :=
  divInt (n52_cb_mul (n52_cb_mul n77_p9_cb_s3 H) R) 2

/-- The ball of `λ|1 + λW|²`. -/
def n77_p9_cb_N (L W : CBall) : CBall :=
  n52_cb_mul L (n52_cb_reB (n52_cb_mul (add one (n52_cb_mul L W))
    (conjB (add one (n52_cb_mul L W)))))

/-- The final inequality `200·(2D·(F + rad F) + (Bl − Al)·|∂f/∂λ|) ≤ −2D·S`. -/
def n77_p9_cb_fin (F Dl : CBall) (Al Bl : ℤ) : Bool :=
  decide (200 * (2 * n77_p9_cb_D * (F.re + F.rad) +
    (Bl - Al) * (nab Dl.re + nab Dl.im + Dl.rad)) ≤ -(2 * n77_p9_cb_D * S))

/-- The check of `f ≤ −1/200` on the box from `X`, `L` (the box), `Lc ∋ λ_c`, `U`, `V`, the
candidates. -/
def n77_p9_cb_fchk (X L Lc U V : CBall) (Al Bl a1 b1 a0 b0 al : ℤ) : Bool :=
  n77_p9_cb_expOK a1 b1 && n77_p9_cb_expOK a0 b0 && n77_p9_cb_expOK al 0 &&
    match n77_p9_cb_logE (mulI (neg (add one (n52_cb_mul Lc (add U (mulI V)))))) (a1, b1)
        (n77_p9_cb_expN a1 b1) with
    | none => false
    | some G1 =>
      match n77_p9_cb_logE (mulI (neg (add one (add U (mulI V))))) (a0, b0)
          (n77_p9_cb_expN a0 b0) with
      | none => false
      | some G0 =>
        match n77_p9_cb_logE Lc (al, 0) (n77_p9_cb_expN al 0) with
        | none => false
        | some Gl =>
          match invB (n77_p9_cb_N L (add U (mulI V))) with
          | none => false
          | some R => n77_p9_cb_fin (n77_p9_cb_F G1 G0 Gl)
              (n77_p9_cb_Dl (n77_p9_cb_H X L U V) R) Al Bl

/-- A leaf with `f ≤ −1/200`. -/
def n77_p9_cb_boxF (Ax Bx Al Bl a1 b1 a0 b0 al : ℤ) : Bool :=
  n77_p9_cb_pre Ax Bx Al Bl &&
    match n77_p9_cb_evW (n77_p9_cb_X Ax Bx) with
    | none => false
    | some (U, V) => n77_p9_cb_fchk (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl)
        (n52_cb_ivB (Al + Bl) (Al + Bl) (2 * n77_p9_cb_D)) U V Al Bl a1 b1 a0 b0 al

/-- A candidate from a base-`2³⁶` digit (zigzag, times `2³⁴`). -/
def n77_p9_cb_dz (k : ℕ) : ℤ :=
  (if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -(((k / 2 : ℕ) : ℤ) + 1)) * 17179869184

/-- The base `2³⁶` of the candidate stream. -/
def n77_p9_cb_B : ℕ := 68719476736

/-- The tree check (see the module docstring); returns the rest of both streams. -/
def n77_p9_cb_tchk : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Option (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | f + 1, n, cs, Ax, Bx, Al, Bl =>
    if n % 4 = 1 then (if n77_p9_cb_boxH Ax Bx Al Bl then some (n / 4, cs) else none)
    else if n % 4 = 0 then
      (if n77_p9_cb_boxF Ax Bx Al Bl (n77_p9_cb_dz (cs % n77_p9_cb_B))
          (n77_p9_cb_dz (cs / n77_p9_cb_B % n77_p9_cb_B))
          (n77_p9_cb_dz (cs / n77_p9_cb_B ^ 2 % n77_p9_cb_B))
          (n77_p9_cb_dz (cs / n77_p9_cb_B ^ 3 % n77_p9_cb_B))
          (n77_p9_cb_dz (cs / n77_p9_cb_B ^ 4 % n77_p9_cb_B))
        then some (n / 4, cs / n77_p9_cb_B ^ 5) else none)
    else if n % 4 = 2 then
      match n77_p9_cb_tchk f (n / 4) cs Ax ((Ax + Bx) / 2) Al Bl with
      | some (m, cs') => n77_p9_cb_tchk f m cs' ((Ax + Bx) / 2) Bx Al Bl
      | none => none
    else
      match n77_p9_cb_tchk f (n / 4) cs Ax Bx Al ((Al + Bl) / 2) with
      | some (m, cs') => n77_p9_cb_tchk f m cs' Ax Bx ((Al + Bl) / 2) Bl
      | none => none

/-! ### Soundness of the ball operations -/

lemma n77_p9_cb_mem_s3 : Mem ((Real.sqrt 3 : ℝ) : ℂ) n77_p9_cb_s3 := by
  unfold Mem
  have hS := S_pos
  have e : ((Real.sqrt 3 : ℝ) : ℂ) - n77_p9_cb_s3.c =
      ((Real.sqrt 3 - (31950697969885030203 : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [n77_p9_cb_s3, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hSv : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  have h1 : (31950697969885030203 : ℝ) / S ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by positivity) (by norm_num), hSv]; norm_num
  have h2 : Real.sqrt 3 ≤ (31950697969885030204 : ℝ) / S := by
    rw [Real.sqrt_le_left (by positivity), hSv]; norm_num
  simp only [n77_p9_cb_s3]
  constructor
  · rw [hSv] at h1 ⊢; push_cast; linarith
  · rw [hSv] at h2 ⊢; push_cast
    have : (31950697969885030204 : ℝ) / 18446744073709551616 =
        31950697969885030203 / 18446744073709551616 + 1 / 18446744073709551616 := by norm_num
    linarith

lemma n77_p9_cb_mem_logU {v : ℂ} {u y : CBall} (hv : Mem v u) {l : ℤ × ℤ}
    (h : n77_p9_cb_logU u l = some y) :
    ‖v‖ ≤ 1 / 2 ∧ |(ptB l.1 l.2).c.im| ≤ 2 ∧
      Mem ((ptB l.1 l.2).c + Complex.log (1 + v)) y := by
  unfold n77_p9_cb_logU at h
  have hS := S_pos
  split_ifs at h with hc
  cases h
  obtain ⟨hE2, hl2⟩ := hc
  set E := nab u.re + nab u.im + u.rad
  have hvE : ‖v‖ ≤ (E : ℝ) / S := absLe_spec hv (by simp [absLe, E])
  have hEh : (E : ℝ) / S ≤ 1 / 2 := by
    rw [div_le_iff₀ hS]
    have : ((2 * E : ℤ) : ℝ) ≤ S := by exact_mod_cast hE2
    push_cast at this; linarith
  have hv2 : ‖v‖ ≤ 1 / 2 := hvE.trans hEh
  refine ⟨hv2, ?_, ?_⟩
  · have : (ptB l.1 l.2).c.im = (l.2 : ℝ) / S := by simp [ptB, c]
    rw [this, abs_div, abs_of_pos hS, div_le_iff₀ hS, ← nab_cast]
    have : ((nab l.2 : ℤ) : ℝ) ≤ ((2 * S : ℤ) : ℝ) := by exact_mod_cast hl2
    push_cast at this; linarith
  · unfold Mem at hv ⊢
    have hc : (⟨l.1 + u.re, l.2 + u.im, u.rad + E * E / S + 1⟩ : CBall).c =
        (ptB l.1 l.2).c + u.c := by
      apply Complex.ext <;> simp [ptB, c] <;> ring
    rw [hc]
    have hlog := Complex.norm_log_one_add_sub_self_le (z := v) (by linarith)
    have hq : ‖v‖ ^ 2 * (1 - ‖v‖)⁻¹ / 2 ≤ ‖v‖ ^ 2 := by
      have h1 : (1 : ℝ) / 2 ≤ 1 - ‖v‖ := by linarith
      have h0 : 0 < 1 - ‖v‖ := by linarith
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : (1 - ‖v‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 (by norm_num)]; linarith
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have e : (ptB l.1 l.2).c + Complex.log (1 + v) - ((ptB l.1 l.2).c + u.c) =
        (Complex.log (1 + v) - v) + (v - u.c) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    obtain ⟨f1, -⟩ := fdiv_bounds (E * E) S S_pos'
    have hE0 : (0 : ℝ) ≤ E := by
      have : (0 : ℤ) ≤ E := by
        have := rad_nonneg hv
        have h1 : (0 : ℤ) ≤ nab u.re := Int.natCast_nonneg _
        have h2 : (0 : ℤ) ≤ nab u.im := Int.natCast_nonneg _
        have h3 : (0 : ℤ) ≤ u.rad := by exact_mod_cast this
        omega
      exact_mod_cast this
    have hv2' : ‖v‖ ^ 2 ≤ ((E : ℝ) / S) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hvE 2
    have hEE : ((E : ℝ) / S) ^ 2 ≤ ((((E * E / S : ℤ) : ℝ)) + 1) / S := by
      push_cast at f1
      have : (E : ℝ) * E / S < ((E * E / S : ℤ) : ℝ) + 1 :=
        (fdiv_bounds (E * E) S S_pos').2 |>.trans_le' (by push_cast; rfl)
      rw [div_pow, div_le_div_iff₀ (by positivity) hS]
      have := (div_lt_iff₀ hS).1 this
      nlinarith
    have : ‖Complex.log (1 + v) - v‖ ≤ ((((E * E / S : ℤ) : ℝ)) + 1) / S :=
      hlog.trans (hq.trans (hv2'.trans hEE))
    have hr : (((u.rad + E * E / S + 1 : ℤ)) : ℝ) / S =
        (u.rad : ℝ) / S + ((((E * E / S : ℤ) : ℝ)) + 1) / S := by push_cast; ring
    rw [hr]; linarith

lemma n77_p9_cb_mem_logE {z : ℂ} {w e y : CBall} (hz : Mem z w) {l : ℤ × ℤ}
    (he : Mem (cexp (-(ptB l.1 l.2).c)) e) (h : n77_p9_cb_logE w l e = some y) :
    Mem (Complex.log z) y ∧ z ≠ 0 := by
  set lc := (ptB l.1 l.2).c
  have hu : Mem (z * cexp (-lc) + -1) (add (mul w e) (neg one)) :=
    mem_add (mem_mul hz he) (mem_neg mem_one)
  obtain ⟨hv2, hlcim, hm⟩ := n77_p9_cb_mem_logU hu h
  set v := z * cexp (-lc) + -1 with hv
  have hz0 : z ≠ 0 := by
    intro h0
    have : v = -1 := by rw [hv, h0]; simp
    rw [this, norm_neg, norm_one] at hv2
    norm_num at hv2
  have h1v : 1 + v = z * cexp (-lc) := by rw [hv]; ring
  have h1v0 : 1 + v ≠ 0 := by rw [h1v]; exact mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hexp : cexp (lc + Complex.log (1 + v)) = z := by
    rw [Complex.exp_add, Complex.exp_log h1v0, h1v, mul_comm z, ← mul_assoc,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hlog := Complex.norm_log_one_add_half_le_self hv2
  have hlim : |(Complex.log (1 + v)).im| ≤ 3 / 4 := by
    refine (Complex.abs_im_le_norm _).trans (hlog.trans ?_)
    linarith
  have hpi := Real.pi_gt_three
  have hx : Complex.log z = lc + Complex.log (1 + v) := by
    rw [← hexp, Complex.log_exp]
    · rw [add_im]; linarith [abs_le.1 hlcim, abs_le.1 hlim]
    · rw [add_im]; linarith [abs_le.1 hlcim, abs_le.1 hlim]
  exact ⟨hx ▸ hm, hz0⟩

lemma n77_p9_cb_mem_expN {a b : ℤ} (h : n77_p9_cb_expOK a b = true) :
    Mem (cexp (-(ptB a b).c)) (n77_p9_cb_expN a b) := by
  have hneg : (ptB (-a) (-b)).c = -(ptB a b).c := by
    apply Complex.ext <;> simp [ptB, c, neg_div]
  have := n52_cb_mem_expK (j := 5) (mem_ptB (-a) (-b)) h (by norm_num) (by norm_num)
  rwa [hneg] at this

/-- `(x − u²)^{1/2} = v(x)` as complex numbers. -/
lemma n77_p9_cpow_v {x : ℝ} (hq : 0 ≤ x - n77_p9_u x ^ 2) :
    ((x : ℂ) + -((n77_p9_u x : ℂ) * (n77_p9_u x : ℂ))) ^ (1 / 2 : ℂ) = (n77_p9_v x : ℂ) := by
  have e : (x : ℂ) + -((n77_p9_u x : ℂ) * (n77_p9_u x : ℂ)) =
      ((x - n77_p9_u x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, n77_p9_v, Real.sqrt_eq_rpow, Complex.ofReal_cpow hq]
  norm_num

lemma n77_p9_cb_evW_sound {X U V : CBall} {x : ℝ} (hX : Mem (x : ℂ) X)
    (hq : 0 ≤ x - n77_p9_u x ^ 2) (h : n77_p9_cb_evW X = some (U, V)) :
    Mem (n77_p9_u x : ℂ) U ∧ Mem (n77_p9_v x : ℂ) V := by
  unfold n77_p9_cb_evW at h
  split at h
  · simp at h
  · rename_i Xi hXi
    split at h
    · simp at h
    · rename_i V' hV
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hXi' := (mem_invB hX hXi).1
      have hU : Mem (n77_p9_u x : ℂ) (n77_p9_cb_U X Xi) := by
        have := mem_divInt (mem_add (mem_add hXi' (mem_neg mem_one)) (mem_neg hX))
          (d := 2) (by norm_num)
        unfold n77_p9_cb_U
        convert this using 1
        simp only [n77_p9_u]; push_cast; ring
      refine ⟨hU, ?_⟩
      have hQ : Mem ((x : ℂ) + -((n77_p9_u x : ℂ) * (n77_p9_u x : ℂ)))
          (n77_p9_cb_Q X (n77_p9_cb_U X Xi)) := mem_add hX (mem_neg (n52_cb_mem_mul hU hU))
      have := mem_sqrtB hQ hV
      rwa [n77_p9_cpow_v hq] at this

/-- `W(x)` as a ball. -/
lemma n77_p9_cb_mem_W {x : ℝ} {U V : CBall} (hU : Mem (n77_p9_u x : ℂ) U)
    (hV : Mem (n77_p9_v x : ℂ) V) : Mem (n77_p9_W x) (add U (mulI V)) := by
  have := mem_add hU (mem_mulI hV)
  unfold n77_p9_W; convert this using 1; ring

lemma n77_p9_cb_mem_H {x l : ℝ} {X L U V : CBall} (hX : Mem (x : ℂ) X) (hL : Mem (l : ℂ) L)
    (hU : Mem (n77_p9_u x : ℂ) U) (hV : Mem (n77_p9_v x : ℂ) V) :
    Mem (n77_p9_h x l : ℂ) (n77_p9_cb_H X L U V) := by
  have h3 : Mem ((3 : ℤ) / (1 : ℤ) : ℂ) (ofRat 3 1) := mem_ofRat 3 (by norm_num)
  have := mem_add (mem_add (n52_cb_mem_mul (n52_cb_mem_mul (mem_add hX hX) hL) hL)
    (n52_cb_mem_mul (mem_add (n52_cb_mem_mul h3 hU)
      (mem_neg (mem_divInt (n52_cb_mem_mul hV n77_p9_cb_mem_s3) (d := 3) (by norm_num)))) hL))
    mem_one
  unfold n77_p9_cb_H
  convert this using 1
  have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  simp only [n77_p9_h]
  push_cast
  have h3c : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [show ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = ((Real.sqrt 3 ^ 2 : ℝ) : ℂ) by push_cast; ring, h3']
    norm_num
  field_simp
  linear_combination ((l : ℂ) * (n77_p9_v x : ℂ)) * h3c

lemma n77_p9_cb_mem_real_up {a : ℝ} {x : CBall} (h : Mem (a : ℂ) x) :
    a ≤ (x.re + x.rad : ℝ) / S := by
  have h2 := n52_cb_mem_reB h
  unfold Mem at h2
  have e : ((((a : ℂ)).re : ℝ) : ℂ) - (n52_cb_reB x).c = ((a - x.re / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [n52_cb_reB, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
  simp only [n52_cb_reB] at h2
  rw [add_div]; linarith [h2.2]

lemma n77_p9_cb_norm_le {w : ℂ} {x : CBall} (h : Mem w x) :
    ‖w‖ ≤ ((nab x.re + nab x.im + x.rad : ℤ) : ℝ) / S :=
  absLe_spec h (by simp [absLe])

/-- `log(−i·z) = log z − iπ/2` for `Im z > 0`. -/
lemma n77_p9_log_negI {z : ℂ} (hz : 0 < z.im) :
    Complex.log (I * -z) = Complex.log z - (π / 2 : ℝ) * I := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
  have hpos : 0 ≤ arg z := Complex.arg_nonneg_iff.2 hz.le
  have hlt : arg z < π := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
  have hpi := Real.pi_pos
  rw [← Complex.exp_log hz0]
  conv_lhs => rw [show I * -cexp (Complex.log z) = cexp (Complex.log z - (π / 2 : ℝ) * I) by
    rw [Complex.exp_sub, Complex.exp_log hz0, show ((π / 2 : ℝ) : ℂ) * I = (π / 2 : ℂ) * I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
    field_simp
    rw [Complex.I_sq]; ring]
  rw [Complex.log_exp, Complex.exp_log hz0]
  · rw [sub_im, log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; simp; linarith
  · rw [sub_im, log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; simp; linarith

lemma n77_p9_W_im {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) : 0 < (n77_p9_W x).im := by
  simp only [n77_p9_W, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, zero_add, mul_one,
    mul_zero]
  simp only [n77_p9_v, add_zero]; exact Real.sqrt_pos.2 hq

lemma n77_p9_one_add_im {x l : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hl : 0 < l) :
    0 < (1 + (l : ℂ) * n77_p9_W x).im := by
  rw [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  exact mul_pos hl (n77_p9_W_im hq)

lemma n77_p9_cb_mem_F {x l : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hl : 0 < l) {G1 G0 Gl : CBall}
    (h1 : Mem (Complex.log (I * -(1 + (l : ℂ) * n77_p9_W x))) G1)
    (h0 : Mem (Complex.log (I * -(1 + n77_p9_W x))) G0) (hl' : Mem (Complex.log (l : ℂ)) Gl) :
    Mem (n77_p9_f x l : ℂ) (n77_p9_cb_F G1 G0 Gl) := by
  have hW1 := n77_p9_one_add_im hq hl
  have hW0 : 0 < (1 + n77_p9_W x).im := by
    rw [add_im, one_im, zero_add]; exact n77_p9_W_im hq
  rw [n77_p9_log_negI hW1] at h1
  rw [n77_p9_log_negI hW0] at h0
  have := mem_add (mem_divInt (n52_cb_mem_mul n77_p9_cb_mem_s3
    (n52_cb_mem_reB (mem_add (mem_add hl' h1) (mem_neg h0)))) (d := 2) (by norm_num))
    (mem_neg (mem_divInt (n52_cb_mem_imB (mem_add h1 (mem_neg h0))) (d := 2) (by norm_num)))
  unfold n77_p9_cb_F
  convert this using 1
  simp only [n77_p9_f, add_re, neg_re, sub_re, log_re, mul_re, ofReal_re, ofReal_im, I_re,
    I_im, add_im, neg_im, sub_im, log_im, mul_im, Complex.norm_real, Real.norm_of_nonneg hl.le]
  push_cast; ring

lemma n77_p9_cb_mem_N {x l : ℝ} {L W : CBall} (hL : Mem (l : ℂ) L) (hW : Mem (n77_p9_W x) W) :
    Mem ((l * ‖1 + (l : ℂ) * n77_p9_W x‖ ^ 2 : ℝ) : ℂ) (n77_p9_cb_N L W) := by
  have hA := mem_add mem_one (n52_cb_mem_mul hL hW)
  have := n52_cb_mem_mul hL (n52_cb_mem_reB (n52_cb_mem_mul hA (mem_conj hA)))
  unfold n77_p9_cb_N
  convert this using 1
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; push_cast; ring

lemma n77_p9_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

lemma n77_p9_hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).im) f'.im x := by
  convert (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

/-- `∂f/∂λ = (√3/2)·h/(λ|1 + λW|²)`. -/
lemma n77_p9_f_deriv {x l : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hl : 0 < l) :
    HasDerivAt (fun t ↦ n77_p9_f x t)
      (Real.sqrt 3 / 2 * n77_p9_h x l / (l * ‖1 + (l : ℂ) * n77_p9_W x‖ ^ 2)) l := by
  set W := n77_p9_W x
  have hA := n77_p9_one_add_im hq hl
  have hslit : 1 + (l : ℂ) * W ∈ slitPlane := Or.inr hA.ne'
  have hA0 : 1 + (l : ℂ) * W ≠ 0 := slitPlane_ne_zero hslit
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ) * W) W l := by
    have := ((hasDerivAt_id l).ofReal_comp).mul_const W
    simpa using this.const_add 1
  have hlog := HasDerivAt.clog_real hlin hslit
  have hre := n77_p9_hasDerivAt_re hlog
  have him := n77_p9_hasDerivAt_im hlog
  have hrl := Real.hasDerivAt_log hl.ne'
  have hd := (((hrl.add hre).sub_const (Real.log ‖1 + W‖)).const_mul (Real.sqrt 3 / 2)).sub
    ((him.sub_const (arg (1 + W))).div_const 2)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [n77_p9_f, log_re, log_im, Pi.sub_apply, Pi.add_apply, W]
  · -- the algebra
    set u := n77_p9_u x
    set v := n77_p9_v x
    have hv2 : v ^ 2 = x - u ^ 2 := Real.sq_sqrt hq.le
    have hWe : W = (u : ℂ) + v * I := rfl
    have hN : ‖1 + (l : ℂ) * W‖ ^ 2 = (1 + l * u) ^ 2 + (l * v) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hWe]; simp; ring
    have hNs : Complex.normSq (1 + (l : ℂ) * W) = (1 + l * u) ^ 2 + (l * v) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hN]
    have hNp : 0 < (1 + l * u) ^ 2 + (l * v) ^ 2 := by
      rw [← hN]; exact pow_pos (norm_pos_iff.2 hA0) 2
    rw [Complex.div_re, Complex.div_im, hNs, hN]
    have e1 : (1 + (l : ℂ) * W).re = 1 + l * u := by rw [hWe]; simp
    have e2 : (1 + (l : ℂ) * W).im = l * v := by rw [hWe]; simp
    have e3 : W.re = u := by rw [hWe]; simp
    have e4 : W.im = v := by rw [hWe]; simp
    rw [e1, e2, e3, e4]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs : 0 < Real.sqrt 3 := by positivity
    have hNx : (1 + l * u) ^ 2 + (l * v) ^ 2 = 1 + 2 * l * u + l ^ 2 * x := by
      linear_combination l ^ 2 * hv2
    rw [hNx]
    have hNp' : 0 < 1 + 2 * l * u + l ^ 2 * x := by rw [← hNx]; exact hNp
    simp only [n77_p9_h]
    field_simp
    linear_combination (Real.sqrt 3 * l ^ 2) * hv2

/-! ### Soundness of the leaves and of the tree -/

lemma n77_p9_cb_D_pos : (0 : ℤ) < n77_p9_cb_D := by norm_num [n77_p9_cb_D]

lemma n77_p9_cb_pre_sound {Ax Bx Al Bl : ℤ} (h : n77_p9_cb_pre Ax Bx Al Bl = true) :
    0 < Ax ∧ Ax ≤ Bx ∧ 0 < Al ∧ Al ≤ Bl ∧ Bl ≤ n77_p9_cb_D := by
  simp only [n77_p9_cb_pre, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

lemma n77_p9_cb_pos {A : ℤ} (hA : 0 < A) {t : ℝ} (h : (A : ℝ) / n77_p9_cb_D ≤ t) : 0 < t := by
  have hD : (0 : ℝ) < n77_p9_cb_D := by exact_mod_cast n77_p9_cb_D_pos
  have : (0 : ℝ) < (A : ℝ) / n77_p9_cb_D := div_pos (by exact_mod_cast hA) hD
  linarith

lemma n77_p9_cb_boxH_sound {Ax Bx Al Bl : ℤ} (h : n77_p9_cb_boxH Ax Bx Al Bl = true) {x l : ℝ}
    (hx1 : (Ax : ℝ) / n77_p9_cb_D ≤ x) (hx2 : x ≤ (Bx : ℝ) / n77_p9_cb_D)
    (hl1 : (Al : ℝ) / n77_p9_cb_D ≤ l) (hl2 : l ≤ (Bl : ℝ) / n77_p9_cb_D)
    (hq : 0 < x - n77_p9_u x ^ 2) : 0 < n77_p9_h x l := by
  unfold n77_p9_cb_boxH at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp at h
  · rename_i U V hUV
    have hX : Mem (x : ℂ) (n77_p9_cb_X Ax Bx) := n52_cb_mem_ivB n77_p9_cb_D_pos hx1 hx2
    have hL : Mem (l : ℂ) (n77_p9_cb_X Al Bl) := n52_cb_mem_ivB n77_p9_cb_D_pos hl1 hl2
    obtain ⟨hU, hV⟩ := n77_p9_cb_evW_sound hX hq.le hUV
    have hH := n52_cb_mem_real (n77_p9_cb_mem_H hX hL hU hV)
    rw [decide_eq_true_eq] at h
    have hS := S_pos
    have : (0 : ℝ) < ((n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V).re -
        (n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V).rad : ℝ) / S := by
      apply div_pos _ hS
      have : ((n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V).rad : ℝ) <
          (n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V).re := by exact_mod_cast h
      linarith
    linarith

lemma n77_p9_cb_boxF_sound {Ax Bx Al Bl a1 b1 a0 b0 al : ℤ}
    (h : n77_p9_cb_boxF Ax Bx Al Bl a1 b1 a0 b0 al = true) {x l : ℝ}
    (hx1 : (Ax : ℝ) / n77_p9_cb_D ≤ x) (hx2 : x ≤ (Bx : ℝ) / n77_p9_cb_D)
    (hl1 : (Al : ℝ) / n77_p9_cb_D ≤ l) (hl2 : l ≤ (Bl : ℝ) / n77_p9_cb_D)
    (hq : 0 < x - n77_p9_u x ^ 2) : n77_p9_f x l ≤ -(1 / 200) := by
  unfold n77_p9_cb_boxF at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hpre, h⟩ := h
  obtain ⟨hA0, -, hAl0, -, -⟩ := n77_p9_cb_pre_sound hpre
  have hS := S_pos
  have hD : (0 : ℝ) < n77_p9_cb_D := by exact_mod_cast n77_p9_cb_D_pos
  have hl0 : 0 < l := n77_p9_cb_pos hAl0 hl1
  split at h
  · simp at h
  · rename_i U V hUV
    have hX : Mem (x : ℂ) (n77_p9_cb_X Ax Bx) := n52_cb_mem_ivB n77_p9_cb_D_pos hx1 hx2
    obtain ⟨hU, hV⟩ := n77_p9_cb_evW_sound hX hq.le hUV
    have hW := n77_p9_cb_mem_W hU hV
    set lc : ℝ := ((Al + Bl : ℤ) : ℝ) / ((2 * n77_p9_cb_D : ℤ) : ℝ) with hlc
    have hlc1 : (Al : ℝ) / n77_p9_cb_D ≤ lc := by
      have : (Al : ℝ) ≤ Bl := by
        have := hl1.trans hl2; rwa [div_le_div_iff_of_pos_right hD] at this
      rw [hlc, div_le_div_iff₀ hD (by push_cast; linarith)]; push_cast; nlinarith
    have hlc2 : lc ≤ (Bl : ℝ) / n77_p9_cb_D := by
      have : (Al : ℝ) ≤ Bl := by
        have := hl1.trans hl2; rwa [div_le_div_iff_of_pos_right hD] at this
      rw [hlc, div_le_div_iff₀ (by push_cast; linarith) hD]; push_cast; nlinarith
    have hlc0 : 0 < lc := n77_p9_cb_pos hAl0 hlc1
    have hLc : Mem (lc : ℂ) (n52_cb_ivB (Al + Bl) (Al + Bl) (2 * n77_p9_cb_D)) :=
      n52_cb_mem_ivB (by have := n77_p9_cb_D_pos; omega) le_rfl le_rfl
    unfold n77_p9_cb_fchk at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨e1, e0⟩, el⟩, h⟩ := h
    split at h
    · simp at h
    · rename_i G1 hG1
      split at h
      · simp at h
      · rename_i G0 hG0
        split at h
        · simp at h
        · rename_i Gl hGl
          split at h
          · simp at h
          · rename_i R hR
            have m1 := (n77_p9_cb_mem_logE (mem_mulI (mem_neg (mem_add mem_one
              (n52_cb_mem_mul hLc hW)))) (l := (a1, b1)) (n77_p9_cb_mem_expN e1) hG1).1
            have m0 := (n77_p9_cb_mem_logE (mem_mulI (mem_neg (mem_add mem_one hW)))
              (l := (a0, b0)) (n77_p9_cb_mem_expN e0) hG0).1
            have ml := (n77_p9_cb_mem_logE hLc (l := (al, 0)) (n77_p9_cb_mem_expN el) hGl).1
            have hF := n77_p9_cb_mem_real_up (n77_p9_cb_mem_F hq hlc0 m1 m0 ml)
            set F := n77_p9_cb_F G1 G0 Gl
            -- the derivative bound on the box
            set Dl := n77_p9_cb_Dl (n77_p9_cb_H (n77_p9_cb_X Ax Bx) (n77_p9_cb_X Al Bl) U V) R
            set M : ℝ := ((nab Dl.re + nab Dl.im + Dl.rad : ℤ) : ℝ) / S
            have hder : ∀ t ∈ Set.Icc ((Al : ℝ) / n77_p9_cb_D) ((Bl : ℝ) / n77_p9_cb_D),
                HasDerivAt (fun t ↦ n77_p9_f x t)
                  (Real.sqrt 3 / 2 * n77_p9_h x t / (t * ‖1 + (t : ℂ) * n77_p9_W x‖ ^ 2)) t ∧
                ‖Real.sqrt 3 / 2 * n77_p9_h x t / (t * ‖1 + (t : ℂ) * n77_p9_W x‖ ^ 2)‖ ≤ M := by
              intro t ht
              have ht0 : 0 < t := n77_p9_cb_pos hAl0 ht.1
              refine ⟨n77_p9_f_deriv hq ht0, ?_⟩
              have hL : Mem (t : ℂ) (n77_p9_cb_X Al Bl) :=
                n52_cb_mem_ivB n77_p9_cb_D_pos ht.1 ht.2
              have hR := (mem_invB (n77_p9_cb_mem_N hL hW) hR).1
              have hH := n77_p9_cb_mem_H hX hL hU hV
              have hD' := mem_divInt (n52_cb_mem_mul (n52_cb_mem_mul n77_p9_cb_mem_s3 hH) hR)
                (d := 2) (by norm_num)
              have := n77_p9_cb_norm_le hD'
              have e : ((Real.sqrt 3 / 2 * n77_p9_h x t / (t * ‖1 + (t : ℂ) * n77_p9_W x‖ ^ 2) :
                  ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) * (n77_p9_h x t : ℂ) *
                  ((t * ‖1 + (t : ℂ) * n77_p9_W x‖ ^ 2 : ℝ) : ℂ)⁻¹ / ((2 : ℤ) : ℂ) := by
                push_cast; ring
              rw [← Complex.norm_real, e]; exact this
            have hmv : ‖n77_p9_f x l - n77_p9_f x lc‖ ≤ M * ‖l - lc‖ :=
              (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
                (fun t ht ↦ (hder t ht).1.hasDerivWithinAt) (fun t ht ↦ (hder t ht).2)
                ⟨hlc1, hlc2⟩ ⟨hl1, hl2⟩
            have hdist : ‖l - lc‖ ≤ ((Bl - Al : ℤ) : ℝ) / ((2 * n77_p9_cb_D : ℤ) : ℝ) := by
              rw [Real.norm_eq_abs, abs_le, hlc]
              rw [le_div_iff₀ hD] at hl2; rw [div_le_iff₀ hD] at hl1
              constructor
              · rw [← sub_nonneg]; push_cast; field_simp; nlinarith
              · rw [← sub_nonneg]; push_cast; field_simp; nlinarith
            have hM0 : 0 ≤ M := (norm_nonneg _).trans (hder lc ⟨hlc1, hlc2⟩).2
            have hfin := h
            unfold n77_p9_cb_fin at hfin
            rw [decide_eq_true_eq] at hfin
            have hfin' : (200 : ℝ) * (2 * n77_p9_cb_D * (F.re + F.rad) +
                (Bl - Al) * (nab Dl.re + nab Dl.im + Dl.rad)) ≤ -(2 * n77_p9_cb_D * S) := by
              exact_mod_cast hfin
            have h1 : n77_p9_f x l ≤ n77_p9_f x lc + M * ‖l - lc‖ := by
              have := (Real.norm_eq_abs _ ▸ hmv); linarith [le_abs_self (n77_p9_f x l -
                n77_p9_f x lc)]
            have h2 : M * ‖l - lc‖ ≤ M * (((Bl - Al : ℤ) : ℝ) / ((2 * n77_p9_cb_D : ℤ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hdist hM0
            have h3 : n77_p9_f x lc + M * (((Bl - Al : ℤ) : ℝ) / ((2 * n77_p9_cb_D : ℤ) : ℝ)) ≤
                -(1 / 200) := by
              have : (F.re + F.rad : ℝ) / S + M * (((Bl - Al : ℤ) : ℝ) /
                  ((2 * n77_p9_cb_D : ℤ) : ℝ)) ≤ -(1 / 200) := by
                simp only [M]
                push_cast
                have e : (F.re + F.rad : ℝ) / S + (((nab Dl.re : ℤ) : ℝ) + ((nab Dl.im : ℤ) : ℝ) +
                    Dl.rad) / S * ((Bl - Al) / (2 * n77_p9_cb_D)) =
                    (2 * n77_p9_cb_D * (F.re + F.rad) + (Bl - Al) * (((nab Dl.re : ℤ) : ℝ) +
                      ((nab Dl.im : ℤ) : ℝ) + Dl.rad)) / (2 * n77_p9_cb_D * S) := by
                  field_simp
                rw [e, div_le_iff₀ (by positivity)]
                linarith
              linarith
            linarith

lemma n77_p9_cb_tchk_sound : ∀ (f n cs : ℕ) (Ax Bx Al Bl : ℤ) (m : ℕ × ℕ),
    n77_p9_cb_tchk f n cs Ax Bx Al Bl = some m → ∀ x l : ℝ, (Ax : ℝ) / n77_p9_cb_D ≤ x →
      x ≤ (Bx : ℝ) / n77_p9_cb_D → (Al : ℝ) / n77_p9_cb_D ≤ l → l ≤ (Bl : ℝ) / n77_p9_cb_D →
      0 < x - n77_p9_u x ^ 2 → 0 < n77_p9_h x l ∨ n77_p9_f x l ≤ -(1 / 200)
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [n77_p9_cb_tchk] at h
  | f + 1, n, cs, Ax, Bx, Al, Bl, m, h, x, l, hx1, hx2, hl1, hl2, hq => by
    simp only [n77_p9_cb_tchk] at h
    split_ifs at h with h1 h2 h3 h4 h5
    · exact Or.inl (n77_p9_cb_boxH_sound h2 hx1 hx2 hl1 hl2 hq)
    · exact Or.inr (n77_p9_cb_boxF_sound h4 hx1 hx2 hl1 hl2 hq)
    · cases e : n77_p9_cb_tchk f (n / 4) cs Ax ((Ax + Bx) / 2) Al Bl with
      | none => simp [e] at h
      | some m' =>
        simp only [e] at h
        rcases le_total x ((((Ax + Bx) / 2 : ℤ) : ℝ) / n77_p9_cb_D) with hx | hx
        · exact n77_p9_cb_tchk_sound f _ _ _ _ _ _ _ e x l hx1 hx hl1 hl2 hq
        · exact n77_p9_cb_tchk_sound f _ _ _ _ _ _ _ h x l hx hx2 hl1 hl2 hq
    · cases e : n77_p9_cb_tchk f (n / 4) cs Ax Bx Al ((Al + Bl) / 2) with
      | none => simp [e] at h
      | some m' =>
        simp only [e] at h
        rcases le_total l ((((Al + Bl) / 2 : ℤ) : ℝ) / n77_p9_cb_D) with hl | hl
        · exact n77_p9_cb_tchk_sound f _ _ _ _ _ _ _ e x l hx1 hx2 hl1 hl hq
        · exact n77_p9_cb_tchk_sound f _ _ _ _ _ _ _ h x l hx1 hx2 hl hl2 hq

/-- A tree that passes the check: `h > 0` or `f ≤ −1/200` on its root box. -/
theorem n77_p9_cb_tree_sound {n cs : ℕ} {Ax Bx Al Bl : ℤ}
    (h : (n77_p9_cb_tchk 40 n cs Ax Bx Al Bl).isSome = true) {x l : ℝ}
    (hx1 : (Ax : ℝ) / n77_p9_cb_D ≤ x) (hx2 : x ≤ (Bx : ℝ) / n77_p9_cb_D)
    (hl1 : (Al : ℝ) / n77_p9_cb_D ≤ l) (hl2 : l ≤ (Bl : ℝ) / n77_p9_cb_D)
    (hq : 0 < x - n77_p9_u x ^ 2) : 0 < n77_p9_h x l ∨ n77_p9_f x l ≤ -(1 / 200) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h
  exact n77_p9_cb_tchk_sound _ _ _ _ _ _ _ _ hm x l hx1 hx2 hl1 hl2 hq

end MockTheta.N77
