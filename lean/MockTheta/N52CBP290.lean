module

public import MockTheta.N52CBP290T1
public import MockTheta.N52CBP290T2
public import MockTheta.N52CBP290T3
public import MockTheta.N52CBP290T4
public import MockTheta.N52CBP290T5
public import MockTheta.N52CBP290T6
public import MockTheta.N52CBP290T7
public import MockTheta.N52CBP290T8
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Lemma P290 (b), (c), (d) of v227: `ℒ′` is a line of descent

For `π/12 ≤ φ ≤ π/2`, with `Y = λ sin φ` and `X = 5π/3 + λ cos φ`, Lemma P290 (a) of v227 gives
`h(0) = h′(0) = 0` and

    h″(λ) = ¾cos φ + (cos φ·sinh Y − sin φ·sin X)/(4(cosh Y − cos X)).

Here `h″` is this explicit function (`n52_cb_H`) and `h` its double integral from `0`
(`n52_cb_h`, so `h(0) = h′(0) = 0`); the identification of `h` with `Re(e^{iφ}…)` of `Ψ` on `ℒ′`
(part (a), which needs the setting of Lemma P289) is not formalised.

* (b) `h″ ≥ 0.3·e^{−|λ|}` for `|λ| ≤ 20`: the certificate of `MockTheta.N52CBP290Ball`, with
  the eight trees of `MockTheta.N52CBP290T1` to `T8`.
* (c) `h″ ≥ −e^{−|Y|}/(2(1 − e^{−|Y|})²)` for `|Y| ≥ 0.7`: as in the text.
* (d) `h(λ) ≥ 0.1·min(λ², |λ|)`: comparison of `h` with explicit functions with smaller second
  derivative (`0.3(1 − λ)` on `[0, 1]`, `0.3e^{−λ}` on `[0, 20]`, `−0.51e^{−λ/4}` beyond `20`),
  for `λ ≥ 0` and, with `λ ↦ −λ`, for `λ ≤ 0`.
-/

@[expose] public section

open Set
open scoped Real

noncomputable section

namespace MockTheta.N52

/-- `h″(λ)` of Lemma P290 (a) of v227:
`¾cos φ + (cos φ·sinh Y − sin φ·sin X)/(4(cosh Y − cos X))`, `Y = λ sin φ`, `X = 5π/3 + λ cos φ`. -/
def n52_cb_H (φ l : ℝ) : ℝ :=
  3 / 4 * Real.cos φ + (Real.cos φ * Real.sinh (l * Real.sin φ) -
    Real.sin φ * Real.sin (5 * π / 3 + l * Real.cos φ)) /
    (4 * (Real.cosh (l * Real.sin φ) - Real.cos (5 * π / 3 + l * Real.cos φ)))

/-- `h(λ) = ∫₀^λ ∫₀^t h″(s) ds dt` (`h(0) = h′(0) = 0`). -/
def n52_cb_h (φ l : ℝ) : ℝ := ∫ t in (0 : ℝ)..l, ∫ s in (0 : ℝ)..t, n52_cb_H φ s

lemma n52_cb_cos53 : Real.cos (5 * π / 3) = 1 / 2 := by
  rw [show 5 * π / 3 = -(π / 3) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg,
    Real.cos_pi_div_three]

lemma n52_cb_den_pos {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    0 < Real.cosh (l * Real.sin φ) - Real.cos (5 * π / 3 + l * Real.cos φ) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [n52_cb_cos53]; norm_num
  · have := Real.one_lt_cosh.2 (mul_ne_zero hl hs.ne')
    linarith [Real.cos_le_one (5 * π / 3 + l * Real.cos φ)]

lemma n52_cb_sin_pos {φ : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) : 0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma n52_cb_sin_ge {φ : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) : 1 / 4 ≤ Real.sin φ := by
  have hp3 := Real.pi_gt_d2
  have hp4 := Real.pi_lt_d2
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h1
  have hc := Real.sin_ge_sub_cube (x := π / 12) (by positivity)
  have a : 0.2616 ≤ π / 12 := by linarith
  have b : (π / 12) ^ 3 ≤ 0.2625 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  norm_num at b
  linarith

/-- `F(φ, λ) > 0` for `π/12 ≤ φ ≤ π/2` and `|λ| ≤ 20`: the eight certified trees. -/
theorem n52_cb_F_pos {φ l : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) (h3 : |l| ≤ 20) :
    0 < n52_cb_F φ l := by
  have hp := Real.pi_pos
  have r1 : 1 / 12 ≤ φ / π := by rw [le_div_iff₀ hp]; linarith
  have r2 : φ / π ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨l1, l2⟩ := abs_le.1 h3
  have hDP : (n52_cb_DP : ℝ) = 12582912 := by norm_num [n52_cb_DP]
  have hDL : (n52_cb_DL : ℝ) = 1048576 := by norm_num [n52_cb_DL]
  have key : ∀ {n : ℕ} {Ap Bp Al Bl : ℤ}, (n52_cb_tchk 40 n Ap Bp Al Bl).isSome = true →
      (Ap : ℝ) / 12582912 ≤ φ / π → φ / π ≤ (Bp : ℝ) / 12582912 → (Al : ℝ) / 1048576 ≤ l →
      l ≤ (Bl : ℝ) / 1048576 → 0 < n52_cb_F φ l := by
    intro n Ap Bp Al Bl h a b c d
    rw [← hDP] at a b
    rw [← hDL] at c d
    exact n52_cb_tree_sound h a b c d
  rcases le_total (φ / π) (7 / 24) with hr | hr <;>
    rcases le_total l 0 with h0 | h0
  · rcases le_total l (-10) with hl | hl
    · exact key n52_cb_tree1 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    · exact key n52_cb_tree2 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
  · rcases le_total l 10 with hl | hl
    · exact key n52_cb_tree3 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    · exact key n52_cb_tree4 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
  · rcases le_total l (-10) with hl | hl
    · exact key n52_cb_tree5 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    · exact key n52_cb_tree6 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
  · rcases le_total l 10 with hl | hl
    · exact key n52_cb_tree7 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    · exact key n52_cb_tree8 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)

/-- **Lemma P290 (b)** of v227: `h″(λ) ≥ 0.3·e^{−|λ|}` for `π/12 ≤ φ ≤ π/2`, `|λ| ≤ 20`.

[formalises: v227 Lemma P290 (b)]

Scope: `h″` is the explicit right side of part (a) (`n52_cb_H`); the identity of part (a) with
the function `h` of the text is not formalised. The proof is that of the text: `F > 0` after
multiplication by `4(cosh Y − cos X)`, certified on 2976 boxes (instead of 2865) with the ball
arithmetic of `QSeries.Ball` in the kernel (`n52_cb_F_pos`). -/
theorem n52_cb_P290b {φ l : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) (h3 : |l| ≤ 20) :
    0.3 * Real.exp (-|l|) ≤ n52_cb_H φ l := by
  have hF := n52_cb_F_pos h1 h2 h3
  have hD := n52_cb_den_pos (n52_cb_sin_pos h1 h2) l
  have e : n52_cb_H φ l - 0.3 * Real.exp (-|l|) = n52_cb_F φ l /
      (4 * (Real.cosh (l * Real.sin φ) - Real.cos (5 * π / 3 + l * Real.cos φ))) := by
    have h4D : 4 * (Real.cosh (l * Real.sin φ) - Real.cos (5 * π / 3 + l * Real.cos φ)) ≠ 0 :=
      (mul_pos four_pos hD).ne'
    rw [eq_div_iff h4D]
    simp only [n52_cb_H]
    rw [sub_mul, add_mul, div_mul_cancel₀ _ h4D]
    simp only [n52_cb_F, Real.sinh_eq, Real.cosh_eq]
    ring
  have : 0 ≤ n52_cb_H φ l - 0.3 * Real.exp (-|l|) := by rw [e]; positivity
  linarith

/-- **Lemma P290 (c)** of v227: `h″(λ) ≥ −e^{−|Y|}/(2(1 − e^{−|Y|})²)` whenever `|Y| ≥ 0.7`.

[formalises: v227 Lemma P290 (c)]

Scope: `h″` is the explicit right side of part (a) (`n52_cb_H`), `Y = λ sin φ`, and
`π/12 ≤ φ ≤ π/2` (the range of the lemma); the proof is that of the text. -/
theorem n52_cb_P290c {φ l : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2)
    (hY : 0.7 ≤ |l * Real.sin φ|) :
    -(Real.exp (-|l * Real.sin φ|) / (2 * (1 - Real.exp (-|l * Real.sin φ|)) ^ 2)) ≤
      n52_cb_H φ l := by
  have hs := n52_cb_sin_pos h1 h2
  have hc : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩
  set Y := l * Real.sin φ with hYdef
  set X := 5 * π / 3 + l * Real.cos φ
  have hD := n52_cb_den_pos hs l
  rw [← hYdef] at hD
  set a := |Y|
  have ha : 0.7 ≤ a := hY
  set u := Real.exp (-a)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := by
    have := Real.exp_lt_exp.2 (show -a < 0 by linarith); rwa [Real.exp_zero] at this
  have hcosh : Real.cosh Y = (1 / u + u) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    change (Real.exp a + Real.exp (-a)) / 2 = _
    simp only [u, Real.exp_neg]
    field_simp
  set E := Real.cosh Y - 1
  have hE : E = (1 - u) ^ 2 / (2 * u) := by
    simp only [E]; rw [hcosh]; field_simp; ring
  have hE0 : 0 < E := by
    rw [hE]; exact div_pos (by nlinarith) (by positivity)
  have hDE : E ≤ Real.cosh Y - Real.cos X := by
    simp only [E]; linarith [Real.cos_le_one X]
  have htarget : -(u / (2 * (1 - u) ^ 2)) = -(1 / (4 * E)) := by
    rw [hE]; field_simp; ring
  rw [htarget]
  -- the term with `sin X`
  have hA : -(1 / (4 * E)) ≤ -(Real.sin φ * Real.sin X) / (4 * (Real.cosh Y - Real.cos X)) := by
    have hss : Real.sin φ * Real.sin X ≤ 1 := by
      have := Real.sin_le_one φ
      have := Real.neg_one_le_sin X
      have := Real.sin_le_one X
      nlinarith [Real.sin_pos_of_pos_of_lt_pi (x := φ) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the term with `cos φ`
  have hB : 0 ≤ 3 / 4 * Real.cos φ + Real.cos φ * Real.sinh Y /
      (4 * (Real.cosh Y - Real.cos X)) := by
    rcases le_total 0 Y with hY0 | hY0
    · have : 0 ≤ Real.sinh Y := Real.sinh_nonneg_iff.2 hY0
      positivity
    · have hsh : Real.sinh Y = (u - 1 / u) / 2 := by
        rw [Real.sinh_eq]
        simp only [u, a, abs_of_nonpos hY0, Real.exp_neg]
        field_simp
      have h2u : 2 ≤ 1 / u := by
        have h07 : 2 ≤ Real.exp 0.7 := by
          have := Real.sum_le_exp_of_nonneg (x := 0.7) (by norm_num) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have : Real.exp 0.7 ≤ Real.exp a := Real.exp_le_exp.2 ha
        simp only [u, Real.exp_neg, one_div, inv_inv]
        linarith
      have h3 : 0 ≤ 3 * E + Real.sinh Y := by
        rw [hE, hsh]
        set t := 1 / u
        have ht : u = 1 / t := by simp [t]
        rw [ht]
        have ht0 : 0 < t := by positivity
        field_simp
        nlinarith
      have hsh0 : Real.sinh Y ≤ 0 := Real.sinh_nonpos_iff.2 hY0
      have k1 : Real.cos φ * Real.sinh Y / (4 * E) ≤
          Real.cos φ * Real.sinh Y / (4 * (Real.cosh Y - Real.cos X)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonpos_left (by linarith) (mul_nonpos_of_nonneg_of_nonpos hc hsh0)
      have k2 : 0 ≤ 3 / 4 * Real.cos φ + Real.cos φ * Real.sinh Y / (4 * E) := by
        have : 3 / 4 * Real.cos φ + Real.cos φ * Real.sinh Y / (4 * E) =
            Real.cos φ * (3 * E + Real.sinh Y) / (4 * E) := by field_simp
        rw [this]; positivity
      linarith
  have e : n52_cb_H φ l = (3 / 4 * Real.cos φ + Real.cos φ * Real.sinh Y /
      (4 * (Real.cosh Y - Real.cos X))) +
      -(Real.sin φ * Real.sin X) / (4 * (Real.cosh Y - Real.cos X)) := by
    simp only [n52_cb_H]; ring
  rw [e]
  linarith

/-! ### Part (d) -/

/-- Comparison: `f″ ≥ c″` on `[a, b]` with `f ≥ c`, `f′ ≥ c′` at `a` give `f′ ≥ c′` and `f ≥ c`
on `[a, b]`. -/
lemma n52_cb_cmp {f f' g c c' c'' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (g x) x) (hc : ∀ x, HasDerivAt c (c' x) x)
    (hc' : ∀ x, HasDerivAt c' (c'' x) x) (ha : c a ≤ f a) (ha' : c' a ≤ f' a)
    (hg : ∀ x ∈ Icc a b, c'' x ≤ g x) : ∀ x ∈ Icc a b, c' x ≤ f' x ∧ c x ≤ f x := by
  have m1 : MonotoneOn (fun x ↦ f' x - c' x) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x _ ↦ ((hf' x).sub (hc' x)).continuousAt.continuousWithinAt)
      (fun x _ ↦ ((hf' x).sub (hc' x)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x ↦ f' x - c' x) (g x - c'' x) x := (hf' x).sub (hc' x)
    rw [hd.deriv]
    linarith [hg x ⟨hx.1.le, hx.2.le⟩]
  have d1 : ∀ x ∈ Icc a b, c' x ≤ f' x := by
    intro x hx
    have := m1 ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
    simp only at this; linarith
  have m2 : MonotoneOn (fun x ↦ f x - c x) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x _ ↦ ((hf x).sub (hc x)).continuousAt.continuousWithinAt)
      (fun x _ ↦ ((hf x).sub (hc x)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x ↦ f x - c x) (f' x - c' x) x := (hf x).sub (hc x)
    rw [hd.deriv]
    linarith [d1 x ⟨hx.1.le, hx.2.le⟩]
  intro x hx
  refine ⟨d1 x hx, ?_⟩
  have := m2 ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  simp only at this; linarith

lemma n52_cb_exp_neg5 : Real.exp (-5) ≤ 0.0068 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : 147.1 ≤ Real.exp 5 := by
    rw [e]
    have : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h.le 5
    norm_num at this ⊢; linarith
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

/-- The comparison argument of part (d) for `λ ≥ 0`. -/
lemma n52_cb_core {f f' g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (g x) x) (h0 : f 0 = 0) (h0' : f' 0 = 0)
    (hg1 : ∀ x, 0 ≤ x → x ≤ 20 → 0.3 * Real.exp (-x) ≤ g x)
    (hg2 : ∀ x, 20 ≤ x → -(0.51 * Real.exp (-(x / 4))) ≤ g x) :
    ∀ x, 0 ≤ x → 0.1 * min (x ^ 2) x ≤ f x := by
  intro x hx
  -- on `[0, 1]`
  have hA := n52_cb_cmp (a := 0) (b := 1) hf hf'
    (c := fun x ↦ 0.3 * (x ^ 2 / 2 - x ^ 3 / 6)) (c' := fun x ↦ 0.3 * (x - x ^ 2 / 2))
    (c'' := fun x ↦ 0.3 * (1 - x))
    (fun x ↦ by
      have := (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 6)).const_mul
        (0.3 : ℝ)
      convert this using 1; push_cast; ring)
    (fun x ↦ by
      have := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).const_mul (0.3 : ℝ)
      convert this using 1
      · simp
      · ring)
    (by simp [h0]) (by simp [h0'])
    (fun x hx ↦ by
      have := hg1 x hx.1 (by linarith [hx.2])
      have := Real.add_one_le_exp (-x)
      linarith)
  -- on `[0, 20]`
  have hB := n52_cb_cmp (a := 0) (b := 20) hf hf'
    (c := fun x ↦ 0.3 * (x - 1 + Real.exp (-x))) (c' := fun x ↦ 0.3 * (1 - Real.exp (-x)))
    (c'' := fun x ↦ 0.3 * Real.exp (-x))
    (fun x ↦ by
      have := (((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).add
        ((hasDerivAt_neg x).exp)).const_mul (0.3 : ℝ)
      convert this using 1
      · simp
      · ring)
    (fun x ↦ by
      have := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_neg x).exp)).const_mul (0.3 : ℝ)
      convert this using 1; simp)
    (by simp [h0]) (by simp [h0'])
    (fun x hx ↦ hg1 x hx.1 hx.2)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hem1 : Real.exp (-1) ≤ 0.3679 ∧ 0.3678 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    constructor
    · rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
    · rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; norm_num; linarith
  rcases le_total x 1 with h1 | h1
  · obtain ⟨-, hc⟩ := hA x ⟨hx, h1⟩
    rw [min_eq_left (by nlinarith)]
    nlinarith
  rw [min_eq_right (by nlinarith)]
  rcases le_total x 20 with h20 | h20
  · obtain ⟨-, hc⟩ := hB x ⟨hx, h20⟩
    have ht : Real.exp (-1) * (2 - x) ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (1 - x)
      have e : Real.exp (-x) = Real.exp (-1) * Real.exp (1 - x) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      nlinarith [Real.exp_pos (-1)]
    nlinarith
  -- beyond `20`
  obtain ⟨hB1, hB2⟩ := hB 20 ⟨by norm_num, le_rfl⟩
  have h5 := n52_cb_exp_neg5
  have h20e : Real.exp (-20) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by norm_num)
  have hC := n52_cb_cmp (a := 20) (b := x) hf hf'
    (c := fun y ↦ 0.3 * (20 - 1 + Real.exp (-20)) + 0.3 * (1 - Real.exp (-20)) * (y - 20) -
      8.16 * (Real.exp (-(y / 4)) - Real.exp (-5)) - 2.04 * Real.exp (-5) * (y - 20))
    (c' := fun y ↦ 0.3 * (1 - Real.exp (-20)) + 2.04 * Real.exp (-(y / 4)) -
      2.04 * Real.exp (-5))
    (c'' := fun y ↦ -(0.51 * Real.exp (-(y / 4))))
    (fun y ↦ by
      have := (((((hasDerivAt_id y).sub (hasDerivAt_const y (20 : ℝ))).const_mul
        (0.3 * (1 - Real.exp (-20)))).const_add (0.3 * (20 - 1 + Real.exp (-20)))).sub
        ((((hasDerivAt_id y).div_const 4).neg.exp.sub
          (hasDerivAt_const y (Real.exp (-5)))).const_mul (8.16 : ℝ))).sub
        (((hasDerivAt_id y).sub (hasDerivAt_const y (20 : ℝ))).const_mul (2.04 * Real.exp (-5)))
      convert this using 1
      · funext z; simp only [Pi.sub_apply, Pi.neg_apply, id]
      · simp; ring)
    (fun y ↦ by
      have := ((((hasDerivAt_id y).div_const 4).neg.exp.const_mul (2.04 : ℝ)).const_add
        (0.3 * (1 - Real.exp (-20)))).sub (hasDerivAt_const y (2.04 * Real.exp (-5)))
      convert this using 1
      · funext z; simp only [Pi.sub_apply, Pi.neg_apply, id]
      · simp; ring)
    (by norm_num; linarith) (by norm_num; linarith)
    (fun y hy ↦ hg2 y hy.1)
  obtain ⟨-, hc⟩ := hC x ⟨h20, le_rfl⟩
  have hx4 : Real.exp (-(x / 4)) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
  nlinarith [Real.exp_pos (-20)]

lemma n52_cb_H_cont {φ : ℝ} (hs : 0 < Real.sin φ) : Continuous (n52_cb_H φ) := by
  have hD := n52_cb_den_pos hs
  have cN : Continuous (fun l ↦ Real.cos φ * Real.sinh (l * Real.sin φ) -
      Real.sin φ * Real.sin (5 * π / 3 + l * Real.cos φ)) := by fun_prop
  have cD : Continuous (fun l ↦ 4 * (Real.cosh (l * Real.sin φ) -
      Real.cos (5 * π / 3 + l * Real.cos φ))) := by fun_prop
  exact continuous_const.add (cN.div cD fun l ↦ (mul_pos four_pos (hD l)).ne')

/-- `h″ ≥ −0.51·e^{−|λ|/4}` for `|λ| ≥ 20` (from (c)). -/
lemma n52_cb_H_far {φ l : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) (hl : 20 ≤ |l|) :
    -(0.51 * Real.exp (-(|l| / 4))) ≤ n52_cb_H φ l := by
  have hs4 := n52_cb_sin_ge h1 h2
  have hs := n52_cb_sin_pos h1 h2
  have hY : |l| / 4 ≤ |l * Real.sin φ| := by
    rw [abs_mul, abs_of_pos hs]; nlinarith [abs_nonneg l]
  have hc := n52_cb_P290c (l := l) h1 h2 (by linarith)
  set a := |l * Real.sin φ|
  set u := Real.exp (-a)
  have hu0 : 0 < u := Real.exp_pos _
  have hu5 : u ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
  have hu4 : u ≤ Real.exp (-(|l| / 4)) := Real.exp_le_exp.2 (by linarith)
  have h5 := n52_cb_exp_neg5
  have hq : u / (2 * (1 - u) ^ 2) ≤ 0.51 * u := by
    have h1u : (0.9932 : ℝ) ^ 2 ≤ (1 - u) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1u hu0.le]
  linarith

/-- **Lemma P290 (d)** of v227: `h(λ) ≥ 0.1·min(λ², |λ|)` for all real `λ` (`π/12 ≤ φ ≤ π/2`).

[formalises: v227 Lemma P290 (d)]

Scope: `h(λ) = ∫₀^λ ∫₀^t h″(s) ds dt` with the explicit `h″` of part (a) (`n52_cb_H`); that this is
the function `h` of the text (`h(0) = h′(0) = 0` and the formula of (a)) is part (a), which is not
formalised. The proof follows the text through (b) and (c), written as comparisons of second
derivatives on `[0, 1]`, `[0, 20]` and `[20, ∞)` (and the same for `−λ`). -/
theorem n52_cb_P290d {φ : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) (l : ℝ) :
    0.1 * min (l ^ 2) |l| ≤ n52_cb_h φ l := by
  have hs := n52_cb_sin_pos h1 h2
  have hH := n52_cb_H_cont hs
  set k : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, n52_cb_H φ s
  have hk : ∀ x, HasDerivAt k (n52_cb_H φ x) x := fun x ↦
    (hH.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun x ↦ (hk x).continuousAt
  have hh : ∀ x, HasDerivAt (n52_cb_h φ) (k x) x := fun x ↦
    (hkc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h0 : n52_cb_h φ 0 = 0 := by simp [n52_cb_h]
  have k0 : k 0 = 0 := by simp [k]
  rcases le_total 0 l with hl | hl
  · have := n52_cb_core hh hk h0 k0
      (fun x hx _ ↦ by
        have := n52_cb_P290b h1 h2 (l := x) (by rw [abs_of_nonneg hx]; linarith)
        rwa [abs_of_nonneg hx] at this)
      (fun x hx ↦ by
        have := n52_cb_H_far h1 h2 (l := x) (by rw [abs_of_nonneg (by linarith)]; exact hx)
        rwa [abs_of_nonneg (by linarith)] at this) l hl
    rwa [abs_of_nonneg hl]
  · have hf : ∀ x, HasDerivAt (fun y ↦ n52_cb_h φ (-y)) (-k (-x)) x := fun x ↦ by
      have := (hh (-x)).comp x (hasDerivAt_neg x)
      convert this using 1 <;> first | rfl | ring
    have hf' : ∀ x, HasDerivAt (fun y ↦ -k (-y)) (n52_cb_H φ (-x)) x := fun x ↦ by
      have := ((hk (-x)).comp x (hasDerivAt_neg x)).neg
      convert this using 1 <;> first | rfl | ring
    have := n52_cb_core hf hf' (by simp [h0]) (by simp [k0])
      (fun x hx _ ↦ by
        have := n52_cb_P290b h1 h2 (l := -x) (by rw [abs_neg, abs_of_nonneg hx]; linarith)
        rwa [abs_neg, abs_of_nonneg hx] at this)
      (fun x hx ↦ by
        have := n52_cb_H_far h1 h2 (l := -x)
          (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hx)
        rwa [abs_neg, abs_of_nonneg (by linarith)] at this) (-l) (by linarith)
    simp only [neg_neg, neg_sq] at this
    rwa [abs_of_nonpos hl]

/-- Lemma P290 (b), (c), (d) of v227 together.

[formalises: v227 Lemma P290 (b and c and d)]

Scope: as in `n52_cb_P290b`, `n52_cb_P290c`, `n52_cb_P290d`: `h″` is the explicit right side of
part (a) and `h` its double integral from `0`; part (a) itself (the identity with the function
`h` of the text) is not formalised. -/
theorem n52_cb_P290bcd {φ : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) :
    (∀ l, |l| ≤ 20 → 0.3 * Real.exp (-|l|) ≤ n52_cb_H φ l) ∧
    (∀ l, 0.7 ≤ |l * Real.sin φ| →
      -(Real.exp (-|l * Real.sin φ|) / (2 * (1 - Real.exp (-|l * Real.sin φ|)) ^ 2)) ≤
        n52_cb_H φ l) ∧
    (∀ l, 0.1 * min (l ^ 2) |l| ≤ n52_cb_h φ l) :=
  ⟨fun _ h ↦ n52_cb_P290b h1 h2 h, fun _ h ↦ n52_cb_P290c h1 h2 h, n52_cb_P290d h1 h2⟩

end MockTheta.N52
