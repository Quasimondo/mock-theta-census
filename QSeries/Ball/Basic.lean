module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Ball arithmetic in `ℂ`, checked by the kernel

A ball (`CBall`) has centre `(re + im·i)/S` and radius `rad/S`, with integers `re`, `im`, `rad`
and the fixed scale `S = 2⁶⁴`. Every operation comes with a lemma: if `z` lies in the ball `x`
(and `w` in `y`), then the result of the operation on `z` (and `w`) lies in the computed ball.
A numerical claim is then a `Bool` computation on integers, which `decide +kernel` evaluates in the
kernel: no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

This file: the operations `add`, `neg`, `mul` (and `mulG`, with given bounds on the centres),
division by a positive integer `divInt`, multiplication by `i`, conjugation, rationals, `π`, and
the checks `absGe` (`‖w‖ ≥ q/S`) and `absLe` (`‖w‖ ≤ q/S`) on a ball. Power series (`exp`,
`Σ z^{j+1}/(j+1)^e`, polynomials) are in `QSeries.Ball.Series`.

The scale is fixed, so the precision is about `2⁻⁶⁴` per operation (each rounding adds `2/S` or
`3/S` to the radius); this is a proof of concept of certified numerics in the kernel rather than
an arbitrary-precision library.

Source: the mock theta census formalisation (`MockTheta/Ball.lean`, `MockTheta/BallF.lean`), where
it certifies the zero count of Lemmas P240 and P241 of v210 there.
-/

@[expose] public section

open Complex Finset

namespace QSeries.Ball

/-- The scale `2⁶⁴` of the fixed-point numbers. -/
def S : ℤ := 18446744073709551616

/-- A ball in `ℂ`: centre `(re + im·i)/S`, radius `rad/S`. -/
structure CBall where
  re : ℤ
  im : ℤ
  rad : ℤ

/-- `|n|` as an integer, by `natAbs`. -/
def nab (n : ℤ) : ℤ := (n.natAbs : ℤ)

namespace CBall

/-- The centre of a ball. -/
noncomputable def c (x : CBall) : ℂ := ⟨(x.re : ℝ) / S, (x.im : ℝ) / S⟩

/-- `z` lies in the ball `x`. -/
def Mem (z : ℂ) (x : CBall) : Prop := ‖z - x.c‖ ≤ (x.rad : ℝ) / S

/-- The ball `{0}`. -/
def zero : CBall := ⟨0, 0, 0⟩

/-- The ball `{1}`. -/
def one : CBall := ⟨S, 0, 0⟩

/-- The sum of two balls. -/
def add (x y : CBall) : CBall := ⟨x.re + y.re, x.im + y.im, x.rad + y.rad⟩

/-- The negative of a ball. -/
def neg (x : CBall) : CBall := ⟨-x.re, -x.im, x.rad⟩

/-- The product, given bounds `kx/S`, `ky/S` for the norms of the centres. -/
def mulG (x y : CBall) (kx ky : ℤ) : CBall :=
  ⟨(x.re * y.re - x.im * y.im) / S, (x.re * y.im + x.im * y.re) / S,
    (kx * y.rad + ky * x.rad + x.rad * y.rad) / S + 3⟩

/-- The product of two balls. -/
def mul (x y : CBall) : CBall := mulG x y (nab x.re + nab x.im) (nab y.re + nab y.im)

/-- Division by a positive integer `d`. -/
def divInt (x : CBall) (d : ℤ) : CBall := ⟨x.re / d, x.im / d, x.rad / d + 3⟩

end CBall

open CBall

/-! ### Rounding -/

lemma S_pos : (0 : ℝ) < S := by norm_num [S]

lemma S_pos' : (0 : ℤ) < S := by norm_num [S]

lemma nab_cast (n : ℤ) : ((nab n : ℤ) : ℝ) = |(n : ℝ)| := by
  rw [nab, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]

/-- Floor division by `d > 0`: `n/d − 1 < ⌊n/d⌋ ≤ n/d`. -/
lemma fdiv_bounds (n d : ℤ) (hd : 0 < d) :
    (((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d) ∧ ((n : ℝ) / d < ((n / d : ℤ) : ℝ) + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : n / d * d ≤ n := Int.ediv_mul_le n hd.ne'
  have h2 : n < (n / d + 1) * d := Int.lt_ediv_add_one_mul_self n hd
  constructor
  · rw [le_div_iff₀ hd']; exact_mod_cast h1
  · rw [div_lt_iff₀ hd']; exact_mod_cast h2

lemma round_err (n d : ℤ) (hd : 0 < d) :
    |(n : ℝ) / (d * S) - ((n / d : ℤ) : ℝ) / S| ≤ 1 / S := by
  obtain ⟨h1, h2⟩ := fdiv_bounds n d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (n : ℝ) / (d * S) - ((n / d : ℤ) : ℝ) / S = ((n : ℝ) / d - ((n / d : ℤ) : ℝ)) / S by
    field_simp, abs_div, abs_of_pos S_pos, div_le_div_iff_of_pos_right S_pos, abs_le]
  constructor <;> linarith

/-- Rounding both coordinates of `(a + b·i)/(dS)` costs at most `2/S`. -/
lemma norm_round (a b d : ℤ) (hd : 0 < d) :
    ‖(⟨(a : ℝ) / (d * S), (b : ℝ) / (d * S)⟩ : ℂ) -
      ⟨((a / d : ℤ) : ℝ) / S, ((b / d : ℤ) : ℝ) / S⟩‖ ≤ 2 / S := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := round_err a d hd
  have h2 := round_err b d hd
  simp only [sub_re, sub_im]
  calc _ ≤ 1 / (S : ℝ) + 1 / S := add_le_add h1 h2
    _ = 2 / S := by ring

lemma norm_c_le (x : CBall) : ‖x.c‖ ≤ ((nab x.re + nab x.im : ℤ) : ℝ) / S := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp only [c, Int.cast_add, nab_cast, add_div, abs_div, abs_of_pos S_pos]

lemma rad_nonneg {z : ℂ} {x : CBall} (h : Mem z x) : (0 : ℝ) ≤ x.rad := by
  have := (norm_nonneg _).trans h
  rwa [le_div_iff₀ S_pos, zero_mul] at this

/-! ### The operations -/

lemma mem_zero : Mem 0 zero := by simp [Mem, zero, c, Complex.ext_iff]

lemma mem_one : Mem 1 one := by
  have : one.c = 1 := by
    apply Complex.ext <;> simp [one, c, S_pos.ne']
  unfold Mem
  rw [this, sub_self, norm_zero]
  simp [one]

lemma mem_add {z w : ℂ} {x y : CBall} (hz : Mem z x) (hw : Mem w y) : Mem (z + w) (add x y) := by
  unfold Mem at *
  have hc : (add x y).c = x.c + y.c := by apply Complex.ext <;> simp [add, c, add_div]
  rw [hc, show z + w - (x.c + y.c) = (z - x.c) + (w - y.c) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hz hw).trans (le_of_eq ?_))
  simp [add, add_div]

lemma mem_neg {z : ℂ} {x : CBall} (hz : Mem z x) : Mem (-z) (neg x) := by
  unfold Mem at *
  have hc : (neg x).c = -x.c := by apply Complex.ext <;> simp [neg, c, neg_div]
  rw [hc, show -z - -x.c = -(z - x.c) by ring, norm_neg]
  simpa [neg] using hz

lemma mem_mulG {z w : ℂ} {x y : CBall} (hz : Mem z x) (hw : Mem w y) {kx ky : ℤ}
    (e1 : ‖x.c‖ ≤ (kx : ℝ) / S) (e2 : ‖y.c‖ ≤ (ky : ℝ) / S) : Mem (z * w) (mulG x y kx ky) := by
  have rx := rad_nonneg hz
  have ry := rad_nonneg hw
  unfold Mem at *
  set M : ℤ := kx * y.rad + ky * x.rad + x.rad * y.rad
  have hS := S_pos
  have hxy : x.c * y.c = ⟨((x.re * y.re - x.im * y.im : ℤ) : ℝ) / (S * S),
      ((x.re * y.im + x.im * y.re : ℤ) : ℝ) / (S * S)⟩ := by
    apply Complex.ext <;> simp [c] <;> field_simp
  have hr := norm_round (x.re * y.re - x.im * y.im) (x.re * y.im + x.im * y.re) S S_pos'
  rw [← hxy] at hr
  have hmc : (mulG x y kx ky).c = ⟨(((x.re * y.re - x.im * y.im) / S : ℤ) : ℝ) / S,
      (((x.re * y.im + x.im * y.re) / S : ℤ) : ℝ) / S⟩ := rfl
  rw [← hmc] at hr
  have hzw : ‖z * w - x.c * y.c‖ ≤ (M : ℝ) / (S * S) := by
    rw [show z * w - x.c * y.c = (z - x.c) * y.c + x.c * (w - y.c) + (z - x.c) * (w - y.c) by
      ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have t1 := mul_le_mul hz e2 (norm_nonneg _) (div_nonneg rx hS.le)
    have hN : (0 : ℝ) ≤ (kx : ℝ) / S := (norm_nonneg _).trans e1
    have t2 := mul_le_mul e1 hw (norm_nonneg _) hN
    have t3 := mul_le_mul hz hw (norm_nonneg _) (div_nonneg rx hS.le)
    refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
    simp only [M, Int.cast_add, Int.cast_mul]
    field_simp
    ring
  obtain ⟨-, hM⟩ := fdiv_bounds M S S_pos'
  have hmr : ((mulG x y kx ky).rad : ℝ) = ((M / S : ℤ) : ℝ) + 3 := by simp [mulG, M]
  calc ‖z * w - (mulG x y kx ky).c‖ ≤ ‖z * w - x.c * y.c‖ + ‖x.c * y.c - (mulG x y kx ky).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (M : ℝ) / (S * S) + 2 / S := add_le_add hzw hr
    _ ≤ ((mulG x y kx ky).rad : ℝ) / S := by
        rw [hmr, show (M : ℝ) / (S * S) = (M : ℝ) / S / S by rw [div_div]]
        rw [← add_div, div_le_div_iff_of_pos_right hS]
        linarith

lemma mem_mul {z w : ℂ} {x y : CBall} (hz : Mem z x) (hw : Mem w y) : Mem (z * w) (mul x y) :=
  mem_mulG hz hw (norm_c_le x) (norm_c_le y)

lemma mem_divInt {z : ℂ} {x : CBall} (hz : Mem z x) {d : ℤ} (hd : 0 < d) :
    Mem (z / d) (divInt x d) := by
  have rx := rad_nonneg hz
  unfold Mem at *
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hxd : x.c / d = ⟨(x.re : ℝ) / (d * S), (x.im : ℝ) / (d * S)⟩ := by
    apply Complex.ext <;> simp [c] <;>
      field_simp
  have hr := norm_round x.re x.im d hd
  rw [← hxd] at hr
  have hdc : (divInt x d).c = ⟨((x.re / d : ℤ) : ℝ) / S, ((x.im / d : ℤ) : ℝ) / S⟩ := rfl
  rw [← hdc] at hr
  have h1 : ‖z / d - x.c / d‖ ≤ (x.rad : ℝ) / d / S := by
    rw [← sub_div, norm_div, Complex.norm_intCast, abs_of_pos hd', div_div, mul_comm,
      ← div_div]
    gcongr
  obtain ⟨-, hM⟩ := fdiv_bounds x.rad d hd
  calc ‖z / d - (divInt x d).c‖ ≤ ‖z / d - x.c / d‖ + ‖x.c / d - (divInt x d).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (x.rad : ℝ) / d / S + 2 / S := add_le_add h1 hr
    _ ≤ ((divInt x d).rad : ℝ) / S := by
        rw [← add_div, div_le_div_iff_of_pos_right hS]
        simp only [divInt, Int.cast_add, Int.cast_ofNat]
        linarith

/-! ### More operations -/

/-- Multiplication by `i`. -/
def mulI (x : CBall) : CBall := ⟨-x.im, x.re, x.rad⟩

lemma mem_mulI {z : ℂ} {x : CBall} (hz : Mem z x) : Mem (I * z) (mulI x) := by
  unfold Mem at *
  have hc : (mulI x).c = I * x.c := by apply Complex.ext <;> simp [mulI, c, neg_div]
  rw [hc, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  simpa [mulI] using hz

/-- Complex conjugation. -/
def conjB (x : CBall) : CBall := ⟨x.re, -x.im, x.rad⟩

lemma mem_conj {z : ℂ} {x : CBall} (hz : Mem z x) : Mem ((starRingEnd ℂ) z) (conjB x) := by
  unfold Mem at *
  have hc : (conjB x).c = (starRingEnd ℂ) x.c := by
    apply Complex.ext <;> simp [conjB, c, neg_div]
  rw [hc, ← map_sub, Complex.norm_conj]
  simpa [conjB] using hz

/-- The rational `p/q` (`q > 0`). -/
def ofRat (p q : ℤ) : CBall := ⟨p * S / q, 0, 1⟩

lemma mem_ofRat (p : ℤ) {q : ℤ} (hq : 0 < q) : Mem ((p : ℂ) / q) (ofRat p q) := by
  unfold Mem
  have hS := S_pos
  obtain ⟨h1, h2⟩ := fdiv_bounds (p * S) q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : (p : ℂ) / q - (ofRat p q).c = (((p : ℝ) / q - ((p * S / q : ℤ) : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ofRat, c]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have e : (p : ℝ) / q = ((p * S : ℤ) : ℝ) / q / S := by push_cast; field_simp
  rw [e]
  simp only [ofRat, Int.cast_one]
  constructor
  · rw [← sub_div, le_div_iff₀ hS]
    have : -(1 / (S : ℝ)) * S = -1 := by field_simp
    linarith
  · rw [← sub_div, div_le_div_iff_of_pos_right hS]; linarith

/-- `π` as a ball (from `3.14159265358979323846 < π < 3.14159265358979323847`). -/
def piB : CBall := ⟨57952155664616982739, 0, 2⟩

lemma mem_pi : Mem (Real.pi : ℂ) piB := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold Mem
  have : (Real.pi : ℂ) - piB.c = ((Real.pi - 57952155664616982739 / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [piB, c]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [piB, S]
  constructor <;> push_cast <;> linarith

/-! ### Checks -/

/-- `|w| ≥ q/S` for every `w` of the ball. -/
def absGe (x : CBall) (q : ℤ) : Bool :=
  decide (0 ≤ q + x.rad ∧ (q + x.rad) ^ 2 ≤ x.re ^ 2 + x.im ^ 2)

lemma absGe_spec {w : ℂ} {x : CBall} (hw : Mem w x) {q : ℤ} (h : absGe x q = true) :
    (q : ℝ) / S ≤ ‖w‖ := by
  simp only [absGe, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hS := S_pos
  have hcn : ((q + x.rad : ℤ) : ℝ) / S ≤ ‖x.c‖ := by
    have hsq : (((q + x.rad : ℤ) : ℝ) / S) ^ 2 ≤ ‖x.c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : (((q + x.rad) ^ 2 : ℤ) : ℝ) ≤ ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at this
      simp only [c]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (div_nonneg (by exact_mod_cast h0) hS.le) (norm_nonneg _)
      (by norm_num)).1 hsq
  have := norm_sub_norm_le x.c (x.c - w)
  rw [sub_sub_cancel, norm_sub_rev] at this
  unfold Mem at hw
  have e : ((q + x.rad : ℤ) : ℝ) / S = (q : ℝ) / S + (x.rad : ℝ) / S := by push_cast; ring
  linarith

/-- `‖w‖ ≤ q/S` for every `w` of the ball. -/
def absLe (x : CBall) (q : ℤ) : Bool := decide (nab x.re + nab x.im + x.rad ≤ q)

lemma absLe_spec {w : ℂ} {x : CBall} (hw : Mem w x) {q : ℤ} (h : absLe x q = true) :
    ‖w‖ ≤ (q : ℝ) / S := by
  simp only [absLe, decide_eq_true_eq] at h
  have hS := S_pos
  have e1 := norm_c_le x
  have : ‖w‖ ≤ ‖x.c‖ + (x.rad : ℝ) / S := by
    have := norm_add_le (w - x.c) x.c
    rw [sub_add_cancel] at this
    unfold Mem at hw
    linarith
  have h' : ((nab x.re + nab x.im : ℤ) : ℝ) + x.rad ≤ q := by exact_mod_cast h
  refine this.trans (le_trans (add_le_add e1 le_rfl) ?_)
  rw [← add_div, div_le_div_iff_of_pos_right hS]
  exact h'

end QSeries.Ball
