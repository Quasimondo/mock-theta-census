module

public import QSeries.Ball.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Ball arithmetic in `ℂ`: powers, sharp norm bounds, the golden ratio

On top of `QSeries.Ball.Basic`:

* `normUpOK x t`: the check `t ≥ 0`, `re² + im² ≤ t²`, which gives `‖w‖ ≤ (t + rad)/S` on the
  ball (`norm_le_of_normUpOK`); unlike `absLe` (which uses `|re| + |im|`) this bound can be sharp,
  and `sqrtUp` (a few Newton steps from `|re| + |im|`) computes a good `t`;
* `mulS`: the product with these sharp bounds for the centres (`mul` uses `|re| + |im|`, which
  can make radii grow like `√2ⁿ` in long products); `powB x n`: the `n`-th power by `mulS`;
* `goldenB`, `goldenInvB`: balls of `φ = (1 + √5)/2` and `φ⁻¹ = φ − 1` (`mem_goldenB`,
  `mem_goldenInvB`), with `goldenB_le`: `φ ≤ (goldenB.re + 1)/S`.
-/

@[expose] public section

open Complex

namespace QSeries.Ball

open CBall

/-! ### A sharp upper bound for the norm -/

/-- One Newton step `u ↦ ⌊(u + ⌊N/u⌋)/2⌋ + 1` towards `√N` from above. -/
def sqrtStep (N u : ℤ) : ℤ := (u + N / u) / 2 + 1

/-- An approximation from above of `√(re² + im²)` (four Newton steps from `|re| + |im|`); it is
only a heuristic, `normUpOK` checks it. -/
def sqrtUp (x : CBall) : ℤ :=
  let N := x.re ^ 2 + x.im ^ 2
  sqrtStep N (sqrtStep N (sqrtStep N (sqrtStep N (nab x.re + nab x.im + 1))))

/-- `t ≥ 0` and `re² + im² ≤ t²`, so `‖c‖ ≤ t/S`. -/
def normUpOK (x : CBall) (t : ℤ) : Bool := decide (0 ≤ t ∧ x.re ^ 2 + x.im ^ 2 ≤ t ^ 2)

lemma norm_c_le_of_normUpOK {x : CBall} {t : ℤ} (h : normUpOK x t = true) :
    ‖x.c‖ ≤ (t : ℝ) / S := by
  simp only [normUpOK, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hS := S_pos
  have ht : (0 : ℝ) ≤ (t : ℝ) / S := div_nonneg (by exact_mod_cast h0) hS.le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
  have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((t ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  simp only [c]
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith

lemma norm_le_of_normUpOK {w : ℂ} {x : CBall} (hw : Mem w x) {t : ℤ} (h : normUpOK x t = true) :
    ‖w‖ ≤ ((t + x.rad : ℤ) : ℝ) / S := by
  have e1 := norm_c_le_of_normUpOK h
  have := norm_add_le (w - x.c) x.c
  rw [sub_add_cancel] at this
  unfold Mem at hw
  push_cast
  rw [add_div]
  linarith

/-- The product with the sharp bounds `sqrtUp` for the norms of the centres when they pass
`normUpOK` (otherwise `mul`). -/
def mulS (x y : CBall) : CBall :=
  if normUpOK x (sqrtUp x) && normUpOK y (sqrtUp y) then mulG x y (sqrtUp x) (sqrtUp y)
  else mul x y

lemma mem_mulS {z w : ℂ} {x y : CBall} (hz : Mem z x) (hw : Mem w y) :
    Mem (z * w) (mulS x y) := by
  unfold mulS
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact mem_mulG hz hw (norm_c_le_of_normUpOK h.1) (norm_c_le_of_normUpOK h.2)
  · exact mem_mul hz hw

/-! ### Powers -/

/-- The `n`-th power of a ball, by `n` multiplications `mulS`. -/
def powB (x : CBall) : ℕ → CBall
  | 0 => one
  | n + 1 => mulS (powB x n) x

lemma mem_powB {z : ℂ} {x : CBall} (hz : Mem z x) (n : ℕ) : Mem (z ^ n) (powB x n) := by
  induction n with
  | zero => simpa [powB] using mem_one
  | succ n ih => rw [pow_succ, powB]; exact mem_mulS ih hz

/-! ### The golden ratio -/

/-- `φ` as a ball: `⌊2⁶⁴φ⌋ ≤ 2⁶⁴φ ≤ ⌊2⁶⁴φ⌋ + 1`. -/
def goldenB : CBall := ⟨29847458893032750101, 0, 1⟩

/-- `φ⁻¹ = φ − 1` as a ball. -/
def goldenInvB : CBall := ⟨29847458893032750101 - S, 0, 1⟩

lemma goldenB_bounds : (29847458893032750101 : ℝ) / S ≤ Real.goldenRatio ∧
    Real.goldenRatio ≤ (29847458893032750101 + 1 : ℝ) / S := by
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hs := Real.sq_sqrt h5
  have hs0 := Real.sqrt_nonneg 5
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  rw [hS]
  constructor
  · have ha : (2 * 29847458893032750101 / 18446744073709551616 - 1 : ℝ) ≤ √5 := by
      rw [Real.le_sqrt (by norm_num) h5]; norm_num
    rw [Real.goldenRatio]; linarith
  · have hb : √5 ≤ (2 * (29847458893032750101 + 1) / 18446744073709551616 - 1 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [Real.goldenRatio]; linarith

lemma goldenB_le : Real.goldenRatio ≤ ((goldenB.re + 1 : ℤ) : ℝ) / S := by
  have := goldenB_bounds.2; simp only [goldenB]; push_cast; linarith

lemma mem_goldenB : Mem (Real.goldenRatio : ℂ) goldenB := by
  obtain ⟨h1, h2⟩ := goldenB_bounds
  unfold Mem
  have : (Real.goldenRatio : ℂ) - goldenB.c =
      ((Real.goldenRatio - 29847458893032750101 / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [goldenB, c]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [goldenB, Int.cast_one]
  have hS := S_pos
  constructor
  · have : (0 : ℝ) ≤ 1 / S := by positivity
    linarith
  · rw [add_div] at h2; linarith

lemma mem_goldenInvB : Mem ((Real.goldenRatio : ℂ)⁻¹) goldenInvB := by
  have h := mem_add mem_goldenB (mem_neg mem_one)
  have e : (Real.goldenRatio : ℂ)⁻¹ = Real.goldenRatio + -1 := by
    have : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
      rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
    rw [← Complex.ofReal_inv, this]; push_cast; ring
  rw [e]
  convert h using 1
  simp [goldenInvB, add, neg, goldenB, one, sub_eq_add_neg]

end QSeries.Ball
