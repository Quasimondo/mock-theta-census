module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Positivity of a rational polynomial on an interval, checked by the kernel

A polynomial with rational coefficients is a list `[c₀, c₁, …]` (`c₀ + c₁x + ⋯`). The check
`check cs l r n` decides positivity on `[l, r]` by exact rational arithmetic: on an interval it
expands the polynomial at the left end (`P(l + t)`) and at the right end (`P(r − t)`) by Taylor
shifts, bounds the expansion from below on `0 ≤ t ≤ r − l` (`lowerBound`), and if neither bound
is positive it bisects, at most `n` times. `check_spec`: if the check returns `true`, the
polynomial is positive at every real point of `[l, r]`. The `Bool` is evaluated by
`decide +kernel` (the kernel's `Nat` arithmetic is accelerated); no compiled code is trusted.

Source: the mock theta census formalisation (`MockTheta/N68K*.lean`, the numerical remarks of
v252 Theorem 279 (3)).
-/

@[expose] public section

namespace QSeries.Ball.RatPoly

/-- `c₀ + c₁x + ⋯` at a real point (Horner). -/
noncomputable def evalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + evalR cs x * x

/-- Coefficientwise sum. -/
def addL : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- Multiplication by a constant. -/
def smulL (m : ℚ) (xs : List ℚ) : List ℚ := xs.map (m * ·)

/-- The Taylor shift: `shift cs m` represents `P(m + t)` as a polynomial in `t`. -/
def shift : List ℚ → ℚ → List ℚ
  | [], _ => []
  | c :: cs, m => addL (addL [c] (smulL m (shift cs m))) (0 :: shift cs m)

/-- `P(−x)`. -/
def alt : List ℚ → List ℚ
  | [] => []
  | c :: cs => c :: (alt cs).map (- ·)

/-- A lower bound of `P(t)` on `0 ≤ t ≤ w`. -/
def lowerBound : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, w => c + min 0 (w * lowerBound cs w)

/-- One test on `[l, r]`: the lower bound at the left or at the right end is positive. -/
def test (cs : List ℚ) (l r : ℚ) : Bool :=
  decide (0 < lowerBound (shift cs l) (r - l)) ||
    decide (0 < lowerBound (shift (alt cs) (-r)) (r - l))

/-- The test with at most `n` bisections. -/
def check (cs : List ℚ) (l r : ℚ) : ℕ → Bool
  | 0 => test cs l r
  | n + 1 => test cs l r || (check cs l ((l + r) / 2) n && check cs ((l + r) / 2) r n)

/-- The empty list is `0`. -/
@[simp] lemma evalR_nil (x : ℝ) : evalR [] x = 0 := by simp [evalR]

/-- Horner step: `P(x) = c₀ + x·R(x)`. -/
@[simp] lemma evalR_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    evalR (c :: cs) x = c + evalR cs x * x := by simp [evalR]

/-- `addL` is the sum of polynomials. -/
lemma evalR_addL (xs ys : List ℚ) (x : ℝ) : evalR (addL xs ys) x = evalR xs x + evalR ys x := by
  induction xs generalizing ys with
  | nil => simp [addL]
  | cons a xs ih =>
    cases ys with
    | nil => simp [addL]
    | cons b ys => simp only [addL, evalR_cons, ih]; push_cast; ring

/-- `smulL m` is multiplication by `m`. -/
lemma evalR_smulL (m : ℚ) (xs : List ℚ) (x : ℝ) : evalR (smulL m xs) x = m * evalR xs x := by
  induction xs with
  | nil => simp [smulL]
  | cons a xs ih =>
    simp only [smulL, List.map_cons, evalR_cons] at ih ⊢; rw [ih]; push_cast; ring

/-- The Taylor shift: `(shift P m)(t) = P(m + t)`. -/
lemma evalR_shift (cs : List ℚ) (m : ℚ) (t : ℝ) : evalR (shift cs m) t = evalR cs (m + t) := by
  induction cs with
  | nil => simp [shift]
  | cons c cs ih =>
    simp only [shift, evalR_addL, evalR_smulL, evalR_cons, evalR_nil, ih]; ring

/-- Negating every coefficient negates the polynomial. -/
lemma evalR_map_neg (xs : List ℚ) (x : ℝ) : evalR (xs.map (- ·)) x = -evalR xs x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, evalR_cons, ih]; push_cast; ring

/-- `(alt P)(x) = P(−x)`. -/
lemma evalR_alt (cs : List ℚ) (x : ℝ) : evalR (alt cs) x = evalR cs (-x) := by
  induction cs with
  | nil => simp [alt]
  | cons c cs ih => simp only [alt, evalR_cons, evalR_map_neg, ih]; ring

/-- `lowerBound P w ≤ P(t)` for `0 ≤ t ≤ w`. -/
lemma lowerBound_le (cs : List ℚ) {w : ℚ} {t : ℝ} (h0 : 0 ≤ t) (hw : t ≤ w) :
    (lowerBound cs w : ℝ) ≤ evalR cs t := by
  induction cs with
  | nil => simp [lowerBound]
  | cons c cs ih =>
    simp only [lowerBound, evalR_cons]
    push_cast
    have : min 0 ((w : ℝ) * lowerBound cs w) ≤ evalR cs t * t := by
      rcases le_total 0 (lowerBound cs w : ℝ) with h | h
      · exact (min_le_left _ _).trans (mul_nonneg (h.trans ih) h0)
      · refine (min_le_right _ _).trans ?_
        nlinarith
    linarith

/-- Soundness of one `test`. -/
lemma test_spec {cs : List ℚ} {l r : ℚ} (h : test cs l r = true) {x : ℝ} (hl : (l : ℝ) ≤ x)
    (hr : x ≤ r) : 0 < evalR cs x := by
  simp only [test, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have := lowerBound_le (shift cs l) (t := x - l) (w := r - l) (by linarith)
      (by push_cast; linarith)
    rw [evalR_shift] at this
    have hq : (0 : ℝ) < lowerBound (shift cs l) (r - l) := by exact_mod_cast h
    simp only [add_sub_cancel] at this
    linarith
  · have := lowerBound_le (shift (alt cs) (-r)) (t := r - x) (w := r - l) (by linarith)
      (by push_cast; linarith)
    rw [evalR_shift, evalR_alt] at this
    have hq : (0 : ℝ) < lowerBound (shift (alt cs) (-r)) (r - l) := by exact_mod_cast h
    have e : -(((-r : ℚ) : ℝ) + (r - x)) = x := by push_cast; ring
    rw [e] at this
    linarith

/-- **Soundness**: if `check cs l r n` returns `true`, then `P(x) > 0` for all real
`l ≤ x ≤ r`. -/
theorem check_spec {cs : List ℚ} {l r : ℚ} {n : ℕ} (h : check cs l r n = true) {x : ℝ}
    (hl : (l : ℝ) ≤ x) (hr : x ≤ r) : 0 < evalR cs x := by
  induction n generalizing l r with
  | zero => exact test_spec h hl hr
  | succ n ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact test_spec h hl hr
    · rcases le_total x (((l + r) / 2 : ℚ) : ℝ) with hx | hx
      · exact ih h1 hl hx
      · exact ih h2 hx hr

end QSeries.Ball.RatPoly
