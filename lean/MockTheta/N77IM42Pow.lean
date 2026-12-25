module

public import MockTheta.N74AT159
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The power `t^{−1/2}` of `f₀` and `d259` at `q = −e^{−t}` (for v164 Observation M42)

At `q = −e^{−t}` the even terms `a_{2m} = |T_{2m}(0)|` satisfy the two-sided bound
`e^{−2}·e^{h(2mt)/t} ≤ a_{2m} ≤ 2·e^{h(2mt)/t}` (`n77_ii_a_even_bounds`), with the function
`h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4` of Lemma P160 of v166. Lemma P160 (c) and Lemma P161 (b)
of v167 have the factors `4/t` and `(t/2e)^{1/2}` here; the sharp form comes from the convexity
of `f(s) = −log(1 − e^{−s})` (midpoint rule on each cell `[2it, (2i + 2)t]`, Hermite–Hadamard in
one direction, a second-order error `3t³/m²` in the other, and a separate estimate of the first
cell, where `f` has its logarithmic singularity).

Summed against the Gaussian `e^{−(u − u*)²/t}` of `h(u) ≤ π²/60 − (u − u*)²` and the quadratic
lower bound `h(u) ≥ π²/60 − 8(u − u*)²` near `u*`, this gives
`c·t^{−1/2}e^{π²/(60t)} ≤ E = Σ_b a_{2b} ≤ C·t^{−1/2}e^{π²/(60t)}` (`n77_ii_E_bounds`).
-/

@[expose] public section

open Real Set Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open MockTheta.N57 MockTheta.V189

/-! ### Convexity of `f` -/

lemma n77_ii_one_sub_exp_pos {s : ℝ} (hs : 0 < s) : 0 < 1 - exp (-s) := by
  linarith [n57b_exp_neg_lt_one hs]

/-- `f(m + y) + f(m − y) ≥ 2f(m)` for `0 ≤ y < m`. -/
lemma n77_ii_f_conv {m y : ℝ} (hy0 : 0 ≤ y) (hym : y < m) :
    2 * n57b_f m ≤ n57b_f (m + y) + n57b_f (m - y) := by
  have hm : 0 < m := by linarith
  have h1 := n77_ii_one_sub_exp_pos (show 0 < m + y by linarith)
  have h2 := n77_ii_one_sub_exp_pos (show 0 < m - y by linarith)
  have h3 := n77_ii_one_sub_exp_pos hm
  set a := exp (-m)
  set u := exp y
  have hu : 0 < u := exp_pos y
  have e1 : exp (-(m + y)) = a / u := by
    simp only [a, u]; rw [← exp_sub]; ring_nf
  have e2 : exp (-(m - y)) = a * u := by
    simp only [a, u]; rw [← exp_add]; ring_nf
  have key : (1 - exp (-(m + y))) * (1 - exp (-(m - y))) ≤ (1 - exp (-m)) ^ 2 := by
    rw [e1, e2]
    have ha : 0 < a := exp_pos _
    have : 2 ≤ u + 1 / u := by
      rw [← sub_nonneg]
      have : u + 1 / u - 2 = (u - 1) ^ 2 / u := by field_simp; ring
      rw [this]; positivity
    have e : (1 - a / u) * (1 - a * u) = (1 - a) ^ 2 - a * (u + 1 / u - 2) := by
      field_simp; ring
    rw [e]; nlinarith
  have hl := log_le_log (mul_pos h1 h2) key
  rw [log_mul h1.ne' h2.ne', log_pow] at hl
  simp only [n57b_f]; push_cast at hl; linarith

/-- Hermite–Hadamard on a cell: `2t·f(m) ≤ Ff(m + t) − Ff(m − t)` for `0 < t ≤ m`. -/
lemma n77_ii_cell_lo {m t : ℝ} (ht : 0 < t) (htm : t ≤ m) :
    2 * t * n57b_f m ≤ n57b_Ff (m + t) - n57b_Ff (m - t) := by
  have hc : ContinuousOn (fun y ↦ n57b_Ff (m + y) - n57b_Ff (m - y)) (Icc 0 t) := by
    refine (n57b_continuousOn_Ff.comp (by fun_prop) fun y hy ↦ ?_).sub
      (n57b_continuousOn_Ff.comp (by fun_prop) fun y hy ↦ ?_)
    · simp only [Set.mem_Ici]; linarith [hy.1]
    · simp only [Set.mem_Ici]; linarith [hy.2]
  have hd : ∀ y ∈ Ioo 0 t, HasDerivAt (fun y ↦ n57b_Ff (m + y) - n57b_Ff (m - y))
      (n57b_f (m + y) + n57b_f (m - y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y ↦ n57b_Ff (m + y)) (n57b_f (m + y) * 1) y :=
      (n57b_hasDerivAt_Ff (by linarith [hy.1])).comp y ((hasDerivAt_id y).const_add m)
    have h2 : HasDerivAt (fun y ↦ n57b_Ff (m - y)) (n57b_f (m - y) * (-1)) y :=
      (n57b_hasDerivAt_Ff (by linarith [hy.2])).comp y ((hasDerivAt_id y).const_sub m)
    convert h1.sub h2 using 1; ring
  have := n57b_le_mvt (M := 2 * n57b_f m) ht.le hc hd fun y hy ↦
    n77_ii_f_conv hy.1.le (by linarith [hy.2])
  simp only [add_zero, sub_zero, sub_self] at this
  linarith

/-! ### The second-order error -/

/-- `e^{−m}/(1 − e^{−m})² ≤ 1/m²`, i.e. `m²e^{−m} ≤ (1 − e^{−m})²`. -/
lemma n77_ii_sinh_bound {m : ℝ} (hm : 0 < m) : m ^ 2 * exp (-m) ≤ (1 - exp (-m)) ^ 2 := by
  have hs := (Real.self_le_sinh_iff (x := m / 2)).2 (by linarith)
  rw [Real.sinh_eq] at hs
  have e1 : 1 - exp (-m) = exp (-(m / 2)) * (exp (m / 2) - exp (-(m / 2))) := by
    rw [mul_sub, ← exp_add, ← exp_add, show -(m / 2) + m / 2 = (0 : ℝ) by ring,
      show -(m / 2) + -(m / 2) = -m by ring, exp_zero]
  have e2 : exp (-m) = exp (-(m / 2)) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have hp : 0 < exp (-(m / 2)) := exp_pos _
  rw [e1, e2, mul_pow]
  have : m ≤ exp (m / 2) - exp (-(m / 2)) := by linarith
  have h0 : 0 ≤ m := hm.le
  have := pow_le_pow_left₀ h0 this 2
  nlinarith [sq_nonneg (exp (-(m / 2)))]

/-- `e^y + e^{−y} − 2 ≤ 2y²` for `0 ≤ y ≤ 1`. -/
lemma n77_ii_cosh_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    exp y + exp (-y) - 2 ≤ 2 * y ^ 2 := by
  have hc := Real.cosh_le_exp_half_sq y
  rw [Real.cosh_eq] at hc
  have hz0 : 0 ≤ y ^ 2 / 2 := by positivity
  have hz1 : y ^ 2 / 2 < 1 := by nlinarith
  have he := Real.exp_bound_div_one_sub_of_interval hz0 hz1
  have hz2 : y ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have : 1 / (1 - y ^ 2 / 2) ≤ 1 + y ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- `f(m + y) + f(m − y) − 2f(m) ≤ 3y²/m²` for `0 ≤ y ≤ 1`, `3y ≤ m`. -/
lemma n77_ii_f_conv_err {m y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hym : 3 * y ≤ m) (hm : 0 < m) :
    n57b_f (m + y) + n57b_f (m - y) ≤ 2 * n57b_f m + 3 * y ^ 2 / m ^ 2 := by
  have h1 := n77_ii_one_sub_exp_pos (show 0 < m + y by linarith)
  have h2 := n77_ii_one_sub_exp_pos (show 0 < m - y by linarith)
  have h3 := n77_ii_one_sub_exp_pos hm
  set a := exp (-m)
  set u := exp y
  have hu : 0 < u := exp_pos y
  have ha : 0 < a := exp_pos _
  have e1 : exp (-(m + y)) = a / u := by
    simp only [a, u]; rw [← exp_sub]; ring_nf
  have e2 : exp (-(m - y)) = a * u := by
    simp only [a, u]; rw [← exp_add]; ring_nf
  set w := u + 1 / u - 2
  have hw : w ≤ 2 * y ^ 2 := by
    have := n77_ii_cosh_bound hy0 hy1
    simp only [w, u]; rw [one_div, ← exp_neg]; exact this
  have hw0 : 0 ≤ w := by
    have : w = (u - 1) ^ 2 / u := by simp only [w]; field_simp; ring
    rw [this]; positivity
  have hsb := n77_ii_sinh_bound hm
  set x := a * w / (1 - a) ^ 2
  have hA : 0 < (1 - a) ^ 2 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 2 * y ^ 2 / m ^ 2 := by
    simp only [x]
    rw [div_le_div_iff₀ hA (by positivity)]
    have : a * m ^ 2 ≤ (1 - a) ^ 2 := by linarith
    calc a * w * m ^ 2 = (a * m ^ 2) * w := by ring
      _ ≤ (1 - a) ^ 2 * (2 * y ^ 2) := mul_le_mul this hw hw0 hA.le
      _ = 2 * y ^ 2 * (1 - a) ^ 2 := by ring
  have hym2 : y ^ 2 / m ^ 2 ≤ 1 / 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hx1 : x ≤ 2 / 9 := by
    have : 2 * y ^ 2 / m ^ 2 = 2 * (y ^ 2 / m ^ 2) := by ring
    linarith
  have eprod : (1 - exp (-(m + y))) * (1 - exp (-(m - y))) = (1 - a) ^ 2 * (1 - x) := by
    rw [e1, e2]; simp only [x, w]; field_simp; ring
  have hlog : -log (1 - x) ≤ x / (1 - x) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have hne : 1 - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have e : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    linarith
  have hxx : x / (1 - x) ≤ 3 * y ^ 2 / m ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ y ^ 2 / m ^ 2 := by positivity
    have e : 3 * y ^ 2 / m ^ 2 = 3 * (y ^ 2 / m ^ 2) := by ring
    have hx' : x ≤ 2 * (y ^ 2 / m ^ 2) := by
      have : 2 * y ^ 2 / m ^ 2 = 2 * (y ^ 2 / m ^ 2) := by ring
      linarith
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left hx1 this]
  have hl : log ((1 - exp (-(m + y))) * (1 - exp (-(m - y)))) =
      2 * log (1 - a) + log (1 - x) := by
    rw [eprod, log_mul hA.ne' (by linarith), log_pow]; push_cast; ring
  rw [log_mul h1.ne' h2.ne'] at hl
  simp only [n57b_f]
  linarith

/-- The second-order upper bound on a cell: `Ff(m + t) − Ff(m − t) ≤ 2t·f(m) + 3t³/m²` for
`0 < t ≤ 1`, `3t ≤ m`. -/
lemma n77_ii_cell_hi {m t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htm : 3 * t ≤ m) :
    n57b_Ff (m + t) - n57b_Ff (m - t) ≤ 2 * t * n57b_f m + 3 * t ^ 3 / m ^ 2 := by
  have hm : 0 < m := by linarith
  have hc : ContinuousOn (fun y ↦ n57b_Ff (m + y) - n57b_Ff (m - y)) (Icc 0 t) := by
    refine (n57b_continuousOn_Ff.comp (by fun_prop) fun y hy ↦ ?_).sub
      (n57b_continuousOn_Ff.comp (by fun_prop) fun y hy ↦ ?_)
    · simp only [Set.mem_Ici]; linarith [hy.1]
    · simp only [Set.mem_Ici]; linarith [hy.2]
  have hd : ∀ y ∈ Ioo 0 t, HasDerivAt (fun y ↦ n57b_Ff (m + y) - n57b_Ff (m - y))
      (n57b_f (m + y) + n57b_f (m - y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y ↦ n57b_Ff (m + y)) (n57b_f (m + y) * 1) y :=
      (n57b_hasDerivAt_Ff (by linarith [hy.1])).comp y ((hasDerivAt_id y).const_add m)
    have h2 : HasDerivAt (fun y ↦ n57b_Ff (m - y)) (n57b_f (m - y) * (-1)) y :=
      (n57b_hasDerivAt_Ff (by linarith [hy.2])).comp y ((hasDerivAt_id y).const_sub m)
    convert h1.sub h2 using 1; ring
  have := n57b_mvt_le (M := 2 * n57b_f m + 3 * t ^ 2 / m ^ 2) ht.le hc hd fun y hy ↦ by
    have h := n77_ii_f_conv_err hy.1.le (by linarith [hy.2]) (by linarith [hy.2]) hm
    have hyt : y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hy.1.le hy.2.le 2
    have : 3 * y ^ 2 / m ^ 2 ≤ 3 * t ^ 2 / m ^ 2 := by gcongr
    linarith
  simp only [add_zero, sub_zero, sub_self] at this
  have e : (2 * n57b_f m + 3 * t ^ 2 / m ^ 2) * t = 2 * t * n57b_f m + 3 * t ^ 3 / m ^ 2 := by
    ring
  linarith

/-! ### The first cell -/

/-- `f(s) ≤ −log s + s` for `s > 0`. -/
lemma n77_ii_f_le {s : ℝ} (hs : 0 < s) : n57b_f s ≤ -log s + s := by
  have h1 : s * exp (-s) ≤ 1 - exp (-s) := by
    have := add_one_le_exp s
    have e : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-s)]
  have h2 := log_le_log (by positivity) h1
  rw [log_mul hs.ne' (exp_pos _).ne', log_exp] at h2
  simp only [n57b_f]; linarith

/-- `−log s ≤ f(s)` for `s > 0`. -/
lemma n77_ii_f_ge {s : ℝ} (hs : 0 < s) : -log s ≤ n57b_f s := by
  have h1 : 1 - exp (-s) ≤ s := by linarith [add_one_le_exp (-s)]
  have h2 := log_le_log (n77_ii_one_sub_exp_pos hs) h1
  simp only [n57b_f]; linarith

/-- The first cell: `Ff(2t) − Ff(0) ≤ 2t·f(t) + 2t(1 + t)` for `0 < t`. -/
lemma n77_ii_first_cell {t : ℝ} (ht : 0 < t) :
    n57b_Ff (2 * t) - n57b_Ff 0 ≤ 2 * t * n57b_f t + 2 * t * (1 + t) := by
  set D : ℝ → ℝ := fun s ↦ s - s * log s + s ^ 2 / 2 - n57b_Ff s with hD
  have hmono : MonotoneOn D (Icc 0 (2 * t)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (2 * t))
      (f' := fun s ↦ -log s + s - n57b_f s) ?_ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · refine (((continuous_id.sub continuous_mul_log).add (by fun_prop)).continuousOn).sub
        (n57b_continuousOn_Ff.mono fun s hs ↦ hs.1)
    · rw [interior_Icc] at hs
      have h0 : s ≠ 0 := hs.1.ne'
      have := (((hasDerivAt_id s).sub (hasDerivAt_mul_log h0)).add
        ((hasDerivAt_pow 2 s).div_const 2)).sub (n57b_hasDerivAt_Ff hs.1)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp
    · rw [interior_Icc] at hs
      have := n77_ii_f_le hs.1
      linarith
  have h := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [hD, log_zero, mul_zero, sub_zero] at h
  have hl : log (2 * t) = log 2 + log t := log_mul (by norm_num) ht.ne'
  have hf := n77_ii_f_ge ht
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rw [hl] at h
  norm_num at h
  nlinarith

/-! ### The odd sums -/

lemma n77_ii_odd_sum_upper {t : ℝ} (ht : 0 < t) (m : ℕ) :
    2 * t * ∑ i ∈ range m, n57b_f ((2 * i + 1 : ℕ) * t) ≤
      n57b_Ff ((2 * m : ℕ) * t) - n57b_Ff 0 := by
  rw [mul_sum]
  have := n57b_telescope (F := fun i ↦ n57b_Ff ((2 * i : ℕ) * t))
    (a := fun i ↦ 2 * t * n57b_f ((2 * i + 1 : ℕ) * t)) (fun i ↦ by
      have h := n77_ii_cell_lo (m := ((2 * i + 1 : ℕ) : ℝ) * t) ht
        (by have : (1 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * i + 1)
            nlinarith)
      convert h using 3 <;> push_cast <;> ring) m
  simpa using this

lemma n77_ii_odd_sum_lower_aux {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (m : ℕ) :
    n57b_Ff ((2 * m + 2 : ℕ) * t) - n57b_Ff (2 * t) ≤
      2 * t * ∑ i ∈ range m, n57b_f ((2 * i + 3 : ℕ) * t) + 3 * t / 4 * (m / (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc := n77_ii_cell_hi (m := ((2 * m + 3 : ℕ) : ℝ) * t) ht ht1
      (by have : (3 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 3)
          nlinarith)
    have e1 : ((2 * m + 3 : ℕ) : ℝ) * t + t = ((2 * (m + 1) + 2 : ℕ) : ℝ) * t := by
      push_cast; ring
    have e2 : ((2 * m + 3 : ℕ) : ℝ) * t - t = ((2 * m + 2 : ℕ) : ℝ) * t := by
      push_cast; ring
    rw [e1, e2] at hc
    have e3 : 3 * t ^ 3 / (((2 * m + 3 : ℕ) : ℝ) * t) ^ 2 = 3 * t / ((2 * m + 3 : ℕ) : ℝ) ^ 2 := by
      field_simp
    rw [e3] at hc
    have key : 3 * t / 4 * ((m : ℝ) / (m + 1)) + 3 * t / ((2 * m + 3 : ℕ) : ℝ) ^ 2 ≤
        3 * t / 4 * (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1)) := by
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hd : ((m : ℝ) + 1) / ((m + 1) + 1) - m / (m + 1) = 1 / ((m + 1) * (m + 2)) := by
        field_simp; ring
      have hb : 1 / ((2 * (m : ℝ) + 3)) ^ 2 ≤ 1 / (4 * ((m + 1) * (m + 2))) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have e4 : 3 * t / (2 * (m : ℝ) + 3) ^ 2 = 3 * t * (1 / (2 * (m : ℝ) + 3) ^ 2) := by ring
      have e5 : 3 * t * (1 / (4 * (((m : ℝ) + 1) * (m + 2)))) =
          3 * t / 4 * (1 / ((m + 1) * (m + 2))) := by rw [one_div, one_div, mul_inv]; ring
      have := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 3 * t)
      rw [e4]
      have e6 : 3 * t / 4 * (((m : ℝ) + 1) / ((m + 1) + 1)) =
          3 * t / 4 * ((m : ℝ) / (m + 1)) + 3 * t / 4 * (1 / ((m + 1) * (m + 2))) := by
        rw [← hd]; ring
      rw [e6]; linarith
    rw [sum_range_succ, mul_add]
    push_cast at hc key ih ⊢
    rw [show (2 * ((m : ℝ) + 1) + 2) = 2 * m + 2 + 2 by ring] at hc
    linarith

/-- The odd sum from below: `Ff(2mt) − Ff(0) ≤ 2t·Σ_{i<m} f((2i + 1)t) + 4t` for `0 < t ≤ 1/2`. -/
lemma n77_ii_odd_sum_lower {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (m : ℕ) :
    n57b_Ff ((2 * m : ℕ) * t) - n57b_Ff 0 ≤
      2 * t * ∑ i ∈ range m, n57b_f ((2 * i + 1 : ℕ) * t) + 4 * t := by
  rcases m with _ | m
  · simp; linarith
  have h1 := n77_ii_first_cell ht
  have h2 := n77_ii_odd_sum_lower_aux ht (by linarith) m
  have hq : (m : ℝ) / (m + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [sum_range_succ', show 2 * (m + 1) = 2 * m + 2 by ring]
  simp only [show ∀ i : ℕ, 2 * (i + 1) + 1 = 2 * i + 3 from fun i ↦ by ring, mul_zero, zero_add,
    Nat.cast_one, one_mul]
  have : 3 * t / 4 * ((m : ℝ) / (m + 1)) ≤ 3 * t / 4 := by
    have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 3 * t / 4); linarith
  nlinarith

/-! ### The two-sided bound for `a_{2m}` -/

/-- `h(2mt)/t − 2 ≤ log a_{2m} ≤ h(2mt)/t + log 2` for `0 < t ≤ 1/2`. -/
lemma n77_ii_log_a_even {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (m : ℕ) :
    n57b_h ((2 * m : ℕ) * t) / t - 2 ≤ log (n57b_a t (2 * m)) ∧
      log (n57b_a t (2 * m)) ≤ n57b_h ((2 * m : ℕ) * t) / t + log 2 := by
  have hp := (n57b_log_poch ht m).1
  have hu := n57b_even_upper ht m (2 * m) le_rfl
  have hl := n57b_even_lower ht m (2 * m) (by omega)
  have ho1 := n77_ii_odd_sum_upper ht m
  have ho2 := n77_ii_odd_sum_lower ht ht2 m
  have h2t : (0 : ℝ) < 2 * t := by linarith
  rw [n57b_a_eq ht, log_div (exp_pos _).ne' (n57b_poch_pos ht _).ne', log_exp, n57b_h_div ht,
    hp, sum_sub_distrib]
  set So := ∑ i ∈ range m, n57b_f ((2 * i + 1 : ℕ) * t)
  set Se := ∑ i ∈ range m, n57b_g ((2 * i + 2 : ℕ) * t)
  set A := n57b_Ff ((2 * m : ℕ) * t) - n57b_Ff 0
  set B := n57b_Fg ((2 * m : ℕ) * t) - n57b_Fg 0
  have hA1 : So ≤ A / (2 * t) := by rw [le_div_iff₀ h2t]; linarith
  have hA2 : A / (2 * t) - 2 ≤ So := by
    rw [sub_le_iff_le_add, div_le_iff₀ h2t]; nlinarith
  have e : (A - B) / (2 * t) = A / (2 * t) - B / (2 * t) := sub_div _ _ _
  have hn : (((2 * m : ℕ) : ℝ)) = ((2 * m : ℕ) : ℝ) := rfl
  constructor <;> push_cast at * <;> linarith

lemma n77_ii_a_even_bounds {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (m : ℕ) :
    exp (-2) * exp (n57b_h ((2 * m : ℕ) * t) / t) ≤ n57b_a t (2 * m) ∧
      n57b_a t (2 * m) ≤ 2 * exp (n57b_h ((2 * m : ℕ) * t) / t) := by
  obtain ⟨h1, h2⟩ := n77_ii_log_a_even ht ht2 m
  have hpos := n57b_a_pos ht (2 * m)
  constructor
  · rw [← exp_add, ← exp_log hpos]; exact exp_le_exp.2 (by linarith)
  · rw [← exp_log hpos, ← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add]
    exact exp_le_exp.2 (by linarith)

end MockTheta.N77
