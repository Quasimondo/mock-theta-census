module

public import MockTheta.Dilog
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# v166 Lemma P160 (c): the terms `T_n(e)` at `q = −e^{−t}`

At `q = −e^{−t}`, `0 < t ≤ 1`, the terms `T_n(e) = q^{n²+en/2}/(−q)_n` (`e = 2k ≥ 0` even)
satisfy `|T_n(e)| ≤ (4/t)·e^{h(nt)/t}` with `h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4`, and
`h ≤ π²/60` on `u ≥ 0`, with equality at `e^{−2u} = 1/φ`, and `h(u) ≤ π²/24 − u²`.

The sum–integral comparisons of the text are done with explicit antiderivatives and the mean
value theorem: `−Li₂(e^{−s})` has derivative `f(s) = −log(1 − e^{−s})` and `Li₂(−e^{−s})` has
derivative `g(s) = log(1 + e^{−s})`; the duplication `Li₂(y) + Li₂(−y) = ½Li₂(y²)` gives
`∫₀^u −log(1 − e^{−2s}) ds = (π²/6 − Li₂(e^{−2u}))/2`. The lower bound of Lemma P161 (b) of
v167 uses the same comparisons and is proved here as well (`n57b_a_lower`).
-/

@[expose] public section

open Real Set Filter Topology Finset

noncomputable section

namespace MockTheta.N57

open MockTheta.V189

/-! ### Definitions -/

/-- `q = −e^{−t}`. -/
def n57b_q (t : ℝ) : ℝ := -exp (-t)

/-- `(−q)_n = Π_{j=1}^n (1 + q^j)` at `q = −e^{−t}`. -/
def n57b_poch (t : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 + n57b_q t ^ (j + 1))

/-- `T_n(e) = q^{n²+en/2}/(−q)_n` with `e = 2k`. -/
def n57b_T (t : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  n57b_q t ^ ((n : ℤ) ^ 2 + k * n) / n57b_poch t n

/-- `a_n = |T_n(0)|`. -/
def n57b_a (t : ℝ) (n : ℕ) : ℝ := |n57b_T t 0 n|

/-- `x_n = e^{−nt}`. -/
def n57b_x (t : ℝ) (n : ℕ) : ℝ := exp (-(n * t))

/-- `h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4`. -/
def n57b_h (u : ℝ) : ℝ := -u ^ 2 + (π ^ 2 / 6 - Li2R (exp (-2 * u))) / 4

/-- `u* = (log φ)/2`. -/
def n57b_us : ℝ := log goldenRatio / 2

/-- `f(s) = −log(1 − e^{−s})`. -/
def n57b_f (s : ℝ) : ℝ := -log (1 - exp (-s))

/-- `g(s) = log(1 + e^{−s})`. -/
def n57b_g (s : ℝ) : ℝ := log (1 + exp (-s))

/-- Antiderivative of `f`: `−Li₂(e^{−s})`. -/
def n57b_Ff (s : ℝ) : ℝ := -Li2R (exp (-s))

/-- Antiderivative of `g`: `Li₂(−e^{−s})`. -/
def n57b_Fg (s : ℝ) : ℝ := Li2R (-exp (-s))

/-! ### Mean value bounds -/

lemma n57b_mvt_le {Φ F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hc : ContinuousOn Φ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt Φ (F x) x) (hM : ∀ x ∈ Ioo a b, F x ≤ M) :
    Φ b - Φ a ≤ M * (b - a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  · rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hd x hx).deriv]; exact hM x hx

lemma n57b_le_mvt {Φ F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hc : ContinuousOn Φ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt Φ (F x) x) (hM : ∀ x ∈ Ioo a b, M ≤ F x) :
    M * (b - a) ≤ Φ b - Φ a := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  · rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hd x hx).deriv]; exact hM x hx

/-! ### `f`, `g` and their antiderivatives -/

lemma n57b_exp_neg_lt_one {s : ℝ} (hs : 0 < s) : exp (-s) < 1 := by
  have := exp_lt_exp.2 (show -s < 0 by linarith); rwa [exp_zero] at this

lemma n57b_hasDerivAt_Ff {s : ℝ} (hs : 0 < s) : HasDerivAt n57b_Ff (n57b_f s) s := by
  have h1 : |exp (-s)| < 1 := by
    rw [abs_of_pos (exp_pos _)]; exact n57b_exp_neg_lt_one hs
  have h2 : HasDerivAt (fun s ↦ exp (-s)) (-exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have := ((hasDerivAt_Li2R h1).comp s h2).neg
  have e : n57b_f s = -(Li2d (exp (-s)) * -exp (-s)) := by
    unfold n57b_f; rw [← mul_Li2d h1]; ring
  rw [e]; exact this

lemma n57b_hasDerivAt_Fg {s : ℝ} (hs : 0 < s) : HasDerivAt n57b_Fg (n57b_g s) s := by
  have h1 : |-exp (-s)| < 1 := by
    rw [abs_neg, abs_of_pos (exp_pos _)]; exact n57b_exp_neg_lt_one hs
  have h2 : HasDerivAt (fun s ↦ -exp (-s)) (exp (-s)) s := by
    simpa using ((hasDerivAt_neg s).exp).fun_neg
  have := (hasDerivAt_Li2R h1).comp s h2
  have e : n57b_g s = Li2d (-exp (-s)) * exp (-s) := by
    have h3 := mul_Li2d h1
    unfold n57b_g; rw [sub_neg_eq_add] at h3; linarith
  rw [e]; exact this

lemma n57b_continuousOn_Ff : ContinuousOn n57b_Ff (Ici 0) := by
  refine (continuousOn_Li2R.comp (by fun_prop) fun s hs ↦ ?_).neg
  have : exp (-s) ≤ 1 := by
    have := exp_le_exp.2 (show -s ≤ 0 by simp only [Set.mem_Ici] at hs; linarith)
    rwa [exp_zero] at this
  exact ⟨by linarith [exp_pos (-s)], this⟩

lemma n57b_continuousOn_Fg : ContinuousOn n57b_Fg (Ici 0) := by
  refine continuousOn_Li2R.comp (by fun_prop) fun s hs ↦ ?_
  have : exp (-s) ≤ 1 := by
    have := exp_le_exp.2 (show -s ≤ 0 by simp only [Set.mem_Ici] at hs; linarith)
    rwa [exp_zero] at this
  exact ⟨by linarith, by linarith [exp_pos (-s)]⟩

lemma n57b_f_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ n57b_f s := by
  have h1 := n57b_exp_neg_lt_one hs
  have : log (1 - exp (-s)) ≤ 0 := log_nonpos (by linarith) (by linarith [exp_pos (-s)])
  rw [n57b_f]; linarith

lemma n57b_g_nonneg (s : ℝ) : 0 ≤ n57b_g s :=
  log_nonneg (by linarith [exp_pos (-s)])

lemma n57b_f_anti {s s' : ℝ} (hs : 0 < s) (h : s ≤ s') : n57b_f s' ≤ n57b_f s := by
  have h1 := n57b_exp_neg_lt_one hs
  have h2 : exp (-s') ≤ exp (-s) := exp_le_exp.2 (by linarith)
  have : log (1 - exp (-s)) ≤ log (1 - exp (-s')) :=
    log_le_log (by linarith) (by linarith)
  rw [n57b_f, n57b_f]; linarith

lemma n57b_g_anti {s s' : ℝ} (h : s ≤ s') : n57b_g s' ≤ n57b_g s := by
  have h2 : exp (-s') ≤ exp (-s) := exp_le_exp.2 (by linarith)
  exact log_le_log (by linarith [exp_pos (-s')]) (by linarith)

/-- `Ff(b) − Ff(a) ≤ f(a)(b − a)` for `0 < a ≤ b` (`f` is decreasing). -/
lemma n57b_Ff_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    n57b_Ff b - n57b_Ff a ≤ n57b_f a * (b - a) :=
  n57b_mvt_le hab (n57b_continuousOn_Ff.mono fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1])
    (fun x hx ↦ n57b_hasDerivAt_Ff (by linarith [hx.1]))
    (fun x hx ↦ n57b_f_anti ha hx.1.le)

lemma n57b_le_Ff_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    n57b_f b * (b - a) ≤ n57b_Ff b - n57b_Ff a :=
  n57b_le_mvt hab (n57b_continuousOn_Ff.mono fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1])
    (fun x hx ↦ n57b_hasDerivAt_Ff (by linarith [hx.1]))
    (fun x hx ↦ n57b_f_anti (by linarith [hx.1]) hx.2.le)

lemma n57b_Fg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    n57b_Fg b - n57b_Fg a ≤ n57b_g a * (b - a) :=
  n57b_mvt_le hab (n57b_continuousOn_Fg.mono fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1])
    (fun x hx ↦ n57b_hasDerivAt_Fg (by linarith [hx.1]))
    (fun x hx ↦ n57b_g_anti hx.1.le)

lemma n57b_le_Fg_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    n57b_g b * (b - a) ≤ n57b_Fg b - n57b_Fg a :=
  n57b_le_mvt hab (n57b_continuousOn_Fg.mono fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1])
    (fun x hx ↦ n57b_hasDerivAt_Fg (by linarith [hx.1]))
    (fun x hx ↦ n57b_g_anti hx.2.le)

lemma n57b_Ff_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : n57b_Ff a ≤ n57b_Ff b := by
  have := n57b_le_Ff_sub ha hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · nlinarith [n57b_f_nonneg (show 0 < b by linarith)]

lemma n57b_Fg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : n57b_Fg a ≤ n57b_Fg b := by
  have := n57b_le_Fg_sub ha hab
  nlinarith [n57b_g_nonneg b]

/-! ### `q`, `(−q)_n` and `a_n` -/

lemma n57b_q_pow (t : ℝ) (j : ℕ) : n57b_q t ^ j = (-1) ^ j * exp (-(j * t)) := by
  rw [n57b_q, neg_eq_neg_one_mul, mul_pow, ← exp_nat_mul]; ring_nf

lemma n57b_one_add_q_odd (t : ℝ) (i : ℕ) :
    1 + n57b_q t ^ (2 * i + 1) = 1 - exp (-((2 * i + 1 : ℕ) * t)) := by
  rw [n57b_q_pow, pow_succ, pow_mul]; norm_num; ring

lemma n57b_one_add_q_even (t : ℝ) (i : ℕ) :
    1 + n57b_q t ^ (2 * i + 2) = 1 + exp (-((2 * i + 2 : ℕ) * t)) := by
  rw [n57b_q_pow, pow_add, pow_mul]; norm_num

lemma n57b_one_add_q_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < 1 + n57b_q t ^ (j + 1) := by
  rw [n57b_q_pow]
  have h1 : exp (-((j + 1 : ℕ) * t)) < 1 :=
    n57b_exp_neg_lt_one (by have : (0 : ℝ) < (j + 1 : ℕ) := by positivity
                            positivity)
  rcases neg_one_pow_eq_or ℝ (j + 1) with h | h <;> rw [h] <;>
    linarith [exp_pos (-((j + 1 : ℕ) * t))]

lemma n57b_poch_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < n57b_poch t n :=
  prod_pos fun j _ ↦ n57b_one_add_q_pos ht j

lemma n57b_a_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    n57b_a t n = exp (-((n : ℝ) ^ 2 * t)) / n57b_poch t n := by
  rw [n57b_a, n57b_T, abs_div, abs_of_pos (n57b_poch_pos ht n)]
  congr 1
  rw [show (n : ℤ) ^ 2 + 0 * n = ((n ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, abs_pow,
    n57b_q, abs_neg, abs_of_pos (exp_pos _), ← exp_nat_mul]
  push_cast; ring_nf

lemma n57b_a_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < n57b_a t n := by
  rw [n57b_a_eq ht]; exact div_pos (exp_pos _) (n57b_poch_pos ht n)

/-- `log (−q)_n` split into odd and even factors. -/
lemma n57b_log_poch {t : ℝ} (ht : 0 < t) (m : ℕ) :
    log (n57b_poch t (2 * m)) =
      ∑ i ∈ range m, (n57b_g ((2 * i + 2 : ℕ) * t) - n57b_f ((2 * i + 1 : ℕ) * t)) ∧
    log (n57b_poch t (2 * m + 1)) =
      ∑ i ∈ range m, (n57b_g ((2 * i + 2 : ℕ) * t) - n57b_f ((2 * i + 1 : ℕ) * t))
        - n57b_f ((2 * m + 1 : ℕ) * t) := by
  have hodd : ∀ i : ℕ, log (1 + n57b_q t ^ (2 * i + 1)) = -n57b_f ((2 * i + 1 : ℕ) * t) := by
    intro i; rw [n57b_one_add_q_odd, n57b_f, neg_neg]
  have heven : ∀ i : ℕ, log (1 + n57b_q t ^ (2 * i + 2)) = n57b_g ((2 * i + 2 : ℕ) * t) := by
    intro i; rw [n57b_one_add_q_even, n57b_g]
  have hstep : ∀ n : ℕ, log (n57b_poch t (n + 1)) =
      log (n57b_poch t n) + log (1 + n57b_q t ^ (n + 1)) := by
    intro n
    rw [show n57b_poch t (n + 1) = n57b_poch t n * (1 + n57b_q t ^ (n + 1)) from
      prod_range_succ _ _, log_mul (n57b_poch_pos ht n).ne' (n57b_one_add_q_pos ht n).ne']
  induction m with
  | zero =>
    refine ⟨by simp [n57b_poch], ?_⟩
    rw [hstep, hodd 0]; simp [n57b_poch]
  | succ m ih =>
    have e1 : log (n57b_poch t (2 * (m + 1))) = log (n57b_poch t (2 * m + 1)) +
        n57b_g ((2 * m + 2 : ℕ) * t) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, hstep, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
        heven]
    have e2 : log (n57b_poch t (2 * (m + 1))) =
        ∑ i ∈ range (m + 1), (n57b_g ((2 * i + 2 : ℕ) * t) - n57b_f ((2 * i + 1 : ℕ) * t)) := by
      rw [e1, ih.2, sum_range_succ]; ring
    refine ⟨e2, ?_⟩
    rw [hstep, e2, show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by rfl, hodd (m + 1)]; ring

/-! ### The four sum–antiderivative comparisons -/

lemma n57b_telescope {F : ℕ → ℝ} {a : ℕ → ℝ} (h : ∀ i, a i ≤ F (i + 1) - F i) (m : ℕ) :
    ∑ i ∈ range m, a i ≤ F m - F 0 := by
  rw [← sum_range_sub]; exact sum_le_sum fun i _ ↦ h i

lemma n57b_telescope_ge {F : ℕ → ℝ} {a : ℕ → ℝ} (h : ∀ i, F (i + 1) - F i ≤ a i) (m : ℕ) :
    F m - F 0 ≤ ∑ i ∈ range m, a i := by
  rw [← sum_range_sub]; exact sum_le_sum fun i _ ↦ h i

lemma n57b_cast_mul_nonneg {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 ≤ (k : ℝ) * t := by positivity

lemma n57b_step_f_lo {t : ℝ} (ht : 0 < t) (k : ℕ) :
    n57b_f ((k + 2 : ℕ) * t) * (2 * t) ≤ n57b_Ff ((k + 2 : ℕ) * t) - n57b_Ff (k * t) := by
  have := n57b_le_Ff_sub (n57b_cast_mul_nonneg ht k)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le : (k : ℝ) * t ≤ (k + 2 : ℕ) * t)
  convert this using 2; push_cast; ring

lemma n57b_step_f_hi {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    n57b_Ff ((k + 2 : ℕ) * t) - n57b_Ff (k * t) ≤ n57b_f (k * t) * (2 * t) := by
  have := n57b_Ff_sub_le (by positivity : (0 : ℝ) < k * t)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le : (k : ℝ) * t ≤ (k + 2 : ℕ) * t)
  convert this using 2; push_cast; ring

lemma n57b_step_g_lo {t : ℝ} (ht : 0 < t) (k : ℕ) :
    n57b_g ((k + 2 : ℕ) * t) * (2 * t) ≤ n57b_Fg ((k + 2 : ℕ) * t) - n57b_Fg (k * t) := by
  have := n57b_le_Fg_sub (n57b_cast_mul_nonneg ht k)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le : (k : ℝ) * t ≤ (k + 2 : ℕ) * t)
  convert this using 2; push_cast; ring

lemma n57b_step_g_hi {t : ℝ} (ht : 0 < t) (k : ℕ) :
    n57b_Fg ((k + 2 : ℕ) * t) - n57b_Fg (k * t) ≤ n57b_g (k * t) * (2 * t) := by
  have := n57b_Fg_sub_le (n57b_cast_mul_nonneg ht k)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) ht.le : (k : ℝ) * t ≤ (k + 2 : ℕ) * t)
  convert this using 2; push_cast; ring

lemma n57b_Ff_mono_nat {t : ℝ} (ht : 0 < t) {k l : ℕ} (h : k ≤ l) :
    n57b_Ff (k * t) ≤ n57b_Ff (l * t) :=
  n57b_Ff_mono (n57b_cast_mul_nonneg ht k) (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht.le)

lemma n57b_Fg_mono_nat {t : ℝ} (ht : 0 < t) {k l : ℕ} (h : k ≤ l) :
    n57b_Fg (k * t) ≤ n57b_Fg (l * t) :=
  n57b_Fg_mono (n57b_cast_mul_nonneg ht k) (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht.le)

lemma n57b_odd_upper {t : ℝ} (ht : 0 < t) (m n : ℕ) (hmn : 2 * m ≤ n + 1) :
    ∑ i ∈ range m, n57b_f ((2 * i + 1 : ℕ) * t) ≤
      n57b_f t + (n57b_Ff (n * t) - n57b_Ff 0) / (2 * t) := by
  have hft := n57b_f_nonneg ht
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have hF0 : n57b_Ff ((0 : ℕ) * t) = n57b_Ff 0 := by simp
  rcases m with _ | m
  · have := n57b_Ff_mono_nat ht (Nat.zero_le n)
    rw [hF0] at this
    simp only [range_zero, sum_empty]
    have : 0 ≤ (n57b_Ff (n * t) - n57b_Ff 0) / (2 * t) := div_nonneg (by linarith) h2t.le
    linarith
  rw [sum_range_succ']
  have key : ∑ i ∈ range m, n57b_f ((2 * (i + 1) + 1 : ℕ) * t) * (2 * t) ≤
      n57b_Ff ((2 * m + 1 : ℕ) * t) - n57b_Ff ((2 * 0 + 1 : ℕ) * t) := by
    refine n57b_telescope (F := fun i ↦ n57b_Ff ((2 * i + 1 : ℕ) * t)) (fun i ↦ ?_) m
    have := n57b_step_f_lo ht (2 * i + 1)
    rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring] at this
    exact this
  have h1 := n57b_Ff_mono_nat ht (show 2 * m + 1 ≤ n by omega)
  have h2 := n57b_Ff_mono_nat ht (Nat.zero_le 1)
  rw [hF0] at h2
  simp only [Nat.cast_one, one_mul, mul_zero, zero_add] at key h2 ⊢
  rw [← sum_mul] at key
  have : (∑ i ∈ range m, n57b_f ((2 * (i + 1) + 1 : ℕ) * t)) ≤
      (n57b_Ff (n * t) - n57b_Ff 0) / (2 * t) := by
    rw [le_div_iff₀ h2t]; linarith
  linarith

lemma n57b_odd_lower {t : ℝ} (ht : 0 < t) (m n : ℕ) (hmn : n ≤ 2 * m + 1) :
    (n57b_Ff (n * t) - n57b_Ff t) / (2 * t) ≤ ∑ i ∈ range m, n57b_f ((2 * i + 1 : ℕ) * t) := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have key : n57b_Ff ((2 * m + 1 : ℕ) * t) - n57b_Ff ((2 * 0 + 1 : ℕ) * t) ≤
      ∑ i ∈ range m, n57b_f ((2 * i + 1 : ℕ) * t) * (2 * t) := by
    refine n57b_telescope_ge (F := fun i ↦ n57b_Ff ((2 * i + 1 : ℕ) * t)) (fun i ↦ ?_) m
    have := n57b_step_f_hi ht (show 0 < 2 * i + 1 by omega)
    rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring] at this
    exact this
  have h1 := n57b_Ff_mono_nat ht hmn
  simp only [Nat.cast_one, one_mul, mul_zero, zero_add] at key
  rw [← sum_mul] at key
  rw [div_le_iff₀ h2t]; linarith

lemma n57b_even_upper {t : ℝ} (ht : 0 < t) (m n : ℕ) (hmn : 2 * m ≤ n) :
    ∑ i ∈ range m, n57b_g ((2 * i + 2 : ℕ) * t) ≤ (n57b_Fg (n * t) - n57b_Fg 0) / (2 * t) := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have key : ∑ i ∈ range m, n57b_g ((2 * i + 2 : ℕ) * t) * (2 * t) ≤
      n57b_Fg ((2 * m : ℕ) * t) - n57b_Fg ((2 * 0 : ℕ) * t) := by
    refine n57b_telescope (F := fun i ↦ n57b_Fg ((2 * i : ℕ) * t)) (fun i ↦ ?_) m
    have := n57b_step_g_lo ht (2 * i)
    rw [show 2 * i + 2 = 2 * (i + 1) by ring] at this ⊢
    exact this
  have h1 := n57b_Fg_mono_nat ht hmn
  simp only [Nat.cast_zero, zero_mul, mul_zero] at key
  rw [← sum_mul] at key
  rw [le_div_iff₀ h2t]; linarith

lemma n57b_even_lower {t : ℝ} (ht : 0 < t) (m n : ℕ) (hmn : n ≤ 2 * m + 2) :
    (n57b_Fg (n * t) - n57b_Fg 0) / (2 * t) - log 2 ≤
      ∑ i ∈ range m, n57b_g ((2 * i + 2 : ℕ) * t) := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have key : n57b_Fg ((2 * m + 2 : ℕ) * t) - n57b_Fg ((2 * 0 + 2 : ℕ) * t) ≤
      ∑ i ∈ range m, n57b_g ((2 * i + 2 : ℕ) * t) * (2 * t) := by
    refine n57b_telescope_ge (F := fun i ↦ n57b_Fg ((2 * i + 2 : ℕ) * t)) (fun i ↦ ?_) m
    have := n57b_step_g_hi ht (2 * i + 2)
    rw [show 2 * i + 2 + 2 = 2 * (i + 1) + 2 by ring] at this
    exact this
  have h1 := n57b_Fg_mono_nat ht hmn
  have h2 := n57b_step_g_hi ht 0
  have hg0 : n57b_g ((0 : ℕ) * t) = log 2 := by
    simp only [n57b_g, Nat.cast_zero, zero_mul, neg_zero, exp_zero]; norm_num
  rw [hg0] at h2
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add] at key h2
  rw [← sum_mul] at key
  have : (n57b_Fg (n * t) - n57b_Fg 0) / (2 * t) ≤
      (∑ i ∈ range m, n57b_g ((2 * i + 2 : ℕ) * t)) + log 2 := by
    rw [div_le_iff₀ h2t]; push_cast at h2 key h1 ⊢; linarith
  linarith

/-! ### The dilogarithm identity and the bounds for `log a_n` -/

/-- `∫₀^u −log(1 − e^{−2s}) ds = (π²/6 − Li₂(e^{−2u}))/2`, in antiderivative form. -/
lemma n57b_Psi {u : ℝ} (hu : 0 ≤ u) :
    (n57b_Ff u - n57b_Ff 0) - (n57b_Fg u - n57b_Fg 0) = (π ^ 2 / 6 - Li2R (exp (-2 * u))) / 2 := by
  have hy : |exp (-u)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    have := exp_le_exp.2 (show -u ≤ 0 by linarith); rwa [exp_zero] at this
  have h1 := Li2R_dup hy
  have h2 := Li2R_dup (x := 1) (by norm_num)
  have e : exp (-u) ^ 2 = exp (-2 * u) := by rw [← exp_nat_mul]; ring_nf
  rw [e] at h1
  simp only [n57b_Ff, n57b_Fg, neg_zero, exp_zero, one_pow] at *
  rw [Li2R_one] at h2 ⊢
  linarith

lemma n57b_one_sub_exp_neg_ge {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : s / 2 ≤ 1 - exp (-s) := by
  have h1 : s + 1 ≤ exp s := add_one_le_exp s
  have h2 : exp (-s) = (exp s)⁻¹ := exp_neg s
  have h3 : exp (-s) ≤ 1 / (1 + s) := by
    rw [h2, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : s / 2 ≤ 1 - 1 / (1 + s) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : 1 - 1 / (1 + s) = s / (1 + s) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- `−log (−q)_n` as an odd sum minus an even sum, with the index ranges needed. -/
lemma n57b_neg_log_poch {t : ℝ} (ht : 0 < t) (n : ℕ) : ∃ m₁ m₂ : ℕ,
    2 * m₁ ≤ n + 1 ∧ n ≤ 2 * m₁ + 1 ∧ 2 * m₂ ≤ n ∧ n ≤ 2 * m₂ + 2 ∧
    -log (n57b_poch t n) = ∑ i ∈ range m₁, n57b_f ((2 * i + 1 : ℕ) * t) -
      ∑ i ∈ range m₂, n57b_g ((2 * i + 2 : ℕ) * t) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨m, m, by omega, by omega, by omega, by omega, ?_⟩
    rw [(n57b_log_poch ht m).1, sum_sub_distrib]; ring
  · refine ⟨m + 1, m, by omega, by omega, by omega, by omega, ?_⟩
    rw [(n57b_log_poch ht m).2, sum_sub_distrib, sum_range_succ]; ring

lemma n57b_h_div {t : ℝ} (ht : 0 < t) (n : ℕ) :
    n57b_h (n * t) / t = -((n : ℝ) ^ 2 * t) +
      ((n57b_Ff (n * t) - n57b_Ff 0) - (n57b_Fg (n * t) - n57b_Fg 0)) / (2 * t) := by
  rw [n57b_Psi (n57b_cast_mul_nonneg ht n), n57b_h]
  field_simp; ring

lemma n57b_log_a_upper {t : ℝ} (ht : 0 < t) (n : ℕ) :
    log (n57b_a t n) ≤ n57b_h (n * t) / t + n57b_f t + log 2 := by
  obtain ⟨m₁, m₂, h1, -, -, h4, he⟩ := n57b_neg_log_poch ht n
  have hu := n57b_odd_upper ht m₁ n h1
  have hl := n57b_even_lower ht m₂ n h4
  rw [n57b_a_eq ht, log_div (exp_pos _).ne' (n57b_poch_pos ht n).ne', log_exp, n57b_h_div ht,
    sub_div]
  linarith

lemma n57b_log_a_lower {t : ℝ} (ht : 0 < t) (n : ℕ) :
    n57b_h (n * t) / t - (n57b_Ff t - n57b_Ff 0) / (2 * t) ≤ log (n57b_a t n) := by
  obtain ⟨m₁, m₂, -, h2, h3, -, he⟩ := n57b_neg_log_poch ht n
  have hu := n57b_odd_lower ht m₁ n h2
  have hl := n57b_even_upper ht m₂ n h3
  rw [n57b_a_eq ht, log_div (exp_pos _).ne' (n57b_poch_pos ht n).ne', log_exp, n57b_h_div ht]
  have e : (n57b_Ff (n * t) - n57b_Ff 0 - (n57b_Fg (n * t) - n57b_Fg 0)) / (2 * t) -
      (n57b_Ff t - n57b_Ff 0) / (2 * t) =
      (n57b_Ff (n * t) - n57b_Ff t) / (2 * t) - (n57b_Fg (n * t) - n57b_Fg 0) / (2 * t) := by
    ring
  linarith

/-- `∫₀^t f ≤ t·log(2e/t)` for `0 < t ≤ 1`. -/
lemma n57b_Ff_init {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    n57b_Ff t - n57b_Ff 0 ≤ t * (log 2 + 1 - log t) := by
  set D : ℝ → ℝ := fun s ↦ s * (log 2 + 1) - s * log s - n57b_Ff s with hD
  have hmono : MonotoneOn D (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (f' := fun s ↦ log 2 - log s - n57b_f s) ?_ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · refine ((continuous_id.mul continuous_const).continuousOn.sub
        continuous_mul_log.continuousOn).sub (n57b_continuousOn_Ff.mono fun s hs ↦ hs.1)
    · rw [interior_Icc] at hs
      have h0 : s ≠ 0 := hs.1.ne'
      have := (((hasDerivAt_id s).mul_const (log 2 + 1)).sub (hasDerivAt_mul_log h0)).sub
        (n57b_hasDerivAt_Ff hs.1)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · rw [interior_Icc] at hs
      have h1 := n57b_one_sub_exp_neg_ge hs.1 (by linarith [hs.2])
      have h2 : log s ≤ log (2 * (1 - exp (-s))) := log_le_log hs.1 (by linarith)
      have hs0 := hs.1
      rw [log_mul (by norm_num) (by linarith : (0 : ℝ) < 1 - exp (-s)).ne'] at h2
      simp only [n57b_f]; linarith
  have := hmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
  simp only [hD, zero_mul, log_zero, mul_zero, sub_zero, zero_sub] at this
  linarith

lemma n57b_exp_f {t : ℝ} (ht : 0 < t) : exp (n57b_f t) = (1 - exp (-t))⁻¹ := by
  rw [n57b_f, exp_neg, exp_log (by linarith [n57b_exp_neg_lt_one ht])]

/-- `a_n ≤ (4/t)·e^{h(nt)/t}`. -/
lemma n57b_a_upper {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    n57b_a t n ≤ 4 / t * exp (n57b_h (n * t) / t) := by
  have hpos := n57b_a_pos ht n
  have h1 := n57b_log_a_upper ht n
  have h2 : n57b_a t n ≤ exp (n57b_h (n * t) / t) * exp (n57b_f t) * 2 := by
    rw [← exp_log hpos, ← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add, ← exp_add]
    exact exp_le_exp.2 h1
  have h3 := n57b_one_sub_exp_neg_ge ht ht1
  have h4 : exp (n57b_f t) ≤ 2 / t := by
    rw [n57b_exp_f ht, ← one_div, div_le_div_iff₀ (by linarith) ht]; linarith
  calc n57b_a t n ≤ exp (n57b_h (n * t) / t) * exp (n57b_f t) * 2 := h2
    _ ≤ exp (n57b_h (n * t) / t) * (2 / t) * 2 := by gcongr
    _ = 4 / t * exp (n57b_h (n * t) / t) := by ring

/-- `(t/2e)^{1/2}·e^{h(nt)/t} ≤ a_n` (the lower bound of Lemma P161 (b) of v167). -/
lemma n57b_a_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    √(t / (2 * exp 1)) * exp (n57b_h (n * t) / t) ≤ n57b_a t n := by
  have hpos := n57b_a_pos ht n
  have h1 := n57b_log_a_lower ht n
  have h2 := n57b_Ff_init ht ht1
  have h3 : (n57b_Ff t - n57b_Ff 0) / (2 * t) ≤ (log 2 + 1 - log t) / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hs : √(t / (2 * exp 1)) = exp ((log t - log 2 - 1) / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity), log_div ht.ne' (by positivity),
      log_mul (by norm_num) (exp_pos _).ne', log_exp]; ring_nf
  rw [hs, ← exp_add, ← exp_log hpos]
  exact exp_le_exp.2 (by linarith)

/-! ### The function `h` -/

/-- `h′(u) = −2u − ½·log(1 − e^{−2u})`. -/
def n57b_h1 (u : ℝ) : ℝ := -2 * u - log (1 - exp (-2 * u)) / 2

lemma n57b_h_eq (u : ℝ) : n57b_h u = -u ^ 2 + (π ^ 2 / 6 + n57b_Ff (2 * u)) / 4 := by
  rw [n57b_h, n57b_Ff, neg_mul]; ring

lemma n57b_h1_eq (u : ℝ) : n57b_h1 u = -2 * u + n57b_f (2 * u) / 2 := by
  rw [n57b_h1, n57b_f, neg_mul]; ring

lemma n57b_hasDerivAt_h {u : ℝ} (hu : 0 < u) : HasDerivAt n57b_h (n57b_h1 u) u := by
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  have := ((hasDerivAt_pow 2 u).neg).add
    (((n57b_hasDerivAt_Ff (by linarith : 0 < 2 * u)).comp u h2).const_add (π ^ 2 / 6)
      |>.div_const 4)
  have e : n57b_h = fun u ↦ -u ^ 2 + (π ^ 2 / 6 + n57b_Ff (2 * u)) / 4 := by
    funext u; exact n57b_h_eq u
  rw [e]
  refine this.congr_deriv ?_
  rw [n57b_h1_eq]; push_cast; ring

lemma n57b_continuousOn_h : ContinuousOn n57b_h (Ici 0) := by
  have e : n57b_h = fun u ↦ -u ^ 2 + (π ^ 2 / 6 + n57b_Ff (2 * u)) / 4 := by
    funext u; exact n57b_h_eq u
  rw [e]
  refine ((continuous_pow 2).neg.continuousOn).add
    ((continuousOn_const.add (n57b_continuousOn_Ff.comp (by fun_prop) fun u hu ↦ ?_)).div_const 4)
  simp only [Set.mem_Ici] at hu ⊢; linarith

lemma n57b_inv_gold : goldenRatio⁻¹ = goldenRatio - 1 := by
  have h := goldenRatio_sq
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  linear_combination h

lemma n57b_exp_two_us : exp (-2 * n57b_us) = goldenRatio⁻¹ := by
  rw [n57b_us, show -2 * (log goldenRatio / 2) = -log goldenRatio by ring, exp_neg,
    exp_log goldenRatio_pos]

lemma n57b_us_pos : 0 < n57b_us := by
  have := log_pos one_lt_goldenRatio
  rw [n57b_us]; linarith

/-- `h(u*) = π²/60`. -/
lemma n57b_h_us : n57b_h n57b_us = π ^ 2 / 60 := by
  rw [n57b_h, n57b_exp_two_us, Li2R_inv_gold, n57b_us]; ring

/-- `f(2u*) = 2·log φ`. -/
lemma n57b_f_two_us : n57b_f (2 * n57b_us) = 2 * log goldenRatio := by
  have e : 1 - exp (-(2 * n57b_us)) = goldenRatio⁻¹ ^ 2 := by
    rw [← neg_mul, n57b_exp_two_us, n57b_inv_gold]
    have := goldenRatio_sq; nlinarith
  rw [n57b_f, e, log_pow, log_inv]; push_cast; ring

/-- `h′(u*) = 0`. -/
lemma n57b_h1_us : n57b_h1 n57b_us = 0 := by
  have := n57b_f_two_us
  rw [n57b_f, ← neg_mul] at this
  rw [n57b_h1, n57b_us] at *
  linarith

/-- `h(u) ≤ π²/60 − (u − u*)²` for `u ≥ 0`. -/
lemma n57b_h_le_quad {u : ℝ} (hu : 0 ≤ u) : n57b_h u ≤ π ^ 2 / 60 - (u - n57b_us) ^ 2 := by
  set G : ℝ → ℝ := fun u ↦ n57b_h u + (u - n57b_us) ^ 2 with hG
  have hc : ContinuousOn G (Ici 0) :=
    n57b_continuousOn_h.add (by fun_prop)
  have hd : ∀ x, 0 < x → HasDerivAt G (n57b_f (2 * x) / 2 - log goldenRatio) x := by
    intro x hx
    have := (n57b_hasDerivAt_h hx).add (((hasDerivAt_id x).sub_const n57b_us).pow 2)
    refine this.congr_deriv ?_
    rw [n57b_h1_eq, n57b_us]; simp only [id_eq]; push_cast; ring
  have hus := n57b_us_pos
  have hfus := n57b_f_two_us
  have hGus : G n57b_us = π ^ 2 / 60 := by simp [hG, n57b_h_us]
  suffices G u ≤ G n57b_us by
    rw [hGus] at this; simp only [hG] at this; linarith
  rcases le_total u n57b_us with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 n57b_us)
      (f' := fun x ↦ n57b_f (2 * x) / 2 - log goldenRatio) (hc.mono Icc_subset_Ici_self)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) ⟨hu, h⟩ ⟨hus.le, le_rfl⟩ h
    · rw [interior_Icc] at hx; exact (hd x hx.1).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have := n57b_f_anti (by linarith [hx.1] : 0 < 2 * x) (by linarith [hx.2] :
        2 * x ≤ 2 * n57b_us)
      linarith
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici n57b_us)
      (f' := fun x ↦ n57b_f (2 * x) / 2 - log goldenRatio) (hc.mono (Ici_subset_Ici.2 hus.le))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (le_refl n57b_us) h h
    · rw [interior_Ici] at hx
      exact (hd x (by linarith [show n57b_us < x from hx])).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have := n57b_f_anti (by linarith : 0 < 2 * n57b_us)
        (by linarith [show n57b_us < x from hx] : 2 * n57b_us ≤ 2 * x)
      linarith

lemma n57b_Li2R_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Li2R x :=
  tsum_nonneg fun m ↦ by positivity

/-- `h(u) ≤ π²/24 − u²` for `u ≥ 0`. -/
lemma n57b_h_le_sq (u : ℝ) : n57b_h u ≤ π ^ 2 / 24 - u ^ 2 := by
  have := n57b_Li2R_nonneg (exp_pos (-2 * u)).le
  rw [n57b_h]; linarith

/-! ### The sign identity and Lemma P160 (c) -/

lemma n57b_exp_zpow (x : ℝ) (z : ℤ) : exp x ^ z = exp (z * x) := by
  rw [← rpow_intCast, ← exp_mul]; ring_nf

/-- `T_n(e) = (−1)^{n(1+e/2)}·a_n·x_n^{e/2}` with `e = 2k`. -/
lemma n57b_T_eq {t : ℝ} (ht : 0 < t) (k : ℤ) (n : ℕ) :
    n57b_T t k n = (-1) ^ ((n : ℤ) * (1 + k)) * n57b_a t n * n57b_x t n ^ k := by
  have hsign : ((-1 : ℝ) ^ ((n : ℤ) ^ 2 + k * n)) = (-1) ^ ((n : ℤ) * (1 + k)) := by
    have hev : Even ((n : ℤ) * ((n : ℤ) - 1)) := Int.even_mul_pred_self _
    rw [show (n : ℤ) ^ 2 + k * n = (n : ℤ) * (1 + k) + (n : ℤ) * ((n : ℤ) - 1) by ring,
      zpow_add₀ (by norm_num), hev.neg_one_zpow, mul_one]
  rw [n57b_T, n57b_a_eq ht, n57b_x, n57b_q, neg_eq_neg_one_mul, mul_zpow, hsign, n57b_exp_zpow,
    n57b_exp_zpow, mul_div_assoc, mul_assoc, div_mul_eq_mul_div, ← exp_add]
  congr 3; push_cast; ring

lemma n57b_abs_T_le {t : ℝ} (ht : 0 < t) {k : ℤ} (hk : 0 ≤ k) (n : ℕ) :
    |n57b_T t k n| ≤ n57b_a t n := by
  rw [n57b_T_eq ht, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (n57b_a_pos ht n), n57b_x, abs_of_pos (zpow_pos (exp_pos _) _)]
  refine mul_le_of_le_one_right (n57b_a_pos ht n).le ?_
  have h1 : exp (-((n : ℝ) * t)) ≤ 1 := by
    have := exp_le_exp.2 (show -((n : ℝ) * t) ≤ 0 by
      have := n57b_cast_mul_nonneg ht n; linarith)
    rwa [exp_zero] at this
  lift k to ℕ using hk
  rw [zpow_natCast]
  exact pow_le_one₀ (exp_pos _).le h1

/-- **Lemma P160 (c)** of v166.

[formalises: v166 Lemma P160 (c)]

Scope: `q = −e^{−t}` with `0 < t ≤ 1`; `e = 2k` with `k : ℤ`, `k ≥ 0`, and `T_n(e)` is
`n57b_T t k n = q^{n²+kn}/(−q)_n`, `(−q)_n = Π_{j=1}^n (1 + q^j)` (`n57b_poch`). `h` is
`n57b_h` with `Li₂ = V189.Li2R`; the bounds on `h` are stated for `u ≥ 0` (`Li2R` is the series,
which diverges for `e^{−2u} > 1`); `h(u) ≤ π²/24 − u²` holds for all real `u`. The equality case
is `h(u*) = π²/60` at `u* = (log φ)/2`, i.e. `e^{−2u*} = 1/φ`. The bound `h ≤ π²/60` is obtained
from the sharper `h(u) ≤ π²/60 − (u − u*)²` (Lemma P161 (d) of v167). -/
theorem n57b_lemmaP160c {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∀ k : ℤ, 0 ≤ k → ∀ n : ℕ, |n57b_T t k n| ≤ 4 / t * exp (n57b_h (n * t) / t)) ∧
    (∀ u : ℝ, 0 ≤ u → n57b_h u ≤ π ^ 2 / 60) ∧
    exp (-2 * n57b_us) = goldenRatio⁻¹ ∧ n57b_h n57b_us = π ^ 2 / 60 ∧
    (∀ u : ℝ, n57b_h u ≤ π ^ 2 / 24 - u ^ 2) := by
  refine ⟨fun k hk n ↦ (n57b_abs_T_le ht hk n).trans (n57b_a_upper ht ht1 n), fun u hu ↦ ?_,
    n57b_exp_two_us, n57b_h_us, n57b_h_le_sq⟩
  have := n57b_h_le_quad hu
  nlinarith [sq_nonneg (u - n57b_us)]

end MockTheta.N57
