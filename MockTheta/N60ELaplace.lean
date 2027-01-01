module

public import MockTheta.N60EG2
public import QSeries.Analytic.CoshRatioCos
import Mathlib.Tactic

/-!
# The Laplace transform of `g₂` on the imaginary axis

With `G(y) = g₂(iy) = Σ n·χ(n)·e^{−πn²y/8}` (`MockTheta.N60.n60e_G`):

  `D(t) = ∫₀^∞ G(y)·e^{−πt²y} dy = 2√2·cosh(π√2t/2)/cosh(π√2t)`  (`n60e_D_eq`),

that is `D(t) = 2√2·h(√2t)` with `h(w) = cosh(πw/2)/cosh(πw)`. The termwise Laplace transform of
`G` is only conditionally convergent, so the proof compares differences:

* `n60e_hasSum_D_sub`: `D(t) − D(0) = Σ n·χ(n)·[1/(π(n² /8 + t²)) − 8/(πn²)]` (absolutely
  convergent; termwise integration of `G(y)·(e^{−πt²y} − 1)`);
* `n60e_hasSum_kc`: `cosh(y)/cosh(2y) = Σ χ(n)·e^{−ny}` for `y > 0`;
* `n60e_hasSum_S_sub`: with `S(x) = ∫₀^∞ cos(xy)·cosh(y)/cosh(2y) dy`,
  `S(x) − S(0) = Σ χ(n)·[n/(n² + x²) − 1/n]`;
* so `D(t) − D(0) = (8/π)·(S(2√2t) − S(0))`; `S` is explicit
  (`QSeries.Analytic.integral_Ioi_cos_mul_cosh_div_cosh_two`), and `D(t) → 0`,
  `(8/π)·S(2√2t) → 0` as `t → ∞` fix the constant.
-/

@[expose] public section

open Complex Set Filter MeasureTheory Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N60

/-- `D(t) = ∫₀^∞ G(y)·e^{−πt²y} dy`. -/
def n60e_D (t : ℝ) : ℝ := ∫ y in Ioi 0, n60e_G y * Real.exp (-(π * t ^ 2 * y))

/-- `S(x) = ∫₀^∞ cos(xy)·cosh(y)/cosh(2y) dy`. -/
def n60e_S (x : ℝ) : ℝ := ∫ y in Ioi 0, Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y))

/-! ### Elementary integrals -/

lemma n60e_integral_exp_neg {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(a * y)) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [mul_zero, Real.exp_zero, neg_mul] at h
  rw [h]; field_simp

lemma n60e_integrableOn_exp_neg {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(a * y))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  simpa only [neg_mul] using h

lemma n60e_exp_cos_eq (n x y : ℝ) :
    Real.exp (-(n * y)) * Real.cos (x * y) = (cexp ((-n + I * x) * y)).re := by
  rw [Complex.exp_re]
  congr 2 <;> simp

lemma n60e_integrableOn_exp_cos {n : ℝ} (hn : 0 < n) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(n * y)) * Real.cos (x * y)) (Ioi 0) := by
  have h := (integrableOn_exp_mul_complex_Ioi (a := -n + I * x) (by simpa using hn) 0).re
  refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [RCLike.re_to_complex]
  rw [n60e_exp_cos_eq]

lemma n60e_integral_exp_cos {n : ℝ} (hn : 0 < n) (x : ℝ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-(n * y)) * Real.cos (x * y) = n / (n ^ 2 + x ^ 2) := by
  have hi := integrableOn_exp_mul_complex_Ioi (a := -n + I * x) (by simpa using hn) 0
  simp only [n60e_exp_cos_eq]
  have h := integral_re hi
  simp only [RCLike.re_to_complex] at h
  rw [h, integral_exp_mul_complex_Ioi (by simpa using hn)]
  have hne : (-n + I * x : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [ofReal_zero, mul_zero, Complex.exp_zero, show -(1 : ℂ) / (-n + I * x) =
    ((n : ℂ) + I * x) / ((n ^ 2 + x ^ 2 : ℝ) : ℂ) by
      have : ((n ^ 2 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : n ^ 2 + x ^ 2 ≠ 0)
      field_simp
      push_cast
      ring_nf
      rw [I_sq]
      ring]
  rw [div_ofReal_re]
  simp

/-! ### `cosh y/cosh 2y` as a Dirichlet-type series -/

lemma n60e_chiZ_add_eight (i : ℕ) : n60e_chiZ ((i + 8 : ℕ) : ℤ) = n60e_chiZ i :=
  n60e_chiZ_congr (by push_cast; omega)

/-- `cosh(y)/cosh(2y) = Σ_{n≥0} χ(n)·e^{−ny}` for `y > 0`. -/
theorem n60e_hasSum_kc {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ (n60e_chiZ n : ℝ) * Real.exp (-(n * y)))
      (Real.cosh y / Real.cosh (2 * y)) := by
  set r := Real.exp (-y) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ n : ℕ, Real.exp (-(n * y)) = r ^ n := fun n ↦ by
    rw [hr, ← Real.exp_nat_mul]; ring_nf
  simp only [e]
  have hs : Summable fun n : ℕ ↦ (n60e_chiZ n : ℝ) * r ^ n := by
    refine (summable_geometric_of_lt_one hr0.le hr1).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr0 n)]
    have := n60e_abs_chiZ_le n
    nlinarith [pow_pos hr0 n]
  have h8 := hs.sum_add_tsum_nat_add 8
  have hsh : ∀ i : ℕ, (n60e_chiZ ((i + 8 : ℕ) : ℤ) : ℝ) * r ^ (i + 8) =
      r ^ 8 * ((n60e_chiZ i : ℝ) * r ^ i) := fun i ↦ by rw [n60e_chiZ_add_eight]; ring
  simp only [hsh, tsum_mul_left] at h8
  have hfin : ∑ i ∈ Finset.range 8, (n60e_chiZ i : ℝ) * r ^ i = r + r ^ 3 - r ^ 5 - r ^ 7 := by
    simp [Finset.sum_range_succ, n60e_chiZ]
    ring
  rw [hfin] at h8
  set T := ∑' n : ℕ, (n60e_chiZ n : ℝ) * r ^ n with hT
  have hT' : T = (r + r ^ 3) / (1 + r ^ 4) := by
    have h4 : 0 < 1 + r ^ 4 := by positivity
    have h1 : 0 < 1 - r ^ 4 := by
      have : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
      linarith
    rw [eq_div_iff h4.ne']
    have h5 : (1 - r ^ 4) * (T * (1 + r ^ 4) - (r + r ^ 3)) = 0 := by
      linear_combination (-1 : ℝ) * h8
    have h6 := (mul_eq_zero.1 h5).resolve_left h1.ne'
    linarith
  have hk : Real.cosh y / Real.cosh (2 * y) = (r + r ^ 3) / (1 + r ^ 4) := by
    have hey : Real.exp y = r⁻¹ := by rw [hr, Real.exp_neg, inv_inv]
    rw [Real.cosh_eq, Real.cosh_eq, show 2 * y = y + y by ring, Real.exp_add, neg_add,
      Real.exp_add, ← hr, hey]
    field_simp
  rw [hk, ← hT']
  exact hs.hasSum

/-! ### `S(x) − S(0)` -/

/-- `S(x) − S(0) = Σ χ(n)·[n/(n² + x²) − 1/n]`. -/
theorem n60e_hasSum_S_sub (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n60e_chiZ n : ℝ) * ((n : ℝ) / ((n : ℝ) ^ 2 + x ^ 2) - 1 / n))
      (n60e_S x - n60e_S 0) := by
  set F : ℕ → ℝ → ℝ := fun n y ↦
    (n60e_chiZ n : ℝ) * (Real.exp (-(n * y)) * Real.cos (x * y) - Real.exp (-(n * y)))
    with hF
  have hF0 : F 0 = fun _ ↦ 0 := by
    funext y; simp [hF, n60e_chiZ_zero]
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hF0]; exact integrable_zero _ _ _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ((n60e_integrableOn_exp_cos hn' x).sub (n60e_integrableOn_exp_neg hn')).const_mul _
  have hFval : ∀ n : ℕ, ∫ y in Ioi 0, F n y =
      (n60e_chiZ n : ℝ) * ((n : ℝ) / ((n : ℝ) ^ 2 + x ^ 2) - 1 / n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hF0]; simp [n60e_chiZ_zero]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hF]
    rw [integral_const_mul, integral_sub (n60e_integrableOn_exp_cos hn' x)
      (n60e_integrableOn_exp_neg hn'), n60e_integral_exp_cos hn', n60e_integral_exp_neg hn']
  -- the norms
  have hnorm : ∀ n : ℕ, ∫ y in Ioi 0, ‖F n y‖ ≤ x ^ 2 / (n : ℝ) ^ 3 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hF0]; simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hg : IntegrableOn (fun y : ℝ ↦ Real.exp (-(n * y)) - Real.exp (-(n * y)) *
        Real.cos (x * y)) (Ioi 0) :=
      (n60e_integrableOn_exp_neg hn').sub (n60e_integrableOn_exp_cos hn' x)
    have hle : ∫ y in Ioi 0, ‖F n y‖ ≤
        ∫ y in Ioi 0, (Real.exp (-(n * y)) - Real.exp (-(n * y)) * Real.cos (x * y)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hg
        (Eventually.of_forall fun y ↦ ?_)
      simp only [hF, Real.norm_eq_abs]
      rw [abs_mul]
      have h1 := n60e_abs_chiZ_le n
      have h2 : 0 ≤ Real.exp (-(n * y)) - Real.exp (-(n * y)) * Real.cos (x * y) := by
        have := Real.cos_le_one (x * y)
        nlinarith [Real.exp_pos (-(n * y))]
      rw [show Real.exp (-(n * y)) * Real.cos (x * y) - Real.exp (-(n * y)) =
        -(Real.exp (-(n * y)) - Real.exp (-(n * y)) * Real.cos (x * y)) by ring, abs_neg,
        abs_of_nonneg h2]
      nlinarith [abs_nonneg (n60e_chiZ n : ℝ)]
    rw [integral_sub (n60e_integrableOn_exp_neg hn') (n60e_integrableOn_exp_cos hn' x),
      n60e_integral_exp_cos hn', n60e_integral_exp_neg hn'] at hle
    refine hle.trans ?_
    have e : 1 / (n : ℝ) - n / ((n : ℝ) ^ 2 + x ^ 2) =
        x ^ 2 / ((n : ℝ) * ((n : ℝ) ^ 2 + x ^ 2)) := by
      have : 0 < (n : ℝ) ^ 2 + x ^ 2 := by positivity
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg x)) hn'.le]
  have hsum : Summable fun n : ℕ ↦ ∫ y in Ioi 0, ‖F n y‖ := by
    refine ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).mul_left
      (x ^ 2)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) fun n ↦ ?_
    rw [mul_one_div]; exact hnorm n
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  simp only [hFval] at h
  convert h using 1
  -- `S(x) − S(0) = ∫ Σ F_n`
  rw [n60e_S, n60e_S, ← integral_sub (integrableOn_cos_mul_cosh_div_cosh_two x)
    (integrableOn_cos_mul_cosh_div_cosh_two 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hk := (n60e_hasSum_kc hy).mul_left (Real.cos (x * y) - 1)
  simp only [zero_mul, Real.cos_zero]
  rw [show Real.cos (x * y) * (Real.cosh y / Real.cosh (2 * y)) -
      1 * (Real.cosh y / Real.cosh (2 * y)) =
      (Real.cos (x * y) - 1) * (Real.cosh y / Real.cosh (2 * y)) by ring, ← hk.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [hF]
  ring

/-! ### `D(t) − D(0)` -/

lemma n60e_integrableOn_G_mul {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun y ↦ n60e_G y * Real.exp (-(c * y))) (Ioi 0) := by
  refine n60e_G_integrableOn.norm.mono' ?_ ?_
  · exact (n60e_G_continuousOn.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(c * y)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < y := hy; nlinarith)
    nlinarith [abs_nonneg (n60e_G y)]

/-- `D(t) − D(0) = Σ n·χ(n)·[1/(πn²/8 + πt²) − 8/(πn²)]`. -/
theorem n60e_hasSum_D_sub (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * n60e_chiZ n *
      (1 / (π * (n : ℝ) ^ 2 / 8 + π * t ^ 2) - 8 / (π * (n : ℝ) ^ 2)))
      (n60e_D t - n60e_D 0) := by
  set b : ℝ := π * t ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  set F : ℕ → ℝ → ℝ := fun n y ↦ (n : ℝ) * n60e_chiZ n *
    (Real.exp (-((π * (n : ℝ) ^ 2 / 8 + b) * y)) - Real.exp (-(π * (n : ℝ) ^ 2 / 8 * y)))
    with hF
  have hF0 : F 0 = fun _ ↦ 0 := by funext y; simp [hF]
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hF0]; exact integrable_zero _ _ _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : 0 < π * (n : ℝ) ^ 2 / 8 := by positivity
    exact ((n60e_integrableOn_exp_neg (by linarith : 0 < π * (n : ℝ) ^ 2 / 8 + b)).sub
      (n60e_integrableOn_exp_neg ha)).const_mul _
  have hFval : ∀ n : ℕ, ∫ y in Ioi 0, F n y = (n : ℝ) * n60e_chiZ n *
      (1 / (π * (n : ℝ) ^ 2 / 8 + π * t ^ 2) - 8 / (π * (n : ℝ) ^ 2)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hF0]; simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : 0 < π * (n : ℝ) ^ 2 / 8 := by positivity
    simp only [hF]
    rw [integral_const_mul, integral_sub (n60e_integrableOn_exp_neg (by linarith))
      (n60e_integrableOn_exp_neg ha), n60e_integral_exp_neg (by linarith),
      n60e_integral_exp_neg ha]
    congr 2
    field_simp
  have hnorm : ∀ n : ℕ, ∫ y in Ioi 0, ‖F n y‖ ≤ 64 * b / π ^ 2 * (1 / (n : ℝ) ^ 3) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hF0]; simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set a : ℝ := π * (n : ℝ) ^ 2 / 8 with ha'
    have ha : 0 < a := by positivity
    have hg : IntegrableOn (fun y : ℝ ↦ (n : ℝ) * (Real.exp (-(a * y)) -
        Real.exp (-((a + b) * y)))) (Ioi 0) :=
      ((n60e_integrableOn_exp_neg ha).sub (n60e_integrableOn_exp_neg (by linarith))).const_mul _
    have hle : ∫ y in Ioi 0, ‖F n y‖ ≤
        ∫ y in Ioi 0, (n : ℝ) * (Real.exp (-(a * y)) - Real.exp (-((a + b) * y))) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hg ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      simp only [hF, Real.norm_eq_abs]
      have h2 : Real.exp (-((a + b) * y)) ≤ Real.exp (-(a * y)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h3 : 0 ≤ Real.exp (-(a * y)) - Real.exp (-((a + b) * y)) := by linarith
      rw [abs_mul, abs_mul, Nat.abs_cast, show Real.exp (-((a + b) * y)) - Real.exp (-(a * y)) =
        -(Real.exp (-(a * y)) - Real.exp (-((a + b) * y))) by ring, abs_neg,
        abs_of_nonneg h3]
      have h1 := n60e_abs_chiZ_le n
      have h4 : (n : ℝ) * |(n60e_chiZ n : ℝ)| ≤ n := by nlinarith
      nlinarith
    rw [integral_const_mul, integral_sub (n60e_integrableOn_exp_neg ha)
      (n60e_integrableOn_exp_neg (by linarith)), n60e_integral_exp_neg ha,
      n60e_integral_exp_neg (by linarith)] at hle
    refine hle.trans ?_
    have e : (n : ℝ) * (1 / a - 1 / (a + b)) = (n : ℝ) * b / (a * (a + b)) := by
      field_simp; ring
    rw [e, ha']
    rw [div_le_iff₀ (by positivity)]
    have hπ := Real.pi_pos
    field_simp
    nlinarith [mul_nonneg hb0 (pow_pos hn' 7).le, mul_nonneg (mul_nonneg hb0 hb0)
      (pow_pos hn' 5).le, Real.pi_pos]
  have hsum : Summable fun n : ℕ ↦ ∫ y in Ioi 0, ‖F n y‖ := by
    refine ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).mul_left
      (64 * b / π ^ 2)).of_nonneg_of_le (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) hnorm
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  simp only [hFval] at h
  convert h using 1
  rw [n60e_D, n60e_D, ← integral_sub (n60e_integrableOn_G_mul hb0)
    (n60e_integrableOn_G_mul (c := π * 0 ^ 2) (by positivity))]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hG := (n60e_hasSum_G hy).mul_right (Real.exp (-(b * y)) - 1)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    neg_zero, Real.exp_zero, mul_one]
  rw [show n60e_G y * Real.exp (-(π * t ^ 2 * y)) - n60e_G y =
    n60e_G y * (Real.exp (-(b * y)) - 1) by rw [hb]; ring, ← hG.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [hF]
  rw [show -((π * (n : ℝ) ^ 2 / 8 + b) * y) = -(π * (n : ℝ) ^ 2 / 8 * y) + -(b * y) by ring,
    Real.exp_add]
  ring

/-! ### The closed form -/

/-- `Φ(t) = 2√2·cosh(π√2t/2)/cosh(π√2t)`. -/
def n60e_Phi (t : ℝ) : ℝ := 2 * √2 * Real.cosh (π * √2 * t / 2) / Real.cosh (π * √2 * t)

lemma n60e_S_eq (t : ℝ) : 8 / π * n60e_S (2 * √2 * t) = n60e_Phi t := by
  rw [n60e_S, integral_Ioi_cos_mul_cosh_div_cosh_two, n60e_Phi]
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show π * (2 * √2 * t) / 4 = π * √2 * t / 2 by ring,
    show π * (2 * √2 * t) / 2 = π * √2 * t by ring]
  field_simp
  linear_combination (-4 : ℝ) * h2

lemma n60e_D_sub_eq (t : ℝ) : n60e_D t - n60e_D 0 = n60e_Phi t - n60e_Phi 0 := by
  have h1 := n60e_hasSum_D_sub t
  have h2 := (n60e_hasSum_S_sub (2 * √2 * t)).mul_left (8 / π)
  rw [← n60e_S_eq, ← n60e_S_eq, show 2 * √2 * (0 : ℝ) = 0 by ring, ← mul_sub]
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n60e_chiZ_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have h2 : (2 * √2 * t) ^ 2 = 8 * t ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h2]
  have : 0 < (n : ℝ) ^ 2 + 8 * t ^ 2 := by positivity
  field_simp

lemma n60e_tendsto_D : Tendsto n60e_D atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (l := atTop) (F := fun t y ↦ n60e_G y * Real.exp (-(π * t ^ 2 * y))) (f := fun _ ↦ 0)
    (fun y ↦ |n60e_G y|) ?_ ?_ n60e_G_integrableOn.abs ?_
  · have h' : Tendsto (fun t ↦ ∫ y in Ioi 0, n60e_G y * Real.exp (-(π * t ^ 2 * y))) atTop
        (𝓝 0) := by simpa using h
    exact h'
  · exact Eventually.of_forall fun t ↦
      (n60e_G_continuousOn.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine Eventually.of_forall fun t ↦ (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun y hy ↦ ?_)
    have hy0 : 0 < y := hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(π * t ^ 2 * y)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ π * t ^ 2 * y := by positivity
      linarith)
    nlinarith [abs_nonneg (n60e_G y)]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hy0 : 0 < y := hy
    rw [show (0 : ℝ) = n60e_G y * 0 by ring]
    refine Tendsto.const_mul _ ?_
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    refine Tendsto.atTop_mul_const hy0 ?_
    exact Tendsto.const_mul_atTop Real.pi_pos (tendsto_pow_atTop two_ne_zero)

lemma n60e_tendsto_Phi : Tendsto n60e_Phi atTop (𝓝 0) := by
  have hc : 0 < π * √2 / 2 := by have := Real.sqrt_pos.2 (two_pos (α := ℝ)); positivity
  have hlim : Tendsto (fun t : ℝ ↦ 2 * √2 * (2 * Real.exp (-(π * √2 / 2 * t)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul (2 * √2 * 2)
    simpa [mul_assoc] using this
  refine squeeze_zero' (Eventually.of_forall fun t ↦ ?_) ?_ hlim
  · rw [n60e_Phi]; positivity
  refine (eventually_ge_atTop 0).mono fun t ht ↦ ?_
  set a := π * √2 / 2 * t with ha
  have ha0 : 0 ≤ a := by positivity
  rw [n60e_Phi, show π * √2 * t / 2 = a by rw [ha]; ring, show π * √2 * t = 2 * a by
    rw [ha]; ring, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-a) * Real.exp (2 * a) = Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 0 ≤ Real.exp (-a) * Real.exp (-(2 * a)) := by positivity
  nlinarith

/-- `D(t) = ∫₀^∞ G(y)·e^{−πt²y} dy = 2√2·cosh(π√2t/2)/cosh(π√2t)`. -/
theorem n60e_D_eq (t : ℝ) : n60e_D t = n60e_Phi t := by
  have hc : n60e_D 0 - n60e_Phi 0 = 0 := by
    have h1 : Tendsto (fun t ↦ n60e_D t - n60e_Phi t) atTop (𝓝 (0 - 0)) :=
      n60e_tendsto_D.sub n60e_tendsto_Phi
    have h2 : (fun t ↦ n60e_D t - n60e_Phi t) = fun _ ↦ n60e_D 0 - n60e_Phi 0 := by
      funext s; linarith [n60e_D_sub_eq s]
    rw [h2, sub_zero] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  linarith [n60e_D_sub_eq t]

end MockTheta.N60
