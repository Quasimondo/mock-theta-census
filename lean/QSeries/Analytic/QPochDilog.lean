module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries
public import QSeries.Analytic.RootPochTwoSided
import Mathlib.Tactic

/-!
# Real Gaussian binomials against the dilogarithm

For `t ≥ 0` let `Φ(t) = −Σ_{r≥1}(1 − e^{−rt})/r² = Li₂(e^{−t}) − π²/6` (`qdPhi`). Then
`−π²/6 ≤ Φ ≤ 0`, `Φ(0) = 0`, `Φ` is antitone and `Φ(t)/t` is monotone on `(0, ∞)`, and

  `Φ(A + C) − Φ(A) − Φ(C) = Σ_{r≥1}(1 − e^{−rA})(1 − e^{−rC})/r²` (`qdPhi_add_sub`).

For `0 < Q < 1`, `ε = −log Q` the real Gaussian binomial satisfies (`qChoose_le_exp_qdPhi`)

  `[a + c; a]_Q ≤ exp((Φ(ε(a + c)) − Φ(εa) − Φ(εc))/ε)`,

from `log[a + c; a]_Q = Σ_{r≥1} (1 − w^c)/r · Σ_{j=1}^a w^j` (`w = Q^r`) and `w/(1 − w) ≤ 1/(rε)`.
This is the bound behind the exponential rates `(1/ε)·(dilogarithm terms)` of multisums with
Gaussian binomials at real `q → 1`.
-/

@[expose] public section

open Finset Real
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- `Φ(t) = −Σ_{r≥1}(1 − e^{−rt})/r²`, i.e. `Li₂(e^{−t}) − π²/6` for `t ≥ 0`. -/
def qdPhi (t : ℝ) : ℝ := -∑' r : ℕ, (1 - exp (-(((r : ℝ) + 1) * t))) / ((r : ℝ) + 1) ^ 2

lemma summable_inv_succ_sq : Summable fun r : ℕ ↦ 1 / ((r : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

lemma hasSum_inv_succ_sq : HasSum (fun r : ℕ ↦ 1 / ((r : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using h

lemma qdPhi_term_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    0 ≤ (1 - exp (-(((r : ℝ) + 1) * t))) / ((r : ℝ) + 1) ^ 2 := by
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg, exp_le_one_iff, neg_nonpos]; positivity

lemma qdPhi_term_le (t : ℝ) (r : ℕ) :
    (1 - exp (-(((r : ℝ) + 1) * t))) / ((r : ℝ) + 1) ^ 2 ≤ 1 / ((r : ℝ) + 1) ^ 2 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [exp_pos (-(((r : ℝ) + 1) * t))]

lemma qdPhi_summable {t : ℝ} (ht : 0 ≤ t) :
    Summable fun r : ℕ ↦ (1 - exp (-(((r : ℝ) + 1) * t))) / ((r : ℝ) + 1) ^ 2 :=
  summable_inv_succ_sq.of_nonneg_of_le (qdPhi_term_nonneg ht) (qdPhi_term_le t)

lemma qdPhi_zero : qdPhi 0 = 0 := by simp [qdPhi]

lemma qdPhi_nonpos {t : ℝ} (ht : 0 ≤ t) : qdPhi t ≤ 0 := by
  rw [qdPhi, neg_nonpos]; exact tsum_nonneg (qdPhi_term_nonneg ht)

lemma neg_pi_sq_div_six_le_qdPhi {t : ℝ} (ht : 0 ≤ t) : -(π ^ 2 / 6) ≤ qdPhi t := by
  rw [qdPhi, neg_le_neg_iff, ← hasSum_inv_succ_sq.tsum_eq]
  exact (qdPhi_summable ht).tsum_le_tsum (qdPhi_term_le t) summable_inv_succ_sq

/-- `Φ` is antitone on `[0, ∞)`. -/
lemma qdPhi_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : qdPhi t ≤ qdPhi s := by
  rw [qdPhi, qdPhi, neg_le_neg_iff]
  refine (qdPhi_summable hs).tsum_le_tsum (fun r ↦ ?_) (qdPhi_summable (hs.trans hst))
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : exp (-(((r : ℝ) + 1) * t)) ≤ exp (-(((r : ℝ) + 1) * s)) := by
    apply exp_le_exp.2; have : ((r : ℝ) + 1) * s ≤ ((r : ℝ) + 1) * t := by gcongr
    linarith
  linarith

/-- `(1 − e^{−x})/x` is antitone on `(0, ∞)`. -/
lemma one_sub_exp_neg_div_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 - exp (-y)) / y ≤ (1 - exp (-x)) / x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [div_le_div_iff₀ hy hx]
  -- `x(1 − e^{−y}) ≤ y(1 − e^{−x})`: the function `1 − e^{−x}` is concave
  have hc : ConcaveOn ℝ (Set.Ici 0) fun z : ℝ ↦ 1 - exp (-z) := by
    have : ConvexOn ℝ (Set.Ici 0) fun z : ℝ ↦ exp (-z) :=
      (convexOn_exp.comp_linearMap (LinearMap.id.smulRight (-1 : ℝ))).subset
        (Set.subset_univ _) (convex_Ici 0) |>.congr (by intro z _; simp)
    have h1 : ConcaveOn ℝ (Set.Ici 0) fun _ : ℝ ↦ (1 : ℝ) := concaveOn_const 1 (convex_Ici 0)
    exact h1.sub this
  have hxy' : x / y ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hy).2 hxy⟩
  have h := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) (by linarith [hxy'.2] :
      (0 : ℝ) ≤ 1 - x / y) hxy'.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, neg_zero, exp_zero, sub_self] at h
  rw [show x / y * y = x by field_simp] at h
  have := mul_le_mul_of_nonneg_right h hy.le
  rw [show x / y * (1 - exp (-y)) * y = x * (1 - exp (-y)) by field_simp] at this
  linarith

/-- `Φ(t)/t` is monotone on `(0, ∞)`. -/
lemma qdPhi_div_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : qdPhi s / s ≤ qdPhi t / t := by
  have ht : 0 < t := hs.trans_le hst
  have key : ∀ x : ℝ, 0 < x → qdPhi x / x =
      -∑' r : ℕ, (1 - exp (-(((r : ℝ) + 1) * x))) / (((r : ℝ) + 1) * x) / ((r : ℝ) + 1) := by
    intro x hx
    rw [qdPhi, neg_div, ← tsum_div_const]
    congr 2; funext r; field_simp
  rw [key s hs, key t ht, neg_le_neg_iff]
  have hsum : ∀ x : ℝ, 0 < x → Summable fun r : ℕ ↦
      (1 - exp (-(((r : ℝ) + 1) * x))) / (((r : ℝ) + 1) * x) / ((r : ℝ) + 1) := by
    intro x hx
    refine ((qdPhi_summable hx.le).div_const x).congr fun r ↦ ?_
    field_simp
  refine (hsum t ht).tsum_le_tsum (fun r ↦ ?_) (hsum s hs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_sub_exp_neg_div_anti (by positivity) (by gcongr)

/-- `Φ(A + C) − Φ(A) − Φ(C) = Σ_{r≥1}(1 − e^{−rA})(1 − e^{−rC})/r²`. -/
lemma qdPhi_add_sub {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    HasSum (fun r : ℕ ↦ (1 - exp (-(((r : ℝ) + 1) * A))) * (1 - exp (-(((r : ℝ) + 1) * C))) /
      ((r : ℝ) + 1) ^ 2) (qdPhi (A + C) - qdPhi A - qdPhi C) := by
  have h1 := (qdPhi_summable (add_nonneg hA hC)).hasSum
  have h2 := (qdPhi_summable hA).hasSum
  have h3 := (qdPhi_summable hC).hasSum
  have h := (h2.add h3).sub h1
  rw [qdPhi, qdPhi, qdPhi]
  convert h using 1
  · funext r
    have : exp (-(((r : ℝ) + 1) * (A + C))) =
        exp (-(((r : ℝ) + 1) * A)) * exp (-(((r : ℝ) + 1) * C)) := by
      rw [← exp_add]; ring_nf
    rw [this]; ring
  · ring

lemma sum_pow_succ_mul_one_sub (w : ℝ) (a : ℕ) :
    (∑ j ∈ range a, w ^ (j + 1)) * (1 - w) = w * (1 - w ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, add_mul, ih]; ring

/-- **The real Gaussian binomial against the dilogarithm**: for `0 < Q < 1`, `ε = −log Q`,
`[a + c; a]_Q ≤ exp((Φ(ε(a + c)) − Φ(εa) − Φ(εc))/ε)`. -/
theorem qChoose_le_exp_qdPhi {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (a c : ℕ) :
    qChoose Q (a + c) a ≤ exp ((qdPhi (-log Q * (a + c)) - qdPhi (-log Q * a) -
      qdPhi (-log Q * c)) / (-log Q)) := by
  set ε := -log Q with hε
  have hε0 : 0 < ε := by rw [hε, neg_pos]; exact log_neg hQ0 hQ1
  have hQe : Q = exp (-ε) := by rw [hε, neg_neg, exp_log hQ0]
  -- the product form
  have hpos : ∀ j : ℕ, 0 < 1 - Q ^ (j + 1) := fun j ↦ by
    rw [sub_pos]; exact pow_lt_one₀ hQ0.le hQ1 (by omega)
  have hprod : qChoose Q (a + c) a =
      ∏ j ∈ range a, ((1 - Q ^ (c + j + 1)) / (1 - Q ^ (j + 1))) := by
    have hid := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) (Nat.le_add_right a c)
    rw [Nat.add_sub_cancel_left] at hid
    have hA : ∀ n : ℕ, (Q; Q)_n = ∏ j ∈ range n, (1 - Q ^ (j + 1)) := qPoch_self_eq_prod Q
    rw [hA, hA, hA] at hid
    have hc0 : 0 < ∏ j ∈ range c, (1 - Q ^ (j + 1)) := prod_pos fun j _ ↦ hpos j
    have ha0 : 0 < ∏ j ∈ range a, (1 - Q ^ (j + 1)) := prod_pos fun j _ ↦ hpos j
    have hsplit : ∏ j ∈ range (a + c), (1 - Q ^ (j + 1)) =
        (∏ j ∈ range c, (1 - Q ^ (j + 1))) * ∏ j ∈ range a, (1 - Q ^ (c + j + 1)) := by
      rw [add_comm a c, prod_range_add]
    rw [prod_div_distrib, eq_div_iff ha0.ne']
    have := hid.trans hsplit
    field_simp at this ⊢
    nlinarith [this]
  rw [hprod]
  have hfac : ∀ j : ℕ, 0 < (1 - Q ^ (c + j + 1)) / (1 - Q ^ (j + 1)) := fun j ↦
    div_pos (by rw [sub_pos]; exact pow_lt_one₀ hQ0.le hQ1 (by omega)) (hpos j)
  rw [← exp_log (prod_pos fun j _ ↦ hfac j), log_prod (fun j _ ↦ (hfac j).ne')]
  apply exp_le_exp.2
  -- each logarithm as a series
  have hlog : ∀ y : ℝ, 0 ≤ y → y < 1 →
      HasSum (fun r : ℕ ↦ y ^ (r + 1) / ((r : ℝ) + 1)) (-log (1 - y)) := fun y h0 h1 ↦
    hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1)
  have hterm : ∀ j : ℕ, HasSum (fun r : ℕ ↦ (Q ^ (r + 1)) ^ (j + 1) *
      (1 - (Q ^ (r + 1)) ^ c) / ((r : ℝ) + 1))
      (log ((1 - Q ^ (c + j + 1)) / (1 - Q ^ (j + 1)))) := by
    intro j
    have h1 := hlog (Q ^ (j + 1)) (by positivity) (pow_lt_one₀ hQ0.le hQ1 (by omega))
    have h2 := hlog (Q ^ (c + j + 1)) (by positivity) (pow_lt_one₀ hQ0.le hQ1 (by omega))
    have h3 : 1 - Q ^ (c + j + 1) ≠ 0 := by
      have := pow_lt_one₀ hQ0.le hQ1 (show c + j + 1 ≠ 0 by omega); linarith
    rw [log_div h3 (hpos j).ne']
    convert h1.sub h2 using 1
    · funext r; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    · ring
  have hsum := hasSum_sum (s := range a) fun j _ ↦ hterm j
  -- the comparison series
  set A : ℝ := ε * a
  set C : ℝ := ε * c
  have hB := qdPhi_add_sub (A := A) (C := C) (by positivity) (by positivity)
  have hB' := hB.div_const ε
  rw [show ε * ((a : ℝ) + c) = A + C by ring]
  refine hasSum_le (fun r ↦ ?_) hsum hB'
  -- termwise: `Σ_{j<a} w^{j+1}(1 − w^c)/r ≤ (1 − w^a)(1 − w^c)/(r²ε)`, `w = Q^r`
  set w := Q ^ (r + 1) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := pow_lt_one₀ hQ0.le hQ1 (by omega)
  have hwe : w = exp (-(((r : ℝ) + 1) * ε)) := by
    rw [hw, hQe, ← exp_nat_mul]; push_cast; ring_nf
  have hgeom : ∑ j ∈ range a, w ^ (j + 1) = w * (1 - w ^ a) / (1 - w) := by
    rw [eq_div_iff (by linarith)]
    exact sum_pow_succ_mul_one_sub w a
  have hkey : w / (1 - w) ≤ 1 / (((r : ℝ) + 1) * ε) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity), one_mul]
    have := add_one_le_exp (((r : ℝ) + 1) * ε)
    have hx : w * exp (((r : ℝ) + 1) * ε) = 1 := by rw [hwe, ← exp_add]; simp
    nlinarith [exp_pos (((r : ℝ) + 1) * ε)]
  have hc1 : 0 ≤ 1 - w ^ c := by rw [sub_nonneg]; exact pow_le_one₀ hw0.le hw1.le
  have ha1 : 0 ≤ 1 - w ^ a := by rw [sub_nonneg]; exact pow_le_one₀ hw0.le hw1.le
  have hwa : w ^ a = exp (-(((r : ℝ) + 1) * A)) := by
    rw [hwe, ← exp_nat_mul]; congr 1; ring
  have hwc : w ^ c = exp (-(((r : ℝ) + 1) * C)) := by
    rw [hwe, ← exp_nat_mul]; congr 1; ring
  rw [← hwa, ← hwc]
  calc ∑ j ∈ range a, w ^ (j + 1) * (1 - w ^ c) / ((r : ℝ) + 1)
      = (w / (1 - w)) * ((1 - w ^ a) * (1 - w ^ c) / ((r : ℝ) + 1)) := by
        rw [← sum_div, ← sum_mul, hgeom]; field_simp
    _ ≤ (1 / (((r : ℝ) + 1) * ε)) * ((1 - w ^ a) * (1 - w ^ c) / ((r : ℝ) + 1)) := by
        gcongr
    _ = (1 - w ^ a) * (1 - w ^ c) / ((r : ℝ) + 1) ^ 2 / ε := by field_simp

end QSeries.Analytic
