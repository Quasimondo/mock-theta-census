module

public import QSeries.Modular.ThetaSign
public import QSeries.Analytic.RogersRamanujanEval
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan functions as theta quotients, and their modular laws

For `x` in the upper half-plane and `q = e(x) = e^{2πix}` (`qOf x`):

* `rr_first_eq`, `rr_second_eq`: the Rogers–Ramanujan sums in theta form,
  `G(q) = Σ_j q^{j²}/(q; q)_j = e(x/60)·ϑ_{10,1}(x)/η(x)` and
  `H(q) = Σ_j q^{j²+j}/(q; q)_j = e(−11x/60)·ϑ_{10,3}(x)/η(x)`
  with `ϑ_{10,a}(x) = Σ_s (−1)^s e^{πix(10s+a)²/20}` (`thetaSgn 10 a`): the Bailey form of the
  sums (`QSeries.Analytic.hasSum_rr_first_bailey`) written as a sum over `ℤ`.
* `rrG x = q^{−1/60}G(q)`, `rrH x = q^{11/60}H(q)` with the laws under `x ↦ x + 1`
  (`rrG_add_one`, `rrH_add_one`) and `x ↦ −1/x` (`rrG_S`, `rrH_S`):
  `g(−1/x) = (2/√5)(cos(π/10) g(x) + cos(3π/10) h(x))`,
  `h(−1/x) = (2/√5)(cos(3π/10) g(x) − cos(π/10) h(x))`
  (from `thetaSgn_div_eta_S`; `cos(π/10) = sin(2π/5)`, `cos(3π/10) = sin(π/5)`).
-/

@[expose] public section

open Complex Finset RogersRamanujan
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

/-- The term `(−1)^s e^{πiz(Ns + a)²/(2N)}` of `thetaSgn N a z`. -/
def sgnTerm (N : ℕ) (a : ℤ) (z : ℂ) (s : ℤ) : ℂ :=
  (-1 : ℂ) ^ s * cexp (π * I * ((N * s + a : ℤ) : ℂ) ^ 2 * z / (2 * N))

lemma thetaSgn_eq_tsum (N : ℕ) (a : ℤ) (z : ℂ) : thetaSgn N a z = ∑' s : ℤ, sgnTerm N a z s := rfl

lemma summable_sgnTerm {N : ℕ} (hN : 0 < N) (a : ℤ) {z : ℂ} (hz : 0 < z.im) :
    Summable (sgnTerm N a z) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hτ : 0 < ((N : ℂ) * z / 2).im := by
    have : ((N : ℂ) * z / 2).im = N * z.im / 2 := by simp
    rw [this]; positivity
  have h := ((hasSum_jacobiTheta₂_term (a * z / 2 + 1 / 2) hτ).summable).mul_left
    (cexp (π * I * a ^ 2 * z / (2 * N)))
  refine h.congr fun s ↦ ?_
  rw [sgnTerm, neg_one_zpow_eq_cexp, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The Bailey sums as sums over `ℤ` -/

lemma rr_alpha_one_eq (x : ℂ) (n : ℕ) :
    qOf x ^ n ^ 2 * (qOf x ^ n ^ 2 * ((-1) ^ n * qOf x ^ n.choose 2 * (1 + qOf x ^ n))) =
      cexp (-(π * I * x / 20)) * (sgnTerm 10 1 x n + sgnTerm 10 1 x (-n)) := by
  have e1 : qOf x ^ (n ^ 2 + n ^ 2 + n.choose 2 + n) = cexp (-(π * I * x / 20)) *
      cexp (π * I * (((10 : ℕ) * (n : ℤ) + 1 : ℤ) : ℂ) ^ 2 * x / (2 * (10 : ℕ))) := by
    rw [qOf_pow, qOf, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_choose_two]
    ring
  have e2 : qOf x ^ (n ^ 2 + n ^ 2 + n.choose 2) = cexp (-(π * I * x / 20)) *
      cexp (π * I * (((10 : ℕ) * (-(n : ℤ)) + 1 : ℤ) : ℂ) ^ 2 * x / (2 * (10 : ℕ))) := by
    rw [qOf_pow, qOf, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_choose_two]
    ring
  rw [sgnTerm, sgnTerm, neg_one_zpow_neg, zpow_natCast]
  rw [pow_add, pow_add, pow_add] at e1
  rw [pow_add, pow_add] at e2
  linear_combination (-1) ^ n * e1 + (-1) ^ n * e2

lemma rr_alpha_two_eq (x : ℂ) (n : ℕ) :
    (1 - qOf x) * (qOf x ^ n * qOf x ^ n ^ 2 * αt₂ (qOf x) n) =
      cexp (-(π * I * (9 * x) / 20)) * (sgnTerm 10 3 x n + sgnTerm 10 3 x (-(n + 1))) := by
  have e1 : qOf x ^ (n + n ^ 2 + (n ^ 2 + n + n.choose 2)) = cexp (-(π * I * (9 * x) / 20)) *
      cexp (π * I * (((10 : ℕ) * (n : ℤ) + 3 : ℤ) : ℂ) ^ 2 * x / (2 * (10 : ℕ))) := by
    rw [qOf_pow, qOf, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_choose_two]
    ring
  have e2 : qOf x ^ (n + n ^ 2 + (n ^ 2 + n + n.choose 2) + (2 * n + 1)) =
      cexp (-(π * I * (9 * x) / 20)) *
      cexp (π * I * (((10 : ℕ) * (-((n : ℤ) + 1)) + 3 : ℤ) : ℂ) ^ 2 * x / (2 * (10 : ℕ))) := by
    rw [qOf_pow, qOf, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_choose_two]
    ring
  have hq : (1 - qOf x) * qInt (qOf x) (2 * n + 1) = 1 - qOf x ^ (2 * n + 1) := one_sub_mul_qInt
  rw [sgnTerm, sgnTerm, neg_one_zpow_neg, zpow_natCast,
    show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, αt₂]
  rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]
  rw [pow_add, pow_add (qOf x) (n ^ 2 + n)] at e1
  rw [pow_add, pow_add, pow_add (qOf x) (n ^ 2 + n)] at e2
  linear_combination (-1) ^ n * e1 - (-1) ^ n * e2 +
    qOf x ^ n * qOf x ^ n ^ 2 * ((-1) ^ n * qOf x ^ (n ^ 2 + n + n.choose 2)) * hq

lemma summable_comp_add_one {f : ℤ → ℂ} (hf : Summable f) :
    Summable (fun n : ℕ ↦ f (n + 1)) :=
  hf.comp_injective fun a b h ↦ by simpa using h

lemma summable_comp_neg_add_one {f : ℤ → ℂ} (hf : Summable f) :
    Summable (fun n : ℕ ↦ f (-(n + 1))) :=
  hf.comp_injective fun a b h ↦ by simpa using h

lemma summable_comp_natCast {f : ℤ → ℂ} (hf : Summable f) : Summable (fun n : ℕ ↦ f n) :=
  hf.comp_injective Nat.cast_injective

/-- `Σ_r q^{r²} αt₁(q, r) = e^{−πix/20} ϑ_{10,1}(x)`. -/
lemma rr_first_sum {x : ℂ} (hx : 0 < x.im) :
    ∑' r : ℕ, qOf x ^ r ^ 2 * αt₁ (qOf x) r = cexp (-(π * I * x / 20)) * thetaSgn 10 1 x := by
  set f := sgnTerm 10 1 x with hf
  have hs : Summable f := summable_sgnTerm (by norm_num) 1 hx
  have h0 := summable_comp_natCast hs
  have h1 := summable_comp_add_one hs
  have h2 := summable_comp_neg_add_one hs
  have hA : ∀ r : ℕ, qOf x ^ (r + 1) ^ 2 * αt₁ (qOf x) (r + 1) =
      cexp (-(π * I * x / 20)) * (f (r + 1) + f (-(r + 1))) := fun r ↦ by
    have := rr_alpha_one_eq x (r + 1)
    rw [αt₁, α₁, ite_eq_right (Nat.succ_ne_zero r), this]
    push_cast
    rfl
  have hAs : Summable fun r : ℕ ↦ qOf x ^ (r + 1) ^ 2 * αt₁ (qOf x) (r + 1) :=
    ((h1.add h2).mul_left _).congr fun r ↦ (hA r).symm
  have hθ : thetaSgn 10 1 x = (f 0 + ∑' n : ℕ, f (n + 1)) + ∑' n : ℕ, f (-(n + 1)) := by
    rw [thetaSgn_eq_tsum, tsum_of_nat_of_neg_add_one h0 h2, h0.tsum_eq_zero_add]
    push_cast
    rfl
  have hf0 : cexp (-(π * I * x / 20)) * f 0 = 1 := by
    rw [hf, sgnTerm, zpow_zero, one_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  rw [((summable_nat_add_iff 1).1 hAs).tsum_eq_zero_add, tsum_congr hA, tsum_mul_left,
    h1.tsum_add h2, hθ]
  simp only [αt₁, α₁, pow_zero, ite_true, mul_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true]
  linear_combination -hf0

/-- `(1 − q) Σ_r q^r q^{r²} αt₂(q, r) = e^{−9πix/20} ϑ_{10,3}(x)`. -/
lemma rr_second_sum {x : ℂ} (hx : 0 < x.im) :
    (1 - qOf x) * ∑' r : ℕ, qOf x ^ r * qOf x ^ r ^ 2 * αt₂ (qOf x) r =
      cexp (-(π * I * (9 * x) / 20)) * thetaSgn 10 3 x := by
  set f := sgnTerm 10 3 x with hf
  have hs : Summable f := summable_sgnTerm (by norm_num) 3 hx
  have h0 := summable_comp_natCast hs
  have h2 := summable_comp_neg_add_one hs
  rw [← tsum_mul_left, tsum_congr (rr_alpha_two_eq x), tsum_mul_left, thetaSgn_eq_tsum,
    tsum_of_nat_of_neg_add_one h0 h2, h0.tsum_add h2]

/-! ### The Rogers–Ramanujan sums in theta form -/

lemma qPochhammerInf_qOf_ne_zero {x : ℂ} (hx : 0 < x.im) :
    qPochhammerInf (qOf x) (qOf x) ≠ 0 := fun h ↦ by
  have := ModularForm.eta_ne_zero hx
  rw [eta_eq_qPochhammerInf hx, h, mul_zero] at this
  exact this rfl

/-- **The first Rogers–Ramanujan function in theta form**:
`Σ_j q^{j²}/(q; q)_j = e(x/60)·ϑ_{10,1}(x)/η(x)`, `q = e(x)`. -/
theorem rr_first_eq {x : ℂ} (hx : 0 < x.im) :
    ∑' j : ℕ, qOf x ^ j ^ 2 / (qOf x; qOf x)_j =
      cexp (2 * π * I * x / 60) * (thetaSgn 10 1 x / ModularForm.eta x) := by
  have hP := qPochhammerInf_qOf_ne_zero hx
  rw [(QSeries.Analytic.hasSum_rr_first_bailey (norm_qOf_lt_one hx)).1.tsum_eq, rr_first_sum hx,
    eta_eq_qPochhammerInf hx]
  have e : cexp (-(π * I * x / 20)) = cexp (2 * π * I * x / 60) / cexp (2 * π * I * x / 24) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [e]
  field_simp

/-- **The second Rogers–Ramanujan function in theta form**:
`Σ_j q^{j²+j}/(q; q)_j = e(−11x/60)·ϑ_{10,3}(x)/η(x)`, `q = e(x)`. -/
theorem rr_second_eq {x : ℂ} (hx : 0 < x.im) :
    ∑' j : ℕ, qOf x ^ (j ^ 2 + j) / (qOf x; qOf x)_j =
      cexp (-(2 * π * I * (11 * x) / 60)) * (thetaSgn 10 3 x / ModularForm.eta x) := by
  have hP := qPochhammerInf_qOf_ne_zero hx
  rw [(QSeries.Analytic.hasSum_rr_second_bailey (norm_qOf_lt_one hx)).1.tsum_eq,
    mul_right_comm, rr_second_sum hx, eta_eq_qPochhammerInf hx]
  have e : cexp (-(π * I * (9 * x) / 20)) =
      cexp (-(2 * π * I * (11 * x) / 60)) / cexp (2 * π * I * x / 24) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [e]
  field_simp

/-! ### The functions `g = q^{−1/60}G`, `h = q^{11/60}H` -/

/-- `g(x) = q^{−1/60} G(q)`, `q = e(x)`, `G(q) = Σ_j q^{j²}/(q; q)_j`. -/
def rrG (x : ℂ) : ℂ :=
  cexp (-(2 * π * I * x / 60)) * ∑' j : ℕ, qOf x ^ j ^ 2 / (qOf x; qOf x)_j

/-- `h(x) = q^{11/60} H(q)`, `q = e(x)`, `H(q) = Σ_j q^{j²+j}/(q; q)_j`. -/
def rrH (x : ℂ) : ℂ :=
  cexp (2 * π * I * (11 * x) / 60) * ∑' j : ℕ, qOf x ^ (j ^ 2 + j) / (qOf x; qOf x)_j

lemma rrG_eq {x : ℂ} (hx : 0 < x.im) : rrG x = thetaSgn 10 1 x / ModularForm.eta x := by
  rw [rrG, rr_first_eq hx, ← mul_assoc, ← Complex.exp_add]
  convert one_mul _ using 2
  convert Complex.exp_zero using 2
  ring

lemma rrH_eq {x : ℂ} (hx : 0 < x.im) : rrH x = thetaSgn 10 3 x / ModularForm.eta x := by
  rw [rrH, rr_second_eq hx, ← mul_assoc, ← Complex.exp_add]
  convert one_mul _ using 2
  convert Complex.exp_zero using 2
  ring

lemma qOf_add_intCast (x : ℂ) (l : ℤ) : qOf (x + l) = qOf x := by
  rw [qOf, mul_add, Complex.exp_add, show 2 * (π : ℂ) * I * l = l * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, qOf]

lemma qOf_add_one (x : ℂ) : qOf (x + 1) = qOf x := by
  have := qOf_add_intCast x 1
  rwa [Int.cast_one] at this

lemma rrG_add_one (x : ℂ) : rrG (x + 1) = cexp (-(2 * π * I / 60)) * rrG x := by
  rw [rrG, rrG, qOf_add_one, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma rrH_add_one (x : ℂ) : rrH (x + 1) = cexp (2 * π * I * 11 / 60) * rrH x := by
  rw [rrH, rrH, qOf_add_one, ← mul_assoc (cexp _), ← Complex.exp_add]
  congr 2
  ring

lemma im_neg_one_div_pos {x : ℂ} (hx : 0 < x.im) : 0 < (-1 / x).im := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hx; exact lt_irrefl _ hx
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hx (normSq_pos.2 hx0)

/-- **The `S`-law of `g`**:
`g(−1/x) = (2/√5)(cos(π/10) g(x) + cos(3π/10) h(x))`. -/
theorem rrG_S {x : ℂ} (hx : 0 < x.im) :
    rrG (-1 / x) = 2 / (√5 : ℝ) *
      ((Real.cos (π / 10) : ℝ) * rrG x + (Real.cos (3 * π / 10) : ℝ) * rrH x) := by
  have h := thetaSgn_div_eta_S (M := 2) (a := 1) ⟨0, by norm_num⟩ hx
  rw [rrG_eq (im_neg_one_div_pos hx), rrG_eq hx, rrH_eq hx]
  rw [show 2 * (2 * 2 + 1) = 10 by norm_num] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  have c1 : (π * ((1 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((2 : ℕ) : ℝ) + 1))) =
      π / 10 := by push_cast; ring
  have c2 : (π * ((1 : ℤ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((2 : ℕ) : ℝ) + 1))) =
      3 * π / 10 := by push_cast; ring
  rw [c1, c2]
  norm_num

/-- **The `S`-law of `h`**:
`h(−1/x) = (2/√5)(cos(3π/10) g(x) − cos(π/10) h(x))`. -/
theorem rrH_S {x : ℂ} (hx : 0 < x.im) :
    rrH (-1 / x) = 2 / (√5 : ℝ) *
      ((Real.cos (3 * π / 10) : ℝ) * rrG x - (Real.cos (π / 10) : ℝ) * rrH x) := by
  have h := thetaSgn_div_eta_S (M := 2) (a := 3) ⟨1, by norm_num⟩ hx
  rw [rrH_eq (im_neg_one_div_pos hx), rrG_eq hx, rrH_eq hx]
  rw [show 2 * (2 * 2 + 1) = 10 by norm_num] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  have c1 : (π * ((3 : ℤ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * (2 * ((2 : ℕ) : ℝ) + 1))) =
      3 * π / 10 := by push_cast; ring
  have c2 : (π * ((3 : ℤ) : ℝ) * (2 * ((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((2 : ℕ) : ℝ) + 1))) =
      π - π / 10 := by push_cast; ring
  rw [c1, c2, Real.cos_pi_sub]
  push_cast
  norm_num
  ring

end QSeries.Modular
