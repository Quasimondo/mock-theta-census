module

public import QSeries.Indefinite.ErrorFunction
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The completed `min`/`|a − b|`-series `Ψ̂`: definition, convergence, T-law

For `τ = u + iv ∈ ℍ`, `q^{ab} = e(abτ)` (`qab`) and `x = a − b`,

  `Ψ̂(τ) = −1/12 − 1/(4πv) + Σ_{(a,b)∈ℤ²} T(a, b) q^{ab}`,
  `T(a, b) = ½xE(√v x) − ½|x|·[ab ≤ 0] + e^{−πvx²}/(2π√v)`

(`psiHat`, `psiCoef`, `E = erfE`). By `psiCoef_eq`, `T(a, b) = ½|x|·[ab > 0] + e^{−πvx²}/(2π√v)
− ½|x|(1 − E(√v|x|))`, so the holomorphic part of `Ψ̂ + 1/12` is
`Ψ = Σ_{ab>0} ½|a − b| q^{ab} = Σ_{a,b≥1} |a − b| q^{ab}`, and the non-holomorphic part is
`−1/(4πv) + (1/(4π√v)) Σ_{(a,b)} β(π(a−b)²v) q^{ab}` (`β(t) = 2e^{−t} − 2√(πt) erfc √t`).

* `summable_norm_psiTerm`: absolute convergence, with the gauge
  `(1 + |a|)(1 + |b|)e^{−κ(|a| + |b|)}` (`gaugeAB`, `summable_gaugeAB`);
* `psiHat_add_one`: `Ψ̂(τ + 1) = Ψ̂(τ)`.

The S-law `Ψ̂(−1/τ) = τ²Ψ̂(τ)` is `QSeries.ClassNumber.psiHat_S` (`LambdaHatLimit`).
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Indefinite

namespace QSeries.ClassNumber

/-- `q^{ab} = e^{2πiτab}`. -/
def qab (τ : ℂ) (p : ℤ × ℤ) : ℂ := cexp (2 * π * I * τ * ((p.1 * p.2 : ℤ) : ℂ))

/-- `T(a, b) = ½xE(√v x) − ½|x|·[ab ≤ 0] + e^{−πvx²}/(2π√v)`, `x = a − b`. -/
def psiCoef (v : ℝ) (a b : ℤ) : ℝ :=
  ((a : ℝ) - b) * erfE (√v * ((a : ℝ) - b)) / 2 - (if a * b ≤ 0 then |(a : ℝ) - b| / 2 else 0) +
    rexp (-π * v * ((a : ℝ) - b) ^ 2) / (2 * π * √v)

/-- The term `T(a, b) q^{ab}` of `Ψ̂`. -/
def psiTerm (τ : ℂ) (p : ℤ × ℤ) : ℂ := (psiCoef τ.im p.1 p.2 : ℂ) * qab τ p

/-- **The completed series** `Ψ̂(τ) = −1/12 − 1/(4πv) + Σ_{(a,b)∈ℤ²} T(a, b) q^{ab}`. -/
def psiHat (τ : ℂ) : ℂ := -1 / 12 - 1 / (4 * π * τ.im) + ∑' p, psiTerm τ p

/-- The gauge `(1 + |a|)(1 + |b|)e^{−κ(|a| + |b|)}`. -/
def gaugeAB (κ : ℝ) (p : ℤ × ℤ) : ℝ :=
  (1 + |(p.1 : ℝ)|) * rexp (-κ * |(p.1 : ℝ)|) * ((1 + |(p.2 : ℝ)|) * rexp (-κ * |(p.2 : ℝ)|))

lemma norm_qab (τ : ℂ) (p : ℤ × ℤ) :
    ‖qab τ p‖ = rexp (-2 * π * τ.im * ((p.1 : ℝ) * p.2)) := by
  rw [qab, Complex.norm_exp]
  congr 1
  simp only [Int.cast_mul, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_im, I_re, I_im,
    intCast_re, intCast_im]
  ring

lemma qab_add_one (τ : ℂ) (p : ℤ × ℤ) : qab (τ + 1) p = qab τ p := by
  rw [qab, qab, show 2 * π * I * (τ + 1) * ((p.1 * p.2 : ℤ) : ℂ) =
    2 * π * I * τ * ((p.1 * p.2 : ℤ) : ℂ) + ((p.1 * p.2 : ℤ) : ℂ) * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `x E(kx) = |x| E(k|x|)` (`E` is odd). -/
lemma mul_erfE_eq_abs (x k : ℝ) : x * erfE (k * x) = |x| * erfE (k * |x|) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, erfE_neg]; ring

/-- `T(a, b) = ½|x|·[ab > 0] + e^{−πvx²}/(2π√v) − ½|x|(1 − E(√v|x|))`. -/
theorem psiCoef_eq (v : ℝ) (a b : ℤ) :
    psiCoef v a b = (if 0 < a * b then |(a : ℝ) - b| / 2 else 0) +
      (rexp (-π * v * ((a : ℝ) - b) ^ 2) / (2 * π * √v) -
        |(a : ℝ) - b| / 2 * (1 - erfE (√v * |(a : ℝ) - b|))) := by
  rw [psiCoef, mul_erfE_eq_abs]
  split_ifs with h1 h2 h2 <;> first | omega | ring

lemma abs_le_sq_int (a : ℤ) : |(a : ℝ)| ≤ (a : ℝ) ^ 2 := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [← sq_abs]; nlinarith

/-- For `ab > 0`: `|a| + |b| ≤ 2ab`. -/
lemma abs_add_abs_le_two_mul {a b : ℤ} (h : 0 < a * b) :
    |(a : ℝ)| + |(b : ℝ)| ≤ 2 * ((a : ℝ) * b) := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h2 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
  have h3 : (a : ℝ) * b = |(a : ℝ)| * |(b : ℝ)| := by
    rw [← abs_mul, abs_of_pos (by exact_mod_cast h)]
  rw [h3]; nlinarith

lemma summable_one_add_abs_mul_exp {κ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) * rexp (-κ * |(n : ℝ)|) := by
  have hr : ‖rexp (-κ)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact (Real.exp_lt_exp.2 (show -κ < 0 by linarith)).trans_eq Real.exp_zero
  have hN : Summable fun n : ℕ ↦ (1 + (n : ℝ)) * rexp (-κ * n) := by
    have h0 := summable_geometric_of_norm_lt_one hr
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    refine (h0.add h1).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]; simp only [pow_one]; ring_nf
  refine Summable.of_nat_of_neg ?_ ?_ <;> refine hN.congr fun n ↦ ?_ <;> simp

/-- The gauge `(1 + |a|)(1 + |b|)e^{−κ(|a| + |b|)}` is summable for `κ > 0`. -/
theorem summable_gaugeAB {κ : ℝ} (hκ : 0 < κ) : Summable (gaugeAB κ) :=
  Summable.mul_of_nonneg (summable_one_add_abs_mul_exp hκ) (summable_one_add_abs_mul_exp hκ)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)

lemma gaugeAB_ge (κ : ℝ) (p : ℤ × ℤ) :
    (|(p.1 : ℝ)| + |(p.2 : ℝ)| + 1) * rexp (-κ * (|(p.1 : ℝ)| + |(p.2 : ℝ)|)) ≤ gaugeAB κ p := by
  rw [gaugeAB, mul_add (-κ), Real.exp_add]
  have := mul_nonneg (abs_nonneg (p.1 : ℝ)) (abs_nonneg (p.2 : ℝ))
  have h1 := exp_pos (-κ * |(p.1 : ℝ)|)
  have h2 := exp_pos (-κ * |(p.2 : ℝ)|)
  have : (|(p.1 : ℝ)| + |(p.2 : ℝ)| + 1) ≤ (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) := by nlinarith
  calc _ = (|(p.1 : ℝ)| + |(p.2 : ℝ)| + 1) * (rexp (-κ * |(p.1 : ℝ)|) *
        rexp (-κ * |(p.2 : ℝ)|)) := by ring
    _ ≤ (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) * (rexp (-κ * |(p.1 : ℝ)|) *
        rexp (-κ * |(p.2 : ℝ)|)) := by gcongr
    _ = _ := by ring

/-- `|E(z)| ≤ 1`, `|1 − E(z)| ≤ e^{−πz²}` (`z ≥ 0`) packaged: the bound of `T(a, b) q^{ab}`. -/
theorem norm_psiTerm_le (τ : ℂ) (hτ : 0 < τ.im) (p : ℤ × ℤ) :
    ‖psiTerm τ p‖ ≤ (2 + 1 / (2 * π * √τ.im)) * gaugeAB (π * τ.im) p := by
  set v := τ.im
  set a := p.1; set b := p.2
  set x : ℝ := (a : ℝ) - b
  set C := 1 / (2 * π * √v)
  have hC : 0 ≤ C := by positivity
  have hx : |x| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
  have hg : rexp (-π * v * x ^ 2) / (2 * π * √v) = C * rexp (-π * v * x ^ 2) := by
    simp only [C]; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gaugeAB_ge _ p) (by positivity))
  rw [psiTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_qab, psiCoef_eq]
  set A := |(a : ℝ)| + |(b : ℝ)|
  have hA : 0 ≤ A := by positivity
  have hE : 0 ≤ 1 - erfE (√v * |x|) := by linarith [erfE_le_one (√v * |x|)]
  have hE2 : 1 - erfE (√v * |x|) ≤ rexp (-π * v * x ^ 2) := by
    refine (one_sub_erfE_le (by positivity)).trans_eq ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt hτ.le]; ring_nf
  have hgx : rexp (-π * v * x ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_mul]; exact neg_nonpos.2 (by positivity)
  have hrest : |rexp (-π * v * x ^ 2) / (2 * π * √v) - |x| / 2 * (1 - erfE (√v * |x|))| ≤
      (A + C) * rexp (-π * v * x ^ 2) := by
    rw [hg]
    have h1 : |x| / 2 * (1 - erfE (√v * |x|)) ≤ A * rexp (-π * v * x ^ 2) := by
      have : |x| / 2 ≤ A := by linarith [abs_nonneg x]
      calc _ ≤ A * (1 - erfE (√v * |x|)) := by gcongr
        _ ≤ _ := by gcongr
    have h2 : 0 ≤ |x| / 2 * (1 - erfE (√v * |x|)) := by positivity
    rw [abs_le]; constructor <;> nlinarith [exp_pos (-π * v * x ^ 2)]
  have hsq : x ^ 2 + 2 * ((a : ℝ) * b) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by simp only [x]; ring
  have hab2 : A ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := add_le_add (abs_le_sq_int a) (abs_le_sq_int b)
  have hexp1 : rexp (-π * v * x ^ 2) * rexp (-2 * π * v * ((a : ℝ) * b)) ≤
      rexp (-(π * v) * A) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hab2 (mul_pos pi_pos hτ).le
    nlinarith
  have hq0 : 0 ≤ rexp (-2 * π * v * ((a : ℝ) * b)) := (exp_pos _).le
  split_ifs with hab
  · have hexp2 : rexp (-2 * π * v * ((a : ℝ) * b)) ≤ rexp (-(π * v) * A) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (abs_add_abs_le_two_mul hab) (mul_pos pi_pos hτ).le
      nlinarith
    calc |(|x| / 2 + (rexp (-π * v * x ^ 2) / (2 * π * √v) -
          |x| / 2 * (1 - erfE (√v * |x|))))| * rexp (-2 * π * v * ((a : ℝ) * b))
        ≤ (A / 2 + (A + C) * rexp (-π * v * x ^ 2)) * rexp (-2 * π * v * ((a : ℝ) * b)) := by
          gcongr
          refine (abs_add_le _ _).trans (add_le_add ?_ hrest)
          rw [abs_of_nonneg (by positivity)]; linarith
      _ = A / 2 * rexp (-2 * π * v * ((a : ℝ) * b)) +
          (A + C) * (rexp (-π * v * x ^ 2) * rexp (-2 * π * v * ((a : ℝ) * b))) := by ring
      _ ≤ A / 2 * rexp (-(π * v) * A) + (A + C) * rexp (-(π * v) * A) := by gcongr
      _ = (A / 2 + (A + C)) * rexp (-(π * v) * A) := by ring
      _ ≤ (2 + C) * (A + 1) * rexp (-(π * v) * A) := by
          gcongr; nlinarith
      _ = _ := by ring
  · calc |(0 + (rexp (-π * v * x ^ 2) / (2 * π * √v) -
          |x| / 2 * (1 - erfE (√v * |x|))))| * rexp (-2 * π * v * ((a : ℝ) * b))
        ≤ (A + C) * rexp (-π * v * x ^ 2) * rexp (-2 * π * v * ((a : ℝ) * b)) := by
          rw [zero_add]; gcongr
      _ ≤ (A + C) * rexp (-(π * v) * A) := by
          rw [mul_assoc]; gcongr
      _ ≤ (2 + C) * (A + 1) * rexp (-(π * v) * A) := by
          gcongr; nlinarith
      _ = _ := by ring

/-- **Absolute convergence** of `Σ T(a, b) q^{ab}`. -/
theorem summable_norm_psiTerm (τ : ℂ) (hτ : 0 < τ.im) : Summable fun p ↦ ‖psiTerm τ p‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_psiTerm_le τ hτ)
    ((summable_gaugeAB (mul_pos pi_pos hτ)).mul_left _)

/-- **The T-law** `Ψ̂(τ + 1) = Ψ̂(τ)`. -/
theorem psiHat_add_one (τ : ℂ) : psiHat (τ + 1) = psiHat τ := by
  simp only [psiHat, psiTerm, qab_add_one, Complex.add_im, Complex.one_im, add_zero]

end QSeries.ClassNumber
