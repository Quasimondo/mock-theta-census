module

public import QSeries.Analytic.QPochhammerHolo
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# v177 Lemma P171 (a): `P_r(k)` has no pole in the strip `|Im k| < π/(N²t)`

`ζ` is a primitive root of unity of odd order `N`, `q = ζe^{−t}` with `t > 0`, `0 ≤ r`, and
`P_r(k) = (−q; q)_∞/(−e^{−Ntk}q^{r+1}; q)_∞` (`n57_Pr`). A zero of the denominator has
`e^{−Ntk}qⁱ = −1` for some `i ≥ r + 1`; with `ζ = e^{2πih/N}` the argument gives
`N²t·Im k = π(2hi − N − 2lN)` with an odd integer in the bracket, so `|Im k| ≥ π/(N²t)`
(`n57_Pr_den_ne_zero`). Hence `P_r` is analytic on the strip.
-/

@[expose] public section

open Complex Set Filter
open scoped Real

noncomputable section

namespace MockTheta.N57

open QSeries.Analytic

/-- `P_r(k) = (−q; q)_∞/(−e^{−Ntk}q^{r+1}; q)_∞`, `q = ζe^{−t}`. -/
def n57_Pr (N : ℕ) (ζ : ℂ) (t : ℝ) (r : ℕ) (k : ℂ) : ℂ :=
  qPochhammerInf (-(ζ * Real.exp (-t))) (ζ * Real.exp (-t)) /
    qPochhammerInf (-(cexp (-(N * t * k)) * (ζ * Real.exp (-t)) ^ (r + 1)))
      (ζ * Real.exp (-t))

lemma n57_norm_zq {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {t : ℝ} (ht : 0 < t) :
    ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
  rw [norm_mul, hζ.norm'_eq_one hN.ne', one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (Real.exp_lt_exp.2 (by linarith : -t < 0)).trans_eq Real.exp_zero

/-- The denominator of `P_r` does not vanish for `|Im k| < π/(N²t)`. -/
theorem n57_Pr_den_ne_zero {N : ℕ} (hN : 0 < N) (hodd : Odd N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {t : ℝ} (ht : 0 < t) (r : ℕ) {k : ℂ}
    (hk : |k.im| < π / (N ^ 2 * t)) :
    qPochhammerInf (-(cexp (-(N * t * k)) * (ζ * Real.exp (-t)) ^ (r + 1)))
      (ζ * Real.exp (-t)) ≠ 0 := by
  refine qPochhammerInf_ne_zero _ (n57_norm_zq hN hζ ht) fun j hj ↦ ?_
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨h, -, hh⟩ := (Complex.isPrimitiveRoot_exp N hN.ne').eq_pow_of_pow_eq_one hζ.pow_eq_one
  rw [neg_mul, mul_assoc, ← pow_add] at hj
  generalize r + 1 + j = i at hj
  have e1 : (ζ * (Real.exp (-t) : ℂ)) ^ i = cexp (2 * π * I * h * i / N) * cexp (-(t * i)) := by
    rw [mul_pow, ← hh, ← pow_mul, ← Complex.exp_nat_mul, Complex.ofReal_exp,
      ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have hw : cexp (-(N * t * k) - t * i + 2 * π * I * h * i / N - π * I) = 1 := by
    have e2 : cexp (-(N * t * k) - t * i + 2 * π * I * h * i / N - π * I) =
        -(cexp (-(N * t * k)) * (cexp (2 * π * I * h * i / N) * cexp (-(t * i)))) := by
      rw [Complex.exp_sub, Complex.exp_pi_mul_I, ← Complex.exp_add, ← Complex.exp_add]
      rw [div_neg, div_one, neg_inj]; congr 1; ring
    rw [e2, ← e1]
    linear_combination hj
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 hw
  have him := congrArg Complex.im hl
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  replace him : -(N * t * k.im) + 2 * π * h * i * N / (N * N) - π = l * (2 * π) := by
    simpa [Complex.mul_im, Complex.div_im] using him
  -- `N²t·Im k = π·m` with `m = 2hi − N − 2lN` odd
  have hm : (N : ℝ) ^ 2 * t * k.im = π * ((2 * h * i - N - 2 * l * N : ℤ) : ℝ) := by
    push_cast
    field_simp at him
    linear_combination -him
  set m : ℤ := 2 * h * i - N - 2 * l * N
  have hmodd : Odd m := by
    obtain ⟨c, hc⟩ := hodd
    refine ⟨h * i - l * N - c - 1, ?_⟩
    simp only [m]; push_cast [hc]; ring
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : m ≠ 0 := by have := Int.odd_iff.1 hmodd; omega
    exact_mod_cast Int.one_le_abs this
  have hpos : (0 : ℝ) < N ^ 2 * t := by positivity
  rw [lt_div_iff₀ hpos] at hk
  have : |(N : ℝ) ^ 2 * t * k.im| = (N : ℝ) ^ 2 * t * |k.im| := by
    rw [abs_mul, abs_of_pos hpos]
  rw [hm, abs_mul, abs_of_pos Real.pi_pos] at this
  nlinarith [Real.pi_pos]

/-- **Lemma P171 (a)** of v177: `P_r` has no pole with `|Im k| < π/(N²t)`.

[formalises: v177 Lemma P171 (a)]

Scope: `ζ` a primitive root of unity of odd order `N` in `ℂ`, `q = ζe^{−t}`, `t > 0`, `r ≥ 0`,
`P_r(k) = (−q; q)_∞/(−e^{−Ntk}q^{r+1}; q)_∞` (`n57_Pr`); "no pole" as: the denominator does not
vanish and `P_r` is analytic (`AnalyticOnNhd`) on the open strip. -/
theorem n57_lemmaP171_a {N : ℕ} (hN : 0 < N) (hodd : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {t : ℝ} (ht : 0 < t) (r : ℕ) :
    (∀ k : ℂ, |k.im| < π / (N ^ 2 * t) →
      qPochhammerInf (-(cexp (-(N * t * k)) * (ζ * Real.exp (-t)) ^ (r + 1)))
        (ζ * Real.exp (-t)) ≠ 0) ∧
    AnalyticOnNhd ℂ (n57_Pr N ζ t r) {k : ℂ | |k.im| < π / (N ^ 2 * t)} := by
  refine ⟨fun k hk ↦ n57_Pr_den_ne_zero hN hodd hζ ht r hk, ?_⟩
  have hopen : IsOpen {k : ℂ | |k.im| < π / (N ^ 2 * t)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine DifferentiableOn.analyticOnNhd (fun k hk ↦ ?_) hopen
  have hd : DifferentiableAt ℂ (fun k : ℂ ↦ qPochhammerInf
      (-(cexp (-(N * t * k)) * (ζ * Real.exp (-t)) ^ (r + 1))) (ζ * Real.exp (-t))) k := by
    have h1 : DifferentiableAt ℂ
        (fun k : ℂ ↦ -(cexp (-(N * t * k)) * (ζ * Real.exp (-t)) ^ (r + 1))) k := by fun_prop
    exact ((differentiable_qPochhammerInf (n57_norm_zq hN hζ ht)) _).comp k h1
  exact (DifferentiableAt.div (differentiableAt_const _) hd
    (n57_Pr_den_ne_zero hN hodd hζ ht r hk)).differentiableWithinAt

end MockTheta.N57
