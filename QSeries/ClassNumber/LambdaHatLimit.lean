module

public import QSeries.ClassNumber.LambdaHatApprox
public import QSeries.ClassNumber.LambdaHatIso
import Mathlib.Tactic

/-!
# The S-law of the completed `|a − b|`-series `Ψ̂`

`Ψ̂_ε → Ψ̂` as `ε → 0⁺` (`tendsto_psiEps`), hence, from the exact S-law of the approximants
(`psiEps_S`, a combination of non-degenerate IndefTwo thetas with `c_ε` tending to an isotropic
vector), **`Ψ̂(−1/τ) = τ²Ψ̂(τ)`** (`psiHat_S`). The limit is taken separately on

* `b ≠ 0` (`tendsto_tsum_offLine`): dominated convergence with the gauge
  `(1 + |a|)(1 + |b|)e^{−(πv/4)(|a| + |b|)}` (`norm_psiEpsTerm_le`, from
  `(b/ε − εa)² + 2ab = ε²a² + b²/ε² ≥ (|a| + |b|)/2` and `sgn(a − b) = sgn(b/ε − εa) ≠ 0 ⇒ ab > 0`);
  the pointwise limit `L(a, b) = ½x(E(√v x) + sgn b) + e^{−πvx²}/(2π√v)` differs from `T(a, b)`
  by `D(a, b)` with `D(b, a) = −D(a, b)` (`dCoef_swap`), so `Σ_{b≠0} L q^{ab} = Σ_{b≠0} T q^{ab}`;
* the isotropic line `b = 0` (`tendsto_line`): `Σ_a [φ_ε(a, 0) − T(a, 0)] → −1/12 − 1/(4πv)`
  (`QSeries.ClassNumber.tendsto_tsum_isoTerm`, `tendsto_theta_sub`); this produces the constant
  terms of `Ψ̂`.
-/

@[expose] public section

noncomputable section

open Complex Real Filter Topology QSeries.Indefinite QSeries.IndefTwo

namespace QSeries.ClassNumber

/-- The pointwise limit `L(a, b) = ½x(E(√v x) + sgn b) + e^{−πvx²}/(2π√v)` of `φ_ε(a, b)`
(`b ≠ 0`). -/
def limCoef (v : ℝ) (a b : ℤ) : ℝ :=
  ((a : ℝ) - b) * (erfE (√v * ((a : ℝ) - b)) + Real.sign (b : ℝ)) / 2 +
    rexp (-π * v * ((a : ℝ) - b) ^ 2) / (2 * π * √v)

/-- The term `L(a, b) q^{ab}`. -/
def limTerm (τ : ℂ) (p : ℤ × ℤ) : ℂ := (limCoef τ.im p.1 p.2 : ℂ) * qab τ p

/-- The complement `{b ≠ 0}` of the isotropic line `b = 0`. -/
def offLine : Set (ℤ × ℤ) := {p | p.2 ≠ 0}

/-- The constant of the bound of `φ_ε(a, b) q^{ab}`. -/
def boundK (v : ℝ) : ℝ := 2 + 1 / (2 * π * √v) + 1 / (π ^ 2 * v * √v)

/-! ### Splitting off the isotropic line -/

lemma tsum_eq_offLine_add {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    ∑' p, f p = ∑' p, offLine.indicator f p + ∑' a : ℤ, f (a, 0) := by
  have h1 : ∑' a : ℤ, f (a, 0) = ∑' p, offLineᶜ.indicator f p := by
    have hinj : Function.Injective fun a : ℤ ↦ (a, (0 : ℤ)) := fun x y h ↦ by simpa using h
    rw [← hinj.tsum_eq (f := offLineᶜ.indicator f) ?_]
    · refine tsum_congr fun a ↦ ?_
      rw [Set.indicator_of_mem (by simp [offLine])]
    · intro p hp
      have hp' := Set.support_indicator_subset hp
      simp only [offLine, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp'
      exact ⟨p.1, by ext <;> simp [hp']⟩
  rw [h1, ← (hf.indicator _).tsum_add (hf.indicator _)]
  exact tsum_congr fun p ↦ (congrFun (Set.indicator_self_add_compl offLine f) p).symm

/-! ### Elementary estimates -/

/-- `(b/ε − εa)² + 2ab = ε²a² + b²/ε²`. -/
lemma sq_add_two_mul {ε : ℝ} (hε : ε ≠ 0) (a b : ℝ) :
    (b / ε - ε * a) ^ 2 + 2 * (a * b) = ε ^ 2 * a ^ 2 + b ^ 2 / ε ^ 2 := by
  field_simp; ring

/-- For `b ≠ 0`, `0 < ε ≤ 1`: `ε²a² + b²/ε² ≥ (|a| + |b|)/2`. -/
lemma M_ge_half {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a b : ℤ) (hb : b ≠ 0) :
    (|(a : ℝ)| + |(b : ℝ)|) / 2 ≤ ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hamgm : 2 * (|(a : ℝ)| * |(b : ℝ)|) ≤ ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2 := by
    have := sq_nonneg (ε * |(a : ℝ)| - |(b : ℝ)| / ε)
    have e : (ε * |(a : ℝ)| - |(b : ℝ)| / ε) ^ 2 =
        ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2 - 2 * (|(a : ℝ)| * |(b : ℝ)|) := by
      rw [← sq_abs (a : ℝ), ← sq_abs (b : ℝ)]; field_simp; ring
    linarith
  have hb2 : |(b : ℝ)| ≤ (b : ℝ) ^ 2 / ε ^ 2 := by
    rw [le_div_iff₀ hε2, ← sq_abs (b : ℝ)]; nlinarith
  have := sq_nonneg (ε * (a : ℝ))
  have : |(a : ℝ)| ≤ |(a : ℝ)| * |(b : ℝ)| := by nlinarith [abs_nonneg (a : ℝ)]
  nlinarith

/-- For `b ≠ 0`: `ε²a² + b²/ε² ≥ 1/ε²`. -/
lemma M_ge_inv {ε : ℝ} (hε : 0 < ε) (a b : ℤ) (hb : b ≠ 0) :
    1 / ε ^ 2 ≤ ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2 := by
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]; have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb
    nlinarith
  have : 1 / ε ^ 2 ≤ (b : ℝ) ^ 2 / ε ^ 2 := by gcongr
  have := sq_nonneg (ε * (a : ℝ))
  nlinarith

/-- `sgn(a − b) = sgn(b/ε − εa) ≠ 0` forces `ab > 0` (for `0 < ε ≤ 1`). -/
lemma mul_sign_add_eq_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {a b : ℝ} (hab : a * b ≤ 0)
    {k : ℝ} (hk : 0 < k) :
    (a - b) * (Real.sign (k * (a - b)) + Real.sign (k * (b / ε - ε * a))) = 0 := by
  rw [sign_pos_mul hk, sign_pos_mul hk]
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  rcases lt_trichotomy (a - b) 0 with h | h | h
  · -- `a < b`: then `b/ε − εa > 0`
    have hY : 0 < b / ε - ε * a := by
      have : ε ^ 2 * a < b := by
        by_contra hc
        push Not at hc
        -- `b ≤ ε²a` and `a < b`: `a < 0`, `b < 0`, so `ab > 0`
        have ha : a < 0 := by nlinarith
        have : ε ^ 2 * a < 0 := mul_neg_of_pos_of_neg (by positivity) ha
        have hb : b < 0 := by linarith
        nlinarith [mul_pos_of_neg_of_neg ha hb]
      rw [sub_pos, lt_div_iff₀ hε]; nlinarith
    rw [Real.sign_of_neg h, Real.sign_of_pos hY]; ring
  · rw [h, zero_mul]
  · have hY : b / ε - ε * a < 0 := by
      have : b < ε ^ 2 * a := by
        by_contra hc
        push Not at hc
        have ha : 0 < a := by nlinarith
        have : 0 < ε ^ 2 * a := mul_pos (by positivity) ha
        have hb : 0 < b := by linarith
        nlinarith [mul_pos ha hb]
      rw [sub_neg, div_lt_iff₀ hε]; nlinarith
    rw [Real.sign_of_pos h, Real.sign_of_neg hY]; ring

/-- `x⁻¹e^{−κ/x²} ≤ x/κ`... in the form `(1/ε)·e^{−κ/ε²} ≤ ε/κ`. -/
lemma inv_mul_exp_le {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    1 / ε * rexp (-(κ / ε ^ 2)) ≤ ε / κ := by
  have h := Real.add_one_le_exp (κ / ε ^ 2)
  have hp := exp_pos (κ / ε ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) hκ]
  have : κ / ε ^ 2 * ε ^ 2 = κ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ε ^ 2)]

lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- The assembly of the five estimates of `norm_psiEpsTerm_le`. -/
lemma five_bound {c1 c2 c3 c4 c5 Q G X A K1 K2 : ℝ} (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (h1 : |c1| * Q ≤ |X| / 2 * G) (h2 : |c2| * Q ≤ |X| / 2 * G) (h3 : |c3| * Q ≤ |X| * G)
    (h4 : |c4| * Q ≤ K1 * G) (h5 : |c5| * Q ≤ K2 * G) (hX : |X| ≤ A) (hK1 : 0 ≤ K1)
    (hK2 : 0 ≤ K2) :
    |c1 + c2 + c3 + c4 - c5| * Q ≤ (2 + K1 + K2) * ((A + 1) * G) := by
  have ha : |c1 + c2 + c3 + c4 - c5| ≤ |c1| + |c2| + |c3| + |c4| + |c5| := by
    have := abs_sub (c1 + c2 + c3 + c4) c5
    have := abs_add_le (c1 + c2 + c3) c4
    have := abs_add_le (c1 + c2) c3
    have := abs_add_le c1 c2
    linarith
  have hXG : |X| * G ≤ A * G := mul_le_mul_of_nonneg_right hX hG
  have hA : 0 ≤ A := (abs_nonneg X).trans hX
  calc |c1 + c2 + c3 + c4 - c5| * Q ≤ (|c1| + |c2| + |c3| + |c4| + |c5|) * Q :=
        mul_le_mul_of_nonneg_right ha hQ
    _ = |c1| * Q + |c2| * Q + |c3| * Q + |c4| * Q + |c5| * Q := by ring
    _ ≤ 2 * (A * G) + K1 * G + K2 * G := by linarith
    _ ≤ (2 + K1 + K2) * ((A + 1) * G) := by
        have := mul_nonneg hK1 (mul_nonneg hA hG)
        have := mul_nonneg hK2 (mul_nonneg hA hG)
        nlinarith

/-! ### The bound -/

/-- **The uniform bound** of `φ_ε(a, b) q^{ab}` off the isotropic line, `0 < ε ≤ 1`. -/
theorem norm_psiEpsTerm_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (τ : ℂ) (hτ : 0 < τ.im)
    {p : ℤ × ℤ} (hb : p.2 ≠ 0) :
    ‖psiEpsTerm ε τ p‖ ≤ boundK τ.im * gaugeAB (π * τ.im / 4) p := by
  set v := τ.im
  set a := p.1; set b := p.2
  set s := √v
  have hs : 0 < s := Real.sqrt_pos.2 hτ
  have hss : s ^ 2 = v := Real.sq_sqrt hτ.le
  set X : ℝ := (a : ℝ) - b
  set Y : ℝ := (b : ℝ) / ε - ε * a
  set A := |(a : ℝ)| + |(b : ℝ)|
  set M := ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2
  set Q := rexp (-2 * π * v * ((a : ℝ) * b))
  set G := rexp (-(π * v / 4) * A)
  have hQ0 : 0 ≤ Q := (exp_pos _).le
  have hX : |X| ≤ A := abs_sub _ _
  have hA : 0 ≤ A := by positivity
  have hv := hτ
  have hpv : 0 < π * v := mul_pos pi_pos hv
  -- the exponential estimates
  have eQX : rexp (-π * v * X ^ 2) * Q ≤ G := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have hsq : X ^ 2 + 2 * ((a : ℝ) * b) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by simp only [X]; ring
    have h2 := add_le_add (abs_le_sq_int a) (abs_le_sq_int b)
    have := mul_le_mul_of_nonneg_left h2 hpv.le
    nlinarith
  have eM : rexp (-π * (s * Y) ^ 2) * Q = rexp (-(π * v) * M) := by
    rw [← Real.exp_add]; congr 1
    have := sq_add_two_mul hε.ne' (a : ℝ) b
    rw [mul_pow, hss]; simp only [M, Y] at this ⊢; nlinarith
  have hMA := M_ge_half hε hε1 a b hb
  have hMi := M_ge_inv hε a b hb
  have eMG : rexp (-(π * v) * M) ≤ G := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hMA hpv.le
    nlinarith
  have eMG2 : 1 / ε * rexp (-(π * v) * M) ≤ 2 / (π * v) * G := by
    have h1 : rexp (-(π * v) * M) ≤ G * rexp (-(π * v / 2 / ε ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left hMA hpv.le
      have h4 := mul_le_mul_of_nonneg_left hMi hpv.le
      have : π * v * (1 / ε ^ 2) = π * v / ε ^ 2 := by ring
      have : π * v / 2 / ε ^ 2 = π * v / ε ^ 2 / 2 := by ring
      nlinarith
    have h2 := inv_mul_exp_le hε (half_pos hpv)
    calc 1 / ε * rexp (-(π * v) * M) ≤ 1 / ε * (G * rexp (-(π * v / 2 / ε ^ 2))) := by gcongr
      _ = G * (1 / ε * rexp (-(π * v / 2 / ε ^ 2))) := by ring
      _ ≤ G * (ε / (π * v / 2)) := by gcongr
      _ ≤ G * (1 / (π * v / 2)) := by gcongr
      _ = 2 / (π * v) * G := by field_simp
  have eQ : (0 : ℝ) < a * b → Q ≤ G := fun hab ↦ by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (abs_add_abs_le_two_mul (a := a) (b := b)
      (by exact_mod_cast hab)) hpv.le
    have : 0 ≤ π * v / 4 * A := by positivity
    nlinarith
  -- the decomposition of the coefficient
  have hdec : psiEpsCoef ε v a b =
      X * (erfE (s * X) - Real.sign (s * X)) / 2 + X * (erfE (s * Y) - Real.sign (s * Y)) / 2 +
        X * (Real.sign (s * X) + Real.sign (s * Y)) / 2 + rexp (-π * v * X ^ 2) / (2 * π * s) -
          (1 + ε ^ 2) / (4 * π * ε * s) * rexp (-π * (s * Y) ^ 2) := by
    rw [psiEpsCoef]; ring
  have t1 : |X * (erfE (s * X) - Real.sign (s * X)) / 2| ≤ |X| / 2 * rexp (-π * v * X ^ 2) := by
    rw [abs_div, abs_mul, abs_two]
    have := abs_erfE_sub_sign_le (s * X)
    rw [mul_pow, hss] at this
    have e : -π * (v * X ^ 2) = -π * v * X ^ 2 := by ring
    rw [e] at this
    calc |X| * |erfE (s * X) - Real.sign (s * X)| / 2 ≤ |X| * rexp (-π * v * X ^ 2) / 2 := by
          gcongr
      _ = _ := by ring
  have t2 : |X * (erfE (s * Y) - Real.sign (s * Y)) / 2| ≤ |X| / 2 * rexp (-π * (s * Y) ^ 2) := by
    rw [abs_div, abs_mul, abs_two]
    calc |X| * |erfE (s * Y) - Real.sign (s * Y)| / 2 ≤ |X| * rexp (-π * (s * Y) ^ 2) / 2 := by
          gcongr; exact abs_erfE_sub_sign_le (s * Y)
      _ = _ := by ring
  have t3 : |X * (Real.sign (s * X) + Real.sign (s * Y)) / 2| * Q ≤ |X| * G := by
    by_cases hab : (0 : ℝ) < a * b
    · have h0 : |X * (Real.sign (s * X) + Real.sign (s * Y)) / 2| ≤ |X| := by
        rw [abs_div, abs_mul, abs_two]
        have hs1 : |Real.sign (s * X) + Real.sign (s * Y)| ≤ 2 :=
          (abs_add_le _ _).trans (by
            have := abs_sign_le_one (s * X); have := abs_sign_le_one (s * Y); linarith)
        have := mul_le_mul_of_nonneg_left hs1 (abs_nonneg X)
        linarith
      exact mul_le_mul h0 (eQ hab) hQ0 (abs_nonneg X)
    · push Not at hab
      rw [mul_sign_add_eq_zero hε hε1 hab hs]
      simp only [zero_div, abs_zero, zero_mul]; positivity
  have t5 : |(1 + ε ^ 2) / (4 * π * ε * s) * rexp (-π * (s * Y) ^ 2)| * Q ≤
      1 / (π ^ 2 * v * s) * G := by
    rw [abs_of_pos (by positivity), mul_assoc, eM]
    have hk : (1 + ε ^ 2) / (4 * π * ε * s) ≤ 1 / (2 * π * s) * (1 / ε) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (2 * π * s) * (1 / ε) * (4 * π * ε * s) = 2 := by field_simp; ring
      nlinarith
    calc (1 + ε ^ 2) / (4 * π * ε * s) * rexp (-(π * v) * M) ≤
        1 / (2 * π * s) * (1 / ε) * rexp (-(π * v) * M) := by gcongr
      _ = 1 / (2 * π * s) * (1 / ε * rexp (-(π * v) * M)) := by ring
      _ ≤ 1 / (2 * π * s) * (2 / (π * v) * G) := by gcongr
      _ = 1 / (π ^ 2 * v * s) * G := by field_simp
  have e1 : |rexp (-π * v * X ^ 2) / (2 * π * s)| * Q ≤ 1 / (2 * π * s) * G := by
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc rexp (-π * v * X ^ 2) * Q ≤ G := eQX
      _ = 1 / (2 * π * s) * G * (2 * π * s) := by field_simp
  have e2 : |X * (erfE (s * X) - Real.sign (s * X)) / 2| * Q ≤ |X| / 2 * G := by
    calc _ ≤ |X| / 2 * rexp (-π * v * X ^ 2) * Q := by gcongr
      _ ≤ |X| / 2 * G := by rw [mul_assoc]; gcongr
  have e3 : |X * (erfE (s * Y) - Real.sign (s * Y)) / 2| * Q ≤ |X| / 2 * G := by
    calc _ ≤ |X| / 2 * rexp (-π * (s * Y) ^ 2) * Q := by gcongr
      _ ≤ |X| / 2 * G := by rw [mul_assoc, eM]; gcongr
  -- assemble
  rw [psiEpsTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_qab, hdec]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gaugeAB_ge _ p) (by
    simp only [boundK]; positivity))
  exact five_bound hQ0 (exp_pos _).le e2 e3 t3 e1 t5 hX (by positivity) (by positivity)

end QSeries.ClassNumber
