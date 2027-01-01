module

public import QSeries.AppellLerch.ZwegersThetaS
public import QSeries.Indefinite.ErfcComplex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# Zwegers' `R(u; τ)`: elliptic laws, `T`-law, and its two-variable holomorphic extension

For Zwegers' `R = zwR` of `QSeries.AppellLerch.ZwegersMu` and `Im τ > 0`, `y = Im τ`:

* `hasSum_zwRTerm`: the defining series converges absolutely;
* `zwR_add_one`: `R(u + 1) = −R(u)`; `zwR_add_tau`: `R(u) + e^{−2πiu−πiτ}R(u + τ) =
  2e^{−πiu−πiτ/4}` (Proposition 1.9 (1), (2) of the thesis);
* `zwR_T`: `R(u; τ + 1) = e^{−πi/4}R(u; τ)`.

For the `S`-law (`QSeries.AppellLerch.ZwegersRS`) the real-analytic `R` is written as the value at
`w = ū` of a function `zwR2 τ z w` that is holomorphic in `z` and in `w` separately
(`zwR_eq_zwR2`): the argument `(ν + Im u/y)√(2y)` of `E` becomes `(ν + (z − w)/(2iy))√(2y)` and
`sgn ν − E` becomes the entire function `zwRB` (from the complex complementary error function
`erfcC`). The terms are dominated locally uniformly in `(z, w)` by a Gaussian
(`norm_zwR2Term_le`), so `zwR2` is holomorphic in each variable (`differentiable_zwR2_left`,
`differentiable_zwR2_right`), and its `w`-derivative is the theta function
`−(√(2y)/y)e^{π(z−w)²/(2y)}ϑ(−w; −τ̄)` (`hasDerivAt_zwR2_right`).
-/

@[expose] public section

open Complex Filter Topology Real QSeries.Indefinite

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Identities

/-! ### Gaussian majorants -/

lemma zw_summable_exp_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Summable fun n : ℤ ↦ rexp (-a * n ^ 2 + b * n + c) := by
  have h2 : (I * ((a / π : ℝ) : ℂ)).im = a / π := by simp
  have h1 : (-I * ((b / (2 * π) : ℝ) : ℂ)).im = -(b / (2 * π)) := by
    rw [neg_mul, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  have h := ((summable_jacobiTheta₂_term_iff (-I * ((b / (2 * π) : ℝ) : ℂ))
    (I * ((a / π : ℝ) : ℂ))).2 (by rw [h2]; positivity)).norm
  refine (h.mul_right (rexp c)).congr fun n ↦ ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add, h1, h2]
  congr 1
  field_simp
  ring

lemma zw_summable_exp_quad_half {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Summable fun n : ℤ ↦ rexp (c - a * ((n : ℝ) + 1 / 2) ^ 2 + b * ((n : ℝ) + 1 / 2)) :=
  (zw_summable_exp_quad ha (b - a) (c - a / 4 + b / 2)).congr fun n ↦ by congr 1; ring

/-! ### The pieces of the series -/

/-- `(−1)ⁿe^{−πiν²τ − 2πiνz}`, `ν = n + ½`. -/
def zwRE (τ z : ℂ) (n : ℤ) : ℂ :=
  (-1) ^ n * cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * z)

/-- The entire function with `zwRB n r = sgn(n + ½) − E(r)` for real `r`. -/
def zwRB (n : ℤ) (x : ℂ) : ℂ := if 0 ≤ n then erfcC x else -erfcC (-x)

/-- `(ν + (z − w)/(2iy))√(2y)`, `y = Im τ`. -/
def zwRX (τ : ℂ) (n : ℤ) (z w : ℂ) : ℂ :=
  ((n : ℂ) + 1 / 2 + (z - w) / (2 * I * τ.im)) * ((√(2 * τ.im) : ℝ) : ℂ)

/-- The term of the two-variable series. -/
def zwR2Term (τ z w : ℂ) (n : ℤ) : ℂ := zwRB n (zwRX τ n z w) * zwRE τ z n

/-- `R(z, w; τ) = Σ_n zwRB_n((ν + (z − w)/(2iy))√(2y))·(−1)ⁿe^{−πiν²τ − 2πiνz}`. -/
def zwR2 (τ z w : ℂ) : ℂ := ∑' n : ℤ, zwR2Term τ z w n

lemma zwRB_ofReal (n : ℤ) (r : ℝ) : zwRB n r = zwSign n - (erfE r : ℂ) := by
  unfold zwRB zwSign
  split_ifs
  · rw [erfcC_ofReal]
  · rw [← ofReal_neg, erfcC_ofReal, erfE_neg]; push_cast; ring

lemma hasDerivAt_zwRB (n : ℤ) (x : ℂ) :
    HasDerivAt (zwRB n) (-2 * cexp (-(π * x ^ 2))) x := by
  unfold zwRB
  split_ifs
  · exact hasDerivAt_erfcC x
  · have h := ((hasDerivAt_erfcC (-x)).comp x (hasDerivAt_neg x)).neg
    convert h using 1
    · rfl
    · rw [neg_sq]; ring

lemma differentiable_zwRB (n : ℤ) : Differentiable ℂ (zwRB n) := fun x ↦
  (hasDerivAt_zwRB n x).differentiableAt

lemma zwRX_conj (τ z : ℂ) (n : ℤ) :
    zwRX τ n z ((starRingEnd ℂ) z) = (((n : ℝ) + 1 / 2 + z.im / τ.im) * √(2 * τ.im) : ℝ) := by
  have hc : z - (starRingEnd ℂ) z = 2 * I * z.im := by
    apply Complex.ext <;> simp; ring
  rw [zwRX, hc]
  by_cases hy : τ.im = 0
  · simp [hy]
  · push_cast
    field_simp

/-- `R(u; τ) = zwR2 τ u ū`. -/
theorem zwR_eq_zwR2 (u τ : ℂ) : zwR u τ = zwR2 τ u ((starRingEnd ℂ) u) := by
  rw [zwR, zwR2]
  refine tsum_congr fun n ↦ ?_
  rw [zwR2Term, zwRX_conj, zwRB_ofReal, zwRE]
  ring

/-! ### The majorant -/

lemma norm_zwRE (τ z : ℂ) (n : ℤ) :
    ‖zwRE τ z n‖ = rexp (π * τ.im * ((n : ℝ) + 1 / 2) ^ 2 +
      2 * π * ((n : ℝ) + 1 / 2) * z.im) := by
  rw [zwRE, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  congr 1
  simp only [sub_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im,
    intCast_re, intCast_im, div_ofNat_re, div_ofNat_im, one_re, one_im, re_ofNat, im_ofNat,
    pow_two]
  ring

/-- The Gaussian majorant of the terms for `|z|, |w| ≤ K`. -/
def zwRMaj (τ : ℂ) (K : ℝ) (n : ℤ) : ℝ :=
  2 * (rexp (π * (K / τ.im * √(2 * τ.im)) ^ 2 + 2 * π * τ.im * (K / τ.im) ^ 2 -
      π * τ.im * ((n : ℝ) + 1 / 2) ^ 2) *
    (rexp ((4 * π * τ.im * (K / τ.im) + 2 * π * K) * ((n : ℝ) + 1 / 2)) +
      rexp (-(4 * π * τ.im * (K / τ.im) + 2 * π * K) * ((n : ℝ) + 1 / 2))))

lemma summable_zwRMaj {τ : ℂ} (hτ : 0 < τ.im) (K : ℝ) : Summable (zwRMaj τ K) := by
  have hy : 0 < π * τ.im := mul_pos Real.pi_pos hτ
  refine (((zw_summable_exp_quad_half hy (4 * π * τ.im * (K / τ.im) + 2 * π * K)
    (π * (K / τ.im * √(2 * τ.im)) ^ 2 + 2 * π * τ.im * (K / τ.im) ^ 2)).add
    (zw_summable_exp_quad_half hy (-(4 * π * τ.im * (K / τ.im) + 2 * π * K))
    (π * (K / τ.im * √(2 * τ.im)) ^ 2 + 2 * π * τ.im * (K / τ.im) ^ 2))).mul_left 2).congr
    fun n ↦ ?_
  simp only [zwRMaj, mul_add, ← Real.exp_add]

/-- The real inequality behind the majorant. -/
lemma zwR_exp_bound {y K M₀ s ν ρ ι zi : ℝ} (hy : 0 < y) (hs2 : s ^ 2 = 2 * y) (hρ : |ρ| ≤ M₀)
    (hι : |ι| ≤ M₀) (hzi : |zi| ≤ K) (hM0 : 0 ≤ M₀) (hK : 0 ≤ K) :
    rexp (π * (M₀ * s) ^ 2 + π * (ι * s) ^ 2 - π * ((ν + ρ) * s) ^ 2) *
      rexp (π * y * ν ^ 2 + 2 * π * ν * zi) ≤
      rexp (π * (M₀ * s) ^ 2 + 2 * π * y * M₀ ^ 2 - π * y * ν ^ 2) *
        (rexp ((4 * π * y * M₀ + 2 * π * K) * ν) + rexp (-(4 * π * y * M₀ + 2 * π * K) * ν)) := by
  set B := 4 * π * y * M₀ + 2 * π * K with hBd
  have hp := Real.pi_pos
  have hB0 : 0 ≤ B := by positivity
  have habs : rexp (B * |ν|) ≤ rexp (B * ν) + rexp (-B * ν) := by
    rcases abs_cases ν with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-B * ν)]
    · rw [h, show B * -ν = -B * ν by ring]; linarith [Real.exp_pos (B * ν)]
  have hexp : rexp (π * (M₀ * s) ^ 2 + π * (ι * s) ^ 2 - π * ((ν + ρ) * s) ^ 2) *
      rexp (π * y * ν ^ 2 + 2 * π * ν * zi) ≤
      rexp (π * (M₀ * s) ^ 2 + 2 * π * y * M₀ ^ 2 - π * y * ν ^ 2) * rexp (B * |ν|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : ι ^ 2 ≤ M₀ ^ 2 := by nlinarith [sq_abs ι, abs_nonneg ι]
    have h2 : -(ν * ρ) ≤ |ν| * M₀ := by
      have := abs_mul ν ρ
      have := neg_abs_le (ν * ρ)
      have := mul_le_mul_of_nonneg_left hρ (abs_nonneg ν)
      linarith
    have h3 : ν * zi ≤ |ν| * K := by
      have := abs_mul ν zi
      have := le_abs_self (ν * zi)
      have := mul_le_mul_of_nonneg_left hzi (abs_nonneg ν)
      linarith
    have e1 : π * (ι * s) ^ 2 = 2 * π * y * ι ^ 2 := by rw [mul_pow, hs2]; ring
    have e2 : π * ((ν + ρ) * s) ^ 2 = 2 * π * y * (ν + ρ) ^ 2 := by rw [mul_pow, hs2]; ring
    have k1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π * y)
    have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * π * y)
    have k3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * π)
    have k4 : 0 ≤ 2 * π * y * ρ ^ 2 := by positivity
    rw [e1, e2, hBd]
    linear_combination k1 + k2 + k3 + k4
  exact hexp.trans (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le)

theorem norm_zwR2Term_le {τ : ℂ} (hτ : 0 < τ.im) {K : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ K)
    (hw : ‖w‖ ≤ K) (n : ℤ) : ‖zwR2Term τ z w n‖ ≤ zwRMaj τ K n := by
  have hs2 : √(2 * τ.im) ^ 2 = 2 * τ.im := Real.sq_sqrt (by linarith)
  have hK : 0 ≤ K := (norm_nonneg z).trans hz
  have hM0 : 0 ≤ K / τ.im := div_nonneg hK hτ.le
  have hcn : ‖(z - w) / (2 * I * (τ.im : ℂ))‖ ≤ K / τ.im := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_I, Complex.norm_real,
      Real.norm_of_nonneg hτ.le, mul_one]
    rw [div_le_div_iff₀ (by positivity) hτ]
    have := norm_sub_le z w
    nlinarith
  have hzi : |z.im| ≤ K := (Complex.abs_im_le_norm z).trans hz
  have hx : zwRX τ n z w =
      ((((n : ℝ) + 1 / 2 : ℝ) : ℂ) + (z - w) / (2 * I * (τ.im : ℂ))) * ((√(2 * τ.im) : ℝ) : ℂ) := by
    rw [zwRX]; push_cast; ring
  have hν : (0 ≤ n ∧ (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2) ∨ (¬ 0 ≤ n ∧ (n : ℝ) + 1 / 2 ≤ -(1 / 2)) := by
    by_cases hn : 0 ≤ n
    · left; exact ⟨hn, by have : (0 : ℝ) ≤ n := by exact_mod_cast hn
                          linarith⟩
    · right; exact ⟨hn, by have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
                           linarith⟩
  rw [zwR2Term, norm_mul, norm_zwRE, hx, zwRMaj]
  generalize (z - w) / (2 * I * (τ.im : ℂ)) = c at hcn ⊢
  have hs0 := Real.sqrt_nonneg (2 * τ.im)
  generalize √(2 * τ.im) = s at hs2 hs0 ⊢
  generalize K / τ.im = M₀ at hM0 hcn ⊢
  generalize (n : ℝ) + 1 / 2 = ν at hν ⊢
  have hre : |c.re| ≤ M₀ := (Complex.abs_re_le_norm c).trans hcn
  have him : |c.im| ≤ M₀ := (Complex.abs_im_le_norm c).trans hcn
  have hxre : (((ν : ℂ) + c) * (s : ℂ)).re = (ν + c.re) * s := by
    rw [Complex.re_mul_ofReal]; simp
  have hxim : (((ν : ℂ) + c) * (s : ℂ)).im = c.im * s := by
    rw [Complex.im_mul_ofReal]; simp
  have hB : ‖zwRB n (((ν : ℂ) + c) * (s : ℂ))‖ ≤
      2 * rexp (π * (M₀ * s) ^ 2 + π * (c.im * s) ^ 2 - π * ((ν + c.re) * s) ^ 2) := by
    unfold zwRB
    rcases hν with ⟨hn, hn'⟩ | ⟨hn, hn'⟩
    · simp only [hn, ↓reduceIte]
      have hre' : -(M₀ * s) ≤ (((ν : ℂ) + c) * (s : ℂ)).re := by
        rw [hxre]
        have : -M₀ ≤ ν + c.re := by linarith [neg_abs_le c.re]
        nlinarith
      have := norm_erfcC_le hre'
      rwa [hxre, hxim] at this
    · simp only [hn, ↓reduceIte]
      have hre' : -(M₀ * s) ≤ (-(((ν : ℂ) + c) * (s : ℂ))).re := by
        rw [neg_re, hxre]
        have : ν + c.re ≤ M₀ := by linarith [le_abs_self c.re]
        nlinarith
      have := norm_erfcC_le hre'
      rw [norm_neg]
      rwa [neg_re, neg_im, hxre, hxim, neg_sq, neg_sq] at this
  calc ‖zwRB n (((ν : ℂ) + c) * (s : ℂ))‖ * rexp (π * τ.im * ν ^ 2 + 2 * π * ν * z.im)
      ≤ 2 * rexp (π * (M₀ * s) ^ 2 + π * (c.im * s) ^ 2 - π * ((ν + c.re) * s) ^ 2) *
        rexp (π * τ.im * ν ^ 2 + 2 * π * ν * z.im) :=
        mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (zwR_exp_bound hτ hs2 hre him hzi hM0 hK) (by norm_num)

/-! ### Convergence and holomorphy -/

theorem summable_zwR2Term {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) : Summable (zwR2Term τ z w) :=
  (summable_zwRMaj hτ (max ‖z‖ ‖w‖)).of_norm_bounded
    (norm_zwR2Term_le hτ (le_max_left _ _) (le_max_right _ _))

/-- The term of Zwegers' series for `R(u; τ)`. -/
def zwRTerm (u τ : ℂ) (n : ℤ) : ℂ :=
  (zwSign n - (erfE ((n + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im)) : ℂ)) * (-1) ^ n *
    cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * u)

lemma zwR_eq_tsum (u τ : ℂ) : zwR u τ = ∑' n, zwRTerm u τ n := rfl

lemma zwRTerm_eq (u τ : ℂ) (n : ℤ) : zwRTerm u τ n = zwR2Term τ u ((starRingEnd ℂ) u) n := by
  rw [zwRTerm, zwR2Term, zwRX_conj, zwRB_ofReal, zwRE]
  ring

theorem hasSum_zwRTerm {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) : HasSum (zwRTerm u τ) (zwR u τ) := by
  have h : HasSum _ (zwR2 τ u ((starRingEnd ℂ) u)) :=
    (summable_zwR2Term hτ u ((starRingEnd ℂ) u)).hasSum
  rw [← zwR_eq_zwR2] at h
  convert h using 1
  funext n; exact zwRTerm_eq u τ n

lemma differentiable_zwRX_right (τ : ℂ) (n : ℤ) (z : ℂ) :
    Differentiable ℂ fun w ↦ zwRX τ n z w := by
  unfold zwRX; fun_prop

lemma differentiable_zwRX_left (τ : ℂ) (n : ℤ) (w : ℂ) :
    Differentiable ℂ fun z ↦ zwRX τ n z w := by
  unfold zwRX; fun_prop

lemma differentiable_zwRE (τ : ℂ) (n : ℤ) : Differentiable ℂ fun z ↦ zwRE τ z n := by
  unfold zwRE; fun_prop

lemma differentiable_zwR2Term_right (τ z : ℂ) (n : ℤ) :
    Differentiable ℂ fun w ↦ zwR2Term τ z w n :=
  ((differentiable_zwRB n).comp (differentiable_zwRX_right τ n z)).mul (differentiable_const _)

lemma differentiable_zwR2Term_left (τ w : ℂ) (n : ℤ) :
    Differentiable ℂ fun z ↦ zwR2Term τ z w n :=
  ((differentiable_zwRB n).comp (differentiable_zwRX_left τ n w)).mul (differentiable_zwRE τ n)

lemma zwR_norm_le_of_mem_ball {w w₀ : ℂ} (h : w ∈ Metric.ball w₀ 1) : ‖w‖ ≤ ‖w₀‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have := norm_le_norm_add_norm_sub' w w₀
  linarith

theorem differentiable_zwR2_right {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Differentiable ℂ fun w ↦ zwR2 τ z w := by
  intro w₀
  have hU : IsOpen (Metric.ball w₀ 1) := Metric.isOpen_ball
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (summable_zwRMaj hτ (‖z‖ + ‖w₀‖ + 1))
    (fun n ↦ (differentiable_zwR2Term_right τ z n).differentiableOn) hU
    (fun n w hw ↦ norm_zwR2Term_le hτ (by linarith [norm_nonneg w₀])
      (by linarith [zwR_norm_le_of_mem_ball hw, norm_nonneg z]) n)
  exact (hd.differentiableAt (hU.mem_nhds (Metric.mem_ball_self one_pos)))

theorem differentiable_zwR2_left {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    Differentiable ℂ fun z ↦ zwR2 τ z w := by
  intro z₀
  have hU : IsOpen (Metric.ball z₀ 1) := Metric.isOpen_ball
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (summable_zwRMaj hτ (‖z₀‖ + ‖w‖ + 1))
    (fun n ↦ (differentiable_zwR2Term_left τ w n).differentiableOn) hU
    (fun n z hz ↦ norm_zwR2Term_le hτ (by linarith [zwR_norm_le_of_mem_ball hz, norm_nonneg w])
      (by linarith [norm_nonneg z₀]) n)
  exact (hd.differentiableAt (hU.mem_nhds (Metric.mem_ball_self one_pos)))

/-! ### The `w`-derivative -/

lemma hasDerivAt_zwRX_right (τ : ℂ) (n : ℤ) (z w : ℂ) :
    HasDerivAt (fun w ↦ zwRX τ n z w)
      (-(1 / (2 * I * τ.im)) * ((√(2 * τ.im) : ℝ) : ℂ)) w := by
  unfold zwRX
  have h := ((((hasDerivAt_id w).const_sub z).div_const (2 * I * (τ.im : ℂ))).const_add
    ((n : ℂ) + 1 / 2)).mul_const ((√(2 * τ.im) : ℝ) : ℂ)
  convert h using 1
  · rfl
  · ring

/-- The termwise identity `e^{−πx²}(−1)ⁿe^{−πiν²τ−2πiνz} = −i e^{π(z−w)²/(2y)}·ϑ-term`. -/
lemma zwR2_deriv_term {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) (n : ℤ) :
    cexp (-(π * zwRX τ n z w ^ 2)) * zwRE τ z n =
      -I * cexp (π * (z - w) ^ 2 / (2 * τ.im)) *
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (-(starRingEnd ℂ) τ) +
          2 * π * I * ((n : ℂ) + 1 / 2) * (-w + 1 / 2)) := by
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hs : (((√(2 * τ.im) : ℝ) : ℂ)) ^ 2 = 2 * τ.im := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hc : (starRingEnd ℂ) τ = τ - 2 * I * τ.im := by
    apply Complex.ext <;> simp; ring
  have hn : ((-1 : ℂ)) ^ n = cexp (π * I * n) := by
    rw [show π * I * (n : ℂ) = n * (π * I) by ring, ← zw_cexp_zpow, Complex.exp_pi_mul_I]
  have hI : -I = cexp (-(π * I / 2)) := by
    rw [Complex.exp_neg, show π * I / 2 = (π / 2 : ℂ) * I by ring, Complex.exp_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  rw [zwRE, hn, hI, hc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  unfold zwRX
  rw [mul_pow, hs]
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
  field_simp
  ring_nf
  simp only [h3, h4, I_sq]
  ring_nf

theorem hasDerivAt_zwR2_right {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) :
    HasDerivAt (fun w ↦ zwR2 τ z w)
      (-(((√(2 * τ.im) : ℝ) : ℂ) / τ.im) * cexp (π * (z - w) ^ 2 / (2 * τ.im)) *
        zwTheta (-w) (-(starRingEnd ℂ) τ)) w := by
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hU : IsOpen (Metric.ball w 1) := Metric.isOpen_ball
  have hS := Complex.hasSum_deriv_of_summable_norm
    (summable_zwRMaj hτ (‖z‖ + ‖w‖ + 1))
    (fun n ↦ (differentiable_zwR2Term_right τ z n).differentiableOn) hU
    (fun n w' hw' ↦ norm_zwR2Term_le hτ (by linarith [norm_nonneg w])
      (by linarith [zwR_norm_le_of_mem_ball hw', norm_nonneg z]) n) (Metric.mem_ball_self one_pos)
  have hterm : ∀ n : ℤ, deriv (fun w ↦ zwR2Term τ z w n) w =
      -(((√(2 * τ.im) : ℝ) : ℂ) / τ.im) * cexp (π * (z - w) ^ 2 / (2 * τ.im)) *
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (-(starRingEnd ℂ) τ) +
          2 * π * I * ((n : ℂ) + 1 / 2) * (-w + 1 / 2)) := by
    intro n
    have hd := ((hasDerivAt_zwRB n _).comp w (hasDerivAt_zwRX_right τ n z w)).mul_const
      (zwRE τ z n)
    rw [show (fun w ↦ zwR2Term τ z w n) =
      (fun y ↦ (zwRB n ∘ fun w ↦ zwRX τ n z w) y * zwRE τ z n) from rfl, hd.deriv]
    have ht := zwR2_deriv_term hτ z w n
    rw [show -2 * cexp (-(π * zwRX τ n z w ^ 2)) * (-(1 / (2 * I * τ.im)) *
        ((√(2 * τ.im) : ℝ) : ℂ)) * zwRE τ z n = (1 / (I * τ.im)) * ((√(2 * τ.im) : ℝ) : ℂ) *
        (cexp (-(π * zwRX τ n z w ^ 2)) * zwRE τ z n) by field_simp, ht]
    field_simp
  have hD : deriv (fun w ↦ zwR2 τ z w) w =
      -(((√(2 * τ.im) : ℝ) : ℂ) / τ.im) * cexp (π * (z - w) ^ 2 / (2 * τ.im)) *
        zwTheta (-w) (-(starRingEnd ℂ) τ) := by
    change deriv (fun w ↦ ∑' i, zwR2Term τ z w i) w = _
    rw [← hS.tsum_eq, tsum_congr hterm, tsum_mul_left, zwTheta]
  rw [← hD]
  exact ((differentiable_zwR2_right hτ z) w).hasDerivAt

/-! ### The elliptic laws and the `T`-law -/

/-- **Proposition 1.9 (1)**: `R(u + 1) = −R(u)`. -/
theorem zwR_add_one (u τ : ℂ) : zwR (u + 1) τ = -zwR u τ := by
  rw [zwR_eq_tsum, zwR_eq_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have e : cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * (u + 1)) =
      -cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
    rw [show -(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * (u + 1) =
      (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * u - π * I) +
        ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [zwRTerm, zwRTerm, e, add_im, one_im, add_zero]
  ring

/-- **Proposition 1.9 (2)**: `R(u) + e^{−2πiu−πiτ}R(u + τ) = 2e^{−πiu−πiτ/4}`. -/
theorem zwR_add_tau (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwR u τ + cexp (-(2 * π * I * u) - π * I * τ) * zwR (u + τ) τ =
      2 * cexp (-(π * I * u) - π * I * τ / 4) := by
  have h1 := hasSum_zwRTerm hτ u
  have h2 := ((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr ((hasSum_zwRTerm hτ (u + τ)).mul_left
    (cexp (-(2 * π * I * u) - π * I * τ))))
  have h3 := h1.add h2
  have key : ∀ m : ℤ, zwRTerm u τ m + (cexp (-(2 * π * I * u) - π * I * τ) *
      zwRTerm (u + τ) τ ((Equiv.subRight (1 : ℤ)) m)) =
      if m = 0 then 2 * cexp (-(π * I * u) - π * I * τ / 4) else 0 := by
    intro m
    simp only [Equiv.subRight_apply, zwRTerm]
    have hy : τ.im ≠ 0 := hτ.ne'
    have ea : (((m - 1 : ℤ) : ℝ) + 1 / 2 + (u + τ).im / τ.im) = (m : ℝ) + 1 / 2 + u.im / τ.im := by
      rw [add_im]; push_cast; field_simp; ring
    have eb : cexp (-(2 * π * I * u) - π * I * τ) *
        cexp (-(π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) -
          2 * π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) * (u + τ)) =
        cexp (-(π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((m : ℂ) + 1 / 2) * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have ec : ((-1 : ℂ)) ^ (m - 1) = -(-1) ^ m := by
      rw [zpow_sub_one₀ (by norm_num)]; simp
    rw [ea, ec]
    rw [show cexp (-(2 * π * I * u) - π * I * τ) *
        ((zwSign (m - 1) - (erfE (((m : ℝ) + 1 / 2 + u.im / τ.im) * √(2 * τ.im)) : ℂ)) *
          -(-1) ^ m * cexp (-(π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) -
            2 * π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) * (u + τ))) =
        -((zwSign (m - 1) - (erfE (((m : ℝ) + 1 / 2 + u.im / τ.im) * √(2 * τ.im)) : ℂ)) *
          (-1) ^ m * (cexp (-(2 * π * I * u) - π * I * τ) *
            cexp (-(π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) -
              2 * π * I * (((m - 1 : ℤ) : ℂ) + 1 / 2) * (u + τ)))) by ring, eb]
    split_ifs with hm
    · subst hm
      have e0 : cexp (-(π * I * (((0 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ) -
          2 * π * I * (((0 : ℤ) : ℂ) + 1 / 2) * u) = cexp (-(π * I * u) - π * I * τ / 4) := by
        congr 1; push_cast; ring
      rw [e0, show zwSign 0 = 1 from ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h),
        show zwSign (0 - 1) = -1 from ite_eq_right_iff.2 (fun h ↦ absurd h (by norm_num)),
        zpow_zero]
      ring
    · have hs : zwSign m = zwSign (m - 1) := by
        unfold zwSign
        split_ifs <;> first | rfl | omega
      rw [hs]; ring
  have h4 : HasSum (fun m : ℤ ↦ if m = 0 then 2 * cexp (-(π * I * u) - π * I * τ / 4) else 0)
      (zwR u τ + cexp (-(2 * π * I * u) - π * I * τ) * zwR (u + τ) τ) := by
    convert h3 using 1
    funext m; exact (key m).symm
  exact h4.unique (hasSum_ite_eq 0 _)

/-- **Proposition 1.9 (5)**: `R(u; τ + 1) = e^{−πi/4}R(u; τ)`. -/
theorem zwR_T (u τ : ℂ) : zwR u (τ + 1) = cexp (-(π * I / 4)) * zwR u τ := by
  rw [zwR_eq_tsum, zwR_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hk : ((zTri n : ℤ) : ℂ) * 2 = n * (n + 1) := by exact_mod_cast zTri_mul_two n
  have e : cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1)) - 2 * π * I * ((n : ℂ) + 1 / 2) * u) =
      cexp (-(π * I / 4)) *
        cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) - 2 * π * I * ((n : ℂ) + 1 / 2) * u) := by
    rw [← Complex.exp_add, show -(π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1)) -
      2 * π * I * ((n : ℂ) + 1 / 2) * u = (-(π * I / 4) + (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) -
        2 * π * I * ((n : ℂ) + 1 / 2) * u)) + ((-zTri n : ℤ) : ℂ) * (2 * π * I) by
      push_cast; linear_combination (π * I) * hk, Complex.exp_add _ (((-zTri n : ℤ) : ℂ) * _),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [zwRTerm, zwRTerm, e, add_im, one_im, add_zero]
  ring

end QSeries.AppellLerch
