module

public import QSeries.AppellLerch.ZwegersMuHat
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Zwegers' `μ` and `R` near the cusp: `τ = iY`, `u = −aτ`, `v = 1/2 − βτ`

For `Y > 0` all terms of `ϑ`, `μ` and `R` at these arguments are real:

* `zwR_cusp_eq`: `R(−aiY − 1/2; iY) = i·Σ_{n∈ℤ} c_n(a)·e^{2πY(ν²/2 − aν)}` (`ν = n + 1/2`), with
  `c_n(a) = sgn(ν) − E((ν − a)√(2Y))` (`zwCuspC`, `zwCuspRT`);
* `abs_zwCuspC_le`: `|c_n(a)| ≤ e^{−2πY(ν − a)²}` when `ν − a` has the sign of `ν`;
  `abs_zwCuspRT_le`: then the term is `≤ e^{−2πY(ν²/2 − aν + a²)}`;
  `zwCuspRT_tail`: for `−1/2 < a < 1` the terms `n ≠ 0` sum to at most
  `2(e^{−2πY(9/8 − 3a/2 + a²)} + e^{−2πY(1/8 + a/2 + a²)})/(1 − e^{−πY})`;
* `zwTheta_cusp_eq`: `ϑ(1/2 − βiY; iY) = −Σ_m e^{−2πY(ν²/2 − βν)}`;
  `zwTheta_cusp_zero`: at `β = 0` this is `−(2e^{−πY/4} + δ)` with
  `0 ≤ δ ≤ 2e^{−9πY/4}/(1 − e^{−2πY})`; `zwTheta_cusp_half`: at `β = 1/2` it is `−G` with
  `G ≥ e^{πY/4}`;
* `zwMu_cusp_eq`: `μ(−aiY, 1/2 − βiY; iY) = e^{πaY}/ϑ·Σ_n s_n` with
  `s_n = e^{2πY(βn − (n²+n)/2)}/(1 − e^{2πY(a − n)})` (`zwCuspS`); `zwCuspS_tail`: for
  `Y ≥ 1`, `0 < a ≤ 2/3`, `0 ≤ β ≤ 1/2` the terms `n ≠ 0` sum to at most
  `2(2e^{−2πY(1−β)} + 2e^{−2πY(a+1)})/(1 − e^{−πY})`.

These are the `q′`-expansions of `μ̂(−aτ′, v; τ′)` used at the cusps after Zwegers' `S`-law.
-/

@[expose] public section

open Complex Filter Topology Real QSeries.Indefinite

noncomputable section

namespace QSeries.AppellLerch

/-! ### Sums over `ℤ` with geometric tails -/

/-- If `‖f(k+1)‖, ‖f(−(k+1))‖ ≤ B·rᵏ` with `0 ≤ r < 1`, then `f` is summable over `ℤ` and
`‖Σf − f(0)‖ ≤ 2B/(1 − r)`. -/
lemma zw_zsum_le {f : ℤ → ℂ} {B r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h1 : ∀ k : ℕ, ‖f ((k : ℤ) + 1)‖ ≤ B * r ^ k)
    (h2 : ∀ k : ℕ, ‖f (-((k : ℤ) + 1))‖ ≤ B * r ^ k) :
    Summable f ∧ ‖∑' n, f n - f 0‖ ≤ 2 * B / (1 - r) := by
  have hgs : HasSum (fun k : ℕ ↦ B * r ^ k) (B * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left B
  have s1 : Summable fun k : ℕ ↦ f ((k : ℤ) + 1) := Summable.of_norm_bounded hgs.summable h1
  have s2 : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) := Summable.of_norm_bounded hgs.summable h2
  have hpos : Summable fun n : ℕ ↦ f n :=
    (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add] using s1)
  have hs : Summable f := Summable.of_nat_of_neg_add_one hpos s2
  refine ⟨hs, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos s2, hpos.tsum_eq_zero_add]
  have e : (fun b : ℕ ↦ f ((b + 1 : ℕ) : ℤ)) = fun k : ℕ ↦ f ((k : ℤ) + 1) := by
    funext b; push_cast; rfl
  simp only [Nat.cast_zero, e]
  rw [show f 0 + ∑' k : ℕ, f ((k : ℤ) + 1) + ∑' n : ℕ, f (-((n : ℤ) + 1)) - f 0 =
    ∑' k : ℕ, f ((k : ℤ) + 1) + ∑' n : ℕ, f (-((n : ℤ) + 1)) by ring]
  refine (norm_add_le _ _).trans ?_
  have b1 := tsum_of_norm_bounded hgs h1
  have b2 := tsum_of_norm_bounded hgs h2
  rw [div_eq_mul_inv]
  linarith

/-! ### `R(−aiY − 1/2; iY)` -/

/-- The real sign `sgn(n + 1/2)`. -/
def zwSignR (n : ℤ) : ℝ := if 0 ≤ n then 1 else -1

lemma zwSign_eq_ofReal (n : ℤ) : zwSign n = (zwSignR n : ℂ) := by
  unfold zwSign zwSignR; split_ifs <;> simp

/-- `c_n(a) = sgn(n + 1/2) − E((n + 1/2 − a)√(2Y))`. -/
def zwCuspC (a Y : ℝ) (n : ℤ) : ℝ := zwSignR n - erfE (((n : ℝ) + 1 / 2 - a) * √(2 * Y))

/-- The real term `c_n(a)·e^{2πY(ν²/2 − aν)}`, `ν = n + 1/2`. -/
def zwCuspRT (a Y : ℝ) (n : ℤ) : ℝ :=
  zwCuspC a Y n * rexp (2 * π * Y * (((n : ℝ) + 1 / 2) ^ 2 / 2 - a * ((n : ℝ) + 1 / 2)))

/-- `R(−aiY − 1/2; iY) = i·Σ_n c_n(a)e^{2πY(ν²/2 − aν)}`. -/
theorem zwR_cusp_eq {Y : ℝ} (hY : 0 < Y) (a : ℝ) :
    zwR (-(a : ℂ) * (I * Y) - 1 / 2) (I * Y) = I * ∑' n : ℤ, (zwCuspRT a Y n : ℂ) := by
  rw [zwR, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have him : (-(a : ℂ) * (I * Y) - 1 / 2).im = -a * Y := by simp
  have hτ : (I * (Y : ℂ)).im = Y := by simp
  rw [him, hτ, show -a * Y / Y = -a by field_simp, zwSign_eq_ofReal]
  have hexp : cexp (-(π * I * ((n : ℂ) + 1 / 2) ^ 2 * (I * Y)) -
      2 * π * I * ((n : ℂ) + 1 / 2) * (-(a : ℂ) * (I * Y) - 1 / 2)) =
      (rexp (2 * π * Y * (((n : ℝ) + 1 / 2) ^ 2 / 2 - a * ((n : ℝ) + 1 / 2))) : ℂ) *
        (cexp (π * I) ^ n * cexp (π * I / 2)) := by
    rw [zw_cexp_zpow, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(π * (Y : ℂ)) * ((n : ℂ) + 1 / 2) ^ 2 +
      2 * π * a * Y * ((n : ℂ) + 1 / 2)) * I_sq
  rw [hexp, exp_pi_mul_I, zw_cexp_pi_I_div_two, zwCuspRT, zwCuspC, ofReal_mul, ofReal_sub]
  have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  linear_combination (I * ((zwSignR n : ℂ) - (erfE (((n : ℝ) + 1 / 2 - a) * √(2 * Y)) : ℂ)) *
    (rexp (2 * π * Y * (((n : ℝ) + 1 / 2) ^ 2 / 2 - a * ((n : ℝ) + 1 / 2))) : ℂ)) * h1

/-- `|c_n(a)| ≤ e^{−2πY(ν − a)²}` when `ν − a` has the sign of `ν = n + 1/2`. -/
lemma abs_zwCuspC_le {a Y : ℝ} (hY : 0 < Y) {n : ℤ} (hp : 0 ≤ n → a < n + 1 / 2)
    (hn : n < 0 → (n : ℝ) + 1 / 2 < a) :
    |zwCuspC a Y n| ≤ rexp (-(2 * π * Y) * ((n : ℝ) + 1 / 2 - a) ^ 2) := by
  set x := ((n : ℝ) + 1 / 2 - a) * √(2 * Y) with hx
  have hs0 : 0 < √(2 * Y) := Real.sqrt_pos.2 (by linarith)
  have hsg : Real.sign x = zwSignR n := by
    unfold zwSignR
    split_ifs with h
    · exact Real.sign_of_pos (mul_pos (by linarith [hp h]) hs0)
    · exact Real.sign_of_neg (mul_neg_of_neg_of_pos (by linarith [hn (by omega)]) hs0)
  have h := abs_erfE_sub_sign_le x
  rw [hsg, abs_sub_comm] at h
  have hx2 : -π * x ^ 2 = -(2 * π * Y) * ((n : ℝ) + 1 / 2 - a) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [zwCuspC, ← hx]
  rwa [hx2] at h

/-- Under the sign condition, `|c_n(a)e^{2πY(ν²/2 − aν)}| ≤ e^{−2πY(ν²/2 − aν + a²)}`. -/
lemma abs_zwCuspRT_le {a Y : ℝ} (hY : 0 < Y) {n : ℤ} (hp : 0 ≤ n → a < n + 1 / 2)
    (hn : n < 0 → (n : ℝ) + 1 / 2 < a) :
    |zwCuspRT a Y n| ≤
      rexp (-(2 * π * Y) * (((n : ℝ) + 1 / 2) ^ 2 / 2 - a * ((n : ℝ) + 1 / 2) + a ^ 2)) := by
  rw [zwCuspRT, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (abs_zwCuspC_le hY hp hn) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply le_of_eq; congr 1; ring

/-- The terms `n ≠ 0` of `Σ_n c_n(a)e^{2πY(ν²/2 − aν)}`, for `−1/2 < a < 1`. -/
theorem zwCuspRT_tail {a Y : ℝ} (hY : 0 < Y) (ha0 : -1 / 2 < a) (ha1 : a < 1) :
    Summable (fun n : ℤ ↦ (zwCuspRT a Y n : ℂ)) ∧
      ‖∑' n : ℤ, (zwCuspRT a Y n : ℂ) - zwCuspRT a Y 0‖ ≤
        2 * (rexp (-(2 * π * Y) * (9 / 8 - 3 / 2 * a + a ^ 2)) +
          rexp (-(2 * π * Y) * (1 / 8 + a / 2 + a ^ 2))) / (1 - rexp (-(π * Y))) := by
  have hπ := Real.pi_pos
  set B := rexp (-(2 * π * Y) * (9 / 8 - 3 / 2 * a + a ^ 2)) +
    rexp (-(2 * π * Y) * (1 / 8 + a / 2 + a ^ 2))
  have hr0 : 0 ≤ rexp (-(π * Y)) := (Real.exp_pos _).le
  have hr1 : rexp (-(π * Y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hrk : ∀ k : ℕ, rexp (-(π * Y)) ^ k = rexp (-(π * Y) * k) := fun k ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  refine zw_zsum_le hr0 hr1 (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [norm_real, Real.norm_eq_abs]
    refine (abs_zwCuspRT_le hY (fun _ ↦ by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      (fun h ↦ by omega)).trans ?_
    rw [hrk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have := Nat.le_self_pow (n := 2) (by norm_num) k; exact_mod_cast this
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith [mul_nonneg (mul_nonneg hπ.le hY.le) hk0,
        mul_le_mul_of_nonneg_left hk2 (mul_nonneg hπ.le hY.le),
        mul_nonneg (mul_nonneg (mul_nonneg hπ.le hY.le) hk0) (by linarith : (0 : ℝ) ≤ 1 - a)]
  · rw [norm_real, Real.norm_eq_abs]
    refine (abs_zwCuspRT_le hY (fun h ↦ by omega)
      (fun _ ↦ by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])).trans ?_
    rw [hrk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le)
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have := Nat.le_self_pow (n := 2) (by norm_num) k; exact_mod_cast this
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith [mul_nonneg (mul_nonneg hπ.le hY.le) hk0,
        mul_le_mul_of_nonneg_left hk2 (mul_nonneg hπ.le hY.le),
        mul_nonneg (mul_nonneg (mul_nonneg hπ.le hY.le) hk0) (by linarith : (0 : ℝ) ≤ 1 / 2 + a)]

/-! ### `ϑ(1/2 − βiY; iY)` -/

/-- `ϑ(1/2 − βiY; iY) = −Σ_m e^{−2πY(ν²/2 − βν)}`, `ν = m + 1/2`. -/
theorem zwTheta_cusp_eq (Y β : ℝ) :
    zwTheta (1 / 2 - β * (I * Y)) (I * Y) =
      -∑' m : ℤ, (rexp (-(2 * π * Y) * (((m : ℝ) + 1 / 2) ^ 2 / 2 - β * ((m : ℝ) + 1 / 2))) :
        ℂ) := by
  rw [zwTheta, ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  have h : π * I * ((m : ℂ) + 1 / 2) ^ 2 * (I * Y) +
      2 * π * I * ((m : ℂ) + 1 / 2) * (1 / 2 - β * (I * Y) + 1 / 2) =
      ((-(2 * π * Y) * (((m : ℝ) + 1 / 2) ^ 2 / 2 - β * ((m : ℝ) + 1 / 2)) : ℝ) : ℂ) +
        (m * (2 * π * I) + π * I) := by
    push_cast
    linear_combination (π * (Y : ℂ) * ((m : ℂ) + 1 / 2) ^ 2 -
      2 * π * β * Y * ((m : ℂ) + 1 / 2)) * I_sq
  rw [h, Complex.exp_add, Complex.exp_add, ← zw_cexp_zpow, Complex.exp_two_pi_mul_I,
    exp_pi_mul_I, ofReal_exp]
  simp

lemma zw_theta_term_summable (Y β : ℝ) (hY : 0 < Y) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) :
    Summable fun m : ℤ ↦
      rexp (-(2 * π * Y) * (((m : ℝ) + 1 / 2) ^ 2 / 2 - β * ((m : ℝ) + 1 / 2))) := by
  have hπ := Real.pi_pos
  have hr0 : 0 ≤ rexp (-(π * Y)) := (Real.exp_pos _).le
  have hr1 : rexp (-(π * Y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hrk : ∀ k : ℕ, rexp (-(π * Y)) ^ k = rexp (-(π * Y) * k) := fun k ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  have hc := (zw_zsum_le (f := fun m : ℤ ↦ ((rexp (-(2 * π * Y) * (((m : ℝ) + 1 / 2) ^ 2 / 2 -
      β * ((m : ℝ) + 1 / 2))) : ℝ) : ℂ)) (B := rexp (π * Y)) hr0 hr1 (fun k ↦ ?_)
      (fun k ↦ ?_)).1
  · exact (Complex.summable_ofReal).1 hc
  all_goals
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hrk, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have := Nat.le_self_pow (n := 2) (by norm_num) k; exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith [mul_nonneg (mul_nonneg hπ.le hY.le) hk0,
      mul_le_mul_of_nonneg_left hk2 (mul_nonneg hπ.le hY.le),
      mul_nonneg (mul_nonneg hπ.le hY.le) hβ0,
      mul_nonneg (mul_nonneg (mul_nonneg hπ.le hY.le) hk0) hβ0,
      mul_nonneg (mul_nonneg (mul_nonneg hπ.le hY.le) hk0) (by linarith : (0 : ℝ) ≤ 1 / 2 - β)]

/-- At `β = 0`: `ϑ(1/2; iY) = −(2e^{−πY/4} + δ)`, `0 ≤ δ ≤ 2e^{−9πY/4}/(1 − e^{−2πY})`. -/
theorem zwTheta_cusp_zero {Y : ℝ} (hY : 0 < Y) : ∃ δ : ℝ, 0 ≤ δ ∧
    δ ≤ 2 * rexp (-(9 * π * Y / 4)) / (1 - rexp (-(2 * π * Y))) ∧
    zwTheta (1 / 2) (I * Y) = -((2 * rexp (-(π * Y / 4)) + δ : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  set g : ℤ → ℝ := fun m ↦ rexp (-(2 * π * Y) * (((m : ℝ) + 1 / 2) ^ 2 / 2 - 0 * ((m : ℝ) + 1 / 2)))
    with hg
  have hs := zw_theta_term_summable Y 0 hY le_rfl (by norm_num)
  have hpos : Summable fun n : ℕ ↦ g n := hs.comp_injective Nat.cast_injective
  have hneg : ∀ n : ℕ, g (-((n : ℤ) + 1)) = g n := fun n ↦ by
    simp only [hg]; push_cast; ring_nf
  have hneg' : Summable fun n : ℕ ↦ g (-((n : ℤ) + 1)) := by simp only [hneg]; exact hpos
  have htot : ∑' m : ℤ, g m = 2 * ∑' n : ℕ, g n := by
    rw [tsum_of_nat_of_neg_add_one hpos hneg']; simp only [hneg]; ring
  have hr0 : 0 ≤ rexp (-(2 * π * Y)) := (Real.exp_pos _).le
  have hr1 : rexp (-(2 * π * Y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hgs : HasSum (fun k : ℕ ↦ rexp (-(9 * π * Y / 4)) * rexp (-(2 * π * Y)) ^ k)
      (rexp (-(9 * π * Y / 4)) * (1 - rexp (-(2 * π * Y)))⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hb : ∀ k : ℕ, g ((k + 1 : ℕ) : ℤ) ≤ rexp (-(9 * π * Y / 4)) * rexp (-(2 * π * Y)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    simp only [hg]
    apply Real.exp_le_exp.2
    push_cast
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith [mul_nonneg (mul_nonneg hπ.le hY.le) (mul_nonneg hk0 hk0),
      mul_nonneg (mul_nonneg hπ.le hY.le) hk0]
  have hpos1 : Summable fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).2 hpos
  set δ := 2 * ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)
  have hδ0 : 0 ≤ δ := by positivity
  refine ⟨δ, hδ0, ?_, ?_⟩
  · have := hpos1.tsum_le_tsum hb hgs.summable
    rw [hgs.tsum_eq] at this
    rw [div_eq_mul_inv]; linarith
  · have hz : zwTheta (1 / 2) (I * Y) = zwTheta (1 / 2 - ((0 : ℝ) : ℂ) * (I * Y)) (I * Y) := by
      congr 1; push_cast; ring
    rw [hz, zwTheta_cusp_eq Y 0, ← ofReal_tsum]
    congr 2
    change ∑' m : ℤ, g m = _
    rw [htot, hpos.tsum_eq_zero_add]
    have : g ((0 : ℕ) : ℤ) = rexp (-(π * Y / 4)) := by
      simp only [hg]; congr 1; push_cast; ring
    rw [this]
    ring

/-- At `β = 1/2`: `ϑ(1/2 − iY/2; iY) = −G` with `G ≥ e^{πY/4}`. -/
theorem zwTheta_cusp_half {Y : ℝ} (hY : 0 < Y) : ∃ G : ℝ, rexp (π * Y / 4) ≤ G ∧
    zwTheta (1 / 2 - 1 / 2 * (I * Y)) (I * Y) = -(G : ℂ) := by
  have hs := zw_theta_term_summable Y (1 / 2) hY (by norm_num) le_rfl
  have hz : zwTheta (1 / 2 - 1 / 2 * (I * Y)) (I * Y) =
      zwTheta (1 / 2 - ((1 / 2 : ℝ) : ℂ) * (I * Y)) (I * Y) := by
    congr 1; push_cast; ring
  refine ⟨_, ?_, by rw [hz, zwTheta_cusp_eq Y (1 / 2), ofReal_tsum]⟩
  refine le_trans (le_of_eq ?_) (hs.le_tsum 0 fun j _ ↦ (Real.exp_pos _).le)
  congr 1; push_cast; ring

/-! ### `μ(−aiY, 1/2 − βiY; iY)` -/

/-- `s_n = e^{2πY(βn − (n²+n)/2)}/(1 − e^{2πY(a − n)})`. -/
def zwCuspS (a β Y : ℝ) (n : ℤ) : ℝ :=
  rexp (2 * π * Y * (β * n - ((n : ℝ) ^ 2 + n) / 2)) / (1 - rexp (2 * π * Y * (a - n)))

/-- `μ(−aiY, 1/2 − βiY; iY) = e^{πaY}/ϑ(1/2 − βiY; iY)·Σ_n s_n`. -/
theorem zwMu_cusp_eq (Y a β : ℝ) :
    zwMu (-(a : ℂ) * (I * Y)) (1 / 2 - β * (I * Y)) (I * Y) =
      (rexp (π * a * Y) : ℂ) / zwTheta (1 / 2 - β * (I * Y)) (I * Y) *
        ∑' n : ℤ, (zwCuspS a β Y n : ℂ) := by
  rw [zwMu]
  congr 1
  · congr 1
    rw [ofReal_exp]; congr 1; push_cast
    linear_combination (-(π * a * (Y : ℂ))) * I_sq
  · refine tsum_congr fun n ↦ ?_
    have hnum : cexp (π * I * ((n : ℂ) ^ 2 + n) * (I * Y) + 2 * π * I * n * (1 / 2 - β * (I * Y))) =
        (rexp (2 * π * Y * (β * n - ((n : ℝ) ^ 2 + n) / 2)) : ℂ) * cexp (π * I * n) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast
      linear_combination (π * (Y : ℂ) * ((n : ℂ) ^ 2 + n) - 2 * π * β * Y * n) * I_sq
    have hden : cexp (2 * π * I * n * (I * Y) + 2 * π * I * (-(a : ℂ) * (I * Y))) =
        (rexp (2 * π * Y * (a - n)) : ℂ) := by
      rw [ofReal_exp]; congr 1; push_cast
      linear_combination (2 * π * (Y : ℂ) * n - 2 * π * a * Y) * I_sq
    rw [hnum, hden, zwCuspS, ← zw_neg_one_zpow_eq_cexp, ofReal_div, ofReal_sub, ofReal_one]
    have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
    have key : ∀ x : ℂ, (-1 : ℂ) ^ n * (x * (-1) ^ n) = x := fun x ↦ by
      linear_combination x * h1
    rw [key]

lemma zw_exp_neg_two_le_half : rexp (-2) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp 2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- The terms `n ≠ 0` of `Σ_n s_n`, for `Y ≥ 1`, `0 < a ≤ 2/3`, `0 ≤ β ≤ 1/2`. -/
theorem zwCuspS_tail {a β Y : ℝ} (hY : 1 ≤ Y) (ha0 : 0 < a) (ha1 : a ≤ 2 / 3) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 2) :
    Summable (fun n : ℤ ↦ (zwCuspS a β Y n : ℂ)) ∧
      ‖∑' n : ℤ, (zwCuspS a β Y n : ℂ) - zwCuspS a β Y 0‖ ≤
        2 * (2 * rexp (-(2 * π * Y) * (1 - β)) + 2 * rexp (-(2 * π * Y) * (a + 1))) /
          (1 - rexp (-(π * Y))) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hY0 : 0 < Y := by linarith
  have hπY : 3 ≤ π * Y := by nlinarith
  have hr0 : 0 ≤ rexp (-(π * Y)) := (Real.exp_pos _).le
  have hr1 : rexp (-(π * Y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hrk : ∀ k : ℕ, rexp (-(π * Y)) ^ k = rexp (-(π * Y) * k) := fun k ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  refine zw_zsum_le hr0 hr1 (fun k ↦ ?_) (fun k ↦ ?_)
  · -- `n = k + 1`: the denominator is `≥ 1/2`
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hd : rexp (2 * π * Y * (a - ((k : ℤ) + 1 : ℤ))) ≤ 1 / 2 := by
      refine le_trans (Real.exp_le_exp.2 ?_) zw_exp_neg_two_le_half
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hπ.le hY0.le) hk0,
        mul_nonneg (mul_nonneg hπ.le hY0.le) (by linarith : (0 : ℝ) ≤ 2 / 3 - a)]
    have hd0 : 1 / 2 ≤ 1 - rexp (2 * π * Y * (a - ((k : ℤ) + 1 : ℤ))) := by linarith
    rw [norm_real, Real.norm_eq_abs, zwCuspS, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd0 (by positivity))
    rw [hrk]
    have : rexp (2 * π * Y * (β * (((k : ℤ) + 1 : ℤ) : ℝ) - (((((k : ℤ) + 1 : ℤ) : ℝ)) ^ 2 +
        (((k : ℤ) + 1 : ℤ) : ℝ)) / 2)) ≤ rexp (-(2 * π * Y) * (1 - β)) * rexp (-(π * Y) * k) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; push_cast
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have := Nat.le_self_pow (n := 2) (by norm_num) k; exact_mod_cast this
      nlinarith [mul_nonneg (mul_nonneg hπ.le hY0.le) hk0,
        mul_le_mul_of_nonneg_left hk2 (mul_nonneg hπ.le hY0.le),
        mul_nonneg (mul_nonneg (mul_nonneg hπ.le hY0.le) hk0) (by linarith : (0 : ℝ) ≤ 1 / 2 - β)]
    nlinarith [Real.exp_pos (-(2 * π * Y) * (a + 1)), Real.exp_pos (-(π * Y) * k)]
  · -- `n = −(k + 1)`: the denominator is `≤ −e^{2πY(a+k+1)}/2`
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    set X := rexp (2 * π * Y * (a - ((-((k : ℤ) + 1) : ℤ) : ℝ))) with hX
    have hX2 : 2 ≤ X := by
      have h1 := Real.add_one_le_exp (2 * π * Y * (a - ((-((k : ℤ) + 1) : ℤ) : ℝ)))
      have : 1 ≤ 2 * π * Y * (a - ((-((k : ℤ) + 1) : ℤ) : ℝ)) := by
        push_cast
        nlinarith [mul_nonneg (mul_nonneg hπ.le hY0.le) hk0,
          mul_nonneg (mul_nonneg hπ.le hY0.le) ha0.le]
      linarith
    rw [norm_real, Real.norm_eq_abs, zwCuspS, ← hX, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_neg (by linarith), div_le_iff₀ (by linarith)]
    have hXe : X = rexp (2 * π * Y * (a + k + 1)) := by rw [hX]; congr 1; push_cast; ring
    rw [hrk]
    have key : rexp (2 * π * Y * (β * (((-((k : ℤ) + 1)) : ℤ) : ℝ) -
        ((((-((k : ℤ) + 1)) : ℤ) : ℝ) ^ 2 + (((-((k : ℤ) + 1)) : ℤ) : ℝ)) / 2)) ≤
        rexp (-(2 * π * Y) * (a + 1)) * rexp (-(π * Y) * k) * X := by
      rw [hXe, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have := Nat.le_self_pow (n := 2) (by norm_num) k; exact_mod_cast this
      nlinarith [mul_nonneg (mul_nonneg hπ.le hY0.le) hk0,
        mul_le_mul_of_nonneg_left hk2 (mul_nonneg hπ.le hY0.le),
        mul_nonneg (mul_nonneg hπ.le hY0.le) hβ0,
        mul_nonneg (mul_nonneg (mul_nonneg hπ.le hY0.le) hk0) hβ0]
    set R1 := rexp (-(2 * π * Y) * (1 - β))
    set R2 := rexp (-(2 * π * Y) * (a + 1))
    set Rk := rexp (-(π * Y) * k)
    have h0 : 0 ≤ R2 * Rk := by positivity
    have h3 : R2 * Rk * X ≤ R2 * Rk * (2 * (X - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h4 : 0 ≤ R1 * Rk * (X - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith

end QSeries.AppellLerch
