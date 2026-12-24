module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# v189: Lemma P188, Laplace's method with a complex parameter

For `Ψ, a` analytic at `0` with `Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −β`, and `τ` in a set `T` on which
`Re(Ψ(v)/τ) ≤ −κv²/|τ|` for real `|v| ≤ δ`:
`∫_{−δ}^{δ} A(v, τ)e^{Ψ(v)/τ} dv = (2πτ/β)^{1/2}(a(0) + O(|τ|))` when `|A − a| ≤ K|τ|`.

The proof bounds, for every real `v`, the difference between the integrand (extended by `0`
outside `[−δ, δ]`) and `e^{−βv²/(2τ)}(a(0) + a′(0)v + a(0)γv³/τ)` by
`C|τ|e^{−κv²/(8|τ|)}`; the odd part of the second function integrates to `0`, its even part
is the complex Gaussian integral of Mathlib, and the bound integrates to `O(|τ|^{3/2})`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V189

/-- Taylor's formula with a uniform remainder for an analytic function at `0`. -/
lemma taylor_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    ∃ ρ > 0, ∃ M, ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖f z - ∑ k ∈ Finset.range n, iteratedDeriv k f 0 / k.factorial * z ^ k‖ ≤ M * ‖z‖ ^ n := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n
  obtain ⟨M, hM⟩ := h.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hM
  refine ⟨ε / 2, by positivity, M, fun z hz ↦ ?_⟩
  have := hball (y := z) (by rw [dist_zero_right]; linarith)
  simp only [zero_add, norm_pow, norm_norm] at this
  convert this using 3
  simp [FormalMultilinearSeries.partialSum,
    mul_comm]

/-- `x^k ≤ k!·(1/c)^k·e^{cx}` for `x ≥ 0`, `c > 0`. -/
lemma pow_le_exp_mul {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ k.factorial * (1 / c) ^ k * Real.exp (c * x) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le hx) k
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ hk, mul_pow] at h
  have : x ^ k = (1 / c) ^ k * c ^ k * x ^ k := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  rw [this]
  have h1 : 0 ≤ (1 / c) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h1]


/-- `‖e^w − 1 − w‖ ≤ ‖w‖²e^{‖w‖}`. -/
lemma norm_exp_sub_one_sub_le (w : ℂ) : ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  simpa [Finset.sum_range_succ, sub_sub] using h

/-- The pointwise estimate near `0` in Laplace's method. -/
lemma near_bound {Ψv av Av β γ a0 a1 τ : ℂ} {v κ MΨ Ma2 Ba K : ℝ} (hτ : τ ≠ 0)
    (hΨ : ‖Ψv - (-β / 2 * v ^ 2 + γ * v ^ 3)‖ ≤ MΨ * v ^ 4)
    (ha : ‖av - a0 - a1 * v‖ ≤ Ma2 * v ^ 2) (hBa : ‖av‖ ≤ Ba) (hA : ‖Av - av‖ ≤ K * ‖τ‖)
    (hre : (Ψv / τ).re ≤ -κ * v ^ 2 / ‖τ‖) (hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re)
    (hκ : 0 < κ) (hMΨ : 0 ≤ MΨ) (hMa2 : 0 ≤ Ma2) (hK : 0 ≤ K) (hv1 : |v| ≤ 1)
    (hsm : (‖γ‖ + MΨ) * |v| ≤ κ / 4) :
    ‖Av * cexp (Ψv / τ) - cexp (-(β / (2 * τ)) * v ^ 2) * (a0 + a1 * v + a0 * (γ * v ^ 3 / τ))‖
      ≤ ‖τ‖ * (K + Ma2 * (v ^ 2 / ‖τ‖) + (Ba * MΨ + (‖a1‖ + Ma2) * ‖γ‖) * (v ^ 2 / ‖τ‖) ^ 2
        + Ba * (‖γ‖ + MΨ) ^ 2 * (v ^ 2 / ‖τ‖) ^ 3) * Real.exp (-(κ / 4) * (v ^ 2 / ‖τ‖)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set t := ‖τ‖ with htdef
  set x := v ^ 2 / t with hx
  have hx0 : 0 ≤ x := by positivity
  have hv2 : v ^ 2 = t * x := by rw [hx]; field_simp
  have hBa0 : 0 ≤ Ba := (norm_nonneg _).trans hBa
  have hav0 : 0 ≤ ‖γ‖ + MΨ := by positivity
  set E := cexp (-(β / (2 * τ)) * v ^ 2) with hEdef
  have hE : ‖E‖ ≤ Real.exp (-(κ / 2) * x) := by
    rw [hEdef, Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(β / (2 * τ)) * (v : ℂ) ^ 2).re = -(β / (2 * τ)).re * v ^ 2 := by
      rw [show (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
        Complex.neg_re]
    rw [this, hv2]
    have h1 : κ / 2 = κ / (2 * t) * t := by field_simp
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ t * x)]
  set R := Ψv - (-β / 2 * v ^ 2 + γ * v ^ 3) with hR
  set z := γ * (v : ℂ) ^ 3 / τ with hz
  set w := z + R / τ with hw
  have hkey : Ψv / τ = -(β / (2 * τ)) * v ^ 2 + w := by
    rw [hw, hz, hR]; field_simp; ring
  have hv3 : |v| ^ 3 = |v| * (t * x) := by rw [← hv2, ← sq_abs]; ring
  have hv4 : v ^ 4 ≤ |v| ^ 3 := by
    have h1 : v ^ 2 ≤ |v| := by rw [← sq_abs]; nlinarith [abs_nonneg v]
    have h2 : |v| ^ 3 = |v| * v ^ 2 := by rw [← sq_abs]; ring
    rw [h2, show v ^ 4 = v ^ 2 * v ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hzn : ‖z‖ = ‖γ‖ * |v| ^ 3 / t := by
    rw [hz, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hRn : ‖R / τ‖ ≤ MΨ * |v| ^ 3 / t := by
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hΨ.trans (mul_le_mul_of_nonneg_left hv4 hMΨ)) ht.le
  have hwn : ‖w‖ ≤ (‖γ‖ + MΨ) * |v| * x := by
    calc ‖w‖ ≤ ‖z‖ + ‖R / τ‖ := norm_add_le _ _
      _ ≤ ‖γ‖ * |v| ^ 3 / t + MΨ * |v| ^ 3 / t := by rw [hzn]; gcongr
      _ = (‖γ‖ + MΨ) * |v| * x := by rw [hv3]; field_simp
  have hwκ : ‖w‖ ≤ κ / 4 * x := hwn.trans (by gcongr)
  have hw2 : ‖w‖ ^ 2 ≤ (‖γ‖ + MΨ) ^ 2 * (t * x ^ 3) := by
    calc ‖w‖ ^ 2 ≤ ((‖γ‖ + MΨ) * |v| * x) ^ 2 := by gcongr
      _ = (‖γ‖ + MΨ) ^ 2 * (t * x ^ 3) := by
        rw [mul_pow, mul_pow, sq_abs, hv2]; ring
  have hΨe : ‖cexp (Ψv / τ)‖ ≤ Real.exp (-κ * x) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    rw [hx, mul_div_assoc'] ; exact hre
  have ha0 : ‖av - a0‖ ≤ (‖a1‖ + Ma2) * |v| := by
    have h1 : v ^ 2 ≤ |v| := by rw [← sq_abs]; nlinarith [abs_nonneg v]
    calc ‖av - a0‖ = ‖(av - a0 - a1 * v) + a1 * v‖ := by ring_nf
      _ ≤ Ma2 * v ^ 2 + ‖a1‖ * |v| := by
        refine (norm_add_le _ _).trans (add_le_add ha ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖a1‖ + Ma2) * |v| := by nlinarith
  have hid : Av * cexp (Ψv / τ) - E * (a0 + a1 * v + a0 * z) = (Av - av) * cexp (Ψv / τ) +
      E * (av * (cexp w - 1 - w) + av * (R / τ) + (av - a0) * z + (av - a0 - a1 * v)) := by
    rw [hkey, Complex.exp_add, hw]; ring
  have hκx : 0 ≤ κ * x := mul_nonneg hκ.le hx0
  have e1 : Real.exp (-κ * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(κ / 2) * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-(κ / 2) * x) * Real.exp ‖w‖ ≤ Real.exp (-(κ / 4) * x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set e4 := Real.exp (-(κ / 4) * x)
  have hE0 : 0 ≤ Real.exp (-(κ / 2) * x) := (Real.exp_pos _).le
  calc _ = ‖(Av - av) * cexp (Ψv / τ) +
      E * (av * (cexp w - 1 - w) + av * (R / τ) + (av - a0) * z + (av - a0 - a1 * v))‖ := by
        rw [← hid]
    _ ≤ ‖Av - av‖ * ‖cexp (Ψv / τ)‖ + ‖E‖ * (‖av‖ * ‖cexp w - 1 - w‖ + ‖av‖ * ‖R / τ‖
        + ‖av - a0‖ * ‖z‖ + ‖av - a0 - a1 * v‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) le_rfl) <;> rw [norm_mul]
    _ ≤ K * t * Real.exp (-κ * x) + Real.exp (-(κ / 2) * x) *
        (Ba * ((‖γ‖ + MΨ) ^ 2 * (t * x ^ 3) * Real.exp ‖w‖) + Ba * (MΨ * (t * x ^ 2))
        + (‖a1‖ + Ma2) * |v| * (‖γ‖ * |v| ^ 3 / t) + Ma2 * v ^ 2) := by
      gcongr
      · exact (norm_exp_sub_one_sub_le w).trans (by gcongr)
      · rw [norm_div]
        refine div_le_of_le_mul₀ ht.le (by positivity) (hΨ.trans_eq ?_)
        rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2]; ring
      · exact hzn.le
    _ = K * t * Real.exp (-κ * x) + Ba * (‖γ‖ + MΨ) ^ 2 * (t * x ^ 3) *
        (Real.exp (-(κ / 2) * x) * Real.exp ‖w‖) + Real.exp (-(κ / 2) * x) *
        (t * x ^ 2 * (Ba * MΨ + (‖a1‖ + Ma2) * ‖γ‖) + Ma2 * (t * x)) := by
      have h4 : |v| * |v| ^ 3 = (t * x) ^ 2 := by
        have : |v| ^ 2 = t * x := by rw [sq_abs]; exact hv2
        rw [← this]; ring
      have h5 : (‖a1‖ + Ma2) * |v| * (‖γ‖ * |v| ^ 3 / t) = (‖a1‖ + Ma2) * ‖γ‖ * (t * x ^ 2) := by
        rw [show (‖a1‖ + Ma2) * |v| * (‖γ‖ * |v| ^ 3 / t)
          = (‖a1‖ + Ma2) * ‖γ‖ * (|v| * |v| ^ 3) / t by ring, h4]
        field_simp
      rw [h5, hv2]; ring
    _ ≤ K * t * e4 + Ba * (‖γ‖ + MΨ) ^ 2 * (t * x ^ 3) * e4 +
        e4 * (t * x ^ 2 * (Ba * MΨ + (‖a1‖ + Ma2) * ‖γ‖) + Ma2 * (t * x)) := by
      gcongr
    _ = _ := by ring


lemma norm_gauss_le {β τ : ℂ} {v κ : ℝ} (hτ : τ ≠ 0) (hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re) :
    ‖cexp (-(β / (2 * τ)) * v ^ 2)‖ ≤ Real.exp (-(κ / 2) * (v ^ 2 / ‖τ‖)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : (-(β / (2 * τ)) * (v : ℂ) ^ 2).re = -(β / (2 * τ)).re * v ^ 2 := by
    rw [show (v : ℂ) ^ 2 = ((v ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal,
      Complex.neg_re]
  rw [this, show -(κ / 2) * (v ^ 2 / ‖τ‖) = -(κ / (2 * ‖τ‖)) * v ^ 2 by field_simp]
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

/-- The pointwise estimate away from `0` in Laplace's method. -/
lemma far_bound {Fv β γ a0 a1 τ : ℂ} {v κ ρ B : ℝ} (hτ : τ ≠ 0) (hρ : 0 < ρ)
    (hv : ρ ≤ |v|) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hF : ‖Fv‖ ≤ B * Real.exp (-κ * (v ^ 2 / ‖τ‖)))
    (hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re) :
    ‖Fv - cexp (-(β / (2 * τ)) * v ^ 2) * (a0 + a1 * v + a0 * (γ * v ^ 3 / τ))‖
      ≤ ‖τ‖ * (((B + ‖a0‖) / ρ ^ 2 + ‖a1‖ / ρ) * (v ^ 2 / ‖τ‖)
        + ‖a0‖ * ‖γ‖ / ρ * (v ^ 2 / ‖τ‖) ^ 2) * Real.exp (-(κ / 4) * (v ^ 2 / ‖τ‖)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hE := norm_gauss_le (v := v) hτ hb
  set t := ‖τ‖ with htdef
  set x := v ^ 2 / t with hx
  have hx0 : 0 ≤ x := by positivity
  have hv2 : v ^ 2 = t * x := by rw [hx]; field_simp
  have hκx : 0 ≤ κ * x := mul_nonneg hκ.le hx0
  have e1 : Real.exp (-κ * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(κ / 2) * x) ≤ Real.exp (-(κ / 4) * x) := Real.exp_le_exp.2 (by linarith)
  set e4 := Real.exp (-(κ / 4) * x)
  have he4 : 0 ≤ e4 := (Real.exp_pos _).le
  have hav : |v| ^ 2 = t * x := by rw [sq_abs]; exact hv2
  have i0 : 1 ≤ t * x / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul, ← hav]; gcongr
  have i1 : |v| ≤ t * x / ρ := by
    rw [le_div_iff₀ hρ, ← hav, sq]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg v)
  have i3 : |v| ^ 3 / t ≤ t * x ^ 2 / ρ := by
    rw [div_le_div_iff₀ ht hρ]
    have : |v| ^ 3 * ρ ≤ |v| ^ 4 := by
      rw [show |v| ^ 4 = |v| ^ 3 * |v| by ring]; gcongr
    calc |v| ^ 3 * ρ ≤ |v| ^ 4 := this
      _ = t * x ^ 2 * t := by rw [show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, hav]; ring
  have hG : ‖a0 + a1 * v + a0 * (γ * v ^ 3 / τ)‖ ≤
      ‖a0‖ + ‖a1‖ * |v| + ‖a0‖ * ‖γ‖ * (|v| ^ 3 / t) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← htdef]
      ring_nf; rfl
  calc _ ≤ ‖Fv‖ + ‖cexp (-(β / (2 * τ)) * v ^ 2)‖ * ‖a0 + a1 * v + a0 * (γ * v ^ 3 / τ)‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ B * e4 + e4 * (‖a0‖ + ‖a1‖ * |v| + ‖a0‖ * ‖γ‖ * (|v| ^ 3 / t)) := by
        gcongr
        · exact hF.trans (by gcongr)
        · exact hE.trans e2
    _ = e4 * ((B + ‖a0‖) * 1 + ‖a1‖ * |v| + ‖a0‖ * ‖γ‖ * (|v| ^ 3 / t)) := by ring
    _ ≤ e4 * ((B + ‖a0‖) * (t * x / ρ ^ 2) + ‖a1‖ * (t * x / ρ)
        + ‖a0‖ * ‖γ‖ * (t * x ^ 2 / ρ)) := by gcongr
    _ = _ := by ring


lemma pow_mul_exp_le {κ x : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-(κ / 4) * x) ≤ k.factorial * (8 / κ) ^ k * Real.exp (-(κ / 8) * x) := by
  have h := pow_le_exp_mul (c := κ / 8) (by positivity) hx k
  rw [show 1 / (κ / 8) = 8 / κ by field_simp] at h
  calc x ^ k * Real.exp (-(κ / 4) * x)
      ≤ k.factorial * (8 / κ) ^ k * Real.exp (κ / 8 * x) * Real.exp (-(κ / 4) * x) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma poly_exp_le {κ x c0 c1 c2 c3 : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (h0 : 0 ≤ c0) (h1 : 0 ≤ c1)
    (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) * Real.exp (-(κ / 4) * x) ≤
      (c0 + c1 * (8 / κ) + c2 * (2 * (8 / κ) ^ 2) + c3 * (6 * (8 / κ) ^ 3))
        * Real.exp (-(κ / 8) * x) := by
  have e0 := pow_mul_exp_le hκ hx 0
  have e1 := pow_mul_exp_le hκ hx 1
  have e2 := pow_mul_exp_le hκ hx 2
  have e3 := pow_mul_exp_le hκ hx 3
  simp only [pow_zero, one_mul, Nat.factorial, Nat.cast_one, pow_one, Nat.succ_eq_add_one,
    zero_add, Nat.cast_mul, mul_one] at e0 e1 e2 e3
  nlinarith [mul_le_mul_of_nonneg_left e0 h0, mul_le_mul_of_nonneg_left e1 h1,
    mul_le_mul_of_nonneg_left e2 h2, mul_le_mul_of_nonneg_left e3 h3]

/-- From the hypothesis at one point `v ≠ 0` near `0`: `Re(β/(2τ)) ≥ κ/(2|τ|)`. -/
lemma re_b_ge {Ψv β γ τ : ℂ} {v κ MΨ : ℝ} (hτ : τ ≠ 0) (hv0 : v ≠ 0) (hv1 : |v| ≤ 1)
    (hΨ : ‖Ψv - (-β / 2 * v ^ 2 + γ * v ^ 3)‖ ≤ MΨ * v ^ 4)
    (hre : (Ψv / τ).re ≤ -κ * v ^ 2 / ‖τ‖) (hsm : (‖γ‖ + MΨ) * |v| ≤ κ / 4) :
    κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set R := Ψv - (-β / 2 * v ^ 2 + γ * v ^ 3)
  have hsplit : Ψv / τ = -(β / (2 * τ)) * ((v ^ 2 : ℝ) : ℂ) + (γ * v ^ 3 + R) / τ := by
    simp only [R]; push_cast; field_simp; ring
  have hre2 : (Ψv / τ).re = -(β / (2 * τ)).re * v ^ 2 + ((γ * v ^ 3 + R) / τ).re := by
    rw [hsplit, Complex.add_re, Complex.re_mul_ofReal, Complex.neg_re]
  have hv2 : 0 < v ^ 2 := by positivity
  have hv4 : v ^ 4 ≤ |v| ^ 3 := by
    have h1 : v ^ 2 ≤ |v| := by rw [← sq_abs]; nlinarith [abs_nonneg v]
    have h2 : |v| ^ 3 = |v| * v ^ 2 := by rw [← sq_abs]; ring
    rw [h2, show v ^ 4 = v ^ 2 * v ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hbd : |((γ * v ^ 3 + R) / τ).re| ≤ κ / 4 * v ^ 2 / ‖τ‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ ht.le
    have hMΨ : 0 ≤ MΨ * v ^ 4 := (norm_nonneg _).trans hΨ
    calc ‖γ * v ^ 3 + R‖ ≤ ‖γ‖ * |v| ^ 3 + MΨ * v ^ 4 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ hΨ)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖γ‖ * |v| ^ 3 + MΨ * |v| ^ 3 := by
          rcases le_or_gt 0 MΨ with h | h
          · gcongr
          · nlinarith [pow_pos (abs_pos.2 hv0) 3, pow_pos hv2 2]
      _ = (‖γ‖ + MΨ) * |v| * v ^ 2 := by rw [← sq_abs]; ring
      _ ≤ κ / 4 * v ^ 2 := by gcongr
  have h3 := (abs_le.1 hbd).1
  have key : -(β / (2 * τ)).re * v ^ 2 ≤ -κ * v ^ 2 / ‖τ‖ + κ / 4 * v ^ 2 / ‖τ‖ := by
    linarith
  have : (κ / (2 * ‖τ‖)) * v ^ 2 ≤ (β / (2 * τ)).re * v ^ 2 := by
    have e : -κ * v ^ 2 / ‖τ‖ + κ / 4 * v ^ 2 / ‖τ‖ = -(3 / 2) * (κ / (2 * ‖τ‖)) * v ^ 2 := by
      field_simp; ring
    have hκ0 : 0 ≤ κ / (2 * ‖τ‖) * v ^ 2 := by
      have := le_trans (abs_nonneg _) hbd
      have : 0 ≤ κ := by
        by_contra hk; push Not at hk
        have : κ / 4 * v ^ 2 / ‖τ‖ < 0 := div_neg_of_neg_of_pos (by nlinarith) ht
        linarith
      positivity
    nlinarith
  exact le_of_mul_le_mul_right this hv2


/-- Laplace's method with a complex parameter: the estimate behind Lemma P188. -/
theorem laplace_bound {Ψ a : ℂ → ℂ} {A : ℝ → ℂ → ℂ} {β : ℂ} {δ κ K : ℝ} {T : Set ℂ}
    (hδ : 0 < δ) (hκ : 0 < κ)
    (hΨc : ContinuousOn (fun v : ℝ ↦ Ψ v) (Icc (-δ) δ))
    (hac : ContinuousOn (fun v : ℝ ↦ a v) (Icc (-δ) δ))
    (hΨ : AnalyticAt ℂ Ψ 0) (ha : AnalyticAt ℂ a 0)
    (hΨ0 : Ψ 0 = 0) (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β)
    (hT0 : ∀ τ ∈ T, τ ≠ 0)
    (hT : ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ → (Ψ v / τ).re ≤ -κ * v ^ 2 / ‖τ‖)
    (hAc : ∀ τ ∈ T, ContinuousOn (fun v : ℝ ↦ A v τ) (Icc (-δ) δ))
    (hAK : ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ → ‖A v τ - a v‖ ≤ K * ‖τ‖) :
    ∃ C, ∀ τ ∈ T, ‖τ‖ ≤ 1 → κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re ∧
      ‖(∫ v in -δ..δ, A v τ * cexp (Ψ v / τ)) - (2 * π * τ / β) ^ (1 / 2 : ℂ) * a 0‖
        ≤ C * (‖τ‖ * √‖τ‖) := by
  obtain ⟨ρΨ, hρΨ, MΨ', hMΨ'⟩ := taylor_bound hΨ 4
  obtain ⟨ρa, hρa, Ma', hMa'⟩ := taylor_bound ha 2
  obtain ⟨Ba', hBa'⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  set γ := iteratedDeriv 3 Ψ 0 / 6 with hγ
  set a1 := deriv a 0 with ha1
  set a0 := a 0 with ha0
  set MΨ := max MΨ' 0
  set Ma2 := max Ma' 0
  set Ba := max Ba' 0
  set K' := max K 0
  have hMΨ : 0 ≤ MΨ := le_max_right _ _
  have hMa2 : 0 ≤ Ma2 := le_max_right _ _
  have hBa : 0 ≤ Ba := le_max_right _ _
  have hK' : 0 ≤ K' := le_max_right _ _
  have hΨt : ∀ v : ℝ, |v| ≤ ρΨ → ‖Ψ v - (-β / 2 * v ^ 2 + γ * v ^ 3)‖ ≤ MΨ * v ^ 4 := by
    intro v hv
    have h := hMΨ' v (by rwa [Complex.norm_real, Real.norm_eq_abs])
    have h2 : iteratedDeriv 2 Ψ 0 = -β := by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hΨ2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
      iteratedDeriv_one, h2, hΨ0, hΨ1] at h
    rw [Complex.norm_real, Real.norm_eq_abs, pow_abs, abs_of_nonneg (by positivity)] at h
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
    congr 1
    simp [Nat.factorial, hγ]
  have hat : ∀ v : ℝ, |v| ≤ ρa → ‖a v - a0 - a1 * v‖ ≤ Ma2 * v ^ 2 := by
    intro v hv
    have h := hMa' v (by rwa [Complex.norm_real, Real.norm_eq_abs])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
      iteratedDeriv_one] at h
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
    congr 1
    simp [ha0, ha1]
    ring
  set ρ := min (min ρΨ ρa) (min δ (min 1 (κ / (4 * (‖γ‖ + MΨ) + 1)))) with hρdef
  have hg0 : 0 ≤ ‖γ‖ + MΨ := by positivity
  have hρ : 0 < ρ := by positivity
  have hρΨ' : ρ ≤ ρΨ := (min_le_left _ _).trans (min_le_left _ _)
  have hρa' : ρ ≤ ρa := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρκ : (‖γ‖ + MΨ) * ρ ≤ κ / 4 := by
    have h : ρ ≤ κ / (4 * (‖γ‖ + MΨ) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc (‖γ‖ + MΨ) * ρ ≤ (‖γ‖ + MΨ) * (κ / (4 * (‖γ‖ + MΨ) + 1)) := by gcongr
      _ ≤ κ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set c0 := K'
  set c1 := Ma2 + (Ba + K' + ‖a0‖) / ρ ^ 2 + ‖a1‖ / ρ
  set c2 := Ba * MΨ + (‖a1‖ + Ma2) * ‖γ‖ + ‖a0‖ * ‖γ‖ / ρ
  set c3 := Ba * (‖γ‖ + MΨ) ^ 2
  set C0 := c0 + c1 * (8 / κ) + c2 * (2 * (8 / κ) ^ 2) + c3 * (6 * (8 / κ) ^ 3)
  refine ⟨C0 * √(8 * Real.pi / κ), fun τ hτ ht1 ↦ ?_⟩
  have hτ0 := hT0 τ hτ
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hb : κ / (2 * ‖τ‖) ≤ (β / (2 * τ)).re :=
    re_b_ge hτ0 hρ.ne' ((abs_of_pos hρ).le.trans hρ1)
      (hΨt ρ ((abs_of_pos hρ).le.trans hρΨ')) (hT τ hτ ρ ((abs_of_pos hρ).le.trans hρδ))
      (by rw [abs_of_pos hρ]; exact hρκ)
  refine ⟨hb, ?_⟩
  set t := ‖τ‖ with htdef
  set F : ℝ → ℂ := fun v ↦ A v τ * cexp (Ψ v / τ) with hF
  set Ft := (Icc (-δ) δ).indicator F with hFt
  set G : ℝ → ℂ := fun v ↦ cexp (-(β / (2 * τ)) * v ^ 2) * (a0 + a1 * v + a0 * (γ * v ^ 3 / τ))
    with hG
  have hAa : ∀ v : ℝ, |v| ≤ δ → ‖A v τ - a v‖ ≤ K' * t := fun v hv ↦
    (hAK τ hτ v hv).trans (by gcongr; exact le_max_left _ _)
  have hpt : ∀ v : ℝ, ‖Ft v - G v‖ ≤ t * C0 * Real.exp (-(κ / (8 * t)) * v ^ 2) := by
    intro v
    set x := v ^ 2 / t with hx
    have hx0 : 0 ≤ x := by positivity
    have hc1 : 0 ≤ c1 := by positivity
    have hc2 : 0 ≤ c2 := by positivity
    have hc3 : 0 ≤ c3 := by positivity
    have hP : ‖Ft v - G v‖ ≤ t * (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3)
        * Real.exp (-(κ / 4) * x) := by
      rcases le_or_gt |v| ρ with hv | hv
      · have hvδ : v ∈ Icc (-δ) δ := abs_le.1 (hv.trans hρδ)
        rw [hFt, indicator_of_mem hvδ]
        refine (near_bound hτ0 (hΨt v (hv.trans hρΨ')) (hat v (hv.trans hρa'))
          ((hBa' v hvδ).trans (le_max_left Ba' 0)) (hAa v (abs_le.2 hvδ))
          (hT τ hτ v (abs_le.2 hvδ)) hb hκ hMΨ hMa2 hK' (hv.trans hρ1)
          ((mul_le_mul_of_nonneg_left hv hg0).trans hρκ)).trans ?_
        have h1 : Ma2 ≤ c1 := by
          have : 0 ≤ (Ba + K' + ‖a0‖) / ρ ^ 2 + ‖a1‖ / ρ := by positivity
          simp only [c1]; linarith
        have h2 : Ba * MΨ + (‖a1‖ + Ma2) * ‖γ‖ ≤ c2 := by
          have : 0 ≤ ‖a0‖ * ‖γ‖ / ρ := by positivity
          simp only [c2]; linarith
        gcongr
      · have hFv : ‖Ft v‖ ≤ (Ba + K') * Real.exp (-κ * x) := by
          by_cases hvδ : v ∈ Icc (-δ) δ
          · rw [hFt, indicator_of_mem hvδ, hF, norm_mul]
            have hA : ‖A v τ‖ ≤ Ba + K' := by
              calc ‖A v τ‖ ≤ ‖a v‖ + ‖A v τ - a v‖ := norm_le_insert' _ _
                _ ≤ Ba + K' * 1 := add_le_add ((hBa' v hvδ).trans (le_max_left Ba' 0))
                    ((hAa v (abs_le.2 hvδ)).trans (by gcongr))
                _ = Ba + K' := by ring
            have hE : ‖cexp (Ψ v / τ)‖ ≤ Real.exp (-κ * x) := by
              rw [Complex.norm_exp]; apply Real.exp_le_exp.2
              rw [hx, mul_div_assoc']; exact hT τ hτ v (abs_le.2 hvδ)
            gcongr
          · rw [hFt, indicator_of_notMem hvδ, norm_zero]; positivity
        refine (far_bound hτ0 hρ hv.le hκ (by positivity) hFv hb).trans ?_
        have hPP : ((Ba + K' + ‖a0‖) / ρ ^ 2 + ‖a1‖ / ρ) * x + ‖a0‖ * ‖γ‖ / ρ * x ^ 2 ≤
            c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
          have e1 : ((Ba + K' + ‖a0‖) / ρ ^ 2 + ‖a1‖ / ρ) * x ≤ c1 * x := by
            gcongr; simp only [c1]; linarith
          have e2 : ‖a0‖ * ‖γ‖ / ρ * x ^ 2 ≤ c2 * x ^ 2 := by
            gcongr; simp only [c2]; nlinarith [mul_nonneg hBa hMΨ,
              mul_nonneg (add_nonneg (norm_nonneg a1) hMa2) (norm_nonneg γ)]
          have e3 : 0 ≤ c3 * x ^ 3 := by positivity
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP ht.le)
          (Real.exp_pos _).le
    refine (hP.trans_eq (mul_assoc _ _ _)).trans ?_
    rw [mul_assoc t C0]
    refine mul_le_mul_of_nonneg_left ((poly_exp_le hκ hx0 hK' hc1 hc2 hc3).trans_eq ?_) ht.le
    congr 2
    rw [hx]; field_simp
  have hβ : β ≠ 0 := by
    rintro rfl
    have : 0 < κ / (2 * t) := by positivity
    simp only [zero_div, Complex.zero_re] at hb; linarith
  have hbre : 0 < (β / (2 * τ)).re := lt_of_lt_of_le (by positivity) hb
  have hFi : IntegrableOn F (Icc (-δ) δ) :=
    ((hAc τ hτ).mul ((hΨc.div_const τ).cexp)).integrableOn_Icc
  have hFti : Integrable Ft := hFi.integrable_indicator measurableSet_Icc
  have hgi : Integrable (fun v : ℝ ↦ t * C0 * Real.exp (-(κ / (8 * t)) * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hGc : Continuous G := by simp only [hG]; fun_prop
  have hDi : Integrable (fun v ↦ Ft v - G v) :=
    hgi.mono' (hFti.aestronglyMeasurable.sub hGc.aestronglyMeasurable) (ae_of_all _ hpt)
  have hGi : Integrable G := (hFti.sub hDi).congr (ae_of_all _ fun v ↦ by simp)
  set b := β / (2 * τ) with hbdef
  have hei : Integrable (fun v : ℝ ↦ cexp (-b * v ^ 2)) := integrable_cexp_neg_mul_sq hbre
  set O : ℝ → ℂ := fun v ↦ G v - a0 * cexp (-b * v ^ 2) with hO
  have hOi : Integrable O := hGi.sub (hei.const_mul a0)
  have hOodd : ∀ v, O (-v) = -O v := by intro v; simp only [hO, hG]; push_cast; ring_nf
  have hO0 : ∫ v, O v = 0 := by
    have h := integral_neg_eq_self O volume
    simp only [hOodd, integral_neg] at h
    linear_combination (-1 / 2 : ℂ) * h
  have hGint : ∫ v, G v = a0 * (π / b) ^ (1 / 2 : ℂ) := by
    have : G = fun v : ℝ ↦ a0 * cexp (-b * v ^ 2) + O v := by ext v; simp [hO]
    rw [this, integral_add (hei.const_mul a0) hOi, hO0, add_zero, integral_const_mul,
      integral_gaussian_complex hbre]
  have hπb : (π : ℂ) / b = 2 * π * τ / β := by rw [hbdef]; field_simp
  have hFint : ∫ v in -δ..δ, A v τ * cexp (Ψ v / τ) = ∫ v, Ft v := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
  rw [hFint, ← hπb, mul_comm _ a0, ← hGint, ← integral_sub hFti hGi]
  refine (norm_integral_le_of_norm_le hgi (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul, integral_gaussian]
  have : Real.pi / (κ / (8 * t)) = 8 * Real.pi / κ * t := by field_simp
  rw [this, Real.sqrt_mul (by positivity)]; ring


lemma re_cpow_half_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have harg : |arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have him : (Complex.log z * (1 / 2)).im = arg z / 2 := by
    simp [Complex.log_im, div_eq_mul_inv]
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [abs_lt.1 harg, Real.pi_pos]

/-- **Lemma P188** of v189 (Laplace's method with a complex parameter).

[formalises: v189 Lemma P188]

Scope: `Ψ, a : ℂ → ℂ` analytic at `0` and continuous on `[−δ, δ]` (along the reals), with
`Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −β`; `T` a set of `τ ≠ 0` with
`Re(Ψ(v)/τ) ≤ −κv²/|τ|` for real `|v| ≤ δ`; `A(·, τ)` continuous on `[−δ, δ]` with
`|A(v, τ) − a(v)| ≤ K|τ|`. Then, as `τ → 0` in `T`, the root `(2πτ/β)^{1/2}` (principal
branch) has positive real part and
`∫_{−δ}^{δ} A(v, τ)e^{Ψ(v)/τ} dv = (2πτ/β)^{1/2}·(a(0) + e)` with `|e| ≤ C|τ|`.
The hypothesis `β ≠ 0` of the text is not assumed: it follows from the others. The proof
compares the integrand pointwise on the whole line with `e^{−βv²/(2τ)}` times
`a(0) + a′(0)v + a(0)γv³/τ` (whose odd part integrates to `0`), in place of the splitting at
`|τ|^{2/5}` of the text, and uses only `Re(β/τ) ≥ κ/|τ|`, which it obtains at one point
`v = ρ` instead of by the limit `v → 0`. -/
theorem lemmaP188 {Ψ a : ℂ → ℂ} {A : ℝ → ℂ → ℂ} {β : ℂ} {δ κ K : ℝ} {T : Set ℂ}
    (hδ : 0 < δ) (hκ : 0 < κ)
    (hΨc : ContinuousOn (fun v : ℝ ↦ Ψ v) (Icc (-δ) δ))
    (hac : ContinuousOn (fun v : ℝ ↦ a v) (Icc (-δ) δ))
    (hΨ : AnalyticAt ℂ Ψ 0) (ha : AnalyticAt ℂ a 0)
    (hΨ0 : Ψ 0 = 0) (hΨ1 : deriv Ψ 0 = 0) (hΨ2 : deriv (deriv Ψ) 0 = -β)
    (hT0 : ∀ τ ∈ T, τ ≠ 0)
    (hT : ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ → (Ψ v / τ).re ≤ -κ * v ^ 2 / ‖τ‖)
    (hAc : ∀ τ ∈ T, ContinuousOn (fun v : ℝ ↦ A v τ) (Icc (-δ) δ))
    (hAK : ∀ τ ∈ T, ∀ v : ℝ, |v| ≤ δ → ‖A v τ - a v‖ ≤ K * ‖τ‖) :
    ∃ C, ∀ᶠ τ in 𝓝[T] 0, 0 < ((2 * π * τ / β) ^ (1 / 2 : ℂ)).re ∧
      ∃ e : ℂ, ‖e‖ ≤ C * ‖τ‖ ∧
        ∫ v in -δ..δ, A v τ * cexp (Ψ v / τ) = (2 * π * τ / β) ^ (1 / 2 : ℂ) * (a 0 + e) := by
  obtain ⟨C, hC⟩ := laplace_bound hδ hκ hΨc hac hΨ ha hΨ0 hΨ1 hΨ2 hT0 hT hAc hAK
  have hev : ∀ᶠ τ in 𝓝[T] (0 : ℂ), τ ∈ T ∧ ‖τ‖ ≤ 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with τ hτ
      simpa using hτ))
  by_cases hβ : β = 0
  · -- then `T` has no point of norm `≤ 1`
    refine ⟨0, hev.mono fun τ ⟨hτ, ht1⟩ ↦ ?_⟩
    have hb := (hC τ hτ ht1).1
    have ht : 0 < ‖τ‖ := norm_pos_iff.2 (hT0 τ hτ)
    have : 0 < κ / (2 * ‖τ‖) := by positivity
    simp only [hβ, zero_div, Complex.zero_re] at hb; linarith
  refine ⟨C / √(2 * π / ‖β‖), hev.mono fun τ ⟨hτ, ht1⟩ ↦ ?_⟩
  obtain ⟨hb, hI⟩ := hC τ hτ ht1
  have hτ0 := hT0 τ hτ
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  set s := (2 * π * τ / β) ^ (1 / 2 : ℂ) with hs
  have hz : 0 < (2 * π * τ / β).re := by
    have h1 : 0 < (β / (2 * τ)).re := lt_of_lt_of_le (by positivity) hb
    have h2 : (2 * π * τ / β) = (π : ℂ) * (β / (2 * τ))⁻¹ := by field_simp
    rw [h2, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos Real.pi_pos (div_pos h1 (Complex.normSq_pos.2 (by
      intro h; simp [h] at h1)))
  have hsn : ‖s‖ = √(2 * π / ‖β‖) * √‖τ‖ := by
    rw [hs, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    ring
  have hs0 : 0 < ‖s‖ := by
    rw [hsn]; exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 ht)
  have hs0' : s ≠ 0 := norm_pos_iff.1 hs0
  refine ⟨re_cpow_half_pos hz, ((∫ v in -δ..δ, A v τ * cexp (Ψ v / τ)) - s * a 0) / s, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ hs0, hsn]
    refine hI.trans_eq ?_
    have : 0 < √(2 * π / ‖β‖) := Real.sqrt_pos.2 (by positivity)
    field_simp
  · field_simp; ring

end MockTheta.V189
