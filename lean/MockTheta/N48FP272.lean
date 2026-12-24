module

public import MockTheta.N48Base
public import MockTheta.LemmaP239
public import QSeries.Analytic.ConvExp
import Mathlib.Tactic

/-!
# v219 Lemma P272: the product `1/(w; −Q)_∞` as a Laplace integral

`Π_k(1 − w(−Q)^k)` splits into the even factors `(w; Q²)_∞` and the odd factors `(−wQ; Q²)_∞`, and
`log 1/(−wQ; Q²)_∞ = log 1/(−w; Q)_∞ − log 1/(−w; Q²)_∞` termwise (`n48_flogPoch_shift`): this is
Lemma P257 (a) of v215, `1/(w; −Q)_∞ = (−w; Q²)_∞/((w; Q²)_∞(−w; Q)_∞)`, at the level of the
logarithms. Lemma P238 (a) of v210 for `(w, 2τ)`, `(−w, τ)`, `(−w, 2τ)`, the substitution
`s ↦ 2s` and `Li₂(w) + Li₂(−w) = Li₂(w²)/2` give part (a).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V210

/-- `ρ̂⁽⁴⁾(w, s) = 2ρ̂(w, 2s) + ρ̂(−w, s) − 2ρ̂(−w, 2s)`. -/
def n48_frho4 (w s : ℂ) : ℂ := 2 * rhoHat w (2 * s) + rhoHat (-w) s - 2 * rhoHat (-w) (2 * s)

/-- `log 1/(w; −Q)_∞ := log 1/(w; Q²)_∞ + log 1/(−w; Q)_∞ − log 1/(−w; Q²)_∞`, each a `logPoch`. -/
def n48_fL4 (w τ : ℂ) : ℂ := logPoch w (2 * τ) + logPoch (-w) τ - logPoch (-w) (2 * τ)

lemma n48_fone_sub_pow_ne {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) : 1 - q ^ j ≠ 0 := by
  intro h
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_pow] at h1
  have : ‖q‖ ^ j < 1 := pow_lt_one₀ (norm_nonneg _) hq hj.ne'
  linarith

lemma n48_fone_add_pow_ne {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) : 1 + q ^ j ≠ 0 := by
  intro h
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_neg, norm_one, norm_pow] at h1
  have : ‖q‖ ^ j < 1 := pow_lt_one₀ (norm_nonneg _) hq hj.ne'
  linarith

lemma n48_flogPoch_summable {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) :
    Summable fun m : ℕ ↦ z ^ (m + 1) / (((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1))) := by
  have hq := norm_q_lt hτ
  set q := cexp (-2 * τ)
  have hq1 : 0 < 1 - ‖q‖ := by linarith
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ / (1 - ‖q‖))) fun m ↦ ?_
  rw [norm_div, norm_mul, norm_pow]
  have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (m + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (q ^ (m + 1))
    rw [norm_one, norm_pow] at this
    have : ‖q‖ ^ (m + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
    linarith
  have h2 : 1 ≤ ‖(m : ℂ) + 1‖ := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
    exact_mod_cast Nat.succ_pos m
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  calc ‖z‖ ^ (m + 1) = ‖z‖ / (1 - ‖q‖) * ‖z‖ ^ m * (1 - ‖q‖) := by
        field_simp; ring
    _ ≤ ‖z‖ / (1 - ‖q‖) * ‖z‖ ^ m * (‖(m : ℂ) + 1‖ * ‖1 - q ^ (m + 1)‖) := by
        gcongr; nlinarith

/-- `log 1/(−wQ; Q²)_∞ = log 1/(−w; Q)_∞ − log 1/(−w; Q²)_∞`. -/
lemma n48_flogPoch_shift {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) :
    logPoch (z * cexp (-2 * τ)) (2 * τ) = logPoch z τ - logPoch z (2 * τ) := by
  have hτ2 : 0 < (2 * τ).re := by simp; linarith
  have hq := norm_q_lt hτ
  rw [logPoch, logPoch, logPoch,
    ← Summable.tsum_sub (n48_flogPoch_summable hz hτ) (n48_flogPoch_summable hz hτ2)]
  refine tsum_congr fun m ↦ ?_
  have e : cexp (-2 * (2 * τ)) = cexp (-2 * τ) ^ 2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [e]
  set q := cexp (-2 * τ)
  have h1 := n48_fone_sub_pow_ne hq (m + 1) (by omega)
  have h2 := n48_fone_add_pow_ne hq (m + 1) (by omega)
  have h3 : (1 - (q ^ 2) ^ (m + 1)) = (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) := by ring
  have hm := succ_ne m
  rw [h3, mul_pow]
  field_simp
  ring

lemma n48_fintegrable {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * rhoHat z ((a : ℂ) * s)) (Ioi 0) := by
  have hξ := inv_re_pos hτ
  have hb := (integrableOn_pow_exp 0 hξ).const_mul (‖z‖ / (6 * (1 - ‖z‖)))
  have hc : Continuous fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * rhoHat z ((a : ℂ) * s) := by
    have h1 : Continuous fun s : ℝ ↦ rhoHat z ((a * s : ℝ) : ℂ) :=
      (continuous_rhoHat_real hz).comp (continuous_const.mul continuous_id)
    have h2 : Continuous fun s : ℝ ↦ cexp (-(s : ℂ) / τ) := by fun_prop
    refine (h2.mul h1).congr fun s ↦ ?_
    push_cast; rfl
  refine hb.mono' hc.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_))
  rw [norm_mul, Complex.norm_exp, show (a : ℂ) * (s : ℂ) = ((a * s : ℝ) : ℂ) by push_cast; ring]
  have h := norm_rhoHat_le hz (a * s)
  have he : (-(s : ℂ) / τ).re = -(1 / τ).re * s := by
    rw [show -(s : ℂ) / τ = -(1 / τ) * s by ring, neg_mul, neg_re, re_mul_ofReal]; ring
  rw [he, pow_zero, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- `∫₀^∞ e^{−s/(2τ)}ρ̂(z, s) ds = 2∫₀^∞ e^{−s/τ}ρ̂(z, 2s) ds`. -/
lemma n48_fintegral_two (z τ : ℂ) :
    ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / (2 * τ)) * rhoHat z s =
      2 * ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat z (2 * s) := by
  have h := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ cexp (-(s : ℂ) / (2 * τ)) * rhoHat z s) 0 (b := 2) two_pos
  simp only [mul_zero] at h
  have e : ∀ s : ℝ, cexp (-((2 * s : ℝ) : ℂ) / (2 * τ)) * rhoHat z ((2 * s : ℝ) : ℂ) =
      cexp (-(s : ℂ) / τ) * rhoHat z (2 * s) := fun s ↦ by
    push_cast
    by_cases hτ : τ = 0
    · simp [hτ]
    · congr 2; field_simp
  simp only [e] at h
  rw [h, Complex.real_smul]
  push_cast
  field_simp

/-- **Lemma P272 (a)** of v219: `log 1/(w; −Q)_∞` as a Laplace integral of `ρ̂⁽⁴⁾`.

[formalises: v219 Lemma P272 (a)]

Scope: for `|w| < 1`, `Re τ > 0`, `Q = e^{−2τ}`. `log 1/(w; −Q)_∞` is
`L = log 1/(w; Q²)_∞ + log 1/(−w; Q)_∞ − log 1/(−w; Q²)_∞` with each term the series `logPoch` of
v210 (`n48_fL4`), and `e^{−L}` is the product `Π_{k≥0}(1 − w(−Q)^k)` (first conjunct: Lemma P257 (a)
of v215 is proved here in this form). `Li₂` is the series `V210.Li2`, `log` the principal branch,
`ρ̂⁽⁴⁾ = n48_frho4` with `ρ̂ = V210.rhoHat`; the integral is the Bochner integral over `(0, ∞)`.
The bound holds for every real `s`. -/
theorem n48_fP272_a {w τ : ℂ} (hw : ‖w‖ < 1) (hτ : 0 < τ.re) :
    HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k) (cexp (-n48_fL4 w τ)) ∧
    n48_fL4 w τ = Li2 (w ^ 2) / (8 * τ) - log (1 - w) / 2 +
      ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_frho4 w s ∧
    ∀ s : ℝ, ‖n48_frho4 w s‖ ≤ 5 * ‖w‖ / (6 * (1 - ‖w‖)) := by
  have hτ2 : 0 < (2 * τ).re := by simp; linarith
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hq := norm_q_lt hτ
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hwq : ‖-w * cexp (-2 * τ)‖ < 1 := by
    rw [norm_mul, norm_neg]
    calc ‖w‖ * ‖cexp (-2 * τ)‖ ≤ ‖w‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hw
  have e2 : cexp (-2 * (2 * τ)) = cexp (-2 * τ) ^ 2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  refine ⟨?_, ?_, fun s ↦ ?_⟩
  · -- the product
    have he := hasProd_poch hw hτ2
    have ho := hasProd_poch hwq hτ2
    rw [e2] at he ho
    have h := HasProd.even_mul_odd (f := fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k)
      (he.congr_fun fun k ↦ by rw [pow_mul, neg_sq])
      (ho.congr_fun fun k ↦ by rw [pow_succ, pow_mul, neg_sq]; ring)
    rw [← Complex.exp_add, n48_flogPoch_shift hw' hτ] at h
    convert h using 2
    rw [n48_fL4]; ring
  · -- the identity
    have hd := n48_Li2_dist (N := 2) (ξ := -1) two_pos n48_prim_neg_one (by norm_num) hw.le
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_one, pow_one, mul_neg] at hd
    rw [n48_fL4, logPoch_eq hw hτ2, logPoch_eq hw' hτ, logPoch_eq hw' hτ2,
      n48_fintegral_two, n48_fintegral_two]
    have i1 : Integrable (fun s : ℝ ↦ 2 * (cexp (-(s : ℂ) / τ) * rhoHat w (2 * s)))
        (volume.restrict (Ioi 0)) := by simpa using (n48_fintegrable hw hτ 2).const_mul 2
    have i2 : IntegrableOn (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * rhoHat (-w) s) (Ioi 0) := by
      simpa using n48_fintegrable hw' hτ 1
    have i3 : Integrable (fun s : ℝ ↦ 2 * (cexp (-(s : ℂ) / τ) * rhoHat (-w) (2 * s)))
        (volume.restrict (Ioi 0)) := by simpa using (n48_fintegrable hw' hτ 2).const_mul 2
    have hI : ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_frho4 w s =
        2 * (∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat w (2 * s)) +
          (∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat (-w) s) -
          2 * ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat (-w) (2 * s) := by
      have h := integral_sub' (i1.add i2) i3
      rw [integral_add' i1 i2, integral_const_mul, integral_const_mul] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [Pi.add_apply, Pi.sub_apply, n48_frho4]; ring
    rw [hI, sub_neg_eq_add, show (1 : ℂ) + w = 1 - -w by ring]
    have hLi : Li2 (w ^ 2) = 2 * (Li2 w + Li2 (-w)) := by rw [hd]; ring
    rw [hLi]
    field_simp
    ring
  · -- the bound
    have h1 := norm_rhoHat_le hw (2 * s)
    have h2 := norm_rhoHat_le hw' s
    have h3 := norm_rhoHat_le hw' (2 * s)
    rw [norm_neg] at h2 h3
    have hc2 : (2 : ℂ) * (s : ℂ) = ((2 * s : ℝ) : ℂ) := by push_cast; ring
    rw [n48_frho4, hc2]
    have hw1 : 0 < 1 - ‖w‖ := by linarith
    calc ‖2 * rhoHat w ((2 * s : ℝ) : ℂ) + rhoHat (-w) (s : ℂ) -
          2 * rhoHat (-w) ((2 * s : ℝ) : ℂ)‖
        ≤ ‖2 * rhoHat w ((2 * s : ℝ) : ℂ)‖ + ‖rhoHat (-w) (s : ℂ)‖ +
            ‖2 * rhoHat (-w) ((2 * s : ℝ) : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 2 * (‖w‖ / (6 * (1 - ‖w‖))) + ‖w‖ / (6 * (1 - ‖w‖)) +
            2 * (‖w‖ / (6 * (1 - ‖w‖))) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          gcongr
      _ = 5 * ‖w‖ / (6 * (1 - ‖w‖)) := by field_simp; ring

/-! ### Part (b): the convolution exponential of `ρ̂⁽⁴⁾` -/

/-- `πℤ ⊂ ℂ`. -/
def n48_fSpi : Set ℂ := range fun k : ℤ ↦ (π * k : ℂ)

/-- `Ω⁽⁴⁾ = {(ν, s) : |s| < (π/2)·dist(ν, πℤ)}`. -/
def n48_fOmega4 : Set (ℂ × ℂ) := {p | ‖p.2‖ < π / 2 * infDist p.1 n48_fSpi}

/-- The kernel `(ν, s) ↦ ρ̂⁽⁴⁾(e^{iν}, s)`. -/
def n48_fK4 (p : ℂ × ℂ) : ℂ := n48_frho4 (cexp (I * p.1)) p.2

/-- `E⁽⁴⁾ = Σ_{k≥1} (ρ̂⁽⁴⁾)^{∗k}/k!`, the convolution exponential along the segment. -/
def n48_fE4 : ℂ × ℂ → ℂ := QSeries.Analytic.convExp n48_fK4

lemma n48_fOmega4_open : IsOpen n48_fOmega4 :=
  isOpen_lt (continuous_norm.comp continuous_snd)
    (continuous_const.mul ((continuous_infDist_pt n48_fSpi).comp continuous_fst))

lemma n48_fOmega4_star : QSeries.Analytic.IsStarS n48_fOmega4 := by
  intro p hp a ha
  change ‖a * p.2‖ < π / 2 * infDist p.1 n48_fSpi
  have hp' : ‖p.2‖ < π / 2 * infDist p.1 n48_fSpi := hp
  rw [norm_mul]
  calc ‖a‖ * ‖p.2‖ ≤ 1 * ‖p.2‖ := by gcongr
    _ < _ := by rw [one_mul]; exact hp'

/-- `dist(ν, πℤ) ≤ dist(ν + a, 2πℤ)` if `2πk − a ∈ πℤ` for all `k`. -/
lemma n48_finfDist_le {a : ℂ} (ha : ∀ k : ℤ, (2 * π * k : ℂ) - a ∈ n48_fSpi) (ν : ℂ) :
    infDist ν n48_fSpi ≤ infDist (ν + a) S2pi := by
  refine (le_infDist (Set.range_nonempty _)).2 fun y hy ↦ ?_
  obtain ⟨k, rfl⟩ := hy
  refine (infDist_le_dist_of_mem (ha k)).trans_eq ?_
  rw [dist_eq_norm, dist_eq_norm]; congr 1; ring

lemma n48_fmem0 (k : ℤ) : (2 * π * k : ℂ) - 0 ∈ n48_fSpi := ⟨2 * k, by push_cast; ring⟩

lemma n48_fmemπ (k : ℤ) : (2 * π * k : ℂ) - π ∈ n48_fSpi := ⟨2 * k - 1, by push_cast; ring⟩

lemma n48_fK4_differentiableOn : DifferentiableOn ℂ n48_fK4 n48_fOmega4 := by
  have hR := rhoHat_differentiableOn
  have hp := Real.pi_pos
  have hneg : ∀ ν : ℂ, -cexp (I * ν) = cexp (I * (ν + π)) := fun ν ↦ by
    rw [mul_add, Complex.exp_add, mul_comm I (π : ℂ), Complex.exp_pi_mul_I]; ring
  have hm1 : ∀ p ∈ n48_fOmega4, ((p.1, 2 * p.2) : ℂ × ℂ) ∈ Omega := fun p hp' ↦ by
    have h1 : ‖p.2‖ < π / 2 * infDist p.1 n48_fSpi := hp'
    have h2 := n48_finfDist_le n48_fmem0 p.1
    rw [add_zero] at h2
    change ‖2 * p.2‖ < π * infDist p.1 S2pi
    rw [norm_mul, Complex.norm_ofNat]; nlinarith
  have hm2 : ∀ p ∈ n48_fOmega4, ((p.1 + π, p.2) : ℂ × ℂ) ∈ Omega := fun p hp' ↦ by
    have h1 : ‖p.2‖ < π / 2 * infDist p.1 n48_fSpi := hp'
    have h2 := n48_finfDist_le n48_fmemπ p.1
    have h3 := infDist_nonneg (x := p.1) (s := n48_fSpi)
    change ‖p.2‖ < π * infDist (p.1 + π) S2pi
    nlinarith
  have hm3 : ∀ p ∈ n48_fOmega4, ((p.1 + π, 2 * p.2) : ℂ × ℂ) ∈ Omega := fun p hp' ↦ by
    have h1 : ‖p.2‖ < π / 2 * infDist p.1 n48_fSpi := hp'
    have h2 := n48_finfDist_le n48_fmemπ p.1
    change ‖2 * p.2‖ < π * infDist (p.1 + π) S2pi
    rw [norm_mul, Complex.norm_ofNat]; nlinarith
  have d1 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * p.1)) (2 * p.2)) n48_fOmega4 :=
    hR.comp (f := fun p : ℂ × ℂ ↦ ((p.1, 2 * p.2) : ℂ × ℂ)) (by fun_prop) hm1
  have d2 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * (p.1 + π))) p.2)
      n48_fOmega4 :=
    hR.comp (f := fun p : ℂ × ℂ ↦ ((p.1 + π, p.2) : ℂ × ℂ)) (by fun_prop) hm2
  have d3 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * (p.1 + π))) (2 * p.2))
      n48_fOmega4 :=
    hR.comp (f := fun p : ℂ × ℂ ↦ ((p.1 + π, 2 * p.2) : ℂ × ℂ)) (by fun_prop) hm3
  refine (((d1.const_mul 2).add d2).sub (d3.const_mul 2)).congr fun p _ ↦ ?_
  simp only [n48_fK4, n48_frho4, hneg, Pi.add_apply, Pi.sub_apply]

/-- **Lemma P272 (b)** of v219: `ρ̂⁽⁴⁾` and `E⁽⁴⁾` on `Ω⁽⁴⁾`, the bound for `E⁽⁴⁾`, and the
Laplace form of `1/(w; −Q)_∞`.

[formalises: v219 Lemma P272 (b)]

Scope: `w = e^{iν}`; `Ω⁽⁴⁾ = {(ν, s) ∈ ℂ² : |s| < (π/2)·infDist(ν, πℤ)}` (`n48_fOmega4`), open and
star-shaped in `s` (`IsStarS`); "analytic" is complex-differentiable on `Ω⁽⁴⁾ ⊂ ℂ²`, as in
Lemma P238 (b) of v210. `E⁽⁴⁾ = n48_fE4` is the convolution exponential along the segment from `0`
(`QSeries.Analytic.convExp`, the recursion of Lemma P239 of v210 with the kernel
`ρ̂⁽⁴⁾(e^{iν}, s)`). The bound holds for all `(ν, s) ∈ ℂ²`. In the formula (`Im ν > 0`,
`Re τ > 0`), `(w; −Q)_∞` is `e^{−L}` with `L = n48_fL4 w τ` (the product, `HasProd`), `Li₂` the
series, `(1 − w)^{−1/2}` the principal power, and the integral is over real `s > 0`. -/
theorem n48_fP272_b :
    IsOpen n48_fOmega4 ∧ QSeries.Analytic.IsStarS n48_fOmega4 ∧
    DifferentiableOn ℂ n48_fK4 n48_fOmega4 ∧ DifferentiableOn ℂ n48_fE4 n48_fOmega4 ∧
    (∀ ν s : ℂ, ∀ c : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖n48_frho4 (cexp (I * ν)) ((t : ℂ) * s)‖ ≤ c) →
      ‖n48_fE4 (ν, s)‖ ≤ c * Real.exp (2 * √(c * ‖s‖))) ∧
    (∀ ν τ : ℂ, 0 < ν.im → 0 < τ.re →
      HasProd (fun k : ℕ ↦ 1 - cexp (I * ν) * (-cexp (-2 * τ)) ^ k)
        (cexp (-n48_fL4 (cexp (I * ν)) τ)) ∧
      (cexp (-n48_fL4 (cexp (I * ν)) τ))⁻¹ = (1 - cexp (I * ν)) ^ (-1 / 2 : ℂ) *
        cexp (Li2 (cexp (I * ν) ^ 2) / (8 * τ)) *
        (1 + ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_fE4 (ν, (s : ℂ)))) := by
  refine ⟨n48_fOmega4_open, n48_fOmega4_star, n48_fK4_differentiableOn,
    QSeries.Analytic.convExp_differentiableOn n48_fOmega4_star n48_fOmega4_open
      n48_fK4_differentiableOn,
    fun ν s c hc ↦ QSeries.Analytic.norm_convExp_le (K := n48_fK4) hc, fun ν τ hν hτ ↦ ?_⟩
  set w := cexp (I * ν)
  have hw : ‖w‖ < 1 := by
    rw [norm_cexp_I_mul]
    calc Real.exp (-ν.im) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  obtain ⟨hP, hL, hB⟩ := n48_fP272_a hw hτ
  have hξ := inv_re_pos hτ
  have hw1 : 1 - w ≠ 0 := fun h ↦ by
    have := congrArg norm (sub_eq_zero.1 h); rw [norm_one] at this; linarith
  have hcont : Continuous fun x : ℝ ↦ n48_fK4 (ν, (x : ℂ)) := by
    have c1 := continuous_rhoHat_real hw
    have c2 := continuous_rhoHat_real hw'
    have h2 : Continuous fun x : ℝ ↦ rhoHat w ((2 * x : ℝ) : ℂ) :=
      c1.comp (continuous_const.mul continuous_id)
    have h3 : Continuous fun x : ℝ ↦ rhoHat (-w) ((2 * x : ℝ) : ℂ) :=
      c2.comp (continuous_const.mul continuous_id)
    have e : (fun x : ℝ ↦ n48_fK4 (ν, (x : ℂ))) = fun x : ℝ ↦ 2 * rhoHat w ((2 * x : ℝ) : ℂ) +
        rhoHat (-w) (x : ℂ) - 2 * rhoHat (-w) ((2 * x : ℝ) : ℂ) := by
      funext x; simp only [n48_fK4, n48_frho4, w]; push_cast; ring
    rw [e]
    exact ((continuous_const.mul h2).add c2).sub (continuous_const.mul h3)
  have hlap := QSeries.Analytic.laplace_convExp (K := n48_fK4) (u := ν) hcont
    (fun x ↦ hB x) hξ
  have e0 : ∀ s : ℝ, cexp (-(s : ℂ) / τ) = cexp (-(1 / τ) * s) := fun s ↦ by
    congr 1; ring
  have hE : 1 + ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_fE4 (ν, (s : ℂ)) =
      cexp (∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_frho4 w s) := by
    simp_rw [e0]
    rw [n48_fE4, hlap]
    simp only [n48_fK4]
    ring
  refine ⟨hP, ?_⟩
  rw [hE, ← Complex.exp_neg, neg_neg, hL, cpow_def_of_ne_zero hw1, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1; ring

/-- **Lemma P272** of v219: parts (a) and (b).

[formalises: v219 Lemma P272]

Scope: as in `n48_fP272_a` and `n48_fP272_b`. -/
theorem n48_fP272 :
    (∀ w τ : ℂ, ‖w‖ < 1 → 0 < τ.re →
      HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k) (cexp (-n48_fL4 w τ)) ∧
      n48_fL4 w τ = Li2 (w ^ 2) / (8 * τ) - log (1 - w) / 2 +
        ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_frho4 w s ∧
      ∀ s : ℝ, ‖n48_frho4 w s‖ ≤ 5 * ‖w‖ / (6 * (1 - ‖w‖))) ∧
    (IsOpen n48_fOmega4 ∧ QSeries.Analytic.IsStarS n48_fOmega4 ∧
    DifferentiableOn ℂ n48_fK4 n48_fOmega4 ∧ DifferentiableOn ℂ n48_fE4 n48_fOmega4 ∧
    (∀ ν s : ℂ, ∀ c : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖n48_frho4 (cexp (I * ν)) ((t : ℂ) * s)‖ ≤ c) →
      ‖n48_fE4 (ν, s)‖ ≤ c * Real.exp (2 * √(c * ‖s‖))) ∧
    (∀ ν τ : ℂ, 0 < ν.im → 0 < τ.re →
      HasProd (fun k : ℕ ↦ 1 - cexp (I * ν) * (-cexp (-2 * τ)) ^ k)
        (cexp (-n48_fL4 (cexp (I * ν)) τ)) ∧
      (cexp (-n48_fL4 (cexp (I * ν)) τ))⁻¹ = (1 - cexp (I * ν)) ^ (-1 / 2 : ℂ) *
        cexp (Li2 (cexp (I * ν) ^ 2) / (8 * τ)) *
        (1 + ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * n48_fE4 (ν, (s : ℂ))))) :=
  ⟨fun _ _ hw hτ ↦ n48_fP272_a hw hτ, n48_fP272_b⟩

end MockTheta.N48
