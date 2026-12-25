module

public import MockTheta.N45P347
public import MockTheta.N46G0
public import QSeries.Analytic.MidpointTaylor
import Mathlib.Tactic

/-!
# v257 Lemma P348: the summand of the dual series as `exp(S_θ(u)/τ − c·u + E)`

For `Re τ > 0` the summand of `H(θ, c; τ) = Σ_k f(k)` (v257 §3) is

  `f(κ) = e^{iθκ − τ(κ² + cκ)}·(−e^{−τ}; Q)_∞/(−e^{−(2κ+1)τ}; Q)_∞`,  `Q = e^{−2τ}`,

written here as `e^{iθκ − τ(κ² + cκ)}·Π_m (1 + e^{−(2m+1)τ})/(1 + y·e^{−(2m+1)τ})` with
`y = e^{−2τκ}` (`n50_p348_f`). The action `S_θ(u) = −u² + iθu + ½[Li₂(−e^{−2u}) + π²/12]`
(`n50_p348_S`) uses the dilogarithm `V189.Li2c` on `ℂ ∖ [1, ∞)`, which is the power series of
`N45.n45_S` for `Re u ≥ 0` (`n50_p348_S_eq_n45_S`).

The proof follows the addendum except at one point: the integral
`τ∫₀^∞ Log(1 + y e^{−τt}) dt = −Li₂(−y)` is obtained from the fundamental theorem of calculus
for `t ↦ Li₂(−y e^{−τt})` along the ray (whose derivative is `τ·Log(1 + y e^{−τt})`), so neither
a rotation of the ray nor a continuation in `y` is needed. The midpoint rule is
`QSeries.Analytic.norm_integral_sub_two_mul_le_midpoint` (error `2M/3` on `[a − 1, a + 1]`).

* `n50_p348_lower`: for `τ ∈ 𝒯_K` (`|Im τ| ≤ K|τ|²`) with `|τ| ≤ 1/20`, `K|τ| ≤ 1/20`, `u ∈ U`
  and `t ≥ 0`: `1 + e^{−2u}e^{−τt}` lies in the slit plane and has modulus `≥ ½`;
* `n50_p348_sum`: `Σ_m Log(1 + y e^{−(2m+1)τ}) = −Li₂(−y)/(2τ) + E_y` with
  `|E_y| ≤ (4/3)|τ|²|y|/(1 − e^{−2 Re τ})` under that lower bound on the ray;
* `n50_lemmaP348`: the lemma.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N50

open MockTheta.V189

/-- `S_θ(u) = −u² + iθu + ½[Li₂(−e^{−2u}) + π²/12]` (v257 §2), `Li₂ = V189.Li2c` the principal
dilogarithm on `ℂ ∖ [1, ∞)`. -/
def n50_p348_S (θ : ℝ) (u : ℂ) : ℂ :=
  -u ^ 2 + I * θ * u + (Li2c (-cexp (-2 * u)) + ((π ^ 2 / 12 : ℝ) : ℂ)) / 2

/-- For `Re u ≥ 0` (and `−e^{−2u} ≠ 1`) this is the power-series action `N45.n45_S` of
`N45P347.lean`. -/
lemma n50_p348_S_eq_n45_S (θ : ℝ) {u : ℂ} (hu : 0 ≤ u.re) (h1 : -cexp (-2 * u) ≠ 1) :
    n50_p348_S θ u = N45.n45_S θ u := by
  have hn : ‖-cexp (-2 * u)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simp; linarith
  rw [n50_p348_S, N45.n45_S, Li2c_eq_Li2 hn h1]

/-- The factor `(1 + e^{−(2m+1)τ})/(1 + e^{−2τκ}e^{−(2m+1)τ})` of `f(κ)`. -/
def n50_p348_fac (τ κ : ℂ) (m : ℕ) : ℂ :=
  (1 + cexp (-((2 * m + 1) * τ))) / (1 + cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ)))

/-- The summand `f(κ) = e^{iθκ − τ(κ² + cκ)}·(−e^{−τ}; Q)_∞/(−e^{−(2κ+1)τ}; Q)_∞` of v257 §3. -/
def n50_p348_f (θ : ℝ) (c τ κ : ℂ) : ℂ :=
  cexp (I * θ * κ - τ * (κ ^ 2 + c * κ)) * ∏' m : ℕ, n50_p348_fac τ κ m

/-! ### The lower bound -/

lemma n50_p348_one_add_exp {a b : ℝ} (h : Real.exp a ≤ 1 / 2 ∨ |b| ≤ 5 * π / 6) :
    1 + cexp (a + b * I) ∈ slitPlane ∧ 1 / 2 ≤ ‖1 + cexp (a + b * I)‖ := by
  have hre : (1 + cexp (a + b * I)).re = 1 + Real.exp a * Real.cos b := by
    rw [add_re, Complex.exp_re]; simp
  have him : (1 + cexp (a + b * I)).im = Real.exp a * Real.sin b := by
    rw [add_im, Complex.exp_im]; simp
  have hc := Real.cos_le_one b
  have hc' := Real.neg_one_le_cos b
  have hea := Real.exp_pos a
  rcases h with h | h
  · have h1 : 1 / 2 ≤ (1 + cexp (a + b * I)).re := by rw [hre]; nlinarith
    exact ⟨Or.inl (by linarith), h1.trans ((le_abs_self _).trans (abs_re_le_norm _))⟩
  rcases le_or_gt 0 (Real.cos b) with hcb | hcb
  · have h1 : 1 ≤ (1 + cexp (a + b * I)).re := by rw [hre]; nlinarith
    exact ⟨Or.inl (by linarith), (by norm_num : (1 : ℝ) / 2 ≤ 1).trans
      (h1.trans ((le_abs_self _).trans (abs_re_le_norm _)))⟩
  -- `cos b < 0`, so `π/2 < |b| ≤ 5π/6` and `|sin b| ≥ ½`
  have hs : ∀ β : ℝ, π / 2 ≤ β → β ≤ 5 * π / 6 → 1 / 2 ≤ Real.sin β := fun β h1 h2 ↦ by
    rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have hb2 : π / 2 ≤ |b| := by
    by_contra hn
    rw [not_le] at hn
    have : 0 ≤ Real.cos |b| :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg b, Real.pi_pos], hn.le⟩
    rw [Real.cos_abs] at this; linarith
  have hsb : 1 / 2 ≤ |Real.sin b| := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb] at hb2 h
      exact (hs b hb2 h).trans (le_abs_self _)
    · rw [abs_of_nonpos hb] at hb2 h
      have := hs (-b) hb2 h
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have hsq : 1 / 4 ≤ ‖1 + cexp (a + b * I)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have := Real.sin_sq_add_cos_sq b
    have h4 : 1 / 4 ≤ Real.sin b ^ 2 := by
      have := mul_le_mul hsb hsb (by norm_num) (abs_nonneg _)
      rw [abs_mul_abs_self] at this; nlinarith
    have key : (1 + Real.exp a * Real.cos b) * (1 + Real.exp a * Real.cos b) +
        Real.exp a * Real.sin b * (Real.exp a * Real.sin b) =
        (Real.exp a + Real.cos b) ^ 2 + Real.sin b ^ 2 := by
      linear_combination (Real.exp a ^ 2 - 1) * this
    rw [key]; nlinarith [sq_nonneg (Real.exp a + Real.cos b)]
  refine ⟨Or.inr ?_, ?_⟩
  · rw [him]
    exact mul_ne_zero hea.ne' (fun h0 ↦ by rw [h0, abs_zero] at hsb; linarith)
  · nlinarith [norm_nonneg (1 + cexp (a + b * I))]

/-- In `𝒯_K` with `K|τ| ≤ 1/20`: `|Im τ| ≤ 0.0501·Re τ` and `|τ| ≤ 1.0013·Re τ`. -/
lemma n50_p348_tau {K : ℝ} {τ : ℂ} (hτ : 0 < τ.re) (hIm : |τ.im| ≤ K * ‖τ‖ ^ 2)
    (h2 : K * ‖τ‖ ≤ 1 / 20) : |τ.im| ≤ 0.0501 * τ.re ∧ ‖τ‖ ≤ 1.0013 * τ.re := by
  have hn : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : |τ.im| ≤ ‖τ‖ / 20 :=
    calc |τ.im| ≤ K * ‖τ‖ ^ 2 := hIm
      _ = (K * ‖τ‖) * ‖τ‖ := by ring
      _ ≤ 1 / 20 * ‖τ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖τ‖ / 20 := by ring
  have h4 : 399 * τ.im ^ 2 ≤ τ.re ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) h3
    rw [abs_mul_abs_self] at this; nlinarith
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have : ‖τ‖ ^ 2 ≤ (1.0013 * τ.re) ^ 2 := by rw [hn]; nlinarith
  nlinarith [norm_nonneg τ]

lemma n50_p348_exp_neg_lt : Real.exp (-0.7) < 1 / 2 ∧ Real.exp (-1) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 0.7 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).1 (Real.log_two_lt_d9.trans (by norm_num))
  have h2 := Real.exp_one_gt_d9
  have e1 : Real.exp (-0.7) * Real.exp 0.7 = 1 := by rw [← Real.exp_add]; norm_num
  have e2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  constructor <;> nlinarith [Real.exp_pos (-0.7), Real.exp_pos (-1)]

/-- **The lower bound** of the proof of Lemma P348: for `τ ∈ 𝒯_K` with `K|τ| ≤ 1/20`, `u ∈ U`
and `t ≥ 0`, `1 + e^{−2u}e^{−τt}` is in the slit plane and has modulus `≥ ½`. -/
lemma n50_p348_lower {K : ℝ} {τ u : ℂ} (hτ : 0 < τ.re) (hIm : |τ.im| ≤ K * ‖τ‖ ^ 2)
    (h2 : K * ‖τ‖ ≤ 1 / 20) (hu : (-1 / 20 ≤ u.re ∧ |u.im| ≤ 1.25) ∨ 1 / 2 ≤ u.re)
    {t : ℝ} (ht : 0 ≤ t) :
    1 + cexp (-2 * u) * cexp (-(τ * t)) ∈ slitPlane ∧
      1 / 2 ≤ ‖1 + cexp (-2 * u) * cexp (-(τ * t))‖ := by
  obtain ⟨hi, -⟩ := n50_p348_tau hτ hIm h2
  obtain ⟨he7, he1⟩ := n50_p348_exp_neg_lt
  have e : cexp (-2 * u) * cexp (-(τ * t)) =
      cexp (((-2 * u.re - τ.re * t : ℝ) : ℂ) + ((-2 * u.im - τ.im * t : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; apply Complex.ext <;> simp <;> ring
  rw [e]
  apply n50_p348_one_add_exp
  have htr : 0 ≤ τ.re * t := mul_nonneg hτ.le ht
  rcases hu with ⟨h1, h3⟩ | h1
  · by_cases hA : Real.exp (-2 * u.re - τ.re * t) ≤ 1 / 2
    · exact Or.inl hA
    right
    rw [not_le] at hA
    have h7 : -0.7 < -2 * u.re - τ.re * t := by
      by_contra hn
      rw [not_lt] at hn
      linarith [Real.exp_le_exp.2 hn]
    have h8 : τ.re * t < 0.8 := by linarith
    rw [abs_le] at hi h3 ⊢
    have hπ := Real.pi_gt_d2
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hi.1 ht,
      mul_le_mul_of_nonneg_right hi.2 ht]
  · left
    calc Real.exp (-2 * u.re - τ.re * t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := he1.le

/-! ### The sum over the midpoints -/

/-- `G_y(t) = Log(1 + y·e^{−τt})`. -/
def n50_p348_G (y τ : ℂ) (t : ℝ) : ℂ := Complex.log (1 + y * cexp (-(τ * t)))

lemma n50_p348_norm_exp (τ : ℂ) (t : ℝ) : ‖cexp (-(τ * t))‖ = Real.exp (-(τ.re * t)) := by
  rw [Complex.norm_exp]; simp

/-- **The midpoint sum.** If `1 + y e^{−τt}` is in the slit plane with modulus `≥ ½` for all
`t ≥ 0`, then `Σ_m Log(1 + y e^{−(2m+1)τ}) = −Li₂(−y)/(2τ) + E` with
`|E| ≤ (4/3)|τ|²|y|/(1 − e^{−2 Re τ})`. -/
theorem n50_p348_sum {y τ : ℂ} (hy : y ≠ 0) (hτ : 0 < τ.re)
    (hs : ∀ t : ℝ, 0 ≤ t → 1 + y * cexp (-(τ * t)) ∈ slitPlane)
    (hl : ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ ‖1 + y * cexp (-(τ * t))‖) :
    ∃ E : ℂ, ‖E‖ ≤ 4 / 3 * ‖τ‖ ^ 2 * ‖y‖ / (1 - Real.exp (-2 * τ.re)) ∧
      HasSum (fun m : ℕ ↦ n50_p348_G y τ (2 * m + 1)) (-Li2c (-y) / (2 * τ) + E) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set w : ℝ → ℂ := fun t ↦ y * cexp (-(τ * t)) with hw
  have hnw : ∀ t : ℝ, ‖w t‖ = ‖y‖ * Real.exp (-(τ.re * t)) := fun t ↦ by
    simp only [hw, norm_mul, n50_p348_norm_exp]
  have hw0 : ∀ t : ℝ, w t ≠ 0 := fun t ↦ mul_ne_zero hy (Complex.exp_ne_zero _)
  have hwd : ∀ t : ℝ, HasDerivAt w (-τ * w t) t := by
    intro t
    have h : HasDerivAt (fun z : ℂ ↦ y * cexp (-(τ * z))) (y * (cexp (-(τ * t)) * (-τ)))
        (t : ℂ) := by
      have := ((hasDerivAt_id (t : ℂ)).const_mul τ).neg.cexp.const_mul y
      simpa using this
    convert h.comp_ofReal using 1; simp only [hw]; ring
  have hne : ∀ t : ℝ, 0 ≤ t → 1 + w t ≠ 0 := fun t ht h ↦ by
    have := hl t ht
    rw [show (1 + y * cexp (-(τ * t))) = 1 + w t from rfl, h, norm_zero] at this
    norm_num at this
  set G := n50_p348_G y τ with hG
  set G₁ : ℝ → ℂ := fun t ↦ -τ * w t / (1 + w t) with hG₁
  set G₂ : ℝ → ℂ := fun t ↦ τ ^ 2 * w t / (1 + w t) ^ 2 with hG₂
  have hGd : ∀ t : ℝ, 0 ≤ t → HasDerivAt G (G₁ t) t := fun t ht ↦
    ((hwd t).const_add 1).clog_real (hs t ht)
  have hG₁d : ∀ t : ℝ, 0 ≤ t → HasDerivAt G₁ (G₂ t) t := fun t ht ↦ by
    have := ((hwd t).const_mul (-τ)).div ((hwd t).const_add 1) (hne t ht)
    convert this using 1
    have := hne t ht
    simp only [hG₂]
    field_simp
    ring
  have hG₂b : ∀ t : ℝ, 0 ≤ t → ‖G₂ t‖ ≤ 4 * ‖τ‖ ^ 2 * ‖y‖ * Real.exp (-(τ.re * t)) := by
    intro t ht
    have h4 : 1 / 4 ≤ ‖1 + w t‖ ^ 2 := by nlinarith [hl t ht]
    simp only [hG₂]
    rw [norm_div, norm_mul, norm_pow, norm_pow, hnw, div_le_iff₀ (by linarith)]
    have : 0 ≤ ‖τ‖ ^ 2 * (‖y‖ * Real.exp (-(τ.re * t))) := by positivity
    nlinarith
  -- the fundamental theorem of calculus along the ray
  set L : ℝ → ℂ := fun t ↦ Li2c (-w t) with hL
  have hLd : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (τ * G t) t := fun t ht ↦ by
    have hmem : -w t ∈ Uslit := by
      change 1 - -w t ∈ slitPlane
      rw [sub_neg_eq_add]; exact hs t ht
    refine ((hasDerivAt_Li2c hmem).comp t (hwd t).neg).congr_deriv ?_
    rw [fL_eq (neg_ne_zero.2 (hw0 t)), sub_neg_eq_add]
    have := hw0 t
    simp only [hG, n50_p348_G]
    field_simp
    ring
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ t in a..b, G t = (L b - L a) / τ := by
    intro a b ha hab
    have hcont : ContinuousOn G (uIcc a b) := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact (hGd t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := L) (f' := fun t ↦ τ * G t)
      (fun t ht ↦ hLd t (by rw [uIcc_of_le hab] at ht; linarith [ht.1]))
      ((continuousOn_const.mul hcont).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul] at h
    rw [eq_div_iff hτ0, ← h]; ring
  -- the error of one midpoint
  set r := Real.exp (-2 * τ.re) with hr
  set C := 4 / 3 * ‖τ‖ ^ 2 * ‖y‖ with hC
  have hrm : ∀ m : ℕ, Real.exp (-(τ.re * (2 * m))) = r ^ m := fun m ↦ by
    rw [hr, ← Real.exp_nat_mul]; ring_nf
  set e : ℕ → ℂ := fun m ↦ G (2 * m + 1) - (L (2 * m + 2) - L (2 * m)) / (2 * τ) with he_def
  have he : ∀ m : ℕ, ‖e m‖ ≤ C * r ^ m := by
    intro m
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hmid := QSeries.Analytic.norm_integral_sub_two_mul_le_midpoint (G := G) (G₁ := G₁)
      (G₂ := G₂) (a := 2 * m + 1) (M := 4 * ‖τ‖ ^ 2 * ‖y‖ * Real.exp (-(τ.re * (2 * m))))
      (fun t ht ↦ hGd t (by linarith [ht.1])) (fun t ht ↦ hG₁d t (by linarith [ht.1]))
      (fun t ht ↦ (hG₂b t (by linarith [ht.1])).trans (by
        gcongr
        nlinarith [ht.1]))
    rw [hint _ _ (by linarith) (by linarith)] at hmid
    have e1 : e m = -(1 / 2) * ((L (2 * m + 1 + 1) - L (2 * m + 1 - 1)) / τ - 2 * G (2 * m + 1))
      := by
      simp only [he_def]
      rw [show (2 * (m : ℝ) + 1 + 1) = 2 * m + 2 by ring, show (2 * (m : ℝ) + 1 - 1) = 2 * m by
        ring]
      field_simp; ring
    rw [e1, norm_mul]
    rw [hrm] at hmid
    calc ‖-(1 / 2 : ℂ)‖ * ‖(L (2 * m + 1 + 1) - L (2 * m + 1 - 1)) / τ - 2 * G (2 * m + 1)‖
        ≤ 1 / 2 * (2 * (4 * ‖τ‖ ^ 2 * ‖y‖ * r ^ m) / 3) := by
          rw [norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          exact mul_le_mul_of_nonneg_left hmid (by norm_num)
      _ = C * r ^ m := by rw [hC]; ring
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : HasSum (fun m : ℕ ↦ C * r ^ m) (C * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left C
  have hes : Summable e := Summable.of_norm_bounded hgeo.summable he
  have hEb : ‖∑' m, e m‖ ≤ C * (1 - r)⁻¹ := tsum_of_norm_bounded hgeo he
  -- summability of the midpoint values
  have hwm : ∀ m : ℕ, ‖w (2 * m + 1)‖ ≤ ‖y‖ * r ^ m := fun m ↦ by
    rw [hnw, ← hrm]
    gcongr
    nlinarith
  have hGs : Summable fun m : ℕ ↦ G (2 * m + 1) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (3 / 2 * ‖y‖)).summable ?_
    have ht : Tendsto (fun m : ℕ ↦ ‖y‖ * r ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ‖y‖
    filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
    calc ‖G (2 * m + 1)‖ ≤ 3 / 2 * ‖w (2 * m + 1)‖ :=
          norm_log_one_add_half_le_self ((hwm m).trans hm)
      _ ≤ 3 / 2 * ‖y‖ * r ^ m := by nlinarith [hwm m]
  refine ⟨∑' m, e m, by rw [div_eq_mul_inv]; exact hEb, ?_⟩
  rw [hGs.hasSum_iff_tendsto_nat]
  have hps : ∀ N : ℕ, ∑ m ∈ Finset.range N, G (2 * m + 1) =
      ∑ m ∈ Finset.range N, e m + (L (2 * (N : ℕ)) - L 0) / (2 * τ) := by
    intro N
    have h1 : ∀ m : ℕ, G (2 * m + 1) =
        e m + (L (2 * ((m + 1 : ℕ) : ℝ)) - L (2 * ((m : ℕ) : ℝ))) / (2 * τ) := by
      intro m
      simp only [he_def]
      push_cast
      ring_nf
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_range_sub (fun m : ℕ ↦ L (2 * (m : ℝ)))]
    simp
  simp_rw [hps]
  have hL0 : L 0 = Li2c (-y) := by simp [hL, hw]
  have hLN : Tendsto (fun N : ℕ ↦ L (2 * (N : ℝ))) atTop (𝓝 0) := by
    have hw2 : Tendsto (fun N : ℕ ↦ -w (2 * (N : ℝ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht : Tendsto (fun m : ℕ ↦ ‖y‖ * r ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ‖y‖
      refine ht.congr fun N ↦ ?_
      rw [norm_neg, hnw, hrm]
    have hc : ContinuousAt Li2c 0 := (hasDerivAt_Li2c zero_mem_Ud).continuousAt
    rw [← Li2c_zero]
    exact (hc.tendsto.comp hw2)
  have := (hes.hasSum.tendsto_sum_nat).add ((hLN.sub_const (L 0)).div_const (2 * τ))
  convert this using 2
  rw [hL0]; ring

/-! ### The lemma -/

lemma n50_p348_exp_odd (τ : ℂ) (m : ℕ) :
    cexp (-((2 * m + 1) * τ)) = cexp (-(τ * ((2 * m + 1 : ℝ) : ℂ))) := by
  push_cast; ring_nf

/-- **v257 Lemma P348.** Let `K ≥ 0`, `τ ∈ 𝒯_K` (i.e. `Re τ > 0`, `|Im τ| ≤ K|τ|²`) with
`|τ| ≤ 1/20` and `K|τ| ≤ 1/20`. For every `κ` with `u = τκ ∈ U = {Re u ≥ −1/20, |Im u| ≤ 1.25}
∪ {Re u ≥ ½}`: `f(κ) = exp(S_θ(u)/τ − c·u + E)` with `|E| ≤ 3|τ|`, and `f` has no pole at `κ`.

[formalises: v257 Lemma P348]

Scope: `f(κ) = e^{iθκ − τ(κ² + cκ)}·Π_m (1 + e^{−(2m+1)τ})/(1 + e^{−2τκ}e^{−(2m+1)τ})`, the
quotient `(−e^{−τ}; Q)_∞/(−e^{−(2κ+1)τ}; Q)_∞` written as one product (`n50_p348_f`); "no pole"
is the nonvanishing of every factor of the denominator, and the product converges
(`Multipliable`). `θ ∈ ℝ`, `c ∈ ℂ` arbitrary; `K ≥ 0` is not needed. `Li₂` in `S_θ` is the
principal dilogarithm `V189.Li2c` on `ℂ ∖ [1, ∞)`. -/
theorem n50_lemmaP348 {K : ℝ} (θ : ℝ) (c : ℂ) {τ : ℂ} (hτ : 0 < τ.re)
    (hIm : |τ.im| ≤ K * ‖τ‖ ^ 2) (h1 : ‖τ‖ ≤ 1 / 20) (h2 : K * ‖τ‖ ≤ 1 / 20) {κ : ℂ}
    (hu : (-1 / 20 ≤ (τ * κ).re ∧ |(τ * κ).im| ≤ 1.25) ∨ 1 / 2 ≤ (τ * κ).re) :
    (∀ m : ℕ, 1 + cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ)) ≠ 0) ∧
    Multipliable (n50_p348_fac τ κ) ∧
    ∃ E : ℂ, ‖E‖ ≤ 3 * ‖τ‖ ∧
      n50_p348_f θ c τ κ = cexp (n50_p348_S θ (τ * κ) / τ - c * (τ * κ) + E) := by
  set u := τ * κ with hu_def
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  have hy : cexp (-2 * τ * κ) = cexp (-2 * u) := by rw [hu_def]; ring_nf
  have hlo := fun (t : ℝ) (ht : 0 ≤ t) ↦ n50_p348_lower hτ hIm h2 hu ht
  have hlo1 := fun (t : ℝ) (ht : 0 ≤ t) ↦
    n50_p348_lower (u := 0) hτ hIm h2 (Or.inl ⟨by norm_num, by norm_num⟩) ht
  simp only [mul_zero, Complex.exp_zero] at hlo1
  have hne : ∀ t : ℝ, 0 ≤ t → 1 + cexp (-2 * u) * cexp (-(τ * t)) ≠ 0 := fun t ht h ↦ by
    have := (hlo t ht).2; rw [h, norm_zero] at this; norm_num at this
  have hne1 : ∀ t : ℝ, 0 ≤ t → 1 + 1 * cexp (-(τ * t)) ≠ 0 := fun t ht h ↦ by
    have := (hlo1 t ht).2; rw [h, norm_zero] at this; norm_num at this
  have hpole : ∀ m : ℕ, 1 + cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ)) ≠ 0 := fun m ↦ by
    rw [hy, n50_p348_exp_odd]; exact hne _ (by positivity)
  obtain ⟨E1, hE1, hs1⟩ := n50_p348_sum (y := 1) one_ne_zero hτ
    (fun t ht ↦ (hlo1 t ht).1)
    (fun t ht ↦ (hlo1 t ht).2)
  obtain ⟨Ey, hEy, hsy⟩ := n50_p348_sum (y := cexp (-2 * u)) (Complex.exp_ne_zero _) hτ
    (fun t ht ↦ (hlo t ht).1) (fun t ht ↦ (hlo t ht).2)
  have hprod := (hs1.sub hsy).cexp
  have hfac : (cexp ∘ fun m : ℕ ↦ n50_p348_G 1 τ (2 * m + 1) - n50_p348_G (cexp (-2 * u)) τ
      (2 * m + 1)) = n50_p348_fac τ κ := by
    funext m
    have hm : (0 : ℝ) ≤ 2 * m + 1 := by positivity
    simp only [Function.comp, n50_p348_G, n50_p348_fac]
    rw [Complex.exp_sub, Complex.exp_log (hne1 _ hm), Complex.exp_log (hne _ hm), hy,
      n50_p348_exp_odd, one_mul]
  rw [hfac] at hprod
  refine ⟨hpole, hprod.multipliable, E1 - Ey, ?_, ?_⟩
  · -- the constant
    set x := τ.re
    obtain ⟨-, hx⟩ := n50_p348_tau hτ hIm h2
    have hxτ : x ≤ ‖τ‖ := re_le_norm τ
    set D := 1 - Real.exp (-2 * x) with hD_def
    have hD : 2 * x ≤ D * (1 + 2 * x) := by
      have e1 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
      have := Real.add_one_le_exp (2 * x)
      nlinarith [Real.exp_pos (-2 * x)]
    have hD0 : 0 < D := by nlinarith
    have hyn : ‖cexp (-2 * u)‖ ≤ 1.2 := by
      rw [Complex.norm_exp]
      have e1 : Real.exp (-0.1) * Real.exp 0.1 = 1 := by rw [← Real.exp_add]; norm_num
      have h01 := Real.add_one_le_exp (-0.1)
      have : Real.exp 0.1 ≤ 1.2 := by nlinarith [Real.exp_pos 0.1]
      refine (Real.exp_le_exp.2 ?_).trans this
      simp only [mul_re, neg_re, re_ofNat, im_ofNat, neg_im]
      rcases hu with ⟨h, -⟩ | h <;> linarith
    calc ‖E1 - Ey‖ ≤ ‖E1‖ + ‖Ey‖ := norm_sub_le _ _
      _ ≤ 4 / 3 * ‖τ‖ ^ 2 * ‖(1 : ℂ)‖ / D + 4 / 3 * ‖τ‖ ^ 2 * ‖cexp (-2 * u)‖ / D :=
          add_le_add hE1 hEy
      _ ≤ 4 / 3 * ‖τ‖ ^ 2 * 2.2 / D := by
          rw [← add_div, norm_one]
          gcongr
          nlinarith [sq_nonneg ‖τ‖]
      _ ≤ 3 * ‖τ‖ := by
          rw [div_le_iff₀ hD0]
          nlinarith [norm_nonneg τ, mul_le_mul_of_nonneg_left hD (norm_nonneg τ)]
  · rw [n50_p348_f, hprod.tprod_eq, ← Complex.exp_add]
    congr 1
    rw [N46.n46_Li2c_neg_one, n50_p348_S, hu_def]
    field_simp
    ring

end MockTheta.N50
