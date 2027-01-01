module

public import MockTheta.LemmaP184
public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.QPochhammerExpLower
import Mathlib.Tactic

/-!
# v227 Lemma P288: the integral forms of `K₊`, `K₋`, `K₊ + i·K₋`

Notation of v227: `q = e^{−τ}`, `Q = e^{−2τ}`, `p = e^{−π²/τ}`, `û = u + π/2`, `z = e^{iû}`,
`z̃₀ = e^{−πû/τ}` (`n76_zt`), `c₀ = (2πτ)^{−1/2}e^{τ/8}` (`n76_cz0`),
`𝔦_c(u) = e^{−u²/(2τ)}e^{iu/2}/(c·e^{iu}; Q)_∞` (`n76_ic`, `𝔦 = 𝔦_i`), `𝔐 = 𝔦·(z̃₀; p²)_∞`,
`𝔑 = 𝔐/z̃₀`. `H` is the line `Im u = Re τ/2`, `∫_H F = ∫_ℝ F(x + i·Re τ/2) dx` (`n76_intH`).
`g_c(τ) = MockTheta.V189.gc c τ`. The dual series: `e₁, o₁` the parts with even and odd `n` of
`Σ_n iⁿp^{n(n+1)/2}/(p²; p²)_n`, `e₂, o₂` those of `Σ_n iⁿp^{n(n+3)/2}/(p²; p²)_n`
(`n76_e1`, `n76_o1`, `n76_e2`, `n76_o2`), `K₊ = e₂g_i + o₂g_{−i}`, `K₋ = o₁g_i + e₁g_{−i}`.

The proof is the text's: Lemma P184 (`MockTheta.V189.lemmaP184`) moved to `H`, the translation
`u ↦ u − nπ`, Euler's expansion of `(z̃₀p²; p²)_∞` (`QSeries.Analytic.hasSum_qPochhammerInf_euler'`)
integrated term by term, and the translation `u ↦ u − 2π` for (c).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 QSeries.Analytic

/-! ### Definitions -/

/-- `𝔦_c(u) = e^{−u²/(2τ)}·e^{iu/2}/(c·e^{iu}; Q)_∞`, `Q = e^{−2τ}`. -/
def n76_ic (c τ u : ℂ) : ℂ :=
  cexp (-u ^ 2 / (2 * τ)) * cexp (I * u / 2) / qPochhammerInf (c * cexp (I * u)) (cexp (-2 * τ))

/-- `z̃₀ = e^{−πû/τ}`, `û = u + π/2`. -/
def n76_zt (τ u : ℂ) : ℂ := cexp (-(π * (u + π / 2)) / τ)

/-- `c₀ = (2πτ)^{−1/2}e^{τ/8}`. -/
def n76_cz0 (τ : ℂ) : ℂ := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)

/-- The dual nome `p = e^{−π²/τ}`. -/
def n76_p (τ : ℂ) : ℂ := cexp (-(π : ℂ) ^ 2 / τ)

/-- `p² = e^{−2π²/τ}`. -/
def n76_p2 (τ : ℂ) : ℂ := cexp (-(2 * π ^ 2) / τ)

/-- `∫_H F = ∫_ℝ F(x + i·Re τ/2) dx`. -/
def n76_intH (τ : ℂ) (F : ℂ → ℂ) : ℂ := ∫ x : ℝ, F (x + I * (τ.re / 2))

/-- The terms `iⁿp^{n(n+2s+1)/2}/(p²; p²)_n` of the dual series (`s = 0`: `G(i; p)`, `s = 1`:
`G(ip; p)`). -/
def n76_dt (s : ℕ) (τ : ℂ) (n : ℕ) : ℂ :=
  I ^ n * cexp (-((π : ℂ) ^ 2 / τ) * ((n : ℂ) * (n + 2 * s + 1) / 2)) / pochQ (n76_p2 τ) n

/-- `e₁(p)`. -/
def n76_e1 (τ : ℂ) : ℂ := ∑' n : ℕ, if Even n then n76_dt 0 τ n else 0
/-- `o₁(p)`. -/
def n76_o1 (τ : ℂ) : ℂ := ∑' n : ℕ, if Even n then 0 else n76_dt 0 τ n
/-- `e₂(p)`. -/
def n76_e2 (τ : ℂ) : ℂ := ∑' n : ℕ, if Even n then n76_dt 1 τ n else 0
/-- `o₂(p)`. -/
def n76_o2 (τ : ℂ) : ℂ := ∑' n : ℕ, if Even n then 0 else n76_dt 1 τ n

/-- `K₊ = e₂(p)·g_i(τ) + o₂(p)·g_{−i}(τ)`. -/
def n76_Kp (τ : ℂ) : ℂ := n76_e2 τ * gc I τ + n76_o2 τ * gc (-I) τ
/-- `K₋ = o₁(p)·g_i(τ) + e₁(p)·g_{−i}(τ)`. -/
def n76_Km (τ : ℂ) : ℂ := n76_o1 τ * gc I τ + n76_e1 τ * gc (-I) τ

/-- `𝔐 = 𝔦·(z̃₀; p²)_∞`. -/
def n76_M (τ u : ℂ) : ℂ := n76_ic I τ u * qPochhammerInf (n76_zt τ u) (n76_p2 τ)
/-- `𝔑 = 𝔐/z̃₀`. -/
def n76_N (τ u : ℂ) : ℂ := n76_M τ u / n76_zt τ u

/-! ### Elementary facts -/

lemma n76_re_inv_pos {τ : ℂ} (hτ : 0 < τ.re) : 0 < (1 / τ).re := by
  rw [one_div, inv_re]; exact div_pos hτ (normSq_pos.2 fun h ↦ by simp [h] at hτ)

lemma n76_tau_ne {τ : ℂ} (hτ : 0 < τ.re) : τ ≠ 0 := fun h ↦ by simp [h] at hτ

lemma n76_norm_Q {τ : ℂ} (hτ : 0 < τ.re) : ‖cexp (-2 * τ)‖ < 1 := norm_Q_lt hτ

/-- `ρ = Re(π²/τ) > 0`, `‖p‖ = e^{−ρ}`. -/
lemma n76_rho_pos {τ : ℂ} (hτ : 0 < τ.re) : 0 < ((π : ℂ) ^ 2 / τ).re := by
  have h := n76_re_inv_pos hτ
  rw [div_eq_mul_one_div, ← ofReal_pow, re_ofReal_mul]
  exact mul_pos (by positivity) h

lemma n76_norm_p2 {τ : ℂ} (hτ : 0 < τ.re) :
    ‖n76_p2 τ‖ = Real.exp (-(2 * ((π : ℂ) ^ 2 / τ).re)) := by
  rw [n76_p2, norm_exp]; congr 1
  rw [show -(2 * (π : ℂ) ^ 2) / τ = -(2 * ((π : ℂ) ^ 2 / τ)) by ring]
  simp

lemma n76_norm_p2_lt {τ : ℂ} (hτ : 0 < τ.re) : ‖n76_p2 τ‖ < 1 := by
  rw [n76_norm_p2 hτ, Real.exp_lt_one_iff]; linarith [n76_rho_pos hτ]

lemma n76_c0_ne {τ : ℂ} (hτ : 0 < τ.re) : n76_cz0 τ ≠ 0 := by
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro h
  have := ((cpow_eq_zero_iff _ _).1 h).1
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) (n76_tau_ne hτ) this

lemma n76_pochQ_eq (q : ℂ) (n : ℕ) : qPochhammer q q n = pochQ q n := by
  unfold qPochhammer pochQ
  exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']

/-! ### `𝔦_c` on `H` -/

/-- The point `x + i·Re τ/2` of `H`. -/
abbrev n76_w (τ : ℂ) (x : ℝ) : ℂ := x + I * (τ.re / 2)

lemma n76_ic_cont {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    Continuous fun x : ℝ ↦ n76_ic c τ (n76_w τ x) := by
  have hQ := n76_norm_Q hτ
  have hne : ∀ x : ℝ, qPochhammerInf (c * cexp (I * n76_w τ x)) (cexp (-2 * τ)) ≠ 0 := by
    intro x h
    have hn : ‖c * cexp (I * n76_w τ x)‖ < 1 := by
      rw [norm_mul, hc, one_mul, norm_exp]
      simp only [n76_w, mul_add, add_re, mul_re, I_re, ofReal_re, I_im, ofReal_im, mul_zero,
        sub_zero, zero_mul, mul_im, zero_add, one_mul, add_im, ofReal_im]
      rw [Real.exp_lt_one_iff]
      norm_num
      linarith
    have := norm_qPochhammerInf_ge_exp_of_le (le_refl _) hn (le_refl _) hQ
    rw [h, norm_zero] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  unfold n76_ic
  refine Continuous.div (by fun_prop) ?_ hne
  exact (differentiable_qPochhammerInf hQ).continuous.comp (by fun_prop)

/-- `𝔦_c` is bounded by a Gaussian on `H`: `𝔦_c(x + ia) = e^{−(x+ia)²/(2τ)}·h(x)` with `h`
bounded and continuous. -/
lemma n76_ic_integrable {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    Integrable fun x : ℝ ↦ n76_ic c τ (n76_w τ x) := by
  have hQ := n76_norm_Q hτ
  set a : ℝ := τ.re / 2 with ha
  set α : ℝ := Real.exp (-a) with hα
  have hα1 : α < 1 := by rw [hα, Real.exp_lt_one_iff]; linarith
  set m : ℝ := Real.exp (-(α / ((1 - α) * (1 - ‖cexp (-2 * τ)‖)))) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hnorm : ∀ x : ℝ, ‖c * cexp (I * n76_w τ x)‖ = α := fun x ↦ by
    rw [norm_mul, hc, one_mul, norm_exp, hα]
    congr 1
    simp [n76_w, ha, mul_add]
  have hlow : ∀ x : ℝ, m ≤ ‖qPochhammerInf (c * cexp (I * n76_w τ x)) (cexp (-2 * τ))‖ :=
    fun x ↦ norm_qPochhammerInf_ge_exp_of_le (hnorm x).le hα1 (le_refl _) hQ
  set h : ℝ → ℂ := fun x ↦ cexp (I * n76_w τ x / 2) /
    qPochhammerInf (c * cexp (I * n76_w τ x)) (cexp (-2 * τ)) with hh
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := n76_re_inv_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  have hG := integrable_cexp_quadratic' hb (-(I * a / τ)) (-(I * a) ^ 2 / (2 * τ))
  have heq : (fun x : ℝ ↦ n76_ic c τ (n76_w τ x)) = fun x ↦ h x *
      cexp (-(1 / (2 * τ)) * (x : ℂ) ^ 2 + -(I * a / τ) * x + -(I * a) ^ 2 / (2 * τ)) := by
    funext x
    simp only [n76_ic, hh, n76_w]
    rw [show -((x : ℂ) + I * (τ.re / 2)) ^ 2 / (2 * τ) = -(1 / (2 * τ)) * (x : ℂ) ^ 2 +
      -(I * a / τ) * x + -(I * a) ^ 2 / (2 * τ) by rw [ha]; push_cast; field_simp; ring]
    ring
  rw [heq]
  refine hG.bdd_mul (c := 1 / m) ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hc' := n76_ic_cont hc hτ
    have hne : ∀ x : ℝ, qPochhammerInf (c * cexp (I * n76_w τ x)) (cexp (-2 * τ)) ≠ 0 :=
      fun x h0 ↦ by have := hlow x; rw [h0, norm_zero] at this; linarith
    refine Continuous.aestronglyMeasurable ?_
    exact Continuous.div (by fun_prop)
      ((differentiable_qPochhammerInf hQ).continuous.comp (by fun_prop)) hne
  · simp only [hh, norm_div]
    have h1 : ‖cexp (I * n76_w τ x / 2)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff]
      simp only [n76_w, mul_add, add_div, add_re, div_ofNat_re, mul_re, I_re, ofReal_re,
        I_im, ofReal_im, mul_zero, sub_zero, zero_mul]
      norm_num
      linarith
    calc ‖cexp (I * n76_w τ x / 2)‖ / ‖qPochhammerInf (c * cexp (I * n76_w τ x))
          (cexp (-2 * τ))‖ ≤ 1 / m := div_le_div₀ zero_le_one h1 hm0 (hlow x)

/-- `∫_H 𝔦_c = c₀^{−1}·g_c(τ)` (Lemma P184 of v189 moved to `H`). -/
lemma n76_int_ic {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    n76_intH τ (n76_ic c τ) = (n76_cz0 τ)⁻¹ * gc c τ := by
  have hQ := n76_norm_Q hτ
  obtain ⟨h1, h2⟩ := lemmaP184 hc hτ
  have hpt : ∀ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹ =
      cexp (τ / 8) * n76_ic c τ (((u - τ.im / 2 : ℝ) : ℂ) + I * (τ.re / 2)) := fun u ↦ by
    rw [h2 u]
    have e : (((u - τ.im / 2 : ℝ) : ℂ) + I * (τ.re / 2)) = (u : ℂ) + I * τ / 2 := by
      apply Complex.ext <;> simp <;> ring
    rw [e, n76_ic, (hasProd_qPochhammerInf (c * cexp (I * ((u : ℂ) + I * τ / 2))) hQ).tprod_eq]
    simp only [div_eq_mul_inv]
    ring_nf
  simp_rw [hpt] at h1
  rw [integral_const_mul] at h1
  have h3 : (∫ u : ℝ, n76_ic c τ (((u - τ.im / 2 : ℝ) : ℂ) + I * (τ.re / 2))) =
      n76_intH τ (n76_ic c τ) := by
    rw [n76_intH]
    exact integral_sub_right_eq_self (fun x : ℝ ↦ n76_ic c τ ((x : ℂ) + I * (τ.re / 2))) _
  rw [h3, ← mul_assoc] at h1
  rw [h1, ← n76_cz0, inv_mul_cancel_left₀ (n76_c0_ne hτ)]

/-! ### The translation by `nπ` -/

lemma n76_exp_neg_pi_I : cexp (-(π * I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

lemma n76_exp_neg_half_pi_I : cexp (-(π / 2 * I)) = -I := by
  rw [Complex.exp_neg, show (π : ℂ) / 2 * I = (π / 2 : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I]
  simp [← ofReal_cos, ← ofReal_sin]

/-- `𝔦(u − nπ)·z̃₀(u − nπ)ⁿ = (−i)ⁿ·p^{−n(n−1)/2}·𝔦_{i(−1)ⁿ}(u)`. -/
lemma n76_shift_n {τ : ℂ} (hτ : τ ≠ 0) (n : ℕ) (u : ℂ) :
    n76_ic I τ (u - n * π) * n76_zt τ (u - n * π) ^ n =
      (-I) ^ n * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2)) *
        n76_ic (I * (-1) ^ n) τ u := by
  have harg : I * cexp (I * (u - n * π)) = I * (-1) ^ n * cexp (I * u) := by
    rw [show I * (u - n * π) = I * u + n * (-(π * I)) by ring, Complex.exp_add,
      Complex.exp_nat_mul, n76_exp_neg_pi_I]; ring
  have hmI : (-I) ^ n = cexp (n * (-(π / 2 * I))) := by
    rw [Complex.exp_nat_mul, n76_exp_neg_half_pi_I]
  simp only [n76_ic, n76_zt]
  rw [harg, hmI, ← Complex.exp_nat_mul]
  have e1 : cexp (-(u - n * π) ^ 2 / (2 * τ)) * cexp (I * (u - n * π) / 2) *
      cexp (n * (-(π * (u - n * π + π / 2)) / τ)) =
      cexp (n * (-(π / 2 * I))) * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2)) *
        (cexp (-u ^ 2 / (2 * τ)) * cexp (I * u / 2)) := by
    simp only [← Complex.exp_add]
    congr 1
    field_simp
    ring
  calc _ = cexp (-(u - n * π) ^ 2 / (2 * τ)) * cexp (I * (u - n * π) / 2) *
        cexp (n * (-(π * (u - n * π + π / 2)) / τ)) /
          qPochhammerInf (I * (-1) ^ n * cexp (I * u)) (cexp (-2 * τ)) := by ring
    _ = _ := by rw [e1]; ring

/-- The translation on `H`: `𝔦(w)z̃₀(w)ⁿ = (−i)ⁿp^{−n(n−1)/2}·𝔦_{i(−1)ⁿ}(w + nπ)`. -/
lemma n76_ptE {τ : ℂ} (hτ0 : τ ≠ 0) (n : ℕ) (x : ℝ) :
    n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n =
      (-I) ^ n * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2)) *
        n76_ic (I * (-1) ^ n) τ (n76_w τ (x + n * π)) := by
  have e : n76_w τ x = n76_w τ (x + n * π) - n * π := by simp only [n76_w]; push_cast; ring
  rw [e, n76_shift_n hτ0]

/-- **(a)**: `𝔦·z̃₀ⁿ` is integrable on `H` and
`∫_H 𝔦·z̃₀ⁿ = (−i)ⁿp^{−n(n−1)/2}c₀^{−1}g_{i(−1)ⁿ}`. -/
theorem n76_P288a {τ : ℂ} (hτ : 0 < τ.re) (n : ℕ) :
    Integrable (fun x : ℝ ↦ n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n) ∧
    n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ n) =
      (-I) ^ n * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2)) * (n76_cz0 τ)⁻¹ *
        gc (I * (-1) ^ n) τ := by
  have hτ0 := n76_tau_ne hτ
  have hc : ‖I * (-1 : ℂ) ^ n‖ = 1 := by simp
  set K : ℂ := (-I) ^ n * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2)) with hK
  have hpt : ∀ x : ℝ, n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n =
      K * n76_ic (I * (-1) ^ n) τ (n76_w τ (x + n * π)) := n76_ptE hτ0 n
  have hfun : (fun x : ℝ ↦ n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n) =
      fun x ↦ K * n76_ic (I * (-1) ^ n) τ (n76_w τ (x + n * π)) := funext hpt
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact ((n76_ic_integrable hc hτ).comp_add_right _).const_mul K
  · rw [n76_intH]
    simp_rw [hfun]
    rw [integral_const_mul, integral_add_right_eq_self
      (fun x : ℝ ↦ n76_ic (I * (-1) ^ n) τ (n76_w τ x)) (n * π)]
    have := n76_int_ic hc hτ
    rw [n76_intH] at this
    rw [this]; ring

/-! ### Term-by-term integration -/

/-- `‖e^{z·r}‖ = e^{Re z·r}` for real `r`. -/
lemma n76_norm_exp_real (z : ℂ) (r : ℝ) : ‖cexp (z * r)‖ = Real.exp (z.re * r) := by
  rw [norm_exp, mul_comm, re_ofReal_mul, mul_comm]

/-- The constant of the translation, `‖(−i)ⁿp^{−n(n−1)/2}‖ = e^{ρn(n−1)/2}`. -/
lemma n76_norm_K {τ : ℂ} (n : ℕ) :
    ‖(-I) ^ n * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2))‖ =
      Real.exp (((π : ℂ) ^ 2 / τ).re * ((n : ℝ) * (n - 1) / 2)) := by
  rw [norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul,
    show ((n : ℂ) * (n - 1) / 2) = (((n : ℝ) * (n - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    n76_norm_exp_real]

/-- The `L¹` norms of `𝔦·z̃₀ⁿ` on `H`. -/
lemma n76_L1 {τ : ℂ} (hτ : 0 < τ.re) : ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ,
    ∫ x : ℝ, ‖n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n‖ ≤
      L * Real.exp (((π : ℂ) ^ 2 / τ).re * ((n : ℝ) * (n - 1) / 2)) := by
  have hτ0 := n76_tau_ne hτ
  set L : ℝ := (∫ x : ℝ, ‖n76_ic I τ (n76_w τ x)‖) + ∫ x : ℝ, ‖n76_ic (-I) τ (n76_w τ x)‖
  have h1 : 0 ≤ ∫ x : ℝ, ‖n76_ic I τ (n76_w τ x)‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ x : ℝ, ‖n76_ic (-I) τ (n76_w τ x)‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨L, by positivity, fun n ↦ ?_⟩
  have hfun : (fun x : ℝ ↦ ‖n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n‖) =
      fun x ↦ Real.exp (((π : ℂ) ^ 2 / τ).re * ((n : ℝ) * (n - 1) / 2)) *
        ‖n76_ic (I * (-1) ^ n) τ (n76_w τ (x + n * π))‖ := by
    funext x
    rw [n76_ptE hτ0, norm_mul, n76_norm_K]
  rw [hfun, integral_const_mul, integral_add_right_eq_self
    (fun x : ℝ ↦ ‖n76_ic (I * (-1) ^ n) τ (n76_w τ x)‖) (n * π), mul_comm]
  gcongr
  rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h]
  · rw [mul_one]; linarith
  · rw [mul_neg_one]; linarith

/-- Term-by-term integration over `H` of `𝔦·Σ_i b_i z̃₀^{m_i}`. -/
lemma n76_int_series {ι : Type*} [Countable ι] {τ : ℂ} (hτ : 0 < τ.re) (b : ι → ℂ) (m : ι → ℕ)
    (S : ℂ → ℂ) (hS : ∀ x : ℝ, HasSum (fun i ↦ b i * n76_zt τ (n76_w τ x) ^ m i) (S (n76_w τ x)))
    (hb : Summable fun i ↦ ‖b i‖ *
      Real.exp (((π : ℂ) ^ 2 / τ).re * ((m i : ℝ) * (m i - 1) / 2))) :
    HasSum (fun i ↦ b i * n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ m i))
      (n76_intH τ (fun u ↦ n76_ic I τ u * S u)) := by
  obtain ⟨L, hL0, hL⟩ := n76_L1 hτ
  set F : ι → ℝ → ℂ := fun i x ↦ b i * (n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ m i)
  have hFi : ∀ i, Integrable (F i) := fun i ↦ ((n76_P288a hτ (m i)).1).const_mul (b i)
  have hsum : Summable fun i ↦ ∫ x, ‖F i x‖ := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (hb.mul_left L)
    simp only [F]
    rw [show (fun x : ℝ ↦ ‖b i * (n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ m i)‖) =
      fun x ↦ ‖b i‖ * ‖n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ m i‖ from
        funext fun x ↦ norm_mul _ _, integral_const_mul]
    calc ‖b i‖ * ∫ x, ‖n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ m i‖
        ≤ ‖b i‖ * (L * Real.exp (((π : ℂ) ^ 2 / τ).re * ((m i : ℝ) * (m i - 1) / 2))) := by
          gcongr
          exact hL (m i)
      _ = L * (‖b i‖ * Real.exp (((π : ℂ) ^ 2 / τ).re * ((m i : ℝ) * (m i - 1) / 2))) := by
          ring
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have e1 : ∀ i, ∫ x, F i x = b i * n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ m i) :=
    fun i ↦ by simp only [F]; rw [integral_const_mul]; rfl
  have e2 : (fun x ↦ ∑' i, F i x) = fun x ↦ n76_ic I τ (n76_w τ x) * S (n76_w τ x) := by
    funext x
    have := ((hS x).mul_left (n76_ic I τ (n76_w τ x))).tsum_eq
    rw [← this]
    exact tsum_congr fun i ↦ by simp only [F]; ring
  simp_rw [e1] at h
  rw [e2] at h
  exact h

/-! ### The dual series -/

lemma n76_norm_dt_le {τ : ℂ} (hτ : 0 < τ.re) (s n : ℕ) :
    ‖n76_dt s τ n‖ ≤ Real.exp (‖n76_p2 τ‖ / (1 - ‖n76_p2 τ‖) ^ 2) *
      Real.exp (-((π : ℂ) ^ 2 / τ).re) ^ n := by
  have hρ := n76_rho_pos hτ
  rw [n76_dt, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul,
    show -((π : ℂ) ^ 2 / τ) * ((n : ℂ) * (n + 2 * s + 1) / 2) =
      -((π : ℂ) ^ 2 / τ) * (((n : ℝ) * (n + 2 * s + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    n76_norm_exp_real, mul_comm]
  refine mul_le_mul (norm_inv_pochQ_le (n76_norm_p2_lt hτ) n) ?_ (Real.exp_pos _).le
    (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, Real.exp_le_exp, neg_re]
  have hn : (n : ℝ) ≤ (n : ℝ) * (n + 2 * s + 1) / 2 := by
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : (0 : ℝ) ≤ s := s.cast_nonneg
    have hkk : (0 : ℝ) ≤ n * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith [mul_nonneg h0 h1]
  have := mul_le_mul_of_nonneg_left hn hρ.le
  linarith

lemma n76_summable_dt {τ : ℂ} (hτ : 0 < τ.re) (s : ℕ) : Summable fun n ↦ ‖n76_dt s τ n‖ := by
  have hρ := n76_rho_pos hτ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n76_norm_dt_le hτ s)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _)
  rw [Real.exp_lt_one_iff]; linarith

/-- The split by parity: `Σ_n t_n·g_{c(−1)ⁿ} = (Σ_{n even} t_n)·g_c + (Σ_{n odd} t_n)·g_{−c}`. -/
lemma n76_parity {τ : ℂ} (hτ : 0 < τ.re) (s : ℕ) (c : ℂ) :
    HasSum (fun n ↦ n76_dt s τ n * gc (c * (-1) ^ n) τ)
      ((∑' n : ℕ, if Even n then n76_dt s τ n else 0) * gc c τ +
        (∑' n : ℕ, if Even n then 0 else n76_dt s τ n) * gc (-c) τ) := by
  have hs := n76_summable_dt hτ s
  have hE : Summable fun n : ℕ ↦ if Even n then n76_dt s τ n else 0 :=
    Summable.of_norm_bounded hs fun n ↦ by split_ifs <;> simp
  have hO : Summable fun n : ℕ ↦ if Even n then 0 else n76_dt s τ n :=
    Summable.of_norm_bounded hs fun n ↦ by split_ifs <;> simp
  refine ((hE.hasSum.mul_right (gc c τ)).add (hO.hasSum.mul_right (gc (-c) τ))).congr_fun
    fun n ↦ ?_
  rcases Nat.even_or_odd n with h | h
  · simp [h, h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.2 h, h.neg_one_pow]

/-! ### The coefficients -/

lemma n76_coef_p {τ : ℂ} (hτ : τ ≠ 0) (k : ℕ) :
    eulerCoeff (n76_p2 τ) k * n76_p2 τ ^ k *
        ((-I) ^ k * cexp ((π : ℂ) ^ 2 / τ * ((k : ℂ) * (k - 1) / 2))) = n76_dt 1 τ k := by
  rw [eulerCoeff, n76_pochQ_eq, n76_dt, n76_p2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Nat.cast_choose_two]
  have e : (-1 : ℂ) ^ k * (-I) ^ k = I ^ k := by rw [← mul_pow]; norm_num
  have e2 : cexp ((k : ℂ) * (k - 1) / 2 * (-(2 * π ^ 2) / τ)) * cexp (k * (-(2 * π ^ 2) / τ)) *
      cexp ((π : ℂ) ^ 2 / τ * ((k : ℂ) * (k - 1) / 2)) =
      cexp (-((π : ℂ) ^ 2 / τ) * ((k : ℂ) * (k + 2 * (1 : ℕ) + 1) / 2)) := by
    simp only [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [← e, ← e2]
  ring

lemma n76_coef_m {τ : ℂ} (hτ : τ ≠ 0) (k : ℕ) :
    I * eulerCoeff (n76_p2 τ) k * n76_p2 τ ^ k *
        ((-I) ^ (k + 1) * cexp ((π : ℂ) ^ 2 / τ * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) - 1) / 2))) =
      n76_dt 0 τ k := by
  rw [eulerCoeff, n76_pochQ_eq, n76_dt, n76_p2, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    Nat.cast_choose_two]
  have e : I * ((-1 : ℂ) ^ k * (-I) ^ (k + 1)) = I ^ k := by
    calc _ = ((-1 : ℂ) ^ k * (-I) ^ k) * (I * -I) := by ring
      _ = I ^ k := by
        rw [← mul_pow, show (-1 : ℂ) * -I = I by ring,
          show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], mul_one]
  have e2 : cexp ((k : ℂ) * (k - 1) / 2 * (-(2 * π ^ 2) / τ)) * cexp (k * (-(2 * π ^ 2) / τ)) *
      cexp ((π : ℂ) ^ 2 / τ * (((k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) - 1) / 2)) =
      cexp (-((π : ℂ) ^ 2 / τ) * ((k : ℂ) * (k + 2 * (0 : ℕ) + 1) / 2)) := by
    simp only [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [← e, ← e2]
  ring

/-! ### Part (b) -/

lemma n76_summable_coef {τ : ℂ} (hτ : 0 < τ.re) {d : ℕ} (hd : d ≤ 1) :
    Summable fun k : ℕ ↦ ‖eulerCoeff (n76_p2 τ) k * n76_p2 τ ^ k‖ *
      Real.exp (((π : ℂ) ^ 2 / τ).re * (((k + d : ℕ) : ℝ) * ((k + d : ℕ) - 1) / 2)) := by
  have hρ := n76_rho_pos hτ
  set ρ := ((π : ℂ) ^ 2 / τ).re with hρdef
  have hp := n76_norm_p2_lt hτ
  have hP0 : 0 < qPochhammerInf ‖n76_p2 τ‖ ‖n76_p2 τ‖ := qPochhammerInf_norm_pos hp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos (-ρ)).le
      (by rw [Real.exp_lt_one_iff]; linarith)).div_const (qPochhammerInf ‖n76_p2 τ‖ ‖n76_p2 τ‖))
  have h1 := norm_eulerCoeff_mul_le hp (le_refl ‖n76_p2 τ‖) k
  have hpow : ∀ j : ℕ, ‖n76_p2 τ‖ ^ j = Real.exp (j * -(2 * ρ)) := fun j ↦ by
    rw [n76_norm_p2 hτ, ← Real.exp_nat_mul]
  rw [hpow, hpow, ← Real.exp_add, Nat.cast_choose_two] at h1
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hkk : (0 : ℝ) ≤ k * (k - 1) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  calc _ ≤ Real.exp (((k : ℝ) * (k - 1) / 2) * -(2 * ρ) + k * -(2 * ρ)) /
        qPochhammerInf ‖n76_p2 τ‖ ‖n76_p2 τ‖ *
        Real.exp (ρ * (((k + d : ℕ) : ℝ) * ((k + d : ℕ) - 1) / 2)) := by gcongr
    _ = Real.exp (((k : ℝ) * (k - 1) / 2) * -(2 * ρ) + k * -(2 * ρ) +
        ρ * (((k + d : ℕ) : ℝ) * ((k + d : ℕ) - 1) / 2)) /
          qPochhammerInf ‖n76_p2 τ‖ ‖n76_p2 τ‖ := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
    _ ≤ Real.exp (-ρ) ^ k / qPochhammerInf ‖n76_p2 τ‖ ‖n76_p2 τ‖ := by
        gcongr
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        interval_cases d
        · push_cast; nlinarith [mul_nonneg hρ.le hkk, mul_nonneg hρ.le hk]
        · push_cast; nlinarith [mul_nonneg hρ.le hkk, mul_nonneg hρ.le hk]

/-- The `K₊` series. -/
lemma n76_hasSum_Kp {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun k : ℕ ↦ eulerCoeff (n76_p2 τ) k * n76_p2 τ ^ k *
        n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ k)) ((n76_cz0 τ)⁻¹ * n76_Kp τ) := by
  have h := (n76_parity hτ 1 I).mul_left (n76_cz0 τ)⁻¹
  refine h.congr_fun fun k ↦ ?_
  rw [(n76_P288a hτ k).2, ← n76_coef_p (n76_tau_ne hτ) k]
  ring

/-- The `K₋` series. -/
lemma n76_hasSum_Km {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun k : ℕ ↦ I * eulerCoeff (n76_p2 τ) k * n76_p2 τ ^ k *
        n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ (k + 1))) ((n76_cz0 τ)⁻¹ * n76_Km τ) := by
  have h := (n76_parity hτ 0 (-I)).mul_left (n76_cz0 τ)⁻¹
  rw [neg_neg] at h
  have e : n76_Km τ = n76_e1 τ * gc (-I) τ + n76_o1 τ * gc I τ := by rw [n76_Km]; ring
  rw [e]
  refine h.congr_fun fun k ↦ ?_
  have hg : I * (-1 : ℂ) ^ (k + 1) = -I * (-1) ^ k := by ring
  rw [(n76_P288a hτ (k + 1)).2, hg, ← n76_coef_m (n76_tau_ne hτ) k]
  ring

/-- **(b)** of Lemma P288. -/
theorem n76_P288b {τ : ℂ} (hτ : 0 < τ.re) :
    n76_Kp τ = n76_cz0 τ * n76_intH τ (fun u ↦ n76_ic I τ u *
      qPochhammerInf (n76_zt τ u * n76_p2 τ) (n76_p2 τ)) ∧
    n76_Km τ = n76_cz0 τ * n76_intH τ (fun u ↦ n76_ic I τ u *
      (I * n76_zt τ u * qPochhammerInf (n76_zt τ u * n76_p2 τ) (n76_p2 τ))) ∧
    n76_Kp τ + I * n76_Km τ = n76_cz0 τ * n76_intH τ (n76_M τ) := by
  have hc0 := n76_c0_ne hτ
  have hp := n76_norm_p2_lt hτ
  set p2 := n76_p2 τ with hp2
  have hE : ∀ u : ℂ, HasSum (fun k : ℕ ↦ eulerCoeff p2 k * p2 ^ k * n76_zt τ u ^ k)
      (qPochhammerInf (n76_zt τ u * p2) p2) := fun u ↦
    (hasSum_qPochhammerInf_euler' hp _).congr_fun fun k ↦ by rw [mul_pow]; ring
  have hs0 := n76_summable_coef hτ (d := 0) (by norm_num)
  have hs1 := n76_summable_coef hτ (d := 1) le_rfl
  simp only [add_zero] at hs0
  -- K₊
  have hP := n76_int_series hτ (fun k : ℕ ↦ eulerCoeff p2 k * p2 ^ k) (fun k ↦ k)
    (fun u ↦ qPochhammerInf (n76_zt τ u * p2) p2) (fun x ↦ hE _) hs0
  -- K₋
  have hM := n76_int_series hτ (fun k : ℕ ↦ I * eulerCoeff p2 k * p2 ^ k) (fun k ↦ k + 1)
    (fun u ↦ I * n76_zt τ u * qPochhammerInf (n76_zt τ u * p2) p2)
    (fun x ↦ ((hE _).mul_left (I * n76_zt τ (n76_w τ x))).congr_fun fun k ↦ by ring)
    (by
      refine hs1.congr fun k ↦ ?_
      rw [mul_assoc, norm_mul I, norm_I, one_mul])
  have hKp := hP.unique (n76_hasSum_Kp hτ)
  have hKm := hM.unique (n76_hasSum_Km hτ)
  have eKp : n76_Kp τ = n76_cz0 τ * n76_intH τ (fun u ↦ n76_ic I τ u *
      qPochhammerInf (n76_zt τ u * p2) p2) := by
    rw [hKp, mul_inv_cancel_left₀ hc0]
  have eKm : n76_Km τ = n76_cz0 τ * n76_intH τ (fun u ↦ n76_ic I τ u *
      (I * n76_zt τ u * qPochhammerInf (n76_zt τ u * p2) p2)) := by
    rw [hKm, mul_inv_cancel_left₀ hc0]
  refine ⟨eKp, eKm, ?_⟩
  -- K₊ + i·K₋ over `ℕ ⊕ ℕ`
  set b : ℕ ⊕ ℕ → ℂ := Sum.elim (fun k ↦ eulerCoeff p2 k * p2 ^ k)
    (fun k ↦ -(eulerCoeff p2 k * p2 ^ k)) with hb
  set m : ℕ ⊕ ℕ → ℕ := Sum.elim (fun k ↦ k) (fun k ↦ k + 1) with hm
  have hS : ∀ x : ℝ, HasSum (fun i ↦ b i * n76_zt τ (n76_w τ x) ^ m i)
      (qPochhammerInf (n76_zt τ (n76_w τ x)) p2) := fun x ↦ by
    set z := n76_zt τ (n76_w τ x)
    rw [qPochhammerInf_eq_one_sub_mul _ hp, sub_mul, one_mul, sub_eq_add_neg]
    refine HasSum.sum (f := fun i ↦ b i * z ^ m i) (hE _) ?_
    rw [← neg_mul]
    exact ((hE (n76_w τ x)).mul_left (-z)).congr_fun fun k ↦ by
      simp only [Function.comp_apply, hb, hm, Sum.elim_inr]; ring
  have hbs : Summable fun i ↦ ‖b i‖ *
      Real.exp (((π : ℂ) ^ 2 / τ).re * ((m i : ℝ) * (m i - 1) / 2)) := by
    refine Summable.sum _ ?_ ?_
    · exact hs0
    · exact hs1.congr fun k ↦ by simp [hb, hm, Function.comp] <;> rfl
  have hT := n76_int_series hτ b m (fun u ↦ qPochhammerInf (n76_zt τ u) p2) hS hbs
  have hT2 : HasSum (fun i ↦ b i * n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ m i))
      ((n76_cz0 τ)⁻¹ * n76_Kp τ + I * ((n76_cz0 τ)⁻¹ * n76_Km τ)) := by
    refine HasSum.sum (n76_hasSum_Kp hτ) ?_
    exact ((n76_hasSum_Km hτ).mul_left I).congr_fun fun k ↦ by
      simp only [Function.comp, hb, hm, Sum.elim_inr]
      ring_nf; rw [I_sq]; ring
  have := hT.unique hT2
  rw [show n76_intH τ (n76_M τ) = n76_intH τ (fun u ↦ n76_ic I τ u *
    qPochhammerInf (n76_zt τ u) p2) from rfl, this]
  field_simp

/-- `𝔦(u − 2π)·i·z̃₀(u − 2π)·(z̃₀(u − 2π)p²; p²)_∞ = −i·p·𝔑(u)`. -/
lemma n76_shift_2pi {τ : ℂ} (hτ : τ ≠ 0) (u : ℂ) :
    n76_ic I τ (u - 2 * π) * (I * n76_zt τ (u - 2 * π) *
        qPochhammerInf (n76_zt τ (u - 2 * π) * n76_p2 τ) (n76_p2 τ)) =
      -I * n76_p τ * n76_N τ u := by
  have hz : n76_zt τ (u - 2 * π) * n76_p2 τ = n76_zt τ u := by
    simp only [n76_zt, n76_p2, ← Complex.exp_add]; congr 1; field_simp; ring
  have harg : I * cexp (I * (u - 2 * π)) = I * cexp (I * u) := by
    rw [show I * (u - 2 * π) = I * u - 2 * π * I by ring, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  have hh : cexp (I * (u - 2 * π) / 2) = -cexp (I * u / 2) := by
    rw [show I * (u - 2 * π) / 2 = I * u / 2 + -(π * I) by ring, Complex.exp_add,
      n76_exp_neg_pi_I]; ring
  have hz0 : n76_zt τ u ≠ 0 := Complex.exp_ne_zero _
  have key : cexp (-(u - 2 * π) ^ 2 / (2 * τ)) * n76_zt τ (u - 2 * π) =
      n76_p τ * cexp (-u ^ 2 / (2 * τ)) * (n76_zt τ u)⁻¹ := by
    simp only [n76_zt, n76_p, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; field_simp; ring
  simp only [n76_ic, n76_N, n76_M]
  rw [hz, harg, hh]
  set P := qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))
  set R := qPochhammerInf (n76_zt τ u) (n76_p2 τ)
  calc _ = -(cexp (-(u - 2 * π) ^ 2 / (2 * τ)) * n76_zt τ (u - 2 * π)) * cexp (I * u / 2) *
        I * R / P := by ring
    _ = _ := by rw [key]; ring

/-- **(c)** of Lemma P288: `K₋ = −i·p·c₀·∫_H 𝔑`. -/
theorem n76_P288c {τ : ℂ} (hτ : 0 < τ.re) :
    n76_Km τ = -I * n76_p τ * n76_cz0 τ * n76_intH τ (n76_N τ) := by
  rw [(n76_P288b hτ).2.1, n76_intH, n76_intH,
    ← integral_sub_right_eq_self _ (2 * π)]
  have e : ∀ x : ℝ, ((x - 2 * π : ℝ) : ℂ) + I * (τ.re / 2) = n76_w τ x - 2 * π := fun x ↦ by
    simp [n76_w]; ring
  simp_rw [e, n76_shift_2pi (n76_tau_ne hτ)]
  rw [integral_const_mul]
  ring

/-- **Lemma P288** of v227 (the integral forms of `K₊`, `K₋`, `K₊ + i·K₋`).

Scope: `𝔦 = n76_ic I`, `z̃₀ = n76_zt`, `c₀ = n76_cz0`, `𝔐 = n76_M`, `𝔑 = n76_N`, `p = n76_p`,
`p² = n76_p2`, `(x; r)_∞ = qPochhammerInf x r`, `g_c = MockTheta.V189.gc c`; `∫_H` is the
integral over `x ∈ ℝ` at `x + i·Re τ/2` (`n76_intH`); `K₊ = n76_Kp`, `K₋ = n76_Km` with `e₁, o₁,
e₂, o₂` the parity parts of the dual series (`n76_e1`, …); the statement holds for every
`Re τ > 0`, as in the text, and nothing is left out.

[formalises: v227 Lemma P288] -/
theorem n76_P288 {τ : ℂ} (hτ : 0 < τ.re) :
    (∀ n : ℕ, Integrable (fun x : ℝ ↦ n76_ic I τ (n76_w τ x) * n76_zt τ (n76_w τ x) ^ n) ∧
      n76_intH τ (fun u ↦ n76_ic I τ u * n76_zt τ u ^ n) =
        (-I) ^ n * cexp ((π : ℂ) ^ 2 / τ * ((n : ℂ) * (n - 1) / 2)) * (n76_cz0 τ)⁻¹ *
          gc (I * (-1) ^ n) τ) ∧
    (n76_Kp τ = n76_cz0 τ * n76_intH τ (fun u ↦ n76_ic I τ u *
      qPochhammerInf (n76_zt τ u * n76_p2 τ) (n76_p2 τ)) ∧
    n76_Km τ = n76_cz0 τ * n76_intH τ (fun u ↦ n76_ic I τ u *
      (I * n76_zt τ u * qPochhammerInf (n76_zt τ u * n76_p2 τ) (n76_p2 τ))) ∧
    n76_Kp τ + I * n76_Km τ = n76_cz0 τ * n76_intH τ (n76_M τ)) ∧
    n76_Km τ = -I * n76_p τ * n76_cz0 τ * n76_intH τ (n76_N τ) :=
  ⟨n76_P288a hτ, n76_P288b hτ, n76_P288c hτ⟩

end MockTheta.N76
