module

public import MockTheta.LemmaP261
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# v216 Corollary 80: the bounds of `𝒪` near the roots of unity of the orders 3 and 6

Given Theorems 228 and 229 of v216 (as hypotheses `n44_Hyp228`, `n44_Hyp229`; Theorem 228 (c)
and Theorem 229 (d) are `V216.lemmaP261_d`): in the sector `|σ| ≤ λ = √15`,
`|𝒪(ζe^{−τ})| ≤ C·t^{−C}·e^{π²/(180t)}` for `ζ = ω, ω²` and `≤ C·t^{−C}·e^{V/(36t)}` for
`ζ = e^{±iπ/3}`, from `|e^{π²/(180τ)}| ≤ e^{π²/(180t)}`, `0.0537 < π²/180`,
`|e^{±iV/(18τ)}| = exp(±σV/(18t(1 + σ²))) ≤ e^{V/(36t)}` and `V/72 < V/36`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189 MockTheta.V215 MockTheta.V216 MockTheta.V210

/-- `τ = t(1 + iσ)`. -/
def n44_tau (t σ : ℝ) : ℂ := (t : ℂ) * (1 + σ * I)

lemma n44_tau_re (t σ : ℝ) : (n44_tau t σ).re = t := by simp [n44_tau]

lemma n44_tau_im (t σ : ℝ) : (n44_tau t σ).im = t * σ := by simp [n44_tau]

lemma n44_normSq_tau (t σ : ℝ) : normSq (n44_tau t σ) = t ^ 2 * (1 + σ ^ 2) := by
  rw [normSq_apply, n44_tau_re, n44_tau_im]; ring

lemma n44_conj_tau (t σ : ℝ) : starRingEnd ℂ (n44_tau t σ) = n44_tau t (-σ) := by
  simp [n44_tau, map_add, map_mul]

lemma n44_norm_tau_le {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ √15) : ‖n44_tau t σ‖ ≤ 4 * t := by
  have hs : σ ^ 2 ≤ 15 := by
    have := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
    rwa [Real.sq_sqrt (by norm_num)] at this
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, n44_normSq_tau]
  nlinarith

/-- `Re(c/τ) = c/(t(1 + σ²))` for real `c`. -/
lemma n44_re_div_tau (c : ℝ) {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    ((c : ℂ) / n44_tau t σ).re = c / (t * (1 + σ ^ 2)) := by
  rw [Complex.div_re, n44_normSq_tau, n44_tau_re, n44_tau_im]
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  field_simp

/-- `Re(iV/τ) = Vσ/(t(1 + σ²))`. -/
lemma n44_re_IV_div_tau (V : ℝ) {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    (I * V / n44_tau t σ).re = V * σ / (t * (1 + σ ^ 2)) := by
  rw [Complex.div_re, n44_normSq_tau, n44_tau_re, n44_tau_im]
  simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, mul_im,
    one_mul, zero_add, zero_div]
  field_simp

lemma n44_norm_exp_ord3 {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    ‖cexp (π ^ 2 / (180 * n44_tau t σ))‖ ≤ Real.exp (π ^ 2 / (180 * t)) := by
  rw [Complex.norm_exp, show (π : ℂ) ^ 2 / (180 * n44_tau t σ) =
    ((π ^ 2 / 180 : ℝ) : ℂ) / n44_tau t σ by push_cast; ring, n44_re_div_tau _ ht]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := Real.pi_pos
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) ht.le) (sq_nonneg σ)]

lemma n44_norm_exp_ord6 {t : ℝ} (ht : 0 < t) (σ : ℝ) {V : ℝ} (hV : 0 ≤ V) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖cexp (s * I * V / (18 * n44_tau t σ))‖ ≤ Real.exp (V / (36 * t)) := by
  rw [Complex.norm_exp, show (s : ℂ) * I * V / (18 * n44_tau t σ) =
    I * ((s * V / 18 : ℝ) : ℂ) / n44_tau t σ by push_cast; ring, n44_re_IV_div_tau _ ht]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : s * σ ≤ (1 + σ ^ 2) / 2 := by
    rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (σ - 1), sq_nonneg (σ + 1)]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV ht.le)
  nlinarith

lemma n44_norm_exp_plus {t : ℝ} (ht : 0 < t) (σ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    ‖cexp (I * V / (18 * n44_tau t σ))‖ ≤ Real.exp (V / (36 * t)) := by
  have := n44_norm_exp_ord6 ht σ hV 1 (Or.inl rfl)
  convert this using 4; push_cast; ring

lemma n44_norm_exp_minus {t : ℝ} (ht : 0 < t) (σ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    ‖cexp (-(I * V) / (18 * n44_tau t σ))‖ ≤ Real.exp (V / (36 * t)) := by
  have := n44_norm_exp_ord6 ht σ hV (-1) (Or.inr rfl)
  convert this using 4; push_cast; ring

/-- `ω̄ = ω²`. -/
lemma n44_conj_om : starRingEnd ℂ om = om ^ 2 := by
  have e : starRingEnd ℂ om = -1 - om := by
    rw [om_eq]
    simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  linear_combination e - om_sq_add

/-- `ζ = e^{iπ/3}`. -/
def n44_z6 : ℂ := cexp (π * I / 3)

/-- **Theorem 228 (a), (b)** of v216, as a hypothesis, with the coefficients `d_j`. -/
def n44_Hyp228 (d : ℕ → ℂ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    (|σ| ≤ 1 → ∃ ε : ℂ, oeF (om * cexp (-n44_tau t σ)) = cexp (π ^ 2 / (180 * n44_tau t σ)) *
      (∑ j ∈ range J, d j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
    (1 ≤ |σ| → |σ| ≤ √15 →
      ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.0537 / t))

/-- **Theorem 229 (a), (b)** of v216, as a hypothesis, with the coefficients `d⁺_j`, `d⁻_j`. -/
def n44_Hyp229 (dp dm : ℕ → ℂ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
      cexp (I * Vcl / (18 * n44_tau t σ)) * (∑ j ∈ range J, dp j * n44_tau t σ ^ j + ε) + E ∧
      ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
    (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
      cexp (-(I * Vcl) / (18 * n44_tau t σ)) * (∑ j ∈ range J, dm j * n44_tau t σ ^ j + ε) +
        E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))

/-- `C·t^{−C} ≤ |C|·t^{−|C|}` for `0 < t ≤ 1`. -/
lemma n44_rpow_abs {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : C * t ^ (-C) ≤ |C| * t ^ (-|C|) := by
  have h1 : t ^ (-C) ≤ t ^ (-|C|) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [le_abs_self C])
  have h0 : 0 < t ^ (-C) := Real.rpow_pos_of_pos ht _
  calc C * t ^ (-C) ≤ |C| * t ^ (-C) := mul_le_mul_of_nonneg_right (le_abs_self C) h0.le
    _ ≤ |C| * t ^ (-|C|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

/-- The main term with `J = 1`: `‖e^X·(d₀ + ε)‖ ≤ (‖d₀‖ + 4|C|)·t^{−|C|}·B` when `‖e^X‖ ≤ B`. -/
lemma n44_main_le {t σ C B : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ : |σ| ≤ √15) {X d ε : ℂ}
    (hX : ‖cexp X‖ ≤ B) (hε : ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ 1) :
    ‖cexp X * (d + ε)‖ ≤ (‖d‖ + 4 * |C|) * t ^ (-|C|) * B := by
  have hτ := n44_norm_tau_le ht hσ
  have hε' : ‖ε‖ ≤ 4 * |C| := by
    rw [pow_one] at hε
    calc ‖ε‖ ≤ C * ‖n44_tau t σ‖ := hε
      _ ≤ |C| * (4 * t) := mul_le_mul (le_abs_self C) hτ (norm_nonneg _) (abs_nonneg C)
      _ ≤ 4 * |C| := by nlinarith [abs_nonneg C]
  have h1 : 1 ≤ t ^ (-|C|) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith [abs_nonneg C])
  have hB : 0 ≤ B := (norm_nonneg _).trans hX
  rw [norm_mul]
  calc ‖cexp X‖ * ‖d + ε‖ ≤ B * (‖d‖ + 4 * |C|) :=
        mul_le_mul hX ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _) hB
    _ ≤ (‖d‖ + 4 * |C|) * t ^ (-|C|) * B := by
        have : 0 ≤ ‖d‖ + 4 * |C| := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg this hB)]

lemma n44_pi_sq_div : (0.0537 : ℝ) < π ^ 2 / 180 := by
  have := Real.pi_gt_d2
  rw [lt_div_iff₀ (by norm_num)]; nlinarith

/-- The order 3, `ζ = ω`. -/
lemma n44_ord3 {d : ℕ → ℂ} (H : n44_Hyp228 d) : ∃ t₀ K E : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 ≤ K ∧ 0 ≤ E ∧
    ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ K * t ^ (-E) * Real.exp (π ^ 2 / (180 * t)) := by
  obtain ⟨t₀, C, ht₀, h⟩ := H 1 le_rfl
  refine ⟨min t₀ 1, ‖d 0‖ + 4 * |C| + |C|, |C|, lt_min ht₀ one_pos, min_le_right _ _,
    by positivity, abs_nonneg C, fun t σ ht htt hσ ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have hp : 0 < t ^ (-|C|) := Real.rpow_pos_of_pos ht _
  have hE : 0 < Real.exp (π ^ 2 / (180 * t)) := Real.exp_pos _
  rcases le_or_gt |σ| 1 with h1 | h1
  · obtain ⟨ε, he, hε⟩ := (h t σ ht ht0).1 h1
    rw [he]
    have := n44_main_le (d := d 0) ht ht1 hσ (n44_norm_exp_ord3 ht σ) hε
    have hc : 0 ≤ |C| * t ^ (-|C|) * Real.exp (π ^ 2 / (180 * t)) := by positivity
    simp only [range_one, sum_singleton, pow_zero, mul_one]
    nlinarith
  · have hb := (h t σ ht ht0).2 h1.le hσ
    have hr := n44_rpow_abs (C := C) ht ht1
    have hx : Real.exp (0.0537 / t) ≤ Real.exp (π ^ 2 / (180 * t)) := by
      refine Real.exp_le_exp.2 ?_
      rw [show π ^ 2 / (180 * t) = (π ^ 2 / 180) / t by ring]
      exact div_le_div_of_nonneg_right n44_pi_sq_div.le ht.le
    have h0 : 0 ≤ (‖d 0‖ + 4 * |C|) * t ^ (-|C|) * Real.exp (π ^ 2 / (180 * t)) := by positivity
    calc ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.0537 / t) := hb
      _ ≤ |C| * t ^ (-|C|) * Real.exp (π ^ 2 / (180 * t)) := by
          have := Real.exp_pos (0.0537 / t)
          nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |C| * t ^ (-|C|))]
      _ ≤ _ := by nlinarith

/-- The order 6, `ζ = e^{iπ/3}`. -/
lemma n44_ord6 {dp dm : ℕ → ℂ} (H : n44_Hyp229 dp dm) : ∃ t₀ K E : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
    0 ≤ K ∧ 0 ≤ E ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      ‖oeF (n44_z6 * cexp (-n44_tau t σ))‖ ≤ K * t ^ (-E) * Real.exp (Vcl / (36 * t)) := by
  obtain ⟨t₀, C, ht₀, h⟩ := H 1 le_rfl
  have hV : 0 ≤ Vcl := le_trans zero_le_one Vcl_ge
  refine ⟨min t₀ 1, ‖dp 0‖ + ‖dm 0‖ + 4 * |C| + |C|, |C|, lt_min ht₀ one_pos,
    min_le_right _ _, by positivity, abs_nonneg C, fun t σ ht htt hσ ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have hp : 0 < t ^ (-|C|) := Real.rpow_pos_of_pos ht _
  have hE : 0 < Real.exp (Vcl / (36 * t)) := Real.exp_pos _
  have hx : Real.exp (Vcl / (72 * t)) ≤ Real.exp (Vcl / (36 * t)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left hV (by positivity) (by linarith))
  have hEb : ∀ E : ℂ, ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)) →
      ‖E‖ ≤ |C| * t ^ (-|C|) * Real.exp (Vcl / (36 * t)) := fun E hE' ↦ by
    have hr := n44_rpow_abs (C := C) ht ht1
    have := Real.exp_pos (Vcl / (72 * t))
    nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |C| * t ^ (-|C|))]
  have hc : 0 ≤ |C| * t ^ (-|C|) * Real.exp (Vcl / (36 * t)) := by positivity
  have hd : ∀ x : ℂ, 0 ≤ ‖x‖ * t ^ (-|C|) * Real.exp (Vcl / (36 * t)) := fun x ↦ by positivity
  rcases le_total 0 σ with h0 | h0
  · obtain ⟨ε, E, he, hε, hE'⟩ := (h t σ ht ht0).1 h0 (abs_le.1 hσ).2
    rw [he]
    have h1 := n44_main_le (d := dp 0) ht ht1 hσ (n44_norm_exp_plus ht σ hV) hε
    have h2 := hEb E hE'
    simp only [range_one, sum_singleton, pow_zero, mul_one]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hd (dm 0)]
  · obtain ⟨ε, E, he, hε, hE'⟩ := (h t σ ht ht0).2 (abs_le.1 hσ).1 h0
    rw [he]
    have h1 := n44_main_le (d := dm 0) ht ht1 hσ (n44_norm_exp_minus ht σ hV)
      hε
    have h2 := hEb E hE'
    simp only [range_one, sum_singleton, pow_zero, mul_one]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hd (dp 0)]

/-- **Corollary 80** of v216, given Theorems 228 and 229: there are `t₀`, `C` such that for
`0 < t ≤ t₀` and `|σ| ≤ λ = √15`, `τ = t(1 + iσ)`: `|𝒪(ζe^{−τ})| ≤ C·t^{−C}·e^{π²/(180t)}` for
`ζ = ω, ω²` and `|𝒪(ζe^{−τ})| ≤ C·t^{−C}·e^{V/(36t)}` for `ζ = e^{±iπ/3}`.

[formalises: v216 Corollary 80 (given Theorems 228 and 229)]

Scope: Theorems 228 (a), (b) and 229 (a), (b) are the hypotheses `n44_Hyp228`, `n44_Hyp229`
(for every `J`, only `J = 1` is used); Theorem 228 (c) and Theorem 229 (d) are
`V216.lemmaP261_d`; `𝒪` is `V215.oeF`, `V = Cl₂(π/3)` is `V210.Vcl`, `t^{−C}` the real power. -/
theorem n44_C80 {d dp dm : ℕ → ℂ} (H228 : n44_Hyp228 d) (H229 : n44_Hyp229 dp dm) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (π ^ 2 / (180 * t)) ∧
      ‖oeF (om ^ 2 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (π ^ 2 / (180 * t)) ∧
      ‖oeF (n44_z6 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (36 * t)) ∧
      ‖oeF (starRingEnd ℂ n44_z6 * cexp (-n44_tau t σ))‖ ≤
        C * t ^ (-C) * Real.exp (Vcl / (36 * t)) := by
  obtain ⟨t₁, K₁, E₁, ht₁, ht₁1, hK₁, hE₁, h₁⟩ := n44_ord3 H228
  obtain ⟨t₂, K₂, E₂, ht₂, ht₂1, hK₂, hE₂, h₂⟩ := n44_ord6 H229
  set C := max (max K₁ K₂) (max E₁ E₂)
  refine ⟨min t₁ t₂, C, lt_min ht₁ ht₂, fun t σ ht htt hσ ↦ ?_⟩
  have htt₁ : t ≤ t₁ := htt.trans (min_le_left _ _)
  have htt₂ : t ≤ t₂ := htt.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := htt₁.trans ht₁1
  have hσ' : |-σ| ≤ √15 := by rwa [abs_neg]
  have hup : ∀ K E X : ℝ, 0 ≤ K → K ≤ C → E ≤ C → K * t ^ (-E) * Real.exp X ≤
      C * t ^ (-C) * Real.exp X := fun K E X hK hKC hEC ↦ by
    have h1 : t ^ (-E) ≤ t ^ (-C) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    have h2 := Real.exp_pos X
    have h3 : 0 < t ^ (-E) := Real.rpow_pos_of_pos ht _
    have h4 : K * t ^ (-E) ≤ C * t ^ (-C) :=
      mul_le_mul hKC h1 h3.le (hK.trans hKC)
    exact mul_le_mul_of_nonneg_right h4 h2.le
  have hK1C : K₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hK2C : K₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hE1C : E₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hE2C : E₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc3 : ∀ s, oeF (om ^ 2 * cexp (-n44_tau t s)) =
      starRingEnd ℂ (oeF (om * cexp (-n44_tau t (-s)))) := fun s ↦ by
    rw [← n44_conj_om, (lemmaP261_d 1 1 (n44_tau t s) om).2, n44_conj_tau]
  have hc6 : ∀ s, oeF (starRingEnd ℂ n44_z6 * cexp (-n44_tau t s)) =
      starRingEnd ℂ (oeF (n44_z6 * cexp (-n44_tau t (-s)))) := fun s ↦ by
    rw [(lemmaP261_d 1 1 (n44_tau t s) n44_z6).2, n44_conj_tau]
  refine ⟨(h₁ t σ ht htt₁ hσ).trans (hup _ _ _ hK₁ hK1C hE1C), ?_,
    (h₂ t σ ht htt₂ hσ).trans (hup _ _ _ hK₂ hK2C hE2C), ?_⟩
  · rw [hc3, Complex.norm_conj]
    exact (h₁ t (-σ) ht htt₁ hσ').trans (hup _ _ _ hK₁ hK1C hE1C)
  · rw [hc6, Complex.norm_conj]
    exact (h₂ t (-σ) ht htt₂ hσ').trans (hup _ _ _ hK₂ hK2C hE2C)

end MockTheta.N44
