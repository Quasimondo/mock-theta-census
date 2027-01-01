module

public import MockTheta.N73CT59c
public import QSeries.Modular.Weber
public import QSeries.Modular.ThetaSign
public import QSeries.Modular.E2Transform
public import QSeries.Modular.Gamma0TwoVanish
import Mathlib.Tactic

/-!
# `θ₂⁴ + θ₃⁴ = ℰ̃`

`η⁴(𝔣⁸ + 𝔣₂⁸) = ℰ̃ = 2E₂(σ) − E₂(σ/2)` on `ℍ` (`n73c_calEt_eq_weber`), one of the classical
relations used by Corollary K of v70 (`θ₃ = η𝔣²`, `θ₂ = η𝔣₂²`). Proof: with
`W̃ = η⁴(𝔣₁⁸ + 2𝔣₂⁸)` (`= η⁴(𝔣⁸ + 𝔣₂⁸)` by `𝔣⁸ = 𝔣₁⁸ + 𝔣₂⁸`) and `W = η⁴(2𝔣₁⁸ + 𝔣₂⁸)`,
`X = ℰ̃ − W̃`, `Y = ℰ − W/2` satisfy `X(−1/σ) = −2σ²Y(σ)`, `Y(σ + 1) = Y(σ)`, `X(σ + 2) = X(σ)`,
and `X = O(p)`; so `τ ↦ X(2τ)` is a form of weight `2` for `Γ₀(2)` that is `O(q)` at `∞` and
bounded at `0`, hence `0` (`QSeries.Modular.eq_zero_of_gamma0Two`).
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- `W̃ = η⁴(𝔣₁⁸ + 2𝔣₂⁸)`. -/
def n73c_Wt (σ : ℂ) : ℂ := ModularForm.eta σ ^ 4 * (weberF1 σ ^ 8 + 2 * weberF2 σ ^ 8)

/-- `W = η⁴(2𝔣₁⁸ + 𝔣₂⁸)`. -/
def n73c_W (σ : ℂ) : ℂ := ModularForm.eta σ ^ 4 * (2 * weberF1 σ ^ 8 + weberF2 σ ^ 8)

/-- `X = ℰ̃ − W̃`. -/
def n73c_X (σ : ℂ) : ℂ := n73c_calEt σ - n73c_Wt σ

/-- `Y = ℰ − W/2`. -/
def n73c_Y (σ : ℂ) : ℂ := n73c_calE σ - n73c_W σ / 2

lemma n73c_eta4_neg_inv {σ : ℂ} (hσ : 0 < σ.im) :
    ModularForm.eta (-1 / σ) ^ 4 = -σ ^ 2 * ModularForm.eta σ ^ 4 := by
  rw [eta_neg_inv hσ]
  have hz : -I * σ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (ne_of_apply_ne im (by simp; linarith))
  have h2 : ((-I * σ) ^ (1 / 2 : ℂ)) ^ 2 = -I * σ := by
    rw [sq, ← cpow_add _ _ hz]; norm_num
  have : ((-I * σ) ^ (1 / 2 : ℂ) * ModularForm.eta σ) ^ 4 =
      (((-I * σ) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 * ModularForm.eta σ ^ 4 := by ring
  rw [this, h2]; ring_nf; rw [I_sq]; ring

lemma n73c_Wt_neg_inv {σ : ℂ} (hσ : 0 < σ.im) : n73c_Wt (-1 / σ) = -σ ^ 2 * n73c_W σ := by
  rw [n73c_Wt, n73c_W, n73c_eta4_neg_inv hσ, weberF1_neg_inv hσ, weberF2_neg_inv hσ]; ring

lemma n73c_X_neg_inv {σ : ℂ} (hσ : 0 < σ.im) : n73c_X (-1 / σ) = -2 * σ ^ 2 * n73c_Y σ := by
  rw [n73c_X, n73c_Y, n73c_calEt_law hσ, n73c_Wt_neg_inv hσ]; ring

lemma n73c_calE_add_one {σ : ℂ} (hσ : 0 < σ.im) : n73c_calE (σ + 1) = n73c_calE σ := by
  have h2 : 0 < (2 * σ).im := by simpa using hσ
  have h3 : 0 < (2 * σ + 1).im := by simpa using hσ
  rw [n73c_calE, n73c_calE, show 2 * (σ + 1) = 2 * σ + 1 + 1 by ring, e2C_add_one h3,
    e2C_add_one h2, e2C_add_one hσ]

lemma n73c_W_add_one {σ : ℂ} (hσ : 0 < σ.im) : n73c_W (σ + 1) = n73c_W σ := by
  have h8 := weberF_pow_eight hσ
  rw [n73c_W, n73c_W, eta_add_one hσ, weberF1_add_one, weberF2_add_one]
  have e1 : cexp (π * I / 12) ^ 4 * cexp (-(π * I / 24)) ^ 8 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf
    simp
  have e2 : cexp (π * I / 12) ^ 4 * cexp (π * I / 12) ^ 8 = -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf
    exact Complex.exp_pi_mul_I
  linear_combination (2 * ModularForm.eta σ ^ 4 * weberF σ ^ 8) * e1 +
    (ModularForm.eta σ ^ 4 * weberF2 σ ^ 8) * e2 + 2 * ModularForm.eta σ ^ 4 * h8

lemma n73c_Y_add_one {σ : ℂ} (hσ : 0 < σ.im) : n73c_Y (σ + 1) = n73c_Y σ := by
  rw [n73c_Y, n73c_Y, n73c_calE_add_one hσ, n73c_W_add_one hσ]

/-! ### Shapes -/

lemma n73c_Sh_dbl2 {l : ℝ} {c : ℂ} {y : ℂ → ℂ} (h : n73c_Sh l 2 c y) :
    n73c_Sh (2 * l) 1 c (fun τ ↦ y (2 * τ)) := by
  obtain ⟨F, hF, h0, e⟩ := h
  refine ⟨F, hF, h0, fun τ hτ ↦ ?_⟩
  change y (2 * τ) = _
  rw [e (2 * τ) (by simpa using hτ)]; push_cast; ring_nf

lemma n73c_Sh_f1e : n73c_Sh 0 2 1 (fun σ ↦ ModularForm.eta σ ^ 4 * weberF1 σ ^ 8) := by
  have h := ((n73c_Sh_eta.half.pow 8).div n73c_Sh_eta4_two two_pos (fun τ hτ ↦
    pow_ne_zero 4 (n73c_eta_ne hτ)) one_ne_zero)
  refine ((h.congr_l (by norm_num)).congr_c (by norm_num)).congr fun σ hσ ↦ ?_
  rw [weberF1_eq_eta hσ]
  have := n73c_eta_ne hσ
  field_simp

lemma n73c_Sh_f2e : n73c_Sh 0 2 0 (fun σ ↦ ModularForm.eta σ ^ 4 * weberF2 σ ^ 8) := by
  have h := (((n73c_Sh_eta.dbl.two.pow 8).const_mul 16).div n73c_Sh_eta4_two two_pos
    (fun τ hτ ↦ pow_ne_zero 4 (n73c_eta_ne hτ)) one_ne_zero).lower two_pos
  refine (h.congr_l (by norm_num)).congr fun σ hσ ↦ ?_
  rw [weberF2_eq_eta hσ]
  have := n73c_eta_ne hσ
  have h2 : ((√2 : ℝ) : ℂ) ^ 8 = 16 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sqrt_two_sq]; norm_num
  field_simp
  rw [h2]; ring

lemma n73c_Sh_Wt : n73c_Sh 0 2 1 n73c_Wt :=
  ((n73c_Sh_f1e.add (n73c_Sh_f2e.const_mul 2)).congr_c (by ring)).congr fun σ _ ↦ by
    simp only [n73c_Wt]; ring

lemma n73c_Sh_W : n73c_Sh 0 2 2 n73c_W :=
  (((n73c_Sh_f1e.const_mul 2).add n73c_Sh_f2e).congr_c (by ring)).congr fun σ _ ↦ by
    simp only [n73c_W]; ring

lemma n73c_Sh_X : n73c_Sh 0 2 0 n73c_X :=
  ((n73c_Sh_calEt.sub n73c_Sh_Wt).congr_c (by ring)).congr fun _ _ ↦ rfl

lemma n73c_Sh_Y : n73c_Sh 0 2 0 n73c_Y :=
  ((n73c_Sh_calE.two.sub (n73c_Sh_W.const_mul (1 / 2))).congr_c (by ring)).congr fun _ _ ↦ by
    simp only [n73c_Y]; ring

/-! ### The vanishing -/

lemma n73c_X_zero : ∀ σ : ℂ, 0 < σ.im → n73c_X σ = 0 := by
  set G : ℂ → ℂ := fun τ ↦ n73c_X (2 * τ) with hG
  have hSG : n73c_Sh 0 1 0 G := (n73c_Sh_dbl2 n73c_Sh_X).congr_l (by norm_num)
  obtain ⟨c', hc'⟩ := hSG.raise one_pos
  have hrep : ∀ τ : ℂ, 0 < τ.im →
      G τ = (-1 / τ) ^ 2 * (-(1 / 2) * n73c_Y ((-1 / τ) / 2)) := by
    intro τ hτ
    have hs : 0 < ((-1 / τ) / 2).im := by
      have := im_neg_inv_pos hτ; simpa using this
    have hτ0 : τ ≠ 0 := ne_of_apply_ne im (by simp; linarith)
    have e : 2 * τ = -1 / ((-1 / τ) / 2) := by field_simp
    simp only [hG]; rw [e, n73c_X_neg_inv hs]; ring
  have hzero := eq_zero_of_gamma0Two (k := 2) even_two (G := G)
    (((n73c_Sh_X.differentiableOn two_pos).comp (differentiableOn_id.const_mul 2)
      fun τ hτ ↦ by simpa using hτ))
    (fun τ hτ ↦ by
      simp only [hG]; rw [show 2 * (τ + 1) = 2 * τ + 2 by ring]
      exact n73c_period_two n73c_Sh_X _ (by simpa using hτ))
    (n73c_U_of_rep (φ := fun s ↦ -(1 / 2) * n73c_Y (s / 2)) hrep fun s hs ↦ by
      rw [show (s + 2) / 2 = s / 2 + 1 by ring, n73c_Y_add_one (by simpa using hs)])
    (B := 1) ?_ ?_ (by norm_num)
  · intro σ hσ
    have := hzero (σ / 2) (by simpa using hσ)
    simpa [hG, mul_div_cancel₀] using this
  · obtain ⟨M, -, hM⟩ := hc'.bound one_pos
    refine ⟨M, 1, fun τ hτ ↦ ?_⟩
    have := hM τ hτ
    simpa using this
  · obtain ⟨M, -, hM⟩ := n73c_bdd_of_Sh n73c_Sh_Y
    refine ⟨M / 2, 2, fun τ hτ ↦ ?_⟩
    have hτ' : 0 < τ.im := by linarith
    have hτ0 : τ ≠ 0 := ne_of_apply_ne im (by simp; linarith)
    have h1 : 1 ≤ (τ / 2).im := by simp; linarith
    rw [g2vS, hrep (-1 / τ) (im_neg_inv_pos hτ'),
      show -1 / (-1 / τ) = τ by field_simp]
    have := hM _ h1
    rw [norm_mul, norm_mul, norm_inv]
    have hn : ‖τ ^ 2‖ ≠ 0 := by simp [hτ0]
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul, norm_mul]
    norm_num
    linarith

/-- `θ₂⁴ + θ₃⁴ = ℰ̃` in the form `η⁴(𝔣⁸ + 𝔣₂⁸) = 2E₂(σ) − E₂(σ/2)`. -/
theorem n73c_calEt_eq_weber {σ : ℂ} (hσ : 0 < σ.im) :
    n73c_calEt σ = ModularForm.eta σ ^ 4 * (weberF σ ^ 8 + weberF2 σ ^ 8) := by
  have := n73c_X_zero σ hσ
  rw [n73c_X, n73c_Wt, sub_eq_zero] at this
  rw [this, weberF_pow_eight hσ]; ring

end MockTheta.N73
