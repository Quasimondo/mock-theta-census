module

public import MockTheta.N73CKa
public import MockTheta.N73CT60
public import MockTheta.N73CP29
public import MockTheta.N73AThm28
import Mathlib.Tactic

/-!
# v70 Corollary K (a): the free solution is the generator `u` of v69

`diag(1, −1)·B_h(σ) = (1/12)·D₀·u(σ + 1)` and `B^φ(σ) = D₀·Φ̃(σ + 1)`, with
`D₀ = diag(e^{πi/120}, e^{49πi/120})`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N6 MockTheta.N65
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- `D₀·v` with `D₀ = diag(e^{πi/120}, e^{49πi/120})`. -/
def n73c_D0 (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![cexp (π * I / 120) * v 0, cexp (49 * π * I / 120) * v 1]

lemma n73c_deriv_shift {F : ℂ → ℂ} {c : ℂ} (hF : ∀ x, F (x + 1) = c * F x) (x : ℂ) :
    deriv F (x + 1) = c * deriv F x := by
  rw [← deriv_comp_add_const, show (fun y ↦ F (y + 1)) = fun y ↦ c * F y from funext hF,
    deriv_const_mul_field']

lemma n73c_D_shift {F : ℂ → ℂ} {c : ℂ} (hF : ∀ x, F (x + 1) = c * F x) (x : ℂ) :
    n73c_D F (x + 1) = c * n73c_D F x := by
  rw [n73c_D, n73c_D, n73c_deriv_shift hF]; ring

/-! ### Exponentials -/

lemma n73c_cd : cexp (π * I / 12) * cexp (-(π * I / 24)) ^ 2 = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp

lemma n73c_c8 : cexp (π * I / 12) ^ 8 = -cexp (-(π * I / 24)) ^ 8 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show ((8 : ℕ) : ℂ) * (π * I / 12) = (8 : ℕ) * (-(π * I / 24)) + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n73c_d9 : cexp (-(3 * π * I / 8)) = cexp (-(π * I / 24)) ^ 9 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73c_ph0 :
    cexp (π * I / 120) * cexp (-(π * I / 24)) ^ 9 * cexp (2 * π * I * 11 / 60) = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf; simp

lemma n73c_ph1 :
    cexp (49 * π * I / 120) * cexp (-(π * I / 24)) ^ 9 * cexp (-(2 * π * I / 60)) = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf; simp

/-! ### `α`, `β` at `σ + 1` -/

lemma n73c_alpha_alg (η F F1 F2 c d : ℂ) (hη : η ≠ 0) (hF1 : F1 ≠ 0) (hd : d ≠ 0)
    (hc8 : c ^ 8 = -d ^ 8) (hcd : c * d ^ 2 = 1) :
    c * η * (d * F1) ^ 2 * (((d * F) ^ 8 - (c * F2) ^ 8) / (d * F1) ^ 8) * (d * F1) ^ 9 =
      d ^ 9 * ((F1 * η) ^ 3 / η ^ 6 * (η ^ 4 * (F ^ 8 + F2 ^ 8))) := by
  have e1 : c * η * (d * F1) ^ 2 * (((d * F) ^ 8 - (c * F2) ^ 8) / (d * F1) ^ 8) * (d * F1) ^ 9 =
      c * d ^ 3 * η * F1 ^ 3 * (d ^ 8 * F ^ 8 - c ^ 8 * F2 ^ 8) := by
    field_simp
  have e2 : (F1 * η) ^ 3 / η ^ 6 * (η ^ 4 * (F ^ 8 + F2 ^ 8)) = F1 ^ 3 * η * (F ^ 8 + F2 ^ 8) := by
    field_simp
  rw [e1, e2]
  linear_combination (d ^ 9 * η * F1 ^ 3 * (F ^ 8 + F2 ^ 8)) * hcd -
    (c * d ^ 3 * η * F1 ^ 3 * F2 ^ 8) * hc8

lemma n73c_beta_alg (η F1 c d : ℂ) (hη : η ≠ 0) (hF1 : F1 ≠ 0) (hd : d ≠ 0)
    (hcd : c * d ^ 2 = 1) :
    ((c * η * (d * F1) ^ 2) ^ 3)⁻¹ * (d * F1) ^ 9 = d ^ 9 * ((F1 * η) ^ 3 / η ^ 6) := by
  have hc : c = (d ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hcd
  subst hc
  field_simp

lemma n73c_eta_half {σ : ℂ} (hσ : 0 < σ.im) :
    ModularForm.eta (σ / 2) = weberF1 σ * ModularForm.eta σ := by
  rw [weberF1_eq_eta hσ]; field_simp [n73c_eta_ne hσ]

/-- `α(σ + 1) = e^{−3πi/8}·h̃₁ℰ̃(σ)`. -/
lemma n73c_alpha_add_one {σ : ℂ} (hσ : 0 < σ.im) :
    n73c_alpha (σ + 1) = cexp (-(π * I / 24)) ^ 9 * (n73c_h1t σ * n73c_calEt σ) := by
  have hσ1 : 0 < (σ + 1).im := by simpa using hσ
  rw [n73c_alpha, n65a_chi0, jacobiTheta_eq_eta_mul_weberF_sq hσ1, eta_add_one hσ,
    weberF_add_one, weberF1_add_one, weberF2_add_one, n73c_calEt_eq_weber hσ, n73c_h1t,
    n73c_eta_half hσ]
  exact n73c_alpha_alg _ _ _ _ _ _ (n73c_eta_ne hσ) (weberF1_ne_zero hσ) (Complex.exp_ne_zero _)
    n73c_c8 n73c_cd

/-- `β(σ + 1) = e^{−3πi/8}·h̃₁(σ)`. -/
lemma n73c_beta_add_one {σ : ℂ} (hσ : 0 < σ.im) :
    n73c_beta (σ + 1) = cexp (-(π * I / 24)) ^ 9 * n73c_h1t σ := by
  have hσ1 : 0 < (σ + 1).im := by simpa using hσ
  rw [n73c_beta, jacobiTheta_eq_eta_mul_weberF_sq hσ1, eta_add_one hσ, weberF_add_one,
    n73c_h1t, n73c_eta_half hσ]
  exact n73c_beta_alg _ _ _ _ (n73c_eta_ne hσ) (weberF1_ne_zero hσ) (Complex.exp_ne_zero _)
    n73c_cd

lemma n73c_qOf_half_add {σ : ℂ} : qOf ((σ + 1) / 2) = -qOf (σ / 2) := by
  have h := qOf_one_half
  simp only [qOf] at h ⊢
  rw [show 2 * ↑π * I * ((σ + 1) / 2) = 2 * ↑π * I * (σ / 2) + 2 * ↑π * I * (1 / 2) by ring,
    Complex.exp_add, h]; ring

/-- **Corollary K** (a) of v70: `diag(1, −1)·B_h(σ) = (1/12)·D₀·u(σ + 1)` with
`D₀ = diag(e^{πi/120}, e^{49πi/120})`, and `B^φ(σ) = D₀·Φ̃(σ + 1)`.

Scope: `u` is the generator `n73c_u` of v69 (`θ₃χ₀𝔣⁹·g̃ + 60θ₃^{−3}𝔣⁹·Dg̃`), `Φ̃ = N73.n73a_Phi`,
`diag(1, −1)` is `n73c_dg`, `D₀` is `n73c_D0`; on `Im σ > 0`. The classical relations of the
hypothesis are proved: `θ₃ = η𝔣²` (`jacobiTheta_eq_eta_mul_weberF_sq`), `𝔣₁ = η(σ/2)/η`, the
behaviour under `σ ↦ σ + 1`, and `θ₂⁴ + θ₃⁴ = ℰ̃` as `η⁴(𝔣⁸ + 𝔣₂⁸) = ℰ̃`
(`n73c_calEt_eq_weber`, by a valence argument for `Γ₀(2)`).
[formalises: v70 Corollary K (a)] -/
theorem n73c_corollaryK_a {σ : ℂ} (hσ : 0 < σ.im) :
    n73c_dg n73c_Bh σ = (1 / 12 : ℂ) • n73c_D0 (n73c_u (σ + 1)) ∧
      n73c_Bphi σ = n73c_D0 (n73a_Phi (σ + 1)) := by
  have hα := n73c_alpha_add_one hσ
  have hβ := n73c_beta_add_one hσ
  have p0 := n73c_ph0
  have p1 := n73c_ph1
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · simp only [n73c_dg, n73c_Bh, n73c_D0, n73c_u, n73c_v0, n73c_v1, Fin.zero_eta, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [hα, hβ, rrH_add_one, n73c_D_shift rrH_add_one]
      linear_combination (-(1 / 12) * n73c_h1t σ *
        (n73c_calEt σ * rrH σ + 60 * n73c_D rrH σ)) * p0
    · simp only [n73c_dg, n73c_Bh, n73c_D0, n73c_u, n73c_v0, n73c_v1, Fin.mk_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hα, hβ, rrG_add_one, n73c_D_shift rrG_add_one]
      linear_combination ((1 / 12) * n73c_h1t σ *
        (n73c_calEt σ * rrG σ + 60 * n73c_D rrG σ)) * p1
  · ext i; fin_cases i
    · simp only [n73c_Bphi, n73a_Phi, n73c_D0, Fin.zero_eta, Matrix.cons_val_zero]
      rw [n73c_qOf_half_add, ← mul_assoc]
      congr 1
      simp only [qOf]; rw [← Complex.exp_add]; congr 1; ring
    · simp only [n73c_Bphi, n73a_Phi, n73c_D0, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [n73c_qOf_half_add, ← mul_assoc]
      congr 1
      simp only [qOf]; rw [← Complex.exp_add]; congr 1; ring

end MockTheta.N73
