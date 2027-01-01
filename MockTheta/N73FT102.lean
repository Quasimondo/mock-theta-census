module

public import MockTheta.N73FT100
public import MockTheta.N73FT101
public import MockTheta.N54YLat
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# v96 Theorem 102 (a): the period relation above the axis

Notation of `MockTheta.N73FT100` and `MockTheta.N73FT101`: `Im x > 0`, `q = e(x)`, `q̃ = e(−1/x)`,
`p = e^{−πi/x}` (`p² = q̃`), `e₁ = 11/60`, `e₂ = 59/60`, `N = (2/√5)·[−s₂, s₁; s₁, s₂]`,
`G⁺(x) = (q^{e₁}𝒢(−1; q), q^{e₂}𝒢(−q; q))`, `𝒢(z; q) = 𝔉(z, q; q)`.

* `n73f_sqrt_negIx`: `(−ix)^{1/2} = e^{−πi/4}·b`;
* `n73f_nu0_eq`: `ν₀ = ν₀^{el}` (the transformation of `η`);
* `n73f_G_rec_m1`: `q̃²𝒢(−q̃²; q̃) = 𝒢(−1; q̃) − 1 + q̃𝒢(−q̃; q̃)` (v85 §1 (a) at `z = −1`);
* `n73f_theorem102a`: **Theorem 102 (a)**, `G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x)`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N33 MockTheta.N34 MockTheta.N37 MockTheta.N54
  QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-- `(−ix)^{1/2} = e^{−πi/4}·√x` for `Im x > 0`. -/
lemma n73f_sqrt_negIx (hx : 0 < x.im) :
    (-I * x) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) * z9_b x := by
  have h2 : (-I).arg + x.arg ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I]
    have := Complex.arg_nonneg_iff.2 hx.le
    have := Complex.arg_le_pi x
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.mul_cpow h2]
  congr 1
  · rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), Complex.log_neg_I]
    congr 1; ring
  · rw [z9_b, Complex.sqrt]; norm_num

/-- **`ν₀ = ν₀^{el}`** (v96 §2, by the transformation of `η`). -/
lemma n73f_nu0_eq (hx : 0 < x.im) (a : ℂ) : n73f_nu0 x a = n73f_nuel a x := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := qPochhammerInf_self_dual hx
  rw [n73f_sqrt_negIx hx] at h
  have hQt : qOf (-1 / x) = n21_p x ^ 2 := by
    rw [n73f_p_sq]; unfold z9_Qt qOf; congr 1; ring
  rw [hQt, show qOf x = z9_Q x from rfl] at h
  have hB := n73f_poch_self_ne (q := n21_p x ^ 2) (n73f_p2_lt hx)
  unfold n73f_nu0 n73f_nuel
  set A := qPochhammerInf (z9_Q x) (z9_Q x)
  set B := qPochhammerInf (n21_p x ^ 2) (n21_p x ^ 2)
  have hexp : qOf (-1 / x / 24) * cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x) =
      cexp (-(π * I * a) - π * I * a / x + π * I / (6 * x) - π * I * x / 3) * qOf (x / 24) *
        cexp (2 * π * I * x / 8) := by
    simp only [qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have hk := n73f_eps
  set E := cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x)
  set Eel := cexp (-(π * I * a) - π * I * a / x + π * I / (6 * x) - π * I * x / 3)
  set e8 := cexp (2 * π * I * x / 8)
  set c4 := cexp (π * I / 4)
  set ε := cexp (-(π * I / 4))
  set q1 := qOf (-1 / x / 24)
  set q2 := qOf (x / 24)
  set b := z9_b x
  have he8 : e8 ≠ 0 := Complex.exp_ne_zero _
  have hq1 : q1 ≠ 0 := Complex.exp_ne_zero _
  simp only [neg_mul, neg_div, neg_inj]
  rw [div_eq_iff (mul_ne_zero he8 hB)]
  have key : q1 * (b / (2 * π) * A * E - c4 / (2 * π) * Eel * (e8 * B)) = 0 := by
    linear_combination (b / (2 * π) * A) * hexp - (c4 / (2 * π) * Eel * e8) * h -
      (b / (2 * π) * A * Eel * q2 * e8) * hk
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hq1)

/-- `q²𝒢(−q²; q) = 𝒢(−1; q) − 1 + q𝒢(−q; q)` (v85 §1 (a) at `z = −1`). -/
lemma n73f_G_rec_m1 {r : ℂ} (hr : ‖r‖ < 1) :
    r ^ 2 * n37_F (-(r ^ 2)) r r = n37_F (-1) r r - 1 + r * n37_F (-r) r r := by
  have h := n54_y_F_feq hr (-1) r
  rw [show (-1 : ℂ) * r = -r by ring, show (-1 : ℂ) * r ^ 2 = -(r ^ 2) by ring] at h
  linear_combination -h

lemma n73f_G_rec_p (hx : 0 < x.im) :
    n21_p x ^ 4 * n37_F (-(n21_p x ^ 4)) (n21_p x ^ 2) (n21_p x ^ 2) =
      n37_F (-1) (n21_p x ^ 2) (n21_p x ^ 2) - 1 +
        n21_p x ^ 2 * n37_F (-(n21_p x ^ 2)) (n21_p x ^ 2) (n21_p x ^ 2) := by
  have h := n73f_G_rec_m1 (n73f_p2_lt hx)
  rw [← pow_mul] at h
  exact h

/-- `ψ₁(x) = q^{e₁}·ν₀^{el}(½, x)·{ℬ₀′(½) − (2πi/x)·I(0)}` (v96 §3, `a₁ = ½`). -/
def n73f_psi1 (x : ℂ) (δ h₀ : ℝ) : ℂ :=
  qOf (11 / 60 * x) * n73f_nuel (1 / 2) x *
    (deriv (n73f_B0 x δ h₀ (1 / 2)) (1 / 2) - 2 * π * I / x * n21_I x δ 0)

/-- `ψ₂(x) = q^{e₂}·ν₀^{el}(½ + x, x)·{ℬ₀′(½) − (2πi/x)·I(b)}` (v96 §3, `a₂ = ½ + x`). -/
def n73f_psi2 (x : ℂ) (δ h₀ : ℝ) : ℂ :=
  qOf (59 / 60 * x) * n73f_nuel (1 / 2 + x) x *
    (deriv (n73f_B0 x δ h₀ (1 / 2 + x)) (1 / 2) - 2 * π * I / x * n21_I x δ (z9_b x))

lemma n73f_qOf_mul_neg (t : ℂ) : qOf t * qOf (-t) = 1 := by
  unfold qOf; rw [← Complex.exp_add]; simp

/-- **v96 Theorem 102 (a)** (the period relation above the axis). For `Im x > 0`, with
`G⁺(x) = (q^{e₁}𝒢(−1; q), q^{e₂}𝒢(−q; q))`, `e₁ = 11/60`, `e₂ = 59/60`,
`N = (2/√5)·[−s₂, s₁; s₁, s₂]`, `s_j = sin(jπ/5)`, and
`ψ_j(x) = e^{2πix·e_j}·ν₀^{el}(a_j, x)·{ℬ₀′(½) − (2πi/x)·I((a_j − ½)/b)}`, `a₁ = ½`, `a₂ = ½ + x`
(`ℬ₀` of Theorem 100 at `a = a_j`, where `T = 1`):
`G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x)`.

Scope: `ψ_j` is `n73f_psi1`, `n73f_psi2`, defined with any line `(δ, h₀)` admissible for the
strip `0` at `c₀ = ½` (such lines exist); `G⁺(−1/x)` has the nome `q̃ = e(−1/x)` (`z9_Qt x`) and
`q̃^{e} = qOf (−e/x)`. Parts (b) (below the axis) and (c) (holomorphy of `ψ` on `ℂ′`) are not
formalised.
[formalises: v96 Theorem 102 (a)] -/
theorem n73f_theorem102a (hx : 0 < x.im) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      qOf (11 / 60 * x) * n37_F (-1) (z9_Q x) (z9_Q x) =
        x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) / x) *
            n37_F (-1) (z9_Qt x) (z9_Qt x) +
          2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) / x) *
            n37_F (-z9_Qt x) (z9_Qt x) (z9_Qt x)) + n73f_psi1 x δ h₀ ∧
      qOf (59 / 60 * x) * n37_F (-z9_Q x) (z9_Q x) (z9_Q x) =
        x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) / x) *
            n37_F (-1) (z9_Qt x) (z9_Qt x) +
          2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) / x) *
            n37_F (-z9_Qt x) (z9_Qt x) (z9_Qt x)) + n73f_psi2 x δ h₀ := by
  refine ⟨n73f_half_adm hx, fun δ h₀ hadm ↦ ?_⟩
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have hb2 : z9_b x * z9_b x = x := by rw [← sq]; exact z9_b_sq hx
  obtain ⟨⟨A1, -, A3⟩, ⟨B1, -, B3⟩⟩ :=
    n73f_theorem101 hx hadm.1 (n54_y_delta_lt hx hadm)
  have hrec := n73f_G_rec_p hx
  rw [← n73f_p_sq]
  constructor
  · obtain ⟨-, -, hF⟩ := (n73f_theorem100 hx (1 / 2)).2 δ h₀ hadm
    have hT : n37_T x (1 / 2) = 1 := by
      unfold n37_T; rw [show π * I * (2 * (1 / 2 : ℂ) - 1) / x = 0 by ring, Complex.exp_zero]
    have hz : cexp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
      rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
    rw [hT, hz, n73f_nu0_eq hx, show (1 / 2 - 1 / 2 - 1 : ℂ) / z9_b x = 0 - 1 / z9_b x by ring,
      show (1 / 2 - 1 / 2 : ℂ) / z9_b x = 0 by simp] at hF
    simp only [mul_one, one_pow] at hF
    unfold n73f_psi1
    have hq : qOf (11 / 60 * x) * qOf (-(11 / 60) * x) = 1 := by
      rw [show -(11 / 60) * x = -(11 / 60 * x) by ring]; exact n73f_qOf_mul_neg _
    set qE := qOf (11 / 60 * x)
    set ν := n73f_nuel (1 / 2) x
    set G1 := n37_F (-1) (n21_p x ^ 2) (n21_p x ^ 2)
    set Gr := n37_F (-n21_p x ^ 2) (n21_p x ^ 2) (n21_p x ^ 2)
    linear_combination qE * hF + qE * ν * (2 * π * I / x) * n21_I x δ 0 * hrec +
      qE * x⁻¹ * G1 * A1 + qE * x⁻¹ * Gr * A3 +
      x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) / x) * G1 +
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) / x) * Gr) * hq
  · obtain ⟨-, -, hF⟩ := (n73f_theorem100 hx (1 / 2 + x)).2 δ h₀ hadm
    have hT : n37_T x (1 / 2 + x) = 1 := by
      unfold n37_T
      rw [show π * I * (2 * (1 / 2 + x) - 1) / x = 2 * π * I by field_simp; ring,
        Complex.exp_two_pi_mul_I]
    have hz : cexp (2 * π * I * (1 / 2 + x)) = -z9_Q x := by
      rw [show 2 * π * I * (1 / 2 + x) = π * I + 2 * π * I * x by ring, Complex.exp_add,
        Complex.exp_pi_mul_I, z9_Q]; ring
    have e1 : (1 / 2 + x - 1 / 2 - 1) / z9_b x = z9_b x - 1 / z9_b x := by
      field_simp; linear_combination -2 * hb2
    have e2 : (1 / 2 + x - 1 / 2) / z9_b x = z9_b x := by
      field_simp; linear_combination -2 * hb2
    rw [hT, hz, n73f_nu0_eq hx, e1, e2] at hF
    simp only [mul_one, one_pow] at hF
    unfold n73f_psi2
    have hq : qOf (59 / 60 * x) * qOf (-(59 / 60) * x) = 1 := by
      rw [show -(59 / 60) * x = -(59 / 60 * x) by ring]; exact n73f_qOf_mul_neg _
    set qE := qOf (59 / 60 * x)
    set ν := n73f_nuel (1 / 2 + x) x
    set G1 := n37_F (-1) (n21_p x ^ 2) (n21_p x ^ 2)
    set Gr := n37_F (-n21_p x ^ 2) (n21_p x ^ 2) (n21_p x ^ 2)
    linear_combination qE * hF + qE * ν * (2 * π * I / x) * n21_I x δ (z9_b x) * hrec +
      qE * x⁻¹ * G1 * B1 + qE * x⁻¹ * Gr * B3 +
      x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) / x) * G1 +
        2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) / x) * Gr) * hq

/-- `Ψ₁(x) = G⁺₁(x) − x⁻¹(N·G⁺(−1/x))₁` (the period function of v95 Corollary 3, above the axis). -/
def n73f_Psi1 (x : ℂ) : ℂ :=
  qOf (11 / 60 * x) * n37_F (-1) (z9_Q x) (z9_Q x) -
    x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) / x) *
        n37_F (-1) (z9_Qt x) (z9_Qt x) +
      2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) / x) *
        n37_F (-z9_Qt x) (z9_Qt x) (z9_Qt x))

/-- `Ψ₂(x) = G⁺₂(x) − x⁻¹(N·G⁺(−1/x))₂`. -/
def n73f_Psi2 (x : ℂ) : ℂ :=
  qOf (59 / 60 * x) * n37_F (-z9_Q x) (z9_Q x) (z9_Q x) -
    x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) / x) *
        n37_F (-1) (z9_Qt x) (z9_Qt x) +
      2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) / x) *
        n37_F (-z9_Qt x) (z9_Qt x) (z9_Qt x))

/-- **v96 Corollary 4**, above the axis: `ψ = Ψ`, where `Ψ = G⁺ − x⁻¹N·G⁺(−1/x)` is the period
function of the Maass vector of v95 and `ψ` the function of kernel integrals.

Scope: `Im x > 0` only (`ψ` with any admissible line, as in `n73f_theorem102a`); the extension to
`ℂ′` (by Theorem 102 (c) and Corollary 3 of v95, the continuation of `Ψ`) is not formalised.
[formalises: v96 Corollary 4 (above the axis)] -/
theorem n73f_corollary4 (hx : 0 < x.im) (δ h₀ : ℝ) (hadm : n34_l_adm x (1 / 2) 0 δ h₀) :
    n73f_psi1 x δ h₀ = n73f_Psi1 x ∧ n73f_psi2 x δ h₀ = n73f_Psi2 x := by
  obtain ⟨h1, h2⟩ := (n73f_theorem102a hx).2 δ h₀ hadm
  unfold n73f_Psi1 n73f_Psi2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

end MockTheta.N73
