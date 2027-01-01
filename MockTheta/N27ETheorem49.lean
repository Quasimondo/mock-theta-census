module

public import MockTheta.N27EPropM
public import QSeries.Modular.EtaDual
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic

/-!
# Theorem 49 of v65: `μ(½; τ)` as two Appell–Lerch sums

For `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`, `c = e^{πi/4}τ^{−1/2}`:

  `μ(½; τ) = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·m(1, P², P)`
  `       = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·[𝔪(P²) − φ(P)⁴/(4(P²; P²)∞³)]`
  `       = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·𝔪(P²) − R^{−1/4}·φ(R)⁴/(4(R²; R²)∞³)`
  (`n27_theorem49`).

The first line is Proposition M (`n27_propositionM`) at `σ = −τ`, `w = ½`; the second is Lemma
P22 (`MockTheta.N14.n14_lemmaP22`); the third uses `φ(P) = (iτ)^{1/2}φ(R)` (Jacobi's
`θ₃(−1/σ) = (−iσ)^{1/2}θ₃(σ)`, Mathlib's `jacobiTheta₂_functional_equation`) and the eta law
`P^{1/12}(P²; P²)∞ = (iτ)^{1/2}R^{1/12}(R²; R²)∞` (`QSeries.Modular.qPochhammerInf_self_dual`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Identities QSeries.Modular MockTheta.N14

variable {τ : ℂ}

/-- `(iτ)^{−1/2} = −i·c` for `Im τ < 0`, `c = e^{πi/4}τ^{−1/2}`. -/
lemma n27_e_cpow_I_mul (hτ : τ.im < 0) : (I * τ) ^ (-(1 / 2) : ℂ) = -I * n27_cc τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have harg : I.arg + τ.arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_I]
    have h1 := Complex.arg_neg_iff.2 hτ
    have h2 := Complex.neg_pi_lt_arg τ
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.mul_cpow harg, n27_cc, Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I,
    ← mul_assoc, neg_mul, n27_e_I_mul_cexp, n27_e_neg_cexp_sub]
  congr 2
  ring

lemma n27_e_cexp_pi_half : cexp (π * I * (1 / 2)) = I := by
  rw [show π * I * (1 / 2) = π * I / 2 + 0 by ring, ← n27_e_I_mul_cexp, Complex.exp_zero,
    mul_one]

/-- `φ(e^{πit}) = θ₃(t)` (Mathlib's `jacobiTheta`). -/
lemma n27_e_phi_eq (t : ℂ) : n14_phi (cexp (π * I * t)) = jacobiTheta t := by
  rw [n14_phi, jacobiTheta]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  have h : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    have h1 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq n
    rw [← Int.cast_natCast, h1]
    push_cast
    ring
  rw [h]
  ring

/-- **Theorem 49** (v65 §4): for `Im τ < 0`, with `R = e^{−πiτ}`, `P = e^{πi/τ}`,
`c = e^{πi/4}τ^{−1/2}`,
`μ(½; τ) = R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·m(1, P², P)`
`= R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·[𝔪(P²) − φ(P)⁴/(4(P²; P²)∞³)]`
`= R^{−1/4}·𝔪(R²) − i·c·P^{−1/4}·𝔪(P²) − R^{−1/4}·φ(R)⁴/(4(R²; R²)∞³)`.

Scope: exactly the three lines of the text. `μ(½; τ) = n27_mu τ (1/2) = ½·h(0; −τ)` (Mordell's
integral), `R^{−1/4} = e^{πiτ/4}`, `P^{−1/4} = e^{−πi/(4τ)}` (`n27_Pp τ (−1/4)`),
`c = n27_cc τ`, `m = n14_m` (Hickerson–Mortenson's `m(x, q, z)`), `𝔪(q) = m(1, q, −1)`
(`n14_frakm`), `φ(r) = Σ_{n∈ℤ} r^{n²}` (`n14_phi`). Proof as in the text: Proposition M at
`σ = −τ`, `w = ½`; Lemma P22; the theta and eta transformations.
[formalises: v65 Theorem 49] -/
theorem n27_theorem49 {τ : ℂ} (hτ : τ.im < 0) :
    n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
        I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_m 1 (n27_P τ ^ 2) (n27_P τ) ∧
    n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
        I * n27_cc τ * n27_Pp τ (-(1 / 4)) * (n14_frakm (n27_P τ ^ 2) -
          n14_phi (n27_P τ) ^ 4 / (4 * (n27_P τ ^ 2; n27_P τ ^ 2)_∞ ^ 3)) ∧
    n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
        I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
        cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3) := by
  set σ := -τ with hσ_def
  have hσ : 0 < σ.im := by simpa [hσ_def] using hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτσ : τ = -σ := by rw [hσ_def, neg_neg]
  -- the point `w = ½` is off the lattice
  have hw : ∀ m n : ℤ, (1 / 2 : ℂ) ≠ m + n * σ := by
    intro m n h
    have him := congrArg Complex.im h
    simp only [Complex.div_ofNat_im, Complex.one_im, zero_div, Complex.add_im,
      Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul, add_zero, zero_add] at him
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.1 him.symm with h | h
      · exact h
      · exact absurd h hσ.ne'
    have hn' : n = 0 := by exact_mod_cast hn
    rw [hn', Int.cast_zero, zero_mul, add_zero] at h
    have h2 : (2 : ℂ) * m = 1 := by rw [← h]; norm_num
    have h3 : (2 : ℤ) * m = 1 := by exact_mod_cast h2
    omega
  have hM := (n27_propositionM hσ).1 (1 / 2) hw
  -- the first line
  have hq0 : cexp (2 * π * I * σ) ≠ 0 := Complex.exp_ne_zero _
  have hq := n27_e_norm_lt_one hσ
  have hP0 := n27_e_p_ne_zero σ
  have hR2 : n27_R τ ^ 2 = cexp (2 * π * I * σ) := by
    rw [n27_R, ← Complex.exp_nat_mul, hσ_def]; congr 1; push_cast; ring
  have hPP : n27_P τ = n27_e_p σ := by
    rw [n27_P, n27_e_p, hτσ]; congr 1; field_simp
  have hA : n27_e_A σ (1 / 2) = I * (n27_e_Th0 σ * n14_frakm (cexp (2 * π * I * σ))) := by
    rw [n27_e_A_eq, n27_e_Th0_eq hσ, n14_frakm, appellLerch,
      show cexp (2 * π * I * (1 / 2)) = -1 by
        rw [show 2 * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I],
      n27_e_cexp_pi_half]
    have hj : jTheta (cexp (2 * π * I * σ)) (-1) ≠ 0 :=
      jTheta_ne_zero hq0 hq (by norm_num) (neg_one_ne_zpow two_ne_zero hq)
    generalize cexp (2 * π * I * σ) = q at hj ⊢
    norm_num
    field_simp
  have hB : n27_e_B σ (1 / 2) = cexp (π * I * (1 / 2) / σ) *
      (n27_e_Th1 σ * n14_m 1 (n27_e_p σ ^ 2) (n27_e_p σ)) := by
    have h1 : n27_e_p σ * cexp (2 * π * I * (1 / 2) / σ) = 1 := by
      rw [n27_e_p, ← Complex.exp_add,
        show -(π * I / σ) + 2 * π * I * (1 / 2) / σ = 0 by ring, Complex.exp_zero]
    have hj := n27_e_Th1_ne_zero hσ
    rw [n27_e_Th1_eq hσ] at hj
    rw [n27_e_B_eq, h1, n27_e_Th1_eq hσ, n14_m, appellLerch]
    generalize jTheta (n27_e_p σ ^ 2) (n27_e_p σ) = j at hj ⊢
    field_simp
  have c1 : n27_e_qp σ (-(1 / 8)) = cexp (π * I * τ / 4) := by
    rw [n27_e_qp, hσ_def]; congr 1; ring
  have c2 : n27_e_qtp σ (1 / 8) * cexp (π * I * (1 / 2) / σ) = n27_Pp τ (-(1 / 4)) := by
    rw [n27_e_qtp, ← Complex.exp_add, n27_Pp, hσ_def]; congr 1; field_simp; ring
  have c3 : (-I * σ) ^ (-(1 / 2) : ℂ) = -I * n27_cc τ := by
    rw [hσ_def, show -I * -τ = I * τ by ring]; exact n27_e_cpow_I_mul hτ
  have c4 : cexp (π * I * (1 / 2 - 1 / 2) ^ 2 / σ) = 1 := by simp
  have hmu : n27_mu τ (1 / 2) = 1 / 2 * n27_e_h σ (1 / 2 - 1 / 2) := by
    rw [n27_mu, n27_e_h, hσ_def]
  have h0 := n27_e_Th0_ne_zero hσ
  have h1 := n27_e_Th1_ne_zero hσ
  have hfirst : n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_m 1 (n27_P τ ^ 2) (n27_P τ) := by
    rw [hmu, hM, hA, hB, c4, hR2, hPP, c1, ← c2, c3]
    generalize n27_e_Th0 σ = t0 at h0 ⊢
    generalize n27_e_Th1 σ = t1 at h1 ⊢
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hPn : ‖n27_P τ‖ < 1 := by rw [hPP]; exact n27_e_p_norm hσ
  have hP0' : n27_P τ ≠ 0 := by rw [hPP]; exact hP0
  have hsecond : n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * (n14_frakm (n27_P τ ^ 2) -
        n14_phi (n27_P τ) ^ 4 / (4 * (n27_P τ ^ 2; n27_P τ ^ 2)_∞ ^ 3)) := by
    rw [hfirst, n14_lemmaP22.2 (n27_P τ) hP0' hPn]
  refine ⟨hfirst, hsecond, ?_⟩
  -- the transformation of `φ(r)⁴/(r²; r²)∞³`
  set s := (-I * σ) ^ (1 / 2 : ℂ) with hs_def
  have hs0 : s ≠ 0 := by
    rw [hs_def]
    exact Complex.cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by simp) (n27_e_sigma_ne_zero hσ)))
  have hIc : I * n27_cc τ = -s⁻¹ := by
    have := c3
    rw [Complex.cpow_neg, ← hs_def] at this
    linear_combination this
  have hRe : n27_R τ = cexp (π * I * σ) := by rw [n27_R, hσ_def]; congr 1; ring
  have hPe : n27_P τ = cexp (π * I * (-1 / σ)) := by rw [n27_P, hτσ]; congr 1; field_simp
  have hφ : n14_phi (n27_P τ) = s * n14_phi (n27_R τ) := by
    rw [hRe, hPe, n27_e_phi_eq, n27_e_phi_eq, jacobiTheta_eq_jacobiTheta₂,
      jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation 0 σ, zero_div, ← hs_def]
    field_simp
    simp
  have hη := qPochhammerInf_self_dual hσ
  rw [← hs_def] at hη
  have hq1 : qOf (-1 / σ) = n27_P τ ^ 2 := by
    rw [qOf, hPe, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq2 : qOf σ = n27_R τ ^ 2 := by
    rw [qOf, hRe, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq1, hq2] at hη
  have ha3 : n27_Pp τ (-(1 / 4)) = (qOf (-1 / σ / 24) ^ 3)⁻¹ := by
    rw [n27_Pp, qOf, ← Complex.exp_nat_mul, ← Complex.exp_neg, hτσ]; congr 1; push_cast
    field_simp; ring
  have hb3 : cexp (π * I * τ / 4) = (qOf (σ / 24) ^ 3)⁻¹ := by
    rw [qOf, ← Complex.exp_nat_mul, ← Complex.exp_neg, hτσ]; congr 1; push_cast; ring
  have ha0 : qOf (-1 / σ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hb0 : qOf (σ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hJR : (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ≠ 0 := by
    rw [← hq2]; exact qPochhammerInf_self_ne_zero (n27_e_norm_lt_one hσ)
  have hJP : (n27_P τ ^ 2; n27_P τ ^ 2)_∞ =
      s * (qOf (σ / 24) * (n27_R τ ^ 2; n27_R τ ^ 2)_∞) / qOf (-1 / σ / 24) := by
    rw [← hη]
    generalize qOf (-1 / σ / 24) = a at ha0 ⊢
    field_simp
  rw [hsecond, hφ, hJP, ha3, hb3]
  generalize qOf (-1 / σ / 24) = a at ha0 ⊢
  generalize qOf (σ / 24) = b at hb0 ⊢
  generalize (n27_R τ ^ 2; n27_R τ ^ 2)_∞ = J at hJR ⊢
  rw [hIc]
  field_simp
  ring

end MockTheta.N27
