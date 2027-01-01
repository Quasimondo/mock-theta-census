module

public import MockTheta.N24C
import Mathlib.Tactic

/-!
# The exact formulas for `ψ₁*` and `ψ₀*` of the v12 Corollary

For `Im x > 0` (`q = e(x)`, `p = e(−1/(2x))`, `b = √x`) and an admissible `δ`:

* `n77_q15_cor12_psi1`: `ψ₁*(q) = P·J(1/(2b)) + (κ/2)[𝓑₂·p·W₃(p) − 𝓑₄·W(p)]`;
* `n77_q15_cor12_psi0`: `ψ₀*(q) = P·q^{1/2}·J(b + 1/(2b)) − i·q^{1/4}(κ/2)[𝓑₁·p·W₃(p) + 𝓑₃·W(p)]`,

from Theorem A (A↑), Theorem B (B3) and Theorem C of v12 (`n21_thmA`, `n21_thmB`,
`n24_thmC_special`), with `ψ₁* = Ψ(−1)`, `ψ₀* = q·Ψ(−q)`, `Ψ = n21_F q`.  (The results-graph has
no node for the v12 Corollary, so these carry no tag; they are inputs of v280 Corollary 148.)
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N24

lemma n77_q15_P_mul {x : ℂ} (hx : 0 < x.im) :
    n21_P x * (z9_b x * qOf (x / 8) * ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞)) = 1 := by
  have hP := n21_P_ne hx
  unfold n21_P at hP ⊢
  have hQ : (-qOf x; qOf x)_∞ ≠ 0 := fun h ↦ hP (by rw [h, zero_div])
  have hD : z9_b x * qOf (x / 8) * (n21_p x; n21_p x ^ 2)_∞ ≠ 0 := fun h ↦ hP (by
    rw [h, div_zero])
  field_simp
  exact div_self hD

/-- **v12 Corollary, the `ψ₁*` formula**. -/
theorem n77_q15_cor12_psi1 {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_F (qOf x) (-1) = n21_P x * n21_J x δ (1 / (2 * z9_b x)) +
      n24_kappa x / 2 * (n24_B2 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) -
        n24_B4 x * n21_W (n21_p x) 1) := by
  have hb := z9_b_ne_zero hx
  set u := 1 / (2 * z9_b x) with hu
  obtain ⟨-, hA, -⟩ := n21_thmA hx hδ hδ' u
  obtain ⟨-, -, hiff, h3⟩ := n21_thmB hx hδ hδ' u
  obtain ⟨hs, -⟩ := h3 (hiff.2 ⟨0, by simp [hu]⟩)
  obtain ⟨hB2, hB4, -, -, hk⟩ := n24_thmC_special hx hδ hδ'
  have e1 : cexp (π * I * u * z9_b x) = I := by
    rw [show π * I * u * z9_b x = π / 2 * I by rw [hu]; field_simp, Complex.exp_pi_div_two_mul_I]
  have e2 : cexp (2 * π * I * u * z9_b x) = -1 := by
    rw [show 2 * π * I * u * z9_b x = π * I by rw [hu]; field_simp, Complex.exp_pi_mul_I]
  have e3 : u - 1 / z9_b x = -(1 / (2 * z9_b x)) := by rw [hu]; field_simp; ring
  rw [e1, e2, hs, e3, hB2, hB4] at hA
  have hPm := n77_q15_P_mul hx
  have hP := n21_P_ne hx
  set c := n21_c x * qOf (-1 / x / 16) with hc
  have hk' : n21_P x * c = n24_kappa x / 2 := by rw [hk]; field_simp
  rw [hA]
  linear_combination (n21_P x * (z9_b x * qOf (x / 8) *
      ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞)) * n21_F (qOf x) (-1)) * I_mul_I -
    n21_F (qOf x) (-1) * hPm + (n24_B2 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) -
      n24_B4 x * n21_W (n21_p x) 1) * hk'

/-- **v12 Corollary, the `ψ₀*` formula** (`ψ₀* = q·Ψ(−q)`). -/
theorem n77_q15_cor12_psi0 {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) :
    qOf x * n21_F (qOf x) (-qOf x) =
      n21_P x * qOf (x / 2) * n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
      I * qOf (x / 4) * (n24_kappa x / 2) * (n24_B1 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) +
        n24_B3 x * n21_W (n21_p x) 1) := by
  have hb := z9_b_ne_zero hx
  have hbb : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have h12 : 1 / (2 * z9_b x) * z9_b x = 1 / 2 := by field_simp
  set u := z9_b x + 1 / (2 * z9_b x) with hu
  obtain ⟨-, hA, -⟩ := n21_thmA hx hδ hδ' u
  obtain ⟨-, -, hiff, h3⟩ := n21_thmB hx hδ hδ' u
  obtain ⟨hs, -⟩ := h3 (hiff.2 ⟨1, by simp [hu]; ring⟩)
  obtain ⟨-, -, hB1, hB3, hk⟩ := n24_thmC_special hx hδ hδ'
  have e1 : cexp (π * I * u * z9_b x) = I * qOf (x / 2) := by
    rw [show π * I * u * z9_b x = π / 2 * I + 2 * π * I * (x / 2) by
      rw [show π * I * u * z9_b x = π * I * (z9_b x * z9_b x) + π * I * (1 / (2 * z9_b x) * z9_b x)
        by rw [hu]; ring, hbb, h12]; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I, qOf]
  have e2 : cexp (2 * π * I * u * z9_b x) = -qOf x := by
    rw [show 2 * π * I * u * z9_b x = π * I + 2 * π * I * x by
      rw [show 2 * π * I * u * z9_b x = 2 * π * I * (z9_b x * z9_b x) +
        2 * π * I * (1 / (2 * z9_b x) * z9_b x) by rw [hu]; ring, hbb, h12]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, qOf]; ring
  have e3 : u - 1 / z9_b x = z9_b x - 1 / (2 * z9_b x) := by rw [hu]; field_simp; ring
  rw [e1, e2, hs, e3, hB1, hB3] at hA
  have hPm := n77_q15_P_mul hx
  have hP := n21_P_ne hx
  have hk' : n21_P x * (n21_c x * qOf (-1 / x / 16)) = n24_kappa x / 2 := by
    rw [hk]; field_simp
  have hq2 : qOf (x / 2) ^ 2 = qOf x := by
    unfold qOf; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq4 : qOf (x / 2) * qOf (-x / 4) = qOf (x / 4) := by
    unfold qOf; rw [← Complex.exp_add]; congr 1; ring
  rw [hA]
  linear_combination (-n21_F (qOf x) (-qOf x)) * hq2 -
    qOf (x / 2) ^ 2 * n21_F (qOf x) (-qOf x) * hPm +
    qOf (x / 2) ^ 2 * n21_F (qOf x) (-qOf x) * (n21_P x * (z9_b x * qOf (x / 8) *
      ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞))) * I_mul_I -
    I * (n24_B1 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) + n24_B3 x * n21_W (n21_p x) 1) *
      qOf (x / 2) * qOf (-x / 4) * hk' -
    I * (n24_B1 x * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) + n24_B3 x * n21_W (n21_p x) 1) *
      (n24_kappa x / 2) * hq4

end MockTheta.N77
