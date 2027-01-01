module

public import QSeries.Analytic.RogersFineZero
import Mathlib.Tactic

/-!
# v286 Lemma P405 (a): `g₃,₃(w; Q) = g₃,₁(w; Q) = g₃,₃(Q/w; Q)` on `|Q| < |w| < 1`

`g₃,₃(w; Q) = Σ_n (Q/w)ⁿ/(w; Q)_{n+1}` and `g₃,₁(w; Q) = Σ_n Q^{n²+n}/((w; Q)_{n+1}(Q/w; Q)_{n+1})`
(the series of the text). The proof is the text's: the Rogers–Fine identity at `α = 0`
(`QSeries.Analytic.RogersFineZero.hasSum_rf0`) with base `Q`, `β = wQ`, `τ = Q/w`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic.RogersFineZero

/-- The universal mock theta function `g₃,₃(w; Q) = Σ_n (Q/w)ⁿ/(w; Q)_{n+1}`. -/
def n77_ac1_g33 (w Q : ℂ) : ℂ := ∑' n : ℕ, (Q / w) ^ n / (w; Q)_(n + 1)

/-- The terms `Q^{n²+n}/((w; Q)_{n+1}(Q/w; Q)_{n+1})` of `g₃,₁(w; Q)`. -/
def n77_ac1_g31t (w Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ (n ^ 2 + n) / ((w; Q)_(n + 1) * (Q / w; Q)_(n + 1))

/-- `g₃,₁(w; Q) = Σ_n Q^{n²+n}/((w; Q)_{n+1}(Q/w; Q)_{n+1})`. -/
def n77_ac1_g31 (w Q : ℂ) : ℂ := ∑' n : ℕ, n77_ac1_g31t w Q n

lemma n77_ac1_g31t_symm (w Q : ℂ) (hw : w ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    n77_ac1_g31t (Q / w) Q n = n77_ac1_g31t w Q n := by
  rw [n77_ac1_g31t, n77_ac1_g31t, show Q / (Q / w) = w by field_simp, mul_comm]

/-- On `|Q| < |w| < 1` the series of `g₃,₁(w; Q)` converges to `g₃,₃(w; Q)`. -/
theorem n77_ac1_hasSum_g31 {w Q : ℂ} (hQw : ‖Q‖ < ‖w‖) (hw : ‖w‖ < 1) :
    HasSum (n77_ac1_g31t w Q) (n77_ac1_g33 w Q) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hQw; linarith [norm_nonneg Q]
  have hQ1 : ‖Q‖ < 1 := hQw.trans hw
  have hτ : ‖Q / w‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hw0)]; exact hQw
  have hβn : ‖w * Q‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hQ1.le) hw
  have hβ : ∀ n, (w * Q; Q)_n ≠ 0 := poch_tau_ne hQ1 hβn
  have hw1 : (1 : ℂ) - w ≠ 0 := by
    have := poch_tau_ne hQ1 hw 1; rwa [qPochhammer_one] at this
  have hRF := (hasSum_rf0 hQ1 hτ hβ).mul_left (1 - w)⁻¹
  have h1 : n77_ac1_g33 w Q = (1 - w)⁻¹ * Fs Q (w * Q) (Q / w) := by
    rw [n77_ac1_g33, Fs, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [qPochhammer_succ]
    have := hβ n
    field_simp
  rw [h1]
  refine hRF.congr_fun fun n ↦ ?_
  have hτn := poch_tau_ne hQ1 hτ (n + 1)
  have hβn' := hβ n
  rw [n77_ac1_g31t, T, qPochhammer_succ (a := w), ← mul_pow,
    show w * Q * (Q / w) = Q ^ 2 by field_simp, ← pow_mul]
  have he : n ^ 2 + n = 2 * n + n * (n - 1) := by
    cases n with
    | zero => rfl
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [he, pow_add]
  field_simp

/-- **v286 Lemma P405 (a)** on `|Q| < |w| < 1`: the series of `g₃,₁(w; Q)` converges to
`g₃,₃(w; Q)`, and `g₃,₃(w; Q) = g₃,₁(w; Q) = g₃,₃(Q/w; Q)`.
Scope: the domain `|Q| < |w| < 1` of the text, with `Q ≠ 0` (implicit in the text: `w ∉ Q^ℤ`;
at `Q = 0` the last equation fails); the meromorphic continuation to
`ℂ ∖ ({0} ∪ Q^ℤ)` mentioned in parentheses is not formalised.
[formalises: v286 Lemma P405 (a)] -/
theorem n77_ac1_lemmaP405_a {w Q : ℂ} (hQ : Q ≠ 0) (hQw : ‖Q‖ < ‖w‖) (hw : ‖w‖ < 1) :
    HasSum (n77_ac1_g31t w Q) (n77_ac1_g33 w Q) ∧ n77_ac1_g33 w Q = n77_ac1_g31 w Q ∧
      n77_ac1_g31 w Q = n77_ac1_g33 (Q / w) Q := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hQw; linarith [norm_nonneg Q]
  have h := n77_ac1_hasSum_g31 hQw hw
  refine ⟨h, h.tsum_eq.symm, ?_⟩
  have hQw' : ‖Q‖ < ‖Q / w‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr hw0)]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hQ) hw
  have hw' : ‖Q / w‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hw0)]; exact hQw
  have h2 := n77_ac1_hasSum_g31 hQw' hw'
  rw [← h2.tsum_eq, n77_ac1_g31]
  exact tsum_congr fun n ↦ (n77_ac1_g31t_symm w Q hw0 hQ n).symm

end MockTheta.N77
