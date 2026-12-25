module

public import MockTheta.IrrMaass
public import MockTheta.IrrMaassSharp
public import MockTheta.IrrMaassSharpDeg
import Mathlib.Tactic

/-!
# v240, Theorem 257: `μ(W₂(1/b)), μ(L(1/b)) ≤ 18π²/(7(π² − 6))`

The construction of v239 Theorem 254 (`irr_maass`) with the sharp window divisor
`g_M^{(0,♯)}` of v240 Lemma P324 (`g0s`, multiplicity `max(⌊M/p⌋, ⌊2M/p⌋ − 1)`), whose degree is
`(4/3 − 8/π²) M² + o(M²)`; so `C_tot = 7/3 − 14/π²` and `μ ≤ 6/C_tot = 18π²/(7(π² − 6))`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

/-- The sharp window divisor `g_M^{(0,♯)}` of v240 Lemma P324, `C₀ = 4/3 − 8/π²`. -/
noncomputable def W257 : WinDiv where
  G := g0s
  C0 := 4 / 3 - 8 / π ^ 2
  monic := g0s_monic
  dvd := fun _ _ hs ↦ g0s_dvd_AA_BA hs
  cop := isCoprime_g0s_gM2
  log_le := fun _ hx s M ↦ abs_log_g0s_le hx s M
  lim := fun _ hs ↦ tendsto_g0s hs
  C0_nonneg := by
    have : 8 / π ^ 2 ≤ 4 / 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pi_gt_three]
    linarith
  C0_lt := by
    have : 0 < 8 / π ^ 2 := by positivity
    linarith

/-- **Theorem 257** of v240: for every integer `b ≥ 2`, the `ℚ(√2)` Maass companions `W₂(1/b)`
and `L(1/b)` (as in Theorem 254 of v239) are irrational, with irrationality exponent at most
`18π²/(7(π² − 6)) = 6.5585…`.

[formalises: v240 Theorem 257]

The proof of Theorem 254 (`irr_maass`) with the sharp window divisor `g_M^{(0,♯)}` (`W257`). -/
theorem theorem257 {b : ℤ} (hb : 2 ≤ b) :
    (Irrational (W2s (b : ℝ)⁻¹) ∧
      IrrExpLe (W2s (b : ℝ)⁻¹) (18 * π ^ 2 / (7 * (π ^ 2 - 6)))) ∧
    (Irrational (Ls (b : ℝ)⁻¹) ∧
      IrrExpLe (Ls (b : ℝ)⁻¹) (18 * π ^ 2 / (7 * (π ^ 2 - 6)))) := by
  have e : 6 / Ctot W257 = 18 * π ^ 2 / (7 * (π ^ 2 - 6)) := by
    have h1 : π ^ 2 - 6 ≠ 0 := by nlinarith [pi_gt_three]
    have hC : Ctot W257 = 7 * (π ^ 2 - 6) / (3 * π ^ 2) := by
      simp only [Ctot, W257]; field_simp; ring
    rw [hC]; field_simp; ring
  rw [← e]; exact irr_maass W257 hb

end MockTheta.V239
