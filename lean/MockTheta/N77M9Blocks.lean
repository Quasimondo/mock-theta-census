module

public import MockTheta.N77M9Cert
import Mathlib.Tactic

/-!
# The ten constant-`γ` blocks of v276 Lemma P377 (3)

For each block `γ = g°`, `α ∈ [α₁°, α₂°]` of the table of Lemma P377 (3) (with the subdivision
of its proof) and each half, the descent inequality `E ≤ −κρ` holds as soon as the linear margin
`κ ≤ 2πc cos γ + σ log 2 |sin γ|` does (`σ` by the case of the proof: left `−1` for `γ ≥ 0`, `0`
for `γ < 0`; right `−1` for `γ ≤ 0`, `0` (Option A) or `1` (Option B) for `γ > 0`). The quadratic
margins at the ends of every subinterval are checked in ball arithmetic by `decide +kernel`.
Block names: `BC1, BC2, BC3` (B/C-1..3), `B4`, `C4`, `A1`, `A2`, `D1`, `D2`, `C55` (C5-5).
-/

@[expose] public section

open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N49

/-- Block `BC1` (`γ = -36°`, `α ∈ [-76°, -50°]`), left half. -/
theorem n77_m9_blk_BC1_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg (-36)) +
      (0 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg (-36))|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg (-36))
    (hα1 : n77_m9_deg (-76) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg (-50)) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-73)) with h0 | h0
  · exact n77_m9_subL (A := 76) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-70)) with h1 | h1
    · exact n77_m9_subL (A := 73) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-66)) with h2 | h2
      · exact n77_m9_subL (A := 70) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-62)) with h3 | h3
        · exact n77_m9_subL (A := 66) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg (-57)) with h4 | h4
          · exact n77_m9_subL (A := 62) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subL (A := 57) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `BC1` (`γ = -36°`, `α ∈ [-76°, -50°]`), right half. -/
theorem n77_m9_blk_BC1_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg (-36)) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg (-36))|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg (-36))
    (hα1 : n77_m9_deg (-76) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg (-50)) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-73)) with h0 | h0
  · exact n77_m9_subR (A := 76) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-70)) with h1 | h1
    · exact n77_m9_subR (A := 73) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-66)) with h2 | h2
      · exact n77_m9_subR (A := 70) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-62)) with h3 | h3
        · exact n77_m9_subR (A := 66) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg (-57)) with h4 | h4
          · exact n77_m9_subR (A := 62) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subR (A := 57) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `BC2` (`γ = -20°`, `α ∈ [-84°, -30°]`), left half. -/
theorem n77_m9_blk_BC2_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg (-20)) +
      (0 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg (-20))|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg (-20))
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg (-30)) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-75)) with h0 | h0
  · exact n77_m9_subL (A := 84) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-65)) with h1 | h1
    · exact n77_m9_subL (A := 75) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-55)) with h2 | h2
      · exact n77_m9_subL (A := 65) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-45)) with h3 | h3
        · exact n77_m9_subL (A := 55) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg (-36)) with h4 | h4
          · exact n77_m9_subL (A := 45) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subL (A := 36) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `BC2` (`γ = -20°`, `α ∈ [-84°, -30°]`), right half. -/
theorem n77_m9_blk_BC2_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg (-20)) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg (-20))|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg (-20))
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg (-30)) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-75)) with h0 | h0
  · exact n77_m9_subR (A := 84) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-65)) with h1 | h1
    · exact n77_m9_subR (A := 75) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-55)) with h2 | h2
      · exact n77_m9_subR (A := 65) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-45)) with h3 | h3
        · exact n77_m9_subR (A := 55) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg (-36)) with h4 | h4
          · exact n77_m9_subR (A := 45) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subR (A := 36) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `BC3` (`γ = 0°`, `α ∈ [-84°, -2°]`), left half. -/
theorem n77_m9_blk_BC3_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 0) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 0)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 0)
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg (-2)) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-70)) with h0 | h0
  · exact n77_m9_subL (A := 84) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-50)) with h1 | h1
    · exact n77_m9_subL (A := 70) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-30)) with h2 | h2
      · exact n77_m9_subL (A := 50) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-15)) with h3 | h3
        · exact n77_m9_subL (A := 30) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg (-6)) with h4 | h4
          · exact n77_m9_subL (A := 15) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subL (A := 6) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `BC3` (`γ = 0°`, `α ∈ [-84°, -2°]`), right half. -/
theorem n77_m9_blk_BC3_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 0) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 0)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 0)
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg (-2)) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-70)) with h0 | h0
  · exact n77_m9_subR (A := 84) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-50)) with h1 | h1
    · exact n77_m9_subR (A := 70) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-30)) with h2 | h2
      · exact n77_m9_subR (A := 50) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-15)) with h3 | h3
        · exact n77_m9_subR (A := 30) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg (-6)) with h4 | h4
          · exact n77_m9_subR (A := 15) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subR (A := 6) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `B4` (`γ = 41°`, `α ∈ [-84°, 29°]`), left half. -/
theorem n77_m9_blk_B4_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 41) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 41)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 41)
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 29) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-49)) with h0 | h0
  · exact n77_m9_subL (A := 84) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subL (A := 49) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subL (A := 29) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `B4` (`γ = 41°`, `α ∈ [-84°, 29°]`), right half. -/
theorem n77_m9_blk_B4_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 41) +
      (0 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 41)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 41)
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 29) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-49)) with h0 | h0
  · exact n77_m9_subR (A := 84) (ik := 1) (mk := 1) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subR (A := 49) (ik := 1) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subR (A := 29) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `C4` (`γ = 52°`, `α ∈ [-84°, 40°]`), left half. -/
theorem n77_m9_blk_C4_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 52) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 52)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 52)
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 40) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-38)) with h0 | h0
  · exact n77_m9_subL (A := 84) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subL (A := 38) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subL (A := 40) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `C4` (`γ = 52°`, `α ∈ [-84°, 40°]`), right half. -/
theorem n77_m9_blk_C4_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 52) +
      (0 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 52)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 52)
    (hα1 : n77_m9_deg (-84) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 40) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-38)) with h0 | h0
  · exact n77_m9_subR (A := 84) (ik := 1) (mk := 1) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subR (A := 38) (ik := 1) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subR (A := 40) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `A1` (`γ = 47°`, `α ∈ [-83°, 31°]`), left half. -/
theorem n77_m9_blk_A1_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 47) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 47)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 47)
    (hα1 : n77_m9_deg (-83) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 31) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-43)) with h0 | h0
  · exact n77_m9_subL (A := 83) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subL (A := 43) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subL (A := 31) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `A1` (`γ = 47°`, `α ∈ [-83°, 31°]`), right half. -/
theorem n77_m9_blk_A1_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 47) +
      (1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 47)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 47)
    (hα1 : n77_m9_deg (-83) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 31) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-43)) with h0 | h0
  · exact n77_m9_subR (A := 83) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subR (A := 43) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subR (A := 31) (ik := 0) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `A2` (`γ = 83°`, `α ∈ [-60°, 62°]`), left half. -/
theorem n77_m9_blk_A2_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 83) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 83)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 83)
    (hα1 : n77_m9_deg (-60) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 62) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-7)) with h0 | h0
  · exact n77_m9_subL (A := 60) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subL (A := 7) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subL (A := 62) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `A2` (`γ = 83°`, `α ∈ [-60°, 62°]`), right half. -/
theorem n77_m9_blk_A2_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 83) +
      (1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 83)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 83)
    (hα1 : n77_m9_deg (-60) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 62) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-7)) with h0 | h0
  · exact n77_m9_subR (A := 60) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subR (A := 7) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subR (A := 62) (ik := 0) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `D1` (`γ = 10°`, `α ∈ [-82°, 6°]`), left half. -/
theorem n77_m9_blk_D1_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 10) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 10)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 10)
    (hα1 : n77_m9_deg (-82) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 6) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-70)) with h0 | h0
  · exact n77_m9_subL (A := 82) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-50)) with h1 | h1
    · exact n77_m9_subL (A := 70) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-30)) with h2 | h2
      · exact n77_m9_subL (A := 50) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-10)) with h3 | h3
        · exact n77_m9_subL (A := 30) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg 0) with h4 | h4
          · exact n77_m9_subL (A := 10) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subL (A := 6) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `D1` (`γ = 10°`, `α ∈ [-82°, 6°]`), right half. -/
theorem n77_m9_blk_D1_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 10) +
      (1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 10)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 10)
    (hα1 : n77_m9_deg (-82) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 6) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-70)) with h0 | h0
  · exact n77_m9_subR (A := 82) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg (-50)) with h1 | h1
    · exact n77_m9_subR (A := 70) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · rcases le_total (β - δ) (n77_m9_deg (-30)) with h2 | h2
      · exact n77_m9_subR (A := 50) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 h2 hρ
      · rcases le_total (β - δ) (n77_m9_deg (-10)) with h3 | h3
        · exact n77_m9_subR (A := 30) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide +kernel) (by decide +kernel) hlin hadm hγ h2 h3 hρ
        · rcases le_total (β - δ) (n77_m9_deg 0) with h4 | h4
          · exact n77_m9_subR (A := 10) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h3 h4 hρ
          · exact n77_m9_subR (A := 6) (ik := 0) (mk := 2) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide +kernel) (by decide +kernel) hlin hadm hγ h4 hα2 hρ

/-- Block `D2` (`γ = 80°`, `α ∈ [-68°, 58°]`), left half. -/
theorem n77_m9_blk_D2_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 80) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 80)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 80)
    (hα1 : n77_m9_deg (-68) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 58) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-10)) with h0 | h0
  · exact n77_m9_subL (A := 68) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subL (A := 10) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subL (A := 58) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `D2` (`γ = 80°`, `α ∈ [-68°, 58°]`), right half. -/
theorem n77_m9_blk_D2_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 80) +
      (1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 80)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 80)
    (hα1 : n77_m9_deg (-68) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 58) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-10)) with h0 | h0
  · exact n77_m9_subR (A := 68) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subR (A := 10) (ik := 1) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subR (A := 58) (ik := 0) (mk := 2) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `C55` (`γ = 75°`, `α ∈ [-65°, 64°]`), left half. -/
theorem n77_m9_blk_C55_L {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 75) +
      (-1 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 75)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 75)
    (hα1 : n77_m9_deg (-65) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 64) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-15)) with h0 | h0
  · exact n77_m9_subL (A := 65) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subL (A := 15) (ik := 0) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subL (A := 64) (ik := 1) (mk := 0) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

/-- Block `C55` (`γ = 75°`, `α ∈ [-65°, 64°]`), right half. -/
theorem n77_m9_blk_C55_R {κ c β δ ρ : ℝ}
    (hlin : κ ≤ 2 * π * c * Real.cos (n77_m9_deg 75) +
      (0 : ℤ) * Real.log 2 * |Real.sin (n77_m9_deg 75)|)
    (hadm : n49_adm β δ) (hγ : β + δ = n77_m9_deg 75)
    (hα1 : n77_m9_deg (-65) ≤ β - δ) (hα2 : β - δ ≤ n77_m9_deg 64) (hρ : 0 ≤ ρ) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  rcases le_total (β - δ) (n77_m9_deg (-15)) with h0 | h0
  · exact n77_m9_subR (A := 65) (ik := 1) (mk := 1) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) hlin hadm hγ hα1 h0 hρ
  · rcases le_total (β - δ) (n77_m9_deg 0) with h1 | h1
    · exact n77_m9_subR (A := 15) (ik := 1) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h0 h1 hρ
    · exact n77_m9_subR (A := 64) (ik := 0) (mk := 1) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hlin hadm hγ h1 hα2 hρ

end MockTheta.N77
