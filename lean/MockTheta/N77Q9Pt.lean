module

public import MockTheta.N77Q9Pa
public import MockTheta.N77Q9Pb
import Mathlib.Tactic

/-!
# v280 Lemma P387: the certified 12-patch descent atlas

* `n77_q9_LDs`, `n77_q9_RDs`: a straight admissible left / right ray (`−90° < α < γ < 90°`,
  `α = ε − γ`) on which `ψ⁻ ≤ −κρ` (resp. `ψ⁺ ≤ −κρ`) for all `ρ ≥ 0`;
* `n77_q9_LDb`: a one-bend left contour `L₁ ∪ L₂` (angle conditions of v280 Lemma P386 (2)) with
  `ψ_L ≤ −κ|w|`;
* `n77_q9_RDb`: a one-bend right contour `R₁ ∪ R₂` (angle conditions of v280 Lemma P386 (3)) with
  `ψ_L ≤ −κ|w|` on `R₁` and on `R₂` up to `u_c`, `ψ_R ≤ −κ|w|` beyond;
* `n77_q9_patch`: every `(a, ε)` of a patch has a left and a right descent contour;
* `n77_q9_P387_descent`: all 12 patches of the table of v280 Lemma P387.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- Admissibility `−90° < α < γ < 90°` of a ray with `α = ε − γ` (`γ` in degrees). -/
abbrev n77_q9_adm (ε γ : ℝ) : Prop :=
  -(π / 2) < ε - γ * π / 180 ∧ ε - γ * π / 180 < γ * π / 180 ∧ γ * π / 180 < π / 2

/-- A straight admissible left ray with `E_L ≤ −κρ` (`ψ⁻` with parameter `c`). -/
abbrev n77_q9_LDs (κ c ε γ : ℝ) : Prop :=
  n77_q9_adm ε γ ∧ ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL (ε / 2) (γ * π / 180 - ε / 2) ρ c ≤ -(κ * ρ)

/-- A straight admissible right ray with `E_R ≤ −κρ` (`ψ⁺` with parameter `c`). -/
abbrev n77_q9_RDs (κ c ε γ : ℝ) : Prop :=
  n77_q9_adm ε γ ∧ ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER (ε / 2) (γ * π / 180 - ε / 2) ρ c ≤ -(κ * ρ)

/-- A one-bend left contour `w = −ρe^{iα₁}` (`ρ ≤ r_c`), `w = −r_c e^{iα₁} − ue^{iα₂}` with
`ψ_L ≤ −κ|w|`-type bounds, under the angle conditions of v280 Lemma P386 (2). -/
abbrev n77_q9_LDb (κ a ε α1 rc α2 : ℝ) : Prop :=
  (0 < α2 ∧ α2 < α1 ∧ α1 < 89 ∧ 0 < rc ∧ 0 < ε - α1 * π / 180 ∧ ε - α1 * π / 180 < 88 * π / 180 ∧
    α2 * π / 180 < ε - α2 * π / 180 ∧ ε - α2 * π / 180 < 88 * π / 180) ∧
  (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rc → n77_q9_psiL ε a (-(ρ : ℂ) * n77_q9_eD α1) ≤ -(κ * ρ)) ∧
  (∀ u : ℝ, 0 ≤ u →
    n77_q9_psiL ε a (-(rc : ℂ) * n77_q9_eD α1 - u * n77_q9_eD α2) ≤ -(κ * (u + rc)))

/-- A one-bend right contour `w = ρe^{i(ε−γ₀)}` (`ρ ≤ r_c`), `w = r_c e^{i(ε−γ₀)} + ue^{iψ_R}`,
with `ψ_L` up to `u = u_c` and `ψ_R` beyond, under the angle conditions of v280 Lemma P386 (3). -/
abbrev n77_q9_RDb (κ a ε γ0 rc ψR uc : ℝ) : Prop :=
  (0 < γ0 ∧ γ0 < 177 / 2 ∧ 0 < rc ∧ rc ≤ 43 / 20 ∧ -45 ≤ ψR ∧ ψR < 0 ∧ 0 ≤ uc) ∧
  (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rc →
    n77_q9_psiL ε a (ρ * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I)) ≤ -(κ * ρ)) ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ uc → n77_q9_psiL ε a (rc * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) +
    u * n77_q9_eD ψR) ≤ -(κ * (u + rc))) ∧
  (∀ u : ℝ, uc ≤ u → n77_q9_psiR ε a (rc * cexp (((ε - γ0 * π / 180 : ℝ) : ℂ) * I) +
    u * n77_q9_eD ψR) ≤ -(κ * (u + rc)))

/-- A patch: for `a ∈ [a_min, a_max]`, `ε ∈ [ε₋°, ε₊°]` there are a left and a right descent
contour; `c₋ = a`, `c₊ = 1 − a` for `J`, `c₋ = 1 + a`, `c₊ = −a` for `J − I` (`JI = true`). -/
def n77_q9_patch (JI : Bool) (amin amax e0 e1 κ : ℝ) : Prop :=
  ∀ a ε : ℝ, amin ≤ a → a ≤ amax → e0 * π / 180 ≤ ε → ε ≤ e1 * π / 180 →
    ((∃ γ, n77_q9_LDs κ (if JI then 1 + a else a) ε γ) ∨
      ∃ α1 rc α2, n77_q9_LDb κ a ε α1 rc α2) ∧
    ((∃ γ, n77_q9_RDs κ (if JI then -a else 1 - a) ε γ) ∨
      ∃ γ0 rc ψR uc, n77_q9_RDb κ a ε γ0 rc ψR uc)

/-- **Patch `J-half`** of v280 Lemma P387: for all `a ∈ [1/2, 1/2]` and `ε ∈ [-164°, 161°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 3/100`. -/
theorem n77_q9_Jh_patch :
    n77_q9_patch false (1 / 2) (1 / 2) (-164) 161 (3 / 100) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε ((-155) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-153 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-139) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-137 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-107) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-105 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-43) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-41 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_L3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (85 * π / 180) with h4 | h4
    · exact Or.inl ⟨(87 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_L4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (151 * π / 180) with h5 | h5
    · exact Or.inl ⟨(153 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_L5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inr ⟨87, 2, (147 / 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        by linarith, by linarith, by linarith, by linarith⟩,
        n77_q9_Jh_L6_blk a ε (by linarith) (by linarith) (by linarith)⟩
  · -- right
    rcases le_or_gt ε ((-155) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-153 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-139) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-137 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-107) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-105 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-43) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-41 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_R3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (85 * π / 180) with h4 | h4
    · exact Or.inl ⟨(87 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_R4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (151 * π / 180) with h5 | h5
    · exact Or.inl ⟨(153 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_Jh_R5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨(163 / 2), ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_Jh_R6_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `JI-half`** of v280 Lemma P387: for all `a ∈ [1/2, 1/2]` and `ε ∈ [-16°, 169.5°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_JIh_patch :
    n77_q9_patch true (1 / 2) (1 / 2) (-16) (339 / 2) (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε (2 * π / 180) with h0 | h0
    · exact Or.inl ⟨(3 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JIh_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (168 * π / 180) with h1 | h1
    · exact Or.inl ⟨85, ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JIh_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨(171 / 2), ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JIh_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε (0 * π / 180) with h0 | h0
    · exact Or.inr ⟨(173 / 2), 2, (-20), (80491 / 65536), ⟨by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩,
          n77_q9_JIh_R0_blk a ε (by linarith) (by linarith) (by linarith)⟩
    rcases le_or_gt ε (5 * π / 180) with h1 | h1
    · exact Or.inl ⟨(173 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JIh_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (90 * π / 180) with h2 | h2
    · exact Or.inl ⟨87, ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JIh_R2a_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨87, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JIh_R2b_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `J-1`** of v280 Lemma P387: for all `a ∈ [1/20, 3/25]` and `ε ∈ [-169°, 42°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/50`. -/
theorem n77_q9_J1_patch :
    n77_q9_patch false (1 / 20) (3 / 25) (-169) 42 (1 / 50) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε ((-165) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-163 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-159) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-157 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-147) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-145 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-123) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-121 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_L3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-75) * π / 180) with h4 | h4
    · exact Or.inl ⟨(-73 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_L4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (21 * π / 180) with h5 | h5
    · exact Or.inl ⟨(23 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_L5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨22, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J1_L6_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε ((-165) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-163 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-159) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-157 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-147) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-145 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-123) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-121 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_R3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-75) * π / 180) with h4 | h4
    · exact Or.inl ⟨(-73 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_R4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (21 * π / 180) with h5 | h5
    · exact Or.inl ⟨(23 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J1_R5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨22, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J1_R6_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `J-2`** of v280 Lemma P387: for all `a ∈ [1/10, 11/50]` and `ε ∈ [-167°, 78°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_J2_patch :
    n77_q9_patch false (1 / 10) (11 / 50) (-167) 78 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε ((-161) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-159 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-151) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-149 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-131) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-129 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-91) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-89 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_L3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-11) * π / 180) with h4 | h4
    · exact Or.inl ⟨(-9 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_L4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨40, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J2_L5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε ((-161) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-159 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-151) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-149 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-131) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-129 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-91) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-89 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_R3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-11) * π / 180) with h4 | h4
    · exact Or.inl ⟨(-9 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J2_R4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨40, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J2_R5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `J-3`** of v280 Lemma P387: for all `a ∈ [1/5, 2/5]` and `ε ∈ [-164°, 114°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_J3_patch :
    n77_q9_patch false (1 / 5) (2 / 5) (-164) 114 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε ((-155) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-153 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-139) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-137 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-107) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-105 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-43) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-41 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_L3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (85 * π / 180) with h4 | h4
    · exact Or.inl ⟨(87 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_L4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨58, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J3_L5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε ((-155) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-153 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-139) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-137 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-107) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-105 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-43) * π / 180) with h3 | h3
    · exact Or.inl ⟨(-41 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_R3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (85 * π / 180) with h4 | h4
    · exact Or.inl ⟨(87 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J3_R4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨58, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J3_R5_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `J-4`** of v280 Lemma P387: for all `a ∈ [7/20, 17/25]` and `ε ∈ [-156°, 138°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_J4_patch :
    n77_q9_patch false (7 / 20) (17 / 25) (-156) 138 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε ((-139) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-137 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-107) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-105 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-43) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-41 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (85 * π / 180) with h3 | h3
    · exact Or.inl ⟨(87 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_L3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨70, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J4_L4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε ((-139) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-137 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-107) * π / 180) with h1 | h1
    · exact Or.inl ⟨(-105 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε ((-43) * π / 180) with h2 | h2
    · exact Or.inl ⟨(-41 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (85 * π / 180) with h3 | h3
    · exact Or.inl ⟨(87 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J4_R3_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨70, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J4_R4_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `J-5`** of v280 Lemma P387: for all `a ∈ [16/25, 22/25]` and `ε ∈ [-128°, 154°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_J5_patch :
    n77_q9_patch false (16 / 25) (22 / 25) (-128) 154 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε ((-83) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-81 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J5_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (5 * π / 180) with h1 | h1
    · exact Or.inl ⟨(7 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J5_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨78, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J5_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε ((-83) * π / 180) with h0 | h0
    · exact Or.inl ⟨(-81 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J5_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (5 * π / 180) with h1 | h1
    · exact Or.inl ⟨(7 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J5_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨78, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J5_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `J-6`** of v280 Lemma P387: for all `a ∈ [17/20, 1]` and `ε ∈ [-84°, 162°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_J6_patch :
    n77_q9_patch false (17 / 20) 1 (-84) 162 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε (5 * π / 180) with h0 | h0
    · exact Or.inl ⟨(7 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J6_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨82, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J6_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε (5 * π / 180) with h0 | h0
    · exact Or.inl ⟨(7 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_J6_R0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨82, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_J6_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `JI-1`** of v280 Lemma P387: for all `a ∈ [0, 3/20]` and `ε ∈ [-30°, 164°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_JI1_patch :
    n77_q9_patch true 0 (3 / 20) (-30) 164 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε (2 * π / 180) with h0 | h0
    · exact Or.inl ⟨(3 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JI1_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨83, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI1_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε ((-14) * π / 180) with h0 | h0
    · exact Or.inr ⟨(171 / 2), (117965 / 65536), (-28), (47507 / 32768), ⟨by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          n77_q9_JI1_R0_blk a ε (by linarith) (by linarith) (by linarith)⟩
    rcases le_or_gt ε (0 * π / 180) with h1 | h1
    · exact Or.inr ⟨(169 / 2), 2, (-20), (39053 / 32768), ⟨by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩,
          n77_q9_JI1_R1_blk a ε (by linarith) (by linarith) (by linarith)⟩
    exact Or.inl ⟨(167 / 2), ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI1_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `JI-2`** of v280 Lemma P387: for all `a ∈ [3/25, 3/10]` and `ε ∈ [-23°, 166°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_JI2_patch :
    n77_q9_patch true (3 / 25) (3 / 10) (-23) 166 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε (2 * π / 180) with h0 | h0
    · exact Or.inl ⟨(3 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JI2_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    rcases le_or_gt ε (90 * π / 180) with h1 | h1
    · exact Or.inl ⟨84, ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JI2_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨84, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI2_L2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε (0 * π / 180) with h0 | h0
    · exact Or.inr ⟨86, 2, (-22), (41799 / 32768), ⟨by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩,
          n77_q9_JI2_R0_blk a ε (by linarith) (by linarith) (by linarith)⟩
    exact Or.inl ⟨85, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI2_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `JI-3`** of v280 Lemma P387: for all `a ∈ [7/25, 11/25]` and `ε ∈ [-18°, 167°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/40`. -/
theorem n77_q9_JI3_patch :
    n77_q9_patch true (7 / 25) (11 / 25) (-18) 167 (1 / 40) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε (2 * π / 180) with h0 | h0
    · exact Or.inl ⟨(3 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JI3_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨(169 / 2), ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI3_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε (0 * π / 180) with h0 | h0
    · exact Or.inr ⟨86, 2, (-20), (82267 / 65536), ⟨by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩,
          n77_q9_JI3_R0_blk a ε (by linarith) (by linarith) (by linarith)⟩
    exact Or.inl ⟨(173 / 2), ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI3_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **Patch `JI-4`** of v280 Lemma P387: for all `a ∈ [21/50, 11/20]` and `ε ∈ [-13°, 168.5°]`
there are a left and a right descent contour with exponent `≤ −κ|w|`, `κ = 1/50`. -/
theorem n77_q9_JI4_patch :
    n77_q9_patch true (21 / 50) (11 / 20) (-13) (337 / 2) (1 / 50) := by
  intro a ε ha0 ha1 he0 he1
  have hpi := Real.pi_pos
  simp only [↓reduceIte]
  refine ⟨?_, ?_⟩
  · -- left
    rcases le_or_gt ε (2 * π / 180) with h0 | h0
    · exact Or.inl ⟨(3 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JI4_L0_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨85, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI4_L1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
  · -- right
    rcases le_or_gt ε (0 * π / 180) with h0 | h0
    · exact Or.inr ⟨87, 2, (-20), (77509 / 65536), ⟨by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num⟩,
          n77_q9_JI4_R0_blk a ε (by linarith) (by linarith) (by linarith)⟩
    rcases le_or_gt ε (5 * π / 180) with h1 | h1
    · exact Or.inl ⟨(173 / 2), ⟨by linarith, by linarith, by linarith⟩,
          fun ρ hρ ↦ n77_q9_JI4_R1_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩
    exact Or.inl ⟨87, ⟨by linarith, by linarith, by linarith⟩,
        fun ρ hρ ↦ n77_q9_JI4_R2_blk _ ε ρ (by linarith) (by linarith) (by linarith) hρ⟩

/-- **v280 Lemma P387, the certified descent inequalities.** On each of the 12 patches
`J-half`, `JI-half`, `J-1`–`J-6`, `JI-1`–`JI-4` (with their `a`-ranges, `ε`-sectors and `κ`),
    for every
`(a, ε)` there are a left contour (a straight admissible ray with `ψ⁻ ≤ −κρ`, or on `J-half` the
one-bend contour `L₁ ∪ L₂` with `ψ_L ≤ −κ|w|`) and a right contour (a straight admissible ray with
`ψ⁺ ≤ −κρ`, or on the `J − I` patches the one-bend contour `R₁ ∪ R₂` with `ψ_L`, resp. `ψ_R`
beyond `u_c`, `≤ −κ|w|`), from `w = 0` to `∞`.

Scope: the exponent inequalities of the 12-patch table, i.e. the certified computation of
`certify_borel.py` (redone here in kernel ball arithmetic, with own subdivisions and tails);
`J-half` straight blocks use `c₋ = a`, `c₊ = 1 − a`, the `J − I` blocks `c₋ = 1 + a`, `c₊ = −a`;
`JI-1` is taken on the closed range `[0, 0.15]`, and `r_c = 1.8` of `JI-1` is `117965/65536`;
the analyticity of `F(a; t)` and the bound `|H_a(s)| ≤ C_U e^{−κ|s|}` (which need Lemma P386) and
the `ψ₀*` remark are not formalised.
[formalises: v280 Lemma P387 (the descent inequalities on all 12 patches)] -/
theorem n77_q9_P387_descent :
    n77_q9_patch false (1 / 2) (1 / 2) (-164) 161 (3 / 100) ∧
      n77_q9_patch true (1 / 2) (1 / 2) (-16) (339 / 2) (1 / 40) ∧
      n77_q9_patch false (1 / 20) (3 / 25) (-169) 42 (1 / 50) ∧
      n77_q9_patch false (1 / 10) (11 / 50) (-167) 78 (1 / 40) ∧
      n77_q9_patch false (1 / 5) (2 / 5) (-164) 114 (1 / 40) ∧
      n77_q9_patch false (7 / 20) (17 / 25) (-156) 138 (1 / 40) ∧
      n77_q9_patch false (16 / 25) (22 / 25) (-128) 154 (1 / 40) ∧
      n77_q9_patch false (17 / 20) 1 (-84) 162 (1 / 40) ∧
      n77_q9_patch true 0 (3 / 20) (-30) 164 (1 / 40) ∧
      n77_q9_patch true (3 / 25) (3 / 10) (-23) 166 (1 / 40) ∧
      n77_q9_patch true (7 / 25) (11 / 25) (-18) 167 (1 / 40) ∧
      n77_q9_patch true (21 / 50) (11 / 20) (-13) (337 / 2) (1 / 50) :=
  ⟨n77_q9_Jh_patch, n77_q9_JIh_patch, n77_q9_J1_patch, n77_q9_J2_patch, n77_q9_J3_patch,
      n77_q9_J4_patch, n77_q9_J5_patch, n77_q9_J6_patch, n77_q9_JI1_patch, n77_q9_JI2_patch,
      n77_q9_JI3_patch, n77_q9_JI4_patch⟩

end MockTheta.N77
