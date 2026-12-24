module

public import QSeries.Modular.ProjValence
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic

/-!
# A valence bound for projectively invariant functions of level one

Let `F : ℍ → ℂ` be holomorphic with `F ∣[w] S = c_S F` and `F ∣[w] T = c_T F` for constants
`c_S`, `c_T` (weight `w ∈ ℕ`). No growth condition is assumed except at `i∞`: if
`F = O(e^{−2πB Im τ})` there and `w < 12B`, then `F = 0` (`eq_zero_of_projInv_levelOne`).

* `projInv_SL2Z_of_generators`: projective invariance under `S` and `T` gives projective
  invariance under every `γ ∈ SL(2, ℤ)` (`SpecialLinearGroup.SL2Z_generators`);
* then `F¹²` is invariant (`QSeries.Modular.pow_twelve_slash`), a level-one modular form of weight
  `12w` (`levelOneOf`) with order `≥ 12B > w` at `i∞`, and the Sturm bound
  (`ModularForm.sturm_bound_levelOne`) gives `F¹² = 0`.

Unlike `QSeries.Modular.eq_zero_of_projInvariant_index` (level `Γ(N)`), boundedness at the other
cusps is automatic here, since all cusps are equivalent to `i∞` under `SL(2, ℤ)`.
-/

@[expose] public section

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup Filter Asymptotics
open scoped MatrixGroups ModularForm Manifold Real

noncomputable section

namespace QSeries.Modular

/-- Projective invariance under `S` and `T` gives projective invariance under `SL(2, ℤ)`. -/
lemma projInv_SL2Z_of_generators {F : ℍ → ℂ} {w : ℤ}
    (hS : ∃ c : ℂ, F ∣[w] ModularGroup.S = c • F)
    (hT : ∃ c : ℂ, F ∣[w] ModularGroup.T = c • F) :
    ∀ g : SL(2, ℤ), ∃ c : ℂ, F ∣[w] g = c • F := by
  intro g
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨1, by rw [SlashAction.slash_one, one_smul]⟩
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hS
    · exact hT
  | mul a b _ _ iha ihb =>
    obtain ⟨ca, ha⟩ := iha
    obtain ⟨cb, hb⟩ := ihb
    exact ⟨ca * cb, by rw [SlashAction.slash_mul, ha, SL_smul_slash, hb, smul_smul]⟩
  | inv a _ ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 : F = c • (F ∣[w] a⁻¹) := by
      have := congrArg (· ∣[w] a⁻¹) hc
      simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
        SL_smul_slash] at this
      exact this
    by_cases h0 : c = 0
    · refine ⟨0, ?_⟩
      have hF : F = 0 := by rw [h1, h0, zero_smul]
      rw [hF, zero_smul]
      ext τ
      simp [SL_slash_apply]
    · refine ⟨c⁻¹, ?_⟩
      calc F ∣[w] a⁻¹ = c⁻¹ • (c • (F ∣[w] a⁻¹)) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = c⁻¹ • F := by rw [← h1]

/-- **Valence bound of level one**: a holomorphic `F : ℍ → ℂ` with `F ∣[w] S = c_S F`,
`F ∣[w] T = c_T F` (constants), `F = O(e^{−2πB Im τ})` at `i∞` and `w < 12B` vanishes. -/
theorem eq_zero_of_projInv_levelOne {F : ℍ → ℂ} {w : ℕ} (hhol : MDiff F)
    (hS : ∃ c : ℂ, F ∣[(w : ℤ)] ModularGroup.S = c • F)
    (hT : ∃ c : ℂ, F ∣[(w : ℤ)] ModularGroup.T = c • F) {B : ℝ}
    (hdec : F =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * B)))
    (hB : (w : ℝ) < 12 * B) : F = 0 := by
  by_contra hF0
  have hall := projInv_SL2Z_of_generators hS hT
  have hG := pow_twelve_slash hF0 hall
  have hB0 : 0 < B := by
    have : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    linarith
  have hFbdd : IsBoundedAtImInfty F := by
    refine hdec.trans (IsBigO.of_bound 1 (Eventually.of_forall fun τ ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.one_apply, norm_one, one_mul]
    refine Real.exp_le_one_iff.2 ?_
    have := τ.im_pos
    have : 0 ≤ 2 * π * τ.im * B := by positivity
    linarith
  let M := levelOneOf (F ^ 12) _ hG (hhol.pow 12) (by
    refine (hFbdd.pow 12).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · simp
    · simp)
  have hdecG : (⇑M) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * (12 * B))) := by
    refine (hdec.pow 12).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · change _ = (F ^ 12) τ
      simp
    · rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
  have hord := le_orderAtInfty_of_isBigO hdecG
  have hO := orderAtInfty_eq_qExpansion_order one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex M one_mem_strictPeriods_SL)
    (ModularFormClass.holo M) (ModularFormClass.bdd_at_infty M)
  rw [hO, EReal.coe_one, div_one] at hord
  have hSt : (((12 * (w : ℤ)).toNat / 12 : ℕ) : ℕ∞) < (qExpansion 1 M).order := by
    have e1 : (12 * (w : ℤ)).toNat / 12 = w := by
      rw [show (12 * (w : ℤ)) = ((12 * w : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      omega
    rw [e1]
    generalize (qExpansion 1 M).order = o at hord
    induction o using ENat.recTopCoe with
    | top => exact ENat.natCast_lt_top _
    | coe n =>
      have h1 : ((12 * B : ℝ)) ≤ n := by
        have hc : ((n : ℕ∞) : EReal) = ((n : ℝ) : EReal) := by simp
        rw [hc] at hord; exact_mod_cast hord
      have h2 : (w : ℝ) < n := by linarith
      exact_mod_cast h2
  have hM0 := sturm_bound_levelOne hSt
  apply hF0
  funext τ
  have h12 := congrArg (fun G : ModularForm 𝒮ℒ _ ↦ (G : ℍ → ℂ) τ) hM0
  change (F ^ 12) τ = 0 at h12
  simpa using h12

end QSeries.Modular
