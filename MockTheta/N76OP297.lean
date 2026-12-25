module

public import MockTheta.N76OMove
public import MockTheta.N76OLift
public import MockTheta.N76NC94
public import MockTheta.N76NT239c
import Mathlib.Tactic

/-!
# v229 Lemma P297 given Lemma P296; Theorem 239 and Corollary 94 given Lemma P296

* `n76_o_P297`: Lemma P297 (`n76_nl_P297`) given the parts of Lemma P296 used in its proof
  (`n76_o_P296h`). Proof: `K₊ + iK₋ = c₀∫_𝔏 𝔐` (Theorem 238 (a)), the contour move
  `n76_o_move` (step 2), the lift integral `n76_o_lift_main` (steps 1 and 4) and the estimates
  on `Γ_±` (`n76_o_ray`, step 3).
* `n76_o_T239`, `n76_o_C94`: Theorem 239 and Corollary 94 of v229 with Lemma P297 discharged.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189
  MockTheta.N71 MockTheta.N75 QSeries.Analytic

/-- **Lemma P297** of v229, given Lemma P296: for `τ ∈ 𝒰₀`,
`K₊ + i·K₋ = c₀e^{iV/(2τ)}[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε]`, `|ε| ≤ C|τ|e^{−γ₀𝗄}`.

Scope: `n76_nl_P297` (`τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `ψ₀ ≤ φ < π/2`). Lemma P296 enters through
the hypothesis `n76_o_P296h`: the distance bounds of (a) on the lifts, the enclosures of
`P̂_±` of (b) and the ray inequalities of (c), for `ψ₀ ≤ φ ≤ π/2`.

[formalises: v229 Lemma P297 (given Lemma P296)] -/
theorem n76_o_P297 (hP : n76_o_P296h) : n76_nl_P297 := by
  obtain ⟨Cl, hl⟩ := n76_o_lift_main hP.1
  obtain ⟨Cr, -, hr⟩ := n76_o_ray hP
  refine ⟨Cl + 200 * Cr, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  have hφ0 : π / 12 ≤ φ := le_trans n76_nl_psi_ge hφ1
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set E := cexp (I * Vcl / (2 * τ)) with hE
  set X := Real.exp (-(0.39 * n76_nl_k ρ φ)) with hX
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
  have h1 := (n76_T238a.1 ρ φ hρ hρ2 hφ0 hφ2).1
  obtain ⟨hp, hm, -, -, hip, hin⟩ := hr ρ φ hρ hρ2 hφ1 hφ2
  have hmove := n76_o_move hP.2.1 hρ hφ1 hφ2 (C₁ := Cr * ‖E‖ * X) hp hm
  set L := ∫ y in (-n76_o_r0)..n76_o_r0, n76_Mt τ (n76_o_lift y) *
    (deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps)
  set Gp := ∫ r in Ioi (0 : ℝ), n76_Mt τ (n76_o_Pp + r * n76_nl_om) * n76_nl_om
  set Gm := ∫ r in Ioi (0 : ℝ), n76_Mt τ (n76_o_Pm + r * (-n76_nl_om)) * (-n76_nl_om)
  have hL := hl ρ φ hρ hρ2 hφ1 hφ2
  refine ⟨(L - E * n76_nl_lap τ + Gp - Gm) / E, ?_, ?_⟩
  · rw [h1, hmove]
    field_simp
    ring
  · rw [norm_div, div_le_iff₀ hEn]
    calc ‖L - E * n76_nl_lap τ + Gp - Gm‖ ≤ ‖L - E * n76_nl_lap τ‖ + ‖Gp‖ + ‖Gm‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ Cl * ρ * ‖E‖ * X + 100 * Cr * ρ * ‖E‖ * X + 100 * Cr * ρ * ‖E‖ * X := by
          gcongr
      _ = (Cl + 200 * Cr) * ρ * X * ‖E‖ := by ring

/-- **Theorem 239** of v229, given Lemma P296: (a), (b) and (c).

Scope: `n76_T239` with Lemma P297 discharged by `n76_o_P297`; Lemma P296 enters through the
hypothesis `n76_o_P296h`.

[formalises: v229 Theorem 239 (given Lemma P296)] -/
theorem n76_o_T239 (hP : n76_o_P296h) : type_of% (n76_T239 (n76_o_P297 hP)) :=
  n76_T239 (n76_o_P297 hP)

/-- **Corollary 94** of v229, given Lemma P296: (a), (b) and (c).

Scope: `n76_C94` with Lemma P297 discharged by `n76_o_P297`; Lemma P296 enters through the
hypothesis `n76_o_P296h`.

[formalises: v229 Corollary 94 (given Lemma P296)] -/
theorem n76_o_C94 (hP : n76_o_P296h) : type_of% (n76_C94 (n76_o_P297 hP)) :=
  n76_C94 (n76_o_P297 hP)

end MockTheta.N76
