module

public import MockTheta.N76LP294
import Mathlib.Tactic

/-!
# v228 Theorem 238 (a): `K₊ + i·K₋` as one integral over `𝔏`

Setting of `MockTheta.N76LP294`: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`, `θ = π/12`,
`e = e^{iθ}`, `𝔏 = {−π/6 + λe}`. Lemma P288 (b) of v227 (`n76_P288`), Lemma P294 (`n76_P294`),
and on `𝔏 ⊂ S^θ` the product formula of Lemma P292 (b) (`n76_lp_MG`) with
`Φ(u_s + λe) = iV/2 − 𝔣(λ)` (`n76_gp_Phi_us`). The bounds `|𝔞| ≤ C`, `|𝔅_θ − 1| ≤ C|τ|` on `𝔏`
are Lemma P292 (c) with `a = cos(φ − θ)/|τ| ≥ cos(5π/12)/|τ|` (`n76_lu_bounds`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-- The integrand of Theorem 238 (a): `𝔞(λ)·𝔅_θ(û(λ))·e^{−𝔣(λ)/τ}`. -/
def n76_lu_F (τ : ℂ) (l : ℝ) : ℂ :=
  cexp (I * (-(π / 6) + l * n76_gp_eth) / 2) * n76_sq (-(π / 6) + l * n76_gp_eth + π / 2) *
    n48_fB τ (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2) * cexp (-n76_gp_f l / τ)

lemma n76_lu_mem_S (l : ℝ) : -(π / 6 : ℂ) + l * n76_gp_eth + π / 2 ∈ n76_Sphi (π / 12) := by
  have hpi := Real.pi_pos
  rw [show -(π / 6 : ℂ) + l * n76_gp_eth + π / 2 =
    ((π / 3 : ℝ) : ℂ) + (l : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) by rw [n76_lp_eth]; push_cast; ring]
  refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy n76_lp_sin12] <;> linarith

lemma n76_lu_G_eq {ρ φ : ℝ} (l : ℝ) :
    n76_lp_G ρ φ (-(π / 6) + l * n76_gp_eth) =
      cexp (I * Vcl / (2 * (ρ * cexp (φ * I)))) * n76_lu_F (ρ * cexp (φ * I)) l := by
  rw [n76_lp_G, n76_lu_F]
  have e1 : n76_gp_Phi (-(π / 6) + l * n76_gp_eth) = V211.A1 - n76_gp_f l := by
    rw [n76_gp_f, n76_gp_Phi_us]; ring
  rw [e1, show (V211.A1 - n76_gp_f l) / (ρ * cexp (φ * I)) =
    I * Vcl / (2 * (ρ * cexp (φ * I))) + -n76_gp_f l / (ρ * cexp (φ * I)) by
      rw [V211.A1]; ring, Complex.exp_add]
  ring

/-- **Theorem 238 (a)** of v228: for `τ ∈ 𝒰`, `K₊ + i·K₋ = c₀·∫_𝔏 𝔐 du` and
`K₊ + i·K₋ = c₀·e^{iV/(2τ)}·e^{iθ}·∫_ℝ 𝔞(λ)𝔅_θ(û(λ))e^{−𝔣(λ)/τ} dλ`, `𝔞 = e^{iu/2}(1 − z)^{−1/2}`;
and `|𝔞| ≤ C`, `|𝔅_θ − 1| ≤ C|τ|` on `𝔏` with an absolute `C`.

Scope: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`; `θ = π/12`, `𝔏 = {u = −π/6 + λe^{iθ}}`,
`∫_𝔏 𝔐 du = ∫_ℝ 𝔐(−π/6 + λe^{iθ})e^{iθ}dλ`; `K₊ = n76_Kp`, `K₋ = n76_Km`, `c₀ = n76_cz0`,
`𝔐 = n76_M`, `𝔅_θ = n48_fB τ θ`, `(1 − z)^{−1/2}` continued (`n76_sq`), `𝔣 = n76_gp_f`.

[formalises: v228 Theorem 238 (a)] -/
theorem n76_T238a :
    (∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I)) = n76_cz0 (ρ * cexp (φ * I)) *
        ∫ l : ℝ, n76_M (ρ * cexp (φ * I)) (-(π / 6) + l * n76_gp_eth) * n76_gp_eth ∧
      n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I)) = n76_cz0 (ρ * cexp (φ * I)) *
        cexp (I * Vcl / (2 * (ρ * cexp (φ * I)))) * n76_gp_eth *
        ∫ l : ℝ, n76_lu_F (ρ * cexp (φ * I)) l) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 → ∀ l : ℝ,
      ‖cexp (I * (-(π / 6) + l * n76_gp_eth) / 2) * n76_sq (-(π / 6) + l * n76_gp_eth + π / 2)‖ ≤
        C ∧
      ‖n48_fB (ρ * cexp (φ * I)) (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2) - 1‖ ≤ C * ρ := by
  have hpi := Real.pi_pos
  refine ⟨fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_, ?_⟩
  · set τ : ℂ := ρ * cexp (φ * I) with hτ
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
    have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
    have h1 : n76_Kp τ + I * n76_Km τ = n76_cz0 τ *
        ∫ l : ℝ, n76_M τ (-(π / 6) + l * n76_gp_eth) * n76_gp_eth := by
      rw [(n76_P288 hτr).2.1.2.2, (n76_P294 hρ hρ2 hφ1 hφ2).2]
    refine ⟨h1, ?_⟩
    rw [h1, mul_assoc, mul_assoc]
    congr 1
    have hae : (fun l : ℝ ↦ n76_M τ (-(π / 6) + l * n76_gp_eth) * n76_gp_eth) =ᵐ[volume]
        fun l : ℝ ↦ cexp (I * Vcl / (2 * τ)) * (n76_gp_eth * n76_lu_F τ l) := by
      filter_upwards [(n76_lp_count hρ hc).ae_notMem volume] with l hl
      rw [← n76_lp_Mt_eq hρ hc hl, n76_lp_MG hρ hφ1 hφ2 _ (n76_lu_mem_S l), n76_lu_G_eq]
      ring
    rw [integral_congr_ae hae, integral_const_mul, integral_const_mul]
  · have c5 : 0 < Real.cos (5 * π / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    set c := n48_fcl n76_lp_l0
    have hc0 : 0 ≤ c := (n48_fP268_c n76_lp_l0_pos).1
    set Ca := n48_fm n76_lp_l0 ^ (-1 / 2 : ℝ)
    have hCa : 0 ≤ Ca := Real.rpow_nonneg (n48_fm_pos n76_lp_l0_pos).le _
    set Cb := 2 * c / Real.cos (5 * π / 12) * Real.exp (c / Real.cos (5 * π / 12))
    refine ⟨max Ca Cb, by positivity, fun ρ φ hρ hρ2 hφ1 hφ2 l ↦ ?_⟩
    obtain ⟨hA, hB⟩ := n76_lp_amp hρ hφ1 hφ2 l
    have e1 : (-(π / 6) + l * n76_gp_eth : ℂ) + π / 2 = π / 3 + l * n76_gp_eth := by ring
    have e2 : I * (-(π / 6) + l * n76_gp_eth : ℂ) / 2 =
        I * ((π / 3 + l * n76_gp_eth) - π / 2) / 2 := by ring
    rw [e1, e2]
    refine ⟨hA.trans (le_max_left _ _), hB.trans ?_⟩
    have hcos : Real.cos (5 * π / 12) ≤ Real.cos (φ - π / 12) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hcp : 0 < Real.cos (φ - π / 12) := c5.trans_le hcos
    have e3 : 2 * c / (Real.cos (φ - π / 12) / ρ) = 2 * c * ρ / Real.cos (φ - π / 12) := by
      field_simp
    rw [e3]
    have h4 : 2 * c * ρ / Real.cos (φ - π / 12) ≤ 2 * c * ρ / Real.cos (5 * π / 12) :=
      div_le_div_of_nonneg_left (by positivity) c5 hcos
    have h5 : 2 * c * ρ / Real.cos (5 * π / 12) ≤ c / Real.cos (5 * π / 12) := by
      gcongr; nlinarith
    calc 2 * c * ρ / Real.cos (φ - π / 12) * Real.exp (2 * c * ρ / Real.cos (φ - π / 12))
        ≤ 2 * c * ρ / Real.cos (5 * π / 12) * Real.exp (c / Real.cos (5 * π / 12)) := by
          exact mul_le_mul h4 (Real.exp_le_exp.2 (h4.trans h5)) (Real.exp_pos _).le
            (by positivity)
      _ = Cb * ρ := by simp only [Cb]; ring
      _ ≤ max Ca Cb * ρ := by gcongr; exact le_max_right _ _

end MockTheta.N76
