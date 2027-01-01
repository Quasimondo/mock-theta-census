module

public import MockTheta.N71EP271b
public import MockTheta.N48FP268
import Mathlib.Tactic

/-!
# v218, Lemma P270: the split of the proof into steps 1–5 and step 6

Notation of the proof of Lemma P270 (`τ = t(1 + iσ) = |τ|e^{iφ}`, `φ = arctan σ`,
`γ = γ(σ)`, `û = u + π/2`, `M : n71_MorseInv ρ` the Morse coordinate `f(u(𝗌)) = 𝗌²/2`):

* `n71_e_model τ φ u = 𝔐(u) = e^{Φ_i(u)/τ}e^{iu/2}(1 − e^{iû})^{−1/2}𝔅_φ(û)`, written as
  `e^{−iπ/4}A(û)e^{Φ̂(û)/τ}𝔅_φ(û)` with `A = V210.Aamp`, `Φ̂ = V211.PhiW`, `𝔅_φ = N48.n48_fB`;
* `n71_e_liftI M t σ = ∫_{u_−([v, 0]) + u_+([0, v])} 𝔐(u) du`, `v = γe^{iφ}`: in the coordinate
  `𝗌` the two lifts are the segment `𝗌 = y·e^{iφ/2}`, `−(2γ)^{1/2} ≤ y ≤ (2γ)^{1/2}`;
* `n71_e_bM M ξ = e^{−iπ/4}·bB(û(·))(ξ)`, the function `𝔟_i` of v211 (Lemma P246 (a)) built from
  the Morse coordinate `M` (`û(𝗌) = u(𝗌) + π/2`), as in `SaddleData.bd`;
* `n71_e_S15 M`: steps 1 to 5 of the proof (the curve `ℭ`, the bound (★★), the far parts, the
  near part with the dual factor of Lemma P268 (b), the polygon `𝔓`): the line integral of
  Lemma P184 equals `n71_e_liftI` up to `C·t^{−k}·|e^{A₁/τ}|·e^{−γ/|τ|}`;
* `n71_e_S6 M`: step 6 on the two lifts of `[0, v]`: `n71_e_liftI` equals
  `e^{A₁/τ}∫₀^{v} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ` up to `C·|e^{A₁/τ}|·e^{−γ/|τ|}`.

`n71_e_P270_of_steps`: Lemma P270 (`n71_e_P270`, the hypothesis of Lemma P271 (b) in
`N71EP271b`) from the two steps, for any function equal to `n71_e_bM M` on `|ξ| ≤ 0.345`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N71

open V211 (BD SaddleData A1)

/-- The model `𝔐(u) = e^{−iπ/4}A(û)e^{Φ̂(û)/τ}𝔅_φ(û)`, `û = u + π/2`
(`= e^{Φ_i(u)/τ}e^{iu/2}(1 − e^{iû})^{−1/2}𝔅_φ(û)`). -/
def n71_e_model (τ : ℂ) (φ : ℝ) (u : ℂ) : ℂ :=
  cexp (-(π / 4 : ℂ) * I) * V210.Aamp (u + π / 2) * cexp (V211.PhiW (u + π / 2) / τ) *
    N48.n48_fB τ φ (u + π / 2)

/-- `∫ 𝔐(u) du` over the lifts `u_−([v, 0])`, `u_+([0, v])` of `[0, v]`, `v = γ(σ)e^{iφ}`,
`φ = arctan σ`, `τ = t(1 + iσ)`: the integral over `𝗌 = y·e^{iφ/2}`,
`−(2γ)^{1/2} ≤ y ≤ (2γ)^{1/2}`, of `𝔐(u(𝗌))u′(𝗌)e^{iφ/2}`. -/
def n71_e_liftI {ρ : ℝ} (M : n71_MorseInv ρ) (t σ : ℝ) : ℂ :=
  ∫ y in (-√(2 * n71_gam σ))..√(2 * n71_gam σ),
    n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I))) *
      deriv M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)) * cexp ((Real.arctan σ / 2 : ℝ) * I)

/-- `𝔟_i = e^{−iπ/4}·bB û` with the Morse coordinate `û(𝗌) = u(𝗌) + π/2` of `M` (the function of
Lemma P246 of v211, as `SaddleData.bd.b`). -/
def n71_e_bM {ρ : ℝ} (M : n71_MorseInv ρ) (ξ : ℂ) : ℂ :=
  cexp (-(π / 4 : ℂ) * I) * V210.bB (fun s ↦ M.u s + π / 2) ξ

/-- Steps 1 to 5 of the proof of Lemma P270: the line integral of Lemma P184 (`Im u = t/2`)
equals the integral of the model over the lifts of `[0, v]`, up to `C·t^{−k}|e^{A₁/τ}|e^{−γ/|τ|}`.
-/
def n71_e_S15 {ρ : ℝ} (M : n71_MorseInv ρ) : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
    ‖(∫ v : ℝ, V211.FI (n71_tau t σ) (v + (t / 2 : ℝ) * I)) - n71_e_liftI M t σ‖ ≤
      C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ * Real.exp (-(n71_gam σ / ‖n71_tau t σ‖))

/-- Step 6 of the proof of Lemma P270: on the lifts of `[0, v]`,
`∫ 𝔐 du = e^{A₁/τ}[∫₀^{v} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + O(e^{−γ/|τ|})]`. -/
def n71_e_S6 {ρ : ℝ} (M : n71_MorseInv ρ) : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
    ‖n71_e_liftI M t σ - cexp (A1 / n71_tau t σ) *
        n71_e_lap (n71_e_bM M) (n71_gam σ) (n71_tau t σ)‖ ≤
      C * ‖cexp (A1 / n71_tau t σ)‖ * Real.exp (-(n71_gam σ / ‖n71_tau t σ‖))

/-- The part of step 5 of the proof of Lemma P270 used in step 6: on the lifts of `[0, v]` the
lines `û + e^{iφ}ℝ` keep a distance `≥ ℓ > 0` from `2πℤ` (the text: `ℓ ≥ ℓ₀/2 = 0.002`, from the
statement (K) of Lemma P269 (d)), uniformly in `0.4 ≤ σ ≤ 8`. -/
def n71_e_GeomLift {ρ : ℝ} (M : n71_MorseInv ρ) : Prop :=
  ∃ ℓ > 0, ∀ σ : ℝ, 0.4 ≤ σ → σ ≤ 8 → ∀ y : ℝ, |y| ≤ √(2 * n71_gam σ) →
    N48.n48_fLine ℓ (Real.arctan σ) (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)) + π / 2)

/-- `n71_e_lap` only sees `b` on `|ξ| ≤ γ`. -/
lemma n71_e_lap_congr {b b' : ℂ → ℂ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ ξ ∈ closedBall (0 : ℂ) γ, b ξ = b' ξ) (τ : ℂ) :
    n71_e_lap b γ τ = n71_e_lap b' γ τ := by
  rcases eq_or_ne τ 0 with hτ | hτ
  · simp [n71_e_lap, hτ]
  have hω := n71_e_norm_omega hτ
  rw [n71_e_lap, n71_e_lap]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hγ] at hx
  rw [h]
  rw [mem_closedBall_zero_iff, norm_mul, hω, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hx.1]
  exact hx.2

/-- Lemma P270 from steps 1–5 and step 6 (`n71_e_S15`, `n71_e_S6`), for any `b` equal to
`𝔟_i = n71_e_bM M` on `|ξ| ≤ 0.345` (`γ ≤ 0.345`). -/
theorem n71_e_P270_of_steps {ρ : ℝ} (M : n71_MorseInv ρ) (h15 : n71_e_S15 M) (h6 : n71_e_S6 M)
    {b : ℂ → ℂ} (hb : ∀ ξ ∈ closedBall (0 : ℂ) 0.345, b ξ = n71_e_bM M ξ) : n71_e_P270 b := by
  obtain ⟨t₁, ht₁, C1, k, h1⟩ := h15
  obtain ⟨t₂, ht₂, C2, h2⟩ := h6
  refine ⟨min (min t₁ t₂) (1 / 2), lt_min (lt_min ht₁ ht₂) (by norm_num), |C1| + |C2|, k,
    fun t σ ht ht0 hσ0 hσ1 ↦ ?_⟩
  have htt1 : t ≤ t₁ := ht0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt2 : t ≤ t₂ := ht0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht12 : t ≤ 1 / 2 := ht0.trans (min_le_right _ _)
  set τ := n71_tau t σ with hτdef
  set γ := n71_gam σ
  have hτre : 0 < τ.re := by simp [τ, n71_tau, ht]
  set E := cexp (A1 / τ)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
  set Iline := ∫ v : ℝ, V211.FI τ (v + (t / 2 : ℝ) * I)
  set L := n71_e_liftI M t σ
  set lap := n71_e_lap b γ τ
  have hlap : lap = n71_e_lap (n71_e_bM M) γ τ :=
    n71_e_lap_congr (n71_e_gam_pos σ).le (fun ξ hξ ↦ hb ξ (closedBall_subset_closedBall
      (n71_e_gam_le σ) hξ)) τ
  have hgc : V189.gc I τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * Iline :=
    V211.gc_eq_FI hτre (by positivity)
  refine ⟨(Iline - E * lap) / E, ?_, ?_⟩
  · rw [hgc]; field_simp; ring
  · have hd1 := h1 t σ ht htt1 hσ0 hσ1
    have hd2 := h2 t σ ht htt2 hσ0 hσ1
    rw [← hlap] at hd2
    set X := Real.exp (-(γ / ‖τ‖))
    have hX : 0 ≤ X := (Real.exp_pos _).le
    have htk : 0 < t ^ k := by positivity
    have htk1 : 1 ≤ 1 / t ^ k := by
      rw [le_div_iff₀ htk, one_mul]; exact pow_le_one₀ ht.le (by linarith)
    rw [norm_div, div_le_iff₀ hEn]
    calc ‖Iline - E * lap‖ = ‖(Iline - L) + (L - E * lap)‖ := by ring_nf
      _ ≤ ‖Iline - L‖ + ‖L - E * lap‖ := norm_add_le _ _
      _ ≤ C1 / t ^ k * ‖E‖ * X + C2 * ‖E‖ * X := add_le_add hd1 hd2
      _ ≤ |C1| / t ^ k * ‖E‖ * X + |C2| / t ^ k * ‖E‖ * X := by
          gcongr
          · exact le_abs_self _
          · calc C2 ≤ |C2| := le_abs_self _
              _ = |C2| * 1 := (mul_one _).symm
              _ ≤ |C2| * (1 / t ^ k) := mul_le_mul_of_nonneg_left htk1 (abs_nonneg _)
              _ = |C2| / t ^ k := by ring
      _ = (|C1| + |C2|) / t ^ k * X * ‖E‖ := by ring

/-- Lemma P271 (b) from steps 1–5 and 6 of the proof of Lemma P270 (the composition of
`n71_e_P270_of_steps` and `n71_e_P271_b`). -/
theorem n71_e_P271_b_of_steps (H : n71_e_BI) {ρ : ℝ} (M : n71_MorseInv ρ) (h15 : n71_e_S15 M)
    (h6 : n71_e_S6 M) (hb : ∀ ξ ∈ closedBall (0 : ℂ) 0.345, H.b ξ = n71_e_bM M ξ) :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ) :=
  n71_e_P271_b H (n71_e_P270_of_steps M h15 h6 hb)

end MockTheta.N71
