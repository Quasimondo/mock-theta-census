module

public import MockTheta.N76LC93
public import MockTheta.N75C2P282
public import MockTheta.N71FGamma
public import MockTheta.N71EP271a
import Mathlib.Tactic

/-!
# v229, setting of Theorem 239: the fixed ray `ψ₀ = arctan(5/2)` and the Laplace integral

Notation of v229: `ψ₀ = arctan(5/2)` (`n76_nl_psi`), `ω = e^{iψ₀}` (`n76_nl_om`), `γ₀ = 0.39`,
`R = 0.48`, `𝒰₀ = {τ = ρe^{iφ} : 0 < ρ ≤ 1/2, ψ₀ ≤ φ < π/2}`, `𝗄 = cos(φ − ψ₀)/ρ`
(`n76_nl_k`), `𝔟_i = n75_c2_b` (Lemma P282 of v222), the Laplace integral
`∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ = ω^{1/2}∫₀^{γ₀} e^{−xω/τ}x^{−1/2}𝔟_i(ωx) dx` (`n76_nl_lap`),
the statement of Lemma P297 (`n76_nl_P297`), `𝔐_J(𝗄)` (`n76_nl_MJ`) and the remainders `𝔯_J`,
`𝔯′_J` (`n76_nl_r`, `n76_nl_r2`). The `V211.BD` of `x ↦ 𝔟_i(ωx)` with `σ₁ = γ₀`, `ρ = R`,
`ρ′ = 0.482` (`n76_nl_bd`) gives the bounds of the proof of Lemma P243 (b) of v210 on the ray.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N71 MockTheta.N75 MockTheta.V189
open V211 (BD)

/-- `ψ₀ = arctan(5/2)`. -/
def n76_nl_psi : ℝ := Real.arctan (5 / 2)

/-- `ω = e^{iψ₀}`. -/
def n76_nl_om : ℂ := cexp ((n76_nl_psi : ℂ) * I)

/-- `𝗄 = cos(φ − ψ₀)/ρ`. -/
def n76_nl_k (ρ φ : ℝ) : ℝ := Real.cos (φ - n76_nl_psi) / ρ

/-- `∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ` on the segment `[0, v₀]`, `v₀ = γ₀ω`: with `ξ = ωx`
it is `ω^{1/2}∫₀^{γ₀} e^{−ωx/τ}x^{−1/2}𝔟_i(ωx) dx`. -/
def n76_nl_lap (τ : ℂ) : ℂ :=
  n76_nl_om ^ (1 / 2 : ℂ) * ∫ x in (0 : ℝ)..0.39,
    cexp (-(n76_nl_om * x) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n75_c2_b (n76_nl_om * x)

/-- The statement of Lemma P297 of v229: for `τ ∈ 𝒰₀`,
`K₊ + i·K₋ = c₀e^{iV/(2τ)}[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε]`, `|ε| ≤ C|τ|e^{−γ₀𝗄}`. -/
def n76_nl_P297 : Prop :=
  ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ → φ < π / 2 → ∃ ε : ℂ,
    n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I)) =
      n76_cz0 (ρ * cexp (φ * I)) * cexp (I * Vcl / (2 * (ρ * cexp (φ * I)))) *
        (n76_nl_lap (ρ * cexp (φ * I)) + ε) ∧
    ‖ε‖ ≤ C * ρ * Real.exp (-(0.39 * n76_nl_k ρ φ))

/-- `𝔐_J(𝗄) = max{Γ(x + ½)(R𝗄)^{−x} : min(J, 0.9γ₀𝗄) ≤ x ≤ J}`, `R = 0.48`, `γ₀ = 0.39`. -/
def n76_nl_MJ (J : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (0.48 * κ) ^ (-x)) ''
    Icc (min (J : ℝ) (0.9 * 0.39 * κ)) J)

/-- `𝔯_J = K₊/((2/√3)^{1/2}e^{iV/(2τ)}) − Σ_{j<J} β_jτ^j`. -/
def n76_nl_r (J : ℕ) (τ : ℂ) : ℂ :=
  n76_Kp τ / (((√(2 / √3) : ℝ) : ℂ) * cexp (I * Vcl / (2 * τ))) -
    ∑ j ∈ Finset.range J, V190.bP j * τ ^ j

/-- `𝔯′_J`: the same with `K₊ + i·K₋`. -/
def n76_nl_r2 (J : ℕ) (τ : ℂ) : ℂ :=
  (n76_Kp τ + I * n76_Km τ) / (((√(2 / √3) : ℝ) : ℂ) * cexp (I * Vcl / (2 * τ))) -
    ∑ j ∈ Finset.range J, V190.bP j * τ ^ j

/-! ### `ψ₀` -/

lemma n76_nl_psi_lt : n76_nl_psi < π / 2 := Real.arctan_lt_pi_div_two _

lemma n76_nl_psi_ge : π / 12 ≤ n76_nl_psi := by
  have h1 : Real.arctan 1 < Real.arctan (5 / 2) := Real.arctan_strictMono (by norm_num)
  rw [Real.arctan_one] at h1
  have := Real.pi_pos
  unfold n76_nl_psi; linarith

lemma n76_nl_psi_pos : 0 < n76_nl_psi := by
  have := Real.pi_pos; linarith [n76_nl_psi_ge]

lemma n76_nl_sin_psi : 0.92847 ≤ Real.sin n76_nl_psi := by
  rw [n76_nl_psi, Real.sin_arctan]
  have hs : √(1 + (5 / 2 : ℝ) ^ 2) ≤ 2.6926 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < √(1 + (5 / 2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  rw [le_div_iff₀ hs0]; nlinarith

/-- `sin ψ₀ ≤ cos(φ − ψ₀) ≤ 1` for `ψ₀ ≤ φ ≤ π/2`. -/
lemma n76_nl_cos_ge {φ : ℝ} (h1 : n76_nl_psi ≤ φ) (h2 : φ ≤ π / 2) :
    0.92847 ≤ Real.cos (φ - n76_nl_psi) := by
  have hpi := Real.pi_pos
  refine n76_nl_sin_psi.trans ?_
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [n76_nl_psi_pos])
    (by linarith)

lemma n76_nl_k_pos {ρ φ : ℝ} (hρ : 0 < ρ) (h1 : n76_nl_psi ≤ φ) (h2 : φ ≤ π / 2) :
    0 < n76_nl_k ρ φ := div_pos (by linarith [n76_nl_cos_ge h1 h2]) hρ

lemma n76_nl_rk {ρ φ : ℝ} (hρ : 0 < ρ) : ρ * n76_nl_k ρ φ = Real.cos (φ - n76_nl_psi) := by
  rw [n76_nl_k]; field_simp

/-- `0.3621/ρ ≤ γ₀𝗄`. -/
lemma n76_nl_gk_ge {ρ φ : ℝ} (hρ : 0 < ρ) (h1 : n76_nl_psi ≤ φ) (h2 : φ ≤ π / 2) :
    0.3621 / ρ ≤ 0.39 * n76_nl_k ρ φ := by
  have hc := n76_nl_cos_ge h1 h2
  rw [n76_nl_k, div_le_iff₀ hρ]
  have : 0.39 * (Real.cos (φ - n76_nl_psi) / ρ) * ρ = 0.39 * Real.cos (φ - n76_nl_psi) := by
    field_simp
  rw [this]; linarith

/-! ### Polar forms and the rotated variable `τ′ = τ/ω` -/

lemma n76_nl_exp_cpow {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) (s : ℂ) :
    cexp ((θ : ℂ) * I) ^ s = cexp ((θ : ℂ) * I * s) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1)
    (by simpa using h2)]

lemma n76_nl_polar_cpow {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : -π < θ) (h2 : θ ≤ π) (s : ℂ) :
    ((ρ : ℂ) * cexp ((θ : ℂ) * I)) ^ s = cexp (((Real.log ρ : ℝ) + (θ : ℂ) * I) * s) := by
  have e : (ρ : ℂ) * cexp ((θ : ℂ) * I) = cexp ((Real.log ρ : ℝ) + (θ : ℂ) * I) := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hρ]
  rw [e, cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1)
    (by simpa using h2)]

lemma n76_nl_norm_om : ‖n76_nl_om‖ = 1 := norm_exp_ofReal_mul_I _

lemma n76_nl_norm_om_half : ‖n76_nl_om ^ (1 / 2 : ℂ)‖ = 1 := by
  have hpi := Real.pi_pos
  rw [n76_nl_om, n76_nl_exp_cpow (by linarith [n76_nl_psi_pos]) (by linarith [n76_nl_psi_lt])]
  rw [show (n76_nl_psi : ℂ) * I * (1 / 2) = ((n76_nl_psi / 2 : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- `τ = τ′ω` with `τ′ = ρe^{i(φ − ψ₀)}`. -/
lemma n76_nl_tau_eq (ρ φ : ℝ) :
    (ρ : ℂ) * cexp (φ * I) = (ρ : ℂ) * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I) * n76_nl_om := by
  rw [n76_nl_om, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf

lemma n76_nl_tp_re {ρ φ : ℝ} (hρ : 0 < ρ) (h1 : n76_nl_psi ≤ φ) (h2 : φ ≤ π / 2) :
    0 < ((ρ : ℂ) * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I)).re := by
  rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_pos hρ (by linarith [n76_nl_cos_ge h1 h2])

lemma n76_nl_tp_inv_re {ρ φ : ℝ} (hρ : 0 < ρ) :
    (1 / ((ρ : ℂ) * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I))).re = n76_nl_k ρ φ := by
  rw [n76_gc_re_div hρ rfl]; simp [n76_nl_k]

/-- `ω^{1/2}·ω^j·τ′^{j+1/2} = τ^{j+1/2}`. -/
lemma n76_nl_pow_id {ρ φ : ℝ} (hρ : 0 < ρ) (h1 : n76_nl_psi ≤ φ) (h2 : φ < π / 2) (j : ℕ) :
    n76_nl_om ^ (1 / 2 : ℂ) * (n76_nl_om ^ j *
      ((ρ : ℂ) * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I)) ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ)) =
      ((ρ : ℂ) * cexp (φ * I)) ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) := by
  have hpi := Real.pi_pos
  have hp0 := n76_nl_psi_pos
  have hp1 := n76_nl_psi_lt
  rw [n76_nl_polar_cpow hρ (by linarith) (by linarith),
    n76_nl_polar_cpow hρ (by linarith) (by linarith), n76_nl_om,
    n76_nl_exp_cpow (by linarith) (by linarith), ← Complex.exp_nat_mul, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ### The `BD` of `x ↦ 𝔟_i(ωx)` -/

/-- The `BD` of `x ↦ 𝔟_i(ωx)` (`|ω| = 1`) with `σ₁ = 0.39`, `ρ = 0.48`, `ρ′ = 0.482`. -/
def n76_nl_bd (ω : ℂ) (hω : ‖ω‖ = 1) : BD where
  b x := n75_c2_b (ω * x)
  s1 := 0.39
  ρ := 0.48
  ρ' := 0.482
  hs1 := by norm_num
  hs1ρ := by norm_num
  hρ' := by norm_num
  diff := n75_c2_b_diff.comp (differentiableOn_id.const_mul ω) (n75_c2_BI.n71_e_mapsTo hω)

lemma n76_nl_bd_bj (ω : ℂ) (hω : ‖ω‖ = 1) (j : ℕ) :
    (n76_nl_bd ω hω).bj j = ω ^ j * (n76_nl_bd 1 norm_one).bj j :=
  n75_c2_BI.n71_e_bj_rot 0.1 0.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hω j

lemma n76_nl_bd_coeff (j : ℕ) :
    ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = (n76_nl_bd 1 norm_one).dK j :=
  n75_c2_BI.n71_e_coeff 0.1 (by norm_num) (by norm_num) j

lemma n76_nl_bd_MJ (ω : ℂ) (hω : ‖ω‖ = 1) (J : ℕ) (κ : ℝ) :
    (n76_nl_bd ω hω).MJ J κ = n76_nl_MJ J κ := rfl

lemma n76_nl_lap_eq {ρ φ : ℝ} (hρ : 0 < ρ) :
    n76_nl_lap ((ρ : ℂ) * cexp (φ * I)) = n76_nl_om ^ (1 / 2 : ℂ) *
      (n76_nl_bd n76_nl_om n76_nl_norm_om).mainI
        ((ρ : ℂ) * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I)) := by
  rw [n76_nl_lap, BD.mainI]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hne : (ρ : ℂ) * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  have hom : n76_nl_om ≠ 0 := Complex.exp_ne_zero _
  simp only [n76_nl_bd]
  rw [n76_nl_tau_eq ρ φ]
  congr 2
  field_simp

end MockTheta.N76
