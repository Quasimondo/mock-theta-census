module

public import MockTheta.N75MT181k
public import MockTheta.N74AT161
public import MockTheta.N57CP162d
public import QSeries.Analytic.RootOfUnityDilog
import Mathlib.Tactic

/-!
# v178 Theorem 182: the estimates

`f = Σ_g σ′^g T_g(ε)·I_g` (`n75_m_f182`), `ε = 2e`. With `S < π²/15` (`n75_m_Shyp`) and the
positive definite form (`b² < 2α`), the exponent
`(−V² + A(V) + W(V) + αΘ₀²/2 − πΘ₀)/N²` of `|T_g|·e^{(W(V)+…)/(N²t)}` is at most `s′ − μV²` with
`s′ < π²/15`, `μ > 0` (`n75_m_E_le`); and the bound `|T_g(ε)| ≤ (C/t)·e^{h_N(gt)/t}·e^{|e|gt}`
(`n75_m_T_le`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

/-- `f = Σ_g σ′^g T_g(2e)·I_g` at `q = ζe^{−t}`. -/
def n75_m_f182 (ζ : ℂ) (t : ℝ) (σ' : ℂ) (e α δ b : ℤ) (σ : ℂ) : ℂ :=
  ∑' g : ℕ, σ' ^ g * n74_a_T ζ t e g * n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g

/-- `S ≤ s`: `−αU²/2 − bUV − V² + A(V) + R(U; Θ₀) + αΘ₀²/2 − πΘ₀ ≤ s` for `U, V ≥ 0`. -/
def n75_m_Shyp (α b : ℤ) (s : ℝ) : Prop :=
  ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
    -(α * U ^ 2 / 2) - b * U * V - V ^ 2 + n57c_A V + n75_R U (n75_Θ0 α) + n75_κ0 α ≤ s

variable {M : ℕ} {ζ : ℂ} {α b : ℤ}

lemma n75_m_A_le {V : ℝ} (hV : 0 ≤ V) : n57c_A V ≤ π ^ 2 / 6 := by
  unfold n57c_A
  have : 0 ≤ Li2R (Real.exp (-V)) := by
    have h := hasSum_Li2R_one
    unfold Li2R
    refine tsum_nonneg fun n ↦ ?_
    positivity
  linarith

/-- `−V² + A(V) + W(V) + κ₀ ≤ s` and `≤ K − (1 − b²/(2α))V²`. -/
lemma n75_m_E_le (hα : 1 ≤ α) (hb : b ^ 2 < 2 * α) {s : ℝ} (hs : s < π ^ 2 / 15)
    (hS : n75_m_Shyp α b s) :
    ∃ s' μ : ℝ, s' < π ^ 2 / 15 ∧ 0 < μ ∧ ∀ V : ℝ, 0 ≤ V →
      -V ^ 2 + n57c_A V + n75_W α b V + n75_κ0 α ≤ s' - μ * V ^ 2 := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast (show (0 : ℤ) < α by omega)
  have hb' : ((b : ℝ)) ^ 2 < 2 * α := by exact_mod_cast hb
  set μ₀ : ℝ := 1 - (b : ℝ) ^ 2 / (2 * α) with hμ₀
  have hμ₀0 : 0 < μ₀ := by
    rw [hμ₀, sub_pos, div_lt_one (by positivity)]; exact hb'
  set K : ℝ := π ^ 2 / 6 + π ^ 2 / 3 + n75_κ0 α with hK
  -- the two bounds
  have h1 : ∀ V : ℝ, 0 ≤ V → -V ^ 2 + n57c_A V + n75_W α b V + n75_κ0 α ≤ s := by
    intro V hV
    have : n75_W α b V ≤ s + V ^ 2 - n57c_A V - n75_κ0 α := by
      unfold n75_W
      refine csSup_le ⟨_, ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨U, hU, rfl⟩
      have := hS U V hU hV
      simp only at this ⊢
      nlinarith
    linarith
  have h2 : ∀ V : ℝ, 0 ≤ V → -V ^ 2 + n57c_A V + n75_W α b V + n75_κ0 α ≤ K - μ₀ * V ^ 2 := by
    intro V hV
    have hW := n75_W_le (α := α) (by omega) b V
    have hA := n75_m_A_le hV
    have e : (b : ℝ) ^ 2 * V ^ 2 / (2 * α) = (1 - μ₀) * V ^ 2 := by rw [hμ₀]; field_simp; ring
    rw [hK]; nlinarith
  -- interpolate
  set θ : ℝ := min (1 / 2) ((π ^ 2 / 15 - s) / (2 * (|K - s| + 1))) with hθ
  have hd : 0 < π ^ 2 / 15 - s := by linarith
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθK : θ * (K - s) < π ^ 2 / 15 - s := by
    have h3 : θ ≤ (π ^ 2 / 15 - s) / (2 * (|K - s| + 1)) := min_le_right _ _
    have h4 : θ * (K - s) ≤ θ * |K - s| := mul_le_mul_of_nonneg_left (le_abs_self _) hθ0.le
    have h5 : θ * |K - s| ≤ (π ^ 2 / 15 - s) / (2 * (|K - s| + 1)) * |K - s| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have h6 : (π ^ 2 / 15 - s) / (2 * (|K - s| + 1)) * |K - s| < π ^ 2 / 15 - s := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg (K - s)]
    linarith
  refine ⟨(1 - θ) * s + θ * K, θ * μ₀, by linarith, by positivity, fun V hV ↦ ?_⟩
  have a1 := h1 V hV
  have a2 := h2 V hV
  nlinarith

/-- `|T_g(2e)| ≤ (C/t)·e^{h_N(gt)/t}·e^{|e|gt}`. -/
lemma n75_m_T_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (e : ℤ) (g : ℕ),
      ‖n74_a_T ζ t e g‖ ≤ C / t * Real.exp (n57c_h (2 * M) (g * t) / t) *
        Real.exp (|(e : ℝ)| * (g * t)) := by
  obtain ⟨C, hC⟩ := (n57c_lemmaP162d hζ hM).1
  refine ⟨Real.exp C, Real.exp_pos _, fun t ht ht1 e g ↦ ?_⟩
  rw [n74_a_norm_T hζ hM]
  have h := (hC t ht ht1 g).2.2.1
  have h2 : Real.exp (-(e * g * t)) ≤ Real.exp (|(e : ℝ)| * (g * t)) := by
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ g * t := by positivity
    have := neg_abs_le (e : ℝ)
    nlinarith
  calc ‖n57c_T ζ t 0 g‖ * Real.exp (-(e * g * t))
      ≤ Real.exp C / t * Real.exp (n57c_h (2 * M) (g * t) / t) *
        Real.exp (|(e : ℝ)| * (g * t)) := by
        gcongr

/-- A geometric comparison: `a_g ≤ K·e^{−gt}` gives `Σ a_g ≤ 2K/t`. -/
lemma n75_m_geom_sum {a : ℕ → ℝ} {K t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (ha : ∀ g, 0 ≤ a g) (hK : ∀ g : ℕ, a g ≤ K * Real.exp (-(g * t))) :
    Summable a ∧ ∑' g, a g ≤ 2 * K / t := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : Summable (fun g : ℕ ↦ K * Real.exp (-t) ^ g) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left K
  have hK' : ∀ g : ℕ, a g ≤ K * Real.exp (-t) ^ g := fun g ↦ by
    rw [← Real.exp_nat_mul]; convert hK g using 3; ring
  have hs : Summable a := Summable.of_nonneg_of_le ha hK' hgeo
  refine ⟨hs, (hs.tsum_le_tsum hK' hgeo).trans ?_⟩
  have hK0 : 0 ≤ K := le_trans (ha 0) (by simpa using hK 0)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
  have h := (inv_one_sub_exp_neg_sub_inv ht).2
  have h1 : (1 - Real.exp (-t))⁻¹ ≤ 2 / t := by
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    rw [one_div] at this
    have e : (2 : ℝ) / t = 2 * t⁻¹ := div_eq_mul_inv _ _
    linarith
  calc K * (1 - Real.exp (-t))⁻¹ ≤ K * (2 / t) := by gcongr
    _ = _ := by ring

/-- `−μu²/t + cu ≤ (c + 1)²/(4μ) − u` for `0 < t ≤ 1`. -/
lemma n75_m_quad_le {μ c t u : ℝ} (hμ : 0 < μ) (ht : 0 < t) (ht1 : t ≤ 1) :
    -(μ * u ^ 2 / t) + c * u ≤ (c + 1) ^ 2 / (4 * μ) - u := by
  have h1 : μ * u ^ 2 ≤ μ * u ^ 2 / t := by
    rw [le_div_iff₀ ht]
    have : 0 ≤ μ * u ^ 2 := by positivity
    nlinarith
  have h2 : -(μ * u ^ 2) + (c + 1) * u ≤ (c + 1) ^ 2 / (4 * μ) := by
    rw [show (c + 1) ^ 2 / (4 * μ) = -(μ * u ^ 2) + (c + 1) * u +
      (2 * μ * u - (c + 1)) ^ 2 / (4 * μ) by field_simp; ring]
    have : 0 ≤ (2 * μ * u - (c + 1)) ^ 2 / (4 * μ) := by positivity
    linarith
  linarith

end MockTheta.N75
