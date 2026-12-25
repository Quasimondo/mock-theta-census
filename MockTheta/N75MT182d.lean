module

public import MockTheta.N75MT182c
public import MockTheta.N75JP172
import Mathlib.Tactic

/-!
# v178 Theorem 182: the limit `f/E → C_f(ζ)`
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- `λ^{σ′}_{2k}`: `λ_{2k}` for `σ′ = 1`, `φ^{1/2}λ_{2k+N}` for `σ′ = −1`. -/
def n75_m_lamS (M : ℕ) (ζ σ' : ℂ) (k : ℤ) : ℂ :=
  if σ' = 1 then n74_a_lam M ζ k else (Real.sqrt Real.goldenRatio : ℂ) * n74_a_lam M ζ (k + M)

/-- `C_f(ζ) = −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}·λ^{σ′}_{ε−2bj}(ζ)`. -/
def n75_m_Cf (M : ℕ) (ζ σ' : ℂ) (e α δ b : ℤ) (σ : ℂ) : ℂ :=
  -2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1) *
    n75_m_lamS M ζ σ' (e - b * j)

lemma n75_m_PhiS_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {σ' : ℂ}
    (hσ' : σ' = 1 ∨ σ' = -1) (k : ℤ) :
    Tendsto (fun t ↦ n75_j_PhiS ζ t σ' k / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_m_lamS M ζ σ' k)) := by
  rcases hσ' with rfl | rfl
  · have h := (n74_a_T161 hζ hM).2.2.1 k
    simp only [n75_m_lamS, if_true]
    refine h.congr fun t ↦ ?_
    simp [n75_j_PhiS, n74_a_Phi]
  · have h := (n75_j_P172a hζ hM).1 k
    have hne : (-1 : ℂ) ≠ 1 := by norm_num
    simp only [n75_m_lamS, hne, if_false]
    exact h

lemma n75_m_q_tendsto (ζ : ℂ) :
    Tendsto (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) (𝓝[>] 0) (𝓝 ζ) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous (fun t : ℝ ↦ ζ * cexp (-(t : ℂ))) := by fun_prop
  simpa using this.tendsto 0

/-- The `j`-th term divided by `E`. -/
lemma n75_m_P_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {σ' : ℂ}
    (hσ' : σ' = 1 ∨ σ' = -1) (e : ℤ) (σ : ℂ) (j : ℕ) :
    Tendsto (fun t ↦ n75_m_P182 ζ t σ' e α δ b σ j / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (2 * σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1) *
        n75_m_lamS M ζ σ' (e - b * j))) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hq := n75_m_q_tendsto ζ
  have h1 : Tendsto (fun t : ℝ ↦ (ζ * cexp (-(t : ℂ))) ^ n75_E0 α δ j) (𝓝[>] 0)
      (𝓝 (ζ ^ n75_E0 α δ j)) :=
    ((continuousAt_zpow₀ ζ _ (Or.inl hζ0)).tendsto).comp hq
  have hc : Continuous (fun z : ℂ ↦ qPochhammer (-z) z (j - 1)) := by
    unfold qPochhammer; fun_prop
  have h2 : Tendsto (fun t : ℝ ↦ qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ)))
      (j - 1)) (𝓝[>] 0) (𝓝 (qPochhammer (-ζ) ζ (j - 1))) := (hc.tendsto ζ).comp hq
  have h3 := n75_m_PhiS_tendsto hζ hM hσ' (e - b * j)
  have := ((tendsto_const_nhds (x := 2 * σ ^ j)).mul h1).mul h2 |>.mul h3
  refine this.congr fun t ↦ ?_
  simp only [n75_m_P182]
  ring

end MockTheta.N75
