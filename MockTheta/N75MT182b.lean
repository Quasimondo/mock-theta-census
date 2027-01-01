module

public import MockTheta.N75MT182a
import Mathlib.Tactic

/-!
# v178 Theorem 182: the sum over `g` of the remainders

With `R_g = I_g + Σ_{j=1}^{5N} c_j(g)` (Theorem 181 with `J = 5`):
`Σ_g |T_g(ε)|·|R_g| ≤ C·t²·e^{π²/(15N²t)} + (C/t^p)·e^{s′/(N²t)}` with `s′ < π²/15`
(`n75_m_rem_sum`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- `e^{h_N(u)/t}·e^{cu} ≤ e^{H/t}·K·e^{−u}`, `H = π²/(15N²)`. -/
lemma n75_m_h_exp_le (hM : 0 < M) {c t u : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) :
    Real.exp (n57c_h (2 * M) u / t) * Real.exp (c * u) ≤
      Real.exp (n74_a_H M / t) *
        Real.exp (c * n57c_uN (2 * M) + (c + 1) ^ 2 / 4 + n57c_uN (2 * M)) * Real.exp (-u) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hh := n57c_h_le_quad (by omega : 0 < 2 * M) hu
  have h1 : n57c_h (2 * M) u / t ≤ n74_a_H M / t - (u - n57c_uN (2 * M)) ^ 2 / t := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by unfold n74_a_H; linarith) ht.le
  have h2 := n75_m_quad_le (μ := 1) (c := c) (u := u - n57c_uN (2 * M)) one_pos ht ht1
  rw [one_mul] at h2
  nlinarith

/-- `h_N(u) = (−V² + A(V))/N²` with `V = Nu`. -/
lemma n75_m_h_eq (hM : 0 < M) (u : ℝ) :
    n57c_h (2 * M) u = (-(2 * M * u) ^ 2 + n57c_A (2 * M * u)) / (2 * M : ℝ) ^ 2 := by
  unfold n57c_h n57c_A
  push_cast
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-- `e^{h_N(u)/t}·e^{(W(Nu)+κ₀)/(N²t)}·e^{cu} ≤ e^{s′/(N²t)}·K·e^{−u}`. -/
lemma n75_m_hW_exp_le (hM : 0 < M) {s' μ c t u : ℝ} (hμ : 0 < μ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u)
    (hE : ∀ V : ℝ, 0 ≤ V → -V ^ 2 + n57c_A V + n75_W α b V + n75_κ0 α ≤ s' - μ * V ^ 2) :
    Real.exp (n57c_h (2 * M) u / t) *
        Real.exp ((n75_W α b (2 * M * u) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
        Real.exp (c * u) ≤
      Real.exp (s' / ((2 * M : ℝ) ^ 2 * t)) * Real.exp ((c + 1) ^ 2 / (4 * μ)) *
        Real.exp (-u) := by
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have h1 := hE (2 * M * u) (by positivity)
  have e : n57c_h (2 * M) u / t + (n75_W α b (2 * M * u) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) =
      (-(2 * M * u) ^ 2 + n57c_A (2 * M * u) + n75_W α b (2 * M * u) + n75_κ0 α) /
        ((2 * M : ℝ) ^ 2 * t) := by
    rw [n75_m_h_eq hM]; field_simp; ring
  have h2 : (-(2 * M * u) ^ 2 + n57c_A (2 * M * u) + n75_W α b (2 * M * u) + n75_κ0 α) /
        ((2 * M : ℝ) ^ 2 * t) ≤ s' / ((2 * M : ℝ) ^ 2 * t) - μ * u ^ 2 / t := by
    have : s' / ((2 * M : ℝ) ^ 2 * t) - μ * u ^ 2 / t =
        (s' - μ * (2 * M * u) ^ 2) / ((2 * M : ℝ) ^ 2 * t) := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h1 hN2.le
  have h3 := n75_m_quad_le (c := c) (u := u) hμ ht ht1
  rw [e]
  linarith

/-- The sum over `g` of `σ′^g T_g(ε)·R_g`, `R_g = I_g + Σ_{j=1}^{5N} c_j(g)`. -/
theorem n75_m_rem_sum (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α) (hα : Odd α)
    (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : ‖σ'‖ = 1) (hb : b ^ 2 < 2 * α) {s : ℝ}
    (hs : s < π ^ 2 / 15) (hS : n75_m_Shyp α b s) (e : ℤ) :
    ∃ C s' : ℝ, ∃ p : ℕ, s' < π ^ 2 / 15 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun g : ℕ ↦ ‖σ' ^ g * n74_a_T ζ t e g *
        (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
          ∑ j ∈ Icc 1 (2 * M * 5), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)‖) ∧
      ∑' g : ℕ, ‖σ' ^ g * n74_a_T ζ t e g *
        (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
          ∑ j ∈ Icc 1 (2 * M * 5), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)‖ ≤
        C * t ^ 2 * Real.exp (n74_a_H M / t) + C / t ^ p * Real.exp (s' / ((2 * M : ℝ) ^ 2 * t))
    := by
  obtain ⟨C₀, C₁, p, h181⟩ := n75_m_thm181 (b := b) hζ hM hα1 hα hδ hσ 5 (by norm_num)
  obtain ⟨CT, hCT, hT⟩ := n75_m_T_le hζ hM
  obtain ⟨s', μ, hs', hμ, hE⟩ := n75_m_E_le hα1 hb hs hS
  set c : ℝ := |(e : ℝ)| + |C₁| with hc
  have hc0 : 0 ≤ c := by positivity
  set KA : ℝ := Real.exp (c * n57c_uN (2 * M) + (c + 1) ^ 2 / 4 + n57c_uN (2 * M)) with hKA
  set KB : ℝ := Real.exp ((c + 1) ^ 2 / (4 * μ)) with hKB
  refine ⟨2 * (CT * |C₀| * (KA + KB)), s', p + 2, hs', fun t ht ht1 ↦ ?_⟩
  set H := Real.exp (n74_a_H M / t) with hH
  set X := Real.exp (s' / ((2 * M : ℝ) ^ 2 * t)) with hX
  set K := CT * |C₀| * KA * t ^ 3 * H + CT * |C₀| * KB / t ^ (p + 1) * X with hK
  have hpt : ∀ g : ℕ, ‖σ' ^ g * n74_a_T ζ t e g *
      (n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
        ∑ j ∈ Icc 1 (2 * M * 5), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j)‖ ≤
      K * Real.exp (-(g * t)) := by
    intro g
    have hu : (0 : ℝ) ≤ g * t := by positivity
    rw [norm_mul, norm_mul, norm_pow, hσ', one_pow, one_mul]
    have hR := h181 t ht ht1 g
    simp only [show (5 : ℕ) - 1 = 4 from rfl] at hR
    have hTg := hT t ht ht1 e g
    have eC : Real.exp (C₁ * (g * t)) ≤ Real.exp (|C₁| * (g * t)) := by
      gcongr; exact le_abs_self _
    have hR' : ‖n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g +
        ∑ j ∈ Icc 1 (2 * M * 5), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖ ≤
        |C₀| * Real.exp (|C₁| * (g * t)) * t ^ 4 + |C₀| / t ^ p * Real.exp (|C₁| * (g * t)) *
          Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) := by
      refine hR.trans ?_
      have h1 : C₀ ≤ |C₀| := le_abs_self _
      have : 0 ≤ t ^ 4 := by positivity
      have : 0 < t ^ p := by positivity
      gcongr
    have hA := n75_m_h_exp_le hM hc0 ht ht1 hu
    have hB := n75_m_hW_exp_le (α := α) (b := b) (c := c) hM hμ ht ht1 hu hE
    rw [← hKA] at hA
    rw [← hKB] at hB
    have hec : Real.exp (|(e : ℝ)| * (g * t)) * Real.exp (|C₁| * (g * t)) =
        Real.exp (c * (g * t)) := by rw [← Real.exp_add, hc]; ring_nf
    calc ‖n74_a_T ζ t e g‖ * _
        ≤ (CT / t * Real.exp (n57c_h (2 * M) (g * t) / t) * Real.exp (|(e : ℝ)| * (g * t))) *
          (|C₀| * Real.exp (|C₁| * (g * t)) * t ^ 4 + |C₀| / t ^ p *
            Real.exp (|C₁| * (g * t)) *
            Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t))) :=
          mul_le_mul hTg hR' (norm_nonneg _) (by positivity)
      _ = CT * |C₀| * t ^ 3 * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            (Real.exp (|(e : ℝ)| * (g * t)) * Real.exp (|C₁| * (g * t)))) +
          CT * |C₀| / t ^ (p + 1) * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
            (Real.exp (|(e : ℝ)| * (g * t)) * Real.exp (|C₁| * (g * t)))) := by
          rw [pow_succ]; field_simp; ring
      _ = CT * |C₀| * t ^ 3 * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            Real.exp (c * (g * t))) +
          CT * |C₀| / t ^ (p + 1) * (Real.exp (n57c_h (2 * M) (g * t) / t) *
            Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp (c * (g * t))) := by rw [hec]
      _ ≤ CT * |C₀| * t ^ 3 * (H * KA * Real.exp (-(g * t))) +
          CT * |C₀| / t ^ (p + 1) * (X * KB * Real.exp (-(g * t))) := by
          gcongr
      _ = K * Real.exp (-(g * t)) := by rw [hK]; ring
  obtain ⟨hsum, hle⟩ := n75_m_geom_sum ht ht1 (fun g ↦ norm_nonneg _) hpt
  refine ⟨hsum, hle.trans ?_⟩
  have e : 2 * K / t = 2 * (CT * |C₀|) * KA * (t ^ 2 * H) +
      2 * (CT * |C₀|) * KB * (1 / t ^ (p + 2) * X) := by
    rw [hK, pow_succ, pow_succ, pow_succ, pow_succ]; field_simp; ring
  rw [e]
  have hKA0 : 0 < KA := Real.exp_pos _
  have hKB0 : 0 < KB := Real.exp_pos _
  have h1 : 0 ≤ 2 * (CT * |C₀|) := by positivity
  have h2 : 0 ≤ t ^ 2 * H := by positivity
  have h3 : 0 ≤ 1 / t ^ (p + 2) * X := by positivity
  have e2 : 2 * (CT * |C₀| * (KA + KB)) * t ^ 2 * H +
      2 * (CT * |C₀| * (KA + KB)) / t ^ (p + 2) * X =
      2 * (CT * |C₀|) * (KA + KB) * (t ^ 2 * H) +
        2 * (CT * |C₀|) * (KA + KB) * (1 / t ^ (p + 2) * X) := by ring
  rw [e2]
  have h4 : 2 * (CT * |C₀|) * KA * (t ^ 2 * H) ≤ 2 * (CT * |C₀|) * (KA + KB) * (t ^ 2 * H) := by
    gcongr; linarith
  have h5 : 2 * (CT * |C₀|) * KB * (1 / t ^ (p + 2) * X) ≤
      2 * (CT * |C₀|) * (KA + KB) * (1 / t ^ (p + 2) * X) := by
    gcongr; linarith
  linarith

end MockTheta.N75
