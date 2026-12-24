module

public import MockTheta.N75MT182b
public import MockTheta.N75JP172a
import Mathlib.Tactic

/-!
# v178 Theorem 182: the expansion of `f`

`Σ_g σ′^g T_g(ε)·c_j(g) = 2σ^j q^{((α−1)j²−(δ−1)j)/2}(−q)_{j−1}·Φ^{σ′}(ε − 2bj)`, hence
`f = −Σ_{j=1}^{5N} 2σ^j q^{…}(−q)_{j−1}Φ^{σ′}(ε − 2bj) + O(t²e^{π²/(15N²t)})
+ O(t^{−p}e^{s′/(N²t)})`
(`n75_m_approx182`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- The `j`-th term: `2σ^j q^{E₀(j)}(−q)_{j−1}·Φ^{σ′}(2(e − bj))`. -/
def n75_m_P182 (ζ : ℂ) (t : ℝ) (σ' : ℂ) (e α δ b : ℤ) (σ : ℂ) (j : ℕ) : ℂ :=
  2 * σ ^ j * (ζ * cexp (-(t : ℂ))) ^ n75_E0 α δ j *
    qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1) *
    n75_j_PhiS ζ t σ' (e - b * j)

lemma n75_m_Tc_eq (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (σ' : ℂ)
    (e : ℤ)
    (σ : ℂ) (g j : ℕ) :
    σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j =
      2 * σ ^ j * (ζ * cexp (-(t : ℂ))) ^ n75_E0 α δ j *
        qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1) *
        (σ' ^ g * n74_a_T ζ t (e - b * j) g) := by
  have hq := n74_a_q_ne hζ hM t
  unfold n75_c n74_a_T
  rw [zpow_sub₀ hq]
  have e1 : (ζ * cexp (-(t : ℂ))) ^ ((g : ℤ) ^ 2 + (e - b * j) * g) =
      (ζ * cexp (-(t : ℂ))) ^ ((g : ℤ) ^ 2 + e * g) / (ζ * cexp (-(t : ℂ))) ^ (b * j * g) := by
    rw [← zpow_sub₀ hq]; congr 1; ring
  rw [e1]
  have hpoch : qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) g ≠ 0 :=
    MockTheta.N55.n55d_negPoch_ne (n75_m_norm_q_lt hζ hM ht) g
  have hz : (ζ * cexp (-(t : ℂ))) ^ (b * j * g) ≠ 0 := zpow_ne_zero _ hq
  field_simp

/-- `Σ_g σ′^g T_g c_j(g)` converges absolutely. -/
lemma n75_m_Tc_summable (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {σ σ' : ℂ}
    (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1) (e : ℤ) (j : ℕ) (hj : 0 < j) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    Summable (fun g : ℕ ↦ ‖σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖)
    := by
  obtain ⟨CT, hCT, hT⟩ := n75_m_T_le hζ hM
  set c : ℝ := |(e : ℝ)| + |(b : ℝ)| * j with hc
  have hc0 : 0 ≤ c := by positivity
  refine (n75_m_geom_sum (K := CT / t * n75_m_Cj M α δ j * Real.exp (n74_a_H M / t) *
    Real.exp (c * n57c_uN (2 * M) + (c + 1) ^ 2 / 4 + n57c_uN (2 * M))) ht ht1
    (fun g ↦ norm_nonneg _) fun g ↦ ?_).1
  have hu : (0 : ℝ) ≤ g * t := by positivity
  rw [norm_mul, norm_mul, norm_pow, hσ', one_pow, one_mul]
  have h1 := hT t ht ht1 e g
  have h2 := n75_m_c_le (α := α) (δ := δ) (b := b) hζ hM hσ (J₁ := 0) (by omega) ht ht1 g
  rw [pow_zero, mul_one] at h2
  have h3 := n75_m_h_exp_le hM hc0 ht ht1 hu
  have hCj := n75_m_Cj_nonneg M α δ j
  calc ‖n74_a_T ζ t e g‖ * ‖n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖
      ≤ (CT / t * Real.exp (n57c_h (2 * M) (g * t) / t) * Real.exp (|(e : ℝ)| * (g * t))) *
        (n75_m_Cj M α δ j * Real.exp (|(b : ℝ)| * j * (g * t))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = CT / t * n75_m_Cj M α δ j * (Real.exp (n57c_h (2 * M) (g * t) / t) *
        Real.exp (c * (g * t))) := by
        rw [hc, add_mul, Real.exp_add]; ring
    _ ≤ CT / t * n75_m_Cj M α δ j * (Real.exp (n74_a_H M / t) *
        Real.exp (c * n57c_uN (2 * M) + (c + 1) ^ 2 / 4 + n57c_uN (2 * M)) *
          Real.exp (-(g * t))) := by gcongr
    _ = _ := by ring

/-- **The expansion of `f`.** -/
theorem n75_m_approx182 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α)
    (hα : Odd α) (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : ‖σ'‖ = 1)
    (hb : b ^ 2 < 2 * α) {s : ℝ} (hs : s < π ^ 2 / 15) (hS : n75_m_Shyp α b s) (e : ℤ) :
    ∃ C s' : ℝ, ∃ p : ℕ, s' < π ^ 2 / 15 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun g : ℕ ↦ σ' ^ g * n74_a_T ζ t e g *
        n75_I α δ b σ (ζ * cexp (-(t : ℂ))) g) ∧
      ‖n75_m_f182 ζ t σ' e α δ b σ + ∑ j ∈ Icc 1 (2 * M * 5), n75_m_P182 ζ t σ' e α δ b σ j‖ ≤
        C * t ^ 2 * Real.exp (n74_a_H M / t) + C / t ^ p * Real.exp (s' / ((2 * M : ℝ) ^ 2 * t))
    := by
  obtain ⟨C, s', p, hs', h⟩ := n75_m_rem_sum (b := b) hζ hM hα1 hα hδ hσ hσ' hb hs hS e
  refine ⟨C, s', p, hs', fun t ht ht1 ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := h t ht ht1
  have hσ1 := n75_m_norm_sigma hσ
  set q := ζ * cexp (-(t : ℂ)) with hq
  set F : ℕ → ℂ := fun g ↦ σ' ^ g * n74_a_T ζ t e g * (n75_I α δ b σ q g +
    ∑ j ∈ Icc 1 (2 * M * 5), n75_c α δ b σ q g j) with hF
  set Gj : ℕ → ℕ → ℂ := fun j g ↦ σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ q g j with hGj
  have hGs : ∀ j ∈ Icc 1 (2 * M * 5), Summable (Gj j) := fun j hj ↦
    (n75_m_Tc_summable (α := α) (δ := δ) (b := b) hζ hM hσ1 hσ' e j
      (by rw [Finset.mem_Icc] at hj; omega) ht ht1).of_norm
  have hFs : Summable F := hsum.of_norm
  have hsplit : ∀ g, σ' ^ g * n74_a_T ζ t e g * n75_I α δ b σ q g =
      F g - ∑ j ∈ Icc 1 (2 * M * 5), Gj j g := by
    intro g; simp only [hF, hGj]; rw [← Finset.mul_sum]; ring
  have hIs : Summable (fun g ↦ σ' ^ g * n74_a_T ζ t e g * n75_I α δ b σ q g) := by
    simp_rw [hsplit]
    exact hFs.sub (summable_sum hGs)
  refine ⟨hIs, ?_⟩
  have hP : ∀ j ∈ Icc 1 (2 * M * 5), ∑' g, Gj j g = n75_m_P182 ζ t σ' e α δ b σ j := by
    intro j _
    show ∑' g, σ' ^ g * n74_a_T ζ t e g * n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j = _
    simp_rw [n75_m_Tc_eq (α := α) (δ := δ) (b := b) hζ hM ht σ' e σ _ j]
    rw [tsum_mul_left]
    rfl
  have hf : n75_m_f182 ζ t σ' e α δ b σ + ∑ j ∈ Icc 1 (2 * M * 5), n75_m_P182 ζ t σ' e α δ b σ j =
      ∑' g, F g := by
    unfold n75_m_f182
    rw [← Finset.sum_congr rfl hP, ← Summable.tsum_finsetSum hGs, ← hIs.tsum_add
      (summable_sum hGs)]
    exact tsum_congr fun g ↦ by rw [hsplit]; ring
  rw [hf]
  exact (norm_tsum_le_tsum_norm hsum).trans hle

end MockTheta.N75
