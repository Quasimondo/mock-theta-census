module

public import MockTheta.N75MT182d
public import MockTheta.N75MT183
import Mathlib.Tactic

/-!
# v178 Theorem 182: `f/E → C_f(ζ)`
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- The remainder divided by `E` tends to `0`. -/
lemma n75_m_rem_div_E (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {R : ℝ → ℂ} {C s' : ℝ}
    {p : ℕ} (hs' : s' < π ^ 2 / 15)
    (hR : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖R t‖ ≤ C * t ^ 2 * Real.exp (n74_a_H M / t) +
        C / t ^ p * Real.exp (s' / ((2 * M : ℝ) ^ 2 * t))) :
    Tendsto (fun t ↦ R t / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨⟨c, CE, t₀, hc, ht₀, hE⟩, -⟩ := n74_a_T161 hζ hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set a : ℝ := (π ^ 2 / 15 - s') / (2 * M : ℝ) ^ 2 with ha
  have ha0 : 0 < a := by rw [ha]; apply div_pos (by linarith) (by positivity)
  obtain ⟨K, hK0, hK⟩ := n75_m_exp_neg_div_le ha0 (p + 2)
  set B : ℝ := |C| / c * (1 + K) with hB
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖R t / n74_a_E M ζ t‖ ≤ B * t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min 1 t₀ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min one_pos ht₀))
    filter_upwards [h1, h2] with t ht ht2
    have ht1 : t ≤ 1 := (lt_of_lt_of_le ht2 (min_le_left _ _)).le
    have htt : t ≤ t₀ := (lt_of_lt_of_le ht2 (min_le_right _ _)).le
    have hEt := (hE t ht htt).1
    have hX : 0 < c * t * Real.exp (n74_a_H M / t) := by positivity
    have hEpos : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le hX hEt
    rw [norm_div, div_le_iff₀ hEpos]
    have hRt := hR t ht ht1
    have hexp : Real.exp (s' / ((2 * M : ℝ) ^ 2 * t)) ≤
        Real.exp (n74_a_H M / t) * (K * t ^ (p + 2)) := by
      have e : s' / ((2 * M : ℝ) ^ 2 * t) = n74_a_H M / t + -(a / t) := by
        rw [ha]; unfold n74_a_H; push_cast; field_simp; ring
      rw [e, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hK t ht) (Real.exp_pos _).le
    have hC : C ≤ |C| := le_abs_self C
    calc ‖R t‖ ≤ C * t ^ 2 * Real.exp (n74_a_H M / t) +
          C / t ^ p * Real.exp (s' / ((2 * M : ℝ) ^ 2 * t)) := hRt
      _ ≤ |C| * t ^ 2 * Real.exp (n74_a_H M / t) +
          |C| / t ^ p * (Real.exp (n74_a_H M / t) * (K * t ^ (p + 2))) := by
          gcongr
      _ = B * t * (c * t * Real.exp (n74_a_H M / t)) := by
          rw [hB, pow_add]; field_simp
      _ ≤ B * t * ‖n74_a_E M ζ t‖ := by
          have : 0 ≤ B * t := by rw [hB]; positivity
          gcongr
  refine squeeze_zero_norm' hev ?_
  have : Tendsto (fun t : ℝ ↦ B * t) (𝓝[>] 0) (𝓝 (B * 0)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).const_mul B
  simpa using this

/-- **Theorem 182 of v178, the limit**: if `S < π²/15`, then `f/E → C_f(ζ)`. -/
theorem n75_m_thm182_lim (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α)
    (hα : Odd α) (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hb : b ^ 2 < 2 * α) {s : ℝ} (hs : s < π ^ 2 / 15) (hS : n75_m_Shyp α b s) (e : ℤ) :
    Tendsto (fun t ↦ n75_m_f182 ζ t σ' e α δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_m_Cf M ζ σ' e α δ b σ)) := by
  have hσ'1 : ‖σ'‖ = 1 := by rcases hσ' with rfl | rfl <;> simp
  obtain ⟨C, s', p, hs', h⟩ := n75_m_approx182 hζ hM hα1 hα hδ hσ hσ'1 hb hs hS e
  have hR := n75_m_rem_div_E (ζ := ζ) hζ hM (R := fun t ↦ n75_m_f182 ζ t σ' e α δ b σ +
    ∑ j ∈ Icc 1 (2 * M * 5), n75_m_P182 ζ t σ' e α δ b σ j) hs' (fun t ht ht1 ↦ (h t ht ht1).2)
  have hP := tendsto_finsetSum (Icc 1 (2 * M * 5)) fun j _ ↦
    n75_m_P_tendsto (α := α) (δ := δ) (b := b) hζ hM hσ' e σ j
  have hlim := hR.sub hP
  rw [zero_sub] at hlim
  have hval : -∑ j ∈ Icc 1 (2 * M * 5), 2 * σ ^ j * ζ ^ n75_E0 α δ j *
      qPochhammer (-ζ) ζ (j - 1) * n75_m_lamS M ζ σ' (e - b * j) = n75_m_Cf M ζ σ' e α δ b σ := by
    unfold n75_m_Cf
    rw [← Finset.sum_subset (s₁ := Icc 1 M) (s₂ := Icc 1 (2 * M * 5))]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj hj'
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj hj'
      have h0 : qPochhammer (-ζ) ζ (j - 1) = 0 :=
        ((n69_c_lemmaP174 hζ hM).2.1.2 (j - 1)).2 (by omega)
      rw [h0]; ring
  rw [hval] at hlim
  refine hlim.congr fun t ↦ ?_
  beta_reduce
  rw [← Finset.sum_div, add_div]
  ring

end MockTheta.N75
