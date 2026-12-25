module

public import MockTheta.N75MT181g
import Mathlib.Tactic

/-!
# v178 Theorem 181: one residue class

For `J ≥ 1`: `|Σ_{m<J} (−1)^m g_r(m − J) + (−1)^J Σ_{k≥0} (−1)^k g_r(k)|
≤ C·e^{c₁v}·(t^J/t^{p′+1} + t^{−p}·e^{(W(V)+κ₀)/(N²t)})` with `p′` independent of `J`
(`n75_m_perr`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

lemma n75_m_norm_rectInt_le (f : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) :
    ‖rectInt f x₀ x₁ y₀ y₁‖ ≤ ‖∫ x : ℝ in x₀..x₁, f (x + y₀ * I)‖ +
      ‖∫ x : ℝ in x₀..x₁, f (x + y₁ * I)‖ + ‖∫ y : ℝ in y₀..y₁, f (x₁ + y * I)‖ +
      ‖∫ y : ℝ in y₀..y₁, f (x₀ + y * I)‖ := by
  unfold rectInt
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)) ?_
  · rw [norm_mul, norm_I, one_mul]
  · rw [norm_mul, norm_I, one_mul]

/-- The partial sums. -/
lemma n75_m_partial (σ : ℂ) (t : ℝ) (g r J K : ℕ) :
    ∑ m ∈ Finset.range (K + J + 1), (-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J) =
      ∑ m ∈ Finset.range J, (-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J) +
        (-1) ^ J * ∑ k ∈ Finset.range (K + 1), (-1) ^ k * n75_m_G M ζ α δ b σ t g r k := by
  rw [show K + J + 1 = J + (K + 1) by ring, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  push_cast
  rw [show (J : ℂ) + k - J = k by ring]
  ring

/-- **One residue class.** -/
theorem n75_m_perr (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) :
    ∃ p' : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C c₁ : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ g r : ℕ, r < 2 * M →
      ‖∑ m ∈ Finset.range J, (-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J) +
          (-1) ^ J * ∑' k : ℕ, (-1) ^ k * n75_m_G M ζ α δ b σ t g r k‖ ≤
        C * Real.exp (c₁ * (g * t)) * (t ^ J / t ^ (p' + 1) +
          1 / t ^ p * Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) /
            ((2 * M : ℝ) ^ 2 * t))) := by
  obtain ⟨p', hL⟩ := n75_m_left_int (δ := δ) (b := b) hζ hM hα hσ
  obtain ⟨Cr, cr, pr, hCr, hR⟩ := n75_m_right_le (δ := δ) (b := b) hζ hM hα hσ
  refine ⟨p', fun J hJ ↦ ?_⟩
  obtain ⟨Cl, cl, hCl, hLJ⟩ := hL J hJ
  obtain ⟨Ch, ch, ph, hCh, hH⟩ := n75_m_hor_int (δ := δ) (b := b) hζ hM hα hσ J
  refine ⟨2 * Ch + Cl, |ch| + |cl|, ph, by positivity, fun t ht ht1 g r hr ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hΘ0 := n75_m_Θ0_pos hα
  set η : ℝ := n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) with hη
  have hη0 : 0 < η := by positivity
  have hηΘ : (2 * M : ℝ) ^ 2 * t * η = n75_Θ0 α := by rw [hη]; field_simp
  set G := n75_m_G M ζ α δ b σ t g r with hG
  set Neg := ∑ m ∈ Finset.range J, (-1) ^ m * G ((m : ℂ) - J) with hNeg
  have hsum := n75_m_summable (δ := δ) (b := b) hζ hM hα hσ ht ht1 g r hr
  set W' := (n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) with hW'
  set Hb := Ch / t ^ ph * Real.exp W' * Real.exp (ch * (g * t)) with hHb
  set Hl := Cl * t ^ J / t ^ (p' + 1) * Real.exp (cl * (g * t)) with hHl
  set Rt : ℕ → ℝ := fun K ↦ ‖∫ y in (-η)..η,
    G (((((K + J : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I - J) *
      altKer (((((K + J : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)‖ with hRt
  -- the bound for each `K`
  have hK : ∀ K : ℕ, ‖Neg + (-1) ^ J * ∑ k ∈ Finset.range (K + 1), (-1) ^ k * G k‖ ≤
      Hb + Hb + Rt K + Hl := by
    intro K
    have hc := n75_m_contour (α := α) (δ := δ) (b := b) hζ hM σ ht g r J (K + J) hη0
    rw [n75_m_partial] at hc
    rw [hc]
    refine (n75_m_norm_rectInt_le _ _ _ _ _).trans ?_
    have h1 := hH t ht ht1 g r hr (K + J) (-η) (by rw [abs_neg, abs_of_pos hη0]; exact hηΘ)
    have h2 := hH t ht ht1 g r hr (K + J) η (by rw [abs_of_pos hη0]; exact hηΘ)
    have h4 := hLJ t ht ht1 g r hr
    gcongr
  -- the limit
  have hlim : Tendsto (fun K : ℕ ↦ Neg + (-1) ^ J * ∑ k ∈ Finset.range (K + 1), (-1) ^ k * G k)
      atTop (𝓝 (Neg + (-1) ^ J * ∑' k : ℕ, (-1) ^ k * G k)) := by
    have := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact (this.const_mul _).const_add _
  -- the right side tends to `0`
  have hRt0 : Tendsto Rt atTop (𝓝 0) := by
    set A : ℝ := Cr / t ^ (pr + 1) * Real.exp (α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t)) *
      Real.exp (cr * (g * t)) with hA
    have hev : ∀ᶠ K : ℕ in atTop, Rt K ≤ A * Real.exp (-((2 * M : ℝ) ^ 2 * t * ((K : ℝ) + 1 / 2)))
        := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (n75_m_L b * (1 + 2 * M * (g * t)) /
        ((2 * M : ℝ) ^ 2 * t))
      rw [eventually_atTop]
      refine ⟨K₀, fun K hK ↦ ?_⟩
      have hKK : n75_m_L b * (1 + 2 * M * (g * t)) ≤
          (2 * M : ℝ) ^ 2 * t * (((K + J : ℕ) : ℝ) + 1 / 2 - J) := by
        push_cast
        have : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
        rw [div_le_iff₀ hN2] at hK₀
        nlinarith
      have h := hR t ht ht1 g r hr J (K + J) hKK
      have e : ((K + J : ℕ) : ℝ) + 1 / 2 - J = (K : ℝ) + 1 / 2 := by push_cast; ring
      rw [e] at h
      exact h
    refine squeeze_zero' (Eventually.of_forall fun K ↦ norm_nonneg _) hev ?_
    rw [show (0 : ℝ) = A * 0 by ring]
    refine Tendsto.const_mul A ?_
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_neg_atTop_atBot.comp ?_
    refine Tendsto.const_mul_atTop hN2 ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hfin : ‖Neg + (-1) ^ J * ∑' k : ℕ, (-1) ^ k * G k‖ ≤ Hb + Hb + 0 + Hl :=
    le_of_tendsto_of_tendsto' hlim.norm
      (((tendsto_const_nhds.add hRt0).add tendsto_const_nhds)) hK
  refine hfin.trans ?_
  -- the constants
  have hv : 0 ≤ (g : ℝ) * t := by positivity
  have e1 : Real.exp (ch * (g * t)) ≤ Real.exp ((|ch| + |cl|) * (g * t)) := by
    gcongr; linarith [le_abs_self ch, abs_nonneg cl]
  have e2 : Real.exp (cl * (g * t)) ≤ Real.exp ((|ch| + |cl|) * (g * t)) := by
    gcongr; linarith [le_abs_self cl, abs_nonneg ch]
  have hHb : Hb ≤ Ch * Real.exp ((|ch| + |cl|) * (g * t)) * (1 / t ^ ph * Real.exp W') := by
    rw [hHb]
    calc Ch / t ^ ph * Real.exp W' * Real.exp (ch * (g * t))
        ≤ Ch / t ^ ph * Real.exp W' * Real.exp ((|ch| + |cl|) * (g * t)) := by gcongr
      _ = _ := by ring
  have hHl : Hl ≤ Cl * Real.exp ((|ch| + |cl|) * (g * t)) * (t ^ J / t ^ (p' + 1)) := by
    rw [hHl]
    calc Cl * t ^ J / t ^ (p' + 1) * Real.exp (cl * (g * t))
        ≤ Cl * t ^ J / t ^ (p' + 1) * Real.exp ((|ch| + |cl|) * (g * t)) := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ Real.exp ((|ch| + |cl|) * (g * t)) * (t ^ J / t ^ (p' + 1)) := by positivity
  have h0' : 0 ≤ Real.exp ((|ch| + |cl|) * (g * t)) * (1 / t ^ ph * Real.exp W') := by
    positivity
  nlinarith

end MockTheta.N75
