module

public import MockTheta.N77VQuot
import Mathlib.Tactic

/-!
# Theta series over shifted positive cones

`n77_vv_coneThetaK n` weakens the support condition of `N77VQuot.n77_vv_coneTheta n` to
`P(ν) ≥ ε|ν|² − K`. This allows cones with a shifted apex, such as the supports
`B(cᵢ, ν + a) ≥ 0` of Zwegers' series with characteristic `a` (`N77VZwegers`). It contains
`n77_vv_coneTheta n` (`n77_vv_coneTheta_K`) and grows at most like `(Im X)^{−n}`
(`n77_vv_coneThetaK_poly`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic

/-- **Theta series over a shifted positive cone in `ℤⁿ`**: `Θ(X) = Σ_{ν∈ℤⁿ} w(ν)·e(X·P(ν))` on
the upper half-plane, with `|w(ν)| ≤ 1` and `P(ν) ≥ ε·Σᵢνᵢ² − K` (`ε > 0`) wherever `w(ν) ≠ 0`. -/
def n77_vv_coneThetaK (n : ℕ) (Θ : ℂ → ℂ) : Prop :=
  ∃ (Q : Fin n → Fin n → ℝ) (L : Fin n → ℝ) (γ ε K : ℝ) (w : (Fin n → ℤ) → ℂ), 0 < ε ∧
    (∀ ν, ‖w ν‖ ≤ 1) ∧ (∀ ν, w ν ≠ 0 → ε * ∑ i, (ν i : ℝ) ^ 2 ≤ n77_vv_P Q L γ ν + K) ∧
    ∀ X : ℂ, 0 < X.im → Θ X = ∑' ν, w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)

/-- Theta series over positive cones grow at most like `(Im X)^{−n}`. -/
theorem n77_vv_coneThetaK_poly {n : ℕ} {Θ : ℂ → ℂ} (h : n77_vv_coneThetaK n Θ) :
    n77_vv_polyIm Θ := by
  obtain ⟨Q, L, γ, ε, K, w, hε, hw, hpos, hΘ⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hb⟩ := lattice_gauss_bound n (A := 0) hε (by positivity : (0 : ℝ) < 2 * π)
  refine ⟨Real.exp (2 * π * |K|) * C * (2 * π) ^ (-(n : ℝ)), n, by positivity,
    fun X hX hX1 ↦ ?_⟩
  set y := X.im
  set g : (Fin n → ℤ) → ℝ := fun ν ↦
    Real.exp (-((2 * π * y) * ∑ i, (ε * (ν i : ℝ) ^ 2 - 0 * |(ν i : ℝ)|)))
  obtain ⟨hs, hle⟩ := hb (2 * π * y) (by positivity) (by nlinarith)
  have hterm : ∀ ν, ‖w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)‖ ≤
      Real.exp (2 * π * |K|) * g ν := by
    intro ν
    by_cases h0 : w ν = 0
    · rw [h0, zero_mul, norm_zero]; positivity
    rw [norm_mul, n77_vv_norm_e]
    have hP := hpos ν h0
    have hsum : ∑ i, (ε * (ν i : ℝ) ^ 2 - 0 * |(ν i : ℝ)|) = ε * ∑ i, (ν i : ℝ) ^ 2 := by
      simp [Finset.mul_sum]
    have hK : y * K ≤ |K| := by
      have := le_abs_self K; nlinarith [abs_nonneg K]
    calc ‖w ν‖ * Real.exp (-(2 * π * y * n77_vv_P Q L γ ν))
        ≤ 1 * Real.exp (-(2 * π * y * n77_vv_P Q L γ ν)) := by gcongr; exact hw ν
      _ ≤ Real.exp (2 * π * |K| + -((2 * π * y) *
            ∑ i, (ε * (ν i : ℝ) ^ 2 - 0 * |(ν i : ℝ)|))) := by
          rw [one_mul, hsum]; apply Real.exp_le_exp.2
          have : 2 * π * y * (ε * ∑ i, (ν i : ℝ) ^ 2) ≤
              2 * π * y * (n77_vv_P Q L γ ν + K) := by gcongr
          nlinarith
      _ = Real.exp (2 * π * |K|) * g ν := by rw [Real.exp_add]
  have hsum : Summable fun ν ↦ ‖w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs.mul_left _)
  rw [hΘ X hX]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hsum.tsum_le_tsum hterm (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hy2 : (2 * π * y) ^ (-(n : ℝ)) = (2 * π) ^ (-(n : ℝ)) * y ^ (-(n : ℝ)) :=
    Real.mul_rpow (by positivity) hX.le
  calc Real.exp (2 * π * |K|) * ∑' ν, g ν
      ≤ Real.exp (2 * π * |K|) * (C * (2 * π * y) ^ (-(n : ℝ))) := by gcongr
    _ = _ := by rw [hy2]; ring

/-- `n77_vv_coneTheta n ⊆ n77_vv_coneThetaK n`. -/
lemma n77_vv_coneTheta_K {n : ℕ} {Θ : ℂ → ℂ} (h : n77_vv_coneTheta n Θ) :
    n77_vv_coneThetaK n Θ := by
  obtain ⟨Q, L, γ, ε, w, hε, hw, hpos, hΘ⟩ := h
  set Λ := ∑ i, |L i|
  refine ⟨Q, L, γ, ε / 2, Λ ^ 2 / (2 * ε) * n + |γ|, w, by positivity, hw, fun ν hν ↦ ?_, hΘ⟩
  have hq := hpos ν hν
  have hlin : ∀ i, -(|L i| * |(ν i : ℝ)|) ≤ L i * ν i := fun i ↦ by
    rw [← abs_mul]; exact neg_abs_le _
  have hLi : ∀ i, |L i| ≤ Λ := fun i ↦ Finset.single_le_sum (f := fun j ↦ |L j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hsq : ∀ i, ε / 2 * (ν i : ℝ) ^ 2 ≤ ε * (ν i : ℝ) ^ 2 + L i * ν i + Λ ^ 2 / (2 * ε) := by
    intro i
    have h1 := hlin i
    have h2 : |L i| * |(ν i : ℝ)| ≤ Λ * |(ν i : ℝ)| :=
      mul_le_mul_of_nonneg_right (hLi i) (abs_nonneg _)
    have h3 : 0 ≤ (ε * |(ν i : ℝ)| - Λ) ^ 2 / (2 * ε) := by positivity
    have h4 : (ε * |(ν i : ℝ)| - Λ) ^ 2 / (2 * ε) =
        ε * |(ν i : ℝ)| ^ 2 / 2 - Λ * |(ν i : ℝ)| + Λ ^ 2 / (2 * ε) := by
      field_simp; ring
    have h5 : |(ν i : ℝ)| ^ 2 = (ν i : ℝ) ^ 2 := sq_abs _
    nlinarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [n77_vv_P]
  have := neg_abs_le γ
  nlinarith

end MockTheta.N77

end
