module

public import MockTheta.N75PB
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the bound for `G_{r,r′}` off the axes

`n75_p_master`: for `Re k, Re l ≥ −J − ½`, with `U = N²t·(Re k)⁺`, `Θ = N²t|Im k|` and the same
for `l`,
`|G(k, l)| ≤ (C/t^p)·exp((−αU²/2 − bUU′ − γU′²/2 + R(U; Θ) + R(U′; Θ′) + αΘ²/2 + |b|ΘΘ′
+ γΘ′²/2)/(N²t)
+ c(U + U′))`
(the Gaussian of the proof of Theorem 183 (b) together with Lemma P172 (c) for both factors), and
the variants with one or both variables on the left line `Re k = −J − ½`, where Lemma P172 (d)
replaces (c). Bounds for the kernel `A(x) = 1/(2i·sin πx)` on the sides.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- `g_r` from `n75_m_G_le` at coupling `0`. -/
lemma n75_p_G1_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ : ℤ} (hα : 1 ≤ α)
    {σ : ℂ} (hσ : σ ^ 2 = 1) (J : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M → ∀ k : ℂ,
      -(J : ℝ) - 1 / 2 ≤ k.re →
      ‖n75_m_G M ζ α δ 0 σ t 0 r k‖ ≤ C / t ^ p *
        Real.exp ((-(α * (n75_m_Up M t k.re) ^ 2 / 2) +
            n75_R (n75_m_Up M t k.re) ((2 * M : ℝ) ^ 2 * t * |k.im|) +
            α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
          |(δ : ℝ)| / (2 * (2 * M)) * n75_m_Up M t k.re) := by
  obtain ⟨C, p, hC, h⟩ := n75_m_G_le (δ := δ) (b := 0) hζ hM hα hσ J
  refine ⟨C, p, hC, fun t ht ht1 r hr k hk ↦ ?_⟩
  have h1 := h t ht ht1 0 r hr k hk
  refine h1.trans (le_of_eq ?_)
  unfold n75_m_Ex
  simp only [Int.cast_zero, abs_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, sub_zero,
    CharP.cast_eq_zero]
  congr 2
  ring

/-- **The master bound** for `G_{r,r′}(k, l)` with `Re k, Re l ≥ −J − ½`. -/
theorem n75_p_master (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ γ ε : ℤ} (b : ℤ)
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) (J : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ, r < 2 * M → r' < 2 * M →
      ∀ k l : ℂ, -(J : ℝ) - 1 / 2 ≤ k.re → -(J : ℝ) - 1 / 2 ≤ l.re →
      ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' k l‖ ≤ C / t ^ p *
        Real.exp ((-(α * (n75_m_Up M t k.re) ^ 2 / 2) -
            b * n75_m_Up M t k.re * n75_m_Up M t l.re - γ * (n75_m_Up M t l.re) ^ 2 / 2 +
            n75_R (n75_m_Up M t k.re) ((2 * M : ℝ) ^ 2 * t * |k.im|) +
            n75_R (n75_m_Up M t l.re) ((2 * M : ℝ) ^ 2 * t * |l.im|) +
            α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2 +
            |(b : ℝ)| * ((2 * M : ℝ) ^ 2 * t * |k.im|) * ((2 * M : ℝ) ^ 2 * t * |l.im|) +
            γ * ((2 * M : ℝ) ^ 2 * t * |l.im|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
          (|(δ : ℝ)| / (2 * (2 * M)) + |(ε : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)) *
            (n75_m_Up M t k.re + n75_m_Up M t l.re)) := by
  obtain ⟨C₁, p₁, hC₁, h₁⟩ := n75_p_G1_le (δ := δ) hζ hM hα hσ J
  obtain ⟨C₂, p₂, hC₂, h₂⟩ := n75_p_G1_le (δ := ε) hζ hM hγ hσ' J
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨C₁ * C₂ * Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2), p₁ + p₂, by positivity,
    fun t ht ht1 r r' hr hr' k l hk hl ↦ ?_⟩
  have hT : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hc := n75_p_cross (Nr := 2 * M) (κ := k.re) (κ' := l.re) (τ := k.im) (τ' := l.im)
    (r := r) (r' := r') J b (by positivity) ht ht1 hk hl (Nat.cast_nonneg _)
    (by exact_mod_cast hr) (Nat.cast_nonneg _) (by exact_mod_cast hr')
  rw [n75_p_norm_G hζ hM]
  have hk1 := h₁ t ht ht1 r hr k hk
  have hl1 := h₂ t ht ht1 r' hr' l hl
  unfold n75_m_Up at hk1 hl1 ⊢
  set U := max ((2 * M : ℝ) ^ 2 * t * k.re) 0
  set U' := max ((2 * M : ℝ) ^ 2 * t * l.re) 0
  set Θ := (2 * M : ℝ) ^ 2 * t * |k.im|
  set Θ' := (2 * M : ℝ) ^ 2 * t * |l.im|
  calc ‖n75_m_G M ζ α δ 0 σ t 0 r k‖ * ‖n75_m_G M ζ γ ε 0 σ' t 0 r' l‖ *
        Real.exp (-(t * (b * ((2 * M * k.re + r) * (2 * M * l.re + r') -
          (2 * M * k.im) * (2 * M * l.im)))))
      ≤ (C₁ / t ^ p₁ * Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ + α * Θ ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| / (2 * (2 * M)) * U)) *
        (C₂ / t ^ p₂ * Real.exp ((-(γ * U' ^ 2 / 2) + n75_R U' Θ' + γ * Θ' ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(ε : ℝ)| / (2 * (2 * M)) * U')) *
        Real.exp ((-(b * U * U') + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
          |(b : ℝ)| * (J + 2) * (U + U') + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) := by
        gcongr
    _ ≤ _ := by
        have key : Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ + α * Θ ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| / (2 * (2 * M)) * U) *
            Real.exp ((-(γ * U' ^ 2 / 2) + n75_R U' Θ' + γ * Θ' ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(ε : ℝ)| / (2 * (2 * M)) * U') *
            Real.exp ((-(b * U * U') + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
              |(b : ℝ)| * (J + 2) * (U + U') + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) ≤
            Real.exp ((-(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 + n75_R U Θ + n75_R U' Θ' +
              α * Θ ^ 2 / 2 + |(b : ℝ)| * Θ * Θ' + γ * Θ' ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
            (|(δ : ℝ)| / (2 * (2 * M)) + |(ε : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)) *
              (U + U')) * Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have hU0 : 0 ≤ U := le_max_right _ _
          have hU0' : 0 ≤ U' := le_max_right _ _
          have h1 : 0 ≤ |(δ : ℝ)| / (2 * (2 * M)) * U' := by positivity
          have h2 : 0 ≤ |(ε : ℝ)| / (2 * (2 * M)) * U := by positivity
          rw [← sub_nonneg]
          ring_nf
          ring_nf at h1 h2
          linarith
        rw [pow_add]
        calc _ = C₁ * C₂ / (t ^ p₁ * t ^ p₂) * (Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ +
              α * Θ ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| / (2 * (2 * M)) * U) *
            Real.exp ((-(γ * U' ^ 2 / 2) + n75_R U' Θ' + γ * Θ' ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(ε : ℝ)| / (2 * (2 * M)) * U') *
            Real.exp ((-(b * U * U') + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
              |(b : ℝ)| * (J + 2) * (U + U') + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2)) := by
              ring
          _ ≤ C₁ * C₂ / (t ^ p₁ * t ^ p₂) * (Real.exp ((-(α * U ^ 2 / 2) - b * U * U' -
              γ * U' ^ 2 / 2 + n75_R U Θ + n75_R U' Θ' + α * Θ ^ 2 / 2 + |(b : ℝ)| * Θ * Θ' +
              γ * Θ' ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) + (|(δ : ℝ)| / (2 * (2 * M)) +
              |(ε : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)) * (U + U')) *
              Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2)) := by gcongr
          _ = _ := by ring

/-- **One variable on the left line**: `Re k ≥ −J − ½`, `l = −J − ½ + iy`, `N²t|y| ≤ 2π`. -/
theorem n75_p_master_left (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ γ ε : ℤ} (b : ℤ)
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) (J : ℕ)
    (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ,
      r < 2 * M → r' < 2 * M → ∀ k : ℂ, -(J : ℝ) - 1 / 2 ≤ k.re → ∀ y : ℝ,
      (2 * M : ℝ) ^ 2 * t * |y| ≤ 2 * π →
      ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' k ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I)‖ ≤
        C / t ^ p * (t ^ J * (1 + |y|) ^ J) *
        Real.exp ((-(α * (n75_m_Up M t k.re) ^ 2 / 2) +
            n75_R (n75_m_Up M t k.re) ((2 * M : ℝ) ^ 2 * t * |k.im|) +
            α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2 +
            |(b : ℝ)| * ((2 * M : ℝ) ^ 2 * t * |k.im|) * ((2 * M : ℝ) ^ 2 * t * |y|) +
            γ * ((2 * M : ℝ) ^ 2 * t * |y|) ^ 2 / 2 + π * ((2 * M : ℝ) ^ 2 * t * |y|) / 2 -
            ((2 * M : ℝ) ^ 2 * t * |y|) ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) +
          (|(δ : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)) * n75_m_Up M t k.re) := by
  obtain ⟨p₂, hL⟩ := n75_p_G1_left (δ := ε) hζ hM hγ hσ'
  obtain ⟨C₁, p₁, hC₁, h₁⟩ := n75_p_G1_le (δ := δ) hζ hM hα hσ J
  obtain ⟨C₂, hC₂, h₂⟩ := hL J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨C₁ * C₂ * Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2), p₁ + p₂, by positivity,
    fun t ht ht1 r r' hr hr' k hk y hy ↦ ?_⟩
  have hT : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set l : ℂ := (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I with hl
  have hlre : l.re = -(J : ℝ) - 1 / 2 := by simp [hl]
  have hlim : l.im = y := by simp [hl]
  have hc := n75_p_cross (Nr := 2 * M) (κ := k.re) (κ' := l.re) (τ := k.im) (τ' := l.im)
    (r := r) (r' := r') J b (by positivity) ht ht1 hk (le_of_eq hlre.symm) (Nat.cast_nonneg _)
    (by exact_mod_cast hr) (Nat.cast_nonneg _) (by exact_mod_cast hr')
  have hmax : max ((2 * M : ℝ) ^ 2 * t * l.re) 0 = 0 := by
    apply max_eq_right
    rw [hlre]
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    nlinarith
  rw [hmax, hlim] at hc
  rw [n75_p_norm_G hζ hM]
  have hk1 := h₁ t ht ht1 r hr k hk
  have hl1 := h₂ t ht ht1 r' hr' y hy
  unfold n75_m_Up at hk1 ⊢
  set U := max ((2 * M : ℝ) ^ 2 * t * k.re) 0
  set Θ := (2 * M : ℝ) ^ 2 * t * |k.im|
  set Θ' := (2 * M : ℝ) ^ 2 * t * |y|
  have hU0 : 0 ≤ U := le_max_right _ _
  rw [hlim]
  calc ‖n75_m_G M ζ α δ 0 σ t 0 r k‖ * ‖n75_m_G M ζ γ ε 0 σ' t 0 r' l‖ *
        Real.exp (-(t * (b * ((2 * M * k.re + r) * (2 * M * l.re + r') -
          (2 * M * k.im) * (2 * M * y)))))
      ≤ (C₁ / t ^ p₁ * Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ + α * Θ ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| / (2 * (2 * M)) * U)) *
        (C₂ * t ^ J / t ^ p₂ * (1 + |y|) ^ J *
          Real.exp ((γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t))) *
        Real.exp ((-(b * U * 0) + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
          |(b : ℝ)| * (J + 2) * (U + 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) := by
        gcongr
    _ = _ := by
        have key : Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ + α * Θ ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| / (2 * (2 * M)) * U) *
            Real.exp ((γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp ((-(b * U * 0) + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
              |(b : ℝ)| * (J + 2) * (U + 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) =
            Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ + α * Θ ^ 2 / 2 + |(b : ℝ)| * Θ * Θ' +
              γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) +
              (|(δ : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)) * U) *
              Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [pow_add]
        calc _ = C₁ * C₂ / (t ^ p₁ * t ^ p₂) * (t ^ J * (1 + |y|) ^ J) *
            (Real.exp ((-(α * U ^ 2 / 2) + n75_R U Θ + α * Θ ^ 2 / 2) /
            ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| / (2 * (2 * M)) * U) *
            Real.exp ((γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp ((-(b * U * 0) + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
              |(b : ℝ)| * (J + 2) * (U + 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2)) := by
              ring
          _ = _ := by rw [key]; ring

/-- **Both variables on the left line**: `k = −J − ½ + iy₁`, `l = −J − ½ + iy₂`. -/
theorem n75_p_master_LL (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ γ ε : ℤ} (b : ℤ)
    (hα : 1 ≤ α) (hγ : 1 ≤ γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) :
    ∃ p : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ,
      r < 2 * M → r' < 2 * M → ∀ y₁ y₂ : ℝ, (2 * M : ℝ) ^ 2 * t * |y₁| ≤ 2 * π →
      (2 * M : ℝ) ^ 2 * t * |y₂| ≤ 2 * π →
      ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y₁ * I)
          ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y₂ * I)‖ ≤
        C * (t ^ J * t ^ J) / t ^ p * ((1 + |y₁|) ^ J * (1 + |y₂|) ^ J) *
        Real.exp ((α * ((2 * M : ℝ) ^ 2 * t * |y₁|) ^ 2 / 2 + π * ((2 * M : ℝ) ^ 2 * t * |y₁|) / 2 -
            ((2 * M : ℝ) ^ 2 * t * |y₁|) ^ 2 / 4 +
            |(b : ℝ)| * ((2 * M : ℝ) ^ 2 * t * |y₁|) * ((2 * M : ℝ) ^ 2 * t * |y₂|) +
            (γ * ((2 * M : ℝ) ^ 2 * t * |y₂|) ^ 2 / 2 + π * ((2 * M : ℝ) ^ 2 * t * |y₂|) / 2 -
            ((2 * M : ℝ) ^ 2 * t * |y₂|) ^ 2 / 4)) / ((2 * M : ℝ) ^ 2 * t)) := by
  obtain ⟨p₁, hL₁⟩ := n75_p_G1_left (δ := δ) hζ hM hα hσ
  obtain ⟨p₂, hL₂⟩ := n75_p_G1_left (δ := ε) hζ hM hγ hσ'
  refine ⟨p₁ + p₂, fun J hJ ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hL₁ J hJ
  obtain ⟨C₂, hC₂, h₂⟩ := hL₂ J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨C₁ * C₂ * Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2), by positivity,
    fun t ht ht1 r r' hr hr' y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hT : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set k : ℂ := (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y₁ * I with hk
  set l : ℂ := (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y₂ * I with hl
  have hkre : k.re = -(J : ℝ) - 1 / 2 := by simp [hk]
  have hkim : k.im = y₁ := by simp [hk]
  have hlre : l.re = -(J : ℝ) - 1 / 2 := by simp [hl]
  have hlim : l.im = y₂ := by simp [hl]
  have hc := n75_p_cross (Nr := 2 * M) (κ := k.re) (κ' := l.re) (τ := k.im) (τ' := l.im)
    (r := r) (r' := r') J b (by positivity) ht ht1 (le_of_eq hkre.symm) (le_of_eq hlre.symm)
    (Nat.cast_nonneg _) (by exact_mod_cast hr) (Nat.cast_nonneg _) (by exact_mod_cast hr')
  have hmax : ∀ z : ℂ, z.re = -(J : ℝ) - 1 / 2 → max ((2 * M : ℝ) ^ 2 * t * z.re) 0 = 0 := by
    intro z hz
    apply max_eq_right
    rw [hz]
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    nlinarith
  rw [hmax k hkre, hmax l hlre, hkim, hlim] at hc
  rw [n75_p_norm_G hζ hM, hkim, hlim]
  have hk1 := h₁ t ht ht1 r hr y₁ hy₁
  have hl1 := h₂ t ht ht1 r' hr' y₂ hy₂
  set Θ := (2 * M : ℝ) ^ 2 * t * |y₁|
  set Θ' := (2 * M : ℝ) ^ 2 * t * |y₂|
  calc ‖n75_m_G M ζ α δ 0 σ t 0 r k‖ * ‖n75_m_G M ζ γ ε 0 σ' t 0 r' l‖ *
        Real.exp (-(t * (b * ((2 * M * k.re + r) * (2 * M * l.re + r') -
          (2 * M * y₁) * (2 * M * y₂)))))
      ≤ (C₁ * t ^ J / t ^ p₁ * (1 + |y₁|) ^ J *
          Real.exp ((α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t))) *
        (C₂ * t ^ J / t ^ p₂ * (1 + |y₂|) ^ J *
          Real.exp ((γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t))) *
        Real.exp ((-(b * 0 * 0) + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
          |(b : ℝ)| * (J + 2) * (0 + 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) := by
        gcongr
    _ = _ := by
        have key : Real.exp ((α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp ((γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp ((-(b * 0 * 0) + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
              |(b : ℝ)| * (J + 2) * (0 + 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) =
            Real.exp ((α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4 + |(b : ℝ)| * Θ * Θ' +
              (γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4)) / ((2 * M : ℝ) ^ 2 * t)) *
              Real.exp (|(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [pow_add]
        calc _ = C₁ * C₂ * (t ^ J * t ^ J) / (t ^ p₁ * t ^ p₂) *
            ((1 + |y₁|) ^ J * (1 + |y₂|) ^ J) *
            (Real.exp ((α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp ((γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t)) *
            Real.exp ((-(b * 0 * 0) + |(b : ℝ)| * Θ * Θ') / ((2 * M : ℝ) ^ 2 * t) +
              |(b : ℝ)| * (J + 2) * (0 + 0) + |(b : ℝ)| * (2 * J + 3) ^ 2 * (2 * M) ^ 2)) := by
              ring
          _ = _ := by rw [key]; ring

/-! ### The kernel on the sides -/

/-- On a horizontal side `|Im x| = Θ/(N²t)`: `|A(x)| ≤ e^{−πΘ/(N²t)}/(1 − e^{−2πΘ/N²})`. -/
lemma n75_p_altKer_hor {Nsq Θ t : ℝ} (hN : 0 < Nsq) (hΘ : 0 < Θ) (ht : 0 < t) (ht1 : t ≤ 1)
    {x : ℂ} (hx : |x.im| = Θ / (Nsq * t)) :
    ‖altKer x‖ ≤ Real.exp (-(π * Θ / (Nsq * t))) / (1 - Real.exp (-(2 * π * Θ / Nsq))) := by
  have hT : 0 < Nsq * t := by positivity
  have hx0 : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hx; exact (div_pos hΘ hT).ne' hx.symm
  have h := norm_altKer_le hx0
  rw [hx] at h
  refine h.trans ?_
  have hle : Θ / Nsq ≤ Θ / (Nsq * t) := by
    apply div_le_div_of_nonneg_left hΘ.le hT
    nlinarith
  have h1 : Real.exp (-(2 * π * (Θ / (Nsq * t)))) ≤ Real.exp (-(2 * π * Θ / Nsq)) := by
    apply Real.exp_le_exp.2
    have : 2 * π * Θ / Nsq = 2 * π * (Θ / Nsq) := by ring
    rw [this]
    nlinarith [Real.pi_pos]
  have h2 : Real.exp (-(2 * π * Θ / Nsq)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 2 * π * Θ / Nsq := by positivity
    linarith)
  have e : π * Θ / (Nsq * t) = π * (Θ / (Nsq * t)) := by ring
  rw [e]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith)

/-- On the left side `Re x = −½`: `|A(x)| ≤ e^{−π|Im x|}`. -/
lemma n75_p_altKer_left (y : ℝ) :
    ‖altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Real.exp (-(π * |y|)) := by
  rw [altKer_left, norm_div, Complex.norm_I, Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le, show ‖(2 : ℂ)‖ = 2 by simp]
  have h : Real.exp (π * |y|) ≤ 2 * Real.cosh (π * y) := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * y))]
    · rw [abs_of_nonpos h, show π * -y = -(π * y) by ring]
      linarith [Real.exp_pos (π * y)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) h

end MockTheta.N75
