module

public import MockTheta.N75PD
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the parts H × L, L × H, L × L and the crude bound

Continuation of `N75PD.lean`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_p_left_sub (J : ℕ) (y : ℝ) :
    (((-1 / 2 : ℝ) : ℂ) + y * I) - J = (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I := by
  push_cast; ring

/-- **H × L.** -/
theorem n75_p_HL (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα : 1 ≤ α)
    (hγ : 1 ≤ γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {S : ℝ}
    (hΨ : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ S)
    (hW : ∀ U : ℝ, 0 ≤ U → -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α ≤ S)
    (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ, r < 2 * M → r' < 2 * M →
      ∀ x : ℂ, ∀ y : ℝ, -1 / 2 ≤ x.re → |x.im| = n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) →
      (2 * M : ℝ) ^ 2 * t * |y| ≤ n75_Θ0 γ →
      ‖altKer x‖ * ‖altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ *
        ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) ((((-1 / 2 : ℝ) : ℂ) + y * I) - J)‖ ≤
        C / t ^ p * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) * n75_p_w M J t x := by
  obtain ⟨C, p, hC, hG⟩ := n75_p_master_left (δ := δ) (ε := ε) hζ hM b hα hγ hσ hσ' J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ₁ := n75_m_Θ0_pos hα
  have hΘ₂ := n75_m_Θ0_pos hγ
  have hΘ₂π := n75_m_Θ0_le hγ
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  set Nsq : ℝ := (2 * M : ℝ) ^ 2 with hNsq
  have hN : 0 < Nsq := by positivity
  set Ka₁ := 1 / (1 - Real.exp (-(2 * π * n75_Θ0 α / Nsq)))
  have hKa₁ : 0 < Ka₁ := by
    have : Real.exp (-(2 * π * n75_Θ0 α / Nsq)) < 1 :=
      Real.exp_lt_one_iff.2 (by have : 0 < 2 * π * n75_Θ0 α / Nsq := by positivity
                                linarith)
    exact div_pos one_pos (by linarith)
  set c : ℝ := |(δ : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)
  set ψ : ℝ → ℝ := fun x ↦ ((γ : ℝ) / 2 - 1 / 4) * x ^ 2 + (|(b : ℝ)| * n75_Θ0 α - π / 2) * x
    with hψ
  set m : ℝ := max 0 (ψ (n75_Θ0 γ)) with hm
  set C0 : ℝ := π ^ 2 / 3 + n75_κ0 α + m with hC0
  set C' : ℝ := (C0 - S) / Nsq + (|c| + 1) ^ 2 * Nsq / (4 * (1 / 2)) with hC'
  set B : ℝ := (1 + n75_Θ0 γ / Nsq) ^ J
  refine ⟨C * Ka₁ * B * Real.exp C', p, by positivity, fun t ht ht1 r r' hr hr' x y hx hxi hy
    ↦ ?_⟩
  have hT : 0 < Nsq * t := by positivity
  have hTN : Nsq * t ≤ Nsq := by nlinarith
  have hA1 := n75_p_altKer_hor hN hΘ₁ ht ht1 hxi
  have hA2 := n75_p_altKer_left y
  have hk : -(J : ℝ) - 1 / 2 ≤ (x - J).re := by simp; linarith
  rw [n75_p_left_sub]
  have h1 := hG t ht ht1 r r' hr hr' (x - J) hk y (by linarith [Real.pi_pos])
  rw [n75_p_Up_sub] at h1
  have hxim : (x - (J : ℂ)).im = x.im := by simp
  rw [hxim, hxi] at h1
  have eΘ₁ : Nsq * t * (n75_Θ0 α / (Nsq * t)) = n75_Θ0 α := by field_simp
  rw [eΘ₁] at h1
  set U := max (Nsq * t * (x.re - J)) 0
  set Θ' := Nsq * t * |y| with hΘ'
  have hU : 0 ≤ U := le_max_right _ _
  have hΘ'0 : 0 ≤ Θ' := by positivity
  -- the exponent
  have hψle : ψ Θ' ≤ m := by
    rw [hψ, hm]
    exact n75_p_convex_le (by linarith) hΘ'0 hy
  set X := -(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α + m with hX
  have hX1 : X ≤ S := by
    rcases le_total (ψ (n75_Θ0 γ)) 0 with h | h
    · have : m = 0 := max_eq_left h
      rw [hX, this, add_zero]; exact hW U hU
    · have : m = ψ (n75_Θ0 γ) := max_eq_right h
      have h2 := hΨ U 0 hU le_rfl
      have hR0 := n75_R_zero hΘ₂.le (by linarith [Real.pi_pos])
      unfold n75_p_Psi n75_p_kHH at h2
      rw [hR0] at h2
      rw [hX, this, hψ]
      unfold n75_κ0
      simp only at h2 ⊢
      convert h2 using 1
      ring
  have hX2 : X ≤ C0 - 1 / 2 * U ^ 2 := by
    have := n75_R_le hU (n75_Θ0 α)
    have : (α : ℝ) * U ^ 2 / 2 ≥ 1 / 2 * U ^ 2 := by nlinarith [sq_nonneg U]
    rw [hX, hC0]; linarith
  have hab := n75_p_absorb (c := c) hX1 hX2 (by norm_num) hT hTN
  have hexp : (-(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + α * n75_Θ0 α ^ 2 / 2 +
      |(b : ℝ)| * n75_Θ0 α * Θ' + γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4) / (Nsq * t) +
      c * U + (-(π * n75_Θ0 α / (Nsq * t))) + (-(π * |y|)) =
      (-(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α + ψ Θ') / (Nsq * t) + c * U := by
    rw [hψ]; unfold n75_κ0
    have : π * |y| = π * Θ' / (Nsq * t) := by rw [hΘ']; field_simp
    rw [this]; simp only; ring
  have hpow : t ^ J * (1 + |y|) ^ J ≤ B := by
    have : |y| ≤ n75_Θ0 γ / Nsq / t := by
      rw [div_div, le_div_iff₀ hT]
      have e : |y| * (Nsq * t) = Θ' := by rw [hΘ']; ring
      rw [e]; exact hy
    have h3 : t * (1 + |y|) ≤ 1 + n75_Θ0 γ / Nsq := by
      calc t * (1 + |y|) = t + t * |y| := by ring
        _ ≤ 1 + t * (n75_Θ0 γ / Nsq / t) := by gcongr
        _ = 1 + n75_Θ0 γ / Nsq := by field_simp
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 J
  have hw : n75_p_w M J t x = Real.exp (-U) := rfl
  rw [hw]
  calc ‖altKer x‖ * ‖altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ *
        ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I)‖
      ≤ (Real.exp (-(π * n75_Θ0 α / (Nsq * t))) * Ka₁) * Real.exp (-(π * |y|)) *
        (C / t ^ p * B * Real.exp ((-(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) +
          α * n75_Θ0 α ^ 2 / 2 + |(b : ℝ)| * n75_Θ0 α * Θ' + γ * Θ' ^ 2 / 2 + π * Θ' / 2 -
          Θ' ^ 2 / 4) / (Nsq * t) + c * U)) := by
        gcongr
        · exact hA1.trans (le_of_eq (by rw [div_eq_mul_one_div]))
        · refine h1.trans ?_
          gcongr
    _ = C * Ka₁ * B / t ^ p *
        Real.exp ((-(α * U ^ 2 / 2) + n75_R U (n75_Θ0 α) + n75_κ0 α + ψ Θ') / (Nsq * t) +
          c * U) := by
        rw [← hexp]; simp only [Real.exp_add]; ring
    _ ≤ C * Ka₁ * B / t ^ p * Real.exp (X / (Nsq * t) + c * U) := by
        gcongr
        rw [hX]; linarith
    _ ≤ C * Ka₁ * B / t ^ p * Real.exp (S / (Nsq * t) + C' - U) := by
        gcongr
    _ = _ := by
        rw [sub_eq_add_neg]; simp only [Real.exp_add]; ring

/-- **L × H**, from H × L with the roles of the variables exchanged. -/
theorem n75_p_LH (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα : 1 ≤ α)
    (hγ : 1 ≤ γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {S : ℝ}
    (hΨ : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ S)
    (hW : ∀ U : ℝ, 0 ≤ U → -(γ * U ^ 2 / 2) + n75_R U (n75_Θ0 γ) + n75_κ0 γ ≤ S)
    (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ, r < 2 * M → r' < 2 * M →
      ∀ x : ℝ, ∀ y : ℂ, -1 / 2 ≤ y.re → |y.im| = n75_Θ0 γ / ((2 * M : ℝ) ^ 2 * t) →
      (2 * M : ℝ) ^ 2 * t * |x| ≤ n75_Θ0 α →
      ‖altKer (((-1 / 2 : ℝ) : ℂ) + x * I)‖ * ‖altKer y‖ *
        ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' ((((-1 / 2 : ℝ) : ℂ) + x * I) - J) (y - J)‖ ≤
        C / t ^ p * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) * n75_p_w M J t y := by
  have hΨ' : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi γ b α U U' + n75_p_kHH γ b α ≤ S := by
    intro U U' hU hU'
    rw [n75_p_Psi_swap, n75_p_kHH_swap]; exact hΨ U' U hU' hU
  obtain ⟨C, p, hC, h⟩ := n75_p_HL (δ := ε) (ε := δ) hζ hM hγ hα hσ' hσ hΨ' hW J hJ
  refine ⟨C, p, hC, fun t ht ht1 r r' hr hr' x y hy hyi hx ↦ ?_⟩
  rw [n75_p_G_swap]
  have := h t ht ht1 r' r hr' hr y x hy hyi hx
  linarith [mul_comm ‖altKer (((-1 / 2 : ℝ) : ℂ) + x * I)‖ ‖altKer y‖]

/-- **L × L.** -/
theorem n75_p_LL (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα : 1 ≤ α)
    (hγ : 1 ≤ γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {S : ℝ} (hS : S < 0)
    (hΨ : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ S) :
    ∃ p : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ,
      r < 2 * M → r' < 2 * M → ∀ x y : ℝ, (2 * M : ℝ) ^ 2 * t * |x| ≤ n75_Θ0 α →
      (2 * M : ℝ) ^ 2 * t * |y| ≤ n75_Θ0 γ →
      ‖altKer (((-1 / 2 : ℝ) : ℂ) + x * I)‖ * ‖altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ *
        ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' ((((-1 / 2 : ℝ) : ℂ) + x * I) - J)
          ((((-1 / 2 : ℝ) : ℂ) + y * I) - J)‖ ≤ C * (t ^ J * t ^ J) / t ^ p := by
  obtain ⟨p, hG⟩ := n75_p_master_LL (δ := δ) (ε := ε) hζ hM b hα hγ hσ hσ'
  refine ⟨p, fun J hJ ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hG J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ₁ := n75_m_Θ0_pos hα
  have hΘ₂ := n75_m_Θ0_pos hγ
  have hΘ₁π := n75_m_Θ0_le hα
  have hΘ₂π := n75_m_Θ0_le hγ
  have hid₁ := n75_m_Θ0_identity hα
  have hid₂ := n75_m_Θ0_identity hγ
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  set c₀ : ℝ := min (min (π * n75_Θ0 α / 4) (π * n75_Θ0 γ / 4)) (-S) with hc₀
  have hc₀ : 0 < c₀ := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  set c : ℝ := c₀ / (n75_Θ0 α + n75_Θ0 γ) with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := J.factorial / c ^ J * Real.exp c
  have hK : 0 < K := by
    have : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
    positivity
  refine ⟨C * (K * K), by positivity, fun t ht ht1 r r' hr hr' x y hx hy ↦ ?_⟩
  set Nsq : ℝ := (2 * M : ℝ) ^ 2 with hNsq
  have hN : 0 < Nsq := by positivity
  have hT : 0 < Nsq * t := by positivity
  rw [n75_p_left_sub, n75_p_left_sub]
  have h1 := h t ht ht1 r r' hr hr' x y (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hA1 := n75_p_altKer_left x
  have hA2 := n75_p_altKer_left y
  set Θ := Nsq * t * |x| with hΘ
  set Θ' := Nsq * t * |y| with hΘ'
  have hΘ0 : 0 ≤ Θ := by positivity
  have hΘ0' : 0 ≤ Θ' := by positivity
  -- `χ ≤ −c(Θ + Θ′)·…`
  have hray := n75_p_ray (A₁ := (α : ℝ) / 2 - 1 / 4) (A₂ := (γ : ℝ) / 2 - 1 / 4)
    (β := |(b : ℝ)|) (L := π / 2) (by linarith) (by linarith) (abs_nonneg _) hΘ₁ hΘ₂ hc₀.le
    (c₀ := c₀) (x := Θ) (y := Θ') ?_ ?_ ?_ hΘ0 hx hΘ0' hy
  rotate_left
  · have : c₀ ≤ π * n75_Θ0 α / 4 := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith
  · have : c₀ ≤ π * n75_Θ0 γ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    nlinarith
  · have : c₀ ≤ -S := min_le_right _ _
    have h2 := hΨ 0 0 le_rfl le_rfl
    unfold n75_p_Psi n75_p_kHH at h2
    rw [n75_R_zero hΘ₁.le (by linarith [Real.pi_pos]),
      n75_R_zero hΘ₂.le (by linarith [Real.pi_pos])] at h2
    nlinarith
  have hexp : (α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4 + |(b : ℝ)| * Θ * Θ' +
      (γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4)) / (Nsq * t) + -(π * |x|) + -(π * |y|) ≤
      -(c * |x|) + -(c * |y|) := by
    have e1 : π * |x| = π * Θ / (Nsq * t) := by rw [hΘ]; field_simp
    have e2 : π * |y| = π * Θ' / (Nsq * t) := by rw [hΘ']; field_simp
    have e3 : c * |x| + c * |y| = c₀ * (Θ + Θ') / (n75_Θ0 α + n75_Θ0 γ) / (Nsq * t) := by
      rw [hc, hΘ, hΘ']; field_simp
    rw [e1, e2]
    have e4 : (α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4 + |(b : ℝ)| * Θ * Θ' +
        (γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4)) / (Nsq * t) + -(π * Θ / (Nsq * t)) +
        -(π * Θ' / (Nsq * t)) = (((α : ℝ) / 2 - 1 / 4) * Θ ^ 2 + ((γ : ℝ) / 2 - 1 / 4) * Θ' ^ 2 +
        |(b : ℝ)| * Θ * Θ' - π / 2 * (Θ + Θ')) / (Nsq * t) := by ring
    rw [e4]
    have : -(c * |x|) + -(c * |y|) = -(c₀ * (Θ + Θ') / (n75_Θ0 α + n75_Θ0 γ)) / (Nsq * t) := by
      rw [← neg_add, e3]; ring
    rw [this]
    exact div_le_div_of_nonneg_right hray hT.le
  have hp1 := n75_p_pow_le_exp J hc0 (abs_nonneg x)
  have hp2 := n75_p_pow_le_exp J hc0 (abs_nonneg y)
  calc ‖altKer (((-1 / 2 : ℝ) : ℂ) + x * I)‖ * ‖altKer (((-1 / 2 : ℝ) : ℂ) + y * I)‖ *
        ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + x * I)
          ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I)‖
      ≤ Real.exp (-(π * |x|)) * Real.exp (-(π * |y|)) *
        (C * (t ^ J * t ^ J) / t ^ p * ((1 + |x|) ^ J * (1 + |y|) ^ J) *
        Real.exp ((α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4 + |(b : ℝ)| * Θ * Θ' +
          (γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4)) / (Nsq * t))) := by
        gcongr
    _ = C * (t ^ J * t ^ J) / t ^ p * ((1 + |x|) ^ J * (1 + |y|) ^ J) *
        Real.exp ((α * Θ ^ 2 / 2 + π * Θ / 2 - Θ ^ 2 / 4 + |(b : ℝ)| * Θ * Θ' +
          (γ * Θ' ^ 2 / 2 + π * Θ' / 2 - Θ' ^ 2 / 4)) / (Nsq * t) + -(π * |x|) + -(π * |y|)) := by
        simp only [Real.exp_add]; ring
    _ ≤ C * (t ^ J * t ^ J) / t ^ p *
        ((J.factorial / c ^ J * Real.exp (c * (1 + |x|))) *
          (J.factorial / c ^ J * Real.exp (c * (1 + |y|)))) *
        Real.exp (-(c * |x|) + -(c * |y|)) := by
        gcongr
    _ = C * (K * K) * (t ^ J * t ^ J) / t ^ p := by
        simp only [Real.exp_add, mul_add, mul_one]
        have e1 : Real.exp (c * |x|) * Real.exp (-(c * |x|)) = 1 := by
          rw [← Real.exp_add]; simp
        have e2 : Real.exp (c * |y|) * Real.exp (-(c * |y|)) = 1 := by
          rw [← Real.exp_add]; simp
        calc _ = C * (t ^ J * t ^ J) / t ^ p * (J.factorial / c ^ J * Real.exp c) *
              (J.factorial / c ^ J * Real.exp c) *
              (Real.exp (c * |x|) * Real.exp (-(c * |x|))) *
              (Real.exp (c * |y|) * Real.exp (-(c * |y|))) := by ring
          _ = _ := by rw [e1, e2]; ring

/-- **The crude bound** for fixed `t`: `|G(k − J, l − J)| ≤ C_t·w(k)²w(l)²` on the half strips. -/
theorem n75_p_crude (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα : 1 ≤ α)
    (hγ : 1 ≤ γ) (hb : b ^ 2 < α * γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) (J : ℕ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r r' : ℕ, r < 2 * M → r' < 2 * M →
      ∀ x y : ℂ, -1 / 2 ≤ x.re → -1 / 2 ≤ y.re →
      |x.im| ≤ n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) → |y.im| ≤ n75_Θ0 γ / ((2 * M : ℝ) ^ 2 * t) →
      ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)‖ ≤
        C * (n75_p_w M J t x ^ 2 * n75_p_w M J t y ^ 2) := by
  obtain ⟨C, p, hC, hG⟩ := n75_p_master (δ := δ) (ε := ε) hζ hM b hα hγ hσ hσ' J
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hα0 : 0 < α := by omega
  have hγ0 : 0 < γ := by omega
  have hΘ₁ := n75_m_Θ0_pos hα
  have hΘ₂ := n75_m_Θ0_pos hγ
  set Nsq : ℝ := (2 * M : ℝ) ^ 2 with hNsq
  have hN : 0 < Nsq := by positivity
  have hT : 0 < Nsq * t := by positivity
  have hTN : Nsq * t ≤ Nsq := by nlinarith
  set c : ℝ := |(δ : ℝ)| / (2 * (2 * M)) + |(ε : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)
  set lam : ℝ := 1 / (4 * (α + γ)) with hlamd
  have hlam : 0 < lam := by
    have : (0 : ℝ) < α := by exact_mod_cast hα0
    have : (0 : ℝ) < γ := by exact_mod_cast hγ0
    positivity
  set K0 : ℝ := 2 * (π ^ 2 / 3) + α * n75_Θ0 α ^ 2 / 2 + |(b : ℝ)| * n75_Θ0 α * n75_Θ0 γ +
    γ * n75_Θ0 γ ^ 2 / 2 with hK0
  set C' : ℝ := (K0 - K0) / Nsq + (|c + 1| + 1) ^ 2 * Nsq / (4 * lam)
  refine ⟨C / t ^ p * Real.exp (K0 / (Nsq * t) + C'), by positivity,
    fun r r' hr hr' x y hx hy hxi hyi ↦ ?_⟩
  have hk : -(J : ℝ) - 1 / 2 ≤ (x - J).re := by simp; linarith
  have hl : -(J : ℝ) - 1 / 2 ≤ (y - J).re := by simp; linarith
  have h1 := hG t ht ht1 r r' hr hr' (x - J) (y - J) hk hl
  rw [n75_p_Up_sub, n75_p_Up_sub] at h1
  have hxim : (x - (J : ℂ)).im = x.im := by simp
  have hyim : (y - (J : ℂ)).im = y.im := by simp
  rw [hxim, hyim] at h1
  set U := max (Nsq * t * (x.re - J)) 0
  set U' := max (Nsq * t * (y.re - J)) 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' : 0 ≤ U' := le_max_right _ _
  set Θ := Nsq * t * |x.im| with hΘ
  set Θ' := Nsq * t * |y.im| with hΘ'
  have hΘ0 : 0 ≤ Θ := by positivity
  have hΘ0' : 0 ≤ Θ' := by positivity
  have hΘ1 : Θ ≤ n75_Θ0 α := by
    rw [hΘ]; rw [le_div_iff₀ hT] at hxi; linarith [mul_comm (Nsq * t) |x.im|]
  have hΘ2 : Θ' ≤ n75_Θ0 γ := by
    rw [hΘ']; rw [le_div_iff₀ hT] at hyi; linarith [mul_comm (Nsq * t) |y.im|]
  set X := -(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 + n75_R U Θ + n75_R U' Θ' +
    α * Θ ^ 2 / 2 + |(b : ℝ)| * Θ * Θ' + γ * Θ' ^ 2 / 2 with hX
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα0.le
  have hγ' : (0 : ℝ) ≤ γ := by exact_mod_cast hγ0.le
  have hq := n75_p_Psi_quad hα0 hγ0 hb hU hU' Θ Θ'
  rw [← hlamd] at hq
  have hb1 : |(b : ℝ)| * Θ * Θ' ≤ |(b : ℝ)| * n75_Θ0 α * n75_Θ0 γ := by
    have := mul_le_mul hΘ1 hΘ2 hΘ0' hΘ₁.le
    linarith [mul_le_mul_of_nonneg_left this (abs_nonneg (b : ℝ))]
  have hX2 : X ≤ K0 - lam * (U + U') ^ 2 := by
    have h3 : (α : ℝ) * Θ ^ 2 / 2 ≤ α * n75_Θ0 α ^ 2 / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΘ0 hΘ1 2) hα') (by norm_num)
    have h4 : (γ : ℝ) * Θ' ^ 2 / 2 ≤ γ * n75_Θ0 γ ^ 2 / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΘ0' hΘ2 2) hγ') (by norm_num)
    rw [hX, hK0]; linarith
  have hX1 : X ≤ K0 := by
    have : 0 ≤ lam * (U + U') ^ 2 := by positivity
    linarith
  have hab := n75_p_absorb (c := c + 1) hX1 hX2 hlam hT hTN
  have hw : n75_p_w M J t x ^ 2 * n75_p_w M J t y ^ 2 = Real.exp (-(2 * (U + U'))) := by
    unfold n75_p_w; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
    push_cast; ring
  rw [hw]
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

end MockTheta.N75
