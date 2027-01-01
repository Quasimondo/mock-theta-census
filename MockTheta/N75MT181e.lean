module

public import MockTheta.N75MT181d
import Mathlib.Tactic

/-!
# v178 Theorem 181: pointwise bounds on the sides of the rectangle

* horizontal sides `|Im k| = Θ₀/(N²t)` (`n75_m_G_hor`):
  `|g_r(k)|·e^{−π|Im k|}/(1 − e^{−2π|Im k|}) ≤ (C/t^p)·e^{(W(V)+κ₀)/(N²t)}·e^{c₁v}·e^{−N²t Re k}`;
* far right, `N²t Re k ≥ L(1+V)`, `|Im k| ≤ Θ₀/(N²t)` (`n75_m_G_far`):
  `|g_r(k)| ≤ (C/t^p)·e^{αΘ₀²/(2N²t)}·e^{c₁v}·e^{−N²t Re k}`;
* left side `Re k = −J − ½`, `N²t|Im k| ≤ Θ₀` (`n75_m_G_left`, from Lemma P172 (d)):
  `|g_r(k)|/(2 cosh π Im k) ≤ C·t^J/t^p·e^{c₁v}`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

lemma n75_m_Up_ge (M : ℕ) {t : ℝ} (κ : ℝ) :
    (2 * M : ℝ) ^ 2 * t * κ ≤ n75_m_Up M t κ := le_max_left _ _

/-- The horizontal sides. -/
theorem n75_m_G_hor (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) (J : ℕ) :
    ∃ C c₁ : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ, r < 2 * M → ∀ k : ℂ,
      -(J : ℝ) - 1 / 2 ≤ k.re → (2 * M : ℝ) ^ 2 * t * |k.im| = n75_Θ0 α →
      ‖n75_m_G M ζ α δ b σ t g r k‖ *
          (Real.exp (-(π * |k.im|)) / (1 - Real.exp (-(2 * π * |k.im|)))) ≤
        C / t ^ p * Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
          Real.exp (c₁ * (g * t)) * Real.exp (-((2 * M : ℝ) ^ 2 * t * k.re)) := by
  obtain ⟨C, p, hC, hG⟩ := n75_m_G_le (δ := δ) (b := b) hζ hM hα hσ J
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hΘ0 := n75_m_Θ0_pos hα
  set Kη : ℝ := 1 / (1 - Real.exp (-(2 * π * (n75_Θ0 α / (2 * M : ℝ) ^ 2)))) with hKη
  have hlt : Real.exp (-(2 * π * (n75_Θ0 α / (2 * M : ℝ) ^ 2))) < 1 :=
    Real.exp_lt_one_iff.2 (by have : 0 < n75_Θ0 α / (2 * M : ℝ) ^ 2 := by positivity
                              nlinarith [Real.pi_pos])
  have hKη0 : 0 < Kη := by rw [hKη]; exact one_div_pos.2 (by linarith)
  refine ⟨C * Kη * Real.exp (n75_m_L2 M α δ b),
    |(b : ℝ)| * (2 * M) * (J + 2) + n75_m_L2 M α δ b * (2 * M), p, by positivity,
    fun t ht ht1 g r hr k hk hkim ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hV0 : (0 : ℝ) ≤ 2 * M * (g * t) := by positivity
  have hU0 : 0 ≤ n75_m_Up M t k.re := n75_m_Up_nonneg _ _ _
  have him : |k.im| = n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) := by rw [← hkim]; field_simp
  -- the kernel
  have hker : Real.exp (-(π * |k.im|)) / (1 - Real.exp (-(2 * π * |k.im|))) ≤
      Real.exp (-(π * n75_Θ0 α) / ((2 * M : ℝ) ^ 2 * t)) * Kη := by
    have h1 : Real.exp (-(2 * π * |k.im|)) ≤ Real.exp (-(2 * π * (n75_Θ0 α / (2 * M : ℝ) ^ 2)))
        := by
      apply Real.exp_le_exp.2
      have : n75_Θ0 α / (2 * M : ℝ) ^ 2 ≤ |k.im| := by
        rw [him]
        apply div_le_div_of_nonneg_left hΘ0.le (by positivity)
        nlinarith [show (0 : ℝ) < (2 * M : ℝ) ^ 2 by positivity]
      nlinarith [Real.pi_pos]
    rw [div_eq_mul_one_div, hKη, him, neg_div, mul_div_assoc]
    rw [him] at h1
    gcongr
  have hden : 0 < 1 - Real.exp (-(2 * π * |k.im|)) := by
    have : 0 < |k.im| := by rw [him]; positivity
    have : Real.exp (-(2 * π * |k.im|)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  have hGk := hG t ht ht1 g r hr k hk
  have hhor := n75_m_hor_exp (δ := δ) (b := b) hM hα ht ht1 hV0 hU0
  rw [← Real.exp_add, ← Real.exp_add] at hhor
  have hhor' := Real.exp_le_exp.1 hhor
  have hUk : -n75_m_Up M t k.re ≤ -((2 * M : ℝ) ^ 2 * t * k.re) := by
    have := n75_m_Up_ge M (t := t) k.re; linarith
  have key : n75_m_Ex α b (2 * M * (g * t)) (n75_m_Up M t k.re) ((2 * M : ℝ) ^ 2 * t * |k.im|) /
        ((2 * M : ℝ) ^ 2 * t) + |(δ : ℝ)| * n75_m_Up M t k.re / (2 * (2 * M)) +
        |(b : ℝ)| * (2 * M) * (J + 2) * (g * t) + -(π * n75_Θ0 α) / ((2 * M : ℝ) ^ 2 * t) ≤
      n75_m_L2 M α δ b + (n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) +
        (|(b : ℝ)| * (2 * M) * (J + 2) + n75_m_L2 M α δ b * (2 * M)) * (g * t) +
        -((2 * M : ℝ) ^ 2 * t * k.re) := by
    have hEx : n75_m_Ex α b (2 * M * (g * t)) (n75_m_Up M t k.re) ((2 * M : ℝ) ^ 2 * t * |k.im|) /
        ((2 * M : ℝ) ^ 2 * t) + -(π * n75_Θ0 α) / ((2 * M : ℝ) ^ 2 * t) =
        (n75_m_f α b (2 * M * (g * t)) (n75_m_Up M t k.re) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)
        := by
      rw [hkim]; unfold n75_m_Ex n75_m_f n75_κ0; ring
    linarith
  calc ‖n75_m_G M ζ α δ b σ t g r k‖ *
        (Real.exp (-(π * |k.im|)) / (1 - Real.exp (-(2 * π * |k.im|))))
      ≤ (C / t ^ p * Real.exp (n75_m_Ex α b (2 * M * (g * t)) (n75_m_Up M t k.re)
            ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t) +
          |(δ : ℝ)| * n75_m_Up M t k.re / (2 * (2 * M))) *
          Real.exp (|(b : ℝ)| * (2 * M) * (J + 2) * (g * t))) *
        (Real.exp (-(π * n75_Θ0 α) / ((2 * M : ℝ) ^ 2 * t)) * Kη) :=
        mul_le_mul hGk hker (div_nonneg (Real.exp_pos _).le hden.le) (by positivity)
    _ = C * Kη / t ^ p * Real.exp (n75_m_Ex α b (2 * M * (g * t)) (n75_m_Up M t k.re)
            ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t) +
          |(δ : ℝ)| * n75_m_Up M t k.re / (2 * (2 * M)) +
          |(b : ℝ)| * (2 * M) * (J + 2) * (g * t) + -(π * n75_Θ0 α) / ((2 * M : ℝ) ^ 2 * t)) := by
        simp only [Real.exp_add]; ring
    _ ≤ C * Kη / t ^ p * Real.exp (n75_m_L2 M α δ b +
          (n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) +
          (|(b : ℝ)| * (2 * M) * (J + 2) + n75_m_L2 M α δ b * (2 * M)) * (g * t) +
          -((2 * M : ℝ) ^ 2 * t * k.re)) := by gcongr
    _ = _ := by simp only [Real.exp_add]; ring

/-- Far right. -/
theorem n75_m_G_far (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) :
    ∃ C c₁ : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ, r < 2 * M → ∀ k : ℂ,
      n75_m_L b * (1 + 2 * M * (g * t)) ≤ (2 * M : ℝ) ^ 2 * t * k.re →
      (2 * M : ℝ) ^ 2 * t * |k.im| ≤ n75_Θ0 α →
      ‖n75_m_G M ζ α δ b σ t g r k‖ ≤
        C / t ^ p * Real.exp (α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t)) *
          Real.exp (c₁ * (g * t)) * Real.exp (-((2 * M : ℝ) ^ 2 * t * k.re)) := by
  obtain ⟨C, p, hC, hG⟩ := n75_m_G_le (δ := δ) (b := b) hζ hM hα hσ 0
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  refine ⟨C * Real.exp (n75_m_L2 M α δ b),
    |(b : ℝ)| * (2 * M) * (0 + 2) + n75_m_L2 M α δ b * (2 * M), p, by positivity,
    fun t ht ht1 g r hr k hk hkim ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hV0 : (0 : ℝ) ≤ 2 * M * (g * t) := by positivity
  have hL := n75_m_L_ge b
  have hre : 0 ≤ (2 * M : ℝ) ^ 2 * t * k.re := by
    have : 0 ≤ n75_m_L b * (1 + 2 * M * (g * t)) := by positivity
    linarith
  have hre' : 0 ≤ k.re := by
    by_contra h; push_neg at h
    have : (2 * M : ℝ) ^ 2 * t * k.re < 0 := mul_neg_of_pos_of_neg hN2 h
    linarith
  have hUp : n75_m_Up M t k.re = (2 * M : ℝ) ^ 2 * t * k.re := max_eq_left hre
  have hGk := hG t ht ht1 g r hr k (by push_cast; linarith)
  rw [hUp] at hGk
  have hfar := n75_m_far (δ := δ) (b := b) hM hα ht ht1 hV0 hk
    (n75_R_le hre ((2 * M : ℝ) ^ 2 * t * |k.im|))
  have hΘ : α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) ≤
      α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) := by
    gcongr
  have key : n75_m_Ex α b (2 * M * (g * t)) ((2 * M : ℝ) ^ 2 * t * k.re)
        ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * ((2 * M : ℝ) ^ 2 * t * k.re) / (2 * (2 * M)) +
        |(b : ℝ)| * (2 * M) * ((0 : ℕ) + 2) * (g * t) ≤
      n75_m_L2 M α δ b + α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
        (|(b : ℝ)| * (2 * M) * (0 + 2) + n75_m_L2 M α δ b * (2 * M)) * (g * t) +
        -((2 * M : ℝ) ^ 2 * t * k.re) := by
    have e : n75_m_Ex α b (2 * M * (g * t)) ((2 * M : ℝ) ^ 2 * t * k.re)
        ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t) =
        (-(α * ((2 * M : ℝ) ^ 2 * t * k.re) ^ 2 / 2) -
          b * (2 * M * (g * t)) * ((2 * M : ℝ) ^ 2 * t * k.re) +
          n75_R ((2 * M : ℝ) ^ 2 * t * k.re) ((2 * M : ℝ) ^ 2 * t * |k.im|)) /
          ((2 * M : ℝ) ^ 2 * t) +
        α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) := by
      unfold n75_m_Ex; ring
    rw [e]
    push_cast
    nlinarith
  calc ‖n75_m_G M ζ α δ b σ t g r k‖ ≤ _ := hGk
    _ = C / t ^ p * Real.exp (n75_m_Ex α b (2 * M * (g * t)) ((2 * M : ℝ) ^ 2 * t * k.re)
        ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * ((2 * M : ℝ) ^ 2 * t * k.re) / (2 * (2 * M)) +
        |(b : ℝ)| * (2 * M) * ((0 : ℕ) + 2) * (g * t)) := by
        simp only [Real.exp_add]; ring
    _ ≤ C / t ^ p * Real.exp (n75_m_L2 M α δ b + α * n75_Θ0 α ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
        (|(b : ℝ)| * (2 * M) * (0 + 2) + n75_m_L2 M α δ b * (2 * M)) * (g * t) +
        -((2 * M : ℝ) ^ 2 * t * k.re)) := by gcongr
    _ = _ := by simp only [Real.exp_add]; ring

/-- `(1 + s)^J ≤ J!·(4/π)^J·e^{π/4}·e^{πs/4}` for `s ≥ 0`. -/
lemma n75_m_pow_le_exp (J : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ J ≤ J.factorial * (4 / π) ^ J * Real.exp (π / 4) * Real.exp (π * s / 4) := by
  have h := Real.pow_div_factorial_le_exp (x := π * (1 + s) / 4) (by positivity) J
  have hf : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
  rw [div_le_iff₀ hf] at h
  have e : (1 + s) ^ J = (4 / π) ^ J * (π * (1 + s) / 4) ^ J := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e, mul_comm (J.factorial : ℝ), mul_assoc, ← Real.exp_add,
    show π / 4 + π * s / 4 = π * (1 + s) / 4 by ring]
  have : (0 : ℝ) ≤ (4 / π) ^ J := by positivity
  nlinarith

/-- The left side `Re k = −J − ½` (Lemma P172 (d)). -/
theorem n75_m_G_left (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) :
    ∃ p : ℕ, ∀ J : ℕ, 1 ≤ J → ∃ C c₁ : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ,
      r < 2 * M → ∀ y : ℝ, (2 * M : ℝ) ^ 2 * t * |y| ≤ n75_Θ0 α →
      ‖n75_m_G M ζ α δ b σ t g r ((((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I)‖ *
          (1 / (2 * Real.cosh (π * y))) ≤
        C * t ^ J / t ^ p * Real.exp (c₁ * (g * t)) := by
  obtain ⟨p, hD⟩ := n75_m_P172d hζ hM
  refine ⟨p, fun J hJ ↦ ?_⟩
  obtain ⟨C, hC, hDJ⟩ := hD J hJ
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hΘ0 := n75_m_Θ0_pos hα
  have hΘπ := n75_m_Θ0_le hα
  have hid := n75_m_Θ0_identity hα
  set CJ : ℝ := J.factorial * (4 / π) ^ J * Real.exp (π / 4) with hCJ
  have hCJ0 : 0 < CJ := by
    have : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
    positivity
  refine ⟨C * CJ * Real.exp (|(δ : ℝ)| * (2 * M) * (J + 2) / 2),
    |(b : ℝ)| * (2 * M) * (J + 2), by positivity, fun t ht ht1 g r hr y hy ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  set k : ℂ := (((-(J : ℝ) - 1 / 2 : ℝ)) : ℂ) + y * I with hk
  have hkre : k.re = -(J : ℝ) - 1 / 2 := by simp [hk]
  have hkim : k.im = y := by simp [hk]
  have hGs := n75_m_gauss_le (δ := δ) (b := b) (M := M) hα ht ht1 (le_of_eq hkre.symm) g r hr
    (τ := k.im)
  have hmax : max ((2 * M : ℝ) ^ 2 * t * k.re) 0 = 0 := by
    apply max_eq_right
    rw [hkre]
    have : (0 : ℝ) ≤ J := J.cast_nonneg
    nlinarith
  rw [hmax] at hGs
  have hDk := hDJ t ht ht1 r hr y (by linarith [Real.pi_pos])
  have hcosh : 1 / (2 * Real.cosh (π * y)) ≤ Real.exp (-(π * |y|)) := by
    have h : Real.exp (π * |y|) ≤ 2 * Real.cosh (π * y) := by
      rw [Real.cosh_eq]
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * y))]
      · rw [abs_of_nonpos h, show π * -y = -(π * y) by ring]
        linarith [Real.exp_pos (π * y)]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) h
  have hpow := n75_m_pow_le_exp J (abs_nonneg y)
  set Θ : ℝ := (2 * M : ℝ) ^ 2 * t * |y| with hΘd
  have hΘ0' : 0 ≤ Θ := by positivity
  have hy' : |y| = Θ / ((2 * M : ℝ) ^ 2 * t) := by rw [hΘd]; field_simp
  -- the exponent
  have hA : -(t * ((α * ((2 * M * k.re + r) ^ 2 - (2 * M * k.im) ^ 2) + δ * (2 * M * k.re + r)) /
        2 + b * g * (2 * M * k.re + r))) ≤ α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * (2 * M) * (J + 2) / 2 + |(b : ℝ)| * (2 * M) * (J + 2) * (g * t) := by
    have e : (-(α * (0 : ℝ) ^ 2 / 2) - b * (2 * M * (g * t)) * 0 +
        α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * 0 / (2 * (2 * M)) = α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) := by
      rw [hkim, ← hΘd]; ring
    linarith
  have hE : α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
      (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) + -(π * |y|) + π * |y| / 4 ≤ 0 := by
    have e : α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
        (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) + -(π * |y|) + π * |y| / 4 =
        ((((α : ℝ) / 2 - 1 / 4) * Θ * Θ) - π / 4 * Θ) / ((2 * M : ℝ) ^ 2 * t) := by
      rw [hy']; field_simp; ring
    rw [e]
    apply div_nonpos_of_nonpos_of_nonneg _ hN2.le
    have h1 : ((α : ℝ) / 2 - 1 / 4) * Θ ≤ π / 4 := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_left hy (by linarith)
    have h2 : ((α : ℝ) / 2 - 1 / 4) * Θ * Θ ≤ π / 4 * Θ := mul_le_mul_of_nonneg_right h1 hΘ0'
    linarith
  have hnG : ‖n75_m_G M ζ α δ b σ t g r k‖ = Real.exp (-(t * ((α * ((2 * M * k.re + r) ^ 2 -
      (2 * M * k.im) ^ 2) + δ * (2 * M * k.re + r)) / 2 + b * g * (2 * M * k.re + r)))) *
      ‖n75_m_D M ζ t r k‖ := by
    unfold n75_m_G
    rw [norm_mul, norm_mul, norm_mul, norm_pow, n75_m_norm_sigma hσ, one_pow, one_mul,
      norm_zpow, hζ1, one_zpow, one_mul, n75_m_norm_cexp_Phi]
  rw [hnG]
  calc Real.exp _ * ‖n75_m_D M ζ t r k‖ * (1 / (2 * Real.cosh (π * y)))
      ≤ Real.exp (α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
          |(δ : ℝ)| * (2 * M) * (J + 2) / 2 + |(b : ℝ)| * (2 * M) * (J + 2) * (g * t)) *
        (C * t ^ J / t ^ p * (CJ * Real.exp (π * |y| / 4)) *
          Real.exp ((π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t))) *
        Real.exp (-(π * |y|)) := by
        gcongr
        · exact hDk.trans (by gcongr)
    _ = C * CJ * Real.exp (|(δ : ℝ)| * (2 * M) * (J + 2) / 2) * t ^ J / t ^ p *
          Real.exp (|(b : ℝ)| * (2 * M) * (J + 2) * (g * t)) *
        Real.exp (α * Θ ^ 2 / 2 / ((2 * M : ℝ) ^ 2 * t) +
          (π * Θ / 2 - Θ ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) + -(π * |y|) + π * |y| / 4) := by
        simp only [Real.exp_add]; ring
    _ ≤ C * CJ * Real.exp (|(δ : ℝ)| * (2 * M) * (J + 2) / 2) * t ^ J / t ^ p *
          Real.exp (|(b : ℝ)| * (2 * M) * (J + 2) * (g * t)) * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2 hE
    _ = _ := by ring

end MockTheta.N75
