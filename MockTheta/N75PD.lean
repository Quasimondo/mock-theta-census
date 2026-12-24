module

public import MockTheta.N75PC
import Mathlib.Tactic

/-!
# v179 Theorem 183 (b): the four kinds of parts of the contour integral

With `T = N²t`, `Θ₁ = π/(2α − 1)`, `Θ₂ = π/(2γ − 1)`, the contours of `k` and `l` consist of the
horizontal sides `|Im k| = Θ₁/T` (H), the left side `Re k = −½` (L) and the right side (R); the
arguments of `G` are `k − J`, `l − J`. With the weight `w(x) = e^{−max(T(Re x − J), 0)}` and
`S ≥ S°` negative:

* H × H: `|A(k)A(l)G| ≤ (C/t^p)·e^{S/T}·w(k)w(l)` (`Ψ ≤ S_HH`);
* H × L and L × H: `(C/t^p)·e^{S/T}·w(k)` (the convex function `ψ`, `W(α) + ψ(Θ₂) ≤ S_HH`);
* L × L: `C·t^{2J}/t^p` (`χ ≤ −c(Θ + Θ′)` along rays);
* everywhere on the sides, for fixed `t`: `|G| ≤ C_t·w(k)²w(l)²`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- The weight `w(x) = e^{−max(N²t(Re x − J), 0)}`. -/
def n75_p_w (M J : ℕ) (t : ℝ) (x : ℂ) : ℝ :=
  Real.exp (-max ((2 * M : ℝ) ^ 2 * t * (x.re - J)) 0)

lemma n75_p_w_le_one (M J : ℕ) (t : ℝ) (x : ℂ) : n75_p_w M J t x ≤ 1 :=
  Real.exp_le_one_iff.2 (by simp)

lemma n75_p_w_pos (M J : ℕ) (t : ℝ) (x : ℂ) : 0 < n75_p_w M J t x := Real.exp_pos _

lemma n75_p_Up_sub (M J : ℕ) (t : ℝ) (x : ℂ) :
    n75_m_Up M t (x - J).re = max ((2 * M : ℝ) ^ 2 * t * (x.re - J)) 0 := by
  unfold n75_m_Up; simp

lemma n75_p_Psi_swap (α b γ : ℤ) (U U' : ℝ) : n75_p_Psi γ b α U' U = n75_p_Psi α b γ U U' := by
  unfold n75_p_Psi; ring

lemma n75_p_kHH_swap (α b γ : ℤ) : n75_p_kHH γ b α = n75_p_kHH α b γ := by
  unfold n75_p_kHH; ring

/-- `(1 + s)^J ≤ J!/c^J·e^{c(1+s)}`. -/
lemma n75_p_pow_le_exp (J : ℕ) {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    (1 + s) ^ J ≤ J.factorial / c ^ J * Real.exp (c * (1 + s)) := by
  have h := Real.pow_div_factorial_le_exp (x := c * (1 + s)) (by positivity) J
  have hf : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- The quadratic bound for `Ψ`: `Ψ(U, U′) ≤ 2π²/3 − (U + U′)²/(4(α + γ))`. -/
lemma n75_p_Psi_quad {α b γ : ℤ} (hα : 0 < α) (hγ : 0 < γ) (hb : b ^ 2 < α * γ) {U U' : ℝ}
    (hU : 0 ≤ U) (hU' : 0 ≤ U') (Θ Θ' : ℝ) :
    -(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 + n75_R U Θ + n75_R U' Θ' ≤
      2 * (π ^ 2 / 3) - 1 / (4 * (α + γ)) * (U + U') ^ 2 := by
  have h1 := n75_R_le hU Θ
  have h2 := n75_R_le hU' Θ'
  have h3 := n75_p_pd hα hγ hb U U'
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hc : (0 : ℝ) < γ := by exact_mod_cast hγ
  have h4 : 1 / (4 * (α + γ)) * (U + U') ^ 2 ≤ (U ^ 2 + U' ^ 2) / (2 * (α + γ)) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (U - U')]
  linarith

/-- **H × H.** -/
theorem n75_p_HH (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b γ ε : ℤ} (hα : 1 ≤ α)
    (hγ : 1 ≤ γ) (hb : b ^ 2 < α * γ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1) {S : ℝ}
    (hΨ : ∀ U U' : ℝ, 0 ≤ U → 0 ≤ U' → n75_p_Psi α b γ U U' + n75_p_kHH α b γ ≤ S) (J : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r r' : ℕ, r < 2 * M → r' < 2 * M →
      ∀ x y : ℂ, -1 / 2 ≤ x.re → -1 / 2 ≤ y.re →
      |x.im| = n75_Θ0 α / ((2 * M : ℝ) ^ 2 * t) → |y.im| = n75_Θ0 γ / ((2 * M : ℝ) ^ 2 * t) →
      ‖altKer x‖ * ‖altKer y‖ * ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)‖ ≤
        C / t ^ p * Real.exp (S / ((2 * M : ℝ) ^ 2 * t)) * (n75_p_w M J t x * n75_p_w M J t y) := by
  obtain ⟨C, p, hC, hG⟩ := n75_p_master (δ := δ) (ε := ε) hζ hM b hα hγ hσ hσ' J
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hα0 : 0 < α := by omega
  have hγ0 : 0 < γ := by omega
  have hΘ₁ := n75_m_Θ0_pos hα
  have hΘ₂ := n75_m_Θ0_pos hγ
  set Nsq : ℝ := (2 * M : ℝ) ^ 2 with hNsq
  have hN : 0 < Nsq := by positivity
  set Ka₁ := 1 / (1 - Real.exp (-(2 * π * n75_Θ0 α / Nsq)))
  set Ka₂ := 1 / (1 - Real.exp (-(2 * π * n75_Θ0 γ / Nsq)))
  have hKa₁ : 0 < Ka₁ := by
    have : Real.exp (-(2 * π * n75_Θ0 α / Nsq)) < 1 :=
      Real.exp_lt_one_iff.2 (by have : 0 < 2 * π * n75_Θ0 α / Nsq := by positivity
                                linarith)
    exact div_pos one_pos (by linarith)
  have hKa₂ : 0 < Ka₂ := by
    have : Real.exp (-(2 * π * n75_Θ0 γ / Nsq)) < 1 :=
      Real.exp_lt_one_iff.2 (by have : 0 < 2 * π * n75_Θ0 γ / Nsq := by positivity
                                linarith)
    exact div_pos one_pos (by linarith)
  set c : ℝ := |(δ : ℝ)| / (2 * (2 * M)) + |(ε : ℝ)| / (2 * (2 * M)) + |(b : ℝ)| * (J + 2)
  set lam : ℝ := 1 / (4 * (α + γ)) with hlamd
  have hlam : 0 < lam := by
    have : (0 : ℝ) < α := by exact_mod_cast hα0
    have : (0 : ℝ) < γ := by exact_mod_cast hγ0
    positivity
  set C0 : ℝ := 2 * (π ^ 2 / 3) + n75_p_kHH α b γ with hC0
  set C' : ℝ := (C0 - S) / Nsq + (|c| + 1) ^ 2 * Nsq / (4 * lam)
  refine ⟨C * Ka₁ * Ka₂ * Real.exp C', p, by positivity, fun t ht ht1 r r' hr hr' x y hx hy hxi hyi
    ↦ ?_⟩
  have hT : 0 < Nsq * t := by positivity
  have hTN : Nsq * t ≤ Nsq := by nlinarith
  have hA1 := n75_p_altKer_hor hN hΘ₁ ht ht1 hxi
  have hA2 := n75_p_altKer_hor hN hΘ₂ ht ht1 hyi
  have hk : -(J : ℝ) - 1 / 2 ≤ (x - J).re := by simp; linarith
  have hl : -(J : ℝ) - 1 / 2 ≤ (y - J).re := by simp; linarith
  have h1 := hG t ht ht1 r r' hr hr' (x - J) (y - J) hk hl
  rw [n75_p_Up_sub, n75_p_Up_sub] at h1
  have hxim : (x - (J : ℂ)).im = x.im := by simp
  have hyim : (y - (J : ℂ)).im = y.im := by simp
  rw [hxim, hyim, hxi, hyi] at h1
  have eΘ₁ : Nsq * t * (n75_Θ0 α / (Nsq * t)) = n75_Θ0 α := by field_simp
  have eΘ₂ : Nsq * t * (n75_Θ0 γ / (Nsq * t)) = n75_Θ0 γ := by field_simp
  rw [eΘ₁, eΘ₂] at h1
  set U := max (Nsq * t * (x.re - J)) 0
  set U' := max (Nsq * t * (y.re - J)) 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' : 0 ≤ U' := le_max_right _ _
  -- the exponent
  set X := n75_p_Psi α b γ U U' + n75_p_kHH α b γ with hX
  have hX1 : X ≤ S := hΨ U U' hU hU'
  have hX2 : X ≤ C0 - lam * (U + U') ^ 2 := by
    have := n75_p_Psi_quad hα0 hγ0 hb hU hU' (n75_Θ0 α) (n75_Θ0 γ)
    rw [← hlamd] at this
    rw [hX, hC0]; unfold n75_p_Psi; linarith
  have hab := n75_p_absorb (c := c) hX1 hX2 hlam hT hTN
  have hexp : (-(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 + n75_R U (n75_Θ0 α) +
      n75_R U' (n75_Θ0 γ) + α * n75_Θ0 α ^ 2 / 2 + |(b : ℝ)| * n75_Θ0 α * n75_Θ0 γ +
      γ * n75_Θ0 γ ^ 2 / 2) / (Nsq * t) + c * (U + U') +
      (-(π * n75_Θ0 α / (Nsq * t))) + (-(π * n75_Θ0 γ / (Nsq * t))) = X / (Nsq * t) + c * (U + U')
      := by
    rw [hX]; unfold n75_p_Psi n75_p_kHH; ring
  have hw : n75_p_w M J t x * n75_p_w M J t y = Real.exp (-(U + U')) := by
    unfold n75_p_w; rw [← Real.exp_add]; congr 1; ring
  rw [hw]
  calc ‖altKer x‖ * ‖altKer y‖ * ‖n75_p_G M ζ α δ b γ ε σ σ' t r r' (x - J) (y - J)‖
      ≤ (Real.exp (-(π * n75_Θ0 α / (Nsq * t))) * Ka₁) *
        (Real.exp (-(π * n75_Θ0 γ / (Nsq * t))) * Ka₂) *
        (C / t ^ p * Real.exp ((-(α * U ^ 2 / 2) - b * U * U' - γ * U' ^ 2 / 2 +
          n75_R U (n75_Θ0 α) + n75_R U' (n75_Θ0 γ) + α * n75_Θ0 α ^ 2 / 2 +
          |(b : ℝ)| * n75_Θ0 α * n75_Θ0 γ + γ * n75_Θ0 γ ^ 2 / 2) / (Nsq * t) +
          c * (U + U'))) := by
        gcongr
        · exact hA1.trans (le_of_eq (by rw [div_eq_mul_one_div]))
        · exact hA2.trans (le_of_eq (by rw [div_eq_mul_one_div]))
    _ = C * Ka₁ * Ka₂ / t ^ p * Real.exp (X / (Nsq * t) + c * (U + U')) := by
        rw [← hexp]; simp only [Real.exp_add]; ring
    _ ≤ C * Ka₁ * Ka₂ / t ^ p * Real.exp (S / (Nsq * t) + C' - (U + U')) := by
        gcongr
    _ = _ := by
        rw [sub_eq_add_neg]; simp only [Real.exp_add]; ring

end MockTheta.N75
