module

public import MockTheta.N75ET190
public import MockTheta.N75ET184
import Mathlib.Tactic

/-!
# v182 Theorem 190 (b), (c): the mirror of a function with two factors `1/(−q)`

For `f = Σ σ^m σ′^n q^{E(m,n)}/((−q)_m(−q)_n)` with odd `α` the relation (M) maps the term
`c_{h+1,j′}` at `(−h−1, −j′)` to `2σq^{(α−δ)/2}` times the term at `(h, −j′)` of the mirror
`𝔪_h f`, a function of case A (the factor `(−q)_h` with `(α − 1, 2α − 1 − δ)`, the alternating
variable with `(γ, ε − 2b)` and the coupling `−b`). With Theorem 183 (b) for `f` and Theorem 185
for `𝔪_h f`: `f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J)` (b); with (a) for `𝔪_h f` also (c).
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 QSeries.Analytic

/-- The exponents in the relation (M) for `c_{h+1,j′}`. -/
lemma n75_mirror_exp2 (α δ b γ ε : ℤ) (hpar : 2 ∣ α - δ) (h j : ℕ) :
    n75_E0 α δ (h + 1) + b * ((h + 1 : ℕ) : ℤ) * j + n75_E0 γ ε j =
      (α - δ) / 2 + (n75_Eg (α - 1) (2 * α - 1 - δ) h +
        (n75_E0 γ (ε - 2 * b) j - (-b) * j * h)) := by
  obtain ⟨k, hk⟩ := hpar
  have B : ((α - 1) * ((h : ℤ) + 1) ^ 2 - (δ - 1) * ((h : ℤ) + 1)) / 2 =
      ((α - 1) * (h : ℤ) ^ 2 + (2 * α - 1 - δ) * h) / 2 + k := by
    rw [show (α - 1) * ((h : ℤ) + 1) ^ 2 - (δ - 1) * ((h : ℤ) + 1) =
      ((α - 1) * (h : ℤ) ^ 2 + (2 * α - 1 - δ) * h) + 2 * k by linear_combination hk,
      Int.add_mul_ediv_left _ _ two_ne_zero]
  have C : ((γ - 1) * (j : ℤ) ^ 2 - (ε - 2 * b - 1) * j) / 2 =
      ((γ - 1) * (j : ℤ) ^ 2 - (ε - 1) * j) / 2 + b * j := by
    rw [show (γ - 1) * (j : ℤ) ^ 2 - (ε - 2 * b - 1) * j =
      ((γ - 1) * (j : ℤ) ^ 2 - (ε - 1) * j) + 2 * (b * j) by ring,
      Int.add_mul_ediv_left _ _ two_ne_zero]
  have hk2 : (α - δ) / 2 = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ two_ne_zero
  unfold n75_Eg n75_E0
  simp only [Nat.cast_add, Nat.cast_one]
  rw [B, C, hk2]
  ring

/-- **The relation (M)** for two factors `1/(−q)`:
`c_{h+1,j′} = 2σq^{(α−δ)/2}·T_h·c_{j′}(h)` for the mirror `𝔪_h f` of case A. -/
lemma n75_mirror_term2 (α δ b γ ε : ℤ) (hpar : 2 ∣ α - δ) (σ σ' : ℂ) {q : ℂ} (hq : q ≠ 0)
    (h j : ℕ) :
    n75_cc α δ b γ ε σ σ' q (h + 1) j = 2 * σ * q ^ ((α - δ) / 2) *
      (n75_T (α - 1) (2 * α - 1 - δ) σ q h * n75_c γ (ε - 2 * b) (-b) σ' q h j) := by
  rw [n75_T_eq]
  unfold n75_cc n75_c
  rw [Nat.add_sub_cancel]
  have e : q ^ (n75_E0 α δ (h + 1) + b * ((h + 1 : ℕ) : ℤ) * j + n75_E0 γ ε j) =
      q ^ ((α - δ) / 2) * (q ^ n75_Eg (α - 1) (2 * α - 1 - δ) h *
        q ^ (n75_E0 γ (ε - 2 * b) j - (-b) * j * h)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, n75_mirror_exp2 α δ b γ ε hpar h j]
  rw [e]
  ring

lemma n75_mirror_sum2 (α δ b γ ε : ℤ) (hpar : 2 ∣ α - δ) (σ σ' : ℂ) {q : ℂ} (hq : q ≠ 0)
    (L : ℕ) :
    ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, n75_cc α δ b γ ε σ σ' q p.1 p.2 =
      2 * σ * q ^ ((α - δ) / 2) * ∑ p ∈ range L ×ˢ Icc 1 L,
        n75_T (α - 1) (2 * α - 1 - δ) σ q p.1 * n75_c γ (ε - 2 * b) (-b) σ' q p.1 p.2 := by
  rw [sum_product, sum_product, n75_sum_Icc_one, mul_sum]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ n75_mirror_term2 α δ b γ ε hpar σ σ' hq h j

lemma n75_norm_two_sigma_zpow {ζ σ : ℂ} (hζ1 : ‖ζ‖ = 1) (hσ : ‖σ‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (k : ℤ) :
    ‖2 * σ * (ζ * cexp (-(t : ℂ))) ^ k‖ ≤ 2 * Real.exp |(k : ℝ)| := by
  rw [norm_mul, norm_mul, hσ, mul_one]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (n75_norm_zpow_le hζ1 ht ht1 _) (by norm_num)

/-- **v182 Theorem 190 (b)**: for `f` with two factors `1/(−q)`, `α` odd and `S° < 0` (through
Theorem 183 (b) of v179, the hypothesis `n75_H183b`), and its mirror `𝔪_h f` of case A (the
factor `(−q)_h` with `(α − 1, 2α − 1 − δ)`, the alternating variable with `(γ, ε − 2b)`, the
coupling `−b`), with `S_F < 0` for `𝔪_h f` and Theorem 181 of v178 for it (`n75_H181`), the form of
`𝔪_h f` positive definite: `f(ζe^{−t}) + 2σq^{(α−δ)/2}·𝔪_h f(ζe^{−t}) = O(t^J)` for every `J`.

Scope: setting as in the text, `𝔪_h f` as the iterated sum over `h` of v180. Hypotheses that
differ: Theorems 183 (b) and 181 are hypotheses; `α ≡ δ mod 2` is assumed (both odd in the
text); the signs are any complex numbers of modulus `1`. Not formalised: Theorems 181, 183.
[formalises: v182 Theorem 190 (b, given Theorems 181 and 183)] -/
theorem n75_thm190b {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {α δ b γ ε : ℤ} (hα : 1 < α) (hγ : 0 < γ) (hb : b ^ 2 < (α - 1) * γ) (hpar : 2 ∣ α - δ)
    {σ σ' : ℂ} (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1) (h183 : n75_H183b M ζ α δ b γ ε σ σ')
    (h181 : n75_H181 M ζ γ (ε - 2 * b) (-b) σ') (hSF : n75_SFneg (α - 1) γ (-b)) (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) + 2 * σ * (ζ * cexp (-(t : ℂ))) ^
        ((α - δ) / 2) * n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ'
          (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  obtain ⟨C₁, hC₁⟩ := h183 J
  obtain ⟨C₂, hC₂⟩ := n75_thm185_sum (dg := 2 * α - 1 - δ) (δ := ε - 2 * b) hζ hM
    (by omega : 0 < α - 1) hγ (by nlinarith : (-b) ^ 2 < (α - 1) * γ) hσ hσ' h181 hSF J
  refine ⟨C₁ + 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| * C₂, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-(t : ℂ))
  have hq : q ≠ 0 := mul_ne_zero hζ0 (Complex.exp_ne_zero _)
  have h1 := hC₁ t ht ht1
  have h2 := (hC₂ t ht ht1).2
  rw [n75_mirror_sum2 α δ b γ ε hpar σ σ' hq] at h1
  set S := ∑ p ∈ range (2 * M * J) ×ˢ Icc 1 (2 * M * J),
    n75_T (α - 1) (2 * α - 1 - δ) σ q p.1 * n75_c γ (ε - 2 * b) (-b) σ' q p.1 p.2
  set F := n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ' q
  have hk := n75_norm_two_sigma_zpow hζ1 hσ ht ht1 ((α - δ) / 2)
  have e : n75_fH α δ b γ ε σ σ' q + 2 * σ * q ^ ((α - δ) / 2) * F =
      (n75_fH α δ b γ ε σ σ' q - 2 * σ * q ^ ((α - δ) / 2) * S) +
        2 * σ * q ^ ((α - δ) / 2) * (F + S) := by ring
  rw [e]
  calc _ ≤ ‖n75_fH α δ b γ ε σ σ' q - 2 * σ * q ^ ((α - δ) / 2) * S‖ +
        ‖2 * σ * q ^ ((α - δ) / 2) * (F + S)‖ := norm_add_le _ _
    _ ≤ C₁ * t ^ J + 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| * (C₂ * t ^ J) := by
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul hk h2 (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **v182 Theorem 190 (c)**: both variables alternating (`α, γ ≥ 3` odd) and (a), (b) apply:
`f − 4σσ′·q^{(α−δ)/2+(γ−ε)/2+b}·𝔪_g𝔪_h f = O(t^J)` for every `J`, where `𝔪_g𝔪_h f` is the mirror
(`n75_mirA`) of the case-A function `𝔪_h f`: two factors `(−q)`, the form `(α − 1, b, γ − 1)`.

Scope: as in Theorem 190 (b); in addition `γ ≡ ε mod 2` and the form `(α − 1, b, γ − 1)`
positive definite are assumed. Not formalised: Theorems 181, 183.
[formalises: v182 Theorem 190 (c, given Theorems 181 and 183)] -/
theorem n75_thm190c {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {α δ b γ ε : ℤ} (hα : 1 < α) (hγ : 1 < γ) (hb : b ^ 2 < (α - 1) * (γ - 1))
    (hpar : 2 ∣ α - δ) (hpar' : 2 ∣ γ - ε) {σ σ' : ℂ} (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1)
    (h183 : n75_H183b M ζ α δ b γ ε σ σ') (h181 : n75_H181 M ζ γ (ε - 2 * b) (-b) σ')
    (hSF : n75_SFneg (α - 1) γ (-b)) (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - 4 * σ * σ' * (ζ * cexp (-(t : ℂ))) ^
        ((α - δ) / 2 + (γ - ε) / 2 + b) * n75_mirA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b)
          σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hb' : b ^ 2 < (α - 1) * γ := by nlinarith
  obtain ⟨C₁, hC₁⟩ := n75_thm190b hζ hM hα (by omega) hb' hpar hσ hσ' h183 h181 hSF J
  have hpar2 : 2 ∣ γ - (ε - 2 * b) := by
    obtain ⟨k, hk⟩ := hpar'; exact ⟨k + b, by linear_combination hk⟩
  obtain ⟨C₂, hC₂⟩ := n75_thm190a (dg := 2 * α - 1 - δ) hζ hM (by omega : 0 < α - 1) hγ
    (by nlinarith : (-b) ^ 2 < (α - 1) * (γ - 1)) hpar2 hσ hσ' h181 hSF J
  refine ⟨C₁ + 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| * C₂, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-(t : ℂ))
  have hq : q ≠ 0 := mul_ne_zero hζ0 (Complex.exp_ne_zero _)
  have h1 := hC₁ t ht ht1
  have h2 := hC₂ t ht ht1
  have hk := n75_norm_two_sigma_zpow hζ1 hσ ht ht1 ((α - δ) / 2)
  have hex : (γ - (ε - 2 * b)) / 2 = (γ - ε) / 2 + b := by
    rw [show γ - (ε - 2 * b) = (γ - ε) + 2 * b by ring, Int.add_mul_ediv_left _ _ two_ne_zero]
  rw [hex] at h2
  set F := n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ' q
  set G := n75_mirA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ' q
  set f := n75_fH α δ b γ ε σ σ' q
  have e : f - 4 * σ * σ' * q ^ ((α - δ) / 2 + (γ - ε) / 2 + b) * G =
      (f + 2 * σ * q ^ ((α - δ) / 2) * F) -
        2 * σ * q ^ ((α - δ) / 2) * (F + 2 * σ' * q ^ ((γ - ε) / 2 + b) * G) := by
    rw [add_assoc ((α - δ) / 2), zpow_add₀ hq]; ring
  rw [e]
  calc _ ≤ ‖f + 2 * σ * q ^ ((α - δ) / 2) * F‖ +
        ‖2 * σ * q ^ ((α - δ) / 2) * (F + 2 * σ' * q ^ ((γ - ε) / 2 + b) * G)‖ :=
        norm_sub_le _ _
    _ ≤ C₁ * t ^ J + 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| * (C₂ * t ^ J) := by
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul hk h2 (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **v182 Theorem 190** (the mirror, bounded functions), the three parts together at a primitive
root of unity `ζ` of even order `N = 2M`, `q = ζe^{−t}`: (a) case A, `f + 2σq^{(α−δ)/2}𝔪_h f
= O(t^J)`; (b) two factors `1/(−q)`, `f + 2σq^{(α−δ)/2}𝔪_h f = O(t^J)`; (c) both variables
alternating, `f − 4σσ′q^{(α−δ)/2+(γ−ε)/2+b}𝔪_g𝔪_h f = O(t^J)`.

Scope: as in `n75_thm190a`, `n75_thm190b`, `n75_thm190c`. Hypotheses that differ: Theorems 181
of v178 and 183 (b) of v179 are hypotheses; the parities are assumed. Not formalised:
Theorems 181, 183 themselves.
[formalises: v182 Theorem 190 (given Theorems 181 and 183)] -/
theorem n75_thm190 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (ag dg α δ b : ℤ) (sg σ : ℂ), 0 < ag → 1 < α → b ^ 2 < ag * (α - 1) → 2 ∣ α - δ →
      ‖sg‖ = 1 → ‖σ‖ = 1 → n75_H181 M ζ α δ b σ → n75_SFneg ag α b → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) + 2 * σ *
          (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) *
            n75_mirA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 < α → 0 < γ → b ^ 2 < (α - 1) * γ → 2 ∣ α - δ →
      ‖σ‖ = 1 → ‖σ'‖ = 1 → n75_H183b M ζ α δ b γ ε σ σ' →
      n75_H181 M ζ γ (ε - 2 * b) (-b) σ' → n75_SFneg (α - 1) γ (-b) → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) + 2 * σ * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2) * n75_fA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b) (-b) σ σ'
            (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) ∧
    (∀ (α δ b γ ε : ℤ) (σ σ' : ℂ), 1 < α → 1 < γ → b ^ 2 < (α - 1) * (γ - 1) →
      2 ∣ α - δ → 2 ∣ γ - ε → ‖σ‖ = 1 → ‖σ'‖ = 1 → n75_H183b M ζ α δ b γ ε σ σ' →
      n75_H181 M ζ γ (ε - 2 * b) (-b) σ' → n75_SFneg (α - 1) γ (-b) → ∀ J : ℕ,
      ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - 4 * σ * σ' * (ζ * cexp (-(t : ℂ))) ^
          ((α - δ) / 2 + (γ - ε) / 2 + b) * n75_mirA (α - 1) (2 * α - 1 - δ) γ (ε - 2 * b)
            (-b) σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C * t ^ J) :=
  ⟨fun _ _ _ _ _ _ _ hag hα hb hpar hs hσ h181 hSF J ↦
      n75_thm190a hζ hM hag hα hb hpar hs hσ h181 hSF J,
    fun _ _ _ _ _ _ _ hα hγ hb hpar hσ hσ' h183 h181 hSF J ↦
      n75_thm190b hζ hM hα hγ hb hpar hσ hσ' h183 h181 hSF J,
    fun _ _ _ _ _ _ _ hα hγ hb hpar hpar' hσ hσ' h183 h181 hSF J ↦
      n75_thm190c hζ hM hα hγ hb hpar hpar' hσ hσ' h183 h181 hSF J⟩

end MockTheta.N75
