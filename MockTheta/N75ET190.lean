module

public import MockTheta.N75ET185b
import Mathlib.Tactic

/-!
# v182 Theorem 190 (a): the mirror of a function of case A

For `f = Σ_g T_g I_g` of case A (a factor `(−q)_g` and an alternating variable `h`), the relation
(M) of v182: the term of `f` at `h = −j = −(h′ + 1)` is `2σq^{(α−δ)/2}` times the term at
`(g, h′)` of the mirror `𝔪_h f`, which has two factors `(−q)`, the form `(a_g, −b, α − 1)` and
the linear coefficients `d_g − 2b`, `2α − 1 − δ`. With Theorems 185, 186 of v180:
`f + 2σq^{(α−δ)/2}·𝔪_h f = O(t^J)` for every `J`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 QSeries.Analytic

/-- The mirror `𝔪_h f` of a function of case A: two factors `(−q)`, the form
`(a_g, −b, α − 1)`, the linear coefficients `d_g − 2b` and `2α − 1 − δ`, the signs `s_g, σ`. -/
def n75_mirA (ag dg α δ b : ℤ) (sg σ q : ℂ) : ℂ :=
  n75_fB ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) sg σ q

/-- The exponents in the relation (M). -/
lemma n75_mirror_exp (ag dg α δ b : ℤ) (hpar : 2 ∣ α - δ) (g h : ℕ) :
    n75_Eg ag dg g + (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g) =
      (α - δ) / 2 + n75_E ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) g h := by
  obtain ⟨k, hk⟩ := hpar
  have A : (ag * (g : ℤ) ^ 2 + (dg - 2 * b) * g) / 2 = (ag * (g : ℤ) ^ 2 + dg * g) / 2 - b * g := by
    rw [show ag * (g : ℤ) ^ 2 + (dg - 2 * b) * g = (ag * (g : ℤ) ^ 2 + dg * g) + 2 * (-b * g) by
      ring, Int.add_mul_ediv_left _ _ two_ne_zero]
    ring
  have B : ((α - 1) * ((h : ℤ) + 1) ^ 2 - (δ - 1) * ((h : ℤ) + 1)) / 2 =
      ((α - 1) * (h : ℤ) ^ 2 + (2 * α - 1 - δ) * h) / 2 + k := by
    rw [show (α - 1) * ((h : ℤ) + 1) ^ 2 - (δ - 1) * ((h : ℤ) + 1) =
      ((α - 1) * (h : ℤ) ^ 2 + (2 * α - 1 - δ) * h) + 2 * k by linear_combination hk,
      Int.add_mul_ediv_left _ _ two_ne_zero]
  have hk2 : (α - δ) / 2 = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ two_ne_zero
  unfold n75_Eg n75_E0 n75_E
  simp only [Nat.cast_add, Nat.cast_one]
  rw [A, B, hk2]
  ring

/-- **The relation (M)**: `T_g c_{h+1}(g) = 2σq^{(α−δ)/2}·(term of 𝔪_h f at (g, h))`. -/
lemma n75_mirror_term (ag dg α δ b : ℤ) (hpar : 2 ∣ α - δ) (sg σ : ℂ) {q : ℂ} (hq : q ≠ 0)
    (g h : ℕ) :
    n75_T ag dg sg q g * n75_c α δ b σ q g (h + 1) = 2 * σ * q ^ ((α - δ) / 2) *
      n75_tB ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) sg σ q g h := by
  rw [n75_T_eq]
  unfold n75_c n75_tB
  rw [Nat.add_sub_cancel]
  have e : q ^ n75_Eg ag dg g * q ^ (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g) =
      q ^ ((α - δ) / 2) * q ^ n75_E ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) g h := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, n75_mirror_exp ag dg α δ b hpar g h]
  calc sg ^ g * q ^ n75_Eg ag dg g * qPochhammer (-q) q g *
        (2 * σ ^ (h + 1) * q ^ (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g) *
          qPochhammer (-q) q h)
      = 2 * σ * (q ^ n75_Eg ag dg g *
          q ^ (n75_E0 α δ (h + 1) - b * ((h + 1 : ℕ) : ℤ) * g)) *
        (sg ^ g * σ ^ h * qPochhammer (-q) q g * qPochhammer (-q) q h) := by ring
    _ = _ := by rw [e]; ring

lemma n75_sum_Icc_one (F : ℕ → ℂ) (L : ℕ) :
    ∑ j ∈ Icc 1 L, F j = ∑ h ∈ range L, F (h + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- The finite sums of Theorems 185 and 186 correspond under (M). -/
lemma n75_mirror_sum (ag dg α δ b : ℤ) (hpar : 2 ∣ α - δ) (sg σ : ℂ) {q : ℂ} (hq : q ≠ 0)
    (L : ℕ) :
    ∑ p ∈ range L ×ˢ Icc 1 L, n75_T ag dg sg q p.1 * n75_c α δ b σ q p.1 p.2 =
      2 * σ * q ^ ((α - δ) / 2) * ∑ p ∈ range L ×ˢ range L,
        n75_tB ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) sg σ q p.1 p.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [n75_sum_Icc_one, mul_sum]
  exact sum_congr rfl fun h _ ↦ n75_mirror_term ag dg α δ b hpar sg σ hq g h

/-- **v182 Theorem 190 (a)** (the mirror of a function of case A), at `q = ζe^{−t}`, `ζ` a
primitive root of unity of even order `N = 2M`: for `f = Σ_g T_g I_g` of case A
(`T_g = s_g^g q^{(a_g g²+d_g g)/2}(−q)_g`, `I_g = Σ_h σ^h q^{(αh²+δh)/2+bgh}/(−q)_h`) with
`S_F < 0` and the mirror `𝔪_h f = Σ_{g,h≥0} s_g^g σ^h q^{E(g,h)}(−q)_g(−q)_h`,
`E(g, h) = (a_g g² + (d_g − 2b)g)/2 − bgh + ((α − 1)h² + (2α − 1 − δ)h)/2`, with a positive
definite form: for every `J`, `f(ζe^{−t}) + 2σ·q^{(α−δ)/2}·𝔪_h f(ζe^{−t}) = O(t^J)`.

Scope: setting as in the text (`f` as the iterated sum over `g` of v180). Hypotheses that differ:
Theorem 181 of v178 for `f` is the hypothesis `n75_H181` (through Theorem 185); `α ≡ δ mod 2`
is assumed (true in the census: both odd); `s_g, σ` are any complex numbers of modulus `1`.
Not formalised: Theorem 181; parts (b) and (c).
[formalises: v182 Theorem 190 (a, given Theorem 181)] -/
theorem n75_thm190a {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {ag dg α δ b : ℤ} (hag : 0 < ag) (hα : 1 < α) (hb : b ^ 2 < ag * (α - 1))
    (hpar : 2 ∣ α - δ) {sg σ : ℂ} (hs : ‖sg‖ = 1) (hσ : ‖σ‖ = 1)
    (h181 : n75_H181 M ζ α δ b σ) (hSF : n75_SFneg ag α b) (J : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ))) + 2 * σ *
        (ζ * cexp (-(t : ℂ))) ^ ((α - δ) / 2) * n75_mirA ag dg α δ b sg σ (ζ * cexp (-(t : ℂ)))‖
        ≤ C * t ^ J := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hb' : b ^ 2 < ag * α := by nlinarith
  obtain ⟨C₁, hC₁⟩ := n75_thm185_sum (dg := dg) (δ := δ) hζ hM hag (by omega) hb' hs hσ h181
    hSF J
  obtain ⟨C₂, hC₂⟩ := n75_thm186_sum hζ hM (dg - 2 * b) (2 * α - 1 - δ) hag (by omega : 0 < α - 1)
    (by nlinarith : (-b) ^ 2 < ag * (α - 1)) hs hσ J
  refine ⟨C₁ + 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| * |C₂|, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-(t : ℂ))
  have hq : q ≠ 0 := mul_ne_zero hζ0 (Complex.exp_ne_zero _)
  have h1 := (hC₁ t ht ht1).2
  have h2 := (hC₂ t ht ht1).2
  rw [n75_mirror_sum ag dg α δ b hpar sg σ hq] at h1
  set F := n75_fB ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) sg σ q
  set P := ∑ p ∈ range (2 * M * J) ×ˢ range (2 * M * J),
    n75_tB ag (-b) (α - 1) (dg - 2 * b) (2 * α - 1 - δ) sg σ q p.1 p.2
  have hk : ‖2 * σ * q ^ ((α - δ) / 2)‖ ≤ 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| := by
    rw [norm_mul, norm_mul, hσ, mul_one]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (n75_norm_zpow_le hζ1 ht ht1 _) (by norm_num)
  have e : n75_fA ag dg α δ b sg σ q + 2 * σ * q ^ ((α - δ) / 2) * n75_mirA ag dg α δ b sg σ q =
      (n75_fA ag dg α δ b sg σ q + 2 * σ * q ^ ((α - δ) / 2) * P) -
        2 * σ * q ^ ((α - δ) / 2) * (P - F) := by
    unfold n75_mirA; ring
  rw [e]
  have h2' : ‖P - F‖ ≤ |C₂| * t ^ J := by
    rw [norm_sub_rev]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc _ ≤ ‖n75_fA ag dg α δ b sg σ q + 2 * σ * q ^ ((α - δ) / 2) * P‖ +
        ‖2 * σ * q ^ ((α - δ) / 2) * (P - F)‖ := norm_sub_le _ _
    _ ≤ C₁ * t ^ J + 2 * Real.exp |(((α - δ) / 2 : ℤ) : ℝ)| * (|C₂| * t ^ J) := by
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul hk h2' (norm_nonneg _) (by positivity))
    _ = _ := by ring

end MockTheta.N75
