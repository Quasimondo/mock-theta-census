module

public import MockTheta.N75ET185b
import Mathlib.Tactic

/-!
# v179 Theorems 183 (the size of the terms) and 184 (given Theorem 183)

Two factors `1/(−q)` with odd quadratic coefficients `α, γ`:
`f = Σ_{m,n≥0} σ^m σ′^n q^{E(m,n)}/((−q)_m(−q)_n)`, `E(m, n) = (αm² + δm)/2 + bmn + (γn² + εn)/2`,
and the terms at negative indices
`c_{j,j′} = 4σ^j σ′^{j′} q^{((α−1)j²−(δ−1)j)/2 + bjj′ + ((γ−1)j′²−(ε−1)j′)/2}(−q)_{j−1}(−q)_{j′−1}`.
Theorem 183 (b) of v179 (`f = Σ_{j,j′≤NJ} c_{j,j′} + O(t^J)`) is the hypothesis `n75_H183b`, (a)
(one variable) is `n75_H183a`. Theorem 184: the radial limit `f^♭(ζ)`, the expansion to all
orders, the value `±4` at `ζ = −1`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.N69 QSeries.Analytic

/-- The term `σ^m σ′^n q^{E(m,n)}/((−q)_m(−q)_n)` of a function with two factors `1/(−q)`. -/
def n75_tH (α δ b γ ε : ℤ) (σ σ' q : ℂ) (m n : ℕ) : ℂ :=
  σ ^ m * σ' ^ n * q ^ (n75_E α b γ δ ε m n) / (qPochhammer (-q) q m * qPochhammer (-q) q n)

/-- `f = Σ_{m,n≥0} σ^m σ′^n q^{E(m,n)}/((−q)_m(−q)_n)`. -/
def n75_fH (α δ b γ ε : ℤ) (σ σ' q : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, n75_tH α δ b γ ε σ σ' q p.1 p.2

/-- The term at `(−j, −j′)`:
`c_{j,j′} = 4σ^j σ′^{j′} q^{E₀(j) + bjj′ + E₀′(j′)}(−q)_{j−1}(−q)_{j′−1}`. -/
def n75_cc (α δ b γ ε : ℤ) (σ σ' q : ℂ) (j j' : ℕ) : ℂ :=
  4 * σ ^ j * σ' ^ j' * q ^ (n75_E0 α δ j + b * j * j' + n75_E0 γ ε j') *
    qPochhammer (-q) q (j - 1) * qPochhammer (-q) q (j' - 1)

/-- **Theorem 183 (b) of v179** as a hypothesis: `f = Σ_{j,j′=1}^{NJ} c_{j,j′} + O(t^J)` for every
`J`, at `q = ζe^{−t}`, `0 < t ≤ 1`. -/
def n75_H183b (M : ℕ) (ζ : ℂ) (α δ b γ ε : ℤ) (σ σ' : ℂ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - ∑ p ∈ Icc 1 (2 * M * J) ×ˢ Icc 1 (2 * M * J),
      n75_cc α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) p.1 p.2‖ ≤ C * t ^ J

/-- **Theorem 183 (a) of v179** as a hypothesis: for `I = Σ_h σ^h q^{(αh²+δh)/2}/(−q)_h`
(`n75_I α δ 0 σ q 0`) and `c_j` (`n75_c α δ 0 σ q 0 j`): `I = −Σ_{j=1}^{NJ} c_j + O(t^J)`. -/
def n75_H183a (M : ℕ) (ζ : ℂ) (α δ : ℤ) (σ : ℂ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 + ∑ j ∈ Icc 1 (2 * M * J),
      n75_c α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 j‖ ≤ C * t ^ J

/-! ### Theorem 183: the size of the terms -/

/-- **v179 Theorem 183, the bounds on the terms**: at `q = ζe^{−t}`, `ζ` a primitive root of unity
of even order `N = 2M`: `|c_j| ≤ C·t^{⌊(j−1+M)/N⌋}` and
`|c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋}` for `0 < t ≤ 1`, `C` depending on `j, j′`.

Scope: setting as in the text. Hypotheses that differ: the signs are any complex numbers of
modulus `1`, the coefficients any integers. Not formalised: the expansions (a), (b) of the
theorem.
[formalises: v179 Theorem 183 (the bounds on the terms)] -/
theorem n75_thm183_bounds {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ b γ ε : ℤ) {σ σ' : ℂ} (hσ : ‖σ‖ = 1) (hσ' : ‖σ'‖ = 1) :
    (∀ j : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_c α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 j‖ ≤ C * t ^ ((j - 1 + M) / (2 * M))) ∧
    (∀ j j' : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_cc α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) j j'‖ ≤
        C * t ^ ((j - 1 + M) / (2 * M) + (j' - 1 + M) / (2 * M))) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hb := (n69_c_lemmaP174 hζ hM).2.1.1
  constructor
  · intro j
    refine ⟨2 * Real.exp |((n75_E0 α δ j - 0 * j * (0 : ℕ) : ℤ) : ℝ)| *
      (2 ^ (j - 1) * ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M))), fun t ht ht1 ↦ ?_⟩
    unfold n75_c
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hσ, one_pow, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have h1 := n75_norm_zpow_le hζ1 ht ht1 (n75_E0 α δ j - 0 * j * (0 : ℕ))
    have h3 := hb t ht (j - 1)
    calc 2 * ‖(ζ * cexp (-(t : ℂ))) ^ (n75_E0 α δ j - 0 * j * (0 : ℕ))‖ *
          ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)‖
        ≤ 2 * Real.exp |((n75_E0 α δ j - 0 * j * (0 : ℕ) : ℤ) : ℝ)| *
          (2 ^ (j - 1) * ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M)) *
            t ^ ((j - 1 + M) / (2 * M))) := by gcongr
      _ = _ := by ring
  · intro j j'
    refine ⟨4 * Real.exp |((n75_E0 α δ j + b * j * j' + n75_E0 γ ε j' : ℤ) : ℝ)| *
      (2 ^ (j - 1) * ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M))) *
      (2 ^ (j' - 1) * ((j' - 1 : ℕ) : ℝ) ^ ((j' - 1 + M) / (2 * M))), fun t ht ht1 ↦ ?_⟩
    unfold n75_cc
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hσ, hσ', one_pow,
      one_pow, mul_one, mul_one]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have h1 := n75_norm_zpow_le hζ1 ht ht1 (n75_E0 α δ j + b * j * j' + n75_E0 γ ε j')
    have h3 := hb t ht (j - 1)
    have h3' := hb t ht (j' - 1)
    calc 4 * ‖(ζ * cexp (-(t : ℂ))) ^ (n75_E0 α δ j + b * j * j' + n75_E0 γ ε j')‖ *
          ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)‖ *
          ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j' - 1)‖
        ≤ 4 * Real.exp |((n75_E0 α δ j + b * j * j' + n75_E0 γ ε j' : ℤ) : ℝ)| *
          (2 ^ (j - 1) * ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M)) *
            t ^ ((j - 1 + M) / (2 * M))) *
          (2 ^ (j' - 1) * ((j' - 1 : ℕ) : ℝ) ^ ((j' - 1 + M) / (2 * M)) *
            t ^ ((j' - 1 + M) / (2 * M))) := by gcongr
      _ = _ := by rw [pow_add]; ring

/-! ### Theorem 184 -/

/-- `Σ_{j,j′=1}^{L} c_{j,j′}` as an entire function of `z` (`q = ζe^{−z}`). -/
def n75_PH (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (L : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, 4 * σ ^ p.1 * σ' ^ p.2 *
    (ζ ^ (n75_E0 α δ p.1 + b * p.1 * p.2 + n75_E0 γ ε p.2) *
      cexp (-(((n75_E0 α δ p.1 + b * p.1 * p.2 + n75_E0 γ ε p.2 : ℤ) : ℂ) * z))) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (p.1 - 1) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (p.2 - 1)

lemma n75_PH_eq (α δ b γ ε : ℤ) (σ σ' : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (L : ℕ) (z : ℂ) :
    n75_PH α δ b γ ε σ σ' ζ L z =
      ∑ p ∈ Icc 1 L ×ˢ Icc 1 L, n75_cc α δ b γ ε σ σ' (ζ * cexp (-z)) p.1 p.2 := by
  unfold n75_PH n75_cc
  exact sum_congr rfl fun p _ ↦ by rw [n75_zpow_eq hζ]

lemma n75_PH_diff (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (L : ℕ) :
    Differentiable ℂ (n75_PH α δ b γ ε σ σ' ζ L) := by
  unfold n75_PH qPochhammer
  fun_prop

/-- `−Σ_{j=1}^{L} c_j` as an entire function of `z`. -/
def n75_P1 (α δ : ℤ) (σ ζ : ℂ) (L : ℕ) (z : ℂ) : ℂ :=
  -∑ j ∈ Icc 1 L, 2 * σ ^ j *
    (ζ ^ (n75_E0 α δ j - 0 * j * (0 : ℕ)) *
      cexp (-(((n75_E0 α δ j - 0 * j * (0 : ℕ) : ℤ) : ℂ) * z))) *
    qPochhammer (-(ζ * cexp (-z))) (ζ * cexp (-z)) (j - 1)

lemma n75_P1_eq (α δ : ℤ) (σ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (L : ℕ) (z : ℂ) :
    n75_P1 α δ σ ζ L z = -∑ j ∈ Icc 1 L, n75_c α δ 0 σ (ζ * cexp (-z)) 0 j := by
  unfold n75_P1 n75_c
  congr 1
  exact sum_congr rfl fun p _ ↦ by rw [n75_zpow_eq hζ]

lemma n75_P1_diff (α δ : ℤ) (σ ζ : ℂ) (L : ℕ) : Differentiable ℂ (n75_P1 α δ σ ζ L) := by
  unfold n75_P1 qPochhammer
  fun_prop

/-- `f^♭(ζ) = Σ_{j,j′=1}^{M} c_{j,j′}(ζ)`. -/
def n75_fflat (α δ b γ ε : ℤ) (σ σ' ζ : ℂ) (M : ℕ) : ℂ :=
  ∑ p ∈ Icc 1 M ×ˢ Icc 1 M, n75_cc α δ b γ ε σ σ' ζ p.1 p.2

lemma n75_PH_zero {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ b γ ε : ℤ) (σ σ' : ℂ) :
    n75_PH α δ b γ ε σ σ' ζ (2 * M * 1) 0 = n75_fflat α δ b γ ε σ σ' ζ M := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h0 : ∀ g, M ≤ g → qPochhammer (-ζ) ζ g = 0 := fun g hg ↦
    ((n69_c_lemmaP174 hζ hM).2.1.2 g).2 hg
  rw [n75_PH_eq α δ b γ ε σ σ' hζ0]
  simp only [neg_zero, Complex.exp_zero, mul_one]
  have hsub : Icc 1 M ×ˢ Icc 1 M ⊆ Icc 1 (2 * M) ×ˢ Icc 1 (2 * M) := by
    intro x hx
    simp only [mem_product, mem_Icc] at hx ⊢
    omega
  unfold n75_fflat
  refine (sum_subset hsub fun x hx hx' ↦ ?_).symm
  simp only [mem_product, mem_Icc, not_and_or, not_le] at hx hx'
  unfold n75_cc
  have hh : M ≤ x.1 - 1 ∨ M ≤ x.2 - 1 := by omega
  rcases hh with h | h
  · rw [h0 (x.1 - 1) h]; ring
  · rw [h0 (x.2 - 1) h]; ring

lemma n75_P1_zero {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (α δ : ℤ) (σ : ℂ) :
    n75_P1 α δ σ ζ (2 * M * 1) 0 =
      -2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h0 : ∀ g, M ≤ g → qPochhammer (-ζ) ζ g = 0 := fun g hg ↦
    ((n69_c_lemmaP174 hζ hM).2.1.2 g).2 hg
  rw [n75_P1_eq α δ σ hζ0]
  simp only [neg_zero, Complex.exp_zero, mul_one]
  have hsub : Icc 1 M ⊆ Icc 1 (2 * M) := by
    intro x hx
    simp only [mem_Icc] at hx ⊢
    omega
  rw [← sum_subset hsub, mul_sum, ← sum_neg_distrib]
  · refine sum_congr rfl fun j _ ↦ ?_
    unfold n75_c
    simp
    ring
  · intro x hx hx'
    simp only [mem_Icc, not_and_or, not_le] at hx hx'
    unfold n75_c
    rw [h0 (x - 1) (by omega)]; ring

/-- **v179 Theorem 184** (radial limits and expansions), at `q = ζe^{−t}`, `ζ` a primitive root of
unity of even order `N = 2M`, given Theorem 183 of v179 (`n75_H183b` for two variables,
`n75_H183a` for one): (1) `f` is bounded on the radius; (2) `f(ζe^{−t}) → f^♭(ζ)
= Σ_{j,j′=1}^{M} c_{j,j′}(ζ)`; (3) `f(ζe^{−t})` has an asymptotic expansion `Σ_n a_n t^n` to all
orders; (4) at `ζ = −1`: `f^♭(−1) = 4σσ′(−1)^{(α−δ)/2+b+(γ−ε)/2}`; (5) one variable:
`I → −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}`, with an expansion to all orders.

Scope: setting as in the text, exponents by integer division (exact for odd `α, δ, γ, ε`).
Hypotheses that differ: Theorem 183 is taken as the hypotheses `n75_H183b`, `n75_H183a` (that is
where `S° < 0`, `W(α) < 0` and the parities enter); the signs may be any complex numbers. Not
formalised: that the coefficient `a_n` is the coefficient of the formal series `Σ c_{j,j′}`
(the expansion is shown to exist, with coefficients from the finite sums).
[formalises: v179 Theorem 184 (given Theorem 183)] -/
theorem n75_thm184 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {α δ b γ ε : ℤ} {σ σ' : ℂ} (h183 : n75_H183b M ζ α δ b γ ε σ σ')
    (h183a : n75_H183a M ζ α δ σ) :
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))‖ ≤ C) ∧
    Tendsto (fun t : ℝ ↦ n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ)))) (𝓝[>] 0)
      (𝓝 (n75_fflat α δ b γ ε σ σ' ζ M)) ∧
    (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
        C * t ^ J) ∧
    (ζ = -1 → n75_fflat α δ b γ ε σ σ' ζ M =
      4 * σ * σ' * (-1) ^ ((α - δ) / 2 + b + (γ - ε) / 2)) ∧
    Tendsto (fun t : ℝ ↦ n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0) (𝓝[>] 0)
      (𝓝 (-2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1))) ∧
    (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
        C * t ^ J) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have happ : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_fH α δ b γ ε σ σ' (ζ * cexp (-(t : ℂ))) -
        n75_PH α δ b γ ε σ σ' ζ (2 * M * J) t‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := h183 J
    exact ⟨C, fun t ht ht1 ↦ by rw [n75_PH_eq α δ b γ ε σ σ' hζ0]; exact hC t ht ht1⟩
  have happ1 : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - n75_P1 α δ σ ζ (2 * M * J) t‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := h183a J
    exact ⟨C, fun t ht ht1 ↦ by
      rw [n75_P1_eq α δ σ hζ0, sub_neg_eq_add]; exact hC t ht ht1⟩
  refine ⟨?_, ?_, expansion_of_entire_approx (fun J ↦ n75_PH_diff _ _ _ _ _ _ _ _ _) happ,
    fun h ↦ ?_, ?_, expansion_of_entire_approx (fun J ↦ n75_P1_diff _ _ _ _ _) happ1⟩
  · obtain ⟨C, hC⟩ := h183 0
    refine ⟨C, fun t ht ht1 ↦ ?_⟩
    have := hC t ht ht1
    simpa using this
  · rw [← n75_PH_zero hζ hM]
    exact n75_lim_of_approx (P := fun J ↦ n75_PH α δ b γ ε σ σ' ζ (2 * M * J))
      (fun J ↦ n75_PH_diff _ _ _ _ _ _ _ _ _) happ
  · subst h
    have h1 : 2 * M = 2 * 1 := hζ.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))
    have hM1 : M = 1 := by omega
    subst hM1
    unfold n75_fflat
    have hr : Icc 1 1 ×ˢ Icc 1 1 = {((1 : ℕ), (1 : ℕ))} := by decide
    rw [hr, sum_singleton]
    have he : n75_E0 α δ 1 + b * ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + n75_E0 γ ε 1 =
        (α - δ) / 2 + b + (γ - ε) / 2 := by
      unfold n75_E0; push_cast; ring_nf
    unfold n75_cc
    simp only [he, qPochhammer, Nat.sub_self, range_zero, prod_empty, pow_one]
    ring
  · rw [← n75_P1_zero hζ hM]
    exact n75_lim_of_approx (P := fun J ↦ n75_P1 α δ σ ζ (2 * M * J))
      (fun J ↦ n75_P1_diff _ _ _ _ _) happ1

end MockTheta.N75
