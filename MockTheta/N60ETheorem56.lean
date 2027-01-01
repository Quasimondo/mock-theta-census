module

public import MockTheta.N60ETheorem56b
import Mathlib.Tactic

/-!
# v68 Theorem 56: laws without freedom

The three homogeneous statements (`n60e_theorem56_i`, `n60e_theorem56_ii`,
`n60e_theorem56_iii`) and the uniqueness statements that follow from them ("So …"): two
functions (pairs, vectors) of the given shapes that satisfy the same inhomogeneous law coincide
(`n60e_theorem56_i_unique` etc.). Combined in `n60_theorem56`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N60

/-- `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`. -/
def n60e_s₁ : ℂ := Real.sin (π / 5)

/-- `s₂ = sin(2π/5)`. -/
def n60e_s₂ : ℂ := Real.sin (2 * π / 5)

lemma n60e_s₂_ne_zero : n60e_s₂ ≠ 0 := by
  rw [n60e_s₂, Ne, Complex.ofReal_eq_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

lemma n60e_two_div_sqrt_five_ne_zero : (2 / (√5 : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  exact div_ne_zero two_ne_zero (by exact_mod_cast this.ne')

/-- **Theorem 56 (iii)**, homogeneous form, with `𝒮J₀ = (2/√5)·[s₁, −s₂; −s₂, −s₁]`. -/
theorem n60e_theorem56_iii {v₁ v₂ : ℂ → ℂ} (h₁ : n60e_Shape (71 / 120) 1 v₁)
    (h₂ : n60e_Shape (-1 / 120) 1 v₂)
    (hlaw₁ : ∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
      ((2 / (√5 : ℝ)) * n60e_s₁ * v₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₂) * v₂ (-1 / τ)))
    (hlaw₂ : ∀ τ : ℂ, 0 < τ.im → v₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
      ((2 / (√5 : ℝ)) * (-n60e_s₂) * v₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₁) * v₂ (-1 / τ))) :
    (∀ τ : ℂ, 0 < τ.im → v₁ τ = 0) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = 0) := by
  have hb : (2 / (√5 : ℝ) : ℂ) * (-n60e_s₂) ≠ 0 :=
    mul_ne_zero n60e_two_div_sqrt_five_ne_zero (neg_ne_zero.2 n60e_s₂_ne_zero)
  exact n60e_theorem56_iii_gen h₁ h₂ hb hb hlaw₁ hlaw₂

/-- Uniqueness in (i): two functions of the shape `q^{−1/8}·ps(q)` with
`y(τ) + (−iτ)^{−1/2}·y(−1/τ) = N(τ)` (the same `N`) coincide. -/
theorem n60e_theorem56_i_unique {y₁ y₂ N : ℂ → ℂ} (hy₁ : n60e_Shape (-1 / 8) 1 y₁)
    (hy₂ : n60e_Shape (-1 / 8) 1 y₂)
    (hl₁ : ∀ τ : ℂ, 0 < τ.im → y₁ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * y₁ (-1 / τ) = N τ)
    (hl₂ : ∀ τ : ℂ, 0 < τ.im → y₂ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * y₂ (-1 / τ) = N τ) :
    ∀ τ : ℂ, 0 < τ.im → y₁ τ = y₂ τ := by
  have := n60e_theorem56_i (hy₁.sub hy₂) fun τ hτ ↦ by
    linear_combination hl₁ τ hτ - hl₂ τ hτ
  exact fun τ hτ ↦ sub_eq_zero.1 (this τ hτ)

/-- Uniqueness in (ii): two pairs of the shapes `q^{−1/24}·ps(q)`, `q^{1/3}·ps(q^{1/2})` with
`v₁(τ) = (−iτ)^{−1/2}·v₂(−1/τ) + N₁(τ)` (the first line of (W3), the same `N₁`) coincide. -/
theorem n60e_theorem56_ii_unique {v₁ v₂ w₁ w₂ N₁ : ℂ → ℂ} (hv₁ : n60e_Shape (-1 / 24) 1 v₁)
    (hv₂ : n60e_Shape (1 / 3) 2 v₂) (hw₁ : n60e_Shape (-1 / 24) 1 w₁)
    (hw₂ : n60e_Shape (1 / 3) 2 w₂)
    (hlv : ∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * v₂ (-1 / τ) + N₁ τ)
    (hlw : ∀ τ : ℂ, 0 < τ.im → w₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * w₂ (-1 / τ) + N₁ τ) :
    (∀ τ : ℂ, 0 < τ.im → v₁ τ = w₁ τ) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = w₂ τ) := by
  have := n60e_theorem56_ii (hv₁.sub hw₁) (hv₂.sub hw₂) fun τ hτ ↦ by
    linear_combination hlv τ hτ - hlw τ hτ
  exact ⟨fun τ hτ ↦ sub_eq_zero.1 (this.1 τ hτ), fun τ hτ ↦ sub_eq_zero.1 (this.2 τ hτ)⟩

/-- Uniqueness in (iii): two vectors of the shapes `q^{71/120}·ps(q)`, `q^{−1/120}·ps(q)` with
`v(τ) = (−iτ)^{−1/2}·𝒮J₀·v(−1/τ) + N(τ)` (the same `N`) coincide. -/
theorem n60e_theorem56_iii_unique {v₁ v₂ w₁ w₂ N₁ N₂ : ℂ → ℂ}
    (hv₁ : n60e_Shape (71 / 120) 1 v₁) (hv₂ : n60e_Shape (-1 / 120) 1 v₂)
    (hw₁ : n60e_Shape (71 / 120) 1 w₁) (hw₂ : n60e_Shape (-1 / 120) 1 w₂)
    (hlv₁ : ∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
      ((2 / (√5 : ℝ)) * n60e_s₁ * v₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₂) * v₂ (-1 / τ)) +
        N₁ τ)
    (hlv₂ : ∀ τ : ℂ, 0 < τ.im → v₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
      ((2 / (√5 : ℝ)) * (-n60e_s₂) * v₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₁) * v₂ (-1 / τ)) +
        N₂ τ)
    (hlw₁ : ∀ τ : ℂ, 0 < τ.im → w₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
      ((2 / (√5 : ℝ)) * n60e_s₁ * w₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₂) * w₂ (-1 / τ)) +
        N₁ τ)
    (hlw₂ : ∀ τ : ℂ, 0 < τ.im → w₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
      ((2 / (√5 : ℝ)) * (-n60e_s₂) * w₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₁) * w₂ (-1 / τ)) +
        N₂ τ) :
    (∀ τ : ℂ, 0 < τ.im → v₁ τ = w₁ τ) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = w₂ τ) := by
  have := n60e_theorem56_iii (hv₁.sub hw₁) (hv₂.sub hw₂)
    (fun τ hτ ↦ by linear_combination hlv₁ τ hτ - hlw₁ τ hτ)
    (fun τ hτ ↦ by linear_combination hlv₂ τ hτ - hlw₂ τ hτ)
  exact ⟨fun τ hτ ↦ sub_eq_zero.1 (this.1 τ hτ), fun τ hτ ↦ sub_eq_zero.1 (this.2 τ hτ)⟩

/-- **Theorem 56** of v68 (laws without freedom), with `q = e^{2πiτ}`, `Im τ > 0`:
(i) if `y` has the shape `q^{−1/8}·ps(q)` and `y(τ) = −(−iτ)^{−1/2}·y(−1/τ)`, then `y = 0`;
(ii) if `v₁` has the shape `q^{−1/24}·ps(q)`, `v₂` the shape `q^{1/3}·ps(q^{1/2})` and
`v₁(τ) = (−iτ)^{−1/2}·v₂(−1/τ)`, then `v₁ = v₂ = 0`; (iii) if `v₁`, `v₂` have the shapes
`q^{71/120}·ps(q)`, `q^{−1/120}·ps(q)` and `v(τ) = (−iτ)^{−1/2}·𝒮J₀·v(−1/τ)`,
`𝒮J₀ = (2/√5)·[s₁, −s₂; −s₂, −s₁]`, then `v = 0`. So in each case at most one function (pair,
vector) of these shapes satisfies a law with given inhomogeneous term.

Scope: "`y` has the shape `q^λ·ps(q^{1/m})`" is `n60e_Shape λ m y`: `y(τ) = e^{2πiλτ}·F(e^{2πiτ/m})`
on `Im τ > 0` with `F` holomorphic on the unit disc; `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`. The
uniqueness clauses are stated for an arbitrary inhomogeneous term (`N`, `N₁`, `N₂`), and in (ii)
only the first line of (W3) is used; that `q^{−1/8}𝔪(q)`, `(q^{−1/24}f, 2q^{1/3}ω(q^{1/2}))` and
`Ξ` satisfy the laws (Theorem 49, (W3), (Q2)) is not part of this theorem and not formalised here.
The proofs avoid the valence formula (V): (i) via level-one weight-2 forms (`y·η³`), (ii) via the
weight-3 function `(v₁(τ)v₂(τ)v₂(τ+1))²` on the full group, (iii) via the Wronskian (Prop. W).
[formalises: v68 Theorem 56] -/
theorem n60_theorem56 :
    (∀ y : ℂ → ℂ, n60e_Shape (-1 / 8) 1 y →
      (∀ τ : ℂ, 0 < τ.im → y τ = -((-I * τ) ^ (-(1 / 2) : ℂ)) * y (-1 / τ)) →
      ∀ τ : ℂ, 0 < τ.im → y τ = 0) ∧
    (∀ v₁ v₂ : ℂ → ℂ, n60e_Shape (-1 / 24) 1 v₁ → n60e_Shape (1 / 3) 2 v₂ →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * v₂ (-1 / τ)) →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = 0) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = 0)) ∧
    (∀ v₁ v₂ : ℂ → ℂ, n60e_Shape (71 / 120) 1 v₁ → n60e_Shape (-1 / 120) 1 v₂ →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
        ((2 / (√5 : ℝ)) * n60e_s₁ * v₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₂) * v₂ (-1 / τ))) →
      (∀ τ : ℂ, 0 < τ.im → v₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
        ((2 / (√5 : ℝ)) * (-n60e_s₂) * v₁ (-1 / τ) +
          (2 / (√5 : ℝ)) * (-n60e_s₁) * v₂ (-1 / τ))) →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = 0) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = 0)) ∧
    (∀ y₁ y₂ N : ℂ → ℂ, n60e_Shape (-1 / 8) 1 y₁ → n60e_Shape (-1 / 8) 1 y₂ →
      (∀ τ : ℂ, 0 < τ.im → y₁ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * y₁ (-1 / τ) = N τ) →
      (∀ τ : ℂ, 0 < τ.im → y₂ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * y₂ (-1 / τ) = N τ) →
      ∀ τ : ℂ, 0 < τ.im → y₁ τ = y₂ τ) ∧
    (∀ v₁ v₂ w₁ w₂ N₁ : ℂ → ℂ, n60e_Shape (-1 / 24) 1 v₁ → n60e_Shape (1 / 3) 2 v₂ →
      n60e_Shape (-1 / 24) 1 w₁ → n60e_Shape (1 / 3) 2 w₂ →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * v₂ (-1 / τ) + N₁ τ) →
      (∀ τ : ℂ, 0 < τ.im → w₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * w₂ (-1 / τ) + N₁ τ) →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = w₁ τ) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = w₂ τ)) ∧
    (∀ v₁ v₂ w₁ w₂ N₁ N₂ : ℂ → ℂ, n60e_Shape (71 / 120) 1 v₁ → n60e_Shape (-1 / 120) 1 v₂ →
      n60e_Shape (71 / 120) 1 w₁ → n60e_Shape (-1 / 120) 1 w₂ →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
        ((2 / (√5 : ℝ)) * n60e_s₁ * v₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₂) * v₂ (-1 / τ)) +
          N₁ τ) →
      (∀ τ : ℂ, 0 < τ.im → v₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
        ((2 / (√5 : ℝ)) * (-n60e_s₂) * v₁ (-1 / τ) +
          (2 / (√5 : ℝ)) * (-n60e_s₁) * v₂ (-1 / τ)) + N₂ τ) →
      (∀ τ : ℂ, 0 < τ.im → w₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
        ((2 / (√5 : ℝ)) * n60e_s₁ * w₁ (-1 / τ) + (2 / (√5 : ℝ)) * (-n60e_s₂) * w₂ (-1 / τ)) +
          N₁ τ) →
      (∀ τ : ℂ, 0 < τ.im → w₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) *
        ((2 / (√5 : ℝ)) * (-n60e_s₂) * w₁ (-1 / τ) +
          (2 / (√5 : ℝ)) * (-n60e_s₁) * w₂ (-1 / τ)) + N₂ τ) →
      (∀ τ : ℂ, 0 < τ.im → v₁ τ = w₁ τ) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = w₂ τ)) :=
  ⟨fun _ hy hl ↦ n60e_theorem56_i hy hl, fun _ _ h₁ h₂ hl ↦ n60e_theorem56_ii h₁ h₂ hl,
    fun _ _ h₁ h₂ hl₁ hl₂ ↦ n60e_theorem56_iii h₁ h₂ hl₁ hl₂,
    fun _ _ _ h₁ h₂ hl₁ hl₂ ↦ n60e_theorem56_i_unique h₁ h₂ hl₁ hl₂,
    fun _ _ _ _ _ h₁ h₂ h₃ h₄ hl₁ hl₂ ↦ n60e_theorem56_ii_unique h₁ h₂ h₃ h₄ hl₁ hl₂,
    fun _ _ _ _ _ _ h₁ h₂ h₃ h₄ hl₁ hl₂ hl₃ hl₄ ↦
      n60e_theorem56_iii_unique h₁ h₂ h₃ h₄ hl₁ hl₂ hl₃ hl₄⟩

end MockTheta.N60
