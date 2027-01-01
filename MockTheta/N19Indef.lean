module

public import MockTheta.N19IndefA
import Mathlib.Tactic

/-!
# The `S`-law of the indefinite theta function of `5a² − 2b²`

For `Im τ > 0`, `u₁, u₂ ∈ ℂ`, `m₁, m₂ ∈ ℤ` (definitions in `MockTheta.N19IndefA`):

  `Θ(τ; u₁, u₂) = P_{m₁}(τ; u₁, u₂) + P_{m₂}(τ; u₁, −u₂) + S_{m₁,m₂}(τ; u₁, u₂)`
  (`n19_indef_S`),

where `P` is a sum of three products of a theta function and a Mordell integral and `S` is the
indefinite theta function of the dual lattice at `−1/τ`.

The proof is Zwegers' "uniqueness in the elliptic variable": the difference `D` of the two sides
is an entire function of `u₂` with `D(u₂ + 1) = D(u₂)` and `D(u₂ + 2τ) = e(u₂ + τ)D(u₂)`, hence
zero (`QSeries.AppellLerch.eq_zero_of_quasi_periodic`).

* `n19_Theta_add_two_tau`, `n19_P_add_two_tau`, `n19_S_add_two_tau`: the shift `u₂ → u₂ + 2τ`;
  the terms of `Θ` on the lines `a + b = 0` and `a − b = −1` are compensated by the functional
  equation `𝔐₀(z + τ') = e(z + τ'/2)(𝔐₀(z) − 1)` of the Mordell integral;
* `n19_poisson`: the sum of `e(−(u₁ − a)²/(10τ) + (u₂ − b)²/(4τ))` over the lattice points of
  the line `2a − 5b = i` is, by the functional equation of `jacobiTheta₂`, the combination of the
  Gaussians `𝔐₀(z + 1) − 𝔐₀(z)`; hence `D` does not depend on `m₁`, `m₂` (`n19_D_const`), and
  this gives the period `1`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N19

open QSeries.AppellLerch

lemma n19_cexp_int {a b : ℂ} (n : ℤ) (h : a = b + n * (2 * π * I)) : cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `(a, b) ↦ (a, b + 1)`. -/
def n19_shift : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight 1)

lemma n19_shift_apply (p : ℤ × ℤ) : n19_shift p = (p.1, p.2 + 1) := rfl

/-- `(a, b) ↦ (a, −b)`. -/
def n19_flip : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)

lemma n19_flip_apply (p : ℤ × ℤ) : n19_flip p = (p.1, -p.2) := rfl

/-! ### The theta functions `ϑ_k` -/

lemma n19_line_add_one (τ u₁ u₂ : ℂ) (k : ℤ) :
    n19_line τ u₁ (u₂ + 1) k = n19_line τ u₁ u₂ k := by
  unfold n19_line
  have h := jacobiTheta₂_add_left (u₁ - (u₂ + 1) + 2 * k * τ) (3 * τ)
  rw [show u₁ - (u₂ + 1) + 2 * k * τ + 1 = u₁ - u₂ + 2 * k * τ by ring] at h
  rw [← h]
  congr 1
  exact n19_cexp_int k (by ring)

lemma n19_line_add_two_tau (τ u₁ u₂ : ℂ) (k : ℤ) :
    n19_line τ u₁ (u₂ + 2 * τ) k = cexp (2 * π * I * (u₂ + τ)) * n19_line τ u₁ u₂ (k - 1) := by
  unfold n19_line
  rw [show u₁ - (u₂ + 2 * τ) + 2 * k * τ = u₁ - u₂ + 2 * ((k - 1 : ℤ) : ℂ) * τ by
    push_cast; ring, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma n19_line_neg_one (τ u₁ u₂ : ℂ) : n19_line τ u₁ u₂ (-1) =
    cexp (2 * π * I * (5 * τ + (2 * u₁ - 5 * u₂))) * n19_line τ u₁ u₂ 2 := by
  unfold n19_line
  have h1 := jacobiTheta₂_add_left' (u₁ - u₂ + 2 * ((-1 : ℤ) : ℂ) * τ) (3 * τ)
  have h2 := jacobiTheta₂_add_left' (u₁ - u₂ + 2 * ((-1 : ℤ) : ℂ) * τ + 3 * τ) (3 * τ)
  rw [h1, show u₁ - u₂ + 2 * ((-1 : ℤ) : ℂ) * τ + 3 * τ + 3 * τ =
    u₁ - u₂ + 2 * ((2 : ℤ) : ℂ) * τ by push_cast; ring] at h2
  rw [h2]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma n19_line_differentiable {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) (k : ℤ) :
    Differentiable ℂ fun u₂ ↦ n19_line τ u₁ u₂ k := by
  have hτ3 : 0 < (3 * τ).im := by simpa using hτ
  have hJ : Differentiable ℂ fun z ↦ jacobiTheta₂ z (3 * τ) :=
    fun z ↦ differentiableAt_jacobiTheta₂_fst z hτ3
  have h2 : Differentiable ℂ fun u₂ : ℂ ↦ jacobiTheta₂ (u₁ - u₂ + 2 * k * τ) (3 * τ) :=
    hJ.comp (by fun_prop)
  unfold n19_line
  exact (by fun_prop : Differentiable ℂ fun u₂ : ℂ ↦
    cexp (2 * π * I * (-(k ^ 2) * τ + k * u₂))).mul h2

/-- `ϑ_k` is the sum of the terms on the line `a − b = k`. -/
lemma n19_hasSum_line {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (k : ℤ) :
    HasSum (fun p : ℤ × ℤ ↦ if p.1 - p.2 = k then n19_tT τ u₁ u₂ p else 0)
      (n19_line τ u₁ u₂ k) := by
  have hτ3 : 0 < (3 * τ).im := by simpa using hτ
  have h := (hasSum_jacobiTheta₂_term (u₁ - u₂ + 2 * k * τ) hτ3).mul_left
    (cexp (2 * π * I * (-(k ^ 2) * τ + k * u₂)))
  have hg : Function.Injective fun a : ℤ ↦ ((a, a - k) : ℤ × ℤ) :=
    fun a b h ↦ (Prod.ext_iff.1 h).1
  rw [← hg.hasSum_iff]
  · have e : ((fun p : ℤ × ℤ ↦ if p.1 - p.2 = k then n19_tT τ u₁ u₂ p else 0) ∘
        fun a : ℤ ↦ ((a, a - k) : ℤ × ℤ)) = fun a : ℤ ↦
        cexp (2 * π * I * (-(k ^ 2) * τ + k * u₂)) *
          jacobiTheta₂_term a (u₁ - u₂ + 2 * k * τ) (3 * τ) := by
      funext a
      simp only [Function.comp, sub_sub_cancel, ite_true]
      unfold n19_tT jacobiTheta₂_term
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    exact h
  · intro p hp
    rw [ite_eq_right]
    intro h
    exact hp ⟨p.1, Prod.ext rfl (by simp only; omega)⟩

lemma n19_tT_flip (τ u₁ u₂ : ℂ) (p : ℤ × ℤ) :
    n19_tT τ u₁ (-u₂) (p.1, -p.2) = n19_tT τ u₁ u₂ p := by
  unfold n19_tT
  congr 1
  push_cast
  ring

/-- `ϑ_0(u₁, −u₂)` is the sum of the terms on the line `a + b = 0`. -/
lemma n19_hasSum_antiline {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) :
    HasSum (fun p : ℤ × ℤ ↦ if p.1 + p.2 = 0 then n19_tT τ u₁ u₂ p else 0)
      (n19_line τ u₁ (-u₂) 0) := by
  have h := n19_flip.hasSum_iff.2 (n19_hasSum_line hτ u₁ (-u₂) 0)
  have e : (fun p : ℤ × ℤ ↦ if p.1 + p.2 = 0 then n19_tT τ u₁ u₂ p else 0) =
      (fun p : ℤ × ℤ ↦ if p.1 - p.2 = 0 then n19_tT τ u₁ (-u₂) p else 0) ∘ n19_flip := by
    funext p
    simp only [Function.comp, n19_flip_apply, n19_tT_flip, sub_neg_eq_add]
  rw [e]
  exact h

/-! ### `Θ` -/

lemma n19_Theta_add_one (τ u₁ u₂ : ℂ) : n19_Theta τ u₁ (u₂ + 1) = n19_Theta τ u₁ u₂ := by
  rw [n19_Theta_eq, n19_Theta_eq]
  refine tsum_congr fun p ↦ ?_
  congr 1
  unfold n19_tT
  exact n19_cexp_int (-p.2) (by push_cast; ring)

lemma n19_cT_flip (p : ℤ × ℤ) : n19_cT (p.1, -p.2) = n19_cT p := by
  unfold n19_cT
  rw [show p.1 + -p.2 = p.1 - p.2 by ring, show p.1 - -p.2 = p.1 + p.2 by ring, add_comm]

lemma n19_Theta_neg (τ u₁ u₂ : ℂ) : n19_Theta τ u₁ (-u₂) = n19_Theta τ u₁ u₂ := by
  rw [n19_Theta_eq, n19_Theta_eq, ← n19_flip.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [n19_flip_apply, n19_cT_flip, n19_tT_flip]

lemma n19_cT_shift (a b : ℤ) : n19_cT (a, b) = n19_cT (a, b + 1) -
    (if a + (b + 1) = 0 then 1 else 0) + (if a - (b + 1) = -1 then 1 else 0) := by
  unfold n19_cT n19_sg
  dsimp only
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma n19_tT_shift (τ u₁ u₂ : ℂ) (a b : ℤ) : n19_tT τ u₁ (u₂ + 2 * τ) (a, b) =
    cexp (2 * π * I * (u₂ + τ)) * n19_tT τ u₁ u₂ (a, b + 1) := by
  unfold n19_tT
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `Θ(u₂ + 2τ) = e(u₂ + τ)·[Θ(u₂) − ϑ_0(u₁, −u₂) + ϑ_{−1}(u₁, u₂)]`. -/
lemma n19_Theta_add_two_tau {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) :
    n19_Theta τ u₁ (u₂ + 2 * τ) = cexp (2 * π * I * (u₂ + τ)) *
      (n19_Theta τ u₁ u₂ - n19_line τ u₁ (-u₂) 0 + n19_line τ u₁ u₂ (-1)) := by
  have h := ((((n19_Theta_hasSum hτ u₁ u₂).sub (n19_hasSum_antiline hτ u₁ u₂)).add
    (n19_hasSum_line hτ u₁ u₂ (-1))).mul_left (cexp (2 * π * I * (u₂ + τ))))
  have h' : HasSum (fun p : ℤ × ℤ ↦ cexp (2 * π * I * (u₂ + τ)) *
      ((n19_cT (p.1, p.2 + 1) * n19_tT τ u₁ u₂ (p.1, p.2 + 1) -
        if p.1 + (p.2 + 1) = 0 then n19_tT τ u₁ u₂ (p.1, p.2 + 1) else 0) +
        if p.1 - (p.2 + 1) = -1 then n19_tT τ u₁ u₂ (p.1, p.2 + 1) else 0)) _ :=
    n19_shift.hasSum_iff.2 h
  refine (n19_Theta_hasSum hτ u₁ (u₂ + 2 * τ)).unique ?_
  convert h' using 1
  funext p
  obtain ⟨a, b⟩ := p
  dsimp only
  rw [n19_cT_shift a b, n19_tT_shift]
  split_ifs <;> ring

/-! ### `P` -/

lemma n19_P_expand (τ u₁ u₂ : ℂ) (m : ℤ) : n19_P τ u₁ u₂ m =
    n19_line τ u₁ u₂ 0 * mordellM (2 * u₁ - 5 * u₂ + m) (30 * τ) +
    n19_line τ u₁ u₂ 1 * mordellM (2 * u₁ - 5 * u₂ + 10 * τ + m) (30 * τ) +
    n19_line τ u₁ u₂ 2 * mordellM (2 * u₁ - 5 * u₂ + 20 * τ + m) (30 * τ) := by
  unfold n19_P
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  congr 4 <;> (push_cast; ring)

lemma n19_P_add_one (τ u₁ u₂ : ℂ) (m : ℤ) :
    n19_P τ u₁ (u₂ + 1) m = n19_P τ u₁ u₂ (m - 5) := by
  unfold n19_P
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [n19_line_add_one]
  congr 2
  push_cast
  ring

lemma n19_P_differentiable {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) (m : ℤ) :
    Differentiable ℂ fun u₂ ↦ n19_P τ u₁ u₂ m := by
  have hτ' : 0 < (30 * τ).im := by simpa using hτ
  unfold n19_P
  refine Differentiable.fun_sum fun k _ ↦ ?_
  exact (n19_line_differentiable hτ u₁ k).mul
    ((differentiable_mordellM hτ').comp (by fun_prop))

/-- `P(u₂ + 2τ) = e(u₂ + τ)·[P(u₂) + ϑ_{−1}(u₁, u₂)]`. -/
lemma n19_P_add_two_tau {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m : ℤ) :
    n19_P τ u₁ (u₂ + 2 * τ) m = cexp (2 * π * I * (u₂ + τ)) *
      (n19_P τ u₁ u₂ m + n19_line τ u₁ u₂ (-1)) := by
  have hτ' : 0 < (30 * τ).im := by simpa using hτ
  have hM := mordellM_add_tau (2 * u₁ - 5 * u₂ + m - 10 * τ) hτ'
  have hl := n19_line_neg_one τ u₁ u₂
  have e : cexp (2 * π * I * (2 * u₁ - 5 * u₂ + m - 10 * τ + 30 * τ / 2)) =
      cexp (2 * π * I * (5 * τ + (2 * u₁ - 5 * u₂))) := n19_cexp_int m (by ring)
  rw [e, show 2 * u₁ - 5 * u₂ + m - 10 * τ + 30 * τ = 2 * u₁ - 5 * u₂ + 20 * τ + m by ring]
    at hM
  rw [n19_P_expand, n19_P_expand, n19_line_add_two_tau, n19_line_add_two_tau,
    n19_line_add_two_tau, show (0 : ℤ) - 1 = -1 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    show (2 : ℤ) - 1 = 1 by norm_num,
    show 2 * u₁ - 5 * (u₂ + 2 * τ) + m = 2 * u₁ - 5 * u₂ + m - 10 * τ by ring,
    show 2 * u₁ - 5 * (u₂ + 2 * τ) + 10 * τ + m = 2 * u₁ - 5 * u₂ + m by ring,
    show 2 * u₁ - 5 * (u₂ + 2 * τ) + 20 * τ + m = 2 * u₁ - 5 * u₂ + 10 * τ + m by ring]
  linear_combination (-(cexp (2 * π * I * (u₂ + τ)) * n19_line τ u₁ u₂ 2)) * hM +
    (cexp (2 * π * I * (u₂ + τ)) *
      (mordellM (2 * u₁ - 5 * u₂ + m - 10 * τ) (30 * τ) - 1)) * hl

/-- `P(u₁, −(u₂ + 2τ)) = e(u₂ + τ)·[P(u₁, −u₂) − ϑ_0(u₁, −u₂)]`. -/
lemma n19_P_neg_add_two_tau {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m : ℤ) :
    n19_P τ u₁ (-(u₂ + 2 * τ)) m = cexp (2 * π * I * (u₂ + τ)) *
      (n19_P τ u₁ (-u₂) m - n19_line τ u₁ (-u₂) 0) := by
  have h := n19_P_add_two_tau hτ u₁ (-(u₂ + 2 * τ)) m
  have hl := n19_line_add_two_tau τ u₁ (-(u₂ + 2 * τ)) 0
  rw [show -(u₂ + 2 * τ) + 2 * τ = -u₂ by ring] at h hl
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at hl
  have hE : cexp (2 * π * I * (u₂ + τ)) * cexp (2 * π * I * (-(u₂ + 2 * τ) + τ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  linear_combination (-cexp (2 * π * I * (u₂ + τ))) * h + cexp (2 * π * I * (u₂ + τ)) * hl -
    n19_P τ u₁ (-(u₂ + 2 * τ)) m * hE

/-! ### `S` -/

lemma n19_G_add_two_tau {τ : ℂ} (hτ0 : τ ≠ 0) (u₁ u₂ : ℂ) (p : ℤ × ℤ) :
    n19_G τ u₁ (u₂ + 2 * τ) p = cexp (2 * π * I * (u₂ + τ)) * n19_G τ u₁ u₂ p := by
  unfold n19_G
  rw [← Complex.exp_add]
  refine n19_cexp_int (-p.2) ?_
  push_cast
  field_simp
  ring

lemma n19_S_add_two_tau {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_S τ u₁ (u₂ + 2 * τ) m₁ m₂ = cexp (2 * π * I * (u₂ + τ)) * n19_S τ u₁ u₂ m₁ m₂ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  simp only [n19_S_eq, n19_G_add_two_tau hτ0, mul_left_comm (n19_cS _ _ _), tsum_mul_left]
  ring

lemma n19_cS_shift (m₁ m₂ : ℤ) (p : ℤ × ℤ) :
    n19_cS m₁ m₂ (p.1, p.2 + 1) = n19_cS (m₁ - 5) (m₂ + 5) p := by
  simp only [n19_cS]
  congr 3 <;> ring

lemma n19_G_shift (τ u₁ u₂ : ℂ) (p : ℤ × ℤ) :
    n19_G τ u₁ (u₂ + 1) (p.1, p.2 + 1) = n19_G τ u₁ u₂ p := by
  unfold n19_G
  congr 1
  push_cast
  ring

lemma n19_S_add_one (τ u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_S τ u₁ (u₂ + 1) m₁ m₂ = n19_S τ u₁ u₂ (m₁ - 5) (m₂ + 5) := by
  rw [n19_S_eq, n19_S_eq, ← n19_shift.tsum_eq]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [n19_shift_apply, n19_cS_shift, n19_G_shift]

lemma n19_cS_flip (m₁ m₂ : ℤ) (p : ℤ × ℤ) :
    n19_cS m₂ m₁ (p.1, -p.2) = n19_cS m₁ m₂ p := by
  simp only [n19_cS]
  rw [add_comm]
  congr 3 <;> ring

lemma n19_G_flip (τ u₁ u₂ : ℂ) (p : ℤ × ℤ) :
    n19_G τ u₁ (-u₂) (p.1, -p.2) = n19_G τ u₁ u₂ p := by
  unfold n19_G
  congr 1
  push_cast
  ring

lemma n19_S_neg (τ u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_S τ u₁ (-u₂) m₂ m₁ = n19_S τ u₁ u₂ m₁ m₂ := by
  rw [n19_S_eq, n19_S_eq, ← n19_flip.tsum_eq]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [n19_flip_apply, n19_cS_flip, n19_G_flip]

/-! ### The Poisson identity -/

/-- A sum over `ℤ` is the sum over the three classes `3a + 2k`, `k = 0, 1, 2`. -/
lemma n19_hasSum_mod3 {f : ℤ → ℂ} {s : ℤ → ℂ}
    (h : ∀ k : ℤ, HasSum (fun a : ℤ ↦ f (3 * a + 2 * k)) (s k)) :
    HasSum f (s 0 + s 1 + s 2) := by
  have g : ∀ k : ℤ, HasSum (fun m : ℤ ↦ if (m - 2 * k) % 3 = 0 then f m else 0) (s k) := by
    intro k
    have hg : Function.Injective fun a : ℤ ↦ 3 * a + 2 * k := fun a b h ↦ by
      simp only at h
      omega
    rw [← hg.hasSum_iff]
    · have e : ((fun m : ℤ ↦ if (m - 2 * k) % 3 = 0 then f m else 0) ∘
          fun a : ℤ ↦ 3 * a + 2 * k) = fun a : ℤ ↦ f (3 * a + 2 * k) := by
        funext a
        have : (3 * a + 2 * k - 2 * k) % 3 = 0 := by omega
        simp only [Function.comp, this, ite_true]
      rw [e]
      exact h k
    · intro m hm
      rw [ite_eq_right]
      intro h
      exact hm ⟨(m - 2 * k) / 3, by simp only; omega⟩
  have e : f = fun m : ℤ ↦ (if (m - 2 * 0) % 3 = 0 then f m else 0) +
      (if (m - 2 * 1) % 3 = 0 then f m else 0) + (if (m - 2 * 2) % 3 = 0 then f m else 0) := by
    funext m
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      ring
  rw [e]
  exact ((g 0).add (g 1)).add (g 2)

/-- The terms of `ϑ_k(u)·e((ζ + 10kτ − i)²/(60τ))`, `ζ = 2u₁ − 5u₂`, are the terms with
`m = 3a + 2k` of `e((ζ − i)²/(60τ))·ϑ((u₁ − u₂ − 2i)/3; τ/3)`. -/
lemma n19_line_gauss {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (i k : ℤ) :
    HasSum (fun a : ℤ ↦ cexp (2 * π * I * ((2 * u₁ - 5 * u₂ - i) ^ 2 / (60 * τ))) *
        jacobiTheta₂_term (3 * a + 2 * k) ((u₁ - u₂ - 2 * i) / 3) (τ / 3))
      (n19_line τ u₁ u₂ k *
        cexp (π * I * (2 * u₁ - 5 * u₂ + 10 * k * τ - i) ^ 2 / (30 * τ))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ3 : 0 < (3 * τ).im := by simpa using hτ
  have h := (hasSum_jacobiTheta₂_term (u₁ - u₂ + 2 * k * τ) hτ3).mul_left
    (cexp (2 * π * I * (-(k ^ 2) * τ + k * u₂)) *
      cexp (π * I * (2 * u₁ - 5 * u₂ + 10 * k * τ - i) ^ 2 / (30 * τ)))
  convert h using 1
  · funext a
    unfold jacobiTheta₂_term
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine n19_cexp_int (-(2 * a * i + k * i)) ?_
    push_cast
    field_simp
    ring
  · unfold n19_line
    ring

lemma n19_cpow_half {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    ((r : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hw), cpow_def_of_ne_zero hw,
    Complex.log_ofReal_mul hr hw, add_mul, Complex.exp_add]
  congr 1
  rw [← Real.exp_log hr, ← Real.exp_half, Real.exp_log hr, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma n19_sqrt {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * (30 * τ)) ^ (1 / 2 : ℂ) * (-I * (τ / 3)) ^ (1 / 2 : ℂ) = -(Real.sqrt 10 * τ * I) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h0 : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0
  have e1 := n19_cpow_half (r := 30) (by norm_num) h0
  have e2 := n19_cpow_half (r := 1 / 3) (by norm_num) h0
  have e3 : (-I * τ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) = -I * τ := by
    rw [← Complex.cpow_add _ _ h0]
    norm_num
  have e4 : (Real.sqrt 30 : ℂ) * (Real.sqrt (1 / 3) : ℂ) = (Real.sqrt 10 : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [show -I * (30 * τ) = ((30 : ℝ) : ℂ) * (-I * τ) by push_cast; ring,
    show -I * (τ / 3) = ((1 / 3 : ℝ) : ℂ) * (-I * τ) by push_cast; ring, e1, e2]
  linear_combination (Real.sqrt 30 : ℂ) * (Real.sqrt (1 / 3) : ℂ) * e3 - (I * τ) * e4

/-- The **Poisson identity**: the sum of `e(−(u₁ − a)²/(10τ) + (u₂ − b)²/(4τ))` over the points
`(a, b) = (3i + 5n, i + 2n)` of the line `2a − 5b = i`. -/
lemma n19_poisson {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (i : ℤ) :
    HasSum (fun n : ℤ ↦ n19_G τ u₁ u₂ (3 * i + 5 * n, i + 2 * n))
      (-(Real.sqrt 10 * τ) * ∑ k ∈ Finset.range 3, n19_line τ u₁ u₂ k *
        (I / (-I * (30 * τ)) ^ (1 / 2 : ℂ) *
          cexp (π * I * (2 * u₁ - 5 * u₂ + 10 * k * τ - i) ^ 2 / (30 * τ)))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ3 : 0 < (τ / 3).im := by
    rw [Complex.div_ofNat_im]
    positivity
  have hσ := mordell_inv_im hτ3
  set E₁ : ℂ := cexp (2 * π * I * ((2 * u₁ - 5 * u₂ - i) ^ 2 / (60 * τ))) with hE₁
  set z : ℂ := (u₁ - u₂ - 2 * i) / 3 with hz
  set A : ℂ := (-I * (30 * τ)) ^ (1 / 2 : ℂ) with hA
  set B : ℂ := (-I * (τ / 3)) ^ (1 / 2 : ℂ) with hB
  have hAB : A * B = -(Real.sqrt 10 * τ * I) := n19_sqrt hτ
  have h10 : (Real.sqrt 10 : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]
    positivity
  have hA0 : A ≠ 0 := fun h ↦ by
    rw [h, zero_mul, eq_comm, neg_eq_zero] at hAB
    exact mul_ne_zero (mul_ne_zero h10 hτ0) I_ne_zero hAB
  have hB0 : B ≠ 0 := fun h ↦ by
    rw [h, mul_zero, eq_comm, neg_eq_zero] at hAB
    exact mul_ne_zero (mul_ne_zero h10 hτ0) I_ne_zero hAB
  -- the three lines
  have hV := (n19_hasSum_mod3 (fun k ↦ n19_line_gauss hτ u₁ u₂ i k)).unique
    ((hasSum_jacobiTheta₂_term z hτ3).mul_left E₁)
  -- the functional equation
  have hF : jacobiTheta₂ z (τ / 3) = 1 / B * cexp (-π * I * z ^ 2 / (τ / 3)) *
      jacobiTheta₂ (z / (τ / 3)) (-1 / (τ / 3)) := jacobiTheta₂_functional_equation z (τ / 3)
  have hJ := (hasSum_jacobiTheta₂_term (z / (τ / 3)) hσ).mul_left
    (E₁ * cexp (-π * I * z ^ 2 / (τ / 3)))
  convert hJ using 1
  · funext n
    unfold n19_G jacobiTheta₂_term
    rw [hE₁, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hz]
    push_cast
    field_simp
    ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one,
      Int.cast_ofNat] at hV ⊢
    have e : cexp (-π * I * z ^ 2 / (τ / 3)) * jacobiTheta₂ (z / (τ / 3)) (-1 / (τ / 3)) =
        B * jacobiTheta₂ z (τ / 3) := by
      rw [hF]
      field_simp
    rw [mul_assoc E₁, e]
    have e' : -(Real.sqrt 10 * τ) * (I / A) = B := by
      field_simp
      linear_combination -hAB
    rw [← e']
    linear_combination (-(Real.sqrt 10 * τ) * (I / A)) * hV

/-! ### The difference -/

lemma n19_cS_succ (m₁ m₂ : ℤ) (p : ℤ × ℤ) : n19_cS (m₁ + 1) m₂ p - n19_cS m₁ m₂ p =
    if 2 * p.1 - 5 * p.2 = -m₁ - 1 then 1 else 0 := by
  unfold n19_cS n19_sg
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- `√10·τ·(S_{m₁+1,m₂} − S_{m₁,m₂})` is the sum over the line `2a − 5b = −m₁ − 1`. -/
lemma n19_S_succ {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    HasSum (fun n : ℤ ↦ n19_G τ u₁ u₂ (3 * (-m₁ - 1) + 5 * n, -m₁ - 1 + 2 * n))
      (Real.sqrt 10 * τ * (n19_S τ u₁ u₂ (m₁ + 1) m₂ - n19_S τ u₁ u₂ m₁ m₂)) := by
  have h := (n19_S_hasSum hτ u₁ u₂ (m₁ + 1) m₂).sub (n19_S_hasSum hτ u₁ u₂ m₁ m₂)
  rw [← mul_sub] at h
  have hg : Function.Injective fun n : ℤ ↦ ((3 * (-m₁ - 1) + 5 * n, -m₁ - 1 + 2 * n) : ℤ × ℤ) :=
    fun a b h ↦ by
      have := (Prod.ext_iff.1 h).2
      simp only at this
      omega
  have e : (fun p : ℤ × ℤ ↦ n19_cS (m₁ + 1) m₂ p * n19_G τ u₁ u₂ p -
      n19_cS m₁ m₂ p * n19_G τ u₁ u₂ p) =
      fun p : ℤ × ℤ ↦ if 2 * p.1 - 5 * p.2 = -m₁ - 1 then n19_G τ u₁ u₂ p else 0 := by
    funext p
    rw [← sub_mul, n19_cS_succ]
    split_ifs <;> ring
  rw [e, ← hg.hasSum_iff] at h
  · convert h using 1
    funext n
    have : 2 * (3 * (-m₁ - 1) + 5 * n) - 5 * (-m₁ - 1 + 2 * n) = -m₁ - 1 := by ring
    simp only [Function.comp, this, ite_true]
  · intro p hp
    rw [ite_eq_right]
    intro h
    exact hp ⟨p.1 - 2 * p.2 - (-m₁ - 1), Prod.ext (by simp only; omega) (by simp only; omega)⟩

lemma n19_P_succ {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m : ℤ) :
    n19_P τ u₁ u₂ (m + 1) - n19_P τ u₁ u₂ m =
      ∑ k ∈ Finset.range 3, n19_line τ u₁ u₂ k * (I / (-I * (30 * τ)) ^ (1 / 2 : ℂ) *
        cexp (π * I * (2 * u₁ - 5 * u₂ + 10 * k * τ - ((-m - 1 : ℤ) : ℂ)) ^ 2 / (30 * τ))) := by
  have hτ' : 0 < (30 * τ).im := by simpa using hτ
  unfold n19_P
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub]
  congr 1
  have h := mordellM_add_one (2 * u₁ - 5 * u₂ + 10 * k * τ + m) hτ'
  rw [show 2 * u₁ - 5 * u₂ + 10 * k * τ + ((m + 1 : ℤ) : ℂ) =
    2 * u₁ - 5 * u₂ + 10 * k * τ + m + 1 by push_cast; ring, h]
  congr 3
  push_cast
  ring

/-- The difference of the two sides of the `S`-law. -/
def n19_D (τ u₁ u₂ : ℂ) (m₁ m₂ : ℤ) : ℂ :=
  n19_Theta τ u₁ u₂ - n19_P τ u₁ u₂ m₁ - n19_P τ u₁ (-u₂) m₂ - n19_S τ u₁ u₂ m₁ m₂

lemma n19_D_succ {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_D τ u₁ u₂ (m₁ + 1) m₂ = n19_D τ u₁ u₂ m₁ m₂ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h10 : (Real.sqrt 10 : ℂ) * τ ≠ 0 := by
    refine mul_ne_zero ?_ hτ0
    rw [Ne, ofReal_eq_zero]
    positivity
  have h1 := (n19_S_succ hτ u₁ u₂ m₁ m₂).unique (n19_poisson hτ u₁ u₂ (-m₁ - 1))
  rw [← n19_P_succ hτ u₁ u₂ m₁] at h1
  have h2 : n19_S τ u₁ u₂ (m₁ + 1) m₂ - n19_S τ u₁ u₂ m₁ m₂ =
      -(n19_P τ u₁ u₂ (m₁ + 1) - n19_P τ u₁ u₂ m₁) :=
    mul_left_cancel₀ h10 (by rw [h1]; ring)
  unfold n19_D
  linear_combination -h2

lemma n19_D_swap (τ u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_D τ u₁ u₂ m₁ m₂ = n19_D τ u₁ (-u₂) m₂ m₁ := by
  unfold n19_D
  rw [n19_Theta_neg, neg_neg, n19_S_neg]
  ring

/-- The difference does not depend on `m₁`, `m₂`. -/
lemma n19_D_const {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_D τ u₁ u₂ m₁ m₂ = n19_D τ u₁ u₂ 0 0 := by
  have a : ∀ (v : ℂ) (n m : ℤ), n19_D τ u₁ v n m = n19_D τ u₁ v 0 m := by
    intro v n m
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [n19_D_succ hτ, ih]
    | pred n ih => rw [← ih, ← n19_D_succ hτ u₁ v (-(n : ℤ) - 1) m, sub_add_cancel]
  rw [a, n19_D_swap, a, ← n19_D_swap]

lemma n19_D_add_one {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_D τ u₁ (u₂ + 1) m₁ m₂ = n19_D τ u₁ u₂ m₁ m₂ := by
  have h := n19_P_add_one τ u₁ (-(u₂ + 1)) (m₂ + 5)
  rw [show -(u₂ + 1) + 1 = -u₂ by ring, add_sub_cancel_right] at h
  rw [n19_D_const hτ u₁ u₂ m₁ m₂, ← n19_D_const hτ u₁ u₂ (m₁ - 5) (m₂ + 5)]
  unfold n19_D
  rw [n19_Theta_add_one, n19_P_add_one, n19_S_add_one, h]

lemma n19_D_add_two_tau {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_D τ u₁ (u₂ + 2 * τ) m₁ m₂ = cexp (2 * π * I * (u₂ + τ)) * n19_D τ u₁ u₂ m₁ m₂ := by
  unfold n19_D
  rw [n19_Theta_add_two_tau hτ, n19_P_add_two_tau hτ, n19_P_neg_add_two_tau hτ,
    n19_S_add_two_tau hτ]
  ring

lemma n19_D_differentiable {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) (m₁ m₂ : ℤ) :
    Differentiable ℂ fun u₂ ↦ n19_D τ u₁ u₂ m₁ m₂ := by
  unfold n19_D
  exact (((n19_Theta_differentiable hτ u₁).sub (n19_P_differentiable hτ u₁ m₁)).sub
    ((n19_P_differentiable hτ u₁ m₂).comp differentiable_neg)).sub
    (n19_S_differentiable hτ u₁ m₁ m₂)

/-- **The `S`-law of the indefinite theta function of `5a² − 2b²`**, with the Mordell integrals
`P` and the indefinite theta function `S` of the dual lattice, for all `m₁, m₂ ∈ ℤ`. -/
theorem n19_indef_S {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    n19_Theta τ u₁ u₂ = n19_P τ u₁ u₂ m₁ + n19_P τ u₁ (-u₂) m₂ + n19_S τ u₁ u₂ m₁ m₂ := by
  have h := eq_zero_of_quasi_periodic (n19_D_differentiable hτ u₁ m₁ m₂) (ω := 2 * τ) (c := τ)
    (by simpa using hτ) (fun z ↦ n19_D_add_one hτ u₁ z m₁ m₂)
    (fun z ↦ n19_D_add_two_tau hτ u₁ z m₁ m₂) u₂
  unfold n19_D at h
  linear_combination h

end MockTheta.N19
