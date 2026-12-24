module

public import MockTheta.N75JT189b
import Mathlib.Tactic

/-!
# v181 Theorem 189, part 3: the blocks, the constant `Ξ⁺(ζ)` and the phases

* Inside a block (`n75_j_term_block`): with `y_i = e^{−Nk_it}` and `0 ≤ r, ν < N`,
  `τ_{Nk+r,Nl+ν} = τ_{Nk,Nl}·B_{r,ν}(y₁, y₂, t)`,
  `B_{r,ν} = y₁^{ar+bν}y₂^{br+cν}q^{E(r,ν)}Π_{j≤r}(1 + y₁q^j)Π_{j≤ν}(1 + y₂q^j)`;
  `W = Σ_{r,ν<N} B_{r,ν}` is continuous at `(x₁, x₂, 0)` with the value `Ξ⁺(ζ)`
  (`n75_j_W_cont`, `n75_j_W_zero`).
* From block to block: `τ_{Nk,Nl} = β_{Nk}β_{Nl}·ρ` with `ρ > 0` (`n75_j_term_N`), and the phase of
  `β_{Nk}` moves by `O(t)` per block (`N75.n75_d_phase_drift`, from `Π_{j≤N}(1 + yζ^j) = 1 + y^N`);
  so in a window of width `ε ≤ 2^{−N−4}` around any point the phases of the `τ_{Nk,Nl}` lie within
  `1/2` of one unit (`n75_j_phase2`).
-/

@[expose] public section

open Finset Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.K159

/-- `y_k = e^{−Nkt} = q^{Nk}`. -/
def n75_j_y (N : ℕ) (t : ℝ) (k : ℕ) : ℝ := Real.exp (-(((N * k : ℕ) : ℝ) * t))

/-- The block factor `B_{r,ν}(y₁, y₂, t)`. -/
def n75_j_Bc (ζ : ℂ) (a b c d e : ℤ) (r ν : ℕ) (y₁ y₂ t : ℝ) : ℂ :=
  (y₁ : ℂ) ^ (a * r + b * ν) * (y₂ : ℂ) ^ (b * r + c * ν) *
    (ζ * cexp (-t)) ^ kf_E a b c d e r ν *
    ((∏ j ∈ range r, (1 + (y₁ : ℂ) * (ζ * cexp (-t)) ^ (j + 1))) *
      ∏ j ∈ range ν, (1 + (y₂ : ℂ) * (ζ * cexp (-t)) ^ (j + 1)))

/-- `W(y₁, y₂, t) = Σ_{r,ν<N} B_{r,ν}(y₁, y₂, t)`, `p = (y₁, y₂, t)`. -/
def n75_j_W (N : ℕ) (ζ : ℂ) (a b c d e : ℤ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ∑ r ∈ range N, ∑ ν ∈ range N, n75_j_Bc ζ a b c d e r ν p.1 p.2.1 p.2.2

/-- `Ξ⁺(ζ) = Σ_{r,ν<N} ζ^{E(r,ν)}x₁^{ar+bν}x₂^{br+cν}(−ζx₁; ζ)_r(−ζx₂; ζ)_ν`. -/
def n75_j_Xi (N : ℕ) (ζ : ℂ) (a b c d e : ℤ) : ℂ :=
  ∑ r ∈ range N, ∑ ν ∈ range N, ζ ^ kf_E a b c d e r ν *
    (n75_j_x1 N a b c : ℂ) ^ (a * r + b * ν) * (n75_j_x2 N a b c : ℂ) ^ (b * r + c * ν) *
    (qPochhammer (-(ζ * n75_j_x1 N a b c)) ζ r * qPochhammer (-(ζ * n75_j_x2 N a b c)) ζ ν)

/-! ### The block identity -/

lemma n75_j_kfE_block {a b c d e : ℤ} (had : Even (a + d)) (hce : Even (c + e))
    (M b₁ b₂ c₁ c₂ : ℤ) :
    kf_E a b c d e (M * b₁ + c₁) (M * b₂ + c₂) =
      kf_E a b c d e (M * b₁) (M * b₂) + M * b₁ * (a * c₁ + b * c₂) +
        M * b₂ * (b * c₁ + c * c₂) + kf_E a b c d e c₁ c₂ := by
  have h1 := n75_j_kfE (b := b) had hce (M * b₁ + c₁) (M * b₂ + c₂)
  have h2 := n75_j_kfE (b := b) had hce (M * b₁) (M * b₂)
  have h3 := n75_j_kfE (b := b) had hce c₁ c₂
  have : 2 * kf_E a b c d e (M * b₁ + c₁) (M * b₂ + c₂) =
      2 * (kf_E a b c d e (M * b₁) (M * b₂) + M * b₁ * (a * c₁ + b * c₂) +
        M * b₂ * (b * c₁ + c * c₂) + kf_E a b c d e c₁ c₂) := by
    rw [h1]; linear_combination -h2 - h3
  omega

lemma n75_j_q_pow_N {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (k : ℕ) :
    (ζ * cexp (-t)) ^ (N * k) = ((n75_j_y N t k : ℝ) : ℂ) := by
  rw [n57c_q_pow, pow_mul, hζ.pow_eq_one, one_pow, one_mul, n75_j_y]

lemma n75_j_q_zpow_N {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (t : ℝ) (k : ℕ) (j : ℤ) :
    (ζ * cexp (-t)) ^ (((N * k : ℕ) : ℤ) * j) = ((n75_j_y N t k : ℝ) : ℂ) ^ j := by
  rw [zpow_mul, zpow_natCast, n75_j_q_pow_N hζ t k]

lemma n75_j_term_unfold (ζ : ℂ) (t : ℝ) (a b c d e : ℤ) (m n : ℕ) :
    n75_j_term ζ t a b c d e (m, n) = (ζ * cexp (-t)) ^ kf_E a b c d e m n *
      qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) m *
      qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n := by
  simp [n75_j_term, n74_b_term, n74_b_F]

/-- **The block identity.** -/
lemma n75_j_term_block {N : ℕ} {ζ : ℂ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (had : Even (a + d)) (hce : Even (c + e)) (t : ℝ) (b₁ b₂ c₁ c₂ : ℕ) :
    n75_j_term ζ t a b c d e (N * b₁ + c₁, N * b₂ + c₂) =
      n75_j_term ζ t a b c d e (N * b₁, N * b₂) *
        n75_j_Bc ζ a b c d e c₁ c₂ (n75_j_y N t b₁) (n75_j_y N t b₂) t := by
  rw [n75_j_term_unfold, n75_j_term_unfold]
  unfold n75_j_Bc
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  set q := ζ * cexp (-t) with hq
  have hq0 : q ≠ 0 := mul_ne_zero hζ0 (Complex.exp_ne_zero _)
  have hE : kf_E a b c d e ((N * b₁ + c₁ : ℕ) : ℤ) ((N * b₂ + c₂ : ℕ) : ℤ) =
      kf_E a b c d e ((N * b₁ : ℕ) : ℤ) ((N * b₂ : ℕ) : ℤ) +
        ((N * b₁ : ℕ) : ℤ) * (a * c₁ + b * c₂) +
        ((N * b₂ : ℕ) : ℤ) * (b * c₁ + c * c₂) + kf_E a b c d e c₁ c₂ := by
    have := n75_j_kfE_block (b := b) had hce N b₁ b₂ c₁ c₂
    push_cast at this ⊢; linarith
  rw [hE, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0, n75_j_q_zpow_N hζ, n75_j_q_zpow_N hζ]
  have hP : ∀ (B C : ℕ), qPochhammer (-q) q (N * B + C) =
      qPochhammer (-q) q (N * B) *
        ∏ j ∈ range C, (1 + ((n75_j_y N t B : ℝ) : ℂ) * q ^ (j + 1)) := by
    intro B C
    rw [n74_b_a_negPoch_add, ← n75_j_q_pow_N hζ t B]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← pow_add, add_assoc]
  rw [hP b₁ c₁, hP b₂ c₂]
  ring

/-! ### The block constant -/

lemma n75_j_Bc_cont {ζ : ℂ} (hζ0 : ζ ≠ 0) (a b c d e : ℤ) (r ν : ℕ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ n75_j_Bc ζ a b c d e r ν p.1 p.2.1 p.2.2) (x₁, x₂, 0) := by
  unfold n75_j_Bc
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) (by fun_prop)
  · exact ((Complex.continuous_ofReal.comp continuous_fst).continuousAt).zpow₀ _
      (Or.inl (by simpa using hx₁.ne'))
  · exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousAt).zpow₀
      _ (Or.inl (by simpa using hx₂.ne'))
  · exact ContinuousAt.zpow₀ (by fun_prop) _ (Or.inl (mul_ne_zero hζ0 (Complex.exp_ne_zero _)))

lemma n75_j_W_cont {ζ : ℂ} (hζ0 : ζ ≠ 0) (N : ℕ) (a b c d e : ℤ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) : ContinuousAt (n75_j_W N ζ a b c d e) (x₁, x₂, 0) := by
  unfold n75_j_W
  exact tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun ν _ ↦
    n75_j_Bc_cont hζ0 a b c d e r ν hx₁ hx₂

/-- `W(x₁, x₂, 0) = Ξ⁺(ζ)`. -/
lemma n75_j_W_zero (N : ℕ) (ζ : ℂ) (a b c d e : ℤ) :
    n75_j_W N ζ a b c d e (n75_j_x1 N a b c, n75_j_x2 N a b c, 0) = n75_j_Xi N ζ a b c d e := by
  unfold n75_j_W n75_j_Xi
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun ν _ ↦ ?_
  unfold n75_j_Bc
  simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
  have hP : ∀ (x : ℂ) (n : ℕ),
      ∏ j ∈ range n, (1 + x * ζ ^ (j + 1)) = qPochhammer (-(ζ * x)) ζ n := by
    intro x n
    unfold qPochhammer
    refine prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hP, hP]
  ring

/-! ### Phases -/

/-- `τ_{Nk,Nl} = β_{Nk}^{(a,d)}·β_{Nl}^{(c,e)}·ρ` with `ρ > 0`. -/
lemma n75_j_term_N {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (had : Even (a + d)) (hce : Even (c + e)) (t : ℝ) (k l : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ n75_j_term ζ t a b c d e (N * k, N * l) =
      n75_d_beta180 ζ a d t (N * k) * n75_d_beta180 ζ c e t (N * l) * (ρ : ℂ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  refine ⟨Real.exp (-t) ^ (b * ((N * k : ℕ) : ℤ) * ((N * l : ℕ) : ℤ)),
    zpow_pos (Real.exp_pos _) _, ?_⟩
  rw [n75_j_term_eq hζ0 had hce, mul_zpow]
  have h1 : ζ ^ (b * ((N * k : ℕ) : ℤ) * ((N * l : ℕ) : ℤ)) = 1 := by
    rw [show b * ((N * k : ℕ) : ℤ) * ((N * l : ℕ) : ℤ) = (N : ℤ) * (b * k * (N * l)) by
      push_cast; ring, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [h1, one_mul, Complex.ofReal_zpow]

/-- The phases of the `β_{Nk}` in a window of width `ε ≤ 2^{−N−4}`. -/
lemma n75_j_phase1 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) {u₀ ε t : ℝ} (ht : 0 < t) (hε : 2 ^ (N + 4) * ε ≤ 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ k : ℕ, |(N : ℝ) ^ 2 * k * t - u₀| ≤ ε →
      ‖n75_d_unit (n75_d_beta180 ζ c e t (N * k)) - v‖ ≤ 1 / 4 := by
  classical
  by_cases hex : ∃ k : ℕ, |(N : ℝ) ^ 2 * k * t - u₀| ≤ ε
  swap
  · exact ⟨1, by simp, fun k hk ↦ absurd ⟨k, hk⟩ hex⟩
  set k₀ := Nat.find hex
  have hk₀ : |(N : ℝ) ^ 2 * k₀ * t - u₀| ≤ ε := Nat.find_spec hex
  refine ⟨n75_d_unit (n75_d_beta180 ζ c e t (N * k₀)),
    n75_d_norm_unit (n75_d_beta180_ne hN hζ c e ht _), fun k hk ↦ ?_⟩
  have hle : k₀ ≤ k := Nat.find_min' hex hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine (n75_d_phase_drift hN hζ hce ht k₀ j).trans ?_
  have hj : (j : ℝ) * ((N : ℝ) ^ 2 * t) ≤ 2 * ε := by
    have h1 := (abs_le.1 hk₀).1
    have h2 := (abs_le.1 hk).2
    push_cast at h2
    nlinarith
  have e : (j : ℝ) * (2 ^ (N + 1) * N ^ 2 * t) = 2 ^ (N + 1) * ((j : ℝ) * ((N : ℝ) ^ 2 * t)) := by
    ring
  rw [e]
  have h2 : (2 : ℝ) ^ (N + 4) = 2 ^ (N + 1) * 8 := by
    rw [show N + 4 = (N + 1) + 3 by ring, pow_add]; norm_num
  have h3 : (0 : ℝ) ≤ 2 ^ (N + 1) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hj h3
  rw [h2] at hε
  linarith

/-- The window `|N²k t − U₀| ≤ ε`, `|N²l t − V₀| ≤ ε`. -/
def n75_j_inW (N : ℕ) (U₀ V₀ ε t : ℝ) (p : ℕ × ℕ) : Prop :=
  |(N : ℝ) ^ 2 * p.1 * t - U₀| ≤ ε ∧ |(N : ℝ) ^ 2 * p.2 * t - V₀| ≤ ε

/-- **The phases in the window**: within `1/2` of one unit. -/
lemma n75_j_phase2 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (had : Even (a + d)) (hce : Even (c + e)) {U₀ V₀ ε t : ℝ} (ht : 0 < t)
    (hε : 2 ^ (N + 4) * ε ≤ 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ p : ℕ × ℕ, n75_j_inW N U₀ V₀ ε t p →
      n75_j_term ζ t a b c d e (N * p.1, N * p.2) ≠ 0 →
      ‖n75_j_term ζ t a b c d e (N * p.1, N * p.2) /
        (‖n75_j_term ζ t a b c d e (N * p.1, N * p.2)‖ : ℂ) - v‖ ≤ 1 / 2 := by
  obtain ⟨v₁, hv₁, h₁⟩ := n75_j_phase1 hN hζ had (u₀ := U₀) ht hε
  obtain ⟨v₂, hv₂, h₂⟩ := n75_j_phase1 hN hζ hce (u₀ := V₀) ht hε
  refine ⟨v₁ * v₂, by rw [norm_mul, hv₁, hv₂, one_mul], fun p hp _ ↦ ?_⟩
  have hu₁ := h₁ p.1 hp.1
  have hu₂ := h₂ p.2 hp.2
  obtain ⟨ρ, hρ, he⟩ := n75_j_term_N hN.pos hζ (b := b) had hce t p.1 p.2
  have hT₁ := n75_d_beta180_ne hN hζ a d ht (N * p.1)
  have hT₂ := n75_d_beta180_ne hN hζ c e ht (N * p.2)
  have hu : n75_j_term ζ t a b c d e (N * p.1, N * p.2) /
      (‖n75_j_term ζ t a b c d e (N * p.1, N * p.2)‖ : ℂ) =
      n75_d_unit (n75_d_beta180 ζ a d t (N * p.1)) *
        n75_d_unit (n75_d_beta180 ζ c e t (N * p.2)) := by
    have := n74_b_unit_mul_real hρ hT₁ hT₂
    rw [← he] at this
    exact this
  rw [hu]
  have e : n75_d_unit (n75_d_beta180 ζ a d t (N * p.1)) *
      n75_d_unit (n75_d_beta180 ζ c e t (N * p.2)) - v₁ * v₂ =
      (n75_d_unit (n75_d_beta180 ζ a d t (N * p.1)) - v₁) *
        n75_d_unit (n75_d_beta180 ζ c e t (N * p.2)) +
        v₁ * (n75_d_unit (n75_d_beta180 ζ c e t (N * p.2)) - v₂) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n75_d_norm_unit hT₂, hv₁, mul_one, one_mul]
  linarith

end MockTheta.N75
