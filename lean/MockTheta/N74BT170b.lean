module

public import MockTheta.N74BT170a
public import MockTheta.N74BBlk
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 2: the blocks

`N = 2M`, `q = ζe^{−t}`, `F₁ = F₂ = 1/(−q)`, `d = 2k`, `e = 2l`, `a`, `c` even (so that the
exponent `E(m, n)` is an integer). For `b₁, b₂ ≥ 0` put `y_i = e^{−Nb_it} = q^{Nb_i}` and
`τ_{b₁,b₂} = q^{Q(Nb₁,Nb₂)}/((−q)_{Nb₁}(−q)_{Nb₂})`. Then

  `term(Nb₁ + c₁, Nb₂ + c₂) = τ_{b₁,b₂}·B_c(y₁, y₂, t)`,
  `B_c = s₁^{c₁}s₂^{c₂}y₁^{ac₁+bc₂+k}y₂^{bc₁+cc₂+l}q^{E(c₁,c₂)}/`
  `(Π_{j≤c₁}(1 + y₁q^j)Π_{j≤c₂}(1 + y₂q^j))`,

`Σ_c B_c` is continuous at `(x₁, x₂, 0)` with the value `x₁^k x₂^l Ξ_f(ζ)`, and
`τ_{b₁,b₂} = T_{Nb₁}(0)·T_{Nb₂}(0)·ρ` with `ρ > 0`, `T_n(0) = q^{n²}/(−q)_n`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-! ### Definitions -/

/-- `B_c(y₁, y₂, t)`. -/
def n74_b_Bc (ζ s₁ s₂ : ℂ) (a b c k l : ℤ) (c₁ c₂ : ℕ) (y₁ y₂ t : ℝ) : ℂ :=
  s₁ ^ c₁ * s₂ ^ c₂ * (y₁ : ℂ) ^ (a * c₁ + b * c₂ + k) * (y₂ : ℂ) ^ (b * c₁ + c * c₂ + l) *
    (ζ * cexp (-t)) ^ kf_E a b c (2 * k) (2 * l) c₁ c₂ /
    ((∏ j ∈ range c₁, (1 + (y₁ : ℂ) * (ζ * cexp (-t)) ^ (j + 1))) *
      ∏ j ∈ range c₂, (1 + (y₂ : ℂ) * (ζ * cexp (-t)) ^ (j + 1)))

/-- `Σ_{c₁,c₂<N} B_c(y₁, y₂, t)`, `p = (y₁, y₂, t)`. -/
def n74_b_Bsum (M : ℕ) (ζ s₁ s₂ : ℂ) (a b c k l : ℤ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M), n74_b_Bc ζ s₁ s₂ a b c k l c₁ c₂ p.1 p.2.1 p.2.2

/-- `τ_{b₁,b₂} = q^{Q(Nb₁,Nb₂)}/((−q)_{Nb₁}(−q)_{Nb₂})`. -/
def n74_b_tau2 (M : ℕ) (ζ : ℂ) (t : ℝ) (a b c : ℤ) (p : ℕ × ℕ) : ℂ :=
  n74_b_term ζ t 1 1 a b c 0 0 1 1 (2 * M * p.1, 2 * M * p.2)

/-- `E₂ = Σ_{b₁,b₂≥0} q^{Q(Nb₁,Nb₂)}/((−q)_{Nb₁}(−q)_{Nb₂})`. -/
def n74_b_E2 (M : ℕ) (ζ : ℂ) (t : ℝ) (a b c : ℤ) : ℂ := ∑' p : ℕ × ℕ, n74_b_tau2 M ζ t a b c p

/-- `x₁ = e^{−U*/N}`. -/
def n74_b_x1 (M : ℕ) (a b c : ℤ) : ℝ := Real.exp (-((n74_b_pstar a b c).1 / (2 * M : ℕ)))

/-- `x₂ = e^{−V*/N}`. -/
def n74_b_x2 (M : ℕ) (a b c : ℤ) : ℝ := Real.exp (-((n74_b_pstar a b c).2 / (2 * M : ℕ)))

/-- `Ξ_f(ζ) = Σ_{c₁,c₂<N} s₁^{c₁}s₂^{c₂}ζ^{E(c₁,c₂)}x₁^{ac₁+bc₂}x₂^{bc₁+cc₂}/
((−ζx₁; ζ)_{c₁}(−ζx₂; ζ)_{c₂})`, `d = 2k`, `e = 2l`. -/
def n74_b_Xif (M : ℕ) (ζ s₁ s₂ : ℂ) (a b c k l : ℤ) : ℂ :=
  ∑ c₁ ∈ range (2 * M), ∑ c₂ ∈ range (2 * M),
    s₁ ^ c₁ * s₂ ^ c₂ * ζ ^ kf_E a b c (2 * k) (2 * l) c₁ c₂ *
      (n74_b_x1 M a b c : ℂ) ^ (a * c₁ + b * c₂) * (n74_b_x2 M a b c : ℂ) ^ (b * c₁ + c * c₂) /
      (qPochhammer (-(ζ * n74_b_x1 M a b c)) ζ c₁ * qPochhammer (-(ζ * n74_b_x2 M a b c)) ζ c₂)

/-! ### The block identity -/

lemma n74_b_spow {s : ℂ} (hs : s = 1 ∨ s = -1) (M b c : ℕ) : s ^ (2 * M * b + c) = s ^ c := by
  rcases hs with rfl | rfl
  · simp
  · rw [pow_add, show 2 * M * b = 2 * (M * b) by ring, pow_mul]; simp

lemma n74_b_kfE_block {a b c k l : ℤ} (ha : Even a) (hc : Even c) (N b₁ b₂ c₁ c₂ : ℤ) :
    kf_E a b c (2 * k) (2 * l) (N * b₁ + c₁) (N * b₂ + c₂) =
      kf_E a b c 0 0 (N * b₁) (N * b₂) + N * b₁ * (a * c₁ + b * c₂ + k) +
        N * b₂ * (b * c₁ + c * c₂ + l) + kf_E a b c (2 * k) (2 * l) c₁ c₂ := by
  have e2 : Even (a - 2 * k) := ha.sub (even_two_mul k)
  have e3 : Even (c - 2 * l) := hc.sub (even_two_mul l)
  have h1 := kf_two_E (b := b) e2 e3 (N * b₁ + c₁) (N * b₂ + c₂)
  have h2 := kf_two_E (b := b) (d := 0) (e := 0) (by simpa using ha) (by simpa using hc)
    (N * b₁) (N * b₂)
  have h3 := kf_two_E (b := b) e2 e3 c₁ c₂
  have : 2 * kf_E a b c (2 * k) (2 * l) (N * b₁ + c₁) (N * b₂ + c₂) =
      2 * (kf_E a b c 0 0 (N * b₁) (N * b₂) + N * b₁ * (a * c₁ + b * c₂ + k) +
        N * b₂ * (b * c₁ + c * c₂ + l) + kf_E a b c (2 * k) (2 * l) c₁ c₂) := by
    rw [h1]; linear_combination -h2 - h3
  omega

/-- `q^{Nb·j} = y_b^j` for every integer `j`. -/
lemma n74_b_q_zpow_Nb {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) (b : ℕ) (j : ℤ) :
    (ζ * cexp (-t)) ^ (((2 * M * b : ℕ) : ℤ) * j) = ((n74_b_a_y M t b : ℝ) : ℂ) ^ j := by
  rw [zpow_mul, zpow_natCast, n74_b_a_q_pow_Nb hζ t b]

lemma n74_b_F_one (ζ : ℂ) (t : ℝ) (n : ℕ) :
    n74_b_F ζ t 1 n = (qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n)⁻¹ := by
  simp [n74_b_F]

/-- **The block identity.** -/
lemma n74_b_term_block {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ}
    (ht : 0 < t) {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ}
    (ha : Even a) (hc : Even c) (k l : ℤ) (b₁ b₂ c₁ c₂ : ℕ) :
    n74_b_term ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 (2 * M * b₁ + c₁, 2 * M * b₂ + c₂) =
      n74_b_tau2 M ζ t a b c (b₁, b₂) *
        n74_b_Bc ζ s₁ s₂ a b c k l c₁ c₂ (n74_b_a_y M t b₁) (n74_b_a_y M t b₂) t := by
  unfold n74_b_tau2 n74_b_term n74_b_Bc
  simp only [n74_b_F_one, n74_b_spow hs₁, n74_b_spow hs₂, one_pow, mul_one, one_mul]
  have hq0 : ζ * cexp (-t) ≠ 0 := n74_b_a_q_ne hζ hM t
  have h1 := n74_b_a_negPoch_ne hζ hM ht (2 * M * b₁)
  have h2 := n74_b_a_negPoch_ne hζ hM ht (2 * M * b₂)
  set q := ζ * cexp (-t) with hq
  have hE : kf_E a b c (2 * k) (2 * l) ((2 * M * b₁ + c₁ : ℕ) : ℤ) ((2 * M * b₂ + c₂ : ℕ) : ℤ) =
      kf_E a b c 0 0 ((2 * M * b₁ : ℕ) : ℤ) ((2 * M * b₂ : ℕ) : ℤ) +
        ((2 * M * b₁ : ℕ) : ℤ) * (a * c₁ + b * c₂ + k) +
        ((2 * M * b₂ : ℕ) : ℤ) * (b * c₁ + c * c₂ + l) + kf_E a b c (2 * k) (2 * l) c₁ c₂ := by
    have := n74_b_kfE_block (b := b) (k := k) (l := l) ha hc (2 * M) b₁ b₂ c₁ c₂
    push_cast at this ⊢; linarith
  rw [hE, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0, n74_b_q_zpow_Nb hζ, n74_b_q_zpow_Nb hζ]
  have hP : ∀ (B C : ℕ), qPochhammer (-q) q (2 * M * B + C) =
      qPochhammer (-q) q (2 * M * B) *
        ∏ j ∈ range C, (1 + ((n74_b_a_y M t B : ℝ) : ℂ) * q ^ (j + 1)) := by
    intro B C
    rw [n74_b_a_negPoch_add, ← n74_b_a_q_pow_Nb hζ t B]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← pow_add, add_assoc]
  rw [hP b₁ c₁, hP b₂ c₂]
  have hd : ∀ (B C : ℕ), ∏ j ∈ range C, (1 + ((n74_b_a_y M t B : ℝ) : ℂ) * q ^ (j + 1)) ≠ 0 := by
    intro B C
    have := n74_b_a_negPoch_ne hζ hM ht (2 * M * B + C)
    rw [hP] at this
    exact right_ne_zero_of_mul this
  have h3 := hd b₁ c₁
  have h4 := hd b₂ c₂
  field_simp

/-! ### Regrouping by blocks -/

/-- A summable double series is the sum of its `N × N` blocks. -/
lemma n74_b_hasSum_blocks2 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    [RegularSpace α] {f : ℕ × ℕ → α} (hf : Summable f) {N : ℕ} (hN : 0 < N) :
    HasSum (fun b : ℕ × ℕ ↦ ∑ c₁ ∈ range N, ∑ c₂ ∈ range N, f (N * b.1 + c₁, N * b.2 + c₂))
      (∑' p, f p) := by
  have : NeZero N := ⟨hN.ne'⟩
  set e : (ℕ × ℕ) × (Fin N × Fin N) ≃ ℕ × ℕ :=
    (Equiv.prodProdProdComm ℕ ℕ (Fin N) (Fin N)).trans
      ((Nat.divModEquiv N).symm.prodCongr (Nat.divModEquiv N).symm)
  have h1 : HasSum (f ∘ e) (∑' p, f p) := e.hasSum_iff.2 hf.hasSum
  refine h1.prod_fiberwise fun b ↦ ?_
  have := hasSum_fintype (fun c : Fin N × Fin N ↦ (f ∘ e) (b, c))
  convert this using 1
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun c₁ ↦ ∑ c₂ ∈ range N,
    f (N * b.1 + c₁, N * b.2 + c₂)) N]
  refine Fintype.sum_congr _ _ fun c₁ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun c₂ ↦ f (N * b.1 + c₁, N * b.2 + c₂)) N]
  refine Fintype.sum_congr _ _ fun c₂ ↦ ?_
  simp [e, Function.comp_def, Nat.divModEquiv_symm_apply, mul_comm]

/-! ### The block constant -/

lemma n74_b_Bc_cont {ζ s₁ s₂ : ℂ} (a b c k l : ℤ) (c₁ c₂ : ℕ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂)
    (hden : (∏ j ∈ range c₁, (1 + (x₁ : ℂ) * (ζ * cexp (-((0 : ℝ) : ℂ))) ^ (j + 1))) *
      ∏ j ∈ range c₂, (1 + (x₂ : ℂ) * (ζ * cexp (-((0 : ℝ) : ℂ))) ^ (j + 1)) ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ n74_b_Bc ζ s₁ s₂ a b c k l c₁ c₂ p.1 p.2.1 p.2.2)
      (x₁, x₂, 0) := by
  unfold n74_b_Bc
  have hq : ∀ p : ℝ × ℝ × ℝ, ζ * cexp (-(p.2.2 : ℂ)) ≠ 0 ∨ ζ = 0 := by
    intro p
    by_cases h : ζ = 0
    · exact Or.inr h
    · exact Or.inl (mul_ne_zero h (Complex.exp_ne_zero _))
  refine ContinuousAt.div ?_ (by fun_prop) hden
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_) ?_
  · exact ((Complex.continuous_ofReal.comp continuous_fst).continuousAt).zpow₀ _
      (Or.inl (by simpa using hx₁.ne'))
  · exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).continuousAt).zpow₀
      _ (Or.inl (by simpa using hx₂.ne'))
  · by_cases h : ζ = 0
    · subst h
      simp only [zero_mul]
      exact continuousAt_const
    · refine ContinuousAt.zpow₀ (by fun_prop) _ (Or.inl ?_)
      exact mul_ne_zero h (Complex.exp_ne_zero _)

/-- `Σ_c B_c(x₁, x₂, 0) = x₁^k x₂^l Ξ_f(ζ)` for any `x₁, x₂ > 0`. -/
lemma n74_b_Bsum_zero (M : ℕ) (ζ s₁ s₂ : ℂ) (a b c k l : ℤ) :
    n74_b_Bsum M ζ s₁ s₂ a b c k l (n74_b_x1 M a b c, n74_b_x2 M a b c, 0) =
      (n74_b_x1 M a b c : ℂ) ^ k * (n74_b_x2 M a b c : ℂ) ^ l * n74_b_Xif M ζ s₁ s₂ a b c k l := by
  have h1 : (n74_b_x1 M a b c : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.exp_pos _).ne'
  have h2 : (n74_b_x2 M a b c : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.exp_pos _).ne'
  unfold n74_b_Bsum n74_b_Xif
  rw [mul_sum]
  refine sum_congr rfl fun c₁ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c₂ _ ↦ ?_
  unfold n74_b_Bc
  simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
  have hP : ∀ (x : ℂ) (n : ℕ),
      ∏ j ∈ range n, (1 + x * ζ ^ (j + 1)) = qPochhammer (-(ζ * x)) ζ n := by
    intro x n
    unfold qPochhammer
    refine prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hP, hP, zpow_add₀ h1, zpow_add₀ h2]
  ring

/-! ### `τ` and the fifth-order blocks -/

lemma n74_b_q_zpow_real {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) {X : ℤ}
    (hX : ((2 * M : ℕ) : ℤ) ∣ X) :
    (ζ * cexp (-t)) ^ X = ((Real.exp (-(t * X)) : ℝ) : ℂ) := by
  rw [mul_zpow, (hζ.zpow_eq_one_iff_dvd X).2 (by exact_mod_cast hX), one_mul,
    ← Complex.exp_int_mul, Complex.ofReal_exp]
  push_cast; ring_nf

/-- `τ_{b₁,b₂} = T_{Nb₁}(0)·T_{Nb₂}(0)·ρ` with `ρ > 0`. -/
lemma n74_b_tau2_eq {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ)
    {a b c : ℤ} (ha : Even a) (hc : Even c) (b₁ b₂ : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ n74_b_tau2 M ζ t a b c (b₁, b₂) =
      n57c_T ζ t 0 (2 * M * b₁) * n57c_T ζ t 0 (2 * M * b₂) * (ρ : ℂ) := by
  obtain ⟨α, hα⟩ := ha
  obtain ⟨γ, hγ⟩ := hc
  set X : ℤ := kf_E a b c 0 0 ((2 * M * b₁ : ℕ) : ℤ) ((2 * M * b₂ : ℕ) : ℤ) -
    ((2 * M * b₁ : ℕ) : ℤ) ^ 2 - ((2 * M * b₂ : ℕ) : ℤ) ^ 2 with hX
  have hdvd : ((2 * M : ℕ) : ℤ) ∣ X := by
    have h2 := kf_two_E (a := a) (b := b) (c := c) (d := 0) (e := 0)
      (by rw [hα]; simp) (by rw [hγ]; simp) ((2 * M * b₁ : ℕ) : ℤ) ((2 * M * b₂ : ℕ) : ℤ)
    refine ⟨2 * M * ((α - 1) * b₁ ^ 2 + b * b₁ * b₂ + (γ - 1) * b₂ ^ 2), ?_⟩
    rw [hX]
    have : kf_E a b c 0 0 ((2 * M * b₁ : ℕ) : ℤ) ((2 * M * b₂ : ℕ) : ℤ) =
        (2 * M) * ((2 * M) * (α * b₁ ^ 2 + b * b₁ * b₂ + γ * b₂ ^ 2)) := by
      rw [hα, hγ] at h2 ⊢; push_cast at h2 ⊢; linarith
    rw [this]; push_cast; ring
  refine ⟨Real.exp (-(t * X)), Real.exp_pos _, ?_⟩
  have hq0 : ζ * cexp (-t) ≠ 0 := n74_b_a_q_ne hζ hM t
  rw [← n74_b_q_zpow_real hζ t hdvd]
  unfold n74_b_tau2 n74_b_term n57c_T
  simp only [n74_b_F_one, one_pow, mul_one, one_mul]
  rw [hX, zpow_sub₀ hq0, zpow_sub₀ hq0]
  have e1 : (ζ * cexp (-t)) ^ (((2 * M * b₁ : ℕ) : ℤ) ^ 2) =
      (ζ * cexp (-t)) ^ ((2 * M * b₁) ^ 2 + 0 * (2 * M * b₁)) := by
    rw [← zpow_natCast]; push_cast; ring_nf
  have e2 : (ζ * cexp (-t)) ^ (((2 * M * b₂ : ℕ) : ℤ) ^ 2) =
      (ζ * cexp (-t)) ^ ((2 * M * b₂) ^ 2 + 0 * (2 * M * b₂)) := by
    rw [← zpow_natCast]; push_cast; ring_nf
  rw [e1, e2]
  have h3 : (ζ * cexp (-t)) ^ ((2 * M * b₁) ^ 2 + 0 * (2 * M * b₁)) ≠ 0 := pow_ne_zero _ hq0
  have h4 : (ζ * cexp (-t)) ^ ((2 * M * b₂) ^ 2 + 0 * (2 * M * b₂)) ≠ 0 := pow_ne_zero _ hq0
  field_simp

end MockTheta.N74
