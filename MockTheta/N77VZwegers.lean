module

public import MockTheta.N77VCone
import Mathlib.Tactic

/-!
# Zwegers' indefinite theta series of signature `(n − 1, 1)` are theta series over positive cones

For a real symmetric matrix `A` (`B(x, y) = Σᵢⱼ Aᵢⱼxᵢyⱼ`, `Q(x) = B(x, x)/2`) of signature
`(n − 1, 1)`, `c₁`, `c₂` with `Q(cᵢ) < 0` in the same component of the negative cone
(`B(c₁, c₂) < 0`), and `a`, `b ∈ ℝⁿ`, Zwegers' holomorphic indefinite theta series (thesis,
Ch. 2) is

`ϑ(X) = Σ_{ν∈ℤⁿ} ½(sgn B(c₁, ν + a) − sgn B(c₂, ν + a))·e(B(ν + a, b))·e(X·Q(ν + a))`.

`n77_vv_zwegers_coneTheta`: it lies in `n77_vv_coneThetaK n` (`N77VCone`), so it grows at most
polynomially in `1/Im X`. Two ingredients: `Q(y) > 0` on the closed cone
`B(c₁, y) ≥ 0 ≥ B(c₂, y)`, `y ≠ 0` (`n77_vv_cone_pos`: `y` is orthogonal to the negative vector
`−B(c₂, y)c₁ + B(c₁, y)c₂`), and `Q(y) ≥ ε₀|y|²` there by compactness of the unit sphere
(`n77_vv_cone_unif`).

Signature `(n − 1, 1)` is used in the form `n77_vv_lorentz`: `A` is symmetric and `Q` is positive
on `z^⊥ ∖ {0}` for every `z` with `Q(z) < 0`. For a nondegenerate form with a negative vector this
is equivalent to signature `(n − 1, 1)`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- The bilinear form `B(x, y) = Σᵢⱼ Aᵢⱼxᵢyⱼ`. -/
def n77_vv_B {n : ℕ} (A : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * y j

/-- The quadratic form `Q(x) = B(x, x)/2`. -/
def n77_vv_Q {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ := n77_vv_B A x x / 2

/-- Signature `(n − 1, 1)`: `A` is symmetric, and `Q(y) > 0` for every `y ≠ 0` orthogonal to a
vector `z` with `Q(z) < 0`. -/
def n77_vv_lorentz {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧
    ∀ z y : Fin n → ℝ, n77_vv_Q A z < 0 → n77_vv_B A z y = 0 → y ≠ 0 → 0 < n77_vv_Q A y

/-- Zwegers' holomorphic indefinite theta series
`Σ_{ν∈ℤⁿ} ½(sgn B(c₁, ν + a) − sgn B(c₂, ν + a))·e(B(ν + a, b))·e(X·Q(ν + a))`. -/
def n77_vv_zwegers {n : ℕ} (A : Fin n → Fin n → ℝ) (a b c₁ c₂ : Fin n → ℝ) (X : ℂ) : ℂ :=
  ∑' ν : Fin n → ℤ,
    (((Real.sign (n77_vv_B A c₁ (fun i ↦ ν i + a i)) -
      Real.sign (n77_vv_B A c₂ (fun i ↦ ν i + a i))) / 2 : ℝ) : ℂ) *
    cexp (2 * π * I * (n77_vv_B A (fun i ↦ ν i + a i) b : ℝ)) *
    cexp (2 * π * I * X * (n77_vv_Q A (fun i ↦ ν i + a i) : ℝ))

/-! ### Algebra of `B` and `Q` -/

lemma n77_vv_B_add_left {n : ℕ} (A : Fin n → Fin n → ℝ) (x x' y : Fin n → ℝ) :
    n77_vv_B A (x + x') y = n77_vv_B A x y + n77_vv_B A x' y := by
  simp only [n77_vv_B, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma n77_vv_B_smul_left {n : ℕ} (A : Fin n → Fin n → ℝ) (t : ℝ) (x y : Fin n → ℝ) :
    n77_vv_B A (t • x) y = t * n77_vv_B A x y := by
  simp only [n77_vv_B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma n77_vv_B_smul_right {n : ℕ} (A : Fin n → Fin n → ℝ) (t : ℝ) (x y : Fin n → ℝ) :
    n77_vv_B A x (t • y) = t * n77_vv_B A x y := by
  simp only [n77_vv_B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma n77_vv_B_symm {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x y : Fin n → ℝ) : n77_vv_B A x y = n77_vv_B A y x := by
  simp only [n77_vv_B]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA]; ring

lemma n77_vv_B_add_right {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x y y' : Fin n → ℝ) : n77_vv_B A x (y + y') = n77_vv_B A x y + n77_vv_B A x y' := by
  rw [n77_vv_B_symm hA, n77_vv_B_add_left, n77_vv_B_symm hA y, n77_vv_B_symm hA y']

lemma n77_vv_Q_smul {n : ℕ} (A : Fin n → Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    n77_vv_Q A (t • x) = t ^ 2 * n77_vv_Q A x := by
  simp only [n77_vv_Q, n77_vv_B_smul_left, n77_vv_B_smul_right]; ring

/-- `Q(αc₁ + βc₂) = α²Q(c₁) + β²Q(c₂) + αβB(c₁, c₂)`. -/
lemma n77_vv_Q_comb {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (α β : ℝ) (c₁ c₂ : Fin n → ℝ) :
    n77_vv_Q A (α • c₁ + β • c₂) =
      α ^ 2 * n77_vv_Q A c₁ + β ^ 2 * n77_vv_Q A c₂ + α * β * n77_vv_B A c₁ c₂ := by
  simp only [n77_vv_Q, n77_vv_B_add_left, n77_vv_B_add_right hA, n77_vv_B_smul_left,
    n77_vv_B_smul_right, n77_vv_B_symm hA c₂ c₁]
  ring

/-! ### Positivity on the cone -/

/-- `Q(y) > 0` for `y ≠ 0` with `B(c₁, y) ≥ 0 ≥ B(c₂, y)`. -/
theorem n77_vv_cone_pos {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : n77_vv_lorentz A)
    {c₁ c₂ : Fin n → ℝ} (h₁ : n77_vv_Q A c₁ < 0) (h₂ : n77_vv_Q A c₂ < 0)
    (h₁₂ : n77_vv_B A c₁ c₂ < 0) {y : Fin n → ℝ} (hy : y ≠ 0)
    (hy₁ : 0 ≤ n77_vv_B A c₁ y) (hy₂ : n77_vv_B A c₂ y ≤ 0) : 0 < n77_vv_Q A y := by
  obtain ⟨hs, hL⟩ := hA
  set α := -n77_vv_B A c₂ y
  set β := n77_vv_B A c₁ y
  have hα : 0 ≤ α := by simp only [α]; linarith
  rcases eq_or_lt_of_le hα with hα0 | hα0
  · rcases eq_or_lt_of_le hy₁ with hβ0 | hβ0
    · exact hL c₁ y h₁ hβ0.symm hy
    · -- `α = 0`, `β > 0`: `y ⊥ c₂`
      exact hL c₂ y h₂ (by simp only [α] at hα0; linarith) hy
  · have hz : n77_vv_Q A (α • c₁ + β • c₂) < 0 := by
      rw [n77_vv_Q_comb hs]
      have : α * β * n77_vv_B A c₁ c₂ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hy₁) h₁₂.le
      nlinarith [sq_nonneg β, pow_pos hα0 2]
    refine hL _ y hz ?_ hy
    rw [n77_vv_B_add_left, n77_vv_B_smul_left, n77_vv_B_smul_left]
    simp only [α, β]; ring

lemma n77_vv_B_cont {n : ℕ} (A : Fin n → Fin n → ℝ) (c : Fin n → ℝ) :
    Continuous fun y : Fin n → ℝ ↦ n77_vv_B A c y := by
  unfold n77_vv_B; fun_prop

lemma n77_vv_Q_cont {n : ℕ} (A : Fin n → Fin n → ℝ) :
    Continuous fun y : Fin n → ℝ ↦ n77_vv_Q A y := by
  unfold n77_vv_Q n77_vv_B; fun_prop

/-- Uniform positivity: `Q(y) ≥ ε₀·Σᵢyᵢ²` on the closed cone `B(c₁, y) ≥ 0 ≥ B(c₂, y)`. -/
theorem n77_vv_cone_unif {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : n77_vv_lorentz A)
    {c₁ c₂ : Fin n → ℝ} (h₁ : n77_vv_Q A c₁ < 0) (h₂ : n77_vv_Q A c₂ < 0)
    (h₁₂ : n77_vv_B A c₁ c₂ < 0) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ y : Fin n → ℝ,
      0 ≤ n77_vv_B A c₁ y → n77_vv_B A c₂ y ≤ 0 → ε₀ * ∑ i, y i ^ 2 ≤ n77_vv_Q A y := by
  set S : Set (Fin n → ℝ) := {y | ∑ i, y i ^ 2 = 1 ∧ 0 ≤ n77_vv_B A c₁ y ∧ n77_vv_B A c₂ y ≤ 0}
  have hSc : IsCompact S := by
    have hbox : IsCompact (Set.pi univ fun _ : Fin n ↦ Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) (IsClosed.inter
        (isClosed_le continuous_const (n77_vv_B_cont A c₁))
        (isClosed_le (n77_vv_B_cont A c₂) continuous_const))
    · intro y hy i _
      have h1 : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hy.1] at h1
      constructor <;> nlinarith [sq_nonneg (y i + 1), sq_nonneg (y i - 1)]
  have hhom : ∀ y : Fin n → ℝ, 0 ≤ n77_vv_B A c₁ y → n77_vv_B A c₂ y ≤ 0 → y ≠ 0 →
      (√(∑ i, y i ^ 2))⁻¹ • y ∈ S ∧ 0 < √(∑ i, y i ^ 2) := by
    intro y h1 h2 hy
    have hpos : 0 < ∑ i, y i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      exact lt_of_lt_of_le (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _))
        (Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
    have hs := Real.sqrt_pos.2 hpos
    refine ⟨⟨?_, ?_, ?_⟩, hs⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
        Real.sq_sqrt hpos.le]
      field_simp
    · rw [n77_vv_B_smul_right]; positivity
    · rw [n77_vv_B_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun y h1 h2 ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy; simp [n77_vv_Q, n77_vv_B]
    · exact absurd (hhom y h1 h2 hy).1 (by rw [hS]; exact Set.notMem_empty _)
  obtain ⟨y₀, hy₀, hmin⟩ := hSc.exists_isMinOn hS (n77_vv_Q_cont A).continuousOn
  have hy₀0 : y₀ ≠ 0 := by
    intro h; have := hy₀.1; simp [h] at this
  have hε := n77_vv_cone_pos hA h₁ h₂ h₁₂ hy₀0 hy₀.2.1 hy₀.2.2
  refine ⟨n77_vv_Q A y₀, hε, fun y h1 h2 ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; simp [n77_vv_Q, n77_vv_B]
  obtain ⟨hu, hs⟩ := hhom y h1 h2 hy
  have hm : n77_vv_Q A y₀ ≤ n77_vv_Q A ((√(∑ i, y i ^ 2))⁻¹ • y) := hmin hu
  rw [n77_vv_Q_smul, inv_pow, Real.sq_sqrt (by positivity)] at hm
  have hpos : 0 < ∑ i, y i ^ 2 := by
    have := Real.sqrt_pos.1 hs; exact this
  rw [le_inv_mul_iff₀ hpos] at hm
  linarith [mul_comm (∑ i, y i ^ 2) (n77_vv_Q A y₀)]

/-! ### Zwegers' series as a theta series over a positive cone -/

/-- `Q(ν + a) = Σᵢⱼ (Aᵢⱼ/2)νᵢνⱼ + Σᵢ Lᵢνᵢ + Q(a)` with `Lᵢ = Σⱼ (Aᵢⱼ + Aⱼᵢ)aⱼ/2`. -/
lemma n77_vv_Q_shift {n : ℕ} (A : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (ν : Fin n → ℤ) :
    n77_vv_Q A (fun i ↦ ν i + a i) =
      n77_vv_P (fun i j ↦ A i j / 2) (fun i ↦ ∑ j, (A i j + A j i) * a j / 2)
        (n77_vv_Q A a) ν := by
  simp only [n77_vv_Q, n77_vv_B, n77_vv_P, n77_vv_quad]
  have e1 : ∑ i, ∑ j, A i j * ((ν i : ℝ) + a i) * ((ν j : ℝ) + a j) =
      ∑ i, ∑ j, A i j * ν i * ν j + ∑ i, ∑ j, A i j * ν i * a j +
        ∑ i, ∑ j, A i j * a i * ν j + ∑ i, ∑ j, A i j * a i * a j := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have e2 : ∑ i, ∑ j, A i j * a i * (ν j : ℝ) = ∑ i, ∑ j, A j i * a j * (ν i : ℝ) := by
    rw [Finset.sum_comm]
  have e3 : ∑ i, (∑ j, (A i j + A j i) * a j / 2) * (ν i : ℝ) =
      (∑ i, ∑ j, A i j * ν i * a j + ∑ i, ∑ j, A j i * a j * ν i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have e4 : ∑ i, ∑ j, A i j / 2 * (ν i : ℝ) * ν j = (∑ i, ∑ j, A i j * ν i * ν j) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, e2, e3, e4]
  ring

lemma n77_vv_sign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

lemma n77_vv_sign_cases {s t : ℝ} (h : Real.sign s ≠ Real.sign t) :
    (0 ≤ s ∧ t ≤ 0) ∨ (s ≤ 0 ∧ 0 ≤ t) := by
  rcases lt_trichotomy s 0 with hs | hs | hs <;> rcases lt_trichotomy t 0 with ht | ht | ht <;>
    first
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)
    | (exfalso; apply h; simp [Real.sign_of_neg, Real.sign_of_pos, hs, ht])

/-- **Zwegers' indefinite theta series of signature `(n − 1, 1)`** with `c₁`, `c₂` in the same
component of the negative cone are theta series over positive cones. -/
theorem n77_vv_zwegers_coneTheta {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : n77_vv_lorentz A)
    {c₁ c₂ : Fin n → ℝ} (h₁ : n77_vv_Q A c₁ < 0) (h₂ : n77_vv_Q A c₂ < 0)
    (h₁₂ : n77_vv_B A c₁ c₂ < 0) (a b : Fin n → ℝ) :
    n77_vv_coneThetaK n (n77_vv_zwegers A a b c₁ c₂) := by
  obtain ⟨ε₀, hε₀, hunif⟩ := n77_vv_cone_unif hA h₁ h₂ h₁₂
  set ρ : (Fin n → ℤ) → ℝ := fun ν ↦ (Real.sign (n77_vv_B A c₁ (fun i ↦ ν i + a i)) -
    Real.sign (n77_vv_B A c₂ (fun i ↦ ν i + a i))) / 2
  refine ⟨fun i j ↦ A i j / 2, fun i ↦ ∑ j, (A i j + A j i) * a j / 2, n77_vv_Q A a, ε₀ / 2,
    ε₀ * ∑ i, a i ^ 2,
    fun ν ↦ (ρ ν : ℂ) * cexp (2 * π * I * (n77_vv_B A (fun i ↦ ν i + a i) b : ℝ)),
    by positivity, fun ν ↦ ?_, fun ν hν ↦ ?_, fun X _ ↦ ?_⟩
  · rw [norm_mul, show 2 * π * I * ((n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) =
      ((2 * π * n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [ρ, abs_div, abs_two]
    have := abs_sub (Real.sign (n77_vv_B A c₁ (fun i ↦ ν i + a i)))
      (Real.sign (n77_vv_B A c₂ (fun i ↦ ν i + a i)))
    linarith [n77_vv_sign_le (n77_vv_B A c₁ (fun i ↦ ν i + a i)),
      n77_vv_sign_le (n77_vv_B A c₂ (fun i ↦ ν i + a i))]
  · rw [← n77_vv_Q_shift]
    set y : Fin n → ℝ := fun i ↦ ν i + a i
    have hρ : ρ ν ≠ 0 := by
      intro h; apply hν; simp only [h, ofReal_zero, zero_mul]
    have hsg : Real.sign (n77_vv_B A c₁ y) ≠ Real.sign (n77_vv_B A c₂ y) := by
      intro h; apply hρ; simp only [ρ]; change (Real.sign (n77_vv_B A c₁ y) -
        Real.sign (n77_vv_B A c₂ y)) / 2 = 0; rw [h]; simp
    have hcone : ε₀ * ∑ i, y i ^ 2 ≤ n77_vv_Q A y := by
      rcases n77_vv_sign_cases hsg with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
      · exact hunif y hb₁ hb₂
      · have hm : -y = (-1 : ℝ) • y := by simp
        have hneg := hunif (-y) (by rw [hm, n77_vv_B_smul_right]; linarith)
          (by rw [hm, n77_vv_B_smul_right]; linarith)
        rw [hm, n77_vv_Q_smul] at hneg
        simpa using hneg
    have hsq : ∀ i, (ν i : ℝ) ^ 2 / 2 - a i ^ 2 ≤ y i ^ 2 := fun i ↦ by
      simp only [y]; nlinarith [sq_nonneg ((ν i : ℝ) + 2 * a i)]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq i
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
    nlinarith
  · simp only [n77_vv_zwegers]
    refine tsum_congr fun ν ↦ ?_
    rw [n77_vv_Q_shift]

end MockTheta.N77

end
