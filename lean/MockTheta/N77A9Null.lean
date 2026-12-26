module

public import MockTheta.N77J8Cor141
import Mathlib.Tactic

/-!
# Indefinite theta series of depth `d` with null boundary vectors

`N77J8Cone.n77_j8_abmp_coneK` treats the depth-`d` series `n77_j8_abmp A c c′ a b` with the kernel
`∏_{k<d} ½(sgn B(c_k, ν + a) − sgn B(c′_k, ν + a))` of Alexandrov–Banerjee–Manschot–Pioline under
the condition `Q > 0` on the closed kernel cone `K̄ = {y : B(c_k, y)·B(c′_k, y) ≤ 0 ∀k}` minus `0`.
With null vectors among the `c_k`, `c′_k` this fails: `Q` vanishes on `K̄` along null rays. Here:

* `n77_a9_nullCond A c c′ e κ₀`: the convergence condition with null hyperplanes `B(e_j, ·) = 0`
  (`j < r`): for `y ∈ K̄` and `0 ≤ s ≤ min_j |B(e_j, y)|`,
  `κ₀·|y|₁·min(|y|₁, s) ≤ Q(y)` (`|y|₁ = Σᵢ|yᵢ|`). Both sides are homogeneous of degree `2`;
  away from the null hyperplanes it says `Q ≥ κ₀|y|₁²` up to the factor `min(1, s/|y|₁)`, i.e. `Q`
  may vanish on `K̄` only to first order in the distance to the hyperplanes. For `r = 0` (or any
  `e`) it follows from `Q > 0` on `K̄ ∖ {0}` (`n77_a9_nullCond_of_pos`).
* `n77_a9_abmp_null`: if the shifted lattice avoids the null hyperplanes, `|B(e_j, ν + a)| ≥ δ > 0`
  (for rational data: `B(e_j, ν + a) ≠ 0` for all `ν`, `N77.n77_j8_delta_of_rat`), the series is a
  theta series with linear support bound (`n77_j8_linTheta`), so it has polynomial growth and lies
  in the class `n77_j8_QuotLin` of Corollary 141 (`n77_a9_abmp_null_quot`).
* `n77_a9_ex`: an example of depth `2`, signature `(2, 2)`, all four boundary vectors null:
  `Q(y) = y₀y₁ + y₂y₃`, kernel `[y₀, y₁ > 0]·[y₂, y₃ > 0]` (up to the opposite quadrants), which
  satisfies `n77_a9_nullCond` with `κ₀ = ½` but not the condition of `n77_j8_abmp_coneK`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- **The convergence condition with null hyperplanes** `B(e_j, ·) = 0`, `j < r`: for every `y` in
the closed kernel cone and every `s ≥ 0` with `s ≤ |B(e_j, y)|` for all `j`,
`κ₀·|y|₁·min(|y|₁, s) ≤ Q(y)`. -/
def n77_a9_nullCond {n d r : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (e : Fin r → Fin n → ℝ) (κ₀ : ℝ) : Prop :=
  ∀ y ∈ n77_j8_kcone A c c', ∀ s : ℝ, 0 ≤ s → (∀ j, s ≤ |n77_vv_B A (e j) y|) →
    κ₀ * (∑ i, |y i|) * min (∑ i, |y i|) s ≤ n77_vv_Q A y

/-- `|y|₁² ≤ n·Σᵢyᵢ²`. -/
lemma n77_a9_l1_sq {n : ℕ} (y : Fin n → ℝ) : (∑ i, |y i|) ^ 2 ≤ n * ∑ i, y i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |y i|)
  simpa [sq_abs] using h

/-- Without null vectors: `Q > 0` on the closed kernel cone minus `0` gives the condition for
every family `e`. -/
theorem n77_a9_nullCond_of_pos {n d r : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (e : Fin r → Fin n → ℝ) (hpos : ∀ y ∈ n77_j8_kcone A c c', y ≠ 0 → 0 < n77_vv_Q A y) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ n77_a9_nullCond A c c' e κ₀ := by
  obtain ⟨ε₀, hε₀, hunif⟩ := n77_j8_cone_unif A (n77_j8_kcone_closed A c c')
    (fun y hy t _ ↦ n77_j8_kcone_smul A c c' hy t) hpos
  refine ⟨ε₀ / (n + 1), by positivity, fun y hy s hs _ ↦ ?_⟩
  have h1 := hunif y hy
  have h2 := n77_a9_l1_sq y
  have hS : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have h3 : min (∑ i, |y i|) s ≤ ∑ i, |y i| := min_le_left _ _
  have h4 : (∑ i, |y i|) * min (∑ i, |y i|) s ≤ (n + 1) * ∑ i, y i ^ 2 := by
    have : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 hS]
  have hn : (0 : ℝ) < n + 1 := by positivity
  calc ε₀ / (n + 1) * (∑ i, |y i|) * min (∑ i, |y i|) s
      = ε₀ / (n + 1) * ((∑ i, |y i|) * min (∑ i, |y i|) s) := by ring
    _ ≤ ε₀ / (n + 1) * ((n + 1) * ∑ i, y i ^ 2) := by gcongr
    _ = ε₀ * ∑ i, y i ^ 2 := by field_simp
    _ ≤ n77_vv_Q A y := h1

/-- **Depth-`d` theta series with null boundary vectors.** Under `n77_a9_nullCond` and with the
shifted lattice at distance `≥ δ > 0` from the null hyperplanes, the series `n77_j8_abmp` is a
theta series with linear support bound. -/
theorem n77_a9_abmp_null {n d r : ℕ} (A : Fin n → Fin n → ℝ) (c c' : Fin d → Fin n → ℝ)
    (e : Fin r → Fin n → ℝ) {κ₀ δ : ℝ} (hκ₀ : 0 < κ₀) (hδ : 0 < δ)
    (hcond : n77_a9_nullCond A c c' e κ₀) (a b : Fin n → ℝ)
    (hlat : ∀ (ν : Fin n → ℤ) (j : Fin r), δ ≤ |n77_vv_B A (e j) (fun i ↦ ν i + a i)|) :
    n77_j8_linTheta n (n77_j8_abmp A c c' a b) := by
  refine ⟨fun i j ↦ A i j / 2, fun i ↦ ∑ j, (A i j + A j i) * a j / 2, n77_vv_Q A a, κ₀ * δ,
    κ₀ * δ ^ 2 + κ₀ * δ * ∑ i, |a i|,
    fun ν ↦ (n77_j8_ker A c c' (fun i ↦ ν i + a i) : ℂ) *
      cexp (2 * π * I * (n77_vv_B A (fun i ↦ ν i + a i) b : ℝ)),
    by positivity, fun ν ↦ ?_, fun ν hν ↦ ?_, fun X _ ↦ ?_⟩
  · rw [norm_mul, show 2 * π * I * ((n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) =
      ((2 * π * n77_vv_B A (fun i ↦ ν i + a i) b : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact n77_j8_ker_abs_le A c c' _
  · rw [← n77_vv_Q_shift]
    set y : Fin n → ℝ := fun i ↦ ν i + a i with hy
    have hk : n77_j8_ker A c c' y ≠ 0 := by
      intro h; apply hν; simp only [y] at h ⊢; rw [h, ofReal_zero, zero_mul]
    have hc := hcond y (n77_j8_ker_mem hk) δ hδ.le (hlat ν)
    set S := ∑ i, |y i|
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have key : κ₀ * δ * S ≤ n77_vv_Q A y + κ₀ * δ ^ 2 := by
      rcases le_total S δ with h | h
      · rw [min_eq_left h] at hc
        have : 0 ≤ κ₀ * S * S := by positivity
        have : κ₀ * δ * S ≤ κ₀ * δ ^ 2 := by
          rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)
        linarith
      · rw [min_eq_right h] at hc
        nlinarith
    have hsh := n77_j8_shift_abs ν a
    have : κ₀ * δ * ∑ i, |(ν i : ℝ)| ≤ κ₀ * δ * (S + ∑ i, |a i|) :=
      mul_le_mul_of_nonneg_left hsh (by positivity)
    nlinarith
  · simp only [n77_j8_abmp]
    refine tsum_congr fun ν ↦ ?_
    rw [n77_vv_Q_shift]

/-- Finite sums of depth-`dᵢ` series with null boundary vectors (`n77_a9_nullCond`, the shifted
lattice away from the null hyperplanes) divided by weakly holomorphic modular forms `≢ 0` are in
`n77_j8_QuotLin`. -/
theorem n77_a9_abmp_null_quot {m : ℕ} (n d r : Fin m → ℕ) (A : ∀ i, Fin (n i) → Fin (n i) → ℝ)
    (c c' : ∀ i, Fin (d i) → Fin (n i) → ℝ) (e : ∀ i, Fin (r i) → Fin (n i) → ℝ)
    (a b : ∀ i, Fin (n i) → ℝ) (κ₀ δ : Fin m → ℝ) (hκ₀ : ∀ i, 0 < κ₀ i) (hδ : ∀ i, 0 < δ i)
    (hcond : ∀ i, n77_a9_nullCond (A i) (c i) (c' i) (e i) (κ₀ i))
    (hlat : ∀ i (ν : Fin (n i) → ℤ) (j : Fin (r i)),
      δ i ≤ |n77_vv_B (A i) (e i j) (fun k ↦ ν k + a i k)|)
    {f : Fin m → ℂ → ℂ} (hf : ∀ i, n77_nn_WHF (f i))
    (hne : ∀ i, ∃ X : ℂ, 0 < X.im ∧ f i X ≠ 0) :
    n77_j8_QuotLin fun X ↦ ∑ i, n77_j8_abmp (A i) (c i) (c' i) (a i) (b i) X / f i X :=
  ⟨m, n, fun i ↦ n77_j8_abmp (A i) (c i) (c' i) (a i) (b i), f,
    fun i ↦ n77_a9_abmp_null (A i) (c i) (c' i) (e i) (hκ₀ i) (hδ i) (hcond i) (a i) (b i)
      (hlat i),
    hf, hne, fun _ _ ↦ rfl⟩

/-! ### An example of depth `2` with four null boundary vectors -/

/-- `B(x, y) = x₀y₁ + x₁y₀ + x₂y₃ + x₃y₂`, `Q(y) = y₀y₁ + y₂y₃` (signature `(2, 2)`). -/
def n77_a9_exA : Fin 4 → Fin 4 → ℝ := fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- The unit vectors `e₀, …, e₃` (all null: `Q(eᵢ) = 0`). -/
def n77_a9_exE : Fin 4 → Fin 4 → ℝ := fun j i ↦ if i = j then 1 else 0

/-- `c₀ = e₀`, `c₁ = e₂` (so `B(c₀, y) = y₁`, `B(c₁, y) = y₃`). -/
def n77_a9_exC : Fin 2 → Fin 4 → ℝ := fun k ↦ if k = 0 then n77_a9_exE 0 else n77_a9_exE 2

/-- `c′₀ = −e₁`, `c′₁ = −e₃` (so `B(c′₀, y) = −y₀`, `B(c′₁, y) = −y₂`). -/
def n77_a9_exCp : Fin 2 → Fin 4 → ℝ := fun k ↦
  if k = 0 then -n77_a9_exE 1 else -n77_a9_exE 3

lemma n77_a9_B_neg_left {n : ℕ} (A : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    n77_vv_B A (-x) y = -n77_vv_B A x y := by
  simp [n77_vv_B, Finset.sum_neg_distrib]

lemma n77_a9_exQ (y : Fin 4 → ℝ) : n77_vv_Q n77_a9_exA y = y 0 * y 1 + y 2 * y 3 := by
  simp [n77_vv_Q, n77_vv_B, n77_a9_exA, Fin.sum_univ_four]
  ring

lemma n77_a9_exB (j : Fin 4) (y : Fin 4 → ℝ) :
    n77_vv_B n77_a9_exA (n77_a9_exE j) y =
      if j = 0 then y 1 else if j = 1 then y 0 else if j = 2 then y 3 else y 2 := by
  fin_cases j <;> simp [n77_vv_B, n77_a9_exA, n77_a9_exE, Fin.sum_univ_four]

lemma n77_a9_ex_mem {y : Fin 4 → ℝ} (hy : y ∈ n77_j8_kcone n77_a9_exA n77_a9_exC n77_a9_exCp) :
    0 ≤ y 0 * y 1 ∧ 0 ≤ y 2 * y 3 := by
  have h0 := hy 0
  have h1 := hy 1
  simp [n77_a9_exC, n77_a9_exCp, n77_a9_B_neg_left, n77_a9_exB] at h0 h1
  constructor <;> nlinarith

/-- `|u|·|v| ≥ (s/2)(|u| + |v|)` when `s ≤ |u|`, `s ≤ |v|`. -/
lemma n77_a9_ex_pair {u v s : ℝ} (hu : s ≤ |u|) (hv : s ≤ |v|) :
    s / 2 * (|u| + |v|) ≤ |u| * |v| := by
  nlinarith [abs_nonneg u, abs_nonneg v]

/-- **The example satisfies the condition with null hyperplanes** (`κ₀ = ½`, all four `eⱼ`). -/
theorem n77_a9_ex_cond : n77_a9_nullCond n77_a9_exA n77_a9_exC n77_a9_exCp n77_a9_exE (1 / 2) := by
  intro y hy s hs he
  obtain ⟨h01, h23⟩ := n77_a9_ex_mem hy
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  rw [n77_a9_exB] at e0 e1 e2 e3
  simp at e0 e1 e2 e3
  rw [n77_a9_exQ, Fin.sum_univ_four]
  have p1 := n77_a9_ex_pair e1 e0
  have p2 := n77_a9_ex_pair e3 e2
  have q1 : y 0 * y 1 = |y 0| * |y 1| := by rw [← abs_mul, abs_of_nonneg h01]
  have q2 : y 2 * y 3 = |y 2| * |y 3| := by rw [← abs_mul, abs_of_nonneg h23]
  have hm : min (|y 0| + |y 1| + |y 2| + |y 3|) s ≤ s := min_le_right _ _
  have hS : 0 ≤ |y 0| + |y 1| + |y 2| + |y 3| := by positivity
  have := mul_le_mul_of_nonneg_left hm hS
  nlinarith

/-- The example does **not** satisfy the condition `Q > 0` on the closed kernel cone of
`n77_j8_abmp_coneK`: `e₀ ≠ 0` lies in the cone and `Q(e₀) = 0`. -/
theorem n77_a9_ex_not_pos :
    ¬ ∀ y ∈ n77_j8_kcone n77_a9_exA n77_a9_exC n77_a9_exCp, y ≠ 0 → 0 < n77_vv_Q n77_a9_exA y := by
  intro h
  have hmem : n77_a9_exE 0 ∈ n77_j8_kcone n77_a9_exA n77_a9_exC n77_a9_exCp := by
    intro k
    fin_cases k <;> simp [n77_a9_exC, n77_a9_exCp, n77_a9_B_neg_left, n77_a9_exB] <;>
      simp [n77_a9_exE]
  have hne : n77_a9_exE 0 ≠ 0 := by
    intro h0; have := congr_fun h0 0; simp [n77_a9_exE] at this
  have := h _ hmem hne
  rw [n77_a9_exQ] at this
  simp [n77_a9_exE] at this

/-- The example series `Σ_ν [ν + ½ ∈ K]·q^{Q(ν + ½)}` (shift `a = (½, ½, ½, ½)`) is a theta series
with linear support bound. -/
theorem n77_a9_ex_lin (b : Fin 4 → ℝ) :
    n77_j8_linTheta 4 (n77_j8_abmp n77_a9_exA n77_a9_exC n77_a9_exCp (fun _ ↦ 1 / 2) b) := by
  refine n77_a9_abmp_null _ _ _ n77_a9_exE (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) n77_a9_ex_cond _ b fun ν j ↦ ?_
  have hh : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
    intro m
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  rw [n77_a9_exB]
  fin_cases j <;> simp <;>
    first | simpa using hh (ν 0) | simpa using hh (ν 1) | simpa using hh (ν 2) |
      simpa using hh (ν 3)

/-- **v274 Corollary 141**, for the classes of Theorem 305, with the clause "in particular" for
indefinite theta series of every depth `d`, also with null boundary vectors. (A), (B), (C) as in
`n77_j8_corollary141`: none of the functions of (i)–(iii) is in the class of Theorem 305, nor a
finite sum `Σᵢ Θᵢ/fᵢ` of theta series with linear support bound divided by weakly holomorphic
modular forms `fᵢ ≢ 0` (`n77_j8_QuotLin`), and this class contains the depth-`d` series over
positive kernel cones and Zwegers' series with negative or null boundary vectors; (D) it also
contains the depth-`d` series of Alexandrov–Banerjee–Manschot–Pioline with null boundary vectors
under `n77_a9_nullCond` when the shifted lattice avoids the null hyperplanes
(`n77_a9_abmp_null_quot`); (E) `n77_a9_nullCond` follows from the condition of (C)
(`n77_a9_nullCond_of_pos`) and holds in a depth-`2` example with four null vectors where that
condition fails (`n77_a9_ex_cond`, `n77_a9_ex_not_pos`).

Scope: as in `n77_j8_corollary141`. Indefinite theta series are taken in the absolutely
convergent form (bounded kernels, characters, shifts; real data allowed); the convergence
condition of the depth-`d` kernels with null vectors is taken as `n77_a9_nullCond`
(`Q(y) ≥ κ₀·|y|₁·min(|y|₁, s)` on the closed kernel cone where `|B(e_j, y)| ≥ s`), with the
shifted lattice at distance `≥ δ > 0` from the null hyperplanes (for rational data:
`B(e_j, ν + a) ≠ 0`, `n77_j8_delta_of_rat`); the Gram-matrix conditions of the literature are not
derived. The text says nothing about series that converge only after a regularisation.
[formalises: v274 Corollary 141] -/
theorem n77_a9_corollary141 :
    type_of% n77_j8_corollary141 ∧ type_of% @n77_a9_abmp_null_quot ∧
    type_of% @n77_a9_nullCond_of_pos ∧ type_of% n77_a9_ex_cond ∧ type_of% n77_a9_ex_not_pos :=
  ⟨n77_j8_corollary141, @n77_a9_abmp_null_quot, @n77_a9_nullCond_of_pos, n77_a9_ex_cond,
    n77_a9_ex_not_pos⟩

end MockTheta.N77
