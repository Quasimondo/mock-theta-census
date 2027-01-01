module

public import MockTheta.M6Cor26
import Mathlib.Tactic

/-!
# v112 Corollary 10: (†) of v108 is equivalent to `R̂ = N₂`

Notation of v108, v112 as in `MockTheta.M5Dagger` and `MockTheta.M6Cor26`: `m(z)` the `6 × 2`
matrix of theta quotients (`m5_mat`), `W₁`, `W₂` the matrices of v99 (`m5_W1`, `m5_W2`), `Ψ_k`
the period functions built from vector functions `N_k` (`m5_Psi`).

* `n74_c_W2_sq`: `W₂² = 1`, the case `k = 2` of Theorem 108 (c) of v99, by the factorisation
  `W₂ = A ⊗ B` into the `3 × 3` cosine matrix `(2/√7)cos(παα′/14)` and the `2 × 2` matrix
  `(2/√5)cos(πββ′/10)`, and the finite sums `cos y + cos 3y + cos 5y = −(−1)ⁿ/2` at `y = nπ/7`,
  `cos y + cos 3y = −(−1)ⁿ/2` at `y = nπ/5` (from `2 sin y·Σ cos(2j+1)y = sin 2Ky`).
* `n74_c_dagger_iff`: for arbitrary `N₁`, `N₂`, `ĉ`, (†) on the upper half plane holds if and
  only if `N₂ = mN₁ + ĉ` there (the argument of v112: `P` is injective since `W₂² = 1`).
* `n74_c_corollary10`: the statement for the cone sums and remainders of `MockTheta.M6`, with
  both sides true (Theorem 145 of v150, through `m6_decomp`).
-/

@[expose] public section

open Complex Matrix Real

noncomputable section

namespace MockTheta.N74

open MockTheta.M5

/-! ### Finite cosine sums -/

lemma n74_c_cos357 (n : ℕ) (h : Real.sin (n * π / 7) ≠ 0) :
    Real.cos (n * π / 7) + Real.cos (3 * (n * π / 7)) + Real.cos (5 * (n * π / 7)) =
      -(-1) ^ n / 2 := by
  set y := n * π / 7 with hy
  have h6 : Real.sin (6 * y) = -((-1) ^ n * Real.sin y) := by
    rw [show 6 * y = n * π - y by rw [hy]; ring, Real.sin_nat_mul_pi_sub]
  have e1 := two_mul_sin_mul_cos y y
  have e3 := two_mul_sin_mul_cos y (3 * y)
  have e5 := two_mul_sin_mul_cos y (5 * y)
  rw [show y - y = 0 by ring, show y + y = 2 * y by ring, Real.sin_zero] at e1
  rw [show y - 3 * y = -(2 * y) by ring, show y + 3 * y = 4 * y by ring, Real.sin_neg] at e3
  rw [show y - 5 * y = -(4 * y) by ring, show y + 5 * y = 6 * y by ring, Real.sin_neg, h6] at e5
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h)
  linear_combination e1 + e3 + e5

lemma n74_c_cos13 (n : ℕ) (h : Real.sin (n * π / 5) ≠ 0) :
    Real.cos (n * π / 5) + Real.cos (3 * (n * π / 5)) = -(-1) ^ n / 2 := by
  set y := n * π / 5 with hy
  have h4 : Real.sin (4 * y) = -((-1) ^ n * Real.sin y) := by
    rw [show 4 * y = n * π - y by rw [hy]; ring, Real.sin_nat_mul_pi_sub]
  have e1 := two_mul_sin_mul_cos y y
  have e3 := two_mul_sin_mul_cos y (3 * y)
  rw [show y - y = 0 by ring, show y + y = 2 * y by ring, Real.sin_zero] at e1
  rw [show y - 3 * y = -(2 * y) by ring, show y + 3 * y = 4 * y by ring, Real.sin_neg, h4] at e3
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h)
  linear_combination e1 + e3

lemma n74_c_sin_ne (n K : ℕ) (h1 : 1 ≤ n) (h2 : n < K) : Real.sin (n * π / K) ≠ 0 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ hK]
  have : (n : ℝ) < K := by exact_mod_cast h2
  nlinarith [Real.pi_pos]

/-- `T(m) = Σ_{x ∈ {5,3,1}} cos(πxm/14)`. -/
def n74_c_T (m : ℝ) : ℝ :=
  Real.cos (π * 5 * m / 14) + Real.cos (π * 3 * m / 14) + Real.cos (π * 1 * m / 14)

/-- `U(m) = Σ_{y ∈ {3,1}} cos(πym/10)`. -/
def n74_c_U (m : ℝ) : ℝ := Real.cos (π * 3 * m / 10) + Real.cos (π * 1 * m / 10)

lemma n74_c_T_two_mul (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 7) :
    n74_c_T (2 * n) = -(-1) ^ n / 2 := by
  rw [← n74_c_cos357 n (n74_c_sin_ne n 7 h1 h2), n74_c_T]
  have e : ∀ k : ℝ, π * k * (2 * n) / 14 = k * (n * π / 7) := fun k ↦ by ring
  rw [e, e, e, one_mul]; ring

lemma n74_c_U_two_mul (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 5) :
    n74_c_U (2 * n) = -(-1) ^ n / 2 := by
  rw [← n74_c_cos13 n (n74_c_sin_ne n 5 h1 h2), n74_c_U]
  have e : ∀ k : ℝ, π * k * (2 * n) / 10 = k * (n * π / 5) := fun k ↦ by ring
  rw [e, e, one_mul]; ring

lemma n74_c_T_zero : n74_c_T 0 = 3 := by simp [n74_c_T]; norm_num

lemma n74_c_U_zero : n74_c_U 0 = 2 := by simp [n74_c_U]; norm_num

lemma n74_c_T_neg (m : ℝ) : n74_c_T (-m) = n74_c_T m := by
  simp only [n74_c_T, mul_neg, neg_div, Real.cos_neg]

lemma n74_c_U_neg (m : ℝ) : n74_c_U (-m) = n74_c_U m := by
  simp only [n74_c_U, mul_neg, neg_div, Real.cos_neg]

/-- `cos(πaa′/14)`. -/
def n74_c_A (a a' : ℝ) : ℝ := Real.cos (π * a * a' / 14)

/-- `cos(πbb′/10)`. -/
def n74_c_B (b b' : ℝ) : ℝ := Real.cos (π * b * b' / 10)

/-- `Σ_{x ∈ {5,3,1}} cos(πax/14)cos(πxa′/14)`. -/
def n74_c_SA (a a' : ℝ) : ℝ :=
  n74_c_A a 5 * n74_c_A 5 a' + n74_c_A a 3 * n74_c_A 3 a' + n74_c_A a 1 * n74_c_A 1 a'

/-- `Σ_{y ∈ {3,1}} cos(πby/10)cos(πyb′/10)`. -/
def n74_c_SB (b b' : ℝ) : ℝ := n74_c_B b 3 * n74_c_B 3 b' + n74_c_B b 1 * n74_c_B 1 b'

lemma n74_c_SA_eq (a a' : ℝ) : 2 * n74_c_SA a a' = n74_c_T (a + a') + n74_c_T (a - a') := by
  have e : ∀ x : ℝ, 2 * (n74_c_A a x * n74_c_A x a') =
      Real.cos (π * x * (a - a') / 14) + Real.cos (π * x * (a + a') / 14) := fun x ↦ by
    rw [n74_c_A, n74_c_A, ← mul_assoc, two_mul_cos_mul_cos]
    congr 2 <;> ring
  have e5 := e 5
  have e3 := e 3
  have e1 := e 1
  simp only [n74_c_SA, n74_c_T]
  linear_combination e5 + e3 + e1

lemma n74_c_SB_eq (b b' : ℝ) : 2 * n74_c_SB b b' = n74_c_U (b + b') + n74_c_U (b - b') := by
  have e : ∀ y : ℝ, 2 * (n74_c_B b y * n74_c_B y b') =
      Real.cos (π * y * (b - b') / 10) + Real.cos (π * y * (b + b') / 10) := fun y ↦ by
    rw [n74_c_B, n74_c_B, ← mul_assoc, two_mul_cos_mul_cos]
    congr 2 <;> ring
  have e3 := e 3
  have e1 := e 1
  simp only [n74_c_SB, n74_c_U]
  linear_combination e3 + e1

lemma n74_c_T2 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 7) (m : ℝ) (hm : m = 2 * n) :
    n74_c_T m = -(-1) ^ n / 2 := hm ▸ n74_c_T_two_mul n h1 h2

lemma n74_c_U2 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 5) (m : ℝ) (hm : m = 2 * n) :
    n74_c_U m = -(-1) ^ n / 2 := hm ▸ n74_c_U_two_mul n h1 h2

/-- The nine sums of the `3 × 3` factor: `(4/7)·SA(a, a′) = δ_{aa′}`. -/
lemma n74_c_SA_vals :
    n74_c_SA 5 5 = 7 / 4 ∧ n74_c_SA 5 3 = 0 ∧ n74_c_SA 5 1 = 0 ∧
    n74_c_SA 3 5 = 0 ∧ n74_c_SA 3 3 = 7 / 4 ∧ n74_c_SA 3 1 = 0 ∧
    n74_c_SA 1 5 = 0 ∧ n74_c_SA 1 3 = 0 ∧ n74_c_SA 1 1 = 7 / 4 := by
  have h := n74_c_SA_eq
  have t1 := n74_c_T2 1 le_rfl (by norm_num)
  have t2 := n74_c_T2 2 (by norm_num) (by norm_num)
  have t3 := n74_c_T2 3 (by norm_num) (by norm_num)
  have t4 := n74_c_T2 4 (by norm_num) (by norm_num)
  have t5 := n74_c_T2 5 (by norm_num) (by norm_num)
  have hn := n74_c_T_neg
  have h0 := n74_c_T_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h 5 5
    rw [t5 _ (by norm_num), show (5 : ℝ) - 5 = 0 by norm_num, h0] at this; linarith
  · have := h 5 3
    rw [t4 _ (by norm_num), t1 _ (by norm_num)] at this; linarith
  · have := h 5 1
    rw [t3 _ (by norm_num), t2 _ (by norm_num)] at this; linarith
  · have := h 3 5
    rw [t4 _ (by norm_num), show (3 : ℝ) - 5 = -2 by norm_num, hn, t1 _ (by norm_num)] at this
    linarith
  · have := h 3 3
    rw [t3 _ (by norm_num), show (3 : ℝ) - 3 = 0 by norm_num, h0] at this; linarith
  · have := h 3 1
    rw [t2 _ (by norm_num), t1 _ (by norm_num)] at this; linarith
  · have := h 1 5
    rw [t3 _ (by norm_num), show (1 : ℝ) - 5 = -4 by norm_num, hn, t2 _ (by norm_num)] at this
    linarith
  · have := h 1 3
    rw [t2 _ (by norm_num), show (1 : ℝ) - 3 = -2 by norm_num, hn, t1 _ (by norm_num)] at this
    linarith
  · have := h 1 1
    rw [t1 _ (by norm_num), show (1 : ℝ) - 1 = 0 by norm_num, h0] at this; linarith

/-- The four sums of the `2 × 2` factor: `(4/5)·SB(b, b′) = δ_{bb′}`. -/
lemma n74_c_SB_vals :
    n74_c_SB 3 3 = 5 / 4 ∧ n74_c_SB 3 1 = 0 ∧ n74_c_SB 1 3 = 0 ∧ n74_c_SB 1 1 = 5 / 4 := by
  have h := n74_c_SB_eq
  have t1 := n74_c_U2 1 le_rfl (by norm_num)
  have t2 := n74_c_U2 2 (by norm_num) (by norm_num)
  have t3 := n74_c_U2 3 (by norm_num) (by norm_num)
  have hn := n74_c_U_neg
  have h0 := n74_c_U_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h 3 3
    rw [t3 _ (by norm_num), show (3 : ℝ) - 3 = 0 by norm_num, h0] at this; linarith
  · have := h 3 1
    rw [t2 _ (by norm_num), t1 _ (by norm_num)] at this; linarith
  · have := h 1 3
    rw [t2 _ (by norm_num), show (1 : ℝ) - 3 = -2 by norm_num, hn, t1 _ (by norm_num)] at this
    linarith
  · have := h 1 1
    rw [t1 _ (by norm_num), show (1 : ℝ) - 1 = 0 by norm_num, h0] at this; linarith

/-! ### `W₂² = 1` -/

lemma n74_c_W2f_eq (i k : ℕ) :
    m5_W2f i k = ((4 / √35 * n74_c_A (m5_al i) (m5_al k) * n74_c_B (m5_be i) (m5_be k) : ℝ) :
      ℂ) := by
  simp only [m5_W2f, n74_c_A, n74_c_B]
  push_cast
  ring

lemma n74_c_sqrt35 : (4 / √35 : ℝ) * (4 / √35) = 4 / 7 * (4 / 5) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **`W₂² = 1`**: the case `k = 2` of Theorem 108 (c) of v99, for the matrix
`W₂ = (4/√35)cos(παα′/14)cos(πββ′/10)` of v108 (`m5_W2`). -/
theorem n74_c_W2_sq : m5_W2 * m5_W2 = 1 := by
  obtain ⟨a55, a53, a51, a35, a33, a31, a15, a13, a11⟩ := n74_c_SA_vals
  obtain ⟨b33, b31, b13, b11⟩ := n74_c_SB_vals
  have hs := n74_c_sqrt35
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [m5_W2, Matrix.of_apply, n74_c_W2f_eq]
  have key : ∀ i k : ℕ,
      (4 / √35 * n74_c_A (m5_al i) 5 * n74_c_B (m5_be i) 3) *
          (4 / √35 * n74_c_A 5 (m5_al k) * n74_c_B 3 (m5_be k)) +
        (4 / √35 * n74_c_A (m5_al i) 5 * n74_c_B (m5_be i) 1) *
          (4 / √35 * n74_c_A 5 (m5_al k) * n74_c_B 1 (m5_be k)) +
        (4 / √35 * n74_c_A (m5_al i) 3 * n74_c_B (m5_be i) 3) *
          (4 / √35 * n74_c_A 3 (m5_al k) * n74_c_B 3 (m5_be k)) +
        (4 / √35 * n74_c_A (m5_al i) 3 * n74_c_B (m5_be i) 1) *
          (4 / √35 * n74_c_A 3 (m5_al k) * n74_c_B 1 (m5_be k)) +
        (4 / √35 * n74_c_A (m5_al i) 1 * n74_c_B (m5_be i) 3) *
          (4 / √35 * n74_c_A 1 (m5_al k) * n74_c_B 3 (m5_be k)) +
        (4 / √35 * n74_c_A (m5_al i) 1 * n74_c_B (m5_be i) 1) *
          (4 / √35 * n74_c_A 1 (m5_al k) * n74_c_B 1 (m5_be k)) =
      4 / 7 * n74_c_SA (m5_al i) (m5_al k) * (4 / 5 * n74_c_SB (m5_be i) (m5_be k)) := by
    intro i k
    calc _ = (4 / √35 * (4 / √35)) * (n74_c_SA (m5_al i) (m5_al k) *
          n74_c_SB (m5_be i) (m5_be k)) := by simp only [n74_c_SA, n74_c_SB]; ring
      _ = _ := by rw [hs]; ring
  rw [← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul,
    ← ofReal_add, ← ofReal_add, ← ofReal_add, ← ofReal_add, ← ofReal_add]
  have e0 : ((0 : Fin 6) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 6) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 6) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have e5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  have l0 : m5_al 0 = 5 ∧ m5_be 0 = 3 := ⟨rfl, rfl⟩
  have l1 : m5_al 1 = 5 ∧ m5_be 1 = 1 := ⟨rfl, rfl⟩
  have l2 : m5_al 2 = 3 ∧ m5_be 2 = 3 := ⟨rfl, rfl⟩
  have l3 : m5_al 3 = 3 ∧ m5_be 3 = 1 := ⟨rfl, rfl⟩
  have l4 : m5_al 4 = 1 ∧ m5_be 4 = 3 := ⟨rfl, rfl⟩
  have l5 : m5_al 5 = 1 ∧ m5_be 5 = 1 := ⟨rfl, rfl⟩
  rw [e0, e1, e2, e3, e4, e5, l0.1, l0.2, l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2,
    l5.1, l5.2]
  simp only [Int.cast_ofNat, Int.cast_one]
  rw [key]
  fin_cases i <;> fin_cases k <;>
    simp [m5_al, m5_be, m5_rows, a55, a53, a51, a35, a33, a31, a15, a13, a11,
      b33, b31, b13, b11]

/-! ### Corollary 10 -/

/-- The argument of v112 for arbitrary vector functions: with `W₂² = 1`,
`ĉ(z) + z⁻¹W₂ĉ(−1/z) = m(z)Ψ₁(−z) − Ψ₂(−z)` for all `z` in the upper half plane if and only if
`N₂ = mN₁ + ĉ` on the upper half plane. -/
theorem n74_c_dagger_iff (N₁ : ℂ → Fin 2 → ℂ) (N₂ c : ℂ → Fin 6 → ℂ) :
    (∀ z : ℂ, 0 < z.im → c z + z⁻¹ • m5_W2 *ᵥ c (-1 / z) =
      m5_mat z *ᵥ m5_Psi m5_W1 N₁ (-z) - m5_Psi m5_W2 N₂ (-z)) ↔
    ∀ w : ℂ, 0 < w.im → N₂ w = m5_mat w *ᵥ N₁ w + c w := by
  refine ⟨fun h w hw ↦ ?_, fun h z hz ↦ m5_dagger_of_decomp N₁ N₂ c h hz⟩
  have hinv : ∀ z : ℂ, 0 < z.im → 0 < (-1 / z).im := fun z hz ↦ by
    have : (-1 / z) = -z⁻¹ := by ring
    rw [this, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.2 fun h0 ↦ by rw [h0, zero_im] at hz; exact lt_irrefl _ hz)
  set Δ : ℂ → Fin 6 → ℂ := fun z ↦ N₂ z - (m5_mat z *ᵥ N₁ z + c z) with hΔ
  -- `PΔ = 0`
  have hP : ∀ z : ℂ, 0 < z.im → Δ z + z⁻¹ • m5_W2 *ᵥ Δ (-1 / z) = 0 := fun z hz ↦ by
    have e := h z hz
    have h119 := theorem119 hz
    rw [m5_Psi_neg, m5_Psi_neg] at e
    have key : m5_mat z *ᵥ (z⁻¹ • (m5_W1 *ᵥ N₁ (-1 / z))) =
        z⁻¹ • (m5_W2 *ᵥ (m5_mat (-1 / z) *ᵥ N₁ (-1 / z))) := by
      rw [mulVec_smul, mulVec_mulVec, h119, ← mulVec_mulVec]
    rw [mulVec_sub, mulVec_neg, key] at e
    simp only [hΔ, mulVec_sub, mulVec_add, smul_sub, smul_add]
    funext i
    have ei := congrFun e i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul] at ei ⊢
    linear_combination -ei
  have hz0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hw; exact lt_irrefl _ hw
  have h1 := hP w hw
  have h2 := hP (-1 / w) (hinv w hw)
  rw [show -1 / (-1 / w) = w by field_simp, show (-1 / w)⁻¹ = -w by field_simp] at h2
  -- `Δ(−1/w) = wW₂Δ(w)`, so `Δ(w) = −W₂²Δ(w) = −Δ(w)`
  have h3 : Δ (-1 / w) = w • m5_W2 *ᵥ Δ w := by
    rw [neg_smul] at h2
    exact (add_neg_eq_zero.1 h2)
  rw [h3, mulVec_smul, smul_smul, inv_mul_cancel₀ hz0, one_smul, mulVec_mulVec, n74_c_W2_sq,
    one_mulVec] at h1
  have h4 : Δ w = 0 := by
    have : (2 : ℂ) • Δ w = 0 := by rw [two_smul]; exact h1
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have := congrFun h4
  funext i
  have hi := this i
  simp only [hΔ, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
  linear_combination hi

open MockTheta.M6 in
/-- **Corollary 10** (v112): the relation
`(†) ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)` for all `z` with `Im z > 0` holds if and only if
`R̂ = N₂`, that is `N₂ = mN₁ + ĉ` on the upper half plane (Observation M15 for the six series
`F₁(2, ℓ)`, `A₃(2, ℓ)`, `F₃(2, ℓ)`); and both hold (Theorem 145 of v150, Corollary 26 (d)).

Scope: over `ℂ`; `N₁`, `N₂`, `ĉ`, `m`, `W_k`, `Ψ_k` as in `MockTheta.M6.corollary26_d`
(`m6_N1`, `m6_N2`, `m6_chat`, `m5_mat`, `m5_W1`, `m5_W2`, `m5_Psi`); "R̂ = N₂" is the identity
`N₂ = mN₁ + ĉ` of vector functions on the upper half plane. The equivalence holds for arbitrary
vector functions (`n74_c_dagger_iff`); Theorem 108 (c) of v99 enters as `W₂² = 1` for this
`W₂`, proved here (`n74_c_W2_sq`), and Theorem 103 of v96 through the definition of `N₁`.
[formalises: v112 Corollary 10] -/
theorem n74_c_corollary10 :
    ((∀ z : ℂ, 0 < z.im → m6_chat z + z⁻¹ • m5_W2 *ᵥ m6_chat (-1 / z) =
        m5_mat z *ᵥ m5_Psi m5_W1 m6_N1 (-z) - m5_Psi m5_W2 m6_N2 (-z)) ↔
      ∀ w : ℂ, 0 < w.im → m6_N2 w = m5_mat w *ᵥ m6_N1 w + m6_chat w) ∧
    (∀ w : ℂ, 0 < w.im → m6_N2 w = m5_mat w *ᵥ m6_N1 w + m6_chat w) ∧
    ∀ z : ℂ, 0 < z.im → m6_chat z + z⁻¹ • m5_W2 *ᵥ m6_chat (-1 / z) =
      m5_mat z *ᵥ m5_Psi m5_W1 m6_N1 (-z) - m5_Psi m5_W2 m6_N2 (-z) :=
  ⟨n74_c_dagger_iff m6_N1 m6_N2 m6_chat, fun _ hw ↦ m6_decomp hw,
    fun _ hz ↦ (corollary26_d hz).2.2⟩

end MockTheta.N74
