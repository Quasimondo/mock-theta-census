module

public import MockTheta.R169
public import MockTheta.Schur
import Mathlib.Tactic

/-!
# v170 Lemma P164: the matrix of the Rogers–Ramanujan continued fraction at `ζ`

`ζ` a primitive root of unity of even order `N = 2M`, `A_k = [[1, ζ^{k+1}], [1, 0]]`,
`S_n = A₀ A₁ ⋯ A_{n−1}`, `T(ζ) = S_N`; `D_κ`, `e_κ` the solutions of
`y_{κ+2} = y_{κ+1} + ζ^κ y_κ` with `D₀ = 0, D₁ = 1`, `e₀ = 1, e₁ = 0` (`V107.ySeq`), and
`λ_k = Λ_{2k}(ζ)` the finite sums of v169 (`RK.rk_lam163`).

(a) `S_n = [[D_{n+1}, ζ^n D_n], [e_{n+1}, ζ^n e_n]]`, `det T = −1`.
(b) `T(ζ)(−Λ₀, Λ₂)ᵀ = φ(−Λ₀, Λ₂)ᵀ`, `T(ζ̄)(Λ₂, Λ₀)ᵀ = −(1/φ)(Λ₂, Λ₀)ᵀ`; eigenvalues `φ, −1/φ`,
`e_N = 1 − D_{N+1}`. The second relation is the argument of v169 Theorem 162 (iii): the numbers
`c_j = (−1)^{j−1} ζ^{j(j−1)/2} λ_{1−j}` are written `c_j = −(−1)^j ζ^{j(j−1)/2} φ λ_{N+1−j}`
(`λ_{k−N} = φ λ_k`), so only `λ_k` with `k ≥ 0` occur.
(c) `[N; c](ζ) = 0` for `0 < c < N`, and Lemma P88 gives `D_{N+1}`, `e_{N+1}` by `N mod 10`.
-/

@[expose] public section

open Finset Matrix

namespace MockTheta.N6

open MockTheta.RK

section General

variable {F : Type*} [Field F]

/-- `A_k = [[1, w^{k+1}], [1, 0]]`. -/
def n6_v170_A (w : F) (k : ℕ) : Matrix (Fin 2) (Fin 2) F := !![1, w ^ (k + 1); 1, 0]

/-- `S_n = A₀ A₁ ⋯ A_{n−1}`; `T(w) = S_N`. -/
def n6_v170_S (w : F) : ℕ → Matrix (Fin 2) (Fin 2) F
  | 0 => 1
  | n + 1 => n6_v170_S w n * n6_v170_A w n

/-- `D_κ`: `D₀ = 0`, `D₁ = 1`, `D_{κ+2} = D_{κ+1} + w^κ D_κ`. -/
def n6_v170_D (w : F) (κ : ℕ) : F := V107.ySeq w 0 1 κ

/-- `e_κ`: `e₀ = 1`, `e₁ = 0`, `e_{κ+2} = e_{κ+1} + w^κ e_κ`. -/
def n6_v170_e (w : F) (κ : ℕ) : F := V107.ySeq w 1 0 κ

lemma n6_v170_D_rec (w : F) (κ : ℕ) :
    n6_v170_D w (κ + 2) = n6_v170_D w (κ + 1) + w ^ κ * n6_v170_D w κ := rfl

lemma n6_v170_e_rec (w : F) (κ : ℕ) :
    n6_v170_e w (κ + 2) = n6_v170_e w (κ + 1) + w ^ κ * n6_v170_e w κ := rfl

/-- Lemma P164 (a): `S_n = [[D_{n+1}, w^n D_n], [e_{n+1}, w^n e_n]]`. -/
lemma n6_v170_S_eq (w : F) (n : ℕ) :
    n6_v170_S w n = !![n6_v170_D w (n + 1), w ^ n * n6_v170_D w n;
      n6_v170_e w (n + 1), w ^ n * n6_v170_e w n] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [n6_v170_S, n6_v170_D, n6_v170_e, V107.ySeq]
  | succ n ih =>
    rw [n6_v170_S, ih, n6_v170_A, n6_v170_D_rec, n6_v170_e_rec]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma n6_v170_S_det (w : F) (n : ℕ) :
    (n6_v170_S w n).det = ∏ k ∈ range n, -(w ^ (k + 1)) := by
  induction n with
  | zero => simp [n6_v170_S]
  | succ n ih =>
    rw [n6_v170_S, det_mul, ih, prod_range_succ, n6_v170_A, det_fin_two_of]; ring

/-- If `y_k + y_{k+1} = w^{k+1} y_{k+2}` for `k < n`, then `S_n p_n = (−1)^n p₀` with
`p_k = (−y_k, y_{k+1})ᵀ` (from `A_k p_{k+1} = −p_k`). -/
lemma n6_v170_S_vec (w : F) (y : ℕ → F) (n : ℕ)
    (hy : ∀ k < n, y k + y (k + 1) = w ^ (k + 1) * y (k + 2)) :
    n6_v170_S w n *ᵥ ![-y n, y (n + 1)] = (-1 : F) ^ n • ![-y 0, y 1] := by
  induction n with
  | zero => simp [n6_v170_S]
  | succ n ih =>
    have hA : n6_v170_A w n *ᵥ ![-y (n + 1), y (n + 1 + 1)] = -![-y n, y (n + 1)] := by
      have h := hy n (by omega)
      ext i; fin_cases i
      · simp [n6_v170_A, mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -h
      · simp [n6_v170_A, mulVec, dotProduct, Fin.sum_univ_two]
    rw [n6_v170_S, ← mulVec_mulVec, hA, mulVec_neg, ih fun k hk ↦ hy k (by omega), pow_succ]
    ext i; fin_cases i <;> simp

/-- A `2 × 2` matrix of determinant `−1` with an eigenvector for `μ ≠ 0` has trace `μ − μ⁻¹`
and eigenvalues `μ`, `−μ⁻¹`. -/
lemma n6_v170_eig (A : Matrix (Fin 2) (Fin 2) F) (μ : F) (p : Fin 2 → F)
    (hp : A *ᵥ p = μ • p) (hne : p ≠ 0) (hd : A.det = -1) (hμ : μ ≠ 0) :
    A.trace = μ - μ⁻¹ ∧ ∀ t : F, (A - t • 1).det = 0 ↔ t = μ ∨ t = -μ⁻¹ := by
  have h0 : (A - μ • 1).det = 0 := by
    refine exists_mulVec_eq_zero_iff.1 ⟨p, hne, ?_⟩
    rw [sub_mulVec, hp, smul_mulVec, one_mulVec, sub_self]
  rw [det_fin_two] at hd h0
  simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, sub_zero,
    one_ne_zero] at h0
  have htr : A 0 0 + A 1 1 = μ - μ⁻¹ := by
    have : (A 0 0 + A 1 1 - (μ - μ⁻¹)) * μ = 0 := by
      field_simp
      linear_combination -h0 + hd
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hμ)
  refine ⟨by rw [trace_fin_two]; exact htr, fun t ↦ ?_⟩
  have hdet : (A - t • 1).det = (t - μ) * (t + μ⁻¹) := by
    rw [det_fin_two]
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, sub_zero,
      one_ne_zero]
    have : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
    linear_combination (-t) * htr + hd + this
  rw [hdet, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

variable {ζ x φ : F} {M : ℕ}
variable (hM : 0 < M) (hζ : IsPrimitiveRoot ζ (2 * M)) (hφ : φ ^ 2 = φ + 1)
  (hx : x ^ (2 * M) * φ = 1)

omit hM in
include hζ in
/-- Lemma P164 (a): `T = [[D_{N+1}, D_N], [e_{N+1}, e_N]]`. -/
lemma n6_v170_T_eq : n6_v170_S ζ (2 * M) = !![n6_v170_D ζ (2 * M + 1), n6_v170_D ζ (2 * M);
    n6_v170_e ζ (2 * M + 1), n6_v170_e ζ (2 * M)] := by
  rw [n6_v170_S_eq, hζ.pow_eq_one, one_mul, one_mul]

include hM hζ in
/-- Lemma P164 (a): `det T = −1`. -/
lemma n6_v170_T_det : (n6_v170_S ζ (2 * M)).det = -1 := by
  have hs : ∑ k ∈ range (2 * M), (k + 1) = M * (2 * M + 1) := by
    have := sum_range_id_mul_two (2 * M + 1)
    rw [sum_range_succ'] at this
    simp only [add_zero] at this
    have h2 : (2 * M + 1) * (2 * M + 1 - 1) = 2 * (M * (2 * M + 1)) := by
      rw [show 2 * M + 1 - 1 = 2 * M by omega]; ring
    omega
  rw [n6_v170_S_det, prod_neg, prod_pow_eq_pow_sum, hs, pow_mul, rk_zetaM163 hM hζ, card_range,
    pow_mul, neg_one_sq, one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

omit hM in
include hζ hx in
/-- `λ_{k+N} = λ_k/φ`, multiplied out. -/
lemma n6_v170_lam_shift (k : ℕ) :
    φ * rk_lam163 ζ x (2 * M) (k + 2 * M) = rk_lam163 ζ x (2 * M) k := by
  rw [rk_lam_shift hζ hx, mul_div_cancel₀ _ (rk_phi163_ne hx)]

include hM hζ hφ hx in
/-- Lemma P164 (b), first relation: `T(ζ) p₀ = φ p₀`, `p₀ = (−Λ₀, Λ₂)ᵀ`. -/
lemma n6_v170_T_fix :
    n6_v170_S ζ (2 * M) *ᵥ ![-rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] =
      φ • ![-rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] := by
  have h := n6_v170_S_vec ζ (rk_lam163 ζ x (2 * M)) (2 * M) fun k _ ↦ by
    rw [rk_lam_rec hM hζ hφ hx k, add_comm 1 k]
  have h0 := n6_v170_lam_shift hζ hx 0
  have h1 := n6_v170_lam_shift hζ hx 1
  rw [zero_add] at h0
  rw [add_comm 1] at h1
  rw [pow_mul, neg_one_sq, one_pow, one_smul] at h
  have hp : ![-rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] =
      φ • ![-rk_lam163 ζ x (2 * M) (2 * M), rk_lam163 ζ x (2 * M) (2 * M + 1)] := by
    ext i; fin_cases i <;> simp [← h0, ← h1]
  conv_lhs => rw [hp]
  rw [mulVec_smul, h]

/-- `t_j = ζ^{j(j−1)/2} = ∏_{i<j} ζ^i`. -/
def n6_v170_tri (w : F) (j : ℕ) : F := ∏ i ∈ range j, w ^ i

/-- `c_j = −(−1)^j ζ^{j(j−1)/2} φ λ_{N+1−j}`, i.e. `(−1)^{j−1} ζ^{j(j−1)/2} λ_{1−j}` of v169
Theorem 162 (iii), for `j ≤ N + 1`. -/
def n6_v170_c (ζ x φ : F) (N j : ℕ) : F :=
  -((-1) ^ j * n6_v170_tri ζ j * φ * rk_lam163 ζ x N (N + 1 - j))

include hM hζ in
lemma n6_v170_tri_N : n6_v170_tri ζ (2 * M) = -1 := by
  have hs : ∑ i ∈ range (2 * M), i = M * (2 * M - 1) := by
    rw [sum_range_id, show 2 * M * (2 * M - 1) = 2 * (M * (2 * M - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [n6_v170_tri, prod_pow_eq_pow_sum, hs, pow_mul, rk_zetaM163 hM hζ]
  exact Odd.neg_one_pow ⟨M - 1, by omega⟩

include hM hζ hφ hx in
/-- The `c_j` solve the recurrence for `ζ⁻¹`: `c_j + c_{j+1} = ζ^{−(j+1)} c_{j+2}` (`j < N`). -/
lemma n6_v170_c_rec (j : ℕ) (hj : j < 2 * M) :
    n6_v170_c ζ x φ (2 * M) j + n6_v170_c ζ x φ (2 * M) (j + 1) =
      ζ⁻¹ ^ (j + 1) * n6_v170_c ζ x φ (2 * M) (j + 2) := by
  obtain ⟨i, hi⟩ : ∃ i, 2 * M = i + j + 1 := ⟨2 * M - 1 - j, by omega⟩
  have h3 := rk_lam_rec hM hζ hφ hx i
  have hz0 := rk_zeta163_ne hM hζ
  have h2 : ζ ^ j * ζ ^ (1 + i) = 1 := by
    rw [← pow_add, show j + (1 + i) = 2 * M by omega, hζ.pow_eq_one]
  have h1 : ζ⁻¹ ^ (j + 1) * ζ ^ (j + 1) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  unfold n6_v170_c
  rw [show 2 * M + 1 - j = i + 2 by omega, show 2 * M + 1 - (j + 1) = i + 1 by omega,
    show 2 * M + 1 - (j + 2) = i by omega]
  have t1 : n6_v170_tri ζ (j + 1) = n6_v170_tri ζ j * ζ ^ j := prod_range_succ _ _
  have t2 : n6_v170_tri ζ (j + 2) = n6_v170_tri ζ j * ζ ^ j * ζ ^ (j + 1) := by
    rw [n6_v170_tri, prod_range_succ, ← n6_v170_tri, t1]
  rw [t1, t2, pow_succ, pow_succ]
  set L := rk_lam163 ζ x (2 * M)
  set u := (-1 : F) ^ j
  set t := n6_v170_tri ζ j
  linear_combination (u * t * φ * L (i + 2)) * h2 + (u * t * ζ ^ j * φ) * h3 +
    (u * t * ζ ^ j * φ * L i) * h1

include hM hζ hφ hx in
/-- Lemma P164 (b), second relation (the argument of v169 Theorem 162 (iii), which does not use
`5 ∤ N`): `T(ζ⁻¹)(Λ₂, Λ₀)ᵀ = −(1/φ)(Λ₂, Λ₀)ᵀ`. -/
lemma n6_v170_T_inv_fix :
    n6_v170_S ζ⁻¹ (2 * M) *ᵥ ![rk_lam163 ζ x (2 * M) 1, rk_lam163 ζ x (2 * M) 0] =
      (-φ⁻¹) • ![rk_lam163 ζ x (2 * M) 1, rk_lam163 ζ x (2 * M) 0] := by
  have h := n6_v170_S_vec ζ⁻¹ (n6_v170_c ζ x φ (2 * M)) (2 * M) fun k hk ↦
    n6_v170_c_rec hM hζ hφ hx k hk
  have hφ0 := rk_phi163_ne hx
  have h0 := n6_v170_lam_shift hζ hx 0
  have h1 := n6_v170_lam_shift hζ hx 1
  rw [zero_add] at h0
  have htN := n6_v170_tri_N hM hζ
  have ht0 : n6_v170_tri ζ 0 = 1 := prod_range_zero _
  have ht1 : n6_v170_tri ζ 1 = 1 := by simp [n6_v170_tri]
  have htN1 : n6_v170_tri ζ (2 * M + 1) = -1 := by
    rw [n6_v170_tri, prod_range_succ, ← n6_v170_tri, htN, hζ.pow_eq_one, mul_one]
  have c0 : n6_v170_c ζ x φ (2 * M) 0 = -rk_lam163 ζ x (2 * M) 1 := by
    rw [n6_v170_c, pow_zero, ht0, Nat.sub_zero, show 2 * M + 1 = 1 + 2 * M by ring, ← h1]
    ring
  have c1 : n6_v170_c ζ x φ (2 * M) 1 = rk_lam163 ζ x (2 * M) 0 := by
    rw [n6_v170_c, pow_one, ht1, Nat.add_sub_cancel, ← h0]
    ring
  have cN : n6_v170_c ζ x φ (2 * M) (2 * M) = φ * rk_lam163 ζ x (2 * M) 1 := by
    rw [n6_v170_c, htN, show 2 * M + 1 - 2 * M = 1 by omega, pow_mul, neg_one_sq, one_pow]
    ring
  have cN1 : n6_v170_c ζ x φ (2 * M) (2 * M + 1) = -(φ * rk_lam163 ζ x (2 * M) 0) := by
    rw [n6_v170_c, htN1, Nat.sub_self, pow_succ, pow_mul, neg_one_sq, one_pow]
    ring
  rw [pow_mul, neg_one_sq, one_pow, one_smul, cN, cN1, c0, c1, neg_neg] at h
  set v := ![rk_lam163 ζ x (2 * M) 1, rk_lam163 ζ x (2 * M) 0]
  rw [show ![-(φ * rk_lam163 ζ x (2 * M) 1), -(φ * rk_lam163 ζ x (2 * M) 0)] = (-φ) • v by
    ext i; fin_cases i <;> simp [v], mulVec_smul] at h
  calc n6_v170_S ζ⁻¹ (2 * M) *ᵥ v = (-φ)⁻¹ • ((-φ) • (n6_v170_S ζ⁻¹ (2 * M) *ᵥ v)) := by
        rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hφ0), one_smul]
    _ = (-φ⁻¹) • v := by rw [h, inv_neg]

include hM hζ hφ hx in
/-- Lemma P164 (b), last claims: trace `1`, eigenvalues `φ, −1/φ`, `e_N = 1 − D_{N+1}`. -/
lemma n6_v170_T_eig :
    (n6_v170_S ζ (2 * M)).trace = 1 ∧
      (∀ t : F, (n6_v170_S ζ (2 * M) - t • 1).det = 0 ↔ t = φ ∨ t = -φ⁻¹) ∧
      n6_v170_e ζ (2 * M) = 1 - n6_v170_D ζ (2 * M + 1) := by
  have hφ0 := rk_phi163_ne hx
  have hne : ![-rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] ≠ 0 := by
    intro h0
    apply rk_v163_ne hM hζ hφ hx
    ext i; fin_cases i
    · simpa using congrFun h0 0
    · simpa using congrFun h0 1
  obtain ⟨htr, hev⟩ := n6_v170_eig _ φ _ (n6_v170_T_fix hM hζ hφ hx) hne
    (n6_v170_T_det hM hζ) hφ0
  have h1 : φ - φ⁻¹ = 1 := by field_simp; linear_combination hφ
  rw [h1] at htr
  refine ⟨htr, hev, ?_⟩
  rw [n6_v170_T_eq hζ, trace_fin_two_of] at htr
  linear_combination htr

/-! ## Part (c): Gaussian binomials at `ζ` -/

include hM hζ in
/-- `[N; c](ζ) = 0` for `0 < c < N`. -/
lemma n6_v170_gb_zero (c : ℤ) (h0 : 0 < c) (h1 : c < 2 * M) : V107.gb ζ (2 * M) c = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = k := ⟨c.toNat, by omega⟩
  have hk : k < 2 * M := by omega
  have hkp : 0 < k := by omega
  simp only [V107.gb, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have key := qChoose_mul_qPochhammer_mul_qPochhammer (q := ζ) hk.le
  have hpoch : ∀ n < 2 * M, qPochhammer ζ ζ n ≠ 0 := fun n hn ↦
    prod_ne_zero_iff.2 fun i hi ↦ by
      rw [mem_range] at hi
      rw [sub_ne_zero, ← pow_succ', ne_comm]
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hN : qPochhammer ζ ζ (2 * M) = 0 := by
    refine prod_eq_zero (i := 2 * M - 1) (mem_range.2 (by omega)) ?_
    rw [← pow_succ', show 2 * M - 1 + 1 = 2 * M by omega, hζ.pow_eq_one, sub_self]
  rw [hN] at key
  exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right (hpoch _ (by omega)))).resolve_right
    (hpoch _ hk)

include hM hζ in
lemma n6_v170_term_zero (s : ℕ) (n : ℤ) (h0 : V107.idx s (2 * M) n ≠ 0)
    (h1 : V107.idx s (2 * M) n ≠ ((2 * M : ℕ) : ℤ)) : V107.T ζ s (2 * M) n = 0 := by
  rw [V107.T]
  rcases lt_trichotomy (V107.idx s (2 * M) n) 0 with h | h | h
  · rw [V107.gb_of_lt _ _ (Or.inl h), mul_zero]
  · exact absurd h h0
  rcases lt_or_gt_of_ne h1 with h' | h'
  · rw [n6_v170_gb_zero hM hζ _ h (by push_cast at h'; exact h'), mul_zero]
  · rw [V107.gb_of_lt _ _ (Or.inr h'), mul_zero]

lemma n6_v170_term_zero_idx (w : F) (s L : ℕ) (n : ℤ) (h : V107.idx s L n = 0) :
    V107.T w s L n = (-1) ^ n * w ^ V107.cS s n := by
  rw [V107.T_eq w s L n 0 h, V107.gb_zero, mul_one]

lemma n6_v170_term_N_idx (w : F) (s L : ℕ) (n : ℤ) (h : V107.idx s L n = L) :
    V107.T w s L n = (-1) ^ n * w ^ V107.cS s n := by
  rw [V107.T_eq w s L n L h, V107.gb_self, mul_one]

include hM hζ in
/-- `ζ^{Nk + r} = ζ^r` for integer exponents. -/
lemma n6_v170_zpow_red (k r : ℤ) : ζ ^ ((2 * M : ℕ) * k + r) = ζ ^ r := by
  rw [zpow_add₀ (rk_zeta163_ne hM hζ), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow,
    one_mul]

include hM hζ in
/-- `ζ^{Mk + r} = (−1)^k ζ^r` for integer exponents. -/
lemma n6_v170_zpow_half (k r : ℤ) : ζ ^ ((M : ℤ) * k + r) = (-1) ^ k * ζ ^ r := by
  rw [zpow_add₀ (rk_zeta163_ne hM hζ), zpow_mul, zpow_natCast, rk_zetaM163 hM hζ]

include hM hζ in
/-- The single-term case of `X_s(N)`. -/
lemma n6_v170_XS_single (s : ℕ) (n₀ : ℤ)
    (h : ∀ n : ℤ, n ≠ n₀ → V107.idx s (2 * M) n ≠ 0 ∧
      V107.idx s (2 * M) n ≠ ((2 * M : ℕ) : ℤ)) :
    V107.XS ζ s (2 * M) = V107.T ζ s (2 * M) n₀ := by
  rw [V107.XS, finsum_eq_single _ n₀ fun n hn ↦ n6_v170_term_zero hM hζ s n (h n hn).1
    (h n hn).2]

include hM hζ in
/-- `X_s(N) = 0` if no index is `0` or `N`. -/
lemma n6_v170_XS_none (s : ℕ)
    (h : ∀ n : ℤ, V107.idx s (2 * M) n ≠ 0 ∧ V107.idx s (2 * M) n ≠ ((2 * M : ℕ) : ℤ)) :
    V107.XS ζ s (2 * M) = 0 := by
  rw [V107.XS]
  exact finsum_eq_zero_of_forall_eq_zero fun n ↦ n6_v170_term_zero hM hζ s n (h n).1 (h n).2

include hM hζ in
lemma n6_v170_D_XS : n6_v170_D ζ (2 * M + 1) = V107.XS ζ 0 (2 * M) :=
  (V107.lemmaP88 ζ (rk_zeta163_ne hM hζ) (2 * M)).1

include hM hζ in
lemma n6_v170_e_XS : n6_v170_e ζ (2 * M + 1) = V107.XS ζ 1 (2 * M) :=
  (V107.lemmaP88 ζ (rk_zeta163_ne hM hζ) (2 * M)).2

include hM hζ in
/-- Lemma P164 (c), `N ≡ 2 mod 10`: `D_{N+1} = 0`, `e_{N+1} = ζ^{(N−2)/10}`. -/
lemma n6_v170_c2 (m : ℕ) (hm : 2 * M = 10 * m + 2) :
    n6_v170_D ζ (2 * M + 1) = 0 ∧ n6_v170_e ζ (2 * M + 1) = ζ ^ m := by
  refine ⟨?_, ?_⟩
  · rw [n6_v170_D_XS hM hζ]
    exact n6_v170_XS_none hM hζ 0 fun n ↦ by unfold V107.idx; push_cast [hm]; omega
  · rw [n6_v170_e_XS hM hζ, n6_v170_XS_single hM hζ 1 (-2 * m) fun n hn ↦ by
      unfold V107.idx; push_cast [hm]; omega,
      n6_v170_term_N_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc : V107.cS 1 (-2 * m) = ((2 * M : ℕ) : ℤ) * m + m := by
      have := V107.cS_two 1 (-2 * m); push_cast [hm] at this ⊢; linarith
    rw [hc, n6_v170_zpow_red hM hζ, Even.neg_one_zpow ⟨-m, by ring⟩, one_mul, zpow_natCast]

include hM hζ in
/-- Lemma P164 (c), `N ≡ 8 mod 10`: `D_{N+1} = 0`, `e_{N+1} = ζ^{−(N+2)/10}`. -/
lemma n6_v170_c8 (m : ℕ) (hm : 2 * M = 10 * m + 8) :
    n6_v170_D ζ (2 * M + 1) = 0 ∧ n6_v170_e ζ (2 * M + 1) = (ζ ^ (m + 1))⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [n6_v170_D_XS hM hζ]
    exact n6_v170_XS_none hM hζ 0 fun n ↦ by unfold V107.idx; push_cast [hm]; omega
  · rw [n6_v170_e_XS hM hζ, n6_v170_XS_single hM hζ 1 (2 * m + 2) fun n hn ↦ by
      unfold V107.idx; push_cast [hm]; omega,
      n6_v170_term_zero_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc : V107.cS 1 (2 * m + 2) = ((2 * M : ℕ) : ℤ) * (m + 1) + -(m + 1) := by
      have := V107.cS_two 1 (2 * m + 2); push_cast [hm] at this ⊢; linarith
    rw [hc, n6_v170_zpow_red hM hζ, Even.neg_one_zpow ⟨m + 1, by ring⟩, one_mul, zpow_neg,
      show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

include hM hζ in
/-- Lemma P164 (c), `N ≡ 6 mod 10`: `D_{N+1} = 1`, `e_{N+1} = ζ^{(N−1)/5}`. -/
lemma n6_v170_c6 (m : ℕ) (hm : 2 * M = 10 * m + 6) :
    n6_v170_D ζ (2 * M + 1) = 1 ∧ n6_v170_e ζ (2 * M + 1) = ζ ^ (2 * m + 1) := by
  refine ⟨?_, ?_⟩
  · rw [n6_v170_D_XS hM hζ, n6_v170_XS_single hM hζ 0 (2 * m + 1) fun n hn ↦ by
      unfold V107.idx; push_cast [hm]; omega,
      n6_v170_term_zero_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc : V107.cS 0 (2 * m + 1) = (M : ℤ) * (2 * m + 1) + 0 := by
      have := V107.cS_two 0 (2 * m + 1)
      have hM' : (M : ℤ) = 5 * m + 3 := by omega
      push_cast at this ⊢; rw [hM']; linarith
    rw [hc, n6_v170_zpow_half hM hζ, zpow_zero, mul_one, ← mul_zpow, neg_one_mul, neg_neg,
      one_zpow]
  · rw [n6_v170_e_XS hM hζ, n6_v170_XS_single hM hζ 1 (-(2 * m + 1)) fun n hn ↦ by
      unfold V107.idx; push_cast [hm]; omega,
      n6_v170_term_N_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc : V107.cS 1 (-(2 * m + 1)) = (M : ℤ) * (2 * m + 1) + (2 * m + 1) := by
      have := V107.cS_two 1 (-(2 * m + 1))
      have hM' : (M : ℤ) = 5 * m + 3 := by omega
      push_cast at this ⊢; rw [hM']; linarith
    have o1 : (-1 : F) ^ (2 * (m : ℤ) + 1) = -1 := Odd.neg_one_zpow ⟨m, rfl⟩
    have o2 : (-1 : F) ^ (-(2 * (m : ℤ) + 1)) = -1 := Odd.neg_one_zpow ⟨-m - 1, by ring⟩
    have z1 : ζ ^ (2 * (m : ℤ) + 1) = ζ ^ (2 * m + 1) := by
      rw [show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [hc, n6_v170_zpow_half hM hζ, o1, o2, z1]
    ring

include hM hζ in
/-- Lemma P164 (c), `N ≡ 4 mod 10`: `D_{N+1} = 1`, `e_{N+1} = ζ^{−(N+1)/5}`. -/
lemma n6_v170_c4 (m : ℕ) (hm : 2 * M = 10 * m + 4) :
    n6_v170_D ζ (2 * M + 1) = 1 ∧ n6_v170_e ζ (2 * M + 1) = (ζ ^ (2 * m + 1))⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [n6_v170_D_XS hM hζ, n6_v170_XS_single hM hζ 0 (-(2 * m + 1)) fun n hn ↦ by
      unfold V107.idx; push_cast [hm]; omega,
      n6_v170_term_N_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc : V107.cS 0 (-(2 * m + 1)) = (M : ℤ) * (2 * m + 1) + 0 := by
      have := V107.cS_two 0 (-(2 * m + 1))
      have hM' : (M : ℤ) = 5 * m + 2 := by omega
      push_cast at this ⊢; rw [hM']; linarith
    rw [hc, n6_v170_zpow_half hM hζ, zpow_zero, mul_one, zpow_neg,
      Odd.neg_one_zpow ⟨m, by ring⟩, inv_neg, inv_one, neg_one_mul, neg_neg]
  · rw [n6_v170_e_XS hM hζ, n6_v170_XS_single hM hζ 1 (2 * m + 1) fun n hn ↦ by
      unfold V107.idx; push_cast [hm]; omega,
      n6_v170_term_zero_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc : V107.cS 1 (2 * m + 1) = (M : ℤ) * (2 * m + 1) + -(2 * m + 1) := by
      have := V107.cS_two 1 (2 * m + 1)
      have hM' : (M : ℤ) = 5 * m + 2 := by omega
      push_cast at this ⊢; rw [hM']; linarith
    have o1 : (-1 : F) ^ (2 * (m : ℤ) + 1) = -1 := Odd.neg_one_zpow ⟨m, rfl⟩
    have z1 : ζ ^ (-(2 * (m : ℤ) + 1)) = (ζ ^ (2 * m + 1))⁻¹ := by
      rw [zpow_neg, show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
    rw [hc, n6_v170_zpow_half hM hζ, o1, z1]
    ring

include hM hζ in
/-- Lemma P164 (c), `N ≡ 0 mod 10`: `D_{N+1} = ζ^{N/10} + ζ^{−N/10}`, `e_{N+1} = 0`. -/
lemma n6_v170_c0 (m : ℕ) (hm : 2 * M = 10 * m) :
    n6_v170_D ζ (2 * M + 1) = ζ ^ m + (ζ ^ m)⁻¹ ∧ n6_v170_e ζ (2 * M + 1) = 0 := by
  refine ⟨?_, ?_⟩
  · have hm0 : 0 < m := by omega
    rw [n6_v170_D_XS hM hζ, V107.XS,
      finsum_eq_sum_of_support_subset (s := ({2 * (m : ℤ), -(2 * (m : ℤ))} : Finset ℤ)) _
        fun n hn ↦ by
        rw [Function.mem_support] at hn
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra hc
        exact hn (n6_v170_term_zero hM hζ 0 n (by unfold V107.idx; push_cast [hm]; omega)
          (by unfold V107.idx; push_cast [hm]; omega)),
      sum_pair (by omega),
      n6_v170_term_zero_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega),
      n6_v170_term_N_idx _ _ _ _ (by unfold V107.idx; push_cast [hm]; omega)]
    have hc1 : V107.cS 0 (2 * m) = ((2 * M : ℕ) : ℤ) * m + m := by
      have := V107.cS_two 0 (2 * m); push_cast [hm] at this ⊢; linarith
    have hc2 : V107.cS 0 (-(2 * m)) = ((2 * M : ℕ) : ℤ) * m + -m := by
      have := V107.cS_two 0 (-(2 * m)); push_cast [hm] at this ⊢; linarith
    rw [hc1, hc2, n6_v170_zpow_red hM hζ, n6_v170_zpow_red hM hζ,
      Even.neg_one_zpow ⟨m, by ring⟩, Even.neg_one_zpow ⟨-m, by ring⟩, one_mul, one_mul,
      zpow_neg, zpow_natCast]
  · rw [n6_v170_e_XS hM hζ]
    exact n6_v170_XS_none hM hζ 1 fun n ↦ by unfold V107.idx; push_cast [hm]; omega

end General

/-- `ζ̄ = ζ⁻¹` for a root of unity in `ℂ`. -/
lemma n6_v170_conj_eq_inv {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) :
    (starRingEnd ℂ) ζ = ζ⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hN]
  simp

/-- **Lemma P164** (v170), whole.

[formalises: v170 Lemma P164]

Scope: `ζ ∈ ℂ` a primitive root of unity of even order `N = 2M`, `φ = (1 + √5)/2`,
`x = φ^{−1/N}`, `Λ₀ = λ₀`, `Λ₂ = λ₁` the finite sums of v169 (`rk_lam163`, as in
`RK.lemmaP163`); `A_k`, `S_n = A₀ ⋯ A_{n−1}` (`n6_v170_S`), `T = S_N`; `D_κ`, `e_κ` the
solutions of `y_{κ+2} = y_{κ+1} + ζ^κ y_κ` (`n6_v170_D`, `n6_v170_e`, i.e. `V107.ySeq`).
(a) the formula for every `S_n`, `T = [[D_{N+1}, D_N], [e_{N+1}, e_N]]`, `det T = −1`.
(b) `T(ζ)(−Λ₀, Λ₂)ᵀ = φ(−Λ₀, Λ₂)ᵀ`, `T(ζ̄)(Λ₂, Λ₀)ᵀ = −(1/φ)(Λ₂, Λ₀)ᵀ`, trace `1`,
`det(T − t) = 0` exactly for `t = φ, −1/φ`, and `e_N = 1 − D_{N+1}`.
(c) `[N; c](ζ) = 0` for `0 < c < N` (`V107.gb`), `D_{N+1}`, `e_{N+1}` as the sums `X₀(N)`,
`X₁(N)` of Lemma P88, and the table, written with `N = 10m + r`: `ζ^{(N−2)/10} = ζ^m`
(`r = 2`), `ζ^{−(N+1)/5} = (ζ^{2m+1})⁻¹` (`r = 4`), `ζ^{(N−1)/5} = ζ^{2m+1}` (`r = 6`),
`ζ^{−(N+2)/10} = (ζ^{m+1})⁻¹` (`r = 8`), `ζ^{±N/10} = ζ^{±m}` (`r = 0`).
The inputs the text cites are not assumed: the relation of v168 Corollary 35 and Lemma P163 (a)
are the finite identities `rk_lam_rec`, `rk_lam_shift` of `R169.lean`, the argument of the proof
of v169 Theorem 162 (iii) is redone here (`n6_v170_c_rec`, `n6_v170_T_inv_fix`), and Lemma P88
is `V107.lemmaP88`. The general-field lemmas `n6_v170_T_fix` to `n6_v170_c0` need only
`φ² = φ + 1`, `x^N φ = 1`. -/
theorem n6_v170_lemmaP164 (M : ℕ) (hM : 0 < M) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * M)) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    let Λ₀ := rk_lam163 ζ x (2 * M) 0
    let Λ₂ := rk_lam163 ζ x (2 * M) 1
    let D := n6_v170_D ζ
    let e := n6_v170_e ζ
    let T := n6_v170_S ζ (2 * M)
    ((∀ n, n6_v170_S ζ n = !![D (n + 1), ζ ^ n * D n; e (n + 1), ζ ^ n * e n]) ∧
      T = !![D (2 * M + 1), D (2 * M); e (2 * M + 1), e (2 * M)] ∧ T.det = -1) ∧
    (T *ᵥ ![-Λ₀, Λ₂] = φ • ![-Λ₀, Λ₂] ∧
      n6_v170_S ((starRingEnd ℂ) ζ) (2 * M) *ᵥ ![Λ₂, Λ₀] = (-φ⁻¹) • ![Λ₂, Λ₀] ∧
      T.trace = 1 ∧ (∀ t : ℂ, (T - t • 1).det = 0 ↔ t = φ ∨ t = -φ⁻¹) ∧
      e (2 * M) = 1 - D (2 * M + 1)) ∧
    ((∀ c : ℤ, 0 < c → c < 2 * M → V107.gb ζ (2 * M) c = 0) ∧
      D (2 * M + 1) = V107.XS ζ 0 (2 * M) ∧ e (2 * M + 1) = V107.XS ζ 1 (2 * M) ∧
      (∀ m, 2 * M = 10 * m + 2 → D (2 * M + 1) = 0 ∧ e (2 * M + 1) = ζ ^ m) ∧
      (∀ m, 2 * M = 10 * m + 4 → D (2 * M + 1) = 1 ∧ e (2 * M + 1) = (ζ ^ (2 * m + 1))⁻¹) ∧
      (∀ m, 2 * M = 10 * m + 6 → D (2 * M + 1) = 1 ∧ e (2 * M + 1) = ζ ^ (2 * m + 1)) ∧
      (∀ m, 2 * M = 10 * m + 8 → D (2 * M + 1) = 0 ∧ e (2 * M + 1) = (ζ ^ (m + 1))⁻¹) ∧
      (∀ m, 2 * M = 10 * m → D (2 * M + 1) = ζ ^ m + (ζ ^ m)⁻¹ ∧ e (2 * M + 1) = 0)) := by
  intro φ x Λ₀ Λ₂ D e T
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  obtain ⟨htr, hev, heN⟩ := n6_v170_T_eig hM hζ hφ hx
  refine ⟨⟨n6_v170_S_eq ζ, n6_v170_T_eq hζ, n6_v170_T_det hM hζ⟩,
    ⟨n6_v170_T_fix hM hζ hφ hx, ?_, htr, hev, heN⟩,
    ⟨fun c h0 h1 ↦ n6_v170_gb_zero hM hζ c h0 h1, n6_v170_D_XS hM hζ, n6_v170_e_XS hM hζ,
      n6_v170_c2 hM hζ, n6_v170_c4 hM hζ, n6_v170_c6 hM hζ, n6_v170_c8 hM hζ,
      n6_v170_c0 hM hζ⟩⟩
  rw [n6_v170_conj_eq_inv hζ (by omega)]
  exact n6_v170_T_inv_fix hM hζ hφ hx

end MockTheta.N6
