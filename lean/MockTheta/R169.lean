module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# v169 Lemma P163: the monodromy `𝑴(ζ)` of the finite sums `Λ_e(ζ)`

`ζ` a primitive root of unity of order `N = 2M`, `x^N = 1/φ` with `φ² = φ + 1`, and
`λ_k = Λ_{2k}(ζ) = Σ_{c<N} ζ^{c²+kc} x^{2c+k} / (−ζx; ζ)_c`. The relation
`λ_k + λ_{k+1} = ζ^{1+k} λ_{k+2}` (the last claim of v168 Corollary 35) is a finite algebraic
identity here (`rk_lam_rec`): it reduces to `1 − x^N = x^{2N}`, that is `φ² = φ + 1`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace MockTheta.RK

section P163

variable {F : Type*} [Field F] {ζ x φ : F} {M : ℕ}

/-- `(−ζx; ζ)_c = ∏_{j<c} (1 + ζ^{j+1} x)`. -/
def rk_P163 (ζ x : F) (c : ℕ) : F := ∏ j ∈ range c, (1 + ζ ^ (j + 1) * x)

/-- `λ_k = Λ_{2k}(ζ) = Σ_{c<N} ζ^{c²+kc} x^{2c+k} / (−ζx; ζ)_c`. -/
def rk_lam163 (ζ x : F) (N k : ℕ) : F :=
  ∑ c ∈ range N, ζ ^ (c ^ 2 + k * c) * x ^ (2 * c + k) / rk_P163 ζ x c

/-- The step matrix `S_k = [[0, 1], [ζ^{−(k+1)}, ζ^{−(k+1)}]]`. -/
def rk_S163 (ζ : F) (k : ℕ) : Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; (ζ ^ (k + 1))⁻¹, (ζ ^ (k + 1))⁻¹]

/-- `S_{n−1} ⋯ S₁ S₀`; the monodromy is `rk_M163 ζ N`. -/
def rk_M163 (ζ : F) : ℕ → Matrix (Fin 2) (Fin 2) F
  | 0 => 1
  | n + 1 => rk_S163 ζ n * rk_M163 ζ n

variable (hM : 0 < M) (hζ : IsPrimitiveRoot ζ (2 * M)) (hφ : φ ^ 2 = φ + 1)
  (hx : x ^ (2 * M) * φ = 1)

include hM hζ in
lemma rk_zeta163_ne : ζ ≠ 0 := hζ.ne_zero (by omega)

include hM hζ in
lemma rk_zetaM163 : ζ ^ M = -1 := by
  have := hζ.pow_of_dvd (by omega : M ≠ 0) (dvd_mul_left M 2)
  rw [Nat.mul_div_cancel _ hM] at this
  exact this.eq_neg_one_of_two_right

include hx in
lemma rk_phi163_ne : φ ≠ 0 := by
  rintro rfl
  simp at hx

include hφ hx in
lemma rk_xN163 : x ^ (2 * M) ≠ 1 := by
  intro h
  rw [h, one_mul] at hx
  rw [hx] at hφ
  exact one_ne_zero (by linear_combination -hφ)

include hM hζ hφ hx in
lemma rk_fac163_ne (j : ℕ) : 1 + ζ ^ j * x ≠ 0 := by
  intro h
  apply rk_xN163 hφ hx
  have : x = -(ζ ^ j)⁻¹ := by
    have hz : ζ ^ j ≠ 0 := pow_ne_zero _ (rk_zeta163_ne hM hζ)
    field_simp
    linear_combination h
  rw [this, neg_pow, inv_pow, ← pow_mul, mul_comm j (2 * M), pow_mul ζ (2 * M),
    hζ.pow_eq_one, one_pow, inv_one, mul_one, pow_mul, neg_one_sq, one_pow]

include hM hζ hφ hx

lemma rk_P163_ne (c : ℕ) : rk_P163 ζ x c ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ ↦ rk_fac163_ne hM hζ hφ hx (j + 1)

omit hφ hx in
/-- `∏_{j<N} (1 + ζ^j x) = 1 − x^N` for `N` even. -/
lemma rk_prod163 : ∏ j ∈ range (2 * M), (1 + ζ ^ j * x) = 1 - x ^ (2 * M) := by
  have hP := congrArg (eval (-1 : F))
    (X_pow_sub_C_eq_prod hζ (α := x) (a := x ^ (2 * M)) (by omega) rfl)
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at hP
  rw [pow_mul, neg_one_sq, one_pow] at hP
  rw [hP, show (∏ i ∈ range (2 * M), (-1 - ζ ^ i * x)) =
    ∏ i ∈ range (2 * M), ((-1) * (1 + ζ ^ i * x)) from prod_congr rfl fun _ _ ↦ by ring,
    prod_mul_distrib, prod_const, card_range, pow_mul, neg_one_sq, one_pow, one_mul]

omit hφ hx in
/-- `(1 + x) (−ζx; ζ)_{N−1} = 1 − x^N`. -/
lemma rk_P163_last : (1 + x) * rk_P163 ζ x (2 * M - 1) = 1 - x ^ (2 * M) := by
  rw [← rk_prod163 hM hζ, rk_P163, show 2 * M = 2 * M - 1 + 1 by omega, prod_range_succ',
    pow_zero, one_mul, mul_comm, show 2 * M - 1 + 1 - 1 = 2 * M - 1 by omega]


/-- The relation `λ_k + λ_{k+1} = ζ^{1+k} λ_{k+2}` of v168 Corollary 35, as a finite identity. -/
lemma rk_lam_rec (k : ℕ) :
    rk_lam163 ζ x (2 * M) k + rk_lam163 ζ x (2 * M) (k + 1) =
      ζ ^ (1 + k) * rk_lam163 ζ x (2 * M) (k + 2) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * M = n + 1 := ⟨2 * M - 1, by omega⟩
  have hy : (1 + x) * rk_P163 ζ x n = x ^ (n + 1) * x ^ (n + 1) := by
    have h := rk_P163_last hM hζ (x := x)
    rw [show 2 * M - 1 = n by omega] at h
    rw [h, ← hn]
    linear_combination (x ^ (2 * M)) ^ 2 * hφ - (x ^ (2 * M) * φ + 1 - x ^ (2 * M)) * hx
  have hz : ζ ^ (n + 1) = 1 := hn ▸ hζ.pow_eq_one
  have hP := rk_P163_ne hM hζ hφ hx
  have hf := rk_fac163_ne hM hζ hφ hx
  unfold rk_lam163
  rw [hn, ← sum_add_distrib, sum_range_succ', mul_sum, sum_range_succ]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c _ ↦ ?_) ?_
  · rw [rk_P163, prod_range_succ, ← rk_P163]
    have h1 := hP c
    have h2 := hf (c + 1)
    field_simp
    ring
  · have hn' : ζ ^ (1 + k) * ζ ^ (n ^ 2 + (k + 2) * n) = 1 := by
      rw [← pow_add, show 1 + k + (n ^ 2 + (k + 2) * n) = (n + 1) * (n + 1 + k) by ring,
        pow_mul, hz, one_pow]
    have h1 := hP n
    rw [rk_P163, prod_range_zero, ← mul_div_assoc, ← mul_assoc, hn', one_mul,
      eq_div_iff h1]
    rw [show 2 * n + (k + 2) = k + (n + 1) + (n + 1) by ring,
      show x ^ (k + (n + 1) + (n + 1)) = x ^ k * (x ^ (n + 1) * x ^ (n + 1)) by ring, ← hy]
    simp
    ring

omit hM hφ in
/-- Lemma P163 (a): `Λ_{e+2N} = Λ_e / φ`, here `λ_{k+N} = λ_k / φ`. -/
lemma rk_lam_shift (k : ℕ) :
    rk_lam163 ζ x (2 * M) (k + 2 * M) = rk_lam163 ζ x (2 * M) k / φ := by
  have hx' : x ^ (2 * M) = φ⁻¹ := eq_inv_of_mul_eq_one_left hx
  unfold rk_lam163
  rw [sum_div]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [show c ^ 2 + (k + 2 * M) * c = c ^ 2 + k * c + 2 * M * c by ring, pow_add, pow_mul,
    hζ.pow_eq_one, one_pow, mul_one, show 2 * c + (k + 2 * M) = 2 * c + k + 2 * M by ring,
    pow_add x, hx']
  ring

/-- `S_{n−1} ⋯ S₀ (λ₀, λ₁)ᵀ = (λ_n, λ_{n+1})ᵀ`. -/
lemma rk_M163_vec (n : ℕ) :
    rk_M163 ζ n *ᵥ ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] =
      ![rk_lam163 ζ x (2 * M) n, rk_lam163 ζ x (2 * M) (n + 1)] := by
  induction n with
  | zero => simp [rk_M163]
  | succ n ih =>
    rw [rk_M163, ← mulVec_mulVec, ih]
    have h := rk_lam_rec hM hζ hφ hx n
    have hz : ζ ^ (1 + n) ≠ 0 := pow_ne_zero _ (rk_zeta163_ne hM hζ)
    ext i
    fin_cases i
    · simp [rk_S163, mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [rk_S163, mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_zero,
        empty_val', cons_val_fin_one]
      rw [show n + 1 + 1 = n + 2 by ring]
      rw [show 1 + n = n + 1 by ring] at h hz
      field_simp
      linear_combination h

/-- If `λ₀ = λ₁ = 0` then every `λ_k = 0`. -/
lemma rk_lam_zero (h0 : rk_lam163 ζ x (2 * M) 0 = 0) (h1 : rk_lam163 ζ x (2 * M) 1 = 0)
    (k : ℕ) : rk_lam163 ζ x (2 * M) k = 0 ∧ rk_lam163 ζ x (2 * M) (k + 1) = 0 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := rk_lam_rec hM hζ hφ hx k
    rw [ih.1, ih.2, add_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (rk_zeta163_ne hM hζ))

/-- Lemma P163 (b), second claim: `v = (Λ₀, Λ₂)ᵀ ≠ 0` (the Vandermonde argument). -/
lemma rk_v163_ne : ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] ≠ 0 := by
  intro hv
  have h0 : rk_lam163 ζ x (2 * M) 0 = 0 := by simpa using congrFun hv 0
  have h1 : rk_lam163 ζ x (2 * M) 1 = 0 := by simpa using congrFun hv 1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_mul] at hx
    exact zero_ne_one hx
  set w : Fin (2 * M) → F := fun c ↦ ζ ^ ((c : ℕ) ^ 2) * x ^ (2 * (c : ℕ)) / rk_P163 ζ x c
  have hw : w ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [w, rk_P163] at this
  have hdet : (vandermonde fun c : Fin (2 * M) ↦ ζ ^ (c : ℕ)).det ≠ 0 := by
    refine det_vandermonde_ne_zero_iff.2 fun a b hab ↦ Fin.ext ?_
    exact hζ.pow_inj a.2 b.2 hab
  refine hdet (exists_vecMul_eq_zero_iff.1 ⟨w, hw, funext fun j ↦ ?_⟩)
  have hk := (rk_lam_zero hM hζ hφ hx h0 h1 j).1
  simp only [vecMul, dotProduct, vandermonde_apply, Pi.zero_apply]
  rw [rk_lam163, ← Fin.sum_univ_eq_sum_range] at hk
  have : ∑ c : Fin (2 * M), w c * (ζ ^ (c : ℕ)) ^ (j : ℕ) =
      (x ^ (j : ℕ))⁻¹ * ∑ c : Fin (2 * M), ζ ^ ((c : ℕ) ^ 2 + (j : ℕ) * c) *
        x ^ (2 * (c : ℕ) + j) / rk_P163 ζ x c := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    have := pow_ne_zero (j : ℕ) hx0
    simp only [w]
    field_simp
    ring
  rw [this, hk, mul_zero]

omit hM hζ hφ hx in
/-- `det S_k = −ζ^{−(k+1)}`, so `det (S_{n−1} ⋯ S₀) = ∏_{k<n} (−ζ^{−(k+1)})`. -/
lemma rk_M163_det (n : ℕ) : (rk_M163 ζ n).det = ∏ k ∈ range n, -(ζ ^ (k + 1))⁻¹ := by
  induction n with
  | zero => simp [rk_M163]
  | succ n ih => rw [rk_M163, det_mul, ih, prod_range_succ, rk_S163, det_fin_two_of]; ring

omit hφ hx in
/-- Lemma P163 (c), first claim: `det 𝑴(ζ) = −1`. -/
lemma rk_M163_det_eq : (rk_M163 ζ (2 * M)).det = -1 := by
  have hs : ∑ k ∈ range (2 * M), (k + 1) = M * (2 * M + 1) := by
    have := sum_range_id_mul_two (2 * M + 1)
    rw [sum_range_succ'] at this
    simp only [add_zero] at this
    have h2 : (2 * M + 1) * (2 * M + 1 - 1) = 2 * (M * (2 * M + 1)) := by
      rw [show 2 * M + 1 - 1 = 2 * M by omega]; ring
    omega
  rw [rk_M163_det, prod_neg, prod_inv_distrib, prod_pow_eq_pow_sum, hs, pow_mul,
    rk_zetaM163 hM hζ, card_range, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ, pow_mul,
    neg_one_sq, one_pow, one_mul, inv_neg, inv_one]

/-- Lemma P163 (b), first claim: `𝑴(ζ) v = v/φ`. -/
lemma rk_M163_fix :
    rk_M163 ζ (2 * M) *ᵥ ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] =
      φ⁻¹ • ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] := by
  have h0 := rk_lam_shift hζ hx 0
  have h1 := rk_lam_shift hζ hx 1
  rw [zero_add] at h0
  rw [add_comm 1] at h1
  rw [rk_M163_vec hM hζ hφ hx, h0, h1]
  ext i
  fin_cases i <;> simp [div_eq_inv_mul]

/-- The monodromy `𝑴(ζ) = S_{N−1} ⋯ S₀` has `𝑴 v = v/φ`; with `det 𝑴 = −1` its trace is `−1`
and its eigenvalues are `1/φ` and `−φ`. -/
lemma rk_M163_eig :
    (rk_M163 ζ (2 * M)).trace = -1 ∧
      ∀ t : F, (rk_M163 ζ (2 * M) - t • 1).det = 0 ↔ t = φ⁻¹ ∨ t = -φ := by
  have hφ0 := rk_phi163_ne hx
  have hv := rk_M163_fix hM hζ hφ hx
  have hne := rk_v163_ne hM hζ hφ hx
  have hd := rk_M163_det_eq hM hζ (ζ := ζ)
  set A := rk_M163 ζ (2 * M)
  set v0 := rk_lam163 ζ x (2 * M) 0
  set v1 := rk_lam163 ζ x (2 * M) 1
  have E1 : A 0 0 * v0 + A 0 1 * v1 = φ⁻¹ * v0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
  have E2 : A 1 0 * v0 + A 1 1 * v1 = φ⁻¹ * v1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
  rw [det_fin_two] at hd
  set μ := φ⁻¹ with hμ
  have hμφ : μ * φ = 1 := inv_mul_cancel₀ hφ0
  clear_value μ
  set p := μ ^ 2 - (A 0 0 + A 1 1) * μ - 1
  have p0 : p * v0 = 0 := by linear_combination (A 1 1 - μ) * E1 - A 0 1 * E2 - v0 * hd
  have p1 : p * v1 = 0 := by linear_combination (-A 1 0) * E1 + (A 0 0 - μ) * E2 - v1 * hd
  have hp : p = 0 := by
    by_contra hp
    apply hne
    ext i
    fin_cases i
    · simpa using (mul_eq_zero.1 p0).resolve_left hp
    · simpa using (mul_eq_zero.1 p1).resolve_left hp
  have htr : A 0 0 + A 1 1 = -1 := by
    have : (A 0 0 + A 1 1 + 1) * φ = 0 := by
      linear_combination (-φ ^ 2) * hp + (μ * φ + 1 - (A 0 0 + A 1 1) * φ) * hμφ - hφ
    exact add_eq_zero_iff_eq_neg.1 ((mul_eq_zero.1 this).resolve_right hφ0)
  refine ⟨by rw [trace_fin_two]; exact htr, fun t ↦ ?_⟩
  have hdet : (A - t • 1).det = (t - μ) * (t + φ) := by
    rw [det_fin_two]
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, mul_zero, sub_zero,
      one_ne_zero]
    have hfm : φ - μ - 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination hφ - hμφ : (φ - μ - 1) * φ = 0)).resolve_right hφ0
    linear_combination (-t) * htr + hd - t * hfm + hμφ
  rw [hdet, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

omit hM hζ hφ hx in
/-- Over `ℂ`, `φ = (1 + √5)/2` and `x = φ^{−1/N}` satisfy the hypotheses on `φ` and `x`. -/
lemma rk_P163_C (M : ℕ) (hM : 0 < M) :
    ((Real.goldenRatio : ℂ)) ^ 2 = (Real.goldenRatio : ℂ) + 1 ∧
      ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ) ^ (2 * M) * (Real.goldenRatio : ℂ) = 1 := by
  refine ⟨by exact_mod_cast Real.goldenRatio_sq, ?_⟩
  have hg := Real.goldenRatio_pos
  have : (Real.goldenRatio ^ (-1 / (2 * M : ℝ))) ^ (2 * M) * Real.goldenRatio = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    have hM' : (2 * M : ℝ) ≠ 0 := by positivity
    rw [show -1 / (2 * M : ℝ) * ((2 * M : ℕ) : ℝ) = -1 by push_cast; field_simp, Real.rpow_neg_one,
      inv_mul_cancel₀ hg.ne']
  exact_mod_cast this

end P163

/-- **Lemma P163** (v169), whole.

[formalises: v169 Lemma P163]

Scope: `ζ ∈ ℂ` a primitive root of unity of even order `N = 2M`, `φ = (1 + √5)/2`,
`x = φ^{−1/N}`, `λ_k = Λ_{2k}(ζ)` (`rk_lam163`), `S_k` and `𝑴 = S_{N−1} ⋯ S₀` as in v169.
(a) as `λ_{k+N} = λ_k/φ`, i.e. `Λ_{e+2N} = Λ_e/φ` for even `e ≥ 0`; (b) `𝑴 v = v/φ` and `v ≠ 0`
for `v = (Λ₀, Λ₂)ᵀ`; (c) `det 𝑴 = −1`, trace `−1`, and `det(𝑴 − t) = 0` exactly for
`t = 1/φ, −φ`. The relation of v168 Corollary 35 that the text assumes is proved here as a
finite identity (`rk_lam_rec`), so nothing is assumed. The lemmas `rk_lam_shift` to
`rk_M163_eig` hold in any field with `φ² = φ + 1` and `x^N φ = 1`. -/
theorem lemmaP163 (M : ℕ) (hM : 0 < M) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * M)) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    (∀ k : ℕ, rk_lam163 ζ x (2 * M) (k + 2 * M) = rk_lam163 ζ x (2 * M) k / φ) ∧
    (rk_M163 ζ (2 * M) *ᵥ ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] =
        φ⁻¹ • ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] ∧
      ![rk_lam163 ζ x (2 * M) 0, rk_lam163 ζ x (2 * M) 1] ≠ 0) ∧
    ((rk_M163 ζ (2 * M)).det = -1 ∧ (rk_M163 ζ (2 * M)).trace = -1 ∧
      ∀ t : ℂ, (rk_M163 ζ (2 * M) - t • 1).det = 0 ↔ t = φ⁻¹ ∨ t = -φ) := by
  intro φ x
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  exact ⟨rk_lam_shift hζ hx, ⟨rk_M163_fix hM hζ hφ hx, rk_v163_ne hM hζ hφ hx⟩,
    rk_M163_det_eq hM hζ, rk_M163_eig hM hζ hφ hx⟩

end MockTheta.RK
