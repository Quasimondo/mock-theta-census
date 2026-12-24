module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The finite parts of v209: the matrices of Theorem 219 and Lemma P237 (e)

v209 is analytic as a whole (Zwegers' completed functions, `K₀`-series, `τ ↦ −1/τ`). Its finite
parts are formalised here for every `k`: the matrix identities of Theorem 219 (b), (c) by sums of
cosines over odd residues, and the arithmetic of the criterion in Lemma P237 (e).
-/

@[expose] public section

open Real Finset

namespace MockTheta.V209

/-- `2 sin x · Σ_{t<n} cos((2t + 1)x) = sin(2nx)` (telescoping). -/
lemma two_sin_mul_sum_cos (x : ℝ) (n : ℕ) :
    2 * sin x * ∑ t ∈ range n, cos ((2 * t + 1) * x) = sin (2 * n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : 2 * ((n + 1 : ℕ) : ℝ) * x = (2 * n + 1) * x + x := by push_cast; ring
    have h2 : 2 * (n : ℝ) * x = (2 * n + 1) * x - x := by ring
    rw [h1, h2, sin_add, sin_sub]; ring

/-- The cosine sum over a full set of odd residues: for `|e| < 2P`,
`Σ_{i<P} cos((2i + 1)πe/(2P)) = P` if `e = 0` and `0` otherwise. -/
lemma sum_cos_odd (P : ℕ) (hP : 0 < P) (e : ℤ) (he : |e| < 2 * P) :
    ∑ i ∈ range P, cos ((2 * i + 1) * (π * e / (2 * P))) = if e = 0 then (P : ℝ) else 0 := by
  split_ifs with h0
  · simp [h0]
  · set x := π * e / (2 * P)
    have hx : sin x ≠ 0 := by
      have hP' : (0 : ℝ) < P := by exact_mod_cast hP
      have he' : |(e : ℝ)| < 2 * P := by exact_mod_cast he
      rw [Ne, sin_eq_zero_iff_of_lt_of_lt]
      · simp only [x, div_eq_zero_iff, mul_eq_zero, pi_ne_zero, Int.cast_eq_zero, h0, false_or,
          or_false]; simp only [OfNat.ofNat_ne_zero, false_or]; exact hP'.ne'
      · rw [lt_div_iff₀ (by positivity)]; nlinarith [abs_lt.1 he', pi_pos]
      · rw [div_lt_iff₀ (by positivity)]; nlinarith [abs_lt.1 he', pi_pos]
    have h := two_sin_mul_sum_cos x P
    rw [show 2 * (P : ℝ) * x = e * π by simp only [x]; field_simp, sin_int_mul_pi] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hx)
    · exact h

/-- For `p′ = 2k + 1` and `0 < |f| < p′`: `Σ_{t<k} cos((2t + 1)πf/p′) = −(−1)^f/2`. -/
lemma sum_cos_half (k : ℕ) (f : ℤ) (hf : f ≠ 0) (hf' : |f| < 2 * k + 1) :
    ∑ t ∈ range k, cos ((2 * t + 1) * (π * f / (2 * k + 1))) = -((-1 : ℝ) ^ f) / 2 := by
  set x := π * f / (2 * k + 1)
  have hx : sin x ≠ 0 := by
    have he' : |(f : ℝ)| < 2 * k + 1 := by exact_mod_cast hf'
    rw [Ne, sin_eq_zero_iff_of_lt_of_lt]
    · simp only [x, div_eq_zero_iff, mul_eq_zero, pi_ne_zero, Int.cast_eq_zero, hf, false_or,
        or_false]; positivity
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [abs_lt.1 he', pi_pos]
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [abs_lt.1 he', pi_pos]
  have h := two_sin_mul_sum_cos x k
  have e1 : 2 * (k : ℝ) * x = f * π - x := by simp only [x]; field_simp; ring
  rw [e1, sin_sub, sin_int_mul_pi, zero_mul, zero_sub,
    show cos (f * π) = (-1) ^ f by simpa using cos_add_int_mul_pi 0 f] at h
  field_simp
  have : 2 * sin x * (∑ t ∈ range k, cos ((2 * t + 1) * x) + (-1) ^ f / 2) = 0 := by
    rw [mul_add, h]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hx)
  · linear_combination 2 * h

lemma sum_cos_mul_cos (n : ℕ) (x y : ℝ) :
    ∑ i ∈ range n, cos ((2 * i + 1) * x) * cos ((2 * i + 1) * y) =
      (∑ i ∈ range n, cos ((2 * i + 1) * (x - y)) +
        ∑ i ∈ range n, cos ((2 * i + 1) * (x + y))) / 2 := by
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub, mul_add, cos_sub, cos_add]; ring

variable (k : ℕ)

/-- `C₁ = [cos(παj/(2p))]`, `0 ≤ α ≤ p − 1`, `j = 2i + 1` odd in `[1, 2p − 1]`, `p = 2k + 2`. -/
noncomputable def C1 : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℝ :=
  fun α i ↦ cos ((2 * (i : ℕ) + 1) * (π * (α : ℕ) / (2 * (2 * k + 2))))

/-- `C₂ = [cos(πβl/(2p′))]`, `β = 2b + 1`, `l = 2t + 1` odd in `[1, 2k − 1]`, `p′ = 2k + 1`. -/
noncomputable def C2 : Matrix (Fin k) (Fin k) ℝ :=
  fun b t ↦ cos ((2 * (t : ℕ) + 1) * (π * (2 * (b : ℕ) + 1) / (2 * (2 * k + 1))))

/-- `[cos(πjj′/(4P))]` for `j = 2i + 1`, `j′ = 2i′ + 1` odd in `[1, 2P − 1]`. -/
noncomputable def KcP (P : ℕ) : Matrix (Fin P) (Fin P) ℝ :=
  fun i i' ↦ cos ((2 * (i' : ℕ) + 1) * ((2 * (i : ℕ) + 1) * π / (4 * P)))

/-- `K₁ = [cos(πjj′/(4p))]`, `j, j′` odd in `[1, 2p − 1]`, `p = 2k + 2`. -/
noncomputable def K1 : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℝ := KcP (2 * k + 2)

lemma C2_symm (b t : Fin k) : C2 k b t = C2 k t b := by
  simp only [C2]; congr 1; ring

lemma KcP_symm (P : ℕ) (i i' : Fin P) : KcP P i i' = KcP P i' i := by
  simp only [KcP]; congr 1; ring

/-- `C₁C₁ᵀ = (p/2)·diag(2, 1, …, 1)`. -/
lemma C1_mul_transpose : C1 k * (C1 k).transpose =
    ((2 * k + 2 : ℝ) / 2) • Matrix.diagonal fun α ↦ if α = 0 then (2 : ℝ) else 1 := by
  ext α β
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, C1]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ cos ((2 * (i : ℝ) + 1) * (π * (α : ℕ) /
    (2 * (2 * k + 2)))) * cos ((2 * (i : ℝ) + 1) * (π * (β : ℕ) / (2 * (2 * k + 2))))),
    sum_cos_mul_cos]
  have hα := α.isLt
  have hβ := β.isLt
  have e1 := sum_cos_odd (2 * k + 2) (by omega) ((α : ℕ) - (β : ℕ) : ℤ) (by
    rw [abs_lt]; push_cast; omega)
  have e2 := sum_cos_odd (2 * k + 2) (by omega) ((α : ℕ) + (β : ℕ) : ℤ) (by
    rw [abs_lt]; push_cast; omega)
  push_cast at e1 e2
  rw [show π * ((α : ℕ) : ℝ) / (2 * (2 * k + 2)) - π * ((β : ℕ) : ℝ) / (2 * (2 * k + 2)) =
    π * (((α : ℕ) : ℝ) - ((β : ℕ) : ℝ)) / (2 * (2 * k + 2)) by ring,
    show π * ((α : ℕ) : ℝ) / (2 * (2 * k + 2)) + π * ((β : ℕ) : ℝ) / (2 * (2 * k + 2)) =
    π * (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / (2 * (2 * k + 2)) by ring, e1, e2]
  by_cases h : α = β
  · subst h
    by_cases h0 : α = 0
    · subst h0; simp
    · have : (α : ℕ) ≠ 0 := fun h' ↦ h0 (Fin.ext h')
      simp [h0, this]
  · have h1 : ((α : ℕ) : ℤ) - (β : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext (by omega))
    have h2 : ((α : ℕ) : ℤ) + (β : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext (by omega))
    simp [h, h1, h2]

/-- `KcP(P)² = (P/2)·1`; for `P = p` this is `K₁² = (p/2)·1`. -/
lemma KcP_sq (P : ℕ) : KcP P * KcP P = ((P : ℝ) / 2) • (1 : Matrix (Fin P) (Fin P) ℝ) := by
  ext i i''
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp_rw [KcP_symm P _ i'']
  simp only [KcP]
  rw [Fin.sum_univ_eq_sum_range (fun i' ↦ cos ((2 * (i' : ℝ) + 1) * ((2 * ((i : ℕ) : ℝ) + 1) * π /
    (4 * P))) * cos ((2 * (i' : ℝ) + 1) * ((2 * ((i'' : ℕ) : ℝ) + 1) * π / (4 * P)))),
    sum_cos_mul_cos]
  have hP : 0 < P := Fin.pos i
  have hi := i.isLt
  have hi' := i''.isLt
  have e1 := sum_cos_odd P hP ((i : ℕ) - (i'' : ℕ) : ℤ) (by rw [abs_lt]; omega)
  have e2 := sum_cos_odd P hP ((i : ℕ) + (i'' : ℕ) + 1 : ℤ) (by rw [abs_lt]; omega)
  push_cast at e1 e2
  rw [show (2 * ((i : ℕ) : ℝ) + 1) * π / (4 * P) - (2 * ((i'' : ℕ) : ℝ) + 1) * π / (4 * P) =
    π * (((i : ℕ) : ℝ) - ((i'' : ℕ) : ℝ)) / (2 * P) by field_simp; ring,
    show (2 * ((i : ℕ) : ℝ) + 1) * π / (4 * P) + (2 * ((i'' : ℕ) : ℝ) + 1) * π / (4 * P) =
    π * (((i : ℕ) : ℝ) + ((i'' : ℕ) : ℝ) + 1) / (2 * P) by field_simp; ring, e1, e2]
  have h2 : ((i : ℕ) : ℤ) + (i'' : ℕ) + 1 ≠ 0 := by omega
  by_cases h : i = i''
  · subst h; simp [h2]
  · have h1 : ((i : ℕ) : ℤ) - (i'' : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext (by omega))
    simp [h, h1, h2]

lemma K1_sq : K1 k * K1 k = ((2 * k + 2 : ℝ) / 2) • (1 : Matrix _ _ ℝ) := by
  rw [K1, KcP_sq]; push_cast; rfl

/-- `C₂² = (p′/4)·1`. -/
lemma C2_sq : C2 k * C2 k = ((2 * k + 1 : ℝ) / 4) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext b b''
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp_rw [C2_symm k _ b'']
  simp only [C2]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ cos ((2 * (t : ℝ) + 1) * (π * (2 * ((b : ℕ) : ℝ) + 1) /
    (2 * (2 * k + 1)))) * cos ((2 * (t : ℝ) + 1) * (π * (2 * ((b'' : ℕ) : ℝ) + 1) /
    (2 * (2 * k + 1))))), sum_cos_mul_cos]
  have hb := b.isLt
  have hb' := b''.isLt
  have h2 : ((b : ℕ) : ℤ) + (b'' : ℕ) + 1 ≠ 0 := by omega
  have e2 := sum_cos_half k ((b : ℕ) + (b'' : ℕ) + 1 : ℤ) h2 (by rw [abs_lt]; omega)
  push_cast at e2
  rw [show π * (2 * ((b : ℕ) : ℝ) + 1) / (2 * (2 * k + 1)) +
    π * (2 * ((b'' : ℕ) : ℝ) + 1) / (2 * (2 * k + 1)) =
    π * (((b : ℕ) : ℝ) + ((b'' : ℕ) : ℝ) + 1) / (2 * k + 1) by field_simp; ring, e2]
  by_cases h : b = b''
  · subst h
    have o : Odd (((b : ℕ) : ℤ) + (b : ℕ) + 1) := ⟨b, by ring⟩
    simp only [sub_self, mul_zero, cos_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
      ite_true, o.neg_one_zpow]
    ring
  · have h1 : ((b : ℕ) : ℤ) - (b'' : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext (by omega))
    have e1 := sum_cos_half k ((b : ℕ) - (b'' : ℕ) : ℤ) h1 (by rw [abs_lt]; omega)
    push_cast at e1
    rw [show π * (2 * ((b : ℕ) : ℝ) + 1) / (2 * (2 * k + 1)) -
      π * (2 * ((b'' : ℕ) : ℝ) + 1) / (2 * (2 * k + 1)) =
      π * (((b : ℕ) : ℝ) - ((b'' : ℕ) : ℝ)) / (2 * k + 1) by field_simp; ring, e1]
    have : (-1 : ℝ) ^ (((b : ℕ) : ℤ) + (b'' : ℕ) + 1) =
        -(-1 : ℝ) ^ (((b : ℕ) : ℤ) - (b'' : ℕ)) := by
      rw [show ((b : ℕ) : ℤ) + (b'' : ℕ) + 1 = ((b : ℕ) - (b'' : ℕ)) + (2 * (b'' : ℕ) + 1) by ring,
        zpow_add₀ (by norm_num),
        (show Odd (2 * ((b'' : ℕ) : ℤ) + 1) from ⟨(b'' : ℕ), by ring⟩).neg_one_zpow]
      ring
    simp only [h, ite_false, this]
    ring

open scoped Kronecker

/-- `ε_0 = ½`, `ε_α = 1` for `α ≥ 1`. -/
noncomputable def epsC : Fin (2 * k + 2) → ℝ := fun α ↦ if α = 0 then 1 / 2 else 1

/-- `C = (2/√(pp′))·C₁ ⊗ C₂`. -/
noncomputable def Cmat : Matrix (Fin (2 * k + 2) × Fin k) (Fin (2 * k + 2) × Fin k) ℝ :=
  (2 / √((2 * k + 2) * (2 * k + 1))) • (C1 k ⊗ₖ C2 k)

/-- `C⁻¹ = (4/√(pp′))·(C₁ᵀ·diag(ε)) ⊗ C₂`. -/
noncomputable def Cinv : Matrix (Fin (2 * k + 2) × Fin k) (Fin (2 * k + 2) × Fin k) ℝ :=
  (4 / √((2 * k + 2) * (2 * k + 1))) • (((C1 k).transpose * Matrix.diagonal (epsC k)) ⊗ₖ C2 k)

lemma Cmat_mul_Cinv : Cmat k * Cinv k = 1 := by
  have hd : Matrix.diagonal (fun α : Fin (2 * k + 2) ↦ if α = 0 then (2 : ℝ) else 1) *
      Matrix.diagonal (epsC k) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext α; simp only [epsC]; split_ifs <;> norm_num
  have hs : √((2 * (k : ℝ) + 2) * (2 * k + 1)) ≠ 0 := by positivity
  rw [Cmat, Cinv, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc,
    C1_mul_transpose, Matrix.smul_mul, hd, C2_sq, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul, smul_smul, smul_smul]
  convert one_smul ℝ (1 : Matrix (Fin (2 * k + 2) × Fin k) (Fin (2 * k + 2) × Fin k) ℝ)
  field_simp
  rw [Real.sq_sqrt (by positivity)]

lemma Cinv_mul_Cmat : Cinv k * Cmat k = 1 := mul_eq_one_comm.1 (Cmat_mul_Cinv k)

/-! ### `K₂` -/

lemma negpow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℝ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- `cos((2m + 1)π/2 − x) = (−1)^m sin x`. -/
lemma cos_odd_half_pi_sub (m : ℕ) (x : ℝ) : cos ((2 * m + 1) * π / 2 - x) = (-1) ^ m * sin x := by
  rw [show (2 * m + 1) * π / 2 - x = (π / 2 - x) + m * π by ring, cos_add_nat_mul_pi,
    cos_pi_div_two_sub]

/-- `cos((2t + 1)π/4) = (−1)^t sin((2t + 1)π/4)`. -/
lemma cos_odd_quarter (t : ℕ) :
    cos ((2 * t + 1) * π / 4) = (-1) ^ t * sin ((2 * t + 1) * π / 4) := by
  induction t with
  | zero => simp [cos_pi_div_four, sin_pi_div_four]
  | succ t ih =>
    have e : (2 * ((t + 1 : ℕ) : ℝ) + 1) * π / 4 = (2 * t + 1) * π / 4 + π / 2 := by push_cast; ring
    rw [e, cos_add_pi_div_two, sin_add_pi_div_two, pow_succ, ih]
    have : ((-1 : ℝ) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (sin ((2 * t + 1) * π / 4)) * this

/-- `K₂ = [cos(πll′/(4p′)) − σ_{l,l′}·sin(πll′/(4p′))]`, `l = 2t + 1`, `l′ = 2t′ + 1` odd in
`[1, 2k − 1]`, `σ_{l,l′} = (−1)^{(p′−l)/2 + (l′−1)/2} = (−1)^{k−t+t′}`. -/
noncomputable def K2 : Matrix (Fin k) (Fin k) ℝ := fun t t' ↦
  cos ((2 * (t' : ℕ) + 1) * ((2 * (t : ℕ) + 1) * π / (4 * (2 * k + 1)))) -
    (-1) ^ (k - (t : ℕ) + (t' : ℕ)) *
      sin ((2 * (t' : ℕ) + 1) * ((2 * (t : ℕ) + 1) * π / (4 * (2 * k + 1))))

/-- `K₂` is symmetric. -/
lemma K2_symm : (K2 k).transpose = K2 k := by
  ext t t'
  simp only [Matrix.transpose_apply, K2]
  have ht := t.isLt
  have ht' := t'.isLt
  have hθ : (2 * ((t : ℕ) : ℝ) + 1) * ((2 * ((t' : ℕ) : ℝ) + 1) * π / (4 * (2 * k + 1))) =
      (2 * ((t' : ℕ) : ℝ) + 1) * ((2 * ((t : ℕ) : ℝ) + 1) * π / (4 * (2 * k + 1))) := by ring
  rw [hθ, negpow_congr (a := k - (t' : ℕ) + (t : ℕ)) (b := k - (t : ℕ) + (t' : ℕ)) (by omega)]

/-- The vectors `e_l − s_l·e_{2p′−l}` (`l = 2t + 1 < p′`, `s_l = (−1)^{(p′−l)/2}`) as the columns
of a `p′ × k` matrix; the odd `l′ ∈ [1, 2p′ − 1]` are `2u + 1`, and `2p′ − l` is `u = 2k − t`. -/
noncomputable def Vm : Matrix (Fin (2 * k + 1)) (Fin k) ℝ := fun u t ↦
  (if (u : ℕ) = t then 1 else 0) +
    (if (u : ℕ) = 2 * k - (t : ℕ) then -(-1) ^ (k - (t : ℕ)) else 0)

/-- The coordinates `l < p′`. -/
noncomputable def Wm : Matrix (Fin k) (Fin (2 * k + 1)) ℝ := fun t u ↦ if (u : ℕ) = t then 1 else 0

lemma difT {α : Type*} {c : Prop} [Decidable c] {f : c → α} {g : ¬c → α} (h : c) :
    dite c f g = f h := by simp [h]

lemma difF {α : Type*} {c : Prop} [Decidable c] {f : c → α} {g : ¬c → α} (h : ¬c) :
    dite c f g = g h := by simp [h]

lemma sum_ite_val (n a : ℕ) (f : Fin n → ℝ) :
    ∑ x : Fin n, (if (x : ℕ) = a then f x else 0) = if h : a < n then f ⟨a, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb ↦ by
      rw [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun x _ ↦ by
      rw [ite_eq_right_iff]; intro hx; have := x.isLt; omega

lemma Wm_mul_Vm : Wm k * Vm k = 1 := by
  ext t t''
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Wm, ite_mul, one_mul, zero_mul]
  rw [sum_ite_val (2 * k + 1) t (fun x ↦ Vm k x t'')]
  have ht := t.isLt
  have ht' := t''.isLt
  simp only [show (t : ℕ) < 2 * k + 1 by omega, ↓reduceDIte]
  simp only [Vm, show ¬((t : ℕ) = 2 * k - (t'' : ℕ)) by omega, ↓reduceIte, add_zero, Fin.ext_iff]

/-- `K₁′V = VK₂` with `K₁′ = KcP p′`: the span of the `e_l − s_l·e_{2p′−l}` is invariant, and
`K₂` is the matrix of `K₁′` on it. The case `u > k` is `c(l, 2p′ − l′) = −s_{l′}·c(l, l′)`. -/
lemma KcP_mul_Vm : KcP (2 * k + 1) * Vm k = Vm k * K2 k := by
  ext u t
  have hu := u.isLt
  have ht := t.isLt
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Vm, mul_add, add_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    sum_add_distrib]
  have hc1 : ∀ t₂ : Fin k, ((u : ℕ) = t₂) = ((t₂ : ℕ) = u) := fun t₂ ↦ propext eq_comm
  have hc2 : ∀ t₂ : Fin k, ((u : ℕ) = 2 * k - (t₂ : ℕ)) = ((t₂ : ℕ) = 2 * k - u) :=
    fun t₂ ↦ propext (by have := t₂.isLt; omega)
  simp only [hc1, hc2]
  rw [sum_ite_val, sum_ite_val, sum_ite_val, sum_ite_val]
  simp only [show (t : ℕ) < 2 * k + 1 by omega, show 2 * k - (t : ℕ) < 2 * k + 1 by omega,
    ↓reduceDIte, KcP, K2]
  have hkt : ((2 * k - (t : ℕ) : ℕ) : ℝ) = 2 * k - (t : ℕ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hkt]
  push_cast
  rcases lt_trichotomy (u : ℕ) k with h | h | h
  · rw [difT h, difF (by omega), add_zero]
    have e1 : (2 * (2 * (k : ℝ) - (t : ℕ)) + 1) *
        ((2 * ((u : ℕ) : ℝ) + 1) * π / (4 * (2 * k + 1))) =
        (2 * ((u : ℕ) : ℝ) + 1) * π / 2 - (2 * ((t : ℕ) : ℝ) + 1) * ((2 * ((u : ℕ) : ℝ) + 1) * π /
        (4 * (2 * k + 1))) := by field_simp; ring
    have e2 := cos_odd_half_pi_sub (u : ℕ) ((2 * ((t : ℕ) : ℝ) + 1) * ((2 * ((u : ℕ) : ℝ) + 1) * π /
        (4 * (2 * k + 1))))
    rw [e1, e2, negpow_congr (a := k - (u : ℕ) + (t : ℕ)) (b := (k - (t : ℕ)) + (u : ℕ))
      (by omega), pow_add]
    ring
  · rw [difF (by omega), difF (by omega), add_zero]
    rw [h]
    have e0 : ∀ y : ℝ, y * ((2 * (k : ℝ) + 1) * π / (4 * (2 * k + 1))) = y * π / 4 := fun y ↦ by
      field_simp
    rw [e0, e0, show (2 * (2 * (k : ℝ) - (t : ℕ)) + 1) * π / 4 =
      (2 * (k : ℝ) + 1) * π / 2 - (2 * ((t : ℕ) : ℝ) + 1) * π / 4 by ring]
    have e2 := cos_odd_half_pi_sub k ((2 * ((t : ℕ) : ℝ) + 1) * π / 4)
    rw [e2, cos_odd_quarter (t : ℕ)]
    have sg : (-1 : ℝ) ^ k * (-1) ^ (k - (t : ℕ)) = (-1) ^ (t : ℕ) := by
      rw [← pow_add]; exact negpow_congr (by omega)
    linear_combination (-sin ((2 * ((t : ℕ) : ℝ) + 1) * π / 4)) * sg
  · rw [difF (by omega), difT (by omega), zero_add]
    set w := 2 * k - (u : ℕ) with hw
    have huw : ((u : ℕ) : ℝ) = 2 * k - w := by
      rw [hw, Nat.cast_sub (by omega)]; push_cast; ring
    rw [huw]
    clear_value w
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 * ((t : ℕ) : ℝ) + 1) * ((2 * (w : ℝ) + 1) * π /
      (4 * (2 * k + 1))) := ⟨_, rfl⟩
    rw [← hθ]
    have e1 : (2 * ((t : ℕ) : ℝ) + 1) * ((2 * (2 * (k : ℝ) - w) + 1) * π / (4 * (2 * k + 1))) =
        (2 * ((t : ℕ) : ℝ) + 1) * π / 2 - θ := by rw [hθ]; field_simp; ring
    have e2 : (2 * (2 * (k : ℝ) - (t : ℕ)) + 1) * ((2 * (2 * (k : ℝ) - w) + 1) * π /
        (4 * (2 * k + 1))) = θ + ((2 * k - (t : ℕ) - w : ℕ) : ℝ) * π := by
      rw [hθ]
      push_cast [Nat.cast_sub (show w ≤ 2 * k - (t : ℕ) by omega),
        Nat.cast_sub (show (t : ℕ) ≤ 2 * k by omega)]
      field_simp; ring
    have e3 := cos_odd_half_pi_sub (t : ℕ) θ
    rw [e1, e2, e3, cos_add_nat_mul_pi]
    have s1 : (-1 : ℝ) ^ (k - (t : ℕ)) * (-1) ^ (2 * k - (t : ℕ) - w) = (-1) ^ (k - w) := by
      rw [← pow_add]; exact negpow_congr (by omega)
    have s2 : (-1 : ℝ) ^ (k - w) * (-1) ^ (k - w + (t : ℕ)) = (-1) ^ (t : ℕ) := by
      rw [← pow_add]; exact negpow_congr (by omega)
    linear_combination (-cos θ) * s1 - sin θ * s2

/-- `K₂² = (p′/2)·1`, from `K₁′² = (p′/2)·1` on the invariant span. -/
lemma K2_sq : K2 k * K2 k = ((2 * k + 1 : ℝ) / 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have h : Vm k * (K2 k * K2 k) = ((2 * k + 1 : ℝ) / 2) • Vm k := by
    rw [← Matrix.mul_assoc, ← KcP_mul_Vm, Matrix.mul_assoc, ← KcP_mul_Vm, ← Matrix.mul_assoc,
      KcP_sq,
      Matrix.smul_mul, Matrix.one_mul]
    push_cast; rfl
  calc K2 k * K2 k = (Wm k * Vm k) * (K2 k * K2 k) := by rw [Wm_mul_Vm, Matrix.one_mul]
    _ = ((2 * k + 1 : ℝ) / 2) • (Wm k * Vm k) := by rw [Matrix.mul_assoc, h, Matrix.mul_smul]
    _ = _ := by rw [Wm_mul_Vm]

/-- `K = (2/√(pp′))·K₁ ⊗ K₂`. -/
noncomputable def Kmat : Matrix (Fin (2 * k + 2) × Fin k) (Fin (2 * k + 2) × Fin k) ℝ :=
  (2 / √((2 * k + 2) * (2 * k + 1))) • (K1 k ⊗ₖ K2 k)

lemma Kmat_sq : Kmat k * Kmat k = 1 := by
  rw [Kmat, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, K1_sq, K2_sq,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, smul_smul,
    smul_smul]
  convert one_smul ℝ (1 : Matrix (Fin (2 * k + 2) × Fin k) (Fin (2 * k + 2) × Fin k) ℝ)
  have hs : √((2 * (k : ℝ) + 2) * (2 * k + 1)) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-! ### Lemma P237 (e): the hypotheses of the criterion -/

/-- `γ_M = [2p − 1, 2p′; 2p, 2p′ + 1]` acting on `ℚ²`. -/
def gM (x : ℚ × ℚ) : ℚ × ℚ :=
  ((2 * (2 * k + 2) - 1) * x.1 + 2 * (2 * k + 1) * x.2,
    2 * (2 * k + 2) * x.1 + (2 * (2 * k + 1) + 1) * x.2)

/-- `x* = (−x₁, x₂)`. -/
def starQ (x : ℚ × ℚ) : ℚ × ℚ := (-x.1, x.2)

/-- `B(x, y) = 2p·x₁y₁ − 2p′·x₂y₂`. -/
def Bq (x y : ℚ × ℚ) : ℚ := 2 * (2 * k + 2) * x.1 * y.1 - 2 * (2 * k + 1) * x.2 * y.2

lemma not_int_of_odd {N : ℤ} (hN : N ≠ 0) {z : ℤ} (hz : Odd z) (h2 : 2 ∣ N) (n : ℤ) :
    z ≠ N * n := by
  rintro rfl
  obtain ⟨c, rfl⟩ := h2
  exact (Int.not_even_iff_odd.2 hz) ⟨c * n, by ring⟩

/-- **Lemma P237 (e)**, odd classes: for `y = (j/(4p), l/(4p′))` with `j`, `l` odd,
`γ_M·y ≡ y*`, `γ_M·y* ≡ y` modulo `ℤ(1, 1)`, `B(y, (1, 1))`, `B(y*, (1, 1))` are integers, `y ≠ 0`
and `y₁ ± y₂ ∉ ℤ`. -/
theorem lemmaP237_e_odd (j l : ℤ) (hj : Odd j) (hl : Odd l) :
    let y : ℚ × ℚ := (j / (4 * (2 * k + 2)), l / (4 * (2 * k + 1)))
    (∃ n : ℤ, gM k y = starQ y + ((n : ℚ), (n : ℚ))) ∧
    (∃ n : ℤ, gM k (starQ y) = y + ((n : ℚ), (n : ℚ))) ∧
    (∃ n : ℤ, Bq k y (1, 1) = n) ∧ (∃ n : ℤ, Bq k (starQ y) (1, 1) = n) ∧ y ≠ 0 ∧
    (∀ n : ℤ, y.1 + y.2 ≠ n) ∧ (∀ n : ℤ, y.1 - y.2 ≠ n) := by
  intro y
  obtain ⟨a, rfl⟩ := hj
  obtain ⟨b, rfl⟩ := hl
  have hp : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
  have hq : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨⟨a + b + 1, ?_⟩, ⟨b - a, ?_⟩, ⟨a - b, ?_⟩, ⟨-(a + b + 1), ?_⟩, ?_, fun n h ↦ ?_,
    fun n h ↦ ?_⟩
  · simp only [gM, starQ, y, Prod.mk_add_mk, Prod.mk.injEq]; push_cast
    constructor <;> field_simp <;> ring
  · simp only [gM, starQ, y, Prod.mk_add_mk, Prod.mk.injEq]; push_cast
    constructor <;> field_simp <;> ring
  · simp only [Bq, y]; push_cast; field_simp; ring
  · simp only [Bq, starQ, y]; push_cast; field_simp; ring
  · intro h
    have := congrArg Prod.fst h
    simp only [y, Prod.fst_zero, div_eq_zero_iff] at this
    rcases this with h | h
    · push_cast at h; have : (2 * (a : ℚ) + 1) ≠ 0 := by
        intro h'; have : (2 * a + 1 : ℤ) = 0 := by exact_mod_cast h'
        omega
      exact this h
    · exact absurd h (by positivity)
  · simp only [y] at h
    field_simp at h
    have h' : (2 * (k : ℤ) + 1) * (2 * a + 1) + (2 * k + 2) * (2 * b + 1) =
        (4 * (2 * k + 2) * (2 * k + 1)) * n := by
      have hQ : (((2 * (k : ℤ) + 1) * (2 * a + 1) + (2 * k + 2) * (2 * b + 1) : ℤ) : ℚ) =
          ((4 * (2 * k + 2) * (2 * k + 1) * n : ℤ) : ℚ) := by push_cast at h ⊢; linear_combination h
      exact_mod_cast hQ
    exact not_int_of_odd (by positivity) (⟨2 * k * a + k + a + (k + 1) * (2 * b + 1), by ring⟩)
      ⟨2 * (2 * k + 2) * (2 * k + 1), by ring⟩ n h'
  · simp only [y] at h
    field_simp at h
    have h' : (2 * (k : ℤ) + 1) * (2 * a + 1) - (2 * k + 2) * (2 * b + 1) =
        (4 * (2 * k + 2) * (2 * k + 1)) * n := by
      have hQ : (((2 * (k : ℤ) + 1) * (2 * a + 1) - (2 * k + 2) * (2 * b + 1) : ℤ) : ℚ) =
          ((4 * (2 * k + 2) * (2 * k + 1) * n : ℤ) : ℚ) := by push_cast at h ⊢; linear_combination h
      exact_mod_cast hQ
    exact not_int_of_odd (by positivity) (⟨2 * k * a + k + a - (k + 1) * (2 * b + 1), by ring⟩)
      ⟨2 * (2 * k + 2) * (2 * k + 1), by ring⟩ n h'

/-- **Lemma P237 (e)**, even classes: for `a = (α/(2p), β/(2p′))` with `0 ≤ α ≤ p − 1` and
`1 ≤ β ≤ 2k − 1` (`β` odd in block I; the parity is not needed here): `γ_M·a ≡ a*`,
`γ_M·a* ≡ a` modulo `ℤ(1, 1)`, `B(a, (1, 1))`, `B(a*, (1, 1))` are
integers, `a ≠ 0` and `a₁ ± a₂ ∉ ℤ`. -/
theorem lemmaP237_e_even (α β : ℤ) (hα : 0 ≤ α) (hα' : α ≤ 2 * k + 1) (hβ1 : 1 ≤ β)
    (hβ2 : β ≤ 2 * k - 1) :
    let a : ℚ × ℚ := (α / (2 * (2 * k + 2)), β / (2 * (2 * k + 1)))
    (∃ n : ℤ, gM k a = starQ a + ((n : ℚ), (n : ℚ))) ∧
    (∃ n : ℤ, gM k (starQ a) = a + ((n : ℚ), (n : ℚ))) ∧
    (∃ n : ℤ, Bq k a (1, 1) = n) ∧ (∃ n : ℤ, Bq k (starQ a) (1, 1) = n) ∧ a ≠ 0 ∧
    (∀ n : ℤ, a.1 + a.2 ≠ n) ∧ (∀ n : ℤ, a.1 - a.2 ≠ n) := by
  intro a
  have hp : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
  have hq : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨⟨α + β, ?_⟩, ⟨β - α, ?_⟩, ⟨α - β, ?_⟩, ⟨-(α + β), ?_⟩, ?_, fun n h ↦ ?_,
    fun n h ↦ ?_⟩
  · simp only [gM, starQ, a, Prod.mk_add_mk, Prod.mk.injEq]; push_cast
    constructor <;> field_simp <;> ring
  · simp only [gM, starQ, a, Prod.mk_add_mk, Prod.mk.injEq]; push_cast
    constructor <;> field_simp <;> ring
  · simp only [Bq, a]; push_cast; field_simp
  · simp only [Bq, starQ, a]; push_cast; field_simp; ring
  · intro h
    have := congrArg Prod.snd h
    simp only [a, Prod.snd_zero, div_eq_zero_iff] at this
    rcases this with h | h
    · have : β = 0 := by exact_mod_cast h
      omega
    · exact absurd h (by positivity)
  · simp only [a] at h
    field_simp at h
    have h' : (2 * (k : ℤ) + 1) * α + (2 * k + 2) * β = 2 * (2 * k + 2) * (2 * k + 1) * n := by
      have hQ : (((2 * (k : ℤ) + 1) * α + (2 * k + 2) * β : ℤ) : ℚ) =
          ((2 * (2 * k + 2) * (2 * k + 1) * n : ℤ) : ℚ) := by push_cast at h ⊢; linear_combination h
      exact_mod_cast hQ
    have hK : (0 : ℤ) ≤ k := by positivity
    have f1 : (2 * (k : ℤ) + 1) * α ≤ (2 * k + 1) * (2 * k + 1) := by nlinarith
    have f2 : (2 * (k : ℤ) + 2) * β ≤ (2 * k + 2) * (2 * k - 1) := by nlinarith
    have f3 : (2 * (k : ℤ) + 2) * 1 ≤ (2 * k + 2) * β := by nlinarith
    have f4 : 0 ≤ (2 * (k : ℤ) + 1) * α := by nlinarith
    rcases le_or_gt n 0 with hn | hn
    · have : 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * n ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      linarith
    · have : 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * 1 ≤ 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * n :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      nlinarith
  · simp only [a] at h
    field_simp at h
    have h' : (2 * (k : ℤ) + 1) * α - (2 * k + 2) * β = 2 * (2 * k + 2) * (2 * k + 1) * n := by
      have hQ : (((2 * (k : ℤ) + 1) * α - (2 * k + 2) * β : ℤ) : ℚ) =
          ((2 * (2 * k + 2) * (2 * k + 1) * n : ℤ) : ℚ) := by push_cast at h ⊢; linear_combination h
      exact_mod_cast hQ
    have hK : (0 : ℤ) ≤ k := by positivity
    have f1 : (2 * (k : ℤ) + 1) * α ≤ (2 * k + 1) * (2 * k + 1) := by nlinarith
    have f2 : (2 * (k : ℤ) + 2) * β ≤ (2 * k + 2) * (2 * k - 1) := by nlinarith
    have f4 : 0 ≤ (2 * (k : ℤ) + 1) * α := by nlinarith
    have f5 : 0 ≤ (2 * (k : ℤ) + 2) * β := by nlinarith
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have : 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * n ≤ 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      nlinarith
    · -- `p′α = pβ`, so `p′(α − β) = β` with `0 < β < p′`
      have e : (2 * (k : ℤ) + 1) * (α - β) = β := by linarith
      rcases le_or_gt (α - β) 0 with h0 | h0
      · have : (2 * (k : ℤ) + 1) * (α - β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
        linarith
      · have : (2 * (k : ℤ) + 1) * 1 ≤ (2 * (k : ℤ) + 1) * (α - β) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    · have : 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * 1 ≤ 2 * (2 * (k : ℤ) + 2) * (2 * k + 1) * n :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      nlinarith

/-! ## The whole statements -/

/-- **Theorem 219 (b), the matrices**: `C₁C₁ᵀ = (p/2)·diag(2, 1, …, 1)`, `C₂² = (p′/4)·1`, and
`C⁻¹ = (4/√(pp′))·(C₁ᵀ·diag(ε)) ⊗ C₂` is the inverse of `C = (2/√(pp′))·C₁ ⊗ C₂`.

Scope: for every `k` (`p = 2k + 2`, `p′ = 2k + 1`), real matrices indexed by `Fin p`, `Fin k`
(`j = 2i + 1`, `β = 2b + 1`, `l = 2t + 1`); the Kronecker product over `Fin p × Fin k`. The law
`𝔳(−1/τ) = C⁻¹·u(τ)` itself (from Lemma P237 (d), Zwegers' functions) is in
`MockTheta.LemmaP237e`.

[formalises: v209 Theorem 219 (b, the matrices)] -/
theorem theorem219_b (k : ℕ) :
    C1 k * (C1 k).transpose =
      ((2 * k + 2 : ℝ) / 2) • Matrix.diagonal (fun α ↦ if α = 0 then (2 : ℝ) else 1) ∧
    C2 k * C2 k = ((2 * k + 1 : ℝ) / 4) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    Cmat k * Cinv k = 1 ∧ Cinv k * Cmat k = 1 :=
  ⟨C1_mul_transpose k, C2_sq k, Cmat_mul_Cinv k, Cinv_mul_Cmat k⟩

/-- **Theorem 219 (c), the matrices**: `K₁² = (p/2)·1`, `K₂` is symmetric, and `K² = 1` for
`K = (2/√(pp′))·K₁ ⊗ K₂` (through `K₂² = (p′/2)·1`).

Scope: for every `k`, real matrices as in (b); `K₂² = (p′/2)·1` is proved as in the addendum, by
the invariant span of the `e_l − s_l·e_{2p′−l}` under `K₁′ = [cos(πll′/(4p′))]`, including the
relation `c(l, 2p′ − l′) = −s_{l′}·c(l, l′)` (`KcP_mul_Vm`). The law `𝔴(−1/τ) = K·𝔴(τ)` itself is
in `MockTheta.LemmaP237e`.

[formalises: v209 Theorem 219 (c, the matrices)] -/
theorem theorem219_c (k : ℕ) :
    K1 k * K1 k = ((2 * k + 2 : ℝ) / 2) • (1 : Matrix _ _ ℝ) ∧ (K2 k).transpose = K2 k ∧
    K2 k * K2 k = ((2 * k + 1 : ℝ) / 2) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧ Kmat k * Kmat k = 1 :=
  ⟨K1_sq k, K2_symm k, K2_sq k, Kmat_sq k⟩

/-- **Lemma P237 (e), the hypotheses of the criterion**, for the odd classes and for the even
classes of block I.

Scope: for every `k`, in `ℚ²`, with `γ_M`, `x*`, `B` written out (`gM`, `starQ`, `Bq`); the
congruences modulo `ℤ²` as shifts by `ℤ(1, 1)`. The shifts `μ` of the second argument are
`(1, 1)` and `0`, and `b` itself is the odd class `j = l = 1`. The criterion of the paper (a
statement about Zwegers' functions), and with it the conclusion `Φ̂ = Φ`, is
in `MockTheta.LemmaP237e`.

[formalises: v209 Lemma P237 (e, the hypotheses of the criterion)] -/
theorem lemmaP237_e (k : ℕ) :
    (∀ j l : ℤ, Odd j → Odd l →
      let y : ℚ × ℚ := (j / (4 * (2 * k + 2)), l / (4 * (2 * k + 1)))
      (∃ n : ℤ, gM k y = starQ y + ((n : ℚ), (n : ℚ))) ∧
      (∃ n : ℤ, gM k (starQ y) = y + ((n : ℚ), (n : ℚ))) ∧
      (∃ n : ℤ, Bq k y (1, 1) = n) ∧ (∃ n : ℤ, Bq k (starQ y) (1, 1) = n) ∧ y ≠ 0 ∧
      (∀ n : ℤ, y.1 + y.2 ≠ n) ∧ (∀ n : ℤ, y.1 - y.2 ≠ n)) ∧
    (∀ α β : ℤ, 0 ≤ α → α ≤ 2 * k + 1 → 1 ≤ β → β ≤ 2 * k - 1 →
      let a : ℚ × ℚ := (α / (2 * (2 * k + 2)), β / (2 * (2 * k + 1)))
      (∃ n : ℤ, gM k a = starQ a + ((n : ℚ), (n : ℚ))) ∧
      (∃ n : ℤ, gM k (starQ a) = a + ((n : ℚ), (n : ℚ))) ∧
      (∃ n : ℤ, Bq k a (1, 1) = n) ∧ (∃ n : ℤ, Bq k (starQ a) (1, 1) = n) ∧ a ≠ 0 ∧
      (∀ n : ℤ, a.1 + a.2 ≠ n) ∧ (∀ n : ℤ, a.1 - a.2 ≠ n)) :=
  ⟨fun j l hj hl ↦ lemmaP237_e_odd k j l hj hl,
    fun α β h1 h2 h3 h4 ↦ lemmaP237_e_even k α β h1 h2 h3 h4⟩

end MockTheta.V209
