module

public import MockTheta.Z2Cor99
public import QSeries.Cyclotomic.Transfer
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Schur's polynomials over a commutative ring (for v241 Lemma P325)

`S_k(x; q)`, `T_k(x; q)` of v234 Lemma P309 (`Z2.zf_S`, `Z2.zf_T`, defined over fields) are
redefined here over any commutative ring (`t3_P`, with the same recurrence), together with

* the transfer matrix `N_k(x; q) = (S_k T_k; S_{k−1} T_{k−1})` (`t3_N`) and its derivatives in
  `x`, `N′`, `N″` (`t3_dN`, `t3_ddN`: entrywise `Polynomial.derivative` in `x`, evaluated);
* functoriality under ring homomorphisms; Taylor's formula `N(x + y) = N(x) + y N′(x)` for
  `y² = 0`; the block product `N_{k+l}(x) = N_l(x q^k) N_k(x)`;
* the identities of Lemmas P309 (d), P310 and Corollary 99 (c) of v234 at a root `z` of `Φ_m`
  in any commutative ring (exactly), and at `q = z(1 + X)` in `R[X]`, `char R = 5`, modulo `X⁴`
  (for `m = 5r`), transferred from `ℂ` through `QSeries.Cyclotomic`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace MockTheta.T3

section Ring

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The solution of `P_k = P_{k−1} + x q^{k−1} P_{k−2}` with `P_{−1} = a`, `P₀ = b`, over a
commutative ring; `t3_P q x a b n = P_{n−1}` (as `Z2.zf_P`). -/
def t3_P (q x a b : A) : ℕ → A
  | 0 => a
  | 1 => b
  | n + 2 => t3_P q x a b (n + 1) + x * q ^ n * t3_P q x a b n

@[simp] lemma t3_P_zero (q x a b : A) : t3_P q x a b 0 = a := rfl
@[simp] lemma t3_P_one (q x a b : A) : t3_P q x a b 1 = b := rfl
lemma t3_P_two (q x a b : A) (n : ℕ) :
    t3_P q x a b (n + 2) = t3_P q x a b (n + 1) + x * q ^ n * t3_P q x a b n := rfl

lemma t3_P_map (f : A →+* B) (q x a b : A) :
    ∀ n, f (t3_P q x a b n) = t3_P (f q) (f x) (f a) (f b) n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [t3_P_two, map_add, map_mul, map_pow, t3_P_map f q x a b n,
      t3_P_map f q x a b (n + 1)]

/-- `t3_P` as a polynomial in `x`. -/
def t3_Pp (q a b : A) (n : ℕ) : A[X] := t3_P (C q) X (C a) (C b) n

lemma t3_P_eq_eval (q x a b : A) (n : ℕ) : t3_P q x a b n = (t3_Pp q a b n).eval x := by
  rw [t3_Pp, ← coe_evalRingHom, t3_P_map]; simp

lemma t3_Pp_map (f : A →+* B) (q a b : A) (n : ℕ) :
    (t3_Pp q a b n).map f = t3_Pp (f q) (f a) (f b) n := by
  rw [t3_Pp, ← coe_mapRingHom, t3_P_map]; simp [t3_Pp]

/-- `∂ₓ t3_P`. -/
def t3_dP (q x a b : A) (n : ℕ) : A := (derivative (t3_Pp q a b n)).eval x

/-- `∂ₓ² t3_P`. -/
def t3_ddP (q x a b : A) (n : ℕ) : A := (derivative (derivative (t3_Pp q a b n))).eval x

lemma t3_dP_map (f : A →+* B) (q x a b : A) (n : ℕ) :
    f (t3_dP q x a b n) = t3_dP (f q) (f x) (f a) (f b) n := by
  rw [t3_dP, ← eval_map_apply, ← derivative_map, t3_Pp_map]; rfl

lemma t3_ddP_map (f : A →+* B) (q x a b : A) (n : ℕ) :
    f (t3_ddP q x a b n) = t3_ddP (f q) (f x) (f a) (f b) n := by
  rw [t3_ddP, ← eval_map_apply, ← derivative_map, ← derivative_map, t3_Pp_map]; rfl

/-- Taylor's formula to first order: `P(x + y) = P(x) + y P′(x)` when `y² = 0`. -/
lemma t3_P_add_sq (q x y a b : A) (hy : y ^ 2 = 0) (n : ℕ) :
    t3_P q (x + y) a b n = t3_P q x a b n + y * t3_dP q x a b n := by
  rw [t3_P_eq_eval, t3_P_eq_eval, eval_add_of_sq_eq_zero _ _ _ hy, t3_dP, mul_comm]

lemma t3_dP_add_sq (q x y a b : A) (hy : y ^ 2 = 0) (n : ℕ) :
    t3_dP q (x + y) a b n = t3_dP q x a b n + y * t3_ddP q x a b n := by
  rw [t3_dP, t3_dP, eval_add_of_sq_eq_zero _ _ _ hy, t3_ddP, mul_comm]

/-- The transfer matrix `N_k(x; q) = (S_k T_k; S_{k−1} T_{k−1})`. -/
def t3_N (q x : A) (k : ℕ) : Matrix (Fin 2) (Fin 2) A :=
  !![t3_P q x 0 1 (k + 1), t3_P q x 1 0 (k + 1); t3_P q x 0 1 k, t3_P q x 1 0 k]

/-- `N′_k(x; q) = ∂ₓ N_k(x; q)`. -/
def t3_dN (q x : A) (k : ℕ) : Matrix (Fin 2) (Fin 2) A :=
  !![t3_dP q x 0 1 (k + 1), t3_dP q x 1 0 (k + 1); t3_dP q x 0 1 k, t3_dP q x 1 0 k]

/-- `N″_k(x; q) = ∂ₓ² N_k(x; q)`. -/
def t3_ddN (q x : A) (k : ℕ) : Matrix (Fin 2) (Fin 2) A :=
  !![t3_ddP q x 0 1 (k + 1), t3_ddP q x 1 0 (k + 1); t3_ddP q x 0 1 k, t3_ddP q x 1 0 k]

lemma t3_N_map (f : A →+* B) (q x : A) (k : ℕ) :
    (t3_N q x k).map f = t3_N (f q) (f x) k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_N, t3_P_map]

lemma t3_dN_map (f : A →+* B) (q x : A) (k : ℕ) :
    (t3_dN q x k).map f = t3_dN (f q) (f x) k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_dN, t3_dP_map]

lemma t3_ddN_map (f : A →+* B) (q x : A) (k : ℕ) :
    (t3_ddN q x k).map f = t3_ddN (f q) (f x) k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_ddN, t3_ddP_map]

lemma t3_N_add_sq (q x y : A) (hy : y ^ 2 = 0) (k : ℕ) :
    t3_N q (x + y) k = t3_N q x k + y • t3_dN q x k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_N, t3_dN, t3_P_add_sq _ _ _ _ _ hy]

lemma t3_dN_add_sq (q x y : A) (hy : y ^ 2 = 0) (k : ℕ) :
    t3_dN q (x + y) k = t3_dN q x k + y • t3_ddN q x k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_dN, t3_ddN, t3_dP_add_sq _ _ _ _ _ hy]

lemma t3_N_zero (q x : A) : t3_N q x 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_N]

lemma t3_N_succ (q x : A) (k : ℕ) :
    t3_N q x (k + 1) = !![1, x * q ^ k; 1, 0] * t3_N q x k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [t3_N, t3_P_two, Matrix.mul_apply]

/-- The block product `N_{k+l}(x; q) = N_l(x q^k; q) N_k(x; q)`. -/
lemma t3_N_add (q x : A) (k : ℕ) : ∀ l, t3_N q x (k + l) = t3_N q (x * q ^ k) l * t3_N q x k
  | 0 => by rw [add_zero, t3_N_zero, one_mul]
  | l + 1 => by
    rw [← add_assoc, t3_N_succ, t3_N_add q x k l, t3_N_succ, ← mul_assoc, mul_assoc x, ← pow_add]

/-- The derivative of the block product:
`N′_{k+l}(x) = q^k N′_l(x q^k) N_k(x) + N_l(x q^k) N′_k(x)`. -/
lemma t3_dN_add (q x : A) (k l : ℕ) : t3_dN q x (k + l) =
    q ^ k • (t3_dN q (x * q ^ k) l * t3_N q x k) + t3_N q (x * q ^ k) l * t3_dN q x k := by
  set ι : A →+* DualNumber A := TrivSqZeroExt.inlHom A A
  have hε : (DualNumber.eps : DualNumber A) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  have hε' : (DualNumber.eps * ι (q ^ k) : DualNumber A) ^ 2 = 0 := by
    rw [mul_pow, hε, zero_mul]
  have h := t3_N_add (ι q) (ι x + DualNumber.eps) k l
  rw [add_mul, t3_N_add_sq _ _ _ hε, t3_N_add_sq _ _ _ hε, ← map_pow, ← map_mul,
    t3_N_add_sq _ _ _ hε', ← t3_N_map, ← t3_N_map, ← t3_N_map, ← t3_dN_map, ← t3_dN_map,
    ← t3_dN_map] at h
  ext i j
  have h' := congrArg (fun M ↦ (M i j).snd) h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.map_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, smul_eq_mul, ι,
    TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps,
    DualNumber.snd_eps, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, op_smul_eq_mul] at h'
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  linear_combination h'

/-- Five blocks of length `L`: with `G_j = N_L(q^{jL})` and `M_j = q^{jL} N′_L(q^{jL})`,
`N_{5L}(1) = G₄G₃G₂G₁G₀` and `N′_{5L}(1) = M₄G₃G₂G₁G₀ + G₄M₃G₂G₁G₀ + ⋯ + G₄G₃G₂G₁M₀`. -/
lemma t3_block5 (q : A) (L : ℕ) :
    let G := fun j : ℕ ↦ t3_N q (q ^ (j * L)) L
    let M := fun j : ℕ ↦ q ^ (j * L) • t3_dN q (q ^ (j * L)) L
    t3_N q 1 (5 * L) = G 4 * G 3 * G 2 * G 1 * G 0 ∧
    t3_dN q 1 (5 * L) = M 4 * G 3 * G 2 * G 1 * G 0 + G 4 * M 3 * G 2 * G 1 * G 0 +
      G 4 * G 3 * M 2 * G 1 * G 0 + G 4 * G 3 * G 2 * M 1 * G 0 + G 4 * G 3 * G 2 * G 1 * M 0 := by
  intro G M
  have e : ∀ j : ℕ, (j + 1) * L = j * L + L := fun j ↦ by ring
  have hN : ∀ j : ℕ, t3_N q 1 ((j + 1) * L) = G j * t3_N q 1 (j * L) := fun j ↦ by
    rw [e, t3_N_add, one_mul]
  have hdN : ∀ j : ℕ, t3_dN q 1 ((j + 1) * L) =
      M j * t3_N q 1 (j * L) + G j * t3_dN q 1 (j * L) := fun j ↦ by
    rw [e, t3_dN_add, one_mul, smul_mul_assoc]
  have h0 : t3_N q 1 (0 * L) = 1 := by rw [zero_mul, t3_N_zero]
  have h0' : t3_dN q 1 (0 * L) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [t3_dN, t3_dP, t3_Pp]
  have e5 : 5 * L = (4 + 1) * L := by ring
  refine ⟨?_, ?_⟩
  · rw [e5, hN, hN, hN, hN, hN, h0, mul_one]; simp only [mul_assoc]
  · rw [e5, hdN, hdN, hdN, hdN, hdN, hN, hN, hN, hN, h0, h0', mul_zero, add_zero]
    simp only [mul_add, mul_assoc, add_assoc, mul_one]

end Ring

/-! ## Agreement with `Z2.zf_P` and with the complex derivative -/

lemma t3_P_eq_zf {K : Type*} [Field K] (q x a b : K) :
    ∀ n, t3_P q x a b n = Z2.zf_P q x a b n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [t3_P_two, Z2.zf_P, t3_P_eq_zf q x a b n, t3_P_eq_zf q x a b (n + 1)]

lemma t3_hasDerivAt (q x a b : ℂ) (n : ℕ) :
    HasDerivAt (fun y ↦ Z2.zf_P q y a b n) (t3_dP q x a b n) x := by
  have : (fun y ↦ Z2.zf_P q y a b n) = fun y ↦ (t3_Pp q a b n).eval y := by
    funext y; rw [← t3_P_eq_zf, t3_P_eq_eval]
  rw [this, t3_dP]
  exact Polynomial.hasDerivAt _ _

/-! ## The identities of v234 at a complex root of unity -/

section Complex

variable {m : ℕ} {ζ : ℂ}

lemma t3_c_add (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (x : ℂ) :
    t3_P ζ x 0 1 (m + 1) + t3_P ζ x 1 0 m = 1 := by
  have h := Z2.zf_S_add_T hζ (by obtain ⟨d, rfl⟩ := hm; omega) x
  rw [Z2.zf_S, Z2.zf_T, show m - 1 + 1 = m by obtain ⟨d, rfl⟩ := hm; omega] at h
  rw [t3_P_eq_zf, t3_P_eq_zf, h]

lemma t3_c_det (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (x : ℂ) :
    t3_P ζ x 0 1 (m + 1) * t3_P ζ x 1 0 m - t3_P ζ x 0 1 m * t3_P ζ x 1 0 (m + 1) = -x ^ m := by
  have h := Z2.zf_det_root hζ hm x
  rw [Z2.zf_S, Z2.zf_T, Z2.zf_S, Z2.zf_T, show m - 1 + 1 = m by obtain ⟨d, rfl⟩ := hm; omega] at h
  simp only [t3_P_eq_zf, h]

lemma t3_c_dadd (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) :
    t3_dP ζ 1 0 1 (m + 1) + t3_dP ζ 1 1 0 m = 0 := by
  have h1 := (t3_hasDerivAt ζ 1 0 1 (m + 1)).add (t3_hasDerivAt ζ 1 1 0 m)
  have h2 : (fun y ↦ Z2.zf_P ζ y 0 1 (m + 1)) + (fun y ↦ Z2.zf_P ζ y 1 0 m) = fun _ ↦ 1 := by
    funext y; simp only [Pi.add_apply, ← t3_P_eq_zf, t3_c_add hζ hm]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

lemma t3_c_ddet (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) :
    t3_dP ζ 1 0 1 (m + 1) * t3_P ζ 1 1 0 m + t3_P ζ 1 0 1 (m + 1) * t3_dP ζ 1 1 0 m -
      (t3_dP ζ 1 0 1 m * t3_P ζ 1 1 0 (m + 1) + t3_P ζ 1 0 1 m * t3_dP ζ 1 1 0 (m + 1)) =
      -m := by
  have h1 := ((t3_hasDerivAt ζ 1 0 1 (m + 1)).mul (t3_hasDerivAt ζ 1 1 0 m)).sub
    ((t3_hasDerivAt ζ 1 0 1 m).mul (t3_hasDerivAt ζ 1 1 0 (m + 1)))
  have h2 : ((fun y ↦ Z2.zf_P ζ y 0 1 (m + 1)) * (fun y ↦ Z2.zf_P ζ y 1 0 m)) -
      ((fun y ↦ Z2.zf_P ζ y 0 1 m) * (fun y ↦ Z2.zf_P ζ y 1 0 (m + 1))) = fun y ↦ -y ^ m := by
    funext y; simp only [Pi.sub_apply, Pi.mul_apply, ← t3_P_eq_zf, t3_c_det hζ hm]
  rw [h2] at h1
  have h3 := ((hasDerivAt_pow m (1 : ℂ)).neg).unique h1
  simp only [← t3_P_eq_zf, one_pow, mul_one] at h3
  rw [← h3]

/-- `ζ = e^{2πi/m}`. -/
def t3_ζ (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / m))

lemma t3_ζ_prim (hm : Odd m) : IsPrimitiveRoot (t3_ζ m) m :=
  Complex.isPrimitiveRoot_exp_of_coprime 1 m hm.pos.ne' (Nat.coprime_one_left m)

/-- Lemma P310 and Corollary 99 (c) of v234 at `ζ = e^{2πi/m}`, `5 ∣ m`. -/
lemma t3_c_five (hm : Odd m) (h5 : m % 5 = 0) :
    t3_P (t3_ζ m) 1 0 1 (m + 1) = -(t3_ζ m ^ (m / 5 * 2) + t3_ζ m ^ (m / 5 * 3)) ∧
    t3_P (t3_ζ m) 1 1 0 (m + 1) = 0 ∧ t3_P (t3_ζ m) 1 0 1 m = 0 := by
  have hζ := t3_ζ_prim hm
  have hw : (0 : ℝ) ≤ Z2.zf_wφ := Z2.zf_wφ_pos.le
  set y : ℝ := Z2.zf_wφ ^ ((m : ℝ)⁻¹)
  have hy0 : 0 < y := Real.rpow_pos_of_pos Z2.zf_wφ_pos _
  have hy : y ^ m = Z2.zf_wφ := Real.rpow_inv_natCast_pow hw hm.pos.ne'
  obtain ⟨hT, hS⟩ := Z2.zf_cor99_c3 hm (Nat.coprime_one_left m) rfl hy0 hy h5
  have hS0 := (Z2.zf_S_one_root hζ hm).2.2 h5
  rw [Z2.zf_S, Z2.zf_T] at *
  rw [show m - 1 + 1 = m by obtain ⟨d, rfl⟩ := hm; omega] at hS
  simp only [t3_P_eq_zf]
  exact ⟨hS0, hT, hS⟩

lemma t3_c_one (hm : Odd m) (hζ : IsPrimitiveRoot ζ m) :
    ((m % 5 = 1 ∨ m % 5 = 4) → t3_P ζ 1 0 1 (m + 1) = 1) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → t3_P ζ 1 0 1 (m + 1) = 0) := by
  have h := Z2.zf_S_one_root hζ hm
  simp only [Z2.zf_S] at h
  simp only [t3_P_eq_zf]
  exact ⟨h.1, h.2.1⟩

end Complex

/-! ## Transfer to any commutative ring -/

section Transfer

variable {B : Type*} [CommRing B]

lemma t3_aeval_P (s : B) (x a b : ℤ[X]) (n : ℕ) :
    aeval s (t3_P X x a b n) = t3_P s (aeval s x) (aeval s a) (aeval s b) n := by
  have := t3_P_map (aeval s).toRingHom X x a b n
  simpa using this

lemma t3_aeval_dP (s : B) (x a b : ℤ[X]) (n : ℕ) :
    aeval s (t3_dP X x a b n) = t3_dP s (aeval s x) (aeval s a) (aeval s b) n := by
  have := t3_dP_map (aeval s).toRingHom X x a b n
  simpa using this

variable {m : ℕ}

/-- The identities of Lemma P309 (d) of v234 at `x = 1` and their `x`-derivatives, modulo
`Φ_m(q)`, in any commutative ring, for `m` odd. -/
lemma t3_ids (hm : Odd m) (q : B) :
    (cyclotomic m B).eval q ∣ t3_P q 1 0 1 (m + 1) + t3_P q 1 1 0 m - 1 ∧
    (cyclotomic m B).eval q ∣
      t3_P q 1 0 1 (m + 1) * t3_P q 1 1 0 m - t3_P q 1 0 1 m * t3_P q 1 1 0 (m + 1) + 1 ∧
    (cyclotomic m B).eval q ∣ t3_dP q 1 0 1 (m + 1) + t3_dP q 1 1 0 m ∧
    (cyclotomic m B).eval q ∣
      t3_dP q 1 0 1 (m + 1) * t3_P q 1 1 0 m + t3_P q 1 0 1 (m + 1) * t3_dP q 1 1 0 m -
      (t3_dP q 1 0 1 m * t3_P q 1 1 0 (m + 1) + t3_P q 1 0 1 m * t3_dP q 1 1 0 (m + 1)) + m := by
  have hζ := t3_ζ_prim hm
  have hm0 := hm.pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_P X 1 0 1 (m + 1) + t3_P X 1 1 0 m - 1) (by
        simp only [map_sub, map_add, map_one, t3_aeval_P, map_zero, t3_c_add hζ hm]; ring) q
    simpa [t3_aeval_P] using this
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_P X 1 0 1 (m + 1) * t3_P X 1 1 0 m - t3_P X 1 0 1 m * t3_P X 1 1 0 (m + 1) + 1)
      (by simp only [map_sub, map_add, map_mul, map_one, t3_aeval_P, map_zero, t3_c_det hζ hm]
          ring) q
    simpa [t3_aeval_P] using this
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_dP X 1 0 1 (m + 1) + t3_dP X 1 1 0 m) (by
        simp only [map_add, map_one, t3_aeval_dP, map_zero, t3_c_dadd hζ hm]) q
    simpa [t3_aeval_dP] using this
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_dP X 1 0 1 (m + 1) * t3_P X 1 1 0 m + t3_P X 1 0 1 (m + 1) * t3_dP X 1 1 0 m -
        (t3_dP X 1 0 1 m * t3_P X 1 1 0 (m + 1) + t3_P X 1 0 1 m * t3_dP X 1 1 0 (m + 1)) +
          (m : ℤ[X]))
      (by
        simp only [map_add, map_sub, map_mul, map_one, map_natCast, t3_aeval_dP, t3_aeval_P,
          map_zero, t3_c_ddet hζ hm]
        ring) q
    simpa [t3_aeval_dP, t3_aeval_P] using this

/-- Lemma P310 and Corollary 99 (c) of v234 modulo `Φ_m(q)`, for `m` odd, `5 ∣ m`. -/
lemma t3_ids_five (hm : Odd m) (h5 : m % 5 = 0) (q : B) :
    (cyclotomic m B).eval q ∣ t3_P q 1 0 1 (m + 1) + (q ^ (m / 5 * 2) + q ^ (m / 5 * 3)) ∧
    (cyclotomic m B).eval q ∣ t3_P q 1 1 0 (m + 1) ∧ (cyclotomic m B).eval q ∣ t3_P q 1 0 1 m := by
  have hζ := t3_ζ_prim hm
  have hm0 := hm.pos
  obtain ⟨h1, h2, h3⟩ := t3_c_five hm h5
  refine ⟨?_, ?_, ?_⟩
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_P X 1 0 1 (m + 1) + (X ^ (m / 5 * 2) + X ^ (m / 5 * 3))) (by
        simp only [map_add, map_pow, aeval_X, map_one, t3_aeval_P, map_zero, h1]; ring) q
    simpa [t3_aeval_P] using this
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_P X 1 1 0 (m + 1)) (by simp only [map_one, t3_aeval_P, map_zero, h2]) q
    simpa [t3_aeval_P] using this
  · have := QSeries.Cyclotomic.cyclotomic_eval_dvd_aeval hζ hm0
      (p := t3_P X 1 0 1 m) (by simp only [map_one, t3_aeval_P, map_zero, h3]) q
    simpa [t3_aeval_P] using this

/-- Lemma P310 of v234 at a root of `Φ_m`, `m` odd, `5 ∤ m`. -/
lemma t3_ids_one (hm : Odd m) {q : B} (hq : (cyclotomic m B).IsRoot q) :
    ((m % 5 = 1 ∨ m % 5 = 4) → t3_P q 1 0 1 (m + 1) = 1) ∧
    ((m % 5 = 2 ∨ m % 5 = 3) → t3_P q 1 0 1 (m + 1) = 0) := by
  have hζ := t3_ζ_prim hm
  have hm0 := hm.pos
  obtain ⟨h1, h2⟩ := t3_c_one hm hζ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := QSeries.Cyclotomic.aeval_eq_zero_of_cyclotomic hζ hm0
      (p := t3_P X 1 0 1 (m + 1) - 1) (by simp [t3_aeval_P, h1 h]) hq
    simpa [t3_aeval_P, sub_eq_zero] using this
  · have := QSeries.Cyclotomic.aeval_eq_zero_of_cyclotomic hζ hm0
      (p := t3_P X 1 0 1 (m + 1)) (by simp [t3_aeval_P, h2 h]) hq
    simpa [t3_aeval_P] using this

end Transfer

end MockTheta.T3
