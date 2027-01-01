module

public import MockTheta.T325
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# v241 Lemma P325 (b): the base case `a = 1`

Let `R` be a commutative ring of characteristic `5`, `r ≥ 1` odd with `5 ∤ r`, `z ∈ R` a root of
`Φ_r`, and `q = z(1 + X) ∈ R[X]` (`X` plays the part of `π`). Then
`N_{5r}(1; q) = 3I + X² D_r + O(X³)` and `N′_{5r}(1; q) = X K_r + O(X²)` with
`D_r = (r/5) diag(1, −1)`, `K_r = (0, r T_r(1; z); −r S_{r−1}(1; z), 0)`.

The paper's `R_r = 𝔽₅[z]/(Φ_r)` is one such ring; nothing else about it is used.

The value of `N_{5r}(1; q)` modulo `X⁴` and the diagonal of `N′` modulo `X²` come from the
identities of v234 at the primitive `5r`-th roots of unity (transferred, `T325.lean`). The
off-diagonal entries of `N′` come from the block product `N_{5r} = Π_j N_r(x q^{jr})` and its
derivative, expanded to first order in `X`: with `A = N_r(1; z) = 3I + U`, `U² = 0`, the row
vector `v = (c, −a)` (the second row of `U`) satisfies `vU = 0`, hence `vA = 3v`, and a direct
computation gives `v K_obs = 3r³ v` for the coefficient `K_obs` of `X` (in place of the paper's
word-by-word evaluation of `K_B` and `K_C`).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace MockTheta.T3

/-- `5` is prime (a local instance for `legendreSym 5`). -/
theorem t3_fact5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] t3_fact5

section Five

variable {R : Type*} [CommRing R] [CharP R 5]

/-- `D_r = (r/5) diag(1, −1)`. -/
def t3_Dmat (R : Type*) [CommRing R] (r : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  (legendreSym 5 r : R) • !![1, 0; 0, -1]

/-- `K_r = (0, r T_r(1; z); −r S_{r−1}(1; z), 0)`. -/
def t3_Kmat (z : R) (r : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![0, r * t3_P z 1 1 0 (r + 1); -(r * t3_P z 1 0 1 r), 0]

/-- `q = z(1 + X)`. -/
def t3_q (z : R) : R[X] := C z * (1 + X)

lemma t3_legendre (r : ℕ) : (legendreSym 5 r : R) = (r : R) ^ 2 := by
  have h := legendreSym.eq_pow 5 (r : ℤ)
  have h2 := congrArg (ZMod.castHom (dvd_refl 5) R) h
  simpa using h2

lemma t3_two_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- `C(2r, 2) + C(3r, 2) = −r²` in characteristic `5`. -/
lemma t3_choose_sum (r : ℕ) : (((2 * r).choose 2 + (3 * r).choose 2 : ℕ) : R) = -(r : R) ^ 2 := by
  have h2 := t3_two_choose (2 * r)
  have h3 := t3_two_choose (3 * r)
  have e : (2 * (((2 * r).choose 2 + (3 * r).choose 2 : ℕ) : R)) + 5 * r = 13 * r ^ 2 := by
    have := congrArg (fun n : ℕ ↦ (n : R)) (congrArg₂ (· + ·) h2 h3)
    push_cast at this ⊢
    linear_combination this
  have h5 : (5 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 5
  linear_combination 3 * e + (-(((2 * r).choose 2 + (3 * r).choose 2 : ℕ) : R) - 3 * r +
    8 * (r : R) ^ 2) * h5

/-- `(1 + u)^n = 1 + n u + C(n, 2) u² + u³ w`. -/
lemma t3_one_add_pow {B : Type*} [CommRing B] (u : B) :
    ∀ n : ℕ, ∃ w : B, (1 + u) ^ n = 1 + n * u + (n.choose 2 : ℕ) * u ^ 2 + u ^ 3 * w
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
    obtain ⟨w, hw⟩ := t3_one_add_pow u n
    refine ⟨n.choose 2 + w + u * w, ?_⟩
    rw [pow_succ, hw, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

variable {r : ℕ} {z : R}

omit [CharP R 5] in
lemma t3_z_pow (hz : (cyclotomic r R).IsRoot z) : z ^ r = 1 := by
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one r R
  have := congrArg (eval z) hg
  rw [eval_mul, hz.eq_zero, zero_mul, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at this
  exact this

omit [CharP R 5] in
/-- The identities of v234 Lemma P309 (d) at a root `z` of `Φ_r`, at `x = 1`, with their
derivatives. -/
lemma t3_at_z (hr : Odd r) (hz : (cyclotomic r R).IsRoot z) :
    t3_P z 1 0 1 (r + 1) + t3_P z 1 1 0 r = 1 ∧
    t3_P z 1 0 1 (r + 1) * t3_P z 1 1 0 r - t3_P z 1 0 1 r * t3_P z 1 1 0 (r + 1) = -1 ∧
    t3_dP z 1 0 1 (r + 1) + t3_dP z 1 1 0 r = 0 ∧
    t3_dP z 1 0 1 (r + 1) * t3_P z 1 1 0 r + t3_P z 1 0 1 (r + 1) * t3_dP z 1 1 0 r -
      (t3_dP z 1 0 1 r * t3_P z 1 1 0 (r + 1) + t3_P z 1 0 1 r * t3_dP z 1 1 0 (r + 1)) = -r := by
  obtain ⟨h1, h2, h3, h4⟩ := t3_ids hr z
  rw [hz.eq_zero, zero_dvd_iff] at h1 h2 h3 h4
  exact ⟨by linear_combination h1, by linear_combination h2, h3, by linear_combination h4⟩

/-- The identities of v234 (Lemmas P309 (d), P310, Corollary 99 (c)) at `q = z(1 + X)` and the
primitive `5r`-th roots of unity, modulo `X⁴`. -/
lemma t3_at_q (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    X ^ 4 ∣ t3_P (t3_q z) 1 0 1 (5 * r + 1) + ((1 + X) ^ (2 * r) + (1 + X) ^ (3 * r)) ∧
    X ^ 4 ∣ t3_P (t3_q z) 1 1 0 (5 * r + 1) ∧ X ^ 4 ∣ t3_P (t3_q z) 1 0 1 (5 * r) ∧
    X ^ 4 ∣ t3_P (t3_q z) 1 0 1 (5 * r + 1) + t3_P (t3_q z) 1 1 0 (5 * r) - 1 ∧
    X ^ 4 ∣ t3_dP (t3_q z) 1 0 1 (5 * r + 1) + t3_dP (t3_q z) 1 1 0 (5 * r) ∧
    X ^ 4 ∣ t3_dP (t3_q z) 1 0 1 (5 * r + 1) * t3_P (t3_q z) 1 1 0 (5 * r) +
      t3_P (t3_q z) 1 0 1 (5 * r + 1) * t3_dP (t3_q z) 1 1 0 (5 * r) -
      (t3_dP (t3_q z) 1 0 1 (5 * r) * t3_P (t3_q z) 1 1 0 (5 * r + 1) +
        t3_P (t3_q z) 1 0 1 (5 * r) * t3_dP (t3_q z) 1 1 0 (5 * r + 1)) := by
  have hm : Odd (5 * r) := Nat.odd_mul.2 ⟨by decide, hr⟩
  have hc : (X : R[X]) ^ 4 ∣ (cyclotomic (5 * r) R[X]).eval (t3_q z) :=
    QSeries.Cyclotomic.X_pow_dvd_cyclotomic_eval (ℓ := 5) h5 hz
  obtain ⟨h1, h2, h3, h4⟩ := t3_ids hm (t3_q z)
  obtain ⟨g1, g2, g3⟩ := t3_ids_five hm (by omega) (t3_q z)
  have hq : ∀ k, t3_q z ^ (k * r) = (1 + X) ^ (k * r) := fun k ↦ by
    rw [t3_q, mul_pow, ← C_pow, mul_comm k r, pow_mul, t3_z_pow hz, one_pow, C_1, one_mul]
  rw [show 5 * r / 5 * 2 = 2 * r by omega, show 5 * r / 5 * 3 = 3 * r by omega, hq, hq] at g1
  have h5R : ((5 * r : ℕ) : R[X]) = 0 := by
    rw [Nat.cast_mul]
    have : ((5 : ℕ) : R[X]) = 0 := CharP.cast_eq_zero R[X] 5
    rw [this, zero_mul]
  rw [h5R, add_zero] at h4
  exact ⟨hc.trans g1, hc.trans g2, hc.trans g3, hc.trans h1, hc.trans h3, hc.trans h4⟩

omit [CharP R 5] in
lemma t3_exists_of_dvd {M M₀ : Matrix (Fin 2) (Fin 2) R[X]} {n : ℕ}
    (h : ∀ i j, (X : R[X]) ^ n ∣ M i j - M₀ i j) : ∃ E, M = M₀ + (X : R[X]) ^ n • E := by
  choose E hE using h
  refine ⟨Matrix.of E, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hE,
    add_sub_cancel]

lemma t3_five_X : ((5 : ℕ) : R[X]) = 0 := CharP.cast_eq_zero R[X] 5

/-- `S_{5r}(1; q) ≡ 3 + (r/5) X² (mod X³)`. -/
lemma t3_b_S (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    X ^ 3 ∣ t3_P (t3_q z) 1 0 1 (5 * r + 1) - (3 + X ^ 2 * (legendreSym 5 r : R[X])) := by
  have g1 := (t3_at_q hr h5 hz).1
  obtain ⟨w2, hw2⟩ := t3_one_add_pow (X : R[X]) (2 * r)
  obtain ⟨w3, hw3⟩ := t3_one_add_pow (X : R[X]) (3 * r)
  have hc := congrArg (C : R →+* R[X]) (t3_choose_sum (R := R) r)
  have hl := congrArg (C : R →+* R[X]) (t3_legendre (R := R) r)
  simp only [map_neg, map_pow, map_natCast, map_intCast] at hc hl
  have h5' := t3_five_X (R := R)
  push_cast at hc h5'
  have e : t3_P (t3_q z) 1 0 1 (5 * r + 1) - (3 + X ^ 2 * (legendreSym 5 r : R[X])) =
      (t3_P (t3_q z) 1 0 1 (5 * r + 1) + ((1 + X) ^ (2 * r) + (1 + X) ^ (3 * r))) +
        X ^ 3 * (-w2 - w3) := by
    rw [hw2, hw3]; push_cast
    linear_combination -X ^ 2 * hc - X ^ 2 * hl - (1 + r * X) * h5'
  rw [e]
  exact dvd_add ((pow_dvd_pow X (by norm_num)).trans g1) (dvd_mul_right _ _)

/-- `T_{5r−1}(1; q) ≡ 3 − (r/5) X² (mod X³)`. -/
lemma t3_b_T (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    (X : R[X]) ^ 3 ∣ t3_P (t3_q z) 1 1 0 (5 * r) - (3 - X ^ 2 * (legendreSym 5 r : R[X])) := by
  obtain ⟨-, -, -, h1, -, -⟩ := t3_at_q hr h5 hz
  have hS := t3_b_S hr h5 hz
  have h5' := t3_five_X (R := R)
  push_cast at h5'
  have e : t3_P (t3_q z) 1 1 0 (5 * r) - (3 - X ^ 2 * (legendreSym 5 r : R[X])) =
      (t3_P (t3_q z) 1 0 1 (5 * r + 1) + t3_P (t3_q z) 1 1 0 (5 * r) - 1) -
        (t3_P (t3_q z) 1 0 1 (5 * r + 1) - (3 + X ^ 2 * (legendreSym 5 r : R[X]))) - 5 := by
    ring_nf
  rw [e, h5', sub_zero]
  exact dvd_sub ((pow_dvd_pow X (by norm_num)).trans h1) hS

/-- **Lemma P325 (b)**, first part: `N_{5r}(1; q) = 3I + X² D_r + O(X³)`. -/
theorem t3_b_N (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    ∃ E, t3_N (t3_q z) 1 (5 * r) =
      3 + (X : R[X]) ^ 2 • (t3_Dmat R r).map C + (X : R[X]) ^ 3 • E := by
  obtain ⟨-, g2, g3, h1, -, -⟩ := t3_at_q hr h5 hz
  have hS := t3_b_S hr h5 hz
  have h43 : (X : R[X]) ^ 3 ∣ X ^ 4 := pow_dvd_pow X (by norm_num)
  have h5' := t3_five_X (R := R)
  push_cast at h5'
  have hT := t3_b_T hr h5 hz
  apply t3_exists_of_dvd
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [t3_N, t3_Dmat, Matrix.ofNat_apply, mul_comm] using hS
  · simpa [t3_N, t3_Dmat, Matrix.ofNat_apply] using h43.trans g2
  · simpa [t3_N, t3_Dmat, Matrix.ofNat_apply] using h43.trans g3
  · simpa [t3_N, t3_Dmat, Matrix.ofNat_apply, mul_comm, sub_eq_add_neg] using hT

end Five

/-! ## First order in `X`: `R[X]/(X²)` as the dual numbers `R[ε]` -/

section FirstOrder

variable {R : Type*} [CommRing R]

open TrivSqZeroExt

/-- `R[X] → R[X]/(X²) = R[ε]`, `X ↦ ε`. -/
abbrev t3_e (R : Type*) [CommRing R] : R[X] →ₐ[R] DualNumber R := aeval DualNumber.eps

lemma t3_e_fst_snd (f : R[X]) : (t3_e R f).fst = f.coeff 0 ∧ (t3_e R f).snd = f.coeff 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | monomial n a =>
    rcases n with _ | _ | n
    · simp [monomial_zero_left, algebraMap_eq_inl]
    · simp [← C_mul_X_eq_monomial, algebraMap_eq_inl]
    · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, pow_succ, pow_succ, mul_assoc,
        DualNumber.eps_mul_eps, mul_zero, mul_zero]
      simp [coeff_X_pow]

lemma t3_e_eq_zero {f : R[X]} : t3_e R f = 0 ↔ (X : R[X]) ^ 2 ∣ f := by
  rw [X_pow_dvd_iff, TrivSqZeroExt.ext_iff, (t3_e_fst_snd f).1, (t3_e_fst_snd f).2]
  constructor
  · rintro ⟨h0, h1⟩ d hd; interval_cases d <;> assumption
  · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩

/-- `P + X P′` in `M₂(R[X]/(X²))`. -/
def t3_fo (P P' : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) (DualNumber R) :=
  Matrix.of fun i j ↦ inl (P i j) + DualNumber.eps * inl (P' i j)

@[simp] lemma t3_fo_fst (P P' : Matrix (Fin 2) (Fin 2) R) (i j) : (t3_fo P P' i j).fst = P i j := by
  simp [t3_fo]

@[simp] lemma t3_fo_snd (P P' : Matrix (Fin 2) (Fin 2) R) (i j) :
    (t3_fo P P' i j).snd = P' i j := by
  simp [t3_fo]

omit [CommRing R] in
lemma t3_fo_ext {M N : Matrix (Fin 2) (Fin 2) (DualNumber R)}
    (h1 : ∀ i j, (M i j).fst = (N i j).fst) (h2 : ∀ i j, (M i j).snd = (N i j).snd) : M = N :=
  Matrix.ext fun i j ↦ TrivSqZeroExt.ext (h1 i j) (h2 i j)

lemma t3_fo_mul (P P' Q Q' : Matrix (Fin 2) (Fin 2) R) :
    t3_fo P P' * t3_fo Q Q' = t3_fo (P * Q) (P * Q' + P' * Q) := by
  refine t3_fo_ext (fun i j ↦ ?_) (fun i j ↦ ?_)
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma t3_fo_add (P P' Q Q' : Matrix (Fin 2) (Fin 2) R) :
    t3_fo P P' + t3_fo Q Q' = t3_fo (P + Q) (P' + Q') := by
  refine t3_fo_ext (fun i j ↦ ?_) (fun i j ↦ ?_) <;> simp

lemma t3_fo_inj {P P' Q Q' : Matrix (Fin 2) (Fin 2) R} (h : t3_fo P P' = t3_fo Q Q') :
    P = Q ∧ P' = Q' := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simpa using congrArg (fun M ↦ (M i j).fst) h
  · simpa using congrArg (fun M ↦ (M i j).snd) h

lemma t3_e_matrix (M : Matrix (Fin 2) (Fin 2) R[X]) :
    M.map (t3_e R) = t3_fo (M.map (fun f ↦ f.coeff 0)) (M.map (fun f ↦ f.coeff 1)) := by
  refine t3_fo_ext (fun i j ↦ ?_) (fun i j ↦ ?_) <;> simp [(t3_e_fst_snd _).1, (t3_e_fst_snd _).2]

lemma t3_smul_fo (s : R) (P P' : Matrix (Fin 2) (Fin 2) R) :
    (inl s * DualNumber.eps : DualNumber R) • t3_fo P P' = t3_fo 0 (s • P) := by
  refine t3_fo_ext (fun i j ↦ ?_) (fun i j ↦ ?_) <;>
    simp [t3_fo, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

end FirstOrder

/-! ## Lemma P325 (b): the derivative -/

section Deriv

variable {R : Type*} [CommRing R] [CharP R 5] {r : ℕ} {z : R}

open TrivSqZeroExt

lemma t3_map_smul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (s : A)
    (M : Matrix (Fin 2) (Fin 2) A) : (s • M).map f = f s • M.map f := by
  ext i j; simp

omit [CharP R 5] in
lemma t3_eval0_q (z : R) : (t3_q z).eval 0 = z := by simp [t3_q]

omit [CharP R 5] in
lemma t3_coeff0_N (z : R) (k : ℕ) :
    (t3_N (t3_q z) 1 k).map (fun f ↦ f.coeff 0) = t3_N z 1 k ∧
    (t3_dN (t3_q z) 1 k).map (fun f ↦ f.coeff 0) = t3_dN z 1 k ∧
    (t3_ddN (t3_q z) 1 k).map (fun f ↦ f.coeff 0) = t3_ddN z 1 k := by
  have e : (fun f : R[X] ↦ f.coeff 0) = evalRingHom 0 := by
    funext f; rw [coeff_zero_eq_eval_zero, coe_evalRingHom]
  rw [e, t3_N_map, t3_dN_map, t3_ddN_map]
  simp [t3_eval0_q]

omit [CharP R 5] in
lemma t3_e_qpow (hz : (cyclotomic r R).IsRoot z) (j : ℕ) :
    t3_e R (t3_q z ^ (j * r)) = 1 + inl ((j : R) * r) * DualNumber.eps := by
  have hq : t3_q z ^ (j * r) = (1 + X) ^ (j * r) := by
    rw [t3_q, mul_pow, ← C_pow, pow_mul', t3_z_pow hz, one_pow, C_1, one_mul]
  have hε : (DualNumber.eps : DualNumber R) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  obtain ⟨w, hw⟩ := t3_one_add_pow (DualNumber.eps : DualNumber R) (j * r)
  rw [hq, map_pow, map_add, map_one, aeval_X, hw, hε, show (DualNumber.eps : DualNumber R) ^ 3 =
    DualNumber.eps * DualNumber.eps ^ 2 by ring, hε]
  simp [← TrivSqZeroExt.inl_natCast]

omit [CharP R 5] in
/-- The derivative of the block product at first order in `X`. -/
lemma t3_b_expand (hz : (cyclotomic r R).IsRoot z) :
    let A₀ := t3_N z 1 r
    let B₀ := t3_dN z 1 r
    let C₀ := t3_ddN z 1 r
    let A₁ := (t3_N (t3_q z) 1 r).map (fun f ↦ f.coeff 1)
    let B₁ := (t3_dN (t3_q z) 1 r).map (fun f ↦ f.coeff 1)
    let G := fun j : ℕ ↦ t3_fo A₀ (A₁ + ((j : R) * r) • B₀)
    let M := fun j : ℕ ↦ t3_fo B₀ (B₁ + ((j : R) * r) • (B₀ + C₀))
    (t3_dN (t3_q z) 1 (5 * r)).map (t3_e R) = M 4 * G 3 * G 2 * G 1 * G 0 +
      G 4 * M 3 * G 2 * G 1 * G 0 + G 4 * G 3 * M 2 * G 1 * G 0 + G 4 * G 3 * G 2 * M 1 * G 0 +
      G 4 * G 3 * G 2 * G 1 * M 0 := by
  intro A₀ B₀ C₀ A₁ B₁ G M
  set e := (t3_e R).toRingHom
  have he : ∀ f, e f = t3_e R f := fun _ ↦ rfl
  obtain ⟨c0N, c0dN, c0ddN⟩ := t3_coeff0_N z r
  have hy : ∀ j : ℕ, (inl ((j : R) * r) * DualNumber.eps : DualNumber R) ^ 2 = 0 := fun j ↦ by
    rw [mul_pow, sq DualNumber.eps, DualNumber.eps_mul_eps, mul_zero]
  have hN1 : t3_N (e (t3_q z)) 1 r = t3_fo A₀ A₁ := by
    rw [← map_one e, ← t3_N_map]
    exact (t3_e_matrix _).trans (by rw [c0N])
  have hdN1 : t3_dN (e (t3_q z)) 1 r = t3_fo B₀ B₁ := by
    rw [← map_one e, ← t3_dN_map]
    exact (t3_e_matrix _).trans (by rw [c0dN])
  have hddN1 : ∃ C₁, t3_ddN (e (t3_q z)) 1 r = t3_fo C₀ C₁ := by
    rw [← map_one e, ← t3_ddN_map]
    exact ⟨_, (t3_e_matrix _).trans (by rw [c0ddN])⟩
  obtain ⟨C₁, hddN1⟩ := hddN1
  have hG : ∀ j : ℕ, (t3_N (t3_q z) (t3_q z ^ (j * r)) r).map (t3_e R) = G j := fun j ↦ by
    rw [show (t3_N (t3_q z) (t3_q z ^ (j * r)) r).map (t3_e R) =
      (t3_N (t3_q z) (t3_q z ^ (j * r)) r).map e from rfl, t3_N_map, he (_ ^ _), t3_e_qpow hz,
      t3_N_add_sq _ _ _ (hy j), hN1, hdN1, t3_smul_fo, t3_fo_add, add_zero]
  have hM : ∀ j : ℕ, (t3_q z ^ (j * r) • t3_dN (t3_q z) (t3_q z ^ (j * r)) r).map (t3_e R) =
      M j := fun j ↦ by
    rw [show (t3_q z ^ (j * r) • t3_dN (t3_q z) (t3_q z ^ (j * r)) r).map (t3_e R) =
      (t3_q z ^ (j * r) • t3_dN (t3_q z) (t3_q z ^ (j * r)) r).map e from rfl, t3_map_smul,
      t3_dN_map, he (_ ^ _), t3_e_qpow hz, t3_dN_add_sq _ _ _ (hy j), hdN1, hddN1, add_smul,
      one_smul, smul_add]
    simp only [t3_smul_fo, t3_fo_add, smul_zero, add_zero, M]
    congr 1
    rw [smul_add]; abel
  obtain ⟨-, h5⟩ := t3_block5 (t3_q z) r
  have := congrArg (RingHom.mapMatrix e) h5
  simp only [map_add, map_mul, RingHom.mapMatrix_apply] at this
  rw [show (t3_dN (t3_q z) 1 (5 * r)).map (t3_e R) = (t3_dN (t3_q z) 1 (5 * r)).map e from rfl,
    this]
  simp only [← hG, ← hM]
  rfl

omit [CharP R 5] in
/-- If `u` is a unit and `X⁴ ∣ f (u X² + X³ g)`, then `X² ∣ f`. -/
lemma t3_cancel {f g : R[X]} {u : R} (hu : IsUnit u) (h : X ^ 4 ∣ f * (C u * X ^ 2 + X ^ 3 * g)) :
    X ^ 2 ∣ f := by
  rw [show f * (C u * X ^ 2 + X ^ 3 * g) = C u * f * X ^ 2 + f * g * X ^ 3 by ring,
    X_pow_dvd_iff] at h
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  simp only [coeff_add, coeff_mul_X_pow', coeff_C_mul] at h2 h3
  norm_num [mul_coeff_zero] at h2 h3
  have f0 : f.coeff 0 = 0 := (hu.mul_right_eq_zero).1 h2
  rw [f0, zero_mul, add_zero] at h3
  have f1 : f.coeff 1 = 0 := (hu.mul_right_eq_zero).1 h3
  rw [X_pow_dvd_iff]; intro d hd
  interval_cases d <;> assumption

omit [CharP R 5] in
lemma t3_legendre_sq (h5 : ¬ 5 ∣ r) : (legendreSym 5 r : R) ^ 2 = 1 := by
  have h : ((r : ℤ) : ZMod 5) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h5
  have := congrArg (fun n : ℤ ↦ (n : R)) (legendreSym.sq_one 5 h)
  simpa using this

/-- The diagonal of `N′_{5r}(1; q)` vanishes modulo `X²`. -/
lemma t3_b_diag (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    X ^ 2 ∣ t3_dP (t3_q z) 1 0 1 (5 * r + 1) ∧ X ^ 2 ∣ t3_dP (t3_q z) 1 1 0 (5 * r) := by
  obtain ⟨-, g2, g3, -, h3, h4⟩ := t3_at_q hr h5 hz
  obtain ⟨s, hs⟩ := t3_b_S hr h5 hz
  obtain ⟨t, ht⟩ := t3_b_T hr h5 hz
  obtain ⟨k, hk⟩ := h3
  obtain ⟨k2, hk2⟩ := g2
  obtain ⟨k3, hk3⟩ := g3
  set L : R := (legendreSym 5 r : R)
  have hL : ((legendreSym 5 r : ℤ) : R[X]) = C L := by simp [L]
  rw [hL] at hs ht
  have hL2 := t3_legendre_sq (R := R) h5
  have hu : IsUnit (-2 * L) := by
    have h5R : (5 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 5
    exact isUnit_iff_exists_inv.2 ⟨-3 * L, by linear_combination 6 * hL2 + h5R⟩
  have key : X ^ 4 ∣ t3_dP (t3_q z) 1 0 1 (5 * r + 1) * (C (-2 * L) * X ^ 2 + X ^ 3 * (t - s)) := by
    have e : t3_dP (t3_q z) 1 0 1 (5 * r + 1) * (C (-2 * L) * X ^ 2 + X ^ 3 * (t - s)) =
        (t3_dP (t3_q z) 1 0 1 (5 * r + 1) * t3_P (t3_q z) 1 1 0 (5 * r) +
          t3_P (t3_q z) 1 0 1 (5 * r + 1) * t3_dP (t3_q z) 1 1 0 (5 * r) -
          (t3_dP (t3_q z) 1 0 1 (5 * r) * t3_P (t3_q z) 1 1 0 (5 * r + 1) +
            t3_P (t3_q z) 1 0 1 (5 * r) * t3_dP (t3_q z) 1 1 0 (5 * r + 1))) +
        X ^ 4 * (t3_dP (t3_q z) 1 0 1 (5 * r) * k2 + k3 * t3_dP (t3_q z) 1 1 0 (5 * r + 1) -
          t3_P (t3_q z) 1 0 1 (5 * r + 1) * k) := by
      rw [map_mul, map_neg, map_ofNat]
      linear_combination -(t3_dP (t3_q z) 1 0 1 (5 * r + 1)) * ht +
        (t3_dP (t3_q z) 1 0 1 (5 * r + 1)) * hs - (t3_P (t3_q z) 1 0 1 (5 * r + 1)) * hk +
        (t3_dP (t3_q z) 1 0 1 (5 * r)) * hk2 + (t3_dP (t3_q z) 1 1 0 (5 * r + 1)) * hk3
    rw [e]
    exact dvd_add h4 (dvd_mul_right _ _)
  have hS2 := t3_cancel hu key
  refine ⟨hS2, ?_⟩
  have e2 : t3_dP (t3_q z) 1 1 0 (5 * r) =
      X ^ 2 * (X ^ 2 * k) - t3_dP (t3_q z) 1 0 1 (5 * r + 1) := by linear_combination hk
  rw [e2]
  exact dvd_sub (dvd_mul_right _ _) hS2

omit [CharP R 5] in
lemma t3_cj_mul {Q P : Matrix (Fin 2) (Fin 2) R} (h : P * Q = 1) (M N : Matrix (Fin 2) (Fin 2) R) :
    Q * (M * N) * P = (Q * M * P) * (Q * N * P) := by
  simp only [mul_assoc]; rw [← mul_assoc P Q, h, one_mul]

omit [CharP R 5] in
lemma t3_cj_add (Q P M N : Matrix (Fin 2) (Fin 2) R) :
    Q * (M + N) * P = Q * M * P + Q * N * P := by
  rw [mul_add, add_mul]

omit [CharP R 5] in
lemma t3_cj_smul (Q P M : Matrix (Fin 2) (Fin 2) R) (s : R) :
    Q * (s • M) * P = s • (Q * M * P) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma t3_r_mod (r : ℕ) : (r : R) = ((r % 5 : ℕ) : R) := by
  conv_lhs => rw [← Nat.mod_add_div r 5]
  push_cast
  rw [show (5 : R) = 0 by exact_mod_cast CharP.cast_eq_zero R 5, zero_mul, add_zero]


omit [CharP R 5] in
/-- A polynomial matrix with vanishing constant terms is `X • M₁ + X² • E`. -/
lemma t3_split (M : Matrix (Fin 2) (Fin 2) R[X]) (h : M.map (fun f ↦ f.coeff 0) = 0) :
    ∃ E, M = (X : R[X]) • (M.map (fun f ↦ f.coeff 1)).map C + (X : R[X]) ^ 2 • E := by
  have key : ∀ i j, X ^ 2 ∣ M i j - X * C ((M i j).coeff 1) := by
    intro i j
    rw [X_pow_dvd_iff]; intro d hd
    have h0 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at h0
    interval_cases d <;> simp [h0, coeff_C]
  choose E hE using key
  refine ⟨Matrix.of E, Matrix.ext fun i j ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linear_combination hE i j

/-- **Lemma P325 (b)**, second part: `N′_{5r}(1; q) = X K_r + O(X²)`. -/
theorem t3_b_dN (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    ∃ E, t3_dN (t3_q z) 1 (5 * r) = (X : R[X]) • (t3_Kmat z r).map C + (X : R[X]) ^ 2 • E := by
  have h5R : (5 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 5
  rw [t3_Kmat]
  obtain ⟨hadd, hdet, htr, hddet⟩ := t3_at_z hr hz
  obtain ⟨hS1, hS0⟩ := t3_ids_one hr hz
  have hexp := t3_b_expand (r := r) hz
  simp only [t3_fo_mul, t3_fo_add] at hexp
  rw [t3_e_matrix] at hexp
  obtain ⟨hD0, hD1⟩ := t3_fo_inj hexp
  obtain ⟨hd1, hd2⟩ := t3_b_diag hr h5 hz
  -- the entries
  have hA0 : t3_N z 1 r = !![t3_P z 1 0 1 (r + 1), t3_P z 1 1 0 (r + 1);
      t3_P z 1 0 1 r, 1 - t3_P z 1 0 1 (r + 1)] := by
    rw [show (1 : R) - t3_P z 1 0 1 (r + 1) = t3_P z 1 1 0 r by linear_combination -hadd]; rfl
  have hB0 : t3_dN z 1 r = !![t3_dP z 1 0 1 (r + 1), t3_dP z 1 1 0 (r + 1);
      t3_dP z 1 0 1 r, -t3_dP z 1 0 1 (r + 1)] := by
    rw [show -t3_dP z 1 0 1 (r + 1) = t3_dP z 1 1 0 r by linear_combination -htr]; rfl
  rw [hA0, hB0] at hD0 hD1
  have hT' : t3_P z 1 1 0 r = 1 - t3_P z 1 0 1 (r + 1) := by linear_combination hadd
  have hdT' : t3_dP z 1 1 0 r = -t3_dP z 1 0 1 (r + 1) := by linear_combination htr
  simp only [hT', hdT'] at hdet hddet
  generalize t3_P z 1 0 1 (r + 1) = S at *
  generalize t3_P z 1 1 0 (r + 1) = T at *
  generalize t3_P z 1 0 1 r = S' at *
  generalize t3_dP z 1 0 1 (r + 1) = dS at *
  generalize t3_dP z 1 1 0 (r + 1) = dT at *
  generalize t3_dP z 1 0 1 r = dS' at *
  clear hexp hT' hdT' htr hadd
  generalize (t3_N (t3_q z) 1 r).map (fun f ↦ f.coeff 1) = A1 at hD0 hD1
  generalize (t3_dN (t3_q z) 1 r).map (fun f ↦ f.coeff 1) = B1 at hD0 hD1
  generalize t3_ddN z 1 r = C0 at hD0 hD1
  -- the facts at `z`
  have hr5' : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  have hS2 : S ^ 2 = S := by
    rcases hr5' with h | h | h | h
    · rw [hS1 (Or.inl h)]; ring
    · rw [hS0 (Or.inl h)]; ring
    · rw [hS0 (Or.inr h)]; ring
    · rw [hS1 (Or.inr h)]; ring
  have ha3 : S - 3 = 3 * (r : R) ^ 2 ∧ (r : R) ^ 5 = r := by
    rw [t3_r_mod r]
    rcases hr5' with h | h | h | h <;> rw [h]
    · rw [hS1 (Or.inl h)]; constructor
      · push_cast; linear_combination (-1 : R) * h5R
      · push_cast; ring
    · rw [hS0 (Or.inl h)]; constructor
      · push_cast; linear_combination (-3 : R) * h5R
      · push_cast; linear_combination (6 : R) * h5R
    · rw [hS0 (Or.inr h)]; constructor
      · push_cast; linear_combination (-6 : R) * h5R
      · push_cast; linear_combination (48 : R) * h5R
    · rw [hS1 (Or.inr h)]; constructor
      · push_cast; linear_combination (-10 : R) * h5R
      · push_cast; linear_combination (204 : R) * h5R
  have hTS : T * S' = 1 := by linear_combination -hdet - hS2
  have ha2 : (S - 3) ^ 2 = -1 := by linear_combination hS2 + (2 - S) * h5R
  -- the change of basis `P`, `Q = P⁻¹` with `Q (A₀ − 3) P = E₁₂`
  set P : Matrix (Fin 2) (Fin 2) R := !![T, 0; -(S - 3), 1] with hP
  set Q : Matrix (Fin 2) (Fin 2) R := S' • !![1, 0; S - 3, T] with hQ
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply]
    · linear_combination hTS
    · ring
    · linear_combination hTS
  have hA : Q * !![S, T; S', 1 - S] * P = !![3, 1; 0, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Matrix.mul_apply]
    · linear_combination 3 * hTS
    · linear_combination hTS
    · linear_combination (S ^ 2 - S + S' * T - 5) * hTS + hS2 - h5R
    · linear_combination -2 * hTS - h5R
  obtain ⟨bt, gm, hB⟩ : ∃ bt gm : R,
      Q * !![dS, dT; dS', -dS] * P = !![bt, gm; (r : R), -bt] := by
    refine ⟨(Q * !![dS, dT; dS', -dS] * P) 0 0, (Q * !![dS, dT; dS', -dS] * P) 0 1,
      Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · simp [hP, hQ, Matrix.mul_apply]
      linear_combination (2 * (S - 3) * dS + T * dS') * hTS - S' * dT * hS2 - hddet +
        (-dS - S' * dT * (2 - S)) * h5R
    · simp [hP, hQ, Matrix.mul_apply]; ring
  have hcj0 := congrArg (fun M ↦ Q * M * P) hD0
  have hcj1 := congrArg (fun M ↦ Q * M * P) hD1
  simp only [t3_cj_add, t3_cj_mul hPQ, t3_cj_smul, hA, hB] at hcj0 hcj1
  generalize hM0 : (t3_dN (t3_q z) 1 (5 * r)).map (fun f ↦ f.coeff 0) = M0 at hcj0
  generalize hM1 : (t3_dN (t3_q z) 1 (5 * r)).map (fun f ↦ f.coeff 1) = M1 at hcj1
  rw [Matrix.eta_fin_two (Q * A1 * P), Matrix.eta_fin_two (Q * B1 * P),
    Matrix.eta_fin_two (Q * C0 * P)] at hcj1
  generalize (Q * A1 * P) 0 0 = c0 at hcj1
  generalize (Q * A1 * P) 0 1 = c1 at hcj1
  generalize (Q * A1 * P) 1 0 = c2 at hcj1
  generalize (Q * A1 * P) 1 1 = c3 at hcj1
  generalize (Q * B1 * P) 1 0 = d2 at hcj1
  generalize (Q * B1 * P) 1 1 = d3 at hcj1
  generalize (Q * C0 * P) 1 0 = f2 at hcj1
  generalize (Q * C0 * P) 1 1 = f3 at hcj1
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  have hZ : Q * M0 * P = 0 := by
    rw [hcj0]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.zero_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination (81 * bt + 54 * r) * h5R
    · linear_combination (81 * gm + 18 * r) * h5R
    · linear_combination (81 * (r : R)) * h5R
    · linear_combination (-81 * bt + 54 * r) * h5R
  have hM0z : M0 = 0 := by
    calc M0 = (P * Q) * M0 * (P * Q) := by rw [hPQ, one_mul, mul_one]
      _ = P * (Q * M0 * P) * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨E, hE⟩ := t3_split _ (hM0.trans hM0z)
  refine ⟨E, hE.trans ?_⟩
  rw [hM1]
  suffices hK : M1 = !![0, (r : R) * T; -((r : R) * S'), 0] by rw [hK]
  -- the entries of `M₁`
  have hm00 : M1 0 0 = 0 := by
    rw [← hM1]; simpa [t3_dN] using X_pow_dvd_iff.1 hd1 1 (by norm_num)
  have hm11 : M1 1 1 = 0 := by
    rw [← hM1]; simpa [t3_dN] using X_pow_dvd_iff.1 hd2 1 (by norm_num)
  rw [Matrix.eta_fin_two M1, hm00, hm11] at hcj1 ⊢
  generalize M1 0 1 = k12 at hcj1 ⊢
  generalize M1 1 0 = k21 at hcj1 ⊢
  have k10 := congrFun (congrFun hcj1 1) 0
  have k11 := congrFun (congrFun hcj1 1) 1
  rw [hP, hQ] at k10 k11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at k10 k11
  have K10 : S' * T ^ 2 * k21 = S' * (S - 3) ^ 2 * k12 := by
    linear_combination k10 + (54 * c0 * r + 36 * c2 * r + 54 * c3 * r + 81 * d2 + 162 * f2 * r +
      72 * r ^ 3 + 162 * r ^ 2) * h5R
  have K11 : S' * (S - 3) * k12 = 3 * r ^ 3 := by
    linear_combination k11 + (216 * bt ^ 2 * r - 18 * bt * c2 - 108 * bt * c3 - 72 * bt * r ^ 2 -
      162 * bt * r + 18 * c0 * r + 54 * c1 * r + 54 * c2 * gm + 6 * c2 * r + 36 * c3 * r +
      54 * d2 + 81 * d3 + 162 * f2 * r + 162 * f3 * r + 216 * gm * r ^ 2 + 15 * r ^ 3 +
      162 * r ^ 2) * h5R
  have hSk : S' * k12 = r := by
    linear_combination S' * k12 * ha2 - (S - 3) * K11 - 3 * r ^ 3 * ha3.1 - 9 * ha3.2 - 2 * r * h5R
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-k12) * hTS + T * hSk
  · linear_combination -(T * S' + 1) * k21 * hTS + S' * K10 + S' ^ 2 * k12 * ha2 - S' * hSk



end Deriv

section Tagged

variable {R : Type*} [CommRing R] [CharP R 5] {r : ℕ} {z : R}

/-- **Lemma P325 (b)** (v241, base case `a = 1`). Let `R` have characteristic `5`, `r ≥ 1` odd
with `5 ∤ r`, `z` a root of `Φ_r` in `R`, and `q = z(1 + π)` with `π = X`. Then in
`M₂(R[π])`: `N_{5r}(1; q) = 3I + π² D_r + O(π³)` and `N′_{5r}(1; q) = π K_r + O(π²)`, with
`D_r = (r/5) diag(1, −1)` and `K_r = (0, r T_r(1; z); −r S_{r−1}(1; z), 0)`. Here
`N_k(x; q) = (S_k, T_k; S_{k−1}, T_{k−1})` with `S_k = P(0,1)(k+1)`, `T_k = P(1,0)(k+1)`
(`t3_N`), `N′` is the `x`-derivative (`t3_dN`), and `O(πⁿ)` means `πⁿ • E` for some matrix `E`.

Scope: stated for any commutative ring of characteristic `5` with a root `z` of `Φ_r`; the
paper's `R_r = 𝔽₅[z]/(Φ_r)` is the case `R = AdjoinRoot Φ_r`. The inputs from v234 (Lemmas
P309–P310, Corollary 99) are used as formalised in `Z2Schur*`/`Z2Cor99`, transferred from `ℂ`.

[formalises: v241 Lemma P325 (b)] -/
theorem lemmaP325_b (hr : Odd r) (h5 : ¬ 5 ∣ r) (hz : (cyclotomic r R).IsRoot z) :
    (∃ E, t3_N (t3_q z) 1 (5 * r) =
      3 + (X : R[X]) ^ 2 • (t3_Dmat R r).map C + (X : R[X]) ^ 3 • E) ∧
    ∃ E, t3_dN (t3_q z) 1 (5 * r) = (X : R[X]) • (t3_Kmat z r).map C + (X : R[X]) ^ 2 • E :=
  ⟨t3_b_N hr h5 hz, t3_b_dN hr h5 hz⟩

end Tagged

end MockTheta.T3
