module

public import MockTheta.LemmaP221
public import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Tactic

/-!
# Lemma P224 and Corollary 65 (v203): the weights of the formal Bailey transform

Notation of v203, in the variable `q`. The Laurent polynomials in `x⁻¹` are written as
polynomials in `y = x⁻¹` (`Polynomial F`); then `W_{j,j′} = x^{−J}(xq; q)_j(−xq; q)_{j′}` is
`Π_{i<j}(y − q^{i+1})·Π_{i<j′}(y + q^{i+1})` (`Wy`), and `𝒵_qψ(x) = (qx + 1/x)ψ(x) −
(qx − 1/(qx))ψ(qx)` is `y·ψ(y) + (y/q)·ψ(y/q) + q·(ψ(y) − ψ(y/q))/y` (`Zy`). The targets
`I_{j,j′}` and `D_r` are Laurent polynomials in `x` (`Ix`, `Dx`).

The map `𝒯` is built from the coordinates in the basis `W_{J,0}`: `y·W_{J,0} = W_{J+1,0} +
q^{J+1}W_{J,0}`, so the coordinates of `y·p` are `S(coordinates of p)` with
`S(E)(Y) = Y·E(Y) + q·E(qY)` (`Sop`, `Φ`), and `𝒯 = Ψ ∘ Φ` with `Ψ(Y^J) = I_{J,0}`. For part (ii)
the identity `𝒵_qW_{J,0} = (1 + q^{−J−1})W_{J+1,0} + (q^{J+1} + q^{−J})W_{J,0}` (`Zy_Wy`) is used in
place of the form with `u + v` in the denominator in v203; it needs only the basis `W_{J,0}`.
-/

@[expose] public section

open Finset LaurentPolynomial

namespace MockTheta.V152

variable {F : Type*} [Field F]

/-! ## The weights `W_{j,j′}` in `y = 1/x` -/

/-- `W_{j,j′} = x^{−J}(xq; q)_j(−xq; q)_{j′}` as a polynomial in `y = x⁻¹`. -/
noncomputable def Wy (q : F) (j j' : ℕ) : Polynomial F :=
  (∏ i ∈ range j, (Polynomial.X - Polynomial.C (q ^ (i + 1)))) *
    ∏ i ∈ range j', (Polynomial.X + Polynomial.C (q ^ (i + 1)))

lemma Wy_succ_left (q : F) (j j' : ℕ) :
    Wy q (j + 1) j' = (Polynomial.X - Polynomial.C (q ^ (j + 1))) * Wy q j j' := by
  rw [Wy, Wy, prod_range_succ]; ring

lemma Wy_succ_right (q : F) (j j' : ℕ) :
    Wy q j (j' + 1) = (Polynomial.X + Polynomial.C (q ^ (j' + 1))) * Wy q j j' := by
  rw [Wy, Wy, prod_range_succ]; ring

/-- `(★)` for `W`: `W_{j,j′+1} − W_{j+1,j′} = (q^{j+1} + q^{j′+1})·W_{j,j′}`. -/
lemma Wy_star (q : F) (j j' : ℕ) :
    Wy q j (j' + 1) - Wy q (j + 1) j' = Polynomial.C (q ^ (j + 1) + q ^ (j' + 1)) * Wy q j j' := by
  rw [Wy_succ_left, Wy_succ_right, map_add]; ring

/-- `𝒵_qψ = y·ψ(y) + (y/q)·ψ(y/q) + q·(ψ(y) − ψ(y/q))/y` in `y = x⁻¹`. -/
noncomputable def Zy (q : F) (p : Polynomial F) : Polynomial F :=
  Polynomial.X * p + Polynomial.C q⁻¹ * Polynomial.X * p.comp (Polynomial.C q⁻¹ * Polynomial.X) +
    Polynomial.C q * Polynomial.divX (p - p.comp (Polynomial.C q⁻¹ * Polynomial.X))

lemma X_mul_Zy (q : F) (p : Polynomial F) :
    Polynomial.X * Zy q p = Polynomial.X * (Polynomial.X * p) + Polynomial.X *
      (Polynomial.C q⁻¹ * Polynomial.X * p.comp (Polynomial.C q⁻¹ * Polynomial.X)) +
      Polynomial.C q * (p - p.comp (Polynomial.C q⁻¹ * Polynomial.X)) := by
  set g := p - p.comp (Polynomial.C q⁻¹ * Polynomial.X)
  have hg0 : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [g, Polynomial.eval_comp]
  have hd := Polynomial.divX_mul_X_add g
  rw [hg0, map_zero, add_zero] at hd
  rw [Zy, ← hd]; ring

lemma Zy_add (q : F) (p p' : Polynomial F) : Zy q (p + p') = Zy q p + Zy q p' := by
  rw [Zy, Zy, Zy, Polynomial.add_comp,
    show p + p' - (p.comp (Polynomial.C q⁻¹ * Polynomial.X) +
      p'.comp (Polynomial.C q⁻¹ * Polynomial.X)) =
      (p - p.comp (Polynomial.C q⁻¹ * Polynomial.X)) +
      (p' - p'.comp (Polynomial.C q⁻¹ * Polynomial.X)) by ring, Polynomial.divX_add]
  ring

lemma Zy_C_mul (q a : F) (p : Polynomial F) :
    Zy q (Polynomial.C a * p) = Polynomial.C a * Zy q p := by
  rw [Zy, Zy, Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, divX_C_mul']; ring

/-- `𝒵_q` as a linear map. -/
noncomputable def ZyL (q : F) : Polynomial F →ₗ[F] Polynomial F where
  toFun := Zy q
  map_add' := Zy_add q
  map_smul' a p := by rw [Polynomial.smul_eq_C_mul, Zy_C_mul, RingHom.id_apply,
    Polynomial.smul_eq_C_mul]

/-- `𝒵_qW_{J,0} = (1 + q^{−J−1})·W_{J+1,0} + (q^{J+1} + q^{−J})·W_{J,0}`. -/
lemma Zy_Wy (q : F) (hq : q ≠ 0) (J : ℕ) :
    Zy q (Wy q J 0) = Polynomial.C (1 + q⁻¹ ^ (J + 1)) * Wy q (J + 1) 0 +
      Polynomial.C (q ^ (J + 1) + q⁻¹ ^ J) * Wy q J 0 := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := F))
  set P' : Polynomial F := ∏ i ∈ range J, (Polynomial.X - Polynomial.C (q ^ (i + 2)))
  have hP : Wy q J 0 = ∏ i ∈ range J, (Polynomial.X - Polynomial.C (q ^ (i + 1))) := by
    simp [Wy]
  have hrel : (Polynomial.X - Polynomial.C q) * P' =
      Wy q J 0 * (Polynomial.X - Polynomial.C (q ^ (J + 1))) := by
    rw [hP, ← prod_range_succ (fun i ↦ Polynomial.X - Polynomial.C (q ^ (i + 1))),
      prod_range_succ']
    simp only [zero_add, pow_one, P']; ring
  have hcomp : (Wy q J 0).comp (Polynomial.C q⁻¹ * Polynomial.X) = Polynomial.C (q⁻¹ ^ J) * P' := by
    have hi : ∀ i : ℕ, (Polynomial.X - Polynomial.C (q ^ (i + 1))).comp
        (Polynomial.C q⁻¹ * Polynomial.X) =
        Polynomial.C q⁻¹ * (Polynomial.X - Polynomial.C (q ^ (i + 2))) := fun i ↦ by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [mul_sub, ← map_mul, show q⁻¹ * q ^ (i + 2) = q ^ (i + 1) by field_simp; ring]
    rw [hP, Polynomial.prod_comp, prod_congr rfl fun i _ ↦ hi i, prod_mul_distrib, prod_const,
      card_range, Polynomial.C_pow]
  rw [X_mul_Zy, hcomp, Wy_succ_left]
  have e2 : Polynomial.C q⁻¹ * Polynomial.C q = (1 : Polynomial F) := by
    rw [← map_mul, inv_mul_cancel₀ hq, map_one]
  have e3 : (Polynomial.C q⁻¹ * Polynomial.C q) ^ J = (1 : Polynomial F) := by rw [e2, one_pow]
  simp only [map_add, map_one, map_pow] at hrel ⊢
  linear_combination (Polynomial.C q⁻¹ ^ J + Polynomial.C q⁻¹ ^ (J + 1) * Polynomial.X) * hrel +
    Polynomial.C q⁻¹ ^ J * Polynomial.X * P' * e2 - Polynomial.C q * Wy q J 0 * e3

/-! ## The map `𝒯` -/

/-- The linear map on `F[y]` with `yⁿ ↦ f n`. -/
noncomputable def mono {M : Type*} [AddCommGroup M] [Module F M] (f : ℕ → M) :
    Polynomial F →ₗ[F] M :=
  (Polynomial.basisMonomials F).constr F f

lemma mono_X_pow {M : Type*} [AddCommGroup M] [Module F M] (f : ℕ → M) (n : ℕ) :
    mono f (Polynomial.X ^ n : Polynomial F) = f n := by
  rw [mono, Polynomial.X_pow_eq_monomial]
  exact (Polynomial.basisMonomials F).constr_basis F f n

lemma map_C_mul {M : Type*} [AddCommGroup M] [Module F M] (L : Polynomial F →ₗ[F] M) (a : F)
    (p : Polynomial F) : L (Polynomial.C a * p) = a • L p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul]

lemma mono_ext {M : Type*} [AddCommGroup M] [Module F M] {L L' : Polynomial F →ₗ[F] M}
    (h : ∀ n, L (Polynomial.X ^ n) = L' (Polynomial.X ^ n)) : L = L' :=
  (Polynomial.basisMonomials F).ext fun n ↦ by
    change L (Polynomial.monomial n 1) = L' (Polynomial.monomial n 1)
    rw [← Polynomial.X_pow_eq_monomial]; exact h n

/-- `S(E)(Y) = Y·E(Y) + q·E(qY)`: the coordinates of `y·p` in the basis `W_{J,0}` are `S` of
those of `p`. -/
noncomputable def Sop (q : F) (E : Polynomial F) : Polynomial F :=
  Polynomial.X * E + Polynomial.C q * E.comp (Polynomial.C q * Polynomial.X)

lemma Sop_add (q : F) (E E' : Polynomial F) : Sop q (E + E') = Sop q E + Sop q E' := by
  rw [Sop, Sop, Sop, Polynomial.add_comp]; ring

lemma Sop_C_mul (q a : F) (E : Polynomial F) :
    Sop q (Polynomial.C a * E) = Polynomial.C a * Sop q E := by
  rw [Sop, Sop, Polynomial.mul_comp, Polynomial.C_comp]; ring

/-- The coordinates in the basis `W_{J,0}`: `yⁿ ↦ Sⁿ(1)`. -/
noncomputable def Φc (q : F) : Polynomial F →ₗ[F] Polynomial F := mono fun n ↦ (Sop q)^[n] 1

/-- `Y^J ↦ W_{J,0}`. -/
noncomputable def Ωc (q : F) : Polynomial F →ₗ[F] Polynomial F := mono fun n ↦ Wy q n 0

lemma Φc_X_mul (q : F) (p : Polynomial F) :
    Φc q (Polynomial.X * p) = Sop q (Φc q p) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, map_add, map_add, hp, hp', Sop_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', map_C_mul, map_C_mul,
      Φc, mono_X_pow, mono_X_pow, Function.iterate_succ_apply', Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, Sop_C_mul]

lemma Wy_zero (q : F) : Wy q 0 0 = Polynomial.X ^ 0 := by simp [Wy]

lemma Φc_Wy (q : F) (J : ℕ) : Φc q (Wy q J 0) = Polynomial.X ^ J := by
  induction J with
  | zero => rw [Wy_zero, Φc, mono_X_pow]; simp
  | succ J ih =>
    rw [Wy_succ_left, sub_mul, map_sub, Φc_X_mul, ih, map_C_mul, ih, Sop, Polynomial.X_pow_comp,
      mul_pow, Polynomial.smul_eq_C_mul]
    simp only [map_pow]
    ring

lemma Ωc_Sop (q : F) (E : Polynomial F) : Ωc q (Sop q E) = Polynomial.X * Ωc q E := by
  induction E using Polynomial.induction_on' with
  | add p p' hp hp' => rw [Sop_add, map_add, hp, hp', map_add, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Sop_C_mul, map_C_mul, map_C_mul, Sop,
      Polynomial.X_pow_comp, mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← map_mul,
      ← pow_succ' q n, ← pow_succ' (Polynomial.X : Polynomial F) n, map_add, map_C_mul, Ωc]
    simp only [mono_X_pow, Wy_succ_left, Polynomial.smul_eq_C_mul]
    ring

lemma Ωc_Φc (q : F) : Ωc q ∘ₗ Φc q = LinearMap.id := by
  refine mono_ext fun n ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  induction n with
  | zero => rw [Φc, mono_X_pow, Function.iterate_zero_apply, ← pow_zero Polynomial.X, Ωc,
      mono_X_pow, Wy_zero]
  | succ n ih => rw [pow_succ', Φc_X_mul, Ωc_Sop, ih]

/-! ## The targets `I_{j,j′}` and `D_r` in `x` -/

/-- `c_J = q^{J(J+1)/2}/(−q; q)_J`, defined by `c_0 = 1`, `c_{J+1} = c_J·q^{J+1}/(1 + q^{J+1})`
(`cI_mul_prod`). -/
noncomputable def cI (q : F) : ℕ → F
  | 0 => 1
  | J + 1 => cI q J * q ^ (J + 1) / (1 + q ^ (J + 1))

lemma cI_succ (q : F) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (J : ℕ) :
    (1 + q ^ (J + 1)) * cI q (J + 1) = q ^ (J + 1) * cI q J := by
  rw [cI]; field_simp [h J]

lemma cI_mul_prod (q : F) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (J : ℕ) :
    cI q J * ∏ i ∈ range J, (1 + q ^ (i + 1)) = q ^ (J * (J + 1) / 2) := by
  induction J with
  | zero => simp [cI]
  | succ J ih =>
    rw [prod_range_succ, show cI q (J + 1) * ((∏ i ∈ range J, (1 + q ^ (i + 1))) *
      (1 + q ^ (J + 1))) = ((1 + q ^ (J + 1)) * cI q (J + 1)) *
      ∏ i ∈ range J, (1 + q ^ (i + 1)) by ring, cI_succ q h, mul_assoc, ih, ← pow_add]
    congr 1
    rw [show (J + 1) * (J + 1 + 1) = J * (J + 1) + 2 * (J + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    ring

/-- `Π_{i<n}(1 + a·q^{s+i}·x)`. -/
noncomputable def Pq (q a : F) (s : ℤ) (n : ℕ) : F[T;T⁻¹] :=
  ∏ i ∈ range n, (1 + C (a * q ^ (s + i)) * T 1)

lemma Pq_step (q a : F) (m : ℕ) :
    Pq q a (-(m : ℤ)) (2 * m + 2) = (1 + C (a * q⁻¹ ^ m) * T 1) * Pq q a (1 - m) (2 * m) *
      (1 + C (a * q ^ (m + 1)) * T 1) := by
  rw [Pq, Pq, prod_range_succ, prod_range_succ']
  have hi : ∀ i ∈ range (2 * m), (1 + C (a * q ^ (-(m : ℤ) + ((i + 1 : ℕ) : ℤ))) * T 1 :
      F[T;T⁻¹]) = 1 + C (a * q ^ ((1 - m : ℤ) + (i : ℤ))) * T 1 := fun i _ ↦ by
    rw [show -(m : ℤ) + ((i + 1 : ℕ) : ℤ) = (1 - m : ℤ) + (i : ℤ) by push_cast; ring]
  rw [prod_congr rfl hi, show -(m : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by
    push_cast; ring, zpow_natCast, show -(m : ℤ) + ((0 : ℕ) : ℤ) = -(m : ℤ) by simp, zpow_neg,
    zpow_natCast, inv_pow]
  ring

/-- `I_{j,j′} = c_J·x^{−J}·(xq^{1−j}; q)_{2j}·(−xq^{1−j′}; q)_{2j′}`. -/
noncomputable def Ix (q : F) (j j' : ℕ) : F[T;T⁻¹] :=
  C (cI q (j + j')) * T (-((j + j' : ℕ) : ℤ)) * Pq q (-1) (1 - j) (2 * j) *
    Pq q 1 (1 - j') (2 * j')

lemma one_sub_succ (m : ℕ) : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring

lemma inv_pow_mul_pow_succ (q : F) (hq : q ≠ 0) (m : ℕ) : q⁻¹ ^ m * q ^ (m + 1) = q := by
  rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- `(★)` for `I`: `I_{j,j′+1} − I_{j+1,j′} = (q^{j+1} + q^{j′+1})·I_{j,j′}`. -/
lemma Ix_star (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (j j' : ℕ) :
    Ix q j (j' + 1) - Ix q (j + 1) j' = C (q ^ (j + 1) + q ^ (j' + 1)) * Ix q j j' := by
  have hT : T (-((j + j' + 1 : ℕ) : ℤ)) * T 1 = (T (-((j + j' : ℕ) : ℤ)) : F[T;T⁻¹]) := by
    rw [← T_add]; congr 1; push_cast; ring
  rw [Ix, Ix, Ix, show j + (j' + 1) = j + j' + 1 by ring, show j + 1 + j' = j + j' + 1 by ring,
    one_sub_succ, one_sub_succ, show 2 * (j' + 1) = 2 * j' + 2 by ring,
    show 2 * (j + 1) = 2 * j + 2 by ring, Pq_step, Pq_step, ← hT]
  have hc := cI_succ q h (j + j')
  have key : cI q (j + j' + 1) * (q⁻¹ ^ j' + q ^ (j' + 1) + q⁻¹ ^ j + q ^ (j + 1)) =
      (q ^ (j + 1) + q ^ (j' + 1)) * cI q (j + j') := by
    rw [inv_pow, inv_pow]
    field_simp
    linear_combination (q ^ j + q ^ j') * hc
  have k1 := congrArg C key
  have k2 : (C (q⁻¹ ^ j' * q ^ (j' + 1)) : F[T;T⁻¹]) = C (q⁻¹ ^ j * q ^ (j + 1)) := by
    rw [inv_pow_mul_pow_succ q hq, inv_pow_mul_pow_succ q hq]
  simp only [map_mul, map_add, map_neg, neg_one_mul, one_mul] at k1 k2 ⊢
  linear_combination (T (-((j + j' + 1 : ℕ) : ℤ)) * Pq q (-1) (1 - j) (2 * j) *
    Pq q 1 (1 - j') (2 * j') * T 1) * k1 + (C (cI q (j + j' + 1)) * T (-((j + j' + 1 : ℕ) : ℤ)) *
    Pq q (-1) (1 - j) (2 * j) * Pq q 1 (1 - j') (2 * j') * T 1 ^ 2) * k2

/-- The identity behind (ii) on the basis: `(1 + q^{−J−1})·I_{J+1,0} + (q^{J+1} + q^{−J})·I_{J,0} =
(1/x + qx)·I_{J,0}`. -/
lemma Ix_Z (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (J : ℕ) :
    C (1 + q⁻¹ ^ (J + 1)) * Ix q (J + 1) 0 + C (q ^ (J + 1) + q⁻¹ ^ J) * Ix q J 0 =
      (T (-1) + C q * T 1) * Ix q J 0 := by
  have hT : T (-((J + 1 : ℕ) : ℤ)) * T 1 = (T (-((J : ℕ) : ℤ)) : F[T;T⁻¹]) := by
    rw [← T_add]; congr 1; push_cast; ring
  have hm : (T (-1) : F[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  have hP0 : ∀ s, Pq q 1 s (2 * 0) = 1 := fun s ↦ by simp [Pq]
  rw [Ix, Ix, add_zero, add_zero, one_sub_succ, show 2 * (J + 1) = 2 * J + 2 by ring, Pq_step,
    hP0, ← hT]
  have hc := cI_succ q h J
  have key : (1 + q⁻¹ ^ (J + 1)) * cI q (J + 1) = cI q J := by
    rw [inv_pow]
    field_simp
    linear_combination hc
  have k1 := congrArg C key
  have k2 : (C (q⁻¹ ^ J * q ^ (J + 1)) : F[T;T⁻¹]) = C q := by rw [inv_pow_mul_pow_succ q hq]
  simp only [map_mul, map_add, map_neg, map_one, neg_one_mul, mul_one] at k1 k2 ⊢
  linear_combination (T (-((J + 1 : ℕ) : ℤ)) * Pq q (-1) (1 - J) (2 * J) *
    (1 - C (q⁻¹ ^ J) * T 1) * (1 - C (q ^ (J + 1)) * T 1)) * k1 +
    (C (cI q J) * T (-((J + 1 : ℕ) : ℤ)) * Pq q (-1) (1 - J) (2 * J) * T 1 ^ 2) * k2 -
    (C (cI q J) * T (-((J + 1 : ℕ) : ℤ)) * Pq q (-1) (1 - J) (2 * J)) * hm

/-- `D_r = x^{1−r}·Σ_{t<r}(qx²)ᵗ`. -/
noncomputable def Dx (q : F) (r : ℕ) : F[T;T⁻¹] := ∑ t ∈ range r, C (q ^ t) * T (1 - r + 2 * t)

lemma CT_mul (a b : F) (e e' : ℤ) :
    C a * T e * (C b * T e') = (C (a * b) * T (e + e') : F[T;T⁻¹]) := by
  rw [map_mul, T_add]; ring

lemma Dx_succ (q : F) (m : ℕ) : Dx q (m + 1) = T (-1) * Dx q m + C (q ^ m) * T m := by
  rw [Dx, Dx, sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_left_comm, ← T_add]; congr 2; push_cast; ring
  · congr 2; push_cast; ring

lemma Dx_shift (q : F) (m : ℕ) :
    C q * T 1 * Dx q (m + 1) = C q * Dx q m + C (q ^ (m + 1)) * T (m + 1) := by
  rw [Dx, Dx, mul_sum, mul_sum, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [CT_mul, ← mul_assoc, ← map_mul]; congr 2; push_cast; ring
  · rw [CT_mul, ← pow_succ']; congr 2; push_cast; ring

lemma Dx_rec (q : F) (m : ℕ) :
    Dx q (m + 2) = (T (-1) + C q * T 1) * Dx q (m + 1) - C q * Dx q m := by
  rw [Dx_succ q (m + 1), add_mul, Dx_shift]; push_cast; ring

/-! ## The map `𝒯` -/

/-- `Y^J ↦ I_{J,0}`. -/
noncomputable def Ψc (q : F) : Polynomial F →ₗ[F] F[T;T⁻¹] := mono fun J ↦ Ix q J 0

/-- `𝒯 = Ψ ∘ Φ`: the linear map with `𝒯W_{J,0} = I_{J,0}`. -/
noncomputable def Tb (q : F) : Polynomial F →ₗ[F] F[T;T⁻¹] := Ψc q ∘ₗ Φc q

lemma Tb_Wy0 (q : F) (J : ℕ) : Tb q (Wy q J 0) = Ix q J 0 := by
  rw [Tb, LinearMap.comp_apply, Φc_Wy, Ψc, mono_X_pow]

lemma Tb_unique (q : F) (L : Polynomial F →ₗ[F] F[T;T⁻¹]) (hL : ∀ J, L (Wy q J 0) = Ix q J 0) :
    L = Tb q := by
  have h1 : L ∘ₗ Ωc q = Ψc q := mono_ext fun n ↦ by
    rw [LinearMap.comp_apply, Ωc, mono_X_pow, hL, Ψc, mono_X_pow]
  rw [Tb, ← h1, LinearMap.comp_assoc, Ωc_Φc, LinearMap.comp_id]

lemma Tb_Wy (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (j j' : ℕ) :
    Tb q (Wy q j j') = Ix q j j' := by
  induction j' generalizing j with
  | zero => exact Tb_Wy0 q j
  | succ j' ih =>
    have hW : Wy q j (j' + 1) = Wy q (j + 1) j' +
        Polynomial.C (q ^ (j + 1) + q ^ (j' + 1)) * Wy q j j' := by rw [← Wy_star]; ring
    rw [hW, map_add, map_C_mul, ih, ih, LaurentPolynomial.smul_eq_C_mul]
    linear_combination (-1 : F[T;T⁻¹]) * Ix_star q hq h j j'

lemma Tb_Zy (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (p : Polynomial F) :
    Tb q (Zy q p) = (T (-1) + C q * T 1) * Tb q p := by
  have hmaps : (Tb q ∘ₗ ZyL q) ∘ₗ Ωc q =
      (LinearMap.mulLeft F (T (-1) + C q * T 1) ∘ₗ Tb q) ∘ₗ Ωc q := mono_ext fun n ↦ by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [Ωc, mono_X_pow, show ZyL q (Wy q n 0) = Zy q (Wy q n 0) from rfl, Zy_Wy q hq, map_add,
      map_C_mul, map_C_mul, Tb_Wy0, Tb_Wy0, LaurentPolynomial.smul_eq_C_mul,
      LaurentPolynomial.smul_eq_C_mul, Ix_Z q hq h]
  have := congrArg (fun L ↦ L ∘ₗ Φc q) hmaps
  simp only [LinearMap.comp_assoc, Ωc_Φc, LinearMap.comp_id] at this
  exact LinearMap.congr_fun this p

/-- [formalises: v203 Lemma P224]
(i) `𝒯W_{j,j′} = I_{j,j′}` for all `j, j′`, and `𝒯` is the only linear map with `𝒯W_{J,0} =
I_{J,0}`; (ii) `𝒯(𝒵_qψ) = (1/x + qx)·𝒯ψ`.

Scope: over a field `F` with `q ≠ 0` and `1 + q^{n+1} ≠ 0` for all `n` (so that `c_J` is
defined); the Laurent polynomials in `1/x` are written as polynomials in `y = 1/x`, so `𝒯` is a
linear map `F[y] → F[x, 1/x]`. Uniqueness is stated for maps fixed on the basis `W_{J,0}`, which
(i) shows is the same as being fixed on all `W_{j,j′}`. (ii) is proved on the basis `W_{J,0}`
with `Zy_Wy` instead of the two-sided form with `u + v` of v203. -/
theorem lemmaP224 (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) :
    ((∀ j j', Tb q (Wy q j j') = Ix q j j') ∧
      ∀ L : Polynomial F →ₗ[F] F[T;T⁻¹], (∀ j j', L (Wy q j j') = Ix q j j') → L = Tb q) ∧
    ∀ p : Polynomial F, Tb q (Zy q p) = (T (-1) + C q * T 1) * Tb q p :=
  ⟨⟨Tb_Wy q hq h, fun L hL ↦ Tb_unique q L fun J ↦ hL J 0⟩, Tb_Zy q hq h⟩

/-- The weights `ψ_r` in `q`, as polynomials in `y = 1/x`: `ψ₀ = 0`, `ψ₁ = 1`,
`ψ_{r+1} = 𝒵_qψ_r − q·ψ_{r−1}`. -/
noncomputable def psiY (q : F) : ℕ → Polynomial F
  | 0 => 0
  | 1 => 1
  | r + 2 => Zy q (psiY q (r + 1)) - Polynomial.C q * psiY q r

/-- [formalises: v203 Corollary 65]
`𝒯ψ_r = D_r = x^{1−r}(1 − q^r x^{2r})/(1 − qx²)` for every `r` (Observation M80 of v202).

Scope: as Lemma P224; `ψ_r` is defined by the recurrence of v203 (in `q`, in the variable
`y = 1/x`), and `D_r` by its sum `x^{1−r}·Σ_{t<r}(qx²)ᵗ`. -/
theorem corollary65 (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0) (r : ℕ) :
    Tb q (psiY q r) = Dx q r := by
  have key : ∀ r, Tb q (psiY q r) = Dx q r ∧ Tb q (psiY q (r + 1)) = Dx q (r + 1) := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [psiY, Dx], ?_⟩
      rw [show psiY q (0 + 1) = Wy q 0 0 by simp [psiY, Wy], Tb_Wy0]
      simp [Ix, Dx, cI, Pq]
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [show r + 1 + 1 = r + 2 from rfl, psiY, map_sub, Tb_Zy q hq h, map_C_mul, ih.1, ih.2,
        Dx_rec, LaurentPolynomial.smul_eq_C_mul]
  exact (key r).1

end MockTheta.V152
