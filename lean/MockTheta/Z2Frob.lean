module

public import MockTheta.Z2Reduce
public import MockTheta.Z2Cyclic
public import MockTheta.LemmaP135
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic

/-!
# v246 Lemma P334 and Theorem 268: Frobenius factorization of `T_m`

`N_k(x; q) = Π_{j=k−1}^{0} (1, x q^j; 1, 0)` has entries `S_k, T_k; S_{k−1}, T_{k−1}`. For `q` of
order `r` the product over `m = p^a r` factors is `N_r^{p^a}`, and in characteristic `p` the
relation `N_r² = N_r + x^r` gives `T_m ≡ (1 + 4x^r)^{(p^a−1)/2} T_r`.
-/

@[expose] public section

open Finset Polynomial Matrix

noncomputable section

namespace MockTheta.Z2

section Mat

variable {F : Type*} [Field F]

/-- `Π_{j=k+n−1}^{k} (1, x q^j; 1, 0)`. -/
def zf_Mf (q x : F) (k : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) F
  | 0 => 1
  | n + 1 => !![1, x * q ^ (k + n); 1, 0] * zf_Mf q x k n

lemma zf_Mf_entries (q x : F) : ∀ n, zf_Mf q x 0 n =
    !![zf_P q x 0 1 (n + 1), zf_P q x 1 0 (n + 1); zf_P q x 0 1 n, zf_P q x 1 0 n]
  | 0 => by ext i j; fin_cases i <;> fin_cases j <;> simp [zf_Mf, zf_P]
  | n + 1 => by
    rw [zf_Mf, zf_Mf_entries q x n]
    ext i j; fin_cases i <;> fin_cases j <;> simp [zf_P, Matrix.mul_apply]

lemma zf_Mf_add (q x : F) (k n : ℕ) : ∀ l, zf_Mf q x k (n + l) = zf_Mf q x (k + n) l * zf_Mf q x k n
  | 0 => by simp [zf_Mf]
  | l + 1 => by
    rw [← add_assoc, zf_Mf, zf_Mf_add q x k n l, zf_Mf, mul_assoc, add_assoc]

lemma zf_Mf_shift {q : F} {r : ℕ} (hq : q ^ r = 1) (x : F) (t : ℕ) :
    ∀ l, zf_Mf q x (r * t) l = zf_Mf q x 0 l
  | 0 => rfl
  | l + 1 => by
    rw [zf_Mf, zf_Mf, zf_Mf_shift hq x t l, pow_add, pow_mul, hq, one_pow, one_mul, zero_add]

lemma zf_Mf_pow {q : F} {r : ℕ} (hq : q ^ r = 1) (x : F) :
    ∀ n, zf_Mf q x 0 (r * n) = zf_Mf q x 0 r ^ n
  | 0 => by simp [zf_Mf]
  | n + 1 => by
    rw [mul_add, mul_one, zf_Mf_add, zero_add, zf_Mf_shift hq, zf_Mf_pow hq x n, pow_succ']

/-- **Frobenius factorization**: in characteristic `p ≠ 2`, for `ρ` of order `r` (`r` odd),
`T_{p^a r}(x; ρ) = (1 + 4x^r)^{(p^a−1)/2} T_r(x; ρ)`. -/
lemma zf_T_frob {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {ρ : F} {r : ℕ}
    (hρ : IsPrimitiveRoot ρ r) (hr : Odd r) (a : ℕ) (x : F) :
    zf_T ρ x (p ^ a * r) = (1 + 4 * x ^ r) ^ ((p ^ a - 1) / 2) * zf_T ρ x r := by
  set M := zf_Mf ρ x 0 r with hMdef
  have hr1 : 1 ≤ r := hr.pos
  have hM := zf_Mf_entries ρ x r
  have htr := zf_S_add_T hρ hr1 x
  have hdet := zf_det_root hρ hr x
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at htr hdet
  simp only [zf_S, zf_T] at htr hdet ⊢
  -- `M² = M + x^r`
  set A := zf_P ρ x 0 1 (r' + 1 + 1)
  set B := zf_P ρ x 1 0 (r' + 1 + 1)
  set C := zf_P ρ x 0 1 (r' + 1)
  set D := zf_P ρ x 1 0 (r' + 1)
  have hM2 : M * M = M + x ^ (r' + 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [hMdef, hM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · linear_combination -hdet + A * htr
    · linear_combination B * htr
    · linear_combination C * htr
    · linear_combination -hdet + D * htr
  set E : Matrix (Fin 2) (Fin 2) F := (2 : F) • M - 1 with hE
  have hE2 : E * E = (1 + 4 * x ^ (r' + 1)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have : E * E = (4 : F) • (M * M) - (4 : F) • M + 1 := by
      simp only [hE, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one]
      module
    rw [this, hM2]
    module
  obtain ⟨s, hs⟩ : Odd (p ^ a) := (hp.out.odd_of_ne_two hp2).pow
  have hfrob : ((2 : F) • M) ^ p ^ a = 1 + E ^ p ^ a := by
    rw [show (2 : F) • M = 1 + E by rw [hE]; abel, add_pow_char_pow_of_commute p a
      (Commute.one_left E), one_pow]
  have hEp : E ^ p ^ a = ((1 + 4 * x ^ (r' + 1)) ^ s) • E := by
    rw [hs, pow_succ, pow_mul, sq, hE2, _root_.smul_pow, one_pow, smul_mul_assoc, one_mul]
  have h2 : (2 : F) ^ p ^ a = 2 := by
    have := add_pow_char_pow_of_commute (R := F) p a (Commute.one_left (1 : F))
    rw [one_pow] at this; norm_num at this ⊢; exact this
  have h20 : (2 : F) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  rw [_root_.smul_pow, h2, hEp, ← zf_Mf_pow hρ.pow_eq_one, zf_Mf_entries] at hfrob
  have e := congrFun (congrFun hfrob 0) 1
  have hM01 : M 0 1 = B := by rw [hMdef, hM]; simp
  simp [hE] at e
  rw [show (p ^ a - 1) / 2 = s by omega, mul_comm (p ^ a)]
  apply mul_left_cancel₀ h20
  linear_combination e + ((1 + 4 * x ^ (r' + 1)) ^ s * 2) * hM01

end Mat

section QPol

variable {R : Type*} [CommRing R]

/-- `c_i = ζ^{i²+i} η^{−i} [m−1−i; i]_ζ` with `η^{−1} = ζ^{(m−1)/2}`. -/
def zf_cQ (m : ℕ) (q : R) (i : ℕ) : R := q ^ (i ^ 2 + i) * q ^ ((m - 1) / 2 * i) *
  qChoose q (m - 1 - i) i

/-- `Q_m(u; ζ) = Σ_{i ≤ d} c_i uⁱ`. -/
def zf_Q (m : ℕ) (q : R) : R[X] := ∑ i ∈ range ((m - 1) / 2 + 1), C (zf_cQ m q i) * X ^ i

/-- `Q*_m(u; ζ) = Σ_{i ≤ d} c_{d−i} uⁱ`. -/
def zf_Qs (m : ℕ) (q : R) : R[X] :=
  ∑ i ∈ range ((m - 1) / 2 + 1), C (zf_cQ m q ((m - 1) / 2 - i)) * X ^ i

lemma zf_cQ_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (q : R) (i : ℕ) :
    f (zf_cQ m q i) = zf_cQ m (f q) i := by
  simp [zf_cQ, map_qChoose]

lemma zf_Q_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (q : R) :
    (zf_Q m q).map f = zf_Q m (f q) := by
  rw [zf_Q, zf_Q, Polynomial.map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, zf_cQ_map]

lemma zf_Qs_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) (q : R) :
    (zf_Qs m q).map f = zf_Qs m (f q) := by
  rw [zf_Qs, zf_Qs, Polynomial.map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, zf_cQ_map]

lemma zf_Q_coeff (m : ℕ) (q : R) (i : ℕ) :
    (zf_Q m q).coeff i = if i ≤ (m - 1) / 2 then zf_cQ m q i else 0 := by
  rw [zf_Q, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

lemma zf_Qs_reflect (m : ℕ) (q : R) : zf_Qs m q = reflect ((m - 1) / 2) (zf_Q m q) := by
  ext i
  rw [coeff_reflect, zf_Q_coeff, zf_Qs, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  by_cases hi : i ≤ (m - 1) / 2
  · rw [revAt_le hi]
    simp [show i < (m - 1) / 2 + 1 by omega]
  · have hr : revAt ((m - 1) / 2) i = i := by
      rw [← revAtFun_eq, revAtFun]; simp [hi]
    rw [hr]
    simp [hi, show ¬ i < (m - 1) / 2 + 1 by omega]

end QPol

section QField

variable {F : Type*} [Field F]

/-- `T_m(η^{−1}u; ζ) = η^{−1} u Q_m(u; ζ)` with `η^{−1} = ζ^{(m−1)/2}` (`m` odd). -/
lemma zf_T_Q {m : ℕ} (hm : Odd m) (q u : F) :
    zf_T q (q ^ ((m - 1) / 2) * u) m = q ^ ((m - 1) / 2) * u * (zf_Q m q).eval u := by
  obtain ⟨k, rfl⟩ := hm
  rw [show 2 * k + 1 = 2 * k + 1 by rfl, zf_T_sum, show (2 * k + 1 - 1) / 2 = k by omega,
    ← sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 2 * k + 1)]
  rw [sum_eq_zero (s := Ico (k + 1) (2 * k + 1)) fun i hi ↦ by
    rw [qChoose_eq_zero_of_lt (by have := (mem_Ico.1 hi).1; omega), mul_zero], add_zero,
    zf_Q, eval_finsetSum, mul_sum, show (2 * k + 1 - 1) / 2 = k by omega]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, zf_cQ, show 2 * k + 1 - 1 - i = 2 * k - i by
    omega, show (2 * k + 1 - 1) / 2 = k by omega]
  ring

lemma zf_eval_frac {L : Type*} [Field L] [Algebra F[X] L] [Algebra F L] [IsScalarTower F F[X] L]
    (P : F[X]) : (P.map (algebraMap F L)).eval (algebraMap F[X] L X) = algebraMap F[X] L P := by
  rw [eval_map, IsScalarTower.algebraMap_eq F F[X] L, Polynomial.algebraMap_eq, ← hom_eval₂,
    eval₂_C_X]

/-- **Lemma P334 (2)** over a field of characteristic `p`: for `ρ` of order `r`,
`Q_{p^a r}(u; ρ) = (1 + 4u^r)^{(p^a−1)/2} Q_r(u; ρ)`. -/
lemma zf_Q_frob {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {ρ : F} {r : ℕ}
    (hρ : IsPrimitiveRoot ρ r) (hr : Odd r) (a : ℕ) :
    zf_Q (p ^ a * r) ρ = (1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r ρ := by
  set L := FractionRing F[X]
  set g := algebraMap F[X] L
  have hinj : Function.Injective g := IsFractionRing.injective F[X] L
  set ρ' := algebraMap F L ρ with hρ'def
  have hρ' : IsPrimitiveRoot ρ' r := hρ.map_of_injective (algebraMap F L).injective
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  obtain ⟨s, hs⟩ : Odd (p ^ a) := (hp.out.odd_of_ne_two hp2).pow
  have hmodd : Odd (p ^ a * r) := ((hp.out.odd_of_ne_two hp2).pow).mul hr
  set X' := g X
  have hd : (p ^ a * r - 1) / 2 = (r - 1) / 2 + r * s := by
    rw [hs]; obtain ⟨t, rfl⟩ := hr
    rw [show (2 * s + 1) * (2 * t + 1) - 1 = 2 * (t + (2 * t + 1) * s) by ring_nf; omega]; omega
  have hρd : ρ' ^ ((p ^ a * r - 1) / 2) = ρ' ^ ((r - 1) / 2) := by
    rw [hd, pow_add, pow_mul, hρ'.pow_eq_one, one_pow, mul_one]
  have key := zf_T_frob hp2 hρ' hr a (ρ' ^ ((p ^ a * r - 1) / 2) * X')
  have hxr : (ρ' ^ ((r - 1) / 2) * X') ^ r = X' ^ r := by
    rw [mul_pow, ← pow_mul, mul_comm ((r - 1) / 2) r, pow_mul, hρ'.pow_eq_one, one_pow, one_mul]
  rw [zf_T_Q hmodd, hρd, zf_T_Q hr, hxr] at key
  have h0 : ρ' ^ ((r - 1) / 2) * X' ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hρ'.ne_zero (by have := hr.pos; omega)))
      ((map_ne_zero_iff g hinj).2 X_ne_zero)
  have key2 : (zf_Q (p ^ a * r) ρ').eval X' =
      (1 + 4 * X' ^ r) ^ ((p ^ a - 1) / 2) * (zf_Q r ρ').eval X' :=
    mul_left_cancel₀ h0 (by linear_combination key)
  rw [hρ'def, ← zf_Q_map, ← zf_Q_map, zf_eval_frac, zf_eval_frac] at key2
  apply hinj
  rw [key2, map_mul, map_pow, map_add, map_one, map_mul, map_pow, map_ofNat]

/-- The reciprocal: `Q*_{p^a r}(u; ρ) = (u^r + 4)^{(p^a−1)/2} Q*_r(u; ρ)`. -/
lemma zf_Qs_frob {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) {ρ : F} {r : ℕ}
    (hρ : IsPrimitiveRoot ρ r) (hr : Odd r) (a : ℕ) :
    zf_Qs (p ^ a * r) ρ = (X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r ρ := by
  obtain ⟨s, hs⟩ : Odd (p ^ a) := (hp.out.odd_of_ne_two hp2).pow
  have hd : (p ^ a * r - 1) / 2 = r * s + (r - 1) / 2 := by
    rw [hs]; obtain ⟨t, rfl⟩ := hr
    rw [show (2 * s + 1) * (2 * t + 1) - 1 = 2 * (t + (2 * t + 1) * s) by ring_nf; omega]; omega
  have hQdeg : ∀ n, (zf_Q n ρ).natDegree ≤ (n - 1) / 2 := fun n ↦
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hi; omega)
  have hA : ((1 : F[X]) + 4 * X ^ r).natDegree ≤ r := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le).trans (by simp)
  have hpow : ∀ k : ℕ, reflect (r * k) (((1 : F[X]) + 4 * X ^ r) ^ k) = (X ^ r + 4) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (((1 : F[X]) + 4 * X ^ r) ^ k).natDegree ≤ r * k := by
        simpa [mul_comm] using natDegree_pow_le_of_le k hA
      rw [pow_succ, mul_add, mul_one, reflect_mul _ _ hk hA, ih]
      congr 1
      rw [show (1 : F[X]) + 4 * X ^ r = C 1 * X ^ 0 + C 4 * X ^ r by simp; rfl, reflect_add,
        reflect_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le (Nat.zero_le _), revAt_le le_rfl]
      simp only [Nat.sub_self, pow_zero, mul_one, map_one, one_mul, Nat.sub_zero]
      rw [show (C 4 : F[X]) = 4 from map_ofNat C 4]
  rw [zf_Qs_reflect, zf_Q_frob hp2 hρ hr a, show (p ^ a - 1) / 2 = s by omega, hd,
    reflect_mul _ _ (by simpa [mul_comm] using natDegree_pow_le_of_le s hA) (hQdeg r), hpow,
    zf_Qs_reflect]

end QField

section Red

local notation "𝒪" => integralClosure ℤ ℂ

variable (𝔓 : Ideal 𝒪) [𝔓.IsPrime]

/-- Reduction `ℤ̄ → Frac(ℤ̄/𝔓)`. -/
def zf_psi : 𝒪 →+* FractionRing (𝒪 ⧸ 𝔓) :=
  (algebraMap (𝒪 ⧸ 𝔓) (FractionRing (𝒪 ⧸ 𝔓))).comp (Ideal.Quotient.mk 𝔓)

omit [𝔓.IsPrime] in
lemma zf_psi_eq_zero {x : 𝒪} : zf_psi 𝔓 x = 0 ↔ x ∈ 𝔓 := by
  rw [zf_psi, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

omit [𝔓.IsPrime] in
/-- Equal reductions of two polynomials over `ℤ̄`: every coefficient of the difference of their
complex images lies in `𝔓`. -/
lemma zf_red_coeff {P R : 𝒪[X]} (h : P.map (zf_psi 𝔓) = R.map (zf_psi 𝔓)) (i : ℕ) :
    zf_inP 𝔓 ((P.map (𝒪).val.toRingHom - R.map (𝒪).val.toRingHom).coeff i) := by
  have hm : (P - R).coeff i ∈ 𝔓 := by
    rw [← zf_psi_eq_zero, ← coeff_map, Polynomial.map_sub, h, sub_self, coeff_zero]
  refine ⟨?_, ?_⟩
  · rw [← Polynomial.map_sub, coeff_map]; exact ((P - R).coeff i).2
  · convert hm using 1
    apply Subtype.ext
    simp [coeff_map]

/-- An element of `ℤ̄` from an algebraic integer. -/
def zf_lift {x : ℂ} (hx : IsIntegral ℤ x) : 𝒪 := ⟨x, hx⟩

omit [𝔓.IsPrime] in
lemma zf_inP_iff {x : ℂ} (hx : IsIntegral ℤ x) : zf_inP 𝔓 x ↔ zf_lift hx ∈ 𝔓 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

lemma zf_psi_charP {p : ℕ} (hp : p.Prime) (hpP : zf_inP 𝔓 p) : CharP (FractionRing (𝒪 ⧸ 𝔓)) p := by
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (zf_psi 𝔓), zf_psi_eq_zero]
  convert hpP.2 using 1

lemma zf_psi_prim {p r : ℕ} (hp : p.Prime) (hpP : zf_inP 𝔓 p) (hr : ¬ p ∣ r) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ r) (hρi : IsIntegral ℤ ρ) :
    IsPrimitiveRoot (zf_psi 𝔓 (zf_lift hρi)) r := by
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [← map_pow, show zf_lift hρi ^ r = 1 from Subtype.ext (by simp [zf_lift, hρ.pow_eq_one]),
      map_one]
  · have h1 : zf_psi 𝔓 (1 - zf_lift hρi ^ l) = 0 := by rw [map_sub, map_pow, hl, map_one, sub_self]
    rw [zf_psi_eq_zero] at h1
    exact zf_C2 hp hpP hr hρ ⟨_, h1⟩

/-- **Lemma P334 (2)**, coefficient form. -/
theorem zf_P334_2 {p a r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : ¬ p ∣ r) (hrodd : Odd r)
    {ζ ζr ζp : ℂ} (hζr : IsPrimitiveRoot ζr r) (hζp : ζp ^ p ^ a = 1) (hζ : ζ = ζr * ζp)
    (hpP : zf_inP 𝔓 p) (i : ℕ) :
    zf_inP 𝔓 ((zf_Q (p ^ a * r) ζ - (1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r ζr).coeff i) ∧
    zf_inP 𝔓 ((zf_Qs (p ^ a * r) ζ - (X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r ζr).coeff i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hri : IsIntegral ℤ ζr := zf_root_int hrodd.pos hζr.pow_eq_one
  have hpi : IsIntegral ℤ ζp := zf_root_int (pow_pos hp.pos a) hζp
  have hzi : IsIntegral ℤ ζ := hζ ▸ hri.mul hpi
  have : CharP (FractionRing (𝒪 ⧸ 𝔓)) p := zf_psi_charP 𝔓 hp hpP
  set ψ := zf_psi 𝔓
  have hprim := zf_psi_prim 𝔓 hp hpP hr hζr hri
  have hcong : ψ (zf_lift hzi) = ψ (zf_lift hri) := by
    rw [← sub_eq_zero, ← map_sub, zf_psi_eq_zero]
    have : zf_inP 𝔓 (ζ - ζr) := by
      rw [show ζ - ζr = -ζr * (1 - ζp) by rw [hζ]; ring]
      exact zf_inP_mul_left hri.neg (zf_C1 hp hpP a hζp)
    exact this.2
  have hv : ∀ (n : ℕ) (q : 𝒪), (zf_Q n q).map (𝒪).val.toRingHom = zf_Q n (q : ℂ) := fun n q ↦ by
    rw [zf_Q_map]; rfl
  have hvs : ∀ (n : ℕ) (q : 𝒪), (zf_Qs n q).map (𝒪).val.toRingHom = zf_Qs n (q : ℂ) :=
    fun n q ↦ by rw [zf_Qs_map]; rfl
  constructor
  · have e := zf_red_coeff 𝔓 (P := zf_Q (p ^ a * r) (zf_lift hzi))
      (R := (1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r (zf_lift hri)) (by
        rw [zf_Q_map, hcong, zf_Q_frob hp2 hprim hrodd a, Polynomial.map_mul, zf_Q_map]
        simp) i
    have hR : ((1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r (zf_lift hri)).map (𝒪).val.toRingHom
        = (1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r ζr := by
      rw [Polynomial.map_mul, hv]; congr 1; simp
    rw [hv, hR] at e
    exact e
  · have e := zf_red_coeff 𝔓 (P := zf_Qs (p ^ a * r) (zf_lift hzi))
      (R := (X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r (zf_lift hri)) (by
        rw [zf_Qs_map, hcong, zf_Qs_frob hp2 hprim hrodd a, Polynomial.map_mul, zf_Qs_map]
        simp) i
    have hR : ((X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r (zf_lift hri)).map (𝒪).val.toRingHom
        = (X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r ζr := by
      rw [Polynomial.map_mul, hvs]; congr 1; simp
    rw [hvs, hR] at e
    exact e

end Red

section RealSub

lemma zf_qChoose_natDegree : ∀ n k : ℕ, (qChoose (X : ℤ[X]) n k).natDegree ≤ k * (n - k)
  | _, 0 => by simp [qChoose_zero]
  | 0, k + 1 => by simp [qChoose]
  | n + 1, k + 1 => by
    rw [qChoose_succ_succ]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (zf_qChoose_natDegree n k).trans (by
        rw [show n + 1 - (k + 1) = n - k by omega]; exact Nat.mul_le_mul_right _ (by omega))
    · rcases lt_or_ge n (k + 1) with h | h
      · rw [qChoose_eq_zero_of_lt h, mul_zero, natDegree_zero]; exact Nat.zero_le _
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        have := zf_qChoose_natDegree n (k + 1)
        have e : (k + 1) * (n + 1 - (k + 1)) = (k + 1) + (k + 1) * (n - (k + 1)) := by
          rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega]; ring
        omega

lemma zf_qChoose_eval (q : ℂ) (n k : ℕ) :
    eval₂ (Int.castRingHom ℂ) q (qChoose (X : ℤ[X]) n k) = qChoose q n k := by
  rw [← coe_eval₂RingHom, map_qChoose, coe_eval₂RingHom, eval₂_X]

/-- The Gaussian binomial is palindromic. -/
lemma zf_qChoose_reflect {n k : ℕ} (hk : k ≤ n) :
    reflect (k * (n - k)) (qChoose (X : ℤ[X]) n k) = qChoose X n k := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int _)
  rw [← reflect_map]
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := {0}ᶜ) (fun q hq ↦ ?_) (Set.finite_singleton 0).infinite_compl
  have hq : q ≠ 0 := hq
  have : Invertible q⁻¹ := invertibleOfNonzero (inv_ne_zero hq)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) q⁻¹ (k * (n - k))
    ((qChoose (X : ℤ[X]) n k).map (Int.castRingHom ℂ))
    (by rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
        exact zf_qChoose_natDegree n k)
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, eval_map, zf_qChoose_eval, inv_pow] at h
  change eval q _ = eval q _
  rw [eval_map, zf_qChoose_eval, ← MockTheta.RS.qChoose_inv hq n k hk, ← h]
  field_simp

/-- A palindromic polynomial of degree `≤ 2D` takes the value `η^D y` with `y ∈ ℤ[η + η⁻¹]`. -/
lemma zf_pal (P : ℤ[X]) (D : ℕ) (hdeg : P.natDegree ≤ 2 * D)
    (hsym : ∀ j ≤ 2 * D, P.coeff j = P.coeff (2 * D - j)) {η : ℂ} (hη : η ≠ 0) :
    ∃ y ∈ Algebra.adjoin ℤ {η + η⁻¹}, aeval η P = η ^ D * y := by
  set A := Algebra.adjoin ℤ {η + η⁻¹}
  have hdk : ∀ k : ℕ, η ^ k + η⁻¹ ^ k ∈ A := fun k ↦ by
    rw [← dickson_one_one_eval_add_inv η η⁻¹ (mul_inv_cancel₀ hη) k,
      show dickson 1 (1 : ℂ) k = (dickson 1 (1 : ℤ) k).map (Int.castRingHom ℂ) by
        rw [map_dickson, map_one], eval_map]
    change _ ∈ Algebra.adjoin ℤ {η + η⁻¹}
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨dickson 1 (1 : ℤ) k, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def,
      algebraMap_int_eq]⟩
  refine ⟨(P.coeff D : ℂ) + ∑ j ∈ range D, (P.coeff j : ℂ) * (η ^ (D - j) + η⁻¹ ^ (D - j)),
    A.add_mem (A.intCast_mem _)
      (A.sum_mem fun j _ ↦ A.mul_mem (A.intCast_mem _) (hdk _)), ?_⟩
  rw [aeval_eq_sum_range' (n := 2 * D + 1) (by omega)]
  rw [show 2 * D + 1 = D + (D + 1) by omega, sum_range_add, sum_range_succ', add_zero]
  have hrefl : ∑ k ∈ range D, P.coeff (D + (k + 1)) • η ^ (D + (k + 1)) =
      ∑ j ∈ range D, P.coeff j • η ^ (2 * D - j) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    rw [show D + (D - 1 - j + 1) = 2 * D - j by omega, hsym j (by omega)]
  rw [hrefl, mul_add, mul_sum]
  have hterm : ∀ j ∈ range D, η ^ D * ((P.coeff j : ℂ) * (η ^ (D - j) + η⁻¹ ^ (D - j))) =
      P.coeff j • η ^ j + P.coeff j • η ^ (2 * D - j) := fun j hj ↦ by
    have hj := mem_range.1 hj
    have e1 : η ^ D = η ^ j * η ^ (D - j) := by rw [← pow_add]; congr 1; omega
    have e2 : η ^ (2 * D - j) = η ^ D * η ^ (D - j) := by rw [← pow_add]; congr 1; omega
    rw [zsmul_eq_mul, zsmul_eq_mul, e2, e1, inv_pow]
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, zsmul_eq_mul]
  ring

lemma zf_dk_mem {ζ : ℂ} (hζ : ζ ≠ 0) (k : ℕ) :
    ζ ^ k + ζ⁻¹ ^ k ∈ Algebra.adjoin ℤ {ζ + ζ⁻¹} := by
  rw [← dickson_one_one_eval_add_inv ζ ζ⁻¹ (mul_inv_cancel₀ hζ) k,
    show dickson 1 (1 : ℂ) k = (dickson 1 (1 : ℤ) k).map (Int.castRingHom ℂ) by
      rw [map_dickson, map_one], eval_map, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨dickson 1 (1 : ℤ) k, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def,
    algebraMap_int_eq]⟩

/-- `c_i ∈ ℤ[ζ + ζ⁻¹]` (Lemma P334 (1)). -/
lemma zf_cQ_realsub {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {i : ℕ}
    (hi : i ≤ (m - 1) / 2) : zf_cQ m ζ i ∈ Algebra.adjoin ℤ {ζ + ζ⁻¹} := by
  obtain ⟨d, rfl⟩ := hodd
  have hd : (2 * d + 1 - 1) / 2 = d := by omega
  rw [hd] at hi
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  set η := ζ ^ (d + 1) with hηdef
  have hη0 : η ≠ 0 := pow_ne_zero _ h0
  have hη2 : η ^ 2 = ζ := by
    rw [← pow_mul, show (d + 1) * 2 = (2 * d + 1) + 1 by ring, pow_succ, hζ.pow_eq_one, one_mul]
  set n := 2 * d - i
  set N := i * (n - i)
  set G := qChoose (X : ℤ[X]) n i
  have hG : reflect N G = G := zf_qChoose_reflect (n := n) (k := i) (by omega)
  have hGd : G.natDegree ≤ N := zf_qChoose_natDegree n i
  obtain ⟨y, hy, hHy⟩ := zf_pal (expand ℤ 2 G) N
    (by rw [natDegree_expand, mul_comm]; exact Nat.mul_le_mul_left 2 hGd)
    (fun j hj ↦ by
      rw [coeff_expand two_pos, coeff_expand two_pos]
      by_cases h2 : 2 ∣ j
      · simp only [h2, show 2 ∣ 2 * N - j by omega, ite_true]
        conv_lhs => rw [← hG, coeff_reflect, revAt_le (by omega)]
        congr 1; omega
      · simp only [h2, show ¬ 2 ∣ 2 * N - j by omega, ite_false])
    hη0
  have hHe : aeval η (expand ℤ 2 G) = qChoose ζ n i := by
    rw [expand_aeval, hη2, aeval_def, algebraMap_int_eq, zf_qChoose_eval]
  have hc : zf_cQ (2 * d + 1) ζ i = y := by
    rw [zf_cQ, hd, show 2 * d + 1 - 1 - i = n by omega, ← hHe, hHy, ← hη2, ← pow_mul, ← pow_mul,
      ← pow_mul]
    have he : η ^ (2 * (i ^ 2 + i)) * η ^ (2 * (d * i)) * η ^ N = 1 := by
      rw [← pow_add, ← pow_add, show 2 * (i ^ 2 + i) + 2 * (d * i) + N = (2 * d + 1) * (2 * i) by
        simp only [N, n]; zify [show i ≤ 2 * d - i by omega, show i ≤ 2 * d by omega]; ring,
        hηdef, ← pow_mul, show (d + 1) * ((2 * d + 1) * (2 * i)) = (2 * d + 1) * ((d + 1) * (2 * i))
          by ring, pow_mul, hζ.pow_eq_one, one_pow]
    linear_combination y * he
  rw [hc]
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) hy
  have := zf_dk_mem h0 (d + 1)
  rwa [inv_pow] at this

end RealSub

section P334one

variable {m : ℕ} {ζ : ℂ}

lemma zf_cQ_real (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) {i : ℕ} (hi : i ≤ (m - 1) / 2) :
    starRingEnd ℂ (zf_cQ m ζ i) = zf_cQ m ζ i := by
  have hm := hodd.pos
  have h0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hc : starRingEnd ℂ ζ = ζ⁻¹ := (Complex.inv_eq_conj (hζ.norm'_eq_one hm.ne')).symm
  obtain ⟨d, rfl⟩ := hodd
  have hd : (2 * d + 1 - 1) / 2 = d := by omega
  rw [hd] at hi
  rw [zf_cQ, hd, map_mul, map_mul, map_pow, map_pow, map_qChoose, hc, show 2 * d + 1 - 1 - i =
    2 * d - i by omega]
  have hinv := MockTheta.RS.qChoose_inv h0 (2 * d - i) i (by omega)
  have key : ζ ^ (2 * (i ^ 2 + i) + 2 * (d * i) + i * (2 * d - i - i)) = 1 := by
    rw [show 2 * (i ^ 2 + i) + 2 * (d * i) + i * (2 * d - i - i) = (2 * d + 1) * (2 * i) by
      zify [show i ≤ 2 * d - i by omega, show i ≤ 2 * d by omega]; ring, pow_mul,
      hζ.pow_eq_one, one_pow]
  rw [← hinv, inv_pow, inv_pow]
  rw [pow_add, pow_add, pow_mul, pow_mul] at key
  have key' : ζ ^ (i ^ 2 + i) * ζ ^ (d * i) * ζ ^ (i * (2 * d - i - i)) *
      (ζ ^ (i ^ 2 + i) * ζ ^ (d * i)) = 1 := by rw [← key]; ring
  rw [← mul_inv, ← eq_inv_of_mul_eq_one_left key']
  ring

lemma zf_cQ_mem (m : ℕ) (ζ : ℂ) (i : ℕ) : zf_cQ m ζ i ∈ Algebra.adjoin ℤ {ζ} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨zf_cQ m (X : ℤ[X]) i, ?_⟩
  rw [zf_cQ_map]; simp

lemma zf_cQ_zero (m : ℕ) (ζ : ℂ) : zf_cQ m ζ 0 = 1 := by simp [zf_cQ]

lemma zf_cQ_top (hζ : ζ ^ m = 1) (hodd : Odd m) : zf_cQ m ζ ((m - 1) / 2) = 1 := by
  obtain ⟨d, rfl⟩ := hodd
  rw [zf_cQ, show (2 * d + 1 - 1) / 2 = d by omega, show 2 * d + 1 - 1 - d = d by omega,
    qChoose_self, mul_one, ← pow_add, show d ^ 2 + d + d * d = d * (2 * d + 1) by ring, pow_mul',
    hζ, one_pow]

lemma zf_Q_eval_conj (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (u : ℂ) :
    (zf_Q m ζ).eval (starRingEnd ℂ u) = starRingEnd ℂ ((zf_Q m ζ).eval u) := by
  simp only [zf_Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul, map_pow]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [zf_cQ_real hζ hodd (by have := mem_range.1 hi; omega)]

lemma zf_Qs_eval (m : ℕ) (ζ : ℂ) {u : ℂ} (hu : u ≠ 0) :
    (zf_Qs m ζ).eval u = u ^ ((m - 1) / 2) * (zf_Q m ζ).eval u⁻¹ := by
  simp only [zf_Qs, zf_Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  rw [show (m - 1) / 2 + 1 - 1 - i = (m - 1) / 2 - i by omega, inv_pow,
    show (m - 1) / 2 - ((m - 1) / 2 - i) = i by omega]
  have : u ^ ((m - 1) / 2) = u ^ ((m - 1) / 2 - i) * u ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [this]; field_simp

/-- **Lemma P334 (1)**. -/
theorem zf_P334_1 (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) :
    (∀ i ≤ (m - 1) / 2, starRingEnd ℂ (zf_cQ m ζ i) = zf_cQ m ζ i ∧
      zf_cQ m ζ i ∈ Algebra.adjoin ℤ {ζ}) ∧
    zf_cQ m ζ 0 = 1 ∧ zf_cQ m ζ ((m - 1) / 2) = 1 ∧
    ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → zf_Wc m ζ z y 0 = 0 →
      (zf_Q m ζ).eval (ζ ^ ((m + 1) / 2) / z) = 0 ∧
      (zf_Qs m ζ).eval (ζ ^ ((m + 1) / 2) / z) = 0 := by
  have hm := hodd.pos
  have h0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  refine ⟨fun i hi ↦ ⟨zf_cQ_real hζ hodd hi, zf_cQ_mem m ζ i⟩, zf_cQ_zero m ζ,
    zf_cQ_top hζ.pow_eq_one hodd, fun {z w y} hz hw hy hW ↦ ?_⟩
  have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz; exact zero_ne_one hz
  have hw2 : 1 + 2 * w ≠ 0 := by
    intro e
    have : w = -1 / 2 := by linear_combination e / 2
    rw [this] at hw
    have := congrArg norm hw
    rw [norm_inv, norm_pow, hz, one_pow, inv_one] at this
    norm_num at this
  have hT := ((zf_thm245_c hζ hodd hw hz0 hy hw2).1.1 hW).1
  set u := ζ ^ ((m + 1) / 2) / z with hu
  have hu0 : u ≠ 0 := div_ne_zero (pow_ne_zero _ h0) hz0
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, hz, div_one]
  have hx : ζ ^ ((m - 1) / 2) * u = z⁻¹ := by
    rw [hu, ← mul_div_assoc, ← pow_add, show (m - 1) / 2 + (m + 1) / 2 = m by
      obtain ⟨d, rfl⟩ := hodd; omega, hζ.pow_eq_one, one_div]
  have hQ : (zf_Q m ζ).eval u = 0 := by
    have := zf_T_Q hodd ζ u
    rw [hx, hT] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero hz0)
  refine ⟨hQ, ?_⟩
  rw [zf_Qs_eval m ζ hu0, show u⁻¹ = starRingEnd ℂ u from Complex.inv_eq_conj hun,
    zf_Q_eval_conj hζ hodd, hQ,
    map_zero, mul_zero]

end P334one


section Thm268one

/-- The Schur recursion stays in any subring containing its data. -/
lemma zf_P_mem (A : Subalgebra ℤ ℂ) {q x a b : ℂ} (hq : q ∈ A) (hx : x ∈ A) (ha : a ∈ A)
    (hb : b ∈ A) : ∀ n, zf_P q x a b n ∈ A ∧ zf_P q x a b (n + 1) ∈ A
  | 0 => ⟨ha, hb⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := zf_P_mem A hq hx ha hb n
    refine ⟨h2, ?_⟩
    rw [zf_P]
    exact A.add_mem h2 (A.mul_mem (A.mul_mem hx (A.pow_mem hq _)) h1)

lemma zf_S_mem {ζ x : ℂ} (hx : x ∈ Algebra.adjoin ℤ {ζ}) (k : ℕ) :
    zf_S ζ x k ∈ Algebra.adjoin ℤ {ζ} :=
  (zf_P_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) hx (Subalgebra.zero_mem _)
    (Subalgebra.one_mem _) (k + 1)).1

/-- If `ℓ ∤ m` is prime and `c` is divisible by `ℓ` exactly once, then `c` has no square root in
`ℤ[ζ_m]`: `ℓ` is unramified there. -/
lemma zf_no_sqrt {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : ¬ ℓ ∣ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hm0 : 0 < m) {c : ℤ} (hc : (ℓ : ℤ) ∣ c) (hc2 : ¬ (ℓ : ℤ) ^ 2 ∣ c) {s : ℂ}
    (hs : s ∈ Algebra.adjoin ℤ {ζ}) (h : s ^ 2 = c) : False := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
  obtain ⟨f, rfl⟩ := hs
  change aeval ζ f ^ 2 = c at h
  have hζi := hζ.isIntegral hm0
  have hΦ : aeval ζ (cyclotomic m ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly hζ hm0]; exact minpoly.aeval ℤ ζ
  have hdiv : cyclotomic m ℤ ∣ f ^ 2 - C c := by
    rw [cyclotomic_eq_minpoly hζ hm0]
    exact minpoly.isIntegrallyClosed_dvd hζi (by simp [h])
  set φ := Int.castRingHom (ZMod ℓ)
  have hd := Polynomial.map_dvd φ hdiv
  have hc0 : φ c = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ).2 hc
  rw [map_cyclotomic, Polynomial.map_sub, Polynomial.map_pow, map_C, hc0, map_zero,
    sub_zero] at hd
  have : NeZero ((m : ℕ) : ZMod ℓ) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm⟩
  obtain ⟨hbar, hh⟩ := ((squarefree_cyclotomic m (ZMod ℓ)).dvd_pow_iff_dvd two_ne_zero).1 hd
  obtain ⟨h', rfl⟩ := map_surjective φ (ZMod.ringHom_surjective φ) hbar
  have h0 : (f - cyclotomic m ℤ * h').map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_cyclotomic, hh, sub_self]
  obtain ⟨g, hg⟩ : C (ℓ : ℤ) ∣ f - cyclotomic m ℤ * h' := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrArg (fun P : (ZMod ℓ)[X] ↦ P.coeff i) h0
    simp only [Polynomial.coeff_map, coeff_zero] at this
    exact this
  have hf : aeval ζ f = ℓ * aeval ζ g := by
    have := congrArg (aeval ζ) hg
    rw [map_sub, map_mul, hΦ, zero_mul, sub_zero, map_mul, aeval_C] at this
    rw [this]; simp
  have hgi : IsIntegral ℤ (aeval ζ g) := by
    have hmem : aeval ζ g ∈ Algebra.adjoin ℤ {ζ} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨g, rfl⟩
    exact adjoin_le_integralClosure hζi hmem
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hsq : (aeval ζ g) ^ 2 = algebraMap ℚ ℂ ((c : ℚ) / ℓ ^ 2) := by
    rw [hf, mul_pow] at h
    rw [map_div₀, map_pow, map_intCast, map_natCast, ← h]
    field_simp
  have hint : IsIntegral ℤ ((c : ℚ) / ℓ ^ 2) := by
    rw [← isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ)
      (algebraMap ℚ ℂ).injective]
    change IsIntegral ℤ (algebraMap ℚ ℂ _)
    rw [← hsq]; exact hgi.pow 2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  apply hc2
  refine ⟨y, ?_⟩
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have : (c : ℚ) = ℓ ^ 2 * y := by
    rw [show (y : ℚ) = algebraMap ℤ ℚ y from rfl, hy]; field_simp
  exact_mod_cast this

lemma zf_sq_of_T {ζ x : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m)
    (hT : zf_T ζ x m = 0) : (2 * zf_S ζ x m - 1) ^ 2 = 1 + 4 * x ^ m := by
  have h1 := zf_S_add_T hζ hodd.pos x
  have h2 := zf_det_root hζ hodd x
  rw [hT, mul_zero, sub_zero] at h2
  linear_combination (-4) * h2 + (4 * zf_S ζ x m) * h1

lemma zf_pm_root_mem {ζ : ℂ} (e : ℤ) (j : ℕ) :
    (e : ℂ) * ζ ^ j ∈ Algebra.adjoin ℤ {ζ} :=
  Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ e)
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) j)

/-- **Theorem 268 (1)**, the nonvanishing statements for `T_m`. -/
theorem zf_thm268_1T {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (j : ℕ) :
    (¬ 5 ∣ m → zf_T ζ (ζ ^ j) m ≠ 0) ∧ (¬ 3 ∣ m → zf_T ζ (-ζ ^ j) m ≠ 0) := by
  have hm0 := hodd.pos
  have hpow : (ζ ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨fun h5 hT ↦ ?_, fun h3 hT ↦ ?_⟩
  · have hsq := zf_sq_of_T hζ hodd hT
    rw [hpow] at hsq
    have hx : ζ ^ j ∈ Algebra.adjoin ℤ {ζ} := by simpa using zf_pm_root_mem (ζ := ζ) 1 j
    refine zf_no_sqrt Nat.prime_five h5 hζ hm0 (c := 5) dvd_rfl (by decide)
      (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ 2)
        (zf_S_mem hx m)) (Subalgebra.one_mem _)) ?_
    push_cast; rw [hsq]; norm_num
  · have hsq := zf_sq_of_T hζ hodd hT
    rw [hodd.neg_pow, hpow] at hsq
    have hx : -ζ ^ j ∈ Algebra.adjoin ℤ {ζ} := by simpa using zf_pm_root_mem (ζ := ζ) (-1) j
    refine zf_no_sqrt Nat.prime_three h3 hζ hm0 (c := -3) (by decide) (by decide)
      (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ 2)
        (zf_S_mem hx m)) (Subalgebra.one_mem _)) ?_
    push_cast; rw [hsq]; norm_num

/-- **Theorem 268 (1)**: for `5 ∤ m`, `T_m(ζ^j; ζ) ≠ 0` and `W_0 = A(h/m; z) ≠ 0` at every
`m`-th root of unity `z`; for `3 ∤ m`, `T_m(−ζ^j; ζ) ≠ 0` and `Q_m(−1; ζ) ≠ 0`. -/
theorem zf_thm268_1 {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) :
    (¬ 5 ∣ m → (∀ j : ℕ, zf_T ζ (ζ ^ j) m ≠ 0) ∧
      ∀ {z w y : ℂ}, z ^ m = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → zf_Wc m ζ z y 0 ≠ 0) ∧
    (¬ 3 ∣ m → (∀ j : ℕ, zf_T ζ (-ζ ^ j) m ≠ 0) ∧ (zf_Q m ζ).eval (-1) ≠ 0) := by
  have hm0 := hodd.pos
  refine ⟨fun h5 ↦ ⟨fun j ↦ (zf_thm268_1T hζ hodd j).1 h5, fun {z w y} hz hw hy hW ↦ ?_⟩,
    fun h3 ↦ ⟨fun j ↦ (zf_thm268_1T hζ hodd j).2 h3, fun hQ ↦ ?_⟩⟩
  · have hz0 : z ≠ 0 := fun e ↦ by rw [e, zero_pow hm0.ne'] at hz; exact zero_ne_one hz
    rw [hz, inv_one] at hw
    have hw2 : 1 + 2 * w ≠ 0 := fun e ↦ by
      have : w = -1 / 2 := by linear_combination e / 2
      rw [this] at hw; norm_num at hw
    have hz' : (z⁻¹) ^ m = 1 := by rw [inv_pow, hz, inv_one]
    have : NeZero m := ⟨hm0.ne'⟩
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hz'
    have hT := ((zf_thm245_c hζ hodd (by rw [hz, inv_one]; exact hw) hz0 hy hw2).1.1 hW).1
    rw [← hj] at hT
    exact (zf_thm268_1T hζ hodd j).1 h5 hT
  · have := zf_T_Q hodd ζ (-1)
    rw [hQ, mul_zero, mul_neg_one] at this
    exact (zf_thm268_1T hζ hodd ((m - 1) / 2)).2 h3 this

end Thm268one


section Thm268gen

section CRing

variable {R : Type*} [CommRing R]

lemma zf_Qs_coeff (m : ℕ) (q : R) (i : ℕ) :
    (zf_Qs m q).coeff i = if i ≤ (m - 1) / 2 then zf_cQ m q ((m - 1) / 2 - i) else 0 := by
  rw [zf_Qs, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp

lemma zf_cQ_top_ring {m : ℕ} {q : R} (hq : q ^ m = 1) (hodd : Odd m) :
    zf_cQ m q ((m - 1) / 2) = 1 := by
  obtain ⟨d, rfl⟩ := hodd
  rw [zf_cQ, show (2 * d + 1 - 1) / 2 = d by omega, show 2 * d + 1 - 1 - d = d by omega,
    qChoose_self, mul_one, ← pow_add, show d ^ 2 + d + d * d = d * (2 * d + 1) by ring, pow_mul',
    hq, one_pow]

lemma zf_Q_natDegree_le (m : ℕ) (q : R) : (zf_Q m q).natDegree ≤ (m - 1) / 2 :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ by
    rw [zf_Q_coeff]; simp [show ¬ N ≤ (m - 1) / 2 by omega]

lemma zf_Qs_natDegree_le (m : ℕ) (q : R) : (zf_Qs m q).natDegree ≤ (m - 1) / 2 :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ by
    rw [zf_Qs_coeff]; simp [show ¬ N ≤ (m - 1) / 2 by omega]

lemma zf_Q_monic {m : ℕ} {q : R} (hq : q ^ m = 1) (hodd : Odd m) : (zf_Q m q).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (zf_Q_natDegree_le m q) (by
    rw [zf_Q_coeff, ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h), zf_cQ_top_ring hq hodd])

lemma zf_Qs_monic (m : ℕ) (q : R) : (zf_Qs m q).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (zf_Qs_natDegree_le m q) (by
    simp [zf_Qs_coeff, zf_cQ])

lemma zf_Q_eval_zero (m : ℕ) (q : R) : (zf_Q m q).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, zf_Q_coeff]; simp [zf_cQ]

end CRing

section Fld

variable {K : Type*} [Field K]

lemma zf_Qs_eval_field (m : ℕ) (ζ : K) {u : K} (hu : u ≠ 0) :
    (zf_Qs m ζ).eval u = u ^ ((m - 1) / 2) * (zf_Q m ζ).eval u⁻¹ := by
  simp only [zf_Qs, zf_Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  rw [show (m - 1) / 2 + 1 - 1 - i = (m - 1) / 2 - i by omega, inv_pow,
    show (m - 1) / 2 - ((m - 1) / 2 - i) = i by omega]
  have : u ^ ((m - 1) / 2) = u ^ ((m - 1) / 2 - i) * u ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [this]; field_simp

/-- Reciprocity: `gcd(Q, u^r + 4) = 1` gives `gcd(Q*, 1 + 4u^r) = 1`. -/
lemma zf_recip_coprime1 {m r : ℕ} (hr : 0 < r) (ζ : K)
    (h : IsCoprime (zf_Q m ζ) (X ^ r + 4)) : IsCoprime (zf_Qs m ζ) (1 + 4 * X ^ r) := by
  set L := AlgebraicClosure K
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) L] at h ⊢
  intro β
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [map_add, map_one, map_mul, map_pow, aeval_X, map_ofNat] at h2
  have hβ : β ≠ 0 := by rintro rfl; rw [zero_pow hr.ne', mul_zero, add_zero] at h2; simp at h2
  rw [aeval_def, eval₂_eq_eval_map, zf_Qs_map, zf_Qs_eval_field _ _ hβ] at h1
  have hQ : (zf_Q m (algebraMap K L ζ)).eval β⁻¹ = 0 :=
    (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hβ)
  rcases h β⁻¹ with h3 | h3
  · apply h3; rw [aeval_def, eval₂_eq_eval_map, zf_Q_map, hQ]
  · apply h3
    simp only [map_add, map_pow, aeval_X, map_ofNat, inv_pow]
    have : (β ^ r)⁻¹ + 4 = (β ^ r)⁻¹ * (1 + 4 * β ^ r) := by field_simp
    rw [this, h2, mul_zero]

/-- Reciprocity: `gcd(Q, 1 + 4u^r) = 1` gives `gcd(Q*, u^r + 4) = 1` (characteristic `≠ 2`). -/
lemma zf_recip_coprime2 {m r : ℕ} (hr : 0 < r) (h2K : (2 : K) ≠ 0) (ζ : K)
    (h : IsCoprime (zf_Q m ζ) (1 + 4 * X ^ r)) : IsCoprime (zf_Qs m ζ) (X ^ r + 4) := by
  set L := AlgebraicClosure K
  have h2L : (2 : L) ≠ 0 := by
    rw [show (2 : L) = algebraMap K L 2 from (map_ofNat _ 2).symm]
    exact (_root_.map_ne_zero _).2 h2K
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) L] at h ⊢
  intro β
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [map_add, map_pow, aeval_X, map_ofNat] at h2
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne', zero_add] at h2
    exact h2L (mul_self_eq_zero.1 (by linear_combination h2))
  rw [aeval_def, eval₂_eq_eval_map, zf_Qs_map, zf_Qs_eval_field _ _ hβ] at h1
  have hQ : (zf_Q m (algebraMap K L ζ)).eval β⁻¹ = 0 :=
    (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hβ)
  rcases h β⁻¹ with h3 | h3
  · apply h3; rw [aeval_def, eval₂_eq_eval_map, zf_Q_map, hQ]
  · apply h3
    simp only [map_add, map_one, map_mul, map_pow, aeval_X, map_ofNat, inv_pow]
    have : 1 + 4 * (β ^ r)⁻¹ = (β ^ r)⁻¹ * (β ^ r + 4) := by field_simp
    rw [this, h2, mul_zero]

/-- `gcd(a^s A, b^s B)` divides `gcd(A, B)` when `a ⟂ b`, `a ⟂ B`, `b ⟂ A`. -/
lemma zf_dvd_cancel {a b A B D : K[X]} (s : ℕ) (hab : IsCoprime a b) (haB : IsCoprime a B)
    (hbA : IsCoprime b A) (h1 : D ∣ a ^ s * A) (h2 : D ∣ b ^ s * B) : D ∣ A ∧ D ∣ B := by
  have hDa : IsCoprime a D := (hab.pow_right.mul_right haB).of_isCoprime_of_dvd_right h2
  have hDb : IsCoprime b D := (hab.symm.pow_right.mul_right hbA).of_isCoprime_of_dvd_right h1
  exact ⟨(hDa.symm.pow_right (n := s)).dvd_of_dvd_mul_left h1,
    (hDb.symm.pow_right (n := s)).dvd_of_dvd_mul_left h2⟩

/-- `1 + 4u^r` and `u^r + 4` are coprime when `15 ≠ 0`. -/
lemma zf_ab_coprime (r : ℕ) (h15 : (15 : K) ≠ 0) :
    IsCoprime (1 + 4 * X ^ r : K[X]) (X ^ r + 4) := by
  refine ⟨C (-15⁻¹), C (4 * 15⁻¹), ?_⟩
  have : C (15 : K)⁻¹ * 15 = 1 := by
    rw [← map_ofNat C 15, ← C_mul, inv_mul_cancel₀ h15, C_1]
  have e4 : (C (4 : K)) = 4 := map_ofNat C 4
  rw [C_mul, e4, C_neg]
  linear_combination this

end Fld

section Lift

local notation "𝒪" => integralClosure ℤ ℂ

/-- A root of a monic polynomial over `ℤ̄` is an algebraic integer. -/
lemma zf_int_of_root {P : 𝒪[X]} (hP : P.Monic) {α : ℂ}
    (h : (P.map (𝒪).val.toRingHom).eval α = 0) : IsIntegral ℤ α :=
  isIntegral_trans (A := 𝒪) α ⟨P, hP, by rw [eval_map] at h; exact h⟩

/-- A monic divisor over `ℂ` lifts to `ℤ̄`. -/
lemma zf_dvd_lift {E P : 𝒪[X]} (hE : E.Monic)
    (h : E.map (𝒪).val.toRingHom ∣ P.map (𝒪).val.toRingHom) : E ∣ P := by
  rw [← modByMonic_eq_zero_iff_dvd hE]
  apply Polynomial.map_injective (𝒪).val.toRingHom Subtype.val_injective
  rw [map_modByMonic _ hE, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hE.map _)]
  exact h

lemma zf_eval_val (P : 𝒪[X]) (x : 𝒪) :
    (P.map (𝒪).val.toRingHom).eval (x : ℂ) = ((P.eval x : 𝒪) : ℂ) := by
  rw [eval_map, show (x : ℂ) = (𝒪).val.toRingHom x from rfl, eval₂_hom]; rfl

variable (𝔓 : Ideal 𝒪) [𝔓.IsPrime]

/-- Coprime reductions give coprimality over `ℂ`. -/
lemma zf_lift_coprime {G H : 𝒪[X]} (hG : G.Monic)
    (h : IsCoprime (G.map (zf_psi 𝔓)) (H.map (zf_psi 𝔓))) :
    IsCoprime (G.map (𝒪).val.toRingHom) (H.map (𝒪).val.toRingHom) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro α
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [coe_aeval_eq_eval] at h1 h2
  have hα := zf_int_of_root hG h1
  set x : 𝒪 := ⟨α, hα⟩
  have e1 : G.eval x = 0 := Subtype.val_injective (by rw [← zf_eval_val]; exact h1)
  have e2 : H.eval x = 0 := Subtype.val_injective (by rw [← zf_eval_val]; exact h2)
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (eval (zf_psi 𝔓 x)) huv
  rw [eval_add, eval_mul, eval_mul, eval_map, eval_map, eval₂_hom, eval₂_hom, e1, e2,
    map_zero, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

end Lift

section KCore

variable {K : Type*} [Field K]

open Classical in
/-- The degree count of Theorem 268 (4) in `k[u]`. -/
lemma zf_k_core {a b A B F G Gs : K[X]} (s : ℕ) (hab : IsCoprime a b) (haB : IsCoprime a B)
    (hbA : IsCoprime b A) (hF : F.Monic) (hA : A ≠ 0) (hG : G ≠ 0)
    (hgcd : (EuclideanDomain.gcd A B).natDegree = F.natDegree) (h1 : F * G = a ^ s * A)
    (h2 : F * Gs = b ^ s * B) : IsCoprime G Gs := by
  set D := EuclideanDomain.gcd G Gs
  have hD0 : D ≠ 0 := fun e ↦ hG (EuclideanDomain.gcd_eq_zero_iff.1 e).1
  obtain ⟨hDA, hDB⟩ := zf_dvd_cancel s hab haB hbA
    (h1 ▸ mul_dvd_mul_left F (EuclideanDomain.gcd_dvd_left G Gs))
    (h2 ▸ mul_dvd_mul_left F (EuclideanDomain.gcd_dvd_right G Gs))
  have hle := natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hDA hDB)
    (fun e ↦ hA (EuclideanDomain.gcd_eq_zero_iff.1 e).1)
  rw [natDegree_mul hF.ne_zero hD0, hgcd] at hle
  have hD : D.natDegree = 0 := by omega
  rw [← EuclideanDomain.gcd_isUnit_iff]
  change IsUnit D
  rw [eq_C_of_natDegree_eq_zero hD]
  refine isUnit_C.2 (Ne.isUnit fun e ↦ hD0 ?_)
  rw [eq_C_of_natDegree_eq_zero hD, e, C_0]

/-- Two distinct roots give a quadratic factor. -/
lemma zf_quad_dvd {P : K[X]} {α β : K} (hne : α ≠ β) (ha : P.eval α = 0) (hb : P.eval β = 0) :
    (X - C α) * (X - C β) ∣ P := by
  obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 ha
  refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 ?_)
  rw [eval_mul, eval_sub, eval_X, eval_C] at hb
  exact (mul_eq_zero.1 hb).resolve_left (sub_ne_zero.2 hne.symm)

end KCore

end Thm268gen

section Small

variable {K : Type*} [Field K]

lemma zf_Q5 {ρ : K} (h : IsPrimitiveRoot ρ 5) :
    zf_Q 5 ρ = (X - C (ρ ^ 3)) * (X - C (ρ ^ 2)) ∧
      zf_Qs 5 ρ = (X - C (ρ ^ 3)) * (X - C (ρ ^ 2)) := by
  have h5 := h.pow_eq_one
  have hs : ∑ i ∈ range 5, ρ ^ i = 0 := h.geom_sum_eq_zero (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at hs
  have c0 : zf_cQ 5 ρ 0 = 1 := by simp [zf_cQ]
  have c1 : zf_cQ 5 ρ 1 = -(ρ ^ 3 + ρ ^ 2) := by
    simp only [zf_cQ, qChoose_one_right, qInt, sum_range_succ, sum_range_zero]
    norm_num
    linear_combination hs + (1 + ρ) * h5
  have c2 : zf_cQ 5 ρ 2 = 1 := zf_cQ_top_ring h5 ⟨2, rfl⟩
  have hC : C (ρ ^ 3) * C (ρ ^ 2) = (1 : K[X]) := by rw [← C_mul, ← pow_add, h5, C_1]
  constructor
  · simp only [zf_Q, show (5 - 1) / 2 + 1 = 3 from rfl, sum_range_succ, sum_range_zero, c0, c1,
      c2, zero_add, C_1, C_neg, C_add, pow_zero, pow_one, mul_one, one_mul]
    linear_combination (-1 : K[X]) * hC
  · simp only [zf_Qs, show (5 - 1) / 2 + 1 = 3 from rfl, sum_range_succ, sum_range_zero,
      show (5 - 1) / 2 = 2 from rfl, Nat.sub_zero, c0, c1, c2, zero_add, C_1, C_neg, C_add,
      pow_zero, pow_one, mul_one, one_mul]
    linear_combination (-1 : K[X]) * hC

lemma zf_Q3 {ρ : K} (h : ρ ^ 3 = 1) : zf_Q 3 ρ = X + 1 ∧ zf_Qs 3 ρ = X + 1 := by
  have c0 : zf_cQ 3 ρ 0 = 1 := by simp [zf_cQ]
  have c1 : zf_cQ 3 ρ 1 = 1 := zf_cQ_top_ring h ⟨1, rfl⟩
  constructor
  · simp only [zf_Q, show (3 - 1) / 2 + 1 = 2 from rfl, sum_range_succ, sum_range_zero, c0, c1,
      zero_add, C_1, pow_zero, pow_one, mul_one, one_mul]
    ring
  · simp only [zf_Qs, show (3 - 1) / 2 + 1 = 2 from rfl, sum_range_succ, sum_range_zero,
      show (3 - 1) / 2 = 1 from rfl, Nat.sub_zero, Nat.sub_self, c0, c1, zero_add, C_1, pow_zero,
      pow_one, mul_one, one_mul]
    ring

lemma zf_lin_coprime {c : K} {P : K[X]} (h : P.eval c ≠ 0) : IsCoprime (X - C c) P :=
  (irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd ↦ h (dvd_iff_isRoot.1 hd)

end Small

section Thm268four

local notation "𝒪" => integralClosure ℤ ℂ

variable (𝔓 : Ideal 𝒪) [𝔓.IsPrime]

lemma zf_vQ (n : ℕ) (q : 𝒪) : (zf_Q n q).map (𝒪).val.toRingHom = zf_Q n (q : ℂ) := by
  rw [zf_Q_map]; rfl

lemma zf_vQs (n : ℕ) (q : 𝒪) : (zf_Qs n q).map (𝒪).val.toRingHom = zf_Qs n (q : ℂ) := by
  rw [zf_Qs_map]; rfl

/-- Lemma P334 (2) as an identity of reductions. -/
lemma zf_red_frob {p a r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : ¬ p ∣ r) (hrodd : Odd r)
    {ζ ζr ζp : ℂ} (hζr : IsPrimitiveRoot ζr r) (hζp : ζp ^ p ^ a = 1) (hζ : ζ = ζr * ζp)
    (hpP : zf_inP 𝔓 p) (hri : IsIntegral ℤ ζr) (hzi : IsIntegral ℤ ζ) :
    (zf_Q (p ^ a * r) (zf_lift hzi)).map (zf_psi 𝔓) =
      (1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r (zf_psi 𝔓 (zf_lift hri)) ∧
    (zf_Qs (p ^ a * r) (zf_lift hzi)).map (zf_psi 𝔓) =
      (X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r (zf_psi 𝔓 (zf_lift hri)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (FractionRing (𝒪 ⧸ 𝔓)) p := zf_psi_charP 𝔓 hp hpP
  have hprim := zf_psi_prim 𝔓 hp hpP hr hζr hri
  have hcong : zf_psi 𝔓 (zf_lift hzi) = zf_psi 𝔓 (zf_lift hri) := by
    rw [← sub_eq_zero, ← map_sub, zf_psi_eq_zero]
    have : zf_inP 𝔓 (ζ - ζr) := by
      rw [show ζ - ζr = -ζr * (1 - ζp) by rw [hζ]; ring]
      exact zf_inP_mul_left hri.neg (zf_C1 hp hpP a hζp)
    exact this.2
  exact ⟨by rw [zf_Q_map, hcong, zf_Q_frob hp2 hprim hrodd a],
    by rw [zf_Qs_map, hcong, zf_Qs_frob hp2 hprim hrodd a]⟩

lemma zf_cast_ne {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime) (hp7 : 7 ≤ p) {n : ℕ}
    (hn : n ∣ 30) : (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro h
  have h30 : p ∣ 2 * 3 * 5 := h.trans hn
  rcases (Nat.Prime.dvd_mul hp).1 h30 with h6 | h5
  · rcases (Nat.Prime.dvd_mul hp).1 h6 with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  · have := Nat.le_of_dvd (by norm_num) h5; omega

/-- The roots `η^{±1}` of `Q_m` and `Q*_m` for `5 ∣ m` (from Lemma P310 and Lemma P334 (1)). -/
lemma zf_eta_roots {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (h5 : 5 ∣ m) :
    ζ ^ ((m + 1) / 2) ≠ ζ ^ ((m - 1) / 2) ∧
    (zf_Q m ζ).eval (ζ ^ ((m + 1) / 2)) = 0 ∧ (zf_Q m ζ).eval (ζ ^ ((m - 1) / 2)) = 0 ∧
    (zf_Qs m ζ).eval (ζ ^ ((m + 1) / 2)) = 0 ∧ (zf_Qs m ζ).eval (ζ ^ ((m - 1) / 2)) = 0 := by
  have hm := hodd.pos
  have h0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  set η := ζ ^ ((m + 1) / 2)
  have hη0 : η ≠ 0 := pow_ne_zero _ h0
  have hprod : ζ ^ ((m - 1) / 2) * η = 1 := by
    rw [← pow_add, show (m - 1) / 2 + (m + 1) / 2 = m by obtain ⟨d, rfl⟩ := hodd; omega,
      hζ.pow_eq_one]
  have hinv : ζ ^ ((m - 1) / 2) = η⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have hη1 : ‖η‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hm.ne', one_pow]
  have hQ1 : (zf_Q m ζ).eval η = 0 := by
    have := zf_T_Q hodd ζ η
    rw [hprod, (zf_T_one_root hζ hodd).2 (Nat.mod_eq_zero_of_dvd h5), one_mul] at this
    exact this.symm
  have hQ2 : (zf_Q m ζ).eval η⁻¹ = 0 := by
    rw [Complex.inv_eq_conj hη1, zf_Q_eval_conj hζ hodd, hQ1, map_zero]
  have hne : η ≠ η⁻¹ := by
    intro e
    have h2 : η * η = 1 := by
      have := mul_inv_cancel₀ hη0
      rwa [← e] at this
    have : η * η = ζ := by
      rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by obtain ⟨d, rfl⟩ := hodd; omega,
        pow_succ, hζ.pow_eq_one, one_mul]
    exact hζ.ne_one (by obtain ⟨d, rfl⟩ := hodd; have := h5; omega) (this ▸ h2)
  rw [hinv]
  refine ⟨hne, hQ1, hQ2, ?_, ?_⟩
  · rw [zf_Qs_eval m ζ hη0, hQ2, mul_zero]
  · rw [zf_Qs_eval m ζ (inv_ne_zero hη0), inv_inv, hQ1, mul_zero]

open Classical in
/-- **Theorem 268 (4)**, the general lifting criterion. The hypothesis `gcd(Q_r, 1 + 4u^r) = 1`
of the paper is not needed. -/
theorem zf_thm268_4 {p a r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hr : ¬ p ∣ r) (hrodd : Odd r)
    (hr3 : 1 ≤ r) {ζ ζr ζp : ℂ} (hζm : IsPrimitiveRoot ζ (p ^ a * r))
    (hζr : IsPrimitiveRoot ζr r) (hζp : ζp ^ p ^ a = 1) (hζ : ζ = ζr * ζp) (hpP : zf_inP 𝔓 p)
    (h1 : IsCoprime (zf_Q r (zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos hζr.pow_eq_one))))
      (X ^ r + 4))
    (hg : (EuclideanDomain.gcd (zf_Q r (zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos
      hζr.pow_eq_one)))) (zf_Qs r (zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos
      hζr.pow_eq_one))))).natDegree = if 5 ∣ r then 2 else 0) :
    (¬ 5 ∣ r → IsCoprime (zf_Q (p ^ a * r) ζ) (zf_Qs (p ^ a * r) ζ)) ∧
    (5 ∣ r → ∃ G Gs : ℂ[X],
      zf_Q (p ^ a * r) ζ = (X - C (ζ ^ ((p ^ a * r + 1) / 2))) *
        (X - C (ζ ^ ((p ^ a * r + 1) / 2))⁻¹) * G ∧
      zf_Qs (p ^ a * r) ζ = (X - C (ζ ^ ((p ^ a * r + 1) / 2))) *
        (X - C (ζ ^ ((p ^ a * r + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs) := by
  have : Fact p.Prime := ⟨hp⟩
  set m := p ^ a * r with hmdef
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hmodd : Odd m := Nat.odd_mul.2 ⟨hpodd.pow, hrodd⟩
  have hri : IsIntegral ℤ ζr := zf_root_int hrodd.pos hζr.pow_eq_one
  have hpi : IsIntegral ℤ ζp := zf_root_int (pow_pos hp.pos a) hζp
  have hzi : IsIntegral ℤ ζ := hζ ▸ hri.mul hpi
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K p := zf_psi_charP 𝔓 hp hpP
  set ψ := zf_psi 𝔓
  set ρ := ψ (zf_lift hri)
  have hρ : IsPrimitiveRoot ρ r := zf_psi_prim 𝔓 hp hpP hr hζr hri
  obtain ⟨hredQ, hredQs⟩ := zf_red_frob 𝔓 hp (by omega) hr hrodd hζr hζp hζ hpP hri hzi
  have h15 : (15 : K) ≠ 0 := by exact_mod_cast zf_cast_ne (K := K) hp hp7 (n := 15) (by norm_num)
  have hab := zf_ab_coprime (K := K) r h15
  have haB := (zf_recip_coprime1 (by omega) ρ h1).symm
  have hbA := h1.symm
  have hA0 : zf_Q r ρ ≠ 0 := (zf_Q_monic hρ.pow_eq_one hrodd).ne_zero
  set ζ' : 𝒪 := zf_lift hzi
  have hζ'm : ζ' ^ m = 1 := Subtype.ext (by simp [ζ', zf_lift, hζm.pow_eq_one])
  have hQm : (zf_Q m ζ').Monic := zf_Q_monic hζ'm hmodd
  have hv : (zf_Q m ζ').map (𝒪).val.toRingHom = zf_Q m ζ := zf_vQ m ζ'
  have hvs : (zf_Qs m ζ').map (𝒪).val.toRingHom = zf_Qs m ζ := zf_vQs m ζ'
  refine ⟨fun h5 ↦ ?_, fun h5 ↦ ?_⟩
  · simp only [h5, ite_false] at hg
    have hc := zf_k_core (G := (zf_Q m ζ').map ψ) (Gs := (zf_Qs m ζ').map ψ) _ hab haB hbA
      monic_one hA0 (hQm.map ψ).ne_zero (by rw [natDegree_one]; convert hg) (by rw [one_mul, hredQ])
      (by rw [one_mul, hredQs])
    have := zf_lift_coprime 𝔓 hQm hc
    rwa [hv, hvs] at this
  · simp only [h5, ite_true] at hg
    obtain ⟨hne, e1, e2, e3, e4⟩ := zf_eta_roots hζm hmodd (h5.trans (dvd_mul_left r _))
    set F : 𝒪[X] := (X - C (ζ' ^ ((m + 1) / 2))) * (X - C (ζ' ^ ((m - 1) / 2)))
    have hF : F.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
    have hFv : F.map (𝒪).val.toRingHom =
        (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m - 1) / 2))) := by
      simp [F, ζ', zf_lift]
    have hinv : ζ ^ ((m - 1) / 2) = (ζ ^ ((m + 1) / 2))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, show (m - 1) / 2 + (m + 1) / 2 = m by obtain ⟨d, hd⟩ := hmodd; omega,
        hζm.pow_eq_one]
    obtain ⟨G, hG⟩ := zf_dvd_lift hF (P := zf_Q m ζ') (by rw [hFv, hv]; exact zf_quad_dvd hne e1 e2)
    obtain ⟨Gs, hGs⟩ := zf_dvd_lift hF (P := zf_Qs m ζ')
      (by rw [hFv, hvs]; exact zf_quad_dvd hne e3 e4)
    have hGm : G.Monic := hF.of_mul_monic_left (hG ▸ hQm)
    have hFψ : (F.map ψ).Monic := hF.map ψ
    have hFdeg : (F.map ψ).natDegree = 2 := by
      simp only [F, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C]
    have hc := zf_k_core (G := G.map ψ) (Gs := Gs.map ψ) _ hab haB hbA hFψ hA0
      (hGm.map ψ).ne_zero (by rw [hFdeg]; convert hg)
      (by rw [← Polynomial.map_mul, ← hG, hredQ]) (by rw [← Polynomial.map_mul, ← hGs, hredQs])
    refine ⟨G.map (𝒪).val.toRingHom, Gs.map (𝒪).val.toRingHom, ?_, ?_, zf_lift_coprime 𝔓 hGm hc⟩
    · rw [← hv, hG, Polynomial.map_mul, hFv, hinv]
    · rw [← hvs, hGs, Polynomial.map_mul, hFv, hinv]

open Classical in
/-- **Theorem 268 (2)**: `gcd(Q_{5p^a}, Q*_{5p^a}) = (u − η)(u − η^{−1})` for `p ≥ 7`. -/
theorem zf_thm268_2 {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (ha : 0 < a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ a * 5)) : ∃ G Gs : ℂ[X],
      zf_Q (p ^ a * 5) ζ = (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))) *
        (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))⁻¹) * G ∧
      zf_Qs (p ^ a * 5) ζ = (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))) *
        (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs := by
  have hr : ¬ p ∣ 5 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) h; omega
  obtain ⟨ζr, ζp, hζr, hζp, hζe⟩ := zf_decomp hp ha hr (by norm_num) hζ
  obtain ⟨𝔓, h𝔓, hpP⟩ := zf_exists_P hp
  have : Fact p.Prime := ⟨hp⟩
  have h5o : Odd 5 := ⟨2, rfl⟩
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K p := zf_psi_charP 𝔓 hp hpP
  set ρ := zf_psi 𝔓 (zf_lift (zf_root_int h5o.pos hζr.pow_eq_one))
  have hρ : IsPrimitiveRoot ρ 5 := zf_psi_prim 𝔓 hp hpP hr hζr _
  have h5K : (5 : K) ≠ 0 := by exact_mod_cast zf_cast_ne (K := K) hp hp7 (n := 5) (by norm_num)
  obtain ⟨hQ5, hQs5⟩ := zf_Q5 hρ
  have hev : ∀ j : ℕ, ((X ^ 5 + 4 : K[X])).eval (ρ ^ j) = 5 := fun j ↦ by
    rw [eval_add, eval_pow, eval_X, ← pow_mul, mul_comm, pow_mul, hρ.pow_eq_one, one_pow]
    simp; norm_num
  have h1 : IsCoprime (zf_Q 5 ρ) (X ^ 5 + 4) := by
    rw [hQ5]
    exact IsCoprime.mul_left (zf_lin_coprime (by rw [hev]; exact h5K))
      (zf_lin_coprime (by rw [hev]; exact h5K))
  have hQne : zf_Q 5 ρ ≠ 0 := (zf_Q_monic hρ.pow_eq_one h5o).ne_zero
  have hdeg : (zf_Q 5 ρ).natDegree = 2 := by
    rw [hQ5, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hg : (EuclideanDomain.gcd (zf_Q 5 ρ) (zf_Qs 5 ρ)).natDegree = if 5 ∣ 5 then 2 else 0 := by
    simp only [dvd_rfl, ite_true]
    rw [← hdeg]
    have hQQ : zf_Qs 5 ρ = zf_Q 5 ρ := hQs5.trans hQ5.symm
    rw [hQQ]
    have hg0 : EuclideanDomain.gcd (zf_Q 5 ρ) (zf_Q 5 ρ) ≠ 0 :=
      fun e ↦ hQne (EuclideanDomain.gcd_eq_zero_iff.1 e).1
    exact le_antisymm (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hQne)
      (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd dvd_rfl dvd_rfl) hg0)
  exact (zf_thm268_4 𝔓 hp hp7 hr h5o (by norm_num) hζ hζr hζp hζe hpP h1 (by convert hg)).2
    dvd_rfl

/-- **Theorem 268 (3)**: every common divisor of `Q_{3p^a}` and `Q*_{3p^a}` divides `u + 1`
(`p ≥ 7`). -/
theorem zf_thm268_3 {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (ha : 0 < a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ a * 3)) (D : ℂ[X]) (hDQ : D ∣ zf_Q (p ^ a * 3) ζ)
    (hDQs : D ∣ zf_Qs (p ^ a * 3) ζ) : D ∣ X + 1 := by
  have hr : ¬ p ∣ 3 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) h; omega
  obtain ⟨ζr, ζp, hζr, hζp, hζe⟩ := zf_decomp hp ha hr (by norm_num) hζ
  obtain ⟨𝔓, h𝔓, hpP⟩ := zf_exists_P hp
  have : Fact p.Prime := ⟨hp⟩
  have h3o : Odd 3 := ⟨1, rfl⟩
  set m := p ^ a * 3
  have hmodd : Odd m := Nat.odd_mul.2 ⟨(hp.odd_of_ne_two (by omega)).pow, h3o⟩
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K p := zf_psi_charP 𝔓 hp hpP
  set ψ := zf_psi 𝔓
  have hri : IsIntegral ℤ ζr := zf_root_int h3o.pos hζr.pow_eq_one
  have hpi : IsIntegral ℤ ζp := zf_root_int (pow_pos hp.pos a) hζp
  have hzi : IsIntegral ℤ ζ := hζe ▸ hri.mul hpi
  set ρ := ψ (zf_lift hri)
  have hρ : IsPrimitiveRoot ρ 3 := zf_psi_prim 𝔓 hp hpP hr hζr hri
  obtain ⟨hQ3, hQs3⟩ := zf_Q3 hρ.pow_eq_one
  obtain ⟨hredQ, hredQs⟩ := zf_red_frob 𝔓 hp (by omega) hr h3o hζr hζp hζe hpP hri hzi
  rw [hQ3] at hredQ
  rw [hQs3] at hredQs
  have h2K : (2 : K) ≠ 0 := by exact_mod_cast zf_cast_ne (K := K) hp hp7 (n := 2) (by norm_num)
  have h3K : (3 : K) ≠ 0 := by exact_mod_cast zf_cast_ne (K := K) hp hp7 (n := 3) (by norm_num)
  have h15 : (15 : K) ≠ 0 := by exact_mod_cast zf_cast_ne (K := K) hp hp7 (n := 15) (by norm_num)
  have hX1 : (X + 1 : K[X]) = X - C (-1) := by rw [C_neg, C_1, sub_neg_eq_add]
  have hab := zf_ab_coprime (K := K) 3 h15
  have hbA : IsCoprime (X ^ 3 + 4 : K[X]) (X + 1) := by
    rw [hX1]; refine (zf_lin_coprime ?_).symm
    simp only [eval_add, eval_pow, eval_X]; norm_num; exact h3K
  have haB : IsCoprime (1 + 4 * X ^ 3 : K[X]) (X + 1) := by
    rw [hX1]; refine (zf_lin_coprime ?_).symm
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one]; norm_num; exact h3K
  set ζ' : 𝒪 := zf_lift hzi
  have hζ'm : ζ' ^ m = 1 := Subtype.ext (by simp [ζ', zf_lift, hζ.pow_eq_one])
  have hQm : (zf_Q m ζ').Monic := zf_Q_monic hζ'm hmodd
  have hv : (zf_Q m ζ').map (𝒪).val.toRingHom = zf_Q m ζ := zf_vQ m ζ'
  have hvs : (zf_Qs m ζ').map (𝒪).val.toRingHom = zf_Qs m ζ := zf_vQs m ζ'
  -- every monic common divisor reduces to a divisor of `u + 1`
  have hkey : ∀ E : 𝒪[X], E.Monic → E.map (𝒪).val.toRingHom ∣ zf_Q m ζ →
      E.map (𝒪).val.toRingHom ∣ zf_Qs m ζ → E.map ψ ∣ X + 1 := fun E hE h1 h2 ↦ by
    have d1 := Polynomial.map_dvd ψ (zf_dvd_lift hE (P := zf_Q m ζ') (hv ▸ h1))
    have d2 := Polynomial.map_dvd ψ (zf_dvd_lift hE (P := zf_Qs m ζ') (hvs ▸ h2))
    rw [hredQ] at d1
    rw [hredQs] at d2
    exact (zf_dvd_cancel _ hab haB hbA d1 d2).1
  have hdeg2 : ∀ E : 𝒪[X], E.Monic → 2 ≤ E.natDegree → E.map (𝒪).val.toRingHom ∣ zf_Q m ζ →
      E.map (𝒪).val.toRingHom ∣ zf_Qs m ζ → False := fun E hE h2 d1 d2 ↦ by
    have hne : (X + 1 : K[X]) ≠ 0 := by rw [hX1]; exact X_sub_C_ne_zero _
    have := natDegree_le_of_dvd (hkey E hE d1 d2) hne
    rw [hE.natDegree_map, hX1, natDegree_X_sub_C] at this
    omega
  have hQ0 : zf_Q m ζ ≠ 0 := (zf_Q_monic hζ.pow_eq_one hmodd).ne_zero
  have hD0 : D ≠ 0 := by rintro rfl; exact hQ0 (zero_dvd_iff.1 hDQ)
  have hroot : ∀ α : ℂ, D.IsRoot α → α = -1 := by
    intro α hα
    have e1 : (zf_Q m ζ).eval α = 0 := by
      obtain ⟨R, hR⟩ := hDQ; rw [hR, eval_mul, hα.eq_zero, zero_mul]
    have e2 : (zf_Qs m ζ).eval α = 0 := by
      obtain ⟨R, hR⟩ := hDQs; rw [hR, eval_mul, hα.eq_zero, zero_mul]
    have hα0 : α ≠ 0 := by
      rintro rfl; rw [zf_Q_eval_zero] at e1; exact one_ne_zero e1
    have e3 : (zf_Q m ζ).eval α⁻¹ = 0 := by
      rw [zf_Qs_eval m ζ hα0] at e2
      exact (mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ hα0)
    have e4 : (zf_Qs m ζ).eval α⁻¹ = 0 := by
      rw [zf_Qs_eval m ζ (inv_ne_zero hα0), inv_inv, e1, mul_zero]
    have hαi : IsIntegral ℤ α := zf_int_of_root hQm (by rw [hv]; exact e1)
    have hαi' : IsIntegral ℤ α⁻¹ := zf_int_of_root hQm (by rw [hv]; exact e3)
    by_cases hαα : α = α⁻¹
    · have hsq : (α - 1) * (α + 1) = 0 := by
        have := mul_inv_cancel₀ hα0
        rw [← hαα] at this; linear_combination this
      rcases mul_eq_zero.1 hsq with h1 | h1
      · exfalso
        have hE := hkey (X - C ⟨α, hαi⟩) (monic_X_sub_C _)
          (by rw [Polynomial.map_sub, map_X, map_C]; exact dvd_iff_isRoot.2 e1)
          (by rw [Polynomial.map_sub, map_X, map_C]; exact dvd_iff_isRoot.2 e2)
        have hα1 : (⟨α, hαi⟩ : 𝒪) = 1 := Subtype.ext (by simp; linear_combination h1)
        rw [hα1, Polynomial.map_sub, map_X, map_C, map_one, C_1] at hE
        have := dvd_iff_isRoot.1 hE
        simp only [IsRoot, eval_add, eval_X, eval_one] at this
        exact h2K (by rw [← one_add_one_eq_two]; exact this)
      · linear_combination h1
    · exfalso
      refine hdeg2 ((X - C (⟨α, hαi⟩ : 𝒪)) * (X - C ⟨α⁻¹, hαi'⟩))
        ((monic_X_sub_C _).mul (monic_X_sub_C _)) ?_ ?_ ?_
      · rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
          natDegree_X_sub_C]
      · simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
        exact zf_quad_dvd hαα e1 e3
      · simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
        exact zf_quad_dvd hαα e2 e4
  have hmult : rootMultiplicity (-1) D ≤ 1 := by
    by_contra hc
    have hd : (X - C (-1 : ℂ)) ^ 2 ∣ D := (le_rootMultiplicity_iff hD0).1 (by omega)
    have hi : IsIntegral ℤ (-1 : ℂ) := isIntegral_one.neg
    refine hdeg2 ((X - C (⟨-1, hi⟩ : 𝒪)) ^ 2) ((monic_X_sub_C _).pow 2) ?_ ?_ ?_
    · rw [natDegree_pow, natDegree_X_sub_C]
    · simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
      exact hd.trans hDQ
    · simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
      exact hd.trans hDQs
  classical
  have hcard : Multiset.card D.roots = D.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hrep : D.roots = Multiset.replicate (Multiset.card D.roots) (-1) :=
    Multiset.eq_replicate.2 ⟨rfl, fun b hb ↦ hroot b (isRoot_of_mem_roots hb)⟩
  have hn : Multiset.card D.roots ≤ 1 := by
    have := count_roots (a := (-1 : ℂ)) D
    rw [Multiset.count_eq_card.2 fun x hx ↦ (hroot x (isRoot_of_mem_roots hx)).symm] at this
    rw [this]; exact hmult
  have hDeq := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate] at hDeq
  have hu : IsUnit (C D.leadingCoeff) := isUnit_C.2 (leadingCoeff_ne_zero.2 hD0).isUnit
  rw [← hDeq, hu.mul_left_dvd, C_neg, C_1, sub_neg_eq_add]
  interval_cases (Multiset.card D.roots)
  · rw [pow_zero]; exact one_dvd _
  · rw [pow_one]

/-- Observation M97 (a) and (b) for `m = 5p^a` (`p ≥ 7`), from Theorem 268 (2) and
Lemma P334 (1): the zeros of `A(h/m; z)` on `|z| = 1` are at most `z = 1` and `z = ζ`, and
`W_j = A(h/m; ζ^j)` vanishes at most for `j ≡ 0, 1 (mod m)`. -/
theorem zf_M97_5 {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (ha : 0 < a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ a * 5)) :
    (∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a * 5))⁻¹ → y ^ (p ^ a * 5) = w →
      zf_Wc (p ^ a * 5) ζ z y 0 = 0 → z = 1 ∨ z = ζ) ∧
    (∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ (p ^ a * 5))⁻¹ → y ^ (p ^ a * 5) = w →
      zf_Wc (p ^ a * 5) ζ (ζ ^ j) y 0 = 0 → j % (p ^ a * 5) = 0 ∨ j % (p ^ a * 5) = 1) := by
  set m := p ^ a * 5
  have hmodd : Odd m := Nat.odd_mul.2 ⟨(hp.odd_of_ne_two (by omega)).pow, ⟨2, rfl⟩⟩
  have hm1 : 1 < m := by have := Nat.one_le_pow a p hp.pos; omega
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hA : ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w →
      zf_Wc m ζ z y 0 = 0 → z = 1 ∨ z = ζ := by
    intro z w y hz hw hy hW
    have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz; exact zero_ne_one hz
    obtain ⟨hQ, hQs⟩ := (zf_P334_1 hζ hmodd).2.2.2 hz hw hy hW
    obtain ⟨G, Gs, hG, hGs, hc⟩ := zf_thm268_2 hp hp7 ha hζ
    set η := ζ ^ ((m + 1) / 2)
    have hη0 : η ≠ 0 := pow_ne_zero _ h0
    rw [hG] at hQ
    rw [hGs] at hQs
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hQ hQs
    have hF : (η / z - η) * (η / z - η⁻¹) = 0 := by
      by_contra hF
      obtain ⟨u, v, huv⟩ := hc
      have e := congrArg (eval (η / z)) huv
      rw [eval_add, eval_mul, eval_mul, (mul_eq_zero.1 hQ).resolve_left hF,
        (mul_eq_zero.1 hQs).resolve_left hF, mul_zero, mul_zero, add_zero, eval_one] at e
      exact zero_ne_one e
    rcases mul_eq_zero.1 hF with h | h
    · left
      have : η / z = η := by linear_combination h
      have h' := (div_eq_iff hz0).1 this
      exact (mul_left_cancel₀ hη0 (by linear_combination -h') : z = 1)
    · right
      have hηη : η * η = ζ := by
        rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by obtain ⟨d, hd⟩ := hmodd; omega,
          pow_succ, hζ.pow_eq_one, one_mul]
      have : η / z = η⁻¹ := by linear_combination h
      have h' := (div_eq_iff hz0).1 this
      have hi := mul_inv_cancel₀ hη0
      linear_combination (-η) * h' - z * hi + hηη
  refine ⟨hA, fun j w y hw hy hW ↦ ?_⟩
  have hn : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
  have hred : ζ ^ j = ζ ^ (j % m) := by
    conv_lhs => rw [← Nat.mod_add_div j m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rcases hA hn hw hy hW with h | h
  · left
    rw [hred, ← pow_zero ζ] at h
    exact hζ.pow_inj (Nat.mod_lt _ (by omega)) (by omega) h
  · right
    rw [hred] at h
    conv_rhs at h => rw [← pow_one ζ]
    exact hζ.pow_inj (Nat.mod_lt _ (by omega)) hm1 h

/-- Observation M97 (a) for `m = 3p^a` (`p ≥ 7`), from Theorem 268 (3): `A(h/m; z)` has no zero
on `|z| = 1` with `|w| < 1`. -/
theorem zf_M97_3 {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (ha : 0 < a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ a * 3)) {z w y : ℂ} (hz : ‖z‖ = 1)
    (hw : w ^ 2 + w = (z ^ (p ^ a * 3))⁻¹) (hy : y ^ (p ^ a * 3) = w) (hw1 : ‖w‖ < 1) :
    zf_Wc (p ^ a * 3) ζ z y 0 ≠ 0 := by
  set m := p ^ a * 3
  have hmodd : Odd m := Nat.odd_mul.2 ⟨(hp.odd_of_ne_two (by omega)).pow, ⟨1, rfl⟩⟩
  intro hW
  have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz; exact zero_ne_one hz
  obtain ⟨hQ, hQs⟩ := (zf_P334_1 hζ hmodd).2.2.2 hz hw hy hW
  set η := ζ ^ ((m + 1) / 2)
  have hd := zf_thm268_3 hp hp7 ha hζ (X - C (η / z)) (dvd_iff_isRoot.2 hQ)
    (dvd_iff_isRoot.2 hQs)
  have hroot : (X + 1 : ℂ[X]).eval (η / z) = 0 := by
    obtain ⟨R, hR⟩ := hd
    rw [hR, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  simp only [eval_add, eval_X, eval_one] at hroot
  have hzη : z = -η := by
    have : η / z = -1 := by linear_combination hroot
    have h' := (div_eq_iff hz0).1 this
    linear_combination h'
  have hηm : η ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hzη, hmodd.neg_pow, hηm, inv_neg, inv_one] at hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw3, norm_one]
  have : ‖w‖ = 1 := by
    rcases (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).1 this with h; exact h
  linarith

open Classical in
/-- **Theorem 268** (v246). Let `m ≥ 3` be odd and `ζ` a primitive `m`-th root of unity,
`η = ζ^{(m+1)/2}`.
(1) If `5 ∤ m`, then `T_m(ζ^j; ζ) ≠ 0` for all `j`, hence `W_0 = A(h/m; z) ≠ 0` at every `m`-th
root of unity `z`; if `3 ∤ m`, then `T_m(−ζ^j; ζ) ≠ 0` for all `j` and `Q_m(−1; ζ) ≠ 0`.
(2) For `p ≥ 7` prime and `a ≥ 1`, `gcd(Q_{5p^a}, Q*_{5p^a}) = (u − η)(u − η^{−1})`. Hence
Observation M97 (a) and (b) hold for `m = 5p^a`: the zeros of `A(h/m; z)` on `|z| = 1` are at
most `z = 1` and `z = ζ`, and `W_j = A(h/m; ζ^j) = 0` only for `j ≡ 0, 1 (mod m)`.
(3) For `p ≥ 7` prime and `a ≥ 1`, `gcd(Q_{3p^a}, Q*_{3p^a})` divides `u + 1`. Hence Observation
M97 (a) holds for `m = 3p^a`: `A(h/m; z)` has no zero on `|z| = 1` with `|w| < 1`.
(4) For `r ≥ 3` odd, `p ≥ 7` prime, `p ∤ r`, `m = p^a r`: if in `k[u]`
`deg gcd(Q_r, Q*_r) = e_r` (`2` if `5 ∣ r`, else `0`) and `gcd(Q_r, u^r + 4) = 1`, then `(★)`
holds for `m`: `Q_m ⟂ Q*_m` if `5 ∤ r`, and `gcd(Q_m, Q*_m) = (u − η)(u − η^{−1})` if `5 ∣ r`.

Scope: over `ℂ`. In (1) `j ∈ ℕ`, which covers `j ∈ ℤ` as `ζ^m = 1`, and `W_0` is taken at any
`z` with `z^m = 1` and the cyclic data `w² + w = z^{−m}`, `y^m = w` of Theorem 245. A gcd
statement `gcd(A, B) = F` is stated as `A = F G`, `B = F G*` with `G`, `G*` coprime in `ℂ[u]`, and
(3) as: every common divisor of `Q_m`, `Q*_m` in `ℂ[u]` divides `u + 1`. In M97 the zeros are
those of `W_0 = A(h/m; z)` with the cyclic data `w² + w = z^{−m}`, `y^m = w` (in (2) for any `w`,
not only `|w| < 1`), `j ∈ ℕ`; M97 (b) for `3p^a` is (1), as `5 ∤ 3p^a`. In (4), `𝔭` is
replaced by a prime `𝔓` of the ring of algebraic integers above `p`, and `k` by
`Frac(ℤ̄/𝔓) ⊇ ℤ[ζ_r]/(𝔓 ∩ ℤ[ζ_r])`; coprimality and gcd degrees do not change under this field
extension. `ζ_m = ζ_r ζ_{p^a}` is given as a hypothesis
(every primitive `ζ_m` has such a decomposition, `zf_decomp`). The hypothesis
`gcd(Q_r, 1 + 4u^r) = 1` of the paper is not needed. Lemma P310 (`zf_T_one_root`) enters for
`5 ∣ m`; Lemma P334 is `zf_P334_1` and `zf_red_frob`.

[formalises: v246 Theorem 268] -/
theorem theorem268 :
    (∀ {ζ : ℂ} {m : ℕ}, IsPrimitiveRoot ζ m → Odd m →
      (¬ 5 ∣ m → (∀ j : ℕ, zf_T ζ (ζ ^ j) m ≠ 0) ∧
        ∀ {z w y : ℂ}, z ^ m = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → zf_Wc m ζ z y 0 ≠ 0) ∧
      (¬ 3 ∣ m → (∀ j : ℕ, zf_T ζ (-ζ ^ j) m ≠ 0) ∧ (zf_Q m ζ).eval (-1) ≠ 0)) ∧
    (∀ {p a : ℕ}, p.Prime → 7 ≤ p → 0 < a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a * 5) →
      ∃ G Gs : ℂ[X],
        zf_Q (p ^ a * 5) ζ = (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))) *
          (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))⁻¹) * G ∧
        zf_Qs (p ^ a * 5) ζ = (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))) *
          (X - C (ζ ^ ((p ^ a * 5 + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs) ∧
    (∀ {p a : ℕ}, p.Prime → 7 ≤ p → 0 < a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a * 5) →
      (∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a * 5))⁻¹ → y ^ (p ^ a * 5) = w →
        zf_Wc (p ^ a * 5) ζ z y 0 = 0 → z = 1 ∨ z = ζ) ∧
      (∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ (p ^ a * 5))⁻¹ → y ^ (p ^ a * 5) = w →
        zf_Wc (p ^ a * 5) ζ (ζ ^ j) y 0 = 0 → j % (p ^ a * 5) = 0 ∨ j % (p ^ a * 5) = 1)) ∧
    (∀ {p a : ℕ}, p.Prime → 7 ≤ p → 0 < a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a * 3) →
      ∀ D : ℂ[X], D ∣ zf_Q (p ^ a * 3) ζ → D ∣ zf_Qs (p ^ a * 3) ζ → D ∣ X + 1) ∧
    (∀ {p a : ℕ}, p.Prime → 7 ≤ p → 0 < a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a * 3) →
      ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a * 3))⁻¹ → y ^ (p ^ a * 3) = w →
        ‖w‖ < 1 → zf_Wc (p ^ a * 3) ζ z y 0 ≠ 0) ∧
    (∀ (𝔓 : Ideal 𝒪) [𝔓.IsPrime] {p a r : ℕ}, p.Prime → 7 ≤ p → ¬ p ∣ r →
      ∀ (hrodd : Odd r), 3 ≤ r → ∀ {ζ ζr ζp : ℂ}, IsPrimitiveRoot ζ (p ^ a * r) →
      ∀ (hζr : IsPrimitiveRoot ζr r), ζp ^ p ^ a = 1 → ζ = ζr * ζp → zf_inP 𝔓 p →
      IsCoprime (zf_Q r (zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos hζr.pow_eq_one))))
        (X ^ r + 4) →
      (EuclideanDomain.gcd (zf_Q r (zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos
        hζr.pow_eq_one)))) (zf_Qs r (zf_psi 𝔓 (zf_lift (zf_root_int hrodd.pos
        hζr.pow_eq_one))))).natDegree = (if 5 ∣ r then 2 else 0) →
      (¬ 5 ∣ r → IsCoprime (zf_Q (p ^ a * r) ζ) (zf_Qs (p ^ a * r) ζ)) ∧
      (5 ∣ r → ∃ G Gs : ℂ[X],
        zf_Q (p ^ a * r) ζ = (X - C (ζ ^ ((p ^ a * r + 1) / 2))) *
          (X - C (ζ ^ ((p ^ a * r + 1) / 2))⁻¹) * G ∧
        zf_Qs (p ^ a * r) ζ = (X - C (ζ ^ ((p ^ a * r + 1) / 2))) *
          (X - C (ζ ^ ((p ^ a * r + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs)) :=
  ⟨fun hζ hodd ↦ zf_thm268_1 hζ hodd, fun hp hp7 ha _ hζ ↦ zf_thm268_2 hp hp7 ha hζ,
    fun hp hp7 ha _ hζ ↦ zf_M97_5 hp hp7 ha hζ,
    fun hp hp7 ha _ hζ D h1 h2 ↦ zf_thm268_3 hp hp7 ha hζ D h1 h2,
    fun hp hp7 ha _ hζ _ _ _ hz hw hy hw1 ↦ zf_M97_3 hp hp7 ha hζ hz hw hy hw1,
    fun 𝔓 _ _ _ _ hp hp7 hr hrodd hr3 _ _ _ hζm hζr hζp hζ hpP h1 hg ↦
      zf_thm268_4 𝔓 hp hp7 hr hrodd (by omega) hζm hζr hζp hζ hpP h1 hg⟩

end Thm268four


section P334three

/-- `t_i(q) = q^{i²}[m−i; i]_q + q^{i²−i}[m−1−i; i−1]_q`, the coefficient of `xⁱ` in
`tr N_m(x; q) − 1` (Lemma P309 (a)). -/
def zf_ti {R : Type*} [CommRing R] (m i : ℕ) (q : R) : R :=
  q ^ (i ^ 2) * qChoose q (m - i) i + q ^ (i ^ 2 - i) * qChoose q (m - 1 - i) (i - 1)

lemma zf_qChoose_one {R : Type*} [CommRing R] (n k : ℕ) : qChoose (1 : R) n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qChoose]
  | succ n ih => cases k <;> simp [qChoose, ih, Nat.choose_succ_succ]

/-- `t_i(q)(1 − qⁱ) = (1 − q^m) q^{i²−i}[m−1−i; i−1]_q`. -/
lemma zf_ti_mul {R : Type*} [CommRing R] (q : R) {m i : ℕ} (hi : 1 ≤ i) (hm : 2 * i ≤ m) :
    zf_ti m i q * (1 - q ^ i) =
      (1 - q ^ m) * (q ^ (i ^ 2 - i) * qChoose q (m - 1 - i) (i - 1)) := by
  have h := zf_qChoose_succ_mul_one_sub q (N := m - 1 - i) (k := i - 1) (by omega)
  rw [show m - 1 - i + 1 = m - i by omega, show i - 1 + 1 = i by omega] at h
  have e1 : q ^ (i ^ 2) = q ^ (i ^ 2 - i) * q ^ i := by
    rw [← pow_add]; congr 1; have : i ≤ i ^ 2 := by nlinarith
    omega
  have e2 : q ^ m = q ^ i * q ^ (m - i) := by rw [← pow_add]; congr 1; omega
  rw [zf_ti, e1, e2]
  linear_combination (q ^ (i ^ 2 - i) * q ^ i) * h

/-- Lucas: `C(A pʲ + pʲ − 1, B pʲ + pʲ − 1) ≡ C(A, B) (mod p)`. -/
lemma zf_lucas (p : ℕ) [Fact p.Prime] (A B : ℕ) : ∀ j : ℕ,
    (A * p ^ j + (p ^ j - 1)).choose (B * p ^ j + (p ^ j - 1)) ≡ A.choose B [MOD p]
  | 0 => by simp [Nat.ModEq.refl]
  | j + 1 => by
    have hp := (Fact.out : p.Prime)
    have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
    have e : ∀ C, C * p ^ (j + 1) + (p ^ (j + 1) - 1) = p * (C * p ^ j + (p ^ j - 1)) + (p - 1) :=
      fun C ↦ by
        zify [hpj, Nat.one_le_pow (j + 1) p hp.pos, hp.one_le]; ring
    rw [e, e]
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    have hp1 := hp.one_lt
    have h1 : ∀ n, (p * n + (p - 1)) % p = p - 1 := fun n ↦ by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : ∀ n, (p * n + (p - 1)) / p = n := fun n ↦ by
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [h1, h1, h2, h2, Nat.choose_self, one_mul]
    exact zf_lucas p A B j

lemma zf_sum_trunc {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n N : ℕ} (hn : n ≤ N)
    (h : ∀ i, n ≤ i → i < N → f i = 0) : ∑ i ∈ range N, f i = ∑ i ∈ range n, f i := by
  rw [← sum_range_add_sum_Ico _ hn, sum_eq_zero (fun i hi ↦ h i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2),
    add_zero]

/-- **Lemma P309 (a)** in the form used by Lemma P334 (3):
`tr N_m(x; q) − 1 = Σ_{i=1}^{(m−1)/2} t_i(q) xⁱ` for odd `m`, any `q`, `x` in a field. -/
lemma zf_trace_ti {K : Type*} [Field K] (q x : K) {m : ℕ} (hm : Odd m) :
    (zf_Mf q x 0 m).trace - 1 =
      ∑ j ∈ range ((m - 1) / 2), x ^ (j + 1) * zf_ti m (j + 1) q := by
  obtain ⟨d, rfl⟩ := hm
  rw [zf_Mf_entries, trace_fin_two_of]
  have hS : zf_P q x 0 1 (2 * d + 1 + 1) = zf_S q x (2 * d + 1) := rfl
  have hSt : ∑ i ∈ range (2 * d + 1), zf_a q x (2 * d + 1) (i + 1) =
      ∑ i ∈ range d, zf_a q x (2 * d + 1) (i + 1) :=
    zf_sum_trunc (fun i ↦ zf_a q x (2 * d + 1) (i + 1)) (by omega) fun i hi _ ↦ by
      simp only [zf_a]; rw [qChoose_eq_zero_of_lt (by omega), mul_zero]
  rw [hS, zf_S_sum q x (2 * d + 1) (2 * d + 2) (by omega), sum_range_succ', zf_a_zero, hSt]
  rw [show (2 * d + 1 - 1) / 2 = d by omega]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [zf_P]
  have hT : zf_P q x 1 0 (2 * d + 1) = zf_T q x (2 * d - 1 + 1) := by
    simp only [zf_T]; congr 1; omega
  have hTt : ∑ i ∈ range (2 * d), x ^ (i + 1) * q ^ (i ^ 2 + i) * qChoose q (2 * d - 1 - i) i =
      ∑ i ∈ range d, x ^ (i + 1) * q ^ (i ^ 2 + i) * qChoose q (2 * d - 1 - i) i :=
    zf_sum_trunc (fun i ↦ x ^ (i + 1) * q ^ (i ^ 2 + i) * qChoose q (2 * d - 1 - i) i)
      (by omega) fun i hi _ ↦ by
        rw [qChoose_eq_zero_of_lt (by omega), mul_zero]
  rw [hT, zf_T_sum, show 2 * d - 1 + 1 = 2 * d by omega, hTt]
  have e : ∑ j ∈ range d, x ^ (j + 1) * zf_ti (2 * d + 1) (j + 1) q =
      ∑ i ∈ range d, zf_a q x (2 * d + 1) (i + 1) +
        ∑ i ∈ range d, x ^ (i + 1) * q ^ (i ^ 2 + i) * qChoose q (2 * d - 1 - i) i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    rw [zf_a, zf_ti, show (j + 1) ^ 2 - (j + 1) = j ^ 2 + j by ring_nf; omega,
      show 2 * d + 1 - 1 - (j + 1) = 2 * d - 1 - j by omega, show j + 1 - 1 = j by omega]
    ring
  rw [e]; ring

variable {p : ℕ} [hp : Fact p.Prime]

/-- `(1 + π)^{p^v i₀} − 1 = π^{p^v} g` with `g(0) = i₀` in `𝔽_p[π]`. -/
lemma zf_frob_sub (v i0 : ℕ) :
    ∃ g : (ZMod p)[X], (1 + X) ^ (p ^ v * i0) - 1 = X ^ (p ^ v) * g ∧ g.eval 0 = i0 := by
  refine ⟨∑ j ∈ range i0, (1 + X ^ p ^ v) ^ j, ?_, ?_⟩
  · rw [pow_mul, add_pow_char_pow, one_pow, mul_comm]
    have := geom_sum_mul (1 + X ^ p ^ v : (ZMod p)[X]) i0
    rw [add_sub_cancel_left] at this
    exact this.symm
  · simp [eval_finsetSum]

/-- **Lemma P334 (3)**, coefficientwise: for `1 ≤ i ≤ (pᵃ − 1)/2`, in `𝔽_p[π]`,
`t_i(1 + π) ≡ k^{−1} C(p − 1 − k, k − 1) π^{φ(pᵃ)}` if `i = k p^{a−1}`, and `≡ 0` otherwise,
modulo `π^{φ(pᵃ)+1}`. -/
theorem zf_P334_3_coeff {a : ℕ} (ha : 1 ≤ a) {i : ℕ} (hi1 : 1 ≤ i)
    (hid : i ≤ (p ^ a - 1) / 2) :
    X ^ (p ^ a - p ^ (a - 1) + 1) ∣ zf_ti (p ^ a) i (1 + X : (ZMod p)[X]) -
      (if p ^ (a - 1) ∣ i then C (((i / p ^ (a - 1) : ℕ) : ZMod p)⁻¹ *
        ((p - 1 - i / p ^ (a - 1)).choose (i / p ^ (a - 1) - 1) : ZMod p)) *
        X ^ (p ^ a - p ^ (a - 1)) else 0) := by
  have hpp := hp.out
  have hpa : p ^ (a - 1) * p = p ^ a := by rw [← pow_succ]; congr 1; omega
  obtain ⟨v, i0, hi0, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p hpp.ne_one
  have hi0pos : 0 < i0 := Nat.pos_of_ne_zero fun h ↦ hi0 (h ▸ dvd_zero p)
  have hlt : p ^ v * i0 < p ^ a := by
    have : 2 * (p ^ v * i0) ≤ p ^ a - 1 := by omega
    omega
  have hva : v < a := by
    by_contra h
    have : p ^ a ≤ p ^ v := Nat.pow_le_pow_right hpp.pos (by omega)
    have : p ^ v ≤ p ^ v * i0 := Nat.le_mul_of_pos_right _ hi0pos
    omega
  obtain ⟨g, hg, hg0⟩ := zf_frob_sub (p := p) v i0
  have hm : 1 - (1 + X : (ZMod p)[X]) ^ p ^ a = -X ^ p ^ a := by
    rw [add_pow_char_pow, one_pow]; ring
  have key := zf_ti_mul (1 + X : (ZMod p)[X]) (m := p ^ a) hi1 (by omega)
  set t := zf_ti (p ^ a) (p ^ v * i0) (1 + X : (ZMod p)[X])
  set W := (1 + X : (ZMod p)[X]) ^ ((p ^ v * i0) ^ 2 - p ^ v * i0) *
    qChoose (1 + X) (p ^ a - 1 - p ^ v * i0) (p ^ v * i0 - 1)
  have hpv : p ^ v ≤ p ^ a := Nat.pow_le_pow_right hpp.pos hva.le
  have hXa : (X : (ZMod p)[X]) ^ p ^ a = X ^ p ^ v * X ^ (p ^ a - p ^ v) := by
    rw [← pow_add]; congr 1; omega
  have htg : t * g = X ^ (p ^ a - p ^ v) * W := by
    have e : 1 - (1 + X : (ZMod p)[X]) ^ (p ^ v * i0) = -(X ^ p ^ v * g) := by
      rw [← hg]; ring
    rw [e, hm, hXa] at key
    refine mul_left_cancel₀ (pow_ne_zero (p ^ v) X_ne_zero) ?_
    linear_combination -key
  have hXg : ¬ X ∣ g := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, hg0, ZMod.natCast_eq_zero_iff]; exact hi0
  have hdvd : X ^ (p ^ a - p ^ v) ∣ t :=
    prime_X.pow_dvd_of_dvd_mul_right _ hXg ⟨W, htg⟩
  by_cases hv : v = a - 1
  · subst hv
    have hdiv : p ^ (a - 1) ∣ p ^ (a - 1) * i0 := dvd_mul_right _ _
    simp only [hdiv, ite_true]
    rw [Nat.mul_div_cancel_left _ (pow_pos hpp.pos _)]
    obtain ⟨w, hw⟩ := hdvd
    have hwg : w * g = W := by
      refine mul_left_cancel₀ (pow_ne_zero (p ^ a - p ^ (a - 1)) X_ne_zero) ?_
      rw [← htg, hw]; ring
    have hW0 : W.eval 0 = ((p ^ a - 1 - p ^ (a - 1) * i0).choose (p ^ (a - 1) * i0 - 1) :
        ZMod p) := by
      simp only [W, eval_mul, eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow, one_mul]
      rw [← coe_evalRingHom, map_qChoose]
      simp [zf_qChoose_one]
    have hluc : ((p ^ a - 1 - p ^ (a - 1) * i0).choose (p ^ (a - 1) * i0 - 1) : ZMod p) =
        ((p - 1 - i0).choose (i0 - 1) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      have hik : 2 * i0 < p := by
        by_contra h
        have : p ^ (a - 1) * p ≤ p ^ (a - 1) * (2 * i0) := Nat.mul_le_mul_left _ (by omega)
        rw [hpa, show p ^ (a - 1) * (2 * i0) = 2 * (p ^ (a - 1) * i0) by ring] at this
        omega
      have hL := Nat.one_le_pow (a - 1) p hpp.pos
      convert zf_lucas p (p - 1 - i0) (i0 - 1) (a - 1) using 2
      · rw [← hpa]
        zify [hL, hpp.one_le, show i0 ≤ p - 1 by omega, show 1 ≤ p ^ (a - 1) * p by nlinarith,
          show p ^ (a - 1) * i0 ≤ p ^ (a - 1) * p - 1 by
            have : p ^ (a - 1) * i0 < p ^ (a - 1) * p := Nat.mul_lt_mul_of_pos_left
              (by omega) (by omega)
            omega,
          show 1 ≤ p ^ (a - 1) * i0 by nlinarith]
        ring
      · zify [hL, show 1 ≤ i0 by omega, show 1 ≤ p ^ (a - 1) * i0 by nlinarith]; ring
    have hi0K : (i0 : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hi0
    have hw0 : w.coeff 0 = (i0 : ZMod p)⁻¹ * ((p - 1 - i0).choose (i0 - 1) : ZMod p) := by
      have := congrArg (eval 0) hwg
      rw [eval_mul, hg0, hW0, hluc] at this
      rw [coeff_zero_eq_eval_zero, ← this]; field_simp
    rw [hw, ← hw0, show X ^ (p ^ a - p ^ (a - 1)) * w -
      C (w.coeff 0) * X ^ (p ^ a - p ^ (a - 1)) =
      X ^ (p ^ a - p ^ (a - 1)) * (w - C (w.coeff 0)) by ring, pow_succ]
    exact mul_dvd_mul_left _ X_dvd_sub_C
  · have hndiv : ¬ p ^ (a - 1) ∣ p ^ v * i0 := by
      rintro ⟨c, hc⟩
      have hv' : v < a - 1 := by omega
      have : p ^ (a - 1) = p ^ v * p ^ (a - 1 - v) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc] at hc
      have := Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos v) hc
      exact hi0 (this ▸ (dvd_pow_self p (by omega)).mul_right c)
    simp only [hndiv, ite_false, sub_zero]
    refine (pow_dvd_pow X ?_).trans hdvd
    have : p ^ v < p ^ (a - 1) := Nat.pow_lt_pow_right hpp.one_lt (by omega)
    have : p ^ (a - 1) ≤ p ^ a := Nat.pow_le_pow_right hpp.pos (by omega)
    omega

/-- **Lemma P334 (3)** (Lucas trace congruence): for an odd prime `p` and `a ≥ 1`,
`tr N_{pᵃ}(x; q) − 1 = Σ_{i=1}^{(pᵃ−1)/2} t_i(q) xⁱ` with `t_i ∈ ℤ[q]`, and in `𝔽_p[π]`, for
`q = 1 + π`, `t_i(1 + π) ≡ k^{−1} C(p − 1 − k, k − 1) π^{φ(pᵃ)}` if `i = k p^{a−1}` and `≡ 0`
otherwise, modulo `π^{φ(pᵃ)+1}`. -/
theorem zf_P334_3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℕ} (ha : 1 ≤ a) :
    (∀ {K : Type} [Field K] (q x : K), (zf_Mf q x 0 (p ^ a)).trace - 1 =
      ∑ j ∈ range ((p ^ a - 1) / 2), x ^ (j + 1) * zf_ti (p ^ a) (j + 1) q) ∧
    ∀ i, 1 ≤ i → i ≤ (p ^ a - 1) / 2 →
      X ^ (p ^ a - p ^ (a - 1) + 1) ∣ zf_ti (p ^ a) i (1 + X : (ZMod p)[X]) -
        (if p ^ (a - 1) ∣ i then C (((i / p ^ (a - 1) : ℕ) : ZMod p)⁻¹ *
          ((p - 1 - i / p ^ (a - 1)).choose (i / p ^ (a - 1) - 1) : ZMod p)) *
          X ^ (p ^ a - p ^ (a - 1)) else 0) :=
  ⟨fun q x ↦ zf_trace_ti q x ((Nat.Prime.odd_of_ne_two Fact.out hp2).pow),
    fun _ hi1 hid ↦ zf_P334_3_coeff ha hi1 hid⟩

end P334three


section Thm267

local notation "𝒪" => integralClosure ℤ ℂ

lemma zf_Q_one {R : Type*} [CommRing R] (q : R) : zf_Q 1 q = 1 ∧ zf_Qs 1 q = 1 := by
  constructor <;> simp [zf_Q, zf_Qs, zf_cQ]

open Classical in
/-- Theorem 267, case `p ≥ 7`: `Q_{pᵃ}` and `Q*_{pᵃ}` are coprime. -/
theorem zf_thm267_7 {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ a)) : IsCoprime (zf_Q (p ^ a) ζ) (zf_Qs (p ^ a) ζ) := by
  obtain ⟨𝔓, h𝔓, hpP⟩ := zf_exists_P hp
  have hr : ¬ p ∣ 1 := fun h ↦ hp.one_lt.ne' (Nat.dvd_one.1 h)
  have h := (zf_thm268_4 𝔓 hp hp7 hr odd_one le_rfl (ζp := ζ) (by rwa [mul_one])
    IsPrimitiveRoot.one hζ.pow_eq_one (one_mul ζ).symm hpP
    (by rw [(zf_Q_one _).1]; exact isCoprime_one_left)
    (by rw [(zf_Q_one _).1, (zf_Q_one _).2, EuclideanDomain.gcd_one_left, natDegree_one]
        simp)).1 (by norm_num)
  rwa [mul_one] at h

/-- Theorem 267, case `m = 3`: `Q_3 = Q*_3 = u + 1`. -/
theorem zf_thm267_3 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    zf_Q 3 ζ = X + 1 ∧ zf_Qs 3 ζ = X + 1 := zf_Q3 hζ.pow_eq_one

/-- Theorem 267, case `m = 5`: `Q_5 = Q*_5 = (u − η)(u − η⁻¹)`. -/
theorem zf_thm267_5 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    zf_Q 5 ζ = (X - C (ζ ^ 3)) * (X - C (ζ ^ 3)⁻¹) ∧
      zf_Qs 5 ζ = (X - C (ζ ^ 3)) * (X - C (ζ ^ 3)⁻¹) := by
  have h : (ζ ^ 3)⁻¹ = ζ ^ 2 := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_add]; exact hζ.pow_eq_one
  rw [h]; exact zf_Q5 hζ

end Thm267

section LemmaP334

local notation "𝒪" => integralClosure ℤ ℂ

/-- **Lemma P334** (v246). Let `m ≥ 3` be odd and `ζ` a primitive `m`-th root of unity,
`d = (m − 1)/2`, `η = ζ^{(m+1)/2}`.
(1) Every `c_i` is real and lies in `ℤ[ζ + ζ⁻¹]`, with `c_0 = c_d = 1`; `Q_m`, `Q*_m` are monic
of degree `d` with constant term `1`. Every zero `z` of `A(h/m; z)` on `|z| = 1` gives a
unit-circle common root `u = η/z` of `Q_m` and `Q*_m`.
(2) For `m = pᵃ r` (`p` odd prime, `p ∤ r`), `ζ_m = ζ_r ζ_{pᵃ}`, and a prime `𝔓` above `p`:
`Q_m ≡ (1 + 4u^r)^{(pᵃ−1)/2} Q_r(u; ζ_r)` and `Q*_m ≡ (u^r + 4)^{(pᵃ−1)/2} Q*_r(u; ζ_r)` mod `𝔓`.
(3) For an odd prime `p` and `a ≥ 1`, with `q = 1 + π` in `𝔽_p[π][x]`,
`tr N_{pᵃ}(x; 1 + π) − 1 ≡ π^{(p−1)p^{a−1}} Σ_{k=1}^{(p−1)/2} k⁻¹ C(p − 1 − k, k − 1) x^{k p^{a−1}}`
modulo `π^{(p−1)p^{a−1}+1}`.

Scope: over `ℂ`. `A(h/m; z)` is `W_0` with the cyclic data `w² + w = z^{−m}`, `y^m = w` of
Theorem 245. In (2) the primes are primes `𝔓` of the ring `ℤ̄` of algebraic integers, and the
congruence is stated coefficientwise (`zf_inP 𝔓`); every prime `𝔭` of `ℤ[ζ_m]` above `p` is
`𝔓 ∩ ℤ[ζ_m]` for some such `𝔓` (lying over), and an element of `ℤ[ζ_m]` lies in `𝔭` iff it lies
in `𝔓`. `ζ_{pᵃ}` is only required to satisfy `ζ_{pᵃ}^{pᵃ} = 1`. The convention `Q_1 = Q*_1 = 1`
is the definition at `r = 1`. In (3) the trace is `S_m + T_{m−1}` of `zf_Mf`, written as
`Σ_{i=1}^{d} t_i(q) xⁱ` with `t_i ∈ ℤ[q]` over any field (Lemma P309 (a)), and the congruence is
stated for each coefficient `t_i(1 + π)` in `𝔽_p[π]`. Lemma P309 and Theorem 245 (c) enter as
the formalised `zf_S_add_T`, `zf_det_root`, `zf_T_sum`, `zf_S_sum` and `zf_thm245_c`.

[formalises: v246 Lemma P334] -/
theorem lemmaP334 :
    (∀ {m : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ m → Odd m →
      (∀ i ≤ (m - 1) / 2, starRingEnd ℂ (zf_cQ m ζ i) = zf_cQ m ζ i ∧
        zf_cQ m ζ i ∈ Algebra.adjoin ℤ {ζ + ζ⁻¹}) ∧
      zf_cQ m ζ 0 = 1 ∧ zf_cQ m ζ ((m - 1) / 2) = 1 ∧
      (zf_Q m ζ).Monic ∧ (zf_Q m ζ).natDegree = (m - 1) / 2 ∧ (zf_Q m ζ).eval 0 = 1 ∧
      (zf_Qs m ζ).Monic ∧ (zf_Qs m ζ).natDegree = (m - 1) / 2 ∧ (zf_Qs m ζ).eval 0 = 1 ∧
      ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w → zf_Wc m ζ z y 0 = 0 →
        ‖ζ ^ ((m + 1) / 2) / z‖ = 1 ∧
        (zf_Q m ζ).eval (ζ ^ ((m + 1) / 2) / z) = 0 ∧
        (zf_Qs m ζ).eval (ζ ^ ((m + 1) / 2) / z) = 0) ∧
    (∀ (𝔓 : Ideal 𝒪) [𝔓.IsPrime] {p a r : ℕ}, p.Prime → p ≠ 2 → ¬ p ∣ r → Odd r →
      ∀ {ζ ζr ζp : ℂ}, IsPrimitiveRoot ζr r → ζp ^ p ^ a = 1 → ζ = ζr * ζp → zf_inP 𝔓 p →
      ∀ i : ℕ,
        zf_inP 𝔓 ((zf_Q (p ^ a * r) ζ -
          (1 + 4 * X ^ r) ^ ((p ^ a - 1) / 2) * zf_Q r ζr).coeff i) ∧
        zf_inP 𝔓 ((zf_Qs (p ^ a * r) ζ -
          (X ^ r + 4) ^ ((p ^ a - 1) / 2) * zf_Qs r ζr).coeff i)) ∧
    (∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {a : ℕ}, 1 ≤ a →
      (∀ {K : Type} [Field K] (q x : K), (zf_Mf q x 0 (p ^ a)).trace - 1 =
        ∑ j ∈ range ((p ^ a - 1) / 2), x ^ (j + 1) * zf_ti (p ^ a) (j + 1) q) ∧
      ∀ i, 1 ≤ i → i ≤ (p ^ a - 1) / 2 →
        X ^ (p ^ a - p ^ (a - 1) + 1) ∣ zf_ti (p ^ a) i (1 + X : (ZMod p)[X]) -
          (if p ^ (a - 1) ∣ i then C (((i / p ^ (a - 1) : ℕ) : ZMod p)⁻¹ *
            ((p - 1 - i / p ^ (a - 1)).choose (i / p ^ (a - 1) - 1) : ZMod p)) *
            X ^ (p ^ a - p ^ (a - 1)) else 0)) := by
  refine ⟨fun {m ζ} hζ hodd ↦ ?_, fun 𝔓 _ _ _ _ hp hp2 hr hrodd _ _ _ hζr hζp hζ hpP i ↦
    zf_P334_2 𝔓 hp hp2 hr hrodd hζr hζp hζ hpP i, fun hp2 _ ha ↦ zf_P334_3 hp2 ha⟩
  have hm := hodd.pos
  obtain ⟨h1, h0', htop, hW⟩ := zf_P334_1 hζ hodd
  have hQd : (zf_Q m ζ).natDegree = (m - 1) / 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (zf_Q_natDegree_le m ζ) (by
      rw [zf_Q_coeff]; simp [htop])
  have hQsd : (zf_Qs m ζ).natDegree = (m - 1) / 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (zf_Qs_natDegree_le m ζ) (by
      rw [zf_Qs_coeff]; simp [h0'])
  refine ⟨fun i hi ↦ ⟨(h1 i hi).1, zf_cQ_realsub hζ hodd hi⟩, h0', htop,
    zf_Q_monic hζ.pow_eq_one hodd, hQd, zf_Q_eval_zero m ζ, zf_Qs_monic m ζ, hQsd, ?_,
    fun {z w y} hz hw hy hW0 ↦ ⟨?_, hW hz hw hy hW0⟩⟩
  · rw [← coeff_zero_eq_eval_zero, zf_Qs_coeff]; simp [htop]
  · rw [norm_div, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, hz, div_one]

end LemmaP334

end MockTheta.Z2
