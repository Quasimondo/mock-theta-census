module

public import MockTheta.Z2Reduce
public import MockTheta.Z2Cyclic
public import MockTheta.LemmaP135
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Algebra.CharP.Lemmas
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

end MockTheta.Z2
