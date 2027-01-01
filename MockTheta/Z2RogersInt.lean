module

public import MockTheta.Z2Rogers
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# v261 Corollary 125 (1), (2): no zero of `𝒲_{[h]}` on the unit circle for `h = ℓ^a`, `3ℓ^a`

The argument of Theorem 293 for the cofactors `r = 1` and `r = 3`, made elementary: a zero `T`
on `|T| = 1` and `1/T` are algebraic integers (roots of monic reversed polynomials, using
`T̄ = 1/T`); modulo `ℓ` (through `(x + y)^{ℓ^a} ≡ x^{ℓ^a} + y^{ℓ^a}`) the equation `𝒲 = 0` then
forces `1/ℓ` (for `r = 1`), resp. `2^{ℓ^a}/ℓ` (for `r = 3`, where `R₃ = −2`) to be an algebraic
integer, which it is not.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.Z2

/-! ### Algebraic integers -/

/-- A root of `x^d + Σ_{i<d} a_i x^i` with integral `a_i`, `d ≥ 1`, is integral. -/
lemma zf_int_root {d : ℕ} (hd : d ≠ 0) (a : ℕ → ℂ) (ha : ∀ i, IsIntegral ℤ (a i)) {x : ℂ}
    (hx : x ^ d + ∑ i ∈ range d, a i * x ^ i = 0) : IsIntegral ℤ x := by
  set q : ℂ[X] := ∑ i ∈ range d, C (a i) * X ^ i
  have hq : q.degree < d := by
    rw [← mem_degreeLT]
    exact Submodule.sum_mem _ fun i hi ↦ mem_degreeLT.2 <| (degree_C_mul_X_pow_le _ _).trans_lt
      (by exact_mod_cast mem_range.1 hi)
  have hmon : (X ^ d + q).Monic := monic_X_pow_add hq
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff hmon ?_ ?_ ?_
  · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    exact hd
  · simp only [q, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [hx]; exact isIntegral_zero
  · intro i
    simp only [q, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    refine IsIntegral.add (by split_ifs <;> simp [isIntegral_one, isIntegral_zero]) ?_
    refine IsIntegral.sum _ fun j _ ↦ ?_
    split_ifs
    · exact ha j
    · exact isIntegral_zero

/-- `N/ℓ` is not an algebraic integer if `ℓ ∤ N`. -/
lemma zf_not_int {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : ¬ ℓ ∣ N) : ¬ IsIntegral ℤ ((N : ℂ) / ℓ) := by
  intro hi
  obtain ⟨k, hk⟩ : (N : ℂ) / ℓ ∈ Set.range Int.cast := by
    rw [← hi.mem_range_ratCast_iff]; exact ⟨(N : ℚ) / ℓ, by push_cast; rfl⟩
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  have : ((k * ℓ : ℤ) : ℂ) = ((N : ℤ) : ℂ) := by push_cast; rw [hk]; field_simp
  have : k * ℓ = N := by exact_mod_cast this
  exact hN (Int.natCast_dvd_natCast.1 ⟨k, by rw [← this]; ring⟩)

/-- `(x + y)^{ℓ^a} = x^{ℓ^a} + y^{ℓ^a} + ℓ r` with `r` integral, for integral `x`, `y`. -/
lemma zf_frob {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) {x y : ℂ} (hx : IsIntegral ℤ x)
    (hy : IsIntegral ℤ y) :
    ∃ r : ℂ, IsIntegral ℤ r ∧ (x + y) ^ ℓ ^ a = x ^ ℓ ^ a + y ^ ℓ ^ a + ℓ * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (R := integralClosure ℤ ℂ) hℓ ⟨x, hx⟩ ⟨y, hy⟩ a
  refine ⟨x * y * r, (hx.mul hy).mul r.2, ?_⟩
  have := congrArg Subtype.val hr
  simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_mul] at this
  rw [this, show ((ℓ : integralClosure ℤ ℂ) : ℂ) = ℓ from rfl]; ring

lemma zf_c_int {p : ℂ} (hp : IsIntegral ℤ p) (n : ℕ) : IsIntegral ℤ (zf_c p n) := by
  refine ((isIntegral_one.neg.pow _).mul (hp.pow _)).mul ?_
  exact IsIntegral.prod _ fun i _ ↦ isIntegral_one.sub (hp.mul ((hp.pow 2).pow i))

/-! ### Zeros on the circle are units -/

variable {h : ℕ} {p : ℂ}

lemma zf_W_map (f : ℂ →+* ℂ) (T : ℂ) : f (zf_W h p T) = zf_W h (f p) (f T) := by
  simp [zf_W, zf_c, map_sum, map_qPochhammer]

/-- A zero `T` of `𝒲_{[h]}(·; p)` is nonzero and `1/T` is integral (`h ≥ 3`). -/
lemma zf_inv_int (hp : IsIntegral ℤ p) (h3 : 3 ≤ h) {T : ℂ} (hT : zf_W h p T = 0) :
    T ≠ 0 ∧ IsIntegral ℤ T⁻¹ := by
  set d := (h - 1) / 2
  have hd : d ≠ 0 := by omega
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [zf_W, sum_range_succ'] at hT
    simp [zf_c_zero] at hT
  refine ⟨hT0, zf_int_root hd (fun i ↦ zf_c p (d - i)) (fun i ↦ zf_c_int hp _) ?_⟩
  have e : T⁻¹ ^ d * zf_W h p T = ∑ n ∈ range (d + 1), zf_c p (d - n) * T⁻¹ ^ n := by
    rw [zf_W, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn : n ≤ d := by rw [mem_range] at hn; omega
    rw [show d + 1 - 1 - n = d - n by omega]
    have e : T⁻¹ ^ d = T⁻¹ ^ n * T⁻¹ ^ (d - n) := by rw [← pow_add]; congr 1; omega
    rw [e, inv_pow, inv_pow]
    field_simp
  rw [hT, mul_zero, sum_range_succ, Nat.sub_self, zf_c_zero, one_mul] at e
  rw [← e.symm, add_comm]

/-- On `|T| = 1`: `𝒲_{[h]}(T; p) = 0` gives `𝒲_{[h]}(T⁻¹; p⁻¹) = 0`. -/
lemma zf_W_conj (hp : ‖p‖ = 1) {T : ℂ} (hTn : ‖T‖ = 1) (hT : zf_W h p T = 0) :
    zf_W h p⁻¹ T⁻¹ = 0 := by
  have hc : ∀ z : ℂ, ‖z‖ = 1 → (starRingEnd ℂ) z = z⁻¹ := fun z hz ↦ by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have := zf_W_map (h := h) (p := p) (starRingEnd ℂ) T
  rw [hT, map_zero, hc p hp, hc T hTn] at this
  exact this.symm

/-- A zero on the circle of `𝒲_{[h]}(·; p)`, `p` a primitive `h`-th root of unity, `h ≥ 3`:
`T` and `1/T` are algebraic integers. -/
lemma zf_circle_int (hp : IsPrimitiveRoot p h) (h3 : 3 ≤ h) {T : ℂ} (hTn : ‖T‖ = 1)
    (hT : zf_W h p T = 0) : IsIntegral ℤ T ∧ IsIntegral ℤ T⁻¹ := by
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by omega)
  refine ⟨?_, (zf_inv_int hpi h3 hT).2⟩
  have := (zf_inv_int hpi' h3 (zf_W_conj hpn hTn hT)).2
  rwa [inv_inv] at this

/-! ### Splitting off the first terms -/

lemma zf_W_split1 (q T : ℂ) (h : ℕ) :
    zf_W h q T = 1 + (1 - q) * ∑ n ∈ range ((h - 1) / 2),
      (-1) ^ (n + 1) * q ^ ((n + 1) * (n + 2)) * (q * q ^ 2; q ^ 2)_n * T ^ (n + 1) := by
  rw [zf_W, sum_range_succ', zf_c_zero, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [zf_c, qPochhammer_succ]; ring

lemma zf_W_split2 (q T : ℂ) {h : ℕ} (h5 : 5 ≤ h) :
    zf_W h q T = 1 - q ^ 2 * (1 - q) * T + (1 - q ^ 3) * ∑ n ∈ range ((h - 1) / 2 - 1),
      (-1) ^ n * q ^ ((n + 2) * (n + 3)) * (1 - q) * (q * q ^ 2 * q ^ 2; q ^ 2)_n *
        T ^ (n + 2) := by
  rw [zf_W, show (h - 1) / 2 + 1 = (h - 1) / 2 - 1 + 1 + 1 by omega, sum_range_succ',
    sum_range_succ', zf_c_zero, mul_sum]
  have h1 : zf_c q (0 + 1) = -(q ^ 2 * (1 - q)) := by
    simp [zf_c, qPochhammer_one]
  rw [h1]
  have : ∀ n ∈ range ((h - 1) / 2 - 1), zf_c q (n + 1 + 1) * T ^ (n + 1 + 1) = (1 - q ^ 3) *
      ((-1) ^ n * q ^ ((n + 2) * (n + 3)) * (1 - q) * (q * q ^ 2 * q ^ 2; q ^ 2)_n *
        T ^ (n + 2)) := fun n _ ↦ by
    rw [zf_c, qPochhammer_succ, qPochhammer_succ]; ring
  rw [sum_congr rfl this]; ring

lemma zf_qPoch_int {a q : ℂ} (ha : IsIntegral ℤ a) (hq : IsIntegral ℤ q) (n : ℕ) :
    IsIntegral ℤ (a; q)_n :=
  IsIntegral.prod _ fun i _ ↦ isIntegral_one.sub (ha.mul (hq.pow i))

/-! ### Corollary 125 (1) and (2) -/

/-- **Corollary 125 (1)**: `h = ℓ^a`, `ℓ` an odd prime, `a ≥ 1`. -/
theorem zf_cor125_1 {ℓ a : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (ha : 0 < a) {p : ℂ}
    (hp : IsPrimitiveRoot p (ℓ ^ a)) {T : ℂ} (hTn : ‖T‖ = 1) : zf_W (ℓ ^ a) p T ≠ 0 := by
  intro hT
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have h3 : 3 ≤ ℓ ^ a := le_trans hℓ3 (Nat.le_self_pow ha.ne' ℓ)
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hTi := (zf_circle_int hp h3 hTn hT).1
  rw [zf_W_split1] at hT
  set Y := ∑ n ∈ range ((ℓ ^ a - 1) / 2),
      (-1) ^ (n + 1) * p ^ ((n + 1) * (n + 2)) * (p * p ^ 2; p ^ 2)_n * T ^ (n + 1)
  have hY : IsIntegral ℤ Y := IsIntegral.sum _ fun n _ ↦
    (((isIntegral_one.neg.pow _).mul (hpi.pow _)).mul
      (zf_qPoch_int (hpi.mul (hpi.pow 2)) (hpi.pow 2) n)).mul (hTi.pow _)
  obtain ⟨r, hr, hfr⟩ := zf_frob hℓ a isIntegral_one hpi.neg
  have hodd : Odd (ℓ ^ a) := (hℓ.odd_of_ne_two hℓ2).pow
  rw [one_pow, hodd.neg_pow, hp.pow_eq_one, ← sub_eq_add_neg, add_neg_cancel, zero_add] at hfr
  have h1 : (1 : ℂ) = ((1 - p) * (-Y)) ^ ℓ ^ a := by
    rw [show (1 - p) * -Y = 1 by linear_combination -hT, one_pow]
  rw [mul_pow, hfr] at h1
  apply zf_not_int hℓ.ne_zero (N := 1) (hℓ.not_dvd_one)
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  rw [show ((1 : ℕ) : ℂ) / ℓ = r * (-Y) ^ ℓ ^ a by
    rw [Nat.cast_one, div_eq_iff hℓ0, h1]; ring]
  exact hr.mul (hY.neg.pow _)

/-- **Corollary 125 (2)**: `h = 3ℓ^a`, `ℓ ≥ 5` prime, `a ≥ 1` (`R₃ = −2`). -/
theorem zf_cor125_2 {ℓ a : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (ha : 0 < a) {p : ℂ}
    (hp : IsPrimitiveRoot p (3 * ℓ ^ a)) {T : ℂ} (hTn : ‖T‖ = 1) :
    zf_W (3 * ℓ ^ a) p T ≠ 0 := by
  intro hT
  set L := ℓ ^ a with hL
  have hL5 : 5 ≤ L := le_trans hℓ5 (Nat.le_self_pow ha.ne' ℓ)
  have h15 : 5 ≤ 3 * L := by omega
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hpn : ‖p‖ = 1 := hp.norm'_eq_one (by omega)
  obtain ⟨hTi, hTi'⟩ := zf_circle_int hp (by omega) hTn hT
  have hT' := zf_W_conj hpn hTn hT
  have hT0 : T ≠ 0 := by rintro rfl; simp at hTn
  rw [zf_W_split2 _ _ h15] at hT hT'
  -- the two remainders
  have hX : ∀ q t : ℂ, IsIntegral ℤ q → IsIntegral ℤ t → IsIntegral ℤ
      (∑ n ∈ range ((3 * L - 1) / 2 - 1), (-1) ^ n * q ^ ((n + 2) * (n + 3)) * (1 - q) *
        (q * q ^ 2 * q ^ 2; q ^ 2)_n * t ^ (n + 2)) := fun q t hq ht ↦
    IsIntegral.sum _ fun n _ ↦ (((((isIntegral_one.neg.pow _).mul (hq.pow _)).mul
      (isIntegral_one.sub hq)).mul (zf_qPoch_int ((hq.mul (hq.pow 2)).mul (hq.pow 2))
        (hq.pow 2) n))).mul (ht.pow _)
  set X := ∑ n ∈ range ((3 * L - 1) / 2 - 1), (-1) ^ n * p ^ ((n + 2) * (n + 3)) * (1 - p) *
        (p * p ^ 2 * p ^ 2; p ^ 2)_n * T ^ (n + 2)
  set X' := ∑ n ∈ range ((3 * L - 1) / 2 - 1), (-1) ^ n * p⁻¹ ^ ((n + 2) * (n + 3)) *
        (1 - p⁻¹) * (p⁻¹ * p⁻¹ ^ 2 * p⁻¹ ^ 2; p⁻¹ ^ 2)_n * T⁻¹ ^ (n + 2)
  have hXi : IsIntegral ℤ X := hX p T hpi hTi
  have hXi' : IsIntegral ℤ X' := hX p⁻¹ T⁻¹ hpi' hTi'
  set u := p⁻¹
  set v := T⁻¹
  have hu : p * u = 1 := mul_inv_cancel₀ hp0
  have hv : T * v = 1 := mul_inv_cancel₀ hT0
  -- `2 = (1 + p + p²) Z`
  set E := 1 - p ^ 3
  have hA : 1 + E * X = p ^ 2 * (1 - p) * T := by linear_combination hT
  have hB : 1 + (1 - u ^ 3) * X' = u ^ 2 * (1 - u) * v := by linear_combination hT'
  have hE' : 1 - u ^ 3 = -u ^ 3 * E := by
    linear_combination (-((p * u) ^ 2 + p * u + 1)) * hu
  have hAB : (1 + E * X) * (1 + (1 - u ^ 3) * X') = (1 - p) * (1 - u) := by
    rw [hA, hB]
    linear_combination (1 - p) * (1 - u) * ((p * u) ^ 2 * hv + (p * u + 1) * hu)
  rw [hE'] at hAB
  set Z := u + (1 - p) * (X - u ^ 3 * X' - u ^ 3 * E * X * X')
  have hZ : IsIntegral ℤ Z := hpi'.add ((isIntegral_one.sub hpi).mul
    ((hXi.sub ((hpi'.pow 3).mul hXi')).sub
      ((((hpi'.pow 3).mul (isIntegral_one.sub (hpi.pow 3))).mul hXi).mul hXi')))
  have h2 : (2 : ℂ) = (1 + p + p ^ 2) * Z := by
    linear_combination (-1) * hAB - (2 + p) * hu
  -- `(1 + p + p²)^L = ℓ r`
  obtain ⟨r1, hr1, hf1⟩ := zf_frob hℓ a (isIntegral_one.add hpi) (hpi.pow 2)
  obtain ⟨r2, hr2, hf2⟩ := zf_frob hℓ a isIntegral_one hpi
  set ρ := p ^ L
  have hρ3 : ρ ^ 3 = 1 := by rw [← pow_mul, mul_comm, hp.pow_eq_one]
  have hρ1 : ρ ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hρ : 1 + ρ + ρ ^ 2 = 0 := by
    have : (ρ - 1) * (1 + ρ + ρ ^ 2) = 0 := by linear_combination hρ3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hρ1)
  have hpow : (1 + p + p ^ 2) ^ L = ℓ * (r1 + r2) := by
    rw [hf1, hf2, one_pow, ← pow_mul, mul_comm 2 L, pow_mul]
    change 1 + ρ + ℓ * r2 + ρ ^ 2 + ℓ * r1 = _
    linear_combination hρ
  have h2L : ((2 ^ L : ℕ) : ℂ) = ℓ * ((r1 + r2) * Z ^ L) := by
    push_cast
    rw [h2, mul_pow, hpow]; ring
  apply zf_not_int hℓ.ne_zero (N := 2 ^ L)
  · intro hd
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow hd)
    omega
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  rw [h2L, mul_div_cancel_left₀ _ hℓ0]
  exact (hr1.add hr2).mul (hZ.pow _)

/-- **Corollary 125 (1), (2)** (v261): `𝒲_{[h]}(T; p) ≠ 0` for `|T| = 1` and every primitive
`h`-th root of unity `p`, when (1) `h = ℓ^a`, `ℓ` an odd prime, `a ≥ 1`, or (2) `h = 3ℓ^a`,
`ℓ ≥ 5` prime, `a ≥ 1`.

Scope: cases (1) and (2) only; (3) needs the exact norms `N₅ = 29²`, `N₇ = 2⁶·338687²` and (4) a
finite-field certificate for every odd `h ≤ 9999` (computations, not formalised). Theorem 293 and
Lemma P354 are not used in general: their content for the cofactors `r = 1, 3` is proved directly
(a zero on the circle and its inverse are algebraic integers; `(x + y)^{ℓ^a} ≡ x^{ℓ^a} + y^{ℓ^a}`
modulo `ℓ`; `R₃ = −2` appears as `2 = (1 + p + p²) Z`).

[formalises: v261 Corollary 125 (1 and 2)] -/
theorem corollary125_1_2 {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha : 0 < a) {T : ℂ} (hTn : ‖T‖ = 1) :
    (ℓ ≠ 2 → ∀ p : ℂ, IsPrimitiveRoot p (ℓ ^ a) → zf_W (ℓ ^ a) p T ≠ 0) ∧
    (5 ≤ ℓ → ∀ p : ℂ, IsPrimitiveRoot p (3 * ℓ ^ a) → zf_W (3 * ℓ ^ a) p T ≠ 0) :=
  ⟨fun h2 _ hp ↦ zf_cor125_1 hℓ h2 ha hp hTn, fun h5 _ hp ↦ zf_cor125_2 hℓ h5 ha hp hTn⟩

/-! ### Corollary 127: the fifth-order `φ₀(−ζ)`, `φ₁(−ζ)` -/

/-- `φ₀(−ζ) = Σ_{k ≤ (h−1)/2} (−ζ)^{k²} (ζ; ζ²)_k` (the terminating series). -/
def zf_phi0 (h : ℕ) (ζ : ℂ) : ℂ := ∑ k ∈ range ((h - 1) / 2 + 1), (-ζ) ^ (k ^ 2) * (ζ; ζ ^ 2)_k

/-- `φ₁(−ζ) = Σ_{k ≤ (h−1)/2} (−ζ)^{(k+1)²} (ζ; ζ²)_k`. -/
def zf_phi1 (h : ℕ) (ζ : ℂ) : ℂ :=
  ∑ k ∈ range ((h - 1) / 2 + 1), (-ζ) ^ ((k + 1) ^ 2) * (ζ; ζ ^ 2)_k

/-- The series terminate: `(ζ; ζ²)_k = 0` for `k > (h − 1)/2`, `h` odd, `ζ^h = 1`. -/
lemma zf_poch_vanish {h : ℕ} (hodd : Odd h) {ζ : ℂ} (hζ : ζ ^ h = 1) {k : ℕ}
    (hk : (h - 1) / 2 < k) : (ζ; ζ ^ 2)_k = 0 := by
  rw [qPochhammer, prod_eq_zero_iff]
  refine ⟨(h - 1) / 2, mem_range.2 hk, ?_⟩
  rw [← pow_mul, ← pow_succ', show 2 * ((h - 1) / 2) + 1 = h by obtain ⟨j, rfl⟩ := hodd; omega,
    hζ, sub_self]

lemma zf_neg_pow_sq (z : ℂ) (k : ℕ) : (-z) ^ (k ^ 2) = (-1) ^ k * z ^ (k ^ 2) := by
  rw [neg_pow]
  congr 1
  rcases Nat.even_or_odd k with he | ho
  · rw [sq, pow_mul, he.neg_one_pow, one_pow]
  · rw [sq, pow_mul, ho.neg_one_pow, ho.neg_one_pow]

lemma zf_phi0_eq {ζ : ℂ} (hζ : ζ ≠ 0) (h : ℕ) : zf_phi0 h ζ = zf_W h ζ ζ⁻¹ := by
  refine sum_congr rfl fun k _ ↦ ?_
  rw [zf_c, zf_neg_pow_sq, inv_pow, show k * (k + 1) = k ^ 2 + k by ring, pow_add]
  field_simp

lemma zf_phi1_eq (ζ : ℂ) (h : ℕ) : zf_phi1 h ζ = -ζ * zf_W h ζ ζ := by
  rw [zf_phi1, zf_W, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [zf_c, zf_neg_pow_sq, pow_succ (-1 : ℂ), show (k + 1) ^ 2 = k * (k + 1) + k + 1 by ring,
    pow_succ, pow_add]
  ring

/-- **Corollary 127** (v261), for the range of Corollary 125 (1), (2): `φ₀(−ζ) ≠ 0` and
`φ₁(−ζ) ≠ 0` for every primitive root of unity `ζ` of order `h = ℓ^a` (`ℓ` an odd prime) or
`h = 3ℓ^a` (`ℓ ≥ 5` prime), `a ≥ 1`.

Scope: `φ₀(−ζ)`, `φ₁(−ζ)` are the terminating sums `zf_phi0`, `zf_phi1` (`zf_poch_vanish`: the
terms with `k > (h − 1)/2` vanish); proved from `φ₀(−ζ) = 𝒲_{[h]}(1/ζ; ζ)`,
`φ₁(−ζ) = −ζ 𝒲_{[h]}(ζ; ζ)` and Corollary 125 (1), (2). The cases (3), (4) of the range are not
formalised (see Corollary 125).

[formalises: v261 Corollary 127 (1 and 2)] -/
theorem corollary127_1_2 {ℓ a : ℕ} (hℓ : ℓ.Prime) (ha : 0 < a) {h : ℕ}
    (hh : (ℓ ≠ 2 ∧ h = ℓ ^ a) ∨ (5 ≤ ℓ ∧ h = 3 * ℓ ^ a)) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) :
    zf_phi0 h ζ ≠ 0 ∧ zf_phi1 h ζ ≠ 0 := by
  have hpos : 0 < h := by
    have := pow_pos hℓ.pos a
    rcases hh with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hpos.ne'
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hpos.ne'
  have hW : ∀ T : ℂ, ‖T‖ = 1 → zf_W h ζ T ≠ 0 := fun T hT ↦ by
    rcases hh with ⟨h2, rfl⟩ | ⟨h5, rfl⟩
    · exact (corollary125_1_2 hℓ ha hT).1 h2 ζ hζ
    · exact (corollary125_1_2 hℓ ha hT).2 h5 ζ hζ
  refine ⟨?_, ?_⟩
  · rw [zf_phi0_eq hζ0]; exact hW _ (by rw [norm_inv, hn, inv_one])
  · rw [zf_phi1_eq]
    exact mul_ne_zero (neg_ne_zero.2 hζ0) (hW _ hn)

end MockTheta.Z2

end
