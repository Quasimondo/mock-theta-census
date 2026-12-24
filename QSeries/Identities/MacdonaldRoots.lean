module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# Products over roots of unity

For `ζ` a primitive `M`-th root of unity in a field `K` and `w` a power series,
`∏_{r<M} (1 − ζ^{c+r} w) = 1 − w^M` (`prod_range_gz`). From this, the residue count behind the
constant of the Macdonald identity of type `Cₙ`: with `ζ` of order `N = 2n + 2` and `y` without
constant term,
`(1 − y)ⁿ ∏ᵢ (1 − ζ^{±2i} y) ∏_{i<k} (1 − ζ^{±i±k} y) = (1 − y^N)^{n−1} (1 − y^{n+1}) (1 + y)`
(`phi_eq`), the exponents running over `1, …, n`.
-/

@[expose] public section

open PowerSeries Finset
open Polynomial (nthRootsFinset mem_nthRootsFinset)

namespace QSeries.Macdonald

variable {K : Type*} [Field K]

/-- `1 − ζ^s y`. -/
noncomputable def gz (ζ : K) (y : K⟦X⟧) (s : ℤ) : K⟦X⟧ := 1 - C (ζ ^ s) * y

lemma prod_range_one_sub {ω : K} {M : ℕ} (hω : IsPrimitiveRoot ω M) (hM : 0 < M) (w : K⟦X⟧) :
    ∏ r ∈ range M, (1 - C (ω ^ r) * w) = 1 - w ^ M := by
  classical
  have hC : IsPrimitiveRoot (C ω : K⟦X⟧) M := hω.map_of_injective (f := C) C_injective
  have key := hC.pow_sub_pow_eq_prod_sub_mul (1 : K⟦X⟧) w hM
  rw [one_pow] at key
  rw [key]
  have himg : (range M).image (fun r ↦ (C ω : K⟦X⟧) ^ r) = nthRootsFinset M (1 : K⟦X⟧) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
      rw [mem_nthRootsFinset hM, ← pow_mul, mul_comm, pow_mul, hC.pow_eq_one, one_pow]
    · rw [hC.card_nthRootsFinset, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      exact hC.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  rw [← himg, Finset.prod_image fun a ha b hb hab ↦
    hC.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab]
  simp [map_pow]

lemma prod_range_gz {ζ : K} {M : ℕ} (hζ : IsPrimitiveRoot ζ M) (hM : 0 < M) (y : K⟦X⟧) (c : ℤ) :
    ∏ r ∈ range M, gz ζ y (c + r) = 1 - y ^ M := by
  have h0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  have := prod_range_one_sub hζ hM (C (ζ ^ c) * y)
  have hc : (ζ ^ c) ^ M = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [mul_pow, ← map_pow, hc, map_one, one_mul] at this
  rw [← this]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [gz, zpow_add₀ h0, zpow_natCast, map_mul, mul_comm (C (ζ ^ c)), mul_assoc]

lemma prod_sym {M : Type*} [CommMonoid M] {n : ℕ} (h : Fin n → Fin n → M)
    (hs : ∀ i k, h i k = h k i) :
    ∏ i, ∏ k, h i k = (∏ i, h i i) * (∏ i, ∏ k ∈ Ioi i, h i k) ^ 2 := by
  have e : ∀ i, ∏ k, h i k = h i i * (∏ k ∈ Ioi i, h i k) * ∏ k ∈ Iio i, h i k := by
    intro i
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k ↦ k < i)]
    rw [← Finset.prod_filter_mul_prod_filter_not (univ.filter fun k ↦ ¬k < i) (fun k ↦ k = i)]
    have e1 : (univ.filter fun k ↦ k < i) = Iio i := by ext; simp
    have e2 : ((univ.filter fun k ↦ ¬k < i).filter fun k ↦ k = i) = {i} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro rfl; exact ⟨lt_irrefl _, rfl⟩
    have e3 : ((univ.filter fun k ↦ ¬k < i).filter fun k ↦ ¬k = i) = Ioi i := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
      · intro h; exact ⟨not_lt.2 h.le, h.ne'⟩
    rw [e1, e2, e3, Finset.prod_singleton, mul_comm]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have e4 : ∏ i, ∏ k ∈ Iio i, h i k = ∏ i, ∏ k ∈ Ioi i, h i k := by
    rw [Finset.prod_comm' (t' := univ) (s' := fun k ↦ Ioi k) (by simp)]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ hs k i
  rw [e4, sq, mul_assoc]

section Cn

variable {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * n + 2)) (y : K⟦X⟧)
include hζ

lemma zeta_ne_zero : ζ ≠ 0 := hζ.ne_zero (by omega)

lemma zeta_pow_half : ζ ^ (n + 1) = -1 :=
  (hζ.pow (by omega) (by ring : 2 * n + 2 = (n + 1) * 2)).eq_neg_one_of_two_right

lemma zeta_zpow_add_half (c : ℤ) : ζ ^ (c + (n + 1)) = -ζ ^ c := by
  rw [zpow_add₀ (zeta_ne_zero hζ), show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zeta_pow_half hζ, mul_neg_one]

/-- `∏_{k=1}^{n} (1 − ζ^{c+k} y)(1 − ζ^{c−k} y) · (1 − ζ^{2c} y²) = 1 − y^{2n+2}`. -/
lemma prod_Q (c : ℤ) :
    (∏ k ∈ range n, gz ζ y (c + (k + 1)) * gz ζ y (c - (k + 1))) *
      (1 - C (ζ ^ (2 * c)) * y ^ 2) = 1 - y ^ (2 * n + 2) := by
  have h := prod_range_gz hζ (by omega) y (c - n)
  rw [show 2 * n + 2 = n + (1 + (n + 1)) by ring, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_one, Finset.prod_range_succ] at h
  rw [show 2 * n + 2 = n + (1 + (n + 1)) by ring, ← h, Finset.prod_mul_distrib]
  have e1 : ∏ x ∈ range n, gz ζ y (c - n + x) = ∏ k ∈ range n, gz ζ y (c - (k + 1)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.1 hk
    have e : ((n - 1 - k : ℕ) : ℤ) = n - 1 - k := by omega
    congr 1
    rw [e]; ring
  have e2 : (1 - C (ζ ^ (2 * c)) * y ^ 2) = gz ζ y (c - n + (n + 0 : ℕ)) *
      gz ζ y (c - n + (n + (1 + n) : ℕ)) := by
    rw [gz, gz]
    push_cast
    rw [show c - n + (n + (1 + n)) = c + (n + 1) by ring, zeta_zpow_add_half hζ,
      show c - n + (n + 0) = c by ring, two_mul c, zpow_add₀ (zeta_ne_zero hζ)]
    simp only [map_neg, map_mul]
    ring
  rw [e1, e2]
  have e3 : ∏ k ∈ range n, gz ζ y (c + (k + 1)) =
      ∏ x ∈ range n, gz ζ y (c - n + (n + (1 + x) : ℕ)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; ring
  rw [e3]
  ring

omit y in
lemma prod_omega (w : K⟦X⟧) :
    (∏ k ∈ range n, gz ζ w (2 * (k + 1)) * gz ζ w (-(2 * (k + 1)))) * (1 - w) ^ 2 =
      (1 - w ^ (n + 1)) ^ 2 := by
  have hω : IsPrimitiveRoot (ζ ^ 2) (n + 1) := hζ.pow (by omega) (by ring)
  have h1 := prod_range_one_sub hω (by omega) w
  have h2 := prod_range_one_sub hω.inv (by omega) w
  rw [Finset.prod_range_succ'] at h1 h2
  rw [sq (1 - w ^ (n + 1))]
  nth_rewrite 1 [← h1]
  rw [← h2, Finset.prod_mul_distrib]
  have h0 := zeta_ne_zero hζ
  have e : ∀ k : ℕ, gz ζ w (2 * (k + 1)) = 1 - C ((ζ ^ 2) ^ (k + 1)) * w ∧
      gz ζ w (-(2 * (k + 1))) = 1 - C ((ζ ^ 2)⁻¹ ^ (k + 1)) * w := by
    intro k
    constructor <;> rw [gz] <;> congr 3
    · rw [← pow_mul, ← zpow_natCast]; push_cast; ring_nf
    · rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]; push_cast; ring_nf
  simp only [e, pow_zero, map_one, one_mul]
  ring

/-- The factor of `x_i^{±1}x_k^{±1}` at `x = ζ^ρ`. -/
noncomputable def hh (y : K⟦X⟧) (ζ : K) (i k : Fin n) : K⟦X⟧ :=
  gz ζ y ((i : ℤ) + 1 + (k + 1)) * gz ζ y (-((i : ℤ) + 1 + (k + 1))) *
    (gz ζ y ((i : ℤ) + 1 - (k + 1)) * gz ζ y (-((i : ℤ) + 1 - (k + 1))))

omit hζ in
lemma hh_symm (i k : Fin n) : hh y ζ i k = hh y ζ k i := by
  rw [hh, hh, show ((i : ℤ) + 1 + (k + 1)) = (k + 1 + (i + 1)) by ring,
    show -((i : ℤ) + 1 - (k + 1)) = (k + 1 - (i + 1)) by ring,
    show ((i : ℤ) + 1 - (k + 1)) = -((k : ℤ) + 1 - (i + 1)) by ring]
  ring

/-- The product `(1 − y)ⁿ ∏ᵢ (1 − ζ^{±2i} y) ∏_{i<k} (1 − ζ^{±i±k} y)`. -/
noncomputable def phiC (y : K⟦X⟧) (ζ : K) (n : ℕ) : K⟦X⟧ :=
  (1 - y) ^ n * (∏ i : Fin n, gz ζ y (2 * ((i : ℤ) + 1)) * gz ζ y (-(2 * ((i : ℤ) + 1)))) *
    ∏ i : Fin n, ∏ k ∈ Ioi i, hh y ζ i k

omit hζ in
lemma constantCoeff_gz (hy : constantCoeff y = 0) (s : ℤ) : constantCoeff (gz ζ y s) = 1 := by
  simp [gz, hy]

theorem phi_eq (hy : constantCoeff y = 0) (hn : 0 < n) :
    phiC y ζ n = (1 - y ^ (2 * n + 2)) ^ (n - 1) * (1 - y ^ (n + 1)) * (1 + y) := by
  set E := 1 - y ^ (2 * n + 2)
  set F := 1 - y ^ (n + 1)
  set A := ∏ i : Fin n, gz ζ y (2 * ((i : ℤ) + 1)) * gz ζ y (-(2 * ((i : ℤ) + 1)))
  set B := ∏ i : Fin n, gz ζ (y ^ 2) (2 * ((i : ℤ) + 1)) * gz ζ (y ^ 2) (-(2 * ((i : ℤ) + 1)))
  set T := ∏ i : Fin n, ∏ k : Fin n, hh y ζ i k
  set S := ∏ i : Fin n, ∏ k ∈ Ioi i, hh y ζ i k
  have hA : A * (1 - y) ^ 2 = F ^ 2 := by
    rw [← prod_omega hζ y]; congr 1
    exact Fin.prod_univ_eq_prod_range (fun k ↦ gz ζ y (2 * ((k : ℤ) + 1)) *
      gz ζ y (-(2 * ((k : ℤ) + 1)))) n
  have hB : B * (1 - y ^ 2) ^ 2 = E ^ 2 := by
    rw [show E = 1 - (y ^ 2) ^ (n + 1) by rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring],
      ← prod_omega hζ (y ^ 2)]
    congr 1
    exact Fin.prod_univ_eq_prod_range (fun k ↦ gz ζ (y ^ 2) (2 * ((k : ℤ) + 1)) *
      gz ζ (y ^ 2) (-(2 * ((k : ℤ) + 1)))) n
  have hT : T * B = E ^ (2 * n) := by
    simp only [T, B]
    rw [← Finset.prod_mul_distrib]
    have key : ∀ i : Fin n, (∏ k, hh y ζ i k) * (gz ζ (y ^ 2) (2 * ((i : ℤ) + 1)) *
        gz ζ (y ^ 2) (-(2 * ((i : ℤ) + 1)))) = E ^ 2 := by
      intro i
      set a : ℤ := (i : ℤ) + 1 with ha
      have h1 := prod_Q hζ y a
      have h2 := prod_Q hζ y (-a)
      rw [mul_neg] at h2
      simp only [hh, ← ha]
      rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ gz ζ y (a + (k + 1)) * gz ζ y (-(a + (k + 1))) *
        (gz ζ y (a - (k + 1)) * gz ζ y (-(a - (k + 1))))) n]
      rw [show ∏ k ∈ range n, gz ζ y (a + (k + 1)) * gz ζ y (-(a + (k + 1))) *
          (gz ζ y (a - (k + 1)) * gz ζ y (-(a - (k + 1)))) =
          (∏ k ∈ range n, gz ζ y (a + (k + 1)) * gz ζ y (a - (k + 1))) *
          ∏ k ∈ range n, gz ζ y (-a + (k + 1)) * gz ζ y (-a - (k + 1)) by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [show -(a + (k + 1)) = -a - (k + 1) by ring, show -(a - (k + 1)) = -a + (k + 1) by ring]
        ring]
      simp only [gz] at h1 h2 ⊢
      linear_combination ((∏ k ∈ range n, (1 - C (ζ ^ (-a + (k + 1))) * y) *
        (1 - C (ζ ^ (-a - (k + 1))) * y)) * (1 - C (ζ ^ (-(2 * a))) * y ^ 2)) * h1 + E * h2
    rw [Finset.prod_congr rfl fun i _ ↦ key i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm]
  have hS : T = A * (1 - y) ^ (2 * n) * S ^ 2 := by
    simp only [T, S, A]
    rw [prod_sym _ (hh_symm y)]
    congr 1
    have e : ∀ i : Fin n, hh y ζ i i = gz ζ y (2 * ((i : ℤ) + 1)) *
        gz ζ y (-(2 * ((i : ℤ) + 1))) * (1 - y) ^ 2 := by
      intro i
      rw [hh, sub_self, neg_zero, show ((i : ℤ) + 1 + (i + 1)) = 2 * ((i : ℤ) + 1) by ring]
      have : gz ζ y 0 = 1 - y := by rw [gz, zpow_zero, map_one, one_mul]
      rw [this]
      ring
    rw [Finset.prod_congr rfl fun i _ ↦ e i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 n]
  have hΦ2 : phiC y ζ n ^ 2 = A * T := by
    rw [phiC, hS]; ring
  have hcE : constantCoeff E = 1 := by simp [E, hy]
  have hcF : constantCoeff F = 1 := by simp [F, hy]
  have hc1 : constantCoeff (1 - y) = 1 := by simp [hy]
  have hcΦ : constantCoeff (phiC y ζ n) = 1 := by
    simp [phiC, map_prod, constantCoeff_gz y hy, hh, hy]
  set a := phiC y ζ n * E * (1 - y)
  set b := F * E ^ n * (1 - y ^ 2)
  have hsq : a ^ 2 = b ^ 2 := by
    have hB0 : B ≠ 0 := by
      intro h0
      have := congrArg constantCoeff hB
      rw [h0] at this; simp [E, hy] at this
    apply mul_right_cancel₀ hB0
    simp only [a, b]
    clear_value E F A B T S
    linear_combination (E ^ 2 * (1 - y) ^ 2 * B) * hΦ2 + (A * E ^ 2 * (1 - y) ^ 2) * hT +
      (E ^ 2 * E ^ (2 * n)) * hA - (F ^ 2 * E ^ (2 * n)) * hB
  have hab : a = b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · have hca : constantCoeff a = 1 := by simp [a, hcΦ, hcE, hc1]
      have hcb : constantCoeff b = 1 := by simp [b, hcF, hcE, hy]
      have h2 : (2 : K) = 0 := by
        have := congrArg constantCoeff h
        rw [map_neg, hca, hcb] at this
        linear_combination this
      rw [h]
      have : b + b = 0 := by
        rw [← two_mul, (map_ofNat C 2).symm, h2, map_zero, zero_mul]
      linear_combination -this
  have hne : E * (1 - y) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [map_mul, hcE, hc1] at this; simp at this
  apply mul_right_cancel₀ hne
  have : b = F * E ^ (n - 1) * (1 + y) * (E * (1 - y)) := by
    simp only [b]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [← mul_assoc, show phiC y ζ n * E * (1 - y) = b from hab, this]
  ring

end Cn

end QSeries.Macdonald
