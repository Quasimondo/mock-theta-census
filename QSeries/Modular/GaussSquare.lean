module

public import QSeries.Modular.ThetaResidue
public import QSeries.Indefinite.ThetaHatMoebius
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# The square of the quadratic Gauss sum `g(a, A)` for even `A`

`gaussQ a c = g(a, c) = Σ_{r=0}^{c−1} e^{πi a r²/c}` (`ThetaGauss.lean`). We prove

* `gaussQ_four_mul`: `g(a, 4B) = 2 g(a, B)` for odd `a` and even `B` (the odd residues
  cancel in pairs `s, s + B`);
* `gaussQ_sq`: `g(a, A)² = iA·χ₄(a)` for even `A > 0` and `a` coprime to `A` (so `a` odd);
  by Dirichlet's theorem take a prime `p > A`, `p ≡ a mod 2A`; then
  `g(1, Ap) = g(p, A) g(A, p)`, `g(1, Ap)² = iAp` (`gaussQ_one_two_mul`), and
  `g(A, p)² = χ₄(p) p` (Mathlib's `gaussSum_sq` for the quadratic character mod `p`);
* `gaussQ_mul_conj`: `g(a, A) · conj g(a, A) = A` under the same hypotheses;
* `moebGauss_eq_gaussQ`: the Gauss sum `moebGauss N a C` of `ThetaHatMoebius.lean` is
  `g(aN, C)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- Splitting a sum over `r < 2n` into even and odd `r`. -/
lemma sum_range_two_mul_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n), f r =
      ∑ s ∈ Finset.range n, f (2 * s) + ∑ s ∈ Finset.range n, f (2 * s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- **`g(a, 4B) = 2 g(a, B)`** for odd `a` and even `B`. -/
theorem gaussQ_four_mul {a : ℤ} (ha : Odd a) {B : ℕ} (hB : Even B) :
    gaussQ a (4 * B) = 2 * gaussQ a B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB0
  · simp [gaussQ]
  have hB0' : (B : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
  rw [gaussQ, show 4 * B = 2 * (2 * B) by ring, sum_range_two_mul_even_odd]
  -- the even part
  have heven : ∑ s ∈ Finset.range (2 * B),
      cexp (π * I * a * (((2 * s : ℕ) : ℂ)) ^ 2 / ((2 * (2 * B) : ℕ) : ℂ)) =
      2 * gaussQ a B := by
    have h1 : ∀ s : ℕ, cexp (π * I * a * (((2 * s : ℕ) : ℂ)) ^ 2 / ((2 * (2 * B) : ℕ) : ℂ)) =
        cexp (π * I * a * (s : ℂ) ^ 2 / B) := fun s ↦ by
      congr 1; push_cast; field_simp
    simp_rw [h1]
    rw [two_mul B, Finset.sum_range_add, gaussQ, two_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have := cexp_quad_nat (a := a) hB hB0 s 1
    rw [mul_one] at this
    rw [add_comm B s]
    exact this
  -- the odd part vanishes
  have hodd : ∑ s ∈ Finset.range (2 * B),
      cexp (π * I * a * (((2 * s + 1 : ℕ) : ℂ)) ^ 2 / ((2 * (2 * B) : ℕ) : ℂ)) = 0 := by
    set g : ℕ → ℂ := fun s ↦
      cexp (π * I * a * (((2 * s + 1 : ℕ) : ℂ)) ^ 2 / ((2 * (2 * B) : ℕ) : ℂ)) with hg
    have hshift : ∀ s : ℕ, g (B + s) = -g s := fun s ↦ by
      obtain ⟨k, hk⟩ : Odd (a * (2 * s + 1) + a * B) :=
        (ha.mul (by exact ⟨s, rfl⟩)).add_even (hB.natCast.mul_left a)
      have hk' : (a : ℂ) * (2 * s + 1) + a * B = 2 * k + 1 := by exact_mod_cast hk
      have key : π * I * a * (((2 * (B + s) + 1 : ℕ) : ℂ)) ^ 2 / ((2 * (2 * B) : ℕ) : ℂ) =
          π * I * a * (((2 * s + 1 : ℕ) : ℂ)) ^ 2 / ((2 * (2 * B) : ℕ) : ℂ) + π * I +
            k * (2 * π * I) := by
        push_cast
        field_simp
        linear_combination (4 * B) * hk'
      simp only [hg]
      rw [key, cexp_add_int_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    change ∑ s ∈ Finset.range (2 * B), g s = 0
    rw [two_mul B, Finset.sum_range_add]
    simp_rw [hshift]
    rw [Finset.sum_neg_distrib, add_neg_cancel]
  rw [heven, hodd, add_zero]

/-- `g(2t, p)² = χ₄(p) p` for an odd prime `p` not dividing `t`. -/
lemma gaussQ_two_mul_prime_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {t : ℤ}
    (ht : (t : ZMod p) ≠ 0) :
    gaussQ (2 * t) p ^ 2 = (ZMod.χ₄ (p : ZMod 4) : ℂ) * p := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  set ψ := ZMod.stdAddChar (N := p) with hψdef
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  set χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).2 (quadraticChar_ne_one hF)
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hψt : (ψ.mulShift (t : ZMod p)).IsPrimitive := AddChar.IsPrimitive.of_ne_one (hψ ht)
  have hsum : gaussQ (2 * t) p = gaussSum χ (ψ.mulShift (t : ZMod p)) := by
    rw [gaussQ_two_mul, sum_addChar_sq hF hψ ht, gaussSum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [hχ, AddChar.mulShift_apply]
  rw [hsum, gaussSum_sq hχ1 hχ2 hψt, ZMod.card]
  simp only [hχ, MulChar.ringHomComp_apply, quadraticChar_neg_one hF, ZMod.card, eq_intCast]

/-- **The square of a quadratic Gauss sum**: `g(a, A)² = iA·χ₄(a)` for even `A > 0` and `a`
coprime to `A`. -/
theorem gaussQ_sq {a : ℤ} {A : ℕ} (hA : Even A) (hA0 : 0 < A) (hcop : IsCoprime a (A : ℤ)) :
    gaussQ a A ^ 2 = I * A * (if a % 4 = 1 then 1 else -1) := by
  obtain ⟨m, hm⟩ := hA
  have hm' : A = 2 * m := by omega
  have hm0 : 0 < m := by omega
  -- `a` is odd
  have hao : Odd a := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | h
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 := by
        obtain ⟨u, v, huv⟩ := hcop
        exact ⟨u * k + v * m, by rw [← huv, hk, hm']; push_cast; ring⟩
      omega
    · exact h
  have hcop2 : IsCoprime a ((2 * A : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := hao
    have h2 : IsCoprime a 2 := ⟨1, -k, by rw [hk]; ring⟩
    push_cast
    exact h2.mul_right hcop
  have : NeZero (2 * A) := ⟨by omega⟩
  have hunit : IsUnit ((a : ZMod (2 * A))) := by
    obtain ⟨u, v, huv⟩ := hcop2
    have := congrArg (fun z : ℤ ↦ (z : ZMod (2 * A))) huv
    have h1 : (u : ZMod (2 * A)) * a = 1 := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        add_zero, Int.cast_one] at this
      exact this
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit A
  have := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  have hp2 : p ≠ 2 := by omega
  -- `p = a + 2Ak`
  obtain ⟨k, hk⟩ : ((2 * A : ℕ) : ℤ) ∣ (p : ℤ) - a := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hpmod]
  have hpa : gaussQ (p : ℤ) A = gaussQ a A := by
    rw [show (p : ℤ) = a + 2 * A * k by push_cast at hk; linarith, gaussQ_add]
  have hcopAp : Nat.Coprime A p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd ↦ ?_))
    exact absurd (Nat.le_of_dvd hA0 hd) (by omega)
  have hmul := gaussQ_mul ⟨m, hm⟩ hA0 hp0 hcopAp 1
  rw [one_mul, one_mul, hpa, show A * p = 2 * (m * p) by rw [hm']; ring,
    gaussQ_one_two_mul (Nat.mul_pos hm0 hp0)] at hmul
  -- `g(A, p)² = χ₄(p) p`
  have hAp : gaussQ (A : ℤ) p ^ 2 = (ZMod.χ₄ (p : ZMod 4) : ℂ) * p := by
    rw [show (A : ℤ) = 2 * (m : ℤ) by rw [hm']; push_cast; ring]
    refine gaussQ_two_mul_prime_sq hp2 fun h ↦ ?_
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hm0 h) (by omega)
  -- `χ₄(p) = χ₄(a)`
  have hχ : (ZMod.χ₄ (p : ZMod 4) : ℂ) = if a % 4 = 1 then 1 else -1 := by
    have h4 : ((p : ℤ) : ZMod 4) = (a : ZMod 4) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      refine ⟨-(m * k), ?_⟩
      rw [hm'] at hk
      push_cast at hk ⊢
      linear_combination -hk
    rw [← Int.cast_natCast, h4, ZMod.χ₄_int_eq_if_mod_four]
    have : a % 2 ≠ 0 := by obtain ⟨j, hj⟩ := hao; omega
    split_ifs <;> simp_all
  rw [hχ] at hAp
  have hsq : (gaussQ a A * gaussQ A p) ^ 2 = I * A * p := by
    rw [← hmul, mul_pow, ← ofReal_pow, Real.sq_sqrt (by positivity), hm']
    push_cast
    linear_combination (m * p : ℂ) * I_sq
  have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hs2 : ((if a % 4 = 1 then 1 else -1 : ℂ)) ^ 2 = 1 := by split_ifs <;> norm_num
  rw [mul_pow, hAp] at hsq
  have := congrArg (· * ((if a % 4 = 1 then 1 else -1 : ℂ)) / p) hsq
  rw [show gaussQ a A ^ 2 * ((if a % 4 = 1 then 1 else -1 : ℂ) * p) *
      (if a % 4 = 1 then 1 else -1 : ℂ) / p =
      gaussQ a A ^ 2 * ((if a % 4 = 1 then 1 else -1 : ℂ) ^ 2) * (p / p) by ring, hs2,
    div_self hp0', mul_one, mul_one] at this
  rw [this]
  field_simp

/-- `g(a, A) · conj g(a, A) = A` for even `A > 0` and `a` coprime to `A`. -/
theorem gaussQ_mul_conj {a : ℤ} {A : ℕ} (hA : Even A) (hA0 : 0 < A)
    (hcop : IsCoprime a (A : ℤ)) : gaussQ a A * starRingEnd ℂ (gaussQ a A) = A := by
  rw [mul_conj]
  have h := congrArg normSq (gaussQ_sq hA hA0 hcop)
  rw [map_pow] at h
  have hs : normSq (I * A * (if a % 4 = 1 then 1 else -1 : ℂ)) = (A : ℝ) ^ 2 := by
    split_ifs <;> simp [normSq_mul, normSq_I, sq]
  rw [hs] at h
  have := (pow_left_inj₀ (normSq_nonneg _) (Nat.cast_nonneg A) two_ne_zero).1 h
  rw [this]
  push_cast
  rfl

/-- `moebGauss N a C = g(aN, C)`. -/
theorem moebGauss_eq_gaussQ (N : ℕ) (hN : 0 < N) (a : ℤ) (C : ℕ) :
    QSeries.Indefinite.moebGauss N a C = gaussQ (a * N) C := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp [QSeries.Indefinite.moebGauss, gaussQ]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [QSeries.Indefinite.moebGauss, gaussQ_eq_sum_fin]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [QSeries.Indefinite.moebE]
  congr 1
  push_cast
  field_simp

end QSeries.Modular
