module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# `√5 ∉ ℚ(ζ_N)` for `5 ∤ N`

* `sqrt_five_not_mem_adjoin`: for a primitive `N`-th root of unity `ζ ∈ ℂ` with `5 ∤ N`, the real
  number `√5` does not lie in `ℚ(ζ)`. Proof by degrees: otherwise a primitive fifth root of unity
  `ω` satisfies `ω² − tω + 1 = 0` with `t = ω + ω⁴ = (±√5 − 1)/2 ∈ ℚ(ζ)`, so `ℚ(ζ)(ω)` has degree
  at most `2φ(N)` over `ℚ`, while it contains the primitive `5N`-th root `ζω` of degree
  `φ(5N) = 4φ(N)`.
* `goldenRatio_not_mem_adjoin`: the same for `φ = (1 + √5)/2`.
* `exists_sqrt_five_conj`: if `√5 ∉ F` for an intermediate field `F` of `ℂ/ℚ`, there is an
  `F`-algebra map `F(√5) → ℂ` with `√5 ↦ −√5` (the minimal polynomial of `√5` over `F` is
  `X² − 5`); `exists_sqrt_five_conj_cyclotomic` for `F = ℚ(ζ_N)`, `5 ∤ N`.
-/

@[expose] public section

open Polynomial IntermediateField

namespace QSeries.Cyclotomic

/-- **`√5 ∉ ℚ(ζ_N)` for `5 ∤ N`.** -/
theorem sqrt_five_not_mem_adjoin {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N)
    (h5 : ¬ 5 ∣ N) : ((Real.sqrt 5 : ℝ) : ℂ) ∉ ℚ⟮ζ⟯ := by
  intro hs
  set F := ℚ⟮ζ⟯ with hF
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
  have hω : IsPrimitiveRoot ω 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hω5 : ω ^ 5 = 1 := hω.pow_eq_one
  have hsum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  set t : ℂ := ω + ω ^ 4
  have hsq : (2 * t + 1) ^ 2 = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    linear_combination (8 + 4 * ω ^ 3) * hω5 + 4 * hsum
  have h2 : 2 * t + 1 ∈ F := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h <;> rw [h]
    · exact hs
    · exact F.neg_mem hs
  have h2F : (2 : ℂ) ∈ F := by simp
  have ht : t ∈ F := by
    have : t = (2 * t + 1 - 1) / 2 := by ring
    rw [this]; exact F.div_mem (F.sub_mem h2 F.one_mem) h2F
  -- the quadratic for `ω` over `F`
  set p : F[X] := X ^ 2 - C ⟨t, ht⟩ * X + 1 with hp
  have hpm : p.Monic := by rw [hp]; monicity!
  have hpd : p.natDegree = 2 := by rw [hp]; compute_degree!
  have hpω : aeval ω p = 0 := by
    simp only [hp, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    change ω ^ 2 - t * ω + 1 = 0
    linear_combination -hω5
  have hωi : IsIntegral F ω := ⟨p, hpm, by rwa [← aeval_def]⟩
  have hζi : IsIntegral ℚ ζ := hζ.isIntegral hN |>.tower_top
  have : FiniteDimensional ℚ F := adjoin.finiteDimensional hζi
  have : FiniteDimensional F F⟮ω⟯ := adjoin.finiteDimensional hωi
  have : Module.Finite ℚ F⟮ω⟯ := Module.Finite.trans F F⟮ω⟯
  have hdF : Module.finrank ℚ F = N.totient := by
    rw [hF, adjoin.finrank hζi, ← cyclotomic_eq_minpoly_rat hζ hN, natDegree_cyclotomic]
  have hdω : Module.finrank F F⟮ω⟯ ≤ 2 := by
    rw [adjoin.finrank hωi, ← hpd]
    exact natDegree_le_natDegree (minpoly.min F ω hpm hpω)
  have htow := Module.finrank_mul_finrank ℚ F F⟮ω⟯
  -- the primitive `5N`-th root `ζω`
  have hcop : N.Coprime 5 :=
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5))
  have hζω : IsPrimitiveRoot (ζ * ω) (N * 5) := by
    have ho := (Commute.all ζ ω).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hζ.eq_orderOf, ← hω.eq_orderOf]; exact hcop)
    rw [← hζ.eq_orderOf, ← hω.eq_orderOf] at ho
    exact ho ▸ IsPrimitiveRoot.orderOf (ζ * ω)
  have hmem : ζ * ω ∈ F⟮ω⟯ := by
    refine mul_mem ?_ (mem_adjoin_simple_self F ω)
    exact (F⟮ω⟯).algebraMap_mem ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  set y : F⟮ω⟯ := ⟨ζ * ω, hmem⟩
  have hy : IsPrimitiveRoot y (N * 5) :=
    IsPrimitiveRoot.of_map_of_injective (f := (F⟮ω⟯).val) (ζ := y) hζω Subtype.val_injective
  have hdeg := minpoly.natDegree_le (A := ℚ) y
  rw [← cyclotomic_eq_minpoly_rat hy (by omega), natDegree_cyclotomic, Nat.totient_mul hcop,
    Nat.totient_prime Nat.prime_five, ← htow, hdF] at hdeg
  have := Nat.totient_pos.2 hN
  nlinarith

/-- **`φ ∉ ℚ(ζ_N)` for `5 ∤ N`**, with `φ = (1 + √5)/2`. -/
theorem goldenRatio_not_mem_adjoin {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N)
    (h5 : ¬ 5 ∣ N) : ((Real.goldenRatio : ℝ) : ℂ) ∉ ℚ⟮ζ⟯ := by
  intro h
  apply sqrt_five_not_mem_adjoin hζ hN h5
  have e : ((Real.sqrt 5 : ℝ) : ℂ) = 2 * ((Real.goldenRatio : ℝ) : ℂ) - 1 := by
    rw [Real.goldenRatio]; push_cast; ring
  rw [e]
  exact (ℚ⟮ζ⟯).sub_mem ((ℚ⟮ζ⟯).mul_mem (by simp) h) (ℚ⟮ζ⟯).one_mem

/-- **The conjugation `√5 ↦ −√5`.** If `√5 ∉ F` for an intermediate field `F` of `ℂ/ℚ`, there is
an `F`-algebra map `F(√5) → ℂ` sending `√5` to `−√5`. -/
theorem exists_sqrt_five_conj {F : IntermediateField ℚ ℂ} (hs : ((Real.sqrt 5 : ℝ) : ℂ) ∉ F) :
    ∃ σ : F⟮((Real.sqrt 5 : ℝ) : ℂ)⟯ →ₐ[F] ℂ,
      σ (AdjoinSimple.gen F ((Real.sqrt 5 : ℝ) : ℂ)) = -((Real.sqrt 5 : ℝ) : ℂ) := by
  set s : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs2 : s ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  set q : F[X] := X ^ 2 - C 5 with hqdef
  have hqm : q.Monic := by rw [hqdef]; monicity!
  have hqd : q.natDegree = 2 := by rw [hqdef]; compute_degree!
  have hq : aeval s q = 0 := by
    simp only [hqdef, map_sub, map_pow, aeval_X, aeval_C]
    rw [hs2]; exact sub_eq_zero.2 (by norm_cast)
  have hi : IsIntegral F s := ⟨q, hqm, by rwa [← aeval_def]⟩
  have hdvd := minpoly.dvd F s hq
  have hle : (minpoly F s).natDegree ≤ 2 := hqd ▸ natDegree_le_of_dvd hdvd hqm.ne_zero
  have hne1 : (minpoly F s).natDegree ≠ 1 := fun h ↦ hs (by
    obtain ⟨a, ha⟩ := (minpoly.natDegree_eq_one_iff).1 h; rw [← ha]; exact a.2)
  have hpos := minpoly.natDegree_pos hi
  have heq : q = minpoly F s :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hqm hdvd (by omega)
  refine ⟨(algHomAdjoinIntegralEquiv F hi).symm ⟨-s, ?_⟩,
    algHomAdjoinIntegralEquiv_symm_apply_gen F hi _⟩
  rw [← heq, mem_aroots]
  refine ⟨hqm.ne_zero, ?_⟩
  simp only [hqdef, map_sub, map_pow, aeval_X, aeval_C, neg_sq]
  rw [hs2]; exact sub_eq_zero.2 (by norm_cast)

/-- For `5 ∤ N`: the `ℚ(ζ_N)`-algebra map `ℚ(ζ_N)(√5) → ℂ` with `√5 ↦ −√5` exists. -/
theorem exists_sqrt_five_conj_cyclotomic {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (hN : 0 < N) (h5 : ¬ 5 ∣ N) :
    ∃ σ : (ℚ⟮ζ⟯)⟮((Real.sqrt 5 : ℝ) : ℂ)⟯ →ₐ[ℚ⟮ζ⟯] ℂ,
      σ (AdjoinSimple.gen (ℚ⟮ζ⟯) ((Real.sqrt 5 : ℝ) : ℂ)) = -((Real.sqrt 5 : ℝ) : ℂ) :=
  exists_sqrt_five_conj (sqrt_five_not_mem_adjoin hζ hN h5)

end QSeries.Cyclotomic
