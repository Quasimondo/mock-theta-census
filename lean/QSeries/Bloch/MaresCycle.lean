module

public import QSeries.Bloch.MaresChallenge
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# One-point Bloch cycles and their regulator, given Mares' Theorem 1

For the definitions of `QSeries.Bloch.MaresChallenge` (copied from Mares,
*degree-three-ramakrishnan*, Apache License 2.0):

* `wedgeQ_one_eq_zero_iff`: `1 ∧ x = 0` in `ℂ ⊗_ℚ ℂ` exactly for rational `x`; so
  `oneWedgeNegTwo : ℂ/ℚ → ℂ ⊗_ℚ ℂ` is injective (`oneWedgeNegTwo_injective`);
* `wedgeTerm_eq_zero_of_zpow`, `single_mem_blochCycle`: `n[z]` is a cycle if `z = gᵃ` and
  `1 − z = gᵇ` for a unit `g` and integers `a`, `b`;
* `nyWedgeGen_of_log_eq`: if `log(1 − w) = r·log w` with `r` rational, then
  `nyWedgeGen w = 1 ∧ R(w)/(2π²)`; `nyWedgePre_single`;
* `transcendental_of_bwPre_ne_zero`: given `MaresTheorem1`, if a cycle `b` has a nonzero
  Bloch–Wigner volume `bwPre σ b` at some embedding `σ`, then every `q` with
  `1 ∧ (−2q) = nyWedgePre s b` is transcendental (the class of `b` is nonzero because the
  volume map of the regulator data is defined on the Bloch group, and `q` represents the
  regulator of the class because `oneWedgeNegTwo` is injective);
* `transcendental_rogers_single`: the case of a one-point cycle `n[z]` with `s(z) = w`,
  `log(1 − w) = r·log w`: `−n·R(w)/(4π²)` is transcendental.

The five-term relation and the Bloch–Wigner volume are not used beyond the hypothesis.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace QSeries.Bloch

/-! ## The map `x ↦ 1 ∧ x` -/

lemma wedgeQ_self (a : ℂ) : wedgeQ a a = 0 := sub_self _

lemma wedgeQ_ratMul_left (r : ℚ) (a : ℂ) : wedgeQ ((r : ℂ) * a) a = 0 := by
  have h : ((r : ℂ) * a) = r • a := by rw [Rat.smul_def]
  rw [wedgeQ, h, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, sub_self]

lemma wedgeQ_one_smul (r : ℚ) (x : ℂ) : wedgeQ 1 ((r : ℂ) * x) = r • wedgeQ 1 x := by
  have h : ((r : ℂ) * x) = r • x := by rw [Rat.smul_def]
  rw [wedgeQ, wedgeQ, h, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub]

lemma wedgeQ_one_add (x y : ℂ) : wedgeQ 1 (x + y) = wedgeQ 1 x + wedgeQ 1 y := by
  simp only [wedgeQ, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- `1 ∧ x = 0` in `ℂ ⊗_ℚ ℂ` exactly when `x` is rational. -/
theorem wedgeQ_one_eq_zero_iff (x : ℂ) :
    wedgeQ 1 x = 0 ↔ x ∈ LinearMap.range (Algebra.linearMap ℚ ℂ) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℂ))
    let B : ℂ →ₗ[ℚ] ℂ →ₗ[ℚ] ℂ := LinearMap.mk₂ ℚ (fun a b ↦ f a • b)
      (fun a a' b ↦ by simp [add_smul]) (fun c a b ↦ by simp [smul_smul])
      (fun a b b' ↦ by simp [smul_add]) (fun c a b ↦ by simp [smul_comm c])
    have h2 := congrArg (TensorProduct.lift B) h
    simp only [wedgeQ, map_sub, TensorProduct.lift.tmul, map_zero, B, LinearMap.mk₂_apply,
      hf, one_smul] at h2
    refine ⟨f x, ?_⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact (sub_eq_zero.1 h2).symm
  · rintro ⟨r, rfl⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, wedgeQ,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]

/-- `oneWedgeNegTwo : ℂ/ℚ → ℂ ⊗_ℚ ℂ` is injective. -/
theorem oneWedgeNegTwo_injective : Function.Injective oneWedgeNegTwo := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    rw [LinearMap.mem_ker] at hx
    change wedgeQ 1 (-2 * q) = 0 at hx
    rw [(Submodule.Quotient.mk_eq_zero _)]
    obtain ⟨r, hr⟩ := (wedgeQ_one_eq_zero_iff _).1 hx
    refine ⟨-r / 2, ?_⟩
    rw [Algebra.linearMap_apply] at hr ⊢
    simp only [eq_ratCast] at hr ⊢
    push_cast
    linear_combination -hr / 2

lemma oneWedgeNegTwo_mk (q : ℂ) :
    oneWedgeNegTwo (Submodule.Quotient.mk q) = wedgeQ 1 (-2 * q) := rfl

/-! ## One-point cycles -/

lemma unitTensor_zpow {K : Type*} [Field K] (g : Kˣ) (a : ℤ) :
    unitTensor (g ^ a) = a • unitTensor g := by
  rw [unitTensor, unitTensor, ofMul_zpow, TensorProduct.tmul_smul]

/-- `z ∧ (1 − z) = 0` if `z = gᵃ` and `1 − z = gᵇ`. -/
theorem wedgeTerm_eq_zero_of_zpow {K : Type*} [Field K] (z : Punc K) (g : Kˣ) (a b : ℤ)
    (ha : z.1 = ((g ^ a : Kˣ) : K)) (hb : 1 - z.1 = ((g ^ b : Kˣ) : K)) : wedgeTerm z = 0 := by
  have e1 : Units.mk0 z.1 z.2.1 = g ^ a := Units.ext ha
  have e2 : Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm) = g ^ b := Units.ext hb
  simp only [wedgeTerm, e1, e2, unitTensor_zpow, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  rw [smul_comm, sub_self]

theorem single_mem_blochCycle {K : Type*} [Field K] (z : Punc K) (n : ℚ)
    (h : wedgeTerm z = 0) : Finsupp.single z n ∈ BlochCycle K := by
  rw [BlochCycle, LinearMap.mem_ker, wedgeMap, Finsupp.linearCombination_single, h, smul_zero]

lemma nyWedgePre_single {K : Type*} [Field K] (s : K →+* ℂ) (z : Punc K) (n : ℚ) :
    nyWedgePre s (Finsupp.single z n) = n • nyWedgeGen (s z.1) := by
  rw [nyWedgePre, Finsupp.linearCombination_single]

lemma bwPre_single {K : Type*} [Field K] (σ : K →+* ℂ) (z : Punc K) (n : ℚ) :
    bwPre σ (Finsupp.single z n) = n * blochWigner (σ z.1) := by
  rw [bwPre, Finsupp.linearCombination_single, Rat.smul_def]

/-- If `log(1 − w)` is a nonzero rational multiple of `log w`, then
`nyWedgeGen w = 1 ∧ R(w)/(2π²)`. -/
theorem nyWedgeGen_of_log_eq (w : ℂ) (r : ℚ) (hr0 : r ≠ 0)
    (h : Complex.log (1 - w) = (r : ℂ) * Complex.log w) :
    nyWedgeGen w = wedgeQ 1 (complexRogers w / (2 * (Real.pi : ℂ) ^ 2)) := by
  rw [nyWedgeGen]
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have e : Complex.log w / (2 * Real.pi * Complex.I) =
      (r⁻¹ : ℚ) * (Complex.log (1 - w) / (2 * Real.pi * Complex.I)) := by
    rw [h]
    push_cast
    field_simp
  rw [e, wedgeQ_ratMul_left, zero_add]

/-! ## Transcendence given Mares' Theorem 1 -/

/-- Given `MaresTheorem1`: a cycle `b` with a nonzero Bloch–Wigner volume at some embedding `σ`
has a nonzero class, and every `q` with `1 ∧ (−2q) = nyWedgePre s b` is transcendental. -/
theorem transcendental_of_bwPre_ne_zero (hM : MaresTheorem1) (K : Type) [Field K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] (s σ : K →+* ℂ) (b : BlochCycle K) (hD : bwPre σ b.1 ≠ 0)
    (q : ℂ) (hq : nyWedgePre s b.1 = wedgeQ 1 (-2 * q)) : Transcendental ℚ q := by
  obtain ⟨d, -, -, htr⟩ := hM K s
  have hne : (Submodule.Quotient.mk b : BlochGroup K) ≠ 0 := by
    intro h0
    apply hD
    rw [← d.bwMap_spec σ b, h0, map_zero]
  refine htr _ hne q (oneWedgeNegTwo_injective ?_)
  rw [d.reg_spec b, oneWedgeNegTwo_mk, hq]

/-- Given `MaresTheorem1`: for a one-point cycle `n[z]` (`n ≠ 0`, `z = gᵃ`, `1 − z = gᵇ`)
with `log(1 − s(z)) = r·log s(z)` and `D(σ(z)) ≠ 0` at some embedding `σ`, the number
`−n·R(s(z))/(4π²)` is transcendental. -/
theorem transcendental_rogers_single (hM : MaresTheorem1) (K : Type) [Field K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] (s σ : K →+* ℂ) (z : Punc K) (g : Kˣ) (a b : ℤ)
    (ha : z.1 = ((g ^ a : Kˣ) : K)) (hb : 1 - z.1 = ((g ^ b : Kˣ) : K)) (n : ℚ) (hn : n ≠ 0)
    (r : ℚ) (hr0 : r ≠ 0) (hr : Complex.log (1 - s z.1) = (r : ℂ) * Complex.log (s z.1))
    (hD : blochWigner (σ z.1) ≠ 0) :
    Transcendental ℚ (-(n : ℂ) * complexRogers (s z.1) / (4 * (Real.pi : ℂ) ^ 2)) := by
  have hc := single_mem_blochCycle z n (wedgeTerm_eq_zero_of_zpow z g a b ha hb)
  refine transcendental_of_bwPre_ne_zero hM K s σ ⟨_, hc⟩ ?_ _ ?_
  · rw [bwPre_single]; exact mul_ne_zero (by exact_mod_cast hn) hD
  · rw [nyWedgePre_single, nyWedgeGen_of_log_eq _ r hr0 hr, ← wedgeQ_one_smul]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring

/-- A real number whose image in `ℂ` is transcendental is irrational (indeed transcendental). -/
theorem transcendental_of_ofReal {x : ℝ} (h : Transcendental ℚ (x : ℂ)) : Transcendental ℚ x :=
  fun ha ↦ h (by simpa using ha.algebraMap (A := ℂ))

/-- `q + c` is transcendental for `q` transcendental and `c` rational. -/
theorem transcendental_add_rat {A : Type*} [CommRing A] [Algebra ℚ A] {q : A}
    (h : Transcendental ℚ q) (c : ℚ) : Transcendental ℚ (q + algebraMap ℚ A c) := by
  have := h.aeval (Polynomial.X + Polynomial.C c) (by
    rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  simpa using this

end QSeries.Bloch
