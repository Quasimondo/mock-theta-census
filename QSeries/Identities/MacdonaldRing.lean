module

public import RogersRamanujan.RingTheory.PowerSeries.DiscreteTopology
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.LaurentSeries
public import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic

/-!
# The ring of formal theta functions in `n` variables

`MS n K = K[x₁^{±1}, …, xₙ^{±1}]⟦p⟧`, power series in `p` whose coefficients are Laurent
polynomials in `n` variables, written as `AddMonoidAlgebra K (Fin n → ℤ)`. With the topology of
coefficientwise convergence (`PowerSeries.DiscreteTopology`) it is complete and `p` is
topologically nilpotent, so the infinite products `(a; p)∞` make sense for `a` a Laurent
polynomial.

The basic tool is `ac l F ∈ K⟦p⟧`, the coefficient of `x^l` (`l : Fin n → ℤ`), and the
convolution formula for the coefficients of a product (`hasSum_ac_mul`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology

namespace QSeries.Macdonald

/-- Laurent polynomials in `n` variables. -/
abbrev ML (n : ℕ) (K : Type*) [CommRing K] := AddMonoidAlgebra K (Fin n → ℤ)

/-- `K[x₁^{±1}, …, xₙ^{±1}]⟦p⟧`. -/
abbrev MS (n : ℕ) (K : Type*) [CommRing K] := (ML n K)⟦X⟧

/-- A criterion for summability in `R⟦X⟧` (discrete coefficients): every coefficient is a
finite sum. -/
theorem hasSum_of_coeff {R ι : Type*} [CommRing R] {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d, ∃ S : Finset ι, (∀ i ∉ S, coeff d (f i) = 0) ∧
      ∑ i ∈ S, coeff d (f i) = coeff d g) : HasSum f g := by
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const]
  intro d
  obtain ⟨S, hS, hsum⟩ := h d
  filter_upwards [Filter.eventually_ge_atTop S] with s hs
  rw [map_sum, ← hsum]
  exact (Finset.sum_subset hs fun i _ hi ↦ hS i hi).symm

variable {n : ℕ} {K : Type*} [CommRing K]

/-- The coefficient of `x^l`, a power series in `p`. -/
noncomputable def ac (l : Fin n → ℤ) : MS n K →+ K⟦X⟧ where
  toFun F := PowerSeries.mk fun d ↦ (coeff d F).coeff l
  map_zero' := by ext; simp
  map_add' F G := by ext; simp [AddMonoidAlgebra.coeff_add]

lemma coeff_ac (l : Fin n → ℤ) (F : MS n K) (d : ℕ) :
    coeff d (ac l F) = (coeff d F).coeff l := by
  simp [ac]

lemma ac_ext {F G : MS n K} (h : ∀ l, ac l F = ac l G) : F = G := by
  ext d : 1
  apply AddMonoidAlgebra.ext
  ext l
  have := congrArg (coeff d) (h l)
  rwa [coeff_ac, coeff_ac] at this

/-- The coefficient of a product, as a convolution. -/
theorem hasSum_ac_mul (F G : MS n K) (l : Fin n → ℤ) :
    HasSum (fun a ↦ ac a F * ac (l - a) G) (ac l (F * G)) := by
  classical
  refine hasSum_of_coeff fun d ↦ ⟨(antidiagonal d).biUnion
    (fun p : ℕ × ℕ ↦ ((coeff p.1 F).coeff : (Fin n → ℤ) →₀ K).support), fun a ha ↦ ?_, ?_⟩
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have : (coeff p.1 F).coeff a = 0 := by
      by_contra hc
      exact ha (Finset.mem_biUnion.2 ⟨p, hp, Finsupp.mem_support_iff.2 hc⟩)
    rw [coeff_ac, coeff_ac, this, zero_mul]
  · simp_rw [coeff_mul, coeff_ac]
    rw [Finset.sum_comm, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply']
    refine Finset.sum_congr rfl fun (p : ℕ × ℕ) hp ↦ ?_
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ hp) fun a _ ha ↦ ?_).symm.trans ?_
    · rw [Finsupp.notMem_support_iff.1 ha, zero_mul]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [neg_add_eq_sub]

theorem hasSum_ac_of {ι : Type*} {f : ι → MS n K} {S : MS n K} (h : HasSum f S)
    (l : Fin n → ℤ) : HasSum (fun i ↦ ac l (f i)) (ac l S) := by
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h ⊢
  intro d
  filter_upwards [h d] with s hs
  rw [← map_sum, coeff_ac, coeff_ac, hs]

/-- The monomial `x^m`. -/
noncomputable def xm (m : Fin n → ℤ) : MS n K := PowerSeries.C (AddMonoidAlgebra.single m 1)

lemma xm_add (a b : Fin n → ℤ) : (xm (a + b) : MS n K) = xm a * xm b := by
  rw [xm, xm, xm, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

lemma xm_zero : (xm 0 : MS n K) = 1 := by
  rw [xm, ← map_one PowerSeries.C]; rfl

lemma ac_xm_mul (m l : Fin n → ℤ) (F : MS n K) : ac l (xm m * F) = ac (l - m) F := by
  ext d
  rw [coeff_ac, coeff_ac, xm, PowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_single_mul_apply,
    one_mul, neg_add_eq_sub]

lemma ac_xm (m l : Fin n → ℤ) : ac l (xm m : MS n K) = if l = m then 1 else 0 := by
  ext d
  rw [coeff_ac, xm, PowerSeries.coeff_C]
  split_ifs with h1 h2 h2 <;>
    simp_all [AddMonoidAlgebra.coeff_single, eq_comm, PowerSeries.coeff_one]

/-- Power series in `p` alone. -/
noncomputable def sc : K⟦X⟧ →+* MS n K := PowerSeries.map (algebraMap K (ML n K))

lemma ac_sc_mul (c : K⟦X⟧) (l : Fin n → ℤ) (F : MS n K) : ac l (sc c * F) = c * ac l F := by
  ext d
  rw [coeff_ac, PowerSeries.coeff_mul, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sc, PowerSeries.coeff_map, coeff_ac, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, Algebra.algebraMap_self,
    RingHom.id_apply]

lemma ac_sc (c : K⟦X⟧) (l : Fin n → ℤ) : ac l (sc c : MS n K) = if l = 0 then c else 0 := by
  have := ac_sc_mul c l (xm 0 : MS n K)
  rwa [mul_comm (sc c), ac_xm, mul_ite, mul_one, mul_zero, xm_zero, one_mul] at this

end QSeries.Macdonald
