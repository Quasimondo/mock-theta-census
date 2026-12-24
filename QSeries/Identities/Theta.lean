module

public import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
public import QSeries.Identities.QGauss
import QSeries.Identities.QPochhammerSplit
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Ramanujan's theta function `φ(q) = Σ_{n∈ℤ} q^{n²}`

* `hasSum_thetaPhi`: `φ(q) = (q²; q²)_∞ (−q; q²)_∞²` (Jacobi's triple product);
* `qPochhammerInf_theta_dissection`: the 2-dissection `φ(q) = φ(q⁴) + 2q·Σ_{n∈ℤ} q^{4n²+4n}` in
  product form, `(q²;q²)(−q;q²)² = (q⁸;q⁸)(−q⁴;q⁸)² + 2q(q⁸;q⁸)(−q⁸;q⁸)²`;

in a complete strong non-archimedean ring with `q` topologically nilpotent. See Berndt,
*Ramanujan's Notebooks III*, Ch. 16, Entries 22 and 25.
-/

@[expose] public section

open Filter Topology Function
open scoped QTheory

namespace QSeries.Identities

/-- `n + 2·C(n, 2) = n²`. -/
theorem add_two_mul_choose_two (n : ℕ) : n + 2 * n.choose 2 = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith [ih]

/-- A sum over `ℤ` is the sum over the even and the odd integers. -/
theorem HasSum.int_even_odd {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℤ → M} {a b : M} (ha : HasSum (fun m : ℤ ↦ f (2 * m)) a)
    (hb : HasSum (fun m : ℤ ↦ f (2 * m + 1)) b) : HasSum f (a + b) := by
  have hi1 : Injective (fun m : ℤ ↦ 2 * m) := fun x y h ↦ by simp only at h; omega
  have hi2 : Injective (fun m : ℤ ↦ 2 * m + 1) := fun x y h ↦ by simp only at h; omega
  have hc : IsCompl (Set.range (fun m : ℤ ↦ 2 * m)) (Set.range (fun m : ℤ ↦ 2 * m + 1)) := by
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      simp only at hy
      omega
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      intro n
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
  exact HasSum.add_isCompl hc (hi1.hasSum_range_iff.mpr ha) (hi2.hasSum_range_iff.mpr hb)

theorem abPow_self {R : Type*} [Monoid R] (c : R) (n : ℤ) : abPow c c n = c ^ n.natAbs := by
  rcases n with n | n
  · rfl
  · simp [abPow, Int.natAbs_negSucc]

/-- `qᵏ` is topologically nilpotent for `k ≥ 1` if `q` is. -/
theorem isTopologicallyNilpotent_pow {R : Type*} [CommRing R] [TopologicalSpace R] {q : R}
    (hq : IsTopologicallyNilpotent q) {k : ℕ} (hk : 0 < k) : IsTopologicallyNilpotent (q ^ k) := by
  unfold IsTopologicallyNilpotent at hq ⊢
  simp only [← pow_mul]
  exact hq.comp (tendsto_id.const_mul_atTop' hk)

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [CompleteSpace R]
  [StrongNonarchimedeanRing R] [T2Space R]

/-- **Ramanujan's `φ` as a product**: `Σ_{n∈ℤ} q^{n²} = (q²; q²)_∞ (−q; q²)_∞²`. -/
theorem hasSum_thetaPhi {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun n : ℤ ↦ q ^ (n.natAbs ^ 2)) ((q ^ 2; q ^ 2)_∞ * (-q; q ^ 2)_∞ ^ 2) := by
  have h := jacobi_triple_product_hasSum' (isTopologicallyNilpotent_pow hq (k := 2) (by norm_num))
    (show (-q) * (-q) = q ^ 2 by ring)
  rw [mul_assoc, ← sq] at h
  convert h using 1
  funext n
  rw [neg_neg, abPow_self, ← pow_mul, ← pow_add, ← add_two_mul_choose_two, mul_comm 2]

/-- **The 2-dissection of `φ`** in product form:
`(q²;q²)_∞(−q;q²)_∞² = (q⁸;q⁸)_∞(−q⁴;q⁸)_∞² + 2q·(q⁸;q⁸)_∞(−q⁸;q⁸)_∞²`. -/
theorem qPochhammerInf_theta_dissection {q : R} (hq : IsTopologicallyNilpotent q) :
    (q ^ 2; q ^ 2)_∞ * (-q; q ^ 2)_∞ ^ 2 =
      (q ^ 8; q ^ 8)_∞ * (-q ^ 4; q ^ 8)_∞ ^ 2 + 2 * q * ((q ^ 8; q ^ 8)_∞ * (-q ^ 8; q ^ 8)_∞ ^ 2)
    := by
  have h8 : IsTopologicallyNilpotent (q ^ 8) := isTopologicallyNilpotent_pow hq (by norm_num)
  have he := hasSum_thetaPhi (isTopologicallyNilpotent_pow hq (k := 4) (by norm_num))
  simp only [← pow_mul, show 4 * 2 = 8 from rfl] at he
  have ho := (jacobi_triple_product_hasSum' h8 (show (-q ^ 8) * (-1) = q ^ 8 by ring)).mul_left q
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 h8 (a := -1)] at ho
  have hs := HasSum.int_even_odd (f := fun n : ℤ ↦ q ^ (n.natAbs ^ 2)) (he.congr_fun fun m ↦ ?_)
    (ho.congr_fun fun m ↦ ?_)
  · refine (hasSum_thetaPhi hq).unique (hs.congr_fun fun _ ↦ rfl) |>.trans ?_
    simp only [qPochhammer, Finset.range_one, Finset.prod_singleton, pow_zero, pow_one,
      neg_one_mul]
    ring
  · simp only [Int.natAbs_mul, mul_pow, pow_mul]
    norm_num
  · rcases m with k | k
    · have hk := add_two_mul_choose_two k
      simp only [Int.ofNat_eq_natCast, neg_neg, abPow_nat, Int.natAbs_natCast, ← pow_mul]
      rw [show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast,
        ← pow_add, ← pow_succ']
      congr 1
      nlinarith [hk]
    · have hk := add_two_mul_choose_two (k + 1)
      simp only [neg_neg, Int.natAbs_negSucc]
      rw [show (abPow (q ^ 8) 1 (Int.negSucc k)) = 1 by simp [abPow], one_mul,
        show 2 * Int.negSucc k + 1 = -((2 * k + 1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast, ← pow_mul, ← pow_succ']
      congr 1
      nlinarith [hk]

/-! ### `φ(q)² + φ(−q)² = 2φ(q²)²` in `K⸨X⸩` -/

section Laurent

open WithZero
open scoped LaurentSeries

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- A family in `K⸨X⸩` with `v(f x) ≤ e^{−N(x)}`, `N → ∞` along the cofinite filter, is
summable. -/
theorem summable_of_valuation_le_exp {ι : Type*} {f : ι → K⸨X⸩} (N : ι → ℕ)
    (hN : Tendsto N cofinite atTop) (hf : ∀ x, Valued.v (f x) ≤ exp (-(N x : ℤ))) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [hN.eventually_ge_atTop D.toNat] with x hx
  refine (hf x).trans (exp_le_exp.mpr ?_)
  have := Int.self_le_toNat D
  omega

theorem tendsto_natAbs_sq_add_sq :
    Tendsto (fun x : ℤ × ℤ ↦ x.1.natAbs ^ 2 + x.2.natAbs ^ 2) cofinite atTop := by
  rw [tendsto_atTop]
  intro D
  have hfin : ((Set.Icc (-(D : ℤ)) D) ×ˢ (Set.Icc (-(D : ℤ)) D)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hx
  have h1 : x.1.natAbs ≤ x.1.natAbs ^ 2 := by nlinarith
  have h2 : x.2.natAbs ≤ x.2.natAbs ^ 2 := by nlinarith
  omega

/-- **`φ(q)² + φ(−q)² = 2φ(q²)²`** in product form, in `K⸨X⸩` for `v(q) < 1`:
`((q²;q²)(−q;q²)²)² + ((q²;q²)(q;q²)²)² = 2((q⁴;q⁴)(−q²;q⁴)²)²`. -/
theorem qPochhammerInf_theta_sq_add_sq {q : K⸨X⸩} (hq : Valued.v q < 1) :
    ((q ^ 2; q ^ 2)_∞ * (-q; q ^ 2)_∞ ^ 2) ^ 2 + ((q ^ 2; q ^ 2)_∞ * (q; q ^ 2)_∞ ^ 2) ^ 2 =
      2 * ((q ^ 4; q ^ 4)_∞ * (-q ^ 2; q ^ 4)_∞ ^ 2) ^ 2 := by
  have hq1 := le_exp_neg_one_of_lt_one hq
  have hqm : Valued.v (-q) ≤ exp (-1) := by rwa [Valuation.map_neg]
  have hq2 : Valued.v (q ^ 2) ≤ exp (-1) :=
    (valuation_pow_le hq1 2).trans (exp_le_exp.mpr (by norm_num))
  have key : ∀ {c : K⸨X⸩}, Valued.v c ≤ exp (-1) →
      HasSum (fun x : ℤ × ℤ ↦ c ^ (x.1.natAbs ^ 2) * c ^ (x.2.natAbs ^ 2))
        (((c ^ 2; c ^ 2)_∞ * (-c; c ^ 2)_∞ ^ 2) * ((c ^ 2; c ^ 2)_∞ * (-c; c ^ 2)_∞ ^ 2)) := by
    intro c hc
    have h := hasSum_thetaPhi (isTopologicallyNilpotent_of_valuation_le hc)
    have hs : Summable (fun x : ℤ × ℤ ↦ c ^ (x.1.natAbs ^ 2) * c ^ (x.2.natAbs ^ 2)) :=
      summable_of_valuation_le_exp (fun x : ℤ × ℤ ↦ x.1.natAbs ^ 2 + x.2.natAbs ^ 2)
        tendsto_natAbs_sq_add_sq fun x ↦ by rw [← pow_add]; exact valuation_pow_le hc _
    have := HasSum.mul h h hs
    exact this
  have h1 := key hq1
  have h2 := key hqm
  have h3 := (key hq2).mul_left 2
  simp only [neg_sq, neg_neg] at h2
  simp only [← pow_mul, show 2 * 2 = 4 from rfl] at h3
  set g : ℤ × ℤ → K⸨X⸩ := fun x ↦ q ^ (x.1.natAbs ^ 2) * q ^ (x.2.natAbs ^ 2) +
    (-q) ^ (x.1.natAbs ^ 2) * (-q) ^ (x.2.natAbs ^ 2) with hg
  have he : Injective (fun x : ℤ × ℤ ↦ (x.1 + x.2, x.1 - x.2)) := fun x y h ↦ by
    simp only [Prod.mk.injEq] at h; ext <;> omega
  have hsq : ∀ a : ℤ, ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := fun a ↦ by
    push_cast; exact sq_abs a
  have hzero : ∀ x ∉ Set.range (fun x : ℤ × ℤ ↦ (x.1 + x.2, x.1 - x.2)), g x = 0 := by
    intro x hx
    have hodd : Odd (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) := by
      rw [← Int.odd_natCast]
      push_cast [hsq]
      rw [← Int.not_even_iff_odd, Int.even_add, Int.even_pow, Int.even_pow]
      intro h
      apply hx
      have : Even (x.1 + x.2) := by rw [Int.even_add]; simpa using h
      obtain ⟨k, hk⟩ := this
      exact ⟨(k, x.1 - k), Prod.ext (by simp) (by simp; omega)⟩
    have h1 : (-1 : K⸨X⸩) ^ (x.1.natAbs ^ 2) * (-1) ^ (x.2.natAbs ^ 2) = -1 := by
      rw [← pow_add, hodd.neg_one_pow]
    simp only [hg, neg_pow q]
    linear_combination q ^ (x.1.natAbs ^ 2) * q ^ (x.2.natAbs ^ 2) * h1
  have hcomp : HasSum (g ∘ fun x : ℤ × ℤ ↦ (x.1 + x.2, x.1 - x.2))
      (2 * (((q ^ 4; q ^ 4)_∞ * (-q ^ 2; q ^ 4)_∞ ^ 2) *
        ((q ^ 4; q ^ 4)_∞ * (-q ^ 2; q ^ 4)_∞ ^ 2))) := by
    refine h3.congr_fun fun x ↦ ?_
    have hn : (x.1 + x.2).natAbs ^ 2 + (x.1 - x.2).natAbs ^ 2 =
        2 * (x.1.natAbs ^ 2 + x.2.natAbs ^ 2) := by
      zify [hsq]; ring
    have e1 : (-1 : K⸨X⸩) ^ ((x.1 + x.2).natAbs ^ 2) * (-1) ^ ((x.1 - x.2).natAbs ^ 2) = 1 := by
      rw [← pow_add, hn, (even_two_mul _).neg_one_pow]
    have e2 : q ^ ((x.1 + x.2).natAbs ^ 2) * q ^ ((x.1 - x.2).natAbs ^ 2) =
        q ^ (2 * x.1.natAbs ^ 2) * q ^ (2 * x.2.natAbs ^ 2) := by
      rw [← pow_add, ← pow_add, hn, mul_add]
    simp only [comp_apply, hg, neg_pow q]
    linear_combination q ^ ((x.1 + x.2).natAbs ^ 2) * q ^ ((x.1 - x.2).natAbs ^ 2) * e1 + 2 * e2
  have hg' := (he.hasSum_iff hzero).mp hcomp
  linear_combination (h1.add h2).unique hg'

end Laurent

end QSeries.Identities
