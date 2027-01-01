module

public import MockTheta.M4Formal
public import MockTheta.Theorem114
public import MockTheta.M4K01
public import MockTheta.M4K02
public import MockTheta.M4K03
public import MockTheta.M4K04
public import MockTheta.M4K05
public import MockTheta.M4K06
public import MockTheta.M4K07
public import MockTheta.M4K08
public import MockTheta.M4K09
public import MockTheta.M4K10
public import MockTheta.M4K11
public import MockTheta.M4K12
import Mathlib.Tactic

/-!
# v106 Theorems 116 and 117 (Observation M14 of v103)

The twelve identities of v106 §2 between the products `T_a N(r, s)` and `(Q)∞ f(a)`
(`m4_id1` … `m4_id12`), from the modularity of the theta products on `Γ(840)` (Schoeneberg's
theorem for the two diagonal binary lattices, `QSeries.Modular.thetaPairMF`), the Sturm bound on
`Γ(840)` (`QSeries.Modular.eq_zero_of_qExpansion_coeff_840`, through v106 Lemma P86) and one
kernel-checked comparison of coefficients below `Q^{18500}` per identity (`MockTheta.M4K01` …
`M4K12`). With Corollary 8 of v104 (and Rogers' identities, Theorem 118 of v107) they give
**Theorem 116**; with Theorems 114, 115 of v105 **Theorem 117**.
-/

@[expose] public section

open Finset Filter WithZero Function
open QSeries.Modular
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.M4

open Theorem31 PropN V107 V104 V105

variable {K : Type*} [Field K]

/-- Identity 1 (`m4_E1`). -/
lemma m4_id1 : (Tser 2 * NRS 1 1 - pp ^ 4 * Tser 3 * NRS 4 1 : K⸨X⸩) =
    (pp; pp)_∞ * (fser 1 + pp ^ 3 * fser 29) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E1) (by unfold m4_posE m4_posA; decide) m4_chk1
    m4_kron1
  simp only [m4_eSer, m4_E1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 1) ⟨0, by norm_num⟩, ← m4_fser_eq (a := 29) ⟨14, by norm_num⟩] at h
  linear_combination h

/-- Identity 2 (`m4_E2`). -/
lemma m4_id2 : (pp * Tser 2 * NRS 3 1 - Tser 3 * NRS 2 1 : K⸨X⸩) =
    -((pp; pp)_∞ * fser 15) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E2) (by unfold m4_posE m4_posA; decide) m4_chk2
    m4_kron2
  simp only [m4_eSer, m4_E2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 15) ⟨7, by norm_num⟩] at h
  linear_combination h

/-- Identity 3 (`m4_E3`). -/
lemma m4_id3 : (pp ^ 4 * Tser 1 * NRS 4 1 - pp * Tser 4 * NRS 1 1 : K⸨X⸩) =
    -(pp * (pp; pp)_∞ * fser 15) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E3) (by unfold m4_posE m4_posA; decide) m4_chk3
    m4_kron3
  simp only [m4_eSer, m4_E3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 15) ⟨7, by norm_num⟩] at h
  linear_combination h

/-- Identity 4 (`m4_E4`). -/
lemma m4_id4 : (Tser 1 * NRS 2 1 - pp ^ 2 * Tser 4 * NRS 3 1 : K⸨X⸩) =
    (pp; pp)_∞ * (fser 13 - pp ^ 2 * fser 27) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E4) (by unfold m4_posE m4_posA; decide) m4_chk4
    m4_kron4
  simp only [m4_eSer, m4_E4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 13) ⟨6, by norm_num⟩, ← m4_fser_eq (a := 27) ⟨13, by norm_num⟩] at h
  linear_combination h

/-- Identity 5 (`m4_E5`). -/
lemma m4_id5 : (-(Tser 2 * NRS 1 3) + pp * Tser 3 * NRS 1 4 : K⸨X⸩) =
    (pp; pp)_∞ * (-fser 11 + pp ^ 3 * fser 31) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E5) (by unfold m4_posE m4_posA; decide) m4_chk5
    m4_kron5
  simp only [m4_eSer, m4_E5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 11) ⟨5, by norm_num⟩, ← m4_fser_eq (a := 31) ⟨15, by norm_num⟩] at h
  linear_combination h

/-- Identity 6 (`m4_E6`). -/
lemma m4_id6 : (-(Tser 2 * NRS 2 4) + Tser 3 * NRS 2 3 : K⸨X⸩) =
    pp ^ 2 * (pp; pp)_∞ * fser 25 := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E6) (by unfold m4_posE m4_posA; decide) m4_chk6
    m4_kron6
  simp only [m4_eSer, m4_E6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 25) ⟨12, by norm_num⟩] at h
  linear_combination h

/-- Identity 7 (`m4_E7`). -/
lemma m4_id7 : (pp * Tser 4 * NRS 1 3 - pp * Tser 1 * NRS 1 4 : K⸨X⸩) =
    pp ^ 2 * (pp; pp)_∞ * fser 25 := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E7) (by unfold m4_posE m4_posA; decide) m4_chk7
    m4_kron7
  simp only [m4_eSer, m4_E7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 25) ⟨12, by norm_num⟩] at h
  linear_combination h

/-- Identity 8 (`m4_E8`). -/
lemma m4_id8 : (pp * Tser 4 * NRS 2 4 - Tser 1 * NRS 2 3 : K⸨X⸩) =
    (pp; pp)_∞ * (-fser 3 + pp * fser 17) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E8) (by unfold m4_posE m4_posA; decide) m4_chk8
    m4_kron8
  simp only [m4_eSer, m4_E8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 3) ⟨1, by norm_num⟩, ← m4_fser_eq (a := 17) ⟨8, by norm_num⟩] at h
  linear_combination h

/-- Identity 9 (`m4_E9`). -/
lemma m4_id9 : (Tser 3 * NRS 1 2 - pp ^ 2 * Tser 2 * NRS 4 2 : K⸨X⸩) =
    (pp; pp)_∞ * (fser 9 + pp * fser 19) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E9) (by unfold m4_posE m4_posA; decide) m4_chk9
    m4_kron9
  simp only [m4_eSer, m4_E9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 9) ⟨4, by norm_num⟩, ← m4_fser_eq (a := 19) ⟨9, by norm_num⟩] at h
  linear_combination h

/-- Identity 10 (`m4_E10`). -/
lemma m4_id10 : (pp * Tser 3 * NRS 3 2 - Tser 2 * NRS 2 2 : K⸨X⸩) =
    -((pp; pp)_∞ * fser 5) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E10) (by unfold m4_posE m4_posA; decide) m4_chk10
    m4_kron10
  simp only [m4_eSer, m4_E10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 5) ⟨2, by norm_num⟩] at h
  linear_combination h

/-- Identity 11 (`m4_E11`). -/
lemma m4_id11 : (-(Tser 1 * NRS 1 2) + pp ^ 3 * Tser 4 * NRS 4 2 : K⸨X⸩) =
    -((pp; pp)_∞ * fser 5) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E11) (by unfold m4_posE m4_posA; decide) m4_chk11
    m4_kron11
  simp only [m4_eSer, m4_E11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 5) ⟨2, by norm_num⟩] at h
  linear_combination h

/-- Identity 12 (`m4_E12`). -/
lemma m4_id12 : (-(Tser 1 * NRS 3 2) + Tser 4 * NRS 2 2 : K⸨X⸩) =
    (pp; pp)_∞ * (pp * fser 23 + pp ^ 3 * fser 33) := by
  have h := m4_eSer_eq_zero (K := K) (E := m4_E12) (by unfold m4_posE m4_posA; decide) m4_chk12
    m4_kron12
  simp only [m4_eSer, m4_E12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ite_true, Bool.false_eq_true, ite_false, zpow_ofNat] at h
  rw [← m4_Tser_eq, ← m4_Tser_eq, ← m4_NRS_eq, ← m4_NRS_eq, ← m4_poch_eq,
    ← m4_fser_eq (a := 23) ⟨11, by norm_num⟩, ← m4_fser_eq (a := 33) ⟨16, by norm_num⟩] at h
  linear_combination h

lemma m4_cancel {Y Z : K⸨X⸩} (h : ((pp : K⸨X⸩); pp)_∞ * (((pp : K⸨X⸩); pp)_∞ * Y) =
    ((pp : K⸨X⸩); pp)_∞ * Z) : ((pp : K⸨X⸩); pp)_∞ * Y = Z :=
  mul_left_cancel₀ pochInf_ne h

/-- The table of Theorem 116 (Observation M14), from Corollary 8 of v104 and `m4_id1` … `m4_id8`.
-/
lemma m4_table116 :
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 0 = fser 1 + pp ^ 3 * fser 29 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 0 = -fser 15 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 1 = -(pp * fser 15) ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 1 = fser 13 - pp ^ 2 * fser 27 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 0 = -fser 11 + pp ^ 3 * fser 31 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 0 = pp * fser 25 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 1 = pp ^ 2 * fser 25 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 1 = -((pp : K⸨X⸩)⁻¹ * fser 3) + fser 17 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := corollary8_products (K := K)
  have hp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  refine ⟨m4_cancel ?_, m4_cancel ?_, m4_cancel ?_, m4_cancel ?_, m4_cancel ?_, m4_cancel ?_,
    m4_cancel ?_, m4_cancel ?_⟩
  · rw [← mul_assoc, ← sq, c1, m4_id1]
  · rw [← mul_assoc, ← sq, c2, m4_id2]; ring
  · rw [← mul_assoc, ← sq, c3, m4_id3]; ring
  · rw [← mul_assoc, ← sq, c4, m4_id4]
  · rw [← mul_assoc, ← sq, c5, m4_id5]
  · rw [← mul_assoc, ← sq, c6, m4_id6]; field_simp
  · rw [← mul_assoc, ← sq, c7, m4_id7]; ring
  · rw [← mul_assoc, ← sq, c8, show Tser 4 * NRS 2 4 - (pp : K⸨X⸩)⁻¹ * Tser 1 * NRS 2 3 =
      (pp : K⸨X⸩)⁻¹ * (pp * Tser 4 * NRS 2 4 - Tser 1 * NRS 2 3) by field_simp, m4_id8]
    field_simp

/-- **Theorem 116** (v106): the eight identities of v106 §2,

* `T₂N(1,1) − Q⁴T₃N(4,1) = (Q)∞(f(1) + Q³f(29))`, `Q·T₂N(3,1) − T₃N(2,1) = −(Q)∞f(15)`,
* `Q⁴T₁N(4,1) − Q·T₄N(1,1) = −Q(Q)∞f(15)`, `T₁N(2,1) − Q²T₄N(3,1) = (Q)∞(f(13) − Q²f(27))`,
* `−T₂N(1,3) + Q·T₃N(1,4) = (Q)∞(−f(11) + Q³f(31))`, `−T₂N(2,4) + T₃N(2,3) = Q²(Q)∞f(25)`,
* `Q·T₄N(1,3) − Q·T₁N(1,4) = Q²(Q)∞f(25)`, `Q·T₄N(2,4) − T₁N(2,3) = (Q)∞(−f(3) + Q·f(17))`,

hold; hence Observation M14 of v103 holds: for `k = 2`,

| | `(Q)∞𝒜*` | `(Q)∞ℬ*` |
|---|---|---|
| `F₁, ℓ = 1` | `f(1) + Q³f(29)` | `−f(15)` |
| `F₁, ℓ = 2` | `−Q·f(15)` | `f(13) − Q²f(27)` |
| `F₃, ℓ = 1` | `−f(11) + Q³f(31)` | `Q·f(25)` |
| `F₃, ℓ = 2` | `Q²·f(25)` | `−Q⁻¹f(3) + f(17)` |

with `f(a) = Σ_{s∈ℤ} (−1)^s Q^{(35s²+as)/2}`, `T_a`, `N(r, s)` as in Corollary 8.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`); `T_a = Tser a`, `N(r, s) = NRS r s`,
`(Q)∞ = (pp; pp)_∞`, `f(a) = fser a`; `𝒜*`, `ℬ*` are `R1 (aSeq pp) (ℓ−1)`, `R1 (bSeq pp) (ℓ−1)`
for `F₁` and `R3 …` for `F₃`, as in `corollary8_products` (v104 Corollary 8, with Rogers'
identities, Theorem 118 of v107). The eight identities (first conjunct) are proved as in v106:
Schoeneberg's theorem for the products of two unary theta series, as modular forms of weight `1`
on `Γ(840)` (proved here from Poisson summation and Gauss sums, not quoted), the valence bound
on `Γ(840)` (Lemma P86, from Mathlib's level-one Sturm bound, with the index
`[SL(2, ℤ) : Γ(840)] ≤ 371 589 120` from a kernel count of unimodular rows), and the coefficients
below `Q^{18500}`, compared by the kernel (`decide +kernel`, Kronecker substitution; no
`native_decide`). The identities hold over `ℂ` by these, and over every field because their
coefficients are integer counts of lattice points.

[formalises: v106 Theorem 116] -/
theorem theorem116 :
    ((Tser 2 * NRS 1 1 - pp ^ 4 * Tser 3 * NRS 4 1 : K⸨X⸩) =
      (pp; pp)_∞ * (fser 1 + pp ^ 3 * fser 29) ∧
    (pp * Tser 2 * NRS 3 1 - Tser 3 * NRS 2 1 : K⸨X⸩) = -((pp; pp)_∞ * fser 15) ∧
    (pp ^ 4 * Tser 1 * NRS 4 1 - pp * Tser 4 * NRS 1 1 : K⸨X⸩) = -(pp * (pp; pp)_∞ * fser 15) ∧
    (Tser 1 * NRS 2 1 - pp ^ 2 * Tser 4 * NRS 3 1 : K⸨X⸩) =
      (pp; pp)_∞ * (fser 13 - pp ^ 2 * fser 27) ∧
    (-(Tser 2 * NRS 1 3) + pp * Tser 3 * NRS 1 4 : K⸨X⸩) =
      (pp; pp)_∞ * (-fser 11 + pp ^ 3 * fser 31) ∧
    (-(Tser 2 * NRS 2 4) + Tser 3 * NRS 2 3 : K⸨X⸩) = pp ^ 2 * (pp; pp)_∞ * fser 25 ∧
    (pp * Tser 4 * NRS 1 3 - pp * Tser 1 * NRS 1 4 : K⸨X⸩) = pp ^ 2 * (pp; pp)_∞ * fser 25 ∧
    (pp * Tser 4 * NRS 2 4 - Tser 1 * NRS 2 3 : K⸨X⸩) =
      (pp; pp)_∞ * (-fser 3 + pp * fser 17)) ∧
    (((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 0 = fser 1 + pp ^ 3 * fser 29 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 0 = -fser 15 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 1 = -(pp * fser 15) ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 1 = fser 13 - pp ^ 2 * fser 27 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 0 = -fser 11 + pp ^ 3 * fser 31 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 0 = pp * fser 25 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 1 = pp ^ 2 * fser 25 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 1 = -((pp : K⸨X⸩)⁻¹ * fser 3) + fser 17) :=
  ⟨⟨m4_id1, m4_id2, m4_id3, m4_id4, m4_id5, m4_id6, m4_id7, m4_id8⟩, m4_table116⟩

/-- **Theorem 117** (v106): for the two components with `α = 3` of v105, in
`rule(A₃(2, ℓ)) = 𝒜*u₀ + ℬ*u₋₁ + 𝒞*`,

| | `(Q)∞𝒜*` | `(Q)∞ℬ*` |
|---|---|---|
| `ℓ = 1` | `f(9) + Q·f(19)` | `−Q⁻¹f(5)` |
| `ℓ = 2` | `−f(5)` | `Q·f(23) + Q³f(33)` |

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`); `𝒜*`, `ℬ*` are `RA3 (aSeq pp) (ℓ−1)`,
`RA3 (bSeq pp) (ℓ−1)` (the rule of Theorem 114 of v105 with the sequences `a_κ`, `b_κ` of
Theorem 115 in place of `u`). Proved from Theorems 114, 115 of v105 and Rogers' identities
(Theorem 118 of v107), all formalised, and the four identities `m4_id9` … `m4_id12`, proved as in
`theorem116`.

[formalises: v106 Theorem 117] -/
theorem theorem117 :
    ((pp : K⸨X⸩); pp)_∞ * RA3 (aSeq pp) 0 = fser 9 + pp * fser 19 ∧
    ((pp : K⸨X⸩); pp)_∞ * RA3 (bSeq pp) 0 = -((pp : K⸨X⸩)⁻¹ * fser 5) ∧
    ((pp : K⸨X⸩); pp)_∞ * RA3 (aSeq pp) 1 = -fser 5 ∧
    ((pp : K⸨X⸩); pp)_∞ * RA3 (bSeq pp) 1 = pp * fser 23 + pp ^ 3 * fser 33 := by
  obtain ⟨a0, a1⟩ := theorem114 (u := aSeq (pp : K⸨X⸩)) v_aSeq
  obtain ⟨b0, b1⟩ := theorem114 (u := bSeq (pp : K⸨X⸩)) v_bSeq
  obtain ⟨h1, h2, h3, h4⟩ := theorem115 (K := K)
  obtain ⟨t00, t01, t10, t11⟩ := theorem118 (K := K)
  have hP : ((pp : K⸨X⸩); pp)_∞ ≠ 0 := pochInf_ne
  have hp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have wPa : wP (aSeq (pp : K⸨X⸩)) = NRS 1 2 / (pp; pp)_∞ := h1.tsum_eq
  have wPb : wP (bSeq (pp : K⸨X⸩)) = NRS 3 2 / (pp; pp)_∞ := h2.tsum_eq
  have wMa : wM (aSeq (pp : K⸨X⸩)) = pp ^ 3 * NRS 4 2 / (pp; pp)_∞ := h3.tsum_eq
  have wMb : wM (bSeq (pp : K⸨X⸩)) = NRS 2 2 / (pp; pp)_∞ := h4.tsum_eq
  refine ⟨m4_cancel ?_, m4_cancel ?_, m4_cancel ?_, m4_cancel ?_⟩
  · calc _ = Tser 3 * NRS 1 2 - pp ^ 2 * Tser 2 * NRS 4 2 := by
          rw [a0, wPa, wMa, ← t01, ← t00]; field_simp
      _ = _ := m4_id9
  · calc _ = (pp : K⸨X⸩)⁻¹ * (pp * Tser 3 * NRS 3 2 - Tser 2 * NRS 2 2) := by
          rw [b0, wPb, wMb, ← t01, ← t00]; field_simp
      _ = _ := by rw [m4_id10]; ring
  · calc _ = -(Tser 1 * NRS 1 2) + pp ^ 3 * Tser 4 * NRS 4 2 := by
          rw [a1, wPa, wMa, ← t10, ← t11]; field_simp
      _ = _ := by rw [m4_id11]; ring
  · calc _ = -(Tser 1 * NRS 3 2) + Tser 4 * NRS 2 2 := by
          rw [b1, wPb, wMb, ← t10, ← t11]; field_simp
      _ = _ := m4_id12

end MockTheta.M4
