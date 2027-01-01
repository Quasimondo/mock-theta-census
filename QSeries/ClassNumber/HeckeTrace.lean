module

public import QSeries.ClassNumber.HeckeElement
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Popa–Zagier's Hecke element: sums over matrices of determinant `n`

For a function `f` of integer matrices with finitely many nonzero values on determinant `n`
(`FinDet n f`), `detSum n P f = Σ_{det N = n, P N} f N`. The coefficients of Popa–Zagier's
element `T̃` (`hk = heckeW`) and of the auxiliary elements of `HeckeElement` have this property
(`finDet_hk`, …: their nonzero values lie in the box `[−4n, 4n]⁴`).

The main result is the "Hecke equivariance" (their property (A)) in the form needed for the odd
class number relation: for odd `n ≥ 1`,
`Σ_{det N = n, c even} (T̃(N) − T̃(S⁻¹N)) = 2σ(n)` (`detSum_zeta_even`).

The proof groups the matrices by their bottom row `v = (c, d)`: the row sums `B(v)` of
`ζ(N) = T̃(N) − T̃(S⁻¹N)` satisfy `B(v) + B(vS) = 0` and `B(v) + B(vU⁻¹) + B(vU) = 0`
(`rowSum_S`, `rowSum_U`, from the two equations (16) of `HeckeElement`), hence
`B(c, d) = B(c, c + d) + B(c + d, d)`, which forces `B = 0` off the axes by descent on `c + d`
(`rowSum_eq_zero`); on the axis `B(0, d) = |d|` for `d ∣ n` (`rowSum_axis`).
-/

@[expose] public section

open Finset

namespace QSeries.ClassNumber

/-! ## Sums over matrices of determinant `n` -/

/-- `f` has finitely many nonzero values on matrices of determinant `n`. -/
def FinDet (n : ℤ) (f : Mat4 → ℚ) : Prop := {N : Mat4 | det4 N = n ∧ f N ≠ 0}.Finite

open Classical in
/-- `Σ_{det N = n, P N} f N` (a finite sum when `FinDet n f`). -/
noncomputable def detSum (n : ℤ) (P : Mat4 → Prop) (f : Mat4 → ℚ) : ℚ :=
  ∑ᶠ N, if det4 N = n ∧ P N then f N else 0

section DetSum

variable {n : ℤ} {P Q : Mat4 → Prop} {f g : Mat4 → ℚ}

open Classical in
lemma FinDet.support (hf : FinDet n f) :
    (Function.support fun N ↦ if det4 N = n ∧ P N then f N else 0).Finite := by
  refine hf.subset fun N hN ↦ ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hN
  obtain ⟨⟨h1, -⟩, h2⟩ := hN
  exact ⟨h1, h2⟩

lemma FinDet.add (hf : FinDet n f) (hg : FinDet n g) : FinDet n fun N ↦ f N + g N := by
  refine (hf.union hg).subset fun N hN ↦ ?_
  obtain ⟨h1, h2⟩ := hN
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
  exact h2 (by show f N + g N = 0; rw [h.1 h1, h.2 h1, add_zero])

lemma FinDet.neg (hf : FinDet n f) : FinDet n fun N ↦ -f N := by
  refine hf.subset fun N hN ↦ ⟨hN.1, fun h ↦ hN.2 (by show -f N = 0; rw [h, neg_zero])⟩

lemma FinDet.sub (hf : FinDet n f) (hg : FinDet n g) : FinDet n fun N ↦ f N - g N := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma FinDet.const_mul (r : ℚ) (hf : FinDet n f) : FinDet n fun N ↦ r * f N := by
  refine hf.subset fun N hN ↦ ⟨hN.1, fun h ↦ hN.2 (by show r * f N = 0; rw [h, mul_zero])⟩

lemma FinDet.comp (hf : FinDet n f) (e : Mat4 ≃ Mat4) (he : ∀ N, det4 (e N) = det4 N) :
    FinDet n fun N ↦ f (e N) := by
  have : {N : Mat4 | det4 N = n ∧ f (e N) ≠ 0} = e ⁻¹' {N | det4 N = n ∧ f N ≠ 0} := by
    ext N; simp [he]
  rw [FinDet, this]
  exact hf.preimage e.injective.injOn

lemma finDet_of_box (K : ℤ) (h : ∀ N, det4 N = n → f N ≠ 0 → N ∈ box K) : FinDet n f :=
  (box K).finite_toSet.subset fun N hN ↦ h N hN.1 hN.2

lemma detSum_add (hf : FinDet n f) (hg : FinDet n g) :
    detSum n P (fun N ↦ f N + g N) = detSum n P f + detSum n P g := by
  classical
  unfold detSum
  rw [← finsum_add_distrib hf.support hg.support]
  exact finsum_congr fun N ↦ by split_ifs <;> simp

lemma detSum_neg : detSum n P (fun N ↦ -f N) = -detSum n P f := by
  classical
  unfold detSum
  rw [← finsum_neg_distrib]
  exact finsum_congr fun N ↦ by split_ifs <;> simp

lemma detSum_sub (hf : FinDet n f) (hg : FinDet n g) :
    detSum n P (fun N ↦ f N - g N) = detSum n P f - detSum n P g := by
  simp only [sub_eq_add_neg]
  rw [detSum_add hf hg.neg, detSum_neg]

lemma detSum_const_mul (r : ℚ) : detSum n P (fun N ↦ r * f N) = r * detSum n P f := by
  classical
  unfold detSum
  rw [mul_finsum]
  exact finsum_congr fun N ↦ by split_ifs <;> simp

lemma detSum_congr (h : ∀ N, det4 N = n → P N → f N = g N) : detSum n P f = detSum n P g := by
  classical
  unfold detSum
  refine finsum_congr fun N ↦ ?_
  by_cases h1 : det4 N = n ∧ P N
  · rw [if_pos h1, if_pos h1, h N h1.1 h1.2]
  · rw [if_neg h1, if_neg h1]

lemma detSum_congr_pred (h : ∀ N, det4 N = n → (P N ↔ Q N)) : detSum n P f = detSum n Q f := by
  classical
  unfold detSum
  refine finsum_congr fun N ↦ ?_
  by_cases h1 : det4 N = n
  · simp only [h1, h N h1, true_and]
  · simp only [h1, false_and, ite_false]

/-- Change of variables by a determinant-preserving bijection. -/
lemma detSum_equiv (e : Mat4 ≃ Mat4) (he : ∀ N, det4 (e N) = det4 N) (hPQ : ∀ N, P (e N) ↔ Q N) :
    detSum n Q (fun N ↦ f (e N)) = detSum n P f := by
  classical
  unfold detSum
  rw [← finsum_comp_equiv e (f := fun N ↦ if det4 N = n ∧ P N then f N else 0)]
  exact finsum_congr fun N ↦ by simp only [he, hPQ]

lemma detSum_eq_zero (h : ∀ N, det4 N = n → P N → f N = 0) : detSum n P f = 0 := by
  classical
  unfold detSum
  refine finsum_eq_zero_of_forall_eq_zero fun N ↦ ?_
  by_cases h1 : det4 N = n ∧ P N
  · rw [if_pos h1, h N h1.1 h1.2]
  · rw [if_neg h1]

open Classical in
/-- A `detSum` as a finite sum over a finset containing the support. -/
lemma detSum_eq_sum (s : Finset Mat4) (hs : ∀ N, det4 N = n → P N → f N ≠ 0 → N ∈ s) :
    detSum n P f = ∑ N ∈ s.filter (fun N ↦ det4 N = n ∧ P N), f N := by
  classical
  unfold detSum
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_, sum_filter]
  intro N hN
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hN
  obtain ⟨h1, h2⟩ := hN
  exact hs N h1.1 h1.2 h2

end DetSum

/-! ## Matrices: maps and bounds -/

/-- A function of four integers as a function of matrices. -/
def fn4 (f : ℤ → ℤ → ℤ → ℤ → ℚ) (N : Mat4) : ℚ := f N.1 N.2.1 N.2.2.1 N.2.2.2

/-- A bijection of `Mat4` from a map and its inverse. -/
def mkE (f g : Mat4 → Mat4) (h1 : ∀ N, g (f N) = N) (h2 : ∀ N, f (g N) = N) : Mat4 ≃ Mat4 :=
  ⟨f, g, h1, h2⟩

/-- `N ↦ −N`. -/
def eNeg : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (-N.1, -N.2.1, -N.2.2.1, -N.2.2.2)) (fun N ↦ (-N.1, -N.2.1, -N.2.2.1, -N.2.2.2))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `N ↦ NS = [[b, −a], [d, −c]]`. -/
def eRS : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.2.1, -N.1, N.2.2.2, -N.2.2.1)) (fun N ↦ (-N.2.1, N.1, -N.2.2.2, N.2.2.1))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `N ↦ NU⁻¹ = [[−b, a + b], [−d, c + d]]`. -/
def eRUi : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (-N.2.1, N.1 + N.2.1, -N.2.2.2, N.2.2.1 + N.2.2.2))
    (fun N ↦ (N.1 + N.2.1, -N.1, N.2.2.1 + N.2.2.2, -N.2.2.1))
    (fun _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp <;> ring)

/-- `N ↦ NU = [[a + b, −a], [c + d, −c]]`. -/
def eRU : Mat4 ≃ Mat4 := eRUi.symm

/-- `N ↦ TN = [[a + c, b + d], [c, d]]`. -/
def eLT : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.1 + N.2.2.1, N.2.1 + N.2.2.2, N.2.2.1, N.2.2.2))
    (fun N ↦ (N.1 - N.2.2.1, N.2.1 - N.2.2.2, N.2.2.1, N.2.2.2))
    (fun _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp <;> ring)

/-- `N ↦ S⁻¹N = [[c, d], [−a, −b]]`. -/
def eLSi : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.2.2.1, N.2.2.2, -N.1, -N.2.1)) (fun N ↦ (-N.2.2.1, -N.2.2.2, N.1, N.2.1))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `N ↦ U⁻¹NS = [[d, −c], [d − b, a − c]]`. -/
def eF1 : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.2.2.2, -N.2.2.1, N.2.2.2 - N.2.1, N.1 - N.2.2.1))
    (fun N ↦ (N.2.2.2 - N.2.1, N.1 - N.2.2.1, -N.2.1, N.1))
    (fun _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp <;> ring)

/-- `N ↦ UN = [[a − c, b − d], [a, b]]`. -/
def eF2 : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.1 - N.2.2.1, N.2.1 - N.2.2.2, N.1, N.2.1))
    (fun N ↦ (N.2.2.1, N.2.2.2, N.2.2.1 - N.1, N.2.2.2 - N.2.1))
    (fun _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp <;> ring)

/-- `N ↦ SNU⁻¹ = [[d, −c − d], [−b, a + b]]`. -/
def eG1 : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.2.2.2, -N.2.2.1 - N.2.2.2, -N.2.1, N.1 + N.2.1))
    (fun N ↦ (N.2.2.2 + N.2.2.1, -N.2.2.1, -N.1 - N.2.1, N.1))
    (fun _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp <;> ring)

/-- `N ↦ SNS = [[−d, c], [b, −a]]`. -/
def eX1 : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (-N.2.2.2, N.2.2.1, N.2.1, -N.1)) (fun N ↦ (-N.2.2.2, N.2.2.1, N.2.1, -N.1))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `N ↦ UNU⁻¹ = [[d − b, a + b − c − d], [−b, a + b]]`. -/
def eY1 : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.2.2.2 - N.2.1, N.1 + N.2.1 - N.2.2.1 - N.2.2.2, -N.2.1, N.1 + N.2.1))
    (fun N ↦ (N.2.2.2 + N.2.2.1, -N.2.2.1, N.2.2.2 - N.1 + N.2.2.1 - N.2.1, N.1 - N.2.2.1))
    (fun _ ↦ by ext <;> simp <;> ring) (fun _ ↦ by ext <;> simp <;> ring)

/-- `N ↦ [[−a, b], [c, −d]]`. -/
def eRefl : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (-N.1, N.2.1, N.2.2.1, -N.2.2.2)) (fun N ↦ (-N.1, N.2.1, N.2.2.1, -N.2.2.2))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `N ↦ S⁻¹NS = [[d, −c], [−b, a]]`. -/
def eConjS : Mat4 ≃ Mat4 :=
  mkE (fun N ↦ (N.2.2.2, -N.2.2.1, -N.2.1, N.1)) (fun N ↦ (N.2.2.2, -N.2.2.1, -N.2.1, N.1))
    (fun _ ↦ by simp) (fun _ ↦ by simp)

lemma det_eNeg (N : Mat4) : det4 (eNeg N) = det4 N := by
  simp [eNeg, mkE, det4]
lemma det_eRS (N : Mat4) : det4 (eRS N) = det4 N := by
  simp [eRS, mkE, det4]; ring
lemma det_eRUi (N : Mat4) : det4 (eRUi N) = det4 N := by
  simp [eRUi, mkE, det4]; ring
lemma det_eRU (N : Mat4) : det4 (eRU N) = det4 N := by
  simp [eRU, eRUi, mkE, det4]; ring
lemma det_eLT (N : Mat4) : det4 (eLT N) = det4 N := by
  simp [eLT, mkE, det4]; ring
lemma det_eLSi (N : Mat4) : det4 (eLSi N) = det4 N := by
  simp [eLSi, mkE, det4]; ring
lemma det_eF1 (N : Mat4) : det4 (eF1 N) = det4 N := by
  simp [eF1, mkE, det4]; ring
lemma det_eF2 (N : Mat4) : det4 (eF2 N) = det4 N := by
  simp [eF2, mkE, det4]; ring
lemma det_eG1 (N : Mat4) : det4 (eG1 N) = det4 N := by
  simp [eG1, mkE, det4]; ring
lemma det_eX1 (N : Mat4) : det4 (eX1 N) = det4 N := by
  simp [eX1, mkE, det4]; ring
lemma det_eY1 (N : Mat4) : det4 (eY1 N) = det4 N := by
  simp [eY1, mkE, det4]; ring
lemma det_eRefl (N : Mat4) : det4 (eRefl N) = det4 N := by
  simp [eRefl, mkE, det4]
lemma det_eConjS (N : Mat4) : det4 (eConjS N) = det4 N := by
  simp [eConjS, mkE, det4]; ring

/-! ### Bounds for the supports -/

lemma pzW2_ne_zero {x y : ℤ} (h : pzW2 x y ≠ 0) : x ≤ y := by
  unfold pzW2 at h; split_ifs at h <;> first | omega | simp at h

lemma pzW3_ne_zero {x y z : ℤ} (h : pzW3 x y z ≠ 0) : x ≤ y ∧ y ≤ z := by
  unfold pzW3 at h; split_ifs at h with h1 <;> first | exact h1 | simp at h

lemma pzW4_ne_zero {x y z u : ℤ} (h : pzW4 x y z u ≠ 0) : x ≤ y ∧ y ≤ z ∧ z ≤ u := by
  unfold pzW4 at h; split_ifs at h with h1 <;> first | exact h1 | simp at h

lemma pzWV_ne_zero {x y z : ℤ} (h : pzWV x y z ≠ 0) : x ≤ y ∧ x ≤ z := by
  unfold pzWV at h; split_ifs at h with h1 <;> first | exact h1 | simp at h

/-- An elliptic matrix with `|a − d| ≤ c`, `|a − d| ≤ −b`, `b < 0 < c` lies in `[−4n, 4n]⁴`
(`4n = (a + d)² − (a − d)² − 4bc ≥ (a + d)² + 3c(−b)`). -/
lemma ell_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h1 : |a - d| ≤ c)
    (h2 : |a - d| ≤ -b) (hb : b < 0) (hc : 0 < c) : ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  have he := abs_nonneg (a - d)
  have hsq : (a - d) ^ 2 ≤ c * -b := by
    rw [← sq_abs]; nlinarith [mul_le_mul h1 h2 he hc.le]
  have key : (a + d) ^ 2 + 3 * (c * -b) ≤ 4 * n := by rw [← hdet]; nlinarith
  have hm := sq_nonneg (a + d)
  have hcb : 1 ≤ c * -b := by nlinarith
  have hn : 1 ≤ n := by nlinarith
  have hc' : c ≤ c * -b := by nlinarith
  have hb' : -b ≤ c * -b := by nlinarith
  have hs : (a + d) ^ 2 ≤ 4 * n * n := by nlinarith
  have hs' : |a + d| ≤ 2 * n := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_le] at h1 hs'
  rw [mem_box]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega

lemma pzT1_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzT1 a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzT1 at h
  split_ifs at h with h0
  · obtain ⟨h1, h2⟩ := pzW3_ne_zero h
    have hd : 0 < d := by omega
    have ha : 0 < a := by omega
    rcases le_or_gt 0 b with hb | hb
    · have e1 : b * c ≤ (d - a) * c := mul_le_mul_of_nonneg_right (by omega) h0.1
      have e2 : d ≤ n := by nlinarith
      have e3 : a ≤ n := by nlinarith
      rw [mem_box]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega
    · have e1 : 0 ≤ -b * c := by nlinarith
      have e2 : d ≤ n := by nlinarith
      have e3 : a ≤ n := by nlinarith
      rw [mem_box]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega
  · exact absurd rfl h

lemma pzH_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzH a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  refine pzT1_mem_box hdet ?_
  unfold pzH at h; unfold pzT1
  split_ifs at h with h0
  · rw [if_pos ⟨by omega, by omega⟩]; exact h
  · exact absurd rfl h

lemma pzY_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzY a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  refine pzT1_mem_box hdet ?_
  unfold pzY at h; unfold pzT1
  split_ifs at h with h0
  · rw [if_pos ⟨by omega, by omega⟩]; exact h
  · exact absurd rfl h

lemma pzT3_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzT3 a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzT3 at h
  split_ifs at h with h0
  · obtain ⟨h1, h2, h3⟩ := pzW4_ne_zero h
    exact ell_mem_box hdet (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by omega) (by omega)
  · exact absurd rfl h

lemma pzT4_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzT4 a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzT4 at h
  split_ifs at h with h0
  · obtain ⟨h1, h2, h3⟩ := pzW4_ne_zero h
    exact ell_mem_box hdet (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by omega) (by omega)
  · exact absurd rfl h

lemma pzE_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzE a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzE at h
  by_cases h0 : b < 0 ∧ 0 < c ∧ 0 ≤ a - d
  · rw [if_pos h0] at h
    obtain ⟨h1, h2⟩ := pzWV_ne_zero (right_ne_zero_of_mul h)
    exact ell_mem_box hdet (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by omega) (by omega)
  · rw [if_neg h0] at h; exact absurd rfl h

lemma pzF_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzF a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzF at h
  by_cases h0 : d ≤ b ∧ b < 0 ∧ 0 < c ∧ 0 ≤ a - d
  · rw [if_pos h0] at h
    obtain ⟨h1, h2⟩ := pzWV_ne_zero (right_ne_zero_of_mul h)
    exact ell_mem_box hdet (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by omega) (by omega)
  · rw [if_neg h0] at h; exact absurd rfl h

lemma pzG_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzG a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzG at h
  by_cases h0 : a ≤ 0 ∧ b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ a - d ≤ -b ∧ a ≤ -b - c
  · exact ell_mem_box hdet (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by omega) (by omega)
  · rw [if_neg h0] at h; exact absurd rfl h

lemma triW_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : triW a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  obtain ⟨h1, h2, h3, h4⟩ := triW_ne_zero h
  exact ell_mem_box hdet (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by omega) (by omega)

lemma pzX_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzX a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzX at h
  split_ifs at h with h0
  · have h1 := pzW2_ne_zero (left_ne_zero_of_mul h)
    have h2 := pzW2_ne_zero (right_ne_zero_of_mul h)
    have e1 : 0 ≤ -b * c := by nlinarith
    have e2 : d ≤ a * d := by nlinarith
    have e3 : a ≤ a * d := by nlinarith
    have e4 : c ≤ -b * c := by nlinarith
    have e5 : -b ≤ -b * c := by nlinarith
    rw [mem_box]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> nlinarith
  · exact absurd rfl h

lemma pzZ_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzZ a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzZ at h
  split_ifs at h with h0
  · obtain ⟨h1, h2⟩ := pzW3_ne_zero h
    rcases le_or_gt 1 d with hd | hd
    · have e1 : c ≤ -b * c := by nlinarith
      have e2 : -b ≤ -b * c := by nlinarith
      have e3 : d ≤ a * d := by nlinarith
      have e4 : a ≤ a * d := by nlinarith
      rw [mem_box]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> nlinarith
    · -- `d ≤ 0`, `a ≤ c + d ≤ c`: `n ≥ a(a − c) + c² ≥ 3c²/4`
      have e1 : a * (a - c) ≤ a * d := mul_le_mul_of_nonneg_left (by omega) h0.1.le
      have e2 : c * c ≤ -b * c := mul_le_mul_of_nonneg_right (by omega) h0.2.le
      have e3 : 3 * (c * c) ≤ 4 * n := by nlinarith [sq_nonneg (2 * a - c)]
      have e4 : c ≤ c * c := by nlinarith
      have e5 : -b * c ≤ n + c * c := by nlinarith
      have e6 : -b ≤ -b * c := by nlinarith
      rw [mem_box]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> nlinarith
  · exact absurd rfl h

lemma pzJ_mem_box {n a b c d : ℤ} (hdet : a * d - b * c = n) (h : pzJ a b c d ≠ 0) :
    ((a, b, c, d) : Mat4) ∈ box (4 * n) := by
  unfold pzJ at h
  split_ifs at h with h0
  · obtain ⟨h1, h2, h3, h4⟩ := h0
    have ha : a = d + c := by omega
    have hb : b = -c := by omega
    subst ha hb
    have e1 : 3 * (c * c) ≤ 4 * n := by rw [← hdet]; nlinarith [sq_nonneg (2 * d + c)]
    have e2 : 3 * (d * d) ≤ 4 * n := by rw [← hdet]; nlinarith [sq_nonneg (d + 2 * c)]
    have hc : 0 ≤ c := by omega
    have e3 : c ≤ c * c ∨ c = 0 := by
      rcases eq_or_lt_of_le hc with h | h
      · right; omega
      · left; nlinarith
    have e4 : -d ≤ d * d ∨ d = 0 := by
      rcases eq_or_lt_of_le h3 with h | h
      · right; omega
      · left; nlinarith
    rw [mem_box]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> omega
  · exact absurd rfl h

/-- The symmetrisation of a function supported in a box. -/
lemma finDet_symm4 {n : ℤ} (f : ℤ → ℤ → ℤ → ℤ → ℚ)
    (hf : ∀ a b c d, a * d - b * c = n → f a b c d ≠ 0 → ((a, b, c, d) : Mat4) ∈ box (4 * n)) :
    FinDet n (fn4 (symm4 f)) := by
  refine finDet_of_box (4 * n) fun ⟨a, b, c, d⟩ hdet h ↦ ?_
  simp only [det4] at hdet
  simp only [fn4, symm4] at h
  by_cases h1 : f a b c d = 0
  · rw [h1, zero_add] at h
    have := hf (-a) (-b) (-c) (-d) (by rw [← hdet]; ring) h
    rw [mem_box] at this ⊢
    dsimp only at this ⊢
    omega
  · exact hf a b c d hdet h1

/-! ## The Hecke element as a function of matrices -/

lemma symm4_args (f : ℤ → ℤ → ℤ → ℤ → ℚ) {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') : symm4 f a b c d = symm4 f a' b' c' d' := by
  subst h1 h2 h3 h4; rfl

lemma symm4_args_neg (f : ℤ → ℤ → ℤ → ℤ → ℚ) {a b c d a' b' c' d' : ℤ} (h1 : a = -a')
    (h2 : b = -b') (h3 : c = -c') (h4 : d = -d') : symm4 f a b c d = symm4 f a' b' c' d' := by
  subst h1 h2 h3 h4; exact symm4_neg f a' b' c' d'

lemma heckeW_args_neg {a b c d a' b' c' d' : ℤ} (h1 : a = -a') (h2 : b = -b') (h3 : c = -c')
    (h4 : d = -d') : heckeW a b c d = heckeW a' b' c' d' := by
  subst h1 h2 h3 h4; exact heckeW_neg a' b' c' d'

/-- `T̃` as a function of matrices. -/
def hk (N : Mat4) : ℚ := fn4 heckeW N

/-- `ζ(N) = T̃(N) − T̃(S⁻¹N)`, the coefficient of `(1 − S)T̃`. -/
def zeta (N : Mat4) : ℚ := hk N - hk (eLSi N)

/-- `F`, `G`, `T₁` as functions of matrices. -/
def fF (N : Mat4) : ℚ := fn4 (symm4 pzF) N
def fG (N : Mat4) : ℚ := fn4 (symm4 pzG) N

/-- `W = (1 + U + U²) F (1 + S)` at `N`. -/
def Wf (N : Mat4) : ℚ :=
  fF N + fF (eRS N) + fF (eF2.symm N) + fF (eF1 N) + fF (eF2 N) + fF (eRS (eF2 N))

/-- `Ψ = G (1 + U + U²)` at `N`. -/
def Psi (N : Mat4) : ℚ := fG N + fG (eRUi N) + fG (eRU N)

section Fin

variable {n : ℤ}

lemma finDet_T1 : FinDet n (fn4 (symm4 pzT1)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzT1_mem_box h h'
lemma finDet_T3 : FinDet n (fn4 (symm4 pzT3)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzT3_mem_box h h'
lemma finDet_T4 : FinDet n (fn4 (symm4 pzT4)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzT4_mem_box h h'
lemma finDet_fF : FinDet n fF :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzF_mem_box h h'
lemma finDet_fG : FinDet n fG :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzG_mem_box h h'
lemma finDet_J : FinDet n (fn4 (symm4 pzJ)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzJ_mem_box h h'
lemma finDet_E : FinDet n (fn4 (symm4 pzE)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzE_mem_box h h'
lemma finDet_H : FinDet n (fn4 (symm4 pzH)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzH_mem_box h h'
lemma finDet_X : FinDet n (fn4 (symm4 pzX)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzX_mem_box h h'
lemma finDet_Y : FinDet n (fn4 (symm4 pzY)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzY_mem_box h h'
lemma finDet_Z : FinDet n (fn4 (symm4 pzZ)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ pzZ_mem_box h h'
lemma finDet_tw : FinDet n (fn4 (symm4 triW)) :=
  finDet_symm4 _ fun _ _ _ _ h h' ↦ triW_mem_box h h'

lemma finDet_hk : FinDet n hk :=
  ((finDet_T1.sub (finDet_T1.comp eRUi det_eRUi)).sub finDet_T3).sub finDet_T4

lemma finDet_zeta : FinDet n zeta := finDet_hk.sub (finDet_hk.comp eLSi det_eLSi)

lemma finDet_Wf : FinDet n Wf :=
  ((((finDet_fF.add (finDet_fF.comp eRS det_eRS)).add
    (finDet_fF.comp eF2.symm fun N ↦ by rw [← det_eF2, Equiv.apply_symm_apply])).add
    (finDet_fF.comp eF1 det_eF1)).add (finDet_fF.comp eF2 det_eF2)).add
    (finDet_fF.comp (eF2.trans eRS) fun N ↦ by
      rw [Equiv.trans_apply, det_eRS, det_eF2])

end Fin

/-! ## Pointwise relations -/

lemma eRU_apply (N : Mat4) : eRU N = (N.1 + N.2.1, -N.1, N.2.2.1 + N.2.2.2, -N.2.2.1) := rfl

lemma eLSi_symm_apply (N : Mat4) : eLSi.symm N = (-N.2.2.1, -N.2.2.2, N.1, N.2.1) := rfl

/-- From the first equation (16): `T̃(N) + T̃(NS) = −W(N)`. -/
lemma hk_add_hk_S (N : Mat4) : hk N + hk (eRS N) = -Wf N := by
  obtain ⟨a, b, c, d⟩ := N
  dsimp only [hk, Wf, fF, fn4, eRS, eF1, eF2, mkE, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  have h1 := heckeW_eq_F a b c d
  have h2 := heckeW_eq_F b (-a) d (-c)
  have e1 : symm4 pzF (-c) (-d) (-c - -a) (b - d) = symm4 pzF c d (c - a) (d - b) :=
    symm4_args_neg _ (by ring) (by ring) (by ring) (by ring)
  have e2 : symm4 pzF (b - d) (-a - -c) b (-a) = symm4 pzF (b - d) (-(a - c)) b (-a) :=
    symm4_args _ (by ring) (by ring) (by ring) (by ring)
  have e3 : symm4 pzT1 (-a) (-b) (-c) (-d) = symm4 pzT1 a b c d := symm4_neg _ a b c d
  linarith

/-- `W(S⁻¹N) = W(TN)` (`S⁻¹ = U⁻¹T`, and `W` is invariant under `N ↦ U⁻¹N`). -/
lemma Wf_eLSi (N : Mat4) : Wf (eLSi N) = Wf (eLT N) := by
  obtain ⟨a, b, c, d⟩ := N
  dsimp only [Wf, fF, fn4, eRS, eF1, eF2, eLSi, eLT, mkE, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [symm4_args pzF (a := c) (a' := c) rfl rfl (by ring : -a = c - (a + c))
      (by ring : -b = d - (b + d)),
    symm4_args pzF (a := d) (a' := d) rfl rfl (by ring : -b = d - (b + d))
      (by ring : - -a = a + c - c),
    symm4_args_neg pzF (a := -a) (a' := a + c - c) (by ring) (by ring : -b = -(b + d - d))
      (by ring : -a - c = -(a + c)) (by ring : -b - d = -(b + d)),
    symm4_args_neg pzF (a := -b) (a' := b + d - d) (by ring) (by ring : - -a = -(-(a + c - c)))
      (by ring : -b - d = -(b + d)) (by ring : c - -a = -(-(a + c))),
    symm4_args pzF (a := c - -a) (a' := a + c) (by ring) (by ring : d - -b = b + d) rfl rfl,
    symm4_args pzF (a := d - -b) (a' := b + d) (by ring) (by ring : -(c - -a) = -(a + c)) rfl rfl]
  ring

/-- From the second equation (16):
`T̃(N) + T̃(NU⁻¹) + T̃(NU) = −Ψ(N) − Ψ(SN)`, `SN = [[−c, −d], [a, b]]`. -/
lemma hk_sum_U (N : Mat4) :
    hk N + hk (eRUi N) + hk (eRU N) = -Psi N - Psi (eLSi.symm N) := by
  obtain ⟨a, b, c, d⟩ := N
  rw [eLSi_symm_apply]
  dsimp only [hk, Psi, fG, fn4, eRUi, eRU_apply, mkE, Equiv.coe_fn_mk]
  have h1 := heckeW_eq_G a b c d
  have h2 := heckeW_eq_G (-b) (a + b) (-d) (c + d)
  have h3 := heckeW_eq_G (a + b) (-a) (c + d) (-c)
  have g1 : symm4 pzG d (-c - d) (-b) (a + b) = symm4 pzG (- -d) (-c + -d) (-b) (a + b) :=
    symm4_args _ (by ring) (by ring) (by ring) (by ring)
  have g2 : symm4 pzG (c + d) (- -d - (c + d)) (-(a + b)) (-b + (a + b)) =
      symm4 pzG (-c + -d) (- -c) (a + b) (-a) :=
    symm4_args_neg _ (by ring) (by ring) (by ring) (by ring)
  have g3 : symm4 pzG (-c) (-(c + d) - -c) (- -a) (a + b + -a) = symm4 pzG (-c) (-d) a b :=
    symm4_args _ (by ring) (by ring) (by ring) (by ring)
  have t1 : symm4 pzT1 (-(a + b)) (-b + (a + b)) (-(c + d)) (-d + (c + d)) =
      symm4 pzT1 (a + b) (-a) (c + d) (-c) :=
    symm4_args_neg _ (by ring) (by ring) (by ring) (by ring)
  have t2 : symm4 pzT1 (- -a) (a + b + -a) (- -c) (c + d + -c) = symm4 pzT1 a b c d :=
    symm4_args _ (by ring) (by ring) (by ring) (by ring)
  have j1 : symm4 pzJ (-(a + b)) (-b + (a + b)) (-(c + d)) (-d + (c + d)) =
      symm4 pzJ (a + b) (-a) (c + d) (-c) :=
    symm4_args_neg _ (by ring) (by ring) (by ring) (by ring)
  have j2 : symm4 pzJ (- -a) (a + b + -a) (- -c) (c + d + -c) = symm4 pzJ a b c d :=
    symm4_args _ (by ring) (by ring) (by ring) (by ring)
  linarith

lemma Psi_neg (N : Mat4) : Psi (eNeg N) = Psi N := by
  obtain ⟨a, b, c, d⟩ := N
  dsimp only [Psi, fG, fn4, eRUi, eRU_apply, eNeg, mkE, Equiv.coe_fn_mk]
  have g1 : symm4 pzG (-a) (-b) (-c) (-d) = symm4 pzG a b c d := symm4_neg _ a b c d
  have g2 : symm4 pzG (- -b) (-a + -b) (- -d) (-c + -d) = symm4 pzG (-b) (a + b) (-d) (c + d) :=
    symm4_args_neg _ (by ring) (by ring) (by ring) (by ring)
  have g3 : symm4 pzG (-a + -b) (- -a) (-c + -d) (- -c) = symm4 pzG (a + b) (-a) (c + d) (-c) :=
    symm4_args_neg _ (by ring) (by ring) (by ring) (by ring)
  linarith

/-- From the first equation (16): `ζ(N) + ζ(NS) = W(TN) − W(N)`. -/
lemma zeta_add_zeta_S (N : Mat4) : zeta N + zeta (eRS N) = Wf (eLT N) - Wf N := by
  have h1 := hk_add_hk_S N
  have h2 := hk_add_hk_S (eLSi N)
  have e : eRS (eLSi N) = eLSi (eRS N) := by
    obtain ⟨a, b, c, d⟩ := N; simp [eRS, eLSi, mkE]
  rw [e, Wf_eLSi] at h2
  unfold zeta
  linarith

/-- From the second equation (16): `ζ(N) + ζ(NU⁻¹) + ζ(NU) = 0`. -/
lemma zeta_sum_U (N : Mat4) : zeta N + zeta (eRUi N) + zeta (eRU N) = 0 := by
  have h1 := hk_sum_U N
  have h2 := hk_sum_U (eLSi N)
  have e1 : eRUi (eLSi N) = eLSi (eRUi N) := by
    obtain ⟨a, b, c, d⟩ := N; simp only [eRUi, eLSi, mkE, Equiv.coe_fn_mk]; ext <;> simp; ring
  have e2 : eRU (eLSi N) = eLSi (eRU N) := by
    obtain ⟨a, b, c, d⟩ := N; simp only [eRU_apply, eLSi, mkE, Equiv.coe_fn_mk]; ext <;> simp
    ring
  have e3 : eLSi.symm N = eNeg (eLSi N) := by
    obtain ⟨a, b, c, d⟩ := N; simp [eLSi, eNeg, mkE]
  rw [e1, e2, Equiv.symm_apply_apply] at h2
  rw [e3, Psi_neg] at h1
  unfold zeta
  linarith

lemma zeta_neg (N : Mat4) : zeta (eNeg N) = zeta N := by
  obtain ⟨a, b, c, d⟩ := N
  dsimp only [zeta, hk, fn4, eNeg, eLSi, mkE, Equiv.coe_fn_mk]
  have h1 := heckeW_neg a b c d
  have h2 : heckeW (-c) (-d) (- -a) (- -b) = heckeW c d (-a) (-b) :=
    heckeW_args_neg (by ring) (by ring) (by ring) (by ring)
  linarith

/-! ## Row sums and the descent -/

/-- The bottom row `(c, d)` of `N`. -/
def botRow (N : Mat4) : ℤ × ℤ := (N.2.2.1, N.2.2.2)

/-- `B(v) = Σ_{det N = n, bottom row v} ζ(N)`. -/
noncomputable def rowSum (n : ℤ) (v : ℤ × ℤ) : ℚ := detSum n (fun N ↦ botRow N = v) zeta

/-- `B(v) + B(vS) = 0`, `vS = (d, −c)`. -/
lemma rowSum_S (n : ℤ) (v : ℤ × ℤ) : rowSum n v + rowSum n (v.2, -v.1) = 0 := by
  have h1 : rowSum n (v.2, -v.1) = detSum n (fun N ↦ botRow N = v) (fun N ↦ zeta (eRS N)) := by
    unfold rowSum
    refine (detSum_equiv eRS det_eRS fun N ↦ ?_).symm
    obtain ⟨a, b, c, d⟩ := N
    obtain ⟨p, q⟩ := v
    simp only [botRow, eRS, mkE, Equiv.coe_fn_mk, Prod.mk.injEq]
    omega
  have h2 : detSum n (fun N ↦ botRow N = v) (fun N ↦ Wf (eLT N)) =
      detSum n (fun N ↦ botRow N = v) Wf :=
    detSum_equiv eLT det_eLT fun N ↦ by simp [botRow, eLT, mkE]
  rw [h1, rowSum, ← detSum_add finDet_zeta (finDet_zeta.comp eRS det_eRS),
    detSum_congr fun N _ _ ↦ zeta_add_zeta_S N,
    detSum_sub (finDet_Wf.comp eLT det_eLT) finDet_Wf, h2, sub_self]

/-- `B(v) + B(vU⁻¹) + B(vU) = 0`, `vU⁻¹ = (−d, c + d)`, `vU = (c + d, −c)`. -/
lemma rowSum_U (n : ℤ) (v : ℤ × ℤ) :
    rowSum n v + rowSum n (-v.2, v.1 + v.2) + rowSum n (v.1 + v.2, -v.1) = 0 := by
  have h1 : rowSum n (-v.2, v.1 + v.2) =
      detSum n (fun N ↦ botRow N = v) (fun N ↦ zeta (eRUi N)) := by
    unfold rowSum
    refine (detSum_equiv eRUi det_eRUi fun N ↦ ?_).symm
    obtain ⟨a, b, c, d⟩ := N
    obtain ⟨p, q⟩ := v
    simp only [botRow, eRUi, mkE, Equiv.coe_fn_mk, Prod.mk.injEq]
    omega
  have h2 : rowSum n (v.1 + v.2, -v.1) =
      detSum n (fun N ↦ botRow N = v) (fun N ↦ zeta (eRU N)) := by
    unfold rowSum
    refine (detSum_equiv eRU det_eRU fun N ↦ ?_).symm
    obtain ⟨a, b, c, d⟩ := N
    obtain ⟨p, q⟩ := v
    simp only [botRow, eRU_apply, Prod.mk.injEq]
    omega
  rw [h1, h2, rowSum, ← detSum_add finDet_zeta (finDet_zeta.comp eRUi det_eRUi),
    ← detSum_add (finDet_zeta.add (finDet_zeta.comp eRUi det_eRUi))
      (finDet_zeta.comp eRU det_eRU)]
  exact detSum_eq_zero fun N _ _ ↦ zeta_sum_U N

/-- `B(−v) = B(v)`. -/
lemma rowSum_neg (n : ℤ) (v : ℤ × ℤ) : rowSum n (-v.1, -v.2) = rowSum n v := by
  unfold rowSum
  rw [← detSum_equiv eNeg det_eNeg (Q := fun N ↦ botRow N = v) fun N ↦ by
    obtain ⟨a, b, c, d⟩ := N
    obtain ⟨p, q⟩ := v
    simp only [botRow, eNeg, mkE, Equiv.coe_fn_mk, Prod.mk.injEq]
    omega]
  exact detSum_congr fun N _ _ ↦ zeta_neg N

/-- `B(c, d) = B(c, c + d) + B(c + d, d)`. -/
lemma rowSum_rec (n c d : ℤ) : rowSum n (c, d) = rowSum n (c, c + d) + rowSum n (c + d, d) := by
  have h1 := rowSum_U n (c, d)
  have h2 := rowSum_S n (-d, c + d)
  have h3 := rowSum_S n (c + d, -c)
  have h4 := rowSum_neg n (c, c + d)
  simp only [neg_neg] at h1 h2 h3 h4
  linarith

lemma rowSum_bound (n : ℤ) : ∃ K : ℤ, ∀ v, rowSum n v ≠ 0 → |v.1| ≤ K ∧ |v.2| ≤ K := by
  obtain ⟨K, hK⟩ := ((finDet_zeta (n := n)).image fun N ↦ |N.2.2.1| + |N.2.2.2|).bddAbove
  refine ⟨K, fun v hv ↦ ?_⟩
  by_contra hcon
  apply hv
  unfold rowSum
  refine detSum_eq_zero fun N h1 h2 ↦ ?_
  by_contra h3
  have h4 := hK (Set.mem_image_of_mem _ ⟨h1, h3⟩)
  have := abs_nonneg N.2.2.1
  have := abs_nonneg N.2.2.2
  obtain ⟨p, q⟩ := v
  simp only [botRow, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact hcon ⟨by dsimp only; linarith, by dsimp only; linarith⟩

/-- **Descent.** `B(c, d) = 0` for `c, d ≥ 1`. -/
lemma rowSum_pos (n : ℤ) {c d : ℤ} (hc : 1 ≤ c) (hd : 1 ≤ d) : rowSum n (c, d) = 0 := by
  obtain ⟨K, hK⟩ := rowSum_bound n
  have key : ∀ j : ℕ, ∀ c d : ℤ, 1 ≤ c → 1 ≤ d → 2 * K < c + d + j → rowSum n (c, d) = 0 := by
    intro j
    induction j with
    | zero =>
      intro c d hc hd h
      by_contra h0
      have := hK _ h0
      simp only [abs_le] at this
      omega
    | succ j ih =>
      intro c d hc hd h
      rw [rowSum_rec, ih c (c + d) hc (by omega) (by push_cast at h; omega),
        ih (c + d) d (by omega) hd (by push_cast at h; omega), add_zero]
  exact key (2 * K).toNat c d hc hd (by omega)

/-- `B(c, d) = 0` off the axes. -/
lemma rowSum_eq_zero (n : ℤ) {c d : ℤ} (hc : c ≠ 0) (hd : d ≠ 0) : rowSum n (c, d) = 0 := by
  rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hd with hd | hd
  · have := rowSum_neg n (-c, -d)
    simp only [neg_neg] at this
    rw [this, rowSum_pos n (by omega) (by omega)]
  · have h1 := rowSum_S n (c, d)
    have h2 := rowSum_pos n (c := d) (d := -c) (by omega) (by omega)
    simp only at h1
    linarith
  · have h1 := rowSum_S n (c, d)
    have h2 := rowSum_neg n (-d, c)
    have h3 := rowSum_pos n (c := -d) (d := c) (by omega) (by omega)
    simp only [neg_neg] at h1 h2
    linarith
  · exact rowSum_pos n (by omega) (by omega)

/-! ## The axis `c = 0` -/

/-- The axis value `ζ([[a, β], [0, d]])` for `a, d > 0`. -/
def axisW (a d β : ℤ) : ℚ := pzW3 (a - d) (-β) 0 + pzW4 0 (-β) a d + pzW4 0 (-β) d a

lemma axisW_zero {a d β : ℤ} (ha : 0 < a) (hd : 0 < d)
    (h : β < -min a d ∨ -min a d + d < β) : axisW a d β = 0 := by
  unfold axisW pzW3 pzW4
  rcases le_total a d with h0 | h0
  · rw [min_eq_left h0] at h; pz_tac
  · rw [min_eq_right h0] at h; pz_tac

lemma axisW_one {a d β : ℤ} (ha : 0 < a) (hd : 0 < d) (h1 : -min a d < β)
    (h2 : β < -min a d + d) : axisW a d β = 1 := by
  unfold axisW pzW3 pzW4
  rcases le_total a d with h0 | h0
  · rw [min_eq_left h0] at h1 h2; pz_tac
  · rw [min_eq_right h0] at h1 h2; pz_tac

lemma axisW_ends {a d : ℤ} (ha : 0 < a) (hd : 0 < d) :
    axisW a d (-min a d) + axisW a d (-min a d + d) = 1 := by
  unfold axisW pzW3 pzW4
  rcases le_total a d with h0 | h0
  · rw [min_eq_left h0]; pz_tac
  · rw [min_eq_right h0]; pz_tac

/-- `Σ_β axisW a d β = d`: a window of length `d` with half-weight ends. -/
lemma sum_axisW {a d : ℤ} (ha : 0 < a) (hd : 0 < d) :
    ∑ β ∈ Icc (-d) d, axisW a d β = d := by
  set L := -min a d with hL
  have hm1 : 1 ≤ min a d := le_min (by omega) (by omega)
  have hm2 : min a d ≤ d := min_le_right a d
  rw [← sum_subset (s₁ := Icc L (L + d)) (fun β hβ ↦ by
      rw [mem_Icc] at hβ ⊢; omega) (fun β hβ hβ' ↦ by
      rw [mem_Icc] at hβ hβ'
      exact axisW_zero ha hd (by omega)),
    sum_Icc_ends _ (by omega), axisW_ends ha hd,
    sum_Ioo_const _ (by omega) 1 fun β h1 h2 ↦ axisW_one ha hd h1 h2]
  push_cast
  ring

lemma zeta_axis {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (β : ℤ) :
    zeta (a, β, 0, d) = axisW a d β := by
  unfold zeta hk fn4 axisW
  exact heckeW_axis a β d ha hd

/-- `B(0, d) = d` for `d > 0`, `d ∣ n`. -/
lemma rowSum_axis_pos {n d : ℤ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    rowSum n (0, d) = d := by
  obtain ⟨a, rfl⟩ := hdn
  have ha : 0 < a := by
    by_contra h; push_neg at h; nlinarith
  have hs : ∀ N, det4 N = d * a → botRow N = (0, d) → zeta N ≠ 0 →
      N ∈ (Icc (-d) d).image fun β ↦ ((a, β, 0, d) : Mat4) := by
    rintro ⟨a', β, c, d'⟩ hdet hbot hz
    simp only [botRow, Prod.mk.injEq] at hbot
    obtain ⟨rfl, h2⟩ := hbot
    subst d'
    simp only [det4, mul_zero, sub_zero] at hdet
    have : a' = a := by
      have h' : a' * d = a * d := by linarith
      exact Int.eq_of_mul_eq_mul_right hd.ne' h'
    subst this
    rw [zeta_axis ha hd] at hz
    rw [mem_image]
    refine ⟨β, ?_, rfl⟩
    rw [mem_Icc]
    by_contra hb
    have hm1 : 1 ≤ min a' d := le_min (by omega) (by omega)
    have hm2 : min a' d ≤ d := min_le_right a' d
    exact hz (axisW_zero ha hd (by omega))
  rw [rowSum, detSum_eq_sum _ hs, sum_filter, sum_image fun x _ y _ h ↦ by simpa using h,
    ← sum_axisW ha hd]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [if_pos ⟨by simp only [det4]; ring, rfl⟩, zeta_axis ha hd]

lemma rowSum_axis_ndvd {n d : ℤ} (hdn : ¬d ∣ n) : rowSum n (0, d) = 0 := by
  refine detSum_eq_zero fun N hdet hbot ↦ ?_
  obtain ⟨a, b, c, d'⟩ := N
  simp only [botRow, Prod.mk.injEq] at hbot
  obtain ⟨rfl, rfl⟩ := hbot
  simp only [det4, mul_zero, sub_zero] at hdet
  exact absurd ⟨a, by rw [← hdet]; ring⟩ hdn

/-- `B(0, d) = |d|` if `d ∣ n`, else `0` (`d ≠ 0`). -/
lemma rowSum_axis {n d : ℤ} (hn : 0 < n) (hd : d ≠ 0) :
    rowSum n (0, d) = if d ∣ n then (|d| : ℚ) else 0 := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · have := rowSum_neg n (0, -d)
    simp only [neg_zero, neg_neg] at this
    rw [this]
    split_ifs with h
    · rw [rowSum_axis_pos hn (by omega) (neg_dvd.mpr h),
        abs_of_neg (by exact_mod_cast hd : (d : ℚ) < 0)]
      push_cast; ring
    · exact rowSum_axis_ndvd fun h' ↦ h (neg_dvd.mp h')
  · split_ifs with h
    · rw [rowSum_axis_pos hn hd h, abs_of_pos (by exact_mod_cast hd : (0 : ℚ) < d)]
    · exact rowSum_axis_ndvd h

/-! ## Grouping by bottom rows -/

open Classical in
/-- A `detSum` of `ζ` over a condition on the bottom row is a sum of row sums. -/
lemma detSum_rows (n : ℤ) (Q : ℤ × ℤ → Prop) (T : Finset (ℤ × ℤ))
    (hT : ∀ N, det4 N = n → zeta N ≠ 0 → botRow N ∈ T) :
    detSum n (fun N ↦ Q (botRow N)) zeta = ∑ v ∈ T.filter Q, rowSum n v := by
  classical
  set s := (finDet_zeta (n := n)).toFinset
  have hs : ∀ (P : Mat4 → Prop), ∀ N, det4 N = n → P N → zeta N ≠ 0 → N ∈ s :=
    fun _ N h1 _ h3 ↦ (Set.Finite.mem_toFinset _).mpr ⟨h1, h3⟩
  rw [detSum_eq_sum s (hs _), ← sum_fiberwise_of_maps_to (g := botRow) (t := T.filter Q)]
  · refine sum_congr rfl fun v hv ↦ ?_
    rw [mem_filter] at hv
    rw [rowSum, detSum_eq_sum s (hs _), filter_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext N
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, ⟨h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨h2, h3 ▸ hv.2⟩, h3⟩
  · intro N hN
    rw [mem_filter] at hN ⊢
    exact ⟨hT N hN.2.1 ((Set.Finite.mem_toFinset _).mp hN.1).2, hN.2.2⟩

lemma sum_Icc_symm (g : ℤ → ℚ) (K : ℤ) (h0 : g 0 = 0) (hg : ∀ d, g (-d) = g d) :
    ∑ d ∈ Icc (-K) K, g d = 2 * ∑ d ∈ Icc 1 K, g d := by
  rw [← sum_filter_add_sum_filter_not (Icc (-K) K) (fun d ↦ 0 < d),
    ← sum_filter_of_ne (p := fun d ↦ d < 0) (s := (Icc (-K) K).filter fun d ↦ ¬0 < d)
      fun x hx hne ↦ by
        rw [mem_filter] at hx
        rcases lt_or_eq_of_le (not_lt.mp hx.2) with h | h
        · exact h
        · exact absurd (h ▸ h0) hne,
    filter_filter]
  have e1 : (Icc (-K) K).filter (fun d ↦ 0 < d) = Icc 1 K := by
    ext d; simp only [mem_filter, mem_Icc]; omega
  have e2 : (Icc (-K) K).filter (fun d ↦ ¬0 < d ∧ d < 0) = Icc (-K) (-1) := by
    ext d; simp only [mem_filter, mem_Icc]; omega
  have e3 : ∑ d ∈ Icc (-K) (-1), g d = ∑ d ∈ Icc 1 K, g d :=
    sum_nbij' (fun d ↦ -d) (fun d ↦ -d) (fun d hd ↦ by simp only [mem_Icc] at hd ⊢; omega)
      (fun d hd ↦ by simp only [mem_Icc] at hd ⊢; omega) (fun d _ ↦ neg_neg d)
      (fun d _ ↦ neg_neg d) fun d _ ↦ (hg d).symm
  rw [e1, e2, e3]
  ring

open scoped ArithmeticFunction.sigma in
lemma sum_Icc_dvd {n : ℕ} (hn : 0 < n) {K : ℤ} (hK : (n : ℤ) ≤ K) :
    ∑ d ∈ Icc (1 : ℤ) K, (if d ∣ (n : ℤ) then (d : ℚ) else 0) = σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors, sum_filter, Nat.cast_sum,
    ← sum_subset (s₁ := Icc (1 : ℤ) n) (fun d hd ↦ by
      simp only [mem_Icc] at hd ⊢; omega) fun d hd hd' ↦ by
      simp only [mem_Icc] at hd hd'
      rw [if_neg fun h ↦ by have := Int.le_of_dvd (by omega) h; omega]]
  symm
  refine sum_nbij' (fun x : ℕ ↦ (x : ℤ)) (fun d ↦ d.toNat) (fun x hx ↦ ?_) (fun d hd ↦ ?_)
    (fun x _ ↦ by simp) (fun d hd ↦ ?_) fun x _ ↦ ?_
  · simp only [mem_Ico, mem_Icc] at hx ⊢; omega
  · simp only [mem_Ico, mem_Icc] at hd ⊢; omega
  · simp only [mem_Icc] at hd; omega
  · simp only [Int.natCast_dvd_natCast, Int.cast_natCast]
    split_ifs <;> simp

open scoped ArithmeticFunction.sigma in
/-- **Relation (A).** For odd `n ≥ 1`, `Σ_{det N = n, 2 ∣ c} ζ(N) = 2σ(n)`. -/
theorem detSum_zeta_even {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    detSum n (fun N ↦ 2 ∣ N.2.2.1) zeta = 2 * σ 1 n := by
  obtain ⟨K0, hK0⟩ := ((finDet_zeta (n := (n : ℤ))).image
    fun N ↦ |N.2.2.1| + |N.2.2.2|).bddAbove
  set K := max K0 n
  have hT : ∀ N, det4 N = n → zeta N ≠ 0 → botRow N ∈ Icc (-K) K ×ˢ Icc (-K) K := by
    intro N h1 h2
    have h4 : |N.2.2.1| + |N.2.2.2| ≤ K0 := hK0 (Set.mem_image_of_mem _ ⟨h1, h2⟩)
    have := abs_nonneg N.2.2.1
    have := abs_nonneg N.2.2.2
    have hK : K0 ≤ K := le_max_left _ _
    simp only [botRow, mem_product, mem_Icc]
    refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩ <;> linarith
  have hnK : (n : ℤ) ≤ K := le_max_right _ _
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [show (fun N : Mat4 ↦ 2 ∣ N.2.2.1) = fun N ↦ (fun v : ℤ × ℤ ↦ 2 ∣ v.1) (botRow N) from rfl,
    detSum_rows _ (fun v : ℤ × ℤ ↦ 2 ∣ v.1) _ hT, sum_filter, sum_product,
    sum_eq_single_of_mem (0 : ℤ) (by simp only [mem_Icc]; omega)]
  · simp only [dvd_zero, if_true]
    rw [sum_Icc_symm (fun d ↦ rowSum n (0, d)) K ?_ ?_]
    · rw [← sum_Icc_dvd hn hnK]
      congr 1
      refine sum_congr rfl fun d hd ↦ ?_
      simp only [mem_Icc] at hd
      rw [rowSum_axis hn' (by omega), abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < d))]
    · refine detSum_eq_zero fun N hdet hbot ↦ ?_
      obtain ⟨a, b, c, d⟩ := N
      simp only [botRow, Prod.mk.injEq] at hbot
      obtain ⟨rfl, rfl⟩ := hbot
      simp only [det4, mul_zero, sub_zero] at hdet
      omega
    · intro d
      have := rowSum_neg n (0, d)
      simpa using this
  · intro c _ hc
    refine sum_eq_zero fun d _ ↦ ?_
    split_ifs with h2
    · rcases eq_or_ne d 0 with rfl | hd
      · have h1 := rowSum_S n (c, 0)
        simp only at h1
        have h3 := rowSum_neg n (0, -c)
        simp only [neg_zero, neg_neg] at h3
        rw [← h3, rowSum_axis hn' (by omega), if_neg] at h1
        · linarith
        · intro h
          have h5 : (2 : ℤ) ∣ n := dvd_trans (by simpa using h2) h
          obtain ⟨m, hm⟩ := hodd
          omega
      · exact rowSum_eq_zero n hc hd
    · rfl

open scoped ArithmeticFunction.sigma in
/-- **Relation (A)**, as `Σ_{det N = n, 2 ∣ c} T̃(N) − Σ_{det N = n, 2 ∣ a} T̃(N) = 2σ(n)`
for odd `n ≥ 1`. -/
theorem detSum_hk_even {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    detSum n (fun N ↦ 2 ∣ N.2.2.1) hk - detSum n (fun N ↦ 2 ∣ N.1) hk = 2 * σ 1 n := by
  rw [← detSum_zeta_even hn hodd, show zeta = fun N ↦ hk N - hk (eLSi N) from rfl,
    detSum_sub finDet_hk (finDet_hk.comp eLSi det_eLSi)]
  congr 1
  exact (detSum_equiv eLSi det_eLSi fun N ↦ by simp [eLSi, mkE]).symm

end QSeries.ClassNumber
