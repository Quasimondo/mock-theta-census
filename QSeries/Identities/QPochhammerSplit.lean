module

public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Splitting infinite q-Pochhammer symbols by parity

In a complete strong non-archimedean ring (for instance `B⟦X⟧` with the topology of
coefficientwise convergence), for `q` topologically nilpotent:

* `qPochhammerInf_eq_mul_sq`: `(a; q)_∞ = (a; q²)_∞ (aq; q²)_∞` (even and odd factors);
* `qPochhammerInf_mul_neg`: `(a; q)_∞ (−a; q)_∞ = (a²; q²)_∞`.

Both from the finite versions and the limit `(a; q)_n → (a; q)_∞`. Elementary; see e.g.
Gasper–Rahman, *Basic Hypergeometric Series*, 2nd ed., §1.2.
-/

@[expose] public section

open Filter Topology
open scoped QTheory

namespace QSeries.Identities

section finite

variable {R : Type*} [CommRing R]

/-- `(a; q)_{2n} = (a; q²)_n (aq; q²)_n`. -/
theorem qPochhammer_two_mul (a q : R) (n : ℕ) :
    (a; q)_(2 * n) = (a; q ^ 2)_n * (a * q; q ^ 2)_n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', ih,
      qPochhammer_succ', qPochhammer_succ']
    ring

/-- `(a; q)_n (−a; q)_n = (a²; q²)_n`. -/
theorem qPochhammer_mul_neg (a q : R) (n : ℕ) :
    (a; q)_n * (-a; q)_n = (a ^ 2; q ^ 2)_n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ← ih]
    ring

end finite

variable {R : Type*} [CommRing R] [UniformSpace R] [CompleteSpace R]
  [StrongNonarchimedeanRing R] [IsUniformAddGroup R] [T2Space R]

omit [CompleteSpace R] [StrongNonarchimedeanRing R] [IsUniformAddGroup R] [T2Space R] in
/-- `q²` is topologically nilpotent if `q` is. -/
theorem isTopologicallyNilpotent_sq {q : R} (hq : IsTopologicallyNilpotent q) :
    IsTopologicallyNilpotent (q ^ 2) := by
  unfold IsTopologicallyNilpotent at hq ⊢
  simp only [← pow_mul]
  exact hq.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))

/-- `(a; q)_∞ = (a; q²)_∞ (aq; q²)_∞` for `q` topologically nilpotent. -/
theorem qPochhammerInf_eq_mul_sq (a : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    (a; q)_∞ = (a; q ^ 2)_∞ * (a * q; q ^ 2)_∞ := by
  have hq2 := isTopologicallyNilpotent_sq hq
  have h1 := (tendsto_qPochhammer_qPochhammerInf (a := a) hq).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h2 := (tendsto_qPochhammer_qPochhammerInf (a := a) hq2).mul
    (tendsto_qPochhammer_qPochhammerInf (a := a * q) hq2)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp [qPochhammer_two_mul]

/-- `(a; q)_∞ (−a; q)_∞ = (a²; q²)_∞` for `q` topologically nilpotent. -/
theorem qPochhammerInf_mul_neg (a : R) {q : R} (hq : IsTopologicallyNilpotent q) :
    (a; q)_∞ * (-a; q)_∞ = (a ^ 2; q ^ 2)_∞ := by
  have hq2 := isTopologicallyNilpotent_sq hq
  have h1 := (tendsto_qPochhammer_qPochhammerInf (a := a) hq).mul
    (tendsto_qPochhammer_qPochhammerInf (a := -a) hq)
  refine tendsto_nhds_unique (h1.congr fun n ↦ qPochhammer_mul_neg a q n)
    (tendsto_qPochhammer_qPochhammerInf hq2)

end QSeries.Identities
