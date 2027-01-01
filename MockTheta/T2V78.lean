module

public import QSeries.Identities.Theta
public import RogersRamanujan.RingTheory.PowerSeries.DiscreteTopology
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v78 Proposition V: `2(−Q;Q)²∞·σ^h(Q) = −4ĉ`

In `K⟦s⟧` (`K` a field with `2 ≠ 0`), `Q = s²` (so `Q^{1/2} = s`):
`ψ(Q) = Σ_{n≥0} Q^{n(n+1)/2}`, `φ(x) = Σ_{n∈ℤ} x^{n²}`, `J₁ = (Q;Q)∞`,
`σ^h = −¼ψ(Q)·[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞]/(−Q;Q)⁴∞` (v72 Theorem 63 (c)),
`ĉ = φ_ev/(4J₁³)`, `φ_ev = ½[φ(Q^{1/2})⁴ + φ(−Q^{1/2})⁴]` (v77).

The proof of v78: Gauss's `ψ = J₁(−Q;Q)²∞` and Jacobi's `φ(±Q^{1/2}) = J₁(∓Q^{1/2};Q)²∞`, both
from the Jacobi triple product; then `2(−Q;Q)²σ^h = −½J₁(a⁸ + b⁸) = −4ĉ`.
-/

@[expose] public section

open PowerSeries
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.T2

variable {K : Type*} [Field K]

/-- `ψ(Q) = Σ_{n≥0} Q^{n(n+1)/2}`, `Q = s²`. -/
noncomputable def t2_ψ : K⟦X⟧ := ∑' n : ℕ, X ^ (n * (n + 1))

/-- `φ(x) = Σ_{n∈ℤ} x^{n²}`. -/
noncomputable def t2_φ (x : K⟦X⟧) : K⟦X⟧ := ∑' n : ℤ, x ^ (n.natAbs ^ 2)

/-- `σ^h = −¼ψ(Q)·[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞]/(−Q;Q)⁴∞`. -/
noncomputable def t2_σh : K⟦X⟧ :=
  -(C (4⁻¹ : K)) * t2_ψ * ((-X; X ^ 2)_∞ ^ 8 + (X; X ^ 2)_∞ ^ 8) * ((-X ^ 2; X ^ 2)_∞ ^ 4)⁻¹

/-- `ĉ = φ_ev/(4J₁³)`, `φ_ev = ½[φ(Q^{1/2})⁴ + φ(−Q^{1/2})⁴]`. -/
noncomputable def t2_chat : K⟦X⟧ :=
  C (2⁻¹ : K) * (t2_φ X ^ 4 + t2_φ (-X) ^ 4) * (C 4 * ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3)⁻¹

lemma t2_topNil {f : K⟦X⟧} (h : constantCoeff f = 0) : IsTopologicallyNilpotent f :=
  PowerSeries.DiscreteTopology.isTopologicallyNilpotent_iff_isNilpotent_constantCoeff.2
    (by rw [h]; exact IsNilpotent.zero)

/-- Jacobi: `φ(s) = J₁(−s;Q)²∞`. -/
lemma t2_φ_s : t2_φ (X : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (-X; X ^ 2)_∞ ^ 2 :=
  (QSeries.Identities.hasSum_thetaPhi (t2_topNil (by simp))).tsum_eq

/-- Jacobi: `φ(−s) = J₁(s;Q)²∞`. -/
lemma t2_φ_neg_s : t2_φ (-X : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (X; X ^ 2)_∞ ^ 2 := by
  have h := (QSeries.Identities.hasSum_thetaPhi (q := (-X : K⟦X⟧))
    (t2_topNil (by simp))).tsum_eq
  rwa [neg_sq, neg_neg] at h

/-- `C(k,2)·2 + 2k = k(k+1)`. -/
lemma t2_tri (k : ℕ) : 2 * k + 2 * k.choose 2 = k * (k + 1) := by
  have := QSeries.Identities.add_two_mul_choose_two k; rw [sq] at this; linarith

/-- Gauss: `Σ_{n≥0} 2Q^{n(n+1)/2} = 2(Q;Q)∞(−Q;Q)∞²` (Jacobi's triple product). -/
lemma t2_hasSum_ψ2 : HasSum (fun k : ℕ ↦ (2 : K⟦X⟧) * X ^ (k * (k + 1)))
    (2 * (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (-X ^ 2; X ^ 2)_∞ ^ 2)) := by
  have hab : (-(X : K⟦X⟧) ^ 2) * (-1) = X ^ 2 := by ring
  have h :=
    (jacobi_triple_product_hasSum' (t2_topNil (f := X ^ 2) (by simp)) hab).nat_add_neg_add_one
  have hm1 : ((-1 : K⟦X⟧); X ^ 2)_∞ = 2 * (-X ^ 2; X ^ 2)_∞ := by
    have := qPochhammerInf_eq_one_sub_mul_qPochhammerInf (a := (-1 : K⟦X⟧))
      (t2_topNil (f := X ^ 2) (by simp))
    rw [this, neg_one_mul, show (1 : K⟦X⟧) - -1 = 2 by ring]
  rw [hm1] at h
  convert h using 1
  · funext k
    have e1 : 2 * k + 2 * k.choose 2 = k * (k + 1) := t2_tri k
    have e2 : 2 * (k + 1).choose 2 = k * (k + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; linarith [t2_tri k]
    rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, abPow_neg_nat, abPow_nat,
      Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, neg_neg, neg_neg, one_pow, one_mul,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, e1, e2]
    ring
  · ring

/-- Gauss: `ψ(Q) = J₁(−Q;Q)∞²`. -/
lemma t2_ψ_eq (h2 : (2 : K) ≠ 0) :
    (t2_ψ : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (-X ^ 2; X ^ 2)_∞ ^ 2 := by
  have h := t2_hasSum_ψ2 (K := K) |>.mul_left (C (2⁻¹ : K))
  have e : C (2⁻¹ : K) * (2 : K⟦X⟧) = 1 := by
    rw [show (2 : K⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul, inv_mul_cancel₀ h2, map_one]
  refine HasSum.tsum_eq ?_
  convert h using 1
  · funext k; rw [← mul_assoc, e, one_mul]
  · rw [← mul_assoc, e, one_mul]

lemma t2_mul_inv_of_isUnit {f : K⟦X⟧} (hf : IsUnit f) : f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (hf.map constantCoeff).ne_zero

/-- **Proposition V** (v78): `2(−Q;Q)²∞·σ^h(Q) = −4ĉ`; hence, for every `E`, the constant
`ĉ − 2(−Q;Q)²∞·E·σ^h` of the generating function of Theorem 75 (b) for the solution
`W + E(Z)·s^h` is `ĉ·(1 + 4E)`.

[formalises: v78 Proposition V]

Scope: in `K⟦s⟧`, `K` a field with `2 ≠ 0`, `Q = s²`, `Q^{1/2} = s`; `ψ(Q) = Σ_{n≥0} Q^{n(n+1)/2}`
(`t2_ψ`), `φ(x) = Σ_{n∈ℤ} x^{n²}` (`t2_φ`), `J₁ = (Q;Q)∞`; `σ^h` as in Theorem 63 (c) of v72
(`t2_σh`, the formula there taken as the definition) and `ĉ = φ_ev/(4J₁³)` as in v77 (`t2_chat`),
divisions as inverses in `K⟦s⟧`. The second statement: by Remark 1 of v77 §2 (cited, as in v78)
the solution `W + E(Z)s^h` replaces `ĉ` by `ĉ − 2(−Q;Q)²∞E(Z)σ^h`; here `E` is any element of
`K⟦s⟧` (the value `E(Z)`), and the statement is that this equals `ĉ(1 + 4E)`. The proof: Gauss's
`ψ = J₁(−Q;Q)²∞` and Jacobi's `φ(±s) = J₁(∓s;Q)²∞` from the Jacobi triple product
(`t2_ψ_eq`, `t2_φ_s`, `t2_φ_neg_s`). -/
theorem propositionV (h2 : (2 : K) ≠ 0) :
    2 * (-X ^ 2; X ^ 2)_∞ ^ 2 * t2_σh = -4 * (t2_chat : K⟦X⟧) ∧
    ∀ E : K⟦X⟧, t2_chat - 2 * (-X ^ 2; X ^ 2)_∞ ^ 2 * E * t2_σh = t2_chat * (1 + 4 * E) := by
  have main : 2 * (-X ^ 2; X ^ 2)_∞ ^ 2 * t2_σh = -4 * (t2_chat : K⟦X⟧) := by
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have uP : IsUnit ((-X ^ 2 : K⟦X⟧); X ^ 2)_∞ :=
      isUnit_qPochhammerInf (t2_topNil (by simp)) (t2_topNil (by simp))
    have uJ : IsUnit (((X : K⟦X⟧) ^ 2); X ^ 2)_∞ :=
      isUnit_qPochhammerInf (t2_topNil (by simp)) (t2_topNil (by simp))
    have hP := t2_mul_inv_of_isUnit (uP.pow 4)
    have hJ := t2_mul_inv_of_isUnit (((isUnit_iff_ne_zero.2 h4).map C).mul (uJ.pow 3))
    have e4 : C (4 : K) * C 4⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h4, map_one]
    have e2 : (2 : K⟦X⟧) * C 2⁻¹ = 1 := by
      rw [show (2 : K⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul, mul_inv_cancel₀ h2, map_one]
    simp only [t2_σh, t2_chat, t2_ψ_eq h2, t2_φ_s, t2_φ_neg_s]
    set J := ((X : K⟦X⟧) ^ 2; X ^ 2)_∞
    set P := ((-X ^ 2 : K⟦X⟧); X ^ 2)_∞
    set S := ((-X : K⟦X⟧); X ^ 2)_∞ ^ 8 + ((X : K⟦X⟧); X ^ 2)_∞ ^ 8
    set IP := (P ^ 4)⁻¹
    set IJ := (C (4 : K) * J ^ 3)⁻¹
    linear_combination (-2 * C (4⁻¹ : K) * J * S) * hP + (2 * J * S * J ^ 3 * IJ) * e2 +
      (2 * C (4⁻¹ : K) * J * S) * hJ - (2 * J * S * J ^ 3 * IJ) * e4
  exact ⟨main, fun E ↦ by linear_combination (-E) * main⟩

end MockTheta.T2
