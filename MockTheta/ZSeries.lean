module

public import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
public import RogersRamanujan.RingTheory.PowerSeries.DiscreteTopology
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The ring `ℚ[z, z⁻¹][[s]]` of v148–v153

The addenda v148 to v153 work with power series in `s = Q^{1/2}` whose coefficients are Laurent
polynomials in `z`. Here this ring is `K[T;T⁻¹]⟦X⟧` (`T = z`, `X = s`) for a field `K`, with the
topology of coefficientwise convergence (`PowerSeries.DiscreteTopology`). The Jacobi triple product
of the library holds in it for any `a`, `b` with `ab = Q`, so the theta product
`Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞` has its series (Lemma P126 (i) of v149).

`CT` is the constant term in `z`, taken coefficient by coefficient in `s`.
-/

@[expose] public section

open PowerSeries LaurentPolynomial Finset
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- The ring `K[z, z⁻¹][[s]]`. -/
abbrev ZR (K : Type*) [Field K] := K[T;T⁻¹]⟦X⟧

/-- `zⁿ`. -/
noncomputable def z (n : ℤ) : ZR K := PowerSeries.C (T n)

/-- `Q = s²`. -/
noncomputable def Q : ZR K := X ^ 2

lemma z_add (m n : ℤ) : (z (m + n) : ZR K) = z m * z n := by
  rw [z, z, z, T_add, map_mul]

lemma z_zero : (z 0 : ZR K) = 1 := by rw [z, T_zero, map_one]

lemma isTopNil_Q : IsTopologicallyNilpotent (Q : ZR K) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 2).mpr (by norm_num)

/-- `Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞`. -/
noncomputable def Θ : ZR K := (Q; Q)_∞ * (z 2; Q)_∞ * (z (-2); Q)_∞

/-- `Θ₀ = (Q)∞(z⁻²; Q)∞(z²Q; Q)∞`, so that `Θ = (1 − z²)Θ₀`. -/
noncomputable def Θ₀ : ZR K := (Q; Q)_∞ * (z (-2); Q)_∞ * (z 2 * Q; Q)_∞

lemma Θ_eq : (Θ : ZR K) = (1 - z 2) * Θ₀ := by
  rw [Θ, Θ₀, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 isTopNil_Q (a := z 2)]
  simp only [qPochhammer, range_one, prod_singleton, pow_zero, mul_one, pow_one]
  ring

lemma z_pow (m : ℤ) (k : ℕ) : (z m : ZR K) ^ k = z (k * m) := by
  simp only [z]; rw [← map_pow, T_pow]

/-- Coefficients in `K[[s]]`, constant in `z`. -/
noncomputable def ι : K⟦X⟧ →+* ZR K := PowerSeries.map LaurentPolynomial.C

lemma ι_X : ι (X : K⟦X⟧) = X := map_X _

lemma Q_eq : (Q : ZR K) = ι (X ^ 2) := by rw [Q, map_pow, ι_X]

/-- The constant term in `z`, coefficient by coefficient in `s`. -/
noncomputable def CT : ZR K →+ K⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ (coeff n f).coeff 0
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

lemma coeff_CT (f : ZR K) (n : ℕ) : coeff n (CT f) = (coeff n f).coeff 0 := by simp [CT]

lemma CT_ι_mul_z (c : K⟦X⟧) (m : ℤ) : CT (ι c * z m) = if m = 0 then c else 0 := by
  ext n
  rw [coeff_CT, z, coeff_mul_C, ι, coeff_map]
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : m = 0
  · simp [h]
  · simp [h]

lemma hasSum_CT {ι' : Type*} {f : ι' → ZR K} {S : ZR K} (h : HasSum f S) :
    HasSum (fun i ↦ CT (f i)) (CT S) := by
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h ⊢
  intro d
  filter_upwards [h d] with t ht
  rw [← map_sum, coeff_CT, coeff_CT, ht]

/-- `a(j) = j(j + 1)/2`. -/
def tri (j : ℤ) : ℕ := (j * (j + 1) / 2).toNat

/-- The terms of `Σ_j (−1)ʲQ^{j(j+1)/2}z^{2j}`. -/
noncomputable def σ (j : ℤ) : ZR K := (j.negOnePow : ZR K) * Q ^ tri j * z (2 * j)

lemma tri_nat (k : ℕ) : tri k = (k + 1).choose 2 := by
  rw [tri, Nat.choose_two_right]
  have : ((k : ℤ) * (k + 1) / 2) = (((k + 1) * k / 2 : ℕ) : ℤ) := by
    push_cast; ring_nf
  rw [this, Int.toNat_natCast, Nat.add_sub_cancel, mul_comm]

lemma tri_neg_nat (k : ℕ) : tri (-k) = k.choose 2 := by
  rw [tri, Nat.choose_two_right]
  have : (-(k : ℤ) * (-k + 1) / 2) = ((k * (k - 1) / 2 : ℕ) : ℤ) := by
    rcases k with _ | k
    · simp
    · push_cast; ring_nf
  rw [this, Int.toNat_natCast]

/-- `Θ₀ = Σ_j (−1)ʲQ^{j(j+1)/2}z^{2j}` (the Jacobi triple product). -/
lemma hasSum_σ : HasSum (σ (K := K)) Θ₀ := by
  change HasSum σ ((Q; Q)_∞ * (z (-2); Q)_∞ * (z 2 * Q; Q)_∞)
  have hab : (-z (-2)) * (-(z 2 * Q)) = (Q : ZR K) := by
    rw [neg_mul_neg, ← mul_assoc, ← z_add, show (-2 : ℤ) + 2 = 0 by norm_num, z_zero, one_mul]
  have h := jacobi_triple_product_hasSum isTopNil_Q hab
  simp only [neg_neg] at h
  rw [← (Equiv.neg ℤ).hasSum_iff]
  convert h using 1
  funext n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [Function.comp_apply, Equiv.neg_apply, σ, abPow_nat, Int.natAbs_natCast,
      tri_neg_nat, Int.negOnePow_neg, Int.cast_negOnePow_natCast]
    rw [neg_pow (z (-2)) k, z_pow, show (k : ℤ) * -2 = 2 * -(k : ℤ) by ring]
    ring
  · simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, σ, abPow_neg_nat,
      Int.natAbs_neg, Int.natAbs_natCast, tri_nat, Int.cast_negOnePow_natCast]
    rw [neg_pow (z 2 * Q) k, mul_pow, z_pow, show (k : ℤ) * 2 = 2 * (k : ℤ) by ring,
      Nat.choose_succ_succ', Nat.choose_one_right, pow_add]
    ring

lemma Q_pow (t : ℕ) : (Q : ZR K) ^ t = ι (X ^ (2 * t)) := by rw [Q_eq, ← map_pow, ← pow_mul]

/-- The coefficient of `z^{2j}` in `Θ`: `(−1)ʲ(Q^{j(j+1)/2} + Q^{j(j−1)/2})`, in `K[[s]]`. -/
noncomputable def θc (j : ℤ) : K⟦X⟧ :=
  (j.negOnePow : K⟦X⟧) * (X ^ (2 * tri j) + X ^ (2 * tri (j - 1)))

/-- **Lemma P126 (i)** (v149): `Θ(z) = Σ_k (−1)ᵏQ^{k(k−1)/2}(1 + Qᵏ)z^{2k}`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field, `Q = s²`), sum in the topology of coefficientwise
convergence; `Θ = (Q)∞(z²; Q)∞(z⁻²; Q)∞`. The coefficient is written `(−1)ʲ(Q^{j(j+1)/2} +
Q^{j(j−1)/2})` (`θc`). From the Jacobi triple product of the library.

[formalises: v149 Lemma P126 (i)] -/
theorem hasSum_Θ : HasSum (fun j : ℤ ↦ ι (θc j) * z (2 * j)) (Θ : ZR K) := by
  have h0 := hasSum_σ (K := K)
  have h1 : HasSum (fun j : ℤ ↦ z 2 * σ (j - 1)) (z 2 * Θ₀ : ZR K) :=
    (Equiv.subRight (1 : ℤ)).hasSum_iff.mpr (h0.mul_left (z 2))
  rw [Θ_eq, sub_mul, one_mul]
  convert h0.sub h1 using 1
  funext j
  have hz : z 2 * z (2 * (j - 1)) = (z (2 * j) : ZR K) := by rw [← z_add]; congr 1; ring
  have hs : ((j - 1).negOnePow : ZR K) = -(j.negOnePow : ZR K) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one]; push_cast; ring
  simp only [σ, θc, map_mul, map_add, map_intCast, Q_pow, hs]
  linear_combination (-((j.negOnePow : ZR K) * ι (X ^ (2 * tri (j - 1))))) * hz

lemma tri_neg (j : ℤ) : tri (-j) = tri (j - 1) := by
  unfold tri; congr 2; ring

lemma θc_neg (j : ℤ) : (θc (-j) : K⟦X⟧) = θc j := by
  rw [θc, θc, Int.negOnePow_neg, tri_neg, show -j - 1 = -(j + 1) by ring, tri_neg,
    add_sub_cancel_right, add_comm (X ^ (2 * tri (j - 1)))]

lemma θc_nat (k : ℕ) : (θc k : K⟦X⟧) =
    (-1) ^ k * (X ^ (2 * (k + 1).choose 2) + X ^ (2 * k.choose 2)) := by
  rw [θc, Int.cast_negOnePow_natCast, tri_nat, ← tri_neg, tri_neg_nat]

/-- `CT[Θ·c·z^{2k}] = θ_k·c`. -/
lemma CT_Θ_mul (c : K⟦X⟧) (k : ℤ) : CT (Θ * (ι c * z (2 * k))) = θc k * c := by
  have h := hasSum_CT ((hasSum_Θ (K := K)).mul_right (ι c * z (2 * k)))
  have e : ∀ j : ℤ, CT (ι (θc j) * z (2 * j) * (ι c * z (2 * k))) =
      if j = -k then θc k * c else 0 := fun j ↦ by
    rw [show ι (θc j) * z (2 * j) * (ι c * z (2 * k)) = ι (θc j * c) * z (2 * j + 2 * k) by
      rw [z_add (2 * j), map_mul]; ring, CT_ι_mul_z]
    by_cases hj : j = -k
    · subst hj; simp [θc_neg]
    · have h1 : 2 * j + 2 * k ≠ 0 := by omega
      simp [h1, hj]
  simp_rw [e] at h
  exact h.unique (hasSum_ite_eq _ _)

lemma CT_Θ_mul_odd (c : K⟦X⟧) (k : ℤ) : CT (Θ * (ι c * z (2 * k + 1))) = 0 := by
  have h := hasSum_CT ((hasSum_Θ (K := K)).mul_right (ι c * z (2 * k + 1)))
  have e : ∀ j : ℤ, CT (ι (θc j) * z (2 * j) * (ι c * z (2 * k + 1))) = 0 := fun j ↦ by
    rw [show ι (θc j) * z (2 * j) * (ι c * z (2 * k + 1)) =
      ι (θc j * c) * z (2 * j + (2 * k + 1)) by rw [z_add (2 * j), map_mul]; ring, CT_ι_mul_z]
    have h1 : 2 * j + (2 * k + 1) ≠ 0 := by omega
    simp [h1]
  simp_rw [e] at h
  exact h.unique hasSum_zero

/-- The q-Hermite polynomial `H_m(z) = Σ_i [m; i]_Q z^{m−2i}`. -/
noncomputable def H (m : ℕ) : ZR K :=
  ∑ i ∈ range (m + 1), ι (qChoose (X ^ 2 : K⟦X⟧) m i) * z ((m : ℤ) - 2 * i)

/-- `e_{m,j} = (Q^j; Q)_m + Q^j(Q^{j+1}; Q)_m` (v149, `Q = s²`). -/
noncomputable def eC (m j : ℕ) : K⟦X⟧ :=
  (X ^ (2 * j); X ^ 2)_m + X ^ (2 * j) * (X ^ (2 * j + 2); X ^ 2)_m

lemma choose_two_add (i j : ℕ) : (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right, ih,
      Nat.choose_succ_succ' i, Nat.choose_one_right]
    ring

/-- **Lemma P126 (ii)** (v149), `j ≥ 0`: `CT[Θ(z)H_m(z)z^{m+2j}] = (−1)ʲQ^{j(j−1)/2}e_{m,j}`.

Scope: in `K[[s]]`, `Q = s²`, for `j ≥ 0` (the case used in Lemma P127); `e_{m,j} = (Q^j; Q)_m +
Q^j(Q^{j+1}; Q)_m` by definition (`eC`). The vanishing for `−m < j < 0` and for `N ≢ m mod 2`
are `CT_Θ_H_neg`, `CT_Θ_H_odd`, part (iii) is `lemmaP126_iii` (`MockTheta/MomentsK1.lean`).

[formalises: v149 Lemma P126 (ii, j ≥ 0)] -/
theorem CT_Θ_H (m j : ℕ) :
    CT (Θ * (H m * z ((m : ℤ) + 2 * j))) = (-1) ^ j * X ^ (2 * j.choose 2) * (eC m j : K⟦X⟧) := by
  have e1 : (H m * z ((m : ℤ) + 2 * j) : ZR K) = ∑ i ∈ range (m + 1),
      ι (qChoose (X ^ 2 : K⟦X⟧) m i) * z (2 * (((m - i : ℕ) : ℤ) + j)) := by
    rw [H, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [mul_assoc, ← z_add]
    congr 2
    push_cast [show i ≤ m by omega]
    ring
  rw [e1, mul_sum, map_sum]
  simp_rw [CT_Θ_mul]
  rw [← sum_range_reflect]
  have e2 : ∀ i ∈ range (m + 1), θc (((m - (m + 1 - 1 - i) : ℕ) : ℤ) + j) *
      qChoose (X ^ 2) m (m + 1 - 1 - i) = qChoose (X ^ 2) m i *
        ((-1 : K⟦X⟧) ^ (i + j) * (X ^ (2 * (i + j + 1).choose 2) + X ^ (2 * (i + j).choose 2))) :=
    fun i hi ↦ by
      have := mem_range.mp hi
      rw [show m - (m + 1 - 1 - i) = i by omega, show m + 1 - 1 - i = m - i by omega,
        qChoose_symm (by omega), show ((i : ℕ) : ℤ) + j = ((i + j : ℕ) : ℤ) by push_cast; ring,
        θc_nat]
      ring
  rw [sum_congr rfl e2, eC, qPochhammer_eq_sum_qChoose, qPochhammer_eq_sum_qChoose, mul_sum,
    mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 := choose_two_add i j
  have h2 : (i + j + 1).choose 2 = i.choose 2 + j.choose 2 + j + i * (j + 1) := by
    rw [show i + j + 1 = i + (j + 1) by ring, choose_two_add, Nat.choose_succ_succ' j,
      Nat.choose_one_right]
    ring
  rw [h1, h2, neg_pow (X ^ (2 * j) : K⟦X⟧) i, neg_pow (X ^ (2 * j + 2) : K⟦X⟧) i]
  ring

end MockTheta.ZS
