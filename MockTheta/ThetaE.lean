module

public import MockTheta.MomentsK1
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# From `Θ` to `Θ·E` (v149 §3)

The q-Hermite recurrence, the Rogers–Szegő series `E(z) = Σ sⁿH_n(z)/(Q)_n`, the sums
`A_i = Σ_l s^{i+l}H_{i+l}/(Q)_l` and the expansion `E·s^κH_κ = Σ_i [κ; i]Q^{κ−i}A_i`, which
gives Lemma P128 (ii) after the constant term against `Θ·L(sz)`.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The q-Hermite recurrence -/

lemma qChoose_mul_one_sub {R : Type*} [CommRing R] (q : R) (n j : ℕ) :
    qChoose q (n + 1) (j + 1) * (1 - q ^ (j + 1)) = (1 - q ^ (n + 1)) * qChoose q n j := by
  rcases lt_or_ge n j with h | h
  · rw [qChoose_eq_zero_of_lt h, qChoose_eq_zero_of_lt (by omega)]; ring
  · have h1 : qChoose q (n + 1) (j + 1) = qChoose q n j + q ^ (j + 1) * qChoose q n (j + 1) :=
      qChoose_succ_succ
    have h2 : qChoose q (n + 1) (j + 1) = q ^ (n - j) * qChoose q n j + qChoose q n (j + 1) :=
      qChoose_succ_succ'
    have h3 : q ^ (j + 1) * q ^ (n - j) = q ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * h1 - q ^ (j + 1) * h2
      - qChoose q n j * h3

lemma qChoose_hermite {R : Type*} [CommRing R] (q : R) (n j : ℕ) :
    qChoose q (n + 1) (j + 1) + qChoose q (n + 1) j =
      qChoose q (n + 2) (j + 1) + (1 - q ^ (n + 1)) * qChoose q n j := by
  have h1 : qChoose q (n + 1 + 1) (j + 1) =
      qChoose q (n + 1) j + q ^ (j + 1) * qChoose q (n + 1) (j + 1) := qChoose_succ_succ
  linear_combination -h1 + qChoose_mul_one_sub q n j

lemma H_eq_sum (m M : ℕ) (hM : m + 1 ≤ M) : (H m : ZR K) =
    ∑ i ∈ range M, ι (qChoose (X ^ 2 : K⟦X⟧) m i) * z ((m : ℤ) - 2 * i) := by
  rw [H, ← sum_range_add_sum_Ico _ hM, left_eq_add]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [qChoose_eq_zero_of_lt (by simp at hi; omega), map_zero, zero_mul]

lemma H_zero : (H 0 : ZR K) = 1 := by simp [H, z_zero]

lemma H_one : (H 1 : ZR K) = z 1 + z (-1) := by
  simp [H, sum_range_succ, qChoose_self]

/-- The q-Hermite recurrence `(z + z⁻¹)H_{n+1} = H_{n+2} + (1 − Q^{n+1})H_n`. -/
lemma H_rec (n : ℕ) : (z 1 + z (-1)) * H (n + 1) =
    (H (n + 2) : ZR K) + ι (1 - X ^ (2 * (n + 1))) * H n := by
  rw [H_eq_sum (n + 1) (n + 3) (by omega), H_eq_sum (n + 2) (n + 3) (by omega),
    H_eq_sum n (n + 2) (by omega), add_mul, mul_sum, mul_sum, mul_sum]
  have ea : ∀ i ∈ range (n + 3), z 1 * (ι (qChoose (X ^ 2 : K⟦X⟧) (n + 1) i) *
      z (((n + 1 : ℕ) : ℤ) - 2 * i)) =
      ι (qChoose (X ^ 2 : K⟦X⟧) (n + 1) i) * z ((n : ℤ) + 2 - 2 * i) := fun i _ ↦ by
    rw [mul_left_comm, ← z_add]; push_cast; ring_nf
  have eb : ∀ i ∈ range (n + 3), z (-1) * (ι (qChoose (X ^ 2 : K⟦X⟧) (n + 1) i) *
      z (((n + 1 : ℕ) : ℤ) - 2 * i)) =
      ι (qChoose (X ^ 2 : K⟦X⟧) (n + 1) i) * z ((n : ℤ) - 2 * i) := fun i _ ↦ by
    rw [mul_left_comm, ← z_add]; push_cast; ring_nf
  rw [sum_congr rfl ea, sum_congr rfl eb, sum_range_succ' _ (n + 2), sum_range_succ _ (n + 2),
    sum_range_succ' _ (n + 2)]
  simp only [qChoose_eq_zero_of_lt (show n + 1 < n + 2 by omega), map_zero, zero_mul, add_zero,
    qChoose_zero, map_one, one_mul]
  have e : ∀ j ∈ range (n + 2),
      ι (qChoose (X ^ 2 : K⟦X⟧) (n + 1) (j + 1)) * z ((n : ℤ) + 2 - 2 * ((j + 1 : ℕ) : ℤ)) +
      ι (qChoose (X ^ 2 : K⟦X⟧) (n + 1) j) * z ((n : ℤ) - 2 * j) =
      ι (qChoose (X ^ 2 : K⟦X⟧) (n + 2) (j + 1)) *
        z (((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) +
      ι (1 - X ^ (2 * (n + 1))) * (ι (qChoose (X ^ 2 : K⟦X⟧) n j) * z ((n : ℤ) - 2 * j)) :=
    fun j _ ↦ by
      have h1 : (n : ℤ) + 2 - 2 * ((j + 1 : ℕ) : ℤ) = n - 2 * j := by push_cast; ring
      have h2 : (((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) = n - 2 * j := by push_cast; ring
      rw [h1, h2, ← mul_assoc, ← map_mul, ← add_mul, ← add_mul, ← map_add, ← map_add,
        qChoose_hermite, pow_mul]
  rw [add_right_comm, ← sum_add_distrib, sum_congr rfl e, sum_add_distrib]
  push_cast
  ring_nf

/-! ## The Rogers–Szegő series -/

lemma hasSum_antidiag {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    [RegularSpace α] {f : ℕ × ℕ → α} {a : α} (h : HasSum f a) :
    HasSum (fun n ↦ ∑ p ∈ antidiagonal n, f p) a := by
  have := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  refine this.sigma (g := fun n ↦ ∑ p ∈ antidiagonal n, f p) fun n ↦ ?_
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype (fun c : antidiagonal n ↦ f c.1)

/-- `1/(Q)_n` in `K[[s]]`. -/
noncomputable def Pinv (n : ℕ) : K⟦X⟧ := (((X ^ 2 : K⟦X⟧); X ^ 2)_n)⁻¹

lemma constantCoeff_poch (n : ℕ) :
    constantCoeff (((X : K⟦X⟧) ^ 2); X ^ 2)_n = 1 := by
  rw [map_qPochhammer, map_pow, constantCoeff_X]; simp [qPochhammer]

lemma poch_mul_Pinv (n : ℕ) : ((X : K⟦X⟧) ^ 2; X ^ 2)_n * Pinv n = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_poch]; exact one_ne_zero)

lemma Pinv_mul_Pinv (n k : ℕ) (hk : k ≤ n) :
    (Pinv (n - k) * Pinv k : K⟦X⟧) = Pinv n * qChoose (X ^ 2 : K⟦X⟧) n k := by
  have h := qcp (K := K) (show n = (n - k) + k by omega)
  have a := poch_mul_Pinv (K := K) n
  have b := poch_mul_Pinv (K := K) k
  have c := poch_mul_Pinv (K := K) (n - k)
  linear_combination (-(Pinv (n - k) * Pinv k)) * a - (Pinv n * Pinv k * Pinv (n - k)) * h +
    (Pinv n * qChoose (X ^ 2 : K⟦X⟧) n k * (X ^ 2; X ^ 2)_(n - k) * Pinv (n - k)) * b +
    (Pinv n * qChoose (X ^ 2 : K⟦X⟧) n k) * c

lemma Q_poch (n : ℕ) : ((Q : ZR K); Q)_n = ι ((X ^ 2 : K⟦X⟧); X ^ 2)_n := by
  rw [map_qPochhammer, Q_eq]

lemma bInv_Q_poch (n : ℕ) : bInv ((Q : ZR K); Q)_n = ι (Pinv n) := by
  have h : ((Q : ZR K); Q)_n * ι (Pinv n) = 1 := by
    rw [Q_poch, ← map_mul, poch_mul_Pinv, map_one]
  exact bInv_eq_of_mul_eq_one h

lemma isTopNil_X : IsTopologicallyNilpotent (X : ZR K) :=
  PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X

/-- `E(z) = 1/((sz; Q)∞(s/z; Q)∞)` (v148). -/
noncomputable def E : ZR K := bInv ((X * z 1 : ZR K); Q)_∞ * bInv ((X * z (-1) : ZR K); Q)_∞

/-- The Rogers–Szegő generating function `E(z) = Σ_n sⁿH_n(z)/(Q)_n`. -/
theorem hasSum_E : HasSum (fun n : ℕ ↦ ι (Pinv n) * X ^ n * H n) (E : ZR K) := by
  have h1 := hasSum_bInv_qPochhammerInf (X * z 1 : ZR K) Q (isTopNil_X.mul_right _) isTopNil_Q
  have h2 := hasSum_bInv_qPochhammerInf (X * z (-1) : ZR K) Q (isTopNil_X.mul_right _)
    isTopNil_Q
  have h := hasSum_antidiag (h1.mul_of_nonarchimedean h2)
  unfold E
  convert h using 1
  funext n
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a ↦ bInv ((Q : ZR K); Q)_a *
    (X * z 1) ^ a * (bInv ((Q : ZR K); Q)_b * (X * z (-1)) ^ b)), H, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := by simp at hk; omega
  rw [bInv_Q_poch, bInv_Q_poch, mul_pow, mul_pow, z_pow, z_pow]
  have ez : (z (((n - k : ℕ) : ℤ) * 1) * z ((k : ℤ) * -1) : ZR K) = z ((n : ℤ) - 2 * k) := by
    rw [← z_add]; congr 1; push_cast [hk']; ring
  have ex : (X : ZR K) ^ (n - k) * X ^ k = X ^ n := by rw [← pow_add, Nat.sub_add_cancel hk']
  have ep : ι (Pinv (n - k)) * ι (Pinv k) = (ι (Pinv n * qChoose (X ^ 2 : K⟦X⟧) n k) : ZR K) := by
    rw [← map_mul, Pinv_mul_Pinv n k hk']
  rw [map_mul] at ep
  linear_combination (-(X ^ (n - k) * X ^ k * (z (((n - k : ℕ) : ℤ) * 1) * z ((k : ℤ) * -1)))) * ep
    - (ι (Pinv n) * ι (qChoose (X ^ 2 : K⟦X⟧) n k) * X ^ (n - k) * X ^ k) * ez
    - (ι (Pinv n) * ι (qChoose (X ^ 2 : K⟦X⟧) n k) * z ((n : ℤ) - 2 * k)) * ex

/-! ## The sums `A_i` -/

lemma Pinv_succ (l : ℕ) : Pinv (l + 1) * (1 - X ^ (2 * (l + 1))) = (Pinv l : K⟦X⟧) := by
  have h : ((X : K⟦X⟧) ^ 2; X ^ 2)_(l + 1) = (X ^ 2; X ^ 2)_l * (1 - X ^ (2 * (l + 1))) := by
    rw [qPochhammer_succ', ← pow_succ', ← pow_mul]
  have a := poch_mul_Pinv (K := K) l
  have b := poch_mul_Pinv (K := K) (l + 1)
  linear_combination -(Pinv l * Pinv (l + 1)) * h + (Pinv l) * b -
    (Pinv (l + 1) * (1 - X ^ (2 * (l + 1)))) * a

/-- The terms `s^{i+l}H_{i+l}/(Q)_l` of `A_i`. -/
noncomputable def aT (i l : ℕ) : ZR K := ι (Pinv l) * X ^ (i + l) * H (i + l)

/-- `A_i = Σ_{l≥0} s^{i+l}H_{i+l}(z)/(Q)_l`. -/
noncomputable def A (i : ℕ) : ZR K := ∑' l, aT i l

lemma hasSum_A (i : ℕ) : HasSum (aT i) (A i : ZR K) := by
  have : Summable (aT (K := K) i) := by
    convert PowerSeries.DiscreteTopology.summable_mul_pow
      (f := fun l ↦ (ι (Pinv l) * X ^ i * H (i + l) : ZR K)) (q := X) using 1
    funext l; rw [aT, pow_add]; ring
  exact this.hasSum

lemma A_zero : (A 0 : ZR K) = E := by
  refine (hasSum_A 0).unique ?_
  convert hasSum_E (K := K) using 1
  funext l; simp [aT]

/-- A sequence `0, c·f₀, c·f₁, …` sums to `c·Σ f`. -/
lemma hasSum_shift {α : Type*} [Ring α] [TopologicalSpace α] [IsTopologicalRing α]
    {f : ℕ → α} {a c : α} (h : HasSum f a) :
    HasSum (fun l ↦ if l = 0 then 0 else c * f (l - 1)) (c * a) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [sum_range_one, ite_true, sub_zero, Nat.add_one_ne_zero, ite_false,
    Nat.add_sub_cancel]
  exact h.mul_left c

/-- `s(z + z⁻¹)A₀ = A₁ + Q·A₀`. -/
lemma A_rec0 : X * (z 1 + z (-1)) * A 0 = (A 1 : ZR K) + ι (X ^ 2) * A 0 := by
  refine ((hasSum_A 0).mul_left (X * (z 1 + z (-1)))).unique ?_
  convert (hasSum_A 1).add (hasSum_shift (c := ι (X ^ 2)) (hasSum_A (K := K) 0)) using 1
  funext l
  rcases l with _ | l
  · simp only [aT, ite_true, add_zero, zero_add, H_one, H_zero, pow_zero, pow_one]
    simp [Pinv]
  · simp only [aT, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, zero_add]
    have hr := H_rec (K := K) l
    have hp := congrArg ι (Pinv_succ (K := K) l)
    rw [map_mul] at hp
    rw [show 1 + (l + 1) = l + 2 by ring, ← hp, map_pow ι X 2, ι_X]
    linear_combination (ι (Pinv (l + 1)) * X ^ (l + 1) * X) * hr

/-- `s(z + z⁻¹)A_{i+1} = A_{i+2} + Q^{i+2}A_{i+1} + Q(1 − Q^{i+1})A_i`. -/
lemma A_rec (i : ℕ) : X * (z 1 + z (-1)) * A (i + 1) = (A (i + 2) : ZR K) +
    ι (X ^ (2 * (i + 2))) * A (i + 1) + ι (X ^ 2 * (1 - X ^ (2 * (i + 1)))) * A i := by
  refine ((hasSum_A (i + 1)).mul_left (X * (z 1 + z (-1)))).unique ?_
  convert ((hasSum_A (i + 2)).add ((hasSum_A i).mul_left
    (ι (X ^ 2 * (1 - X ^ (2 * (i + 1))))))).add
    (hasSum_shift (c := ι (X ^ (2 * (i + 2)))) (hasSum_A (K := K) (i + 1))) using 1
  · funext l
    rcases l with _ | l
    · simp only [aT, ite_true, add_zero]
      have hr := H_rec (K := K) i
      simp only [Pinv, qPochhammer_zero, inv_one, map_one, one_mul, map_mul, map_sub, map_pow,
        ι_X] at hr ⊢
      rw [show i + 2 = i + 1 + 1 by ring]
      linear_combination X ^ (i + 1) * X * hr
    · simp only [aT, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      have hr := H_rec (K := K) (i + l + 1)
      have hp := congrArg ι (Pinv_succ (K := K) l)
      simp only [map_mul, map_sub, map_one, map_pow, ι_X] at hr hp ⊢
      rw [show i + 1 + (l + 1) = i + l + 1 + 1 by ring,
        show i + 2 + (l + 1) = i + l + 1 + 2 by ring, show i + (l + 1) = i + l + 1 by ring,
        show i + 1 + l = i + l + 1 by ring]
      linear_combination (ι (Pinv (l + 1)) * X ^ (i + l + 1 + 1) * X) * hr +
        (X ^ (2 * (i + 2)) * X ^ (i + l + 1) * H (i + l + 1)) * hp
  · ring

lemma A_rel (i : ℕ) : X * (z 1 + z (-1)) * A i = (A (i + 1) : ZR K) +
    ι (X ^ (2 * (i + 1))) * A i + ι (X ^ 2 * (1 - X ^ (2 * i))) * A (i - 1) := by
  rcases i with _ | j
  · rw [A_rec0]; simp
  · rw [A_rec j, Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by ring]

/-! ## The expansion of `E·s^κH_κ` -/

/-- `[κ; i]Q^{κ−i}`. -/
noncomputable def cc (κ i : ℕ) : K⟦X⟧ := qChoose (X ^ 2 : K⟦X⟧) κ i * X ^ (2 * (κ - i))

lemma cc_one_sub (κ j : ℕ) : (cc (κ + 1) (j + 1) * (1 - X ^ (2 * (j + 1))) : K⟦X⟧) =
    (1 - X ^ (2 * (κ + 1))) * cc κ j := by
  have h := qChoose_mul_one_sub (X ^ 2 : K⟦X⟧) κ j
  simp only [← pow_mul] at h
  rw [cc, cc, show κ + 1 - (j + 1) = κ - j by omega]
  linear_combination X ^ (2 * (κ - j)) * h

lemma cc_pascal (κ i : ℕ) : (cc (κ + 2) (i + 1) : K⟦X⟧) =
    cc (κ + 1) i + X ^ (2 * (i + 2)) * cc (κ + 1) (i + 1) := by
  have h : qChoose (X ^ 2 : K⟦X⟧) (κ + 1 + 1) (i + 1) = qChoose (X ^ 2 : K⟦X⟧) (κ + 1) i +
      (X ^ 2) ^ (i + 1) * qChoose (X ^ 2 : K⟦X⟧) (κ + 1) (i + 1) := qChoose_succ_succ
  rw [cc, cc, cc, show κ + 2 = κ + 1 + 1 by ring, h]
  rcases lt_or_ge κ i with hi | hi
  · rw [qChoose_eq_zero_of_lt (show κ + 1 < i + 1 by omega),
      show κ + 1 + 1 - (i + 1) = κ + 1 - i by omega]
    ring
  · rw [show κ + 1 + 1 - (i + 1) = κ + 1 - i by omega, show κ + 1 - (i + 1) = κ - i by omega,
      show κ + 1 - i = κ - i + 1 by omega]
    ring

lemma cc_zero (κ : ℕ) : (cc κ 0 : K⟦X⟧) = X ^ (2 * κ) := by simp [cc]

lemma cc_eq_zero (κ i : ℕ) (h : κ < i) : (cc κ i : K⟦X⟧) = 0 := by
  rw [cc, qChoose_eq_zero_of_lt h, zero_mul]

/-- **The expansion** `E(z)·s^κH_κ(z) = Σ_{i≤κ} [κ; i]Q^{κ−i}A_i`: the coefficient of `w^κ`
in the q-Mehler formula (Lemma P128 (i)) at `t = s`, `u = sw`, after the inversion of
Lemma P129. -/
theorem E_mul_H (κ : ℕ) :
    E * (X ^ κ * H κ) = ∑ i ∈ range (κ + 1), ι (cc κ i) * (A i : ZR K) := by
  induction κ using Nat.twoStepInduction with
  | zero => simp [H_zero, cc, A_zero]
  | one =>
    rw [sum_range_succ, sum_range_one, cc_zero, H_one, cc, qChoose_self, ← A_zero]
    have := A_rec0 (K := K)
    simp only [map_mul, map_one, map_pow, ι_X] at this ⊢
    linear_combination this
  | more κ ih0 ih1 =>
    have hr := H_rec (K := K) κ
    have e1 : E * (X ^ (κ + 2) * H (κ + 2)) = X * (z 1 + z (-1)) * (E * (X ^ (κ + 1) *
        H (κ + 1))) - ι (X ^ 2 * (1 - X ^ (2 * (κ + 1)))) * (E * (X ^ κ * H κ) : ZR K) := by
      simp only [map_mul, map_sub, map_one, map_pow, ι_X] at hr ⊢
      linear_combination (-(E * X ^ (κ + 2))) * hr
    rw [e1, ih0, ih1, mul_sum]
    have e2 : ∀ i ∈ range (κ + 2), X * (z 1 + z (-1)) * (ι (cc (κ + 1) i) * A i) =
        ι (cc (κ + 1) i) * A (i + 1) + ι (cc (κ + 1) i * X ^ (2 * (i + 1))) * A i +
          ι (cc (κ + 1) i * (X ^ 2 * (1 - X ^ (2 * i)))) * (A (i - 1) : ZR K) := fun i _ ↦ by
      rw [map_mul, map_mul, mul_left_comm, A_rel]; ring
    rw [sum_congr rfl e2, sum_add_distrib, sum_add_distrib]
    have e3 : ∑ i ∈ range (κ + 2), ι (cc (κ + 1) i * (X ^ 2 * (1 - X ^ (2 * i)))) *
        (A (i - 1) : ZR K) = ι (X ^ 2 * (1 - X ^ (2 * (κ + 1)))) *
          ∑ i ∈ range (κ + 1), ι (cc κ i) * A i := by
      rw [sum_range_succ', mul_sum]
      simp only [mul_zero, pow_zero, sub_self, map_zero, zero_mul, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_cancel, ← mul_assoc (ι (X ^ 2 * _)), ← map_mul]
      congr 2
      linear_combination X ^ 2 * cc_one_sub (K := K) κ j
    rw [e3, add_sub_cancel_right]
    rw [sum_range_succ' (fun i ↦ ι (cc (κ + 2) i) * (A i : ZR K)), cc_zero]
    have e4 : ∀ i ∈ range (κ + 2), ι (cc (κ + 2) (i + 1)) * (A (i + 1) : ZR K) =
        ι (cc (κ + 1) i) * A (i + 1) + ι (X ^ (2 * (i + 2)) * cc (κ + 1) (i + 1)) * A (i + 1) :=
      fun i _ ↦ by rw [cc_pascal, map_add]; ring
    rw [sum_congr rfl e4, sum_add_distrib, sum_range_succ' (fun i ↦ ι (cc (κ + 1) i *
      X ^ (2 * (i + 1))) * (A i : ZR K)), sum_range_succ (fun i ↦ ι (X ^ (2 * (i + 2)) *
      cc (κ + 1) (i + 1)) * (A (i + 1) : ZR K)), cc_eq_zero (κ + 1) (κ + 1 + 1) (by omega),
      cc_zero]
    have e5 : ∀ i ∈ range (κ + 1), ι (cc (κ + 1) (i + 1) * X ^ (2 * (i + 1 + 1))) *
        (A (i + 1) : ZR K) = ι (X ^ (2 * (i + 2)) * cc (κ + 1) (i + 1)) * A (i + 1) :=
      fun i _ ↦ by rw [mul_comm (cc _ _)]
    rw [sum_congr rfl e5]
    simp only [mul_zero, map_zero, zero_mul, add_zero, map_mul, map_pow, ι_X]
    ring

/-! ## Lemma P128 (ii) -/

/-- `ỹ_κ = Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)]` (v149). -/
noncomputable def yt (κ : ℕ) : K⟦X⟧ := X ^ κ * CT (Θ * (E * (H κ * Lsz)))

/-- `Σ_{l≥0} x_{i+l}/(Q)_l`. -/
noncomputable def Gp (i : ℕ) : K⟦X⟧ := ∑' l, Pinv l * xm (i + l)

lemma hasSum_Gp_CT (i : ℕ) :
    HasSum (fun l ↦ Pinv l * xm (i + l)) (CT (Θ * (A i * Lsz)) : K⟦X⟧) := by
  have h := hasSum_CT (((hasSum_A (K := K) i).mul_right Lsz).mul_left Θ)
  convert h using 1
  funext l
  rw [aT, xm, show (Θ * (ι (Pinv l) * X ^ (i + l) * H (i + l) * Lsz) : ZR K) =
    ι (Pinv l * X ^ (i + l)) * (Θ * (H (i + l) * Lsz)) by rw [map_mul, map_pow, ι_X]; ring,
    CT_ι_mul]
  ring

lemma Gp_eq (i : ℕ) : (Gp i : K⟦X⟧) = CT (Θ * (A i * Lsz)) := (hasSum_Gp_CT i).tsum_eq

lemma hasSum_Gp (i : ℕ) : HasSum (fun l ↦ Pinv l * xm (i + l)) (Gp i : K⟦X⟧) := by
  rw [Gp_eq]; exact hasSum_Gp_CT i

/-- `ỹ_κ = Σ_{i≤κ} [κ; i]Q^{κ−i}G_i`: Lemma P128 (ii) in the inverted form. -/
theorem yt_eq (κ : ℕ) : (yt κ : K⟦X⟧) = ∑ i ∈ range (κ + 1), cc κ i * Gp i := by
  have e : (ι (X ^ κ) * (Θ * (E * (H κ * Lsz))) : ZR K) =
      ∑ i ∈ range (κ + 1), ι (cc κ i) * (Θ * (A i * Lsz)) := by
    have := E_mul_H (K := K) κ
    rw [map_pow, ι_X]
    calc _ = Θ * (E * (X ^ κ * H κ)) * Lsz := by ring
      _ = _ := by rw [this, mul_sum, sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
  rw [yt, ← CT_ι_mul, e, map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [CT_ι_mul, Gp_eq]

/-! ## The relation for `G_i` -/

lemma Pinv_mul_poch (i l : ℕ) :
    (Pinv l * ((X : K⟦X⟧) ^ 2; X ^ 2)_(i + l) : K⟦X⟧) =
      qChoose (X ^ 2 : K⟦X⟧) (i + l) l * (X ^ 2; X ^ 2)_i := by
  have h := qcp (K := K) (show i + l = i + l by rfl)
  have a := poch_mul_Pinv (K := K) l
  linear_combination (-Pinv l) * h + (qChoose (X ^ 2 : K⟦X⟧) (i + l) l * (X ^ 2; X ^ 2)_i) * a

/-- `Σ_{l≥0} [i + l; l]Q^lφ_{i+l}(1) = 1`, Lemma P127 (iii) divided by `Qⁱ`. -/
lemma hasSum_P127_iii' (i : ℕ) : HasSum (fun l ↦ qChoose (X ^ 2 : K⟦X⟧) (i + l) l *
    X ^ (2 * l) * φ1 (i + l)) 1 := by
  set g : ℕ → K⟦X⟧ := fun l ↦ qChoose (X ^ 2 : K⟦X⟧) (i + l) l * X ^ (2 * l) * φ1 (i + l)
    with hg
  have hS : Summable g := summable_of_dvd fun l ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have h3 := (hasSum_nat_add_iff' i).mpr (lemmaP127_iii (K := K) i)
  rw [sum_eq_zero fun m hm ↦ by rw [qChoose_eq_zero_of_lt (mem_range.mp hm)]; ring,
    sub_zero] at h3
  have h4 : HasSum (fun l ↦ (X : K⟦X⟧) ^ (2 * i) * g l) (X ^ (2 * i)) := by
    convert h3 using 1
    funext l
    have hs : qChoose (X ^ 2 : K⟦X⟧) (i + l) i = qChoose (X ^ 2 : K⟦X⟧) (i + l) l := by
      rw [← qChoose_symm (show l ≤ i + l by omega), show i + l - l = i by omega]
    simp only [hg]
    rw [show l + i = i + l by ring, hs]
    ring
  have h5 := h4.unique (hS.hasSum.mul_left _)
  have h6 : ∑' l, g l = 1 := by
    have hX : (X : K⟦X⟧) ^ (2 * i) ≠ 0 := pow_ne_zero _ X_ne_zero
    exact (mul_left_cancel₀ hX (h5.symm.trans (mul_one _).symm))
  rw [← h6]
  exact hS.hasSum

/-- `G_{i+2} + Q^{i+2}G_{i+1} − Q^{i+2}G_i = 2Q^{i+2}(Q)_i` (proof of Theorem 144, v149). -/
theorem Gp_rel (i : ℕ) : (Gp (i + 2) : K⟦X⟧) + X ^ (2 * (i + 2)) * Gp (i + 1) -
    X ^ (2 * (i + 2)) * Gp i = 2 * X ^ (2 * (i + 2)) * (X ^ 2; X ^ 2)_i := by
  have S1 : HasSum (fun l ↦ Pinv l * X ^ (2 * l) * xm (i + l)) (Gp i - Gp (i + 1) : K⟦X⟧) := by
    convert (hasSum_Gp (K := K) i).sub (hasSum_shift (c := 1) (hasSum_Gp (K := K) (i + 1)))
      using 1
    · funext l
      rcases l with _ | l
      · simp [Pinv]
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, one_mul]
        have hp := Pinv_succ (K := K) l
        rw [show i + 1 + l = i + (l + 1) by ring]
        linear_combination (-xm (i + (l + 1))) * hp
    · ring
  have S2 : HasSum (fun l ↦ Pinv l * X ^ (2 * l) * ((X ^ 2; X ^ 2)_(i + l) * φ1 (i + l)))
      ((X ^ 2; X ^ 2)_i : K⟦X⟧) := by
    convert (hasSum_P127_iii' (K := K) i).mul_left ((X ^ 2; X ^ 2)_i) using 1
    · funext l
      linear_combination (X ^ (2 * l) * φ1 (i + l)) * Pinv_mul_poch (K := K) i l
    · ring
  have h := (S1.mul_left (X ^ (2 * (i + 2)))).add (S2.mul_left (2 * X ^ (2 * (i + 2))))
  have e := (hasSum_Gp (K := K) (i + 2)).unique (by
    convert h using 1
    funext l
    rw [show i + 2 + l = i + l + 2 by ring, lemmaP127_ii]
    ring)
  linear_combination e

end MockTheta.ZS
