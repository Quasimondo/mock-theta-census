module

public import MockTheta.LemmaP129
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v149 Lemma P128 (i): the q-Mehler formula

In `B⟦X⟧` (`B` any commutative ring, with the topology of coefficientwise convergence) for `Q`, `t`,
`u` without constant term and a unit `z`:

  `Σ_κ H_κ(z)·h_κ(t, u)/(Q)_κ = (tu; Q)∞ / ((tz)∞(t/z)∞(uz)∞(u/z)∞)`.

The proof groups the left side by the power of `u`: with `Â_n = Σ_i tⁱH_{n+i}/(Q)_i` the claim is
`Σ_n uⁿÂ_n/(Q)_n = (tu)∞·E(t)·E(u)` (`E(t) = 1/((tz)∞(t/z)∞) = Σ tⁿH_n/(Q)_n`, Rogers–Szegő),
and `Â_n = E(t)·B̂_n` with `B̂_n = Σ_k [n; k](−1)ᵏQ^{k(k−1)/2}tᵏH_{n−k}`, because `Â` and `B̂`
satisfy the same three-term recurrence (from the q-Hermite recurrence), which is the addendum's
`D_u` argument written on the coefficients of `uⁿ`.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {B : Type*} [CommRing B]

/-- `z^m` for a unit `ζ = z`. -/
noncomputable def bla_z (ζ : (B⟦X⟧)ˣ) (m : ℤ) : B⟦X⟧ := ((ζ ^ m : (B⟦X⟧)ˣ) : B⟦X⟧)

lemma bla_z_add (ζ : (B⟦X⟧)ˣ) (m n : ℤ) : bla_z ζ (m + n) = bla_z ζ m * bla_z ζ n := by
  simp [bla_z, zpow_add]

lemma bla_z_zero (ζ : (B⟦X⟧)ˣ) : bla_z ζ 0 = 1 := by simp [bla_z]

/-- The q-Hermite (Rogers–Szegő) polynomial `H_n(z) = Σ_i [n; i]_Q z^{n−2i}`. -/
noncomputable def bla_H (Q : B⟦X⟧) (ζ : (B⟦X⟧)ˣ) (n : ℕ) : B⟦X⟧ :=
  ∑ i ∈ range (n + 1), qChoose Q n i * bla_z ζ ((n : ℤ) - 2 * i)

/-- `h_n(t, u) = Σ_i [n; i]_Q tⁱu^{n−i}`. -/
noncomputable def bla_h (Q t u : B⟦X⟧) (n : ℕ) : B⟦X⟧ :=
  ∑ i ∈ range (n + 1), qChoose Q n i * t ^ i * u ^ (n - i)

section Mehler

variable (Q : B⟦X⟧) (ζ : (B⟦X⟧)ˣ)

lemma bla_H_eq_sum (m M : ℕ) (hM : m + 1 ≤ M) : bla_H Q ζ m =
    ∑ i ∈ range M, qChoose Q m i * bla_z ζ ((m : ℤ) - 2 * i) := by
  rw [bla_H, ← sum_range_add_sum_Ico _ hM, left_eq_add]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [qChoose_eq_zero_of_lt (by simp at hi; omega), zero_mul]

lemma bla_H_zero : bla_H Q ζ 0 = 1 := by simp [bla_H, bla_z_zero]

lemma bla_H_one : bla_H Q ζ 1 = bla_z ζ 1 + bla_z ζ (-1) := by
  simp [bla_H, sum_range_succ, qChoose_self]

lemma bla_H_rec_succ (n : ℕ) : (bla_z ζ 1 + bla_z ζ (-1)) * bla_H Q ζ (n + 1) =
    bla_H Q ζ (n + 2) + (1 - Q ^ (n + 1)) * bla_H Q ζ n := by
  rw [bla_H_eq_sum Q ζ (n + 1) (n + 3) (by omega), bla_H_eq_sum Q ζ (n + 2) (n + 3) (by omega),
    bla_H_eq_sum Q ζ n (n + 2) (by omega), add_mul, mul_sum, mul_sum, mul_sum]
  have ea : ∀ i ∈ range (n + 3), bla_z ζ 1 * (qChoose Q (n + 1) i *
      bla_z ζ (((n + 1 : ℕ) : ℤ) - 2 * i)) =
      qChoose Q (n + 1) i * bla_z ζ ((n : ℤ) + 2 - 2 * i) := fun i _ ↦ by
    rw [mul_left_comm, ← bla_z_add]; push_cast; ring_nf
  have eb : ∀ i ∈ range (n + 3), bla_z ζ (-1) * (qChoose Q (n + 1) i *
      bla_z ζ (((n + 1 : ℕ) : ℤ) - 2 * i)) =
      qChoose Q (n + 1) i * bla_z ζ ((n : ℤ) - 2 * i) := fun i _ ↦ by
    rw [mul_left_comm, ← bla_z_add]; push_cast; ring_nf
  rw [sum_congr rfl ea, sum_congr rfl eb, sum_range_succ' _ (n + 2), sum_range_succ _ (n + 2),
    sum_range_succ' _ (n + 2)]
  simp only [qChoose_eq_zero_of_lt (show n + 1 < n + 2 by omega), zero_mul, add_zero,
    qChoose_zero, one_mul]
  have e : ∀ j ∈ range (n + 2),
      qChoose Q (n + 1) (j + 1) * bla_z ζ ((n : ℤ) + 2 - 2 * ((j + 1 : ℕ) : ℤ)) +
      qChoose Q (n + 1) j * bla_z ζ ((n : ℤ) - 2 * j) =
      qChoose Q (n + 2) (j + 1) * bla_z ζ (((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) +
      (1 - Q ^ (n + 1)) * (qChoose Q n j * bla_z ζ ((n : ℤ) - 2 * j)) := fun j _ ↦ by
    have h1 : (n : ℤ) + 2 - 2 * ((j + 1 : ℕ) : ℤ) = n - 2 * j := by push_cast; ring
    have h2 : (((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) = n - 2 * j := by push_cast; ring
    rw [h1, h2]
    linear_combination bla_z ζ ((n : ℤ) - 2 * j) * qChoose_hermite Q n j
  rw [add_right_comm, ← sum_add_distrib, sum_congr rfl e, sum_add_distrib]
  push_cast
  ring_nf

/-- The q-Hermite recurrence `(z + z⁻¹)H_m = H_{m+1} + (1 − Q^m)H_{m−1}` (with `H_{−1}` read as
`H_0`, whose coefficient is `0`). -/
lemma bla_H_rec (m : ℕ) : (bla_z ζ 1 + bla_z ζ (-1)) * bla_H Q ζ m =
    bla_H Q ζ (m + 1) + (1 - Q ^ m) * bla_H Q ζ (m - 1) := by
  rcases m with _ | n
  · rw [bla_H_zero, bla_H_one]; ring
  · rw [bla_H_rec_succ]; simp

/-! ## Inverses of `(Q; Q)_n` -/

variable {Q}

lemma bla_PP (hQ : constantCoeff Q = 0) (m n : ℕ) :
    bInv (Q; Q)_m * bInv (Q; Q)_n = qChoose Q (m + n) m * bInv (Q; Q)_(m + n) :=
  bInv_qPochhammer_mul_bInv_qPochhammer' (by simp [hQ]) m n

lemma bla_P_succ (hQ : constantCoeff Q = 0) (n : ℕ) :
    bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1)) = bInv (Q; Q)_n := by
  have hu : ∀ k, IsUnit (Q; Q)_k := fun k ↦ isUnit_qPochhammer (by simp [hQ]) (by simp [hQ]) k
  have e : (Q; Q)_(n + 1) = (Q; Q)_n * (1 - Q ^ (n + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  calc bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1))
      = bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1)) * ((Q; Q)_n * bInv (Q; Q)_n) := by
        rw [IsUnit.mul_bInv_cancel (hu n), mul_one]
    _ = bInv (Q; Q)_(n + 1) * (Q; Q)_(n + 1) * bInv (Q; Q)_n := by rw [e]; ring
    _ = _ := by rw [IsUnit.bInv_mul_cancel (hu _), one_mul]

/-! ## The Rogers–Szegő series in a variable `t` -/

/-- `E(t) = 1/((tz; Q)∞(t/z; Q)∞) = Σ_n tⁿH_n(z)/(Q)_n`. -/
theorem bla_hasSum_E (hQ : constantCoeff Q = 0) {t : B⟦X⟧} (ht : constantCoeff t = 0) :
    HasSum (fun n : ℕ ↦ bInv (Q; Q)_n * t ^ n * bla_H Q ζ n)
      (bInv (t * bla_z ζ 1; Q)_∞ * bInv (t * bla_z ζ (-1); Q)_∞) := by
  have h1 := hasSum_bInv_qPochhammerInf (t * bla_z ζ 1) Q (by simp [ht]) (by simp [hQ])
  have h2 := hasSum_bInv_qPochhammerInf (t * bla_z ζ (-1)) Q (by simp [ht]) (by simp [hQ])
  have h := hasSum_antidiag (h1.mul_of_nonarchimedean h2)
  convert h using 1
  funext n
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a ↦ bInv (Q; Q)_a *
    (t * bla_z ζ 1) ^ a * (bInv (Q; Q)_b * (t * bla_z ζ (-1)) ^ b)), bla_H, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := by simp at hk; omega
  have ez : (bla_z ζ 1) ^ (n - k) * (bla_z ζ (-1)) ^ k = bla_z ζ ((n : ℤ) - 2 * k) := by
    simp only [bla_z, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul,
      ← zpow_add]
    congr 2; push_cast [hk']; ring
  have ex : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hk']
  have ep := bla_PP hQ (n - k) k
  rw [Nat.sub_add_cancel hk', qChoose_symm hk'] at ep
  rw [mul_pow, mul_pow]
  linear_combination (-(t ^ (n - k) * t ^ k * (bla_z ζ 1 ^ (n - k) * bla_z ζ (-1) ^ k))) * ep
    - (bInv (Q; Q)_n * qChoose Q n k * t ^ n) * ez
    - (bInv (Q; Q)_n * qChoose Q n k * (bla_z ζ 1 ^ (n - k) * bla_z ζ (-1) ^ k)) * ex

/-! ## The coefficients `Â_n` of `uⁿ/(Q)_n` -/

/-- `Â_n = Σ_i tⁱH_{n+i}/(Q)_i`. -/
noncomputable def bla_A (Q t : B⟦X⟧) (ζ : (B⟦X⟧)ˣ) (n : ℕ) : B⟦X⟧ :=
  ∑' i, bInv (Q; Q)_i * t ^ i * bla_H Q ζ (n + i)

lemma bla_hasSum_A {t : B⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    HasSum (fun i ↦ bInv (Q; Q)_i * t ^ i * bla_H Q ζ (n + i)) (bla_A Q t ζ n) := by
  have : Summable fun i ↦ bInv (Q; Q)_i * bla_H Q ζ (n + i) * t ^ i :=
    PowerSeries.DiscreteTopology.summable_mul_pow ht
  refine (this.congr fun i ↦ ?_).hasSum
  ring

lemma bla_A_rec (hQ : constantCoeff Q = 0) {t : B⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    (bla_z ζ 1 + bla_z ζ (-1)) * bla_A Q t ζ n = bla_A Q t ζ (n + 1) +
      Q ^ n * t * bla_A Q t ζ n + (1 - Q ^ n) * bla_A Q t ζ (n - 1) := by
  have h0 := (bla_hasSum_A (Q := Q) ζ ht n).mul_left (bla_z ζ 1 + bla_z ζ (-1))
  have h1 := bla_hasSum_A (Q := Q) ζ ht (n + 1)
  have h2 := (bla_hasSum_A (Q := Q) ζ ht (n - 1)).mul_left (1 - Q ^ n)
  set g : ℕ → B⟦X⟧ := fun i ↦ Q ^ n * (bInv (Q; Q)_i * (1 - Q ^ i)) * t ^ i *
    bla_H Q ζ (n + i - 1) with hg
  have h3 : HasSum g (Q ^ n * t * bla_A Q t ζ n) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [sum_range_one, hg, pow_zero, sub_self, mul_zero, zero_mul, sub_zero]
    convert (bla_hasSum_A ζ ht n).mul_left (Q ^ n * t) using 1
    funext j
    rw [bla_P_succ hQ, show n + (j + 1) - 1 = n + j by omega]
    ring
  have hs := (h1.add h3).add h2
  refine h0.unique ?_
  convert hs using 1
  funext i
  simp only [hg]
  rcases n with _ | k
  · have r := bla_H_rec Q ζ i
    simp only [zero_add, pow_zero, sub_self, zero_mul, one_mul, zero_tsub] at r ⊢
    rw [show 0 + 1 + i = i + 1 by ring]
    linear_combination (bInv (Q; Q)_i * t ^ i) * r
  · have r := bla_H_rec Q ζ (k + 1 + i)
    rw [show k + 1 + i - 1 = k + i by omega] at r
    rw [show k + 1 + 1 + i = k + 1 + i + 1 by ring, show k + 1 - 1 + i = k + i by omega,
      show k + 1 + i - 1 = k + i by omega]
    linear_combination (bInv (Q; Q)_i * t ^ i) * r

/-! ## The finite sums `B̂_n` -/

/-- `B̂_n = Σ_k [n; k](−1)ᵏQ^{k(k−1)/2}tᵏH_{n−k}`. -/
noncomputable def bla_Bh (Q t : B⟦X⟧) (ζ : (B⟦X⟧)ˣ) (n : ℕ) : B⟦X⟧ :=
  ∑ k ∈ range (n + 1), qChoose Q n k * (-1) ^ k * Q ^ k.choose 2 * t ^ k * bla_H Q ζ (n - k)

omit [CommRing B] in
lemma bla_choose_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

lemma bla_cA (n j : ℕ) (hj : j ≤ n) :
    qChoose Q n (j + 1) * ((-1) ^ (j + 1) * Q ^ (j + 1).choose 2) =
      qChoose Q (n + 1) (j + 1) * ((-1) ^ (j + 1) * Q ^ (j + 1).choose 2) +
        Q ^ n * (qChoose Q n j * ((-1) ^ j * Q ^ j.choose 2)) := by
  have h2 : qChoose Q (n + 1) (j + 1) = Q ^ (n - j) * qChoose Q n j + qChoose Q n (j + 1) :=
    qChoose_succ_succ'
  have hp : Q ^ n = Q ^ (n - j) * Q ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [h2, hp, bla_choose_succ, pow_succ, pow_add]
  ring

lemma bla_cB (n k : ℕ) :
    qChoose Q n k * (1 - Q ^ (n - k)) = (1 - Q ^ n) * qChoose Q (n - 1) k := by
  rcases n with _ | m
  · simp
  rcases k with _ | j
  · simp
  rcases le_or_gt j m with h | h
  · have h1 : qChoose Q (m + 1) (j + 1) = qChoose Q m j + Q ^ (j + 1) * qChoose Q m (j + 1) :=
      qChoose_succ_succ
    have h2 : qChoose Q (m + 1) (j + 1) = Q ^ (m - j) * qChoose Q m j + qChoose Q m (j + 1) :=
      qChoose_succ_succ'
    have hp : Q ^ (m - j) * Q ^ (j + 1) = Q ^ (m + 1) := by rw [← pow_add]; congr 1; omega
    rw [show m + 1 - (j + 1) = m - j by omega, Nat.add_sub_cancel]
    linear_combination (1 - Q ^ (m - j)) * h2 - Q ^ (m - j) * (h1 - h2) +
      (-(qChoose Q m (j + 1))) * hp
  · rw [qChoose_eq_zero_of_lt (show m + 1 < j + 1 by omega), Nat.add_sub_cancel,
      qChoose_eq_zero_of_lt (show m < j + 1 by omega)]
    ring

/-- `B̂` satisfies the recurrence of `Â`. -/
lemma bla_Bh_rec (t : B⟦X⟧) (n : ℕ) :
    (bla_z ζ 1 + bla_z ζ (-1)) * bla_Bh Q t ζ n = bla_Bh Q t ζ (n + 1) +
      Q ^ n * t * bla_Bh Q t ζ n + (1 - Q ^ n) * bla_Bh Q t ζ (n - 1) := by
  set c : ℕ → ℕ → B⟦X⟧ := fun n k ↦ qChoose Q n k * ((-1) ^ k * Q ^ k.choose 2) with hc
  have hL : (bla_z ζ 1 + bla_z ζ (-1)) * bla_Bh Q t ζ n = ∑ k ∈ range (n + 2),
      (c n k * t ^ k * bla_H Q ζ (n + 1 - k) +
        c n k * (1 - Q ^ (n - k)) * t ^ k * bla_H Q ζ (n - k - 1)) := by
    rw [bla_Bh, mul_sum, sum_range_succ _ (n + 1)]
    simp only [hc, qChoose_eq_zero_of_lt (lt_add_one n), zero_mul, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    have r := bla_H_rec Q ζ (n - k)
    rw [show n - k + 1 = n + 1 - k by omega] at r
    linear_combination (qChoose Q n k * (-1) ^ k * Q ^ k.choose 2 * t ^ k) * r
  have h1 : bla_Bh Q t ζ (n + 1) = ∑ k ∈ range (n + 2), c (n + 1) k * t ^ k *
      bla_H Q ζ (n + 1 - k) := by
    rw [bla_Bh]; exact sum_congr rfl fun k _ ↦ by simp only [hc]; ring
  have h2 : Q ^ n * t * bla_Bh Q t ζ n = ∑ k ∈ range (n + 2),
      (if k = 0 then 0 else Q ^ n * c n (k - 1) * t ^ k * bla_H Q ζ (n + 1 - k)) := by
    rw [sum_range_succ', bla_Bh, mul_sum]
    simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_one_ne_zero,
      Nat.add_sub_add_right]
    exact sum_congr rfl fun k _ ↦ by simp only [hc]; ring
  have h3 : (1 - Q ^ n) * bla_Bh Q t ζ (n - 1) = ∑ k ∈ range (n + 2),
      (1 - Q ^ n) * c (n - 1) k * t ^ k * bla_H Q ζ (n - 1 - k) := by
    rcases n with _ | m
    · simp
    · rw [bla_Bh, mul_sum, Nat.add_sub_cancel, show m + 1 + 2 = m + 1 + 1 + 1 by ring,
        sum_range_succ _ (m + 1 + 1), sum_range_succ _ (m + 1)]
      simp only [hc, qChoose_eq_zero_of_lt (show m < m + 1 by omega),
        qChoose_eq_zero_of_lt (show m < m + 1 + 1 by omega), zero_mul, mul_zero, add_zero]
      exact sum_congr rfl fun k _ ↦ by ring
  rw [hL, h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have eB := bla_cB (Q := Q) n k
  rw [show n - k - 1 = n - 1 - k by omega]
  rcases k with _ | j
  · simp only [hc, qChoose_zero, ↓reduceIte, pow_zero, mul_one, one_mul,
      Nat.sub_zero, add_zero, Nat.choose] at eB ⊢
  · have eA := bla_cA (Q := Q) n j (by omega)
    simp only [hc, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linear_combination (t ^ (j + 1) * bla_H Q ζ (n + 1 - (j + 1))) * eA +
      ((-1) ^ (j + 1) * Q ^ (j + 1).choose 2 * t ^ (j + 1) * bla_H Q ζ (n - 1 - (j + 1))) * eB

lemma bla_Bh_zero (t : B⟦X⟧) : bla_Bh Q t ζ 0 = 1 := by
  simp [bla_Bh, bla_H_zero]

/-- `Â_n = E(t)·B̂_n`, with `E(t) = Â_0`. -/
lemma bla_A_eq (hQ : constantCoeff Q = 0) {t : B⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    bla_A Q t ζ n = bla_A Q t ζ 0 * bla_Bh Q t ζ n := by
  suffices h : ∀ n, bla_A Q t ζ n = bla_A Q t ζ 0 * bla_Bh Q t ζ n ∧
      bla_A Q t ζ (n + 1) = bla_A Q t ζ 0 * bla_Bh Q t ζ (n + 1) from (h n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by rw [bla_Bh_zero, mul_one], ?_⟩
    have ra := bla_A_rec ζ hQ ht 0
    have rb := bla_Bh_rec ζ (Q := Q) t 0
    simp only [pow_zero, sub_self, zero_mul, add_zero, one_mul, bla_Bh_zero] at ra rb
    linear_combination -ra + bla_A Q t ζ 0 * rb
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have ra := bla_A_rec ζ hQ ht (n + 1)
    have rb := bla_Bh_rec ζ (Q := Q) t (n + 1)
    simp only [Nat.add_sub_cancel] at ra rb
    linear_combination -ra + bla_A Q t ζ 0 * rb +
      (bla_z ζ 1 + bla_z ζ (-1) - Q ^ (n + 1) * t) * ih.2 - (1 - Q ^ (n + 1)) * ih.1

/-! ## The q-Mehler formula -/

/-- **Lemma P128 (i)** (v149), the q-Mehler formula: with `h_κ(t, u) = Σ_i [κ; i]tⁱu^{κ−i}`,
`Σ_κ H_κ(z)·h_κ(t, u)/(Q)_κ = (tu; Q)∞/((tz)∞(t/z)∞(uz)∞(u/z)∞)`.

Scope: in `B⟦X⟧` for any commutative ring `B` (topology of coefficientwise convergence), for
any `Q`, `t`, `u` without constant term and any unit `z`; `1/(a; Q)∞` is the inverse `bInv` of
the library's infinite product, `H_κ = Σ_i [κ; i]z^{κ−2i}` (`bla_H`). Formal power series in
`t`, `u` over `K[z, z⁻¹][[Q]]` are the case `B = K[z, z⁻¹][t₀, u₀]`, `t = Xt₀`, `u = Xu₀`,
`Q = X` (the power of `X` counts the total degree); the case of `K[z, z⁻¹][[s]]`, `Q = s²` and
the `H_κ` of Lemma P128 (ii) is `bla_mehler_ZR`. Proved, in place of the addendum's operator
`D_u`, by the recurrence of the coefficients of `uⁿ` (`bla_A_rec`, `bla_Bh_rec`).

[formalises: v149 Lemma P128 (i)] -/
theorem bla_mehler (hQ : constantCoeff Q = 0) {t u : B⟦X⟧} (ht : constantCoeff t = 0)
    (hu : constantCoeff u = 0) :
    HasSum (fun κ ↦ bla_H Q ζ κ * bla_h Q t u κ * bInv (Q; Q)_κ)
      ((t * u; Q)_∞ * bInv (t * ζ; Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞ * bInv (u * ζ; Q)_∞ *
        bInv (u * ↑ζ⁻¹; Q)_∞) := by
  have hz1 : bla_z ζ 1 = ζ := by simp [bla_z]
  have hzm : bla_z ζ (-1) = ↑ζ⁻¹ := by simp [bla_z]
  set Et := bInv (t * bla_z ζ 1; Q)_∞ * bInv (t * bla_z ζ (-1); Q)_∞ with hEt
  set Eu := bInv (u * bla_z ζ 1; Q)_∞ * bInv (u * bla_z ζ (-1); Q)_∞ with hEu
  have hA0 : bla_A Q t ζ 0 = Et :=
    (bla_hasSum_A ζ ht 0).unique (by simpa using bla_hasSum_E ζ hQ ht)
  obtain ⟨t', ht'⟩ := X_dvd_iff.mpr ht
  obtain ⟨u', hu'⟩ := X_dvd_iff.mpr hu
  set g : ℕ × ℕ → B⟦X⟧ := fun p ↦ u ^ p.1 * bInv (Q; Q)_p.1 *
    (bInv (Q; Q)_p.2 * t ^ p.2 * bla_H Q ζ (p.1 + p.2)) with hg
  have hgs : Summable g := by
    have : Summable (fun p : ℕ × ℕ ↦ (u' ^ p.1 * bInv (Q; Q)_p.1 *
        (bInv (Q; Q)_p.2 * t' ^ p.2 * bla_H Q ζ (p.1 + p.2))) * X ^ (p.1 + p.2)) :=
      PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop tendsto_add_cofinite
        (by simp)
    convert this using 1
    funext p
    simp only [hg]
    rw [ht', hu']
    ring
  have hS := hgs.hasSum
  have hfib : HasSum (fun n ↦ u ^ n * bInv (Q; Q)_n * bla_A Q t ζ n) (∑' p, g p) :=
    hS.prod_fiberwise fun n ↦ (bla_hasSum_A ζ ht n).mul_left (u ^ n * bInv (Q; Q)_n)
  have hcauchy : HasSum (fun n ↦ u ^ n * bInv (Q; Q)_n * bla_Bh Q t ζ n)
      ((t * u; Q)_∞ * Eu) := by
    have h1 := hasSum_qPochhammerInf (q := Q) (t * u) (by simp [hQ])
    have h2 := bla_hasSum_E ζ hQ hu
    have h := hasSum_antidiag (h1.mul_of_nonarchimedean h2)
    convert h using 1
    funext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bla_Bh, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := by simp at hk; omega
    have ep := bla_PP hQ k (n - k)
    rw [Nat.add_sub_cancel' hk'] at ep
    have eu : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    simp only [qPochhammerInfInner]
    rw [eu, neg_pow (t * u), mul_pow t u]
    linear_combination (-(u ^ k * u ^ (n - k) * ((-1) ^ k * Q ^ k.choose 2 * t ^ k *
      bla_H Q ζ (n - k)))) * ep
  have hval : ∑' p, g p = Et * ((t * u; Q)_∞ * Eu) := by
    refine hfib.unique ?_
    convert hcauchy.mul_left Et using 1
    funext n
    rw [bla_A_eq ζ hQ ht, hA0]
    ring
  have hanti := hasSum_antidiag hS
  rw [hval] at hanti
  convert hanti using 1
  · funext κ
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      bla_h, mul_sum, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ κ := by simp at hk; omega
    have ep := bla_PP hQ k (κ - k)
    rw [Nat.add_sub_cancel' hk'] at ep
    simp only [hg, Prod.swap_prod_mk, Nat.sub_add_cancel hk']
    linear_combination (-(u ^ (κ - k) * t ^ k * bla_H Q ζ κ)) * ep
  · rw [hEt, hEu, hz1, hzm]
    ring

end Mehler

/-! ## In `K[z, z⁻¹][[s]]` with `Q = s²` -/

open LaurentPolynomial

variable {K : Type*} [Field K]

/-- `z` as a unit of `K[z, z⁻¹][[s]]`. -/
noncomputable def bla_ζK : (ZR K)ˣ := Units.map ((PowerSeries.C (R := K[T;T⁻¹])).toMonoidHom)
  (LaurentPolynomial.isUnit_T (R := K) 1).unit

lemma bla_z_ζK (m : ℤ) : bla_z (bla_ζK (K := K)) m = z m := by
  set v := (LaurentPolynomial.isUnit_T (R := K) 1).unit with hv
  have hT : ∀ m : ℤ, ((v ^ m : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = T m := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hv, IsUnit.unit_spec, ← T_add]
    | pred k ih =>
      have hi : ((v⁻¹ : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = T (-1) :=
        Units.inv_eq_of_mul_eq_one_right (by rw [hv, IsUnit.unit_spec, ← T_add]; simp)
      rw [zpow_sub_one, Units.val_mul, ih, hi, ← T_add]; rfl
  rw [bla_z, bla_ζK, ← map_zpow, Units.coe_map, ← hv, hT, z]; rfl

lemma bla_H_ZR (n : ℕ) : bla_H (Q : ZR K) bla_ζK n = H n := by
  rw [bla_H, H]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [bla_z_ζK, Q_eq, ι, map_qChoose]

/-- The q-Mehler formula in `K[z, z⁻¹][[s]]`, `Q = s²`, with the q-Hermite polynomials `H` of
`MockTheta/ZSeries.lean`, for `t`, `u` without constant term. -/
theorem bla_mehler_ZR {t u : ZR K} (ht : constantCoeff t = 0) (hu : constantCoeff u = 0) :
    HasSum (fun κ ↦ H κ * bla_h Q t u κ * bInv ((Q : ZR K); Q)_κ)
      ((t * u; Q)_∞ * bInv (t * z 1; Q)_∞ * bInv (t * z (-1); Q)_∞ * bInv (u * z 1; Q)_∞ *
        bInv (u * z (-1); Q)_∞) := by
  have hQ : constantCoeff (Q : ZR K) = 0 := by simp [Q]
  have h := bla_mehler (bla_ζK (K := K)) hQ ht hu
  simp only [bla_H_ZR] at h
  have e1 : ((bla_ζK (K := K) : (ZR K)ˣ) : ZR K) = z 1 := by
    rw [← bla_z_ζK, bla_z, zpow_one]
  have e2 : ((bla_ζK (K := K))⁻¹ : (ZR K)ˣ) = (z (-1) : ZR K) := by
    rw [← bla_z_ζK, bla_z, zpow_neg_one]
  rwa [e1, e2] at h

/-- **Lemma P128** (v149): (i) the q-Mehler formula; (ii) with
`G_i = Σ_{κ≤i} [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}ỹ_κ`, `G_i = Σ_{l≥0} x_{i+l}/(Q)_l`.

Scope: (i) as in `bla_mehler`: in `B⟦X⟧` for any commutative ring `B`, `Q`, `t`, `u` without
constant term and `z` a unit (formal power series in `t`, `u` are a case of it); (ii) as in
`lemmaP128_ii`: in `K[[s]]`, `Q = s²`, `ỹ_κ` (`yt`), `x_m` (`xm`), the sum over `l` in the
coefficientwise topology. Nothing of the statement is left out.

[formalises: v149 Lemma P128] -/
theorem lemmaP128 {B : Type*} [CommRing B] :
    (∀ (Q : B⟦X⟧) (ζ : (B⟦X⟧)ˣ) (t u : B⟦X⟧), constantCoeff Q = 0 → constantCoeff t = 0 →
      constantCoeff u = 0 →
      HasSum (fun κ ↦ bla_H Q ζ κ * bla_h Q t u κ * bInv (Q; Q)_κ)
        ((t * u; Q)_∞ * bInv (t * ζ; Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞ * bInv (u * ζ; Q)_∞ *
          bInv (u * ↑ζ⁻¹; Q)_∞)) ∧
    (∀ i : ℕ, HasSum (fun l ↦ Pinv l * xm (i + l)) (Bt (yt (K := K)) i)) :=
  ⟨fun _ ζ _ _ hQ ht hu ↦ bla_mehler ζ hQ ht hu, lemmaP128_ii⟩

end MockTheta.ZS
