module

public import QSeries.Identities.RogersSzego
public import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
public import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
public import RogersRamanujan.RingTheory.PowerSeries.DiscreteTopology
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The generating function of the q-Hermite polynomials and the q-Mehler formula

In `B⟦X⟧` for any commutative ring `B`, with the topology of coefficientwise convergence
(`open scoped PowerSeries.DiscreteTopology`), for `Q`, `t`, `u` without constant term and a unit
`ζ = z`; `1/(a; Q)_∞` is the inverse `bInv` of RogersRamanujan's infinite product:

* `hasSum_qHermite_genFun`: `Σ_n tⁿ H_n(z)/(Q; Q)_n = 1/((tz; Q)_∞ (t/z; Q)_∞)`;
* `qMehler`, the q-Mehler formula: with `h_κ(t, u) = Σ_i [κ; i]_Q tⁱ u^{κ−i}`,
  `Σ_κ H_κ(z) h_κ(t, u)/(Q; Q)_κ = (tu; Q)_∞/((tz; Q)_∞ (t/z; Q)_∞ (uz; Q)_∞ (u/z; Q)_∞)`.

Here `H_κ = qHermite Q ζ κ` (`QSeries.Identities.RogersSzego`). Formal power series in `t`, `u`
over `K[z, z⁻¹][[Q]]` are the case `B = K[z, z⁻¹][t₀, u₀]`, `t = X t₀`, `u = X u₀`, `Q = X`.

The proof groups the left side by the power of `u`: `Â_n = Σ_i tⁱ H_{n+i}/(Q)_i` and the finite
sums `B̂_n = Σ_k [n; k](−1)ᵏ Q^{k(k−1)/2} tᵏ H_{n−k}` satisfy the same three-term recurrence (from
the q-Hermite recurrence), so `Â_n = Â_0 B̂_n`, and Cauchy products finish it. This is the usual
q-difference argument written on coefficients.

References: Gasper–Rahman, *Basic Hypergeometric Series*, 2nd ed., Exercise 1.29 (the
q-Mehler formula) and (7.6.6); Andrews, *The Theory of Partitions*, Chapter 3, Example 6.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

namespace QSeries.Identities

/-- A sum over `ℕ × ℕ` regrouped along the antidiagonals `p.1 + p.2 = n`. -/
theorem hasSum_sum_antidiagonal {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] [RegularSpace α] {f : ℕ × ℕ → α} {a : α} (h : HasSum f a) :
    HasSum (fun n ↦ ∑ p ∈ antidiagonal n, f p) a := by
  have := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  refine this.sigma (g := fun n ↦ ∑ p ∈ antidiagonal n, f p) fun n ↦ ?_
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype (fun c : antidiagonal n ↦ f c.1)

private lemma tendsto_add_cofinite :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.cofinite Filter.atTop :=
  Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2
    (((Set.finite_Iic b).prod (Set.finite_Iic b)).subset fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic] at hp ⊢; omega)

variable {B : Type*} [CommRing B]

/-- `h_n(t, u) = Σ_i [n; i]_Q tⁱ u^{n−i}`, the homogeneous Rogers–Szegő polynomial. -/
noncomputable def rogersSzegoHom (Q t u : B⟦X⟧) (n : ℕ) : B⟦X⟧ :=
  ∑ i ∈ range (n + 1), qChoose Q n i * t ^ i * u ^ (n - i)

variable {Q : B⟦X⟧} (ζ : (B⟦X⟧)ˣ)

private lemma PP (hQ : constantCoeff Q = 0) (m n : ℕ) :
    bInv (Q; Q)_m * bInv (Q; Q)_n = qChoose Q (m + n) m * bInv (Q; Q)_(m + n) :=
  bInv_qPochhammer_mul_bInv_qPochhammer' (by simp [hQ]) m n

private lemma P_succ (hQ : constantCoeff Q = 0) (n : ℕ) :
    bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1)) = bInv (Q; Q)_n := by
  have hu : ∀ k, IsUnit (Q; Q)_k := fun k ↦ isUnit_qPochhammer (by simp [hQ]) (by simp [hQ]) k
  have e : (Q; Q)_(n + 1) = (Q; Q)_n * (1 - Q ^ (n + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  calc bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1))
      = bInv (Q; Q)_(n + 1) * (1 - Q ^ (n + 1)) * ((Q; Q)_n * bInv (Q; Q)_n) := by
        rw [IsUnit.mul_bInv_cancel (hu n), mul_one]
    _ = bInv (Q; Q)_(n + 1) * (Q; Q)_(n + 1) * bInv (Q; Q)_n := by rw [e]; ring
    _ = _ := by rw [IsUnit.bInv_mul_cancel (hu _), one_mul]

/-- The generating function of the continuous q-Hermite polynomials,
`Σ_n tⁿ H_n(z)/(Q; Q)_n = 1/((tz; Q)_∞ (t/z; Q)_∞)` (Gasper–Rahman (7.6.6)). -/
theorem hasSum_qHermite_genFun (hQ : constantCoeff Q = 0) {t : B⟦X⟧}
    (ht : constantCoeff t = 0) :
    HasSum (fun n : ℕ ↦ bInv (Q; Q)_n * t ^ n * qHermite Q ζ n)
      (bInv (t * ζ; Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞) := by
  have h1 := hasSum_bInv_qPochhammerInf (t * ζ) Q (by simp [ht]) (by simp [hQ])
  have h2 := hasSum_bInv_qPochhammerInf (t * ↑ζ⁻¹) Q (by simp [ht]) (by simp [hQ])
  have h := hasSum_sum_antidiagonal (h1.mul_of_nonarchimedean h2)
  convert h using 1
  funext n
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b a ↦ bInv (Q; Q)_a *
    (t * ζ) ^ a * (bInv (Q; Q)_b * (t * ↑ζ⁻¹) ^ b)), qHermite, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := by simp at hk; omega
  have ez : (ζ : B⟦X⟧) ^ (n - k) * ((ζ⁻¹ : (B⟦X⟧)ˣ) : B⟦X⟧) ^ k =
      ((ζ ^ ((n : ℤ) - 2 * k) : (B⟦X⟧)ˣ) : B⟦X⟧) := by
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_neg_one,
      ← zpow_mul, ← zpow_add]
    congr 2; push_cast [hk']; ring
  have ex : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hk']
  have ep := PP hQ (n - k) k
  rw [Nat.sub_add_cancel hk', qChoose_symm hk'] at ep
  rw [mul_pow, mul_pow]
  linear_combination (-(t ^ (n - k) * t ^ k * ((ζ : B⟦X⟧) ^ (n - k) *
      ((ζ⁻¹ : (B⟦X⟧)ˣ) : B⟦X⟧) ^ k))) * ep
    - (bInv (Q; Q)_n * qChoose Q n k * t ^ n) * ez
    - (bInv (Q; Q)_n * qChoose Q n k * ((ζ : B⟦X⟧) ^ (n - k) *
      ((ζ⁻¹ : (B⟦X⟧)ˣ) : B⟦X⟧) ^ k)) * ex

/-! ## The coefficients `Â_n` of `uⁿ/(Q)_n` and the finite sums `B̂_n` -/

private noncomputable def Ah (Q t : B⟦X⟧) (ζ : (B⟦X⟧)ˣ) (n : ℕ) : B⟦X⟧ :=
  ∑' i, bInv (Q; Q)_i * t ^ i * qHermite Q ζ (n + i)

private lemma hasSum_Ah {t : B⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    HasSum (fun i ↦ bInv (Q; Q)_i * t ^ i * qHermite Q ζ (n + i)) (Ah Q t ζ n) := by
  have : Summable fun i ↦ bInv (Q; Q)_i * qHermite Q ζ (n + i) * t ^ i :=
    PowerSeries.DiscreteTopology.summable_mul_pow ht
  refine (this.congr fun i ↦ ?_).hasSum
  ring

private lemma Ah_rec (hQ : constantCoeff Q = 0) {t : B⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    ((ζ : B⟦X⟧) + ↑ζ⁻¹) * Ah Q t ζ n = Ah Q t ζ (n + 1) +
      Q ^ n * t * Ah Q t ζ n + (1 - Q ^ n) * Ah Q t ζ (n - 1) := by
  have h0 := (hasSum_Ah (Q := Q) ζ ht n).mul_left ((ζ : B⟦X⟧) + ↑ζ⁻¹)
  have h1 := hasSum_Ah (Q := Q) ζ ht (n + 1)
  have h2 := (hasSum_Ah (Q := Q) ζ ht (n - 1)).mul_left (1 - Q ^ n)
  set g : ℕ → B⟦X⟧ := fun i ↦ Q ^ n * (bInv (Q; Q)_i * (1 - Q ^ i)) * t ^ i *
    qHermite Q ζ (n + i - 1) with hg
  have h3 : HasSum g (Q ^ n * t * Ah Q t ζ n) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [sum_range_one, hg, pow_zero, sub_self, mul_zero, zero_mul, sub_zero]
    convert (hasSum_Ah ζ ht n).mul_left (Q ^ n * t) using 1
    funext j
    rw [P_succ hQ, show n + (j + 1) - 1 = n + j by omega]
    ring
  have hs := (h1.add h3).add h2
  refine h0.unique ?_
  convert hs using 1
  funext i
  simp only [hg]
  rcases n with _ | k
  · have r := qHermite_rec Q ζ i
    simp only [zero_add, pow_zero, sub_self, zero_mul, one_mul, zero_tsub] at r ⊢
    rw [show 0 + 1 + i = i + 1 by ring]
    linear_combination (bInv (Q; Q)_i * t ^ i) * r
  · have r := qHermite_rec Q ζ (k + 1 + i)
    rw [show k + 1 + i - 1 = k + i by omega] at r
    rw [show k + 1 + 1 + i = k + 1 + i + 1 by ring, show k + 1 - 1 + i = k + i by omega,
      show k + 1 + i - 1 = k + i by omega]
    linear_combination (bInv (Q; Q)_i * t ^ i) * r

private noncomputable def Bh (Q t : B⟦X⟧) (ζ : (B⟦X⟧)ˣ) (n : ℕ) : B⟦X⟧ :=
  ∑ k ∈ range (n + 1), qChoose Q n k * (-1) ^ k * Q ^ k.choose 2 * t ^ k * qHermite Q ζ (n - k)

omit [CommRing B] in
private lemma choose_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private lemma cA (n j : ℕ) (hj : j ≤ n) :
    qChoose Q n (j + 1) * ((-1) ^ (j + 1) * Q ^ (j + 1).choose 2) =
      qChoose Q (n + 1) (j + 1) * ((-1) ^ (j + 1) * Q ^ (j + 1).choose 2) +
        Q ^ n * (qChoose Q n j * ((-1) ^ j * Q ^ j.choose 2)) := by
  have h2 : qChoose Q (n + 1) (j + 1) = Q ^ (n - j) * qChoose Q n j + qChoose Q n (j + 1) :=
    qChoose_succ_succ'
  have hp : Q ^ n = Q ^ (n - j) * Q ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [h2, hp, choose_succ, pow_succ, pow_add]
  ring

private lemma cB (n k : ℕ) :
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

private lemma Bh_rec (t : B⟦X⟧) (n : ℕ) :
    ((ζ : B⟦X⟧) + ↑ζ⁻¹) * Bh Q t ζ n = Bh Q t ζ (n + 1) +
      Q ^ n * t * Bh Q t ζ n + (1 - Q ^ n) * Bh Q t ζ (n - 1) := by
  set c : ℕ → ℕ → B⟦X⟧ := fun n k ↦ qChoose Q n k * ((-1) ^ k * Q ^ k.choose 2) with hc
  have hL : ((ζ : B⟦X⟧) + ↑ζ⁻¹) * Bh Q t ζ n = ∑ k ∈ range (n + 2),
      (c n k * t ^ k * qHermite Q ζ (n + 1 - k) +
        c n k * (1 - Q ^ (n - k)) * t ^ k * qHermite Q ζ (n - k - 1)) := by
    rw [Bh, mul_sum, sum_range_succ _ (n + 1)]
    simp only [hc, qChoose_eq_zero_of_lt (lt_add_one n), zero_mul, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    have r := qHermite_rec Q ζ (n - k)
    rw [show n - k + 1 = n + 1 - k by omega] at r
    linear_combination (qChoose Q n k * (-1) ^ k * Q ^ k.choose 2 * t ^ k) * r
  have h1 : Bh Q t ζ (n + 1) = ∑ k ∈ range (n + 2), c (n + 1) k * t ^ k *
      qHermite Q ζ (n + 1 - k) := by
    rw [Bh]; exact sum_congr rfl fun k _ ↦ by simp only [hc]; ring
  have h2 : Q ^ n * t * Bh Q t ζ n = ∑ k ∈ range (n + 2),
      (if k = 0 then 0 else Q ^ n * c n (k - 1) * t ^ k * qHermite Q ζ (n + 1 - k)) := by
    rw [sum_range_succ', Bh, mul_sum]
    simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_one_ne_zero,
      Nat.add_sub_add_right]
    exact sum_congr rfl fun k _ ↦ by simp only [hc]; ring
  have h3 : (1 - Q ^ n) * Bh Q t ζ (n - 1) = ∑ k ∈ range (n + 2),
      (1 - Q ^ n) * c (n - 1) k * t ^ k * qHermite Q ζ (n - 1 - k) := by
    rcases n with _ | m
    · simp
    · rw [Bh, mul_sum, Nat.add_sub_cancel, show m + 1 + 2 = m + 1 + 1 + 1 by ring,
        sum_range_succ _ (m + 1 + 1), sum_range_succ _ (m + 1)]
      simp only [hc, qChoose_eq_zero_of_lt (show m < m + 1 by omega),
        qChoose_eq_zero_of_lt (show m < m + 1 + 1 by omega), zero_mul, mul_zero, add_zero]
      exact sum_congr rfl fun k _ ↦ by ring
  rw [hL, h1, h2, h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have eB := cB (Q := Q) n k
  rw [show n - k - 1 = n - 1 - k by omega]
  rcases k with _ | j
  · simp only [hc, qChoose_zero, ↓reduceIte, pow_zero, mul_one, one_mul,
      Nat.sub_zero, add_zero, Nat.choose] at eB ⊢
  · have eA := cA (Q := Q) n j (by omega)
    simp only [hc, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linear_combination (t ^ (j + 1) * qHermite Q ζ (n + 1 - (j + 1))) * eA +
      ((-1) ^ (j + 1) * Q ^ (j + 1).choose 2 * t ^ (j + 1) * qHermite Q ζ (n - 1 - (j + 1))) * eB

private lemma Bh_zero (t : B⟦X⟧) : Bh Q t ζ 0 = 1 := by
  simp [Bh]

private lemma Ah_eq (hQ : constantCoeff Q = 0) {t : B⟦X⟧} (ht : constantCoeff t = 0) (n : ℕ) :
    Ah Q t ζ n = Ah Q t ζ 0 * Bh Q t ζ n := by
  suffices h : ∀ n, Ah Q t ζ n = Ah Q t ζ 0 * Bh Q t ζ n ∧
      Ah Q t ζ (n + 1) = Ah Q t ζ 0 * Bh Q t ζ (n + 1) from (h n).1
  intro n
  induction n with
  | zero =>
    refine ⟨by rw [Bh_zero, mul_one], ?_⟩
    have ra := Ah_rec ζ hQ ht 0
    have rb := Bh_rec ζ (Q := Q) t 0
    simp only [pow_zero, sub_self, zero_mul, add_zero, one_mul, Bh_zero] at ra rb
    linear_combination -ra + Ah Q t ζ 0 * rb
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have ra := Ah_rec ζ hQ ht (n + 1)
    have rb := Bh_rec ζ (Q := Q) t (n + 1)
    simp only [Nat.add_sub_cancel] at ra rb
    linear_combination -ra + Ah Q t ζ 0 * rb +
      ((ζ : B⟦X⟧) + ↑ζ⁻¹ - Q ^ (n + 1) * t) * ih.2 - (1 - Q ^ (n + 1)) * ih.1

/-! ## The q-Mehler formula -/

/-- **The q-Mehler formula**: with `h_κ(t, u) = Σ_i [κ; i]_Q tⁱ u^{κ−i}` (`rogersSzegoHom`),
`Σ_κ H_κ(z) h_κ(t, u)/(Q; Q)_κ = (tu; Q)_∞/((tz; Q)_∞ (t/z; Q)_∞ (uz; Q)_∞ (u/z; Q)_∞)`
in `B⟦X⟧`, for `Q`, `t`, `u` without constant term and a unit `z = ζ` (Gasper–Rahman, Ex. 1.29). -/
theorem qMehler (hQ : constantCoeff Q = 0) {t u : B⟦X⟧} (ht : constantCoeff t = 0)
    (hu : constantCoeff u = 0) :
    HasSum (fun κ ↦ qHermite Q ζ κ * rogersSzegoHom Q t u κ * bInv (Q; Q)_κ)
      ((t * u; Q)_∞ * bInv (t * ζ; Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞ * bInv (u * ζ; Q)_∞ *
        bInv (u * ↑ζ⁻¹; Q)_∞) := by
  set Et := bInv (t * ζ; Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞ with hEt
  set Eu := bInv (u * ζ; Q)_∞ * bInv (u * ↑ζ⁻¹; Q)_∞ with hEu
  have hA0 : Ah Q t ζ 0 = Et :=
    (hasSum_Ah ζ ht 0).unique (by simpa using hasSum_qHermite_genFun ζ hQ ht)
  obtain ⟨t', ht'⟩ := X_dvd_iff.mpr ht
  obtain ⟨u', hu'⟩ := X_dvd_iff.mpr hu
  set g : ℕ × ℕ → B⟦X⟧ := fun p ↦ u ^ p.1 * bInv (Q; Q)_p.1 *
    (bInv (Q; Q)_p.2 * t ^ p.2 * qHermite Q ζ (p.1 + p.2)) with hg
  have hgs : Summable g := by
    have : Summable (fun p : ℕ × ℕ ↦ (u' ^ p.1 * bInv (Q; Q)_p.1 *
        (bInv (Q; Q)_p.2 * t' ^ p.2 * qHermite Q ζ (p.1 + p.2))) * X ^ (p.1 + p.2)) :=
      PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop tendsto_add_cofinite
        (by simp)
    convert this using 1
    funext p
    simp only [hg]
    rw [ht', hu']
    ring
  have hS := hgs.hasSum
  have hfib : HasSum (fun n ↦ u ^ n * bInv (Q; Q)_n * Ah Q t ζ n) (∑' p, g p) :=
    hS.prod_fiberwise fun n ↦ (hasSum_Ah ζ ht n).mul_left (u ^ n * bInv (Q; Q)_n)
  have hcauchy : HasSum (fun n ↦ u ^ n * bInv (Q; Q)_n * Bh Q t ζ n)
      ((t * u; Q)_∞ * Eu) := by
    have h1 := hasSum_qPochhammerInf (q := Q) (t * u) (by simp [hQ])
    have h2 := hasSum_qHermite_genFun ζ hQ hu
    have h := hasSum_sum_antidiagonal (h1.mul_of_nonarchimedean h2)
    convert h using 1
    funext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Bh, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := by simp at hk; omega
    have ep := PP hQ k (n - k)
    rw [Nat.add_sub_cancel' hk'] at ep
    have eu : u ^ n = u ^ k * u ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    simp only [qPochhammerInfInner]
    rw [eu, neg_pow (t * u), mul_pow t u]
    linear_combination (-(u ^ k * u ^ (n - k) * ((-1) ^ k * Q ^ k.choose 2 * t ^ k *
      qHermite Q ζ (n - k)))) * ep
  have hval : ∑' p, g p = Et * ((t * u; Q)_∞ * Eu) := by
    refine hfib.unique ?_
    convert hcauchy.mul_left Et using 1
    funext n
    rw [Ah_eq ζ hQ ht, hA0]
    ring
  have hanti := hasSum_sum_antidiagonal hS
  rw [hval] at hanti
  convert hanti using 1
  · funext κ
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      rogersSzegoHom, mul_sum, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ κ := by simp at hk; omega
    have ep := PP hQ k (κ - k)
    rw [Nat.add_sub_cancel' hk'] at ep
    simp only [hg, Prod.swap_prod_mk, Nat.sub_add_cancel hk']
    linear_combination (-(u ^ (κ - k) * t ^ k * qHermite Q ζ κ)) * ep
  · rw [hEt, hEu]
    ring

end QSeries.Identities
