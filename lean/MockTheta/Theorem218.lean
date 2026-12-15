module

public import MockTheta.Theorem217
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.Basic
import RogersRamanujan.NumberTheory.QTheory.Bailey
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.Algebra.DualNumber
import RogersRamanujan.Algebra.Group.Units.Hom
import RogersRamanujan.Algebra.BigOperators.Intervals

/-!
# Theorem 218 of v208: three series of ℚ(√5) from the Bailey pairs of the seventh order functions
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.V208

open MockTheta.V207

/-! ## The inversion of Bailey pairs relative to `a` -/

section Inversion

variable {R : Type*} [CommRing R] {x : R} (a : R)

/-- The coefficient `(−1)^{n−j}x^{C(n−j,2)}(ax)_{n+j−1}/(x)_{n−j}` of the inversion. -/
noncomputable def cAa (n j : ℕ) : R := sg x (n - j) * (a * x; x)_(n + j - 1) * bInv (x; x)_(n - j)

/-- The inverse of the Bailey matrix relative to `a`: `α₀ = β₀` and
`α_n = (1 − ax^{2n})Σ_{j≤n} (−1)^{n−j}x^{C(n−j,2)}(ax)_{n+j−1}β_j/(x)_{n−j}`. -/
noncomputable def invAa (β : ℕ → R) (n : ℕ) : R :=
  if n = 0 then β 0 else (1 - a * x ^ (2 * n)) * ∑ j ∈ range (n + 1), cAa (x := x) a n j * β j

/-- The Bailey matrix relative to `a`: `β_n = Σ_{r≤n} α_r/((x)_{n−r}(ax)_{n+r})`. -/
noncomputable def bailBa (α : ℕ → R) (n : ℕ) : R :=
  ∑ r ∈ range (n + 1), α r * bInv (x; x)_(n - r) * bInv (a * x; x)_(n + r)

variable {a}

lemma orthA (hx : ∀ k, IsUnit (x; x)_k) (ha : ∀ k, IsUnit (a * x; x)_k) (r m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m + 1), cAa (x := x) a (r + m) (r + k) * bInv (x; x)_k *
      bInv (a * x; x)_(r + k + r) = 0 := by
  refine (hx m).mul_left_cancel ?_
  rw [mul_zero, mul_sum, ← sum_orth x m hm (a * x ^ (2 * r + 1))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have q1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x) (show k ≤ m by omega)
  have q2 := qPochhammer_add' (a := a * x) (q := x) (r + k + r) (m - 1)
  rw [show r + k + r + (m - 1) = r + m + (r + k) - 1 by omega,
    show a * x * x ^ (r + k + r) = a * x ^ (2 * r + 1) * x ^ k by ring] at q2
  rw [cAa, show r + m - (r + k) = m - k by omega, q2]
  have u1 := (hx k).mul_bInv_cancel
  have u2 := (hx (m - k)).mul_bInv_cancel
  have u3 := (ha (r + k + r)).mul_bInv_cancel
  rw [← q1]
  linear_combination (sg x (m - k) * (a * x ^ (2 * r + 1) * x ^ k; x)_(m - 1) * qChoose x m k) *
    ((x; x)_(m - k) * bInv (x; x)_(m - k) * ((x; x)_k * bInv (x; x)_k) * u3 +
      (x; x)_(m - k) * bInv (x; x)_(m - k) * u1 + u2)

lemma diagA (ha : ∀ k, IsUnit (a * x; x)_k) (n : ℕ) (hn : 1 ≤ n) :
    (1 - a * x ^ (2 * n)) * (cAa (x := x) a n n * bInv (x; x)_0 * bInv (a * x; x)_(n + n)) = 1 := by
  have e : (a * x; x)_(n + n) = (a * x; x)_(n + n - 1) * (1 - a * x ^ (2 * n)) := by
    conv_lhs => rw [show n + n = (n + n - 1) + 1 by omega, qPochhammer_succ']
    rw [mul_assoc, ← pow_succ', show n + n - 1 + 1 = 2 * n by omega]
  rw [cAa, Nat.sub_self, qPochhammer_zero, bInv_one, sg, pow_zero, Nat.choose_zero_succ, pow_zero]
  have u := (ha (n + n)).mul_bInv_cancel
  rw [e] at u ⊢
  linear_combination u

lemma invAa_bailBa (hx : ∀ k, IsUnit (x; x)_k) (ha : ∀ k, IsUnit (a * x; x)_k) (α : ℕ → R)
    (n : ℕ) : invAa (x := x) a (bailBa (x := x) a α) n = α n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invAa, bailBa]
  rw [invAa, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hs : ∑ j ∈ range (n + 1), cAa (x := x) a n j * bailBa (x := x) a α j =
      ∑ j ∈ range (n + 1), ∑ r ∈ range (j + 1),
        cAa (x := x) a n j * (α r * bInv (x; x)_(j - r) * bInv (a * x; x)_(j + r)) := by
    simp only [bailBa, mul_sum]
  rw [hs, sum_triangle_reindex n (fun r j ↦ cAa (x := x) a n j * (α r * bInv (x; x)_(j - r) *
    bInv (a * x; x)_(j + r))), mul_sum, sum_range_succ, sum_eq_zero, zero_add]
  · rw [Nat.sub_self, zero_add, sum_range_one, add_zero, Nat.sub_self]
    linear_combination α n * diagA ha n hn
  · intro r hr
    have hr' := mem_range.1 hr
    have o := orthA hx ha r (n - r) (by omega)
    rw [show r + (n - r) = n by omega] at o
    rw [← mul_zero ((1 - a * x ^ (2 * n)) * α r), ← o, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show r + k - r = k by omega]
    ring

lemma invAa_inj_aux (ha : ∀ k, IsUnit (a * x; x)_k) (β β' : ℕ → R)
    (h : ∀ n, invAa (x := x) a β n = invAa (x := x) a β' n) : ∀ n, ∀ j ≤ n, β j = β' j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [invAa] using h 0
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · exact ih j (by omega)
    obtain rfl : j = n + 1 := by omega
    have := h (n + 1)
    rw [invAa, invAa, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), sum_range_succ,
      sum_range_succ (fun j ↦ cAa (x := x) a (n + 1) j * β' j) (n + 1),
      sum_congr rfl fun i hi ↦ by rw [ih i (by have := mem_range.1 hi; omega)]] at this
    have e := diagA ha (n + 1) (by omega)
    have hu : IsUnit ((1 - a * x ^ (2 * (n + 1))) * cAa (x := x) a (n + 1) (n + 1)) :=
      IsUnit.of_mul_eq_one (bInv (x; x)_0 * bInv (a * x; x)_(n + 1 + (n + 1)))
        (by linear_combination e)
    refine hu.mul_left_cancel ?_
    linear_combination this

/-- **The inversion of Bailey pairs relative to `a`** (classical; Andrews):
`α₀ = β₀`, `α_n = (1 − ax^{2n})Σ_{j≤n} (−1)^{n−j}x^{C(n−j,2)}(ax)_{n+j−1}β_j/(x)_{n−j}` gives a
Bailey pair relative to `a`. -/
theorem isBaileyPair_invAa (hx : ∀ k, IsUnit (x; x)_k) (ha : ∀ k, IsUnit (a * x; x)_k)
    (β : ℕ → R) : Bailey.IsBaileyPair a x (invAa (x := x) a β) β := by
  intro n
  have h := invAa_inj_aux ha (bailBa (x := x) a (invAa (x := x) a β)) β
    (fun n ↦ invAa_bailBa hx ha (invAa (x := x) a β) n) n n le_rfl
  rw [← h, bailBa]

end Inversion

/-! ## Lemma P234 -/

section P234

variable {R : Type*} [CommRing R] (x : R)

/-- `β_n = (x)_{n−1}/(x)_{2n−1}`, `β₀ = 0`: the pair of `ℱ₁`. -/
noncomputable def βF1 (n : ℕ) : R := if n = 0 then 0 else (x; x)_(n - 1) * bInv (x; x)_(2 * n - 1)

/-- `α_n = (1 − x^{2n})U_n` (`α₀ = 0`): the pair of `ℱ₁`. -/
noncomputable def αF1 (n : ℕ) : R := (1 - x ^ (2 * n)) * U x n

/-- `β_n = (x)_n/(x)_{2n+1}`: the pair of `ℱ₂`. -/
noncomputable def βF2 (n : ℕ) : R := (x; x)_n * bInv (x; x)_(2 * n + 1)

/-- `α_n = (U_{n+1} − x^{2n}U_n)/(1 − x)`: the pair of `ℱ₂`. -/
noncomputable def αF2 (n : ℕ) : R := bInv (1 - x) * (U x (n + 1) - x ^ (2 * n) * U x n)

variable {x}

/-- `(x)_{N}/((x)_K(x)_{N−K}) = [N; K]`. -/
lemma qChoose_eq_mul_bInv (hx : ∀ k, IsUnit (x; x)_k) {N K : ℕ} (h : K ≤ N) :
    (x; x)_N * bInv (x; x)_(N - K) * bInv (x; x)_K = qChoose x N K := by
  have q1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x) h
  have u1 := (hx K).mul_bInv_cancel
  have u2 := (hx (N - K)).mul_bInv_cancel
  rw [← q1]
  linear_combination qChoose x N K * ((x; x)_K * bInv (x; x)_K * u2 + u1)

lemma invA_βF1 (hx : ∀ k, IsUnit (x; x)_k) : invA (x := x) (βF1 x) = αF1 x := by
  funext n
  rcases n with _ | m
  · simp [invA, βF1, αF1, U_zero]
  rw [invA, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), αF1]
  congr 1
  rw [sum_range_succ', βF1, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), mul_zero, add_zero, U]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  have k := qChoose_eq_mul_bInv hx (show 2 * j + 1 ≤ m + 1 + j by omega)
  rw [show m + 1 + j - (2 * j + 1) = m - j by omega] at k
  rw [cA, βF1, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    show m + 1 - (j + 1) = m - j by omega, show m + 1 + (j + 1) - 1 = m + 1 + j by omega,
    show j + 1 - 1 = j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    show m + 1 - 1 - j = m - j by omega, ← k]
  ring

/-- **Lemma P234 (i)**: `α₀ = 0`, `α_n = (1 − x^{2n})U_n`, `β₀ = 0`, `β_n = (x)_{n−1}/(x)_{2n−1}`
is a Bailey pair relative to `1` (the pair of `ℱ₁`). -/
theorem lemmaP234_i (hx : ∀ k, IsUnit (x; x)_k) : Bailey.IsBaileyPair 1 x (αF1 x) (βF1 x) := by
  rw [← invA_βF1 hx]
  exact isBaileyPair_invA hx _

lemma isUnit_xx (hx : ∀ k, IsUnit (x; x)_k) (k : ℕ) : IsUnit (x * x; x)_k := by
  have h := hx (k + 1)
  rw [qPochhammer_succ] at h
  exact isUnit_of_mul_isUnit_right h

/-- `(1 − x^{2n+1})(x)_{n+j}/((x)_{n−j}(x)_{2j+1}) =
[n + j + 1; 2j + 1] + x^{n+j+1}[n + j; 2j + 1]`. -/
lemma key3 (hx : ∀ k, IsUnit (x; x)_k) (n j : ℕ) (hj : j ≤ n) :
    (1 - x ^ (2 * n + 1)) * (x; x)_(n + j) * bInv (x; x)_(n - j) * bInv (x; x)_(2 * j + 1) =
      qChoose x (n + j + 1) (2 * j + 1) + x ^ (n + j + 1) * qChoose x (n + j) (2 * j + 1) := by
  refine ((hx (n - j)).mul (hx (2 * j + 1))).mul_left_injective ?_
  dsimp only
  have u1 := (hx (n - j)).mul_bInv_cancel
  have u2 := (hx (2 * j + 1)).mul_bInv_cancel
  have q1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x) (show 2 * j + 1 ≤ n + j + 1 by omega)
  rw [show n + j + 1 - (2 * j + 1) = n - j by omega] at q1
  have e1 : (x; x)_(n + j + 1) = (x; x)_(n + j) * (1 - x ^ (n + j + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  have e2 : qChoose x (n + j) (2 * j + 1) * ((x; x)_(n - j) * (x; x)_(2 * j + 1)) =
      (x; x)_(n + j) * (1 - x ^ (n - j)) := by
    rcases Nat.lt_or_ge j n with h | h
    · have q2 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x)
        (show 2 * j + 1 ≤ n + j by omega)
      rw [show n + j - (2 * j + 1) = n - j - 1 by omega] at q2
      rw [show n - j = (n - j - 1) + 1 by omega, qPochhammer_succ', ← pow_succ',
        show n - j - 1 + 1 = n - j by omega, ← q2]
      ring
    · obtain rfl : j = n := by omega
      rw [qChoose_eq_zero_of_lt (by omega), Nat.sub_self, pow_zero]; ring
  have e3 : x ^ (2 * n + 1) = x ^ (n + j + 1) * x ^ (n - j) := by rw [← pow_add]; congr 1; omega
  linear_combination (1 - x ^ (2 * n + 1)) * (x; x)_(n + j) *
    ((x; x)_(2 * j + 1) * bInv (x; x)_(2 * j + 1) * u1 + u2) - q1 - e1 -
    x ^ (n + j + 1) * e2 - (x; x)_(n + j) * e3

lemma invAa_βF2 (hx : ∀ k, IsUnit (x; x)_k) : invAa (x := x) x (βF2 x) = αF2 x := by
  have h1 : IsUnit (1 - x) := by
    have := hx 1
    rwa [qPochhammer_succ', qPochhammer_zero, one_mul, pow_zero, mul_one] at this
  funext n
  refine h1.mul_left_cancel ?_
  rw [αF2, ← mul_assoc, h1.mul_bInv_cancel, one_mul]
  rcases n with _ | m
  · rw [invAa, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), βF2, U_one, U_zero]
    simp only [qPochhammer_zero, mul_zero, sub_zero, one_mul, zero_add]
    have := h1.mul_bInv_cancel
    rw [qPochhammer_succ', qPochhammer_zero, one_mul, pow_zero, mul_one]
    exact this
  rw [invAa, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_sum, mul_sum]
  have t : ∀ j ∈ range (m + 1 + 1), (1 - x) * ((1 - x * x ^ (2 * (m + 1))) *
      (cAa (x := x) x (m + 1) j * βF2 x j)) =
      sg x (m + 1 - j) * (x; x)_j * qChoose x (m + 1 + j + 1) (2 * j + 1) +
        sg x (m + 1 - j) * (x; x)_j * x ^ (m + 1 + j + 1) * qChoose x (m + 1 + j) (2 * j + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have k := key3 hx (m + 1) j (by omega)
    have e : (x; x)_(m + 1 + j) = (1 - x) * (x * x; x)_(m + 1 + j - 1) := by
      rw [show m + 1 + j = (m + 1 + j - 1) + 1 by omega, qPochhammer_succ,
        show m + 1 + j - 1 + 1 - 1 = m + 1 + j - 1 by omega]
    rw [cAa, βF2, show x * x ^ (2 * (m + 1)) = x ^ (2 * (m + 1) + 1) by ring,
      show m + 1 + j - 1 = m + 1 + j - 1 from rfl]
    linear_combination sg x (m + 1 - j) * (x; x)_j * k - (1 - x ^ (2 * (m + 1) + 1)) *
      sg x (m + 1 - j) * bInv (x; x)_(m + 1 - j) * (x; x)_j * bInv (x; x)_(2 * j + 1) * e
  rw [sum_congr rfl t, sum_add_distrib, sum_range_succ (fun j ↦ sg x (m + 1 - j) * (x; x)_j *
    x ^ (m + 1 + j + 1) * qChoose x (m + 1 + j) (2 * j + 1)), qChoose_eq_zero_of_lt (by omega),
    mul_zero, add_zero, sub_eq_add_neg]
  congr 1
  · rw [U]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [show m + 1 + 1 - 1 - j = m + 1 - j by omega, show m + 1 + 1 + j = m + 1 + j + 1 by omega]
    ring
  · rw [U, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.1 hj
    rw [show m + 1 - j = (m - j) + 1 by omega, sg_succ, show m + 1 - 1 - j = m - j by omega,
      show x ^ (2 * (m + 1)) = x ^ (m - j) * x ^ (m + 1 + j + 1) by
        rw [← pow_add]; congr 1; omega]
    ring

/-- **Lemma P234 (ii)**: `α_n = (U_{n+1} − x^{2n}U_n)/(1 − x)`, `β_n = (x)_n/(x)_{2n+1}` is a Bailey
pair relative to `x` (the pair of `ℱ₂`). -/
theorem lemmaP234_ii (hx : ∀ k, IsUnit (x; x)_k) : Bailey.IsBaileyPair x x (αF2 x) (βF2 x) := by
  rw [← invAa_βF2 hx]
  exact isBaileyPair_invAa hx (isUnit_xx hx) _

end P234

/-! ## The sum `₁φ₁(A; AB; q, B) = (B)∞/(AB)∞` -/

section Phi11

/-- The finite identity behind `₁φ₁`: `Σ_{i≤N} [N; i](A)_i A^{N−i} = 1`, any commutative ring. -/
lemma sum_qChoose_poch_pow {R : Type*} [CommRing R] (q A : R) (N : ℕ) :
    ∑ i ∈ range (N + 1), qChoose q N i * (A; q)_i * A ^ (N - i) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    set K := ∑ i ∈ range (N + 1), q ^ i * qChoose q N i * (A; q)_i * A ^ (N - i) with hK
    have h1 : ∑ j ∈ range (N + 1), qChoose q N j * (A; q)_(j + 1) * A ^ (N - j) = 1 - A * K := by
      rw [← ih, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [qPochhammer_succ']
      ring
    have h2 : ∑ j ∈ range (N + 1), q ^ (j + 1) * qChoose q N (j + 1) * (A; q)_(j + 1) *
        A ^ (N - j) + A ^ (N + 1) = A * K := by
      rw [sum_range_succ, qChoose_eq_zero_of_lt (by omega), mul_zero, zero_mul, zero_mul, add_zero,
        hK, sum_range_succ' _ N, mul_add, mul_sum]
      congr 1
      · refine sum_congr rfl fun j hj ↦ ?_
        have := mem_range.1 hj
        rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
        ring
      · simp; ring
    rw [sum_range_succ']
    simp only [qChoose_succ_succ, add_mul, sum_add_distrib, qChoose_zero, qPochhammer_zero,
      Nat.sub_zero, show ∀ j, N + 1 - (j + 1) = N - j from fun j ↦ by omega]
    linear_combination h1 + h2

lemma choose_two_add_mul (i k : ℕ) : (i + k).choose 2 = i.choose 2 + k.choose 2 + i * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (i + k), Nat.choose_one_right, ih,
      Nat.choose_succ_succ' k, Nat.choose_one_right]
    ring

lemma sub_one_le_choose_two (n : ℕ) : n - 1 ≤ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega

open PowerSeries Filter Topology
open scoped PowerSeries.DiscreteTopology

variable {S : Type*} [CommRing S]

lemma tendsto_choose_two_add : Tendsto (fun p : ℕ × ℕ ↦ (p.1 + p.2).choose 2) cofinite atTop :=
  (tendsto_atTop_mono sub_one_le_choose_two (tendsto_sub_atTop_nat 1)).comp
    MockTheta.ZS.tendsto_add_cofinite

/-- **`₁φ₁`** (classical; the case `b → ∞` of the q-Gauss sum), in `S⟦X⟧` with `q = X`, `S` any
commutative ring: `Σ_i (A)_i(−1)ⁱq^{C(i,2)}Bⁱ/((q)_i(AB)_i) = (B)∞/(AB)∞`. Proof: multiply by
`(AB)∞`, expand `(ABqⁱ)∞` by Euler, and collect along `i + k = N` with
`Σ_{i≤N} [N; i](A)_i A^{N−i} = 1`. -/
theorem hasSum_phi11 (A B : S⟦X⟧) (hAB : IsTopologicallyNilpotent (A * B)) :
    HasSum (fun i : ℕ ↦ (A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i * bInv ((X : S⟦X⟧); X)_i *
      bInv (A * B; X)_i) ((B; X)_∞ * bInv (A * B; X)_∞) := by
  have hX : IsTopologicallyNilpotent (X : S⟦X⟧) :=
    PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X
  have hPu : IsUnit (A * B; (X : S⟦X⟧))_∞ := isUnit_qPochhammerInf hAB hX
  have hXu : ∀ k, IsUnit ((X : S⟦X⟧); X)_k := isUnit_qPochhammer hX hX
  have hP : ∀ i, (A * B; (X : S⟦X⟧))_∞ = (A * B; X)_i * (A * B * X ^ i; X)_∞ := fun i ↦
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf i hX
  have hABu : ∀ k, IsUnit (A * B; (X : S⟦X⟧))_k := fun k ↦ by
    have := hPu; rw [hP k] at this; exact isUnit_of_mul_isUnit_left this
  set P := (A * B; (X : S⟦X⟧))_∞
  set c : ℕ × ℕ → S⟦X⟧ := fun p ↦ (A; X)_p.1 * B ^ p.1 * A ^ p.2 * B ^ p.2 * (-1) ^ (p.1 + p.2) *
    bInv ((X : S⟦X⟧); X)_p.1 * bInv ((X : S⟦X⟧); X)_p.2 * X ^ (p.1 + p.2).choose 2 with hc_def
  have hc : Summable c :=
    PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop tendsto_choose_two_add
  -- the rows: Euler's expansion of `(ABqⁱ)∞`
  have hrow : ∀ i, HasSum (fun k ↦ c (i, k)) (P * ((A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i *
      bInv ((X : S⟦X⟧); X)_i * bInv (A * B; X)_i)) := by
    intro i
    have e := (hasSum_qPochhammerInf (A * B * X ^ i) hX).mul_left
      ((A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i * bInv ((X : S⟦X⟧); X)_i)
    have hv : P * ((A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i * bInv ((X : S⟦X⟧); X)_i *
        bInv (A * B; X)_i) = (A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i *
        bInv ((X : S⟦X⟧); X)_i * (A * B * X ^ i; X)_∞ := by
      rw [hP i]
      have u := (hABu i).mul_bInv_cancel
      linear_combination (A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i * bInv ((X : S⟦X⟧); X)_i *
        (A * B * X ^ i; X)_∞ * u
    rw [hv]
    convert e using 1
    funext k
    simp only [hc_def, qPochhammerInfInner]
    rw [choose_two_add_mul, neg_pow (A * B * X ^ i), mul_pow, mul_pow, ← pow_mul, pow_add, pow_add,
      pow_add]
    ring
  have h1 := hc.hasSum.prod_fiberwise hrow
  -- the antidiagonals: `Σ_{i+k=N} c(i, k)` is the `N`-th term of Euler's `(B)∞`
  have hanti : HasSum (fun N ↦ ∑ i ∈ range (N + 1), c (i, N - i)) (∑' p, c p) := by
    have inj : Function.Injective fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; ext <;> omega
    set d : ℕ × ℕ → S⟦X⟧ := fun q ↦ if q.2 ≤ q.1 then c (q.2, q.1 - q.2) else 0
    have hd : HasSum d (∑' p, c p) := by
      refine (inj.hasSum_iff fun q hq ↦ ?_).1 ?_
      · simp only [d]
        rw [ite_eq_right_iff]
        intro h
        exact absurd ⟨(q.2, q.1 - q.2), by ext <;> simp; omega⟩ hq
      · convert hc.hasSum using 1
        funext p
        simp [d]
    refine hd.prod_fiberwise fun N ↦ ?_
    have hz : ∀ i ∉ range (N + 1), d (N, i) = 0 := fun i hi ↦ by
      change (if i ≤ N then c (i, N - i) else 0) = 0
      rw [ite_eq_right_iff]
      intro h
      exact absurd (mem_range.2 (by omega)) hi
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hz using 1
    refine sum_congr rfl fun i hi ↦ ?_
    change c (i, N - i) = if i ≤ N then c (i, N - i) else 0
    exact (ite_eq_left_iff.2 fun h ↦ absurd (by have := mem_range.1 hi; omega) h).symm
  have hterm : ∀ N, ∑ i ∈ range (N + 1), c (i, N - i) =
      qPochhammerInfInner (-B) (X : S⟦X⟧) N := by
    intro N
    have f := sum_qChoose_poch_pow (X : S⟦X⟧) A N
    have hb : ∀ i ∈ range (N + 1), c (i, N - i) = (-B) ^ N * X ^ N.choose 2 *
        bInv ((X : S⟦X⟧); X)_N * (qChoose X N i * (A; X)_i * A ^ (N - i)) := by
      intro i hi
      have hi' := mem_range.1 hi
      have k := qChoose_eq_mul_bInv hXu (show i ≤ N from by omega)
      have u := (hXu N).mul_bInv_cancel
      simp only [hc_def]
      rw [show i + (N - i) = N by omega, ← k]
      have eB : B ^ i * B ^ (N - i) = B ^ N := by rw [← pow_add]; congr 1; omega
      rw [neg_pow]
      linear_combination -((A; X)_i * A ^ (N - i) * (-1) ^ N * X ^ N.choose 2 *
        bInv ((X : S⟦X⟧); X)_(N - i) * bInv ((X : S⟦X⟧); X)_i * B ^ N) * u +
        (A; X)_i * A ^ (N - i) * (-1) ^ N * bInv ((X : S⟦X⟧); X)_i *
        bInv ((X : S⟦X⟧); X)_(N - i) * X ^ N.choose 2 * eB
    rw [sum_congr rfl hb, ← mul_sum, f, mul_one, qPochhammerInfInner]
    ring
  have h2 := (hasSum_qPochhammerInf B hX)
  rw [← funext hterm] at h2
  have hL := hanti.unique h2
  rw [hL] at h1
  have h3 := h1.mul_left (bInv P)
  convert h3 using 1
  · funext i
    rw [← mul_assoc, hPu.bInv_mul_cancel, one_mul]
  · ring

end Phi11

/-! ## Lemma P235 -/

section P235

open PowerSeries Filter Topology MockTheta.V206
open MockTheta.ZS (summable_of_dvd summable_of_dvd' tendsto_add_cofinite)
open scoped PowerSeries.DiscreteTopology

variable {K : Type*} [Field K]

lemma isUnit_pX (k : ℕ) : IsUnit ((X : K⟦X⟧); X)_k := isUnit_qPochhammer tn_X tn_X k

lemma tn_X_mul (c : K⟦X⟧) : IsTopologicallyNilpotent ((X : K⟦X⟧) * c) := tn_of_cc (by simp)

/-- `𝔇 = Σ_{i≥1} xⁱ/(1 − xⁱ)`, written `Σ_{i≥0} x·xⁱ/(1 − x·xⁱ)`. -/
noncomputable def Dser : K⟦X⟧ := ∑' i, X * X ^ i * bInv (1 - X * X ^ i)

lemma hasSum_Dser : HasSum (fun i ↦ (X : K⟦X⟧) * X ^ i * bInv (1 - X * X ^ i)) Dser :=
  (summable_of_dvd fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_left _ _) _).hasSum

/-- `(−1)ⁿx^{n(n+1)/2}/((x)_n(1 − xⁿ))`, `n = m + 1`: the inner sum of Lemma P235 (ii) at
`r = 0`. -/
noncomputable def t0 (m : ℕ) : K⟦X⟧ :=
  (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * bInv ((X : K⟦X⟧); X)_(m + 1) *
    bInv (1 - X ^ (m + 1))

/-- `Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}/((x)_n(1 − xⁿ)) = −𝔇`: `₁φ₁` over `K[ε]` with `A = 1 + ε`,
`B = (1 − ε)x`, in place of the derivative at `ρ = 1`. -/
lemma hasSum_t0 : HasSum (t0 (K := K)) (-Dser) := by
  have hs : Summable (t0 (K := K)) := summable_of_dvd fun m ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
      have := sub_one_le_choose_two (m + 2); omega)) _) _) _
  set L := ∑' m, t0 (K := K) m
  set A : (DualNumber K)⟦X⟧ := 1 + εD with hA
  set B : (DualNumber K)⟦X⟧ := (1 - εD) * X with hB
  have hAB : A * B = X := by
    simp only [hA, hB]; linear_combination (-(X : (DualNumber K)⟦X⟧)) * εD_sq (K := K)
  have hXD : IsTopologicallyNilpotent (X : (DualNumber K)⟦X⟧) :=
    PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X
  have G := hasSum_phi11 A B (by rw [hAB]; exact hXD)
  rw [hAB] at G
  have gm : ∀ m, (A; X)_(m + 1) * (-1) ^ (m + 1) * X ^ (m + 1).choose 2 * B ^ (m + 1) *
      bInv ((X : (DualNumber K)⟦X⟧); X)_(m + 1) * bInv ((X : (DualNumber K)⟦X⟧); X)_(m + 1) =
      -εD * ιD (t0 m) := by
    intro m
    have h1 : (A; (X : (DualNumber K)⟦X⟧))_(m + 1) = -εD * (A * X; X)_m := by
      rw [qPochhammer_succ, hA]; ring
    suffices key : εD * ((A * X; X)_m * (-1) ^ (m + 1) * X ^ (m + 1).choose 2 * B ^ (m + 1) *
        bInv ((X : (DualNumber K)⟦X⟧); X)_(m + 1) * bInv ((X : (DualNumber K)⟦X⟧); X)_(m + 1)) =
        εD * ιD (t0 m) by
      rw [h1]; linear_combination -key
    rw [εD_mul]
    congr 2
    have hu := isUnit_pX (K := K) (m + 1)
    have e1 : ((X : K⟦X⟧); X)_(m + 1) = ((X : K⟦X⟧); X)_m * (1 - X ^ (m + 1)) := by
      rw [qPochhammer_succ', ← pow_succ']
    have u0 := isUnit_pX (K := K) m
    have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (m + 1)) := isUnit_of_cc (by simp)
    have eb : bInv ((X : K⟦X⟧); X)_(m + 1) = bInv ((X : K⟦X⟧); X)_m * bInv (1 - X ^ (m + 1)) := by
      rw [e1, u0.bInv_mul u1]
    simp only [map_mul, map_bInv', map_qPochhammer, map_pow, map_neg, map_one, map_add, φD_εD,
      hA, hB, map_sub, PowerSeries.map_X, add_zero, sub_zero, one_mul, t0]
    rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right, pow_add]
    nth_rw 1 [eb]
    linear_combination ((-1) ^ (m + 1) * X ^ (m + 1).choose 2 * X ^ (m + 1) *
      bInv ((X : K⟦X⟧); X)_(m + 1) * bInv (1 - X ^ (m + 1))) * u0.mul_bInv_cancel
  have hg : HasSum (fun i ↦ (A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i *
      bInv ((X : (DualNumber K)⟦X⟧); X)_i * bInv ((X : (DualNumber K)⟦X⟧); X)_i)
      (1 + -εD * ιD L) := by
    have h0 : (A; X)_0 * (-1) ^ 0 * X ^ Nat.choose 0 2 * B ^ 0 *
        bInv ((X : (DualNumber K)⟦X⟧); X)_0 * bInv ((X : (DualNumber K)⟦X⟧); X)_0 = 1 := by
      simp
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, add_sub_cancel_left]
    simp_rw [gm]
    exact (hs.hasSum.map ιD (continuous_psmap (algebraMap K (DualNumber K)))).mul_left (-εD)
  have P := pochInf_ρ (K := K) X X tn_X (by simp) (fun _ ↦ isUnit_of_cc (by simp)) Dser
    hasSum_Dser
  simp only [PowerSeries.map_X] at P
  have E4 : ((X : (DualNumber K)⟦X⟧); X)_∞ = ιD ((X : K⟦X⟧); X)_∞ := by
    have := (map_qPochhammerInf ιD (continuous_psmap (algebraMap K (DualNumber K)))
      (X : K⟦X⟧) tn_X)
    simpa using this.symm
  have hV : IsUnit (ιD ((X : K⟦X⟧); X)_∞) := (isUnit_qPochhammerInf tn_X tn_X).map ιD
  have hu : 1 + -εD * ιD L = (B; X)_∞ * bInv ((X : (DualNumber K)⟦X⟧); X)_∞ := by
    rw [← hg.tsum_eq, G.tsum_eq]
  rw [show B = (1 - εD) * X from rfl, P, E4] at hu
  have key : εD * ιD (L + Dser) = 0 := by
    rw [map_add]
    linear_combination -hu - (1 + εD * ιD Dser) * hV.mul_bInv_cancel
  have k2 := eq_zero_of_εD_mul key
  change HasSum t0 (-Dser)
  rw [show (-Dser : K⟦X⟧) = L by linear_combination -k2]
  exact hs.hasSum

lemma isUnit_pXc (c : K⟦X⟧) (k : ℕ) : IsUnit ((X : K⟦X⟧) * c; X)_k :=
  isUnit_qPochhammer (tn_X_mul c) tn_X k

/-- The double family of Lemma P235 (i): `(−1)ⁿx^{n(n+1)/2}(x)_n·α_r/((x)_{n−r}(x²)_{n+r})`. -/
noncomputable def GP1 (α : ℕ → K⟦X⟧) (q : ℕ × ℕ) : K⟦X⟧ :=
  if q.2 ≤ q.1 then (-1) ^ q.1 * X ^ ((q.1 + 1).choose 2) * ((X : K⟦X⟧); X)_q.1 *
    (α q.2 * bInv ((X : K⟦X⟧); X)_(q.1 - q.2) * bInv ((X : K⟦X⟧) * X; X)_(q.1 + q.2)) else 0

lemma summable_G1 (α : ℕ → K⟦X⟧) : Summable (GP1 α) := by
  refine summable_of_dvd' (n := fun q ↦ (q.1 + q.2) / 2) ?_ fun q ↦ ?_
  · refine tendsto_atTop.2 fun b ↦ ?_
    exact ((tendsto_atTop.1 tendsto_add_cofinite) (2 * b)).mono fun q hq ↦ by omega
  · rw [GP1]
    split_ifs with h
    · have := sub_one_le_choose_two (q.1 + 1)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (by omega)) _) _) _
    · exact dvd_zero _

/-- The `r`-th column of Lemma P235 (i): `Σ_{n≥r} (−1)ⁿx^{n(n+1)/2}(x)_n/((x)_{n−r}(x²)_{n+r}) =
(1 − x)(−1)^r x^{r(r+1)/2}`, by `₁φ₁` with `A = B = x^{r+1}`. -/
lemma hasSum_G1_col (α : ℕ → K⟦X⟧) (r : ℕ) :
    HasSum (fun n ↦ GP1 α (n, r)) (α r * ((1 - X) * ((-1) ^ r * X ^ ((r + 1).choose 2)))) := by
  set A : K⟦X⟧ := X * X ^ r with hA
  have hAA : IsTopologicallyNilpotent (A * A) := tn_of_cc (by simp [A])
  have G := hasSum_phi11 A A hAA
  have hAB : A * A = X * X * X ^ (r + r) := by simp only [A]; ring
  have u2 : IsUnit ((X : K⟦X⟧) * X; X)_(r + r) := isUnit_pXc X _
  have u3 : ∀ i, IsUnit (A * A; (X : K⟦X⟧))_i := fun i ↦ isUnit_qPochhammer hAA tn_X i
  set C : K⟦X⟧ := α r * ((-1) ^ r * X ^ ((r + 1).choose 2) * ((X : K⟦X⟧); X)_r *
    bInv ((X : K⟦X⟧) * X; X)_(r + r))
  have term : ∀ i, GP1 α (i + r, r) = C * ((A; X)_i * (-1) ^ i * X ^ i.choose 2 * A ^ i *
      bInv ((X : K⟦X⟧); X)_i * bInv (A * A; X)_i) := by
    intro i
    have a1 := qPochhammer_add' (a := (X : K⟦X⟧)) (q := X) r i
    have a3 := qPochhammer_add' (a := (X : K⟦X⟧) * X) (q := X) (r + r) i
    rw [← hAB] at a3
    rw [GP1, ite_eq_left_iff.2 (fun h ↦ absurd (by omega) h), show i + r - r = i by omega,
      show i + r + r = r + r + i by omega, show i + r = r + i by omega, a1, a3,
      (u2).bInv_mul (u3 i), show r + i + 1 = (r + 1) + i by omega, choose_two_add_mul,
      pow_add, pow_add, show A ^ i = X ^ ((r + 1) * i) by rw [hA, ← pow_succ', ← pow_mul]]
    simp only [C]
    ring
  have h1 : HasSum (fun i ↦ GP1 α (i + r, r)) (C * ((A; X)_∞ * bInv (A * A; X)_∞)) := by
    simp_rw [term]; exact G.mul_left C
  rw [← hasSum_nat_add_iff' r, Finset.sum_eq_zero (fun i hi ↦ by
    rw [GP1, ite_eq_right_iff.2 (fun h ↦ absurd h (by have := Finset.mem_range.1 hi; omega))]),
    sub_zero]
  convert h1 using 1
  have F1 : ((X : K⟦X⟧); X)_∞ = ((X : K⟦X⟧); X)_r * (A; X)_∞ :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf r tn_X
  have F2 : ((X : K⟦X⟧) * X; X)_∞ = ((X : K⟦X⟧) * X; X)_(r + r) * (A * A; X)_∞ := by
    rw [hAB]; exact qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (r + r) tn_X
  have F3 : ((X : K⟦X⟧); X)_∞ = (1 - X) * ((X : K⟦X⟧) * X; X)_∞ :=
    qPochhammerInf_eq_one_sub_mul_qPochhammerInf tn_X
  have uZ : IsUnit (A * A; (X : K⟦X⟧))_∞ := isUnit_qPochhammerInf hAA tn_X
  have uW : IsUnit ((X : K⟦X⟧) * X; X)_∞ := isUnit_qPochhammerInf (tn_X_mul X) tn_X
  have e : ((X : K⟦X⟧); X)_r * (A; X)_∞ * (bInv ((X : K⟦X⟧) * X; X)_(r + r) *
      bInv (A * A; X)_∞) = 1 - X := by
    rw [← F1, ← u2.bInv_mul uZ, ← F2, F3, mul_assoc, uW.mul_bInv_cancel, mul_one]
  simp only [C]
  linear_combination (-(α r * ((-1) ^ r * X ^ ((r + 1).choose 2)))) * e

/-- The double family of Lemma P235 (ii), `n = m + 1`:
`(−1)ⁿx^{n(n+1)/2}(x)_{n−1}·α_r/((x)_{n−r}(x)_{n+r})`. -/
noncomputable def GP2 (α : ℕ → K⟦X⟧) (q : ℕ × ℕ) : K⟦X⟧ :=
  if q.2 ≤ q.1 + 1 then (-1) ^ (q.1 + 1) * X ^ ((q.1 + 2).choose 2) * ((X : K⟦X⟧); X)_q.1 *
    (α q.2 * bInv ((X : K⟦X⟧); X)_(q.1 + 1 - q.2) * bInv (1 * X; (X : K⟦X⟧))_(q.1 + 1 + q.2))
  else 0

lemma summable_G2 (α : ℕ → K⟦X⟧) : Summable (GP2 α) := by
  refine summable_of_dvd' (n := fun q ↦ (q.1 + q.2) / 2) ?_ fun q ↦ ?_
  · refine tendsto_atTop.2 fun b ↦ ?_
    exact ((tendsto_atTop.1 tendsto_add_cofinite) (2 * b)).mono fun q hq ↦ by omega
  · rw [GP2]
    split_ifs with h
    · have := sub_one_le_choose_two (q.1 + 2)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow _ (by omega)) _) _) _
    · exact dvd_zero _

lemma hasSum_G2_zero (α : ℕ → K⟦X⟧) : HasSum (fun m ↦ GP2 α (m, 0)) (α 0 * -Dser) := by
  convert (hasSum_t0 (K := K)).mul_left (α 0) using 1
  funext m
  have e1 : ((X : K⟦X⟧); X)_(m + 1) = ((X : K⟦X⟧); X)_m * (1 - X ^ (m + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  have u0 := isUnit_pX (K := K) m
  have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (m + 1)) := isUnit_of_cc (by simp)
  have eb : bInv ((X : K⟦X⟧); X)_(m + 1) = bInv ((X : K⟦X⟧); X)_m * bInv (1 - X ^ (m + 1)) := by
    rw [e1, u0.bInv_mul u1]
  rw [GP2, ite_eq_left_iff.2 (fun h ↦ absurd (by omega) h), t0]
  simp only [Nat.sub_zero, add_zero, one_mul]
  nth_rw 2 [eb]
  linear_combination (α 0 * (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) *
    bInv ((X : K⟦X⟧); X)_(m + 1) * bInv (1 - X ^ (m + 1))) * u0.mul_bInv_cancel

/-- The `r`-th column of Lemma P235 (ii), `r = s + 1`:
`Σ_{n≥r} (−1)ⁿx^{n(n+1)/2}(x)_{n−1}/((x)_{n−r}(x)_{n+r}) = (−1)^r x^{r(r+1)/2}/(1 − x^r)`, by
`₁φ₁` with `A = x^r`, `B = x^{r+1}`. -/
lemma hasSum_G2_succ (α : ℕ → K⟦X⟧) (s : ℕ) :
    HasSum (fun m ↦ GP2 α (m, s + 1))
      ((-1) ^ (s + 1) * X ^ ((s + 2).choose 2) * α (s + 1) * bInv (1 - X ^ (s + 1))) := by
  set A : K⟦X⟧ := X * X ^ s with hA
  set B : K⟦X⟧ := X * X ^ (s + 1) with hB
  have hAB' : IsTopologicallyNilpotent (A * B) := tn_of_cc (by simp [A, B])
  have G := hasSum_phi11 A B hAB'
  have hAB : A * B = X * X ^ (s + 1 + (s + 1)) := by simp only [A, B]; ring
  have u2 := isUnit_pX (K := K) (s + 1 + (s + 1))
  have u3 : ∀ i, IsUnit (A * B; (X : K⟦X⟧))_i := fun i ↦ isUnit_qPochhammer hAB' tn_X i
  set C : K⟦X⟧ := α (s + 1) * ((-1) ^ (s + 1) * X ^ ((s + 2).choose 2) * ((X : K⟦X⟧); X)_s *
    bInv ((X : K⟦X⟧); X)_(s + 1 + (s + 1)))
  have term : ∀ i, GP2 α (i + s, s + 1) = C * ((A; X)_i * (-1) ^ i * X ^ i.choose 2 * B ^ i *
      bInv ((X : K⟦X⟧); X)_i * bInv (A * B; X)_i) := by
    intro i
    have a1 := qPochhammer_add' (a := (X : K⟦X⟧)) (q := X) s i
    have a3 := qPochhammer_add' (a := (X : K⟦X⟧)) (q := X) (s + 1 + (s + 1)) i
    rw [← hAB] at a3
    rw [GP2, ite_eq_left_iff.2 (fun h ↦ absurd (by omega) h), show i + s + 1 - (s + 1) = i by omega,
      show i + s + 1 + (s + 1) = s + 1 + (s + 1) + i by omega, show i + s = s + i by omega, one_mul,
      a1, a3, u2.bInv_mul (u3 i), show s + i + 2 = (s + 2) + i by omega, choose_two_add_mul,
      pow_add, pow_add, show B ^ i = X ^ ((s + 2) * i) by rw [hB, ← pow_succ', ← pow_mul]]
    simp only [C]
    ring
  have h1 : HasSum (fun i ↦ GP2 α (i + s, s + 1)) (C * ((B; X)_∞ * bInv (A * B; X)_∞)) := by
    simp_rw [term]; exact G.mul_left C
  rw [← hasSum_nat_add_iff' s, Finset.sum_eq_zero (fun i hi ↦ by
    rw [GP2, ite_eq_right_iff.2 (fun h ↦ absurd h (by have := Finset.mem_range.1 hi; omega))]),
    sub_zero]
  convert h1 using 1
  have F1 : ((X : K⟦X⟧); X)_∞ = ((X : K⟦X⟧); X)_(s + 1) * (B; X)_∞ :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (s + 1) tn_X
  have F2 : ((X : K⟦X⟧); X)_∞ = ((X : K⟦X⟧); X)_(s + 1 + (s + 1)) * (A * B; X)_∞ := by
    rw [hAB]; exact qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf _ tn_X
  have F3 : ((X : K⟦X⟧); X)_(s + 1) = ((X : K⟦X⟧); X)_s * (1 - X ^ (s + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  have uZ : IsUnit (A * B; (X : K⟦X⟧))_∞ := isUnit_qPochhammerInf hAB' tn_X
  have uW : IsUnit ((X : K⟦X⟧); X)_∞ := isUnit_qPochhammerInf tn_X tn_X
  have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (s + 1)) := isUnit_of_cc (by simp)
  have e' : ((X : K⟦X⟧); X)_s * (B; X)_∞ * (bInv ((X : K⟦X⟧); X)_(s + 1 + (s + 1)) *
      bInv (A * B; X)_∞) = bInv (1 - X ^ (s + 1)) := by
    rw [← u2.bInv_mul uZ, ← F2]
    linear_combination (-(((X : K⟦X⟧); X)_s * (B; X)_∞ * bInv ((X : K⟦X⟧); X)_∞)) *
      u1.mul_bInv_cancel + bInv (1 - X ^ (s + 1)) * (-((B; X)_∞ * bInv ((X : K⟦X⟧); X)_∞) * F3 -
      bInv ((X : K⟦X⟧); X)_∞ * F1 + uW.mul_bInv_cancel)
  simp only [C]
  linear_combination (-(α (s + 1) * ((-1) ^ (s + 1) * X ^ ((s + 2).choose 2)))) * e'

/-- **Lemma P235 (i)**: if `(α, β)` is a Bailey pair relative to `x`, then
`Σ_n (−1)ⁿx^{n(n+1)/2}(x)_nβ_n = (1 − x)Σ_n (−1)ⁿx^{n(n+1)/2}α_n`. -/
theorem lemmaP235_i (α β : ℕ → K⟦X⟧) (h : Bailey.IsBaileyPair X X α β) :
    HasSum (fun n ↦ (-1) ^ n * X ^ ((n + 1).choose 2) * ((X : K⟦X⟧); X)_n * β n)
      ((1 - X) * ∑' n, (-1) ^ n * X ^ ((n + 1).choose 2) * α n) := by
  have hs := summable_G1 α
  have hA : ∀ n, HasSum (fun r ↦ GP1 α (n, r))
      ((-1) ^ n * X ^ ((n + 1).choose 2) * ((X : K⟦X⟧); X)_n * β n) := fun n ↦ by
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (n + 1))
      (f := fun r ↦ GP1 α (n, r)) (fun r hr ↦ by
        rw [GP1, ite_eq_right_iff.2 (fun h ↦ absurd h (by
          have := Finset.mem_range.not.1 hr; omega))])
    convert this using 1
    rw [h n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [GP1, ite_eq_left_iff.2 (fun h ↦ absurd (by have := Finset.mem_range.1 hr; omega) h)]
  have h1 := hs.hasSum.prod_fiberwise hA
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise
    (fun r ↦ hasSum_G1_col α r)
  have hS : Summable fun n ↦ (-1) ^ n * (X : K⟦X⟧) ^ ((n + 1).choose 2) * α n :=
    summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
      have := sub_one_le_choose_two (n + 1); omega)) _) _
  have h3 := hS.hasSum.mul_left (1 - X)
  have h3' : HasSum (fun r ↦ α r * ((1 - X) * ((-1) ^ r * X ^ ((r + 1).choose 2))))
      ((1 - X) * ∑' n, (-1) ^ n * X ^ ((n + 1).choose 2) * α n) := by
    convert h3 using 1; funext r; ring
  rw [← h2.unique h3']
  exact h1

/-- **Lemma P235 (ii)**: if `(α, β)` is a Bailey pair relative to `1`, then
`Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(x)_{n−1}β_n = −α₀𝔇 + Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}α_n/(1 − xⁿ)`
(`n = m + 1`). -/
theorem lemmaP235_ii (α β : ℕ → K⟦X⟧) (h : Bailey.IsBaileyPair 1 X α β) :
    HasSum (fun m ↦ (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * ((X : K⟦X⟧); X)_m * β (m + 1))
      (-(α 0 * Dser) + ∑' m, (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * α (m + 1) *
        bInv (1 - X ^ (m + 1))) := by
  have hs := summable_G2 α
  have hA : ∀ m, HasSum (fun r ↦ GP2 α (m, r))
      ((-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * ((X : K⟦X⟧); X)_m * β (m + 1)) := fun m ↦ by
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (m + 2))
      (f := fun r ↦ GP2 α (m, r)) (fun r hr ↦ by
        rw [GP2, ite_eq_right_iff.2 (fun h ↦ absurd h (by
          have := Finset.mem_range.not.1 hr; omega))])
    convert this using 1
    rw [h (m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [GP2, ite_eq_left_iff.2 (fun h ↦ absurd (by have := Finset.mem_range.1 hr; omega) h)]
  have h1 := hs.hasSum.prod_fiberwise hA
  have hB : ∀ r, HasSum (fun m ↦ GP2 α (m, r)) (∑' m, GP2 α (m, r)) := fun r ↦ by
    rcases r with _ | s
    · exact (hasSum_G2_zero α).summable.hasSum
    · exact (hasSum_G2_succ α s).summable.hasSum
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise hB
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, (hasSum_G2_zero α).tsum_eq] at h2
  simp_rw [(hasSum_G2_succ α _).tsum_eq] at h2
  rw [h2.tsum_eq]
  convert h1 using 1
  ring

end P235

/-! ## Theorem 218 -/

section T218

open PowerSeries Filter Topology MockTheta.V206
open MockTheta.ZS (summable_of_dvd summable_of_dvd' tendsto_add_cofinite)
open scoped PowerSeries.DiscreteTopology

variable {K : Type*} [Field K]

/-- `E = Σ_{n≥1} x^{n(n+1)}/(1 − xⁿ)` (`n = m + 1`). -/
noncomputable def Eser : K⟦X⟧ := ∑' m, (X : K⟦X⟧) ^ ((m + 1) * (m + 2)) * bInv (1 - X ^ (m + 1))

lemma hasSum_Eser : HasSum (fun m ↦ (X : K⟦X⟧) ^ ((m + 1) * (m + 2)) * bInv (1 - X ^ (m + 1)))
    Eser :=
  (summable_of_dvd fun m ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _).hasSum

/-- `𝔇 = Σ_{n≥1} x^{n²} + 2Σ_{n≥1} x^{n(n+1)}/(1 − xⁿ)`: the pairs `d = e` and `d ≠ e` of
`𝔇 = Σ_{d,e≥1} x^{de}`. -/
lemma hasSum_sq_Dser : HasSum (fun m ↦ (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (Dser - 2 * Eser) := by
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦ X ^ ((p.1 + 1) * (p.2 + 1)) with hF
  have dv : ∀ p : ℕ × ℕ, (X : K⟦X⟧) ^ (p.1 + p.2) ∣ F p := fun p ↦
    pow_dvd_pow _ (by nlinarith)
  have hs : Summable F := summable_of_dvd' tendsto_add_cofinite dv
  have hD : HasSum F Dser := by
    have h1 : HasSum (fun d ↦ (X : K⟦X⟧) * X ^ d * bInv (1 - X * X ^ d)) (∑' p, F p) :=
      hs.hasSum.prod_fiberwise fun d ↦ by
        convert hasSum_geomX (K := K) 1 (d + 1) (by omega) using 1
        · funext e; simp [hF]
        · rw [one_mul, pow_succ']
    rw [hasSum_Dser.unique h1]
    exact hs.hasSum
  set Fd : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.1 = p.2 then F p else 0
  set Flt : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.1 < p.2 then F p else 0
  set Fgt : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.2 < p.1 then F p else 0
  have sd : Summable Fd := summable_ite _ _ dv
  have sl : Summable Flt := summable_ite _ _ dv
  have sg : Summable Fgt := summable_ite _ _ dv
  have hsplit : HasSum F (∑' p, Fd p + ∑' p, Flt p + ∑' p, Fgt p) := by
    convert (sd.hasSum.add sl.hasSum).add sg.hasSum using 1
    funext p
    simp only [Fd, Flt, Fgt]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : HasSum (fun m ↦ (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (∑' p, Fd p) := by
    have inj : Function.Injective fun m : ℕ ↦ (m, m) := fun a b h ↦ by simpa using h
    have hf : ∀ p ∉ Set.range (fun m : ℕ ↦ (m, m)), Fd p = 0 := fun p hp ↦ by
      simp only [Fd]
      rw [ite_eq_right_iff]
      intro h
      exact absurd ⟨p.1, by ext <;> simp [h]⟩ hp
    convert (inj.hasSum_iff hf).2 sd.hasSum using 1
    funext m
    simp [Fd, hF, sq]
  -- the triangle `d < e`, row by row
  have htri : ∀ (G : ℕ × ℕ → K⟦X⟧), Summable G →
      (∀ p : ℕ × ℕ, G p = if p.1 < p.2 then F p else 0) → HasSum G Eser := by
    intro G hG hGe
    have inj : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2 + 1) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    have hf : ∀ p ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2 + 1)), G p = 0 := by
      intro p hp
      rw [hGe, ite_eq_right_iff]
      intro h
      exact absurd ⟨(p.1, p.2 - p.1 - 1), by ext <;> simp; omega⟩ hp
    have h := (inj.hasSum_iff hf).2 hG.hasSum
    have hr := h.prod_fiberwise fun d ↦ by
      convert hasSum_geomX (K := K) (X ^ ((d + 1) * (d + 1))) (d + 1) (by omega) using 1
      funext k
      simp only [Function.comp, hGe, show d < d + k + 1 by omega, ↓reduceIte, hF]
      rw [← pow_add]; congr 1; ring
    have hr' : HasSum (fun m ↦ (X : K⟦X⟧) ^ ((m + 1) * (m + 2)) * bInv (1 - X ^ (m + 1)))
        (∑' p, G p) := by
      convert hr using 1
      funext d
      rw [← pow_add, show (d + 1) * (d + 1) + (d + 1) = (d + 1) * (d + 2) by ring]
    rw [hasSum_Eser.unique hr']
    exact hG.hasSum
  have hlt : HasSum Flt Eser := htri Flt sl fun p ↦ rfl
  have hgt : HasSum Fgt Eser := by
    rw [← (Equiv.prodComm ℕ ℕ).hasSum_iff]
    refine htri _ ((Equiv.prodComm ℕ ℕ).summable_iff.2 sg) fun p ↦ ?_
    simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Fgt, hF]
    split_ifs <;> first | rfl | ring_nf
  have e := hsplit.unique hD
  rw [hlt.tsum_eq, hgt.tsum_eq] at e
  rw [show Dser - 2 * Eser = ∑' p, Fd p by linear_combination -e]
  exact hdiag

/-- The terms `(−1)ⁿx^{n(n+1)/2}(x)_n²/(x)_{2n+1}` of `G₂`. -/
noncomputable def g2T (n : ℕ) : K⟦X⟧ :=
  (-1) ^ n * X ^ ((n + 1).choose 2) * ((X : K⟦X⟧); X)_n * ((X : K⟦X⟧); X)_n *
    bInv ((X : K⟦X⟧); X)_(2 * n + 1)

/-- `G₂(x) = Σ_{n≥0} (−1)ⁿx^{n(n+1)/2}(x)_n²/(x)_{2n+1}`. -/
noncomputable def G2s : K⟦X⟧ := ∑' n, g2T n

/-- The terms `(−1)ⁿx^{n(n+1)/2}(x)_{n−1}²/(x)_{2n−1}` of `G₁`, `n = m + 1`. -/
noncomputable def g1T (m : ℕ) : K⟦X⟧ :=
  (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * ((X : K⟦X⟧); X)_m * ((X : K⟦X⟧); X)_m *
    bInv ((X : K⟦X⟧); X)_(2 * m + 1)

/-- `G₁(x) = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(x)_{n−1}²/(x)_{2n−1}`. -/
noncomputable def G1s : K⟦X⟧ := ∑' m, g1T m

/-- The terms `(−1)ⁿx^{n(n+1)/2}(x)_{n−1}(x)_n/(x)_{2n}` of `G₀`, `n = m + 1`. -/
noncomputable def g0T (m : ℕ) : K⟦X⟧ :=
  (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * ((X : K⟦X⟧); X)_m * ((X : K⟦X⟧); X)_(m + 1) *
    bInv ((X : K⟦X⟧); X)_(2 * (m + 1))

/-- `G₀(x) = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(x)_{n−1}(x)_n/(x)_{2n}`. -/
noncomputable def G0s : K⟦X⟧ := ∑' m, g0T m

lemma dvd_choose_two (n k : ℕ) (h : k + 1 ≤ n) : (X : K⟦X⟧) ^ k ∣ X ^ n.choose 2 :=
  pow_dvd_pow _ (by have := sub_one_le_choose_two n; omega)

lemma one_sub_X_isUnit : IsUnit (1 - (X : K⟦X⟧)) := isUnit_of_cc (by simp)

/-- **Theorem 218 (`G₂`, with `U_n`)**: `G₂ = Σ_{n≥1} (−1)^{n−1}x^{n(n−1)/2}(1 + x^{3n})U_n`,
`n = m + 1`. -/
theorem theorem218_G2 :
    HasSum (fun m ↦ (-1) ^ m * (X : K⟦X⟧) ^ ((m + 1).choose 2) * (1 + X ^ (3 * (m + 1))) *
      U X (m + 1)) G2s := by
  have P := lemmaP235_i (K := K) (αF2 X) (βF2 X) (lemmaP234_ii isUnit_pX)
  have hG : HasSum (g2T (K := K)) ((1 - X) * ∑' n, (-1) ^ n * X ^ ((n + 1).choose 2) *
      αF2 (X : K⟦X⟧) n) := by
    convert P using 1; funext n; simp only [g2T, βF2]; ring
  set a : ℕ → K⟦X⟧ := fun n ↦ (-1) ^ n * X ^ ((n + 1).choose 2) * U X (n + 1)
  set b : ℕ → K⟦X⟧ := fun n ↦ (-1) ^ n * X ^ ((n + 1).choose 2) * X ^ (2 * n) * U X n
  have ha : Summable a := summable_of_dvd fun n ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_choose_two _ _ (by omega)) _) _
  have hb : Summable b := summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_choose_two _ _ (by omega)) _) _) _
  have hT : Summable fun n ↦ (-1) ^ n * (X : K⟦X⟧) ^ ((n + 1).choose 2) * αF2 X n :=
    summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_choose_two _ _ (by omega)) _) _
  have hab : HasSum (fun n ↦ a n - b n) ((1 - X) * ∑' n, (-1) ^ n * X ^ ((n + 1).choose 2) *
      αF2 (X : K⟦X⟧) n) := by
    convert hT.hasSum.mul_left (1 - X) using 1
    funext n
    simp only [a, b, αF2]
    linear_combination (-((-1) ^ n * X ^ ((n + 1).choose 2) * (U X (n + 1) -
      X ^ (2 * n) * U X n))) * (one_sub_X_isUnit (K := K)).mul_bInv_cancel
  have e := hab.unique (ha.hasSum.sub hb.hasSum)
  have hb' : HasSum (fun m ↦ b (m + 1)) (∑' n, b n) := by
    have := (hasSum_nat_add_iff' 1).2 hb.hasSum
    rwa [Finset.sum_range_one, show b 0 = 0 by simp [b, U_zero], sub_zero] at this
  rw [G2s, hG.tsum_eq, e]
  convert ha.hasSum.sub hb' using 1
  funext m
  simp only [a, b]
  rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]
  ring

/-- **Theorem 218 (`G₁`, with `U_n`)**: `G₁ = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(1 + xⁿ)U_n`, `n = m + 1`. -/
theorem theorem218_G1 :
    HasSum (fun m ↦ (-1) ^ (m + 1) * (X : K⟦X⟧) ^ ((m + 2).choose 2) * (1 + X ^ (m + 1)) *
      U X (m + 1)) G1s := by
  have P := lemmaP235_ii (K := K) (αF1 X) (βF1 X) (lemmaP234_i isUnit_pX)
  have hG : HasSum (g1T (K := K)) (∑' m, (-1) ^ (m + 1) * X ^ ((m + 2).choose 2) *
      (1 + X ^ (m + 1)) * U X (m + 1)) := by
    convert P using 1
    · funext m
      simp only [g1T, βF1, ite_eq_right_of_eq_false _ _ (eq_false (show m + 1 ≠ 0 by omega)),
        show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      ring
    · rw [αF1, pow_zero, sub_self, zero_mul, zero_mul, neg_zero, zero_add]
      congr 1
      funext m
      have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (m + 1)) := isUnit_of_cc (by simp)
      rw [αF1]
      linear_combination (-((-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * (1 + X ^ (m + 1)) *
        U X (m + 1))) * u1.mul_bInv_cancel
  rw [G1s, hG.tsum_eq]
  exact (summable_of_dvd fun m ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_choose_two _ _ (by omega)) _) _) _).hasSum

/-- **Theorem 218 (`G₀`, with `U_n`)**: `G₀ = −Σ_{n≥1} x^{n²} + Σ_{n≥1} (−1)ⁿx^{n(n+7)/2+1}U_n`,
stated termwise (`n(n+7)/2 + 1 = C(n+2, 2) + 2n`; the term `n = 0` is `U₀ = 0`). -/
theorem theorem218_G0 :
    HasSum (fun m ↦ -(X : K⟦X⟧) ^ ((m + 1) ^ 2) +
      (-1) ^ m * X ^ ((m + 2).choose 2 + 2 * m) * U X m) G0s := by
  have P := lemmaP235_ii (K := K) (αP X) (βP X) (lemmaP232 isUnit_pX)
  set v : ℕ → K⟦X⟧ := fun m ↦ (-1) ^ m * X ^ ((m + 2).choose 2 + 2 * m) * U X m
  have hv : Summable v := summable_of_dvd fun m ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have hpt : ∀ m, (-1) ^ (m + 1) * (X : K⟦X⟧) ^ ((m + 2).choose 2) * αP X (m + 1) *
      bInv (1 - X ^ (m + 1)) =
      2 * ((X : K⟦X⟧) ^ ((m + 1) * (m + 2)) * bInv (1 - X ^ (m + 1))) + v m := by
    intro m
    have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (m + 1)) := isUnit_of_cc (by simp)
    have e2 : (X : K⟦X⟧) ^ ((m + 1) * (m + 2)) =
        X ^ ((m + 2).choose 2) * X ^ ((m + 2).choose 2) := by
      rw [← pow_add]; congr 1
      have := two_mul_choose m
      nlinarith [this]
    have s2 : ((-1 : K⟦X⟧) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
    simp only [αP, ite_eq_right_of_eq_false _ _ (eq_false (show m + 1 ≠ 0 by omega)),
      show m + 1 - 1 = m by omega, show 2 * (m + 1) - 2 = 2 * m by omega, v]
    rw [e2, pow_add]
    linear_combination (2 * X ^ ((m + 2).choose 2) * X ^ ((m + 2).choose 2) *
      bInv (1 - X ^ (m + 1))) * s2 - ((-1) ^ (m + 1) * X ^ ((m + 2).choose 2) * X ^ (2 * m) *
      U X m) * u1.mul_bInv_cancel
  have ht := (hasSum_Eser (K := K)).mul_left 2 |>.add hv.hasSum
  rw [← funext hpt] at ht
  have e1 : (fun m ↦ (-1) ^ (m + 1) * (X : K⟦X⟧) ^ ((m + 2).choose 2) * ((X : K⟦X⟧); X)_m *
      βP X (m + 1)) = g0T := funext fun m ↦ by simp only [g0T, βP]; ring
  rw [e1, ht.tsum_eq, αP, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), one_mul] at P
  rw [G0s, P.tsum_eq]
  convert (hasSum_sq_Dser (K := K)).neg.add hv.hasSum using 1
  ring

end T218

end MockTheta.V208
