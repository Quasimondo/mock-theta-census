module

public import MockTheta.LemmaP130
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P134 (v150): the folding, for every k

For `P = 2k + 1`, `p = P + 2`, `α = P − 2j` (`0 ≤ j ≤ k`) and `β = P − 2ℓ` (`1 ≤ ℓ ≤ k`):
`2·Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + j) − b_β(n − j − 2))`, `n = a + b + 1`.
The proof is the one of Lemma P130 (`MockTheta/LemmaP130.lean`, the case `k = 1`), with the
residues of `m + 1` mod `P` in place of the residues mod 3.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Two integer helpers -/

lemma emod_of_eq {x M c : ℤ} (q : ℤ) (h : x = c + M * q) (h0 : 0 ≤ c) (h1 : c < M) :
    x % M = c := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

lemma ediv_of_eq {x M c : ℤ} (q : ℤ) (h : x = c + M * q) (h0 : 0 ≤ c) (h1 : c < M) :
    x / M = q := by
  rw [h, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, zero_add]

/-! ## The cone sums and `b_β` -/

/-- Twice the exponent `(pY² − PX² + Pα² − pβ²)/(8pP)` of the cone sums (`p′ = P = 2k + 1`,
`p = 2k + 3`), that is the exponent of `s = Q^{1/2}`: `ν(Pν + β) − n′(pn′ + α)`, with
`X = 2pn′ + α`, `Y = 2Pν + β`. -/
def coneEg (k : ℕ) (α β ν n' : ℤ) : ℤ := ν * ((2 * k + 1) * ν + β) - n' * ((2 * k + 3) * n' + α)

lemma coneEg_eq (k : ℕ) (α β ν n' : ℤ) : 4 * (2 * k + 3) * (2 * k + 1) * coneEg k α β ν n' =
    (2 * k + 3) * (2 * (2 * k + 1) * ν + β) ^ 2 - (2 * k + 1) * (2 * (2 * k + 3) * n' + α) ^ 2 +
      (2 * k + 1) * α ^ 2 - (2 * k + 3) * β ^ 2 := by
  rw [coneEg]; ring

/-- The term `w·(−1)^{ν+n′}·Q^{(pY² − PX² + Pα² − pβ²)/(8pP)}` of `𝒩⁻` at `(ν, n′)` for
`|X| ≤ |Y|`, `0` otherwise; `w = 1` for `|X| < |Y|`, `w = ½` for `|X| = |Y|`. `Q = s²`. -/
noncomputable def coneTg (k : ℕ) (α β : ℤ) (q : ℤ × ℤ) : K⟦X⟧ :=
  if |2 * (2 * k + 3) * q.2 + α| ≤ |2 * (2 * k + 1) * q.1 + β| then
    (if |2 * (2 * k + 3) * q.2 + α| < |2 * (2 * k + 1) * q.1 + β| then 1 else C (2⁻¹ : K)) *
      ((q.1 + q.2).negOnePow : K⟦X⟧) * X ^ (coneEg k α β q.1 q.2).toNat
  else 0

/-- The negative cone sum (`docs/blr-components-theorems-v1.md` §0.2 with `p = 2k + 3`,
`p′ = P = 2k + 1`): `𝒩⁻_{(α,β)} = Σ_{(ν,n′) ∈ ℤ², |X| ≤ |Y|} w·(−1)^{ν+n′}·
Q^{(pY² − PX² + Pα² − pβ²)/(8pP)}`, `X = 2pn′ + α`, `Y = 2Pν + β`, `w = ½` on `|X| = |Y|`. -/
noncomputable def NminusG (k : ℕ) (α β : ℤ) : K⟦X⟧ := ∑' q : ℤ × ℤ, coneTg k α β q

lemma NminusG_one (α β : ℤ) : (NminusG 1 α β : K⟦X⟧) = Nminus α β := by
  rw [NminusG, Nminus]
  congr 1

/-- `b_β(m) = (−1)^{⌊m/P⌋}·Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)}` if `m + 1 ≡ ±ℓ mod P` and `0`
otherwise (v150, v151), `P = 2k + 1`, `β = P − 2ℓ`. The exponent of `s` is written as
`((m + 1)² − ℓ²)/P + ℓ − 1`, which is the same (v151 §3). -/
noncomputable def bβ (k ℓ : ℕ) (m : ℤ) : K⟦X⟧ :=
  if (m + 1) % (2 * k + 1) = ℓ ∨ (m + 1) % (2 * k + 1) = 2 * k + 1 - ℓ then
    ((m / (2 * k + 1)).negOnePow : K⟦X⟧) *
      X ^ (((m + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) + ℓ - 1).toNat
  else 0

/-! ## The points `(X, |Y|)` -/

/-- For `A ≡ ±β mod 2P`, the `ν` with `|2Pν + β| = A`. -/
def νg (k ℓ : ℕ) (A : ℤ) : ℤ :=
  if A % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ then (A - (2 * k + 1 - 2 * ℓ)) / (2 * (2 * k + 1))
  else (-A - (2 * k + 1 - 2 * ℓ)) / (2 * (2 * k + 1))

/-- The term at `(X, A)` (`A = |Y|`) with the flag `t`, times `Q^{j/2}`. -/
noncomputable def Dg (k j ℓ : ℕ) (q : (ℤ × ℤ) × Bool) : K⟦X⟧ :=
  if q.1.1 % (2 * (2 * k + 3)) = 2 * k + 1 - 2 * j ∧
      (q.1.2 % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        q.1.2 % (2 * (2 * k + 1)) = 2 * k + 1 + 2 * ℓ) ∧
      (|q.1.1| < q.1.2 ∨ (q.2 = false ∧ |q.1.1| = q.1.2)) then
    ((νg k ℓ q.1.2 + (q.1.1 - (2 * k + 1 - 2 * j)) / (2 * (2 * k + 3))).negOnePow : K⟦X⟧) *
      X ^ ((coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (νg k ℓ q.1.2)
        ((q.1.1 - (2 * k + 1 - 2 * j)) / (2 * (2 * k + 3)))).toNat + j)
  else 0

/-! ## The two rows of the table -/

-- Three residue cases, each with several `simp` and `nlinarith` calls on large terms.
set_option maxHeartbeats 1000000 in
/-- The row with `X < 0`: the term `Q^{ab+n/2}b_β(n + j)` at `a ≥ b`, `n = a + b + 1`. -/
lemma Dg_neg (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (a b : ℕ) (hab : b ≤ a)
    (t : Bool) (ht : t = true → b < a) :
    (Dg k j ℓ ((-(2 * (2 * k + 3) * (b : ℤ) + (2 * k + 3) + 2 * j + 2),
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2), t) : K⟦X⟧) =
      X ^ (2 * a * b + (a + b + 1)) * bβ k ℓ ((a : ℤ) + b + 1 + j) := by
  obtain ⟨T, r, hr0, hrP, hm⟩ : ∃ T r : ℤ, 0 ≤ r ∧ r < 2 * k + 1 ∧
      (a : ℤ) + b + 1 + j + 1 = (2 * k + 1) * T + r :=
    ⟨_, _, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.mul_ediv_add_emod _ _).symm⟩
  have ha : (a : ℤ) = (2 * k + 1) * T + r - b - j - 2 := by linarith
  have hX : (-(2 * (2 * k + 3) * (b : ℤ) + (2 * k + 3) + 2 * j + 2)) % (2 * (2 * k + 3)) =
      2 * k + 1 - 2 * j := emod_of_eq (-b - 1) (by ring) (by omega) (by omega)
  have hn' : (-(2 * (2 * k + 3) * (b : ℤ) + (2 * k + 3) + 2 * j + 2) - (2 * k + 1 - 2 * j)) /
      (2 * (2 * k + 3)) = -b - 1 := ediv_of_eq (c := 0) (-b - 1) (by ring) le_rfl (by omega)
  have hcone : |(-(2 * (2 * k + 3) * (b : ℤ) + (2 * k + 3) + 2 * j + 2))| <
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2 ∨
      (t = false ∧ |(-(2 * (2 * k + 3) * (b : ℤ) + (2 * k + 3) + 2 * j + 2))| =
        2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) := by
    rw [abs_of_neg (neg_neg_of_pos (by positivity))]
    cases t
    · rcases eq_or_lt_of_le hab with h | h
      · right; exact ⟨rfl, by subst h; ring⟩
      · left; have : (b : ℤ) < a := by exact_mod_cast h
        linarith
    · left; have : (b : ℤ) < a := by exact_mod_cast ht rfl
      linarith
  have hab0 : (0 : ℤ) ≤ 2 * a * b := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hba : (b : ℤ) ≤ a := by exact_mod_cast hab
  have hPne : (2 * (k : ℤ) + 1) ≠ 0 := by positivity
  by_cases hrℓ : r = ℓ
  · subst hrℓ
    have hA : (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) % (2 * (2 * k + 1)) =
        2 * k + 1 + 2 * ℓ := emod_of_eq (T + b) (by rw [ha]; ring) (by omega) (by omega)
    have hν : νg k ℓ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) =
        -(T + b + 1) := by
      have h1 : ¬ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) %
          (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ := by omega
      simp only [νg, h1, ↓reduceIte]
      exact ediv_of_eq (c := 0) _ (by rw [ha]; ring) le_rfl (by omega)
    have hb1 : ((a : ℤ) + b + 1 + j + 1) % (2 * k + 1) = ℓ :=
      emod_of_eq T (by linarith) (by omega) (by omega)
    have hb2 : ((a : ℤ) + b + 1 + j) / (2 * k + 1) = T :=
      ediv_of_eq T (c := ℓ - 1) (by linarith) (by omega) (by omega)
    have hb3 : (((a : ℤ) + b + 1 + j + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) =
        (2 * k + 1) * T ^ 2 + 2 * T * ℓ := by
      rw [hm, show ((2 * k + 1) * T + ℓ) ^ 2 - (ℓ : ℤ) ^ 2 =
        (2 * k + 1) * ((2 * k + 1) * T ^ 2 + 2 * T * ℓ) by ring, Int.mul_ediv_cancel_left _ hPne]
    simp only [Dg, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, or_true,
      true_or]
    have hs : (-(T + b + 1) + (-(b : ℤ) - 1)).negOnePow = T.negOnePow :=
      (Int.negOnePow_eq_iff _ _).2 (by rw [Int.even_iff]; omega)
    have hE : 0 ≤ (2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1 := by
      rcases le_or_gt 0 T with h | h
      · nlinarith
      · nlinarith
    have he : coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1)) (-(b : ℤ) - 1) =
        2 * a * b + (a + b + 1) + ((2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1) - j := by
      rw [coneEg, ha]; ring
    have hc : 0 ≤ coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1))
        (-(b : ℤ) - 1) := by
      rw [he]
      rcases lt_trichotomy T 0 with h | h | h
      · nlinarith
      · subst h; nlinarith
      · nlinarith
    rw [hs, mul_left_comm, ← pow_add]
    congr 2
    zify
    rw [Int.toNat_of_nonneg hE, Int.toNat_of_nonneg hc, he]
    ring
  by_cases hrℓ' : r = 2 * k + 1 - ℓ
  · subst hrℓ'
    have hA : (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) % (2 * (2 * k + 1)) =
        2 * k + 1 - 2 * ℓ := emod_of_eq (T + b + 1) (by rw [ha]; ring) (by omega) (by omega)
    have hν : νg k ℓ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) =
        T + b + 1 := by
      simp only [νg, hA, ↓reduceIte]
      exact ediv_of_eq (c := 0) _ (by rw [ha]; ring) le_rfl (by omega)
    have hb1 : ((a : ℤ) + b + 1 + j + 1) % (2 * k + 1) = 2 * k + 1 - ℓ :=
      emod_of_eq T (by linarith) (by omega) (by omega)
    have hb2 : ((a : ℤ) + b + 1 + j) / (2 * k + 1) = T :=
      ediv_of_eq T (c := 2 * k - ℓ) (by linarith) (by omega) (by omega)
    have hb3 : (((a : ℤ) + b + 1 + j + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) =
        (2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ := by
      rw [hm, show ((2 * k + 1) * T + (2 * k + 1 - ℓ)) ^ 2 - (ℓ : ℤ) ^ 2 =
        (2 * k + 1) * ((2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ) by ring,
        Int.mul_ediv_cancel_left _ hPne]
    simp only [Dg, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, true_or,
      or_true]
    have hs : (T + b + 1 + (-(b : ℤ) - 1)).negOnePow = T.negOnePow := by congr 1; ring
    have hE : 0 ≤ (2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1 := by
      rcases le_or_gt (T + 1) 0 with h | h
      · nlinarith
      · nlinarith
    have he : coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1) (-(b : ℤ) - 1) =
        2 * a * b + (a + b + 1) + ((2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1) - j := by
      rw [coneEg, ha]; ring
    have hc : 0 ≤ coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1)
        (-(b : ℤ) - 1) := by
      rw [he]
      rcases lt_trichotomy T 0 with h | h | h
      · nlinarith
      · subst h; nlinarith
      · nlinarith
    rw [hs, mul_left_comm, ← pow_add]
    congr 2
    zify
    rw [Int.toNat_of_nonneg hE, Int.toNat_of_nonneg hc, he]
    ring
  · have hb1 : ¬ (((a : ℤ) + b + 1 + j + 1) % (2 * k + 1) = ℓ ∨
        ((a : ℤ) + b + 1 + j + 1) % (2 * k + 1) = 2 * k + 1 - ℓ) := by
      rw [emod_of_eq T (by linarith) hr0 hrP]; omega
    have hA : ¬ ((2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) %
        (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) % (2 * (2 * k + 1)) =
          2 * k + 1 + 2 * ℓ) := by
      rcases lt_or_ge (2 * r) (2 * k + 1) with h | h
      · rw [emod_of_eq (T + b) (c := 2 * r + 2 * k + 1) (by rw [ha]; ring) (by omega)
          (by omega)]; omega
      · rw [emod_of_eq (T + b + 1) (c := 2 * r - 2 * k - 1) (by rw [ha]; ring) (by omega)
          (by omega)]; omega
    simp only [Dg, bβ, hA, hb1, ↓reduceIte, false_and, and_false, mul_zero]

-- Three residue cases, each with several `simp` and `nlinarith` calls on large terms.
set_option maxHeartbeats 1000000 in
/-- The row with `X > 0`: the term `−Q^{ab+n/2}b_β(n − j − 2)` at `a ≥ b`, `n = a + b + 1`. -/
lemma Dg_pos (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (a b : ℕ) (hab : b ≤ a)
    (t : Bool) (ht : t = true → b < a) :
    (Dg k j ℓ ((2 * (2 * k + 3) * (b : ℤ) + (2 * k + 1 - 2 * j),
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)), t) : K⟦X⟧) =
      -(X ^ (2 * a * b + (a + b + 1)) * bβ k ℓ ((a : ℤ) + b + 1 - j - 2)) := by
  obtain ⟨T, r, hr0, hrP, hm⟩ : ∃ T r : ℤ, 0 ≤ r ∧ r < 2 * k + 1 ∧
      (a : ℤ) + b + 1 - j - 2 + 1 = (2 * k + 1) * T + r :=
    ⟨_, _, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.mul_ediv_add_emod _ _).symm⟩
  have ha : (a : ℤ) = (2 * k + 1) * T + r + j - b := by linarith
  have hX : (2 * (2 * k + 3) * (b : ℤ) + (2 * k + 1 - 2 * j)) % (2 * (2 * k + 3)) =
      2 * k + 1 - 2 * j := emod_of_eq b (by ring) (by omega) (by omega)
  have hn' : (2 * (2 * k + 3) * (b : ℤ) + (2 * k + 1 - 2 * j) - (2 * k + 1 - 2 * j)) /
      (2 * (2 * k + 3)) = b := ediv_of_eq (c := 0) b (by ring) le_rfl (by omega)
  have hpb : (0 : ℤ) ≤ 2 * (2 * k + 3) * b := by positivity
  have hcone : |2 * (2 * k + 3) * (b : ℤ) + (2 * k + 1 - 2 * j)| <
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j) ∨
      (t = false ∧ |2 * (2 * k + 3) * (b : ℤ) + (2 * k + 1 - 2 * j)| =
        2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) := by
    rw [abs_of_pos (by omega)]
    cases t
    · rcases eq_or_lt_of_le hab with h | h
      · right; exact ⟨rfl, by subst h; ring⟩
      · left; have : (b : ℤ) < a := by exact_mod_cast h
        linarith
    · left; have : (b : ℤ) < a := by exact_mod_cast ht rfl
      linarith
  have hab0 : (0 : ℤ) ≤ 2 * a * b := by positivity
  have hPne : (2 * (k : ℤ) + 1) ≠ 0 := by positivity
  by_cases hrℓ : r = ℓ
  · subst hrℓ
    have hA : (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) % (2 * (2 * k + 1)) =
        2 * k + 1 + 2 * ℓ := emod_of_eq (T + b) (by rw [ha]; ring) (by omega) (by omega)
    have hν : νg k ℓ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) =
        -(T + b + 1) := by
      have h1 : ¬ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) %
          (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ := by omega
      simp only [νg, h1, ↓reduceIte]
      exact ediv_of_eq (c := 0) _ (by rw [ha]; ring) le_rfl (by omega)
    have hb1 : ((a : ℤ) + b + 1 - j - 2 + 1) % (2 * k + 1) = ℓ :=
      emod_of_eq T (by linarith) (by omega) (by omega)
    have hb2 : ((a : ℤ) + b + 1 - j - 2) / (2 * k + 1) = T :=
      ediv_of_eq T (c := ℓ - 1) (by linarith) (by omega) (by omega)
    have hb3 : (((a : ℤ) + b + 1 - j - 2 + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) =
        (2 * k + 1) * T ^ 2 + 2 * T * ℓ := by
      rw [hm, show ((2 * k + 1) * T + ℓ) ^ 2 - (ℓ : ℤ) ^ 2 =
        (2 * k + 1) * ((2 * k + 1) * T ^ 2 + 2 * T * ℓ) by ring, Int.mul_ediv_cancel_left _ hPne]
    simp only [Dg, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, or_true,
      true_or]
    have hs : ((-(T + b + 1) + (b : ℤ)).negOnePow : K⟦X⟧) = -(T.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (T + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have hE : 0 ≤ (2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1 := by
      rcases le_or_gt 0 T with h | h
      · nlinarith
      · nlinarith
    have he : coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1)) (b : ℤ) =
        2 * a * b + (a + b + 1) + ((2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1) - j := by
      rw [coneEg, ha]; ring
    have key : 0 ≤ (T + 1) * ((2 * k + 1) * T + 2 * ℓ) := by
      rcases le_or_gt 0 T with h | h
      · positivity
      · nlinarith
    have hc : 0 ≤ coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1)) (b : ℤ) := by
      rw [he, ha]; nlinarith
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg hE, Int.toNat_of_nonneg hc, he]
    ring
  by_cases hrℓ' : r = 2 * k + 1 - ℓ
  · subst hrℓ'
    have hA : (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) % (2 * (2 * k + 1)) =
        2 * k + 1 - 2 * ℓ := emod_of_eq (T + b + 1) (by rw [ha]; ring) (by omega) (by omega)
    have hν : νg k ℓ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) =
        T + b + 1 := by
      simp only [νg, hA, ↓reduceIte]
      exact ediv_of_eq (c := 0) _ (by rw [ha]; ring) le_rfl (by omega)
    have hb1 : ((a : ℤ) + b + 1 - j - 2 + 1) % (2 * k + 1) = 2 * k + 1 - ℓ :=
      emod_of_eq T (by linarith) (by omega) (by omega)
    have hb2 : ((a : ℤ) + b + 1 - j - 2) / (2 * k + 1) = T :=
      ediv_of_eq T (c := 2 * k - ℓ) (by linarith) (by omega) (by omega)
    have hb3 : (((a : ℤ) + b + 1 - j - 2 + 1) ^ 2 - (ℓ : ℤ) ^ 2) / (2 * k + 1) =
        (2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ := by
      rw [hm, show ((2 * k + 1) * T + (2 * k + 1 - ℓ)) ^ 2 - (ℓ : ℤ) ^ 2 =
        (2 * k + 1) * ((2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ) by ring,
        Int.mul_ediv_cancel_left _ hPne]
    simp only [Dg, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, true_or,
      or_true]
    have hs : ((T + b + 1 + (b : ℤ)).negOnePow : K⟦X⟧) = -(T.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (T + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have hE : 0 ≤ (2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1 := by
      rcases le_or_gt (T + 1) 0 with h | h
      · nlinarith
      · nlinarith
    have he : coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1) (b : ℤ) =
        2 * a * b + (a + b + 1) + ((2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1) - j := by
      rw [coneEg, ha]; ring
    have key : 0 ≤ (T + 1) * ((2 * k + 1) * (T + 1) + 2 * k + 1 - 2 * ℓ) := by
      rcases le_or_gt 0 (T + 1) with h | h
      · have : (0 : ℤ) ≤ 2 * k + 1 - 2 * ℓ := by omega
        have : (0 : ℤ) ≤ (2 * k + 1) * (T + 1) := by positivity
        exact mul_nonneg h (by linarith)
      · nlinarith
    have hc : 0 ≤ coneEg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1) (b : ℤ) := by
      rw [he, ha]; nlinarith
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg hE, Int.toNat_of_nonneg hc, he]
    ring
  · have hb1 : ¬ (((a : ℤ) + b + 1 - j - 2 + 1) % (2 * k + 1) = ℓ ∨
        ((a : ℤ) + b + 1 - j - 2 + 1) % (2 * k + 1) = 2 * k + 1 - ℓ) := by
      rw [emod_of_eq T (by linarith) hr0 hrP]; omega
    have hA : ¬ ((2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) %
        (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 1 - 2 * j)) % (2 * (2 * k + 1)) =
          2 * k + 1 + 2 * ℓ) := by
      rcases lt_or_ge (2 * r) (2 * k + 1) with h | h
      · rw [emod_of_eq (T + b) (c := 2 * r + 2 * k + 1) (by rw [ha]; ring) (by omega)
          (by omega)]; omega
      · rw [emod_of_eq (T + b + 1) (c := 2 * r - 2 * k - 1) (by rw [ha]; ring) (by omega)
          (by omega)]; omega
    simp only [Dg, bβ, hA, hb1, ↓reduceIte, false_and, and_false, mul_zero, neg_zero]

/-! ## Folding the quadrant onto the cone -/

/-- The two families of the double sum: `Q^{ab+n/2}b_β(n + j)` (left) and
`−Q^{ab+n/2}b_β(n − j − 2)` (right), `n = a + b + 1`. -/
noncomputable def famg (k j ℓ : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → K⟦X⟧
  | .inl q => X ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) * bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j)
  | .inr q => -(X ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) * bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2))

/-- The point `(X, |Y|)` of a term of the double sum (the table of v150 after ordering `a`, `b`),
and the flag `a < b`. -/
def ψg (k j : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → (ℤ × ℤ) × Bool
  | .inl (a, b) => ((-(2 * (2 * k + 3) * ((min a b : ℕ) : ℤ) + (2 * k + 3) + 2 * j + 2),
      2 * ((max a b : ℕ) : ℤ) + 2 * (2 * k + 2) * ((min a b : ℕ) : ℤ) + (2 * k + 3) + 2 * j + 2),
      decide (a < b))
  | .inr (a, b) => ((2 * (2 * k + 3) * ((min a b : ℕ) : ℤ) + (2 * k + 1 - 2 * j),
      2 * ((max a b : ℕ) : ℤ) + 2 * (2 * k + 2) * ((min a b : ℕ) : ℤ) + (2 * k + 1 - 2 * j)),
      decide (a < b))

lemma Dg_ψg (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)
    (x : (ℕ × ℕ) ⊕ (ℕ × ℕ)) : (Dg k j ℓ (ψg k j x) : K⟦X⟧) = famg k j ℓ x := by
  rcases x with ⟨a, b⟩ | ⟨a, b⟩
  · rcases le_or_gt b a with h | h
    · simp only [ψg, famg, min_eq_right h, max_eq_left h, decide_eq_false (not_lt.2 h)]
      exact Dg_neg k j ℓ hj hℓ1 hℓ a b h false (by simp)
    · simp only [ψg, famg, min_eq_left h.le, max_eq_right h.le, decide_eq_true h]
      rw [Dg_neg k j ℓ hj hℓ1 hℓ b a h.le true (fun _ ↦ h)]
      congr 2 <;> ring_nf
  · rcases le_or_gt b a with h | h
    · simp only [ψg, famg, min_eq_right h, max_eq_left h, decide_eq_false (not_lt.2 h)]
      exact Dg_pos k j ℓ hj hℓ1 hℓ a b h false (by simp)
    · simp only [ψg, famg, min_eq_left h.le, max_eq_right h.le, decide_eq_true h]
      rw [Dg_pos k j ℓ hj hℓ1 hℓ b a h.le true (fun _ ↦ h)]
      congr 3 <;> ring_nf

lemma ψg_injective (k j : ℕ) (hj : j ≤ k) : Function.Injective (ψg k j) := by
  have key : ∀ a b a' b' : ℕ, min a b = min a' b' → max a b = max a' b' →
      decide (a < b) = decide (a' < b') → (a, b) = (a', b') := by
    intro a b a' b' h1 h2 h3
    rcases lt_or_ge a b with h | h <;> rcases lt_or_ge a' b' with h' | h' <;>
      simp only [h, h', decide_true, decide_false, not_lt.2, Bool.true_eq_false,
        Bool.false_eq_true] at h3
    · rw [Prod.mk.injEq]; omega
    · rw [Prod.mk.injEq]; omega
  have hp : (0 : ℤ) < 2 * (2 * k + 3) := by positivity
  have hj' : (j : ℤ) ≤ k := by exact_mod_cast hj
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp only [ψg, Prod.mk.injEq] at h <;> obtain ⟨⟨h1, h2⟩, h3⟩ := h
  · have e1 : ((min a b : ℕ) : ℤ) = (min a' b' : ℕ) := by
      have : 2 * (2 * (k : ℤ) + 3) * (((min a b : ℕ) : ℤ) - (min a' b' : ℕ)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [exact absurd h hp.ne'; linarith]
    rw [e1] at h2
    have e2 : ((max a b : ℕ) : ℤ) = (max a' b' : ℕ) := by linarith
    rw [key a b a' b' (by exact_mod_cast e1) (by exact_mod_cast e2) h3]
  · have : (0 : ℤ) ≤ 2 * (2 * k + 3) * ((min a b : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ 2 * (2 * k + 3) * ((min a' b' : ℕ) : ℤ) := by positivity
    linarith
  · have : (0 : ℤ) ≤ 2 * (2 * k + 3) * ((min a b : ℕ) : ℤ) := by positivity
    have : (0 : ℤ) ≤ 2 * (2 * k + 3) * ((min a' b' : ℕ) : ℤ) := by positivity
    linarith
  · have e1 : ((min a b : ℕ) : ℤ) = (min a' b' : ℕ) := by
      have : 2 * (2 * (k : ℤ) + 3) * (((min a b : ℕ) : ℤ) - (min a' b' : ℕ)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [exact absurd h hp.ne'; linarith]
    rw [e1] at h2
    have e2 : ((max a b : ℕ) : ℤ) = (max a' b' : ℕ) := by linarith
    rw [key a b a' b' (by exact_mod_cast e1) (by exact_mod_cast e2) h3]

lemma Dg_ne_zero {k j ℓ : ℕ} {q : (ℤ × ℤ) × Bool} (h : (Dg k j ℓ q : K⟦X⟧) ≠ 0) :
    q.1.1 % (2 * (2 * k + 3)) = 2 * k + 1 - 2 * j ∧
      (q.1.2 % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        q.1.2 % (2 * (2 * k + 1)) = 2 * k + 1 + 2 * ℓ) ∧
      (|q.1.1| < q.1.2 ∨ (q.2 = false ∧ |q.1.1| = q.1.2)) := by
  by_contra h'
  exact h (by simp only [Dg, h', ↓reduceIte])

/-- `A ≡ P ± 2ℓ mod 2P` as `A = 2Pq + P + 2e` with `e = ±ℓ`. -/
lemma A_form {k ℓ : ℕ} {A : ℤ} (h : A % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
    A % (2 * (2 * k + 1)) = 2 * k + 1 + 2 * ℓ) :
    ∃ q e : ℤ, (e = -ℓ ∨ e = ℓ) ∧ A = 2 * (2 * k + 1) * q + (2 * k + 1) + 2 * e := by
  have hd := (Int.mul_ediv_add_emod A (2 * (2 * k + 1))).symm
  rcases h with h | h
  · exact ⟨A / (2 * (2 * k + 1)), -ℓ, Or.inl rfl, by rw [h] at hd; linarith⟩
  · exact ⟨A / (2 * (2 * k + 1)), ℓ, Or.inr rfl, by rw [h] at hd; linarith⟩

lemma Dg_range (k j ℓ : ℕ) (hj : j ≤ k) (hℓ : ℓ ≤ k) (q : (ℤ × ℤ) × Bool)
    (h : (Dg k j ℓ q : K⟦X⟧) ≠ 0) : q ∈ Set.range (ψg k j) := by
  obtain ⟨⟨X', A⟩, t⟩ := q
  obtain ⟨h1, h2, h3⟩ := Dg_ne_zero h
  simp only at h1 h2 h3
  have hle : |X'| ≤ A := by rcases h3 with h3 | h3 <;> [exact h3.le; exact h3.2.le]
  obtain ⟨q1, e, he, hA⟩ := A_form h2
  have hX := (Int.mul_ediv_add_emod X' (2 * (2 * k + 3))).symm
  rw [h1] at hX
  set q0 := X' / (2 * (2 * k + 3))
  have hj' : (j : ℤ) ≤ k := by exact_mod_cast hj
  have hℓ' : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have he' : -(ℓ : ℤ) ≤ e ∧ e ≤ ℓ := by rcases he with rfl | rfl <;> constructor <;> linarith
  rcases le_or_gt 0 q0 with hq | hq
  · -- `X > 0`: the right row with `b = q0`
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = q0 := ⟨_, Int.toNat_of_nonneg hq⟩
    have hXp : 0 < X' := by rw [hX]; nlinarith
    rw [abs_of_pos hXp] at hle h3
    have hab : 2 * (b : ℤ) ≤ 2 * ((2 * k + 1) * q1 + e + j - (2 * k + 2) * b) := by
      rw [hX, hA, ← hb] at hle; linarith
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (2 * k + 1) * q1 + e + j - (2 * k + 2) * b :=
      ⟨_, Int.toNat_of_nonneg (by have : (0 : ℤ) ≤ b := by positivity
                                  linarith)⟩
    rw [← ha] at hab
    cases t
    · refine ⟨.inr (a, b), ?_⟩
      have hba : b ≤ a := by exact_mod_cast (by linarith : (b : ℤ) ≤ a)
      simp only [ψg, min_eq_right hba, max_eq_left hba, decide_eq_false (not_lt.2 hba),
        Prod.mk.injEq, and_true]
      constructor
      · rw [hX, hb]
      · rw [hA, ha]; ring
    · have h3' : X' < A := by rcases h3 with h3 | h3 <;> [exact h3; exact absurd h3.1 (by simp)]
      refine ⟨.inr (b, a), ?_⟩
      have hba : b < a := by
        have : (b : ℤ) < a := by
          rw [hX, hA, ← hb] at h3'
          rw [ha]; linarith
        exact_mod_cast this
      simp only [ψg, min_eq_left hba.le, max_eq_right hba.le, decide_eq_true hba,
        Prod.mk.injEq, and_true]
      constructor
      · rw [hX, hb]
      · rw [hA, ha]; ring
  · -- `X < 0`: the left row with `b = −q0 − 1`
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -q0 - 1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have hq' : q0 = -b - 1 := by omega
    have hXn : X' < 0 := by rw [hX, hq']; nlinarith
    rw [abs_of_neg hXn] at hle h3
    have hab : 2 * (b : ℤ) ≤ 2 * ((2 * k + 1) * q1 + e - 2 - j - (2 * k + 2) * b) := by
      rw [hX, hA, hq'] at hle; linarith
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (2 * k + 1) * q1 + e - 2 - j - (2 * k + 2) * b :=
      ⟨_, Int.toNat_of_nonneg (by have : (0 : ℤ) ≤ b := by positivity
                                  linarith)⟩
    rw [← ha] at hab
    cases t
    · refine ⟨.inl (a, b), ?_⟩
      have hba : b ≤ a := by exact_mod_cast (by linarith : (b : ℤ) ≤ a)
      simp only [ψg, min_eq_right hba, max_eq_left hba, decide_eq_false (not_lt.2 hba),
        Prod.mk.injEq, and_true]
      constructor
      · rw [hX, hq']; ring
      · rw [hA, ha]; ring
    · have h3' : -X' < A := by rcases h3 with h3 | h3 <;> [exact h3; exact absurd h3.1 (by simp)]
      refine ⟨.inl (b, a), ?_⟩
      have hba : b < a := by
        have : (b : ℤ) < a := by
          rw [hX, hA, hq'] at h3'
          rw [ha]; linarith
        exact_mod_cast this
      simp only [ψg, min_eq_left hba.le, max_eq_right hba.le, decide_eq_true hba,
        Prod.mk.injEq, and_true]
      constructor
      · rw [hX, hq']; ring
      · rw [hA, ha]; ring

/-- The point `(X, |Y|)` of the cone point `(ν, n′)`. -/
def ρg (k j ℓ : ℕ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (2 * (2 * k + 3) * q.2 + (2 * k + 1 - 2 * j), |2 * (2 * k + 1) * q.1 + (2 * k + 1 - 2 * ℓ)|)

lemma ρg_injective (k j ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) : Function.Injective (ρg k j ℓ) := by
  rintro ⟨ν, n'⟩ ⟨μ, m'⟩ h
  simp only [ρg, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hp : (0 : ℤ) < 2 * (2 * k + 3) := by positivity
  have hP : (0 : ℤ) < 2 * k + 1 := by positivity
  have hℓ' : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓ'' : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have e1 : n' = m' := by
    have : 2 * (2 * (k : ℤ) + 3) * (n' - m') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> [exact absurd h hp.ne'; linarith]
  rw [Prod.mk.injEq]
  refine ⟨?_, e1⟩
  rcases abs_eq_abs.1 h2 with h | h
  · have : 2 * (2 * (k : ℤ) + 1) * (ν - μ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> [exact absurd h (by positivity); linarith]
  · exfalso
    have : (2 * (k : ℤ) + 1) * (ν + μ) = -(2 * k + 1 - 2 * ℓ) := by linarith
    rcases le_or_gt 0 (ν + μ) with h' | h'
    · nlinarith
    · nlinarith

lemma Dg_ρg (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (h2 : (2 : K) ≠ 0)
    (q : ℤ × ℤ) : (Dg k j ℓ (ρg k j ℓ q, false) + Dg k j ℓ (ρg k j ℓ q, true) : K⟦X⟧) =
      2 * (X ^ j * coneTg k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) q) := by
  obtain ⟨ν, n'⟩ := q
  have hX : (2 * (2 * k + 3) * n' + (2 * (k : ℤ) + 1 - 2 * j)) % (2 * (2 * k + 3)) =
      2 * k + 1 - 2 * j := emod_of_eq n' (by ring) (by omega) (by omega)
  have hn : (2 * (2 * k + 3) * n' + (2 * (k : ℤ) + 1 - 2 * j) - (2 * k + 1 - 2 * j)) /
      (2 * (2 * k + 3)) = n' := ediv_of_eq (c := 0) n' (by ring) le_rfl (by omega)
  have hAν : (|2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ)| % (2 * (2 * k + 1)) =
      2 * k + 1 - 2 * ℓ ∨ |2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ)| %
        (2 * (2 * k + 1)) = 2 * k + 1 + 2 * ℓ) ∧
      νg k ℓ |2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ)| = ν := by
    rcases le_or_gt 0 ν with h | h
    · have hpos : 0 ≤ 2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ) := by
        have : (0 : ℤ) ≤ 2 * (2 * k + 1) * ν := by positivity
        omega
      rw [abs_of_nonneg hpos]
      have hm : (2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ)) % (2 * (2 * k + 1)) =
          2 * k + 1 - 2 * ℓ := emod_of_eq ν (by ring) (by omega) (by omega)
      refine ⟨Or.inl hm, ?_⟩
      simp only [νg, hm, ↓reduceIte]
      exact ediv_of_eq (c := 0) ν (by ring) le_rfl (by omega)
    · have hneg : 2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ) < 0 := by nlinarith
      rw [abs_of_neg hneg]
      have hm : (-(2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ))) % (2 * (2 * k + 1)) =
          2 * k + 1 + 2 * ℓ := emod_of_eq (-ν - 1) (by ring) (by omega) (by omega)
      refine ⟨Or.inr hm, ?_⟩
      have h1 : ¬ (-(2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ))) % (2 * (2 * k + 1)) =
          2 * k + 1 - 2 * ℓ := by omega
      simp only [νg, h1, ↓reduceIte]
      exact ediv_of_eq (c := 0) ν (by ring) le_rfl (by omega)
  obtain ⟨hA, hν⟩ := hAν
  simp only [Dg, ρg, coneTg, hX, hn, hA, hν, true_and]
  rcases lt_trichotomy |2 * (2 * k + 3) * n' + (2 * (k : ℤ) + 1 - 2 * j)|
    |2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ)| with h | h | h
  · simp only [h, h.le, true_or, ↓reduceIte, one_mul, pow_add]
    ring
  · simp only [h, lt_irrefl, le_refl, false_or, and_true, ↓reduceIte, Bool.true_eq_false,
      add_zero, pow_add]
    linear_combination (-(↑↑(ν + n').negOnePow * X ^ (coneEg k (2 * k + 1 - 2 * j)
      (2 * k + 1 - 2 * ℓ) ν n').toNat * X ^ j : K⟦X⟧)) * two_mul_C_inv h2
  · simp only [not_lt.2 h.le, h.ne', not_le.2 h, false_or, and_false, ↓reduceIte, add_zero,
      mul_zero]

lemma Dg_off (k j ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (q : ℤ × ℤ) (hq : q ∉ Set.range (ρg k j ℓ)) :
    (Dg k j ℓ (q, false) + Dg k j ℓ (q, true) : K⟦X⟧) = 0 := by
  suffices h : ∀ t, (Dg k j ℓ (q, t) : K⟦X⟧) = 0 by rw [h, h, add_zero]
  intro t
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := Dg_ne_zero hne
  obtain ⟨X', A⟩ := q
  simp only at h1 h2 h3
  have hle : |X'| ≤ A := by rcases h3 with h3 | h3 <;> [exact h3.le; exact h3.2.le]
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hle
  have hX := (Int.mul_ediv_add_emod X' (2 * (2 * k + 3))).symm
  rw [h1] at hX
  have hA := (Int.mul_ediv_add_emod A (2 * (2 * k + 1))).symm
  refine hq ⟨(νg k ℓ A, (X' - (2 * k + 1 - 2 * j)) / (2 * (2 * k + 3))), ?_⟩
  have hn : (X' - (2 * k + 1 - 2 * j)) / (2 * (2 * k + 3)) = X' / (2 * (2 * k + 3)) :=
    ediv_of_eq (c := 0) _ (by linarith) le_rfl (by omega)
  simp only [ρg, Prod.mk.injEq, hn]
  refine ⟨by linarith, ?_⟩
  rcases h2 with h2 | h2
  · rw [h2] at hA
    have hν : νg k ℓ A = A / (2 * (2 * k + 1)) := by
      simp only [νg, h2, ↓reduceIte]
      exact ediv_of_eq (c := 0) _ (by linarith) le_rfl (by omega)
    rw [hν, abs_of_nonneg (by linarith)]
    linarith
  · rw [h2] at hA
    have h1' : ¬ A % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ := by omega
    have hν : νg k ℓ A = -(A / (2 * (2 * k + 1))) - 1 := by
      simp only [νg, h1', ↓reduceIte]
      exact ediv_of_eq (c := 0) _ (by linarith) le_rfl (by omega)
    rw [hν, abs_of_nonpos (by linarith)]
    linarith

/-- The folding: if both families of the double sum have the sum `S`, the cone sum is summable and
`S = 2Q^{j/2}·𝒩⁻_{(α,β)}`. -/
theorem foldg (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (h2 : (2 : K) ≠ 0)
    {S : K⟦X⟧} (h : HasSum (famg k j ℓ) S) :
    Summable (coneTg (K := K) k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ)) ∧
      S = 2 * X ^ j * NminusG k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) := by
  have h1 : HasSum (Dg (K := K) k j ℓ) S := by
    rw [← (ψg_injective k j hj).hasSum_iff fun q hq ↦ by
      by_contra hne; exact hq (Dg_range k j ℓ hj hℓ q hne)]
    convert h using 1
    exact funext (Dg_ψg k j ℓ hj hℓ1 hℓ)
  have h3 : HasSum (fun q : ℤ × ℤ ↦ Dg (K := K) k j ℓ (q, false) + Dg k j ℓ (q, true)) S :=
    h1.prod_fiberwise fun q ↦ by
      simpa [Fintype.sum_bool, add_comm] using hasSum_fintype fun t ↦ Dg (K := K) k j ℓ (q, t)
  have h4 : HasSum (fun q ↦ 2 * (X ^ j *
      coneTg (K := K) k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ) q)) S := by
    rw [← (ρg_injective k j ℓ hℓ1 hℓ).hasSum_iff fun q hq ↦ Dg_off k j ℓ hℓ1 q hq] at h3
    convert h3 using 1
    exact funext fun q ↦ (Dg_ρg k j ℓ hj hℓ1 hℓ h2 q).symm
  have hs : Summable (coneTg (K := K) k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ)) := by
    refine summable_of_X_pow_mul j ?_
    convert h4.summable.mul_left (C (2⁻¹ : K)) using 1
    funext q
    rw [← mul_assoc, mul_comm (C _), two_mul_C_inv h2, one_mul]
  refine ⟨hs, ?_⟩
  rw [← h4.tsum_eq, NminusG, (hs.mul_left _).tsum_mul_left, hs.tsum_mul_left, mul_assoc]

lemma summable_row (g : ℕ × ℕ → K⟦X⟧) :
    Summable fun q : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) * g q :=
  summable_of_dvd' tendsto_add_cofinite fun q ↦
    (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

/-- **Lemma P134** (v150): for `P = 2k + 1 ≥ 3`, `0 ≤ j ≤ k`, `α = P − 2j` and `β = P − 2ℓ`
(`1 ≤ ℓ ≤ k`, that is `β` odd with `1 ≤ β ≤ P − 2`),
`2·Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + j) − b_β(n − j − 2))`, `n = a + b + 1`.

Scope: in `K[[s]]`, `Q = s²`, over a field `K` with `2 ≠ 0` (for the weight `½`); `𝒩⁻` with
`p = 2k + 3`, `p′ = P` as `tsum` over `(ν, n′) ∈ ℤ²` (`NminusG`, summable), `b_β` as in v150 with
its exponent written as `((m + 1)² − ℓ²)/P + ℓ − 1` (`bβ`); the double sum as `HasSum` over
`ℕ × ℕ`. The folding is the injection `ψg` into the points `(X, |Y|)` with a flag for `a < b`,
and `ρg` from `(ν, n′)` to `(X, |Y|)`. Remark 3 (the quadratic form) is not stated.

[formalises: v150 Lemma P134] -/
theorem lemmaP134 (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (h2 : (2 : K) ≠ 0) :
    HasSum (fun q : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * q.1 * q.2 + (q.1 + q.2 + 1)) *
      (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j) - bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2)))
      (2 * X ^ j * NminusG k (2 * k + 1 - 2 * j) (2 * k + 1 - 2 * ℓ)) := by
  have hl : Summable (famg (K := K) k j ℓ ∘ Sum.inl) :=
    summable_row fun q ↦ bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j)
  have hr : Summable (famg (K := K) k j ℓ ∘ Sum.inr) := by
    convert summable_row (K := K) fun q ↦ -bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2) using 1
    funext q
    simp only [Function.comp_apply, famg]
    ring
  rw [← (foldg k j ℓ hj hℓ1 hℓ h2 (hl.hasSum.sum hr.hasSum)).2]
  convert hl.hasSum.add hr.hasSum using 1
  funext q
  simp only [Function.comp_apply, famg]
  ring

end MockTheta.RS
