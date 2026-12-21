module

public import MockTheta.LemmaP134
import Mathlib.Tactic

/-!
# Lemma P211 (v198): the folding for `(p, P) = (2k + 2, 2k + 1)`, every k

For `P = 2k + 1`, `p = P + 1`, `α = P − 1 − 2j` (`0 ≤ j ≤ k`) and `β = P − 2ℓ` (`1 ≤ ℓ ≤ k`):
`Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}·(b_β(n + j) − b_β(n − j − 2))`,
`n = a + b + 1`. The table of v198 sends `(a, b)` to a point `(X, |Y|)` of the cone; in both rows
`|Y| − |X| = 2a + 1`, so the quadrant is the whole cone, each point once, and the cone has no
point on its edge (`X` even, `Y` odd). The residues of `m + 1` mod `P` are handled as in Lemma
P134 (`MockTheta/LemmaP134.lean`), whose `b_β` (`bβ`) and `νg` are used here.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## The cone sums of `(2k + 2, 2k + 1)` -/

/-- The exponent of `s = Q^{1/2}` in the cone sums of `(p, P) = (2k + 2, 2k + 1)`:
`ν(Pν + β) − n′(pn′ + α)`, that is `(pY² − PX² + Pα² − pβ²)/(4pP)` with `X = 2pn′ + α`,
`Y = 2Pν + β` (`coneEs_eq`). -/
def coneEs (k : ℕ) (α β ν n' : ℤ) : ℤ := ν * ((2 * k + 1) * ν + β) - n' * ((2 * k + 2) * n' + α)

lemma coneEs_eq (k : ℕ) (α β ν n' : ℤ) : 4 * (2 * k + 2) * (2 * k + 1) * coneEs k α β ν n' =
    (2 * k + 2) * (2 * (2 * k + 1) * ν + β) ^ 2 - (2 * k + 1) * (2 * (2 * k + 2) * n' + α) ^ 2 +
      (2 * k + 1) * α ^ 2 - (2 * k + 2) * β ^ 2 := by
  rw [coneEs]; ring

/-- The term `w·(−1)^{ν+n′}·Q^{(pY² − PX² + Pα² − pβ²)/(8pP)}` of `𝒩⁻` for `(2k + 2, 2k + 1)` at
`(ν, n′)` for `|X| ≤ |Y|`, `0` otherwise; `w = 1` for `|X| < |Y|`, `w = ½` for `|X| = |Y|`. -/
noncomputable def coneTs (k : ℕ) (α β : ℤ) (q : ℤ × ℤ) : K⟦X⟧ :=
  if |2 * (2 * k + 2) * q.2 + α| ≤ |2 * (2 * k + 1) * q.1 + β| then
    (if |2 * (2 * k + 2) * q.2 + α| < |2 * (2 * k + 1) * q.1 + β| then 1 else C (2⁻¹ : K)) *
      ((q.1 + q.2).negOnePow : K⟦X⟧) * X ^ (coneEs k α β q.1 q.2).toNat
  else 0

/-- The negative cone sum of v196 for `(p, P) = (2k + 2, 2k + 1)`:
`𝒩⁻_{(α,β)} = Σ_{(ν,n′) ∈ ℤ², |X| ≤ |Y|} w·(−1)^{ν+n′}·Q^{(pY² − PX² + Pα² − pβ²)/(8pP)}`,
`X = 2pn′ + α`, `Y = 2Pν + β`, `w = ½` on `|X| = |Y|`. -/
noncomputable def NminusS (k : ℕ) (α β : ℤ) : K⟦X⟧ := ∑' q : ℤ × ℤ, coneTs k α β q

/-! ## The points `(X, |Y|)` -/

/-- The term at `(X, A)` (`A = |Y|`), times `Q^{j/2}`. -/
noncomputable def Ds (k j ℓ : ℕ) (q : ℤ × ℤ) : K⟦X⟧ :=
  if q.1 % (2 * (2 * k + 2)) = 2 * k - 2 * j ∧
      (q.2 % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        q.2 % (2 * (2 * k + 1)) = 2 * k + 1 + 2 * ℓ) ∧ |q.1| < q.2 then
    ((νg k ℓ q.2 + (q.1 - (2 * k - 2 * j)) / (2 * (2 * k + 2))).negOnePow : K⟦X⟧) *
      X ^ ((coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (νg k ℓ q.2)
        ((q.1 - (2 * k - 2 * j)) / (2 * (2 * k + 2)))).toNat + j)
  else 0

/-! ## The two rows of the table -/

set_option maxHeartbeats 1000000 in
-- Three residue cases, each with several `simp` and `nlinarith` calls on large terms.
/-- The row with `X < 0`: the term `Q^{ab+b(b+1)/2+n/2}b_β(n + j)`, `n = a + b + 1`. -/
lemma Ds_neg (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (a b : ℕ) :
    (Ds k j ℓ (-(2 * (2 * k + 2) * (b : ℤ) + (2 * k + 2) + 2 * j + 2),
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2) : K⟦X⟧) =
      X ^ (2 * a * b + b * (b + 1) + (a + b + 1)) * bβ k ℓ ((a : ℤ) + b + 1 + j) := by
  obtain ⟨T, r, hr0, hrP, hm⟩ : ∃ T r : ℤ, 0 ≤ r ∧ r < 2 * k + 1 ∧
      (a : ℤ) + b + 1 + j + 1 = (2 * k + 1) * T + r :=
    ⟨_, _, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.mul_ediv_add_emod _ _).symm⟩
  have ha : (a : ℤ) = (2 * k + 1) * T + r - b - j - 2 := by linarith
  have hX : (-(2 * (2 * k + 2) * (b : ℤ) + (2 * k + 2) + 2 * j + 2)) % (2 * (2 * k + 2)) =
      2 * k - 2 * j := emod_of_eq (-b - 1) (by ring) (by omega) (by omega)
  have hn' : (-(2 * (2 * k + 2) * (b : ℤ) + (2 * k + 2) + 2 * j + 2) - (2 * k - 2 * j)) /
      (2 * (2 * k + 2)) = -b - 1 := ediv_of_eq (c := 0) (-b - 1) (by ring) le_rfl (by omega)
  have hcone : |(-(2 * (2 * k + 2) * (b : ℤ) + (2 * k + 2) + 2 * j + 2))| <
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2 := by
    rw [abs_of_neg (neg_neg_of_pos (by positivity))]
    have : (0 : ℤ) ≤ a := by positivity
    linarith
  have hab0 : (0 : ℤ) ≤ 2 * a * b + b * (b + 1) := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have ha0 : (0 : ℤ) ≤ a := by positivity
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
    simp only [Ds, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, or_true,
      true_or]
    have hs : (-(T + b + 1) + (-(b : ℤ) - 1)).negOnePow = T.negOnePow :=
      (Int.negOnePow_eq_iff _ _).2 (by rw [Int.even_iff]; omega)
    have hT : 0 ≤ T := by
      by_contra h
      push Not at h
      nlinarith
    have hE : 0 ≤ (2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1 := by nlinarith
    have he : coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1)) (-(b : ℤ) - 1) =
        2 * a * b + b * (b + 1) + (a + b + 1) + ((2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1) - j := by
      rw [coneEs, ha]; ring
    have hTT : 0 ≤ (2 * (k : ℤ) + 1) * (T * (T - 1)) := by
      rcases eq_or_lt_of_le hT with h | h
      · rw [← h]; simp
      · exact mul_nonneg (by positivity) (mul_nonneg hT (by omega))
    have hc : 0 ≤ coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1))
        (-(b : ℤ) - 1) := by
      rw [he]; nlinarith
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
    simp only [Ds, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, true_or,
      or_true]
    have hs : (T + b + 1 + (-(b : ℤ) - 1)).negOnePow = T.negOnePow := by congr 1; ring
    have hT : 0 ≤ T := by
      by_contra h
      push Not at h
      nlinarith
    have hTT : 0 ≤ T * ((2 * k + 1) * (T + 1) - 2 * ℓ) :=
      mul_nonneg hT (by nlinarith)
    have hE : 0 ≤ (2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1 := by nlinarith
    have he : coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1) (-(b : ℤ) - 1) =
        2 * a * b + b * (b + 1) + (a + b + 1) +
          ((2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1) - j := by
      rw [coneEs, ha]; ring
    have hc : 0 ≤ coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1)
        (-(b : ℤ) - 1) := by
      rw [he]; nlinarith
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
    simp only [Ds, bβ, hA, hb1, ↓reduceIte, false_and, and_false, mul_zero]

set_option maxHeartbeats 1000000 in
-- Three residue cases, each with several `simp` and `nlinarith` calls on large terms.
/-- The row with `X ≥ 0`: the term `−Q^{ab+b(b+1)/2+n/2}b_β(n − j − 2)`, `n = a + b + 1`. -/
lemma Ds_pos (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (a b : ℕ) :
    (Ds k j ℓ (2 * (2 * k + 2) * (b : ℤ) + (2 * k - 2 * j),
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) : K⟦X⟧) =
      -(X ^ (2 * a * b + b * (b + 1) + (a + b + 1)) * bβ k ℓ ((a : ℤ) + b + 1 - j - 2)) := by
  obtain ⟨T, r, hr0, hrP, hm⟩ : ∃ T r : ℤ, 0 ≤ r ∧ r < 2 * k + 1 ∧
      (a : ℤ) + b + 1 - j - 2 + 1 = (2 * k + 1) * T + r :=
    ⟨_, _, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.mul_ediv_add_emod _ _).symm⟩
  have ha : (a : ℤ) = (2 * k + 1) * T + r + j - b := by linarith
  have hX : (2 * (2 * k + 2) * (b : ℤ) + (2 * k - 2 * j)) % (2 * (2 * k + 2)) =
      2 * k - 2 * j := emod_of_eq b (by ring) (by omega) (by omega)
  have hn' : (2 * (2 * k + 2) * (b : ℤ) + (2 * k - 2 * j) - (2 * k - 2 * j)) /
      (2 * (2 * k + 2)) = b := ediv_of_eq (c := 0) b (by ring) le_rfl (by omega)
  have hpb : (0 : ℤ) ≤ 2 * (2 * k + 2) * b := by positivity
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hcone : |2 * (2 * k + 2) * (b : ℤ) + (2 * k - 2 * j)| <
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1 := by
    rw [abs_of_nonneg (by omega)]; linarith
  have hab0 : (0 : ℤ) ≤ 2 * a * b + b * (b + 1) := by positivity
  have hb0 : (0 : ℤ) ≤ b := by positivity
  have hPne : (2 * (k : ℤ) + 1) ≠ 0 := by positivity
  by_cases hrℓ : r = ℓ
  · subst hrℓ
    have hA : (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) % (2 * (2 * k + 1)) =
        2 * k + 1 + 2 * ℓ := emod_of_eq (T + b) (by rw [ha]; ring) (by omega) (by omega)
    have hν : νg k ℓ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) =
        -(T + b + 1) := by
      have h1 : ¬ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) %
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
    simp only [Ds, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, or_true,
      true_or]
    have hs : ((-(T + b + 1) + (b : ℤ)).negOnePow : K⟦X⟧) = -(T.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (T + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have hE : 0 ≤ (2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1 := by
      rcases le_or_gt 0 T with h | h
      · nlinarith
      · nlinarith
    have he : coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1)) (b : ℤ) =
        2 * a * b + b * (b + 1) + (a + b + 1) + ((2 * k + 1) * T ^ 2 + 2 * T * ℓ + ℓ - 1) - j := by
      rw [coneEs, ha]; ring
    have key : 0 ≤ (T + 1) * ((2 * k + 1) * T + 2 * ℓ) := by
      rcases le_or_gt 0 T with h | h
      · positivity
      · nlinarith
    have hc : 0 ≤ coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (-(T + b + 1)) (b : ℤ) := by
      rw [he, ha]; nlinarith
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg hE, Int.toNat_of_nonneg hc, he]
    ring
  by_cases hrℓ' : r = 2 * k + 1 - ℓ
  · subst hrℓ'
    have hA : (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) % (2 * (2 * k + 1)) =
        2 * k + 1 - 2 * ℓ := emod_of_eq (T + b + 1) (by rw [ha]; ring) (by omega) (by omega)
    have hν : νg k ℓ (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) =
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
    simp only [Ds, bβ, hX, hA, hcone, hν, hn', hb1, hb2, hb3, ↓reduceIte, true_and, true_or,
      or_true]
    have hs : ((T + b + 1 + (b : ℤ)).negOnePow : K⟦X⟧) = -(T.negOnePow : K⟦X⟧) := by
      rw [(Int.negOnePow_eq_iff _ (T + 1)).2 (by rw [Int.even_iff]; omega), Int.negOnePow_succ]
      push_cast; ring
    have hE : 0 ≤ (2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1 := by
      rcases le_or_gt (T + 1) 0 with h | h
      · nlinarith
      · nlinarith
    have he : coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1) (b : ℤ) =
        2 * a * b + b * (b + 1) + (a + b + 1) +
          ((2 * k + 1) * (T + 1) ^ 2 - 2 * (T + 1) * ℓ + ℓ - 1) - j := by
      rw [coneEs, ha]; ring
    have key : 0 ≤ (T + 1) * ((2 * k + 1) * (T + 1) + 2 * k + 1 - 2 * ℓ) := by
      rcases le_or_gt 0 (T + 1) with h | h
      · have : (0 : ℤ) ≤ 2 * k + 1 - 2 * ℓ := by omega
        have : (0 : ℤ) ≤ (2 * k + 1) * (T + 1) := by positivity
        exact mul_nonneg h (by linarith)
      · nlinarith
    have hc : 0 ≤ coneEs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) (T + b + 1) (b : ℤ) := by
      rw [he, ha]; nlinarith
    rw [hs, neg_mul, mul_left_comm, ← pow_add]
    congr 3
    zify
    rw [Int.toNat_of_nonneg hE, Int.toNat_of_nonneg hc, he]
    ring
  · have hb1 : ¬ (((a : ℤ) + b + 1 - j - 2 + 1) % (2 * k + 1) = ℓ ∨
        ((a : ℤ) + b + 1 - j - 2 + 1) % (2 * k + 1) = 2 * k + 1 - ℓ) := by
      rw [emod_of_eq T (by linarith) hr0 hrP]; omega
    have hA : ¬ ((2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) %
        (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        (2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1) % (2 * (2 * k + 1)) =
          2 * k + 1 + 2 * ℓ) := by
      rcases lt_or_ge (2 * r) (2 * k + 1) with h | h
      · rw [emod_of_eq (T + b) (c := 2 * r + 2 * k + 1) (by rw [ha]; ring) (by omega)
          (by omega)]; omega
      · rw [emod_of_eq (T + b + 1) (c := 2 * r - 2 * k - 1) (by rw [ha]; ring) (by omega)
          (by omega)]; omega
    simp only [Ds, bβ, hA, hb1, ↓reduceIte, false_and, and_false, mul_zero, neg_zero]

/-! ## Folding the quadrant onto the cone -/

/-- The two families of the double sum: `Q^{ab+b(b+1)/2+n/2}b_β(n + j)` (left) and
`−Q^{ab+b(b+1)/2+n/2}b_β(n − j − 2)` (right), `n = a + b + 1`. -/
noncomputable def fams (k j ℓ : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → K⟦X⟧
  | .inl q => X ^ (2 * q.1 * q.2 + q.2 * (q.2 + 1) + (q.1 + q.2 + 1)) *
      bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j)
  | .inr q => -(X ^ (2 * q.1 * q.2 + q.2 * (q.2 + 1) + (q.1 + q.2 + 1)) *
      bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2))

/-- The point `(X, |Y|)` of a term of the double sum (the table of v198). -/
def ψs (k j : ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℤ × ℤ
  | .inl (a, b) => (-(2 * (2 * k + 2) * (b : ℤ) + (2 * k + 2) + 2 * j + 2),
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k + 3) + 2 * j + 2)
  | .inr (a, b) => (2 * (2 * k + 2) * (b : ℤ) + (2 * k - 2 * j),
      2 * (a : ℤ) + 2 * (2 * k + 2) * b + (2 * k - 2 * j) + 1)

lemma Ds_ψs (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k)
    (x : (ℕ × ℕ) ⊕ (ℕ × ℕ)) : (Ds k j ℓ (ψs k j x) : K⟦X⟧) = fams k j ℓ x := by
  rcases x with ⟨a, b⟩ | ⟨a, b⟩
  · exact Ds_neg k j ℓ hj hℓ1 hℓ a b
  · exact Ds_pos k j ℓ hj hℓ1 hℓ a b

lemma ψs_injective (k j : ℕ) (hj : j ≤ k) : Function.Injective (ψs k j) := by
  have hp : (0 : ℤ) < 2 * (2 * k + 2) := by positivity
  have hj' : (j : ℤ) ≤ k := by exact_mod_cast hj
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h <;>
    simp only [ψs, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
  · have e1 : (b : ℤ) = b' := by
      have : 2 * (2 * (k : ℤ) + 2) * ((b : ℤ) - b') = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [exact absurd h hp.ne'; linarith]
    have e2 : (a : ℤ) = a' := by rw [e1] at h2; linarith
    rw [show a = a' by exact_mod_cast e2, show b = b' by exact_mod_cast e1]
  · have : (0 : ℤ) ≤ 2 * (2 * k + 2) * (b : ℤ) := by positivity
    have : (0 : ℤ) ≤ 2 * (2 * k + 2) * (b' : ℤ) := by positivity
    linarith
  · have : (0 : ℤ) ≤ 2 * (2 * k + 2) * (b : ℤ) := by positivity
    have : (0 : ℤ) ≤ 2 * (2 * k + 2) * (b' : ℤ) := by positivity
    linarith
  · have e1 : (b : ℤ) = b' := by
      have : 2 * (2 * (k : ℤ) + 2) * ((b : ℤ) - b') = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [exact absurd h hp.ne'; linarith]
    have e2 : (a : ℤ) = a' := by rw [e1] at h2; linarith
    rw [show a = a' by exact_mod_cast e2, show b = b' by exact_mod_cast e1]

lemma Ds_ne_zero {k j ℓ : ℕ} {q : ℤ × ℤ} (h : (Ds k j ℓ q : K⟦X⟧) ≠ 0) :
    q.1 % (2 * (2 * k + 2)) = 2 * k - 2 * j ∧
      (q.2 % (2 * (2 * k + 1)) = 2 * k + 1 - 2 * ℓ ∨
        q.2 % (2 * (2 * k + 1)) = 2 * k + 1 + 2 * ℓ) ∧ |q.1| < q.2 := by
  by_contra h'
  exact h (by simp only [Ds, h', ↓reduceIte])

lemma Ds_range (k j ℓ : ℕ) (hj : j ≤ k) (q : ℤ × ℤ) (h : (Ds k j ℓ q : K⟦X⟧) ≠ 0) :
    q ∈ Set.range (ψs k j) := by
  obtain ⟨X', A⟩ := q
  obtain ⟨h1, h2, h3⟩ := Ds_ne_zero h
  simp only at h1 h2 h3
  obtain ⟨q1, e, he, hA⟩ := A_form h2
  have hX := (Int.mul_ediv_add_emod X' (2 * (2 * k + 2))).symm
  rw [h1] at hX
  set q0 := X' / (2 * (2 * k + 2))
  have hj' : (j : ℤ) ≤ k := by exact_mod_cast hj
  rcases le_or_gt 0 q0 with hq | hq
  · -- `X ≥ 0`: the right row with `b = q0`
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = q0 := ⟨_, Int.toNat_of_nonneg hq⟩
    have hXp : 0 ≤ X' := by rw [hX]; nlinarith
    rw [abs_of_nonneg hXp] at h3
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (2 * k + 1) * q1 + e + j - (2 * k + 2) * b :=
      ⟨_, Int.toNat_of_nonneg (by rw [hX, hA, ← hb] at h3; linarith)⟩
    refine ⟨.inr (a, b), ?_⟩
    simp only [ψs, Prod.mk.injEq]
    constructor
    · rw [hX, hb]
    · rw [hA, ha]; ring
  · -- `X < 0`: the left row with `b = −q0 − 1`
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -q0 - 1 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have hq' : q0 = -b - 1 := by omega
    have hXn : X' < 0 := by rw [hX, hq']; nlinarith
    rw [abs_of_neg hXn] at h3
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = (2 * k + 1) * q1 + e - 2 - j - (2 * k + 2) * b :=
      ⟨_, Int.toNat_of_nonneg (by rw [hX, hA, hq'] at h3; linarith)⟩
    refine ⟨.inl (a, b), ?_⟩
    simp only [ψs, Prod.mk.injEq]
    constructor
    · rw [hX, hq']; ring
    · rw [hA, ha]; ring

/-- The point `(X, |Y|)` of the cone point `(ν, n′)`. -/
def ρs (k j ℓ : ℕ) (q : ℤ × ℤ) : ℤ × ℤ :=
  (2 * (2 * k + 2) * q.2 + (2 * k - 2 * j), |2 * (2 * k + 1) * q.1 + (2 * k + 1 - 2 * ℓ)|)

lemma ρs_injective (k j ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) : Function.Injective (ρs k j ℓ) := by
  rintro ⟨ν, n'⟩ ⟨μ, m'⟩ h
  simp only [ρs, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hp : (0 : ℤ) < 2 * (2 * k + 2) := by positivity
  have hℓ' : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓ'' : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have e1 : n' = m' := by
    have : 2 * (2 * (k : ℤ) + 2) * (n' - m') = 0 := by linarith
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

/-- `X` is even and `Y` odd, so no cone point lies on the edge `|X| = |Y|`. -/
lemma abs_ne_abs (k j ℓ : ℕ) (ν n' : ℤ) :
    |2 * (2 * k + 2) * n' + (2 * (k : ℤ) - 2 * j)| ≠
      |2 * (2 * k + 1) * ν + (2 * (k : ℤ) + 1 - 2 * ℓ)| := by
  intro h
  rcases abs_eq_abs.1 h with h | h
  · have h' : 2 * ((2 * k + 2) * n' + k - j - ((2 * k + 1) * ν + k - ℓ)) = 1 := by linarith
    generalize (2 * k + 2) * n' + k - j - ((2 * k + 1) * ν + k - ℓ) = x at h'
    omega
  · have h' : 2 * ((2 * k + 2) * n' + k - j + ((2 * k + 1) * ν + k - ℓ)) = -1 := by linarith
    generalize (2 * k + 2) * n' + k - j + ((2 * k + 1) * ν + k - ℓ) = x at h'
    omega

lemma Ds_ρs (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (q : ℤ × ℤ) :
    (Ds k j ℓ (ρs k j ℓ q) : K⟦X⟧) =
      X ^ j * coneTs k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) q := by
  obtain ⟨ν, n'⟩ := q
  have hX : (2 * (2 * k + 2) * n' + (2 * (k : ℤ) - 2 * j)) % (2 * (2 * k + 2)) =
      2 * k - 2 * j := emod_of_eq n' (by ring) (by omega) (by omega)
  have hn : (2 * (2 * k + 2) * n' + (2 * (k : ℤ) - 2 * j) - (2 * k - 2 * j)) /
      (2 * (2 * k + 2)) = n' := ediv_of_eq (c := 0) n' (by ring) le_rfl (by omega)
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
  have hne := abs_ne_abs k j ℓ ν n'
  simp only [Ds, ρs, coneTs, hX, hn, hA, hν, true_and]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h, h.le, ↓reduceIte, one_mul, pow_add]
    ring
  · simp only [not_lt.2 h.le, not_le.2 h, ↓reduceIte, mul_zero]

lemma Ds_off (k j ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (q : ℤ × ℤ) (hq : q ∉ Set.range (ρs k j ℓ)) :
    (Ds k j ℓ q : K⟦X⟧) = 0 := by
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := Ds_ne_zero hne
  obtain ⟨X', A⟩ := q
  simp only at h1 h2 h3
  have hA0 : 0 ≤ A := (abs_nonneg _).trans h3.le
  have hX := (Int.mul_ediv_add_emod X' (2 * (2 * k + 2))).symm
  rw [h1] at hX
  have hA := (Int.mul_ediv_add_emod A (2 * (2 * k + 1))).symm
  refine hq ⟨(νg k ℓ A, (X' - (2 * k - 2 * j)) / (2 * (2 * k + 2))), ?_⟩
  have hn : (X' - (2 * k - 2 * j)) / (2 * (2 * k + 2)) = X' / (2 * (2 * k + 2)) :=
    ediv_of_eq (c := 0) _ (by linarith) le_rfl (by omega)
  simp only [ρs, Prod.mk.injEq, hn]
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

/-- The folding: if the two families of the double sum have the sum `S`, the cone sum is summable
and `S = Q^{j/2}·𝒩⁻_{(α,β)}`. -/
theorem folds (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) {S : K⟦X⟧}
    (h : HasSum (fams k j ℓ) S) :
    Summable (coneTs (K := K) k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ)) ∧
      S = X ^ j * NminusS k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) := by
  have h1 : HasSum (Ds (K := K) k j ℓ) S := by
    rw [← (ψs_injective k j hj).hasSum_iff fun q hq ↦ by
      by_contra hne; exact hq (Ds_range k j ℓ hj q hne)]
    convert h using 1
    exact funext (Ds_ψs k j ℓ hj hℓ1 hℓ)
  have h4 : HasSum (fun q ↦ X ^ j *
      coneTs (K := K) k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ) q) S := by
    rw [← (ρs_injective k j ℓ hℓ1 hℓ).hasSum_iff fun q hq ↦ Ds_off k j ℓ hℓ1 q hq] at h1
    convert h1 using 1
    exact funext fun q ↦ (Ds_ρs k j ℓ hj hℓ1 hℓ q).symm
  have hs : Summable (coneTs (K := K) k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ)) :=
    summable_of_X_pow_mul j h4.summable
  refine ⟨hs, ?_⟩
  rw [← h4.tsum_eq, NminusS, hs.tsum_mul_left]

lemma summable_rows (g : ℕ × ℕ → K⟦X⟧) :
    Summable fun q : ℕ × ℕ ↦
      (X : K⟦X⟧) ^ (2 * q.1 * q.2 + q.2 * (q.2 + 1) + (q.1 + q.2 + 1)) * g q :=
  summable_of_dvd' tendsto_add_cofinite fun q ↦
    (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

/-- **Lemma P211** (v198): for `P = 2k + 1 ≥ 3`, `p = P + 1`, `0 ≤ j ≤ k`, `α = P − 1 − 2j` and
`β = P − 2ℓ` (`1 ≤ ℓ ≤ k`, that is `β` odd with `1 ≤ β ≤ P − 2`),
`Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+b(b+1)/2+n/2}·(b_β(n + j) − b_β(n − j − 2))`,
`n = a + b + 1`, the cone sum of `(p, P)`.

Scope: in `K[[s]]`, `Q = s²`, over any field `K`; `𝒩⁻` for `(p, P) = (2k + 2, 2k + 1)` as `tsum`
over `(ν, n′) ∈ ℤ²` (`NminusS`, summable), `b_β` as in Lemma P134 (`bβ`, the exponent written
as `((m + 1)² − ℓ²)/P + ℓ − 1`); the double sum as `HasSum` over `ℕ × ℕ`. The table is the
injection `ψs` into the points `(X, |Y|)`, `ρs` the map from `(ν, n′)`; no point of the cone lies
on its edge (`abs_ne_abs`), so the weight `½` never occurs and `2 ≠ 0` is not needed. The case
`P = 3` is also `lemmaP211_P3` (`MockTheta/LemmaP211.lean`).

[formalises: v198 Lemma P211] -/
theorem lemmaP211 (k j ℓ : ℕ) (hj : j ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) :
    HasSum (fun q : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * q.1 * q.2 + q.2 * (q.2 + 1) + (q.1 + q.2 + 1)) *
      (bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j) - bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2)))
      (X ^ j * NminusS k (2 * k - 2 * j) (2 * k + 1 - 2 * ℓ)) := by
  have hl : Summable (fams (K := K) k j ℓ ∘ Sum.inl) :=
    summable_rows fun q ↦ bβ k ℓ ((q.1 : ℤ) + q.2 + 1 + j)
  have hr : Summable (fams (K := K) k j ℓ ∘ Sum.inr) := by
    convert summable_rows (K := K) fun q ↦ -bβ k ℓ ((q.1 : ℤ) + q.2 + 1 - j - 2) using 1
    funext q
    simp only [Function.comp_apply, fams]
    ring
  rw [← (folds k j ℓ hj hℓ1 hℓ (hl.hasSum.sum hr.hasSum)).2]
  convert hl.hasSum.add hr.hasSum using 1
  funext q
  simp only [Function.comp_apply, fams]
  ring

end MockTheta.RS
