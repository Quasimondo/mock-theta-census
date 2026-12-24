module

public import MockTheta.Corollary75
import Mathlib.Tactic

/-!
# v190 Lemma P193: the fields of the coefficients and `a_j = α_j`, `b_j = β_j`

Both parts follow from the v213 results: (i) from Corollary 76 (the parity of the fields),
(ii) for every `j` from Corollary 75 (a).
-/

@[expose] public section

open Complex Real

namespace MockTheta.RK

open MockTheta.V213 MockTheta.V190

lemma rk_P193_i (j : ℕ) :
    (∃ c e : ℚ, aP j = c + e * ((√5 : ℝ) : ℂ)) ∧
      ∃ c e : ℚ, bP j = c + e * (((√3 : ℝ) : ℂ) * I) := by
  obtain ⟨hev, hod⟩ := corollary76_fields j
  rcases Nat.even_or_odd j with h | h
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hev h
    exact ⟨⟨a, 0, by rw [ha]; simp⟩, ⟨b, 0, by rw [hb]; simp⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hod h
    exact ⟨⟨0, a, by rw [ha]; simp⟩, ⟨0, b, by rw [hb]; simp⟩⟩

/-- **Lemma P193** (v190), whole: (i) `a_j ∈ ℚ(√5)` and `b_j ∈ ℚ(√−3)` for every `j`; (ii)
`a_j = α_j` and `b_j = β_j`.

[formalises: v190 Lemma P193]

Scope: `a_j`, `b_j` are the coefficients of Lemma P192 of v190 (`V190.aP`, `V190.bP`); membership
in `ℚ(√5)`, `ℚ(√−3)` as `c + e·√5`, `c + e·i√3` with `c, e ∈ ℚ`. (ii) is stated for every `j`
(the text checks `j ≤ 20` by computer and refers to v213 for every `j`), with `α_j`, `β_j` in the
form of v213 (`alphaN`, `betaN`, through the recipe (S)), not as the output of
`psi_star/v45/formal.py`. -/
theorem lemmaP193 :
    (∀ j : ℕ, (∃ c e : ℚ, aP j = c + e * ((√5 : ℝ) : ℂ)) ∧
      ∃ c e : ℚ, bP j = c + e * (((√3 : ℝ) : ℂ) * I)) ∧
    (aP = alphaN ∧ bP = betaN) :=
  ⟨rk_P193_i, corollary75_a⟩

end MockTheta.RK
