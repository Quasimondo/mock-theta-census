module

public import Mathlib.Tactic

/-!
# v105 Lemma P85: an isometry of two ternary forms
-/

@[expose] public section

namespace MockTheta.K105

/-- The map of Lemma P85: `(M, Y, X) ↦ (S, Y′, X′)` with `Y′ = M − 3(X − Y)/2`,
`X′ = 5(X − Y)/2 − M`, `S = (7Y − 5X)/2`. -/
def kf_fwd (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((7 * v.2.1 - 5 * v.2.2) / 2, v.1 - 3 * (v.2.2 - v.2.1) / 2, 5 * (v.2.2 - v.2.1) / 2 - v.1)

/-- The inverse: `M = (5Y′ + 3X′)/2`, `Y = S + 5(Y′ + X′)/2`, `X = S + 7(Y′ + X′)/2`. -/
def kf_bwd (w : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((5 * w.2.1 + 3 * w.2.2) / 2, w.1 + 5 * (w.2.1 + w.2.2) / 2, w.1 + 7 * (w.2.1 + w.2.2) / 2)

/-- The matrix of `kf_fwd` in the coordinates `(M, Y, X) ↦ (S, Y′, X′)`. -/
def kf_mat : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 7 / 2, -5 / 2; 1, 3 / 2, -3 / 2; -1, -5 / 2, 5 / 2]

/-- **Lemma P85** (v105): with `Y′ = M − 3(X − Y)/2`, `X′ = 5(X − Y)/2 − M`, `S = (7Y − 5X)/2`,
`14M² + 21Y² − 15X² = 6S² + 35Y′² − 21X′²` and `Y − X = −(Y′ + X′)`; the inverse is
`M = (5Y′ + 3X′)/2`, `Y = S + 5(Y′ + X′)/2`, `X = S + 7(Y′ + X′)/2`, and the determinant is `±1`.

Scope: over `ℚ`; the map is `kf_fwd`, its inverse `kf_bwd`, its matrix `kf_mat` (determinant
`−1`). The remarks after the lemma (the supports of the two lattice measures) are verified only
in the text and are not part of the statement.

[formalises: v105 Lemma P85] -/
theorem lemmaP85 :
    (∀ M Y X : ℚ, let w := kf_fwd (M, Y, X)
      14 * M ^ 2 + 21 * Y ^ 2 - 15 * X ^ 2 = 6 * w.1 ^ 2 + 35 * w.2.1 ^ 2 - 21 * w.2.2 ^ 2 ∧
      Y - X = -(w.2.1 + w.2.2)) ∧
    (∀ v, kf_bwd (kf_fwd v) = v) ∧ (∀ w, kf_fwd (kf_bwd w) = w) ∧
    (∀ v : ℚ × ℚ × ℚ, kf_fwd v = (kf_mat.mulVec ![v.1, v.2.1, v.2.2] 0,
      kf_mat.mulVec ![v.1, v.2.1, v.2.2] 1, kf_mat.mulVec ![v.1, v.2.1, v.2.2] 2)) ∧
    kf_mat.det = -1 := by
  refine ⟨fun M Y X ↦ ⟨?_, ?_⟩, fun v ↦ ?_, fun w ↦ ?_, fun v ↦ ?_, ?_⟩
  · simp only [kf_fwd]; ring
  · simp only [kf_fwd]; ring
  · obtain ⟨M, Y, X⟩ := v
    simp only [kf_fwd, kf_bwd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · obtain ⟨S, Y', X'⟩ := w
    simp only [kf_fwd, kf_bwd, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · obtain ⟨M, Y, X⟩ := v
    simp only [kf_fwd, kf_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Prod.mk.injEq,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [kf_mat, Matrix.det_fin_three]
    simp
    norm_num

end MockTheta.K105
