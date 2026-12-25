module

public import MockTheta.K142T137
public import MockTheta.M29
import Mathlib.Tactic

/-!
# v143 Theorem 140 (b): the weights of v141 are finitized characters at `1/Q`

For `k = 4`: `K(i, 0) = X̃_{2i}(1, 1)`, `J(i, 0) = −X̃_{2i}(1, 3)`, `U_i = X̃_{2i+1}(1, 2)`,
`V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4)`, by the reflections of Theorems 131, 132 and Theorem 137 (a),
as in the text; and Observation M29 (a) for `k = 4` (`m29a`).
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

variable {K : Type*} [Field K]

lemma kf_w1 (Q : K) (hQ : Q ≠ 0) (i : ℕ) : kf_K Q i 0 = kf_X Q⁻¹ (2 * i) 1 1 := by
  have hQ' := inv_ne_zero hQ
  rw [kf_thm131d Q hQ, Nat.cast_zero, (kf_thm131b Q⁻¹ hQ' le_rfl i).1, ← (kf_thm137a Q⁻¹ hQ' i).1]
  have hJ : kf_Jm Q⁻¹ 0 0 = 0 := by
    have := kf_relA Q⁻¹ hQ' (i := 0) (by norm_num)
    rw [kf_K00, kf_K01] at this
    linear_combination this
  rw [kf_K00, hJ]
  ring

lemma kf_w2 (Q : K) (hQ : Q ≠ 0) (i : ℕ) : kf_Jm Q i 0 = -kf_X Q⁻¹ (2 * i) 1 3 := by
  have hQ' := inv_ne_zero hQ
  have hA := kf_relA Q hQ (i := i) (by omega)
  have hJ0 : kf_Jm Q⁻¹ 0 0 = 0 := by
    have := kf_relA Q⁻¹ hQ' (i := 0) (by norm_num)
    rw [kf_K00, kf_K01] at this
    linear_combination this
  have hJ1 : kf_Jm Q⁻¹ 1 0 = -1 := by
    have := kf_relA Q⁻¹ hQ' (i := 1) (by norm_num)
    rw [kf_K10, kf_K11] at this
    linear_combination this
  have h0 := kf_thm131d Q hQ i 0
  have h1 := kf_thm131d Q hQ i 1
  have e0 := (kf_thm131b Q⁻¹ hQ' (i := 0) le_rfl i).1
  have e1 := (kf_thm131b Q⁻¹ hQ' (i := 1) (by norm_num) i).1
  push_cast at h0 h1 e0 e1 hA
  rw [kf_K00, hJ0] at e0
  rw [kf_K10, hJ1] at e1
  rw [← (kf_thm137a Q⁻¹ hQ' i).2.1]
  linear_combination hA - h1 + h0 - e1 + e0

lemma kf_w3 (Q : K) (hQ : Q ≠ 0) (i : ℕ) : kf_Ko Q i 0 = kf_X Q⁻¹ (2 * i + 1) 1 2 := by
  have hQ' := inv_ne_zero hQ
  rw [kf_thm132d Q hQ, Nat.cast_zero, (kf_thm132b Q⁻¹ hQ' le_rfl i).1,
    ← (kf_thm137a Q⁻¹ hQ' i).2.2.2.2.1]
  rw [kf_Ko00, kf_Ko01]
  ring

lemma kf_w4 (Q : K) (hQ : Q ≠ 0) (i : ℕ) :
    kf_Ko Q i 1 - (1 + Q) * kf_Ko Q i 0 = kf_X Q⁻¹ (2 * i + 1) 1 4 := by
  have hQ' := inv_ne_zero hQ
  have h0 := kf_thm132d Q hQ i 0
  have h1 := kf_thm132d Q hQ i 1
  have e0 := (kf_thm132b Q⁻¹ hQ' (i := 0) le_rfl i).1
  have e1 := (kf_thm132b Q⁻¹ hQ' (i := 1) (by norm_num) i).1
  push_cast at h0 h1 e0 e1
  rw [kf_Ko00, kf_Ko01] at e0
  rw [kf_Ko10, kf_Ko11 Q⁻¹ hQ', inv_inv] at e1
  rw [← (kf_thm137a Q⁻¹ hQ' i).2.2.2.2.2.1, h0, h1, e0, e1]
  field_simp
  ring

/-- **Theorem 140 (b)** (v143), the weights: for `k = 4` and all `i ≥ 0`,
`K(i, 0) = X̃_{2i}(1, 1)`, `J(i, 0) = −X̃_{2i}(1, 3)`, `U_i = X̃_{2i+1}(1, 2)`,
`V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4)`.

Scope: over a field `K` with `Q ≠ 0`; `K(i, m)`, `J(i, m)` are `kf_K`, `kf_Jm` (v137),
`U_i = K°(i, 0)` and `V_i = K°(i, 1)` are `kf_Ko Q i 0`, `kf_Ko Q i 1` (v138, Theorem 132 (c)),
`X̃_L(r, s)` is `kf_X Q⁻¹ L r s`. Tagged with M29 (a) for `k = 4` in `kf_theorem140_b` below. -/
theorem theorem140_b_weights (Q : K) (hQ : Q ≠ 0) (i : ℕ) :
    kf_K Q i 0 = kf_X Q⁻¹ (2 * i) 1 1 ∧ kf_Jm Q i 0 = -kf_X Q⁻¹ (2 * i) 1 3 ∧
      kf_Ko Q i 0 = kf_X Q⁻¹ (2 * i + 1) 1 2 ∧
      kf_Ko Q i 1 - (1 + Q) * kf_Ko Q i 0 = kf_X Q⁻¹ (2 * i + 1) 1 4 :=
  ⟨kf_w1 Q hQ i, kf_w2 Q hQ i, kf_w3 Q hQ i, kf_w4 Q hQ i⟩

end MockTheta.K4

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- **Theorem 140 (b)** (v143), Observation M29 (a) for `k = 4` and the four weights: for all
`1 ≤ ℓ ≤ 4`, `s`, `κ`, M29 (a) holds, and `K(i, 0) = X̃_{2i}(1, 1)`, `J(i, 0) = −X̃_{2i}(1, 3)`,
`U_i = X̃_{2i+1}(1, 2)`, `V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4)`.

Scope: M29 (a) in `K((s))`, `Q = s²`, over any field, as `M29a K 2 ℓ` (proved for every `k` by
`m29a`, Theorem 143 of v146, not by Theorems 136, 137 as in the text); the weights over any field
with `Q ≠ 0` as in `theorem140_b_weights`. The closed forms of the monomials `η_{ℓ,ρ}` of
Observation M28 are not formalised.

[formalises: v143 Theorem 140 (b, M29 (a) for k = 4 and the four weights)] -/
theorem kf_theorem140_b :
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → M29a K 2 ℓ) ∧
    ∀ (F : Type*) [Field F] (Q : F), Q ≠ 0 → ∀ i : ℕ,
      K4.kf_K Q i 0 = K4.kf_X Q⁻¹ (2 * i) 1 1 ∧ K4.kf_Jm Q i 0 = -K4.kf_X Q⁻¹ (2 * i) 1 3 ∧
      K4.kf_Ko Q i 0 = K4.kf_X Q⁻¹ (2 * i + 1) 1 2 ∧
      K4.kf_Ko Q i 1 - (1 + Q) * K4.kf_Ko Q i 0 = K4.kf_X Q⁻¹ (2 * i + 1) 1 4 :=
  ⟨fun ℓ h1 h4 ↦ m29a 2 ℓ h1 h4, fun _ _ Q hQ i ↦ K4.theorem140_b_weights Q hQ i⟩

end MockTheta.V152
