module

public import QSeries.ClassNumber.ConeCount
import Mathlib.Tactic

/-!
# Popa–Zagier's Hecke element: pointwise identities

Popa and Zagier (*An elementary proof of the Eichler–Selberg trace formula*, eq. (14)–(16))
introduce an element `T̃ = Σ c(M) M` of the rational group ring of integer matrices whose
coefficients are weighted indicators of linear inequalities in the entries of
`M = [[a, b], [c, d]]` (`heckeW`). Everything here is a pointwise identity between such functions
of four integers (no determinant condition); the sums over matrices of determinant `n` are taken
in `HeckeTrace`.

All functions are symmetrised under `M ↦ −M` (`symm4`), so that left and right multiplication by
`S = [[0, −1], [1, 0]]` and `U = [[1, −1], [1, 0]]` (which satisfy `S² = U³ = −1`) act on them.

* `heckeW_eq_F`: `T̃ = −F − U F S − U² F + T₁(1 − S)` (their first equation (16));
* `heckeW_eq_G`: `T̃ = −G − S G U + T₁(1 − U) + J(1 − U)/12` (their second equation (16));
* `heckeW_eq_E`: `T̃ = −E + H + X − S X S + Y − U² Y U + Z − U² Z U` (their (14) = (15)), with `E`
  the elliptic matrices with fixed point in the fundamental domain `0 ≤ Re z ≤ 1/2, |z − 1| ≥ 1`
  and `H` the split hyperbolic matrices `[[a, b], [0, d]]`, `0 ≤ b ≤ d − a`;
* `symm4_pzE_eq`: `E` is the half-reduced weight `triW` of `ConeCount` at the reflection of `M`
  plus `triW` at `S⁻¹ M S`;
* `heckeW_axis`: the value of `T̃(M) − T̃(S⁻¹M)` on matrices `[[a, β], [0, d]]`.

The weights follow Popa–Zagier: `1` in the interior, `1/2` when one inequality of a chain is an
equality, `1/4`, `1/3`, `1/6` when two are (independent, overlapping, nested).
-/

@[expose] public section

namespace QSeries.ClassNumber

/-- The weight of `x ≤ y`: `1` if strict, `1/2` if equal, `0` otherwise. -/
def pzW2 (x y : ℤ) : ℚ := if x < y then 1 else if x = y then 1 / 2 else 0

/-- The weight of a chain `x ≤ y ≤ z` (`1/6` if both are equalities). -/
def pzW3 (x y z : ℤ) : ℚ :=
  if x ≤ y ∧ y ≤ z then (if x = y ∧ y = z then 1 / 6 else if x = y ∨ y = z then 1 / 2 else 1)
  else 0

/-- The weight of a chain `x ≤ y ≤ z ≤ u` (`1/6` for two adjacent equalities, `1/4` for
`x = y`, `z = u`). -/
def pzW4 (x y z u : ℤ) : ℚ :=
  if x ≤ y ∧ y ≤ z ∧ z ≤ u then
    (if (x = y ∧ y = z) ∨ (y = z ∧ z = u) then 1 / 6 else if x = y ∧ z = u then 1 / 4
      else if x = y ∨ y = z ∨ z = u then 1 / 2 else 1)
  else 0

/-- The weight of `x ≤ y`, `x ≤ z` (`1/3` if both are equalities). -/
def pzWV (x y z : ℤ) : ℚ :=
  if x ≤ y ∧ x ≤ z then (if x = y ∧ x = z then 1 / 3 else if x = y ∨ x = z then 1 / 2 else 1)
  else 0

/-- `T₁ = ⟨a − d ≤ −b ≤ c; 0 ≤ c < a⟩`. -/
def pzT1 (a b c d : ℤ) : ℚ := if 0 ≤ c ∧ c < a then pzW3 (a - d) (-b) c else 0

/-- `T₃ = ⟨0 ≤ a − d ≤ c ≤ −b; a ≤ 0 < c⟩`. -/
def pzT3 (a b c d : ℤ) : ℚ := if a ≤ 0 ∧ 0 < c then pzW4 0 (a - d) c (-b) else 0

/-- `T₄ = ⟨0 ≤ a − d ≤ −b ≤ c; d ≤ 0 < −b⟩`. -/
def pzT4 (a b c d : ℤ) : ℚ := if d ≤ 0 ∧ 0 < -b then pzW4 0 (a - d) (-b) c else 0

/-- `E = ⟨0 ≤ a − d ≤ −b; a − d ≤ c; b < 0 < c⟩`: elliptic, fixed point in
`0 ≤ Re z ≤ 1/2`, `|z − 1| ≥ 1`. -/
def pzE (a b c d : ℤ) : ℚ :=
  if b < 0 ∧ 0 < c ∧ 0 ≤ a - d then (if a = d then 1 / 2 else 1) * pzWV (a - d) (-b) c else 0

/-- `H = ⟨a − d ≤ −b ≤ c; c = 0 < a⟩`. -/
def pzH (a b c d : ℤ) : ℚ := if c = 0 ∧ 0 < a then pzW3 (a - d) (-b) c else 0

/-- `X = ⟨0 ≤ a − d; −b ≤ c; b < 0 < d⟩`. -/
def pzX (a b c d : ℤ) : ℚ := if b < 0 ∧ 0 < d then pzW2 0 (a - d) * pzW2 (-b) c else 0

/-- `Y = ⟨a − d ≤ −b ≤ c; 0 < c < a⟩`. -/
def pzY (a b c d : ℤ) : ℚ := if 0 < c ∧ c < a then pzW3 (a - d) (-b) c else 0

/-- `Z = ⟨a − d ≤ c ≤ −b; 0 < a, 0 < c⟩`. -/
def pzZ (a b c d : ℤ) : ℚ := if 0 < a ∧ 0 < c then pzW3 (a - d) c (-b) else 0

/-- `F = ⟨0 ≤ a − d ≤ c; a − d ≤ −b; d ≤ b < 0 < c⟩`. -/
def pzF (a b c d : ℤ) : ℚ :=
  if d ≤ b ∧ b < 0 ∧ 0 < c ∧ 0 ≤ a - d then (if a = d then 1 / 2 else 1) * pzWV (a - d) c (-b)
  else 0

/-- `G = ⟨0 ≤ a − d ≤ c; a − d ≤ −b; a ≤ −b − c; a ≤ 0, b < 0 < c⟩*` (weight `1/4` at
`a − d = c = −b` and at `a = d = −b − c`). -/
def pzG (a b c d : ℤ) : ℚ :=
  if a ≤ 0 ∧ b < 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ a - d ≤ -b ∧ a ≤ -b - c then
    (if (a - d = c ∧ c = -b) ∨ (a = d ∧ d = -b - c) then 1 / 4
      else if a = d ∨ a - d = c ∨ a - d = -b ∨ a = -b - c then 1 / 2 else 1)
  else 0

/-- `J = [a − d = c = −b; d ≤ 0 < a]`. -/
def pzJ (a b c d : ℤ) : ℚ := if a - d = c ∧ c = -b ∧ d ≤ 0 ∧ 0 < a then 1 else 0

/-- The symmetrisation `f(M) + f(−M)`. -/
def symm4 (f : ℤ → ℤ → ℤ → ℤ → ℚ) (a b c d : ℤ) : ℚ := f a b c d + f (-a) (-b) (-c) (-d)

lemma symm4_neg (f : ℤ → ℤ → ℤ → ℤ → ℚ) (a b c d : ℤ) :
    symm4 f (-a) (-b) (-c) (-d) = symm4 f a b c d := by
  simp only [symm4, neg_neg]; ring

/-- **Popa–Zagier's Hecke element** `T̃ = T₁ − T₁U − T₃ − T₄` (their (15)), symmetrised; the
coefficient of `T₁U` at `M` is `T₁(MU⁻¹)`, `MU⁻¹ = [[−b, a + b], [−d, c + d]]`. -/
def heckeW (a b c d : ℤ) : ℚ :=
  symm4 pzT1 a b c d - symm4 pzT1 (-b) (a + b) (-d) (c + d) - symm4 pzT3 a b c d -
    symm4 pzT4 a b c d

lemma heckeW_neg (a b c d : ℤ) : heckeW (-a) (-b) (-c) (-d) = heckeW a b c d := by
  have h := symm4_neg pzT1 (-b) (a + b) (-d) (c + d)
  rw [show -(a + b) = -a + -b by ring, show -(c + d) = -c + -d by ring] at h
  unfold heckeW
  rw [symm4_neg, symm4_neg, symm4_neg, h]

/-- Split the first `if` of the goal and recurse, after deciding every `if` whose condition
`omega` can settle; leaves are closed by `norm_num` or `omega`. -/
syntax "pz_tac" : tactic
macro_rules
  | `(tactic| pz_tac) => `(tactic|
      (try simp (disch := omega) only [ite_eq_left, ite_eq_right]
       first | done | (norm_num; done) | omega | (split <;> pz_tac)))

set_option maxHeartbeats 10000000 in
-- `pz_tac` visits every sign pattern of the linear forms involved
/-- **First equation (16).** `T̃ = −F − U F S − U² F + T₁(1 − S)`, where at `M` the terms are
`F(U⁻¹MS⁻¹)`, `F(U⁻²M)`, `T₁(MS⁻¹)`. -/
theorem heckeW_eq_F (a b c d : ℤ) :
    heckeW a b c d = -symm4 pzF a b c d - symm4 pzF d (-c) (d - b) (a - c) -
      symm4 pzF (a - c) (b - d) a b + symm4 pzT1 a b c d - symm4 pzT1 b (-a) d (-c) := by
  unfold heckeW symm4 pzT1 pzT3 pzT4 pzF pzW3 pzW4 pzWV
  pz_tac

set_option maxHeartbeats 10000000 in
-- `pz_tac` visits every sign pattern of the linear forms involved
/-- **Second equation (16).** `T̃ = −G − S G U + T₁(1 − U) + J(1 − U)/12`, where at `M` the
terms are `G(S⁻¹MU⁻¹)`, `T₁(MU⁻¹)`, `J(MU⁻¹)`. -/
theorem heckeW_eq_G (a b c d : ℤ) :
    heckeW a b c d = -symm4 pzG a b c d - symm4 pzG d (-c - d) (-b) (a + b) +
      symm4 pzT1 a b c d - symm4 pzT1 (-b) (a + b) (-d) (c + d) +
      (symm4 pzJ a b c d - symm4 pzJ (-b) (a + b) (-d) (c + d)) / 12 := by
  unfold heckeW symm4 pzT1 pzT3 pzT4 pzG pzJ pzW3 pzW4
  pz_tac

set_option maxHeartbeats 10000000 in
-- `pz_tac` visits every sign pattern of the linear forms involved
/-- **Popa–Zagier (14) = (15).** `T̃ = −E + H + X − S X S + Y − U² Y U + Z − U² Z U`, where at
`M` the conjugates are `X(SMS) = X([[−d, c], [b, −a]])` and
`Y(UMU⁻¹) = Y([[d − b, a + b − c − d], [−b, a + b]])`. -/
theorem heckeW_eq_E (a b c d : ℤ) :
    heckeW a b c d = -symm4 pzE a b c d + symm4 pzH a b c d + symm4 pzX a b c d -
      symm4 pzX (-d) c b (-a) + symm4 pzY a b c d -
      symm4 pzY (d - b) (a + b - c - d) (-b) (a + b) + symm4 pzZ a b c d -
      symm4 pzZ (d - b) (a + b - c - d) (-b) (a + b) := by
  unfold heckeW symm4 pzT1 pzT3 pzT4 pzE pzH pzX pzY pzZ pzW2 pzW3 pzW4 pzWV
  pz_tac

set_option maxHeartbeats 10000000 in
-- `pz_tac` visits every sign pattern of the linear forms involved
/-- `E` in terms of the half-reduced weight: `E(M) = χ⁻(refl M) + χ⁻(S⁻¹MS)`, with
`refl M = [[−a, b], [c, −d]]` and `S⁻¹MS = [[d, −c], [−b, a]]`. -/
theorem symm4_pzE_eq (a b c d : ℤ) :
    symm4 pzE a b c d = symm4 triW (-a) b c (-d) + symm4 triW d (-c) (-b) a := by
  unfold symm4 pzE triW halfWeight pzWV
  pz_tac

set_option maxHeartbeats 10000000 in
-- `pz_tac` visits every sign pattern of the linear forms involved
/-- On the axis `c = 0`: for `a, d > 0`, `T̃(M) − T̃(S⁻¹M)` at `M = [[a, β], [0, d]]` is
`[a − d ≤ −β ≤ 0] + [0 ≤ −β ≤ a ≤ d] + [0 ≤ −β ≤ d ≤ a]` (weighted). -/
theorem heckeW_axis (a β d : ℤ) (ha : 0 < a) (hd : 0 < d) :
    heckeW a β 0 d - heckeW 0 d (-a) (-β) =
      pzW3 (a - d) (-β) 0 + pzW4 0 (-β) a d + pzW4 0 (-β) d a := by
  unfold heckeW symm4 pzT1 pzT3 pzT4 pzW3 pzW4
  pz_tac

end QSeries.ClassNumber
