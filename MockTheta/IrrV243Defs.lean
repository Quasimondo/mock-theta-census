module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v243 Lemma P328 (b): definitions for `F_c(z; Q) = Σ_{n ≥ 0} zⁿ/(c; Q)_n`

* the `[M/M]` Padé data, multiplied through by Pochhammer symbols so that they live in every
  commutative ring: `eF = e_j = (−1)^j [M; j]_Q Q^{C(j,2)} (c; Q)_{2M−j}`,
  `pF = p_m = Σ_{j ≤ m} (−1)^j [M; j]_Q Q^{C(j,2)} (cQ^{m−j}; Q)_{2M−m}`, and
  `rF Q c M m = Σ_{j ≤ M} e_j (cQ^{m−j}; Q)_j`, which is `(c; Q)_m` times the coefficient
  `Σ_{j ≤ M} e_j/(c; Q)_{m−j}` of `z^m` in `Q_M(z) F_c(z; Q)`;
* `QF = Q_M(z) = Σ_{j ≤ M} e_j z^j` and `PF = P_M(z) = Σ_{m ≤ M} p_m z^m`;
* the iteration with `a = c/Q` (so `c = aQ`): `W_{i+1} = a W_i`,
  `U_{i+1} = −(1 − a) W_i + (1 − Qⁱ z) U_i`, `V_{i+1} = (1 − Qⁱ z) V_i`, and
  `BF = Q_M(Q^k z) V_k`, `AF = W_k P_M(Q^k z) − Q_M(Q^k z) U_k` with `c = aQ`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V243

open MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `e_j = (−1)^j [M; j]_Q Q^{C(j,2)} (c; Q)_{2M−j}`. -/
def eF (Q c : R) (M j : ℕ) : R :=
  (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch c Q 0 (2 * M - j)

/-- `p_m = Σ_{j ≤ m} (−1)^j [M; j]_Q Q^{C(j,2)} (cQ^{m−j}; Q)_{2M−m}`. -/
def pF (Q c : R) (M m : ℕ) : R :=
  ∑ j ∈ range (m + 1), (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch c Q (m - j) (2 * M - m)

/-- `Σ_{j ≤ M} e_j (cQ^{m−j}; Q)_j`: `(c; Q)_m` times the coefficient of `z^m` in
`Q_M(z) F_c(z; Q)` (`m ≥ M`). -/
def rF (Q c : R) (M m : ℕ) : R := ∑ j ∈ range (M + 1), eF Q c M j * apoch c Q (m - j) j

/-- `Q_M(z) = Σ_{j ≤ M} e_j z^j`. -/
def QF (Q c : R) (M : ℕ) (z : R) : R := ∑ j ∈ range (M + 1), eF Q c M j * z ^ j

/-- `P_M(z) = Σ_{m ≤ M} p_m z^m`. -/
def PF (Q c : R) (M : ℕ) (z : R) : R := ∑ m ∈ range (M + 1), pF Q c M m * z ^ m

/-- `W_k = a^k` (`a = c/Q`). -/
def WF (a : R) (k : ℕ) : R := a ^ k

/-- `U_{i+1} = −(1 − a) W_i + (1 − Qⁱ z) U_i`. -/
def UF (Q a z : R) : ℕ → R
  | 0 => 0
  | i + 1 => -(1 - a) * WF a i + (1 - Q ^ i * z) * UF Q a z i

/-- `V_k = (z; Q)_k`. -/
def VF (Q z : R) (k : ℕ) : R := apoch z Q 0 k

/-- `B_{M,k} = Q_M(Q^k z) V_k`, with `c = aQ`. -/
def BF (Q a z : R) (M k : ℕ) : R := QF Q (a * Q) M (Q ^ k * z) * VF Q z k

/-- `A_{M,k} = W_k P_M(Q^k z) − Q_M(Q^k z) U_k`, with `c = aQ`. -/
def AF (Q a z : R) (M k : ℕ) : R :=
  WF a k * PF Q (a * Q) M (Q ^ k * z) - QF Q (a * Q) M (Q ^ k * z) * UF Q a z k

end MockTheta.V243
