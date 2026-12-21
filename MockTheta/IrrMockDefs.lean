module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v240 §1–2: definitions for `H_u(z; Q) = Σ_{n ≥ 0} (u; Q)_n zⁿ` and the third-order values

* the `[M/M]` Padé data of v240 Lemma P323 (a): `eH = e_j`, `pH = p_m`, and `rH Q u M m`, the
  coefficient `Σ_{j ≤ M} e_j (u; Q)_{m−j}` of `z^m` in `Q_M(z) H_u(z)` (`m > M`);
* the iteration of Lemma P323 (b): `WH`, `UH`, `VH` with `z_i = Qⁱ z`, and
  `BH = Q_M(Q^k z) V_k`, `AH = W_k P_M(Q^k z) − Q_M(Q^k z) U_k`;
* the real series `Hs = H_u(z; Q)` and the remainder `RH`;
* Ramanujan's third-order `ψ`, `φ`, `ν` and the false theta function `Ψ₃`;
* `D(M)` and `E(M)` of Lemma P323 (b1).
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `e_j = (−1)^j Q^{C(j,2)} [M; j]_Q (u Q^{M+1−j}; Q)_j` (v240 Lemma P323 (a)). -/
def eH (Q u : R) (M j : ℕ) : R :=
  (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch u Q (M + 1 - j) j

/-- `p_m = Σ_{j ≤ m} e_j (u; Q)_{m−j}`. -/
def pH (Q u : R) (M m : ℕ) : R := ∑ j ∈ range (m + 1), eH Q u M j * apoch u Q 0 (m - j)

/-- `Σ_{j ≤ M} e_j (u; Q)_{m−j}`, the coefficient of `z^m` in `Q_M(z) H_u(z)` for `m ≥ M`. -/
def rH (Q u : R) (M m : ℕ) : R := ∑ j ∈ range (M + 1), eH Q u M j * apoch u Q 0 (m - j)

/-- `Q_M(z) = Σ_{j ≤ M} e_j z^j`. -/
def QH (Q u : R) (M : ℕ) (z : R) : R := ∑ j ∈ range (M + 1), eH Q u M j * z ^ j

/-- `P_M(z) = Σ_{m ≤ M} p_m z^m`. -/
def PH (Q u : R) (M : ℕ) (z : R) : R := ∑ m ∈ range (M + 1), pH Q u M m * z ^ m

/-- `W_{i+1} = u Qⁱ z W_i`. -/
def WH (Q u z : R) : ℕ → R
  | 0 => 1
  | i + 1 => u * Q ^ i * z * WH Q u z i

/-- `U_{i+1} = W_i − (1 − Qⁱ z) U_i`. -/
def UH (Q u z : R) : ℕ → R
  | 0 => 0
  | i + 1 => WH Q u z i - (1 - Q ^ i * z) * UH Q u z i

/-- `V_{i+1} = −(1 − Qⁱ z) V_i`. -/
def VH (Q z : R) : ℕ → R
  | 0 => 1
  | i + 1 => -(1 - Q ^ i * z) * VH Q z i

/-- `B_{M,k} = Q_M(Q^k z) V_k`. -/
def BH (Q u z : R) (M k : ℕ) : R := QH Q u M (Q ^ k * z) * VH Q z k

/-- `A_{M,k} = W_k P_M(Q^k z) − Q_M(Q^k z) U_k`. -/
def AH (Q u z : R) (M k : ℕ) : R :=
  WH Q u z k * PH Q u M (Q ^ k * z) - QH Q u M (Q ^ k * z) * UH Q u z k

section map

variable {R' : Type*} [CommRing R'] (f : R →+* R')

lemma map_eH (Q u : R) (M j : ℕ) : f (eH Q u M j) = eH (f Q) (f u) M j := by
  simp [eH, map_qbin, map_apoch]

lemma map_pH (Q u : R) (M m : ℕ) : f (pH Q u M m) = pH (f Q) (f u) M m := by
  simp [pH, map_eH, map_apoch]

lemma map_rH (Q u : R) (M m : ℕ) : f (rH Q u M m) = rH (f Q) (f u) M m := by
  simp [rH, map_eH, map_apoch]

lemma map_QH (Q u z : R) (M : ℕ) : f (QH Q u M z) = QH (f Q) (f u) M (f z) := by
  simp [QH, map_eH]

lemma map_PH (Q u z : R) (M : ℕ) : f (PH Q u M z) = PH (f Q) (f u) M (f z) := by
  simp [PH, map_pH]

lemma map_WH (Q u z : R) : ∀ k, f (WH Q u z k) = WH (f Q) (f u) (f z) k
  | 0 => by simp [WH]
  | k + 1 => by simp [WH, map_WH Q u z k]

lemma map_UH (Q u z : R) : ∀ k, f (UH Q u z k) = UH (f Q) (f u) (f z) k
  | 0 => by simp [UH]
  | k + 1 => by simp [UH, map_WH, map_UH Q u z k]

lemma map_VH (Q z : R) : ∀ k, f (VH Q z k) = VH (f Q) (f z) k
  | 0 => by simp [VH]
  | k + 1 => by simp [VH, map_VH Q z k]

lemma map_BH (Q u z : R) (M k : ℕ) : f (BH Q u z M k) = BH (f Q) (f u) (f z) M k := by
  simp [BH, map_QH, map_VH]

lemma map_AH (Q u z : R) (M k : ℕ) : f (AH Q u z M k) = AH (f Q) (f u) (f z) M k := by
  simp [AH, map_QH, map_PH, map_WH, map_UH]

end map

/-! ### Real series -/

/-- `H_u(z; Q) = Σ_{n ≥ 0} (u; Q)_n zⁿ`. -/
noncomputable def Hs (Q u z : ℝ) : ℝ := ∑' n, apoch u Q 0 n * z ^ n

/-- The Padé remainder `R_M(z) = Q_M(z) H_u(z) − P_M(z)`. -/
noncomputable def RH (Q u : ℝ) (M : ℕ) (z : ℝ) : ℝ := QH Q u M z * Hs Q u z - PH Q u M z

/-- Ramanujan's third-order `ψ(q) = Σ_{n ≥ 1} q^{n²}/(q; q²)_n`. -/
noncomputable def psi3 (q : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ ((n + 1) ^ 2) / apoch q (q ^ 2) 0 (n + 1)

/-- Ramanujan's third-order `φ(q) = Σ_{n ≥ 0} q^{n²}/(−q²; q²)_n`. -/
noncomputable def phi3 (q : ℝ) : ℝ := ∑' n : ℕ, q ^ (n ^ 2) / apoch (-(q ^ 2)) (q ^ 2) 0 n

/-- Ramanujan's third-order `ν(q) = Σ_{n ≥ 0} q^{n(n+1)}/(−q; q²)_{n+1}`. -/
noncomputable def nu3 (q : ℝ) : ℝ := ∑' n : ℕ, q ^ (n * (n + 1)) / apoch (-q) (q ^ 2) 0 (n + 1)

/-- Ramanujan's false theta function `Ψ₃(q) = Σ_{k ≥ 0} (−1)^k (q^{k(3k+2)} + q^{(k+1)(3k+1)})`
(v240 Theorem 256). -/
noncomputable def Psi3 (q : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * (q ^ (k * (3 * k + 2)) + q ^ ((k + 1) * (3 * k + 1)))

/-- `D(M) = 5M² + (2u_pow + 2z_pow − 1)M` (v240 Lemma P323 (b1)). -/
def DH (up zp M : ℕ) : ℕ := 5 * M ^ 2 + (2 * up + 2 * zp - 1) * M

/-- `E(M) = 7M² + (2u_pow + 3z_pow + 1)M + z_pow` (v240 Lemma P323 (b1)). -/
def EH (up zp M : ℕ) : ℕ := 7 * M ^ 2 + (2 * up + 3 * zp + 1) * M + zp

/-- The divisor of Theorem 255 for `z₀ = q`: `∏_{p ≤ M odd} Φ_p^{⌊M/p⌋}`. -/
noncomputable def gZp (M : ℕ) : ℤ[X] :=
  ∏ p ∈ (Icc 1 M).filter Odd, cyclotomic p ℤ ^ (M / p)

/-- The divisor of Theorem 255 for `z₀ = −q`: `∏_{p ≤ M odd} Φ_{2p}^{⌊M/p⌋}`. -/
noncomputable def gZm (M : ℕ) : ℤ[X] :=
  ∏ p ∈ (Icc 1 M).filter Odd, cyclotomic (2 * p) ℤ ^ (M / p)

/-- The divisor of Theorem 255 for `z₀ = −q²`: `∏_{p ≤ M even} Φ_{2p}^{⌊M/p⌋}`. -/
noncomputable def gZ2 (M : ℕ) : ℤ[X] :=
  ∏ p ∈ (Icc 1 M).filter Even, cyclotomic (2 * p) ℤ ^ (M / p)

end MockTheta.V239
