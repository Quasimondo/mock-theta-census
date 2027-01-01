module

public import MockTheta.IrrSigma
import Mathlib.Tactic

/-!
# v239 §4: definitions for the `ℚ(√2)` Maass companions `W₂(1/b)` and `L(1/b)` (Theorem 254)

With `Q = q²`, `a = −qˢ` (`s ∈ {3, 4}`), `G_a(z; Q) = Σ (Q; Q)_n/(a; Q)_n zⁿ`:

* `apoch a Q k n = (aQ^k; Q)_n`;
* the Padé coefficients of v239 Lemma P320 (b) at general `a`: `eA = e_j`, `pA = p_m`, and
  `rA Q a M m = (aQ^M; Q)_{m−M} · Σ_{j ≤ M} e_j c_{m−j}` (a polynomial, `c_n = (Q; Q)_n/(a; Q)_n`);
* the iteration of v239 §2 at `a = Qb` (`b = −q^{s−2}`), `z_i = q Qⁱ`: `WA`, `UA`, `VA`, and
  `BA = Q_M(z_k) V_k`, `AA = W_k P_M(z_k) − Q_M(z_k) U_k`;
* the real series `GA`, `W₂` (`W2s`) and `L` (`Ls`) of v206, and the remainder `RA`;
* the degree bound `D_s`, the remainder exponent `E_s` and the window divisor `g_M^{(0)}` (`g0`)
  of Lemma P322.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `(a Q^k; Q)_n = ∏_{i<n} (1 − a Q^{k+i})`. -/
def apoch (a Q : R) (k n : ℕ) : R := ∏ i ∈ range n, (1 - a * Q ^ (k + i))

/-- `e_j = (−1)^j [M; j]_Q Q^{C(j,2)} (Q^{M+2−j}; Q)_j (a; Q)_{2M−j}` (v239 Lemma P320 (b)). -/
def eA (Q a : R) (M j : ℕ) : R := eP Q M j * apoch a Q 0 (2 * M - j)

/-- `p_m = Σ_{j ≤ m} ê_j (Q; Q)_{m−j} (aQ^{m−j}; Q)_{2M−m}`, `ê_j = e_j/(a; Q)_{2M−j}`. -/
def pA (Q a : R) (M m : ℕ) : R :=
  ∑ j ∈ range (m + 1), eP Q M j * qc Q (m - j) * apoch a Q (m - j) (2 * M - m)

/-- `Q_M(z) = Σ_{j ≤ M} e_j z^j`. -/
def QA (Q a : R) (M : ℕ) (z : R) : R := ∑ j ∈ range (M + 1), eA Q a M j * z ^ j

/-- `P_M(z) = Σ_{m ≤ M} p_m z^m`. -/
def PA (Q a : R) (M : ℕ) (z : R) : R := ∑ m ∈ range (M + 1), pA Q a M m * z ^ m

/-- `(aQ^M; Q)_{m−M} r_m` for `m ≥ M`, as a polynomial:
`Σ_{j ≤ M} ê_j (Q; Q)_{m−j} (aQ^M; Q)_{M−j} (aQ^{m−j}; Q)_j`. -/
def rA (Q a : R) (M m : ℕ) : R :=
  ∑ j ∈ range (M + 1), eP Q M j * qc Q (m - j) * apoch a Q M (M - j) * apoch a Q (m - j) j

/-- `W_k` of v239 §2 at `a = Qb`, `z_i = q Qⁱ`: `W_{i+1} = (b − z_{i+1}) W_i`. -/
def WA (Q q b : R) : ℕ → R
  | 0 => 1
  | i + 1 => (b - q * Q ^ (i + 1)) * WA Q q b i

/-- `U_{i+1} = −(1 − b) W_i + (1 − z_i) U_i`. -/
def UA (Q q b : R) : ℕ → R
  | 0 => 0
  | i + 1 => -(1 - b) * WA Q q b i + (1 - q * Q ^ i) * UA Q q b i

/-- `V_{i+1} = (1 − z_i) V_i`. -/
def VA (Q q b : R) : ℕ → R
  | 0 => 1
  | i + 1 => (1 - q * Q ^ i) * VA Q q b i

/-- `B_{M,k} = Q_M(z_k) V_k` at `a = Qb`. -/
def BA (Q q b : R) (M k : ℕ) : R := QA Q (Q * b) M (q * Q ^ k) * VA Q q b k

/-- `A_{M,k} = W_k P_M(z_k) − Q_M(z_k) U_k` at `a = Qb`. -/
def AA (Q q b : R) (M k : ℕ) : R :=
  WA Q q b k * PA Q (Q * b) M (q * Q ^ k) - QA Q (Q * b) M (q * Q ^ k) * UA Q q b k

section map

variable {R' : Type*} [CommRing R'] (f : R →+* R')

lemma map_apoch (a Q : R) (k n : ℕ) : f (apoch a Q k n) = apoch (f a) (f Q) k n := by
  simp [apoch]

lemma map_eA (Q a : R) (M j : ℕ) : f (eA Q a M j) = eA (f Q) (f a) M j := by
  simp [eA, map_eP, map_apoch]

lemma map_pA (Q a : R) (M m : ℕ) : f (pA Q a M m) = pA (f Q) (f a) M m := by
  simp [pA, map_eP, map_qc, map_apoch]

lemma map_QA (Q a z : R) (M : ℕ) : f (QA Q a M z) = QA (f Q) (f a) M (f z) := by
  simp [QA, map_eA]

lemma map_PA (Q a z : R) (M : ℕ) : f (PA Q a M z) = PA (f Q) (f a) M (f z) := by
  simp [PA, map_pA]

lemma map_rA (Q a : R) (M m : ℕ) : f (rA Q a M m) = rA (f Q) (f a) M m := by
  simp [rA, map_eP, map_qc, map_apoch]

lemma map_WA (Q q b : R) : ∀ k, f (WA Q q b k) = WA (f Q) (f q) (f b) k
  | 0 => by simp [WA]
  | k + 1 => by simp [WA, map_WA Q q b k]

lemma map_UA (Q q b : R) : ∀ k, f (UA Q q b k) = UA (f Q) (f q) (f b) k
  | 0 => by simp [UA]
  | k + 1 => by simp [UA, map_WA, map_UA Q q b k]

lemma map_VA (Q q b : R) : ∀ k, f (VA Q q b k) = VA (f Q) (f q) (f b) k
  | 0 => by simp [VA]
  | k + 1 => by simp [VA, map_VA Q q b k]

lemma map_BA (Q q b : R) (M k : ℕ) : f (BA Q q b M k) = BA (f Q) (f q) (f b) M k := by
  simp [BA, map_QA, map_VA]

lemma map_AA (Q q b : R) (M k : ℕ) : f (AA Q q b M k) = AA (f Q) (f q) (f b) M k := by
  simp [AA, map_QA, map_PA, map_WA, map_UA]

end map

/-! ### Real series -/

/-- `G_a(z; Q) = Σ_{n ≥ 0} (Q; Q)_n/(a; Q)_n zⁿ`. -/
noncomputable def GA (Q a z : ℝ) : ℝ := ∑' n, qc Q n / apoch a Q 0 n * z ^ n

/-- The Padé remainder `R_M(z) = Q_M(z) G_a(z) − P_M(z)`. -/
noncomputable def RA (Q a : ℝ) (M : ℕ) (z : ℝ) : ℝ := QA Q a M z * GA Q a z - PA Q a M z

/-- `W₂(q) = Σ_{n ≥ 1} (−1; q²)_n (−q)ⁿ/(q; q²)_n` (v206). -/
noncomputable def W2s (q : ℝ) : ℝ :=
  ∑' n : ℕ, apoch (-1) (q ^ 2) 0 (n + 1) * (-q) ^ (n + 1) / apoch q (q ^ 2) 0 (n + 1)

/-- `L(q) = Σ_{n ≥ 1} (q²; q²)_{n−1} qⁿ/(−q²; q²)_n` (v206). -/
noncomputable def Ls (q : ℝ) : ℝ :=
  ∑' n : ℕ, qc (q ^ 2) n * q ^ (n + 1) / apoch (-(q ^ 2)) (q ^ 2) 0 (n + 1)

/-! ### Degrees and the window divisor -/

/-- `D_s(M) = 6M² + (s+2)M + (s−3)` (v239 Lemma P322 (a)). -/
def Ds (s M : ℕ) : ℕ := 6 * M ^ 2 + (s + 2) * M + (s - 3)

/-- `E_s(M) = 6M² + (s+4)M + 1` (v239 Theorem 254, Step 3). -/
def Es (s M : ℕ) : ℕ := 6 * M ^ 2 + (s + 4) * M + 1

/-- `n₀(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 2)`. -/
def n0 (M p : ℕ) : ℕ := max (M / p) (2 * M / p - 2)

/-- The window divisor `g_M^{(0)} = ∏ Φ_{2p}^{n₀(p)}` over `p ≤ M` with `p ≡ s (mod 2)`
(`p` odd for `s = 3`, even for `s = 4`; v239 Lemma P322 (b)). -/
noncomputable def g0 (s M : ℕ) : ℤ[X] :=
  ∏ p ∈ (Icc 1 M).filter (fun p ↦ p % 2 = s % 2), cyclotomic (2 * p) ℤ ^ n0 M p

/-- The sharp window multiplicity `n₀^♯(p) = max(⌊M/p⌋, ⌊2M/p⌋ − 1)` of v240 Lemma P324. -/
def n0s (M p : ℕ) : ℕ := max (M / p) (2 * M / p - 1)

/-- The sharp window divisor `g_M^{(0,♯)} = ∏ Φ_{2p}^{n₀^♯(p)}` over `p ≤ M`, `p ≡ s (mod 2)`
(v240 Lemma P324). -/
noncomputable def g0s (s M : ℕ) : ℤ[X] :=
  ∏ p ∈ (Icc 1 M).filter (fun p ↦ p % 2 = s % 2), cyclotomic (2 * p) ℤ ^ n0s M p

end MockTheta.V239
