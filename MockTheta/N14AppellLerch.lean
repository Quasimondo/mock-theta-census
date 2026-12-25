module

public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.Special
import Mathlib.Tactic

/-!
# Appell–Lerch sums in the notation of v64: Lemma P17 (v64), Lemma P40 (v73), Theorem 74 (b) (v77)

The Appell–Lerch sum of v64 is
`m(x, q, z) = −z·j(z; q)⁻¹·Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)`, with
`j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞`
(`n14_m`, `n14_j`; `n14_m_eq` is the defining series), and `𝔪(q) = m(1, q, −1)` (`n14_frakm`).
It is `QSeries.AppellLerch.appellLerch` (Hickerson–Mortenson's `m`), over `ℂ`.

* `n14_m_q_mul` is (m1) of v64, `m(qx, q, z) = 1 − x·m(x, q, z)`; `n14_frakm_eq` is (m2), the
  Lambert series of `𝔪`.
* `n14_lemmaP17`: the partial sums `σ_M`, `θ_j` are Appell–Lerch values.
* `n14_lemmaP40`: `m(−1, q, −z) = −m(−1, q, z)`.
* `n14_theorem74_b`: `m(1, q, −1) = 𝔪(q)` (Lambert series) and
  `m(1, q, −z) = 𝔪(q) − [J₁³/(4ψ²)]·T(z)²`.

The proofs of Lemma P40 and Theorem 74 (b) are not the elliptic-function arguments of the text:
both follow from the change of `z` (`QSeries.AppellLerch.appellLerch_sub`).
-/

@[expose] public section

namespace MockTheta.N14

open Finset QSeries.AppellLerch QSeries.Identities

/-- `j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞` (v64). -/
noncomputable abbrev n14_j (z q : ℂ) : ℂ := jTheta q z

/-- The Appell–Lerch sum `m(x, q, z)` of v64. -/
noncomputable abbrev n14_m (x q z : ℂ) : ℂ := appellLerch x q z

/-- `𝔪(q) = m(1, q, −1)` (v64). -/
noncomputable abbrev n14_frakm (q : ℂ) : ℂ := appellLerch 1 q (-1)

variable {q : ℂ}

/-- The definition of `m` in v64: for `z ∉ q^ℤ`, `xz ∉ q^ℤ` the series
`Σ_r (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)` converges and
`m(x, q, z) = −z·j(z; q)⁻¹·Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}zʳ/(1 − xzqʳ)`. -/
theorem n14_m_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) :
    Summable (fun r : ℤ ↦ (-1) ^ r * q ^ zTri r * z ^ r / (1 - x * z * q ^ r)) ∧
    n14_m x q z = -z * (n14_j z q)⁻¹ *
      ∑' r : ℤ, (-1) ^ r * q ^ zTri r * z ^ r / (1 - x * z * q ^ r) :=
  ⟨(hasSum_alTri hq0 hq hx hz0 hxz).summable, appellLerch_eq_tri hz0⟩

/-- (m1) of v64: `m(qx, q, z) = 1 − x·m(x, q, z)`. -/
theorem n14_m_q_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx : x ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hxz : ∀ k : ℤ, x * z ≠ q ^ k) :
    n14_m (q * x) q z = 1 - x * n14_m x q z :=
  appellLerch_q_mul hq0 hq hx hz0 hz hxz

/-- (m2) of v64: `𝔪(q) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(4(−q; q)∞²(q; q)∞)`. -/
theorem n14_frakm_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n14_frakm q = (1 + 4 * ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1))) /
      (4 * qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q) := by
  rw [n14_frakm, appellLerch_one_neg_one two_ne_zero hq0 hq, jTheta_neg_one hq]
  congr 1
  · congr 2
    refine tsum_congr fun n ↦ ?_
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm (n + 2)]
  · ring

/-- `σ_M = Σ_{n=0}^{M−1} (−1)ⁿp^{−n(n+1)/2}` (v64). -/
noncomputable def n14_sigma (p : ℂ) (M : ℕ) : ℂ :=
  ∑ n ∈ range M, (-1) ^ n * (p ^ (n * (n + 1) / 2))⁻¹

/-- `θ_j = Σ_{|n|≤j} (−1)ⁿp^{−n²}` (v64). -/
noncomputable def n14_theta (p : ℂ) (j : ℕ) : ℂ :=
  ∑ n ∈ Icc (-(j : ℤ)) j, (-1) ^ n * (p ^ (n.natAbs ^ 2))⁻¹

theorem n14_theta_eq (p : ℂ) (j : ℕ) :
    n14_theta p j = 1 - 2 * ∑ n ∈ range j, (-1) ^ n * (p ^ ((n + 1) ^ 2))⁻¹ := by
  induction j with
  | zero => simp [n14_theta]
  | succ j ih =>
    have hset : Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
        insert ((j : ℤ) + 1) (insert (-(j : ℤ) - 1) (Icc (-(j : ℤ)) j)) := by
      ext n; simp only [mem_Icc, mem_insert]; push_cast; omega
    have h1 : (-(j : ℤ) - 1) ∉ Icc (-(j : ℤ)) j := by simp only [mem_Icc]; omega
    have h2 : ((j : ℤ) + 1) ∉ insert (-(j : ℤ) - 1) (Icc (-(j : ℤ)) j) := by
      simp only [mem_insert, mem_Icc]; omega
    have e1 : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    have e2 : (-(j : ℤ) - 1).natAbs = j + 1 := by omega
    have e3 : (-1 : ℂ) ^ ((j : ℤ) + 1) = (-1) ^ (j + 1) := by
      rw [← zpow_natCast]; norm_cast
    have e4 : (-1 : ℂ) ^ (-(j : ℤ) - 1) = (-1) ^ (j + 1) := by
      rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow]
      norm_num
    unfold n14_theta at ih ⊢
    rw [hset, sum_insert h2, sum_insert h1, ih, sum_range_succ, e1, e2, e3, e4, pow_succ (-1 : ℂ)]
    ring

/-- **Lemma P17** (v64): the partial sums are Appell–Lerch values. For `Q = p²`:
1. `m(p^M, p, z) = (−1)^M p^{M(M−1)/2}·[m(1, p, z) − σ_M]` for `M ≥ 0`, `z ∉ p^ℤ`;
2. `m(p, Q, −1) = ½`;
3. `θ_j = 2(−1)^j p^{−j²}·m(p^{2j+1}, Q, −1)` for `j ≥ 0`.

Scope: `p ∈ ℂ`, `0 < |p| < 1`, `z ≠ 0`; `m` is `n14_m` (the series of v64, `n14_m_eq`),
`σ_M = Σ_{n<M} (−1)ⁿp^{−n(n+1)/2}` (`n14_sigma`), `θ_j = Σ_{|n|≤j} (−1)ⁿp^{−n²}` (`n14_theta`).
[formalises: v64 Lemma P17] -/
theorem n14_lemmaP17 {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    (∀ (M : ℕ) (z : ℂ), z ≠ 0 → (∀ k : ℤ, z ≠ p ^ k) →
      n14_m (p ^ M) p z = (-1) ^ M * p ^ (M * (M - 1) / 2) * (n14_m 1 p z - n14_sigma p M)) ∧
    n14_m p (p ^ 2) (-1) = 1 / 2 ∧
    ∀ j : ℕ, n14_theta p j =
      2 * (-1) ^ j * (p ^ (j ^ 2))⁻¹ * n14_m (p ^ (2 * j + 1)) (p ^ 2) (-1) := by
  have hq0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hq : ‖p ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero
  have hhalf := appellLerch_sq_neg_one two_ne_zero hp0 hp
  refine ⟨fun M z hz0 hz ↦ ?_, hhalf, fun j ↦ ?_⟩
  · have h := appellLerch_pow_mul hp0 hp one_ne_zero hz0 hz (by simpa using hz) M
    rw [mul_one] at h
    rw [n14_m, h, n14_sigma, Nat.choose_two_right]
    simp only [one_pow, mul_one, inv_one]
    congr 2
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Nat.choose_two_right, show n + 1 - 1 = n by omega, mul_comm (n + 1)]
  · have h := appellLerch_pow_mul hq0 hq hp0 (by norm_num : (-1 : ℂ) ≠ 0)
      (neg_one_ne_zpow two_ne_zero hq) (mul_neg_one_ne_sq_zpow hp0 hp) j
    rw [hhalf] at h
    have e1 : (p ^ 2) ^ j * p = p ^ (2 * j + 1) := by rw [← pow_mul, pow_succ]
    have e2 : (p ^ 2) ^ j.choose 2 * p ^ j = p ^ (j ^ 2) := by
      rw [← pow_mul, ← pow_add]; congr 1
      have := add_two_mul_choose_two j
      omega
    have e3 : ∀ n : ℕ, ((p ^ 2) ^ (n + 1).choose 2)⁻¹ * (p ^ (n + 1))⁻¹ =
        (p ^ ((n + 1) ^ 2))⁻¹ := fun n ↦ by
      rw [← mul_inv, ← pow_mul, ← pow_add]; congr 2
      have := add_two_mul_choose_two (n + 1)
      omega
    have hs : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hpj : p ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hp0
    have hP : (p ^ (j ^ 2))⁻¹ * p ^ (j ^ 2) = 1 := inv_mul_cancel₀ hpj
    rw [n14_m, ← e1, h, n14_theta_eq, mul_assoc ((-1 : ℂ) ^ j), e2]
    simp only [mul_assoc, e3]
    set S := ∑ n ∈ range j, (-1 : ℂ) ^ n * (p ^ ((n + 1) ^ 2))⁻¹
    linear_combination (-(1 - 2 * S) * ((p ^ (j ^ 2))⁻¹ * p ^ (j ^ 2))) * hs - (1 - 2 * S) * hP

/-- **Lemma P40** (v73): `m(−1, q, −z) = −m(−1, q, z)` for `z ∉ ±q^ℤ`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`, `z ≠ 0`. The proof is by the change of `z` in `m` and
`m(x, q, z) = x⁻¹m(x⁻¹, q, z⁻¹)`, which give `m(−1, q, z)` in closed form
(`QSeries.AppellLerch.appellLerch_neg_one`), not the residue argument of the text.
[formalises: v73 Lemma P40] -/
theorem n14_lemmaP40 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hnz : ∀ k : ℤ, z ≠ -q ^ k) :
    n14_m (-1) q (-z) = -n14_m (-1) q z :=
  appellLerch_neg_one_neg hq0 hq hz0 hz fun k h ↦ hnz k (by rw [← h, neg_neg])

/-- `ψ(q) = Σ_{n≥0} q^{n(n+1)/2}` (v77). -/
noncomputable def n14_psi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)

/-- `T(z) = j(z; q)/j(−z; q)` (v77). -/
noncomputable def n14_T (q z : ℂ) : ℂ := n14_j z q / n14_j (-z) q

theorem n14_psi_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n14_j (-1) q = 2 * n14_psi q := by
  have h := (hasSum_psi two_ne_zero hq0 hq).tsum_eq
  have e : n14_psi q = ∑' n : ℕ, q ^ (n + 1).choose 2 := tsum_congr fun n ↦ by
    rw [Nat.choose_two_right, show n + 1 - 1 = n by omega, mul_comm (n + 1)]
  rw [e, h]; ring

/-- **Theorem 74 (b)** (v77): `m(1, q, −1) = 𝔪(q)`, where
`𝔪(q) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(4ψ(q))` is the Lambert series of v64, and
`m(1, q, −z) = 𝔪(q) − [J₁³/(4ψ²)]·T(z)²` for `z ∉ −q^ℤ`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`, `z ≠ 0`;
`ψ(q) = Σ_{n≥0} q^{n(n+1)/2}` (`n14_psi`; its product form is not used),
`T(z) = j(z; q)/j(−z; q)` (`n14_T`), `J₁ = (q; q)∞`. The proof is by the change of `z` in `m`,
not the residue argument of the text.
[formalises: v77 Theorem 74 (b)] -/
theorem n14_theorem74_b (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n14_m 1 q (-1) =
      (1 + 4 * ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1))) / (4 * n14_psi q) ∧
    ∀ z : ℂ, z ≠ 0 → (∀ k : ℤ, z ≠ -q ^ k) →
      n14_m 1 q (-z) = n14_m 1 q (-1) -
        qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2 := by
  have hψ := n14_psi_eq hq0 hq
  refine ⟨?_, fun z hz0 hnz ↦ ?_⟩
  · have h := n14_frakm_eq hq0 hq
    change appellLerch 1 q (-1) = _ at h
    change appellLerch 1 q (-1) = _
    rw [h]
    congr 1
    have h1 := jTheta_neg_one (q := q) hq
    change jTheta q (-1) = _ at hψ
    linear_combination (-2) * h1 + 2 * hψ
  · have h := appellLerch_one_sub_neg_one hq0 hq (neg_ne_zero.mpr hz0)
      fun k h ↦ hnz k (by rw [← h, neg_neg])
    rw [neg_neg] at h
    have hj : jTheta q (-1) = 2 * n14_psi q := hψ
    rw [hj] at h
    change appellLerch 1 q (-z) = appellLerch 1 q (-1) - _ * (jTheta q z / jTheta q (-z)) ^ 2
    rw [sub_eq_iff_eq_add.mp h]
    ring

end MockTheta.N14
