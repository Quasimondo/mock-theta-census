module

public import MockTheta.N20T78
public import MockTheta.N14T74a
import Mathlib.Tactic

/-!
# Lemma P61 (v89) and Theorem 79 (v82): the sums `g_ν` with Appell–Lerch weights

Notation of `MockTheta.N20T78`: a base `B`, a parameter `s`, the `q`-Borel sums `g_ν` (`n20_g`).

* `n20_lemmaP61`: `g^s_ν(z) = 1 + (1 + s/B)·(z/B)·g^{s/B}_ν(z/B)` (neighbouring members);
* `n20_theorem79_b`:
  `g_ν(z) = −(1/(z·(−s; B)∞))·Σ_j [B^{j(j+1)/2}sʲ/(B; B)_j]·m(−Bʲ/z, B, −νz)`;
* `n20_m_zpow`: `m(B^M, B, ν) = (−1)^M B^{M(M−1)/2}·[m(1, B, ν) − α_{M−1}]` for `M ∈ ℤ`;
* `n20_g_lattice`: the lattice values
  `g_ν(−B^{−n}) = −(−1)ⁿB^{n(n+1)/2}·[Ψ^{(s)}_n − m(1, B, ν)·ν^{(s)}_n]/(−s; B)∞`.

The generating function of Theorem 79 (a) is in `MockTheta.N20T79a`.

The lattice values are derived here from (b), the periodicity of `m` in `z` and the shifts
`m(Bx, B, z) = 1 − x·m(x, B, z)`; the text obtains them from the generating function.
-/

@[expose] public section

namespace MockTheta.N20

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {B s ν : ℂ}

/-! ### Lemma P61 -/

/-- `(1 + s/B)·φ_{s/B}(ξ) + 1 = (ξ/B)·φ_s(ξ)` for `ξ ∉ B^{1−ℕ₀}`. -/
theorem n20_phi_neighbour (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : qPochhammerInf (-s) B ≠ 0)
    (hs1 : 1 + s / B ≠ 0) {ξ : ℂ} (hξ : ∀ j : ℕ, ξ / B * B ^ j ≠ 1) :
    (1 + s / B) * n20_phi B (s / B) ξ + 1 = ξ / B * n20_phi B s ξ := by
  have hP' : qPochhammerInf (-(s / B)) B = (1 + s / B) * qPochhammerInf (-s) B := by
    rw [qPochhammerInf_eq_one_sub_mul _ hB, show -(s / B) * B = -s by field_simp]
    ring
  have h1 := n20_hasSum_T hB0 hB (-s) hξ
  have h2 := (n20_hasSum_T hB0 hB (-s * B) hξ).mul_left (ξ / B)
  have h3 := hasSum_qPochhammerInf_euler hB0 hB (-s)
  have key : n20_T B (-s) (ξ / B) - ξ / B * n20_T B (-s * B) (ξ / B) =
      qPochhammerInf (-s) B := by
    refine (h1.sub h2).unique (h3.congr_fun fun j ↦ ?_)
    have hd : 1 - ξ / B * B ^ j ≠ 0 := sub_ne_zero.mpr (hξ j).symm
    rw [mul_pow, show eulerCoeff B j * (-s) ^ j / (1 - ξ / B * B ^ j) -
        ξ / B * (eulerCoeff B j * ((-s) ^ j * B ^ j) / (1 - ξ / B * B ^ j)) =
        eulerCoeff B j * (-s) ^ j * ((1 - ξ / B * B ^ j) / (1 - ξ / B * B ^ j)) by ring,
      div_self hd, mul_one]
  rw [n20_phi_eq hB0, n20_phi_eq hB0, hP', show -(s / B) * B = -s by field_simp]
  generalize n20_T B (-s) (ξ / B) = T1 at key ⊢
  generalize n20_T B (-s * B) (ξ / B) = T2 at key ⊢
  generalize qPochhammerInf (-s) B = P at hs key ⊢
  have key' : B * T1 - ξ * T2 = B * P := by rw [← key]; field_simp
  generalize 1 + s / B = c at hs1 ⊢
  field_simp
  linear_combination -key'

/-- **Lemma P61** (v89, neighbouring members): for `−s, −s/B ∉ B^{−ℕ₀}` and `ν ∉ B^ℤ`,
`g^s_ν(z) = 1 + (1 + s/B)·(z/B)·g^{s/B}_ν(z/B)`.

Scope: `B, s, ν, z ∈ ℂ`, `0 < |B| < 1`; the hypotheses on `s` as `1 + sBⁿ ≠ 0` for `n ≥ 0` and
`1 + s/B ≠ 0`; `ν ≠ 0`; `g^s_ν` is `n20_g B s ν` (v81, Theorem 78); for `z ≠ 0` off the poles,
`θ₁(νz) ≠ 0`. The relation of the Borel transforms is proved from their partial fractions
(`n20_phi_neighbour`), not from the power series.
[formalises: v89 Lemma P61] -/
theorem n20_lemmaP61 (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0)
    (hs1 : 1 + s / B ≠ 0) (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (ν * z) ≠ 0) :
    n20_g B s ν z = 1 + (1 + s / B) * (z / B) * n20_g B (s / B) ν (z / B) := by
  have hP := n20_Pinf_ne_zero hB hs
  have hνz : ν * z ≠ 0 := mul_ne_zero hν0 hz
  have h0 := (n20_hasSum_g hB0 hB s hν0 hν hz).mul_left z⁻¹
  have h1 := (n20_hasSum_g hB0 hB (s / B) hν0 hν (div_ne_zero hz hB0)).mul_left (1 + s / B)
  have h4 := n20_hasSum_inv_theta hB0 hB hνz hθ
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff] at h4
  have key : z⁻¹ * (z * n20_g B s ν z) - 1 =
      (1 + s / B) * (z / B * n20_g B (s / B) ν (z / B)) := by
    refine (h0.sub h4).unique (h1.congr_fun fun n ↦ ?_)
    simp only [Function.comp_apply, Equiv.coe_addRight]
    have hBn : B ^ (-n) ≠ 0 := zpow_ne_zero _ hB0
    have hx : ν * z * B ^ (-n) ≠ 0 := mul_ne_zero hνz hBn
    have e1 : ν * (z / B) * B ^ (-n) = ν * z * B ^ (-n) / B := by ring
    have e2 : ν * z * B ^ (-(n + 1)) = ν * z * B ^ (-n) / B := by
      rw [neg_add, zpow_add₀ hB0, zpow_neg_one]; ring
    have hξ : ∀ j : ℕ, ν * B ^ (-n) / B * B ^ j ≠ 1 := fun j h ↦ hν (n + 1 - j) (by
      rw [zpow_sub₀ hB0, zpow_add_one₀ hB0, zpow_natCast]
      have hBj : B ^ j ≠ 0 := pow_ne_zero _ hB0
      rw [zpow_neg] at h
      have hBn' : B ^ n ≠ 0 := zpow_ne_zero _ hB0
      field_simp at h ⊢
      linear_combination h)
    have hφ := n20_phi_neighbour hB0 hB hP hs1 hξ
    have hθn : n20_theta B (ν * z * B ^ (-n)) ≠ 0 := by
      rw [n20_theta_zpow hB0 hB hνz]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hB0) (zpow_ne_zero _ hνz)) hθ
    rw [e1, e2, n20_theta_div hB0 hB hx]
    generalize n20_phi B (s / B) (ν * B ^ (-n)) = φ1 at hφ ⊢
    generalize n20_phi B s (ν * B ^ (-n)) = φ2 at hφ ⊢
    generalize n20_theta B (ν * z * B ^ (-n)) = Θ at hθn ⊢
    generalize B ^ (-n) = b at hBn hx hφ ⊢
    have h1s : (1 + s / B) * φ1 = ν * b / B * φ2 - 1 := by linear_combination hφ
    rw [show (1 + s / B) * (φ1 / (ν * z * b / B * Θ)) =
      (1 + s / B) * φ1 / (ν * z * b / B * Θ) by ring, h1s]
    field_simp
  rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul] at key
  linear_combination key

/-! ### Theorem 79 (b) -/

/-- `B^{j(j+1)/2}sʲ/(B; B)_j = (−1)ʲB^{j(j−1)/2}(−sB)ʲ/(B; B)_j`. -/
theorem n20_coeff_eq (B s : ℂ) (j : ℕ) :
    B ^ (j + 1).choose 2 * s ^ j / qPochhammer B B j = eulerCoeff B j * (-s * B) ^ j := by
  have e2 : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [eulerCoeff, choose_two_succ', pow_add, mul_pow, neg_pow s]
  linear_combination (-(B ^ j.choose 2 * B ^ j * s ^ j / qPochhammer B B j)) * e2

/-- `θ₁(y) ≠ 0` means `−y ∉ B^ℤ`. -/
theorem n20_neg_ne_zpow (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {y : ℂ} (hθ : n20_theta B y ≠ 0)
    (k : ℤ) : -y ≠ B ^ k := fun h ↦ hθ (by rw [n20_theta, h, jTheta_zpow hB0 hB])

/-- **Theorem 79 (b)** (v82), as a `HasSum`:
`Σ_j [B^{j(j+1)/2}sʲ/(B; B)_j]·m(−Bʲ/z, B, −νz) = −z·(−s; B)∞·g_ν(z)`. -/
theorem n20_hasSum_g_appellLerch (hB0 : B ≠ 0) (hB : ‖B‖ < 1)
    (hs : qPochhammerInf (-s) B ≠ 0) (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) {z : ℂ}
    (hz : z ≠ 0) (hθ : n20_theta B (ν * z) ≠ 0) :
    HasSum (fun j : ℕ ↦ B ^ (j + 1).choose 2 * s ^ j / qPochhammer B B j *
        n14_m (-B ^ j / z) B (-(ν * z)))
      (-(z * qPochhammerInf (-s) B) * n20_g B s ν z) := by
  set a : ℂ := -s * B with had
  set y : ℂ := ν * z with hyd
  have hy : y ≠ 0 := mul_ne_zero hν0 hz
  have hθ' : jTheta B (-y) ≠ 0 := hθ
  obtain ⟨c, hc, hcb⟩ := exists_le_norm_one_sub_zpow_mul hB0 hB hν0 hν
  set F : ℤ × ℕ → ℂ := fun x ↦
    eulerCoeff B x.2 * a ^ x.2 / (1 - ν * B ^ (-x.1) / B * B ^ x.2) *
      (B ^ zTri x.1 * y ^ (-x.1)) with hF
  have hden : ∀ (n : ℤ) (j : ℕ), ν * B ^ (-n) / B * B ^ j = B ^ (-n - 1 + j) * ν := fun n j ↦ by
    rw [zpow_add₀ hB0, zpow_sub_one₀ hB0, zpow_natCast]; ring
  have hw : ∀ (n : ℤ) (j : ℕ), ν * B ^ (-n) / B * B ^ j ≠ 1 := fun n j h ↦ by
    have := hcb (-n - 1 + j)
    rw [← hden, h, sub_self, norm_zero] at this
    linarith
  have hFn : Summable fun x ↦ ‖F x‖ := by
    have h1 := n20_summable_tri hB0 hB hy
    have h2 := (summable_norm_eulerCoeff_mul_pow hB0 hB a).div_const c
    refine (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) fun _ ↦ by positivity).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun x ↦ ?_
    simp only [hF]
    rw [norm_mul, norm_div, norm_mul (B ^ zTri x.1), norm_zpow, norm_zpow, mul_comm]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) hc ?_)
      (by positivity)
    rw [hden]
    exact hcb _
  have hsum := hFn.of_norm.hasSum
  -- rows: the terms of `g_ν`
  have hrow : ∀ n : ℤ, HasSum (fun j : ℕ ↦ F (n, j))
      (n20_T B a (ν * B ^ (-n) / B) * (B ^ zTri n * y ^ (-n))) := fun n ↦
    (n20_hasSum_T hB0 hB a (hw n)).mul_right _
  have hR := hsum.prod_fiberwise hrow
  have hg := ((n20_hasSum_g hB0 hB s hν0 hν hz).mul_left
    (-(qPochhammerInf (-s) B * n20_theta B y)))
  have hS : ∑' x, F x = -(qPochhammerInf (-s) B * n20_theta B y) * (z * n20_g B s ν z) := by
    refine hR.unique (hg.congr_fun fun n ↦ ?_)
    rw [n20_phi_eq hB0, div_eq_mul_one_div _ (n20_theta B (ν * z * B ^ (-n))),
      n20_inv_theta_zpow hB0 hB hy, ← had]
    have hθy : n20_theta B y ≠ 0 := hθ
    generalize n20_T B a (ν * B ^ (-n) / B) = Tn
    field_simp
  -- columns: Appell–Lerch series
  have hcol : ∀ j : ℕ, HasSum (fun n : ℤ ↦ F (n, j))
      (eulerCoeff B j * a ^ j * (jTheta B (-y) * appellLerch (-B ^ j / z) B (-y))) := fun j ↦ by
    have hBj : B ^ j ≠ 0 := pow_ne_zero _ hB0
    have hxz : ∀ k : ℤ, -B ^ j / z * -y ≠ B ^ k := fun k h ↦ hν (k - j) (by
      rw [zpow_sub₀ hB0, zpow_natCast, ← h, hyd]; field_simp)
    have h := hasSum_alTerm hB0 hB (div_ne_zero (neg_ne_zero.mpr hBj) hz) (neg_ne_zero.mpr hy)
      hxz
    rw [appellLerch, mul_div_cancel₀ _ hθ']
    rw [← (Equiv.neg ℤ).hasSum_iff] at h
    refine (h.mul_left (eulerCoeff B j * a ^ j)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hF, alTerm]
    have e1 : (-1 : ℂ) ^ (-n) * (-y) ^ (-n) = y ^ (-n) := by
      rw [← mul_zpow]; congr 1; ring
    have e2 : B ^ (-n - 1) * (-B ^ j / z) * -y = ν * B ^ (-n) / B * B ^ j := by
      rw [zpow_sub_one₀ hB0, hyd]; field_simp
    rw [n20_zChoose2_neg, e2, ← e1]
    ring
  have hsum' : HasSum (fun x : ℕ × ℤ ↦ F (x.2, x.1)) (∑' x, F x) :=
    (Equiv.prodComm ℕ ℤ).hasSum_iff.mpr hsum
  have hC := (hsum'.prod_fiberwise hcol).div_const (jTheta B (-y))
  rw [hS] at hC
  convert hC using 1
  · funext j
    rw [n20_coeff_eq, ← had]
    change _ * appellLerch (-B ^ j / z) B (-y) = _
    field_simp
  · rw [n20_theta]
    field_simp

/-- **Theorem 79 (b)** (v82): for all `z`,
`g_ν(z) = −(1/(z·(−s; B)∞))·Σ_{j≥0} [B^{j(j+1)/2}sʲ/(B; B)_j]·m(−Bʲ/z, B, −νz)`.

Scope: `B, s, ν, z ∈ ℂ`, `0 < |B| < 1`, `1 + sBⁿ ≠ 0` for `n ≥ 0`, `ν ≠ 0`, `ν ∉ B^ℤ`; for
`z ≠ 0` off the poles, `θ₁(νz) ≠ 0` (`n20_theta`); `m` is `n14_m` (v64), `g_ν` is `n20_g`;
`j(j+1)/2` is `(j+1).choose 2`. The series converges (first clause).
[formalises: v82 Theorem 79 (b)] -/
theorem n20_theorem79_b (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (ν * z) ≠ 0) :
    Summable (fun j : ℕ ↦ B ^ (j + 1).choose 2 * s ^ j / qPochhammer B B j *
      n14_m (-B ^ j / z) B (-(ν * z))) ∧
    n20_g B s ν z = -(1 / (z * qPochhammerInf (-s) B)) *
      ∑' j : ℕ, B ^ (j + 1).choose 2 * s ^ j / qPochhammer B B j *
        n14_m (-B ^ j / z) B (-(ν * z)) := by
  have hP := n20_Pinf_ne_zero hB hs
  have h := n20_hasSum_g_appellLerch hB0 hB hP hν0 hν hz hθ
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  field_simp

/-! ### The lattice values -/

/-- `α_M = α_{M−1} + (−1)^M q^{−M(M+1)/2}` for every `M ∈ ℤ`. -/
theorem n20_alpha_sub (q : ℂ) (M : ℤ) :
    n14_alpha q M = n14_alpha q (M - 1) + (-1) ^ M * q ^ (-zTri M) := by
  rcases le_or_gt 0 M with hM | hM
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM
    rcases m with _ | m
    · simp [n14_alpha, zTri]
    · rw [n14_alpha_nat, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring,
        n14_alpha_nat, sum_range_succ]
      norm_cast
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = -((k : ℤ) + 1) := ⟨(-M - 1).toNat, by omega⟩
    have e1 : (-1 : ℂ) ^ (-((k : ℤ) + 1)) = (-1) ^ (k + 1) := by
      rw [zpow_neg, ← inv_zpow]; norm_num; norm_cast
    have e2 : zTri (-((k : ℤ) + 1)) = zTri k := by
      rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring, zTri_neg_sub_one]
    rw [show -((k : ℤ) + 1) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring, n14_alpha_neg, e1, e2,
      sum_range_succ]
    rcases k with _ | k
    · simp [n14_alpha]
    · rw [show -(((k + 1 : ℕ) : ℤ) + 1) = -((k + 2 : ℕ) : ℤ) by push_cast; ring, n14_alpha_neg,
        pow_succ (-1 : ℂ) (k + 1)]
      push_cast
      ring

/-- The shifts of `m` in `x` for every integer power:
`m(q^M, q, ν) = (−1)^M q^{M(M−1)/2}·[m(1, q, ν) − α_{M−1}]` for `M ∈ ℤ`. -/
theorem n20_m_zpow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ q ^ k) (M : ℤ) :
    appellLerch (q ^ M) q ν =
      (-1) ^ M * q ^ zChoose2 M * (appellLerch 1 q ν - n14_alpha q (M - 1)) := by
  set R : ℤ → ℂ := fun M ↦
    (-1) ^ M * q ^ zChoose2 M * (appellLerch 1 q ν - n14_alpha q (M - 1)) with hR
  have hA : ∀ M : ℤ, appellLerch (q ^ (M + 1)) q ν = 1 - q ^ M * appellLerch (q ^ M) q ν :=
    fun M ↦ by
    have hxz : ∀ k : ℤ, q ^ M * ν ≠ q ^ k := fun k h ↦ hν (k - M) (by
      rw [zpow_sub₀ hq0, ← h]; field_simp)
    rw [zpow_add_one₀ hq0, mul_comm (q ^ M) q,
      appellLerch_q_mul hq0 hq (zpow_ne_zero _ hq0) hν0 hν hxz]
  have hRr : ∀ M : ℤ, R (M + 1) = 1 - q ^ M * R M := fun M ↦ by
    simp only [hR]
    have e1 : ((-1 : ℂ) ^ M) * (-1) ^ M = 1 := by rw [← mul_zpow]; norm_num
    have e2 : q ^ zChoose2 M * q ^ M * q ^ (-zTri M) = 1 := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, zTri_eq_zChoose2, zChoose2_add_one]
      simp
    rw [add_sub_cancel_right, n20_alpha_sub q M, zChoose2_add_one, zpow_add₀ hq0,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    linear_combination (q ^ zChoose2 M * q ^ M * q ^ (-zTri M)) * e1 + e2
  have h0 : appellLerch (q ^ (0 : ℤ)) q ν = R 0 := by
    simp [hR, zChoose2, n14_alpha]
  change _ = R M
  induction M using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [hA, hRr, ih]
  | pred k ih =>
    have h1 := hA (-(k : ℤ) - 1)
    have h2 := hRr (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    have hq1 : q ^ (-(k : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hq0
    have h3 : q ^ (-(k : ℤ) - 1) *
        (appellLerch (q ^ (-(k : ℤ) - 1)) q ν - R (-(k : ℤ) - 1)) = 0 := by
      linear_combination h1 - h2 - ih
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hq1)

/-- `ν^{(s)}_n = Σ_{j≥0} (−s)ʲB^{j²+nj}/(B; B)_j` (v82). -/
noncomputable def n20_nu (B s : ℂ) (n : ℤ) : ℂ :=
  ∑' j : ℕ, (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer B B j

/-- `Ψ^{(s)}_n = Σ_{j≥0} (−s)ʲB^{j²+nj}·α_{j+n−1}/(B; B)_j` (v82), `α` of v76 (`n14_alpha`). -/
noncomputable def n20_Psi (B s : ℂ) (n : ℤ) : ℂ :=
  ∑' j : ℕ, (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) * n14_alpha B (j + n - 1) / qPochhammer B B j

/-- The series of `ν^{(s)}_n` converges. -/
theorem n20_summable_nu (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (n : ℤ) :
    Summable fun j : ℕ ↦ (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer B B j := by
  refine Summable.of_norm ((summable_norm_eulerCoeff_mul_pow hB0 hB
    (s * B ^ (n + 1))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  have e : (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer B B j =
      eulerCoeff B j * (s * B ^ (n + 1)) ^ j * B ^ j.choose 2 := by
    have h1 : B ^ ((j : ℤ) ^ 2 + n * j) =
        B ^ ((j.choose 2 : ℕ) : ℤ) * (B ^ (n + 1)) ^ j * B ^ ((j.choose 2 : ℕ) : ℤ) := by
      rw [← zpow_natCast (B ^ (n + 1)), ← zpow_mul, ← zpow_add₀ hB0, ← zpow_add₀ hB0]
      congr 1
      have := zChoose2_mul_two (j : ℤ)
      rw [zChoose2_natCast] at this
      nlinarith
    rw [eulerCoeff, h1, neg_pow, mul_pow, zpow_natCast]
    ring
  rw [e, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hB.le)

/-- The lattice values, as a `HasSum`. -/
theorem n20_hasSum_lattice (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : qPochhammerInf (-s) B ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) (n : ℤ) :
    HasSum (fun j : ℕ ↦ (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer B B j *
        (n14_m 1 B ν - n14_alpha B (j + n - 1)))
      ((-1) ^ n * B ^ (-zTri n) * qPochhammerInf (-s) B * n20_g B s ν (-B ^ (-n))) := by
  have hBn : B ^ (-n) ≠ 0 := zpow_ne_zero _ hB0
  have hz : -B ^ (-n) ≠ 0 := neg_ne_zero.mpr hBn
  have hθ : n20_theta B (ν * -B ^ (-n)) ≠ 0 := by
    rw [n20_theta, show -(ν * -B ^ (-n)) = B ^ (-n) * ν by ring]
    refine jTheta_ne_zero hB0 hB (mul_ne_zero hBn hν0) fun k h ↦ hν (k + n) ?_
    rw [zpow_add₀ hB0, ← h, zpow_neg]
    have : B ^ n ≠ 0 := zpow_ne_zero _ hB0
    field_simp
  have h := (n20_hasSum_g_appellLerch hB0 hB hs hν0 hν hz hθ).mul_left
    ((-1) ^ n * B ^ (-zChoose2 n))
  have e1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  convert h using 1
  · funext j
    have hm : n14_m (-B ^ j / -B ^ (-n)) B (-(ν * -B ^ (-n))) =
        (-1) ^ (j + n : ℤ) * B ^ zChoose2 (j + n) *
          (n14_m 1 B ν - n14_alpha B (j + n - 1)) := by
      change appellLerch _ _ _ = _
      rw [show -B ^ j / -B ^ (-n) = B ^ ((j : ℤ) + n) by
          rw [zpow_add₀ hB0, zpow_natCast, zpow_neg]; field_simp,
        show -(ν * -B ^ (-n)) = B ^ (-n) * ν by ring,
        appellLerch_zpow_mul_right hB0 hB hν0, n20_m_zpow hB0 hB hν0 hν]
    have e2 : B ^ ((j : ℤ) ^ 2 + n * j) =
        B ^ (-zChoose2 n) * B ^ (((j + 1).choose 2 : ℕ) : ℤ) * B ^ zChoose2 (j + n) := by
      rw [← zpow_add₀ hB0, ← zpow_add₀ hB0]
      congr 1
      have h1 := zChoose2_mul_two n
      have h2 := zChoose2_mul_two ((j : ℤ) + n)
      have h3 := zTri_mul_two (j : ℤ)
      rw [zTri_natCast] at h3
      nlinarith
    have e3 : (-1 : ℂ) ^ ((j : ℤ) + n) = (-1) ^ j * (-1) ^ n := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    rw [hm, e2, e3, neg_pow s, zpow_natCast]
    linear_combination (-((-1) ^ j * B ^ (-zChoose2 n) * B ^ (j + 1).choose 2 *
      B ^ zChoose2 (↑j + n) * s ^ j / qPochhammer B B j *
        (n14_m 1 B ν - n14_alpha B (↑j + n - 1)))) * e1
  · rw [zTri_eq_zChoose2, zChoose2_add_one, neg_add, zpow_add₀ hB0]
    ring

/-- **Theorem 79 (a)** (v82), the lattice values: for `n ∈ ℤ`,
`g_ν(−B^{−n}) = −(−1)ⁿB^{n(n+1)/2}·[Ψ^{(s)}_n − m(1, B, ν)·ν^{(s)}_n]/(−s; B)∞`, and the series
of `ν^{(s)}_n`, `Ψ^{(s)}_n` converge. -/
theorem n20_g_lattice (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : qPochhammerInf (-s) B ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) (n : ℤ) :
    Summable (fun j : ℕ ↦ (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) *
      n14_alpha B (j + n - 1) / qPochhammer B B j) ∧
    n20_g B s ν (-B ^ (-n)) = -(-1) ^ n * B ^ zTri n *
      (n20_Psi B s n - n14_m 1 B ν * n20_nu B s n) / qPochhammerInf (-s) B := by
  have h := n20_hasSum_lattice hB0 hB hs hν0 hν n
  have hν' := (n20_summable_nu hB0 hB s n).hasSum.mul_right (n14_m 1 B ν)
  have hΨ : HasSum (fun j : ℕ ↦ (-s) ^ j * B ^ ((j : ℤ) ^ 2 + n * j) *
      n14_alpha B (j + n - 1) / qPochhammer B B j)
      (n20_nu B s n * n14_m 1 B ν -
        (-1) ^ n * B ^ (-zTri n) * qPochhammerInf (-s) B * n20_g B s ν (-B ^ (-n))) := by
    refine (hν'.sub h).congr_fun fun j ↦ ?_
    ring
  refine ⟨hΨ.summable, ?_⟩
  have e1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have e2 : B ^ zTri n * B ^ (-zTri n) = 1 := by
    rw [← zpow_add₀ hB0, add_neg_cancel, zpow_zero]
  rw [n20_Psi, hΨ.tsum_eq, show -(-1) ^ n * B ^ zTri n *
      (n20_nu B s n * n14_m 1 B ν - (-1) ^ n * B ^ (-zTri n) * qPochhammerInf (-s) B *
        n20_g B s ν (-B ^ (-n)) - n14_m 1 B ν * n20_nu B s n) / qPochhammerInf (-s) B =
      ((-1) ^ n * (-1) ^ n) * (B ^ zTri n * B ^ (-zTri n)) * n20_g B s ν (-B ^ (-n)) *
        (qPochhammerInf (-s) B / qPochhammerInf (-s) B) by ring, e1, e2, div_self hs]
  ring

end MockTheta.N20
