module

public import MockTheta.N26T48And
public import MockTheta.N26T48b
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# (K5) of v63: `μ(r⁴) + 2r·B(r) = (r²;r²)∞(r⁴;r⁴)∞³(r⁸;r⁸)∞/((r;r)∞²(r¹⁶;r¹⁶)∞²)`

For `r ∈ ℂ`, `0 < |r| < 1` (`n26_t48_K5_holds`); so (K5) is not a hypothesis of Theorem 48 in
Lean. Proof, with `c = r²`, `p = c² = r⁴`:

* the Lambert series of `B` (`n26_t48_hasSum_B`) is the sum over the pairs `n`, `−n−1` of the
  bilateral series `Σ_{n∈ℤ} (−1)ⁿp^{n(n+1)/2}(1 + r·cⁿ)/(1 − c·pⁿ)`, the sum of
  `(p; p)∞³/j(c; p)` (`QSeries.AppellLerch.hasSum_inv_jTheta`) and of
  `−r⁻¹·j(c; p)·m(1, p, c)` (`n26_t48_hasSum_B_lambert`), so that
  `2r·B(r) = 2r·e₄⁵/e₂⁴ − 2m(1, p, c)`;
* `m(1, p, c) = 𝔪(p) − φ(c)⁴/(4(p; p)∞³)` (the half-period,
  `QSeries.AppellLerch.appellLerch_one_half_period`);
* `μ(p) = 2𝔪(p) + (p; p)∞⁵/(2(p²; p²)∞⁴)` (Theorem 48, part 1, with (AL));
* `φ(c)² + φ(−c)² = 2φ(c²)²` and the 2-dissection of `φ` (`n26_t48_K5rhs_eq`).
-/

@[expose] public section

namespace MockTheta.N26

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

variable {r c : ℂ}

/-- `c ∉ (c²)^ℤ`. -/
theorem n26_t48_ne_sq_zpow (hc0 : c ≠ 0) (hc : ‖c‖ < 1) (k : ℤ) : c ≠ (c ^ 2) ^ k := fun h ↦ by
  have hcn := norm_pos_iff.mpr hc0
  have h1 : ‖c‖ ^ (1 : ℤ) = ‖c‖ ^ (2 * k) := by
    rw [zpow_one, ← norm_zpow, zpow_mul, zpow_ofNat, ← h]
  have := zpow_right_injective₀ hcn hc.ne h1
  omega

/-- The sum of the terms `n` and `−n−1` of the bilateral series (`u = rⁿ`, `s = (−1)ⁿ`). -/
theorem n26_t48_pair_alg {u s P : ℂ} (hr0 : r ≠ 0) (hu : u ≠ 0) (h1 : 1 - u ^ 2 * r ≠ 0)
    (h2 : 1 + u ^ 2 * r ≠ 0) :
    s * P / (1 - r ^ 2 * u ^ 4) + r * (s * P * u ^ 2 / (1 - r ^ 2 * u ^ 4)) +
      (-s * P / (1 - r ^ 2 * (u ^ 4 * r ^ 4)⁻¹) +
        r * (-s * P * (u ^ 2 * r ^ 2)⁻¹ / (1 - r ^ 2 * (u ^ 4 * r ^ 4)⁻¹))) =
      s * P * (1 + u ^ 2 * r) / (1 - u ^ 2 * r) := by
  have hd1 : 1 - r ^ 2 * u ^ 4 = (1 - u ^ 2 * r) * (1 + u ^ 2 * r) := by ring
  have hd2 : 1 - r ^ 2 * (u ^ 4 * r ^ 4)⁻¹ =
      -((1 - u ^ 2 * r) * (1 + u ^ 2 * r)) / (u ^ 4 * r ^ 2) := by
    field_simp; ring
  rw [hd1, hd2]
  field_simp
  ring

/-- **The Lambert series of `B` as a theta quotient and an Appell–Lerch sum**: with `c = r²`,
`p = c²`,
`Σ_{n≥0} (−1)ⁿr^{2n(n+1)}(1 + r^{2n+1})/(1 − r^{2n+1}) = (p; p)∞³/j(c; p) − r⁻¹·j(c; p)·m(1, p, c)`.
-/
theorem n26_t48_hasSum_B_lambert (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * r ^ (2 * n * (n + 1)) * (1 + r ^ (2 * n + 1)) /
        (1 - r ^ (2 * n + 1)))
      (qPochhammerInf ((r ^ 2) ^ 2) ((r ^ 2) ^ 2) ^ 3 / jTheta ((r ^ 2) ^ 2) (r ^ 2) -
        r⁻¹ * (jTheta ((r ^ 2) ^ 2) (r ^ 2) * appellLerch 1 ((r ^ 2) ^ 2) (r ^ 2))) := by
  have hc0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hc := n18_norm_sq_lt hr
  have hp0 : (r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hp := n18_norm_sq_lt hc
  have hz := n26_t48_ne_sq_zpow hc0 hc
  have hj := jTheta_ne_zero hp0 hp hc0 hz
  have hT1 := hasSum_inv_jTheta hp0 hp hc0 hz
  have hT2 := hasSum_alTri hp0 hp one_ne_zero hc0 (fun k ↦ by rw [one_mul]; exact hz k)
  have hS := (hT1.add (hT2.mul_left r)).nat_add_neg_add_one
  convert hS using 1
  · funext n
    have hu : r ^ n ≠ 0 := pow_ne_zero n hr0
    have h1 : 1 - (r ^ n) ^ 2 * r ≠ 0 := by
      have := n26_t48_one_sub_odd_ne hr n
      rwa [show r ^ (2 * n + 1) = (r ^ n) ^ 2 * r by ring] at this
    have h2 : 1 + (r ^ n) ^ 2 * r ≠ 0 := by
      have := one_add_pow_ne_zero hr (2 * n)
      rwa [show r ^ (2 * n + 1) = (r ^ n) ^ 2 * r by ring] at this
    have key := n26_t48_pair_alg (s := (-1) ^ n) (P := ((r ^ 2) ^ 2) ^ (n + 1).choose 2)
      hr0 hu h1 h2
    have hz1 : zTri (-((n : ℤ) + 1)) = ((n + 1).choose 2 : ℕ) := by
      rw [← zTri_natCast]
      unfold zTri
      congr 1
      ring
    have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hcast : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have hneg : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -(-1) ^ n := by
      rw [hcast, zpow_neg, zpow_natCast, pow_succ, mul_neg_one, inv_neg,
        inv_eq_of_mul_eq_one_right hs]
    have hpn : ((r ^ 2) ^ 2) ^ (-((n : ℤ) + 1)) = (((r ^ 2) ^ 2) ^ (n + 1))⁻¹ := by
      rw [hcast, zpow_neg, zpow_natCast]
    have hcn : (r ^ 2) ^ (-((n : ℤ) + 1)) = ((r ^ 2) ^ (n + 1))⁻¹ := by
      rw [hcast, zpow_neg, zpow_natCast]
    have hC : r ^ (2 * n * (n + 1)) = ((r ^ 2) ^ 2) ^ (n + 1).choose 2 := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      nlinarith [two_mul_choose_succ_two n]
    rw [hz1, hneg, hpn, hcn, zTri_natCast]
    simp only [zpow_natCast, one_mul]
    rw [hC, show r ^ (2 * n + 1) = (r ^ n) ^ 2 * r by ring,
      show ((r ^ 2) ^ 2) ^ n = (r ^ n) ^ 4 by ring, show (r ^ 2) ^ n = (r ^ n) ^ 2 by ring,
      show ((r ^ 2) ^ 2) ^ (n + 1) = (r ^ n) ^ 4 * r ^ 4 by ring,
      show (r ^ 2) ^ (n + 1) = (r ^ n) ^ 2 * r ^ 2 by ring]
    exact key.symm
  · have e : jTheta ((r ^ 2) ^ 2) (r ^ 2) * appellLerch 1 ((r ^ 2) ^ 2) (r ^ 2) =
        alSum 1 ((r ^ 2) ^ 2) (r ^ 2) := by
      rw [appellLerch, mul_div_cancel₀ _ hj]
    have e2 : r * -(r ^ 2)⁻¹ = -r⁻¹ := by field_simp
    rw [e]
    linear_combination (-(alSum 1 ((r ^ 2) ^ 2) (r ^ 2))) * e2

/-- **(K5)** of v63 (Gordon–McIntosh, survey, eq. (5.2), in the form corrected in v63) holds
for every `r ∈ ℂ` with `0 < |r| < 1`:
`μ(r⁴) + 2r·B(r) = (r²;r²)∞(r⁴;r⁴)∞³(r⁸;r⁸)∞/((r;r)∞²(r¹⁶;r¹⁶)∞²)`. -/
theorem n26_t48_K5_holds (hr0 : r ≠ 0) (hr : ‖r‖ < 1) : n26_t48_K5 r := by
  have hc0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hc := n18_norm_sq_lt hr
  have hp0 : (r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hp := n18_norm_sq_lt hc
  have hB : n26_t48_B r = _ := (n26_t48_hasSum_B hr0 hr).2.tsum_eq
  rw [(n26_t48_hasSum_B_lambert hr0 hr).tsum_eq, jTheta_sq_self hc0] at hB
  have h1 : appellLerch 1 ((r ^ 2) ^ 2) (-1) = _ :=
    (n26_t48_part1_of_AL hp0 hp (n26_t48_AL_holds hp0 hp)).1
  have hh := appellLerch_one_half_period hc0 hc
  rw [jTheta_sq_neg hc0] at hh
  have hsq := qPochhammerInf_phi_sq_add_sq hc0 hc
  have ne2 := n26_t48_negE_pow hr 2 (by norm_num)
  have n2 := n26_t48_negS_pow hr 2 (by norm_num)
  have o2 := n26_t48_oddS_pow hr 2 (by norm_num)
  have n4 := n26_t48_negS_pow hr 4 (by norm_num)
  simp only [Nat.reduceMul] at ne2 n2 o2 n4
  simp only [← pow_mul, Nat.reduceMul] at hB h1 hh hsq
  rw [n2, o2, n4] at hsq
  rw [ne2, o2] at hB
  rw [n2] at hh
  simp only [n26_t48_e_def] at hB h1 hh hsq
  have := n26_t48_e_ne hr (k := 2) (by norm_num)
  have := n26_t48_e_ne hr (k := 4) (by norm_num)
  have := n26_t48_e_ne hr (k := 8) (by norm_num)
  have := n26_t48_e_ne hr (k := 16) (by norm_num)
  rw [n26_t48_K5_iff, n26_t48_K5rhs_eq hr0 hr]
  linear_combination (norm := (field_simp; ring)) (2 * r) * hB - 2 * hh - 2 * h1 +
    (n26_t48_e r 4 ^ 7 / (2 * n26_t48_e r 2 ^ 4 * n26_t48_e r 8 ^ 4)) * hsq

end MockTheta.N26
