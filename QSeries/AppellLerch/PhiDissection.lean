module

public import QSeries.AppellLerch.JacobiQuartic
public import QSeries.AppellLerch.Special
public import QSeries.Identities.Theta
import Mathlib.Tactic

/-!
# Two classical identities for `φ(q) = Σ_{n∈ℤ} q^{n²}` over `ℂ`, in product form

For `q ∈ ℂ`, `0 < |q| < 1`, with `φ(q) = (q²; q²)∞(−q; q²)∞²` (`hasSum_phi`, `jTheta_sq_neg`):

* `qPochhammerInf_phi_dissection`: the 2-dissection `φ(q) = φ(q⁴) + 2q·ψ(q⁸)`,
  `(q²;q²)∞(−q;q²)∞² = (q⁸;q⁸)∞(−q⁴;q⁸)∞² + 2q·(q⁸;q⁸)∞(−q⁸;q⁸)∞²`;
* `qPochhammerInf_phi_sq_add_sq`: `φ(q)² + φ(−q)² = 2φ(q²)²`,
  `((q²;q²)∞(−q;q²)∞²)² + ((q²;q²)∞(q;q²)∞²)² = 2((q⁴;q⁴)∞(−q²;q⁴)∞²)²`.

These are the complex versions of `QSeries.Identities.qPochhammerInf_theta_dissection` and
`qPochhammerInf_theta_sq_add_sq` (non-archimedean rings, `K⸨X⸩`). The first is the splitting of
the sum over `ℤ` into even and odd `n` with Jacobi's triple product; the second follows from the
first at `q`, `−q` and Jacobi's quartic identity `φ(q)⁴ − φ(−q)⁴ = 16q·ψ(q²)⁴`
(`qPochhammerInf_quartic`): `(φ(q)² + φ(−q)²)·(φ(q) − φ(−q))·(φ(q) + φ(−q)) = 16q·ψ(q²)⁴`.
See Berndt, *Ramanujan's Notebooks* III, Ch. 16, Entry 25.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- `Σ_{r∈ℤ} q^{r(r+1)/2} = j(−1; q)`. -/
theorem hasSum_zTri (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun r : ℤ ↦ q ^ zTri r) (jTheta q (-1)) := by
  have h := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr
    (hasSum_jTheta hq0 hq (by norm_num : (-1 : ℂ) ≠ 0))
  refine h.congr_fun fun r ↦ ?_
  have h1 : ((-1 : ℂ) ^ (r + 1)) * (-1) ^ (r + 1) = 1 := by rw [← mul_zpow]; norm_num
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [zTri_eq_zChoose2, show (-1 : ℂ) ^ (r + 1) * q ^ zChoose2 (r + 1) * (-1) ^ (r + 1) =
    q ^ zChoose2 (r + 1) * ((-1) ^ (r + 1) * (-1) ^ (r + 1)) by ring, h1, mul_one]

/-- `(−r; r²)∞ ≠ 0`. -/
theorem qPochhammerInf_neg_sq_ne_zero {r : ℂ} (hr : ‖r‖ < 1) :
    qPochhammerInf (-r) (r ^ 2) ≠ 0 := fun h ↦ by
  have hq := norm_sq_lt_one hr
  have h1 := qPochhammerInf_mul_neg hq r
  have h2 := qPochhammerInf_neg_mul_odd hq
  rw [← h1, h, mul_zero, mul_zero] at h2
  exact zero_ne_one h2

/-- **The 2-dissection of `φ`** over `ℂ`, in product form:
`(q²;q²)∞(−q;q²)∞² = (q⁸;q⁸)∞(−q⁴;q⁸)∞² + 2q·(q⁸;q⁸)∞(−q⁸;q⁸)∞²`. -/
theorem qPochhammerInf_phi_dissection (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) ^ 2 =
      qPochhammerInf (q ^ 8) (q ^ 8) * qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 +
        2 * q * (qPochhammerInf (q ^ 8) (q ^ 8) * qPochhammerInf (-q ^ 8) (q ^ 8) ^ 2) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h40 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have h80 : q ^ 8 ≠ 0 := pow_ne_zero 8 hq0
  have he := hasSum_phi h40 hq4
  have ho := (hasSum_zTri h80 hq8).mul_left q
  have hs := HasSum.int_even_odd (f := fun n : ℤ ↦ q ^ n.natAbs ^ 2) (he.congr_fun fun m ↦ ?_)
    (ho.congr_fun fun m ↦ ?_)
  · have h := (hasSum_phi hq0 hq).unique hs
    rw [jTheta_sq_neg hq0, jTheta_sq_neg h40, jTheta_neg_one hq8, ← pow_mul] at h
    norm_num only at h
    linear_combination h
  · rw [Int.natAbs_mul, mul_pow, ← pow_mul]
    norm_num
  · have e : ((2 * m + 1).natAbs ^ 2 : ℕ) = (8 * zTri m + 1 : ℤ) := by
      have := zTri_mul_two m
      push_cast
      rw [sq_abs]
      linear_combination (-4 : ℤ) * this
    rw [← zpow_natCast q ((2 * m + 1).natAbs ^ 2), e, zpow_add_one₀ hq0, zpow_mul, mul_comm]
    norm_cast

/-- **`φ(q)² + φ(−q)² = 2φ(q²)²`** over `ℂ`, in product form:
`((q²;q²)∞(−q;q²)∞²)² + ((q²;q²)∞(q;q²)∞²)² = 2((q⁴;q⁴)∞(−q²;q⁴)∞²)²`. -/
theorem qPochhammerInf_phi_sq_add_sq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) ^ 2) ^ 2 +
        (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf q (q ^ 2) ^ 2) ^ 2 =
      2 * (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2) ^ 2 := by
  have hq2 := norm_sq_lt_one hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hd := qPochhammerInf_phi_dissection hq0 hq
  have hd' := qPochhammerInf_phi_dissection (neg_ne_zero.mpr hq0) (by rwa [norm_neg])
  have hquart := qPochhammerInf_quartic hq0 hq
  rw [neg_neg, neg_sq, (by decide : Even 8).neg_pow, (by decide : Even 4).neg_pow] at hd'
  -- products
  have p1 := qPochhammerInf_mul_neg hq2 (q ^ 2)
  have p2 := qPochhammerInf_even_mul_odd hq2 (-q ^ 2)
  have p3 := qPochhammerInf_mul_neg hq4 (q ^ 4)
  have p4 := qPochhammerInf_even_mul_odd hq4 (-q ^ 4)
  rw [← pow_mul] at p1 p3
  rw [← pow_mul, show -q ^ 2 * q ^ 2 = -q ^ 4 by ring] at p2
  rw [← pow_mul, show -q ^ 4 * q ^ 4 = -q ^ 8 by ring] at p4
  norm_num only at p1 p2 p3 p4
  have h8 := qPochhammerInf_self_ne_zero hq8
  have hc : qPochhammerInf (-q ^ 4) (q ^ 8) ≠ 0 := by
    have := qPochhammerInf_neg_sq_ne_zero hq4
    rwa [← pow_mul] at this
  have hdn : qPochhammerInf (-q ^ 8) (q ^ 8) ≠ 0 := fun h ↦ by
    have h2 := qPochhammerInf_neg_mul_odd hq8
    rw [h, zero_mul] at h2
    exact zero_ne_one h2
  set J := qPochhammerInf (q ^ 2) (q ^ 2)
  set bp := qPochhammerInf (-q) (q ^ 2)
  set bm := qPochhammerInf q (q ^ 2)
  set N := qPochhammerInf (-q ^ 2) (q ^ 2)
  set E4 := qPochhammerInf (q ^ 4) (q ^ 4)
  set E8 := qPochhammerInf (q ^ 8) (q ^ 8)
  set n2 := qPochhammerInf (-q ^ 2) (q ^ 4)
  set n4 := qPochhammerInf (-q ^ 4) (q ^ 4)
  set c4 := qPochhammerInf (-q ^ 4) (q ^ 8)
  set c8 := qPochhammerInf (-q ^ 8) (q ^ 8)
  -- `J⁴N⁸ = (E4·n2²)²·(E8·c4²)·(E8·c8²)`
  have hprod : J ^ 4 * N ^ 8 = (E4 * n2 ^ 2) ^ 2 * (E8 * c4 ^ 2) * (E8 * c8 ^ 2) := by
    rw [← p3, ← p1, p2, p4]
    ring
  have hcd : 8 * q * ((E8 * c4 ^ 2) * (E8 * c8 ^ 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hq0)
      (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hc)) (mul_ne_zero h8 (pow_ne_zero 2 hdn)))
  refine mul_right_cancel₀ hcd ?_
  have ha : J * bp ^ 2 - J * bm ^ 2 = 4 * q * (E8 * c8 ^ 2) := by linear_combination hd - hd'
  have hb : J * bp ^ 2 + J * bm ^ 2 = 2 * (E8 * c4 ^ 2) := by linear_combination hd + hd'
  have hq' : (J * bp ^ 2) ^ 4 - (J * bm ^ 2) ^ 4 = 16 * q * (J ^ 4 * N ^ 8) := by
    linear_combination J ^ 4 * hquart
  rw [hprod] at hq'
  calc ((J * bp ^ 2) ^ 2 + (J * bm ^ 2) ^ 2) * (8 * q * (E8 * c4 ^ 2 * (E8 * c8 ^ 2)))
      = ((J * bp ^ 2) ^ 2 + (J * bm ^ 2) ^ 2) * ((J * bp ^ 2 - J * bm ^ 2) *
          (J * bp ^ 2 + J * bm ^ 2)) := by rw [ha, hb]; ring
    _ = (J * bp ^ 2) ^ 4 - (J * bm ^ 2) ^ 4 := by ring
    _ = _ := by rw [hq']; ring

end QSeries.AppellLerch
