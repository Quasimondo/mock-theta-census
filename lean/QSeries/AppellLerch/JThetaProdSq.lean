module

public import QSeries.AppellLerch.JThetaDissect
public import QSeries.AppellLerch.ThetaPairProduct
public import QSeries.Analytic.QuintupleAnalytic
import Mathlib.Tactic

/-!
# `j(x; q)·j(y; q²)` as a sum of three products, and the quintuple product in `j`-form

For `0 < ‖q‖ < 1` and `x, y ≠ 0`:

* `jTheta_mul_jTheta_sq` (Hickerson–Mortenson (1.4f) type, the case `j(x; q)j(y; q²)`):
  `j(x; q)j(y; q²) = Σ_{k=0}^{2} (−1)ᵏq^{k(k−1)/2}xᵏ j(−qᵏxy; q³) j(q^{3−2k}y/x²; q⁶)`,
  from the product of the two triple-product series reindexed by `(a, b) = (d − 2e + k, d + e)`;
* `jTheta_quintuple`: the quintuple product identity
  `j(−p²z³; p³) − j(−p²z⁻³; p³)/z = (p; p)∞(zp; p)∞(z⁻¹; p)∞(z²p; p²)∞(p/z²; p²)∞`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex

noncomputable section

variable {q x y : ℂ}

/-- The reindexing `(k, d, e) ↦ (d − 2e + k, d + e)` of `ℤ²`. -/
def jpsEquiv : Fin 3 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun t := (t.2.1 - 2 * t.2.2 + t.1, t.2.1 + t.2.2)
  invFun p := (⟨((p.1 + 2 * p.2) % 3).toNat, by omega⟩,
    ((p.1 + 2 * p.2) / 3, p.2 - (p.1 + 2 * p.2) / 3))
  left_inv t := by
    obtain ⟨⟨k, hk⟩, d, e⟩ := t
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega⟩

lemma jps_norm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : ℂ} (hw : w ≠ 0) :
    Summable fun n : ℤ ↦ ‖(-1) ^ n * q ^ zChoose2 n * w ^ n‖ := by
  refine (summable_norm_jTheta_term hq0 hq hw).congr fun n ↦ ?_
  simp [norm_zpow]

lemma jps_pow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) (hm : 0 < m) :
    q ^ m ≠ 0 ∧ ‖q ^ m‖ < 1 :=
  ⟨pow_ne_zero m hq0, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hm.ne'⟩

/-- The term identity behind `jTheta_mul_jTheta_sq`. -/
lemma jps_term (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (k d e : ℤ) :
    (-1) ^ (d - 2 * e + k) * q ^ zChoose2 (d - 2 * e + k) * x ^ (d - 2 * e + k) *
        ((-1) ^ (d + e) * (q ^ 2) ^ zChoose2 (d + e) * y ^ (d + e)) =
      (-1) ^ k * q ^ zChoose2 k * x ^ k *
        ((-1) ^ d * (q ^ 3) ^ zChoose2 d * (-(q ^ k * x * y)) ^ d *
          ((-1) ^ e * (q ^ 6) ^ zChoose2 e * (q ^ (3 - 2 * k) * y / x ^ 2) ^ e)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hx
  obtain ⟨η, rfl⟩ := ht_exists_exp hy
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  rw [neg_eq_neg_one_mul (_ * _), hπ, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul,
    ← exp_nat_mul]
  ht_mono_with h2 (-e)

/-- **`j(x; q)·j(y; q²)` as three products** (Hickerson–Mortenson (1.4f) type):
`j(x; q)j(y; q²) = Σ_{k=0}^{2} (−1)ᵏq^{k(k−1)/2}xᵏ j(−qᵏxy; q³) j(q^{3−2k}y/x²; q⁶)`. -/
theorem jTheta_mul_jTheta_sq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    jTheta q x * jTheta (q ^ 2) y =
      jTheta (q ^ 3) (-(x * y)) * jTheta (q ^ 6) (q ^ 3 * y / x ^ 2) -
        x * jTheta (q ^ 3) (-(q * x * y)) * jTheta (q ^ 6) (q * y / x ^ 2) +
        q * x ^ 2 * jTheta (q ^ 3) (-(q ^ 2 * x * y)) * jTheta (q ^ 6) (y / (q * x ^ 2)) := by
  obtain ⟨h20, h2⟩ := jps_pow hq0 hq 2 (by norm_num)
  obtain ⟨h30, h3⟩ := jps_pow hq0 hq 3 (by norm_num)
  obtain ⟨h60, h6⟩ := jps_pow hq0 hq 6 (by norm_num)
  have hf := hasSum_jTheta hq0 hq hx
  have hg := hasSum_jTheta h20 h2 hy
  have hfg := hf.mul hg (summable_mul_of_summable_norm (jps_norm hq0 hq hx) (jps_norm h20 h2 hy))
  have hfg' := (jpsEquiv.hasSum_iff (f := fun p : ℤ × ℤ ↦
    (-1) ^ p.1 * q ^ zChoose2 p.1 * x ^ p.1 * ((-1) ^ p.2 * (q ^ 2) ^ zChoose2 p.2 * y ^ p.2))).mpr
    hfg
  have hk : ∀ k : Fin 3, HasSum
      (fun t : ℤ × ℤ ↦ (-1) ^ (t.1 - 2 * t.2 + (k : ℤ)) * q ^ zChoose2 (t.1 - 2 * t.2 + (k : ℤ)) *
        x ^ (t.1 - 2 * t.2 + (k : ℤ)) * ((-1) ^ (t.1 + t.2) * (q ^ 2) ^ zChoose2 (t.1 + t.2) *
          y ^ (t.1 + t.2)))
      ((-1) ^ (k : ℤ) * q ^ zChoose2 (k : ℤ) * x ^ (k : ℤ) *
        (jTheta (q ^ 3) (-(q ^ (k : ℤ) * x * y)) *
          jTheta (q ^ 6) (q ^ (3 - 2 * (k : ℤ)) * y / x ^ 2))) := by
    intro k
    have hu0 : -(q ^ (k : ℤ) * x * y) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hx) hy)
    have hv0 : q ^ (3 - 2 * (k : ℤ)) * y / x ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hy) (pow_ne_zero 2 hx)
    have hu := hasSum_jTheta h30 h3 hu0
    have hv := hasSum_jTheta h60 h6 hv0
    have huv := (hu.mul hv (summable_mul_of_summable_norm (jps_norm h30 h3 hu0)
      (jps_norm h60 h6 hv0))).mul_left ((-1) ^ (k : ℤ) * q ^ zChoose2 (k : ℤ) * x ^ (k : ℤ))
    refine huv.congr_fun fun t ↦ ?_
    exact jps_term hq0 hx hy k t.1 t.2
  have hsum := hfg'.prod_fiberwise fun k ↦ by
    simpa [jpsEquiv] using hk k
  rw [hsum.unique (hasSum_fintype _), Fin.sum_univ_three]
  have c1 : zChoose2 1 = 0 := by decide
  have c2 : zChoose2 2 = 1 := by decide
  have c0 : zChoose2 0 = 0 := by decide
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    c0, c1, c2, zpow_zero, zpow_one, mul_zero, sub_zero, mul_one]
  rw [show (3 : ℤ) - 2 * 2 = -1 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num, zpow_neg_one,
    zpow_one, show q⁻¹ * y / x ^ 2 = y / (q * x ^ 2) by field_simp]
  norm_num
  ring

/-- **The quintuple product identity in `j`-form**: for `0 < ‖p‖ < 1`, `z ≠ 0`,
`j(−p²z³; p³) − j(−p²z⁻³; p³)/z = (p; p)∞(zp; p)∞(z⁻¹; p)∞(z²p; p²)∞(p/z²; p²)∞`. -/
theorem jTheta_quintuple {p z : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (hz : z ≠ 0) :
    jTheta (p ^ 3) (-(p ^ 2 * z ^ 3)) - jTheta (p ^ 3) (-(p ^ 2 / z ^ 3)) / z =
      qPochhammerInf p p * qPochhammerInf (z * p) p * qPochhammerInf z⁻¹ p *
        qPochhammerInf (z ^ 2 * p) (p ^ 2) * qPochhammerInf (p / z ^ 2) (p ^ 2) := by
  obtain ⟨h30, h3⟩ := jps_pow hp0 hp 3 (by norm_num)
  have ha : -(p ^ 2 * z ^ 3) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hp0)
    (pow_ne_zero 3 hz))
  have hb : -(p ^ 2 / z ^ 3) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hp0)
    (pow_ne_zero 3 hz))
  have h1 := hasSum_jTheta h30 h3 ha
  have h2 := (hasSum_jTheta h30 h3 hb).div_const z
  have hQ := QSeries.Analytic.Quintuple.hasSum_quintuple_an hp0 hp hz
  refine (h1.sub h2).unique (hQ.congr_fun fun n ↦ ?_)
  have hP : QSeries.Analytic.Quintuple.zP (-n) = 3 * zChoose2 n + 2 * n := by
    have h1 := QSeries.Analytic.Quintuple.zP_mul_two (-n)
    have h2 := zChoose2_mul_two n
    have : QSeries.Analytic.Quintuple.zP (-n) * 2 = (3 * zChoose2 n + 2 * n) * 2 := by
      linear_combination h1 - 3 * h2
    omega
  rw [hP, mul_sub]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hp0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hz
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  rw [neg_eq_neg_one_mul (_ * _), neg_eq_neg_one_mul (_ / _), hπ, ← exp_nat_mul, ← exp_nat_mul,
    ← exp_nat_mul]
  congr 1
  · ht_mono_with h2 n
  · ht_mono_with h2 n

end

end QSeries.AppellLerch
