module

public import QSeries.AppellLerch.WeierstrassP
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The theta quotient `j(z; q)/j(−z; q)`: partial fractions and Laurent series

For `q ∈ ℂ`, `0 < |q| < 1`, let

`S(z) = ½ − Σ_{n≥0} (−1)ⁿzqⁿ/(1 + zqⁿ) + Σ_{n≥1} (−1)ⁿ(qⁿ/z)/(1 + qⁿ/z)`

(`tqS`; the two sums are one sum over `ℤ` of `tqTerm`). Then

* `jTheta_div_jTheta_neg`: `j(z; q)/j(−z; q) = [j(−1; q)/(q; q)∞³]·S(z)` for `z ∉ −q^ℤ`;
* `hasSum_tqS_laurent`: `S(z) = ½ + Σ_{k≥1} (−1)ᵏ(zᵏ + qᵏz^{−k})/(1 + qᵏ)` for `|q| < |z| < 1`.

Proof of the first: `Ŝ(z) = S(z)·j(−z)` (`tqHat`) is holomorphic on `ℂ ∖ {0}`,
`D = j(z) − [j(−1)/(q)∞³]·Ŝ(z)` satisfies `D(qz) = −D(z)/z` and `D(−1) = 0`, so `D/j(−z)` is
holomorphic and changes sign under `z ↦ qz`; it is `q²`-periodic, hence constant, hence `0`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-- The numerators of the partial fractions of `S`. -/
noncomputable def tqCoef (q z : ℂ) (m : ℤ) : ℂ :=
  if 0 ≤ m then -((-1) ^ m * z * q ^ m) else (-1) ^ m

/-- The partial fractions of `S`: `−(−1)ᵐzqᵐ/(1 + zqᵐ)` for `m ≥ 0`, `(−1)ᵐ/(1 + zqᵐ)` for
`m < 0`. -/
noncomputable def tqTerm (q z : ℂ) (m : ℤ) : ℂ := tqCoef q z m / (1 + z * q ^ m)

/-- `S(z) = ½ + Σ_{m∈ℤ}` of the partial fractions. -/
noncomputable def tqS (q z : ℂ) : ℂ := 1 / 2 + ∑' m : ℤ, tqTerm q z m

/-- `Ŝ(z) = S(z)·j(−z; q)`, holomorphic on `ℂ ∖ {0}`. -/
noncomputable def tqHat (q z : ℂ) : ℂ :=
  jTheta q (-z) / 2 + ∑' m : ℤ, tqCoef q z m * jDiv q m (-z)

/-- `|(−1)ᵐ| = 1`. -/
theorem norm_neg_one_zpow (m : ℤ) : ‖(-1 : ℂ) ^ m‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

/-- A bound for the numerators of the partial fractions of `S`. -/
theorem norm_tqCoef_le {b : ℝ} {z : ℂ} (h2 : ‖z‖ ≤ b) (m : ℤ) :
    ‖tqCoef q z m‖ * ‖q‖ ^ (-m).toNat ≤ (1 + b) * ‖q‖ ^ m.natAbs := by
  have hb : 0 ≤ b := (norm_nonneg z).trans h2
  have hr := norm_nonneg q
  by_cases hm : 0 ≤ m
  · have e : ‖q‖ ^ m = ‖q‖ ^ m.natAbs := by
      rw [← zpow_natCast, Int.natAbs_of_nonneg hm]
    rw [tqCoef, ite_eq_left hm, show (-m).toNat = 0 by omega, pow_zero, mul_one, norm_neg, norm_mul,
      norm_mul, norm_neg_one_zpow, one_mul, norm_zpow, e]
    gcongr
    linarith
  · rw [tqCoef, ite_eq_right hm, norm_neg_one_zpow, one_mul, show (-m).toNat = m.natAbs by omega]
    exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- The constant in the bound of the terms of `Ŝ` on `a ≤ |z| ≤ b`. -/
noncomputable def tqBound (q : ℂ) (a b : ℝ) : ℝ :=
  (1 + b) * ((1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖)

/-- A bound for the terms of `Ŝ` on `a ≤ |z| ≤ b`. -/
theorem norm_tqHatTerm_le (hq : ‖q‖ < 1) {a b : ℝ} (ha : 0 < a) {z : ℂ}
    (h1 : a ≤ ‖z‖) (h2 : ‖z‖ ≤ b) (m : ℤ) :
    ‖tqCoef q z m * jDiv q m (-z)‖ ≤ tqBound q a b * ‖q‖ ^ m.natAbs := by
  have h := norm_jDiv_le_pow hq ha (u := -z) (b := b) (by rw [norm_neg]; exact h1)
    (by rw [norm_neg]; exact h2) m
  set C := (1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have hc := norm_tqCoef_le (q := q) h2 m
  rw [norm_mul, tqBound, ← hC]
  calc ‖tqCoef q z m‖ * ‖jDiv q m (-z)‖ ≤ ‖tqCoef q z m‖ * (C * ‖q‖ ^ (-m).toNat) := by gcongr
    _ = C * (‖tqCoef q z m‖ * ‖q‖ ^ (-m).toNat) := by ring
    _ ≤ C * ((1 + b) * ‖q‖ ^ m.natAbs) := by gcongr
    _ = _ := by ring

/-- `Ŝ` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_tqHat (hq : ‖q‖ < 1) : DifferentiableOn ℂ (tqHat q) {0}ᶜ := by
  intro u0 hu0
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  set U : Set ℂ := {u | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUsub : U ⊆ {0}ᶜ := fun u hu h0 ↦ by
    rw [mem_singleton_iff] at h0
    subst h0
    have := hu.1
    rw [norm_zero] at this
    linarith
  have hsum : Summable fun k : ℤ ↦ tqBound q (‖u0‖ / 2) (2 * ‖u0‖) * ‖q‖ ^ k.natAbs :=
    (summable_pow_natAbs (norm_nonneg q) hq).mul_left _
  have hcoef : ∀ k : ℤ, Differentiable ℂ fun u : ℂ ↦ tqCoef q u k := fun k ↦ by
    unfold tqCoef
    split_ifs <;> fun_prop
  have hneg : DifferentiableOn ℂ (fun u : ℂ ↦ -u) U := differentiable_neg.differentiableOn
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (k : ℤ) (u : ℂ) ↦ tqCoef q u k * jDiv q k (-u)) hsum
    (fun k ↦ (hcoef k).differentiableOn.mul
      ((differentiableOn_jDiv hq k).comp hneg fun u hu ↦ neg_ne_zero.mpr (hUsub hu))) hUo
    (fun k u hu ↦ norm_tqHatTerm_le hq (by positivity) hu.1.le hu.2.le k)
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  have hj : DifferentiableAt ℂ (fun u : ℂ ↦ jTheta q (-u) / 2) u0 :=
    (((differentiableOn_jTheta hq).differentiableAt
      (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hu0))).comp u0
        differentiable_neg.differentiableAt).div_const 2
  exact ((hj.add (hd.differentiableAt (hUo.mem_nhds hmem))).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-- The terms of `Ŝ` are those of `S` times `j(−z)`. -/
theorem tqHatTerm_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, -z ≠ q ^ k) (m : ℤ) :
    tqCoef q z m * jDiv q m (-z) = tqTerm q z m * jTheta q (-z) := by
  have h1 : (1 + z * q ^ m) * jDiv q m (-z) = jTheta q (-z) := by
    rw [← one_sub_mul_jDiv hq0 hq m (neg_ne_zero.mpr hz0)]; ring
  have h2 : 1 + z * q ^ m ≠ 0 := by
    have := one_sub_mul_zpow_ne_zero hz m
    rwa [show 1 - q ^ m * -z = 1 + z * q ^ m by ring] at this
  rw [tqTerm, ← h1, div_mul_eq_mul_div, eq_div_iff h2]
  ring

/-- The partial fractions of `S` are absolutely summable for `z ∉ −q^ℤ`. -/
theorem summable_tqTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, -z ≠ q ^ k) : Summable (tqTerm q z) := by
  have hj := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hz0) hz
  have hzn := norm_pos_iff.mpr hz0
  have hs : Summable fun k : ℤ ↦ tqCoef q z k * jDiv q k (-z) :=
    Summable.of_norm_bounded
      ((summable_pow_natAbs (norm_nonneg q) hq).mul_left (tqBound q ‖z‖ ‖z‖))
      (norm_tqHatTerm_le hq hzn le_rfl le_rfl)
  refine (hs.div_const (jTheta q (-z))).congr fun k ↦ ?_
  rw [tqHatTerm_eq hq0 hq hz0 hz, mul_div_cancel_right₀ _ hj]

/-- `Ŝ(z) = S(z)·j(−z)` off `−q^ℤ`. -/
theorem tqHat_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, -z ≠ q ^ k) : tqHat q z = tqS q z * jTheta q (-z) := by
  rw [tqHat, tqS, add_mul, ← tsum_mul_right]
  congr 1
  · ring
  · exact tsum_congr fun k ↦ tqHatTerm_eq hq0 hq hz0 hz k

/-- The partial fractions of `S` at `qz`: a shift of `m`, up to the term `m = −1`. -/
theorem tqTerm_mul_q (hq0 : q ≠ 0) {z : ℂ} (h1 : 1 + z ≠ 0) (m : ℤ) :
    tqTerm q (q * z) m = -tqTerm q z (m + 1) - if m = -1 then 1 else 0 := by
  have hD : 1 + q * z * q ^ m = 1 + z * q ^ (m + 1) := by rw [zpow_add_one₀ hq0]; ring
  have hs : (-1 : ℂ) ^ (m + 1) = -(-1) ^ m := by rw [zpow_add_one₀ (by norm_num)]; ring
  rw [tqTerm, tqTerm, hD]
  rcases lt_trichotomy m (-1) with hm | hm | hm
  · rw [tqCoef, tqCoef, ite_eq_right (show ¬(0 : ℤ) ≤ m by omega),
      ite_eq_right (show ¬(0 : ℤ) ≤ m + 1 by omega), ite_eq_right (show ¬m = -1 by omega), hs]
    ring
  · subst hm
    rw [tqCoef, tqCoef, ite_eq_right (show ¬(0 : ℤ) ≤ -1 by omega),
      ite_eq_left (show (0 : ℤ) ≤ -1 + 1 by omega), ite_eq_left rfl]
    norm_num
    field_simp
    ring
  · rw [tqCoef, tqCoef, ite_eq_left (show (0 : ℤ) ≤ m by omega),
      ite_eq_left (show (0 : ℤ) ≤ m + 1 by omega), ite_eq_right (show ¬m = -1 by omega), hs,
      zpow_add_one₀ hq0]
    ring

/-- `S(qz) = −S(z)`. -/
theorem tqS_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, -z ≠ q ^ k) : tqS q (q * z) = -tqS q z := by
  have h1 : 1 + z ≠ 0 := fun h ↦ hz 0 (by rw [zpow_zero]; linear_combination -h)
  have hs := summable_tqTerm hq0 hq hz0 hz
  have hs1 : Summable fun m : ℤ ↦ tqTerm q z (m + 1) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs
  have he : ∑' m : ℤ, tqTerm q z (m + 1) = ∑' m : ℤ, tqTerm q z m :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (tqTerm q z)
  have hi := hasSum_ite_eq (-1 : ℤ) (1 : ℂ)
  rw [tqS, tqS, tsum_congr (tqTerm_mul_q hq0 h1), hs1.neg.tsum_sub hi.summable, tsum_neg, he,
    hi.tsum_eq]
  ring

/-- `Ŝ(−1) = (q; q)∞³`. -/
theorem tqHat_neg_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : tqHat q (-1) = qPochhammerInf q q ^ 3 := by
  rw [tqHat, neg_neg, jTheta_one hq, zero_div, zero_add, tsum_eq_single 0 fun k hk ↦ by
    rw [jDiv_one_of_ne hq0 hq hk, mul_zero]]
  rw [jDiv_zero_one, tqCoef, ite_eq_left le_rfl]
  simp

/-- `Ŝ(qz) = −Ŝ(z)/z`. -/
theorem tqHat_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    tqHat q (q * z) = -(tqHat q z / z) := by
  have hc := (differentiableOn_tqHat hq).continuousOn
  refine eq_of_eq_off_countable (countable_zpow_div q (neg_ne_zero.mpr one_ne_zero))
    (f := fun u ↦ tqHat q (q * u)) (g := fun u ↦ -(tqHat q u / u)) ?_ ?_ ?_ hz
  · exact hc.comp (continuous_const.mul continuous_id).continuousOn fun v hv ↦ mul_ne_zero hq0 hv
  · exact (hc.div continuousOn_id fun v hv ↦ hv).neg
  · intro v hv hvS
    have hvS' : ∀ k : ℤ, -v ≠ q ^ k := fun k hk ↦ hvS ⟨k, by rw [neg_one_mul]; exact hk⟩
    have hqv : ∀ k : ℤ, -(q * v) ≠ q ^ k := fun k hk ↦ hvS' (k - 1) (by
      rw [zpow_sub_one₀ hq0, ← hk]; field_simp)
    change tqHat q (q * v) = -(tqHat q v / v)
    rw [tqHat_eq hq0 hq (mul_ne_zero hq0 hv) hqv, tqHat_eq hq0 hq hv hvS',
      tqS_mul_q hq0 hq hv hvS', show -(q * v) = q * -v by ring,
      jTheta_mul_q hq0 hq (neg_ne_zero.mpr hv)]
    field_simp

/-- The function `D` of the proof of `jTheta_eq_tqHat`. -/
noncomputable def tqD (q z : ℂ) : ℂ :=
  jTheta q z - jTheta q (-1) / qPochhammerInf q q ^ 3 * tqHat q z

/-- `D(qz) = −D(z)/z`. -/
theorem tqD_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    tqD q (q * z) = -z⁻¹ * tqD q z := by
  rw [tqD, tqD, jTheta_mul_q hq0 hq hz, tqHat_mul_q hq0 hq hz]
  field_simp
  ring

/-- `j(z; q) = [j(−1; q)/(q; q)∞³]·Ŝ(z)` on `ℂ ∖ {0}`. -/
theorem jTheta_eq_tqHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    jTheta q z = jTheta q (-1) / qPochhammerInf q q ^ 3 * tqHat q z := by
  have hJ := qPochhammerInf_self_ne_zero hq
  have h10 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hDd : DifferentiableOn ℂ (tqD q) {0}ᶜ :=
    (differentiableOn_jTheta hq).sub ((differentiableOn_const _).mul (differentiableOn_tqHat hq))
  have hD1 : tqD q (-1) = 0 := by
    rw [tqD, tqHat_neg_one hq0 hq, div_mul_cancel₀ _ (pow_ne_zero 3 hJ), sub_self]
  obtain ⟨g, hgd, hg⟩ := exists_eq_jTheta_mul hq0 hq hDd h10 fun k ↦ by
    have := zero_of_zpow_mul hq0 (f := tqD q) (c := fun x ↦ -x⁻¹)
      (fun x hx ↦ neg_ne_zero.mpr (inv_ne_zero hx)) (fun x hx ↦ tqD_mul_q hq0 hq hx) k h10 hD1
    rw [mul_neg_one] at this
    rw [div_neg, div_one]
    exact this
  have hgc := hgd.continuousOn
  have hgq : ∀ v : ℂ, v ≠ 0 → g (q * v) = -g v := fun v hv ↦ by
    refine eq_of_eq_off_countable (countable_zpow_div q h10) (f := fun v ↦ g (q * v))
      (g := fun v ↦ -g v)
      (hgc.comp (continuous_const.mul continuous_id).continuousOn fun v hv ↦ mul_ne_zero hq0 hv)
      hgc.neg (fun v hv hvS ↦ ?_) hv
    have hvS' : ∀ k : ℤ, -v ≠ q ^ k := fun k hk ↦ hvS ⟨k, by rw [neg_one_mul]; exact hk⟩
    have hj := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hv) hvS'
    have e := hg (q * v) (mul_ne_zero hq0 hv)
    rw [tqD_mul_q hq0 hq hv, hg v hv, show -1 * (q * v) = q * -v by ring,
      jTheta_mul_q hq0 hq (neg_ne_zero.mpr hv), neg_one_mul] at e
    change g (q * v) = -g v
    have h3 : jTheta q (-v) * (g (q * v) + g v) =
        v * (-(jTheta q (-v) / -v) * g (q * v) - -v⁻¹ * (jTheta q (-v) * g v)) := by
      field_simp
      ring
    rw [← e, sub_self, mul_zero] at h3
    linear_combination (mul_eq_zero.mp h3).resolve_left hj
  have hg2 : ∀ v : ℂ, v ≠ 0 → g (q ^ 2 * v) = g v := fun v hv ↦ by
    rw [pow_two, mul_assoc, hgq _ (mul_ne_zero hq0 hv), hgq v hv, neg_neg]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hconst : ∀ v : ℂ, v ≠ 0 → g v = g 1 := fun v hv ↦
    eq_of_mul_periodic (pow_ne_zero 2 hq0) hq2 hgd hg2 hv
  have hg1 : g 1 = 0 := by
    have a := hconst q hq0
    have b := hgq 1 one_ne_zero
    rw [mul_one] at b
    linear_combination (b - a) / 2
  have h := hg z hz
  rw [hconst z hz, hg1, mul_zero, tqD] at h
  exact sub_eq_zero.mp h

/-- **Partial fractions of the theta quotient**: for `z ∉ −q^ℤ`,
`j(z; q)/j(−z; q) = [j(−1; q)/(q; q)∞³]·S(z)`. -/
theorem jTheta_div_jTheta_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, -z ≠ q ^ k) :
    jTheta q z / jTheta q (-z) = jTheta q (-1) / qPochhammerInf q q ^ 3 * tqS q z := by
  have hj := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hz0) hz
  rw [jTheta_eq_tqHat hq0 hq hz0, tqHat_eq hq0 hq hz0 hz, div_eq_iff hj]
  ring

/-! ### The Laurent series of `S` in the annulus `|q| < |z| < 1` -/

/-- The part `m ≥ 0`: `−Σ_{n≥0} (−1)ⁿzqⁿ/(1 + zqⁿ) = Σ_{k≥1} (−1)ᵏzᵏ/(1 + qᵏ)` for `|z| < 1`. -/
theorem hasSum_tqTerm_nat (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) * z ^ (k + 1) / (1 + q ^ (k + 1)))
      (∑' n : ℕ, tqTerm q z n) ∧ Summable fun n : ℕ ↦ tqTerm q z n := by
  set f : ℕ × ℕ → ℂ :=
    fun x ↦ (-1) ^ x.1 * ((-1) ^ (x.2 + 1) * z ^ (x.2 + 1) * (q ^ x.1) ^ (x.2 + 1)) with hf
  have hr := norm_nonneg q
  have hzn := norm_nonneg z
  have hfs : Summable f := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hq).mul_of_nonneg
      (summable_geometric_of_lt_one hzn hz) (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun x ↦ ?_
    simp only [hf, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 : ‖z‖ ^ (x.2 + 1) ≤ ‖z‖ ^ x.2 := pow_le_pow_of_le_one hzn hz.le (Nat.le_succ _)
    have h2 : (‖q‖ ^ x.1) ^ (x.2 + 1) ≤ ‖q‖ ^ x.1 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr hq.le (by nlinarith [Nat.zero_le (x.1 * x.2)])
    calc _ ≤ ‖z‖ ^ x.2 * ‖q‖ ^ x.1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hrow : ∀ n : ℕ, HasSum (fun k ↦ f (n, k)) (tqTerm q z n) := fun n ↦ by
    have hξ : ‖(-1 : ℂ) * (z * q ^ n)‖ < 1 := by
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right hzn (pow_le_one₀ hr hq.le)).trans_lt hz
    have h := (hasSum_geometric_of_norm_lt_one hξ).mul_left ((-1) ^ n * ((-1) * (z * q ^ n)))
    rw [show (1 : ℂ) - (-1) * (z * q ^ n) = 1 + z * q ^ n by ring] at h
    have e : tqTerm q z n = (-1) ^ n * ((-1) * (z * q ^ n)) * (1 + z * q ^ n)⁻¹ := by
      rw [tqTerm, tqCoef, ite_eq_left (Int.natCast_nonneg n), zpow_natCast, zpow_natCast,
        div_eq_mul_inv]
      ring
    rw [e]
    refine h.congr_fun fun k ↦ ?_
    simp only [hf]
    ring
  have hcol : ∀ k : ℕ, HasSum (fun n ↦ f (n, k))
      ((-1) ^ (k + 1) * z ^ (k + 1) / (1 + q ^ (k + 1))) := fun k ↦ by
    have hξ : ‖(-1 : ℂ) * q ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
      exact pow_lt_one₀ hr hq (Nat.succ_ne_zero k)
    have h := (hasSum_geometric_of_norm_lt_one hξ).mul_left ((-1) ^ (k + 1) * z ^ (k + 1))
    rw [show (1 : ℂ) - (-1) * q ^ (k + 1) = 1 + q ^ (k + 1) by ring, ← div_eq_mul_inv] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [hf]
    ring
  have h1 := hfs.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hfs.hasSum).prod_fiberwise hcol
  rw [← h1.tsum_eq] at h2
  exact ⟨h2, h1.summable⟩

/-- The part `m < 0`: `Σ_{n≥1} (−1)ⁿ(qⁿ/z)/(1 + qⁿ/z) = Σ_{k≥1} (−1)ᵏqᵏz^{−k}/(1 + qᵏ)` for
`|q| < |z|`. -/
theorem hasSum_tqTerm_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) * (q ^ (k + 1) / z ^ (k + 1)) / (1 + q ^ (k + 1)))
      (∑' n : ℕ, tqTerm q z (-((n : ℤ) + 1))) ∧
    Summable fun n : ℕ ↦ tqTerm q z (-((n : ℤ) + 1)) := by
  set f : ℕ × ℕ → ℂ :=
    fun x ↦ (-1) ^ (x.1 + 1) * ((-1) ^ x.2 * (q ^ (x.1 + 1) / z) ^ (x.2 + 1)) with hf
  have hr := norm_nonneg q
  have hzn : 0 < ‖z‖ := hr.trans_lt hqz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzn
  have hρ0 : 0 ≤ ‖q‖ / ‖z‖ := div_nonneg hr hzn.le
  have hρ : ‖q‖ / ‖z‖ < 1 := (div_lt_one hzn).mpr hqz
  have hfs : Summable f := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hq).mul_of_nonneg
      (summable_geometric_of_lt_one hρ0 hρ) (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun x ↦ ?_
    simp only [hf, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div]
    have e : ‖q‖ ^ (x.1 + 1) / ‖z‖ = ‖q‖ / ‖z‖ * ‖q‖ ^ x.1 := by rw [pow_succ]; ring
    have h1 : (‖q‖ / ‖z‖) ^ (x.2 + 1) ≤ (‖q‖ / ‖z‖) ^ x.2 :=
      pow_le_pow_of_le_one hρ0 hρ.le (Nat.le_succ _)
    have h2 : (‖q‖ ^ x.1) ^ (x.2 + 1) ≤ ‖q‖ ^ x.1 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr hq.le (by nlinarith [Nat.zero_le (x.1 * x.2)])
    rw [e, mul_pow]
    calc _ ≤ (‖q‖ / ‖z‖) ^ x.2 * ‖q‖ ^ x.1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hrow : ∀ n : ℕ, HasSum (fun k ↦ f (n, k)) (tqTerm q z (-((n : ℤ) + 1))) := fun n ↦ by
    have hW : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
    have hξ : ‖(-1 : ℂ) * (q ^ (n + 1) / z)‖ < 1 := by
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_div, norm_pow, div_lt_one hzn]
      exact (pow_le_of_le_one hr hq.le (by omega)).trans_lt hqz
    have hd : 1 + q ^ (n + 1) / z ≠ 0 := fun h ↦ by
      have h1 : (-1 : ℂ) * (q ^ (n + 1) / z) = 1 := by linear_combination -h
      rw [h1, norm_one] at hξ
      exact lt_irrefl _ hξ
    have hd' : q ^ (n + 1) + z ≠ 0 := fun h ↦ hd (by field_simp; linear_combination h)
    have h := (hasSum_geometric_of_norm_lt_one hξ).mul_left
      ((-1) ^ (n + 1) * (q ^ (n + 1) / z))
    rw [show (1 : ℂ) - (-1) * (q ^ (n + 1) / z) = 1 + q ^ (n + 1) / z by ring] at h
    have hs : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = (-1) ^ (n + 1) := by
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, inv_neg_one]
    have hqn : q ^ (-((n : ℤ) + 1)) = (q ^ (n + 1))⁻¹ := by
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have e : tqTerm q z (-((n : ℤ) + 1)) =
        (-1) ^ (n + 1) * (q ^ (n + 1) / z) * (1 + q ^ (n + 1) / z)⁻¹ := by
      rw [tqTerm, tqCoef, ite_eq_right (show ¬(0 : ℤ) ≤ -((n : ℤ) + 1) by omega), hs, hqn,
        show (1 : ℂ) + z * (q ^ (n + 1))⁻¹ = (q ^ (n + 1) + z) / q ^ (n + 1) by field_simp,
        show (1 : ℂ) + q ^ (n + 1) / z = (q ^ (n + 1) + z) / z by field_simp; ring]
      field_simp
    rw [e]
    refine h.congr_fun fun k ↦ ?_
    simp only [hf]
    ring
  have hcol : ∀ k : ℕ, HasSum (fun n ↦ f (n, k))
      ((-1) ^ (k + 1) * (q ^ (k + 1) / z ^ (k + 1)) / (1 + q ^ (k + 1))) := fun k ↦ by
    have hξ : ‖(-1 : ℂ) * q ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
      exact pow_lt_one₀ hr hq (Nat.succ_ne_zero k)
    have h := (hasSum_geometric_of_norm_lt_one hξ).mul_left
      ((-1) ^ k / z ^ (k + 1) * ((-1) * q ^ (k + 1)))
    rw [show (1 : ℂ) - (-1) * q ^ (k + 1) = 1 + q ^ (k + 1) by ring] at h
    have ev : (-1 : ℂ) ^ (k + 1) * (q ^ (k + 1) / z ^ (k + 1)) / (1 + q ^ (k + 1)) =
        (-1) ^ k / z ^ (k + 1) * ((-1) * q ^ (k + 1)) * (1 + q ^ (k + 1))⁻¹ := by
      rw [div_eq_mul_inv _ (1 + q ^ (k + 1))]; ring
    rw [ev]
    refine h.congr_fun fun n ↦ ?_
    simp only [hf]
    ring
  have h1 := hfs.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hfs.hasSum).prod_fiberwise hcol
  rw [← h1.tsum_eq] at h2
  exact ⟨h2, h1.summable⟩

/-- **The Laurent series of `S`**: for `|q| < |z| < 1`,
`S(z) = ½ + Σ_{k≥1} (−1)ᵏ(zᵏ + qᵏz^{−k})/(1 + qᵏ)`. -/
theorem hasSum_tqS_laurent (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) * (z ^ (k + 1) + q ^ (k + 1) / z ^ (k + 1)) /
      (1 + q ^ (k + 1))) (tqS q z - 1 / 2) := by
  obtain ⟨h1, s1⟩ := hasSum_tqTerm_nat hq hz
  obtain ⟨h2, s2⟩ := hasSum_tqTerm_neg hq0 hq hqz
  have e : tqS q z - 1 / 2 =
      ∑' n : ℕ, tqTerm q z n + ∑' n : ℕ, tqTerm q z (-((n : ℤ) + 1)) := by
    rw [tqS, add_sub_cancel_left, tsum_of_nat_of_neg_add_one s1 s2]
  rw [e]
  refine (h1.add h2).congr_fun fun k ↦ ?_
  ring

/-- `1 + qᵏ ≠ 0` for `k ≥ 1`. -/
theorem one_add_pow_ne_zero (hq : ‖q‖ < 1) (k : ℕ) : 1 + q ^ (k + 1) ≠ 0 := fun h ↦ by
  have h1 : q ^ (k + 1) = -1 := by linear_combination h
  have h2 : ‖q‖ ^ (k + 1) = 1 := by rw [← norm_pow, h1, norm_neg, norm_one]
  exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)).ne h2

/-- `|1 + qᵏ| ≥ 1 − |q|` for `k ≥ 1`. -/
theorem le_norm_one_add_pow (hq : ‖q‖ < 1) (k : ℕ) : 1 - ‖q‖ ≤ ‖1 + q ^ (k + 1)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-q ^ (k + 1))
  rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h
  have h2 : ‖q‖ ^ (k + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero k)
  linarith

/-- The Laurent coefficient at `m = k + 1` with natural exponents. -/
theorem tqLaurent_pos (z : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ ((k : ℤ) + 1) * z ^ ((k : ℤ) + 1) / (1 + q ^ ((k : ℤ) + 1)) =
      (-1) ^ (k + 1) * z ^ (k + 1) / (1 + q ^ (k + 1)) := by
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
    zpow_natCast]

/-- The Laurent coefficient at `m = −(k + 1)` with natural exponents. -/
theorem tqLaurent_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ (-((k : ℤ) + 1)) * z ^ (-((k : ℤ) + 1)) / (1 + q ^ (-((k : ℤ) + 1))) =
      (-1) ^ (k + 1) * (q ^ (k + 1) / z ^ (k + 1)) / (1 + q ^ (k + 1)) := by
  have hW : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
  have h1 := one_add_pow_ne_zero hq k
  have hs : (-1 : ℂ) ^ (-((k : ℤ) + 1)) = (-1) ^ (k + 1) := by
    rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow, inv_neg_one]
  rw [hs, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast,
    show (1 : ℂ) + (q ^ (k + 1))⁻¹ = (1 + q ^ (k + 1)) / q ^ (k + 1) by field_simp; ring]
  field_simp

/-- The Laurent series of `S` as a sum over `ℤ`: `S(z) = Σ_{m∈ℤ} (−1)ᵐzᵐ/(1 + qᵐ)` for
`|q| < |z| < 1`. -/
theorem hasSum_tqS_int (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℤ ↦ (-1) ^ m * z ^ m / (1 + q ^ m)) (tqS q z) := by
  obtain ⟨h1, s1⟩ := hasSum_tqTerm_nat hq hz
  obtain ⟨h2, s2⟩ := hasSum_tqTerm_neg hq0 hq hqz
  have e : tqS q z = ∑' n : ℕ, tqTerm q z n +
      (-1) ^ (0 : ℤ) * z ^ (0 : ℤ) / (1 + q ^ (0 : ℤ)) +
        ∑' n : ℕ, tqTerm q z (-((n : ℤ) + 1)) := by
    rw [tqS, tsum_of_nat_of_neg_add_one s1 s2]
    simp only [zpow_zero]
    ring
  rw [e]
  exact HasSum.of_add_one_of_neg_add_one (h1.congr_fun fun k ↦ tqLaurent_pos z k)
    (h2.congr_fun fun k ↦ tqLaurent_neg hq0 hq z k)

/-- The Laurent series of `S` converges absolutely for `|q| < |z| < 1`. -/
theorem summable_norm_tqLaurent (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) : Summable fun m : ℤ ↦ ‖(-1) ^ m * z ^ m / (1 + q ^ m)‖ := by
  have hr := norm_nonneg q
  have hzn : 0 < ‖z‖ := hr.trans_lt hqz
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have hρ0 : 0 ≤ ‖q‖ / ‖z‖ := div_nonneg hr hzn.le
  have hρ : ‖q‖ / ‖z‖ < 1 := (div_lt_one hzn).mpr hqz
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hzn.le hz).mul_left (‖z‖ / (1 - ‖q‖)))
    rw [tqLaurent_pos, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    calc ‖z‖ ^ (k + 1) / ‖1 + q ^ (k + 1)‖ ≤ ‖z‖ ^ (k + 1) / (1 - ‖q‖) :=
          div_le_div_of_nonneg_left (by positivity) h1q (le_norm_one_add_pow hq k)
      _ = _ := by rw [pow_succ]; ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hρ0 hρ).mul_left (‖q‖ / ‖z‖ / (1 - ‖q‖)))
    rw [tqLaurent_neg hq0 hq, norm_div, norm_mul, norm_pow, norm_div, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    calc ‖q‖ ^ (k + 1) / ‖z‖ ^ (k + 1) / ‖1 + q ^ (k + 1)‖ ≤
          ‖q‖ ^ (k + 1) / ‖z‖ ^ (k + 1) / (1 - ‖q‖) :=
          div_le_div_of_nonneg_left (by positivity) h1q (le_norm_one_add_pow hq k)
      _ = _ := by rw [div_pow, pow_succ, pow_succ]; ring

end QSeries.AppellLerch
