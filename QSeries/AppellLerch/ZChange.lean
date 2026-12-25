module

public import QSeries.AppellLerch.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The change of `z` in the Appell–Lerch sum

For `q ∈ ℂ`, `0 < |q| < 1`, `x, z₀, z₁ ≠ 0` with `z₀, z₁, xz₀, xz₁ ∉ q^ℤ`
(Hickerson–Mortenson, Theorem 3.3; Zwegers, *Mock theta functions*, Proposition 1.4 (7)):

`m(x, q, z₁) − m(x, q, z₀) = z₀·(q; q)∞³·j(z₁/z₀)·j(xz₀z₁) / (j(z₀)·j(z₁)·j(xz₀)·j(xz₁))`

(`appellLerch_sub`). Consequences: `m(x, q, z) = m(x, q, 1/(xz))` (`appellLerch_inv_mul`), the
closed form of `m(−1, q, z)` and `m(−1, q, −z) = −m(−1, q, z)` (`appellLerch_neg_one`,
`appellLerch_neg_one_neg`), and the case `x = 1` (`appellLerch_one_sub`).

## Proof

`jDiv q m u` is the entire function `j(u)/(1 − q^m u)` of `u ∈ ℂ ∖ {0}` (a product), and
`alHat q z u = Σ_r (−1)ʳq^{r(r−1)/2}zʳ·j(u)/(1 − q^{r−1}u)` is `j(u)` times the Appell–Lerch
series with `xz = u`, holomorphic on `ℂ ∖ {0}` (`differentiableOn_alHat`), with
`Ŝ(qu) = Ŝ(u)/z − j(z)j(u)/u` and `Ŝ(1) = −z(q; q)∞³`. The function

`G(x) = Ŝ_{z₁}(xz₁)·j(xz₀)j(z₀) − Ŝ_{z₀}(xz₀)·j(xz₁)j(z₁) − z₀(q; q)∞³·j(z₁/z₀)·j(xz₀z₁)`

is holomorphic on `ℂ ∖ {0}`, satisfies `G(qx) = −G(x)/(xz₀z₁)` and vanishes at `1/z₀` and
`1/z₁`, hence on `z₀⁻¹q^ℤ ∪ z₁⁻¹q^ℤ`. So `G = j(xz₀)j(xz₁)·g` with `g` holomorphic,
`g(qx) = −x·g(x)`; then `g·j(x)` is `q`-periodic, hence constant, and `0` at `x = 1`. So
`G = 0` (`alHat_zchange`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

variable {q : ℂ}

/-! ### The functions `j(u)/(1 − q^m u)` -/

/-- `j(u)/(1 − qⁿu)` for `n ≥ 0`, as a product. -/
noncomputable def jDivPos (q : ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  qPochhammer u q n * qPochhammerInf (u * q ^ (n + 1)) q * qPochhammerInf (q / u) q *
    qPochhammerInf q q

/-- `j(u)/(1 − q^{−k−1}u)` for `k ≥ 0`, as a product. -/
noncomputable def jDivNeg (q : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  -(q ^ (k + 1) / u) * (qPochhammerInf u q * qPochhammer (q / u) q k *
    qPochhammerInf (q / u * q ^ (k + 1)) q * qPochhammerInf q q)

/-- `j(u)/(1 − q^m u)` for `m ∈ ℤ`, holomorphic on `ℂ ∖ {0}`. -/
noncomputable def jDiv (q : ℂ) (m : ℤ) (u : ℂ) : ℂ :=
  if 0 ≤ m then jDivPos q m.toNat u else jDivNeg q (-m - 1).toNat u

/-- `(1 − q^m u)·jDiv q m u = j(u; q)`. -/
theorem one_sub_mul_jDiv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) {u : ℂ} (hu : u ≠ 0) :
    (1 - q ^ m * u) * jDiv q m u = jTheta q u := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [jDiv, hm, ite_true, Int.toNat_natCast, jDivPos, zpow_natCast]
    rw [jTheta, qPochhammerInf_eq_one_sub_mul_pow hq n u]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    have e : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
    simp only [jDiv, hm, ite_false, e, jDivNeg]
    rw [jTheta, qPochhammerInf_eq_one_sub_mul_pow hq k (q / u),
      show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have hqk : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    field_simp
    ring

/-- `jDiv q m` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_jDiv (hq : ‖q‖ < 1) (m : ℤ) : DifferentiableOn ℂ (jDiv q m) {0}ᶜ := by
  have h := differentiable_qPochhammerInf hq
  have hdiv : DifferentiableOn ℂ (fun u : ℂ ↦ q / u) {0}ᶜ :=
    (differentiableOn_const q).div differentiableOn_id fun x hx ↦ hx
  have hP : ∀ n : ℕ, Differentiable ℂ fun a : ℂ ↦ qPochhammer a q n := fun n ↦ by
    simp only [qPochhammer]
    exact Differentiable.fun_finsetProd fun k _ ↦
      (differentiable_const _).sub (differentiable_id.mul_const _)
  by_cases hm : 0 ≤ m
  · have : jDiv q m = jDivPos q m.toNat := by funext u; simp only [jDiv, hm, ite_true]
    rw [this]
    refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul
      (hP _).differentiableOn ?_) (h.comp_differentiableOn hdiv)) (differentiableOn_const _)
    exact (h.comp (differentiable_id.mul_const _)).differentiableOn
  · have : jDiv q m = jDivNeg q (-m - 1).toNat := by funext u; simp only [jDiv, hm, ite_false]
    rw [this]
    refine DifferentiableOn.mul
      (((differentiableOn_const _).div differentiableOn_id fun x hx ↦ hx).neg) ?_
    refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul
      h.differentiableOn ((hP _).comp_differentiableOn hdiv)) ?_) (differentiableOn_const _)
    exact h.comp_differentiableOn (hdiv.mul_const _)

/-- A bound for `j(u)/(1 − q^m u)` on `a ≤ |u| ≤ b`, uniform in `m`. -/
theorem norm_jDiv_le (hq : ‖q‖ < 1) {a b : ℝ} (ha : 0 < a) {u : ℂ} (h1 : a ≤ ‖u‖)
    (h2 : ‖u‖ ≤ b) (m : ℤ) :
    ‖jDiv q m u‖ ≤ (1 + ‖q‖ / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
      Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ := by
  have hρ := norm_nonneg q
  have h1ρ : 0 < 1 - ‖q‖ := by linarith
  have hu : 0 < ‖u‖ := ha.trans_le h1
  set A := Real.exp (b / (1 - ‖q‖)) with hA
  set B := Real.exp (‖q‖ / a / (1 - ‖q‖)) with hB
  have hA1 : 1 ≤ A := Real.one_le_exp (div_nonneg (hu.le.trans h2) h1ρ.le)
  have hB1 : 1 ≤ B := Real.one_le_exp (div_nonneg (div_nonneg hρ ha.le) h1ρ.le)
  have hqu : ‖q / u‖ ≤ ‖q‖ / a := by
    rw [norm_div]; exact div_le_div_of_nonneg_left hρ ha h1
  have hpow : ∀ n : ℕ, ‖q‖ ^ n ≤ 1 := fun n ↦ pow_le_one₀ hρ hq.le
  have bA : ∀ v : ℂ, ‖v‖ ≤ b → Real.exp (‖v‖ / (1 - ‖q‖)) ≤ A := fun v hv ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv h1ρ.le)
  have bB : ∀ v : ℂ, ‖v‖ ≤ ‖q‖ / a → Real.exp (‖v‖ / (1 - ‖q‖)) ≤ B := fun v hv ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv h1ρ.le)
  have hJ := norm_nonneg (qPochhammerInf q q)
  have hqa : 0 ≤ ‖q‖ / a := div_nonneg hρ ha.le
  by_cases hm : 0 ≤ m
  · simp only [jDiv, hm, ite_true, jDivPos]
    set n := m.toNat
    have e1 : ‖qPochhammer u q n‖ ≤ A := (norm_qPochhammer_le u hq n).trans (bA u h2)
    have e2 : ‖qPochhammerInf (u * q ^ (n + 1)) q‖ ≤ A :=
      (norm_qPochhammerInf_le _ hq).trans (bA _ (by
        rw [norm_mul, norm_pow]
        calc ‖u‖ * ‖q‖ ^ (n + 1) ≤ ‖u‖ * 1 := by gcongr; exact hpow _
          _ ≤ b := by rw [mul_one]; exact h2))
    have e3 : ‖qPochhammerInf (q / u) q‖ ≤ B := (norm_qPochhammerInf_le _ hq).trans (bB _ hqu)
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ A * A * B * ‖qPochhammerInf q q‖ := by gcongr
      _ = 1 * A ^ 2 * (B * 1) * ‖qPochhammerInf q q‖ := by ring
      _ ≤ (1 + ‖q‖ / a) * A ^ 2 * (B * B) * ‖qPochhammerInf q q‖ := by
        gcongr; linarith
      _ = _ := by ring
  · simp only [jDiv, hm, ite_false, jDivNeg]
    set k := (-m - 1).toNat
    have e0 : ‖-(q ^ (k + 1) / u)‖ ≤ ‖q‖ / a := by
      rw [norm_neg, norm_div, norm_pow]
      calc ‖q‖ ^ (k + 1) / ‖u‖ ≤ ‖q‖ / ‖u‖ := by
            gcongr; exact pow_le_of_le_one hρ hq.le (by omega)
        _ ≤ ‖q‖ / a := div_le_div_of_nonneg_left hρ ha h1
    have e1 : ‖qPochhammerInf u q‖ ≤ A := (norm_qPochhammerInf_le u hq).trans (bA u h2)
    have e2 : ‖qPochhammer (q / u) q k‖ ≤ B := (norm_qPochhammer_le _ hq k).trans (bB _ hqu)
    have e3 : ‖qPochhammerInf (q / u * q ^ (k + 1)) q‖ ≤ B :=
      (norm_qPochhammerInf_le _ hq).trans (bB _ (by
        rw [norm_mul, norm_pow]
        calc ‖q / u‖ * ‖q‖ ^ (k + 1) ≤ ‖q / u‖ * 1 := by gcongr; exact hpow _
          _ ≤ ‖q‖ / a := by rw [mul_one]; exact hqu))
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc _ ≤ ‖q‖ / a * (A * B * B * ‖qPochhammerInf q q‖) := by gcongr
      _ = ‖q‖ / a * (A * 1) * B ^ 2 * ‖qPochhammerInf q q‖ := by ring
      _ ≤ (1 + ‖q‖ / a) * (A * A) * B ^ 2 * ‖qPochhammerInf q q‖ := by
        gcongr; linarith
      _ = _ := by ring

/-- A bound for `j(u)/(1 − q^m u)` on `a ≤ |u| ≤ b` with the decay `|q|^{−m}` for `m < 0`. -/
theorem norm_jDiv_le_pow (hq : ‖q‖ < 1) {a b : ℝ} (ha : 0 < a) {u : ℂ} (h1 : a ≤ ‖u‖)
    (h2 : ‖u‖ ≤ b) (m : ℤ) :
    ‖jDiv q m u‖ ≤ (1 + 1 / a) * Real.exp (b / (1 - ‖q‖)) ^ 2 *
      Real.exp (‖q‖ / a / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ * ‖q‖ ^ (-m).toNat := by
  have hρ := norm_nonneg q
  have h1ρ : 0 < 1 - ‖q‖ := by linarith
  have hu : 0 < ‖u‖ := ha.trans_le h1
  set A := Real.exp (b / (1 - ‖q‖)) with hA
  set B := Real.exp (‖q‖ / a / (1 - ‖q‖)) with hB
  have hA1 : 1 ≤ A := Real.one_le_exp (div_nonneg (hu.le.trans h2) h1ρ.le)
  have hB1 : 1 ≤ B := Real.one_le_exp (div_nonneg (div_nonneg hρ ha.le) h1ρ.le)
  have hJ := norm_nonneg (qPochhammerInf q q)
  by_cases hm : 0 ≤ m
  · rw [show (-m).toNat = 0 by omega, pow_zero, mul_one]
    refine (norm_jDiv_le hq ha h1 h2 m).trans ?_
    have : ‖q‖ / a ≤ 1 / a := div_le_div_of_nonneg_right hq.le ha.le
    gcongr
  · have hqu : ‖q / u‖ ≤ ‖q‖ / a := by
      rw [norm_div]; exact div_le_div_of_nonneg_left hρ ha h1
    have hpow : ∀ n : ℕ, ‖q‖ ^ n ≤ 1 := fun n ↦ pow_le_one₀ hρ hq.le
    have bA : ∀ v : ℂ, ‖v‖ ≤ b → Real.exp (‖v‖ / (1 - ‖q‖)) ≤ A := fun v hv ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv h1ρ.le)
    have bB : ∀ v : ℂ, ‖v‖ ≤ ‖q‖ / a → Real.exp (‖v‖ / (1 - ‖q‖)) ≤ B := fun v hv ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv h1ρ.le)
    simp only [jDiv, hm, ite_false, jDivNeg]
    have hk : (-m).toNat = (-m - 1).toNat + 1 := by omega
    set k := (-m - 1).toNat
    have e0 : ‖-(q ^ (k + 1) / u)‖ ≤ 1 / a * ‖q‖ ^ (k + 1) := by
      rw [norm_neg, norm_div, norm_pow, div_eq_inv_mul, one_div]
      gcongr
    have e1 : ‖qPochhammerInf u q‖ ≤ A := (norm_qPochhammerInf_le u hq).trans (bA u h2)
    have e2 : ‖qPochhammer (q / u) q k‖ ≤ B := (norm_qPochhammer_le _ hq k).trans (bB _ hqu)
    have e3 : ‖qPochhammerInf (q / u * q ^ (k + 1)) q‖ ≤ B :=
      (norm_qPochhammerInf_le _ hq).trans (bB _ (by
        rw [norm_mul, norm_pow]
        calc ‖q / u‖ * ‖q‖ ^ (k + 1) ≤ ‖q / u‖ * 1 := by gcongr; exact hpow _
          _ ≤ ‖q‖ / a := by rw [mul_one]; exact hqu))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hk]
    calc _ ≤ 1 / a * ‖q‖ ^ (k + 1) * (A * B * B * ‖qPochhammerInf q q‖) := by gcongr
      _ = 1 / a * (A * 1) * B ^ 2 * ‖qPochhammerInf q q‖ * ‖q‖ ^ (k + 1) := by ring
      _ ≤ (1 + 1 / a) * (A * A) * B ^ 2 * ‖qPochhammerInf q q‖ * ‖q‖ ^ (k + 1) := by
        gcongr; linarith
      _ = _ := by ring

/-- `q^m ≠ 1` for `m ≠ 0`. -/
theorem zpow_ne_one_of_norm_lt (hq : ‖q‖ < 1) {m : ℤ} (hm : m ≠ 0) :
    q ^ m ≠ 1 := fun h ↦ by
  have h1 : ‖q‖ ^ m = 1 := by rw [← norm_zpow, h, norm_one]
  exact hm ((zpow_eq_one_iff_right₀ (norm_nonneg q) hq.ne).mp h1)

/-- `j(u)/(1 − q^m u)` vanishes at `u = 1` for `m ≠ 0`. -/
theorem jDiv_one_of_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m : ℤ} (hm : m ≠ 0) : jDiv q m 1 = 0 := by
  have h := one_sub_mul_jDiv hq0 hq m (one_ne_zero (α := ℂ))
  rw [jTheta_one hq, mul_one] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (zpow_ne_one_of_norm_lt hq hm).symm)

/-- `jDiv q 0 1 = (q; q)∞³`. -/
theorem jDiv_zero_one : jDiv q 0 1 = qPochhammerInf q q ^ 3 := by
  simp only [jDiv, le_refl, ite_true, Int.toNat_zero, jDivPos, qPochhammer, range_zero,
    zero_add, pow_one, one_mul, div_one]
  ring

/-! ### The numerator `Ŝ` of the Appell–Lerch sum -/

/-- `Ŝ(u) = Σ_r (−1)ʳq^{r(r−1)/2}zʳ·j(u)/(1 − q^{r−1}u)`: the Appell–Lerch series with `xz = u`,
times `j(u; q)`. Holomorphic in `u ≠ 0`. -/
noncomputable def alHat (q z u : ℂ) : ℂ :=
  ∑' r : ℤ, (-1) ^ r * q ^ zChoose2 r * z ^ r * jDiv q (r - 1) u

/-- `alHat q z` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_alHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    DifferentiableOn ℂ (alHat q z) {0}ᶜ := by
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
  set C := (1 + ‖q‖ / (‖u0‖ / 2)) * Real.exp (2 * ‖u0‖ / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / (‖u0‖ / 2) / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ with hC
  have hsum : Summable fun r : ℤ ↦ ‖q‖ ^ zChoose2 r * ‖z‖ ^ r * C :=
    (summable_norm_theta hq0 hq hz0).mul_right C
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (r : ℤ) (u : ℂ) ↦ (-1) ^ r * q ^ zChoose2 r * z ^ r * jDiv q (r - 1) u) hsum
    (fun r ↦ (differentiableOn_const _).mul ((differentiableOn_jDiv hq (r - 1)).mono hUsub)) hUo
    (fun r u hu ↦ by
      rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one,
        one_zpow, one_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_jDiv_le hq (by positivity) hu.1.le hu.2.le (r - 1)) (by positivity))
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-- `Ŝ(xz) = j(xz)·Σ_r (−1)ʳq^{r(r−1)/2}zʳ/(1 − q^{r−1}xz)` for `xz ∉ q^ℤ`. -/
theorem alHat_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) : alHat q z (x * z) = alSum x q z * jTheta q (x * z) := by
  have hne : ∀ r : ℤ, 1 - q ^ r * (x * z) ≠ 0 := fun r h ↦ by
    refine hxz (-r) ?_
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right (by linear_combination -h)
  have h := (hasSum_alTerm hq0 hq hx0 hz0 hxz).mul_right (jTheta q (x * z))
  refine (HasSum.tsum_eq (h.congr_fun fun r ↦ ?_))
  have h1 := one_sub_mul_jDiv hq0 hq (r - 1) (mul_ne_zero hx0 hz0)
  have h2 := hne (r - 1)
  rw [alTerm, ← h1, mul_assoc (q ^ (r - 1)) x z, div_mul_eq_mul_div, mul_left_comm,
    mul_div_cancel_left₀ _ h2]

/-- `Ŝ(1) = −z·(q; q)∞³`. -/
theorem alHat_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : ℂ) :
    alHat q z 1 = -z * qPochhammerInf q q ^ 3 := by
  rw [alHat, tsum_eq_single 1 fun r hr ↦ by
    rw [jDiv_one_of_ne hq0 hq (sub_ne_zero.mpr hr), mul_zero]]
  simp [zChoose2, jDiv_zero_one]

/-- `alHat q z` is continuous on `ℂ ∖ {0}`. -/
theorem continuousOn_alHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) :
    ContinuousOn (alHat q z) {0}ᶜ := (differentiableOn_alHat hq0 hq hz0).continuousOn

/-- The set `q^ℤ` is countable. -/
theorem countable_zpow (q : ℂ) : {u : ℂ | ∃ k : ℤ, u = q ^ k}.Countable := by
  refine (countable_range fun k : ℤ ↦ q ^ k).mono ?_
  rintro u ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

/-- `Ŝ(qu) = Ŝ(u)/z − j(z)j(u)/u`: the relation `m(qx, q, z) = 1 − x·m(x, q, z)`. -/
theorem alHat_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0) {u : ℂ} (hu : u ≠ 0) :
    alHat q z (q * u) = z⁻¹ * alHat q z u - u⁻¹ * jTheta q z * jTheta q u := by
  have hc := continuousOn_alHat hq0 hq hz0
  have hj := (differentiableOn_jTheta hq).continuousOn
  refine eq_of_eq_off_countable (countable_zpow q) (f := fun u ↦ alHat q z (q * u))
    (g := fun u ↦ z⁻¹ * alHat q z u - u⁻¹ * jTheta q z * jTheta q u) ?_ ?_ ?_ hu
  · exact hc.comp (continuous_const.mul continuous_id).continuousOn fun v hv ↦ mul_ne_zero hq0 hv
  · exact (continuousOn_const.mul hc).sub
      (((continuousOn_inv₀).mul continuousOn_const).mul hj)
  · intro v hv hvS
    have hvS' : ∀ k : ℤ, v ≠ q ^ k := fun k hk ↦ hvS ⟨k, hk⟩
    have hx0 : v / z ≠ 0 := div_ne_zero hv hz0
    have e1 : v / z * z = v := div_mul_cancel₀ v hz0
    have e2 : q * (v / z) * z = q * v := by rw [mul_assoc, e1]
    have hxz : ∀ k : ℤ, v / z * z ≠ q ^ k := fun k ↦ by rw [e1]; exact hvS' k
    have hqxz : ∀ k : ℤ, q * (v / z) * z ≠ q ^ k := fun k hk ↦ by
      rw [e2] at hk
      refine hvS' (k - 1) ?_
      rw [zpow_sub_one₀ hq0, ← hk]; field_simp
    have h1 := alHat_eq hq0 hq (mul_ne_zero hq0 hx0) hz0 hqxz
    have h2 := alHat_eq hq0 hq hx0 hz0 hxz
    rw [e2] at h1
    rw [e1] at h2
    change alHat q z (q * v) = z⁻¹ * alHat q z v - v⁻¹ * jTheta q z * jTheta q v
    rw [h1, h2, alSum_q_mul hq0 hq hx0 hz0 hxz, jTheta_mul_q hq0 hq hv]
    field_simp
    ring

/-! ### The change of `z` -/

/-- The function `G` of the proof. -/
noncomputable def zChangeG (q z₀ z₁ x : ℂ) : ℂ :=
  alHat q z₁ (x * z₁) * jTheta q (x * z₀) * jTheta q z₀ -
    alHat q z₀ (x * z₀) * jTheta q (x * z₁) * jTheta q z₁ -
    z₀ * qPochhammerInf q q ^ 3 * jTheta q (z₁ / z₀) * jTheta q (x * z₀ * z₁)

section zchange

variable {z₀ z₁ : ℂ}

/-- The function `G` of the proof of the change of `z` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_zChangeG (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) :
    DifferentiableOn ℂ (zChangeG q z₀ z₁) {0}ᶜ := by
  have hm : ∀ {a : ℂ}, a ≠ 0 → DifferentiableOn ℂ (fun x : ℂ ↦ x * a) {0}ᶜ := fun _ ↦
    (differentiable_id.mul_const _).differentiableOn
  have hmaps : ∀ {a : ℂ}, a ≠ 0 → MapsTo (fun x : ℂ ↦ x * a) {0}ᶜ {0}ᶜ := fun ha x hx ↦
    mul_ne_zero hx ha
  have hj : ∀ {a : ℂ}, a ≠ 0 → DifferentiableOn ℂ (fun x : ℂ ↦ jTheta q (x * a)) {0}ᶜ :=
    fun ha ↦ (differentiableOn_jTheta hq).comp (hm ha) (hmaps ha)
  have hS : ∀ {a : ℂ}, a ≠ 0 → DifferentiableOn ℂ (fun x : ℂ ↦ alHat q a (x * a)) {0}ᶜ :=
    fun ha ↦ (differentiableOn_alHat hq0 hq ha).comp (hm ha) (hmaps ha)
  have h01 : DifferentiableOn ℂ (fun x : ℂ ↦ jTheta q (x * z₀ * z₁)) {0}ᶜ := by
    have := hj (mul_ne_zero h0 h1)
    simpa only [mul_assoc] using this
  exact (((hS h1).mul (hj h0)).mul (differentiableOn_const _)).sub
    (((hS h0).mul (hj h1)).mul (differentiableOn_const _)) |>.sub
    ((differentiableOn_const _).mul h01)

/-- The functional equation of `G` under `x ↦ qx`. -/
theorem zChangeG_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) {x : ℂ}
    (hx : x ≠ 0) : zChangeG q z₀ z₁ (q * x) = -(x * z₀ * z₁)⁻¹ * zChangeG q z₀ z₁ x := by
  have hx0 : x * z₀ ≠ 0 := mul_ne_zero hx h0
  have hx1 : x * z₁ ≠ 0 := mul_ne_zero hx h1
  have hx01 : x * z₀ * z₁ ≠ 0 := mul_ne_zero hx0 h1
  rw [zChangeG, zChangeG, mul_assoc q x z₁, mul_assoc q x z₀, mul_assoc q (x * z₀) z₁,
    alHat_mul_q hq0 hq h1 hx1, alHat_mul_q hq0 hq h0 hx0,
    jTheta_mul_q hq0 hq hx0, jTheta_mul_q hq0 hq hx1, jTheta_mul_q hq0 hq hx01]
  field_simp
  ring

/-- `G` vanishes at `x = 1/z₀`. -/
theorem zChangeG_inv_left (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) :
    zChangeG q z₀ z₁ z₀⁻¹ = 0 := by
  rw [zChangeG, inv_mul_cancel₀ h0, jTheta_one hq, alHat_one hq0 hq, one_mul,
    show z₀⁻¹ * z₁ = z₁ / z₀ by ring]
  ring

/-- `G` vanishes at `x = 1/z₁`. -/
theorem zChangeG_inv_right (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) :
    zChangeG q z₀ z₁ z₁⁻¹ = 0 := by
  have h := jTheta_inv hq (div_ne_zero h1 h0)
  rw [inv_div] at h
  rw [zChangeG, inv_mul_cancel₀ h1, jTheta_one hq, alHat_one hq0 hq,
    show z₁⁻¹ * z₀ * z₁ = z₀ by field_simp, show z₁⁻¹ * z₀ = z₀ / z₁ by ring, h]
  field_simp
  ring

/-- If `G(x) = 0` then `G(q^k x) = 0`. -/
theorem zChangeG_zpow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) (k : ℤ)
    {x : ℂ} (hx : x ≠ 0) (h : zChangeG q z₀ z₁ x = 0) : zChangeG q z₀ z₁ (q ^ k * x) = 0 := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
    rw [zpow_add_one₀ hq0, mul_comm (q ^ (k : ℤ)), mul_assoc,
      zChangeG_mul_q hq0 hq h0 h1 (mul_ne_zero (zpow_ne_zero _ hq0) hx), ih, mul_zero]
  | pred k ih =>
    have hk : q ^ (-(k : ℤ) - 1) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
    have h2 := zChangeG_mul_q hq0 hq h0 h1 hk
    rw [← mul_assoc, ← zpow_one_add₀ hq0, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring, ih] at h2
    have hne : -(q ^ (-(k : ℤ) - 1) * x * z₀ * z₁)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (mul_ne_zero hk h0) h1))
    exact (mul_eq_zero.mp h2.symm).resolve_left hne

/-- The change of `z` for the numerators: `G = 0`. -/
theorem alHat_zchange (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0)
    (h01 : ∀ k : ℤ, z₁ ≠ q ^ k * z₀) {x : ℂ} (hx : x ≠ 0) : zChangeG q z₀ z₁ x = 0 := by
  set G := zChangeG q z₀ z₁ with hG
  have hGd : DifferentiableOn ℂ G {0}ᶜ := differentiableOn_zChangeG hq0 hq h0 h1
  -- division by `j(z₀x)`
  obtain ⟨g1, hg1d, hg1⟩ := exists_eq_jTheta_mul hq0 hq hGd h0 fun k ↦ by
    rw [div_eq_mul_inv]
    exact zChangeG_zpow_mul hq0 hq h0 h1 k (inv_ne_zero h0) (zChangeG_inv_left hq0 hq h0)
  -- division by `j(z₁x)`
  obtain ⟨g, hgd, hg⟩ := exists_eq_jTheta_mul hq0 hq hg1d h1 fun k ↦ by
    have hx1 : q ^ k / z₁ ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) h1
    have e := hg1 _ hx1
    have e0 : G (q ^ k / z₁) = 0 := by
      rw [div_eq_mul_inv]
      exact zChangeG_zpow_mul hq0 hq h0 h1 k (inv_ne_zero h1) (zChangeG_inv_right hq0 hq h0 h1)
    rw [e0] at e
    refine (mul_eq_zero.mp e.symm).resolve_left ?_
    refine jTheta_ne_zero hq0 hq (mul_ne_zero h0 hx1) fun l hl ↦ h01 (k - l) ?_
    rw [zpow_sub₀ hq0]
    field_simp at hl ⊢
    linear_combination -hl
  have hGg : ∀ y : ℂ, y ≠ 0 → G y = jTheta q (z₀ * y) * (jTheta q (z₁ * y) * g y) := fun y hy ↦ by
    rw [hg1 y hy, hg y hy]
  -- `E = g·j` is `q`-periodic
  have hgc := hgd.continuousOn
  have hjc := (differentiableOn_jTheta hq).continuousOn
  have hper : ∀ y : ℂ, y ≠ 0 → g (q * y) * jTheta q (q * y) = g y * jTheta q y := by
    intro y hy
    refine eq_of_eq_off_countable
      ((countable_zpow_div q h0).union (countable_zpow_div q h1))
      (f := fun y ↦ g (q * y) * jTheta q (q * y)) (g := fun y ↦ g y * jTheta q y) ?_ ?_ ?_ hy
    · have hmq : ContinuousOn (fun y : ℂ ↦ q * y) {0}ᶜ :=
        (continuous_const.mul continuous_id).continuousOn
      have hmaps : MapsTo (fun y : ℂ ↦ q * y) {0}ᶜ {0}ᶜ := fun v hv ↦ mul_ne_zero hq0 hv
      exact (hgc.comp hmq hmaps).mul (hjc.comp hmq hmaps)
    · exact hgc.mul hjc
    · intro v hv hvS
      have hv0 : jTheta q (z₀ * v) ≠ 0 := fun h ↦ by
        obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq (mul_ne_zero h0 hv)).mp h
        exact hvS (Or.inl ⟨k, hk⟩)
      have hv1 : jTheta q (z₁ * v) ≠ 0 := fun h ↦ by
        obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq (mul_ne_zero h1 hv)).mp h
        exact hvS (Or.inr ⟨k, hk⟩)
      have e1 := hGg (q * v) (mul_ne_zero hq0 hv)
      rw [hG, zChangeG_mul_q hq0 hq h0 h1 hv, ← hG, hGg v hv,
        show z₀ * (q * v) = q * (z₀ * v) by ring, show z₁ * (q * v) = q * (z₁ * v) by ring,
        jTheta_mul_q hq0 hq (mul_ne_zero h0 hv), jTheta_mul_q hq0 hq (mul_ne_zero h1 hv)] at e1
      change g (q * v) * jTheta q (q * v) = g v * jTheta q v
      rw [jTheta_mul_q hq0 hq hv]
      have e2 : g (q * v) = -v * g v := by
        have h3 : jTheta q (z₀ * v) * jTheta q (z₁ * v) * (g (q * v) + v * g v) =
            (z₀ * v) * (z₁ * v) * (-(jTheta q (z₀ * v) / (z₀ * v)) *
              (-(jTheta q (z₁ * v) / (z₁ * v)) * g (q * v)) -
              -(v * z₀ * z₁)⁻¹ * (jTheta q (z₀ * v) * (jTheta q (z₁ * v) * g v))) := by
          field_simp
          ring
        rw [← e1, sub_self, mul_zero] at h3
        have := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hv0 hv1)
        linear_combination this
      rw [e2]
      field_simp
  have hE : ∀ y : ℂ, y ≠ 0 → g y * jTheta q y = 0 := fun y hy ↦ by
    have := eq_of_mul_periodic hq0 hq (E := fun y ↦ g y * jTheta q y)
      (hgd.mul (differentiableOn_jTheta hq)) hper hy
    simpa [jTheta_one hq] using this
  have hg0 : ∀ y : ℂ, y ≠ 0 → g y = 0 := fun y hy ↦ by
    refine eq_of_eq_off_countable (countable_zpow q) (f := g) (g := fun _ ↦ 0) hgc
      continuousOn_const (fun v hv hvS ↦ ?_) hy
    refine (mul_eq_zero.mp (hE v hv)).resolve_right
      (jTheta_ne_zero hq0 hq hv fun k hk ↦ hvS ⟨k, hk⟩)
  rw [hGg x hx, hg0 x hx, mul_zero, mul_zero]

end zchange

/-- **The change of `z`** (Hickerson–Mortenson, Theorem 3.3): for `z₀, z₁, xz₀, xz₁ ∉ q^ℤ`,
`m(x, q, z₁) − m(x, q, z₀) = z₀(q; q)∞³·j(z₁/z₀)·j(xz₀z₁)/(j(z₀)j(z₁)j(xz₀)j(xz₁))`. -/
theorem appellLerch_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z₀ z₁ : ℂ} (hx : x ≠ 0) (h0 : z₀ ≠ 0)
    (h1 : z₁ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hz1 : ∀ k : ℤ, z₁ ≠ q ^ k)
    (hxz0 : ∀ k : ℤ, x * z₀ ≠ q ^ k) (hxz1 : ∀ k : ℤ, x * z₁ ≠ q ^ k) :
    appellLerch x q z₁ - appellLerch x q z₀ =
      z₀ * qPochhammerInf q q ^ 3 * jTheta q (z₁ / z₀) * jTheta q (x * z₀ * z₁) /
        (jTheta q z₀ * jTheta q z₁ * jTheta q (x * z₀) * jTheta q (x * z₁)) := by
  have hj0 := jTheta_ne_zero hq0 hq h0 hz0
  have hj1 := jTheta_ne_zero hq0 hq h1 hz1
  have hjx0 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h0) hxz0
  have hjx1 := jTheta_ne_zero hq0 hq (mul_ne_zero hx h1) hxz1
  by_cases h01 : ∃ k : ℤ, z₁ = q ^ k * z₀
  · obtain ⟨k, rfl⟩ := h01
    rw [appellLerch_zpow_mul_right hq0 hq h0, sub_self, mul_div_assoc, mul_div_cancel_right₀ _ h0,
      jTheta_zpow hq0 hq, mul_zero, zero_mul]
  · push Not at h01
    have h := alHat_zchange hq0 hq h0 h1 h01 hx
    rw [zChangeG, alHat_eq hq0 hq hx h1 hxz1, alHat_eq hq0 hq hx h0 hxz0,
      alSum_eq hq0 hq h1 hz1, alSum_eq hq0 hq h0 hz0] at h
    rw [eq_div_iff (by positivity)]
    linear_combination h

/-! ### Consequences -/

/-- `m(x, q, z) = m(x, q, 1/(xz))` (Hickerson–Mortenson (3.2b)). -/
theorem appellLerch_inv_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx : x ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hxz : ∀ k : ℤ, x * z ≠ q ^ k) :
    appellLerch x q (x * z)⁻¹ = appellLerch x q z := by
  have hxz0 : x * z ≠ 0 := mul_ne_zero hx hz0
  have h1 : ∀ k : ℤ, (x * z)⁻¹ ≠ q ^ k := fun k hk ↦ hxz (-k) (by
    rw [zpow_neg, ← hk, inv_inv])
  have h2 : ∀ k : ℤ, x * (x * z)⁻¹ ≠ q ^ k := fun k hk ↦ hz (-k) (by
    rw [zpow_neg, ← hk]; field_simp)
  have h := appellLerch_sub hq0 hq hx hz0 (inv_ne_zero hxz0) hz h1 hxz h2
  rw [show x * z * (x * z)⁻¹ = 1 by field_simp, jTheta_one hq, mul_zero, zero_div] at h
  exact sub_eq_zero.mp h

/-- The closed form of `m(−1, q, z)`:
`m(−1, q, z) = −(z/2)·(q; q)∞³·j(z²)·j(−1)/(j(z)²·j(−z)²)` for `z ∉ ±q^ℤ`. -/
theorem appellLerch_neg_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hnz : ∀ k : ℤ, -z ≠ q ^ k) :
    appellLerch (-1) q z = -(z / 2) * qPochhammerInf q q ^ 3 * jTheta q (z ^ 2) * jTheta q (-1) /
      (jTheta q z ^ 2 * jTheta q (-z) ^ 2) := by
  have hj := jTheta_ne_zero hq0 hq hz0 hz
  have hjn := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hz0) hnz
  have h1 : ∀ k : ℤ, z⁻¹ ≠ q ^ k := fun k hk ↦ hz (-k) (by rw [zpow_neg, ← hk, inv_inv])
  have h2 : ∀ k : ℤ, -1 * z ≠ q ^ k := fun k ↦ by rw [neg_one_mul]; exact hnz k
  have h3 : ∀ k : ℤ, -1 * z⁻¹ ≠ q ^ k := fun k hk ↦ hnz (-k) (by
    rw [zpow_neg, ← hk]; field_simp)
  have h := appellLerch_sub hq0 hq (by norm_num : (-1 : ℂ) ≠ 0) hz0 (inv_ne_zero hz0) hz h1 h2 h3
  have hinv := appellLerch_inv (x := (-1 : ℂ)) (z := z) hq0 hq (by norm_num) hz0
  rw [show ((-1 : ℂ))⁻¹ = -1 by norm_num] at hinv
  have e1 : jTheta q (z⁻¹ / z) = -(jTheta q (z ^ 2) / z ^ 2) := by
    rw [← jTheta_inv hq (pow_ne_zero 2 hz0)]; congr 1; field_simp
  have e2 : jTheta q (-1 * z⁻¹) = jTheta q (-z) / z := by
    rw [show -1 * z⁻¹ = (-z)⁻¹ by field_simp, jTheta_inv hq (neg_ne_zero.mpr hz0)]
    field_simp
  rw [hinv, show -1 * z * z⁻¹ = (-1 : ℂ) by field_simp, e1, e2, jTheta_inv hq hz0,
    neg_one_mul z] at h
  have h4 : -2 * appellLerch (-1) q z = z * qPochhammerInf q q ^ 3 * jTheta q (z ^ 2) *
      jTheta q (-1) / (jTheta q z ^ 2 * jTheta q (-z) ^ 2) := by
    rw [show -2 * appellLerch (-1) q z = -1 * appellLerch (-1) q z - appellLerch (-1) q z by ring,
      h]
    field_simp
  rw [show appellLerch (-1) q z = -(1 / 2) * (-2 * appellLerch (-1) q z) by ring, h4]
  ring

/-- `m(−1, q, −z) = −m(−1, q, z)` for `z ∉ ±q^ℤ`. -/
theorem appellLerch_neg_one_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hnz : ∀ k : ℤ, -z ≠ q ^ k) :
    appellLerch (-1) q (-z) = -appellLerch (-1) q z := by
  rw [appellLerch_neg_one hq0 hq hz0 hz hnz,
    appellLerch_neg_one hq0 hq (neg_ne_zero.mpr hz0) hnz (by simpa using hz), neg_neg, neg_sq]
  ring

/-- The change of `z` at `x = 1`:
`m(1, q, z₁) − m(1, q, z₀) = z₀(q; q)∞³·j(z₁/z₀)·j(z₀z₁)/(j(z₀)²·j(z₁)²)`. -/
theorem appellLerch_one_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z₀ z₁ : ℂ} (h0 : z₀ ≠ 0)
    (h1 : z₁ ≠ 0) (hz0 : ∀ k : ℤ, z₀ ≠ q ^ k) (hz1 : ∀ k : ℤ, z₁ ≠ q ^ k) :
    appellLerch 1 q z₁ - appellLerch 1 q z₀ =
      z₀ * qPochhammerInf q q ^ 3 * jTheta q (z₁ / z₀) * jTheta q (z₀ * z₁) /
        (jTheta q z₀ ^ 2 * jTheta q z₁ ^ 2) := by
  rw [appellLerch_sub hq0 hq one_ne_zero h0 h1 hz0 hz1 (by simpa using hz0) (by simpa using hz1)]
  simp only [one_mul]
  ring

/-- `m(1, q, ζ) − m(1, q, −1) = −(q; q)∞³·j(−ζ)²/(j(−1)²·j(ζ)²)`. -/
theorem appellLerch_one_sub_neg_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (h0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) :
    appellLerch 1 q ζ - appellLerch 1 q (-1) =
      -(qPochhammerInf q q ^ 3 * jTheta q (-ζ) ^ 2 / (jTheta q (-1) ^ 2 * jTheta q ζ ^ 2)) := by
  rw [appellLerch_one_sub hq0 hq (by norm_num) h0 (neg_one_ne_zpow two_ne_zero hq) hζ,
    show ζ / -1 = -ζ by ring, show -1 * ζ = -ζ by ring]
  ring

end QSeries.AppellLerch
