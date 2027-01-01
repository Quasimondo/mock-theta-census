module

public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Analytic.PeriodicAnnulus
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.QPochhammerZeros
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# The theta function `j(z; q)` as a function of `z`

For `0 < ‖q‖ < 1` in a complete normed field:

* `jTheta q z = j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞`, with the Jacobi triple product
  `j(z; q) = Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}zⁿ` (`hasSum_jTheta`), the relations
  `j(qz) = −z⁻¹j(z)` (`jTheta_mul_q`), `j(1/z) = −z⁻¹j(z)` (`jTheta_inv`),
  `j(q^k z) = (−1)^k q^{−k(k−1)/2} z^{−k} j(z)` (`jTheta_zpow_mul`) and the zeros
  `j(z) = 0 ↔ z ∈ q^ℤ` (`jTheta_eq_zero_iff`);
* `jThetaHat q z = j(z; q)/(1 − z) = (zq; q)∞(q/z; q)∞(q; q)∞`.

Over `ℂ`, the tools for the elliptic-function arguments with `j`:

* `z ↦ j(z; q)` is holomorphic on `ℂ ∖ {0}` and its zeros are simple
  (`deriv_jTheta_zpow_ne_zero`);
* a holomorphic function on `ℂ ∖ {0}` with `E(qx) = E(x)` is constant (`eq_of_mul_periodic`,
  from `eqOn_const_of_mul_periodic_annulus`);
* a holomorphic function on `ℂ ∖ {0}` that vanishes on `a⁻¹q^ℤ` is `j(ax; q)` times a
  holomorphic function (`exists_eq_jTheta_mul`);
* two continuous functions on `ℂ ∖ {0}` that agree off a countable set agree
  (`eq_of_eq_off_countable`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

section field

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q z : 𝕜}

/-- `j(z; q) = (z; q)∞(q/z; q)∞(q; q)∞`. -/
noncomputable def jTheta (q z : 𝕜) : 𝕜 :=
  qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q

/-- `j(z; q)/(1 − z) = (zq; q)∞(q/z; q)∞(q; q)∞`. -/
noncomputable def jThetaHat (q z : 𝕜) : 𝕜 :=
  qPochhammerInf (z * q) q * qPochhammerInf (q / z) q * qPochhammerInf q q

/-- `j(z; q) = (1 − z)·ĵ(z)` with `jThetaHat`. -/
theorem jTheta_eq (hq : ‖q‖ < 1) (z : 𝕜) : jTheta q z = (1 - z) * jThetaHat q z := by
  rw [jTheta, jThetaHat, qPochhammerInf_eq_one_sub_mul z hq]; ring

/-- `(q; q)∞ ≠ 0`. -/
theorem qPochhammerInf_self_ne_zero (hq : ‖q‖ < 1) : qPochhammerInf q q ≠ 0 :=
  qPochhammerInf_ne_zero q hq fun i h ↦
    qPochhammer_self_ne_zero hq (i + 1)
      (by rw [qPochhammer, prod_range_succ, h, sub_self, mul_zero])

/-- The Jacobi triple product: `j(z; q) = Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}zⁿ`. -/
theorem hasSum_jTheta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zChoose2 n * z ^ n) (jTheta q z) := by
  convert hasSum_jacobi_triple hq0 hq hz using 1
  rw [jTheta]; ring

/-- `j(1; q) = 0`. -/
@[simp] theorem jTheta_one (hq : ‖q‖ < 1) : jTheta q 1 = 0 := by
  rw [jTheta_eq hq, sub_self, zero_mul]

omit [CompleteSpace 𝕜] in
/-- `ĵ(1; q) = (q; q)∞³`. -/
theorem jThetaHat_one : jThetaHat q 1 = qPochhammerInf q q ^ 3 := by
  rw [jThetaHat, one_mul, div_one]; ring

/-- `j(1/z; q) = (1 − 1/z)·ĵ(z; q)`. -/
theorem jTheta_inv_eq (hq : ‖q‖ < 1) (hz0 : z ≠ 0) :
    jTheta q z⁻¹ = (1 - z⁻¹) * jThetaHat q z := by
  rw [jTheta, jThetaHat, qPochhammerInf_eq_one_sub_mul z⁻¹ hq, show z⁻¹ * q = q / z by ring,
    show q / z⁻¹ = z * q by field_simp]
  ring

/-- `j(1/z; q) = −j(z; q)/z`. -/
theorem jTheta_inv (hq : ‖q‖ < 1) (hz0 : z ≠ 0) : jTheta q z⁻¹ = -(jTheta q z / z) := by
  rw [jTheta_inv_eq hq hz0, jTheta_eq hq]; field_simp; ring

/-- `j(qz; q) = −j(z; q)/z`. -/
theorem jTheta_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) :
    jTheta q (q * z) = -(jTheta q z / z) := by
  rw [← jTheta_inv hq hz0, jTheta_inv_eq hq hz0, jTheta, jThetaHat,
    show q / (q * z) = z⁻¹ by field_simp, qPochhammerInf_eq_one_sub_mul z⁻¹ hq,
    show z⁻¹ * q = q / z by ring, show q * z = z * q by ring]
  ring

omit [CompleteSpace 𝕜] in
/-- `(k + 1)k/2 = k(k − 1)/2 + k`. -/
theorem zChoose2_add_one (k : ℤ) : zChoose2 (k + 1) = zChoose2 k + k := by
  have h1 := zChoose2_mul_two (k + 1)
  have h2 := zChoose2_mul_two k
  have : zChoose2 (k + 1) * 2 = (zChoose2 k + k) * 2 := by linear_combination h1 - h2
  omega

/-- `j(q^k z; q) = (−1)^k q^{−k(k−1)/2} z^{−k} j(z; q)` for `k ∈ ℤ`. -/
theorem jTheta_zpow_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (k : ℤ) :
    jTheta q (q ^ k * z) = (-1) ^ k * q ^ (-zChoose2 k) * z ^ (-k) * jTheta q z := by
  induction k using Int.induction_on with
  | zero => simp [zChoose2]
  | succ k ih =>
    have hk : q ^ (k : ℤ) * z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hz0
    have e : zChoose2 ((k : ℤ) + 1) = zChoose2 k + k := zChoose2_add_one _
    rw [show q ^ ((k : ℤ) + 1) * z = q * (q ^ (k : ℤ) * z) by rw [zpow_add_one₀ hq0]; ring,
      jTheta_mul_q hq0 hq hk, ih, e, neg_add, zpow_add₀ hq0, neg_add, zpow_add₀ hz0,
      zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0)]
    simp only [zpow_neg, zpow_one]
    field_simp
  | pred k ih =>
    have hk : q ^ (-(k : ℤ) - 1) * z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hz0
    have e : zChoose2 (-(k : ℤ) - 1) = zChoose2 (-(k : ℤ)) + k + 1 := by
      have := zChoose2_add_one (-(k : ℤ) - 1)
      rw [sub_add_cancel] at this; omega
    have h := jTheta_mul_q hq0 hq hk
    rw [show q * (q ^ (-(k : ℤ) - 1) * z) = q ^ (-(k : ℤ)) * z by
      rw [← mul_assoc, ← zpow_one_add₀ hq0]; congr 2; ring, ih] at h
    have h2 : jTheta q (q ^ (-(k : ℤ) - 1) * z) =
        -(q ^ (-(k : ℤ) - 1) * z) * ((-1) ^ (-(k : ℤ)) * q ^ (-zChoose2 (-(k : ℤ))) *
          z ^ (- -(k : ℤ)) * jTheta q z) := by
      rw [h]; field_simp
    rw [h2, e, show -(k : ℤ) - 1 = -(k : ℤ) + -1 by ring, zpow_add₀ hq0,
      zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), show -(-(k : ℤ) + -1) = - -(k : ℤ) + 1 by ring,
      zpow_add₀ hz0, show -(zChoose2 (-(k : ℤ)) + k + 1) = -zChoose2 (-(k : ℤ)) + (-(k : ℤ) + -1)
        by ring, zpow_add₀ hq0, zpow_add₀ hq0]
    simp only [zpow_neg, zpow_one]
    field_simp

/-- `j(z; q) = 0` exactly for `z ∈ q^ℤ`. -/
theorem jTheta_eq_zero_iff (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) :
    jTheta q z = 0 ↔ ∃ k : ℤ, z = q ^ k := by
  rw [jTheta, mul_eq_zero, mul_eq_zero, qPochhammerInf_eq_zero_iff _ hq,
    qPochhammerInf_eq_zero_iff _ hq]
  constructor
  · rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | h)
    · refine ⟨-(i : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hi
    · refine ⟨(i : ℤ) + 1, ?_⟩
      rw [zpow_add_one₀ hq0, zpow_natCast]
      field_simp at hi; linear_combination -hi
    · exact absurd h (qPochhammerInf_self_ne_zero hq)
  · rintro ⟨k, rfl⟩
    rcases le_or_gt k 0 with hk | hk
    · refine Or.inl (Or.inl ⟨(-k).toNat, ?_⟩)
      rw [← zpow_natCast, ← zpow_add₀ hq0, show k + ((-k).toNat : ℤ) = 0 by omega, zpow_zero]
    · refine Or.inl (Or.inr ⟨(k - 1).toNat, ?_⟩)
      rw [← zpow_natCast, div_mul_eq_mul_div, div_eq_one_iff_eq (zpow_ne_zero _ hq0)]
      nth_rw 1 [← zpow_one q]
      rw [← zpow_add₀ hq0]; congr 1; omega

/-- `j(z; q) ≠ 0` for `z ∉ q^ℤ`. -/
theorem jTheta_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hz : ∀ k : ℤ, z ≠ q ^ k) :
    jTheta q z ≠ 0 := fun h ↦ by
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq hz0).mp h
  exact hz k hk

/-- `j(q^k; q) = 0`. -/
theorem jTheta_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) : jTheta q (q ^ k) = 0 :=
  (jTheta_eq_zero_iff hq0 hq (zpow_ne_zero _ hq0)).mpr ⟨k, rfl⟩

end field

/-! ### Over `ℂ` -/

variable {q : ℂ}

/-- `ĵ` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_jThetaHat (hq : ‖q‖ < 1) : DifferentiableOn ℂ (jThetaHat q) {0}ᶜ := by
  have h := differentiable_qPochhammerInf hq
  refine DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) (differentiableOn_const _)
  · exact (h.comp (differentiable_id.mul_const q)).differentiableOn
  · exact h.comp_differentiableOn
      ((differentiableOn_const q).div differentiableOn_id fun x hx ↦ hx)

/-- `j(·; q)` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_jTheta (hq : ‖q‖ < 1) : DifferentiableOn ℂ (jTheta q) {0}ᶜ := by
  have h := differentiable_qPochhammerInf hq
  refine DifferentiableOn.mul (DifferentiableOn.mul h.differentiableOn ?_)
    (differentiableOn_const _)
  exact h.comp_differentiableOn ((differentiableOn_const q).div differentiableOn_id fun x hx ↦ hx)

/-- `j(·; q)` is differentiable at every `z ≠ 0`. -/
theorem differentiableAt_jTheta (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (jTheta q) z :=
  (differentiableOn_jTheta hq).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

/-- `ĵ` is differentiable at every `z ≠ 0`. -/
theorem differentiableAt_jThetaHat (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (jThetaHat q) z :=
  (differentiableOn_jThetaHat hq).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

/-- `x ↦ j(ax; q)` is holomorphic on `ℂ ∖ {0}` for `a ≠ 0`. -/
theorem differentiableOn_jTheta_mul (hq : ‖q‖ < 1) {a : ℂ} (ha : a ≠ 0) :
    DifferentiableOn ℂ (fun x ↦ jTheta q (a * x)) {0}ᶜ :=
  (differentiableOn_jTheta hq).comp ((differentiable_id.const_mul a).differentiableOn)
    fun _ hx ↦ mul_ne_zero ha hx

/-- The zeros of `j` are simple: `j'(q^k) ≠ 0`. -/
theorem deriv_jTheta_zpow_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    deriv (jTheta q) (q ^ k) ≠ 0 := by
  have hqk : q ^ k ≠ 0 := zpow_ne_zero _ hq0
  set ψ : ℂ → ℂ := fun u ↦ (-1) ^ k * q ^ (-zChoose2 k) * (q ^ (-k) * u) ^ (-k) *
    jThetaHat q (q ^ (-k) * u) with hψ
  have e1 : q ^ (-k) * q ^ k = 1 := by rw [← zpow_add₀ hq0]; simp
  have he : ∀ u : ℂ, u ≠ 0 → jTheta q u = (1 - q ^ (-k) * u) * ψ u := fun u hu ↦ by
    have hu' : q ^ (-k) * u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hu
    have := jTheta_zpow_mul hq0 hq hu' k
    rw [← mul_assoc, mul_comm (q ^ k), e1, one_mul] at this
    rw [this, jTheta_eq hq, hψ]; ring
  have hψd : DifferentiableAt ℂ ψ (q ^ k) := by
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ q ^ (-k) * u) (q ^ k) :=
      differentiableAt_id.const_mul _
    refine DifferentiableAt.mul ((differentiableAt_const _).mul (h1.zpow (Or.inl ?_))) ?_
    · rw [e1]; exact one_ne_zero
    · refine DifferentiableAt.comp (q ^ k) (differentiableAt_jThetaHat hq ?_) h1
      rw [e1]; exact one_ne_zero
  have hd : HasDerivAt (fun u ↦ (1 - q ^ (-k) * u) * ψ u)
      (-(q ^ (-k) * 1) * ψ (q ^ k) + (1 - q ^ (-k) * q ^ k) * deriv ψ (q ^ k)) (q ^ k) :=
    (((hasDerivAt_id (q ^ k)).const_mul (q ^ (-k))).const_sub 1).mul hψd.hasDerivAt
  have hev : jTheta q =ᶠ[𝓝 (q ^ k)] fun u ↦ (1 - q ^ (-k) * u) * ψ u :=
    (isOpen_compl_singleton.eventually_mem (show q ^ k ∈ ({0}ᶜ : Set ℂ) from hqk)).mono he
  rw [(hd.congr_of_eventuallyEq hev).deriv, e1, sub_self, zero_mul, add_zero, mul_one, hψ]
  simp only [e1, one_zpow, mul_one, jThetaHat_one]
  have hJ := qPochhammerInf_self_ne_zero hq
  have h1 : ((-1 : ℂ)) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ hq0))
    (mul_ne_zero (mul_ne_zero h1 (zpow_ne_zero _ hq0)) (pow_ne_zero _ hJ))

/-- A holomorphic function on `ℂ ∖ {0}` with `E(qx) = E(x)` is constant. -/
theorem eq_of_mul_periodic (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {E : ℂ → ℂ}
    (hd : DifferentiableOn ℂ E {0}ᶜ) (hper : ∀ x : ℂ, x ≠ 0 → E (q * x) = E x)
    {x : ℂ} (hx : x ≠ 0) : E x = E 1 := by
  have hr := norm_pos_iff.mpr hq0
  have hxn := norm_pos_iff.mpr hx
  have hpow : ∀ (n : ℕ) (y : ℂ), y ≠ 0 → E (y * q ^ n) = E y := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ n ih =>
      intro y hy
      rw [pow_succ, ← mul_assoc, mul_comm, hper _ (mul_ne_zero hy (pow_ne_zero _ hq0)), ih y hy]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hq
  obtain ⟨N, hN⟩ := ((hlim.eventually (gt_mem_nhds (show 0 < min ‖x‖ ‖x‖⁻¹ by positivity))).and
    (eventually_ge_atTop 1)).exists
  have hqN0 : q ^ N ≠ 0 := pow_ne_zero _ hq0
  have hqN : ‖q ^ N‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hr.le hq (by omega)
  have hsub : annulusQ (q ^ N) ⊆ {0}ᶜ := fun y hy h0 ↦ by
    rw [mem_singleton_iff] at h0
    subst h0
    have := hy.1
    rw [norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  obtain ⟨c, hc⟩ := eqOn_const_of_mul_periodic_annulus hqN0 hqN (hd.mono hsub)
    fun y hy _ ↦ hpow N y (by rintro rfl; rw [norm_zero] at hy; linarith)
  have h1 : (1 : ℂ) ∈ annulusQ (q ^ N) :=
    ⟨by simpa using hqN, by rw [norm_one]; exact (one_lt_inv₀ (norm_pos_iff.mpr hqN0)).mpr hqN⟩
  have hxA : x ∈ annulusQ (q ^ N) := by
    rw [norm_pow] at hqN
    refine ⟨by rw [norm_pow]; exact hN.1.trans_le (min_le_left _ _), ?_⟩
    rw [norm_pow, lt_inv_comm₀ hxn (pow_pos hr N)]
    exact hN.1.trans_le (min_le_right _ _)
  rw [hc hxA, hc h1, Function.const_apply, Function.const_apply]

/-- Division by a theta function: a holomorphic function on `ℂ ∖ {0}` that vanishes at the
points `q^k/a` (the zeros of `x ↦ j(ax; q)`) is `j(ax; q)·g(x)` with `g` holomorphic. -/
theorem exists_eq_jTheta_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) {a : ℂ} (ha : a ≠ 0) (hz : ∀ k : ℤ, f (q ^ k / a) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {0}ᶜ ∧ ∀ x : ℂ, x ≠ 0 → f x = jTheta q (a * x) * g x := by
  set φ : ℂ → ℂ := fun x ↦ jTheta q (a * x) with hφ
  have hφd : DifferentiableOn ℂ φ {0}ᶜ := differentiableOn_jTheta_mul hq ha
  have hzero : ∀ x : ℂ, x ≠ 0 → φ x = 0 → ∃ k : ℤ, x = q ^ k / a := fun x hx h ↦ by
    obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq (mul_ne_zero ha hx)).mp h
    exact ⟨k, by simp only [← hk]; field_simp⟩
  refine ⟨fun x ↦ if φ x = 0 then deriv f x / deriv φ x else f x / φ x, ?_, fun x hx ↦ ?_⟩
  · intro x0 hx0
    have hx0' : x0 ≠ 0 := hx0
    have hnhds : ({0}ᶜ : Set ℂ) ∈ 𝓝 x0 := isOpen_compl_singleton.mem_nhds hx0
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : φ x0 = 0
    · obtain ⟨k, rfl⟩ := hzero x0 hx0' h0
      set x0 := q ^ k / a with hx0d
      have hfx0 : f x0 = 0 := hz k
      have hF : DifferentiableAt ℂ (dslope f x0) x0 :=
        ((Complex.differentiableOn_dslope hnhds).mpr hf).differentiableAt hnhds
      have hΦ : DifferentiableAt ℂ (dslope φ x0) x0 :=
        ((Complex.differentiableOn_dslope hnhds).mpr hφd).differentiableAt hnhds
      have hΦ0 : dslope φ x0 x0 ≠ 0 := by
        rw [dslope_same]
        have hax : a * x0 = q ^ k := by rw [hx0d]; field_simp
        have hd1 : HasDerivAt (fun x : ℂ ↦ a * x) (a * 1) x0 :=
          (hasDerivAt_id x0).const_mul a
        have hd2 : HasDerivAt (jTheta q) (deriv (jTheta q) (a * x0)) (a * x0) :=
          (differentiableAt_jTheta hq (mul_ne_zero ha hx0')).hasDerivAt
        have hd3 : HasDerivAt φ (deriv (jTheta q) (a * x0) * (a * 1)) x0 :=
          HasDerivAt.comp x0 hd2 hd1
        rw [hd3.deriv, hax, mul_one]
        exact mul_ne_zero (deriv_jTheta_zpow_ne_zero hq0 hq k) ha
      have hev : ∀ᶠ x in 𝓝 x0, dslope φ x0 x ≠ 0 := hΦ.continuousAt.eventually_ne hΦ0
      have hcongr : (fun x ↦ if φ x = 0 then deriv f x / deriv φ x else f x / φ x) =ᶠ[𝓝 x0]
          fun x ↦ dslope f x0 x / dslope φ x0 x := by
        filter_upwards [hev] with x hx
        by_cases hxx : x = x0
        · subst hxx
          simp only [h0, ite_true, dslope_same]
        · have e1 := sub_smul_dslope φ x0 x
          have e2 := sub_smul_dslope f x0 x
          rw [h0, sub_zero, smul_eq_mul] at e1
          rw [hfx0, sub_zero, smul_eq_mul] at e2
          have hxs : x - x0 ≠ 0 := sub_ne_zero.mpr hxx
          have hφx : φ x ≠ 0 := by rw [← e1]; exact mul_ne_zero hxs hx
          simp only [hφx, ite_false]
          rw [← e1, ← e2]; field_simp
      exact (hF.div hΦ hΦ0).congr_of_eventuallyEq hcongr
    · have hev : ∀ᶠ x in 𝓝 x0, φ x ≠ 0 :=
        (hφd.differentiableAt hnhds).continuousAt.eventually_ne h0
      have hcongr : (fun x ↦ if φ x = 0 then deriv f x / deriv φ x else f x / φ x) =ᶠ[𝓝 x0]
          fun x ↦ f x / φ x := by
        filter_upwards [hev] with x hx
        simp only [hx, ite_false]
      exact ((hf.differentiableAt hnhds).div (hφd.differentiableAt hnhds) h0).congr_of_eventuallyEq
        hcongr
  · by_cases h0 : φ x = 0
    · obtain ⟨k, rfl⟩ := hzero x hx h0
      change f _ = φ _ * _
      rw [hz k, h0, zero_mul]
    · change f x = φ x * _
      simp only [h0, ite_false]
      field_simp

/-- Two continuous functions on `ℂ ∖ {0}` that agree off a countable set agree. -/
theorem eq_of_eq_off_countable {f g : ℂ → ℂ} {S : Set ℂ} (hS : S.Countable)
    (hf : ContinuousOn f {0}ᶜ) (hg : ContinuousOn g {0}ᶜ)
    (h : ∀ x : ℂ, x ≠ 0 → x ∉ S → f x = g x) {x : ℂ} (hx : x ≠ 0) : f x = g x := by
  have hd : Dense (S ∪ {0})ᶜ :=
    Set.Countable.dense_compl ℂ (Set.Countable.union hS (Set.countable_singleton 0))
  have he : EqOn f g (S ∪ {0})ᶜ := fun y hy ↦
    h y (fun h0 ↦ hy (Or.inr h0)) fun hs ↦ hy (Or.inl hs)
  exact he.of_subset_closure hf hg (fun y hy h0 ↦ hy (Or.inr h0))
    (fun y _ ↦ hd.closure_eq ▸ mem_univ y) hx

/-- The zero set `{x | ax ∈ q^ℤ}` of `x ↦ j(ax; q)` is countable. -/
theorem countable_zpow_div (q : ℂ) {a : ℂ} (ha : a ≠ 0) :
    {x : ℂ | ∃ k : ℤ, a * x = q ^ k}.Countable := by
  refine (countable_range fun k : ℤ ↦ q ^ k / a).mono ?_
  rintro x ⟨k, hk⟩
  exact ⟨k, by simp only [← hk]; field_simp⟩

end QSeries.AppellLerch
