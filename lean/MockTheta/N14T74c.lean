module

public import MockTheta.N14T74a
public import MockTheta.V76T72aC
public import QSeries.AppellLerch.ThetaQuotient
public import QSeries.Analytic.LaurentUnique
import Mathlib.Tactic

/-!
# Theorem 74 (c), (d) of v77, and the whole theorem

* `n14_theorem74_c`: the Laurent series of `T(z) = j(z; q)/j(−z; q)` in `|q| < |z| < 1`.
* `n14_theorem74_d`: `(q/z; q)∞·j(z; q) = Σ_n (−1)ⁿq^{n(n−1)/2}ρ_n zⁿ` with
  `ρ_n = Σ_{j≥0} q^{j²+nj}/(q; q)_j` (`n14_rho`), and
  `q^{i(i−1)/2}(Ψ_i − 𝔪ν_i) = −((−1)ⁱ/(2ψ))Λ_i` (`n14_Lambda`) for all `i ∈ ℤ`, by comparing
  Laurent coefficients on a circle `|z| = R`, `|q| < R < 1`.
* `n14_theorem74`: parts (a)–(d) together.
-/

@[expose] public section

namespace MockTheta.N14

open MockTheta.V76C QSeries.AppellLerch QSeries.Analytic QSeries.Identities Finset

variable {q : ℂ}

/-- **Theorem 74 (c)** (v77): for `|q| < |z| < 1`,
`T(z) = (2ψ/J₁³)·[½ + Σ_{k≥1} (−1)ᵏ(zᵏ + qᵏz^{−k})/(1 + qᵏ)]`.

Scope: `q, z ∈ ℂ`, `0 < |q|`; `T(z) = j(z; q)/j(−z; q)` (`n14_T`), `ψ` is `n14_psi`,
`J₁ = (q; q)∞`; the sum over `k ≥ 1` as `∑'` over `k + 1`, `k : ℕ`, of a summable family. The
proof divides by `j(−z; q)` twice (`QSeries.AppellLerch.jTheta_div_jTheta_neg`), not the
Laurent-coefficient argument of the text.
[formalises: v77 Theorem 74 (c)] -/
theorem n14_theorem74_c (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (-1) ^ (k + 1) * (z ^ (k + 1) + q ^ (k + 1) / z ^ (k + 1)) /
      (1 + q ^ (k + 1))) ∧
    n14_T q z = 2 * n14_psi q / qPochhammerInf q q ^ 3 *
      (1 / 2 + ∑' k : ℕ, (-1) ^ (k + 1) * (z ^ (k + 1) + q ^ (k + 1) / z ^ (k + 1)) /
        (1 + q ^ (k + 1))) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  have h := hasSum_tqS_laurent hq0 hq hqz hz
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq, add_sub_cancel, ← n14_psi_eq hq0 hq]
  exact jTheta_div_jTheta_neg hq0 hq hz0 (n14_neg_ne_zpow hq0 hq hqz hz)

/-- `ρ_n = Σ_{j≥0} q^{j²+nj}/(q; q)_j`, `n ∈ ℤ` (v77). -/
noncomputable def n14_rho (q : ℂ) (n : ℤ) : ℂ :=
  ∑' j : ℕ, q ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer q q j

/-- `(q/z; q)∞·j(z; q) = Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}ρ_n zⁿ` for `z ≠ 0`; the double series over
`(n, j)` converges absolutely. -/
theorem n14_hasSum_rho (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun p : ℤ × ℕ ↦ ‖(-1) ^ p.1 * q ^ zChoose2 p.1 * z ^ p.1 *
      (q ^ ((p.2 : ℤ) ^ 2 + p.1 * p.2) / qPochhammer q q p.2)‖) ∧
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zChoose2 n * n14_rho q n * z ^ n)
      (qPochhammerInf (q / z) q * n14_j z q) := by
  set F : ℤ × ℕ → ℂ := fun p ↦ (-1) ^ p.1 * q ^ zChoose2 p.1 * z ^ p.1 *
    (q ^ ((p.2 : ℤ) ^ 2 + p.1 * p.2) / qPochhammer q q p.2) with hF
  set a : ℤ → ℂ := fun n ↦ (-1) ^ n * q ^ zChoose2 n * z ^ n
  set b : ℕ → ℂ := fun j ↦ eulerCoeff q j * (q / z) ^ j
  have hab : ∀ p : ℤ × ℕ, F (p.1 - p.2, p.2) = a p.1 * b p.2 := by
    rintro ⟨n, j⟩
    have hP := qPochhammer_self_ne_zero hq j
    simp only [hF, a, b, eulerCoeff]
    have e : zChoose2 (n - j) + ((j : ℤ) ^ 2 + (n - j) * j) = zChoose2 n + (j.choose 2 : ℕ) + j :=
      by
      have h1 := zChoose2_mul_two (n - j)
      have h2 := zChoose2_mul_two n
      have h3 := zChoose2_mul_two j
      rw [zChoose2_natCast] at h3
      nlinarith
    have hsgn : (-1 : ℂ) ^ (n - (j : ℤ)) = (-1) ^ n * (-1) ^ j := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, div_eq_mul_inv, ← inv_pow, inv_neg_one]
    rw [div_pow, zpow_sub₀ hz, ← zpow_natCast z j, hsgn]
    have : q ^ zChoose2 (n - j) * q ^ ((j : ℤ) ^ 2 + (n - j) * j) =
        q ^ zChoose2 n * q ^ (j.choose 2) * q ^ j := by
      rw [← zpow_add₀ hq0, e, zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_natCast]
    calc _ = (-1) ^ n * (-1) ^ j * z ^ n *
          (q ^ zChoose2 (n - j) * q ^ ((j : ℤ) ^ 2 + (n - j) * j)) /
          (z ^ (j : ℤ) * qPochhammer q q j) := by field_simp
      _ = (-1) ^ n * (-1) ^ j * z ^ n * (q ^ zChoose2 n * q ^ (j.choose 2) * q ^ j) /
          (z ^ (j : ℤ) * qPochhammer q q j) := by rw [this]
      _ = _ := by rw [zpow_natCast]; field_simp
  have hbn : Summable fun j ↦ ‖b j‖ := (summable_eulerCoeff_mul hq0 hq (q / z)).norm
  have han : Summable fun n ↦ ‖a n‖ :=
    (QSeries.AppellLerch.summable_norm_theta hq0 hq hz).congr fun n ↦ by
      simp only [a, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hab' : Summable fun p : ℤ × ℕ ↦ ‖a p.1 * b p.2‖ :=
    (han.mul_of_nonneg hbn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm
  let e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp }
  have hcomp : (F ∘ e) = fun p ↦ a p.1 * b p.2 := funext hab
  have hFn : Summable fun p ↦ ‖F p‖ := by
    rw [← e.summable_iff]
    exact hab'.congr fun p ↦ by
      change ‖a p.1 * b p.2‖ = ‖(F ∘ e) p‖
      rw [hcomp]
  have hA : HasSum a (jTheta q z) := hasSum_jTheta hq0 hq hz
  have hprod := hA.mul (hasSum_qPochhammerInf_euler hq0 hq (q / z)) hab'.of_norm
  rw [← hcomp, e.hasSum_iff] at hprod
  refine ⟨hFn, ?_⟩
  rw [mul_comm]
  refine hprod.prod_fiberwise fun i ↦ ?_
  have := (hFn.of_norm.prod_factor i).hasSum
  rwa [show ∑' j, F (i, j) = (-1) ^ i * q ^ zChoose2 i * n14_rho q i * z ^ i by
    simp only [hF, n14_rho]; rw [tsum_mul_left]; ring] at this

/-- `Λ_i = ½q^{i(i−1)/2}ρ_i +
Σ_{k≥1} [q^{(i−k)(i−k−1)/2}ρ_{i−k} + q^{k+(i+k)(i+k−1)/2}ρ_{i+k}]/(1 + qᵏ)` (v77). -/
noncomputable def n14_Lambda (q : ℂ) (i : ℤ) : ℂ :=
  1 / 2 * q ^ zChoose2 i * n14_rho q i +
    ∑' k : ℕ, (q ^ zChoose2 (i - (k + 1)) * n14_rho q (i - (k + 1)) +
      q ^ ((k + 1 : ℤ) + zChoose2 (i + (k + 1))) * n14_rho q (i + (k + 1))) / (1 + q ^ (k + 1))

/-- `(−1)ⁿq^{n(n−1)/2}ρ_n`, the Laurent coefficients of `(q/z; q)∞·j(z; q)`. -/
noncomputable def n14_cc (q : ℂ) (n : ℤ) : ℂ := (-1) ^ n * q ^ zChoose2 n * n14_rho q n

/-- `(−1)ᵐ/(1 + qᵐ)`, the Laurent coefficients of `S`. -/
noncomputable def n14_dd (q : ℂ) (m : ℤ) : ℂ := (-1) ^ m / (1 + q ^ m)

/-- The Laurent coefficients of the product. -/
noncomputable def n14_conv (q : ℂ) (i : ℤ) : ℂ := ∑' m : ℤ, n14_cc q (i - m) * n14_dd q m

/-- The product of the two Laurent series, for `|q| < |z| < 1`. -/
lemma n14_hasSum_conv (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℤ ↦ n14_conv q i * z ^ i)
      (qPochhammerInf (q / z) q * jTheta q z * tqS q z) ∧
    (Summable fun i : ℤ ↦ ‖n14_conv q i * z ^ i‖) ∧
    ∀ i : ℤ, Summable fun m : ℤ ↦ n14_cc q (i - m) * n14_dd q m := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  obtain ⟨hρn, hρ⟩ := n14_hasSum_rho hq0 hq hz0
  set u : ℤ → ℂ := fun n ↦ n14_cc q n * z ^ n with hu
  set v : ℤ → ℂ := fun m ↦ n14_dd q m * z ^ m with hv
  have hus : HasSum u (qPochhammerInf (q / z) q * jTheta q z) := hρ
  have hvs : HasSum v (tqS q z) :=
    (hasSum_tqS_int hq0 hq hqz hz).congr_fun fun m ↦ by simp only [hv, n14_dd]; ring
  have hun : Summable fun n ↦ ‖u n‖ := by
    refine (hρn.prod).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have e : u n = ∑' j : ℕ, (-1) ^ n * q ^ zChoose2 n * z ^ n *
        (q ^ ((j : ℤ) ^ 2 + n * j) / qPochhammer q q j) := by
      simp only [hu, n14_cc, n14_rho]; rw [tsum_mul_left]; ring
    rw [e]
    exact norm_tsum_le_tsum_norm (hρn.prod_factor n)
  have hvn : Summable fun m ↦ ‖v m‖ :=
    (summable_norm_tqLaurent hq0 hq hqz hz).congr fun m ↦ by
      simp only [hv, n14_dd]; congr 1; ring
  have huv : Summable fun x : ℤ × ℤ ↦ ‖u x.1 * v x.2‖ :=
    (hun.mul_of_nonneg hvn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm
  have hprod := hus.mul hvs huv.of_norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp }
  have hG : HasSum (fun x : ℤ × ℤ ↦ u (x.1 - x.2) * v x.2)
      (qPochhammerInf (q / z) q * jTheta q z * tqS q z) := e.hasSum_iff.mpr hprod
  have hGn : Summable fun x : ℤ × ℤ ↦ ‖u (x.1 - x.2) * v x.2‖ := e.summable_iff.mpr huv
  have hGi : ∀ i m : ℤ, u (i - m) * v m = n14_cc q (i - m) * n14_dd q m * z ^ i := fun i m ↦ by
    simp only [hu, hv]
    rw [zpow_sub₀ hz0]
    field_simp
  have hrow := hG.prod_fiberwise fun i ↦ (hG.summable.prod_factor i).hasSum
  have hfib : ∀ i : ℤ, ∑' m : ℤ, u (i - m) * v m = n14_conv q i * z ^ i := fun i ↦ by
    rw [n14_conv, ← tsum_mul_right]
    exact tsum_congr fun m ↦ hGi i m
  refine ⟨hrow.congr_fun fun i ↦ (hfib i).symm, ?_, fun i ↦ ?_⟩
  · refine (hGn.prod).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [← hfib i]
    exact norm_tsum_le_tsum_norm (hGn.prod_factor i)
  · have h := (hG.summable.prod_factor i).mul_right (z ^ i)⁻¹
    refine h.congr fun m ↦ ?_
    rw [hGi i m, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hz0), mul_one]

/-- The Laurent coefficients of the product are `(−1)ⁱΛ_i`. -/
lemma n14_conv_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i : ℤ)
    (hs : Summable fun m : ℤ ↦ n14_cc q (i - m) * n14_dd q m) :
    n14_conv q i = (-1) ^ i * n14_Lambda q i := by
  have hg : ∀ m : ℤ, n14_cc q (i - m) * n14_dd q m =
      (-1) ^ i * (q ^ zChoose2 (i - m) * n14_rho q (i - m) / (1 + q ^ m)) := fun m ↦ by
    have hsg : (-1 : ℂ) ^ (i - m) * (-1) ^ m = (-1) ^ i := by
      rw [← zpow_add₀ (by norm_num), sub_add_cancel]
    rw [n14_cc, n14_dd, ← hsg]
    ring
  have h1 := (hasSum_nat_add_iff' 1).mpr hs.hasSum.nat_add_neg
  simp only [Finset.range_one, sum_singleton, Nat.cast_zero, neg_zero, sub_zero] at h1
  have h2 := h1.tsum_eq
  have e : ∀ k : ℕ, n14_cc q (i - ((k + 1 : ℕ) : ℤ)) * n14_dd q ((k + 1 : ℕ) : ℤ) +
      n14_cc q (i - -((k + 1 : ℕ) : ℤ)) * n14_dd q (-((k + 1 : ℕ) : ℤ)) =
      (-1) ^ i * ((q ^ zChoose2 (i - (k + 1)) * n14_rho q (i - (k + 1)) +
        q ^ ((k + 1 : ℤ) + zChoose2 (i + (k + 1))) * n14_rho q (i + (k + 1))) /
          (1 + q ^ (k + 1))) := fun k ↦ by
    have hW : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    have h1 := one_add_pow_ne_zero hq k
    rw [hg, hg, sub_neg_eq_add, zpow_neg, zpow_natCast, zpow_add₀ hq0,
      show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show (1 : ℂ) + (q ^ (k + 1))⁻¹ = (1 + q ^ (k + 1)) / q ^ (k + 1) by field_simp; ring]
    field_simp
  rw [tsum_congr e, tsum_mul_left] at h2
  have h0 := hg 0
  rw [sub_zero, zpow_zero] at h0
  rw [n14_conv, n14_Lambda]
  linear_combination -h2 + h0

/-- `j(−z; q) = Σ_n q^{n(n−1)/2}zⁿ`. -/
lemma n14_ctheta_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    cθ q z = jTheta q (-z) := by
  rw [cθ, ← (hasSum_jTheta hq0 hq (neg_ne_zero.mpr hz)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-1 : ℂ) ^ n * (-z) ^ n = z ^ n := by rw [← mul_zpow]; simp
  rw [← h1]; ring

/-- The generating function of `q^{i(i−1)/2}(Ψ_i − 𝔪ν_i)` for `|q| < |z| < 1`. -/
lemma n14_hasSum_diff (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1) :
    HasSum (fun i : ℤ ↦ q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) * z ^ i)
      (-(1 / (2 * n14_psi q)) * (qPochhammerInf (q / z) q * jTheta q z * tqS q z)) ∧
    Summable fun i : ℤ ↦ ‖q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) * z ^ i‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg q).trans_lt hqz)
  have hnz := n14_neg_ne_zpow hq0 hq hqz hz
  have hj := jTheta_ne_zero hq0 hq (neg_ne_zero.mpr hz0) hnz
  have hJ := qPochhammerInf_self_ne_zero hq
  have hψ := n14_psi_eq hq0 hq
  change jTheta q (-1) = _ at hψ
  have hψ0 : n14_psi q ≠ 0 := fun h ↦
    jTheta_ne_zero hq0 hq (neg_ne_zero.mpr one_ne_zero) (neg_one_ne_zpow two_ne_zero hq)
      (by rw [hψ, h, mul_zero])
  obtain ⟨ha, -, ha3⟩ := n14_theorem74_a hq0 hq hqz hz
  obtain ⟨hνn, hν⟩ := theorem72_a_gen hq0 hq hz0
  have hb := (n14_theorem74_b hq0 hq).2 z hz0 fun k h ↦ hnz k (by rw [h, neg_neg])
  have hT := jTheta_div_jTheta_neg hq0 hq hz0 hnz
  rw [hψ] at hT
  change appellLerch 1 q (-z) = appellLerch 1 q (-1) -
    qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * (jTheta q z / jTheta q (-z)) ^ 2 at hb
  rw [ha3] at ha
  rw [n14_ctheta_eq hq0 hq hz0] at hν
  constructor
  · have h := ha.sub (hν.mul_left (n14_frakm q))
    have ev : qPochhammerInf (q / z) q * n14_j (-z) q * n14_m 1 q (-z) -
        n14_frakm q * (qPochhammerInf (q / z) q * jTheta q (-z)) =
        -(1 / (2 * n14_psi q)) * (qPochhammerInf (q / z) q * jTheta q z * tqS q z) := by
      change qPochhammerInf (q / z) q * jTheta q (-z) * appellLerch 1 q (-z) -
        appellLerch 1 q (-1) * (qPochhammerInf (q / z) q * jTheta q (-z)) = _
      rw [hb]
      have e2 : jTheta q z = jTheta q (-z) * (2 * n14_psi q / qPochhammerInf q q ^ 3 * tqS q z) :=
        by rw [← hT]; field_simp
      rw [e2]
      field_simp
      ring
    rw [ev] at h
    exact h.congr_fun fun i ↦ by ring
  · have h1 := n14_summable_norm_Psi hq0 hq hqz hz
    have h2 : Summable fun i : ℤ ↦ ‖z ^ i * q ^ zChoose2 i * cnu q i‖ := by
      refine (hνn.prod).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
      rw [cnu, ← tsum_mul_left]
      exact norm_tsum_le_tsum_norm (hνn.prod_factor i)
    refine (h1.add (h2.mul_left ‖n14_frakm q‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [← norm_mul, show q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) * z ^ i =
      z ^ i * q ^ zChoose2 i * n14_Psi q i - n14_frakm q * (z ^ i * q ^ zChoose2 i * cnu q i)
      by ring]
    exact norm_sub_le _ _

/-- **Theorem 74 (d)** (v77): `(q/z; q)∞·j(z; q) = Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}ρ_n zⁿ` for `z ≠ 0`,
and `q^{i(i−1)/2}(Ψ_i − 𝔪ν_i) = −((−1)ⁱ/(2ψ))Λ_i` for all `i ∈ ℤ`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`; `ρ_n` is `n14_rho`, `Λ_i` is `n14_Lambda`, `Ψ_i` is `n14_Psi`,
`ν_i` is `MockTheta.V76C.cnu`, `𝔪 = m(1, q, −1)` (`n14_frakm`), `ψ` is `n14_psi`; the sum over
`ℤ` as `HasSum`.
[formalises: v77 Theorem 74 (d)] -/
theorem n14_theorem74_d (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ z : ℂ, z ≠ 0 → HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zChoose2 n * n14_rho q n * z ^ n)
      (qPochhammerInf (q / z) q * n14_j z q)) ∧
    ∀ i : ℤ, q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) =
      -((-1) ^ i / (2 * n14_psi q)) * n14_Lambda q i := by
  refine ⟨fun z hz ↦ (n14_hasSum_rho hq0 hq hz).2, fun i ↦ ?_⟩
  have hqn := norm_nonneg q
  set R : ℝ := (‖q‖ + 1) / 2 with hR
  have hR0 : 0 < R := by positivity
  have hqR : ‖q‖ < R := by rw [hR]; linarith
  have hR1 : R < 1 := by rw [hR]; linarith
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have key : ∀ z : ℂ, ‖z‖ = R →
      HasSum (fun i : ℤ ↦ q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) * z ^ i)
        (-(1 / (2 * n14_psi q)) * (qPochhammerInf (q / z) q * jTheta q z * tqS q z)) ∧
      HasSum (fun i : ℤ ↦ -(1 / (2 * n14_psi q)) * n14_conv q i * z ^ i)
        (-(1 / (2 * n14_psi q)) * (qPochhammerInf (q / z) q * jTheta q z * tqS q z)) :=
    fun z hzR ↦ by
      have h1 : ‖q‖ < ‖z‖ := by rw [hzR]; exact hqR
      have h2 : ‖z‖ < 1 := by rw [hzR]; exact hR1
      exact ⟨(n14_hasSum_diff hq0 hq h1 h2).1,
        ((n14_hasSum_conv hq0 hq h1 h2).1.mul_left _).congr_fun fun i ↦ by ring⟩
  have hRq : ‖q‖ < ‖(R : ℂ)‖ := by rw [hRn]; exact hqR
  have hRl : ‖(R : ℂ)‖ < 1 := by rw [hRn]; exact hR1
  have hc := n14_hasSum_conv hq0 hq hRq hRl
  have hd := n14_hasSum_diff hq0 hq hRq hRl
  have hcoef := laurent_coeff_eq hR0
    (a := fun i ↦ q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i))
    (b := fun i ↦ -(1 / (2 * n14_psi q)) * n14_conv q i)
    (hd.2.congr fun i ↦ by rw [norm_mul, norm_zpow, hRn])
    ((hc.2.1.mul_left ‖-(1 / (2 * n14_psi q))‖).congr fun i ↦ by
      rw [norm_mul, norm_mul, norm_zpow, hRn]; ring)
    (fun z hzR ↦ ⟨_, key z hzR⟩) i
  have hcoef' : q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) =
      -(1 / (2 * n14_psi q)) * n14_conv q i := hcoef
  rw [hcoef', n14_conv_eq hq0 hq i (hc.2.2 i)]
  ring

/-- **Theorem 74** (v77), parts (a)–(d).

Scope: `q, z ∈ ℂ`, `0 < |q| < 1`; the statements are those of `n14_theorem74_a`,
`n14_theorem74_b`, `n14_theorem74_c`, `n14_theorem74_d`, with the notation given there
(`n14_Psi`, `n14_alpha`, `n14_T`, `n14_psi`, `n14_rho`, `n14_Lambda`, `MockTheta.V76C.cnu`;
`m` is `n14_m`, `𝔪 = m(1, q, −1)` with its Lambert series in (b)). The proofs of (b) and (c)
are by division by theta functions, not the residue and Laurent-coefficient arguments of the
text.
[formalises: v77 Theorem 74] -/
theorem n14_theorem74 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 →
      HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * n14_Psi q i)
        (z * qPochhammerInf (q / z) q * ∑' r : ℤ, z ^ r * q ^ zTri r / (1 + z * q ^ r)) ∧
      Summable (fun r : ℤ ↦ z ^ r * q ^ zTri r / (1 + z * q ^ r)) ∧
      z * qPochhammerInf (q / z) q * ∑' r : ℤ, z ^ r * q ^ zTri r / (1 + z * q ^ r) =
        qPochhammerInf (q / z) q * n14_j (-z) q * n14_m 1 q (-z)) ∧
    (n14_m 1 q (-1) =
      (1 + 4 * ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1))) / (4 * n14_psi q) ∧
    ∀ z : ℂ, z ≠ 0 → (∀ k : ℤ, z ≠ -q ^ k) →
      n14_m 1 q (-z) = n14_m 1 q (-1) -
        qPochhammerInf q q ^ 3 / (4 * n14_psi q ^ 2) * n14_T q z ^ 2) ∧
    (∀ z : ℂ, ‖q‖ < ‖z‖ → ‖z‖ < 1 →
      Summable (fun k : ℕ ↦ (-1) ^ (k + 1) * (z ^ (k + 1) + q ^ (k + 1) / z ^ (k + 1)) /
        (1 + q ^ (k + 1))) ∧
      n14_T q z = 2 * n14_psi q / qPochhammerInf q q ^ 3 *
        (1 / 2 + ∑' k : ℕ, (-1) ^ (k + 1) * (z ^ (k + 1) + q ^ (k + 1) / z ^ (k + 1)) /
          (1 + q ^ (k + 1)))) ∧
    (∀ z : ℂ, z ≠ 0 → HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zChoose2 n * n14_rho q n * z ^ n)
      (qPochhammerInf (q / z) q * n14_j z q)) ∧
    ∀ i : ℤ, q ^ zChoose2 i * (n14_Psi q i - n14_frakm q * cnu q i) =
      -((-1) ^ i / (2 * n14_psi q)) * n14_Lambda q i :=
  ⟨fun _ hqz hz ↦ n14_theorem74_a hq0 hq hqz hz, n14_theorem74_b hq0 hq,
    fun _ hqz hz ↦ n14_theorem74_c hq0 hq hqz hz, n14_theorem74_d hq0 hq⟩

end MockTheta.N14
