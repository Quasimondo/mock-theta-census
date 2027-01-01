module

public import QSeries.AppellLerch.Special
public import QSeries.Analytic.InvQPochhammerPF
import Mathlib.Tactic

/-!
# Sums of Appell–Lerch values with Euler coefficients

For `0 < |q| < 1` and a parameter `u` with `uqʲ ≠ 1` (`j ≥ 0`) let

`𝒜_u(ζ) = Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}ζʳ/((1 − ζqʳ)(ζuqʳ; q)∞)`,  `a_u(ζ) = −ζ·𝒜_u(ζ)/j(ζ; q)`

(`calA`, `calAQuot`). The partial fractions of `1/(w; q)∞`
(`QSeries.Analytic.hasSum_pf_two`) and the interchange of the two sums give, for
`ζ, uζ ∉ q^ℤ`,

`Σ_{j≥0} c_j·m(qʲu, q, ζ) = (q; q)∞·[m(1, q, ζ)/(u; q)∞ − a_u(ζ)]`,
`c_j = (−1)ʲq^{j(j−1)/2}qʲ·uqʲ/((q; q)_j(1 − uqʲ))`

(`hasSum_calACoeff_mul_appellLerch`), together with the convergence of the series of `𝒜_u(ζ)`.
Also the even part of Euler's expansion of `(y; q)∞` (`hasSum_eulerCoeff_even`).

This is Step B of the proof of Theorem 47 of `addendum-v64.md` (there the base is `Q = p²` and
`u = p`) and of Theorem 66 of `addendum-v73.md` (`u = −1`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Finset QSeries.Identities QSeries.Analytic

variable {q u : ℂ}

/-- The term `(−1)ʳq^{r(r+1)/2}ζʳ/((1 − ζqʳ)(ζuqʳ; q)∞)` of `𝒜_u(ζ)`. -/
noncomputable def calATerm (q u ζ : ℂ) (r : ℤ) : ℂ :=
  (-1) ^ r * q ^ zTri r * ζ ^ r / ((1 - ζ * q ^ r) * qPochhammerInf (ζ * u * q ^ r) q)

/-- `𝒜_u(ζ) = Σ_{r∈ℤ} (−1)ʳq^{r(r+1)/2}ζʳ/((1 − ζqʳ)(ζuqʳ; q)∞)`. -/
noncomputable def calA (q u ζ : ℂ) : ℂ := ∑' r : ℤ, calATerm q u ζ r

/-- `a_u(ζ) = −ζ·𝒜_u(ζ)/j(ζ; q)`. -/
noncomputable def calAQuot (q u ζ : ℂ) : ℂ := -ζ * calA q u ζ / jTheta q ζ

/-- The coefficient `c_j = (−1)ʲq^{j(j−1)/2}qʲ·uqʲ/((q; q)_j(1 − uqʲ))`. -/
noncomputable def calACoeff (q u : ℂ) (j : ℕ) : ℂ :=
  eulerCoeff q j * q ^ j * (u * q ^ j) / (1 - u * q ^ j)

/-- `Σ_{r∈ℤ} |q|^{r(r+1)/2}|z|ʳ < ∞`. -/
theorem summable_norm_alTri {z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun r : ℤ ↦ ‖(-1) ^ r * q ^ zTri r * z ^ r‖ := by
  have h := ((Equiv.addRight (1 : ℤ)).summable_iff.mpr (summable_norm_theta hq0 hq hz)).mul_right
    ‖z‖⁻¹
  refine h.congr fun r ↦ ?_
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    zTri_eq_zChoose2, zpow_add_one₀ hzn]
  field_simp

/-- `Σ_j |c_j| < ∞`. -/
theorem summable_norm_calACoeff (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hu : ∀ j : ℕ, u * q ^ j ≠ 1) :
    Summable fun j : ℕ ↦ ‖calACoeff q u j‖ := by
  obtain ⟨c, hc, hcle⟩ := exists_le_norm_one_sub_mul_pow hq hu
  have h := (summable_norm_eulerCoeff_mul_pow hq0 hq (q ^ 2)).mul_right (‖u‖ / c)
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have e : calACoeff q u j = eulerCoeff q j * (q ^ 2) ^ j * u / (1 - u * q ^ j) := by
    rw [calACoeff]; ring
  rw [e, norm_div, norm_mul, mul_div_assoc]
  gcongr
  exact hcle j

/-- The even part of Euler's expansion of `(y; q)∞`:
`Σ_k q^{k(2k−1)}y^{2k}/(q; q)_{2k} = ½[(y; q)∞ + (−y; q)∞]`. -/
theorem hasSum_eulerCoeff_even (hq : ‖q‖ < 1) (y : ℂ) :
    HasSum (fun k : ℕ ↦ eulerCoeff q (2 * k) * y ^ (2 * k))
      ((qPochhammerInf y q + qPochhammerInf (-y) q) / 2) := by
  have h := ((hasSum_qPochhammerInf_euler' hq y).add
    (hasSum_qPochhammerInf_euler' hq (-y))).div_const 2
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff] at h
  · refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [(even_two_mul k).neg_pow]; ring
  · intro m hm
    have hodd : Odd m := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨c, hc⟩
      exact hm ⟨c, by simp only; omega⟩
    rw [hodd.neg_pow]; ring

/-- **A sum of Appell–Lerch values with Euler coefficients**: for `u ≠ 0`, `uqʲ ≠ 1` (`j ≥ 0`)
and `ζ, uζ ∉ q^ℤ`, the series of `𝒜_u(ζ)` converges, and
`Σ_j c_j·m(qʲu, q, ζ) = (q; q)∞·[m(1, q, ζ)/(u; q)∞ − a_u(ζ)]`. -/
theorem hasSum_calACoeff_mul_appellLerch (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hu0 : u ≠ 0)
    (hu : ∀ j : ℕ, u * q ^ j ≠ 1) {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ∀ k : ℤ, ζ ≠ q ^ k)
    (huζ : ∀ k : ℤ, u * ζ ≠ q ^ k) :
    Summable (calATerm q u ζ) ∧
    HasSum (fun j : ℕ ↦ calACoeff q u j * appellLerch (q ^ j * u) q ζ)
      (qPochhammerInf q q * (appellLerch 1 q ζ / qPochhammerInf u q - calAQuot q u ζ)) := by
  have hJ : qPochhammerInf q q ≠ 0 := qPochhammerInf_self_ne_zero hq
  have hjζ : jTheta q ζ ≠ 0 := jTheta_ne_zero hq0 hq hζ0 hζ
  have hPi : qPochhammerInf u q ≠ 0 :=
    qPochhammerInf_ne_zero _ hq hu
  set t : ℤ → ℂ := fun r ↦ (-1) ^ r * q ^ zTri r * ζ ^ r with ht
  set f : ℕ × ℤ → ℂ := fun x ↦
    calACoeff q u x.1 * (t x.2 / (1 - q ^ x.1 * u * ζ * q ^ x.2)) with hf
  -- nonvanishing
  have hxz : ∀ (j : ℕ) (k : ℤ), q ^ j * u * ζ ≠ q ^ k := fun j k h ↦ huζ (k - j) (by
    rw [zpow_sub₀ hq0, ← h, zpow_natCast]; field_simp)
  have hy : ∀ r : ℤ, ζ * q ^ r ≠ 1 := fun r h ↦ hζ (-r) (by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h)
  have hyu : ∀ (r : ℤ) (j : ℕ), ζ * q ^ r * u * q ^ j ≠ 1 := fun r j h ↦
    huζ (-(r + j)) (by
    rw [zpow_neg, zpow_add₀ hq0, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (by linear_combination h))
  -- summability of `f`
  obtain ⟨δ, hδ, hδle⟩ := exists_le_norm_one_sub_zpow_mul hq0 hq (mul_ne_zero hu0 hζ0) huζ
  have hfs : Summable f := by
    have hs := (summable_norm_calACoeff hq0 hq hu).mul_of_nonneg
      ((summable_norm_alTri hq0 hq hζ0).div_const δ) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ div_nonneg (norm_nonneg _) hδ.le)
    refine Summable.of_norm_bounded hs fun x ↦ ?_
    have e : q ^ x.1 * u * ζ * q ^ x.2 = q ^ ((x.1 : ℤ) + x.2) * (u * ζ) := by
      rw [zpow_add₀ hq0, zpow_natCast]; ring
    rw [hf, norm_mul, norm_div, e]
    gcongr
    exact hδle _
  -- rows
  have hrow : ∀ j : ℕ, HasSum (fun r : ℤ ↦ f (j, r))
      (calACoeff q u j * (-ζ⁻¹ * (jTheta q ζ * appellLerch (q ^ j * u) q ζ))) :=
      fun j ↦ by
    have h := (hasSum_alTri hq0 hq (mul_ne_zero (pow_ne_zero j hq0) hu0) hζ0 (hxz j)).mul_left
      (calACoeff q u j)
    rwa [alSum_eq hq0 hq hζ0 hζ] at h
  have hD := hfs.hasSum.prod_fiberwise hrow
  -- columns
  have hcol : ∀ r : ℤ, HasSum (fun j : ℕ ↦ f (j, r))
      (t r * (qPochhammerInf q q * ((qPochhammerInf u q)⁻¹ -
        (qPochhammerInf (ζ * q ^ r * u) q)⁻¹) / (1 - ζ * q ^ r))) := fun r ↦ by
    have h := (hasSum_pf_two hq0 hq (hy r) hu (hyu r)).mul_left (t r)
    refine h.congr_fun fun j ↦ ?_
    have hd1 : 1 - u * q ^ j ≠ 0 := sub_ne_zero.mpr (hu j).symm
    have hd2 : 1 - ζ * q ^ r * u * q ^ j ≠ 0 := sub_ne_zero.mpr (hyu r j).symm
    have e : q ^ j * u * ζ * q ^ r = ζ * q ^ r * u * q ^ j := by ring
    rw [hf]
    simp only
    rw [calACoeff, e]
    field_simp
  have hG := ((Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hfs.hasSum).prod_fiberwise fun r ↦ by
    simpa using hcol r
  have h1 := (hasSum_alTri hq0 hq one_ne_zero hζ0 (by simpa using hζ)).mul_left
    (qPochhammerInf q q * (qPochhammerInf u q)⁻¹)
  rw [alSum_eq hq0 hq hζ0 hζ] at h1
  have hA := (h1.sub hG).div_const (qPochhammerInf q q)
  have hAt : HasSum (calATerm q u ζ)
      ((qPochhammerInf q q * (qPochhammerInf u q)⁻¹ *
        (-ζ⁻¹ * (jTheta q ζ * appellLerch 1 q ζ)) - ∑' x, f x) /
          qPochhammerInf q q) := by
    refine hA.congr_fun fun r ↦ ?_
    have hd : 1 - ζ * q ^ r ≠ 0 := sub_ne_zero.mpr (hy r).symm
    have hP : qPochhammerInf (ζ * q ^ r * u) q ≠ 0 :=
      qPochhammerInf_ne_zero _ hq (hyu r)
    rw [calATerm, show ζ * u * q ^ r = ζ * q ^ r * u by ring, one_mul]
    field_simp
    ring
  refine ⟨hAt.summable, ?_⟩
  have hD2 := hD.mul_left (-ζ / jTheta q ζ)
  have e : qPochhammerInf q q *
      (appellLerch 1 q ζ / qPochhammerInf u q - calAQuot q u ζ) =
      -ζ / jTheta q ζ * ∑' x, f x := by
    rw [calAQuot, calA, hAt.tsum_eq]
    field_simp
    ring
  rw [e]
  refine hD2.congr_fun fun j ↦ ?_
  field_simp

end QSeries.AppellLerch
