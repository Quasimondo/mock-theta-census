module

public import QSeries.Analytic.EulerExpansion
public import QSeries.Identities.JacobiTheta
public import MockTheta.Theorem72
import Mathlib.Tactic

/-!
# Theorem 72 (a) of v76, the generating function of `ν_i`, over `ℂ`

For `0 < |q| < 1` and `z ≠ 0`: `Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·ν_i = (q/z;q)∞·j(−z; q)`, with
`ν_i = Σ_{j≥0} (−1)ʲq^{j²+ij}/(q;q)_j` and `j(−z; q) = Σ_{n∈ℤ} q^{n(n−1)/2}zⁿ`. The proof is
v76's: with `n = i + j` the double series is the product of `Σ_n zⁿq^{n(n−1)/2}` and Euler's
`Σ_j (−1)ʲq^{j(j+1)/2}z^{−j}/(q;q)_j = (q/z;q)∞` (`QSeries.Analytic.hasSum_qPochhammerInf_euler`),
and it converges absolutely.
-/

@[expose] public section

open Finset Filter
open scoped QTheory LaurentSeries

namespace MockTheta.V76C

open QSeries.Analytic QSeries.Identities

variable {q z : ℂ}

/-- `ν_i = Σ_{j≥0} (−1)ʲq^{j²+ij}/(q;q)_j` over `ℂ`, `i ∈ ℤ`. -/
noncomputable def cnu (q : ℂ) (i : ℤ) : ℂ :=
  ∑' j : ℕ, (-1) ^ j * q ^ ((j : ℤ) ^ 2 + i * j) / qPochhammer q q j

/-- `j(−z; q) = Σ_{n∈ℤ} q^{n(n−1)/2}zⁿ`. -/
noncomputable def cθ (q z : ℂ) : ℂ := ∑' n : ℤ, q ^ zChoose2 n * z ^ n

lemma summable_norm_theta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ ‖q ^ zChoose2 n * z ^ n‖ := by
  have hr := norm_pos_iff.mpr hq0
  have hzr := norm_pos_iff.mpr hz
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine (summable_pow_choose_two_mul_pow hr hq ‖z‖).congr fun m ↦ ?_
    rw [norm_mul, norm_zpow, norm_zpow, zChoose2_natCast, zpow_natCast, zpow_natCast]
  · have h := (summable_nat_add_iff 1).mpr (summable_pow_choose_two_mul_pow hr hq (‖q‖ / ‖z‖))
    refine h.congr fun m ↦ ?_
    rw [norm_mul, norm_zpow, norm_zpow, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zChoose2_neg_natCast, zpow_add₀ hr.ne', zpow_natCast, zpow_natCast, zpow_neg, zpow_natCast,
      div_pow]
    field_simp

/-- **Theorem 72 (a)** (v76), the generating function: for `0 < |q| < 1` and `z ≠ 0`,
`Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·ν_i = (q/z;q)∞·j(−z; q)`; the double series over `(i, j)` converges
absolutely.

Scope: over `ℂ`, `q ≠ 0` (the exponents `j² + ij` are negative for `i < 0`); `ν_i` is `cnu q i`;
`j(−z; q)` is its series `Σ_n q^{n(n−1)/2}zⁿ` (`cθ`; `= (−z;q)∞(−q/z;q)∞(q;q)∞` by Jacobi's
triple product, not used); `i(i−1)/2` is `zChoose2 i`. The closed form of `ν_i` (the second
statement of (a)) is `MockTheta.V76.theorem72_a_nu`. -/
theorem theorem72_a_gen (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable (fun p : ℤ × ℕ ↦ ‖z ^ p.1 * q ^ zChoose2 p.1 *
      ((-1) ^ p.2 * q ^ ((p.2 : ℤ) ^ 2 + p.1 * p.2) / qPochhammer q q p.2)‖) ∧
    HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * cnu q i) (qPochhammerInf (q / z) q * cθ q z) := by
  set F : ℤ × ℕ → ℂ := fun p ↦ z ^ p.1 * q ^ zChoose2 p.1 *
    ((-1) ^ p.2 * q ^ ((p.2 : ℤ) ^ 2 + p.1 * p.2) / qPochhammer q q p.2) with hF
  set a : ℤ → ℂ := fun n ↦ q ^ zChoose2 n * z ^ n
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
    rw [div_pow, zpow_sub₀ hz, ← zpow_natCast z j]
    have : q ^ zChoose2 (n - j) * q ^ ((j : ℤ) ^ 2 + (n - j) * j) =
        q ^ zChoose2 n * q ^ (j.choose 2) * q ^ j := by
      rw [← zpow_add₀ hq0, e, zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_natCast]
    calc _ = (-1) ^ j * z ^ n * (q ^ zChoose2 (n - j) * q ^ ((j : ℤ) ^ 2 + (n - j) * j)) /
          (z ^ (j : ℤ) * qPochhammer q q j) := by field_simp
      _ = (-1) ^ j * z ^ n * (q ^ zChoose2 n * q ^ (j.choose 2) * q ^ j) /
          (z ^ (j : ℤ) * qPochhammer q q j) := by rw [this]
      _ = _ := by rw [zpow_natCast]; field_simp
  -- absolute convergence
  have hr := norm_pos_iff.mpr hq0
  have hδ := qPochhammerInf_norm_pos hq
  have hbn : Summable fun j ↦ ‖b j‖ :=
    ((summable_pow_choose_two_mul_pow hr hq ‖q / z‖).div_const _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ norm_eulerCoeff_mul_le hq le_rfl j
  have hab' : Summable fun p : ℤ × ℕ ↦ ‖a p.1 * b p.2‖ := by
    exact ((summable_norm_theta hq0 hq hz).mul_of_nonneg hbn
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
  let e : ℤ × ℕ ≃ ℤ × ℕ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp }
  have hcomp : (F ∘ e) = fun p ↦ a p.1 * b p.2 := funext hab
  have hFn : Summable fun p ↦ ‖F p‖ := by
    rw [← e.summable_iff]
    exact hab'.congr fun p ↦ by
      change ‖a p.1 * b p.2‖ = ‖(F ∘ e) p‖
      rw [hcomp]
  have hA : HasSum a (cθ q z) := (summable_norm_theta hq0 hq hz).of_norm.hasSum
  have hprod := hA.mul (hasSum_qPochhammerInf_euler hq0 hq (q / z)) hab'.of_norm
  rw [← hcomp, e.hasSum_iff] at hprod
  refine ⟨hFn, ?_⟩
  rw [mul_comm]
  refine hprod.prod_fiberwise fun i ↦ ?_
  have := (hFn.of_norm.prod_factor i).hasSum
  rwa [show ∑' j, F (i, j) = z ^ i * q ^ zChoose2 i * cnu q i by
    simp only [hF, cnu]; exact tsum_mul_left] at this

open MockTheta.V73 in
/-- **Theorem 72 (a)** (v76): the generating function `Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·ν_i =
(q/z;q)∞·j(−z; q)` for `z ≠ 0`, and the closed form
`ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{i+2k}` for all `i ∈ ℤ`.

Scope: the generating function over `ℂ` with `0 < |q| < 1` (`theorem72_a_gen`, `j(−z; q)` as its
series); the closed form in Laurent series over a field `K` in a base `Q` (`IsBase`), as
`MockTheta.V76.theorem72_a_nu` (an identity of Laurent series, as in v76, where it is read off
the generating function coefficientwise).
[formalises: v76 Theorem 72 (a)] -/
theorem theorem72_a (K : Type*) [Field K] {Q : K⸨X⸩} {d : ℤ} (hB : IsBase Q d) :
    (∀ q z : ℂ, q ≠ 0 → ‖q‖ < 1 → z ≠ 0 →
      HasSum (fun i : ℤ ↦ z ^ i * q ^ zChoose2 i * cnu q i) (qPochhammerInf (q / z) q * cθ q z)) ∧
    ∀ i : ℤ, V76.nuZ Q i = (Q; Q ^ 2)_∞ * Q ^ (-V76.tri i) * V76.SZ Q i :=
  ⟨fun _ _ hq0 hq hz ↦ (theorem72_a_gen hq0 hq hz).2, V76.theorem72_a_nu hB⟩

end MockTheta.V76C
