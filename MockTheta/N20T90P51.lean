module

public import MockTheta.N20T90
import Mathlib.Tactic

/-!
# Lemma P51 (v83) for `K`: two directions

Notation of `MockTheta.N20T90`. New:

* `n20_rho`: `ρ(u) = Σ_j (−1)ʲB^{j²}uʲ/(B; B)_j` (v89);
* `n20_flat`: the flat solution `n(z) = ρ(1/z)/j(−z)` (v89);
* `n20_ee`: `𝔢(z; μ, μ′) = μ′J³·j(μ/μ′)·j(−μμ′z)·j(−z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′))` (v89).

Results:

* `n20c_hasSum_K_appellLerch`: `Σ_j [B^{j(j+1)/2}Eʲ/(B; B)_j]·m(−Bʲ/z, B, −μz) = −z·K(z; μ, E)`
  (Theorem 79 (b) of v82 for `K`, for every `E`);
* `n20c_K_sub`, `n20_K_sub`: `K(z; μ, E) − K(z; μ′, E) = 𝔢(z; μ, μ′)·ρ(−E/z)/j(−z)`
  (Lemma P51 (ii) in the form of v89, proof of Theorem 90 (c));
* `n20_lemmaP51`: Lemma P51 of v83, (i) and the two instances of (ii).
-/

@[expose] public section

namespace MockTheta.N20

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.V89

variable {B μ μ' : ℂ}

/-! ### Definitions -/

/-- `ρ(u) = Σ_{j≥0} (−1)ʲB^{j²}uʲ/(B; B)_j` (v89). -/
noncomputable def n20_rho (B u : ℂ) : ℂ :=
  ∑' j : ℕ, (-1) ^ j * B ^ (j ^ 2) * u ^ j / qPochhammer B B j

/-- The flat solution `n(z) = ρ(1/z)/j(−z)` (v89). -/
noncomputable def n20_flat (B z : ℂ) : ℂ := n20_rho B (1 / z) / jTheta B (-z)

/-- `𝔢(z; μ, μ′) = μ′J³·j(μ/μ′)·j(−μμ′z)·j(−z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′))` (v89). -/
noncomputable def n20_ee (B μ μ' z : ℂ) : ℂ :=
  μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') * jTheta B (-(μ * μ' * z)) * jTheta B (-z) /
    (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ')

/-! ### `ρ` -/

/-- `j(j+1)/2 + j(j−1)/2 = j²`. -/
theorem n20c_choose_add (j : ℕ) : (j + 1).choose 2 + j.choose 2 = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [choose_two_succ' (j + 1), choose_two_succ' j] at *
    nlinarith

/-- The term of `ρ` with the Euler coefficients. -/
theorem n20c_rho_term (B u : ℂ) (j : ℕ) :
    (-1) ^ j * B ^ (j ^ 2) * u ^ j / qPochhammer B B j =
      eulerCoeff B j * u ^ j * B ^ (j + 1).choose 2 := by
  rw [eulerCoeff, ← n20c_choose_add j, pow_add]
  ring

/-- The series of `ρ(u)` converges absolutely. -/
theorem n20c_summable_norm_rho (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (u : ℂ) :
    Summable fun j : ℕ ↦ ‖(-1) ^ j * B ^ (j ^ 2) * u ^ j / qPochhammer B B j‖ := by
  refine (summable_norm_eulerCoeff_mul_pow hB0 hB u).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun j ↦ ?_
  rw [n20c_rho_term, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hB.le)

theorem n20c_hasSum_rho (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (u : ℂ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * B ^ (j ^ 2) * u ^ j / qPochhammer B B j) (n20_rho B u) :=
  (n20c_summable_norm_rho hB0 hB u).of_norm.hasSum

/-! ### `K` as a sum of Appell–Lerch functions -/

/-- Theorem 79 (b) of v82 for `K`, for every `E`:
`Σ_j [B^{j(j+1)/2}Eʲ/(B; B)_j]·m(−Bʲ/z, B, −μz) = −z·K(z; μ, E)`. -/
theorem n20c_hasSum_K_appellLerch (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    HasSum (fun j : ℕ ↦ B ^ (j + 1).choose 2 * E ^ j / qPochhammer B B j *
        appellLerch (-B ^ j / z) B (-(μ * z)))
      (-(z * n20_K B E μ z)) := by
  set a : ℂ := -E * B with had
  set y : ℂ := μ * z with hyd
  have hy : y ≠ 0 := mul_ne_zero hμ0 hz
  have hθ' : jTheta B (-y) ≠ 0 := hθ
  obtain ⟨c, hc, hcb⟩ := exists_le_norm_one_sub_zpow_mul hB0 hB hμ0 hμ
  set F : ℤ × ℕ → ℂ := fun x ↦
    eulerCoeff B x.2 * a ^ x.2 / (1 - μ * B ^ (-x.1) / B * B ^ x.2) *
      (B ^ zTri x.1 * y ^ (-x.1)) with hF
  have hden : ∀ (n : ℤ) (j : ℕ), μ * B ^ (-n) / B * B ^ j = B ^ (-n - 1 + j) * μ := fun n j ↦ by
    rw [zpow_add₀ hB0, zpow_sub_one₀ hB0, zpow_natCast]; ring
  have hw : ∀ (n : ℤ) (j : ℕ), μ * B ^ (-n) / B * B ^ j ≠ 1 := fun n j ↦
    n20c_spiral_ne hB0 hμ (-n) j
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
  -- rows: the terms of `K`
  have hrow : ∀ n : ℤ, HasSum (fun j : ℕ ↦ F (n, j))
      (n20_T B a (μ * B ^ (-n) / B) * (B ^ zTri n * y ^ (-n))) := fun n ↦
    (n20_hasSum_T hB0 hB a (hw n)).mul_right _
  have hR := hsum.prod_fiberwise hrow
  have hg := (n20c_hasSum_K hB0 hB E hμ0 hμ hz).mul_left (-(n20_theta B y))
  have hS : ∑' x, F x = -(n20_theta B y) * (z * n20_K B E μ z) := by
    refine hR.unique (hg.congr_fun fun n ↦ ?_)
    rw [n20c_phiHat_eq hB0, div_eq_mul_one_div _ (n20_theta B (μ * z * B ^ (-n))),
      n20_inv_theta_zpow hB0 hB hy, ← had]
    have hθy : n20_theta B y ≠ 0 := hθ
    generalize n20_T B a (μ * B ^ (-n) / B) = Tn
    field_simp
  -- columns: Appell–Lerch series
  have hcol : ∀ j : ℕ, HasSum (fun n : ℤ ↦ F (n, j))
      (eulerCoeff B j * a ^ j * (jTheta B (-y) * appellLerch (-B ^ j / z) B (-y))) := fun j ↦ by
    have hBj : B ^ j ≠ 0 := pow_ne_zero _ hB0
    have hxz : ∀ k : ℤ, -B ^ j / z * -y ≠ B ^ k := fun k h ↦ hμ (k - j) (by
      rw [zpow_sub₀ hB0, zpow_natCast, ← h, hyd]; field_simp)
    have h := hasSum_alTerm hB0 hB (div_ne_zero (neg_ne_zero.mpr hBj) hz) (neg_ne_zero.mpr hy)
      hxz
    rw [appellLerch, mul_div_cancel₀ _ hθ']
    rw [← (Equiv.neg ℤ).hasSum_iff] at h
    refine (h.mul_left (eulerCoeff B j * a ^ j)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hF, alTerm]
    have e1 : (-1 : ℂ) ^ (-n) * (-y) ^ (-n) = y ^ (-n) := by
      rw [← mul_zpow]; congr 1; ring
    have e2 : B ^ (-n - 1) * (-B ^ j / z) * -y = μ * B ^ (-n) / B * B ^ j := by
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
    field_simp
  · rw [n20_theta]
    field_simp

/-! ### Two directions -/

/-- `j(Bʲt) = (−1)ʲB^{−j(j−1)/2}t^{−j}j(t)` for `j ≥ 0`. -/
theorem n20c_jTheta_pow_mul (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0) (j : ℕ) :
    jTheta B (B ^ j * t) = (-1) ^ j * (B ^ j.choose 2)⁻¹ * (t ^ j)⁻¹ * jTheta B t := by
  have h := jTheta_zpow_mul hB0 hB ht (j : ℤ)
  rw [zChoose2_natCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
    zpow_natCast] at h
  exact h

/-- The change of the direction in the Appell–Lerch weights (Lemma P51 (i) of v83 and
`j(Bʲu) = (−1)ʲB^{−j(j−1)/2}u^{−j}j(u)`). -/
theorem n20c_appellLerch_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0) (j : ℕ) :
    appellLerch (-B ^ j / z) B (-(μ * z)) - appellLerch (-B ^ j / z) B (-(μ' * z)) =
      -(z * (μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') * jTheta B (-(μ * μ' * z)) /
        (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ'))) *
        (B ^ j.choose 2 * (1 / z) ^ j) := by
  have hBj : B ^ j ≠ 0 := pow_ne_zero _ hB0
  have hx : -B ^ j / z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hBj) hz
  have h0 : -(μ' * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ'0 hz)
  have h1 : -(μ * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ0 hz)
  have hz0 := n20_neg_ne_zpow hB0 hB hθ'
  have hz1 := n20_neg_ne_zpow hB0 hB hθ
  have ex0 : -B ^ j / z * -(μ' * z) = B ^ j * μ' := by field_simp
  have ex1 : -B ^ j / z * -(μ * z) = B ^ j * μ := by field_simp
  have hxz0 : ∀ k : ℤ, -B ^ j / z * -(μ' * z) ≠ B ^ k := fun k h ↦ hμ' (k - j) (by
    rw [zpow_sub₀ hB0, zpow_natCast, ← h, ex0]; field_simp)
  have hxz1 : ∀ k : ℤ, -B ^ j / z * -(μ * z) ≠ B ^ k := fun k h ↦ hμ (k - j) (by
    rw [zpow_sub₀ hB0, zpow_natCast, ← h, ex1]; field_simp)
  have h := appellLerch_sub hB0 hB hx h0 h1 hz0 hz1 hxz0 hxz1
  have e3 : -B ^ j / z * -(μ' * z) * -(μ * z) = B ^ j * -(μ * μ' * z) := by field_simp
  have e4 : -(μ * z) / -(μ' * z) = μ / μ' := by field_simp
  have hs : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hj1 : jTheta B (-(μ * z)) ≠ 0 := hθ
  have hj2 : jTheta B (-(μ' * z)) ≠ 0 := hθ'
  have hj3 := jTheta_ne_zero hB0 hB hμ0 hμ
  have hj4 := jTheta_ne_zero hB0 hB hμ'0 hμ'
  have hb : B ^ j.choose 2 ≠ 0 := pow_ne_zero _ hB0
  have hm : μ ^ j ≠ 0 := pow_ne_zero _ hμ0
  have hm' : μ' ^ j ≠ 0 := pow_ne_zero _ hμ'0
  have hzj : z ^ j ≠ 0 := pow_ne_zero _ hz
  rw [h, e3, e4, ex0, ex1,
    n20c_jTheta_pow_mul hB0 hB (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hμ'0) hz)),
    n20c_jTheta_pow_mul hB0 hB hμ'0, n20c_jTheta_pow_mul hB0 hB hμ0, neg_pow (μ * μ' * z),
    mul_pow, mul_pow, one_div, inv_pow]
  generalize jTheta B (-(μ * z)) = j1 at hj1 ⊢
  generalize jTheta B (-(μ' * z)) = j2 at hj2 ⊢
  generalize jTheta B μ = j3 at hj3 ⊢
  generalize jTheta B μ' = j4 at hj4 ⊢
  generalize jTheta B (-(μ * μ' * z)) = j5
  generalize jTheta B (μ / μ') = j6
  generalize B ^ j.choose 2 = b at hb ⊢
  generalize μ ^ j = m at hm ⊢
  generalize μ' ^ j = m' at hm' ⊢
  generalize z ^ j = zj at hzj ⊢
  generalize (-1 : ℂ) ^ j = s at hs ⊢
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hs
  field_simp
  linear_combination (qPochhammerInf B B ^ 3 * j6 * j5) * hs

/-- Lemma P51 (ii) for `K` (v89, proof of Theorem 90 (c)), without the factor `j(−z)/j(−z)`:
`K(z; μ, E) − K(z; μ′, E) = [μ′J³·j(μ/μ′)·j(−μμ′z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′))]·ρ(−E/z)`. -/
theorem n20c_K_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0) :
    n20_K B E μ z - n20_K B E μ' z =
      μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') * jTheta B (-(μ * μ' * z)) /
        (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ') *
        n20_rho B (-E / z) := by
  have hA := (n20c_hasSum_K_appellLerch hB0 hB E hμ0 hμ hz hθ).sub
    (n20c_hasSum_K_appellLerch hB0 hB E hμ'0 hμ' hz hθ')
  have hsub := n20c_appellLerch_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ'
  generalize μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') * jTheta B (-(μ * μ' * z)) /
    (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ') = X at hsub ⊢
  have hρ := (n20c_hasSum_rho hB0 hB (-E / z)).mul_left (-(z * X))
  have key : -(z * n20_K B E μ z) - -(z * n20_K B E μ' z) = -(z * X) * n20_rho B (-E / z) := by
    refine hA.unique (hρ.congr_fun fun j ↦ ?_)
    have hs : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_sub, hsub j, ← n20c_choose_add j, pow_add, one_div, inv_pow, div_pow (-E), neg_pow E]
    linear_combination (B ^ (j + 1).choose 2 * B ^ j.choose 2 * E ^ j / z ^ j /
      qPochhammer B B j * (z * X)) * hs
  exact mul_left_cancel₀ hz (by linear_combination -key)

/-- **Lemma P51 (ii) in the form of v89** (proof of Theorem 90 (c)): for two directions and
every `E`, `K(z; μ, E) − K(z; μ′, E) = 𝔢(z; μ, μ′)·ρ(−E/z)/j(−z)`, for `z ≠ 0` off the poles
(`θ₁(μz), θ₁(μ′z) ≠ 0`) and off the lattice (`j(−z) ≠ 0`). -/
theorem n20_K_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : jTheta B (-z) ≠ 0) :
    n20_K B E μ z - n20_K B E μ' z = n20_ee B μ μ' z * n20_rho B (-E / z) / jTheta B (-z) := by
  rw [n20c_K_sub hB0 hB E hμ0 hμ hμ'0 hμ' hz hθ hθ', n20_ee]
  generalize jTheta B (-z) = jz at hz1 ⊢
  generalize jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ' = d
  field_simp

/-- `R_μ − R_μ′ = 𝔢·n/J` (v89, proof of Theorem 90 (c)), off the poles and off the lattice. -/
theorem n20_R_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : jTheta B (-z) ≠ 0) :
    n20_R B μ z - n20_R B μ' z = n20_ee B μ μ' z * n20_flat B z / qPochhammerInf B B := by
  have h := n20_K_sub hB0 hB (-1) hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1
  rw [neg_neg] at h
  rw [n20_R, n20_R, ← sub_div, h, n20_flat]
  ring

/-! ### Lemma P51 of v83 -/

/-- `(a; q)∞ ≠ 0` for `|a| < 1`. -/
theorem n20c_Pinf_ne_zero {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) : qPochhammerInf a q ≠ 0 :=
  qPochhammerInf_ne_zero a hq fun i h ↦ by
    have hlt : ‖a * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt ha
    rw [h, norm_one] at hlt
    exact lt_irrefl _ hlt

/-- **Lemma P51** (v83, classical). (i) For `z₀, z₁, xz₀, xz₁ ∉ q^ℤ`:
`m(x, q, z₁) − m(x, q, z₀) = z₀·J³·j(z₁/z₀)·j(xz₀z₁)/(j(z₀)·j(z₁)·j(xz₀)·j(xz₁))`
(`j = j(·; q)`, `J = (q; q)∞`). (ii) Hence, for directions `μ ≠ μ′` (mod `Q^ℤ`) and `ν ≠ ν′`
(mod `B^ℤ`):
`f_μ(z) − f_μ′(z) = e_Q(z)·n_Q(z)`,
`e_Q(z) = μ′·J_Q³·j(μ/μ′)·j(−μμ′z)·j(−z)/(2(−Q; Q)∞·j(−μz)·j(−μ′z)·j(μ)·j(μ′))` (`j = j(·; Q)`),
`g_ν(w) − g_ν′(w) = e_P(w)·n_P(w)`,
`e_P(w) = ν′·J_B³·j(νν′·(−w))·j(ν/ν′)·j(−w)/(Π·j(−νw)·j(−ν′w)·j(ν)·j(ν′))` (`j = j(·; B)`),
where `n_Q(z) = ρ(1/z)/j(−z; Q)`, `ρ(y) = Σ_j Q^{j²}yʲ/(Q; Q)_j`, `n_P(w) = ρ_R(1/w)/j(−w; B)`,
`ρ_R(y) = Σ_j RʲB^{j²}yʲ/(B; B)_j`, `B = R²`, `Π = (−R; B)∞`.

Scope: over `ℂ`, `0 < |q| < 1` (`Q`, `R` likewise, as free variables: no `x` with `Im x < 0`).
(i): `m` is `n14_m` (`appellLerch`), `j` is `jTheta`; additionally `x, z₀, z₁ ≠ 0`. (ii): `f_μ`
is the `q`-Borel sum `n20_g Q 1 μ` of the member `(Q, 1)` and `g_ν` is `n20_g (R²) R ν`
(Theorem 78 of v81); the directions are nonzero and not in `Q^ℤ` (`B^ℤ`); pointwise for `z ≠ 0`
off the poles of both sums (`j(−μz), j(−μ′z) ≠ 0`) and off the lattice (`j(−z) ≠ 0`, where
`e·n` is `0·∞` in the text and `0/0` in Lean); `μ ≠ μ′` modulo `Q^ℤ` is not assumed (both sides
vanish otherwise). `ρ`, `ρ_R` are written out as `tsum`s. The last sentence of the lemma (the
periods, poles and zeros of `e_Q`, `e_P`) is not included.
[formalises: v83 Lemma P51 (the identities i and ii)] -/
theorem n20_lemmaP51 :
    (∀ q x z₀ z₁ : ℂ, q ≠ 0 → ‖q‖ < 1 → x ≠ 0 → z₀ ≠ 0 → z₁ ≠ 0 →
      (∀ k : ℤ, z₀ ≠ q ^ k) → (∀ k : ℤ, z₁ ≠ q ^ k) → (∀ k : ℤ, x * z₀ ≠ q ^ k) →
      (∀ k : ℤ, x * z₁ ≠ q ^ k) →
      n14_m x q z₁ - n14_m x q z₀ =
        z₀ * qPochhammerInf q q ^ 3 * jTheta q (z₁ / z₀) * jTheta q (x * z₀ * z₁) /
          (jTheta q z₀ * jTheta q z₁ * jTheta q (x * z₀) * jTheta q (x * z₁))) ∧
    (∀ Q μ μ' z : ℂ, Q ≠ 0 → ‖Q‖ < 1 → μ ≠ 0 → (∀ k : ℤ, μ ≠ Q ^ k) → μ' ≠ 0 →
      (∀ k : ℤ, μ' ≠ Q ^ k) → z ≠ 0 → jTheta Q (-(μ * z)) ≠ 0 → jTheta Q (-(μ' * z)) ≠ 0 →
      jTheta Q (-z) ≠ 0 →
      n20_g Q 1 μ z - n20_g Q 1 μ' z =
        μ' * qPochhammerInf Q Q ^ 3 * jTheta Q (μ / μ') * jTheta Q (-(μ * μ' * z)) *
            jTheta Q (-z) /
          (2 * qPochhammerInf (-Q) Q * jTheta Q (-(μ * z)) * jTheta Q (-(μ' * z)) *
            jTheta Q μ * jTheta Q μ') *
          ((∑' j : ℕ, Q ^ (j ^ 2) * (1 / z) ^ j / qPochhammer Q Q j) / jTheta Q (-z))) ∧
    (∀ R ν ν' w : ℂ, R ≠ 0 → ‖R‖ < 1 → ν ≠ 0 → (∀ k : ℤ, ν ≠ (R ^ 2) ^ k) → ν' ≠ 0 →
      (∀ k : ℤ, ν' ≠ (R ^ 2) ^ k) → w ≠ 0 → jTheta (R ^ 2) (-(ν * w)) ≠ 0 →
      jTheta (R ^ 2) (-(ν' * w)) ≠ 0 → jTheta (R ^ 2) (-w) ≠ 0 →
      n20_g (R ^ 2) R ν w - n20_g (R ^ 2) R ν' w =
        ν' * qPochhammerInf (R ^ 2) (R ^ 2) ^ 3 * jTheta (R ^ 2) (ν * ν' * (-w)) *
            jTheta (R ^ 2) (ν / ν') * jTheta (R ^ 2) (-w) /
          (qPochhammerInf (-R) (R ^ 2) * jTheta (R ^ 2) (-(ν * w)) *
            jTheta (R ^ 2) (-(ν' * w)) * jTheta (R ^ 2) ν * jTheta (R ^ 2) ν') *
          ((∑' j : ℕ, R ^ j * (R ^ 2) ^ (j ^ 2) * (1 / w) ^ j / qPochhammer (R ^ 2) (R ^ 2) j) /
            jTheta (R ^ 2) (-w))) := by
  refine ⟨fun q x z₀ z₁ hq0 hq hx h0 h1 hz0 hz1 hxz0 hxz1 ↦
    appellLerch_sub hq0 hq hx h0 h1 hz0 hz1 hxz0 hxz1, ?_, ?_⟩
  · intro Q μ μ' z hQ0 hQ hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1
    have hP : qPochhammerInf (-Q) Q ≠ 0 := n20c_Pinf_ne_zero hQ (by rwa [norm_neg])
    have e1 : qPochhammerInf (-1) Q = 2 * qPochhammerInf (-Q) Q := by
      rw [qPochhammerInf_eq_one_sub_mul (-1) hQ]; ring_nf
    have e2 : n20_rho Q (-1 / z) = ∑' j : ℕ, Q ^ (j ^ 2) * (1 / z) ^ j / qPochhammer Q Q j := by
      refine tsum_congr fun j ↦ ?_
      have hs : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [neg_div, neg_pow (1 / z)]
      linear_combination (Q ^ (j ^ 2) * (1 / z) ^ j / qPochhammer Q Q j) * hs
    have hj3 := jTheta_ne_zero hQ0 hQ hμ0 hμ
    have hj4 := jTheta_ne_zero hQ0 hQ hμ'0 hμ'
    rw [n20c_g_eq, n20c_g_eq, ← sub_div, n20c_K_sub hQ0 hQ 1 hμ0 hμ hμ'0 hμ' hz hθ hθ', e1, e2]
    generalize (∑' j : ℕ, Q ^ (j ^ 2) * (1 / z) ^ j / qPochhammer Q Q j) = ρ
    generalize jTheta Q (-z) = jz at hz1 ⊢
    generalize jTheta Q (-(μ * z)) = j1 at hθ ⊢
    generalize jTheta Q (-(μ' * z)) = j2 at hθ' ⊢
    generalize jTheta Q μ = j3 at hj3 ⊢
    generalize jTheta Q μ' = j4 at hj4 ⊢
    generalize qPochhammerInf (-Q) Q = P at hP ⊢
    field_simp
  · intro R ν ν' w hR0 hR hν0 hν hν'0 hν' hw hθ hθ' hw1
    have hB0 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
    have hB : ‖R ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hR two_ne_zero
    have hP : qPochhammerInf (-R) (R ^ 2) ≠ 0 := n20c_Pinf_ne_zero hB (by rwa [norm_neg])
    have e2 : n20_rho (R ^ 2) (-R / w) =
        ∑' j : ℕ, R ^ j * (R ^ 2) ^ (j ^ 2) * (1 / w) ^ j / qPochhammer (R ^ 2) (R ^ 2) j := by
      refine tsum_congr fun j ↦ ?_
      have hs : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [show -R / w = -(R * (1 / w)) by ring, neg_pow (R * (1 / w)), mul_pow]
      linear_combination (R ^ j * (R ^ 2) ^ (j ^ 2) * (1 / w) ^ j /
        qPochhammer (R ^ 2) (R ^ 2) j) * hs
    have hj3 := jTheta_ne_zero hB0 hB hν0 hν
    have hj4 := jTheta_ne_zero hB0 hB hν'0 hν'
    rw [n20c_g_eq, n20c_g_eq, ← sub_div, n20c_K_sub hB0 hB R hν0 hν hν'0 hν' hw hθ hθ', e2,
      show ν * ν' * -w = -(ν * ν' * w) by ring]
    generalize (∑' j : ℕ, R ^ j * (R ^ 2) ^ (j ^ 2) * (1 / w) ^ j /
      qPochhammer (R ^ 2) (R ^ 2) j) = ρ
    generalize jTheta (R ^ 2) (-w) = jz at hw1 ⊢
    generalize jTheta (R ^ 2) (-(ν * w)) = j1 at hθ ⊢
    generalize jTheta (R ^ 2) (-(ν' * w)) = j2 at hθ' ⊢
    generalize jTheta (R ^ 2) ν = j3 at hj3 ⊢
    generalize jTheta (R ^ 2) ν' = j4 at hj4 ⊢
    generalize qPochhammerInf (-R) (R ^ 2) = P at hP ⊢
    field_simp

end MockTheta.N20
