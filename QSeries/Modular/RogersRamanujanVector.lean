module

public import QSeries.Modular.RogersRamanujanCusp
public import QSeries.Modular.OddCuspDescent
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan vector and the vectors `θ·(g, h)` of weight `½`

* `rrS`, `rrT`: the unitary matrices `𝒮 = (2/√5)(cos(π/10), cos(3π/10); cos(3π/10), −cos(π/10))`
  and `Δ = diag(e(11/60), e(−1/60))`.
* `rrVec x = (h(x), −g(x))` satisfies `rrVec(x + 1) = Δ rrVec(x)` and
  `rrVec(x) = −𝒮 rrVec(−1/x)`: `oddCuspData_rrVec` (weight exponent `0`).
* `rr_cusp_shape`: if `rrVec(x) = λ M rrVec(−(cx + d)/(mx − h))` with `|λ| = 1` for all `x`,
  `5 ∣ m`, `md + hc = 1`, then `M₁₁ = 0` for `h ≡ ±2 (mod 5)` and `M₀₁ = 0` for
  `h ≡ ±1 (mod 5)`: the recessive Rogers–Ramanujan function at the cusp `h/m`
  (`norm_rrG_cusp_le`, `norm_rrH_cusp_le`) cannot contain the dominant one at `i∞`.
* `th4 x = θ₄(q) = Σ (−1)ⁿ q^{n²}`, `th2 x = 2q^{1/4}ψ(q²)` (`th4_eq`, `th2_eq`, with
  `ramPsi Q = (Q²; Q²)_∞/(Q; Q²)_∞`), and `th4(x) = (−2ix)^{−1/2} th2(−1/(4x))`,
  `th2(x) = (−2ix)^{−1/2} th4(−1/(4x))` (`th4_S`, `th2_S`).
* `trB x = (2θ₂(x)g(4x) − θ₄(x)h(x), θ₄(x)g(x) + 2θ₂(x)h(4x))`,
  `trD y = (2θ₄(y/4)g(y/4) + θ₂(y/4)h(y), 2θ₄(y/4)h(y/4) − θ₂(y/4)g(y))` and
  `trB(x) = (−2ix)^{−1/2} 𝒮 trD(−1/x)` (`trB_S`).
-/

@[expose] public section

open Complex Matrix RogersRamanujan QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

/-! ### The matrices -/

/-- `(2/√5) cos(π/10)`. -/
def rrCosA : ℝ := 2 / √5 * Real.cos (π / 10)

/-- `(2/√5) cos(3π/10)`. -/
def rrCosB : ℝ := 2 / √5 * Real.cos (3 * π / 10)

lemma rrCos_sq : rrCosA ^ 2 + rrCosB ^ 2 = 1 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have c1 : Real.cos (π / 10) ^ 2 = 1 / 2 + Real.cos (π / 5) / 2 := by
    rw [Real.cos_sq]; congr 3; ring
  have c3 : Real.cos (3 * π / 10) ^ 2 = 1 / 2 - (2 * Real.cos (π / 5) ^ 2 - 1) / 2 := by
    rw [Real.cos_sq, show 2 * (3 * π / 10) = π - 2 * (π / 5) by ring, Real.cos_pi_sub,
      Real.cos_two_mul]
    ring
  rw [rrCosA, rrCosB, mul_pow, mul_pow, div_pow, h5, c1, c3, Real.cos_pi_div_five]
  linear_combination (-1 / 20 : ℝ) * h5

lemma rrCos_sq_complex : (rrCosA : ℂ) ^ 2 + (rrCosB : ℂ) ^ 2 = 1 := by
  exact_mod_cast rrCos_sq

lemma rrG_S_cos {x : ℂ} (hx : 0 < x.im) :
    rrG (-1 / x) = rrCosA * rrG x + rrCosB * rrH x := by
  rw [rrG_S hx, rrCosA, rrCosB]; push_cast; ring

lemma rrH_S_cos {x : ℂ} (hx : 0 < x.im) :
    rrH (-1 / x) = rrCosB * rrG x - rrCosA * rrH x := by
  rw [rrH_S hx, rrCosA, rrCosB]; push_cast; ring

/-- `𝒮 = (2/√5)(cos(π/10), cos(3π/10); cos(3π/10), −cos(π/10))`. -/
def rrSMat : Matrix (Fin 2) (Fin 2) ℂ := !![(rrCosA : ℂ), rrCosB; rrCosB, -rrCosA]

/-- `Δ = diag(e(11/60), e(−1/60))`. -/
def rrTMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cexp (2 * π * I * 11 / 60), 0; 0, cexp (-(2 * π * I / 60))]

lemma rrSMat_mem : rrSMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h := rrCos_sq_complex
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp only [rrSMat, Fin.zero_eta, Fin.isValue, star_apply, RCLike.star_def, one_apply_eq,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      Complex.conj_ofReal]
    linear_combination h
  · simp only [rrSMat, Fin.zero_eta, Fin.mk_one, Fin.isValue, star_apply, RCLike.star_def,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, map_neg,
      Complex.conj_ofReal, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
    ring
  · simp only [rrSMat, Fin.zero_eta, Fin.mk_one, Fin.isValue, star_apply, RCLike.star_def,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      Complex.conj_ofReal, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
    ring
  · simp only [rrSMat, Fin.mk_one, Fin.isValue, star_apply, RCLike.star_def, one_apply_eq,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, map_neg,
      Complex.conj_ofReal]
    linear_combination h

lemma rrTMat_mem : rrTMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h1 : ‖cexp (2 * π * I * 11 / 60)‖ = 1 := by
    rw [show 2 * π * I * 11 / 60 = π * I * ((11 / 30 : ℝ) : ℂ) by push_cast; ring]
    exact norm_cexp_pi_I_real _
  have h2 : ‖cexp (-(2 * π * I / 60))‖ = 1 := by
    rw [show -(2 * π * I / 60) = π * I * ((-1 / 30 : ℝ) : ℂ) by push_cast; ring]
    exact norm_cexp_pi_I_real _
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [rrTMat, Matrix.star_apply, Complex.mul_conj', h1, h2]

/-- `𝒮` as a unitary matrix. -/
def rrS : unitaryGroup (Fin 2) ℂ := ⟨rrSMat, rrSMat_mem⟩

/-- `Δ` as a unitary matrix. -/
def rrT : unitaryGroup (Fin 2) ℂ := ⟨rrTMat, rrTMat_mem⟩

lemma rrS_mulVec (v : Fin 2 → ℂ) : (rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v =
    ![rrCosA * v 0 + rrCosB * v 1, rrCosB * v 0 - rrCosA * v 1] := by
  ext i
  fin_cases i
  · simp [rrS, rrSMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [rrS, rrSMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
      Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring

lemma rrT_mulVec (v : Fin 2 → ℂ) : (rrT : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v =
    ![cexp (2 * π * I * 11 / 60) * v 0, cexp (-(2 * π * I / 60)) * v 1] := by
  ext i
  fin_cases i <;> simp [rrT, rrTMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### The Rogers–Ramanujan vector -/

/-- `(h(x), −g(x))`. -/
def rrVec (x : ℂ) : Fin 2 → ℂ := ![rrH x, -rrG x]

lemma rrVec_add_one (x : ℂ) :
    rrVec (x + 1) = (rrT : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rrVec x := by
  rw [rrT_mulVec]
  ext i
  fin_cases i <;> simp [rrVec, rrG_add_one, rrH_add_one]

/-- The Rogers–Ramanujan vector obeys the laws of `OddCuspData` with weight exponent `0`. -/
theorem oddCuspData_rrVec : OddCuspData rrS rrT (rrT * rrT) 0 rrVec rrVec where
  T := fun x _ ↦ ⟨1, norm_one, by rw [one_smul, rrVec_add_one]⟩
  P := fun y _ ↦ ⟨1, norm_one, by
    rw [one_smul, unitary_mul_mulVec, ← rrVec_add_one, ← rrVec_add_one]
    congr 1; ring⟩
  S := fun x hx ↦ ⟨-1, by simp, by
    have hx' := im_neg_inv_pos hx
    have hx0 := ne_zero_of_im_pos hx
    have h1 := rrG_S_cos hx'
    have h2 := rrH_S_cos hx'
    rw [show -1 / (-1 / x) = x by field_simp] at h1 h2
    rw [rrS_mulVec]
    ext i
    fin_cases i
    · simp only [rrVec, Fin.zero_eta, Fin.isValue, cons_val_zero, cons_val_one, Pi.smul_apply,
        smul_eq_mul]
      rw [h2]; ring
    · simp only [rrVec, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one, Pi.smul_apply,
        smul_eq_mul]
      rw [h1]; ring⟩

/-! ### The shape of the matrix at a cusp with `5 ∣ m` -/

lemma eq_zero_of_mul_exp_le {u : ℂ} {L κ K ε₀ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ‖u‖ * (L * Real.exp (κ / ε)) ≤ K) : u = 0 := by
  by_contra hu
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K / (‖u‖ * L) := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ε₀ (κ / (|B| + 1)) := ⟨_, rfl⟩
  have hB1 : 0 < |B| + 1 := by positivity
  have hε : 0 < ε := by rw [hεdef]; exact lt_min hε₀ (by positivity)
  have h1 := h ε hε (by rw [hεdef]; exact min_le_left _ _)
  have h2 : |B| + 1 ≤ κ / ε := by
    rw [le_div_iff₀ hε]
    calc (|B| + 1) * ε ≤ (|B| + 1) * (κ / (|B| + 1)) := by
          gcongr; rw [hεdef]; exact min_le_right _ _
      _ = κ := by field_simp
  have h3 : κ / ε + 1 ≤ Real.exp (κ / ε) := Real.add_one_le_exp _
  have h4 : B < Real.exp (κ / ε) := by linarith [le_abs_self B]
  have h5 : K < Real.exp (κ / ε) * (‖u‖ * L) := by
    rw [hB] at h4; exact (div_lt_iff₀ (by positivity)).1 h4
  rw [show ‖u‖ * (L * Real.exp (κ / ε)) = Real.exp (κ / ε) * (‖u‖ * L) by ring] at h1
  linarith

/-- The point `−(cx + d)/(mx − h)` for `x = h/m + iε`, `md + hc = 1`: it is
`−c/m + i/(m²ε)`. -/
lemma cusp_image {m h c d : ℤ} (hm : 0 < m) (hdet : m * d + h * c = 1) {ε : ℝ} (hε : 0 < ε) :
    (m : ℂ) * ((h : ℂ) / m + ε * I) - h = m * ε * I ∧
    -((c : ℂ) * ((h : ℂ) / m + ε * I) + d) / (m * ((h : ℂ) / m + ε * I) - h) =
      ((-c / m : ℝ) : ℂ) + ((1 / (m ^ 2 * ε) : ℝ) : ℂ) * I := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hdetc : (m : ℂ) * d + h * c = 1 := by exact_mod_cast hdet
  have h1 : (m : ℂ) * ((h : ℂ) / m + ε * I) - h = m * ε * I := by field_simp; ring
  refine ⟨h1, ?_⟩
  rw [h1, div_eq_iff (mul_ne_zero (mul_ne_zero hmc hεc) I_ne_zero)]
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * hdetc - I_sq

/-- **The shape of the matrix at a cusp `h/m` with `5 ∣ m`**: if
`rrVec(x) = λ·M rrVec(−(cx + d)/(mx − h))`, `|λ| = 1`, for all `x`, then `M₁₁ = 0` when
`h ≡ ±2 (mod 5)` and `M₀₁ = 0` when `h ≡ ±1 (mod 5)`. -/
theorem rr_cusp_shape (M : Matrix (Fin 2) (Fin 2) ℂ) {m h c d : ℤ} (hm : 0 < m) (h5 : 5 ∣ m)
    (hcop : IsCoprime h m) (hdet : m * d + h * c = 1)
    (hM : ∀ x : ℂ, 0 < x.im → ∃ lam : ℂ, ‖lam‖ = 1 ∧
      rrVec x = lam • (M *ᵥ rrVec (-((c : ℂ) * x + d) / (m * x - h)))) :
    (h % 5 = 2 ∨ h % 5 = 3 → M 1 1 = 0) ∧ (h % 5 = 1 ∨ h % 5 = 4 → M 0 1 = 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨L, hL0, hL⟩ := exists_norm_rrG_ge
  have hκ : (0 : ℝ) < π / (30 * m ^ 2) := by positivity
  have hε₀ : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  -- the two components of the law at `x = h/m + iε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (m : ℝ) ^ 2 → ∃ (Y lam : ℂ), ‖lam‖ = 1 ∧
      L * Real.exp (π / (30 * m ^ 2) / ε) ≤ ‖rrG Y‖ ∧ ‖rrH Y‖ ≤ Real.exp 8 ∧
      rrH ((h : ℂ) / m + ε * I) = lam * (M 0 0 * rrH Y - M 0 1 * rrG Y) ∧
      -rrG ((h : ℂ) / m + ε * I) = lam * (M 1 0 * rrH Y - M 1 1 * rrG Y) := by
    intro ε hε hε1
    obtain ⟨lam, hlam, hV⟩ := hM ((h : ℂ) / m + ε * I) (by rw [im_cusp]; exact hε)
    rw [(cusp_image hm hdet hε).2] at hV
    obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = ((-c / m : ℝ) : ℂ) + ((1 / (m ^ 2 * ε) : ℝ) : ℂ) * I :=
      ⟨_, rfl⟩
    rw [← hY] at hV
    have hYim : Y.im = 1 / (m ^ 2 * ε) := by
      rw [hY, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    have hY1 : 1 ≤ Y.im := by
      rw [hYim, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hε1
      linarith
    refine ⟨Y, lam, hlam, ?_, norm_rrH_le hY1, ?_, ?_⟩
    · have := hL Y hY1
      rwa [hYim, show π * (1 / ((m : ℝ) ^ 2 * ε)) / 30 = π / (30 * m ^ 2) / ε by
        field_simp] at this
    · have := congrFun hV 0
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using this
    · have := congrFun hV 1
      simpa [rrVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using this
  constructor
  · intro hh
    refine eq_zero_of_mul_exp_le (K := Real.exp 8 + ‖M 1 0‖ * Real.exp 8) hL0 hκ hε₀
      fun ε hε hε1 ↦ ?_
    obtain ⟨Y, lam, hlam, hG, hH, -, h1⟩ := key ε hε hε1
    have hb := norm_rrG_cusp_le hm h5 hcop hh hε hε1
    have e : M 1 1 * rrG Y = lam⁻¹ * rrG ((h : ℂ) / m + ε * I) + M 1 0 * rrH Y := by
      have hl0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam; exact zero_ne_one hlam
      field_simp
      linear_combination h1
    calc ‖M 1 1‖ * (L * Real.exp (π / (30 * m ^ 2) / ε)) ≤ ‖M 1 1‖ * ‖rrG Y‖ := by gcongr
      _ = ‖lam⁻¹ * rrG ((h : ℂ) / m + ε * I) + M 1 0 * rrH Y‖ := by rw [← norm_mul, e]
      _ ≤ ‖lam⁻¹ * rrG ((h : ℂ) / m + ε * I)‖ + ‖M 1 0 * rrH Y‖ := norm_add_le _ _
      _ ≤ Real.exp 8 + ‖M 1 0‖ * Real.exp 8 := by
          rw [norm_mul, norm_inv, hlam, inv_one, one_mul, norm_mul]
          gcongr
  · intro hh
    refine eq_zero_of_mul_exp_le (K := Real.exp 8 + ‖M 0 0‖ * Real.exp 8) hL0 hκ hε₀
      fun ε hε hε1 ↦ ?_
    obtain ⟨Y, lam, hlam, hG, hH, h0, -⟩ := key ε hε hε1
    have hb := norm_rrH_cusp_le hm h5 hcop hh hε hε1
    have e : M 0 1 * rrG Y = -(lam⁻¹ * rrH ((h : ℂ) / m + ε * I)) + M 0 0 * rrH Y := by
      have hl0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam; exact zero_ne_one hlam
      field_simp
      linear_combination h0
    calc ‖M 0 1‖ * (L * Real.exp (π / (30 * m ^ 2) / ε)) ≤ ‖M 0 1‖ * ‖rrG Y‖ := by gcongr
      _ = ‖-(lam⁻¹ * rrH ((h : ℂ) / m + ε * I)) + M 0 0 * rrH Y‖ := by rw [← norm_mul, e]
      _ ≤ ‖-(lam⁻¹ * rrH ((h : ℂ) / m + ε * I))‖ + ‖M 0 0 * rrH Y‖ := norm_add_le _ _
      _ ≤ Real.exp 8 + ‖M 0 0‖ * Real.exp 8 := by
          rw [norm_neg, norm_mul, norm_inv, hlam, inv_one, one_mul, norm_mul]
          gcongr

/-! ### The theta functions `θ₄`, `θ₂` -/

/-- `θ₄(q) = Σ_n (−1)ⁿ q^{n²}`, `q = e(x)`. -/
def th4 (x : ℂ) : ℂ := jacobiTheta₂ (1 / 2) (2 * x)

/-- `θ₂(q) = Σ_n q^{(n+1/2)²}`, `q = e(x)`. -/
def th2 (x : ℂ) : ℂ := cexp (π * I * x / 2) * jacobiTheta₂ x (2 * x)

lemma th4_S {x : ℂ} (hx : 0 < x.im) :
    th4 x = 1 / (-I * (2 * x)) ^ (1 / 2 : ℂ) * th2 (-1 / (4 * x)) := by
  have hx0 := ne_zero_of_im_pos hx
  rw [th4, th2, jacobiTheta₂_functional_equation, mul_assoc]
  congr 1
  rw [show (1 / 2 : ℂ) / (2 * x) = -(-1 / (4 * x)) by field_simp; ring, jacobiTheta₂_neg_left,
    show -1 / (2 * x) = 2 * (-1 / (4 * x)) by field_simp; ring]
  congr 2
  field_simp
  ring

lemma th2_S {x : ℂ} (hx : 0 < x.im) :
    th2 x = 1 / (-I * (2 * x)) ^ (1 / 2 : ℂ) * th4 (-1 / (4 * x)) := by
  have hx0 := ne_zero_of_im_pos hx
  rw [th4, th2, jacobiTheta₂_functional_equation,
    show x / (2 * x) = 1 / 2 by field_simp,
    show -1 / (2 * x) = 2 * (-1 / (4 * x)) by field_simp; ring]
  have e : cexp (π * I * x / 2) * cexp (-π * I * x ^ 2 / (2 * x)) = 1 := by
    rw [← Complex.exp_add, show π * I * x / 2 + -π * I * x ^ 2 / (2 * x) = 0 by
      field_simp; ring, Complex.exp_zero]
  linear_combination
    (1 / (-I * (2 * x)) ^ (1 / 2 : ℂ) * jacobiTheta₂ (1 / 2) (2 * (-1 / (4 * x)))) * e

/-- `|(−2ix)^{−1/2}|² · 2|x| = 1`. -/
lemma norm_weight_half {x : ℂ} (hx : 0 < x.im) :
    ‖1 / (-I * (2 * x)) ^ (1 / 2 : ℂ)‖ ^ 2 * (2 * ‖x‖) ^ 1 = 1 := by
  have hx0 := ne_zero_of_im_pos hx
  have h : ((-I * (2 * x)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (2 * x) := by
    rw [one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
    exact cpow_nat_inv_pow _ two_ne_zero
  have h' : ‖(-I * (2 * x)) ^ (1 / 2 : ℂ)‖ ^ 2 = 2 * ‖x‖ := by
    rw [← norm_pow, h]; simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [norm_div, norm_one, div_pow, one_pow, h', pow_one]
  field_simp

lemma th4_eq {x : ℂ} (hx : 0 < x.im) :
    th4 x = 1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * qOf x ^ ((n + 1) ^ 2) := by
  rw [theta4_nat_eq_tsum_int (norm_qOf_lt_one hx), th4, jacobiTheta₂]
  refine tsum_congr fun k ↦ ?_
  have hk : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hk' : ((k.natAbs ^ 2 : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, hk, Int.cast_pow]
  rw [theta4_neg_one_pow_natAbs, theta4_neg_one_zpow_eq_cexp, qOf_pow, hk', qOf,
    jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- Ramanujan's `ψ(Q) = Σ_{n ≥ 0} Q^{n(n+1)/2}` as a product: `(Q²; Q²)_∞/(Q; Q²)_∞`. -/
def ramPsi (Q : ℂ) : ℂ := qPochhammerInf (Q ^ 2) (Q ^ 2) / qPochhammerInf Q (Q ^ 2)

lemma ramPsi_eq {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ramPsi Q = qPochhammerInf Q Q * qPochhammerInf (-Q) Q ^ 2 := by
  have h1 := qPochhammerInf_mul_neg_sq Q hQ
  have h2 := qPochhammerInf_split_sq Q hQ
  rw [← pow_two] at h2
  have h3 := qPochhammerInf_self_ne_zero (norm_sq_lt_one hQ)
  have h4 : qPochhammerInf Q (Q ^ 2) * qPochhammerInf (-Q) Q = 1 := by
    apply mul_right_cancel₀ h3
    linear_combination h1 - qPochhammerInf (-Q) Q * h2
  have h5 : qPochhammerInf Q (Q ^ 2) ≠ 0 := left_ne_zero_of_mul_eq_one h4
  rw [ramPsi, div_eq_iff h5]
  linear_combination -h1 - qPochhammerInf Q Q * qPochhammerInf (-Q) Q * h4

lemma th2_eq {x : ℂ} (hx : 0 < x.im) :
    th2 x = 2 * cexp (π * I * x / 2) * ramPsi (qOf (2 * x)) := by
  have hx2 : 0 < (2 * x).im := by simpa using hx
  have hQ := norm_qOf_lt_one hx2
  have hQ0 := qOf_ne_zero (2 * x)
  have h := jacobiTheta₂_eq_jtp (-1 / 2) hx2
  have hm1 : qOf (-1 / 2) = -1 := by
    rw [qOf, show 2 * π * I * (-1 / 2 : ℂ) = -(π * I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  rw [show (-1 / 2 : ℂ) + 1 / 2 + 2 * x / 2 = x by ring, hm1, jtp,
    show qOf (2 * x) / (qOf (2 * x) * -1) = -1 by field_simp,
    qPochhammerInf_eq_one_sub_mul (-1 : ℂ) hQ,
    show qOf (2 * x) * -1 = -qOf (2 * x) by ring,
    show (-1 : ℂ) * qOf (2 * x) = -qOf (2 * x) by ring] at h
  rw [th2, h, ramPsi_eq hQ]
  ring

/-! ### The vectors `θ·(g, h)` -/

/-- `(2θ₂(x)g(4x) − θ₄(x)h(x), θ₄(x)g(x) + 2θ₂(x)h(4x))`. -/
def trB (x : ℂ) : Fin 2 → ℂ :=
  ![2 * th2 x * rrG (4 * x) - th4 x * rrH x, th4 x * rrG x + 2 * th2 x * rrH (4 * x)]

/-- `(2θ₄(y/4)g(y/4) + θ₂(y/4)h(y), 2θ₄(y/4)h(y/4) − θ₂(y/4)g(y))`. -/
def trD (y : ℂ) : Fin 2 → ℂ :=
  ![2 * th4 (y / 4) * rrG (y / 4) + th2 (y / 4) * rrH y,
    2 * th4 (y / 4) * rrH (y / 4) - th2 (y / 4) * rrG y]

/-- **The `S`-law** `trB(x) = (−2ix)^{−1/2} 𝒮 trD(−1/x)`. -/
theorem trB_S {x : ℂ} (hx : 0 < x.im) :
    trB x = (1 / (-I * (2 * x)) ^ (1 / 2 : ℂ)) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ trD (-1 / x)) := by
  have hx0 := ne_zero_of_im_pos hx
  have hy := im_neg_inv_pos hx
  have hx' : 0 < (-1 / x / 4).im := by
    have : (-1 / x / 4).im = (-1 / x).im / 4 := by simp
    rw [this]; positivity
  have e4 : -1 / (-1 / x / 4) = 4 * x := by field_simp
  have g4 := rrG_S_cos hx'
  have h4 := rrH_S_cos hx'
  rw [e4] at g4 h4
  have g1 := rrG_S_cos hy
  have h1 := rrH_S_cos hy
  rw [show -1 / (-1 / x) = x by field_simp] at g1 h1
  have t4 := th4_S hx
  have t2 := th2_S hx
  rw [show -1 / (4 * x) = -1 / x / 4 by field_simp] at t4 t2
  rw [rrS_mulVec]
  ext i
  fin_cases i
  · simp only [trB, trD, Fin.zero_eta, Fin.isValue, cons_val_zero, cons_val_one, Pi.smul_apply,
      smul_eq_mul]
    rw [g4, h1, t4, t2]; ring
  · simp only [trB, trD, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one, Pi.smul_apply,
      smul_eq_mul]
    rw [g1, h4, t4, t2]; ring

end QSeries.Modular
