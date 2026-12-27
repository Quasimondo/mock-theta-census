module

public import MockTheta.N77AK2TBound
public import QSeries.Analytic.MaassPeriodExpansion
import Mathlib.Tactic

/-!
# Cohen's Maass form `u` as a vector of Maass forms for the period-function library

Cohen's `u(x + iy) = √y Σ_n T(n) K₀(2π|n|y/24) e^{2πinx/24}` (Cohen 1988). On the imaginary axis
`u(iy) = √y·A(y)` and `u_x(iy)/i = (π/12)√y·B(y)` with `A(y) = Σ T(n)K₀(π|n|y/12)` and
`B(y) = Σ nT(n)K₀(π|n|y/12)` (`n77_ak2_A`, `n77_ak2_B`). Cohen's Fricke symmetry
`u(−1/(2τ)) = conj u(τ) = u(−τ̄)` gives on the imaginary axis `u(i/(2y)) = u(iy)` and
`u_x(i/(2y)) = 2y²u_x(iy)`; this is the hypothesis `n77_ak2_Cohen` (the form used below; the
symmetry on all of `ℍ` is not formalised, nor is it needed).

After `y ↦ y/√2` the vector `(v, ṽ)`, `v(z) = u(z/√2)`, `ṽ(z) = v(−z̄)`, has K-Bessel data
`n77_ak2_DD` (frequencies `±n/(24√2)`, coefficients `T(n)`; `|T(n)| ≤ 210|n|` from
`N77AK2TBound` gives `MaassCoeffs`) and the functional equation `MaassFE` with `W` the swap
(`n77_ak2_maassFE`). The library (`QSeries.Analytic.maass_period_function`) then gives the
period function `Φ` (`n77_ak2_period`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `T(n)` as a complex number. -/
def n77_ak2_T (n : ℤ) : ℂ := ((N75.n75_q_T n : ℚ) : ℂ)

lemma n77_ak2_norm_T (n : ℤ) : ‖n77_ak2_T n‖ = |(N75.n75_q_T n : ℝ)| := by
  rw [n77_ak2_T, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

lemma n77_ak2_T_zero : N75.n75_q_T 0 = 0 := by simp [N75.n75_q_T]

/-- `A(y) = Σ_n T(n) K₀(π|n|y/12)`, so `u(iy) = √y·A(y)`. -/
def n77_ak2_A (y : ℝ) : ℂ := ∑' n : ℤ, n77_ak2_T n * besselK 0 ((π * |(n : ℝ)| * y / 12 : ℝ) : ℂ)

/-- `B(y) = Σ_n n T(n) K₀(π|n|y/12)`, so `u_x(iy)/i = (π/12)√y·B(y)`. -/
def n77_ak2_B (y : ℝ) : ℂ :=
  ∑' n : ℤ, (n : ℂ) * n77_ak2_T n * besselK 0 ((π * |(n : ℝ)| * y / 12 : ℝ) : ℂ)

/-- `u(iy)`. -/
def n77_ak2_u (y : ℝ) : ℂ := (√y : ℂ) * n77_ak2_A y

/-- `u_x(iy)/i`. -/
def n77_ak2_ux (y : ℝ) : ℂ := (π / 12 * √y : ℝ) * n77_ak2_B y

/-- **Cohen's Fricke symmetry on the imaginary axis** (Cohen 1988, `u(−1/(2τ)) = conj u(τ)` at
`τ = iy` and its `x`-derivative): `u(i/(2y)) = u(iy)` and `u_x(i/(2y)) = 2y²u_x(iy)`. -/
def n77_ak2_Cohen : Prop :=
  ∀ y : ℝ, 0 < y → n77_ak2_u (1 / (2 * y)) = n77_ak2_u y ∧
    n77_ak2_ux (1 / (2 * y)) = 2 * y ^ 2 * n77_ak2_ux y

lemma n77_ak2_Cohen_AB (h : n77_ak2_Cohen) {y : ℝ} (hy : 0 < y) :
    n77_ak2_A (1 / (2 * y)) = (√2 * y : ℝ) * n77_ak2_A y ∧
      n77_ak2_B (1 / (2 * y)) = (2 * √2 * y ^ 3 : ℝ) * n77_ak2_B y := by
  obtain ⟨h1, h2⟩ := h y hy
  have hs : √(1 / (2 * y)) * √(2 * y) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]; field_simp; simp
  have hs2 : √(2 * y) = √2 * √y := Real.sqrt_mul (by norm_num) y
  have hy0 : (0 : ℝ) < √y := Real.sqrt_pos.2 hy
  constructor
  · have := congrArg (fun z ↦ ((√(2 * y) : ℝ) : ℂ) * z) h1
    simp only [n77_ak2_u] at this
    rw [← mul_assoc, ← ofReal_mul, mul_comm (√(2 * y)), hs, ofReal_one, one_mul] at this
    rw [this, hs2]; push_cast
    rw [show (√y : ℂ) = ((√y : ℝ) : ℂ) by rfl]
    have : ((√y : ℝ) : ℂ) * √y = y := by rw [← ofReal_mul, Real.mul_self_sqrt hy.le]
    linear_combination (√2 : ℂ) * n77_ak2_A y * this
  · have := congrArg (fun z ↦ ((√(2 * y) * (12 / π) : ℝ) : ℂ) * z) h2
    simp only [n77_ak2_ux] at this
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have e1 : ((√(2 * y) * (12 / π) : ℝ) : ℂ) * (((π / 12 * √(1 / (2 * y))) : ℝ) * n77_ak2_B
        (1 / (2 * y))) = n77_ak2_B (1 / (2 * y)) := by
      rw [← mul_assoc, ← ofReal_mul]
      rw [show √(2 * y) * (12 / π) * (π / 12 * √(1 / (2 * y))) =
        √(1 / (2 * y)) * √(2 * y) by field_simp, hs, ofReal_one, one_mul]
    rw [e1] at this
    rw [this, hs2]
    have : √y * √y = y := Real.mul_self_sqrt hy.le
    have e2 : √2 * √y * (12 / π) * (π / 12 * √y) = √2 * y := by
      rw [show √2 * √y * (12 / π) * (π / 12 * √y) = √2 * (√y * √y) by field_simp, this]
    calc ((√2 * √y * (12 / π) : ℝ) : ℂ) * (2 * y ^ 2 * (((π / 12 * √y) : ℝ) * n77_ak2_B y))
        = ((√2 * √y * (12 / π) * (π / 12 * √y) : ℝ) : ℂ) * (2 * y ^ 2) * n77_ak2_B y := by
          push_cast; ring
      _ = _ := by rw [e2]; push_cast; ring

/-! ### The K-Bessel data -/

lemma n77_ak2_lam_ge {n : ℤ} (hn : n ≠ 0) : 1 / (24 * √2) ≤ |(n : ℝ) / (24 * √2)| := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * √2)]
  gcongr
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn

/-- The data of `v(z) = u(z/√2)`: frequencies `n/(24√2)`, coefficients `T(n)`. -/
def n77_ak2_D : MaassCoeffs ℤ where
  lam n := (n : ℝ) / (24 * √2)
  c := n77_ak2_T
  δ := 1 / (24 * √2)
  M := 3
  hδ := by positivity
  hM := by norm_num
  hlam n hn := by
    refine n77_ak2_lam_ge fun h0 ↦ hn ?_
    rw [h0, n77_ak2_T, n77_ak2_T_zero]; simp
  hsum := by
    have h := (n77_ak2_LT_summable (s := 3) le_rfl).mul_left ((24 * √2) ^ 3)
    refine h.congr fun n ↦ ?_
    rw [n77_ak2_norm_T, Real.rpow_neg (abs_nonneg _),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 24 * √2), div_pow]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have : |(n : ℝ)| ≠ 0 := by simpa using hn
      field_simp

/-- The vector `(v, ṽ)`: `ṽ` has the reflected frequencies. -/
def n77_ak2_DD : Fin 2 → MaassCoeffs ℤ := ![n77_ak2_D, n77_ak2_D.reflect]

/-- The swap matrix. -/
def n77_ak2_W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma n77_ak2_W_sq : n77_ak2_W * n77_ak2_W = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n77_ak2_W, Matrix.mul_apply, Fin.sum_univ_two]

lemma n77_ak2_arg (n : ℤ) (y : ℝ) :
    (((2 * π * |(n : ℝ) / (24 * √2)| : ℝ) : ℂ) * (y : ℂ)) =
      ((π * |(n : ℝ)| * (y / √2) / 12 : ℝ) : ℂ) := by
  rw [← ofReal_mul]; congr 1
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * √2)]
  field_simp; ring

lemma n77_ak2_lam_abs (k : Fin 2) (j : ℤ) : |(n77_ak2_DD k).lam j| = |(j : ℝ) / (24 * √2)| := by
  fin_cases k <;> simp [n77_ak2_DD, MaassCoeffs.reflect, n77_ak2_D]

lemma n77_ak2_c (k : Fin 2) (j : ℤ) : (n77_ak2_DD k).c j = n77_ak2_T j := by
  fin_cases k <;> simp [n77_ak2_DD, MaassCoeffs.reflect, n77_ak2_D]

lemma n77_ak2_lam (k : Fin 2) (j : ℤ) :
    (n77_ak2_DD k).lam j = (if k = 0 then 1 else -1) * ((j : ℝ) / (24 * √2)) := by
  fin_cases k <;> simp [n77_ak2_DD, MaassCoeffs.reflect, n77_ak2_D]

lemma n77_ak2_phi0 (k : Fin 2) (y : ℝ) :
    maassPhi0 n77_ak2_DD 0 k (y : ℂ) = n77_ak2_A (y / √2) := by
  simp only [maassPhi0, MaassCoeffs.besselSum, n77_ak2_A]
  refine tsum_congr fun j ↦ ?_
  rw [n77_ak2_lam_abs, n77_ak2_arg, n77_ak2_c, one_mul]

lemma n77_ak2_phi1 (k : Fin 2) (y : ℝ) :
    maassPhi1 n77_ak2_DD 0 k (y : ℂ) =
      (if k = 0 then 1 else -1) * ((y / (24 * √2) : ℝ) * n77_ak2_B (y / √2)) := by
  simp only [maassPhi1, MaassCoeffs.besselSum, n77_ak2_B]
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [n77_ak2_lam_abs, n77_ak2_arg, n77_ak2_c, n77_ak2_lam]
  split_ifs <;> push_cast <;> ring

/-- **Cohen's symmetry gives the functional equations** `φ₀(1/y) = yWφ₀(y)`,
`φ₁(1/y) = −yWφ₁(y)` of the rescaled vector, `W` the swap. -/
theorem n77_ak2_maassFE (h : n77_ak2_Cohen) : MaassFE n77_ak2_DD (1 / 2) n77_ak2_W := by
  have key : ∀ y : ℝ, 0 < y → n77_ak2_A (y⁻¹ / √2) = y * n77_ak2_A (y / √2) ∧
      n77_ak2_B (y⁻¹ / √2) = y ^ 3 * n77_ak2_B (y / √2) := by
    intro y hy
    have hY : 0 < y / √2 := by positivity
    obtain ⟨h1, h2⟩ := n77_ak2_Cohen_AB h hY
    have e : 1 / (2 * (y / √2)) = y⁻¹ / √2 := by
      have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp; linarith
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [e] at h1 h2
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · congr 1; push_cast; field_simp
    · congr 1; rw [show (2 * √2 * (y / √2) ^ 3 : ℝ) = y ^ 3 / (√2 * √2) * 2 by
        field_simp, hs]; push_cast; ring
  have h0 : (1 / 2 : ℂ) - 1 / 2 = 0 := by ring
  refine ⟨fun k y hy ↦ ?_, fun k y hy ↦ ?_⟩
  · rw [h0, show ((y : ℂ))⁻¹ = ((y⁻¹ : ℝ) : ℂ) by push_cast; rfl, n77_ak2_phi0, (key y hy).1]
    fin_cases k <;> simp [n77_ak2_W, Fin.sum_univ_two, n77_ak2_phi0]
  · rw [h0, show ((y : ℂ))⁻¹ = ((y⁻¹ : ℝ) : ℂ) by push_cast; rfl, n77_ak2_phi1, (key y hy).2]
    have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    fin_cases k <;> simp [n77_ak2_W, Fin.sum_univ_two, n77_ak2_phi1] <;> field_simp

/-! ### The period function and the Fricke law -/

/-- Cohen's `f`: `f(z) = Σ_{n>0} T(n)e^{πinz/12}` on `ℍ` (`= e^{πiz/12}σ(e^{2πiz})`) and
`f(z) = −Σ_{n<0} T(n)e^{πinz/12}` on `ℍ₋` (`= −e^{πiz/12}σ*(e^{−2πiz})`). -/
def n77_ak2_f (z : ℂ) : ℂ :=
  if 0 < z.im then ∑' n : ℤ, if 0 < n then n77_ak2_T n * cexp (π * I * n * z / 12) else 0
  else -∑' n : ℤ, if n < 0 then n77_ak2_T n * cexp (π * I * n * z / 12) else 0

/-- The period function `Φ = (Φ₀, Φ₁)` of the rescaled vector (Lewis–Zagier). -/
def n77_ak2_Phi (h : n77_ak2_Cohen) : Fin 2 → ℂ → ℂ :=
  (maass_period_function n77_ak2_DD (1 / 2) n77_ak2_W (by norm_num) n77_ak2_W_sq
    (n77_ak2_maassFE h)).choose

lemma n77_ak2_Phi_spec (h : n77_ak2_Cohen) :
    (∀ k, DifferentiableOn ℂ (n77_ak2_Phi h k) slitPlane) ∧
      (∀ k z, 0 < z.im → n77_ak2_Phi h k z = maassFPlus n77_ak2_DD (1 / 2) k z -
        z ^ (-(2 * (1 / 2 : ℂ))) * ∑ j, n77_ak2_W k j * maassFPlus n77_ak2_DD (1 / 2) j (-1 / z)) ∧
      (∀ k z, z.im < 0 → n77_ak2_Phi h k z = maassFMinus n77_ak2_DD (1 / 2) k z -
        z ^ (-(2 * (1 / 2 : ℂ))) * ∑ j, n77_ak2_W k j * maassFMinus n77_ak2_DD (1 / 2) j (-1 / z)) ∧
      ∀ C : ℝ, 0 < C → C < 2 * (1 / 2 : ℂ).re →
        ∃ K : ℝ, ∀ k z, 0 ≤ z.re → z ≠ 0 → ‖n77_ak2_Phi h k z‖ ≤ K * ‖z‖ ^ (-C) :=
  (maass_period_function n77_ak2_DD (1 / 2) n77_ak2_W (by norm_num) n77_ak2_W_sq
    (n77_ak2_maassFE h)).choose_spec

lemma n77_ak2_exp_arg (n : ℤ) (w : ℂ) :
    2 * π * I * (((n : ℝ) / (24 * √2) : ℝ) : ℂ) * w = π * I * n * (w / √2) / 12 := by
  have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  push_cast; field_simp; ring

lemma n77_ak2_FPlus0 (w : ℂ) :
    maassFPlus n77_ak2_DD (1 / 2) 0 w =
      ∑' n : ℤ, if 0 < n then n77_ak2_T n * cexp (π * I * n * (w / √2) / 12) else 0 := by
  simp only [maassFPlus, maassFPlusTerm]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ak2_lam, n77_ak2_c]
  simp only [Fin.isValue, if_true, one_mul]
  have hpos : (0 < (n : ℝ) / (24 * √2)) ↔ 0 < n := by
    rw [div_pos_iff_of_pos_right (by positivity)]; exact Int.cast_pos
  by_cases hn : 0 < n
  · rw [if_pos (hpos.2 hn), if_pos hn, n77_ak2_exp_arg]; simp
  · rw [if_neg (fun h ↦ hn (hpos.1 h)), if_neg hn]

lemma n77_ak2_FPlus1 (w : ℂ) :
    maassFPlus n77_ak2_DD (1 / 2) 1 w =
      ∑' n : ℤ, if n < 0 then n77_ak2_T n * cexp (π * I * n * (-w / √2) / 12) else 0 := by
  simp only [maassFPlus, maassFPlusTerm]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ak2_lam, n77_ak2_c]
  simp only [Fin.isValue, one_ne_zero, if_false, neg_one_mul]
  have hpos : (0 < -((n : ℝ) / (24 * √2))) ↔ n < 0 := by
    rw [neg_pos, div_neg_iff]; constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_lt.2 (by positivity))
      · exact_mod_cast h
    · intro h; right; exact ⟨by exact_mod_cast h, by positivity⟩
  by_cases hn : n < 0
  · rw [if_pos (hpos.2 hn), if_pos hn, show -w / (√2 : ℂ) = (-w) / √2 by ring]
    rw [show (2 : ℂ) * π * I * ((-((n : ℝ) / (24 * √2)) : ℝ) : ℂ) * w =
      2 * π * I * (((n : ℝ) / (24 * √2) : ℝ) : ℂ) * (-w) by push_cast; ring, n77_ak2_exp_arg]
    simp
  · rw [if_neg (fun h ↦ hn (hpos.1 h)), if_neg hn]

lemma n77_ak2_f_upper {z : ℂ} (hz : 0 < z.im) :
    n77_ak2_f z = maassFPlus n77_ak2_DD (1 / 2) 0 (√2 * z) := by
  have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [n77_ak2_FPlus0, n77_ak2_f, if_pos hz, mul_div_cancel_left₀ _ hs]

lemma n77_ak2_f_lower {z : ℂ} (hz : z.im < 0) :
    n77_ak2_f z = -maassFPlus n77_ak2_DD (1 / 2) 1 (-(√2 * z)) := by
  have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [n77_ak2_FPlus1, n77_ak2_f, if_neg (not_lt.2 hz.le), neg_neg, mul_div_cancel_left₀ _ hs]

lemma n77_ak2_refl1 (w : ℂ) : maassFPlus (fun k ↦ (n77_ak2_DD k).reflect) (1 / 2) 1 w =
    maassFPlus n77_ak2_DD (1 / 2) 0 w := by
  simp [maassFPlus, maassFPlusTerm, n77_ak2_DD, MaassCoeffs.reflect]

lemma n77_ak2_refl0 (w : ℂ) : maassFPlus (fun k ↦ (n77_ak2_DD k).reflect) (1 / 2) 0 w =
    maassFPlus n77_ak2_DD (1 / 2) 1 w := by
  simp [maassFPlus, maassFPlusTerm, n77_ak2_DD, MaassCoeffs.reflect]

/-- `H_{W₂}(z) = −√2z·Φ₁(√2z)`, holomorphic on `ℂ ∖ (−∞, 0]`. -/
def n77_ak2_HW (h : n77_ak2_Cohen) (z : ℂ) : ℂ := -(√2 * z) * n77_ak2_Phi h 1 (√2 * z)

lemma n77_ak2_HW_diff (h : n77_ak2_Cohen) : DifferentiableOn ℂ (n77_ak2_HW h) slitPlane := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hmap : MapsTo (fun z : ℂ ↦ (√2 : ℂ) * z) slitPlane slitPlane := by
    intro z hz
    rw [mem_slitPlane_iff] at hz ⊢
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    rcases hz with hz | hz
    · left; positivity
    · right; exact mul_ne_zero hs.ne' hz
  exact ((differentiableOn_const _).mul differentiableOn_id).neg.mul
    (((n77_ak2_Phi_spec h).1 1).comp ((differentiableOn_const _).mul differentiableOn_id) hmap)

/-- **The Fricke law** `f(−1/(2z)) + √2z·f(−z) = H_{W₂}(z)` off the real axis, with `H_{W₂}`
holomorphic on `ℂ ∖ (−∞, 0]` (in particular across `iℝ_{>0}` and on `ℝ_{>0}`).

Scope: `f` is the `q`-series of `T(n)` on `ℍ ∪ ℍ₋`; Cohen's symmetry enters only on the imaginary
axis (`n77_ak2_Cohen`, a hypothesis); `H_{W₂}` is `−√2z·Φ₁(√2z)` with the Lewis–Zagier period
function `Φ` of the rescaled vector, not the explicit Green's-form integral of the text, and
the Green's-form integral representation (1) is not formalised; here `Re z > 0` is not needed.
[formalises: v289 Lemma P410 (2 without the integral formula, given Cohen 1988 symmetry)] -/
theorem n77_ak2_P410_two (h : n77_ak2_Cohen) :
    DifferentiableOn ℂ (n77_ak2_HW h) slitPlane ∧ ∀ z : ℂ, z.im ≠ 0 →
      n77_ak2_f (-1 / (2 * z)) + (√2 * z) * n77_ak2_f (-z) = n77_ak2_HW h z := by
  refine ⟨n77_ak2_HW_diff h, fun z hz ↦ ?_⟩
  have hs : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hss : (√2 : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hcp : (√2 * z) ^ (-(2 * (1 / 2 : ℂ))) = (√2 * z)⁻¹ := by
    rw [show -(2 * (1 / 2 : ℂ)) = -1 by ring, cpow_neg_one]
  have e1 : -1 / (√2 * z) = √2 * (-1 / (2 * z)) := by field_simp; linear_combination hss
  have him : ∀ c : ℝ, 0 < c → ((c : ℂ) * z).im = c * z.im := fun c _ ↦ by simp
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hi2 : (-1 / (2 * z)).im = z.im / (2 * Complex.normSq z) := by
    simp [div_eq_mul_inv, Complex.inv_im]
    field_simp
  rcases hz.lt_or_gt with hneg | hpos
  · -- `z ∈ ℍ₋`
    have hw : (√2 * z).im < 0 := by rw [him _ hs0]; exact mul_neg_of_pos_of_neg hs0 hneg
    have hn2 : (-1 / (2 * z)).im < 0 := by
      rw [hi2]; exact div_neg_of_neg_of_pos hneg (mul_pos two_pos (Complex.normSq_pos.2 hz0))
    have hmz : 0 < (-z).im := by simp; linarith
    rw [n77_ak2_HW, ((n77_ak2_Phi_spec h).2.2.1 1 _ hw), hcp, n77_ak2_f_lower hn2,
      n77_ak2_f_upper hmz]
    simp only [n77_ak2_W, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
      zero_mul, one_mul]
    rw [maassFMinus_eq, maassFMinus_eq, n77_ak2_refl0, n77_ak2_refl1, e1,
      show (√2 : ℂ) * -z = -(√2 * z) by ring]
    generalize maassFPlus n77_ak2_DD (1 / 2) 1 (-(√2 * (-1 / (2 * z)))) = A
    generalize maassFPlus n77_ak2_DD (1 / 2) 0 (-(√2 * z)) = B
    field_simp; ring
  · -- `z ∈ ℍ`
    have hw : 0 < (√2 * z).im := by rw [him _ hs0]; positivity
    have hn2 : 0 < (-1 / (2 * z)).im := by
      rw [hi2]; exact div_pos hpos (mul_pos two_pos (Complex.normSq_pos.2 hz0))
    have hmz : (-z).im < 0 := by simp; linarith
    rw [n77_ak2_HW, ((n77_ak2_Phi_spec h).2.1 1 _ hw), hcp, n77_ak2_f_upper hn2,
      n77_ak2_f_lower hmz]
    simp only [n77_ak2_W, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
      zero_mul, one_mul]
    rw [e1, show -(√2 * -z) = √2 * z by ring]
    generalize maassFPlus n77_ak2_DD (1 / 2) 0 (√2 * (-1 / (2 * z))) = A
    generalize maassFPlus n77_ak2_DD (1 / 2) 1 (√2 * z) = B
    field_simp; ring

end MockTheta.N77
