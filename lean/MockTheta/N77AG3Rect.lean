module

public import MockTheta.N77AG3EM
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1), step 3: the rectangle and the vertical sides

`(−e^{iz}; Q)_∞ ≠ 0` on `|Re z| ≤ π/2`, `Im z ≥ −L` (Euler–Maclaurin form), so `F` is holomorphic
on the rectangle `[−π/2, π/2] × [−L, t/2]` and Cauchy's theorem moves the segment
`[−π/2, π/2] + it/2` of the line of Lemma P184 to the three lower sides. On the vertical sides
`z = ±π/2 + iy`, `−L ≤ y ≤ t/2 ≤ 1/40`: `|F(z)| ≤ e^{L/2}e^{C}·|e^{Φ_{−1}(z)/τ}|` (Euler–Maclaurin
with one term, `|1 + e^{iz}| ≥ 1`), and Lemma P401 (2) (extended to `−1/40 ≤ y ≤ 0` by the
monotonicity of `Re((1 − iσ)Φ(π/2 + iy)) − 2y`) gives `|e^{π²/(20τ)}F(z)| ≤ K·e^{−1/(8t)}`.
-/

@[expose] public section

open Complex Set Filter Topology Finset MeasureTheory
open scoped ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69 MockTheta.V190 MockTheta.N71

lemma n77_ag3_P_ne {z : ℂ} (hz : z ∈ n77_ag3_D) {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ 1) :
    n77_ag3_P ((t : ℂ) * (1 + σ * I)) z ≠ 0 := by
  obtain ⟨C, -, hC⟩ := n77_ag3_em (K := 1) le_rfl
  obtain ⟨ρ, -, hP⟩ := hC z hz t σ ht hσ
  rw [hP]
  exact mul_ne_zero (slitPlane_ne_zero (n77_ag3_slit hz)) (Complex.exp_ne_zero _)

/-! ### The vertical sides: the phase -/

lemma n77_ag3_vert_low {x : ℝ} (hx : x ≤ 0) :
    x - Real.log 2 / 2 ≤ (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (x : ℂ) * I)).re := by
  rw [n77_ab2_Phi1, n77_ab2_vert_exp]
  set z : ℂ := 1 + Real.exp x * I
  have hzre : z.re = 1 := by
    simp only [z, add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have e : -I * (-(((π / 2 : ℝ) : ℂ) - (x : ℂ) * I) - I / 2 * Complex.log z) =
      (x : ℂ) + ((π / 2 : ℝ) : ℂ) * I - Complex.log z / 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [e]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
    sub_zero, div_re, Complex.log_re]
  norm_num
  have hz0 : 0 < ‖z‖ := by rw [norm_pos_iff]; intro h; rw [h] at hzre; simp at hzre
  have hz2 : ‖z‖ ≤ 2 := by
    calc ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖(Real.exp x : ℂ) * I‖ := norm_add_le _ _
      _ = 1 + Real.exp x := by simp [abs_of_pos (Real.exp_pos x)]
      _ ≤ 2 := by linarith [Real.exp_le_one_iff.2 hx]
  have := Real.log_le_log hz0 hz2
  linarith

/-- The right vertical side slightly above the real axis: `−1/40 ≤ y ≤ 0` in `π/2 − iy`. -/
lemma n77_ag3_vert_up {y σ : ℝ} (hy0 : -(1 / 40) ≤ y) (hy : y ≤ 0) (hσ : |σ| ≤ 1) :
    (n77_ab2_Phic ((π / 2 : ℝ) - (y : ℂ) * I)).re +
      σ * (n77_ab2_Phic ((π / 2 : ℝ) - (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4 := by
  set k : ℝ → ℝ := fun x ↦ ((1 - σ * I) * n77_ab2_Phic ((π / 2 : ℝ) - (x : ℂ) * I)).re + 2 * x
  set k1 : ℝ → ℝ := fun x ↦ ((1 - σ * I) * (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (x : ℂ) * I))).re +
    2
  have hk : ∀ x, HasDerivAt k (k1 x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 - σ * I) * n77_ab2_Phic ((π / 2 : ℝ) - z * I))
        ((1 - σ * I) * (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (x : ℂ) * I))) (x : ℂ) := by
      have hin : HasDerivAt (fun z : ℂ ↦ ((π / 2 : ℝ) : ℂ) - z * I) (-I) (x : ℂ) := by
        have := ((hasDerivAt_id (x : ℂ)).mul_const I).const_sub ((π / 2 : ℝ) : ℂ)
        simpa using this
      have := ((n77_ab2_hasDerivAt_Phic (n77_ab2_vert_slit x)).comp (x : ℂ) hin).const_mul
        (1 - σ * I)
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h1.real_of_complex.add h2
  have hmono : MonotoneOn k (Icc (-(1 / 40)) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hk x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hk x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
    rw [interior_Icc] at hx
    rw [(hk x).deriv]
    obtain ⟨-, d2, d3⟩ := n77_ab2_vert_d1 x
    have d4 := n77_ag3_vert_low (x := x) hx.2.le
    simp only [k1]
    rw [n77_ab2_re_mul]
    have hl := Real.log_two_lt_d9
    have hp := Real.pi_lt_d2
    obtain ⟨hs1, hs2⟩ := abs_le.1 hσ
    have : σ * (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (x : ℂ) * I)).im ≥ -(π / 2) := by
      rcases le_total 0 σ with hs | hs
      · nlinarith
      · nlinarith
    nlinarith [hx.1]
  have hkk := hmono ⟨hy0, hy⟩ ⟨by norm_num, le_rfl⟩ hy
  simp only [k] at hkk
  rw [n77_ab2_re_mul, n77_ab2_re_mul] at hkk
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, mul_zero, add_zero] at hkk
  obtain ⟨h0re, h0im⟩ := n77_ab2_Phic_half_pi
  rw [h0re, h0im] at hkk
  have hCl := n77_ab2_Cl2_half_pi_ge
  have hClV : Cl2 (π / 2) ≤ V210.Vcl := (le_abs_self _).trans (n77_ab1_abs_Cl2_le_V _)
  have hV := n71_c_V_bounds.2
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  obtain ⟨hs1, hs2⟩ := abs_le.1 hσ
  have h4 : σ * -(Cl2 (π / 2) / 2) ≤ V210.Vcl / 2 := by
    rcases le_total 0 σ with hs | hs <;> nlinarith
  nlinarith

/-- The right vertical side `π/2 + iy`, `−L ≤ y ≤ 1/40`. -/
lemma n77_ag3_vert_R {y σ : ℝ} (hy0 : -n77_ab2_L ≤ y) (hy : y ≤ 1 / 40) (hσ : |σ| ≤ 1) :
    (n77_ab2_Phic ((π / 2 : ℝ) + (y : ℂ) * I)).re +
      σ * (n77_ab2_Phic ((π / 2 : ℝ) + (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4 := by
  have e : ((π / 2 : ℝ) : ℂ) + (y : ℂ) * I = ((π / 2 : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e]
  rcases le_total y 0 with h | h
  · exact n77_ab2_vert_right (by linarith) (by linarith) hσ
  · exact n77_ag3_vert_up (by linarith) (by linarith) hσ

/-- The left vertical side `−π/2 + iy`, `−L ≤ y ≤ 1/40`. -/
lemma n77_ag3_vert_L {y σ : ℝ} (hy0 : -n77_ab2_L ≤ y) (hy : y ≤ 1 / 40) (hσ : |σ| ≤ 1) :
    (n77_ab2_Phic ((-(π / 2) : ℝ) + (y : ℂ) * I)).re +
      σ * (n77_ab2_Phic ((-(π / 2) : ℝ) + (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4 := by
  have hu : (cexp (I * ((π / 2 : ℝ) - ((-y : ℝ) : ℂ) * I))).im ≠ 0 := by
    rw [n77_ab2_vert_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
    simp [(Real.exp_pos _).ne']
  have e : ((-(π / 2) : ℝ) : ℂ) + (y : ℂ) * I = -conj (((π / 2 : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * I) := by
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, n77_ab2_Phic_conj hu, Complex.conj_re, Complex.conj_im]
  have := n77_ag3_vert_R hy0 hy (σ := -σ) (by rwa [abs_neg])
  have e2 : ((π / 2 : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * I = ((π / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
    push_cast; ring
  rw [e2]
  linarith

/-! ### The vertical sides: the integrand -/

/-- `e^{π²/(20τ)}F(z) = e^{iz/2}·e^{(π²/20 + Φ(z))/τ}·(1 + e^{iz})^{−1/2}·e^{−ρ}` (one term). -/
lemma n77_ag3_F_one {z : ℂ} {t σ : ℝ} (ht : 0 < t) {ρ : ℂ}
    (hP : n77_ag3_P ((t : ℂ) * (1 + σ * I)) z = (1 + cexp (I * z)) *
      cexp (-(Li2c (-cexp (I * z)) / (2 * ((t : ℂ) * (1 + σ * I)))) +
        ∑ k ∈ range 1, ((bernoulliFun (k + 1) 1 : ℝ) : ℂ) *
          (-(2 * ((t : ℂ) * (1 + σ * I)))) ^ k * n69_a_Li k (-cexp (I * z)) /
            ((k + 1).factorial : ℂ) + ρ)) :
    cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) * n77_ag3_F ((t : ℂ) * (1 + σ * I)) z =
      cexp (I * z / 2) * cexp ((π ^ 2 / 20 + n77_ab2_Phic z) / ((t : ℂ) * (1 + σ * I))) *
        ((1 + cexp (I * z))⁻¹ * cexp (Complex.log (1 + cexp (I * z)) / 2)) * cexp (-ρ) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : τ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [τ] at this; linarith
  rw [n77_ag3_F, hP, mul_inv, ← Complex.exp_neg]
  simp only [range_one, sum_singleton, zero_add, pow_zero, mul_one, Nat.factorial_one,
    Nat.cast_one, div_one, n77_ag3_bern11, n69_a_Li, sub_neg_eq_add]
  have e : ∀ a b c d : ℂ, cexp a * (cexp b * cexp c * ((1 + cexp (I * z))⁻¹ * cexp d)) =
      cexp b * cexp (a + c + d) * (1 + cexp (I * z))⁻¹ := fun a b c d ↦ by
    simp only [Complex.exp_add]; ring
  rw [e]
  have e2 : ∀ a b c : ℂ, cexp b * cexp a * ((1 + cexp (I * z))⁻¹ * cexp c) * cexp (-ρ) =
      cexp b * cexp (a + c - ρ) * (1 + cexp (I * z))⁻¹ := fun a b c ↦ by
    simp only [Complex.exp_add, Complex.exp_sub, Complex.exp_neg]; ring
  rw [e2]
  congr 3
  rw [n77_ab2_Phic]
  push_cast
  field_simp
  ring

/-- **The vertical sides**: `|e^{π²/(20τ)}F(±π/2 + iy)| ≤ K·e^{−1/(8t)}`. -/
theorem n77_ag3_vert_le : ∃ K : ℝ, ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 → ∀ x0 y : ℝ,
    (x0 = π / 2 ∨ x0 = -(π / 2)) → -n77_ab2_L ≤ y → y ≤ 1 / 40 →
    ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) *
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) ((x0 : ℂ) + (y : ℂ) * I)‖ ≤
      K * Real.exp (-(1 / (8 * t))) := by
  obtain ⟨C, hC0, hC⟩ := n77_ag3_em (K := 1) le_rfl
  refine ⟨Real.exp (n77_ab2_L / 2) * Real.exp C, fun t σ ht hσ x0 y hx0 hy0 hy ↦ ?_⟩
  set z : ℂ := (x0 : ℂ) + (y : ℂ) * I
  have hzre : z.re = x0 := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hp := Real.pi_pos
  have hz : z ∈ n77_ag3_D := ⟨by rw [hzre]; rcases hx0 with h | h <;> rw [h] <;>
    simp [abs_of_pos (by positivity : 0 < π / 2)], by rw [hzim]; exact hy0⟩
  obtain ⟨ρ, hρ, hP⟩ := hC z hz t σ ht hσ
  rw [n77_ag3_F_one ht hP]
  simp only [Nat.sub_self, pow_zero, mul_one] at hρ
  have hexp : (cexp (I * z)).re = 0 := by
    rw [Complex.exp_re]
    have : (I * z).im = x0 := by simp [z]
    rw [this]
    rcases hx0 with h | h <;> rw [h] <;> simp [Real.cos_pi_div_two]
  have h1 : ‖(1 + cexp (I * z))⁻¹ * cexp (Complex.log (1 + cexp (I * z)) / 2)‖ ≤ 1 := by
    set x := 1 + cexp (I * z)
    have hx1 : 1 ≤ ‖x‖ := by
      have := Complex.abs_re_le_norm x
      have hre : x.re = 1 := by simp [x, hexp]
      rw [hre, abs_one] at this; exact this
    have hx0 : 0 < ‖x‖ := by linarith
    rw [norm_mul, norm_inv, Complex.norm_exp]
    have : (Complex.log x / 2).re = Real.log ‖x‖ / 2 := by simp [Complex.log_re]
    rw [this, inv_mul_le_iff₀ hx0, mul_one]
    calc Real.exp (Real.log ‖x‖ / 2) ≤ Real.exp (Real.log ‖x‖) :=
          Real.exp_le_exp.2 (by have := Real.log_nonneg hx1; linarith)
      _ = ‖x‖ := Real.exp_log hx0
  have h2 : ‖cexp (I * z / 2)‖ ≤ Real.exp (n77_ab2_L / 2) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    have : (I * z / 2).re = -y / 2 := by simp [z]
    rw [this]; linarith
  have h3 : ‖cexp ((π ^ 2 / 20 + n77_ab2_Phic z) / ((t : ℂ) * (1 + σ * I)))‖ ≤
      Real.exp (-(1 / (8 * t))) := by
    rw [Complex.norm_exp, re_div_sector _ ht]
    apply Real.exp_le_exp.2
    have hb : (n77_ab2_Phic z).re + σ * (n77_ab2_Phic z).im ≤ -(π ^ 2 / 20) - 1 / 4 := by
      rcases hx0 with h | h
      · have := n77_ag3_vert_R hy0 hy hσ; simpa [z, h] using this
      · have := n77_ag3_vert_L hy0 hy hσ; simpa [z, h] using this
    have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    have hσ2 : σ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
    have e : (π ^ 2 / 20 + n77_ab2_Phic z).re + σ * (π ^ 2 / 20 + n77_ab2_Phic z).im =
        π ^ 2 / 20 + ((n77_ab2_Phic z).re + σ * (n77_ab2_Phic z).im) := by
      have h20 : ((π : ℂ) ^ 2 / 20) = ((π ^ 2 / 20 : ℝ) : ℂ) := by push_cast; ring
      rw [add_re, add_im, h20, ofReal_re, ofReal_im]; ring
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : -(1 / (8 * t)) * (t * (1 + σ ^ 2)) = -(1 + σ ^ 2) / 8 := by field_simp
    rw [e2]; nlinarith
  have h4 : ‖cexp (-ρ)‖ ≤ Real.exp C := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    have := Complex.abs_re_le_norm ρ; rw [neg_re]
    linarith [(abs_le.1 this).1]
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖cexp (I * z / 2)‖ * ‖cexp ((π ^ 2 / 20 + n77_ab2_Phic z) / ((t : ℂ) * (1 + σ * I)))‖ *
        ‖(1 + cexp (I * z))⁻¹ * cexp (Complex.log (1 + cexp (I * z)) / 2)‖ * ‖cexp (-ρ)‖
      ≤ Real.exp (n77_ab2_L / 2) * Real.exp (-(1 / (8 * t))) * 1 * Real.exp C := by gcongr
    _ = _ := by ring

/-! ### Cauchy's theorem on the rectangle -/

/-- **Cauchy**: the segment `[−π/2, π/2] + it/2` equals the bottom `[−π/2, π/2] − iL` plus the
two vertical sides. -/
theorem n77_ag3_cauchy {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ 1) :
    (∫ x in (-(π / 2))..(π / 2),
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) =
      (∫ x in (-(π / 2))..(π / 2),
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) ((x : ℂ) + ((-n77_ab2_L : ℝ) : ℂ) * I)) +
      I * (∫ y in (-n77_ab2_L)..(t / 2),
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) (((π / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-n77_ab2_L)..(t / 2),
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) (((-(π / 2) : ℝ) : ℂ) + (y : ℂ) * I)) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simp [τ, ht]
  set z0 : ℂ := ((-(π / 2) : ℝ) : ℂ) + ((-n77_ab2_L : ℝ) : ℂ) * I
  set w0 : ℂ := ((π / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  have hz0re : z0.re = -(π / 2) := by simp [z0]
  have hz0im : z0.im = -n77_ab2_L := by simp [z0]
  have hw0re : w0.re = π / 2 := by simp [w0]
  have hw0im : w0.im = t / 2 := by simp [w0]
  have hL := n77_ab2_L_pos
  have hp := Real.pi_pos
  have hH : DifferentiableOn ℂ (n77_ag3_F τ) ([[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]]) := by
    intro z hz
    rw [hz0re, hw0re, hz0im, hw0im, mem_reProdIm, Set.uIcc_of_le (by linarith),
      Set.uIcc_of_le (by linarith)] at hz
    have hD : z ∈ n77_ag3_D := ⟨abs_le.2 ⟨hz.1.1, hz.1.2⟩, hz.2.1⟩
    exact (n77_ag3_F_diffAt hτ (n77_ag3_P_ne hD ht hσ)).differentiableWithinAt
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (n77_ag3_F τ) z0 w0 hH
  rw [hz0re, hw0re, hz0im, hw0im] at h
  simp only [smul_eq_mul] at h
  push_cast at h ⊢
  linear_combination -h

end MockTheta.N77
