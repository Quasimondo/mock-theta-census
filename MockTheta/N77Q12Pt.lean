module

public import MockTheta.N77Q11Phi
public import MockTheta.N77Q11Rot
import Mathlib.Tactic

/-!
# Pointwise bounds for `H̃_a = H_{a+1}` off the straight rays (for v280 Lemma P386 (3))

Notation: `t = −2πix`, `ε = arg x`, `w = 2πxs = its`.

* `n77_q12_kern`: `|e^{2πs}/(1 + e^{2πs})| ≤ c_K(θ)` when `Re s ≥ |s| cos θ`;
* `n77_q12_good`: `bs` is not a pole of `1/Φ_b` when `Im w > −π` or `Re w > 0` (`arg x ≤ 0`);
* `n77_q12_H_pt`: `|H_{a+1}(s)| ≤ K c_K(θ) exp((Re(ie^{−iε}G) + 2πa Re(we^{−iε}))/|t|)` from a
  bound `|C₀e^{−w²/(2t)}Ψ(w/(2πb))| ≤ K e^{Re(G/t)}`;
* `n77_q12_H_diff`: `H_a` is holomorphic at such `s` with `Re s > 0` or `s = 0`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N39 MockTheta.N49 MockTheta.N62
  MockTheta.N63

/-- **Kernel bound off the rays**: `|e^{2πs}/(1 + e^{2πs})| ≤ c_K(θ)` if `Re s ≥ |s| cos θ`. -/
theorem n77_q12_kern {θ : ℝ} (hθ : 0 < Real.cos θ) {s : ℂ} (hs : ‖s‖ * Real.cos θ ≤ s.re) :
    ‖cexp (2 * π * s) / (1 + cexp (2 * π * s))‖ ≤ n77_m9_cK θ := by
  have hpi := Real.pi_pos
  have hK1 : 1 ≤ n77_m9_cK θ := by
    unfold n77_m9_cK
    have h0 : 0 < Real.exp (-(π / 2 * Real.cos θ)) := Real.exp_pos _
    have h1 : Real.exp (-(π / 2 * Real.cos θ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    rw [one_le_inv₀ (by linarith)]; linarith
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [mul_zero, Complex.exp_zero]
    norm_num; linarith
  have e : cexp (2 * π * s) / (1 + cexp (2 * π * s)) = (1 + cexp (-(2 * π * s)))⁻¹ := by
    have h1 : cexp (2 * π * s) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.exp_neg]; field_simp; ring
  have hsn := norm_pos_iff.2 hs0
  have hpol : -s = ((-‖s‖ : ℝ) : ℂ) * cexp (-(((-arg s : ℝ) : ℂ) * I)) := by
    have := Complex.norm_mul_exp_arg_mul_I s
    push_cast
    rw [show -(-(arg s : ℂ) * I) = (arg s : ℂ) * I by ring]
    linear_combination this
  have hcos : Real.cos (-arg s) = s.re / ‖s‖ := by
    rw [Real.cos_neg, Complex.cos_arg hs0]
  have hc : Real.cos θ ≤ Real.cos (-arg s) := by
    rw [hcos, le_div_iff₀ hsn]; linarith
  have hk := n77_m9_kernel (γ := -arg s) (lt_of_lt_of_le hθ hc) (-‖s‖)
  rw [e, show -(2 * π * s) = 2 * π * (-s) by ring, hpol]
  refine hk.trans ?_
  have : Real.exp (-(2 * π * max (-‖s‖ * Real.cos (-arg s)) 0)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := le_max_right (-‖s‖ * Real.cos (-arg s)) 0; nlinarith)
  calc n77_m9_cK (-arg s) * Real.exp (-(2 * π * max (-‖s‖ * Real.cos (-arg s)) 0))
      ≤ n77_m9_cK (-arg s) * 1 :=
        mul_le_mul_of_nonneg_left this (n77_m9_cK_pos (lt_of_lt_of_le hθ hc)).le
    _ ≤ n77_m9_cK θ := by rw [mul_one]; exact n77_m9_cK_le hθ hc

lemma n77_q12_b_sq {x : ℂ} (hx0 : x ≠ 0) : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0

lemma n77_q12_b_ne {x : ℂ} (hx0 : x ≠ 0) : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0

/-- `w/(2πb) = bs` for `w = 2πxs`. -/
lemma n77_q12_w_div {x : ℂ} (hx0 : x ≠ 0) (s : ℂ) :
    2 * π * x * s / (2 * π * z9_b x) = z9_b x * s := by
  have hb := n77_q12_b_ne hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hb2 := n77_q12_b_sq hx0
  have e : (2 : ℂ) * π * x * s = (2 * π * z9_b x) * (z9_b x * s) := by
    linear_combination (-(2 * π * s)) * hb2
  rw [e, mul_div_cancel_left₀ _ (by simp [hb, hpi])]

/-- **No pole of `1/Φ_b`** at `bs` when `w = 2πxs` has `Im w > −π` or `Re w > 0`, `arg x ≤ 0`,
`Re x > 0`. -/
theorem n77_q12_good {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re) (him : x.im ≤ 0) {s : ℂ}
    (h : -π < (2 * π * x * s).im ∨ 0 < (2 * π * x * s).re) : n29_good x (z9_b x * s) := by
  intro m n hmn
  have hb := n77_q12_b_ne hx0
  have hpi := Real.pi_pos
  have hw : 2 * π * x * s = -(I * π * (2 * m + 1)) - 2 * π * I * x * (n + 1 / 2) := by
    rw [← n77_q12_b_sq hx0, show 2 * π * z9_b x ^ 2 * s = 2 * π * z9_b x * (z9_b x * s) by ring,
      hmn]
    field_simp; ring_nf
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hre : (2 * π * x * s).re = 2 * π * x.im * (n + 1 / 2) := by
    rw [hw]; simp
  have him' : (2 * π * x * s).im = -(π * (2 * m + 1)) - 2 * π * x.re * (n + 1 / 2) := by
    rw [hw]; simp
  have hn2 : (0 : ℝ) < n + 1 / 2 := by linarith
  rcases h with h | h
  · rw [him'] at h
    have := mul_pos (mul_pos hpi hxr) hn2
    nlinarith
  · rw [hre] at h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpi.le him) hn2.le
    nlinarith

/-- `Re(G/t)·|t| = Re(ie^{−iε}G)`, `Re s·|t| = Re(we^{−iε})`. -/
lemma n77_q12_re_t {x : ℂ} (hx0 : x ≠ 0) (G s : ℂ) :
    (G / n62_s_t x).re = (I * cexp (-((arg x : ℂ) * I)) * G).re / ‖n62_s_t x‖ ∧
      s.re = (2 * π * x * s * cexp (-((arg x : ℂ) * I))).re / ‖n62_s_t x‖ := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  have hx := Complex.norm_mul_exp_arg_mul_I x
  have hE : cexp ((arg x : ℂ) * I) * cexp (-((arg x : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hxE : x * cexp (-((arg x : ℂ) * I)) = ‖x‖ := by
    have := congrArg (· * cexp (-((arg x : ℂ) * I))) hx
    rw [← this, mul_assoc, hE, mul_one]
  constructor
  · rw [n62_s_re_div_t hx0, n62_s_norm_t]
    congr 2
    rw [show -((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I = -((arg x : ℂ) * I) + (π / 2 : ℂ) * I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    ring
  · rw [n62_s_norm_t, show (2 : ℂ) * π * x * s * cexp (-((arg x : ℂ) * I)) =
      2 * π * s * (x * cexp (-((arg x : ℂ) * I))) by ring, hxE,
      show (2 : ℂ) * π * s * ‖x‖ = ((2 * π * ‖x‖ : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]
    field_simp

/-- **The pointwise bound for `H_{a+1}`** from a bound on `C₀e^{−w²/(2t)}Ψ(w/(2πb))`. -/
theorem n77_q12_H_pt {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    {θ : ℝ} (hθ : 0 < Real.cos θ) {s : ℂ} (hs : ‖s‖ * Real.cos θ ≤ s.re)
    (hg : n29_good x (z9_b x * s)) {K : ℝ} {G : ℂ}
    (hΦ : ‖n62_s_C0 x * cexp (-((2 * π * x * s) ^ 2 / (2 * n62_s_t x))) *
      n62_s_Psi x (2 * π * x * s / (2 * π * z9_b x))‖ ≤ K * Real.exp ((G / n62_s_t x).re))
    (a : ℝ) :
    ‖n77_m9_H x (a + 1) s‖ ≤ K * n77_m9_cK θ *
      Real.exp (((I * cexp (-((arg x : ℂ) * I)) * G).re +
        2 * π * a * (2 * π * x * s * cexp (-((arg x : ℂ) * I))).re) / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  have hxr := n49_D_re_pos hx0 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 (n49_cone_of_arg harg)
  have hPsi : n34_e_iPhi x (z9_b x * s) = n62_s_Psi x (z9_b x * s) :=
    n34_e_iPhi_eq_Psi hxr (by norm_num) (by norm_num) hcx hg
  rw [n77_q12_w_div hx0] at hΦ
  have hsplit : n77_m9_H x (a + 1) s = (I * cexp (-(π * I * ((a + 1 : ℝ) : ℂ)))) *
      (n62_s_C0 x * cexp (-((2 * π * x * s) ^ 2 / (2 * n62_s_t x))) *
        n62_s_Psi x (z9_b x * s)) * cexp (2 * π * a * s) *
      (cexp (2 * π * s) / (1 + cexp (2 * π * s))) := by
    unfold n77_m9_H
    rw [hPsi, ← n62_s_gauss hx0 s]
    have : cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * ((a + 1 : ℝ) : ℂ) * s) =
        cexp (n62_s_t x * s ^ 2 / 2) * cexp (2 * π * a * s) * cexp (2 * π * s) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hI : ‖I * cexp (-(π * I * ((a + 1 : ℝ) : ℂ)))‖ = 1 := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp]; simp
  have hE : ‖cexp (2 * π * a * s)‖ = Real.exp (2 * π * a * s.re) := by
    rw [Complex.norm_exp]; congr 1
    rw [show (2 * π * a * s : ℂ) = ((2 * π * a : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]
  obtain ⟨r1, r2⟩ := n77_q12_re_t hx0 G s
  have hk := n77_q12_kern hθ hs
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans hΦ
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  rw [hsplit, norm_mul, norm_mul, norm_mul, hI, one_mul, hE]
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have e : Real.exp (((I * cexp (-((arg x : ℂ) * I)) * G).re +
        2 * π * a * (2 * π * x * s * cexp (-((arg x : ℂ) * I))).re) / ‖n62_s_t x‖) =
      Real.exp ((G / n62_s_t x).re) * Real.exp (2 * π * a * s.re) := by
    rw [← Real.exp_add, r1, r2]; congr 1; field_simp
  rw [e]
  calc _ ≤ K * Real.exp ((G / n62_s_t x).re) * Real.exp (2 * π * a * s.re) * n77_m9_cK θ := by
        gcongr
    _ = _ := by ring

/-- **`H_a` is holomorphic** at `s` with `bs` not a pole and `Re s ≠ 0` or `s = 0`. -/
theorem n77_q12_H_diff {x : ℂ} (hx : x ∈ slitPlane) {s : ℂ} (hg : n29_good x (z9_b x * s))
    (hs : s.re ≠ 0 ∨ s = 0) (a : ℝ) : DifferentiableAt ℂ (n77_m9_H x a) s := by
  have hP := (n39_iPhi_diff hx hg).comp s (f := fun s : ℂ ↦ (x, z9_b x * s)) (by fun_prop)
  have hne : 1 + cexp (2 * π * s) ≠ 0 := by
    refine n63_e_one_add_exp_ne ?_
    rcases hs with h | h
    · left
      rw [show (2 * π * s : ℂ) = ((2 * π : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]
      exact mul_ne_zero (by positivity) h
    · right; rw [h, mul_zero]
  unfold n77_m9_H
  exact ((((differentiableAt_const _).mul (by fun_prop)).mul hP).div (by fun_prop) hne)

end MockTheta.N77
