module

public import MockTheta.N77M9P375
public import MockTheta.N77M9VP2I
import Mathlib.Tactic

/-!
# v276 Lemma P375 (1) for every admissible contour (`|α| < 90°`)

The proof of `MockTheta.N77M9P375` with the shift lemmas of v17 for `|α| < 90°`
(`MockTheta.N77M9WP2R`, `MockTheta.N77M9WP2I`); names `n77_m9_XW` for `n77_m9_X`.
* `n77_m9_vlemP375_oneW` (tagged): Lemma P375 (1) for `Im x ≠ 0` or `0 < x < 1` and every
  admissible `(α, γ)`.

This is the copy of `MockTheta.N77M9W…` (names `n77_m9_vX` for `n77_m9_X`) without the
condition `|x| ≤ ¼`: it is replaced by `Re x < 1` for real `x` and dropped for `Im x ≠ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N62
  MockTheta.N67 MockTheta.N69

variable {x : ℂ} {δ : ℝ}

/-! ### The case `Im x ≠ 0` -/

/-- `i·e^{−πia}·P·b·f_{a/b}(bs) = e^{t/8}·H_a(s)`. -/
lemma n77_m9_vPbf_iW (h : n77_m9_vIadm x δ) (a : ℝ) (s : ℂ) :
    I * cexp (-(π * I * a)) * (n33_P x * z9_b x * n67_a_f x ((a : ℂ) / z9_b x) (z9_b x * s)) =
      cexp (n62_s_t x / 8) * n77_m9_H x a s := by
  have hb := n77_m9_vIb_ne h
  have hb2 := n77_m9_vIb_sq h
  rw [n62_s_P_mul_b (n77_m9_vIx_ne h)]
  unfold n67_a_f n77_m9_H
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * ((a : ℂ) / z9_b x) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + 2 * π * a * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2]
  ring

/-- The residue at `y_n` with `u = a/b` from the one with `u = 1/(2b)`. -/
lemma n77_m9_vres_iW (h : n77_m9_vIadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ} (hn : n < N)
    (a : ℝ) : I * cexp (-(π * I * a)) *
      (n33_P x * (-(2 * π * I) * n67_a_res x δ ((a : ℂ) / z9_b x) n)) =
        -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
  have hb := n77_m9_vIb_ne h
  have hr : n67_a_res x δ ((a : ℂ) / z9_b x) n =
      cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * n67_a_res x δ (1 / (2 * z9_b x)) n := by
    unfold n67_a_res
    have ha : -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * ((a : ℂ) / z9_b x) * n62_s_pt x δ (n + 1 / 2) 0 =
        -(2 * π * I * (a - 1 / 2) * (n + 1 / 2)) + (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) := by
      rw [n62_s_pt]; push_cast; field_simp; ring_nf
    rw [ha, Complex.exp_add]; ring
  have h1 := n77_m9_vJi_res_tau h hN hn
  rw [hr, ← n77_m9_phase a n]
  linear_combination (I * cexp (-(π * I * a)) *
    cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2)))) * h1

/-- **Lemma P375 (1)** for `Im x ≠ 0`. -/
theorem n77_m9_vshift_iW (h : n77_m9_vIadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n77_m9_vIb_ne h
  set u : ℂ := (a : ℂ) / z9_b x
  set c : ℂ := I * cexp (-(π * I * a)) * n33_P x
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      c * ∫ r : ℝ, n67_a_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n77_m9_vIcov h (n67_a_f x u), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_m9_vPbf_iW h a (r * n62_s_eg x δ)
    simp only [c, u]
    linear_combination (-(n62_s_eg x δ)) * this
  have hs := n77_m9_vJi_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (cexp (2 * π * I * a))⁻¹ ^ N := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; simp only [u]; field_simp
  have hN' : ∀ r : ℝ, n67_a_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (cexp (2 * π * I * a))⁻¹ ^ N * (n67_a_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n77_m9_vJi_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hL, hs, n77_m9_vIcov h (fun y ↦ n67_a_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : c * (2 * π * I * ∑ n ∈ Finset.range N, n67_a_res x δ u n) =
      -∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_m9_vres_iW h hN (Finset.mem_range.1 hn) a]; simp only [c]; ring
  have hint : c * ∫ r : ℝ, n67_a_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n77_m9_vIw_s h]
    have := n77_m9_vPbf_iW h a (r * n62_s_eg x δ)
    simp only [c, u]
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (cexp (2 * π * I * a))⁻¹ ^ N * hint

/-! ### The case `x > 0` -/

/-- On the line, `i·e^{−πia}·P·b·f_{a/b}(bs) = e^{t/8}·H_a(s)` (with Faddeev's `Ψ` in `f`). -/
lemma n77_m9_vPbf_rW (h : n77_m9_vRadm x δ) (a : ℝ) (r : ℝ) :
    I * cexp (-(π * I * a)) * (n33_P x * z9_b x *
      n62_s_f x ((a : ℂ) / z9_b x) (z9_b x * (r * n62_s_eg x δ))) =
      cexp (n62_s_t x / 8) * n77_m9_H x a (r * n62_s_eg x δ) := by
  have hb := n77_m9_vRb_ne h
  have hb2 := n29_b_sq h.1
  have hy : z9_b x * (r * n62_s_eg x δ) = ((‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-(δ * I)) := by
    rw [show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring, n77_m9_vRb_eg h]
    push_cast; ring
  have hg := n29_good_line h.1 h.2.2.2.1 (n77_m9_vRdadm h) (‖z9_b x‖ * r)
  rw [← hy] at hg
  have hPsi := n34_e_iPhi_eq_Psi h.1 (c := 1 / 2) (by norm_num) (by norm_num) h.2.1 hg
  rw [n62_s_P_mul_b (n77_m9_vRx_ne h)]
  unfold n62_s_f n77_m9_H n62_s_Psi
  rw [hPsi]
  set s := (r : ℂ) * n62_s_eg x δ
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * ((a : ℂ) / z9_b x) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + 2 * π * a * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2]
  ring

lemma n77_m9_vres_rW (h : n77_m9_vRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ} (hn : n < N)
    (a : ℝ) : I * cexp (-(π * I * a)) *
      (n33_P x * (-(2 * π * I) * n62_s_res x δ ((a : ℂ) / z9_b x) n)) =
        -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
  have hb := n77_m9_vRb_ne h
  have hr : n62_s_res x δ ((a : ℂ) / z9_b x) n =
      cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * n62_s_res x δ (1 / (2 * z9_b x)) n := by
    unfold n62_s_res
    have ha : -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * ((a : ℂ) / z9_b x) * n62_s_pt x δ (n + 1 / 2) 0 =
        -(2 * π * I * (a - 1 / 2) * (n + 1 / 2)) + (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) := by
      rw [n62_s_pt]; push_cast; field_simp; ring_nf
    rw [ha, Complex.exp_add]; ring
  have h1 := n77_m9_vJr_res_tau h hN hn
  rw [hr, ← n77_m9_phase a n]
  linear_combination (I * cexp (-(π * I * a)) *
    cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2)))) * h1

/-- **Lemma P375 (1)** for real `x > 0`. -/
theorem n77_m9_vshift_rW (h : n77_m9_vRadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n77_m9_vRb_ne h
  set u : ℂ := (a : ℂ) / z9_b x
  set c : ℂ := I * cexp (-(π * I * a)) * n33_P x
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      c * ∫ r : ℝ, n62_s_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n77_m9_vRcov h (n62_s_f x u), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_m9_vPbf_rW h a r
    simp only [c, u]
    linear_combination (-(n62_s_eg x δ)) * this
  have hs := n77_m9_vJr_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (cexp (2 * π * I * a))⁻¹ ^ N := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; simp only [u]; field_simp
  have hN' : ∀ r : ℝ, n62_s_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (cexp (2 * π * I * a))⁻¹ ^ N * (n62_s_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n77_m9_vJr_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hL, hs, n77_m9_vRcov h (fun y ↦ n62_s_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : c * (2 * π * I * ∑ n ∈ Finset.range N, n62_s_res x δ u n) =
      -∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_m9_vres_rW h hN (Finset.mem_range.1 hn) a]; simp only [c]; ring
  have hint : c * ∫ r : ℝ, n62_s_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n77_m9_vRw_s h]
    have := n77_m9_vPbf_rW h a r
    simp only [c, u]
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (cexp (2 * π * I * a))⁻¹ ^ N * hint

/-! ### The whole cut plane -/

/-- **Lemma P375 (1)**: for every real `a`, both integrands, and every `N` with
`(N − ½)|t|cos γ < π cos α`. -/
theorem n77_m9_vshiftW (hx : x ∈ slitPlane) (hx1 : x.im ≠ 0 ∨ x.re < 1) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) {N : ℕ}
    (hN : n69_a_cond x δ N) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hα : |arg x / 2 - δ| < π / 2 := by
    rw [abs_lt]
    constructor <;> linarith [le_abs_self (arg x / 2), neg_abs_le (arg x / 2)]
  by_cases hi : x.im = 0
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hi h
    have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have h1 : x.re < 1 := hx1.resolve_left (not_not.2 hi)
    have hinv : (1 / 2 : ℝ) < (x⁻¹).re := by
      rw [hxr, ← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hre]; linarith
    exact n77_m9_vshift_rW ⟨hre, hinv, h1, hδ, hδ', hα⟩ hN a
  · exact n77_m9_vshift_iW ⟨hi, trivial, hδ, hδ', hα⟩ hN a

/-- **v276 Lemma P375 (1)** (the shift identity): for `x = b²` in the cut plane, every real `a`
(`z = e^{2πia}`), every admissible contour `Γ_γ` (`γ = arg x/2 + δ`, `α = arg x/2 − δ`) and every
`N` with `(N − ½)|t|cos γ < π cos α`,
`e^{t/8}∫_Γ H_a = Σ_{n<N}(−z^{−n−1})τₙ(t) + z^{−N}·e^{t/8}∫_Γ H_a·D_N`, and the same with `H̃_a`
in place of `H_a`.

Scope: `Im x ≠ 0` (every `|x|`) or `0 < x < 1` (the text: every `t`; real `x ≥ 1` is not
covered); every admissible `(α, γ)` (`|α| < 90°` is automatic); `1/Φ_b = n34_e_iPhi`; the
integrals are `∫ H(r·e^{−iγ})·e^{−iγ} dr`. The `H̃_a`
version is the `H_a` version at `a + 1` (`n77_m9_Ht_eq`).
[formalises: v276 Lemma P375 (1 for Im x ≠ 0 or 0 < x < 1)] -/
theorem n77_m9_vlemP375_oneW (hx : x ∈ slitPlane) (hx1 : x.im ≠ 0 ∨ x.re < 1) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) {N : ℕ}
    (hN : n69_a_cond x δ N) (a : ℝ) :
    (cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ) ∧
    (cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ) := by
  refine ⟨n77_m9_vshiftW hx hx1 hδ hδ' hN a, ?_⟩
  have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
    rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp_rw [n77_m9_Ht_eq]
  have := n77_m9_vshiftW hx hx1 hδ hδ' hN (a + 1)
  rwa [hz] at this

end MockTheta.N77
