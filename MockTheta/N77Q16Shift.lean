module

public import MockTheta.N77M9P375W
import Mathlib.Tactic

/-!
# The shift identity of Lemma P375 (1) for complex `a` (for `ψ₀*`)

The proof of `MockTheta.N77M9P375W` with `a ∈ ℂ`:

* `n77_q16_Hc x a s = i·C₀·e^{−πia}·e^{ts²/2 + 2πas}·(1/Φ_b)(bs)/(1 + e^{2πs})` (`a ∈ ℂ`);
* `n77_q16_shift`: on the cut plane, `|x| ≤ ¼`, every admissible `Γ_δ` and every `N` with
  `(N − ½)|t|cos γ < π cos α`:
  `iPe^{−πia}J(a/b) = e^{t/8}∫_Γ H_a = Σ_{n<N}(−z^{−n−1})τₙ(t) + z^{−N}e^{t/8}∫_Γ H_a·D_N`,
  `z = e^{2πia}` (`J = n33_FJ`, the cut-plane state integral);
* `n77_q16_Hc_half`: `H_{c+x}(s) = e^{−πix}·H_c(s)·e^{its}` for real `c` (the `ψ₀*` integrand at
  `c = ½`, and its `J − I` version at `c = 3/2`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N62
  MockTheta.N67 MockTheta.N69

variable {x : ℂ} {δ : ℝ}

/-- `H_a(s)` for complex `a`. -/
def n77_q16_Hc (x a s : ℂ) : ℂ :=
  I * n62_s_C0 x * cexp (-(π * I * a)) * cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s) *
    n34_e_iPhi x (z9_b x * s) / (1 + cexp (2 * π * s))

lemma n77_q16_Hc_real (x : ℂ) (a : ℝ) (s : ℂ) : n77_q16_Hc x a s = n77_m9_H x a s := rfl

/-- `H_{c+x}(s) = e^{−πix}·H_c(s)·e^{its}`. -/
lemma n77_q16_Hc_shift (x : ℂ) (c : ℝ) (s : ℂ) :
    n77_q16_Hc x ((c : ℂ) + x) s =
      cexp (-(π * I * x)) * (n77_m9_H x c s * cexp (I * n62_s_t x * s)) := by
  unfold n77_q16_Hc n77_m9_H n62_s_t
  have e1 : cexp (-(π * I * ((c : ℂ) + x))) = cexp (-(π * I * c)) * cexp (-(π * I * x)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-2 * π * I * x * s ^ 2 / 2 + 2 * π * ((c : ℂ) + x) * s) =
      cexp (-2 * π * I * x * s ^ 2 / 2 + 2 * π * c * s) * cexp (I * (-2 * π * I * x) * s) := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  rw [e1, e2]; ring

/-- The phase of the residues for complex `a`. -/
lemma n77_q16_phase (a : ℂ) (n : ℕ) :
    I * cexp (-(π * I * a)) * cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * (-1) ^ n =
      -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) := by
  have hI : cexp (π / 2 * I) = I := Complex.exp_pi_div_two_mul_I
  have hm : cexp (n * (π * I)) = (-1) ^ n := by rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  set X := (cexp (2 * π * I * a))⁻¹ ^ (n + 1) with hX
  have hX' : X = cexp (((n + 1 : ℕ) : ℂ) * -(2 * π * I * a)) := by
    rw [hX, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  have e0 : cexp (-(π * I * a)) * cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) =
      cexp (((n + 1 : ℕ) : ℂ) * -(2 * π * I * a)) * (cexp (n * (π * I)) * cexp (π / 2 * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e : cexp (-(π * I * a)) * cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) =
      X * ((-1) ^ n * I) := by
    rw [e0, hm, hI, hX']
  have hpow : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (I * (-1) ^ n) * e + (X * ((-1) ^ n) ^ 2) * I_sq - X * hpow

/-! ### The case `Im x ≠ 0` -/

lemma n77_q16_Pbf_i (h : n77_m9_Iadm x δ) (a : ℂ) (s : ℂ) :
    I * cexp (-(π * I * a)) * (n33_P x * z9_b x * n67_a_f x (a / z9_b x) (z9_b x * s)) =
      cexp (n62_s_t x / 8) * n77_q16_Hc x a s := by
  have hb := n77_m9_Ib_ne h
  have hb2 := n77_m9_Ib_sq h
  rw [n62_s_P_mul_b (n77_m9_Ix_ne h)]
  unfold n67_a_f n77_q16_Hc
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * (a / z9_b x) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + 2 * π * a * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2]
  ring

lemma n77_q16_res_i (h : n77_m9_Iadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ} (hn : n < N)
    (a : ℂ) : I * cexp (-(π * I * a)) *
      (n33_P x * (-(2 * π * I) * n67_a_res x δ (a / z9_b x) n)) =
        -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
  have hb := n77_m9_Ib_ne h
  have hr : n67_a_res x δ (a / z9_b x) n =
      cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * n67_a_res x δ (1 / (2 * z9_b x)) n := by
    unfold n67_a_res
    have ha : -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (a / z9_b x) * n62_s_pt x δ (n + 1 / 2) 0 =
        -(2 * π * I * (a - 1 / 2) * (n + 1 / 2)) + (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) := by
      rw [n62_s_pt]; push_cast; field_simp; ring_nf
    rw [ha, Complex.exp_add]; ring
  have h1 := n77_m9_Ji_res_tau h hN hn
  rw [hr, ← n77_q16_phase a n]
  linear_combination (I * cexp (-(π * I * a)) *
    cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2)))) * h1

/-- The shift identity for `Im x ≠ 0`, `a ∈ ℂ`, with the `J` form of the left side. -/
theorem n77_q16_shift_i (h : n77_m9_Iadm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℂ) :
    I * cexp (-(π * I * a)) * n33_P x * n29_FJ δ x (a / z9_b x) =
      cexp (n62_s_t x / 8) * (∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ) ∧
    cexp (n62_s_t x / 8) * (∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ) =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n77_m9_Ib_ne h
  set u : ℂ := a / z9_b x
  set c : ℂ := I * cexp (-(π * I * a)) * n33_P x
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      c * ∫ r : ℝ, n67_a_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n77_m9_Icov h (n67_a_f x u), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_q16_Pbf_i h a (r * n62_s_eg x δ)
    simp only [c, u]
    linear_combination (-(n62_s_eg x δ)) * this
  have hpt0 : ∀ r : ℝ, (r : ℂ) * cexp (-(δ * I)) = n62_s_pt x δ 0 r := fun r ↦ by
    simp [n62_s_pt]
  have hJ := n77_m9_IFJ_eq (δ := δ) h.1 u
  simp_rw [hpt0] at hJ
  refine ⟨by rw [hL, hJ], ?_⟩
  have hs := n77_m9_Ji_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (cexp (2 * π * I * a))⁻¹ ^ N := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; simp only [u]; field_simp
  have hN' : ∀ r : ℝ, n67_a_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (cexp (2 * π * I * a))⁻¹ ^ N * (n67_a_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n77_m9_Ji_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hL, hs, n77_m9_Icov h (fun y ↦ n67_a_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : c * (2 * π * I * ∑ n ∈ Finset.range N, n67_a_res x δ u n) =
      -∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_q16_res_i h hN (Finset.mem_range.1 hn) a]; simp only [c]; ring
  have hint : c * ∫ r : ℝ, n67_a_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n77_m9_Iw_s h]
    have := n77_q16_Pbf_i h a (r * n62_s_eg x δ)
    simp only [c, u]
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (cexp (2 * π * I * a))⁻¹ ^ N * hint

/-! ### The case `x > 0` -/

lemma n77_q16_Pbf_r (h : n77_m9_Radm x δ) (a : ℂ) (r : ℝ) :
    I * cexp (-(π * I * a)) * (n33_P x * z9_b x *
      n62_s_f x (a / z9_b x) (z9_b x * (r * n62_s_eg x δ))) =
      cexp (n62_s_t x / 8) * n77_q16_Hc x a (r * n62_s_eg x δ) := by
  have hb := n77_m9_Rb_ne h
  have hb2 := n29_b_sq h.1
  have hy : z9_b x * (r * n62_s_eg x δ) = ((‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-(δ * I)) := by
    rw [show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring, n77_m9_Rb_eg h]
    push_cast; ring
  have hg := n29_good_line h.1 h.2.2.2.1 (n77_m9_Rdadm h) (‖z9_b x‖ * r)
  rw [← hy] at hg
  have hPsi := n34_e_iPhi_eq_Psi h.1 (c := 1 / 2) (by norm_num) (by norm_num) h.2.1 hg
  rw [n62_s_P_mul_b (n77_m9_Rx_ne h)]
  unfold n62_s_f n77_q16_Hc n62_s_Psi
  rw [hPsi]
  set s := (r : ℂ) * n62_s_eg x δ
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * (a / z9_b x) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + 2 * π * a * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2]
  ring

lemma n77_q16_res_r (h : n77_m9_Radm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ} (hn : n < N)
    (a : ℂ) : I * cexp (-(π * I * a)) *
      (n33_P x * (-(2 * π * I) * n62_s_res x δ (a / z9_b x) n)) =
        -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
  have hb := n77_m9_Rb_ne h
  have hr : n62_s_res x δ (a / z9_b x) n =
      cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * n62_s_res x δ (1 / (2 * z9_b x)) n := by
    unfold n62_s_res
    have ha : -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (a / z9_b x) * n62_s_pt x δ (n + 1 / 2) 0 =
        -(2 * π * I * (a - 1 / 2) * (n + 1 / 2)) + (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) := by
      rw [n62_s_pt]; push_cast; field_simp; ring_nf
    rw [ha, Complex.exp_add]; ring
  have h1 := n77_m9_Jr_res_tau h hN hn
  rw [hr, ← n77_q16_phase a n]
  linear_combination (I * cexp (-(π * I * a)) *
    cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2)))) * h1

/-- The shift identity for real `x > 0`, `a ∈ ℂ`, with the `J` form of the left side. -/
theorem n77_q16_shift_r (h : n77_m9_Radm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℂ) :
    I * cexp (-(π * I * a)) * n33_P x * n29_FJ δ x (a / z9_b x) =
      cexp (n62_s_t x / 8) * (∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ) ∧
    cexp (n62_s_t x / 8) * (∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ) =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n77_m9_Rb_ne h
  set u : ℂ := a / z9_b x
  set c : ℂ := I * cexp (-(π * I * a)) * n33_P x
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      c * ∫ r : ℝ, n62_s_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n77_m9_Rcov h (n62_s_f x u), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_q16_Pbf_r h a r
    simp only [c, u]
    linear_combination (-(n62_s_eg x δ)) * this
  have hpt0 : ∀ r : ℝ, (r : ℂ) * cexp (-(δ * I)) = n62_s_pt x δ 0 r := fun r ↦ by
    simp [n62_s_pt]
  have hJ := n77_m9_RFJ_eq h u
  simp_rw [hpt0] at hJ
  refine ⟨by rw [hL, hJ], ?_⟩
  have hs := n77_m9_Jr_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (cexp (2 * π * I * a))⁻¹ ^ N := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; simp only [u]; field_simp
  have hN' : ∀ r : ℝ, n62_s_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (cexp (2 * π * I * a))⁻¹ ^ N * (n62_s_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n77_m9_Jr_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hL, hs, n77_m9_Rcov h (fun y ↦ n62_s_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : c * (2 * π * I * ∑ n ∈ Finset.range N, n62_s_res x δ u n) =
      -∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_q16_res_r h hN (Finset.mem_range.1 hn) a]; simp only [c]; ring
  have hint : c * ∫ r : ℝ, n62_s_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n77_m9_Rw_s h]
    have := n77_q16_Pbf_r h a r
    simp only [c, u]
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (cexp (2 * π * I * a))⁻¹ ^ N * hint

/-! ### The whole cut plane -/

/-- **The shift identity for complex `a`** on the cut plane (`|x| ≤ ¼`), with the cut-plane
`J = n33_FJ`. -/
theorem n77_q16_shift (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℂ) :
    I * cexp (-(π * I * a)) * n33_P x * n33_FJ x (a / z9_b x) =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hα : |arg x / 2 - δ| < π / 2 := by
    rw [abs_lt]
    constructor <;> linarith [le_abs_self (arg x / 2), neg_abs_le (arg x / 2)]
  have hb : δ < π / 2 - |arg (z9_b x)| := by
    rw [MockTheta.N54.n54_s_arg_b (slitPlane_ne_zero hx)]; exact hδ'
  rw [← (n33_eq hx hδ hb _).2]
  by_cases hi : x.im = 0
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hi h
    have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hinv : (1 / 2 : ℝ) < (x⁻¹).re := by
      have h1 : x.re ≤ 1 / 4 := (re_le_norm x).trans hx4
      rw [hxr, ← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hre]; linarith
    obtain ⟨h1, h2⟩ := n77_q16_shift_r ⟨hre, hinv, hx4, hδ, hδ', hα⟩ hN a
    rw [h1, h2]
  · obtain ⟨h1, h2⟩ := n77_q16_shift_i ⟨hi, hx4, hδ, hδ', hα⟩ hN a
    rw [h1, h2]

end MockTheta.N77
