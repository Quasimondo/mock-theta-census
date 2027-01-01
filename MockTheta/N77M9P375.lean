module

public import MockTheta.N69AProp2
public import MockTheta.N77M9G
import Mathlib.Tactic

/-!
# v276 Lemma P375 (1): the shift identity for every `a`

Notation of v276 §1 and `MockTheta.N69AProp2`: `x = b² ∈ ℂ \ (−∞, 0]`, `t = −2πix`,
`q = e^{−t}`, `z = e^{2πia}`, `C₀ = N62.n62_s_C0 x`, `1/Φ_b = N34.n34_e_iPhi x` (product formulas
for `Im x ≠ 0`, Faddeev's integral for `x > 0`), the contour `Γ_γ: s = r·e^{−iγ}` with
`γ = arg x/2 + δ`, `α = arg x/2 − δ` (every admissible pair `(α, γ)` with `γ − α = 2δ` is of
this form), `w = i·t·s`, `τₙ = N43.n43_tau n`, `D_N = N43.n43_D t w N`.

* `n77_m9_H x a s = i·C₀·e^{−πia}·e^{ts²/2 + 2πas}/(Φ_b(bs)(1 + e^{2πs}))` (the `J` integrand
  `H_a`), `n77_m9_Ht x a s` (the `J − I` integrand `H̃_a`), `n77_m9_Ht_eq`: `H̃_a = H_{a+1}`;
* `n77_m9_shift`: `e^{t/8}∫_Γ H_a = Σ_{n<N}(−z^{−n−1})τₙ(t) + z^{−N}e^{t/8}∫_Γ H_a·D_N` under the
  condition `(N − ½)|t|cos γ < π cos α` (`N69.n69_a_cond`), from the shift of the line of the
  kernel integral in `y = bs` (`N69.n69_a_r_shift_y`, `N69.n69_a_i_shift_y`, which hold for every
  `u`, here `u = a/b`);
* `n77_m9_lemP375_one` (tagged), `n77_m9_lemP375` (tagged: parts (1) and (2)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N62
  MockTheta.N67 MockTheta.N69

variable {x : ℂ} {δ : ℝ}

/-- `H_a(s) = i·C₀·e^{−πia}·e^{ts²/2 + 2πas}·(1/Φ_b)(bs)/(1 + e^{2πs})`. -/
def n77_m9_H (x : ℂ) (a : ℝ) (s : ℂ) : ℂ :=
  I * n62_s_C0 x * cexp (-(π * I * a)) * cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s) *
    n34_e_iPhi x (z9_b x * s) / (1 + cexp (2 * π * s))

/-- `H̃_a(s) = −i·C₀·e^{−πia}·e^{ts²/2 + 2πas}·(1/Φ_b)(bs)·e^{2πs}/(1 + e^{2πs})`. -/
def n77_m9_Ht (x : ℂ) (a : ℝ) (s : ℂ) : ℂ :=
  -(I * n62_s_C0 x * cexp (-(π * I * a))) * cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s) *
    n34_e_iPhi x (z9_b x * s) * (cexp (2 * π * s) / (1 + cexp (2 * π * s)))

/-- `H̃_a = H_{a+1}`. -/
lemma n77_m9_Ht_eq (x : ℂ) (a : ℝ) (s : ℂ) : n77_m9_Ht x a s = n77_m9_H x (a + 1) s := by
  unfold n77_m9_Ht n77_m9_H
  have e1 : cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) = -cexp (-(π * I * a)) := by
    rw [show -(π * I * ((a + 1 : ℝ) : ℂ)) = -(π * I * a) + -(π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring
  have e2 : cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * ((a + 1 : ℝ) : ℂ) * s) =
      cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s) * cexp (2 * π * s) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]
  ring

/-- The phase of the residues: `i·e^{−πia}·e^{−2πi(a−½)(n+½)}·(−1)ⁿ = −z^{−n−1}`. -/
lemma n77_m9_phase (a : ℝ) (n : ℕ) :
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

/-- `i·e^{−πia}·P·b·f_{a/b}(bs) = e^{t/8}·H_a(s)`. -/
lemma n77_m9_Pbf_i (h : n67_a_adm x δ) (a : ℝ) (s : ℂ) :
    I * cexp (-(π * I * a)) * (n33_P x * z9_b x * n67_a_f x ((a : ℂ) / z9_b x) (z9_b x * s)) =
      cexp (n62_s_t x / 8) * n77_m9_H x a s := by
  have hb := n67_a_b_ne h
  have hb2 := n67_a_b_sq h
  rw [n62_s_P_mul_b (n67_a_x_ne h)]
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
lemma n77_m9_res_i (h : n67_a_adm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ} (hn : n < N)
    (a : ℝ) : I * cexp (-(π * I * a)) *
      (n33_P x * (-(2 * π * I) * n67_a_res x δ ((a : ℂ) / z9_b x) n)) =
        -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
  have hb := n67_a_b_ne h
  have hr : n67_a_res x δ ((a : ℂ) / z9_b x) n =
      cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * n67_a_res x δ (1 / (2 * z9_b x)) n := by
    unfold n67_a_res
    have ha : -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * ((a : ℂ) / z9_b x) * n62_s_pt x δ (n + 1 / 2) 0 =
        -(2 * π * I * (a - 1 / 2) * (n + 1 / 2)) + (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) := by
      rw [n62_s_pt]; push_cast; field_simp; ring_nf
    rw [ha, Complex.exp_add]; ring
  have h1 := n69_a_i_res_tau h hN hn
  rw [hr, ← n77_m9_phase a n]
  linear_combination (I * cexp (-(π * I * a)) *
    cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2)))) * h1

/-- **Lemma P375 (1)** for `Im x ≠ 0`. -/
theorem n77_m9_shift_i (h : n67_a_adm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n67_a_b_ne h
  set u : ℂ := (a : ℂ) / z9_b x
  set c : ℂ := I * cexp (-(π * I * a)) * n33_P x
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      c * ∫ r : ℝ, n67_a_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n67_a_cov h (n67_a_f x u), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_m9_Pbf_i h a (r * n62_s_eg x δ)
    simp only [c, u]
    linear_combination (-(n62_s_eg x δ)) * this
  have hs := n69_a_i_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (cexp (2 * π * I * a))⁻¹ ^ N := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; simp only [u]; field_simp
  have hN' : ∀ r : ℝ, n67_a_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (cexp (2 * π * I * a))⁻¹ ^ N * (n67_a_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n69_a_i_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hL, hs, n67_a_cov h (fun y ↦ n67_a_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : c * (2 * π * I * ∑ n ∈ Finset.range N, n67_a_res x δ u n) =
      -∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_m9_res_i h hN (Finset.mem_range.1 hn) a]; simp only [c]; ring
  have hint : c * ∫ r : ℝ, n67_a_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n67_a_w_s h]
    have := n77_m9_Pbf_i h a (r * n62_s_eg x δ)
    simp only [c, u]
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (cexp (2 * π * I * a))⁻¹ ^ N * hint

/-! ### The case `x > 0` -/

/-- On the line, `i·e^{−πia}·P·b·f_{a/b}(bs) = e^{t/8}·H_a(s)` (with Faddeev's `Ψ` in `f`). -/
lemma n77_m9_Pbf_r (h : n62_s_adm x δ) (a : ℝ) (r : ℝ) :
    I * cexp (-(π * I * a)) * (n33_P x * z9_b x *
      n62_s_f x ((a : ℂ) / z9_b x) (z9_b x * (r * n62_s_eg x δ))) =
      cexp (n62_s_t x / 8) * n77_m9_H x a (r * n62_s_eg x δ) := by
  have hb := n62_s_b_ne h
  have hb2 := n29_b_sq h.1
  have hy : z9_b x * (r * n62_s_eg x δ) = ((‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-(δ * I)) := by
    rw [show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring, n62_s_b_eg h]
    push_cast; ring
  have hg := n29_good_line h.1 h.2.2.2.1 (n62_s_dadm h) (‖z9_b x‖ * r)
  rw [← hy] at hg
  have hPsi := n34_e_iPhi_eq_Psi h.1 (c := 1 / 2) (by norm_num) (by norm_num) h.2.1 hg
  rw [n62_s_P_mul_b (n62_s_x_ne h)]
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

lemma n77_m9_res_r (h : n62_s_adm x δ) {N : ℕ} (hN : n69_a_cond x δ N) {n : ℕ} (hn : n < N)
    (a : ℝ) : I * cexp (-(π * I * a)) *
      (n33_P x * (-(2 * π * I) * n62_s_res x δ ((a : ℂ) / z9_b x) n)) =
        -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
  have hb := n62_s_b_ne h
  have hr : n62_s_res x δ ((a : ℂ) / z9_b x) n =
      cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2))) * n62_s_res x δ (1 / (2 * z9_b x)) n := by
    unfold n62_s_res
    have ha : -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * ((a : ℂ) / z9_b x) * n62_s_pt x δ (n + 1 / 2) 0 =
        -(2 * π * I * (a - 1 / 2) * (n + 1 / 2)) + (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) := by
      rw [n62_s_pt]; push_cast; field_simp; ring_nf
    rw [ha, Complex.exp_add]; ring
  have h1 := n69_a_r_res_tau h hN hn
  rw [hr, ← n77_m9_phase a n]
  linear_combination (I * cexp (-(π * I * a)) *
    cexp (-(2 * π * I * (a - 1 / 2) * (n + 1 / 2)))) * h1

/-- **Lemma P375 (1)** for real `x > 0`. -/
theorem n77_m9_shift_r (h : n62_s_adm x δ) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n62_s_b_ne h
  set u : ℂ := (a : ℂ) / z9_b x
  set c : ℂ := I * cexp (-(π * I * a)) * n33_P x
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      c * ∫ r : ℝ, n62_s_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n62_s_cov h (n62_s_f x u), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_m9_Pbf_r h a r
    simp only [c, u]
    linear_combination (-(n62_s_eg x δ)) * this
  have hs := n69_a_r_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (cexp (2 * π * I * a))⁻¹ ^ N := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; simp only [u]; field_simp
  have hN' : ∀ r : ℝ, n62_s_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (cexp (2 * π * I * a))⁻¹ ^ N * (n62_s_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n69_a_r_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hL, hs, n62_s_cov h (fun y ↦ n62_s_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : c * (2 * π * I * ∑ n ∈ Finset.range N, n62_s_res x δ u n) =
      -∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n77_m9_res_r h hN (Finset.mem_range.1 hn) a]; simp only [c]; ring
  have hint : c * ∫ r : ℝ, n62_s_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n62_s_w_s h]
    have := n77_m9_Pbf_r h a r
    simp only [c, u]
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (cexp (2 * π * I * a))⁻¹ ^ N * hint

/-! ### The whole cut plane -/

/-- **Lemma P375 (1)**: for every real `a`, both integrands, and every `N` with
`(N − ½)|t|cos γ < π cos α`. -/
theorem n77_m9_shift (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (hα : |arg x / 2 - δ| ≤ 7 * π / 18) {N : ℕ}
    (hN : n69_a_cond x δ N) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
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
    exact n77_m9_shift_r ⟨hre, hinv, hx4, hδ, hδ', hα⟩ hN a
  · exact n77_m9_shift_i ⟨hi, hx4, hδ, hδ', hα⟩ hN a

/-- **v276 Lemma P375 (1)** (the shift identity): for `x = b²` in the cut plane, every real `a`
(`z = e^{2πia}`), every admissible contour `Γ_γ` (`γ = arg x/2 + δ`, `α = arg x/2 − δ`) and every
`N` with `(N − ½)|t|cos γ < π cos α`,
`e^{t/8}∫_Γ H_a = Σ_{n<N}(−z^{−n−1})τₙ(t) + z^{−N}·e^{t/8}∫_Γ H_a·D_N`, and the same with `H̃_a`
in place of `H_a`.

Scope: `|x| ≤ ¼` and `|α| ≤ 70°` (the text: every admissible `(α, γ)`, i.e. `|α| < 90°`, and
every `t`); `1/Φ_b = n34_e_iPhi`; the integrals are `∫ H(r·e^{−iγ})·e^{−iγ} dr`. The `H̃_a`
version is the `H_a` version at `a + 1` (`n77_m9_Ht_eq`).
[formalises: v276 Lemma P375 (1 for |x| ≤ 1/4 and |α| ≤ 70°)] -/
theorem n77_m9_lemP375_one (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (hα : |arg x / 2 - δ| ≤ 7 * π / 18) {N : ℕ}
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
  refine ⟨n77_m9_shift hx hx4 hδ hδ' hα hN a, ?_⟩
  have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
    rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp_rw [n77_m9_Ht_eq]
  have := n77_m9_shift hx hx4 hδ hδ' hα hN (a + 1)
  rwa [hz] at this

end MockTheta.N77
