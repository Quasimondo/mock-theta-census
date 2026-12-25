module

public import MockTheta.N62SShift
public import MockTheta.N62SHalf
import Mathlib.Tactic

/-!
# v17 Proposition 2 (the shift identity)

Notation of `MockTheta.N62SDefs` and `MockTheta.N62SShift`: `x` with `n62_s_adm x δ`,
`b = z9_b x`, `t = −2πix`, `q = e^{−t}`, `γ = arg x/2 + δ`, the contour `Γ: s = r·e^{−iγ}`,
`w = i·t·s`, `H = n62_s_H x`, `H₀ = n62_s_H0 x`, `τₙ = n43_tau n`, `τ⁰ₙ = n43_tau0 n`,
`D_N = n43_D t w N`, `P = n33_P x`, `J(u) = n29_FJ δ x u`.

* `n62_s_res_tau`, `n62_s_res_tau0`: `P·(−2πi)·Res_{y_n} = (−1)ⁿτₙ` at `u = 1/(2b)` and
  `P·q^{1/2}·(−2πi)·Res_{y_n} = (−1)ⁿτ⁰ₙ` at `u = b + 1/(2b)` (from `Φ_b(−ib/2) = 2C₀`,
  `n62_s_Psi_half`, and the functional equation `n62_s_Psi_shift_iter`);
* `n62_s_f_shift`: `f_u(y − iNb) = e^{−2πiuNb}·f_u(y)·D_N(2πby)` on the line `e^{−iδ}ℝ`;
* `n62_s_prop2`, `n62_s_prop2_zero`: **Proposition 2** for the `ψ₁*` and the `ψ₀*` integral.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-! ### The residues -/

lemma n62_s_prod_exp (t : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + cexp (t * ((j : ℂ) + 1))) =
      cexp (t * ((n : ℂ) * (n + 1) / 2)) * n43_poch t n := by
  induction n with
  | zero => simp [n43_poch]
  | succ n ih =>
    have e : 1 + cexp (t * ((n : ℂ) + 1)) =
        cexp (t * ((n : ℂ) + 1)) * (1 + cexp (-(((n : ℂ) + 1) * t))) := by
      rw [mul_one_add, ← Complex.exp_add, show t * ((n : ℂ) + 1) +
        -(((n : ℂ) + 1) * t) = 0 by ring, Complex.exp_zero, add_comm]
    have e2 : cexp (t * ((n : ℂ) * (n + 1) / 2)) * cexp (t * ((n : ℂ) + 1)) =
        cexp (t * (((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) + 1) / 2)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Finset.prod_range_succ, ih]
    unfold n43_poch
    rw [Finset.prod_range_succ, e, ← e2]
    push_cast; ring

lemma n62_s_fac_ne {t : ℂ} {N : ℕ} (hN : N * ‖t‖ ≤ 1) {j : ℕ} (hj : j < N) :
    1 + cexp (t * ((j : ℂ) + 1)) ≠ 0 := by
  have h := n43_one_add_exp_ne (u := -(t * ((j : ℂ) + 1))) (by
    rw [norm_neg, norm_mul, mul_comm]
    have : ‖(j : ℂ) + 1‖ ≤ N := by
      rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast hj
    have := Real.pi_gt_three
    nlinarith [norm_nonneg t])
  rwa [neg_neg] at h

lemma n62_s_pt_half (n : ℕ) :
    n62_s_pt x δ (n + 1 / 2) 0 = -(I * z9_b x / 2) - I * n * z9_b x := by
  rw [n62_s_pt]; push_cast; ring

/-- `Ψ(y_n)·Π_{j<n}(1 + e^{t(j+1)}) = Ψ(−ib/2)`. -/
lemma n62_s_Psi_pole (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) {n : ℕ}
    (hn : n < N) :
    n62_s_Psi x (n62_s_pt x δ (n + 1 / 2) 0) *
      ∏ j ∈ Finset.range n, (1 + cexp (n62_s_t x * ((j : ℂ) + 1))) =
        n62_s_Psi x (-(I * z9_b x / 2)) := by
  have hb2 := n29_b_sq h.1
  have hit := n62_s_Psi_shift_iter (c := 1 / 2) h.1 (by
    have := h.2.2.1
    have := Complex.re_le_norm x
    linarith) (by norm_num) (by norm_num) h.2.1 (y := -(I * z9_b x / 2)) n (fun j hj ↦ by
      have := n62_s_good_strip h hN (l := j + 1 / 2) (by
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
        linarith) 0
      rwa [n62_s_pt_half] at this)
  rw [n62_s_pt_half]
  unfold n62_s_Psi
  rw [← hit]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 2
  unfold n29_w n62_s_t
  linear_combination (π * I) * hb2

/-- The exponential factor at the pole: `e^{−πiy_n² + πy_n/b}`. -/
lemma n62_s_E_pole (h : n62_s_adm x δ) (n : ℕ) :
    cexp (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) =
      cexp (-(n62_s_t x * ((n : ℂ) * (n + 1) / 2))) * cexp (-(n62_s_t x / 8)) *
        (cexp (-(π * I / 2)) * cexp (-(π * I)) ^ n) := by
  have hb := n62_s_b_ne h
  have hb2 := n29_b_sq h.1
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hbb : (1 / (2 * z9_b x)) * z9_b x = 1 / 2 := by field_simp
  have hpt2 : n62_s_pt x δ (n + 1 / 2) 0 ^ 2 = -(((n : ℂ) + 1 / 2) ^ 2 * x) := by
    rw [n62_s_pt]; push_cast; ring_nf; rw [I_sq, hb2]; ring
  rw [hpt2, n62_s_pt, n62_s_t]
  push_cast
  linear_combination (-(2 * π * I * ((n : ℂ) + 1 / 2))) * hbb

/-- **The residues, `ψ₁*`**: `P·(−2πi)·Res_{y_n} f_{1/(2b)} = (−1)ⁿτₙ(t)`. -/
theorem n62_s_res_tau (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) {n : ℕ}
    (hn : n < N) :
    n33_P x * (-(2 * π * I) * n62_s_res x δ (1 / (2 * z9_b x)) n) =
      (-1) ^ n * n43_tau n (n62_s_t x) := by
  have hb := n62_s_b_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hP := n62_s_Psi_pole h hN hn
  have hhalf := n62_s_Psi_half h.1 h.2.1
  rw [n62_s_prod_exp] at hP
  set T := n62_s_t x
  have hnT : (n : ℝ) * ‖T‖ < π := by
    have : (n : ℝ) ≤ N := by exact_mod_cast hn.le
    have := Real.pi_gt_three
    nlinarith [norm_nonneg T]
  have hpoch := n43_poch_ne hnT
  set c := cexp (T * ((n : ℂ) * (n + 1) / 2))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  set a := cexp (T / 8)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (-(T * ((n : ℂ) * (n + 1) / 2))) = c⁻¹ := by rw [Complex.exp_neg]
  have e2 : cexp (-(T / 8)) = a⁻¹ := by rw [Complex.exp_neg]
  have e3 : cexp (-(π * I / 2)) = -I := by
    rw [show -(π * I / 2) = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have e4 : cexp (-(π * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have e5 : n43_tau n T = c⁻¹ * c⁻¹ / (2 * n43_poch T n) := by
    rw [n43_tau, ← e1, ← Complex.exp_add]; congr 2; ring
  have hC0 : n62_s_C0 x ≠ 0 := by
    have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    unfold n62_s_C0
    exact div_ne_zero (Complex.exp_ne_zero _) hs
  have hPb : n33_P x * z9_b x ≠ 0 := by
    rw [n62_s_P_mul_b (n62_s_x_ne h)]
    exact mul_ne_zero hC0 ha
  have hy0 : n62_s_Psi x (-(I * z9_b x / 2)) = a / 2 / (n33_P x * z9_b x) := by
    rw [eq_div_iff hPb, ← hhalf]; ring
  have hPsi : n62_s_Psi x (n62_s_pt x δ (n + 1 / 2) 0) =
      n62_s_Psi x (-(I * z9_b x / 2)) / (c * n43_poch T n) :=
    eq_div_of_mul_eq (mul_ne_zero hc hpoch) hP
  rw [n62_s_res, n62_s_E_pole h, e1, e2, e3, e4, hPsi, hy0, e5]
  have hP0 : n33_P x ≠ 0 := left_ne_zero_of_mul hPb
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- **The residues, `ψ₀*`**: `P·q^{1/2}·(−2πi)·Res_{y_n} f_{b + 1/(2b)} = (−1)ⁿτ⁰ₙ(t)`. -/
theorem n62_s_res_tau0 (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) {n : ℕ}
    (hn : n < N) :
    n33_P x * QSeries.Modular.qOf (x / 2) *
        (-(2 * π * I) * n62_s_res x δ (z9_b x + 1 / (2 * z9_b x)) n) =
      (-1) ^ n * n43_tau0 n (n62_s_t x) := by
  have hb2 := n29_b_sq h.1
  have hr : n62_s_res x δ (z9_b x + 1 / (2 * z9_b x)) n =
      cexp (2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0) *
        n62_s_res x δ (1 / (2 * z9_b x)) n := by
    unfold n62_s_res
    rw [show -(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (z9_b x + 1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0 =
        (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
          2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) +
        2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0 by ring, Complex.exp_add]
    ring
  have hE : QSeries.Modular.qOf (x / 2) * cexp (2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0) =
      cexp (n62_s_t x * n) := by
    rw [QSeries.Modular.qOf, ← Complex.exp_add]
    congr 1
    rw [n62_s_pt, n62_s_t]; push_cast; ring_nf; rw [hb2]; ring
  have h1 := n62_s_res_tau h hN hn
  have e : n43_tau0 n (n62_s_t x) = cexp (n62_s_t x * n) * n43_tau n (n62_s_t x) := by
    rw [n43_tau0, n43_tau, mul_div_assoc', ← Complex.exp_add]; congr 2; ring
  rw [hr, e, ← hE]
  linear_combination (QSeries.Modular.qOf (x / 2) *
    cexp (2 * π * z9_b x * n62_s_pt x δ (n + 1 / 2) 0)) * h1

/-! ### The transformation `H(s − iN) = (−1)^N·H(s)·D_N(w)` -/

lemma n62_s_D_mul (t w : ℂ) (N : ℕ)
    (hne : ∀ j < N, 1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2)) ≠ 0) :
    n43_D t w N * ∏ j ∈ Finset.range N, (1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2))) =
      cexp (-(N * w + t * N ^ 2 / 2)) := by
  induction N with
  | zero => simp [n43_D]
  | succ N ih =>
    rw [n43_D, Finset.prod_range_succ, Finset.prod_range_succ, ← n43_D]
    set ω := w + t * ((N : ℂ) + 1 - 1 / 2)
    have h1 := hne N (by omega)
    have h2 := n43_one_add_exp_neg_ne h1
    have hg : n43_g (cexp (-ω)) * (1 + cexp ω) = cexp (-ω) := by
      unfold n43_g
      have : cexp (-ω) * cexp ω = 1 := by rw [← Complex.exp_add]; simp
      rw [div_mul_eq_mul_div, div_eq_iff h2]
      linear_combination (cexp (-ω)) * this
    rw [show n43_D t w N * n43_g (cexp (-ω)) *
        ((∏ j ∈ Finset.range N, (1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2)))) * (1 + cexp ω)) =
        (n43_D t w N * ∏ j ∈ Finset.range N, (1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2)))) *
          (n43_g (cexp (-ω)) * (1 + cexp ω)) by ring,
      ih fun j hj ↦ hne j (by omega), hg, ← Complex.exp_add]
    congr 1; simp only [ω]; push_cast; ring

/-- `w = 2πb·r·e^{−iδ}` lies on the line `e^{iα}ℝ`: `w·e^{−iα} = 2πr|b|`. -/
lemma n62_s_w_line (h : n62_s_adm x δ) (r : ℝ) :
    n29_w x (n62_s_pt x δ 0 r) * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) =
      ((2 * π * r * ‖z9_b x‖ : ℝ) : ℂ) := by
  unfold n29_w n62_s_pt
  conv_lhs => rw [n62_s_b_eq h]
  push_cast
  rw [show 2 * π * (‖z9_b x‖ * cexp ((arg x / 2 : ℂ) * I)) * (-(I * 0 * (‖z9_b x‖ *
      cexp ((arg x / 2 : ℂ) * I))) + r * cexp (-(δ * I))) * cexp (-((arg x / 2 - δ) * I)) =
      2 * π * r * ‖z9_b x‖ * (cexp ((arg x / 2 : ℂ) * I) * cexp (-(δ * I)) *
        cexp (-((arg x / 2 - δ) * I))) by ring, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (arg x / 2 : ℂ) * I + -(δ * I) + -((arg x / 2 - δ) * I) = 0 by ring,
    Complex.exp_zero, mul_one]

/-- The factors `1 + e^{ωⱼ}`, `ωⱼ = w + t(j − ½)`, do not vanish on the line when `N|t| ≤ 1`. -/
lemma n62_s_fac_ne2 (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) (r : ℝ) {j : ℕ}
    (hj : j < N) :
    1 + cexp (n29_w x (n62_s_pt x δ 0 r) + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) ≠ 0 := by
  intro h0
  set α : ℝ := arg x / 2 - δ
  set τ := n62_s_t x * ((j : ℂ) + 1 - 1 / 2)
  have hpi := Real.pi_pos
  have h1 : cexp (n29_w x (n62_s_pt x δ 0 r) + τ - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right h0, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hω : n29_w x (n62_s_pt x δ 0 r) + τ = π * I * (2 * k + 1) := by linear_combination hk
  have h2 : ((n29_w x (n62_s_pt x δ 0 r) + τ) * cexp (-((α : ℂ) * I))).im =
      (π * I * (2 * k + 1) * cexp (-((α : ℂ) * I))).im := by rw [hω]
  rw [add_mul, add_im, n62_s_w_line h r, ofReal_im, zero_add] at h2
  have e3 : (π * I * (2 * k + 1) * cexp (-((α : ℂ) * I))).im =
      π * (2 * k + 1) * Real.cos α := by
    rw [show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [mul_im, mul_re, Real.cos_neg, Real.sin_neg, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]
  rw [e3] at h2
  have hτ : ‖τ‖ < 1 := by
    simp only [τ]
    rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (j : ℝ) + 1 / 2 < N := by
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      linarith
    have ht0 : 0 < ‖n62_s_t x‖ := by
      rw [n62_s_norm_t]; have := norm_pos_iff.2 (n62_s_x_ne h); positivity
    nlinarith
  have hb : |(τ * cexp (-((α : ℂ) * I))).im| < 1 := by
    refine lt_of_le_of_lt (Complex.abs_im_le_norm _) ?_
    rw [norm_mul, show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hτ
  rw [h2] at hb
  have hca := n62_s_cos_alpha h
  have hc0 : 0 < Real.cos α := by
    by_contra hc; push_neg at hc; nlinarith
  have hk1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    rcases le_or_gt 0 k with hk0 | hk0
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      rw [abs_of_pos (by linarith)]; linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  rw [abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hc0] at hb
  nlinarith

/-- **The transformation on the line**: `f_u(y − iNb) = e^{−2πiuNb}·f_u(y)·D_N(2πby)` for
`y = r·e^{−iδ}` (with `N|t| ≤ 1`). -/
theorem n62_s_f_shift (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) (u : ℂ) (r : ℝ) :
    n62_s_f x u (n62_s_pt x δ N r) = cexp (-(2 * π * I * u * N * z9_b x)) *
      n62_s_f x u (n62_s_pt x δ 0 r) * n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N := by
  have hb := n62_s_b_ne h
  have hb2 := n29_b_sq h.1
  set y := n62_s_pt x δ 0 r
  set w := n29_w x y
  set T := n62_s_t x
  have hyN : ∀ l : ℕ, n62_s_pt x δ l r = y - I * l * z9_b x := fun l ↦ by
    simp only [y, n62_s_pt]; push_cast; ring
  have hit := n62_s_Psi_shift_iter (c := 1 / 2) h.1 (by
    have := h.2.2.1
    have := Complex.re_le_norm x
    linarith) (by norm_num) (by norm_num) h.2.1 (y := y) N (fun j hj ↦ by
      rw [← hyN]; exact n62_s_good_strip h hN (by exact_mod_cast hj) r)
  have hfac : ∀ j : ℕ, n29_w x y - π * I * x * (2 * j + 1) = w + T * ((j : ℂ) + 1 - 1 / 2) :=
    fun j ↦ by simp only [w, T, n62_s_t]; ring
  simp only [hfac] at hit
  set PP := ∏ j ∈ Finset.range N, (1 + cexp (w + T * ((j : ℂ) + 1 - 1 / 2)))
  have hPP : PP ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj ↦
    n62_s_fac_ne2 h hN r (Finset.mem_range.1 hj)
  have hD : n43_D T w N * PP = cexp (-(N * w + T * N ^ 2 / 2)) :=
    n62_s_D_mul T w N fun j hj ↦ n62_s_fac_ne2 h hN r hj
  have hE : cexp (-(π * I * (y - I * N * z9_b x) ^ 2) + 2 * π * u * (y - I * N * z9_b x)) =
      cexp (-(π * I * y ^ 2) + 2 * π * u * y) * cexp (-(N * w + T * N ^ 2 / 2)) *
        cexp (-(2 * π * I * u * N * z9_b x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [w, T, n29_w, n62_s_t]
    have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    ring_nf
    rw [hI3, I_sq, hb2]; ring
  have hK : cexp (2 * π * (y - I * N * z9_b x) / z9_b x) = cexp (2 * π * y / z9_b x) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-N, ?_⟩
    field_simp; push_cast; ring
  clear_value PP
  rw [hyN N]
  unfold n62_s_f n62_s_Psi at *
  rw [hE, hK, ← hD]
  have hPsi : n29_Psi x (1 / 2) (y - I * N * z9_b x) = n29_Psi x (1 / 2) y / PP :=
    eq_div_of_mul_eq hPP hit
  rw [hPsi]
  field_simp

/-! ### From the variable `y` to the variable `s = y/b` -/

/-- `e^{−iγ}`, the direction of the contour `Γ`. -/
abbrev n62_s_eg (x : ℂ) (δ : ℝ) : ℂ := cexp (-(n62_s_gam x δ * I))

lemma n62_s_b_eg (h : n62_s_adm x δ) :
    z9_b x * n62_s_eg x δ = ((‖z9_b x‖ : ℝ) : ℂ) * cexp (-(δ * I)) := by
  conv_lhs => rw [n62_s_b_eq h]
  rw [n62_s_eg, n62_s_gam, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n62_s_pt_s (h : n62_s_adm x δ) (r : ℝ) :
    n62_s_pt x δ 0 (‖z9_b x‖ * r) = z9_b x * (r * n62_s_eg x δ) := by
  rw [n62_s_pt, show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring,
    n62_s_b_eg h]
  push_cast; ring

lemma n62_s_w_s (h : n62_s_adm x δ) (s : ℂ) :
    n29_w x (z9_b x * s) = I * n62_s_t x * s := by
  have hb2 := n29_b_sq h.1
  unfold n29_w n62_s_t
  rw [show 2 * π * z9_b x * (z9_b x * s) = 2 * π * (z9_b x ^ 2) * s by ring, hb2]
  ring_nf; rw [I_sq]; ring

/-- `e^{πs}/(1 + e^{2πs}) = 1/(2 cosh πs)`. -/
lemma n62_s_ker_cosh (s : ℂ) :
    cexp (π * s) / (1 + cexp (2 * π * s)) = 1 / (2 * Complex.cosh (π * s)) := by
  have h1 : cexp (2 * π * s) = cexp (π * s) * cexp (π * s) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : 2 * Complex.cosh (π * s) = cexp (π * s) + cexp (-(π * s)) := by
    rw [Complex.cosh]; ring
  have h3 : cexp (π * s) * cexp (-(π * s)) = 1 := by rw [← Complex.exp_add]; simp
  have he : cexp (π * s) ≠ 0 := Complex.exp_ne_zero _
  have key : 1 + cexp (π * s) * cexp (π * s) =
      cexp (π * s) * (cexp (π * s) + cexp (-(π * s))) := by linear_combination (-1 : ℂ) * h3
  rw [h2, h1, key, div_mul_cancel_left₀ he, one_div]

/-- `P·b·f_{1/(2b)}(bs) = e^{t/8}·H(s)`. -/
lemma n62_s_Pbf (h : n62_s_adm x δ) (s : ℂ) :
    n33_P x * z9_b x * n62_s_f x (1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (n62_s_t x / 8) * n62_s_H x s := by
  have hb := n62_s_b_ne h
  have hb2 := n29_b_sq h.1
  rw [n62_s_P_mul_b (n62_s_x_ne h)]
  unfold n62_s_f n62_s_H
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + π * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2, Complex.exp_add]
  have hk := n62_s_ker_cosh s
  calc n62_s_C0 x * cexp (n62_s_t x / 8) *
        (cexp (n62_s_t x * s ^ 2 / 2) * cexp (π * s) * n62_s_Psi x (z9_b x * s) /
          (1 + cexp (2 * π * s)))
      = cexp (n62_s_t x / 8) * (n62_s_C0 x * cexp (n62_s_t x * s ^ 2 / 2) *
          n62_s_Psi x (z9_b x * s)) * (cexp (π * s) / (1 + cexp (2 * π * s))) := by ring
    _ = _ := by rw [hk]; ring

/-- `P·q^{1/2}·b·f_{b + 1/(2b)}(bs) = e^{t/8 − t/2}·H₀(s)`. -/
lemma n62_s_Pbf0 (h : n62_s_adm x δ) (s : ℂ) :
    n33_P x * QSeries.Modular.qOf (x / 2) * z9_b x *
        n62_s_f x (z9_b x + 1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (n62_s_t x / 8 - n62_s_t x / 2) * n62_s_H0 x s := by
  have hb2 := n29_b_sq h.1
  have e1 : n62_s_f x (z9_b x + 1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (I * n62_s_t x * s) * n62_s_f x (1 / (2 * z9_b x)) (z9_b x * s) := by
    unfold n62_s_f
    rw [show -(π * I * (z9_b x * s) ^ 2) + 2 * π * (z9_b x + 1 / (2 * z9_b x)) * (z9_b x * s) =
        (-(π * I * (z9_b x * s) ^ 2) + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s)) +
          I * n62_s_t x * s by
      unfold n62_s_t
      rw [show 2 * π * (z9_b x + 1 / (2 * z9_b x)) * (z9_b x * s) =
        2 * π * (z9_b x ^ 2) * s + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s) by ring, hb2]
      ring_nf; rw [I_sq]; ring, Complex.exp_add]
    ring
  have e2 : QSeries.Modular.qOf (x / 2) = cexp (-(n62_s_t x / 2)) := by
    rw [QSeries.Modular.qOf, n62_s_t]; congr 1; ring
  rw [e1, e2, n62_s_H0, sub_eq_add_neg, Complex.exp_add]
  have := n62_s_Pbf h s
  linear_combination (cexp (-(n62_s_t x / 2)) * cexp (I * n62_s_t x * s)) * this

/-- The change of variables `r = |b|·r′`: `∫ F(r·e^{−iδ}) e^{−iδ} dr = ∫ F(b·s)·b·e^{−iγ} dr′`,
`s = r′·e^{−iγ}`. -/
lemma n62_s_cov (h : n62_s_adm x δ) (F : ℂ → ℂ) :
    (∫ r : ℝ, F (n62_s_pt x δ 0 r) * cexp (-(δ * I))) =
      ∫ r : ℝ, F (z9_b x * (r * n62_s_eg x δ)) * (z9_b x * n62_s_eg x δ) := by
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 (n62_s_b_ne h)
  have hc := Measure.integral_comp_mul_left
    (fun r : ℝ ↦ F (n62_s_pt x δ 0 r) * cexp (-(δ * I))) ‖z9_b x‖
  rw [abs_of_pos (inv_pos.2 hbn), Complex.real_smul] at hc
  have e : ∀ r : ℝ, F (z9_b x * (r * n62_s_eg x δ)) * (z9_b x * n62_s_eg x δ) =
      ((‖z9_b x‖ : ℝ) : ℂ) * (F (n62_s_pt x δ 0 (‖z9_b x‖ * r)) * cexp (-(δ * I))) := by
    intro r; rw [n62_s_pt_s h, n62_s_b_eg h]; ring
  simp_rw [e]
  rw [integral_const_mul, hc]
  push_cast
  field_simp
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hbn.ne')]
  simp_rw [mul_comm (cexp (-(↑δ * I)))]

/-- **v17 Proposition 2 (the shift identity), `ψ₁*`**: for `N|t| ≤ 1`,
`P·J(1/(2b)) = Σ_{n<N} (−1)ⁿτₙ(t) + R_N`, `R_N = (−1)^N·e^{t/8}·∫_Γ H(s)·D_N(w) ds`. -/
theorem n62_s_prop2 (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8) * ∫ r : ℝ, n62_s_H x (r * n62_s_eg x δ) *
          n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n62_s_b_ne h
  set u := 1 / (2 * z9_b x)
  have hJ := n62_s_FJ_eq h u
  have hpt0 : ∀ r : ℝ, (r : ℂ) * cexp (-(δ * I)) = n62_s_pt x δ 0 r := fun r ↦ by
    simp [n62_s_pt]
  simp_rw [hpt0] at hJ
  have hs := n62_s_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (-1) ^ N := by
    rw [show -(2 * π * I * u * N * z9_b x) = N * (-(π * I)) by simp only [u]; field_simp,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hN' : ∀ r : ℝ, n62_s_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      (-1) ^ N * (n62_s_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n62_s_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hJ, hs, n62_s_cov h (fun y ↦ n62_s_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : n33_P x * (2 * π * I * ∑ n ∈ Finset.range N, n62_s_res x δ u n) =
      -∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n62_s_res_tau h hN (Finset.mem_range.1 hn)]; ring
  have hint : n33_P x * ∫ r : ℝ, n62_s_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8) * ∫ r : ℝ, n62_s_H x (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n62_s_w_s h]
    have := n62_s_Pbf h (r * n62_s_eg x δ)
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + (-1) ^ N * hint

/-- **v17 Proposition 2, `ψ₀*`**: `P·q^{1/2}·J(b + 1/(2b)) = Σ_{n<N} (−1)ⁿτ⁰ₙ(t) + R⁰_N`,
`R⁰_N = (−1)^N·e^{t/8 − t/2}·q^{−N}·∫_Γ H₀(s)·D_N(w) ds`. -/
theorem n62_s_prop2_zero (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          ∫ r : ℝ, n62_s_H0 x (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hb := n62_s_b_ne h
  have hb2 := n29_b_sq h.1
  set u := z9_b x + 1 / (2 * z9_b x)
  set Q := QSeries.Modular.qOf (x / 2)
  have hJ := n62_s_FJ_eq h u
  have hpt0 : ∀ r : ℝ, (r : ℂ) * cexp (-(δ * I)) = n62_s_pt x δ 0 r := fun r ↦ by
    simp [n62_s_pt]
  simp_rw [hpt0] at hJ
  have hs := n62_s_shift_y h u hN
  have hsign : cexp (-(2 * π * I * u * N * z9_b x)) = (-1) ^ N * cexp (n62_s_t x * N) := by
    rw [show -(2 * π * I * u * N * z9_b x) = N * (-(π * I)) + n62_s_t x * N by
      simp only [u, n62_s_t]
      rw [show 2 * π * I * (z9_b x + 1 / (2 * z9_b x)) * N * z9_b x =
        2 * π * I * (z9_b x ^ 2) * N + 2 * π * I * (1 / (2 * z9_b x)) * N * z9_b x by ring, hb2]
      field_simp; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hN' : ∀ r : ℝ, n62_s_f x u (n62_s_pt x δ N r) * cexp (-(δ * I)) =
      ((-1) ^ N * cexp (n62_s_t x * N)) * (n62_s_f x u (n62_s_pt x δ 0 r) *
        n43_D (n62_s_t x) (n29_w x (n62_s_pt x δ 0 r)) N * cexp (-(δ * I))) := fun r ↦ by
    rw [n62_s_f_shift h hN u r, hsign]; ring
  simp_rw [hN'] at hs
  rw [integral_const_mul] at hs
  rw [hJ, hs, n62_s_cov h (fun y ↦ n62_s_f x u y * n43_D (n62_s_t x) (n29_w x y) N)]
  have hres : n33_P x * Q * (2 * π * I * ∑ n ∈ Finset.range N, n62_s_res x δ u n) =
      -∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← n62_s_res_tau0 h hN (Finset.mem_range.1 hn)]; ring
  have hint : n33_P x * Q * ∫ r : ℝ, n62_s_f x u (z9_b x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (n29_w x (z9_b x * (r * n62_s_eg x δ))) N *
          (z9_b x * n62_s_eg x δ) =
      cexp (n62_s_t x / 8 - n62_s_t x / 2) * ∫ r : ℝ, n62_s_H0 x (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [n62_s_w_s h]
    have := n62_s_Pbf0 h (r * n62_s_eg x δ)
    linear_combination (n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
      n62_s_eg x δ) * this
  linear_combination -hres + ((-1) ^ N * cexp (n62_s_t x * N)) * hint

end MockTheta.N62
