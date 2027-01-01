module

public import MockTheta.N53P345
public import MockTheta.N46P357
import Mathlib.Tactic

/-!
# The integrand of the state integrals on two closed quadrants at real `x`

Real `0 < x ≤ ¼`, `X = 1/x`, `b = √x`, `t = −2πix`, `Ψ = n29_Psi x (1/2)` the continuation of
`1/Φ_b` (Faddeev's integral in the strip, the functional equation outside it),
`f_m(w) = N53.n53_p345_f x m w = (2πb)^{−1}·e^{(−w²/2 − 2πimw)/t}·Ψ(w/(2πb))` (any real `m`),
`G₀ = N46.n46_G0` (principal `Li₂(−e^w)` for `Re w ≤ 0`, inversion form for `Re w > 0`) and
`ψ₀ = N46.n46_psi0 = −Im G₀/(2π)`.

* `n63_e_Psi_left`: on `Re w ≤ 0`, `Im w ≥ 0`: `|Ψ| ≤ e^{63π}·e^{2+|w|}·|e^{Li₂(−e^w)/t}|`
  (v19 Lemma B (i) in the strip, Lemma B (iii) above it);
* `n63_e_Psi_right`: on `Re w ≥ 0`, `Im w ≤ 0` with `Im w ≥ −π` or `Re w ≥ −Im w`:
  `|Ψ| ≤ e^{63π}·e^{2+|w|}·|e^{G(w)/t}|`, `G = N49.n49_G` the inversion form (v19 Lemma B (i)
  at `w − 2πiN` and the `|N|` factors `1 + e^{(w + πi(2k+1))/x}` of the functional equation,
  each of modulus `≥ e^{Re w/x} − 1`; this replaces v16 Lemma D on the right half);
* `n63_e_f_bound`: on both regions, `|f_m(w)| ≤ (2πb)^{−1}·e^{63π}·e^{2+|w|}·e^{X(m·Re w + ψ₀(w))}`.
-/

@[expose] public section

open Complex Set QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N53

lemma n63_e_two_pow_le (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-- The facts about a real `0 < x ≤ ¼` used by Lemma B. -/
lemma n63_e_xfacts {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) :
    (x : ℂ) ≠ 0 ∧ ‖(x : ℂ)‖ ≤ 1 / 4 ∧ ‖(x : ℂ)‖ ≤ 2 * (x : ℂ).re ∧ 0 < (x : ℂ).re ∧
      arg (x : ℂ) = 0 := by
  refine ⟨by exact_mod_cast hx.ne', ?_, ?_, by simpa using hx,
    Complex.arg_ofReal_of_nonneg hx.le⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx4
  · rw [Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.ofReal_re]; linarith

lemma n63_e_c_half {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : n29_c (x : ℂ) = 1 / 2 := by
  rw [n29_c]
  have : (((x : ℝ) : ℂ)⁻¹).re = x⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [this, min_eq_left (by rw [le_inv_comm₀ one_pos hx, inv_one]; exact hx1)]

/-- `Re(z/t) = −Im z/(2πx)` for `t = −2πix`, `x` real. -/
lemma n63_e_re_div_t (z : ℂ) {x : ℝ} (hx : 0 < x) :
    (z / (-2 * π * I * x)).re = -z.im / (2 * π * x) := by
  have hpi := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have e : z / (-2 * π * I * x) = (I * z) / ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e, Complex.div_ofReal_re]
  simp

/-- **The left quadrant**: for `Re w ≤ 0`, `Im w ≥ 0`,
`|Ψ| ≤ e^{63π}·e^{2+|w|}·|e^{Li₂(−e^w)/t}|`. -/
theorem n63_e_Psi_left {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) {w : ℂ} (hre : w.re ≤ 0)
    (him : 0 ≤ w.im) :
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤ Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
      ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hx0, hxn, hcone, hxr, hxarg⟩ := n63_e_xfacts hx hx4
  have hE : 0 ≤ ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := norm_nonneg _
  rcases lt_or_ge w.im π with h | h
  · have hw : |w.im| < π := abs_lt.2 ⟨by linarith, h⟩
    rw [n49_Psi_strip hxr hw]
    refine (n49_B_left hx0 hxn hcone hre hw.le).trans ?_
    have h1 : Real.exp (21 * π) ≤ Real.exp (63 * π) * Real.exp (2 + ‖w‖) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [norm_nonneg w])
    exact mul_le_mul_of_nonneg_right h1 hE
  · set z : ℂ := π * I - w with hzdef
    have hzre : 0 ≤ z.re := by simp [z]; linarith
    have hzim : z.im ≤ 0 := by simp [z]; linarith
    have harg0 : arg z ≤ 0 := by
      rcases lt_or_eq_of_le hzim with h' | h'
      · exact (Complex.arg_neg_iff.2 h').le
      · have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h'])
        rw [this, Complex.arg_ofReal_of_nonneg hzre]
    have harg1 : -(π / 2) ≤ arg z := by
      have := (Complex.abs_arg_le_pi_div_two_iff).2 hzre
      linarith [neg_abs_le (arg z)]
    have hB := n49_lemmaB_iii_cone hx0 hxn (by rw [hxarg, abs_zero]; positivity) (by simp)
      (δ₁ := -arg z) (ρ := ‖z‖) (by linarith) (by rw [hxarg]; linarith) (norm_nonneg z)
    have hwz : (π : ℂ) * I - (‖z‖ : ℂ) * cexp (-(((-arg z : ℝ) : ℂ) * I)) = w := by
      rw [show -(((-arg z : ℝ) : ℂ) * I) = (arg z : ℂ) * I by push_cast; ring,
        Complex.norm_mul_exp_arg_mul_I]
      simp [z]
    simp only [hwz] at hB
    obtain ⟨hB1, hB2, hB3⟩ := hB
    refine hB1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hE)
    have hz : ‖z‖ ≤ π + ‖w‖ := by
      calc ‖z‖ ≤ ‖(π : ℂ) * I‖ + ‖w‖ := norm_sub_le _ _
        _ = π + ‖w‖ := by simp [abs_of_pos hpi]
    have h0 : (0 : ℤ) ≤ n29_N w := by linarith
    have hcast : (((n29_N w).toNat : ℕ) : ℝ) = (n29_N w : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    refine (n63_e_two_pow_le _).trans (Real.exp_le_exp.2 ?_)
    rw [hcast]
    have h2 : ‖z‖ / (2 * π) ≤ 1 / 2 + ‖w‖ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg w, Real.pi_gt_three]
    linarith

/-- **The right quadrant**: for `Re w ≥ 0`, `Im w ≤ 0`, and `Im w ≥ −π` or `Re w ≥ −Im w`,
`|Ψ| ≤ e^{63π}·e^{2+|w|}·|e^{G(w)/t}|` with the inversion form `G = n49_G`. -/
theorem n63_e_Psi_right {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) {w : ℂ} (hre : 0 ≤ w.re)
    (him : w.im ≤ 0) (hR : -π ≤ w.im ∨ -w.im ≤ w.re) :
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤ Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
      ‖cexp (n49_G w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hx0, hxn, hcone, hxr, -⟩ := n63_e_xfacts hx hx4
  have hb := n29_b_ne hxr
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hww : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  rw [n29_Psi, hww, n29_T]
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  set w' := w - 2 * π * I * N with hw'
  have hw'im : |w'.im| ≤ π := by
    rw [abs_le]; simp only [w', n29_im_shift]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : 0 ≤ w'.re := by simp [w']; exact hre
  have hB := n49_B_right hx0 hxn hcone hw're hw'im
  have hE : 0 ≤ ‖cexp (n49_G w / (-2 * π * I * x))‖ := norm_nonneg _
  have hNle : N ≤ 0 := by
    have : (N : ℝ) < 1 := by nlinarith [hspec.1]
    have : N < 1 := by exact_mod_cast this
    omega
  rcases eq_or_lt_of_le hNle with h0 | hneg
  · have hw'w : w' = w := by simp [w', h0]
    rw [h0, show n29_P x w 0 = 1 by simp [n29_P], mul_one]
    calc _ ≤ _ := hB
      _ = Real.exp (63 * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ := by rw [hw'w]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos _).le
          (Real.one_le_exp (by positivity))) hE
  · -- outside the strip: `Im w < −π`, hence `Re w > π`
    have hNr : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    have himw : w.im < -π := by nlinarith [hspec.2]
    have hrew : π < w.re := by
      rcases hR with h | h
      · linarith
      · linarith
    set n : ℕ := (-N).toNat with hn
    have hnN : (n : ℝ) = -(N : ℝ) := by
      have : ((n : ℕ) : ℤ) = -N := by rw [hn]; exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    set E := Real.exp (w.re / x) with hEdef
    have hwx : w.re ≤ w.re / x := by
      rw [le_div_iff₀ hx]; nlinarith
    have hE2 : 2 ≤ E := by
      have := Real.add_one_le_exp (w.re / x); linarith [Real.pi_gt_three]
    -- the factors of `P_N`
    have hf : ∀ j : ℤ, E - 1 ≤ ‖n29_f x w j‖ := fun j ↦ by
      rw [n29_f]
      have hn1 : ‖cexp ((w - 2 * π * I * j - π * I) / x)‖ = E := by
        rw [Complex.norm_exp, Complex.div_ofReal_re]; simp [E]
      have := norm_sub_le (1 + cexp ((w - 2 * π * I * j - π * I) / x)) 1
      rw [add_sub_cancel_left, hn1, norm_one] at this
      linarith
    have hP : ‖n29_P x w N‖ ≤ ((E - 1) ^ n)⁻¹ := by
      rw [n29_P, if_neg (by omega), norm_inv, norm_prod, ← hn]
      refine inv_anti₀ (pow_pos (by linarith) n) ?_
      calc (E - 1) ^ n = ∏ _k ∈ Finset.range n, (E - 1) := by simp
        _ ≤ ∏ k ∈ Finset.range n, ‖n29_f x w (-1 - k)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun k _ ↦ hf _)
    -- the Gaussian factor of the shift
    have hG : n49_G w' = n49_G w + (2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) := by
      have hexp : cexp (-w') = cexp (-w) := by
        rw [show -w' = -w + (N : ℂ) * (2 * π * I) by simp [w']; ring, Complex.exp_add,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [n49_G, n49_G, hexp, hw']
      ring_nf
      rw [I_sq]
      ring
    have hre2 : ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x)).re =
        n * w.re / x := by
      have e : (2 * π * I * (N : ℂ) * w + 2 * π ^ 2 * (N : ℂ) ^ 2) =
          ((2 * π * N : ℝ) : ℂ) * (I * w) + ((2 * π ^ 2 * N ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [n63_e_re_div_t _ hx, e, Complex.add_im, Complex.im_ofReal_mul, Complex.I_mul_im,
        Complex.ofReal_im, hnN]
      field_simp
      ring
    have hGn : ‖cexp (n49_G w' / (-2 * π * I * x))‖ =
        ‖cexp (n49_G w / (-2 * π * I * x))‖ * E ^ n := by
      rw [hG, add_div, Complex.exp_add, norm_mul,
        Complex.norm_exp ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x)), hre2,
        hEdef, ← Real.exp_nat_mul]
      congr 2
      ring
    -- assemble
    rw [norm_mul]
    have hn2 : (n : ℝ) ≤ 2 + ‖w‖ := by
      have := Complex.abs_im_le_norm w
      have h3 : -(2 * π * N) < π - w.im := by linarith [hspec.2]
      have h4 : (n : ℝ) * (2 * π) < π + ‖w‖ := by
        rw [hnN]; nlinarith [abs_le.1 this]
      have h5 : π + ‖w‖ ≤ (2 + ‖w‖) * (2 * π) := by nlinarith [norm_nonneg w, Real.pi_gt_three]
      nlinarith
    have hratio : E ^ n * ((E - 1) ^ n)⁻¹ ≤ Real.exp (2 + ‖w‖) := by
      rw [← inv_pow, ← mul_pow]
      have : E * (E - 1)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
      calc (E * (E - 1)⁻¹) ^ n ≤ 2 ^ n :=
            pow_le_pow_left₀ (by have : 0 < E - 1 := by linarith
                                 positivity) this n
        _ ≤ Real.exp n := n63_e_two_pow_le n
        _ ≤ Real.exp (2 + ‖w‖) := Real.exp_le_exp.2 hn2
    calc ‖cexp (-fadInt (↑x) w' (1 / 2))‖ * ‖n29_P (↑x) w N‖ ≤
        (Real.exp (63 * π) * ‖cexp (n49_G w' / (-2 * π * I * x))‖) * ((E - 1) ^ n)⁻¹ :=
          mul_le_mul hB hP (norm_nonneg _) (by positivity)
      _ = Real.exp (63 * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ *
          (E ^ n * ((E - 1) ^ n)⁻¹) := by rw [hGn]; ring
      _ ≤ Real.exp (63 * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ * Real.exp (2 + ‖w‖) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring

/-- **The integrand on the two quadrants**: `|f_m(w)| ≤ (2πb)^{−1}·e^{63π}·e^{2+|w|}·
e^{X(m·Re w + ψ₀(w))}` for `Re w ≤ 0 ≤ Im w`, and for `Re w > 0 ≥ Im w` with `Im w ≥ −π` or
`Re w ≥ −Im w`. -/
theorem n63_e_f_bound {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (m : ℝ) {w : ℂ}
    (hQ : (w.re ≤ 0 ∧ 0 ≤ w.im) ∨ (0 < w.re ∧ w.im ≤ 0 ∧ (-π ≤ w.im ∨ -w.im ≤ w.re))) :
    ‖n53_p345_f x m w‖ ≤ (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
      Real.exp ((m * w.re + n46_psi0 w) / x) := by
  have hpi := Real.pi_pos
  have hs := Real.sqrt_pos.2 hx
  have hb := n29_b_real hx
  rw [n53_p345_f, n63_e_c_half hx (by linarith), norm_mul, norm_mul, hb]
  have hn : ‖(2 * π * (Real.sqrt x : ℂ))⁻¹‖ = (2 * π * Real.sqrt x)⁻¹ := by
    rw [norm_inv, show (2 * π * (Real.sqrt x : ℂ)) = ((2 * π * Real.sqrt x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn, ← hb]
  set Q : ℂ := (-(w ^ 2 / 2) - 2 * π * I * m * w) / (-2 * π * I * x)
  have key : ∀ L : ℂ, (Q + L / (-2 * π * I * x)).re = (m * w.re + n46_psi0 w) / x →
      ‖cexp Q‖ * ‖cexp (L / (-2 * π * I * x))‖ = Real.exp ((m * w.re + n46_psi0 w) / x) := by
    intro L hL
    rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp, hL]
  rcases hQ with ⟨hre, him⟩ | ⟨hre, him, hR⟩
  · have h1 := n63_e_Psi_left hx hx4 hre him
    have hL : (Q + Li2c (-cexp w) / (-2 * π * I * x)).re = (m * w.re + n46_psi0 w) / x := by
      have hd : ‖-cexp w‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
      have e : Q + Li2c (-cexp w) / (-2 * π * I * x) =
          (n46_G0 w - 2 * π * I * m * w) / (-2 * π * I * x) := by
        rw [n46_G0, if_pos hre, n49_Li2c_eq_Li2_disc hd]; simp only [Q]; ring
      rw [e, n63_e_re_div_t _ hx, n46_psi0]
      simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      field_simp
      ring
    calc (2 * π * Real.sqrt x)⁻¹ * ‖cexp Q‖ * ‖n29_Psi (↑x) (1 / 2) (w / (2 * π * z9_b ↑x))‖
        ≤ (2 * π * Real.sqrt x)⁻¹ * ‖cexp Q‖ * (Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by gcongr
      _ = (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
          (‖cexp Q‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by ring
      _ = _ := by rw [key _ hL]
  · have h1 := n63_e_Psi_right hx hx4 hre.le him hR
    have hL : (Q + n49_G w / (-2 * π * I * x)).re = (m * w.re + n46_psi0 w) / x := by
      have e : Q + n49_G w / (-2 * π * I * x) =
          (n46_G0 w - 2 * π * I * m * w) / (-2 * π * I * x) := by
        rw [n46_G0, if_neg (not_le.2 hre), n49_G]; simp only [Q]; push_cast; ring
      rw [e, n63_e_re_div_t _ hx, n46_psi0]
      simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      field_simp
      ring
    calc (2 * π * Real.sqrt x)⁻¹ * ‖cexp Q‖ * ‖n29_Psi (↑x) (1 / 2) (w / (2 * π * z9_b ↑x))‖
        ≤ (2 * π * Real.sqrt x)⁻¹ * ‖cexp Q‖ * (Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
          ‖cexp (n49_G w / (-2 * π * I * x))‖) := by gcongr
      _ = (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
          (‖cexp Q‖ * ‖cexp (n49_G w / (-2 * π * I * x))‖) := by ring
      _ = _ := by rw [key _ hL]

end MockTheta.N63
