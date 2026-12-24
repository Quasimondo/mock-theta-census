module

public import MockTheta.N49B
public import MockTheta.N46G0
import Mathlib.Tactic

/-!
# v265 Lemma P359: the size of the integrand of the state integrals on two double sectors

Notation of v265 §0: `x = |x|e^{iε}`, `0 ≤ ε ≤ 60°`, `|x| ≤ ¼`, `t = −2πix`, `b = √x`,
`Ψ = n29_Psi x (1/2)` the continuation of `1/Φ_b` (Faddeev's integral in the strip `|Im w| ≤ π`,
the functional equation in the direction `i/b` outside it), and for real `a`

  `f_a(w) = (2πb)^{−1}·e^{−w²/(2t) + a·w/x}·Ψ(w/(2πb))`  (`n76_dF x a w`),

`G₀ = N46.n46_G0` (principal form `−w²/2 + Li₂(−e^w)` for `Re w ≤ 0`, inversion form for
`Re w > 0`).

* `n76_Psi_shift`: `Ψ(w/(2πb)) = e^{−Λ(w − 2πiN)}·P_N(w)`, `N` the integer nearest to
  `Im w/(2π)`;
* `n76_lemmaP359` (tagged): for `0 < δ < 90°` and `w = ±ρe^{iψ}`, `ρ > 0`,
  `−(90° − ε − δ) ≤ ψ ≤ ε/2`: `|f_a(w)| ≤ C_δ·|2πb|^{−1}·|e^{a·w/x}|·|e^{G₀(w)/t}|` with
  `C_δ = e^{63π}·e^{2 + 1/sin δ}`.
-/

@[expose] public section

open Complex Set QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49

/-- `f_a(w) = (2πb)^{−1}·e^{−w²/(2t) + a·w/x}·Ψ(w/(2πb))`, `t = −2πix`. -/
def n76_dF (x : ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  (2 * π * z9_b x)⁻¹ * cexp (-(w ^ 2 / 2) / (-2 * π * I * x) + a * w / x) *
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x))

/-- `Re(z/x) = (Re x·Re z + Im x·Im z)/|x|²`. -/
lemma n76_re_div (z : ℂ) (x : ℂ) : (z / x).re = (x.re * z.re + x.im * z.im) / ‖x‖ ^ 2 := by
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq]; ring

/-- The shift form of `Ψ`. -/
lemma n76_Psi_shift {x : ℂ} (hx : 0 < x.re) (w : ℂ) :
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) =
      cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2)) * n29_P x w (n29_N w) := by
  have hb := n29_b_ne hx
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hww : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  rw [n29_Psi, hww, n29_T]

/-- The real part of the exponent of the factor `f_j = 1 + e^{(w − 2πij − πi)/x}`. -/
lemma n76_f_re (x w : ℂ) (j : ℤ) :
    ((w - 2 * π * I * j - π * I) / x).re =
      (w / x).re - π * (2 * j + 1) * (x.im / ‖x‖ ^ 2) := by
  rw [n76_re_div, n76_re_div]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The real part of the Gaussian factor of the shift. -/
lemma n76_shift_re {x : ℂ} (hx : x ≠ 0) (w : ℂ) (N : ℤ) :
    ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x)).re =
      -(N * (w / x).re) + π * N ^ 2 * (x.im / ‖x‖ ^ 2) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : (2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x) =
      -((N : ℂ) * (w / x)) + ((π * N ^ 2 : ℝ) : ℂ) * (I / x) := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [e, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, n76_re_div I x]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero]
  ring

/-- `Σ_{j<M} (A − π(2j+1)τ) = M·A − πM²τ`. -/
lemma n76_sum_odd (A τ : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, (A - π * (2 * (j : ℝ) + 1) * τ) = M * A - π * M ^ 2 * τ := by
  induction M with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma n76_prod_one_add_le {M : ℕ} {u : ℕ → ℝ} {U : ℝ} (hu0 : ∀ j, 0 ≤ u j)
    (hu : ∀ j, u j ≤ U) : ∏ j ∈ Finset.range M, (1 + u j) ≤ Real.exp (M * U) := by
  calc ∏ j ∈ Finset.range M, (1 + u j) ≤ ∏ _j ∈ Finset.range M, Real.exp U :=
        Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hu0 j])
          (fun j _ ↦ by linarith [Real.add_one_le_exp (u j), Real.exp_le_exp.2 (hu j)])
    _ = Real.exp (M * U) := by rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]

/-- `y·e^{−ky} ≤ 1/k` for `k > 0`, `y ≥ 0`. -/
lemma n76_mul_exp_le {k y : ℝ} (hk : 0 < k) (hy : 0 ≤ y) : y * Real.exp (-(k * y)) ≤ 1 / k := by
  have h := Real.add_one_le_exp (k * y)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hk]
  nlinarith

/-- `(1 + y)·e^{−3y/2} ≤ 1` for `y ≥ 0`. -/
lemma n76_one_add_mul_exp_le {y : ℝ} (hy : 0 ≤ y) : (1 + y) * Real.exp (-(3 / 2 * y)) ≤ 1 := by
  have h := Real.add_one_le_exp (3 / 2 * y)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith

/-! ### The four products -/

lemma n76_P_neg {x w : ℂ} {N : ℤ} (hN : N < 0) :
    ‖n29_P x w N‖ = (∏ k ∈ Finset.range (-N).toNat, ‖n29_f x w (-1 - k)‖)⁻¹ := by
  rw [n29_P, if_neg (by omega), norm_inv, norm_prod]

lemma n76_P_pos {x w : ℂ} {N : ℤ} (hN : 0 ≤ N) :
    ‖n29_P x w N‖ = ∏ j ∈ Finset.range N.toNat, ‖n29_f x w j‖ := by
  rw [n29_P, if_pos hN, norm_prod]

lemma n76_toNat_neg {N : ℤ} (hN : N < 0) : (((-N).toNat : ℕ) : ℝ) = -(N : ℝ) := by
  have : (((-N).toNat : ℕ) : ℤ) = -N := Int.toNat_of_nonneg (by omega)
  exact_mod_cast this

lemma n76_toNat_pos {N : ℤ} (hN : 0 ≤ N) : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
  have : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg hN
  exact_mod_cast this

/-- Right half, `N < 0`: `|e^{S}|·|P_N| ≤ e^{1/(2d)}` when `Re(w/x) ≥ 4ρd`. -/
lemma n76_P359_RN {x w : ℂ} (hx0 : x ≠ 0) {N : ℤ} (hN : N < 0) {A τ ρ d : ℝ}
    (hA : (w / x).re = A) (hτ : x.im / ‖x‖ ^ 2 = τ) (hτ0 : 0 ≤ τ) (hd : 0 < d)
    (hAd : 4 * ρ * d ≤ A) (hρ : 1 ≤ ρ) (hn : -(N : ℝ) ≤ 2 * ρ) :
    ‖cexp ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x))‖ * ‖n29_P x w N‖ ≤
      Real.exp (1 / (2 * d)) := by
  have hpi := Real.pi_pos
  set n := (-N).toNat with hndef
  have hnN := n76_toNat_neg hN
  rw [← hndef] at hnN
  have hfre := n76_f_re x w
  rw [hτ, hA] at hfre
  have hfac : ∀ k : ℕ, Real.exp (A + π * (2 * k + 1) * τ) - 1 ≤ ‖n29_f x w (-1 - k)‖ := by
    intro k
    rw [n29_f]
    have hn1 : ‖cexp ((w - 2 * π * I * ((-1 - k : ℤ) : ℂ) - π * I) / x)‖ =
        Real.exp (A + π * (2 * k + 1) * τ) := by
      rw [Complex.norm_exp, hfre]; push_cast; ring_nf
    have := norm_sub_le (1 + cexp ((w - 2 * π * I * ((-1 - k : ℤ) : ℂ) - π * I) / x)) 1
    rw [add_sub_cancel_left, hn1, norm_one] at this
    linarith
  have hy0 : 0 < 4 * ρ * d := by positivity
  have hEk : ∀ k : ℕ, 1 + 4 * ρ * d ≤ Real.exp (A + π * (2 * k + 1) * τ) := fun k ↦ by
    have h1 := Real.add_one_le_exp (A + π * (2 * k + 1) * τ)
    have : 0 ≤ π * (2 * (k : ℝ) + 1) * τ := by positivity
    linarith
  rw [n76_P_neg hN, ← hndef, Complex.norm_exp, n76_shift_re hx0, hτ, hA]
  have hsum : -(N * A) + π * N ^ 2 * τ =
      ∑ k ∈ Finset.range n, (A + π * (2 * (k : ℝ) + 1) * τ) := by
    have := n76_sum_odd A (-τ) n
    rw [show (∑ j ∈ Finset.range n, (A + π * (2 * (j : ℝ) + 1) * τ)) =
      ∑ j ∈ Finset.range n, (A - π * (2 * (j : ℝ) + 1) * (-τ)) by
      congr 1; ext j; ring, this, hnN]
    ring
  rw [hsum, Real.exp_sum, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
  have hb : ∀ k ∈ Finset.range n,
      Real.exp (A + π * (2 * k + 1) * τ) / ‖n29_f x w (-1 - k)‖ ≤ 1 + 1 / (4 * ρ * d) := by
    intro k _
    have hE1 := hEk k
    have hd' : 0 < Real.exp (A + π * (2 * k + 1) * τ) - 1 := by linarith
    rw [div_le_iff₀ (hd'.trans_le (hfac k))]
    have h2 : Real.exp (A + π * (2 * k + 1) * τ) ≤
        (1 + 1 / (4 * ρ * d)) * (Real.exp (A + π * (2 * k + 1) * τ) - 1) := by
      have : 1 ≤ (Real.exp (A + π * (2 * k + 1) * τ) - 1) / (4 * ρ * d) := by
        rw [le_div_iff₀ hy0]; linarith
      have e : (1 + 1 / (4 * ρ * d)) * (Real.exp (A + π * (2 * k + 1) * τ) - 1) =
          (Real.exp (A + π * (2 * k + 1) * τ) - 1) +
            (Real.exp (A + π * (2 * k + 1) * τ) - 1) / (4 * ρ * d) := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left (hfac k) (by positivity))
  calc ∏ k ∈ Finset.range n, Real.exp (A + π * (2 * k + 1) * τ) / ‖n29_f x w (-1 - k)‖ ≤
        ∏ _k ∈ Finset.range n, (1 + 1 / (4 * ρ * d)) :=
        Finset.prod_le_prod₀ (fun k _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
    _ ≤ Real.exp (n * (1 / (4 * ρ * d))) := by
        have := n76_prod_one_add_le (M := n) (u := fun _ ↦ 1 / (4 * ρ * d))
          (U := 1 / (4 * ρ * d)) (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
        simpa using this
    _ ≤ Real.exp (1 / (2 * d)) := by
        apply Real.exp_le_exp.2
        have : (n : ℝ) * (1 / (4 * ρ * d)) ≤ 2 * ρ * (1 / (4 * ρ * d)) :=
          mul_le_mul_of_nonneg_right (by rw [hnN]; exact hn) (by positivity)
        have e : 2 * ρ * (1 / (4 * ρ * d)) = 1 / (2 * d) := by field_simp; ring
        linarith

/-- Right half, `N > 0`: `|e^{S}|·|P_N| ≤ e` when `Re z_j ≥ 3ρ/2` for all factors. -/
lemma n76_P359_RP {x w : ℂ} (hx0 : x ≠ 0) {N : ℤ} (hN : 0 < N) {A τ ρ : ℝ}
    (hA : (w / x).re = A) (hτ : x.im / ‖x‖ ^ 2 = τ) (hρ : 0 ≤ ρ)
    (hlow : ∀ j : ℕ, (j : ℝ) + 1 ≤ N → 3 / 2 * ρ ≤ A - π * (2 * j + 1) * τ)
    (hn : (N : ℝ) ≤ 1 + ρ) :
    ‖cexp ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x))‖ * ‖n29_P x w N‖ ≤
      Real.exp 1 := by
  have hpi := Real.pi_pos
  set n := N.toNat with hndef
  have hnN := n76_toNat_pos hN.le
  rw [← hndef] at hnN
  have hfre := n76_f_re x w
  rw [hτ, hA] at hfre
  rw [n76_P_pos hN.le, ← hndef, Complex.norm_exp, n76_shift_re hx0, hτ, hA]
  have hsum : -(N * A) + π * N ^ 2 * τ =
      -∑ j ∈ Finset.range n, (A - π * (2 * (j : ℝ) + 1) * τ) := by
    rw [n76_sum_odd, hnN]; ring
  rw [hsum, Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hb : ∀ j ∈ Finset.range n,
      (Real.exp (A - π * (2 * j + 1) * τ))⁻¹ * ‖n29_f x w j‖ ≤ 1 + Real.exp (-(3 / 2 * ρ)) := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N := by
      rw [← hnN]; exact_mod_cast Finset.mem_range.1 hj
    have hl := hlow j hj'
    have hn1 : ‖n29_f x w j‖ ≤ 1 + Real.exp (A - π * (2 * j + 1) * τ) := by
      rw [n29_f]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, Complex.norm_exp, hfre j]; push_cast; rfl
    have hE0 := Real.exp_pos (A - π * (2 * j + 1) * τ)
    calc (Real.exp (A - π * (2 * j + 1) * τ))⁻¹ * ‖n29_f x w j‖ ≤
        (Real.exp (A - π * (2 * j + 1) * τ))⁻¹ * (1 + Real.exp (A - π * (2 * j + 1) * τ)) := by
          gcongr
      _ = 1 + (Real.exp (A - π * (2 * j + 1) * τ))⁻¹ := by field_simp; ring
      _ ≤ 1 + Real.exp (-(3 / 2 * ρ)) := by
          rw [← Real.exp_neg]; gcongr
  calc ∏ j ∈ Finset.range n, (Real.exp (A - π * (2 * j + 1) * τ))⁻¹ * ‖n29_f x w j‖ ≤
        ∏ _j ∈ Finset.range n, (1 + Real.exp (-(3 / 2 * ρ))) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hb
    _ ≤ Real.exp (n * Real.exp (-(3 / 2 * ρ))) := by
        have := n76_prod_one_add_le (M := n) (u := fun _ ↦ Real.exp (-(3 / 2 * ρ)))
          (U := Real.exp (-(3 / 2 * ρ))) (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
        simpa using this
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        have := n76_one_add_mul_exp_le hρ
        have : (n : ℝ) * Real.exp (-(3 / 2 * ρ)) ≤ (1 + ρ) * Real.exp (-(3 / 2 * ρ)) :=
          mul_le_mul_of_nonneg_right (by rw [hnN]; exact hn) (by positivity)
        linarith

/-- Left half, `N < 0`: `|P_N| ≤ e²` when `Re z_k ≤ −3ρ/2` for all factors. -/
lemma n76_P359_LN {x w : ℂ} {N : ℤ} (hN : N < 0) {A τ ρ : ℝ}
    (hA : (w / x).re = A) (hτ : x.im / ‖x‖ ^ 2 = τ) (hρ : 1 ≤ ρ)
    (hup : ∀ k : ℕ, (k : ℝ) + 1 ≤ -(N : ℝ) → A + π * (2 * k + 1) * τ ≤ -(3 / 2 * ρ))
    (hn : -(N : ℝ) ≤ 1 + ρ) :
    ‖n29_P x w N‖ ≤ Real.exp 2 := by
  have hpi := Real.pi_pos
  set n := (-N).toNat with hndef
  have hnN := n76_toNat_neg hN
  rw [← hndef] at hnN
  have hfre := n76_f_re x w
  rw [hτ, hA] at hfre
  have hv : Real.exp (-(3 / 2 * ρ)) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (3 / 2 * ρ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hfac : ∀ k ∈ Finset.range n, 1 - Real.exp (-(3 / 2 * ρ)) ≤ ‖n29_f x w (-1 - k)‖ := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ -(N : ℝ) := by
      rw [← hnN]; exact_mod_cast Finset.mem_range.1 hk
    rw [n29_f]
    have hn1 : ‖cexp ((w - 2 * π * I * ((-1 - k : ℤ) : ℂ) - π * I) / x)‖ ≤
        Real.exp (-(3 / 2 * ρ)) := by
      rw [Complex.norm_exp, hfre]
      apply Real.exp_le_exp.2
      have := hup k hk'
      push_cast; linarith
    have := norm_sub_norm_le (1 : ℂ) (-cexp ((w - 2 * π * I * ((-1 - k : ℤ) : ℂ) - π * I) / x))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  rw [n76_P_neg hN, ← hndef]
  have hv0 : 0 < 1 - Real.exp (-(3 / 2 * ρ)) := by linarith
  have hprod : (1 - Real.exp (-(3 / 2 * ρ))) ^ n ≤ ∏ k ∈ Finset.range n, ‖n29_f x w (-1 - k)‖ := by
    have h := Finset.prod_le_prod₀ (fun _ _ ↦ hv0.le) hfac
    rwa [Finset.prod_const, Finset.card_range] at h
  calc (∏ k ∈ Finset.range n, ‖n29_f x w (-1 - k)‖)⁻¹ ≤
        ((1 - Real.exp (-(3 / 2 * ρ))) ^ n)⁻¹ := inv_anti₀ (pow_pos hv0 n) hprod
    _ ≤ (1 + 2 * Real.exp (-(3 / 2 * ρ))) ^ n := by
        rw [← inv_pow]
        apply pow_le_pow_left₀ (inv_nonneg.2 hv0.le)
        rw [inv_le_iff_one_le_mul₀ hv0]
        have := Real.exp_pos (-(3 / 2 * ρ))
        nlinarith
    _ ≤ Real.exp (n * (2 * Real.exp (-(3 / 2 * ρ)))) := by
        have := n76_prod_one_add_le (M := n) (u := fun _ ↦ 2 * Real.exp (-(3 / 2 * ρ)))
          (U := 2 * Real.exp (-(3 / 2 * ρ))) (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
        simpa using this
    _ ≤ Real.exp 2 := by
        apply Real.exp_le_exp.2
        have := n76_one_add_mul_exp_le (by linarith : (0 : ℝ) ≤ ρ)
        have : (n : ℝ) * Real.exp (-(3 / 2 * ρ)) ≤ (1 + ρ) * Real.exp (-(3 / 2 * ρ)) :=
          mul_le_mul_of_nonneg_right (by rw [hnN]; exact hn) (by positivity)
        nlinarith

/-- Left half, `N > 0`: `|P_N| ≤ e^{1/(2d)}` when `Re(w/x) ≤ −4ρd`. -/
lemma n76_P359_LP {x w : ℂ} {N : ℤ} (hN : 0 < N) {A τ ρ d : ℝ}
    (hA : (w / x).re = A) (hτ : x.im / ‖x‖ ^ 2 = τ) (hτ0 : 0 ≤ τ) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hAd : A ≤ -(4 * ρ * d)) (hn : (N : ℝ) ≤ 2 * ρ) :
    ‖n29_P x w N‖ ≤ Real.exp (1 / (2 * d)) := by
  have hpi := Real.pi_pos
  set n := N.toNat with hndef
  have hnN := n76_toNat_pos hN.le
  rw [← hndef] at hnN
  have hfre := n76_f_re x w
  rw [hτ, hA] at hfre
  have hu : ∀ j : ℕ, ‖n29_f x w j‖ ≤ 1 + Real.exp (-(4 * ρ * d)) := fun j ↦ by
    rw [n29_f]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp, hfre j]
    gcongr
    have : 0 ≤ π * (2 * (j : ℝ) + 1) * τ := by positivity
    push_cast
    linarith
  rw [n76_P_pos hN.le, ← hndef]
  calc ∏ j ∈ Finset.range n, ‖n29_f x w j‖ ≤ ∏ _j ∈ Finset.range n, (1 + Real.exp (-(4 * ρ * d))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hu j)
    _ ≤ Real.exp (n * Real.exp (-(4 * ρ * d))) := by
        have := n76_prod_one_add_le (M := n) (u := fun _ ↦ Real.exp (-(4 * ρ * d)))
          (U := Real.exp (-(4 * ρ * d))) (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
        simpa using this
    _ ≤ Real.exp (1 / (2 * d)) := by
        apply Real.exp_le_exp.2
        have h3 := n76_mul_exp_le (k := 4 * d) (y := ρ) (by positivity) hρ
        rw [show 4 * d * ρ = 4 * ρ * d by ring] at h3
        have : (n : ℝ) * Real.exp (-(4 * ρ * d)) ≤ 2 * ρ * Real.exp (-(4 * ρ * d)) :=
          mul_le_mul_of_nonneg_right (by rw [hnN]; exact hn) (by positivity)
        have e : 2 * (1 / (4 * d)) = 1 / (2 * d) := by field_simp; ring
        nlinarith

/-! ### The two halves -/

/-- The factorisation `f_a = (2πb)^{−1}·e^{aw/x}·e^{Q}·e^{−Λ(w')}·P_N`. -/
lemma n76_f_split {x : ℂ} (hxr : 0 < x.re) (a : ℝ) (w : ℂ) :
    n76_dF x a w = (2 * π * z9_b x)⁻¹ * cexp (a * w / x) * cexp (-(w ^ 2 / 2) / (-2 * π * I * x)) *
      (cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2)) * n29_P x w (n29_N w)) := by
  rw [n76_dF, n76_Psi_shift hxr, Complex.exp_add]; ring

/-- The right half: `|e^Q|·|e^{−Λ(w')}|·|P| ≤ e^{63π}·|e^{G₀/t}|·(|e^{S}|·|P|)`. -/
lemma n76_half_right {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hre : 0 < w.re) :
    ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        (‖cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2))‖ * ‖n29_P x w (n29_N w)‖) ≤
      Real.exp (63 * π) * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ *
        (‖cexp ((2 * π * I * n29_N w * w + 2 * π ^ 2 * n29_N w ^ 2) / (-2 * π * I * x))‖ *
          ‖n29_P x w (n29_N w)‖) := by
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  set w' := w - 2 * π * I * N with hw'
  have hw'im : |w'.im| ≤ π := by
    rw [abs_le]; simp only [w', n29_im_shift]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : w'.re = w.re := by simp [w']
  have hB := n49_B_right hx0 hx4 hcone (by rw [hw're]; exact hre.le) hw'im
  have hG : n49_G w' = n49_G w + (2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) := by
    have hexp : cexp (-w') = cexp (-w) := by
      rw [show -w' = -w + (N : ℂ) * (2 * π * I) by simp [w']; ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [n49_G, n49_G, hexp, hw']
    ring_nf
    rw [I_sq]
    ring
  have hG0 : -(w ^ 2 / 2) / (-2 * π * I * x) + n49_G w / (-2 * π * I * x) =
      n46_G0 w / (-2 * π * I * x) := by
    rw [n46_G0, if_neg (not_le.2 hre), n49_G]; push_cast; ring
  have e1 : ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * ‖cexp (n49_G w' / (-2 * π * I * x))‖ =
      ‖cexp (n46_G0 w / (-2 * π * I * x))‖ *
        ‖cexp ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x))‖ := by
    rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add, hG, add_div, ← add_assoc,
      hG0]
  calc ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * (‖cexp (-fadInt x w' (1 / 2))‖ *
        ‖n29_P x w N‖) ≤ ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        ((Real.exp (63 * π) * ‖cexp (n49_G w' / (-2 * π * I * x))‖) * ‖n29_P x w N‖) := by
        gcongr
    _ = Real.exp (63 * π) * (‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        ‖cexp (n49_G w' / (-2 * π * I * x))‖) * ‖n29_P x w N‖ := by ring
    _ = _ := by rw [e1]; ring

/-- The left half: `|e^Q|·|e^{−Λ(w')}|·|P| ≤ e^{63π}·|e^{G₀/t}|·|P|`. -/
lemma n76_half_left {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hre : w.re ≤ 0) :
    ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        (‖cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2))‖ * ‖n29_P x w (n29_N w)‖) ≤
      Real.exp (63 * π) * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ * ‖n29_P x w (n29_N w)‖ := by
  have hpi := Real.pi_pos
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  set w' := w - 2 * π * I * N with hw'
  have hw'im : |w'.im| ≤ π := by
    rw [abs_le]; simp only [w', n29_im_shift]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : w'.re = w.re := by simp [w']
  have hexpw : cexp w' = cexp w := by
    rw [hw', Complex.exp_sub, show 2 * (π : ℂ) * I * N = N * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hB := n49_B_left hx0 hx4 hcone (by rw [hw're]; exact hre) hw'im
  rw [hexpw] at hB
  have hG0 : -(w ^ 2 / 2) / (-2 * π * I * x) + Li2c (-cexp w) / (-2 * π * I * x) =
      n46_G0 w / (-2 * π * I * x) := by
    have hd : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
    rw [n46_G0, if_pos hre, n49_Li2c_eq_Li2_disc hd]; ring
  have e1 : ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ =
      ‖cexp (n46_G0 w / (-2 * π * I * x))‖ := by
    rw [← norm_mul, ← Complex.exp_add, hG0]
  calc ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * (‖cexp (-fadInt x w' (1 / 2))‖ *
        ‖n29_P x w N‖) ≤ ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        ((Real.exp (21 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) * ‖n29_P x w N‖) := by
        gcongr
    _ = Real.exp (21 * π) * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ * ‖n29_P x w N‖ := by
        rw [← e1]; ring
    _ ≤ _ := by gcongr; linarith

lemma n76_P_zero (x w : ℂ) : n29_P x w 0 = 1 := by simp [n29_P]

/-- The right half of Lemma P359: the shift factor is at most `e^{2 + 1/sin δ}`. -/
lemma n76_right_bound {δ : ℝ} {x w : ℂ} (hx0 : x ≠ 0) {ρ ψ : ℝ} (hρ : 0 < ρ)
    (hsd : 0 < Real.sin δ) (hψ0 : -π ≤ ψ) (hψ1 : ψ ≤ π)
    (hτ : x.im / ‖x‖ ^ 2 = Real.sin (arg x) / ‖x‖) (hτ0 : 0 ≤ Real.sin (arg x) / ‖x‖)
    (hk1 : ψ ≤ 0 → 4 * ρ * Real.sin δ ≤ ρ * Real.cos (ψ - arg x) / ‖x‖)
    (hk2 : 0 ≤ ψ → 3 / 2 * ρ ≤ ρ * (Real.cos ψ * Real.cos (arg x)) / ‖x‖)
    {N : ℤ} (hspec : -π ≤ w.im - 2 * π * N ∧ w.im - 2 * π * N < π) (hNle : |(N : ℝ)| ≤ 1 + ρ)
    (hE : 1 ≤ Real.exp (2 + 1 / Real.sin δ))
    (hd2 : 1 / (2 * Real.sin δ) ≤ 2 + 1 / Real.sin δ)
    (hRe : (w / x).re = ρ * Real.cos (ψ - arg x) / ‖x‖) (hwim : w.im = ρ * Real.sin ψ) :
    ‖cexp ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x))‖ * ‖n29_P x w N‖ ≤
      Real.exp (2 + 1 / Real.sin δ) := by
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  rcases lt_trichotomy N 0 with hneg | h0 | hpos
  · have hψ : ψ < 0 := by
      have hN1 : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
      by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hc) (by linarith)
      nlinarith [hspec.2]
    have hρπ : π ≤ ρ := by
      have hN1 : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin ψ) hρ.le
      have := mul_le_mul_of_nonneg_left (Real.sin_le_one ψ) hρ.le
      nlinarith [hspec.2]
    refine (n76_P359_RN hx0 hneg hRe hτ hτ0 hsd (hk1 hψ.le) (by linarith)
      (by have := (abs_le.1 hNle).1; linarith)).trans (Real.exp_le_exp.2 hd2)
  · rw [h0, n76_P_zero]
    simp only [norm_one, mul_one, Int.cast_zero]
    simpa using hE
  · have hψ : 0 < ψ := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      by_contra hc
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) (by linarith)
      nlinarith [hspec.1]
    refine (n76_P359_RP hx0 hpos hRe hτ hρ.le (fun j hj ↦ ?_)
      (abs_le.1 hNle).2).trans
      (Real.exp_le_exp.2 (by have := one_div_pos.2 hsd; linarith))
    have h2 : π * (2 * j + 1) ≤ w.im := by nlinarith [hspec.1]
    rw [hwim] at h2
    have k1 : π * (2 * j + 1) * (Real.sin (arg x) / ‖x‖) ≤
        ρ * Real.sin ψ * (Real.sin (arg x) / ‖x‖) := mul_le_mul_of_nonneg_right h2 hτ0
    have e : ρ * Real.cos (ψ - arg x) / ‖x‖ - ρ * Real.sin ψ * (Real.sin (arg x) / ‖x‖) =
        ρ * (Real.cos ψ * Real.cos (arg x)) / ‖x‖ := by
      rw [Real.cos_sub]; field_simp; ring
    have := hk2 hψ.le
    linarith

/-- The left half of Lemma P359: `|P_N| ≤ e^{2 + 1/sin δ}`. -/
lemma n76_left_bound {δ : ℝ} {x w : ℂ} (hx0 : x ≠ 0) {ρ ψ : ℝ} (hρ : 0 < ρ)
    (hsd : 0 < Real.sin δ) (hψ0 : -π ≤ ψ) (hψ1 : ψ ≤ π)
    (hτ : x.im / ‖x‖ ^ 2 = Real.sin (arg x) / ‖x‖) (hτ0 : 0 ≤ Real.sin (arg x) / ‖x‖)
    (hk1 : ψ ≤ 0 → 4 * ρ * Real.sin δ ≤ ρ * Real.cos (ψ - arg x) / ‖x‖)
    (hk2 : 0 ≤ ψ → 3 / 2 * ρ ≤ ρ * (Real.cos ψ * Real.cos (arg x)) / ‖x‖)
    {N : ℤ} (hspec : -π ≤ w.im - 2 * π * N ∧ w.im - 2 * π * N < π) (hNle : |(N : ℝ)| ≤ 1 + ρ)
    (hE : 1 ≤ Real.exp (2 + 1 / Real.sin δ))
    (hd2 : 1 / (2 * Real.sin δ) ≤ 2 + 1 / Real.sin δ)
    (hRe : (w / x).re = -1 * (ρ * Real.cos (ψ - arg x) / ‖x‖))
    (hwim : w.im = -1 * ρ * Real.sin ψ) :
    ‖n29_P x w N‖ ≤ Real.exp (2 + 1 / Real.sin δ) := by
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  rcases lt_trichotomy N 0 with hneg | h0 | hpos
  · have hψ : 0 < ψ := by
      have hN1 : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
      by_contra hc
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) (by linarith)
      nlinarith [hspec.2]
    have hρπ : π ≤ ρ := by
      have hN1 : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin ψ) hρ.le
      have := mul_le_mul_of_nonneg_left (Real.sin_le_one ψ) hρ.le
      nlinarith [hspec.2]
    refine (n76_P359_LN (ρ := ρ) hneg hRe hτ (by linarith) (fun k hk ↦ ?_)
      (by have := (abs_le.1 hNle).1; linarith)).trans
      (Real.exp_le_exp.2 (by have := one_div_pos.2 hsd; linarith))
    have h2 : π * (2 * k + 1) ≤ -w.im := by nlinarith [hspec.2]
    rw [hwim] at h2
    have k1 : π * (2 * k + 1) * (Real.sin (arg x) / ‖x‖) ≤
        -(-1 * ρ * Real.sin ψ) * (Real.sin (arg x) / ‖x‖) := mul_le_mul_of_nonneg_right h2 hτ0
    have e : -1 * (ρ * Real.cos (ψ - arg x) / ‖x‖) +
        -(-1 * ρ * Real.sin ψ) * (Real.sin (arg x) / ‖x‖) =
        -(ρ * (Real.cos ψ * Real.cos (arg x)) / ‖x‖) := by
      rw [Real.cos_sub]; field_simp; ring
    have := hk2 hψ.le
    linarith
  · rw [h0, n76_P_zero, norm_one]
    exact hE
  · have hψ : ψ < 0 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      by_contra hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hc) (by linarith)
      nlinarith [hspec.1]
    have hρπ : π ≤ ρ := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin ψ) hρ.le
      have := mul_le_mul_of_nonneg_left (Real.sin_le_one ψ) hρ.le
      nlinarith [hspec.1]
    refine (n76_P359_LP hpos hRe hτ hτ0 hsd hρ.le (by have := hk1 hψ.le; linarith)
      (by have := (abs_le.1 hNle).2; linarith)).trans (Real.exp_le_exp.2 hd2)

/-! ### The lemma -/

/-- **v265 Lemma P359.** Let `x ≠ 0`, `|x| ≤ ¼`, `ε = arg x ∈ [0, 60°]`, `0 < δ < 90°`, and let
`w = ±ρe^{iψ}` with `ρ > 0` and `−(90° − ε − δ) ≤ ψ ≤ ε/2` (the double sector `S_δ`). Then for
every real `a`: `|f_a(w)| ≤ C_δ·|2πb|^{−1}·|e^{a·w/x}|·|e^{G₀(w)/t}|`,
`C_δ = e^{63π}·e^{2 + 1/sin δ}`.

Scope: `f_a = n76_dF x a`, `Ψ = n29_Psi x (1/2)`, `G₀ = n46_G0`; `S_δ` is written as the set of
points `σρe^{iψ}`, `σ = ±1`; the text has `δ ≤ 5°`, the proof works for `0 < δ < 90°`, with an
explicit constant.
[formalises: v265 Lemma P359] -/
theorem n76_lemmaP359 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x) (harg : arg x ≤ π / 3) {ρ ψ σ : ℝ} (hρ : 0 < ρ)
    (hψ0 : -(π / 2 - arg x - δ) ≤ ψ) (hψ1 : ψ ≤ arg x / 2) (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    ‖n76_dF x a ((σ * ρ : ℝ) * cexp (ψ * I))‖ ≤
      Real.exp (63 * π) * Real.exp (2 + 1 / Real.sin δ) * ‖(2 * π * z9_b x)⁻¹‖ *
        ‖cexp (a * ((σ * ρ : ℝ) * cexp (ψ * I)) / x)‖ *
        ‖cexp (n46_G0 ((σ * ρ : ℝ) * cexp (ψ * I)) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hcone := n49_cone_of_arg (by rw [abs_of_nonneg harg0]; exact harg)
  have hxr := n49_re_pos hx0 hcone
  have hX0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hsd := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hxre : x.re = ‖x‖ * Real.cos (arg x) := (Complex.norm_mul_cos_arg x).symm
  have hxim : x.im = ‖x‖ * Real.sin (arg x) := (Complex.norm_mul_sin_arg x).symm
  have hse : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith)
  have hce : 1 / 2 ≤ Real.cos (arg x) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith) harg
  set w : ℂ := (σ * ρ : ℝ) * cexp (ψ * I) with hw
  have hwre : w.re = σ * ρ * Real.cos ψ := by
    rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hwim : w.im = σ * ρ * Real.sin ψ := by
    rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hnw : ‖w‖ = ρ := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hρ]
    rcases hσ with h | h <;> rw [h] <;> simp
  have hRe : (w / x).re = σ * (ρ * Real.cos (ψ - arg x) / ‖x‖) := by
    rw [n76_re_div, hxre, hxim, hwre, hwim, Real.cos_sub]; field_simp
  have hτ : x.im / ‖x‖ ^ 2 = Real.sin (arg x) / ‖x‖ := by rw [hxim]; field_simp
  have hτ0 : 0 ≤ Real.sin (arg x) / ‖x‖ := by positivity
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcd : ψ ≤ 0 → Real.sin δ ≤ Real.cos (ψ - arg x) := fun h ↦ by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg (ψ - arg x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcc : 0 ≤ ψ → 3 / 8 ≤ Real.cos ψ * Real.cos (arg x) := fun h ↦ by
    have h1 : Real.cos (π / 6) ≤ Real.cos ψ :=
      Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith) (by linarith)
    rw [Real.cos_pi_div_six] at h1
    have h3 : (3 : ℝ) / 4 ≤ √3 / 2 := by
      have : (3 / 2 : ℝ) ≤ √3 := by
        rw [show (3 / 2 : ℝ) = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    nlinarith
  have hX4 : ‖x‖ * 4 ≤ 1 := by linarith
  -- `4ρ sin δ ≤ ρ cos(ψ − ε)/|x|` and `3ρ/2 ≤ ρ cos ψ cos ε/|x|`
  have hk1 : ψ ≤ 0 → 4 * ρ * Real.sin δ ≤ ρ * Real.cos (ψ - arg x) / ‖x‖ := fun h ↦ by
    rw [le_div_iff₀ hX0]
    have := mul_le_mul_of_nonneg_left (hcd h) hρ.le
    nlinarith [mul_nonneg hρ.le hsd.le]
  have hk2 : 0 ≤ ψ → 3 / 2 * ρ ≤ ρ * (Real.cos ψ * Real.cos (arg x)) / ‖x‖ := fun h ↦ by
    rw [le_div_iff₀ hX0]
    have := mul_le_mul_of_nonneg_left (hcc h) hρ.le
    nlinarith
  -- the shift
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  have him := (Complex.abs_im_le_norm w).trans_eq hnw
  rw [abs_le] at him
  have hNle : |(N : ℝ)| ≤ 1 + ρ := by
    rw [abs_le]; constructor <;> nlinarith [hspec.1, hspec.2]
  rw [n76_f_split hxr, norm_mul, norm_mul, norm_mul, norm_mul, ← hN]
  rw [show Real.exp (63 * π) * Real.exp (2 + 1 / Real.sin δ) * ‖(2 * π * z9_b x)⁻¹‖ *
      ‖cexp (a * w / x)‖ * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ =
      ‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (a * w / x)‖ * (Real.exp (63 * π) *
        ‖cexp (n46_G0 w / (-2 * π * I * x))‖ * Real.exp (2 + 1 / Real.sin δ)) by ring,
    mul_assoc (‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (a * w / x)‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hE : 1 ≤ Real.exp (2 + 1 / Real.sin δ) := Real.one_le_exp (by positivity)
  have hd2 : 1 / (2 * Real.sin δ) ≤ 2 + 1 / Real.sin δ := by
    have : 1 / (2 * Real.sin δ) ≤ 1 / Real.sin δ := one_div_le_one_div_of_le hsd (by linarith)
    linarith
  have hψa : -π ≤ ψ := by linarith
  have hψb : ψ ≤ π := by linarith
  rcases hσ with hσ | hσ
  · -- right half
    have hre : 0 < w.re := by rw [hwre, hσ]; positivity
    refine (n76_half_right hx0 hx4 hcone hre).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hσ, one_mul] at hRe
    rw [hσ, one_mul] at hwim
    exact n76_right_bound hx0 hρ hsd hψa hψb hτ hτ0 hk1 hk2 hspec hNle hE hd2 hRe hwim
  · -- left half
    have hre : w.re ≤ 0 := by rw [hwre, hσ]; nlinarith
    refine (n76_half_left hx0 hx4 hcone hre).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hσ] at hRe
    rw [hσ] at hwim
    exact n76_left_bound hx0 hρ hsd hψa hψb hτ hτ0 hk1 hk2 hspec hNle hE hd2 hRe hwim

end MockTheta.N76
