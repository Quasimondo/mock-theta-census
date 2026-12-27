module

public import MockTheta.N77S10Cr
public import MockTheta.N44P302
public import MockTheta.N77GHead
import Mathlib.Tactic

/-!
# v281 Theorem 321, middle region: the envelope `g(u) ≤ u²/4 + I₁(u)/2`, `ψ ≤ 0`, and `c_r`

Notation of `MockTheta.N77S10Env`: `I₂`, `α(x) = ln(2 cosh x − 1)`, `I₁(a) = ∫₀ᵃ ln(1 + e^{−u}) du`,
`g(u) = sup_{x ≥ 0}(ux/2 − I₂(x))`; `p = −p₀`, `p₀ = e^{πix}`, `c_r = p^{r²+r}/(p³; p²)_r`.

* `n77_s17_main`, `n77_s17_g_le`: `ux/2 − I₂(x) ≤ F(u) := u²/4 + I₁(u)/2` for `u, x ≥ 0` (the
  text's `g(u) = ∫₀ᵘ x*(y)/2 dy < ½∫₀ᵘ ln(e^y + 1) dy`, proved as in `n77_s10_main` along the
  curve of maxima, where it reduces to `e^x ≤ e^x + e^{−x}`);
* `n77_s17_Psi_le`: for `sin²ε ≥ 3/4`, `Ψ(a) = s F(a/s) − (s/2)a² − I₁(2as)/(4s) ≤ 0`
  (`s = sin ε`; the text's `ψ′ ≤ 0` argument, with `(1 − v)(1 − v³) ≥ 0`);
* `n77_s17_F45`: for `sin²ε ≥ 1/2`, `s F(a/s) − (s/2)a² ≤ sπ²/24`;
* `n77_s17_c_prod`, `n77_s17_c_geom`, `n77_s17_c_exp`: if `Re p₀^{2j+3} ≥ 0` for `j < r`, then
  `|c_r|²·∏_{j<r}(1 + |p₀|^{4j+6}) ≤ |p₀|^{2(r²+r)}`, hence `|c_r| ≤ 2^{−r/2}` and
  `|c_r|² ≤ 2√2·e^{−2(r²+r)π Im x}·e^{−I₁(rT)/T}` with `T = 4π Im x`;
* `n77_s17_c_edge`: one step `c_{r+1} = c_r p^{2r+2}/(1 − p^{2r+3})` past that range.
-/

@[expose] public section

open Complex Set Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N74

/-! ### The envelope `F(u) = u²/4 + I₁(u)/2` -/

/-- `F(u) = u²/4 + I₁(u)/2`. -/
def n77_s17_F (u : ℝ) : ℝ := u ^ 2 / 4 + n77_s10_I1 u / 2

/-- `F′(u) = u/2 + ln(1 + e^{−u})/2 = ln(eᵘ + 1)/2`. -/
def n77_s17_Fd (u : ℝ) : ℝ := u / 2 + Real.log (1 + Real.exp (-u)) / 2

lemma n77_s17_hasDerivAt_F {u : ℝ} (hu : 0 < u) : HasDerivAt n77_s17_F (n77_s17_Fd u) u := by
  have h := ((hasDerivAt_pow 2 u).div_const 4).add ((n77_s10_hasDerivAt_I1 hu).div_const 2)
  rw [show n77_s17_F = fun u ↦ u ^ 2 / 4 + n77_s10_I1 u / 2 from rfl]
  refine h.congr_deriv ?_
  simp only [n77_s17_Fd]; norm_num; ring

lemma n77_s17_F_cont : ContinuousOn n77_s17_F (Ici 0) :=
  ((continuousOn_pow 2).div_const 4).add (n77_s10_I1_cont.div_const 2)

lemma n77_s17_F_zero : n77_s17_F 0 = 0 := by simp [n77_s17_F, n77_s10_I1_zero]

lemma n77_s17_Fd_eq (u : ℝ) : n77_s17_Fd u = Real.log (Real.exp u + 1) / 2 := by
  unfold n77_s17_Fd
  have e : Real.exp u + 1 = Real.exp u * (1 + Real.exp (-u)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring

lemma n77_s17_Fd_mono {b c : ℝ} (hcb : c ≤ b) : n77_s17_Fd c ≤ n77_s17_Fd b := by
  rw [n77_s17_Fd_eq, n77_s17_Fd_eq]
  have := Real.log_le_log (by positivity)
    (show Real.exp c + 1 ≤ Real.exp b + 1 by linarith [Real.exp_le_exp.2 hcb])
  linarith

/-- The key inequality `x/2 ≤ F′(α(x)) = ln(eˣ + e^{−x})/2`. -/
lemma n77_s17_key (x : ℝ) : x / 2 ≤ n77_s17_Fd (n77_s10_al x) := by
  rw [n77_s17_Fd_eq, n77_s10_al, Real.exp_log (n77_s10_E_pos x)]
  have h : Real.exp x ≤ Real.exp x - 1 + Real.exp (-x) + 1 := by
    linarith [Real.exp_pos (-x)]
  have := Real.log_le_log (Real.exp_pos x) h
  rw [Real.log_exp] at this
  linarith

/-- `H(y) = α(y)y/2 − I₂(y) − F(α(y)) ≤ 0` for `y ≥ 0`. -/
lemma n77_s17_H_le {y : ℝ} (hy : 0 ≤ y) :
    n77_s10_al y * y / 2 - n77_s10_I2 y - n77_s17_F (n77_s10_al y) ≤ 0 := by
  set H : ℝ → ℝ := fun y ↦ n77_s10_al y * y / 2 - n77_s10_I2 y - n77_s17_F (n77_s10_al y)
    with hH
  have hcont : ContinuousOn H (Ici 0) := by
    refine ContinuousOn.sub (ContinuousOn.sub
      ((n77_s10_al_cont.mul continuous_id).div_const 2).continuousOn ?_) ?_
    · exact n77_s10_I2_cont.continuousOn
    · exact n77_s17_F_cont.comp n77_s10_al_cont.continuousOn fun y _ ↦ n77_s10_al_nonneg y
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt H
      ((Real.exp y - Real.exp (-y)) / (Real.exp y - 1 + Real.exp (-y)) *
        (y / 2 - n77_s17_Fd (n77_s10_al y))) y := by
    intro y hy
    have h1 := n77_s10_hasDerivAt_al y
    have h2 := ((h1.mul (hasDerivAt_id y)).div_const 2).sub (n77_s10_I2_deriv y)
    have h3 := (n77_s17_hasDerivAt_F (n77_s10_al_pos hy)).comp y h1
    have h4 := h2.sub h3
    refine h4.congr_deriv ?_
    simp only [id]
    ring
  have hanti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]; exact fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hd y hy).deriv]
      have hy' : (0 : ℝ) < y := hy
      have hnum : 0 ≤ Real.exp y - Real.exp (-y) := by
        have := Real.exp_le_exp.2 (show -y ≤ y by linarith); linarith
      have hq : 0 ≤ (Real.exp y - Real.exp (-y)) / (Real.exp y - 1 + Real.exp (-y)) :=
        div_nonneg hnum (n77_s10_E_pos y).le
      exact mul_nonpos_of_nonneg_of_nonpos hq (by linarith [n77_s17_key y])
  have h0 : H 0 = 0 := by
    simp only [hH, n77_s10_al_zero, n77_s10_I2_zero, n77_s17_F_zero]; ring
  have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  rw [h0] at this
  exact this

/-- **The envelope inequality** `ux/2 − I₂(x) ≤ F(u) = u²/4 + I₁(u)/2` for all `u, x ≥ 0`. -/
theorem n77_s17_main {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x / 2 - n77_s10_I2 x ≤ n77_s17_F a := by
  rcases le_or_gt (n77_s10_al x) a with hle | hlt
  · set F : ℝ → ℝ := fun b ↦ b * x / 2 - n77_s17_F b with hF
    have hal0 := n77_s10_al_nonneg x
    have hanti : AntitoneOn F (Icc (n77_s10_al x) a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact (by fun_prop : Continuous fun b : ℝ ↦ b * x / 2).continuousOn.sub
          (n77_s17_F_cont.mono fun b hb ↦ mem_Ici.2 (hal0.trans hb.1))
      · rw [interior_Icc]
        intro b hb
        exact (((hasDerivAt_id b).mul_const x).div_const 2 |>.sub
          (n77_s17_hasDerivAt_F (lt_of_le_of_lt hal0 hb.1))).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro b hb
        have hd : HasDerivAt F (x / 2 - n77_s17_Fd b) b := by
          have := ((hasDerivAt_id b).mul_const x).div_const 2 |>.sub
            (n77_s17_hasDerivAt_F (lt_of_le_of_lt hal0 hb.1))
          refine this.congr_deriv ?_
          ring
        rw [hd.deriv]
        have := n77_s17_Fd_mono hb.1.le
        have := n77_s17_key x
        linarith
    have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [hF] at h
    have := n77_s17_H_le hx
    linarith
  · obtain ⟨x', ⟨hx'0, hx'x⟩, hx'⟩ := intermediate_value_Icc hx n77_s10_al_cont.continuousOn
      (show a ∈ Icc (n77_s10_al 0) (n77_s10_al x) by
        rw [n77_s10_al_zero]; exact ⟨ha, hlt.le⟩)
    set φ : ℝ → ℝ := fun u ↦ a * u / 2 - n77_s10_I2 u with hφ
    have hd : ∀ u, HasDerivAt φ (a / 2 - n77_s10_al u / 2) u := fun u ↦ by
      have := (((hasDerivAt_id u).const_mul a).div_const 2).sub (n77_s10_I2_deriv u)
      refine this.congr_deriv ?_
      simp
    have hanti : AntitoneOn φ (Icc x' x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact continuous_iff_continuousAt.2 (fun u ↦ (hd u).continuousAt) |>.continuousOn
      · exact fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hd u).deriv]
        have := n77_s10_al_mono hx'0 hu.1.le
        linarith
    have h := hanti ⟨le_rfl, hx'x⟩ ⟨hx'x, le_rfl⟩ hx'x
    simp only [hφ] at h
    have := n77_s17_H_le hx'0
    rw [hx'] at this
    linarith

/-- `g(u) ≤ u²/4 + I₁(u)/2`. -/
lemma n77_s17_g_le {a : ℝ} (ha : 0 ≤ a) : n77_s10_g a ≤ n77_s17_F a := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  exact ciSup_le fun x ↦ n77_s17_main ha x.2

lemma n77_s17_I1_le (u : ℝ) (hu : 0 ≤ u) : n77_s10_I1 u ≤ π ^ 2 / 12 := by
  unfold n77_s10_I1
  have h1 : -1 ≤ -Real.exp (-u) := by
    have := Real.exp_le_one_iff.2 (show -u ≤ 0 by linarith); linarith
  rcases h1.lt_or_eq with h1 | h1
  · have := N44.n44_Li2R_nonpos h1 (by linarith [Real.exp_pos (-u)]); linarith
  · rw [← h1, n77_Li2_neg_one]; have : 0 < π ^ 2 := by positivity
    linarith

lemma n77_s17_I1_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ n77_s10_I1 u := by
  have h := n77_s10_Fmono (u := 0) (v := u) le_rfl hu
  unfold n77_s10_I1
  simp only [neg_zero, Real.exp_zero, n77_Li2_neg_one] at h
  linarith

/-- For `sin²ε ≥ 1/2`: `s·F(a/s) − (s/2)a² ≤ sπ²/24`. -/
lemma n77_s17_F45 {s a : ℝ} (hs0 : 0 < s) (hs : 1 / 2 ≤ s ^ 2) (ha : 0 ≤ a) :
    s * n77_s17_F (a / s) - s / 2 * a ^ 2 ≤ s * (π ^ 2 / 24) := by
  have hI := n77_s17_I1_le (a / s) (by positivity)
  unfold n77_s17_F
  have e : s * ((a / s) ^ 2 / 4 + n77_s10_I1 (a / s) / 2) - s / 2 * a ^ 2 =
      a ^ 2 * (1 - 2 * s ^ 2) / (4 * s) + s * n77_s10_I1 (a / s) / 2 := by
    field_simp; ring
  rw [e]
  have h1 : a ^ 2 * (1 - 2 * s ^ 2) / (4 * s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith))
      (by positivity)
  nlinarith

/-- `Ψ(a) = s F(a/s) − (s/2)a² − I₁(2as)/(4s)`. -/
def n77_s17_Psi (s a : ℝ) : ℝ :=
  s * n77_s17_F (a / s) - s / 2 * a ^ 2 - n77_s10_I1 (2 * a * s) / (4 * s)

/-- `ln(1 + e^{−u}) − ln(1 + e^{−2u}) ≤ u/2`: with `v = e^{−u/2}`, `(1 − v)(1 − v³) ≥ 0`. -/
lemma n77_s17_log_ratio {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + Real.exp (-u)) - Real.log (1 + Real.exp (-(2 * u))) ≤ u / 2 := by
  set v := Real.exp (-(u / 2)) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e1 : Real.exp (-u) = v ^ 2 := by rw [hv, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(2 * u)) = v ^ 4 := by
    rw [hv, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.log v = -(u / 2) := by rw [hv, Real.log_exp]
  rw [e1, e2, ← Real.log_div (by positivity) (by positivity)]
  have hle : (1 + v ^ 2) / (1 + v ^ 4) ≤ v⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    rw [show v⁻¹ * (1 + v ^ 4) = (1 + v ^ 4) / v by field_simp, le_div_iff₀ hv0]
    nlinarith [mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 (pow_le_one₀ hv0.le hv1 (n := 3))),
      sq_nonneg v]
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_inv, e3] at this
  linarith

/-- **`ψ ≤ 0`** for `sin²ε ≥ 3/4`: `Ψ(a) ≤ 0` for all `a ≥ 0`. -/
theorem n77_s17_Psi_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hs : 3 / 4 ≤ s ^ 2) {a : ℝ}
    (ha : 0 ≤ a) : n77_s17_Psi s a ≤ 0 := by
  have hcont : ContinuousOn (n77_s17_Psi s) (Ici 0) := by
    unfold n77_s17_Psi
    refine ContinuousOn.sub (ContinuousOn.sub (continuousOn_const.mul ?_) ?_) ?_
    · exact n77_s17_F_cont.comp (continuousOn_id.div_const s)
        fun b hb ↦ mem_Ici.2 (div_nonneg hb hs0.le)
    · exact continuousOn_const.mul (continuousOn_pow 2)
    · refine ContinuousOn.div_const ?_ _
      exact n77_s10_I1_cont.comp ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
        fun b hb ↦ mem_Ici.2 (by have : (0 : ℝ) ≤ b := hb; positivity)
  have hd : ∀ b ∈ Ioi (0 : ℝ), HasDerivAt (n77_s17_Psi s)
      (n77_s17_Fd (b / s) - s * b - Real.log (1 + Real.exp (-(2 * b * s))) / 2) b := by
    intro b hb
    have hb' : (0 : ℝ) < b := hb
    have h1 := ((n77_s17_hasDerivAt_F (div_pos hb' hs0)).comp b
      ((hasDerivAt_id b).div_const s)).const_mul s
    have h2 := ((hasDerivAt_pow 2 b).const_mul (s / 2))
    have h3 := ((n77_s10_hasDerivAt_I1 (by positivity : 0 < 2 * b * s)).comp b
      (((hasDerivAt_id b).const_mul 2).mul_const s)).div_const (4 * s)
    have h4 := (h1.sub h2).sub h3
    refine h4.congr_deriv ?_
    field_simp
    ring
  have hanti : AntitoneOn (n77_s17_Psi s) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]; exact fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro b hb
      rw [(hd b hb).deriv]
      have hb' : (0 : ℝ) < b := hb
      set u := b / s with hu
      have hu0 : 0 ≤ u := by positivity
      have hbu : b = s * u := by rw [hu]; field_simp
      have h1 : 3 / 4 * u ≤ s * b := by rw [hbu]; nlinarith
      have h2 : 2 * b * s ≤ 2 * u := by rw [hbu]; nlinarith
      have h3 : Real.log (1 + Real.exp (-(2 * u))) ≤ Real.log (1 + Real.exp (-(2 * b * s))) :=
        Real.log_le_log (by positivity)
          (by linarith [Real.exp_le_exp.2 (show -(2 * u) ≤ -(2 * b * s) by linarith)])
      have h4 := n77_s17_log_ratio hu0
      unfold n77_s17_Fd
      linarith
  have h0 : n77_s17_Psi s 0 = 0 := by
    simp [n77_s17_Psi, n77_s17_F_zero, n77_s10_I1_zero]
  have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ha) ha
  rw [h0] at this
  exact this

/-! ### The coefficients `c_r` -/

/-- If `Re p₀^{2j+3} ≥ 0` for all `j < r`, then
`|c_r|²·∏_{j<r}(1 + |p₀|^{4j+6}) ≤ |p₀|^{2(r²+r)}`. -/
theorem n77_s17_c_prod {x : ℂ} (him : 0 ≤ x.im) (hre : 0 ≤ x.re) {r : ℕ}
    (hr : (2 * r + 1) * (π * x.re) ≤ π / 2) :
    ‖n74_d_c (n74_d_p x) r‖ ^ 2 * ∏ j ∈ range r, (1 + ‖cexp (π * I * x)‖ ^ (4 * j + 6)) ≤
      ‖cexp (π * I * x)‖ ^ (2 * (r ^ 2 + r)) := by
  have hpi := Real.pi_pos
  set p₀ := cexp (π * I * x) with hp₀
  have hp : n74_d_p x = -p₀ := rfl
  have hfac : ∀ j : ℕ, 1 - (-p₀) ^ 3 * ((-p₀) ^ 2) ^ j = 1 + p₀ ^ (2 * j + 3) := by
    intro j
    rw [← pow_mul, ← pow_add, show 3 + 2 * j = 2 * j + 3 by ring,
      Odd.neg_pow ⟨j + 1, by ring⟩]
    ring
  have hre_pos : ∀ j : ℕ, j < r → 0 ≤ (p₀ ^ (2 * j + 3)).re := by
    intro j hj
    rw [hp₀, ← Complex.exp_nat_mul, Complex.exp_re]
    have him' : ((((2 * j + 3 : ℕ) : ℂ) * (π * I * x)).im) = (2 * j + 3) * (π * x.re) := by
      simp <;> ring
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;> rw [him']
    · have : (0 : ℝ) ≤ (2 * j + 3) * (π * x.re) := by positivity
      linarith
    · have hj' : (2 * (j : ℝ) + 3) ≤ 2 * r + 1 := by
        have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
        linarith
      have h0 : 0 ≤ π * x.re := by positivity
      nlinarith
  have hnorm : ∀ j : ℕ, ‖p₀ ^ (2 * j + 3)‖ ^ 2 = ‖p₀‖ ^ (4 * j + 6) := by
    intro j; rw [norm_pow, ← pow_mul]; congr 1; ring
  have hone : ∀ j : ℕ, j < r → 1 + ‖p₀‖ ^ (4 * j + 6) ≤ ‖1 + p₀ ^ (2 * j + 3)‖ ^ 2 := by
    intro j hj
    rw [← hnorm j, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    have := hre_pos j hj
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith
  have hprod : ∏ j ∈ range r, (1 + ‖p₀‖ ^ (4 * j + 6)) ≤
      ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ ^ 2 := by
    rw [norm_prod, ← Finset.prod_pow]
    gcongr with j hj
    exact hone j (mem_range.1 hj)
  have hqp : qPochhammer ((-p₀) ^ 3) ((-p₀) ^ 2) r = ∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3)) := by
    simp only [qPochhammer, hfac]
  have hP1 : 1 ≤ ∏ j ∈ range r, (1 + ‖p₀‖ ^ (4 * j + 6)) :=
    one_le_prod₀ fun j _ ↦ by have := pow_nonneg (norm_nonneg p₀) (4 * j + 6); linarith
  have hPpos : 0 < ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ := by
    have := hprod.trans' hP1
    by_contra hc
    push Not at hc
    have h0 : ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [h0] at this; norm_num at this
  have hc : ‖n74_d_c (n74_d_p x) r‖ = ‖p₀‖ ^ (r ^ 2 + r) /
      ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ := by
    rw [n74_d_c, hp, hqp, norm_div, norm_pow, norm_neg]
  rw [hc, div_pow]
  calc (‖p₀‖ ^ (r ^ 2 + r)) ^ 2 / ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ ^ 2 *
        ∏ j ∈ range r, (1 + ‖p₀‖ ^ (4 * j + 6))
      ≤ (‖p₀‖ ^ (r ^ 2 + r)) ^ 2 / ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ ^ 2 *
        ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ ^ 2 := by gcongr
    _ = ‖p₀‖ ^ (2 * (r ^ 2 + r)) := by
        rw [div_mul_cancel₀ _ (by positivity), ← pow_mul, mul_comm]

/-- `∏_{j<r}(1 + y^{4j+6}) ≥ 2^r·y^{r²+2r}`. -/
lemma n77_s17_prod_ge (y : ℝ) (hy : 0 ≤ y) (r : ℕ) :
    2 ^ r * y ^ (r ^ 2 + 2 * r) ≤ ∏ j ∈ range r, (1 + y ^ (4 * j + 6)) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    have h2 : 2 * y ^ (2 * k + 3) ≤ 1 + y ^ (4 * k + 6) := by
      have : y ^ (4 * k + 6) = (y ^ (2 * k + 3)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      rw [this]; nlinarith [sq_nonneg (y ^ (2 * k + 3) - 1)]
    have e : 2 ^ (k + 1) * y ^ ((k + 1) ^ 2 + 2 * (k + 1)) =
        (2 ^ k * y ^ (k ^ 2 + 2 * k)) * (2 * y ^ (2 * k + 3)) := by
      rw [show (k + 1) ^ 2 + 2 * (k + 1) = (k ^ 2 + 2 * k) + (2 * k + 3) by ring, pow_add,
        pow_succ]; ring
    rw [e]
    exact mul_le_mul ih h2 (by positivity) (by positivity)

/-- In the range of `n77_s17_c_prod`: `|c_r| ≤ 2^{−r/2}`. -/
theorem n77_s17_c_geom {x : ℂ} (him : 0 ≤ x.im) (hre : 0 ≤ x.re) {r : ℕ}
    (hr : (2 * r + 1) * (π * x.re) ≤ π / 2) :
    ‖n74_d_c (n74_d_p x) r‖ ≤ (1 / √2) ^ r := by
  have hpi := Real.pi_pos
  set y := ‖cexp (π * I * x)‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy1 : y ≤ 1 := by
    rw [hy, Complex.norm_exp]
    have : (π * I * x).re = -(π * x.im) := by simp
    rw [this, Real.exp_le_one_iff]; nlinarith
  have h1 := n77_s17_c_prod him hre hr
  have h2 := n77_s17_prod_ge y hy0 r
  set c := ‖n74_d_c (n74_d_p x) r‖
  have hsq : c ^ 2 ≤ ((1 / √2) ^ r) ^ 2 := by
    have e1 : ((1 / √2) ^ r) ^ 2 = 1 / 2 ^ r := by
      have h2' : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      calc ((1 / √2) ^ r) ^ 2 = ((1 / √2) ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 1 / 2 ^ r := by rw [h2', one_div_pow]
    rw [e1, le_div_iff₀ (by positivity)]
    -- `c²·2^r·y^{r²+2r} ≤ y^{2r²+2r} ≤ y^{r²+2r}`
    have h3 : c ^ 2 * (2 ^ r * y ^ (r ^ 2 + 2 * r)) ≤ y ^ (2 * (r ^ 2 + r)) :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg c)).trans h1
    rcases hy0.lt_or_eq with hy0 | hy0
    · have e2 : y ^ (2 * (r ^ 2 + r)) = y ^ (r ^ 2) * y ^ (r ^ 2 + 2 * r) := by
        rw [← pow_add]; congr 1; ring
      rw [e2] at h3
      have h4 : y ^ (r ^ 2) ≤ 1 := pow_le_one₀ hy0.le hy1
      have h5 : 0 < y ^ (r ^ 2 + 2 * r) := by positivity
      nlinarith
    · -- `y = 0` is impossible
      exact absurd hy0.symm (by rw [hy]; exact (norm_pos_iff.2 (Complex.exp_ne_zero _)).ne')
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- In the range of `n77_s17_c_prod`, with `T = 4π Im x > 0`:
`|c_r|² ≤ 2√2·e^{−2(r²+r)π Im x}·e^{−I₁(rT)/T}`. -/
theorem n77_s17_c_exp {x : ℂ} (him : 0 < x.im) (hre : 0 ≤ x.re) {r : ℕ}
    (hr : (2 * r + 1) * (π * x.re) ≤ π / 2) :
    ‖n74_d_c (n74_d_p x) r‖ ^ 2 ≤ 2 * √2 * Real.exp (-(2 * (r ^ 2 + r) * (π * x.im))) *
      Real.exp (-(n77_s10_I1 (r * (4 * π * x.im)) / (4 * π * x.im))) := by
  have hpi := Real.pi_pos
  set T := 4 * π * x.im with hT
  have hT0 : 0 < T := by positivity
  have h1 := n77_s17_c_prod him.le hre hr
  have hy : ‖cexp (π * I * x)‖ = Real.exp (-(π * x.im)) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [hy] at h1
  have hP : ∏ j ∈ range r, (1 + Real.exp (-(π * x.im)) ^ (4 * j + 6)) =
      ∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T))) := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_nat_mul]; congr 2; rw [hT]; push_cast; ring
  rw [hP] at h1
  have hpos : 0 < ∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T))) :=
    prod_pos fun j _ ↦ by positivity
  have hlog : n77_s10_I1 (r * T) / T - 3 / 2 * Real.log 2 ≤
      Real.log (∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T)))) := by
    rw [Real.log_prod (fun j _ ↦ by positivity)]
    exact n77_s10_sum_ge hT0 r
  have hge : Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2) ≤
      ∏ j ∈ range r, (1 + Real.exp (-((j + 3 / 2) * T))) := by
    have h := Real.exp_le_exp.2 hlog
    rw [Real.exp_log hpos, Real.exp_sub] at h
    have e : Real.exp (3 / 2 * Real.log 2) = 2 * √2 := by
      rw [show 3 / 2 * Real.log 2 = Real.log 2 + Real.log 2 / 2 by ring, Real.exp_add,
        Real.exp_log (by norm_num), Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
      congr 1; ring_nf
    rwa [e] at h
  have hpow : Real.exp (-(π * x.im)) ^ (2 * (r ^ 2 + r)) =
      Real.exp (-(2 * (r ^ 2 + r) * (π * x.im))) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow] at h1
  set c2 := ‖n74_d_c (n74_d_p x) r‖ ^ 2
  have hc2 : 0 ≤ c2 := sq_nonneg _
  have hE := Real.exp_pos (n77_s10_I1 (r * T) / T)
  have hEi : Real.exp (-(n77_s10_I1 (r * T) / T)) = (Real.exp (n77_s10_I1 (r * T) / T))⁻¹ :=
    Real.exp_neg _
  rw [hEi]
  have h2 : c2 * (Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2)) ≤
      Real.exp (-(2 * (r ^ 2 + r) * (π * x.im))) :=
    (mul_le_mul_of_nonneg_left hge hc2).trans h1
  have hs : 0 < 2 * √2 := by positivity
  rw [show c2 * (Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2)) =
    c2 * Real.exp (n77_s10_I1 (r * T) / T) / (2 * √2) by ring, div_le_iff₀ hs] at h2
  calc c2 = c2 * Real.exp (n77_s10_I1 (r * T) / T) * (Real.exp (n77_s10_I1 (r * T) / T))⁻¹ := by
        field_simp
    _ ≤ Real.exp (-(2 * (r ^ 2 + r) * (π * x.im))) * (2 * √2) *
          (Real.exp (n77_s10_I1 (r * T) / T))⁻¹ := by gcongr
    _ = _ := by ring

/-- One step past the range: if `|p|^{2r+3} ≤ θ < 1`, then
`|c_{r+1}| ≤ |c_r|·|p|^{2r+2}/(1 − θ)`. -/
lemma n77_s17_c_edge {p : ℂ} {r : ℕ} {θ : ℝ} (hθ : θ < 1) (hp : ‖p‖ ^ (2 * r + 3) ≤ θ) :
    ‖n74_d_c p (r + 1)‖ ≤ ‖n74_d_c p r‖ * ‖p‖ ^ (2 * r + 2) / (1 - θ) := by
  rw [n77_gg_c_succ, norm_mul, norm_div, norm_pow]
  have h1 : 1 - θ ≤ ‖1 - p ^ (2 * r + 3)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (p ^ (2 * r + 3))
    rw [norm_one, norm_pow] at this; linarith
  have h0 : 0 < 1 - θ := by linarith
  rw [mul_div_assoc]
  gcongr

end MockTheta.N77
