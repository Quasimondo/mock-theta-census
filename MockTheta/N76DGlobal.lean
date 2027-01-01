module

public import MockTheta.N76DLocal
public import MockTheta.N46P357
import Mathlib.Tactic

/-!
# The global bound of the kernel integrand on `ℓ_θ` at complex `x`

Sector `x ≠ 0`, `|x| ≤ ¼`, `0 ≤ ε = arg x ≤ 60°`, `0 < θ ≤ 45°`, `θ_s = θ + ε ≤ 85°`,
`e = e^{−iθ}`, `e_s = e^{−iθ_s}`, `γ = log 2/(2π)`, `t = −2πix`, `b = √x`, `f_m = n76_dF x m`,
`k(s) = 1/(1 + e^s)`. If `η₀ ≤ m cos θ_s − γ sin θ_s` and `η₀ ≤ (1 − m) cos θ_s + γ sin θ_s`, then
for `r ≠ 0` (`n76_global`):

  `|2πb·e^{πi/(24x)}·f_m(|x|re)·k(re_s)| ≤ C₃₅₉·c_K·e^{−η|r|}`,  `η = min(η₀/4, 1/(2π))`,

from Lemma P359 (with `δ = 5°`), Lemma P360 (with `c = m − 1` on the right, `c = m` on the left)
and the kernel bound `n76_ker_le`; here `e^{πi/(24x)} = e^{−G₀(0)/t}`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N45 MockTheta.N46 MockTheta.N49

/-- The constant of Lemma P359 at `δ = 5°`. -/
def n76_C359 : ℝ := Real.exp (63 * π) * Real.exp (2 + 1 / Real.sin (π / 36))

lemma n76_C359_pos : 0 < n76_C359 := by unfold n76_C359; positivity

/-- `η = min(η₀/4, 1/(2π))`. -/
def n76_eta (η₀ : ℝ) : ℝ := min (η₀ / 4) (1 / (2 * π))

lemma n76_eta_pos {η₀ : ℝ} (h : 0 < η₀) : 0 < n76_eta η₀ :=
  lt_min (by positivity) (by have := Real.pi_pos; positivity)

/-- `Re(z/t) = Re(i·e^{−iε}·z)/(2π|x|)`. -/
lemma n76_re_div_t {x : ℂ} (hx0 : x ≠ 0) (z : ℂ) :
    (z / (-2 * π * I * x)).re = (I * cexp (-((arg x : ℂ) * I)) * z).re / (2 * π * ‖x‖) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hn0 : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : z / (-2 * π * I * x) =
      (I * cexp (-((arg x : ℂ) * I)) * z) / ((2 * π * ‖x‖ : ℝ) : ℂ) := by
    conv_lhs => rw [n76_x_polar x]
    have hE := Complex.exp_ne_zero ((arg x : ℂ) * I)
    rw [Complex.exp_neg]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e, Complex.div_ofReal_re]

/-- `|e^{πi/(24x)}·e^{G₀(w)/t}| = e^{Φ_ε(w)/(2π|x|)}`. -/
lemma n76_norm_G0 {x : ℂ} (hx0 : x ≠ 0) (w : ℂ) :
    ‖cexp (π * I / (24 * x))‖ * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ =
      Real.exp (n46_Phi (arg x) w / (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp]
  congr 1
  have e : π * I / (24 * x) + n46_G0 w / (-2 * π * I * x) =
      (n46_G0 w - n46_G0 0) / (-2 * π * I * x) := by
    rw [n46_G0_zero]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [e, n76_re_div_t hx0, n46_Phi]

/-- `Re(w/x) = r·cos θ_s` for `w = |x|re^{−iθ}`. -/
lemma n76_re_w_div {x : ℂ} (hx0 : x ≠ 0) (θ r : ℝ) :
    ((((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / x).re = r * Real.cos (θ + arg x) := by
  rw [show (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / x =
    r * (((‖x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) / x) by push_cast; ring, n76_dir_x hx0,
    N45.n45_re_line]

/-- The exponent bound on the right half (`r ≥ 0`). -/
lemma n76_exp_right {η₀ : ℝ} (hη₀ : 0 < η₀) {x : ℂ} (hx0 : x ≠ 0) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (hs : θ + arg x ≤ 17 * π / 36) {m : ℝ}
    (hR : η₀ ≤ (1 - m) * Real.cos (θ + arg x) + n45_gamma * Real.sin (θ + arg x))
    {r : ℝ} (hr : 0 ≤ r) :
    (m - 1) * (r * Real.cos (θ + arg x)) +
        n46_Phi (arg x) (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / (2 * π * ‖x‖) ≤
      -(η₀ / 4 * r) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set rw := ‖x‖ * r with hrw
  have hrw0 : 0 ≤ rw := by positivity
  set B := Real.log 2 * Real.sin (θ + arg x)
  set A := 2 * π * (m - 1) * Real.cos (θ + arg x)
  have hBA : 2 * π * η₀ ≤ B - A := by
    have : 2 * π * η₀ ≤ 2 * π * ((1 - m) * Real.cos (θ + arg x) +
        n45_gamma * Real.sin (θ + arg x)) := by gcongr
    have e : 2 * π * ((1 - m) * Real.cos (θ + arg x) + n45_gamma * Real.sin (θ + arg x)) =
        B - A := by simp only [B, A, n45_gamma]; field_simp; ring
    linarith
  have hC : 0 ≤ Real.cos (θ + arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hre := n46_re_rot (arg x) θ rw
  -- `2π(m−1)·Re + Φ ≤ −(B − A)·r_w/4`
  have key : 2 * π * (m - 1) * (cexp (-((arg x : ℂ) * I)) * (rw * cexp (-((θ : ℂ) * I)))).re +
      n46_Phi (arg x) (rw * cexp (-((θ : ℂ) * I))) ≤ -((B - A) * rw / 4) := by
    rcases le_or_gt 0 (m - 1) with hm | hm
    · have h := ((n46_lemmaP360 harg0 harg hθ0 hθ hs (m - 1)).1 rw hrw0).2.2.1
        (by positivity) (by nlinarith [mul_pos (mul_pos two_pos hpi) hη₀])
      exact h
    · have h := ((n46_lemmaP360 harg0 harg hθ0 hθ hs ((m - 1) / 4)).1 rw hrw0).2.2.2
        (by linarith)
      rw [hre] at h ⊢
      have hA0 : A ≤ 0 := by
        simp only [A]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          hm.le) hC
      have e : 2 * π * ((m - 1) / 4) * (rw * Real.cos (θ + arg x)) = A * rw / 4 := by
        simp only [A]; ring
      have e2 : 2 * π * (m - 1) * (rw * Real.cos (θ + arg x)) = A * rw := by simp only [A]; ring
      rw [e] at h
      rw [e2]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hA0 hrw0]
  rw [hre] at key
  have hdiv : (2 * π * (m - 1) * (rw * Real.cos (θ + arg x)) +
      n46_Phi (arg x) (rw * cexp (-((θ : ℂ) * I)))) / (2 * π * ‖x‖) ≤
      -((B - A) * rw / 4) / (2 * π * ‖x‖) := div_le_div_of_nonneg_right key (by positivity)
  have e1 : (2 * π * (m - 1) * (rw * Real.cos (θ + arg x)) +
      n46_Phi (arg x) (rw * cexp (-((θ : ℂ) * I)))) / (2 * π * ‖x‖) =
      (m - 1) * (r * Real.cos (θ + arg x)) +
        n46_Phi (arg x) (rw * cexp (-((θ : ℂ) * I))) / (2 * π * ‖x‖) := by
    simp only [hrw]; field_simp
  have e2 : -((B - A) * rw / 4) / (2 * π * ‖x‖) = -((B - A) / (2 * π) * r / 4) := by
    simp only [hrw]; field_simp
  have h3 : η₀ ≤ (B - A) / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [e1, e2] at hdiv
  push_cast at hdiv ⊢
  nlinarith

/-- The exponent bound on the left half (`r ≤ 0`). -/
lemma n76_exp_left {η₀ : ℝ} (hη₀ : 0 < η₀) {x : ℂ} (hx0 : x ≠ 0) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hs : θ + arg x ≤ 17 * π / 36) {m : ℝ}
    (hL : η₀ ≤ m * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x))
    {r : ℝ} (hr : r ≤ 0) :
    m * (r * Real.cos (θ + arg x)) +
        n46_Phi (arg x) (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / (2 * π * ‖x‖) ≤
      -(n76_eta η₀ * |r|) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set ρw := ‖x‖ * -r with hρw
  have hρw0 : 0 ≤ ρw := by have : 0 ≤ -r := by linarith
                           positivity
  set B := Real.log 2 * Real.sin (θ + arg x)
  set A := 2 * π * m * Real.cos (θ + arg x)
  have hAB : 2 * π * η₀ ≤ A - B := by
    have : 2 * π * η₀ ≤ 2 * π * (m * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x)) := by
      gcongr
    have e : 2 * π * (m * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x)) = A - B := by
      simp only [B, A, n45_gamma]; field_simp
    linarith
  have h := ((n46_lemmaP360 harg0 harg hθ0 hθ hs m).2 ρw hρw0).2.2 (by
    have : 0 < 2 * π * η₀ := by positivity
    linarith)
  have hw : ((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) = -(ρw * cexp (-((θ : ℂ) * I))) := by
    simp only [hρw]; push_cast; ring
  rw [← hw, show cexp (-((arg x : ℂ) * I)) * (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) =
    ((‖x‖ * r : ℝ) : ℂ) * cexp (-(((θ + arg x : ℝ) : ℂ) * I)) by
      rw [show -(((θ + arg x : ℝ) : ℂ) * I) = -((arg x : ℂ) * I) + -((θ : ℂ) * I) by
        push_cast; ring, Complex.exp_add]; ring, N45.n45_re_line] at h
  have hmin : min (2 * π * η₀) 1 ≤ min (A - B) 1 := min_le_min_right _ hAB
  have hdiv := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * π * ‖x‖)
  have e1 : (2 * π * m * (‖x‖ * r * Real.cos (θ + arg x)) +
      n46_Phi (arg x) (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)))) / (2 * π * ‖x‖) =
      m * (r * Real.cos (θ + arg x)) +
        n46_Phi (arg x) (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / (2 * π * ‖x‖) := by
    field_simp
  rw [e1] at hdiv
  have e2 : -(min (A - B) 1 * ρw) / (2 * π * ‖x‖) = -(min (A - B) 1 / (2 * π) * |r|) := by
    simp only [hρw]; rw [abs_of_nonpos hr]; field_simp
  rw [e2] at hdiv
  have h4 : n76_eta η₀ ≤ min (A - B) 1 / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hmin
    unfold n76_eta
    rcases min_choice (2 * π * η₀) 1 with hc | hc <;> rw [hc]
    · have := min_le_left (η₀ / 4) (1 / (2 * π)); nlinarith
    · have := min_le_right (η₀ / 4) (1 / (2 * π))
      have e : 1 / (2 * π) * (2 * π) = 1 := by field_simp
      nlinarith
  have := mul_le_mul_of_nonneg_right h4 (abs_nonneg r)
  linarith

/-- **The global bound** on `ℓ_θ` (`r ≠ 0`). -/
theorem n76_global {η₀ : ℝ} (hη₀ : 0 < η₀) {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4)
    (harg0 : 0 ≤ arg x) (harg : arg x ≤ π / 3) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hs : θ + arg x ≤ 17 * π / 36) {m : ℝ}
    (hL : η₀ ≤ m * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x))
    (hR : η₀ ≤ (1 - m) * Real.cos (θ + arg x) + n45_gamma * Real.sin (θ + arg x))
    {r : ℝ} (hr : r ≠ 0) :
    ‖2 * π * z9_b x * cexp (π * I / (24 * x)) *
        n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
        (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹‖ ≤
      n76_C359 * n76_cK * Real.exp (-(n76_eta η₀ * |r|)) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨hcone, hxr, -, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  have hb := n29_b_ne hxr
  have hb0 : (2 * π * z9_b x) ≠ 0 := by
    have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [hb, hp0]
  set w : ℂ := ((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) with hw
  -- Lemma P359 at `w`
  have hP : ‖n76_dF x m w‖ ≤ n76_C359 * ‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (m * w / x)‖ *
      ‖cexp (n46_G0 w / (-2 * π * I * x))‖ := by
    have hδ : (0 : ℝ) < π / 36 := by positivity
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · have hw' : w = ((-1 * (‖x‖ * -r) : ℝ) : ℂ) * cexp (((-θ : ℝ) : ℂ) * I) := by
        rw [hw]; push_cast; ring_nf
      have h := n76_lemmaP359 hδ (by linarith) hx0 hx4 harg0 harg (ρ := ‖x‖ * -r) (ψ := -θ)
        (σ := -1) (by have : 0 < -r := by linarith
                      positivity) (by linarith) (by linarith) (Or.inr rfl) m
      rw [← hw'] at h
      exact h
    · have hw' : w = ((1 * (‖x‖ * r) : ℝ) : ℂ) * cexp (((-θ : ℝ) : ℂ) * I) := by
        rw [hw]; push_cast; ring_nf
      have h := n76_lemmaP359 hδ (by linarith) hx0 hx4 harg0 harg (ρ := ‖x‖ * r) (ψ := -θ)
        (σ := 1) (by positivity) (by linarith) (by linarith) (Or.inl rfl) m
      rw [← hw'] at h
      exact h
  have hk := n76_ker_le (θs := θ + arg x) (by linarith) hs r
  have hmw : ‖cexp (m * w / x)‖ = Real.exp (m * (r * Real.cos (θ + arg x))) := by
    rw [Complex.norm_exp, show (m : ℂ) * w / x = m * (w / x) by ring, Complex.re_ofReal_mul,
      hw, n76_re_w_div hx0]
  have hG := n76_norm_G0 hx0 w
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖2 * π * z9_b x‖ * ‖cexp (π * I / (24 * x))‖ * ‖n76_dF x m w‖ *
        ‖(1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹‖ ≤
      ‖2 * π * z9_b x‖ * ‖cexp (π * I / (24 * x))‖ * (n76_C359 * ‖(2 * π * z9_b x)⁻¹‖ *
        ‖cexp (m * w / x)‖ * ‖cexp (n46_G0 w / (-2 * π * I * x))‖) *
        (n76_cK * Real.exp (-max (r * Real.cos (θ + arg x)) 0)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hk (norm_nonneg _) ?_
        exact le_trans (by positivity) (mul_le_mul_of_nonneg_left hP (by positivity))
    _ = n76_C359 * n76_cK * Real.exp (m * (r * Real.cos (θ + arg x)) +
        n46_Phi (arg x) w / (2 * π * ‖x‖) + -max (r * Real.cos (θ + arg x)) 0) := by
        rw [Real.exp_add, Real.exp_add, ← hG, ← hmw, norm_inv]
        field_simp
    _ ≤ n76_C359 * n76_cK * Real.exp (-(n76_eta η₀ * |r|)) := by
        have hc := n76_C359_pos
        have hK := n76_cK_pos
        gcongr
        rcases lt_or_gt_of_ne hr with hneg | hpos
        · have h := n76_exp_left hη₀ hx0 harg0 harg hθ0 hθ hs hL hneg.le
          have hC : 0 ≤ Real.cos (θ + arg x) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hneg.le hC)]
          linarith
        · have h := n76_exp_right hη₀ hx0 harg0 harg hθ0 hθ hs hR hpos.le
          have hC : 0 ≤ Real.cos (θ + arg x) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          rw [max_eq_left (mul_nonneg hpos.le hC), abs_of_pos hpos]
          have : n76_eta η₀ ≤ η₀ / 4 := min_le_left _ _
          nlinarith

end MockTheta.N76
