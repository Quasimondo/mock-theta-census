module

public import MockTheta.N76DGlobal
public import MockTheta.N63ECore
import Mathlib.Tactic

/-!
# The endpoint asymptotics of the kernel integral on `ℓ_θ` at complex `x`

Sector `x ≠ 0`, `|x| ≤ ¼`, `0 ≤ ε = arg x ≤ 60°`, `0 < θ ≤ 45°`, `θ_s = θ + ε ≤ 85°`,
`e = e^{−iθ}`, `e_s = e^{−iθ_s}`, `γ = log 2/(2π)`, `b = √x`, and (`n76_D`)

  `D_m(r) = 2πb·e^{πi/(24x)}·f_m(|x|re)·k(re_s)`,  `L_m(r) = e^{(m − iγ)re_s}/(1 + e^{re_s})`.

For `η₀ > 0`, `η₀ ≤ m cos θ_s − γ sin θ_s` and `η₀ ≤ (1 − m) cos θ_s + γ sin θ_s`:

* `n76_D_bound`: `|D_m(r) − L_m(r)| ≤ K|x|·e^{−η|r|/4}` for all real `r` (Taylor at `w = 0` with
  `n76_local` for `|x||r| ≤ s₀`, the global bound `n76_global` beyond);
* `n76_core`: `|∫ D_m(r)·e_s dr − π/sin(π(m − iγ))| ≤ K′|x|`, uniformly in `x`, `θ`, `m`.
-/

@[expose] public section

open Complex Set MeasureTheory Filter QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N45 MockTheta.N46 MockTheta.N49
  MockTheta.N63

/-- `D_m(r) = 2πb·e^{πi/(24x)}·f_m(|x|re^{−iθ})·k(re^{−iθ_s})`. -/
def n76_D (x : ℂ) (θ m r : ℝ) : ℂ :=
  2 * π * z9_b x * cexp (π * I / (24 * x)) *
    n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
    (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹

/-- The kernel does not vanish on `e^{−iθ_s}ℝ`, `θ_s < 90°`. -/
lemma n76_ker_ne {θs : ℝ} (h0 : 0 ≤ θs) (h1 : θs < π / 2) (y : ℝ) :
    1 + cexp (y * cexp (-((θs : ℂ) * I))) ≠ 0 := fun h ↦ by
  have hcos : 0 < Real.cos θs := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have h1' : ‖cexp (y * cexp (-((θs : ℂ) * I)))‖ = 1 := by
    rw [show cexp (y * cexp (-((θs : ℂ) * I))) = -1 by linear_combination h, norm_neg, norm_one]
  rw [Complex.norm_exp, Real.exp_eq_one_iff, N45.n45_re_line] at h1'
  rcases mul_eq_zero.1 h1' with h2 | h2
  · rw [h2] at h; simp at h
  · exact hcos.ne' h2

/-- `r ↦ f_m(|x|re^{−iθ})` is continuous (`θ + ε < 90°`). -/
lemma n76_f_cont {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ + arg x < π / 2) (m : ℝ) :
    Continuous fun r : ℝ ↦ n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) := by
  obtain ⟨-, hxr, hcx, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  unfold n76_dF
  refine Continuous.mul (by fun_prop) ?_
  rw [continuous_iff_continuousAt]
  intro r
  have hd := n29_differentiableAt_Psi (c := 1 / 2) hxr (by norm_num) (by norm_num) hcx
    (n76_good_line hx0 hxr harg0 hθ0 hθ r)
  exact hd.continuousAt.comp (f := fun r : ℝ ↦ (x, (((‖x‖ * r : ℝ) : ℂ) *
    cexp (-((θ : ℂ) * I))) / (2 * π * z9_b x))) (by fun_prop)

lemma n76_D_cont {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ + arg x < π / 2) (m : ℝ) :
    Continuous fun r : ℝ ↦ n76_D x θ m r := by
  unfold n76_D
  refine ((continuous_const.mul (n76_f_cont hx0 hx4 harg0 harg hθ0 hθ m))).mul ?_
  exact Continuous.inv₀ (by fun_prop) (n76_ker_ne (by linarith) hθ)

/-- `|L_m(r)| ≤ c_K·e^{−η₀|r|}`. -/
lemma n76_L_bound {θs η₀ m : ℝ} (h0 : 0 < θs) (h1 : θs ≤ 17 * π / 36)
    (hL : η₀ ≤ m * Real.cos θs - n45_gamma * Real.sin θs)
    (hR : η₀ ≤ (1 - m) * Real.cos θs + n45_gamma * Real.sin θs) (r : ℝ) :
    ‖logisticKer ((m : ℂ) - n45_gamma * I) (r * cexp (-((θs : ℂ) * I)))‖ ≤
      n76_cK * Real.exp (-(η₀ * |r|)) := by
  have hk := n76_ker_le h0 h1 r
  have hc : 0 ≤ Real.cos θs := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  rw [logisticKer, div_eq_mul_inv, norm_mul, Complex.norm_exp, n63_e_re_mu]
  calc Real.exp (r * (m * Real.cos θs - n45_gamma * Real.sin θs)) *
        ‖(1 + cexp ((r : ℂ) * cexp (-((θs : ℂ) * I))))⁻¹‖ ≤
      Real.exp (r * (m * Real.cos θs - n45_gamma * Real.sin θs)) *
        (n76_cK * Real.exp (-max (r * Real.cos θs) 0)) := by gcongr
    _ = n76_cK * Real.exp (r * (m * Real.cos θs - n45_gamma * Real.sin θs) +
        -max (r * Real.cos θs) 0) := by rw [Real.exp_add]; ring
    _ ≤ n76_cK * Real.exp (-(η₀ * |r|)) := by
      have := n76_cK_pos
      gcongr
      rcases le_or_gt 0 r with hr | hr
      · rw [max_eq_left (mul_nonneg hr hc), abs_of_nonneg hr]
        nlinarith
      · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hr.le hc), abs_of_neg hr]
        nlinarith

/-- The exponent identity `πi/(24x) + mw/x + G(w)/t = (m − iγ)s + (G + π²/12 + log 2·w)/t`,
`w = xs`. -/
lemma n76_alg {x : ℂ} (hx0 : x ≠ 0) (m : ℝ) (s G : ℂ) :
    cexp (π * I / (24 * x)) * (cexp (m * (x * s) / x) * cexp (G / (-2 * π * I * x))) =
      cexp (((m : ℂ) - n45_gamma * I) * s) *
        cexp ((G + (π : ℂ) ^ 2 / 12 + Real.log 2 * (x * s)) / (-2 * π * I * x)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold n45_gamma
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

set_option maxHeartbeats 1000000 in
/-- **The pointwise bound** `|D_m(r) − L_m(r)| ≤ K|x|·e^{−η|r|/4}`. -/
theorem n76_D_bound {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → 0 ≤ arg x → arg x ≤ π / 3 →
      ∀ θ : ℝ, 0 < θ → θ ≤ π / 4 → θ + arg x ≤ 17 * π / 36 → ∀ m : ℝ,
      η₀ ≤ m * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x) →
      η₀ ≤ (1 - m) * Real.cos (θ + arg x) + n45_gamma * Real.sin (θ + arg x) → ∀ r : ℝ,
      ‖n76_D x θ m r - logisticKer ((m : ℂ) - n45_gamma * I)
          (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I)))‖ ≤
        K * ‖x‖ * Real.exp (-(n76_eta η₀ / 4 * |r|)) := by
  have hpi := Real.pi_pos
  obtain ⟨CB, hCB, hloc⟩ := n76_local
  set η := n76_eta η₀ with hηdef
  have hη : 0 < η := n76_eta_pos hη₀
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (by linarith)
  set s₀ := min (1 / 2 : ℝ) (π * η / 6) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (by norm_num) (by positivity)
  set K₁ := n76_cK * (CB + 144 / (π * η ^ 2)) with hK₁
  set K₂ := (n76_C359 + 1) * n76_cK * (4 / (3 * η * s₀)) with hK₂
  have hcK := n76_cK_pos
  have hC := n76_C359_pos
  refine ⟨K₁ + K₂, by positivity, ?_⟩
  intro x hx0 hx4 harg0 harg θ hθ0 hθ hs m hL hR r
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hθs0 : 0 < θ + arg x := by linarith
  have hLb := n76_L_bound hθs0 hs hL hR r
  have hLb' : ‖logisticKer ((m : ℂ) - n45_gamma * I) (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I)))‖ ≤
      n76_cK * Real.exp (-(η * |r|)) :=
    hLb.trans (by gcongr)
  set L := logisticKer ((m : ℂ) - n45_gamma * I) (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I)))
  have hK0 : 0 ≤ K₁ := by positivity
  have hK20 : 0 ≤ K₂ := by positivity
  rcases le_or_gt (‖x‖ * |r|) s₀ with hloc' | hfar
  · ------------------------------------------------------------ near `w = 0`
    set e := cexp (-((θ : ℂ) * I))
    set es := cexp (-(((θ + arg x : ℝ) : ℂ) * I))
    set w : ℂ := ((‖x‖ * r : ℝ) : ℂ) * e with hw
    have hnw : ‖w‖ = ‖x‖ * |r| := by
      rw [hw, norm_mul, n29_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hn]
    have hw2 : ‖w‖ ≤ 1 / 2 := by rw [hnw]; exact hloc'.trans (min_le_left _ _)
    have hws : w = x * (r * es) := by
      rw [hw, show es = ((‖x‖ : ℝ) : ℂ) * e / x from (n76_dir_x hx0 θ).symm]
      field_simp; push_cast; ring
    have hl := hloc x hx0 hx4 harg0 harg m w hw2
    set A := cexp (m * w / x) * cexp (n63_e_G w / (-2 * π * I * x))
    set T := n63_e_G w + (π : ℂ) ^ 2 / 12 + Real.log 2 * w
    have hT := n63_e_taylor hw2
    have halg : cexp (π * I / (24 * x)) * A =
        cexp (((m : ℂ) - n45_gamma * I) * (r * es)) * cexp (T / (-2 * π * I * x)) := by
      simp only [A, T]
      rw [hws]
      exact n76_alg hx0 m _ _
    set k := (1 + cexp (r * es))⁻¹
    have hDL : n76_D x θ m r - L =
        cexp (π * I / (24 * x)) * (2 * π * z9_b x * n76_dF x m w - A) * k +
          L * (cexp (T / (-2 * π * I * x)) - 1) := by
      have hL' : L = cexp (((m : ℂ) - n45_gamma * I) * (r * es)) * k := by
        show logisticKer _ ((r : ℂ) * es) = _
        rw [logisticKer, div_eq_mul_inv]
      have e1 : n76_D x θ m r = cexp (π * I / (24 * x)) * (2 * π * z9_b x * n76_dF x m w) * k := by
        simp only [n76_D, k, w, es, e]; ring
      rw [e1, hL']
      linear_combination k * halg
    -- `|T/t| ≤ (3/(2π))|x|r²` and `≤ (η/4)|r|`
    have hnt : ‖(-2 * π * I * x)‖ = 2 * π * ‖x‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]; ring
    have hTt : ‖T / (-2 * π * I * x)‖ ≤ 3 / (2 * π) * ‖x‖ * r ^ 2 := by
      rw [norm_div, hnt, div_le_iff₀ (by positivity)]
      have : ‖w‖ ^ 2 = ‖x‖ ^ 2 * r ^ 2 := by rw [hnw, mul_pow, sq_abs]
      calc ‖T‖ ≤ 3 * ‖w‖ ^ 2 := hT
        _ = 3 / (2 * π) * ‖x‖ * r ^ 2 * (2 * π * ‖x‖) := by rw [this]; field_simp
    have hTt2 : 3 / (2 * π) * ‖x‖ * r ^ 2 ≤ η / 4 * |r| := by
      have h1 : ‖x‖ * |r| ≤ π * η / 6 := hloc'.trans (min_le_right _ _)
      have e : 3 / (2 * π) * ‖x‖ * r ^ 2 = 3 / (2 * π) * (‖x‖ * |r|) * |r| := by
        rw [← sq_abs r]; ring
      rw [e]
      have : 3 / (2 * π) * (‖x‖ * |r|) ≤ η / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg r)
    have hez : ‖cexp (T / (-2 * π * I * x))‖ ≤ Real.exp (η / 4 * |r|) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (((Complex.re_le_norm _).trans hTt).trans hTt2)
    have hez1 : ‖cexp (T / (-2 * π * I * x)) - 1‖ ≤
        3 * Real.exp (η / 4 * |r|) * (3 / (2 * π) * ‖x‖ * r ^ 2) := by
      refine (n49_norm_exp_sub_one (hTt.trans hTt2)).trans ?_
      have h1 : Real.exp (η / 4 * |r|) + 2 ≤ 3 * Real.exp (η / 4 * |r|) := by
        have := Real.one_le_exp (by positivity : 0 ≤ η / 4 * |r|); linarith
      exact mul_le_mul h1 hTt (norm_nonneg _) (by positivity)
    have hAk : ‖cexp (π * I / (24 * x))‖ * ‖A‖ * ‖k‖ = ‖L‖ * ‖cexp (T / (-2 * π * I * x))‖ := by
      have hL' : L = cexp (((m : ℂ) - n45_gamma * I) * (r * es)) * k := by
        show logisticKer _ ((r : ℂ) * es) = _
        rw [logisticKer, div_eq_mul_inv]
      rw [← norm_mul, halg, hL', norm_mul, norm_mul]; ring
    set u := Real.exp (-(η / 4 * |r|)) with hu
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg r; nlinarith)
    have hE : Real.exp (η / 4 * |r|) = u⁻¹ := by rw [hu, Real.exp_neg, inv_inv]
    have hL4 : ‖L‖ ≤ n76_cK * u ^ 4 := by
      refine hLb'.trans (le_of_eq ?_)
      rw [hu, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hr2 : r ^ 2 ≤ 32 / η ^ 2 * u⁻¹ := by rw [← hE]; exact n63_e_sq_le_exp hη r
    rw [hDL]
    have hez' : ‖cexp (T / (-2 * π * I * x))‖ ≤ u⁻¹ := hE ▸ hez
    calc ‖cexp (π * I / (24 * x)) * (2 * π * z9_b x * n76_dF x m w - A) * k +
          L * (cexp (T / (-2 * π * I * x)) - 1)‖ ≤
        ‖cexp (π * I / (24 * x))‖ * (CB * ‖x‖ * ‖A‖) * ‖k‖ +
          ‖L‖ * (3 * u⁻¹ * (3 / (2 * π) * ‖x‖ * r ^ 2)) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul]; gcongr
          · rw [norm_mul, ← hE]; gcongr
      _ = CB * ‖x‖ * (‖L‖ * ‖cexp (T / (-2 * π * I * x))‖) +
          ‖L‖ * (3 * u⁻¹ * (3 / (2 * π) * ‖x‖ * r ^ 2)) := by rw [← hAk]; ring
      _ ≤ CB * ‖x‖ * (n76_cK * u ^ 4 * u⁻¹) +
          n76_cK * u ^ 4 * (3 * u⁻¹ * (3 / (2 * π) * ‖x‖ * (32 / η ^ 2 * u⁻¹))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hL4 hez' (norm_nonneg _)
            (by positivity)) (by positivity)) (mul_le_mul hL4 (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr2 (by positivity)) (by positivity)) (by positivity)
            (by positivity))
      _ = n76_cK * ‖x‖ * (CB * u ^ 3 + 144 / (π * η ^ 2) * u ^ 2) := by
          have e1 : u ^ 4 * u⁻¹ = u ^ 3 := by
            rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu0.ne', mul_one]
          have e2 : u ^ 4 * u⁻¹ * u⁻¹ = u ^ 2 := by
            rw [e1, pow_succ, mul_assoc, mul_inv_cancel₀ hu0.ne', mul_one]
          linear_combination (CB * ‖x‖ * n76_cK) * e1 +
            (n76_cK * 9 / (2 * π) * ‖x‖ * 32 / η ^ 2) * e2
      _ ≤ n76_cK * ‖x‖ * ((CB + 144 / (π * η ^ 2)) * u) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 : u ^ 2 ≤ u := by nlinarith
          have h3 : u ^ 3 ≤ u := by
            have := mul_le_mul_of_nonneg_left h2 hu0.le
            nlinarith
          have hc0 : 0 ≤ 144 / (π * η ^ 2) := by positivity
          have := mul_le_mul_of_nonneg_left h3 hCB.le
          have := mul_le_mul_of_nonneg_left h2 hc0
          linarith
      _ = K₁ * ‖x‖ * u := by rw [hK₁]; ring
      _ ≤ (K₁ + K₂) * ‖x‖ * u := by gcongr; linarith
  · ------------------------------------------------------------ far from `w = 0`
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hfar; linarith
    have hD := n76_global hη₀ hx0 hx4 harg0 harg hθ0 hθ hs hL hR hr0
    have hDL : ‖n76_D x θ m r - L‖ ≤ (n76_C359 + 1) * n76_cK * Real.exp (-(η * |r|)) := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖n76_D x θ m r‖ ≤ n76_C359 * n76_cK * Real.exp (-(η * |r|)) := hD
      nlinarith
    refine hDL.trans ?_
    have hr' : s₀ / ‖x‖ < |r| := by rw [div_lt_iff₀ hn]; linarith
    have hexp : Real.exp (-(η * |r|)) ≤
        4 * ‖x‖ / (3 * η * s₀) * Real.exp (-(η / 4 * |r|)) := by
      have h1 : Real.exp (-(η * |r|)) = Real.exp (-(3 / 4 * η * |r|)) *
          Real.exp (-(η / 4 * |r|)) := by rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(3 / 4 * η * |r|)) ≤ 4 * ‖x‖ / (3 * η * s₀) := by
        have h3 := Real.add_one_le_exp (3 / 4 * η * |r|)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        have : 3 * η * s₀ / (4 * ‖x‖) ≤ 3 / 4 * η * |r| := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ hn).1 hr'
          nlinarith
        linarith
      rw [h1]; gcongr
    calc (n76_C359 + 1) * n76_cK * Real.exp (-(η * |r|)) ≤
        (n76_C359 + 1) * n76_cK * (4 * ‖x‖ / (3 * η * s₀) * Real.exp (-(η / 4 * |r|))) := by
          gcongr
      _ = K₂ * ‖x‖ * Real.exp (-(η / 4 * |r|)) := by rw [hK₂]; ring
      _ ≤ (K₁ + K₂) * ‖x‖ * Real.exp (-(η / 4 * |r|)) := by gcongr; linarith

end MockTheta.N76
