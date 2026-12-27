module

public import MockTheta.N77S13D
public import MockTheta.N75C1P255
public import MockTheta.N74BT167
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3a) below `25°`: the contours

Notation of `MockTheta.N77S13A`–`MockTheta.N77S13D`: `t = −2πix`, `ε = arg x`, `ρ = |t| = 2π|x|`,
`E₀(v) = Φ_b(v)e^{−v²/(4t)}e^{cv}`, `ξ² = e^{(v + iπ)/x}`, `w₊ = 2πi/3`.
For `0 < ε ≤ 45°` the pieces of `MockTheta.N77S13B` that need `ε ≥ 20°`/`25°` are replaced:

* `n77_s14_deform`: for `0 < ε ≤ min(ε_max, 45°)`, **`e^{A − iπ/2 − π²/t}N_c =
  (2πb)⁻¹K(T₁ + T₂ʰ + T₃)`** with `T₂ʰ = −∫_{−∞}^0 E₀ξ²/(1 + ξ²)(s − iπ) ds`: the left ray
  `Im w = π` of `n77_s12_N_rep` is kept (no Cauchy step in the `w`-plane), `w = v + 2πi`, and
  `∫_{Im v = −π} E₀ = T₁` by Cauchy's theorem on `Re v ≤ 0`, `−π ≤ Im v ≤ 2π/3`;
  `|1 + ξ²| ≥ ½` on `Im v = −π` (`n77_s14_xi_h`, uses `ε ≤ 45°`);
* `n77_s14_ImF_ge`: `Im V₊(w₊ + u(1 + i)) − Im V(w₊) ≥ 0.075·max(0, u − 1)`
  (`(Im F)″ = (1 − |ζ|²)/|1 + ζ|² ≥ 0.15` for `u ≥ ½`), hence (`n77_s14_P389_1a_small`)
  `E_ε(V₊(w)) − E_ε(V(w₊)) ≤ −max(0, s − 2)/30` on `Γ₊` for `0 ≤ ε ≤ 45°`;
* `n77_s14_J2` (`Γ₊`), `n77_s14_J4` (`Im v = −π`): the corresponding integral bounds, with
  `E_ε(V(−y − iπ)) ≤ sin ε(π² − y²)/4 + (π/2)y cos ε` (`n77_s14_EV_h`, `Li₂(e^{−y}) ≥ 0`) and
  `|ξ²| = e^{−2πy cos ε/ρ}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

/-! ### `|1 + ξ²|` on `Im v = −π` -/

/-- On `0 < arg x ≤ 45°`: `x.im ≤ x.re`. -/
lemma n77_s14_im_le_re (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h45 : arg x ≤ π / 4) :
    0 ≤ x.im ∧ x.im ≤ x.re := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  have hs0 : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsin45 : Real.sin (arg x) ≤ √2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h45
  have hcos45 : √2 / 2 ≤ Real.cos (arg x) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h45
  rw [← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (hsin45.trans hcos45) hn.le⟩

/-- `|1 + ξ²(s − iπ)| ≥ ½` for `s ≤ 0`, `0 ≤ arg x ≤ 45°`. -/
lemma n77_s14_xi_h (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h45 : arg x ≤ π / 4) {s : ℝ} (hs : s ≤ 0) :
    1 / 2 ≤ ‖1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hi0, hir⟩ := n77_s14_im_le_re hx0 h0 h45
  have hN : 0 < normSq x := normSq_pos.2 hx0
  set z := (s : ℂ) / x with hz
  have e : n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) = cexp z := by
    rw [n77_s12_xi]; congr 1; rw [hz]; push_cast; ring
  rw [e]
  have hzre : z.re = s * x.re / normSq x := by rw [hz, div_re]; simp
  have hzim : z.im = -(s * x.im) / normSq x := by rw [hz, div_im]; simp; ring
  have hle : z.re ≤ -z.im := by
    rw [hzre, hzim, neg_div, neg_neg, div_le_div_iff_of_pos_right hN]; nlinarith
  have hE := Real.exp_pos z.re
  rcases le_total z.im (π / 2) with h | h
  · have hzi0 : 0 ≤ z.im := by rw [hzim]; apply div_nonneg _ hN.le; nlinarith
    have hc : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
    have hsq : 1 ≤ ‖1 + cexp z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, add_im, one_re, one_im, zero_add, Complex.exp_re, Complex.exp_im]
      have : 0 ≤ Real.exp z.re * Real.cos z.im := mul_nonneg hE.le hc
      nlinarith [sq_nonneg (Real.exp z.re * Real.sin z.im),
        sq_nonneg (Real.exp z.re * Real.cos z.im)]
    have : 1 ≤ ‖1 + cexp z‖ := by nlinarith [norm_nonneg (1 + cexp z)]
    linarith
  · have h1 := norm_sub_norm_le (1 : ℂ) (-cexp z)
    rw [sub_neg_eq_add, norm_neg, norm_one, Complex.norm_exp] at h1
    have h2 : Real.exp z.re ≤ Real.exp (-(π / 2)) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(π / 2)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [n77_s11_exp_pi_half]
    linarith

/-! ### The deformation for small `ε` -/

/-- `T₂ʰ = −∫_{−∞}^0 E₀ξ²/(1 + ξ²)(s − iπ) ds`. -/
def n77_s14_T2h (x : ℂ) (c : ℝ) : ℂ :=
  -∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
    (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) / (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))

set_option maxHeartbeats 400000 in
-- two half-strip Cauchy theorems and the final rewriting
/-- **The deformation for `0 < ε ≤ 45°`**: for `0 < arg x ≤ ε_max < 90°`, `arg x ≤ π/4`,
`0 < |x| ≤ min(¼, ½cos ε_max)` and every real `c`,
`e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹K(T₁ + T₂ʰ + T₃)`, and the integrand of `T₂ʰ` is integrable. -/
theorem n77_s14_deform {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (h45 : arg x ≤ π / 4) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2))
    (c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
      (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))) (Iic 0) ∧
    cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
        π ^ 2 / z7_t x) * n74_d_N x c =
      (2 * π * z9_b x)⁻¹ * n77_s12_K x c *
        (n77_s12_T1 x c + n77_s14_T2h x c + n77_s12_T3 x c) := by
  have hpi := Real.pi_pos
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
  obtain ⟨CP, hCP0, hCP⟩ := n77_s12_P_strip hεm hx0 h0 h1 hx
  set k := (-2 * π * I * x)⁻¹
  have hk1 := n77_s12_inv_t_re_pos hxi
  -- integrability of `G₂` on `Im w = π`
  obtain ⟨-, hIπ, -⟩ := halfStrip_cauchy (f := n77_s12_G2 x c) (a := 0) (b := π)
    (M := CP * Real.exp (k.re * π ^ 2 / 4) * Real.exp (π * ‖k‖ * π))
    (α := k.re / 4) (β := |k.im| * π / 2 + |c| + π * ‖k‖) hpi.le (by positivity)
    (fun z hre h0' h1' ↦ by
      have hD := n77_s11_fadD_ne hxi hxr hre h1'
      unfold n77_s12_G2
      have := n77_s12_P_diff hxi hD
      fun_prop)
    (fun z hre h0' h1' ↦ by
      have hY : |z.im| ≤ π := abs_le.2 ⟨by linarith, h1'⟩
      have hP := hCP z hre (by linarith) h1'
      have hg := n77_s12_gauss_le hxi hY
      have he := n77_s12_norm_exp_mul_le c z
      have hp := n77_s12_norm_exp_pi_le x hY
      unfold n77_s12_G2
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖n74_f_P x z‖ * ‖cexp (-(z ^ 2 / (4 * (-2 * π * I * x))))‖ * ‖cexp (c * z)‖ *
            ‖cexp (π * I * z / (-2 * π * I * x))‖
          ≤ CP * (Real.exp (k.re * π ^ 2 / 4) * Real.exp (-(k.re / 4) * z.re ^ 2 +
              (|k.im| * π / 2) * |z.re|)) * Real.exp (|c| * |z.re|) *
            (Real.exp (π * ‖k‖ * π) * Real.exp (π * ‖k‖ * |z.re|)) := by gcongr
        _ = _ := by
            have e : Real.exp (-(k.re / 4) * z.re ^ 2 + (|k.im| * π / 2) * |z.re|) *
                Real.exp (|c| * |z.re|) * Real.exp (π * ‖k‖ * |z.re|) =
                Real.exp (-(k.re / 4) * z.re ^ 2 + (|k.im| * π / 2 + |c| + π * ‖k‖) * |z.re|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [← e]; ring)
  -- Cauchy for `E₀` on `Re v ≤ 0`, `−π ≤ Im v ≤ 2π/3`
  have hdiff : ∀ z : ℂ, z.re ≤ 0 → z.im ≤ π → DifferentiableAt ℂ (n77_s12_E0 x c) z :=
    fun z hre him ↦ by
      have hD := n77_s11_fadD_ne hxi hxr hre him
      unfold n77_s12_E0
      have := n77_s12_P_diff hxi hD
      fun_prop
  obtain ⟨hIa, -, hC⟩ := halfStrip_cauchy (f := n77_s12_E0 x c) (a := -π)
    (b := 2 * π / 3) (M := CP * Real.exp (k.re * (2 * π) ^ 2 / 4))
    (α := k.re / 4) (β := |k.im| * (2 * π) / 2 + |c|) (by linarith) (by positivity)
    (fun z hre h0' h1' ↦ hdiff z hre (by linarith))
    (fun z hre h0' h1' ↦ by
      have hY : |z.im| ≤ 2 * π := abs_le.2 ⟨by linarith, by linarith⟩
      have hP := hCP z hre (by linarith) (by linarith)
      have hg := n77_s12_gauss_le hxi hY
      have he := n77_s12_norm_exp_mul_le c z
      unfold n77_s12_E0
      rw [norm_mul, norm_mul]
      calc ‖n74_f_P x z‖ * ‖cexp (-(z ^ 2 / (4 * (-2 * π * I * x))))‖ * ‖cexp (c * z)‖
          ≤ CP * (Real.exp (k.re * (2 * π) ^ 2 / 4) * Real.exp (-(k.re / 4) * z.re ^ 2 +
              (|k.im| * (2 * π) / 2) * |z.re|)) * Real.exp (|c| * |z.re|) := by gcongr
        _ = _ := by
            have e : Real.exp (-(k.re / 4) * z.re ^ 2 + (|k.im| * (2 * π) / 2) * |z.re|) *
                Real.exp (|c| * |z.re|) =
                Real.exp (-(k.re / 4) * z.re ^ 2 + (|k.im| * (2 * π) / 2 + |c|) * |z.re|) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← e]; ring)
  -- pointwise: `G₂(s + iπ) = K·E₀χ(s − iπ)`
  set ξb := fun s : ℝ ↦ n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)
  set Eb := fun s : ℝ ↦ n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I)
  have hne : ∀ s : ℝ, s ≤ 0 → 1 + ξb s ≠ 0 := fun s hs e ↦ by
    have h := n77_s14_xi_h hx0 h0.le h45 hs
    simp only [ξb] at e; rw [e, norm_zero] at h; linarith
  have hpt : ∀ s : ℝ, s ≤ 0 → n77_s12_G2 x c (s + (π : ℝ) * I) =
      n77_s12_K x c * (Eb s / (1 + ξb s)) := fun s hs ↦ by
    have hD : fadD x ((s + ((-π : ℝ) : ℂ) * I) + 2 * π * I) ≠ 0 :=
      n77_s11_fadD_ne hxi hxr (by simpa using hs) (by simp; linarith)
    rw [← n77_s12_G2_shift hxi c hD (hne s hs)]
    congr 1; push_cast; ring
  have hneg : ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I - ρ) =
      ∫ s in Iic (0 : ℝ), n77_s12_G2 x c (s + (π : ℝ) * I) := by
    have := integral_comp_neg_Ioi (E := ℂ) (0 : ℝ)
      (fun s : ℝ ↦ n77_s12_G2 x c (s + (π : ℝ) * I))
    rw [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    congr 1; push_cast; ring
  have hK : n77_s12_K x c ≠ 0 := Complex.exp_ne_zero _
  have hLi : IntegrableOn (fun s : ℝ ↦ Eb s / (1 + ξb s)) (Iic 0) := by
    have h2 : IntegrableOn (fun s : ℝ ↦ (n77_s12_K x c)⁻¹ *
        n77_s12_G2 x c (s + (π : ℝ) * I)) (Iic 0) := hIπ.const_mul _
    refine h2.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    simp only
    rw [hpt s hs, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  have hpb : ∀ s : ℝ, s ≤ 0 → Eb s / (1 + ξb s) = Eb s - Eb s * (ξb s / (1 + ξb s)) :=
    fun s hs ↦ by have := hne s hs; field_simp; ring
  have hIx : IntegrableOn (fun s : ℝ ↦ Eb s * (ξb s / (1 + ξb s))) (Iic 0) := by
    have := hIa.sub hLi
    refine this.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    simp only [Pi.sub_apply]
    rw [hpb s hs]; ring
  refine ⟨hIx, ?_⟩
  have hbt : ∫ s in Iic (0 : ℝ), Eb s / (1 + ξb s) =
      (∫ s in Iic (0 : ℝ), Eb s) - ∫ s in Iic (0 : ℝ), Eb s * (ξb s / (1 + ξb s)) := by
    rw [← integral_sub hIa hIx]
    exact setIntegral_congr_fun measurableSet_Iic hpb
  have hleft : ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I - ρ) =
      n77_s12_K x c * ∫ s in Iic (0 : ℝ), Eb s / (1 + ξb s) := by
    rw [hneg, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic hpt
  have hT1 : n77_s12_T1 x c = ∫ s in Iic (0 : ℝ), Eb s := by
    rw [n77_s12_T1, hC]; simp only [Eb]; ring
  have hR := n77_s12_right_eq hx0 h0 (by linarith) c
  rw [n77_s12_N_rep hxi hxr c]
  have eR : ∫ ρ in Ioi (0 : ℝ), n74_f_P x (π * I + ρ * n77_s12_e4) *
      cexp (-((π * I + ρ * n77_s12_e4) ^ 2 / (4 * (-2 * π * I * x)))) *
      cexp (c * (π * I + ρ * n77_s12_e4)) *
      cexp (π * I * (π * I + ρ * n77_s12_e4) / (-2 * π * I * x)) =
      ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I + ρ * n77_s12_e4) := rfl
  have eL : ∫ ρ in Ioi (0 : ℝ), n74_f_P x (π * I - ρ) *
      cexp (-((π * I - ρ) ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * (π * I - ρ)) *
      cexp (π * I * (π * I - ρ) / (-2 * π * I * x)) =
      ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I - ρ) := rfl
  rw [eR, eL, hR, hleft, hbt, hT1, n77_s14_T2h, n77_s12_T3]
  ring

/-! ### `Γ₊` for small `ε`: `Im V₊` grows linearly -/

/-- `(Im F)″ ≥ 0.15` for `u ≥ ½`. -/
lemma n77_s14_F2_im_ge {u : ℝ} (hu : 1 / 2 ≤ u) : 0.15 ≤ (n77_s11_F2 u).im := by
  have hu0 : 0 ≤ u := by linarith
  set ζ := cexp (-n77_s11_W u) with hζ
  have hn : ‖ζ‖ = Real.exp (-u) := by rw [hζ, n77_s11_zeta_norm]
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = Real.exp (-u) ^ 2 := by
    rw [← hn, Complex.sq_norm, normSq_apply]; ring
  have he : Real.exp (-u) ^ 2 ≤ 0.36788 := by
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.2 (by push_cast; linarith)).trans n77_s11_exp_neg_one
  have hne : 1 + ζ ≠ 0 := slitPlane_ne_zero (n77_s11_slit hu0)
  have hN := normSq_pos.2 hne
  have hre1 : ζ.re ≤ 1 := by nlinarith [sq_nonneg ζ.im, sq_nonneg (ζ.re - 1)]
  rw [n77_s11_F2, ← hζ, mul_div_assoc, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re]
  simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
  rw [← add_div, le_div_iff₀ hN, normSq_apply]
  simp only [add_re, add_im, one_re, one_im]
  nlinarith [sq_nonneg ζ.im]

/-- `Im F′(u) ≥ 0.15(u − ½)` for `u ≥ ½`. -/
lemma n77_s14_F1_im_ge {u : ℝ} (hu : 1 / 2 ≤ u) : 0.15 * (u - 1 / 2) ≤ (n77_s11_F1 u).im := by
  have hgd : MonotoneOn (fun v : ℝ ↦ (n77_s11_F1 v).im) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy ↦ (n77_s11_hasDerivAt_gd hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (n77_s11_hasDerivAt_gd (interior_subset hy)).differentiableAt
        |>.differentiableWithinAt) fun y hy ↦ ?_
    rw [(n77_s11_hasDerivAt_gd (interior_subset hy)).deriv]
    exact n77_s11_gdd_nonneg (interior_subset hy)
  have h12 : 0 ≤ (n77_s11_F1 ((1 / 2 : ℝ) : ℂ)).im := by
    have := hgd (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only at this
    rwa [ofReal_zero, n77_s11_F1_zero, zero_im] at this
  have hd : ∀ y : ℝ, 1 / 2 ≤ y → HasDerivAt (fun v : ℝ ↦ (n77_s11_F1 v).im - 0.15 * v)
      ((n77_s11_F2 y).im - 0.15 * 1) y := fun y hy ↦
    (n77_s11_hasDerivAt_gd (by linarith)).sub ((hasDerivAt_id y).const_mul 0.15)
  have hm : MonotoneOn (fun v : ℝ ↦ (n77_s11_F1 v).im - 0.15 * v) (Ici (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [(hd y (interior_subset hy)).deriv]
    have := n77_s14_F2_im_ge (interior_subset hy : (1 / 2 : ℝ) ≤ y)
    linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp only at this
  linarith

/-- **`Im V₊(w₊ + u(1 + i)) − Im V(w₊) ≥ 0.075·max(0, u − 1)`** for `u ≥ 0`. -/
theorem n77_s14_ImF_ge {u : ℝ} (hu : 0 ≤ u) :
    (n74_f_V n74_f_ws).im + 0.075 * max 0 (u - 1) ≤ (n77_s11_F u).im := by
  have him := n77_s11_right_im hu
  rcases le_total u 1 with h | h
  · rw [max_eq_left (by linarith)]; linarith
  rw [max_eq_right (by linarith)]
  have hd : ∀ y : ℝ, 1 / 2 ≤ y → HasDerivAt (fun v : ℝ ↦ (n77_s11_F v).im - 0.075 * (v - 1 / 2) ^ 2)
      ((n77_s11_F1 y).im - 0.15 * (y - 1 / 2)) y := fun y hy ↦ by
    have h2 : HasDerivAt (fun v : ℝ ↦ 0.075 * (v - 1 / 2) ^ 2) (0.15 * (y - 1 / 2)) y := by
      have := (((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).pow 2).const_mul (0.075 : ℝ)
      exact this.congr_deriv (by norm_num; ring)
    exact (n77_s11_hasDerivAt_g (by linarith)).sub h2
  have hm : MonotoneOn (fun v : ℝ ↦ (n77_s11_F v).im - 0.075 * (v - 1 / 2) ^ 2) (Ici (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [(hd y (interior_subset hy)).deriv]
    have := n77_s14_F1_im_ge (interior_subset hy : (1 / 2 : ℝ) ≤ y)
    linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith : (1 / 2 : ℝ) ≤ u)) (by linarith)
  simp only at this
  have h12 := n77_s11_right_im (u := 1 / 2) (by norm_num)
  nlinarith [sq_nonneg (u - 1)]

/-- **The descent on `Γ₊` for `0 ≤ ε ≤ 45°`**: `E_ε(V₊(w)) − E_ε(V(w₊)) ≤ −max(0, s − 2)/30`
for `w = w₊ + se^{iπ/4}`, `s ≥ 0`. -/
theorem n77_s14_P389_1a_small {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 4) {s : ℝ} (hs : 0 ≤ s)
    {w : ℂ} (hw : w = n74_f_ws + s * cexp ((π / 4 : ℝ) * I)) :
    n77_s11_E ε (n74_f_Vp w) - n77_s11_E ε (n74_f_V n74_f_ws) ≤ -(max 0 (s - 2) / 30) := by
  have hpi := Real.pi_gt_d6
  set u := s * (√2 / 2) with hu
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hq1, hq2⟩ := n77_s13_sqrt2
  have hu0 : 0 ≤ u := by positivity
  have hsu : s = √2 * u := by rw [hu]; nlinarith
  have hwW : w = n77_s11_W u := by
    rw [hw, n77_s11_exp_pi_four, n77_s11_W, hu, show n74_f_ws = n77_s10_wp from rfl]
    push_cast; ring
  have hF : n74_f_Vp w = n77_s11_F u := by rw [n77_s11_Vp_eq, hwW]; rfl
  rw [hF]
  obtain ⟨hs0, -, -, hc⟩ := n77_s13_trig45 h0 h1
  have him := n77_s14_ImF_ge hu0
  obtain ⟨hR1, hR2⟩ := n77_s11_right_re hu0
  have hD : (n77_s11_F u).re - (n74_f_V n74_f_ws).re ≤ 0 := by
    rcases le_total u (π / 3) with h | h
    · have := hR1 h
      have : 0 ≤ π / 6 * u ^ 2 - u ^ 3 / 6 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        nlinarith [sq_nonneg u]
      linarith
    · have := hR2 h; linarith
  have e : n77_s11_E ε (n77_s11_F u) - n77_s11_E ε (n74_f_V n74_f_ws) =
      Real.sin ε * ((n77_s11_F u).re - (n74_f_V n74_f_ws).re) -
        Real.cos ε * ((n77_s11_F u).im - (n74_f_V n74_f_ws).im) := by
    simp only [n77_s11_E]; ring
  rw [e]
  have hm0 : 0 ≤ max 0 (u - 1) := le_max_left _ _
  have h3 : max 0 (s - 2) / 30 ≤ 0.0472 * max 0 (u - 1) := by
    rw [div_le_iff₀ (by norm_num)]
    refine max_le (by positivity) ?_
    have : s - 2 ≤ √2 * (u - 1) := by rw [hsu]; nlinarith
    have : √2 * (u - 1) ≤ 1.4143 * max 0 (u - 1) := by
      rcases le_total u 1 with h | h
      · rw [max_eq_left (by linarith)]; nlinarith
      · rw [max_eq_right (by linarith)]; nlinarith
    linarith
  have h4 : 0.0472 * max 0 (u - 1) ≤
      Real.cos ε * ((n77_s11_F u).im - (n74_f_V n74_f_ws).im) := by
    have := mul_le_mul_of_nonneg_left (show 0.075 * max 0 (u - 1) ≤
      (n77_s11_F u).im - (n74_f_V n74_f_ws).im by linarith) (by linarith : 0 ≤ Real.cos ε)
    nlinarith
  have := mul_nonpos_of_nonneg_of_nonpos hs0 hD
  linarith

/-- **`Γ₊` for small `ε`**: with `|Φ_b(w₊ + se₄)| ≤ Ce^{Cs}|exp(V₊-type/t)|` and `Cρ ≤ 1/60`,
`‖∫₀^∞ E₀(w₊ + se₄) ds‖ ≤ Ce^{2C}e^{E_ε(V(w₊))/ρ}(2 + 60ρ)`. -/
lemma n77_s14_J2 (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h45 : arg x ≤ π / 4) {c : ℝ}
    (hc : c ≤ 0) {C : ℝ} (hC : 0 ≤ C) (hρC : C * (2 * π * ‖x‖) ≤ 1 / 60)
    (hP : ∀ s : ℝ, 0 ≤ s → ‖n74_f_P x (n74_f_ws + s * n77_s12_e4)‖ ≤ C * Real.exp (C * s) *
      ‖cexp (((n74_f_ws + s * n77_s12_e4) ^ 2 / 2 + (π : ℂ) ^ 2 / 6 +
        Li2c (-cexp (-(n74_f_ws + s * n77_s12_e4)))) / (-2 * π * I * x))‖) :
    ‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ ≤
      C * Real.exp (2 * C) * Real.exp (n77_s11_E (arg x) (n74_f_V n74_f_ws) / (2 * π * ‖x‖)) *
        (2 + 2 * π * ‖x‖ / (1 / 60)) := by
  have hρ := n77_s13_rho_pos hx0
  refine n77_s13_int_Ioi hρ (by norm_num) (by norm_num) fun s hs ↦ ?_
  set w := n74_f_ws + s * n77_s12_e4
  have hre : w.re = s * (√2 / 2) := by
    simp only [w, n77_s12_e4_eq]; simp [n74_f_ws]
  have hreN : 0 ≤ w.re := by rw [hre]; positivity
  refine (n77_s13_E0_le_p hx0 c w (hP s hs.le)).trans ?_
  have h1a := n77_s14_P389_1a_small h0 h45 hs.le (w := w) rfl
  set H := n77_s11_E (arg x) (n74_f_V n74_f_ws)
  set ρ := 2 * π * ‖x‖
  set m := max 0 (s - 2)
  have hm0 : 0 ≤ m := le_max_left _ _
  have hcw : c * w.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hreN
  rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have hCs : C * s ≤ 2 * C + 1 / 60 * m / ρ := by
    rcases le_total s 2 with h | h
    · have : 0 ≤ 1 / 60 * m / ρ := by positivity
      nlinarith
    · have hm : m = s - 2 := max_eq_right (by linarith)
      have : C * (s - 2) ≤ 1 / 60 * m / ρ := by
        rw [le_div_iff₀ hρ, hm]; nlinarith
      linarith
  have hE : n77_s11_E (arg x) (n74_f_Vp w) / ρ ≤ (H - m / 30) / ρ :=
    div_le_div_of_nonneg_right (by linarith) hρ.le
  have e : (H - m / 30) / ρ + 1 / 60 * m / ρ = (H - 1 / 60 * m) / ρ := by
    field_simp; ring
  linarith

/-! ### `Im v = −π` -/

/-- `E_ε(V(−y − iπ)) ≤ sin ε·(π² − y²)/4 + cos ε·πy/2` for `y > 0`, `sin ε ≥ 0`. -/
lemma n77_s14_EV_h {ε y : ℝ} (hy : 0 < y) (hs : 0 ≤ Real.sin ε) :
    n77_s11_E ε (n74_f_V (((-y : ℝ) : ℂ) + ((-π : ℝ) : ℂ) * I)) ≤
      Real.sin ε * ((π ^ 2 - y ^ 2) / 4) + Real.cos ε * (π * y / 2) := by
  set v : ℂ := ((-y : ℝ) : ℂ) + ((-π : ℝ) : ℂ) * I with hv
  have hpiI : cexp (((-π : ℝ) : ℂ) * I) = -1 := by
    rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have he : -cexp v = ((Real.exp (-y) : ℝ) : ℂ) := by
    rw [hv, Complex.exp_add, hpiI, Complex.ofReal_exp]; ring
  have hey : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hL : Li2c (-cexp v) = ((Li2R (Real.exp (-y)) : ℝ) : ℂ) := by
    rw [he]
    exact MockTheta.N75.n75_c1_Li2c_ofReal (by rw [abs_of_pos (Real.exp_pos _)]; exact hey.le)
      hey.ne
  have hL0 := MockTheta.N74.n74_b_Li2R_nonneg (Real.exp_pos (-y)).le
  have hre : (n74_f_V v).re = (π ^ 2 - y ^ 2) / 4 - Li2R (Real.exp (-y)) := by
    rw [n74_f_V, hL, hv]; simp [pow_two]; ring
  have him : (n74_f_V v).im = -(π * y / 2) := by
    rw [n74_f_V, hL, hv]; simp [pow_two]; ring
  rw [n77_s11_E, hre, him]
  nlinarith

/-- **`Im v = −π`**: `‖∫_{−∞}^0 E₀ξ²/(1 + ξ²)(s − iπ) ds‖ ≤ 2K e^{H/ρ}(L + ρ/κ)`,
`K = e^{(10κ₀+1)π}`, given `sin ε(π² − y²)/4 − (3π/2)y cos ε + c(−y)ρ ≤ H − κ max(0, y − L)`. -/
lemma n77_s14_J4 {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ εm)
    (h45 : arg x ≤ π / 4) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (c : ℝ) {H κ L : ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L)
    (hexp : ∀ y : ℝ, 0 < y → (Real.sin (arg x) * ((π ^ 2 - y ^ 2) / 4) -
      3 * π / 2 * y * Real.cos (arg x)) + c * (-y) * (2 * π * ‖x‖) ≤ H - κ * max 0 (y - L)) :
    ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
      (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) / (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))‖ ≤
      2 * Real.exp ((10 * n77_p9_kap εm + 1) * π) * Real.exp (H / (2 * π * ‖x‖)) *
        (L + 2 * π * ‖x‖ / κ) := by
  have hρ := n77_s13_rho_pos hx0
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  set K := Real.exp ((10 * n77_p9_kap εm + 1) * π)
  refine n77_s13_int_Iic hρ hκ hL fun y hy ↦ ?_
  set v : ℂ := ((-y : ℝ) : ℂ) + ((-π : ℝ) : ℂ) * I with hv
  have hre : v.re = -y := by simp [v]
  have him : v.im = -π := by simp [v]
  have hP := n77_s13_P_strip hεm hx0 h0 h1 hx (v := v) (by rw [hre]; linarith)
    (by rw [him, abs_neg, abs_of_pos hpi]) (n77_s13_ne_one (Or.inl (by rw [hre]; linarith)))
  have hE0 := n77_s13_E0_le hx0 c v hP
  rw [hre] at hE0
  have hξ := n77_s14_xi_h hx0 h0.le h45 (s := -y) (by linarith)
  have hξn : ‖n77_s12_xi x v‖ = Real.exp (-(2 * π * y * Real.cos (arg x)) / (2 * π * ‖x‖)) := by
    rw [n77_s12_xi, Complex.norm_exp]
    congr 1
    have e : (v + π * I) / x = ((-y : ℝ) : ℂ) / x := by rw [hv]; push_cast; ring
    rw [e, div_re]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    rw [← Complex.norm_mul_cos_arg x, Complex.normSq_eq_norm_sq]
    field_simp
  have hs0 : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
  have hEV := n77_s14_EV_h (ε := arg x) hy hs0
  rw [norm_mul, norm_div]
  calc ‖n77_s12_E0 x c v‖ * (‖n77_s12_xi x v‖ / ‖1 + n77_s12_xi x v‖)
      ≤ (K * Real.exp (n77_s11_E (arg x) (n74_f_V v) / (2 * π * ‖x‖) + c * -y)) *
          (2 * ‖n77_s12_xi x v‖) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (n77_s12_xi x v)]
    _ = 2 * K * Real.exp ((n77_s11_E (arg x) (n74_f_V v) - 2 * π * y * Real.cos (arg x) +
          c * (-y) * (2 * π * ‖x‖)) / (2 * π * ‖x‖)) := by
        rw [hξn, show ∀ a b : ℝ, K * Real.exp a * (2 * Real.exp b) = 2 * K * Real.exp (a + b) by
          intro a b; rw [Real.exp_add]; ring]
        congr 2
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        have := hexp y hy
        linarith

end MockTheta.N77
