module

public import MockTheta.N77S15ML
public import MockTheta.N77S12Def2
public import MockTheta.N77S13B
import Mathlib.Tactic

/-!
# v281 Theorem 319 (1) for `N_c`: the main term `T₁`, uniformly in `|c| ≤ C₀ log(1/|t|)`

Notation of `MockTheta.N77S12Def2` and `MockTheta.N77S15ML`: `t = −2πix`, `ρ = |t|`,
`E₀(v) = Φ_b(v)e^{−v²/(4t)}e^{cv}`, `v_± = ±2πi/3`, `T₁ = ∫_{L″} E₀` (`n77_s12_T1`).

* `n77_s16_axis`: the imaginary-axis part of `T₁` in the parameter `s` of `v = v₋ − is`,
  `−4π/3 < s < π/3` (`n77_s16_f`, extended by `0`);
* `n77_s16_T1`: for `0 < arg x ≤ ε_max < 90°` and `|c| ≤ C₀ log(1/|t|)`:
  `T₁ = −i·e^{−cv₊}·2πκb·e^{V(v₋)/t} + O((1 + c²)|t|^{3/2}|e^{V(v₋)/t}|)`.

Proof: on the axis `QSeries.Analytic.laplace_line_unif` (amplitude `e^{−ics}`, unimodular on the
axis; descent `0.04 cos ε·min(s², |s|)` from Lemma P389 (2a), `n77_s11_P389_2a`; `Φ_b ≈ e^{−Li₂/t}`
near `v₋` from v279 Lemma P382 (3)(ii)); the horizontal part of `L″` lies `0.16 cos ε` below the
saddle height (Lemma P389 (2a), second part) and is bounded by `n77_s13_J1`, the `c`-term
`|c|ρ ≤ 0.02 cos ε_max` being absorbed by the descent.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N51

/-- The point `v₋ − is` of the imaginary axis. -/
def n77_s16_v (s : ℝ) : ℂ := -n74_f_ws + s * (-I)

/-- The phase function along the axis, extended quadratically outside `(−4π/3, π/3)`. -/
def n77_s16_V (s : ℝ) : ℂ :=
  if s ∈ Ioo (-(4 * π / 3)) (π / 3) then n74_f_V (n77_s16_v s)
  else n74_f_V (-n74_f_ws) + I * ((√3 / 2 : ℝ) : ℂ) / 2 * (s : ℂ) ^ 2

/-- The integrand along the axis (divided by `e^{cv₋}`), extended by `0`. -/
def n77_s16_f (x : ℂ) (c : ℝ) (s : ℝ) : ℂ :=
  (Ioo (-(4 * π / 3)) (π / 3)).indicator (fun s : ℝ ↦ n74_f_P x (n77_s16_v s) *
    cexp (-(n77_s16_v s ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * (-I) * s)) s

lemma n77_s16_v_eq (s : ℝ) : n77_s16_v s = ((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I := by
  simp only [n77_s16_v, n74_f_ws]; push_cast; ring

lemma n77_s16_v_re (s : ℝ) : (n77_s16_v s).re = 0 := by
  rw [n77_s16_v_eq]; simp

lemma n77_s16_v_im (s : ℝ) : (n77_s16_v s).im = -(2 * π / 3) - s := by
  rw [n77_s16_v_eq]; simp

lemma n77_s16_E_add_I (ε : ℝ) (Z : ℂ) (y : ℝ) :
    n77_s11_E ε (Z + (y : ℂ) * I) = n77_s11_E ε Z - Real.cos ε * y := by
  simp only [n77_s11_E, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- The imaginary-axis part of `T₁` in the parameter `s`. -/
lemma n77_s16_axis (x : ℂ) (c : ℝ) :
    ∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I) =
      cexp (c * (-n74_f_ws)) * ∫ s, n77_s16_f x c s := by
  have hpi := Real.pi_pos
  simp only [n77_s16_f]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_const_mul]
  have e : ∀ s : ℝ, cexp (c * (-n74_f_ws)) * (n74_f_P x (n77_s16_v s) *
      cexp (-(n77_s16_v s ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * (-I) * s)) =
      n77_s12_E0 x c ((0 : ℝ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I) := fun s ↦ by
    rw [n77_s12_E0, ← n77_s16_v_eq]
    have : cexp (c * n77_s16_v s) = cexp (c * (-n74_f_ws)) * cexp (c * (-I) * s) := by
      rw [← Complex.exp_add]; congr 1; simp only [n77_s16_v]; ring
    rw [this]; ring
  simp_rw [e]
  have h := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I)) (a := -(4 * π / 3)) (b := π / 3) (-(2 * π / 3))
  rw [show -(2 * π / 3) - π / 3 = -π by ring,
    show -(2 * π / 3) - -(4 * π / 3) = 2 * π / 3 by ring] at h
  exact h.symm

lemma n77_s16_exp_neg_le {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) : Real.exp (-δ / ρ) ≤ ρ / δ := by
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hρ hδ), inv_div]
  linarith [Real.add_one_le_exp (δ / ρ)]

lemma n77_s16_abs_le {c cd T : ℝ} (hcd : 0 < cd) (hcd1 : cd ≤ 1) (hT : 0 < T) (hT1 : T ≤ 1)
    {C₀ : ℝ} (hc : |c| ≤ C₀ * Real.log (1 / T))
    (hlog : (C₀ / cd * Real.log (1 / T)) ^ 3 * T ≤ 1) :
    |c| ^ 3 * T ≤ 1 ∧ |c| * T ≤ cd := by
  have h1 : |c / cd| ≤ C₀ / cd * Real.log (1 / T) := by
    rw [abs_div, abs_of_pos hcd, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hc hcd.le
  have h2 : |c / cd| ^ 3 * T ≤ 1 := (by gcongr : |c / cd| ^ 3 * T ≤
    (C₀ / cd * Real.log (1 / T)) ^ 3 * T).trans hlog
  have h3 := n77_s15_abs_mul_le hT.le hT1 h2
  rw [abs_div, abs_of_pos hcd] at h2 h3
  constructor
  · have : |c| ≤ |c| / cd := le_div_self (abs_nonneg c) hcd hcd1
    calc |c| ^ 3 * T ≤ (|c| / cd) ^ 3 * T := by gcongr
      _ ≤ 1 := h2
  · rw [div_mul_eq_mul_div, div_le_one hcd] at h3; exact h3

set_option maxHeartbeats 4000000 in
-- Laplace's method on the axis, the horizontal piece, and the assembly
/-- **`T₁` uniformly in `c`**: for `0 < ε_max < 90°`, `C₀ ≥ 0` there are `K, r₀` with
`‖T₁ − (−i)e^{−cv₊}·2πκb·e^{V(v₋)/t}‖ ≤ K(1 + c²)|t|^{3/2}|e^{V(v₋)/t}|` for `0 < arg x ≤ ε_max`,
`0 < |x| ≤ r₀`, `|c| ≤ C₀ log(1/|t|)`. -/
theorem n77_s16_T1 {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖n77_s12_T1 x c - (-I) * cexp (-(c * n74_f_ws)) * (((2 * π * n74_d_κ : ℝ) : ℂ) *
          z9_b x * cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x)))‖ ≤
          K * (1 + c ^ 2) * (‖n74_d_t x‖ * √‖n74_d_t x‖) *
            ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hcos : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  have hcos1 : Real.cos εm ≤ 1 := Real.cos_le_one _
  obtain ⟨r₁, hr₁, C₄, hC₄, a3, hTay⟩ := n77_s15_taylor (w₀ := -n74_f_ws)
    (by rw [neg_im, n74_f_ws_im, abs_neg, abs_of_pos (by positivity)]; linarith) n74_f_V1_vm
  obtain ⟨C₁, hC₁, hS⟩ := n77_p9_lemmaP382_3ii hεm (ε := π / 6) (by positivity)
  have h2a := n77_s11_P389_2a
  set KP := Real.exp ((10 * n77_p9_kap εm + 1) * π) with hKP
  have hKP0 : 0 < KP := Real.exp_pos _
  set cd := 0.02 * Real.cos εm with hcd
  have hcd0 : 0 < cd := by positivity
  have hcd1 : cd ≤ 1 := by rw [hcd]; linarith
  set r := min r₁ (1 / 5) with hr
  have hr0 : 0 < r := lt_min hr₁ (by norm_num)
  set C : ℝ := KP + 2 * C₁ + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_line_unif hcd0 hr0 hC₄ (norm_nonneg a3) hC0
  obtain ⟨T₁, hT₁, hlog⟩ := lhu_log_cube (C₀ := C₀ / cd) (by positivity)
  set ρ0 : ℝ := min (min T₀ T₁) (min 1 (1 / (2 * C₁))) with hρ0
  have hρ00 : 0 < ρ0 := lt_min (lt_min hT₀ hT₁) (lt_min one_pos (by positivity))
  set δ := 0.16 * Real.cos εm with hδ
  have hδ0 : 0 < δ := by positivity
  set Kc : ℝ := KP / (cd * δ) + |K| with hKc
  refine ⟨Kc, min (ρ0 / (2 * π)) (min (1 / 4) (Real.cos εm / 2)),
    lt_min (by positivity) (lt_min (by norm_num) (by positivity)),
    fun x hx0 h0 h1 hxr c hc ↦ ?_⟩
  have hxsec : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxr.trans (min_le_right _ _)
  obtain ⟨hxi, hxre, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hxsec
  have hcx := n77_s11_half_lt_inv_re hx0 hx2
  set t : ℂ := -2 * π * I * x with ht_def
  have htn : ‖t‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖t‖ with hT
  have htρ : T ≤ ρ0 := by
    have := hxr.trans (min_le_left _ _)
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have htT : T ≤ T₀ := htρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htT₁ : T ≤ T₁ := htρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT1 : T ≤ 1 := htρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTC₁ : C₁ * T ≤ 1 / 2 := by
    have h := htρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have ht0 : t ≠ 0 := by simp [ht_def, hx0, Real.pi_ne_zero]
  have hT0 : 0 < T := norm_pos_iff.2 ht0
  obtain ⟨hΛ3, hcT⟩ := n77_s16_abs_le hcd0 hcd1 hT0 hT1 hc (hlog T hT0 htT₁)
  have hcosx : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs3 : 1.7 ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
  set A : ℂ := I * ((√3 / 2 : ℝ) : ℂ) with hA
  set V0 := n74_f_V (-n74_f_ws) with hV0
  have hexpV : ∀ w : ℂ, cexp (-Li2c (-cexp w) / t) * cexp (-(w ^ 2 / (4 * t))) =
      cexp (n74_f_V w / t) := fun w ↦ by
    rw [← Complex.exp_add, n74_f_V]; congr 1; field_simp; ring
  have hcl : ‖(c : ℂ) * (-I)‖ = |c| := by
    rw [norm_mul, norm_neg, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hamp : ∀ s : ℝ, ‖cexp (c * (-I) * s)‖ = 1 := fun s ↦ by
    rw [Complex.norm_exp]; simp
  have hmemr : ∀ s : ℝ, |s| ≤ r → s ∈ Ioo (-(4 * π / 3)) (π / 3) := fun s hs ↦ by
    have := hs.trans (min_le_right _ _)
    rw [abs_le] at this
    exact ⟨by linarith, by linarith⟩
  -- Laplace's method on the axis
  have hlap := hK t ht0 htT |c| ((c : ℂ) * (-I)) V0 A (a3 * I) n77_s16_V (n77_s16_f x c)
    (abs_nonneg c) hΛ3 hcl.le (by rw [norm_mul, norm_I, mul_one])
    (by
      rw [n77_s15_re_ratio hx0, hA, n77_s11_E]
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      nlinarith)
    (by
      refine (Measurable.indicator ?_ measurableSet_Ioo).aestronglyMeasurable
      refine Measurable.mul (Measurable.mul (n77_s15_P_meas hxi
        (by unfold n77_s16_v; fun_prop)) ?_) ?_ <;>
        exact (by first | (unfold n77_s16_v; fun_prop) | fun_prop : Continuous _).measurable)
    (fun s hs ↦ by
      have h := hTay (-I) (by simp) s (hs.trans (min_le_left _ _))
      rw [n74_f_V2_vm] at h
      simp only [n77_s16_V, if_pos (hmemr s hs)]
      have e : n74_f_V (-n74_f_ws + s * -I) - V0 -
          -(I * ((√3 / 2 : ℝ) : ℂ)) * (-I) ^ 2 / 2 * (s : ℂ) ^ 2 - a3 * (-I) ^ 3 * (s : ℂ) ^ 3 =
          n74_f_V (n77_s16_v s) - V0 - A / 2 * (s : ℂ) ^ 2 - a3 * I * (s : ℂ) ^ 3 := by
        simp only [n77_s16_v, hA]
        linear_combination (I * ((√3 / 2 : ℝ) : ℂ) / 2 * (s : ℂ) ^ 2 + a3 * I * (s : ℂ) ^ 3) *
          I_sq
      rw [← e]; exact h)
    (fun s ↦ by
      rw [n77_s15_re_ratio hx0, n77_s15_E_sub]
      have hm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg _) (abs_nonneg _)
      by_cases hmem : s ∈ Ioo (-(4 * π / 3)) (π / 3)
      · simp only [n77_s16_V, if_pos hmem]
        have h := (h2a (arg x) h0.le (by linarith)).1 (-(2 * π / 3) - s) (by linarith [hmem.2])
          (by linarith [hmem.1])
        have ev : (((-(2 * π / 3) - s : ℝ)) : ℂ) * I = n77_s16_v s := by
          rw [n77_s16_v_eq]; simp
        rw [ev, show -(2 * π / 3) - s + 2 * π / 3 = -s by ring, abs_neg, sq_abs] at h
        have : cd ≤ 0.04 * Real.cos (arg x) := by rw [hcd]; linarith
        nlinarith [mul_le_mul_of_nonneg_right this hm]
      · simp only [n77_s16_V, if_neg hmem]
        have e : I * ((√3 / 2 : ℝ) : ℂ) / 2 * (s : ℂ) ^ 2 = (((√3 / 4) * s ^ 2 : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [e, n77_s16_E_add_I]
        have h2 := mul_le_mul_of_nonneg_left (min_le_left (s ^ 2) |s|) hcd0.le
        have h4 : cd * s ^ 2 ≤ Real.cos (arg x) * (√3 / 4 * s ^ 2) := by
          have : cd ≤ Real.cos (arg x) * (√3 / 4) := by rw [hcd]; nlinarith
          nlinarith [sq_nonneg s]
        linarith)
    (fun s ↦ by
      by_cases hmem : s ∈ Ioo (-(4 * π / 3)) (π / 3)
      · rw [n77_s16_f, indicator_of_mem hmem]
        simp only [n77_s16_V, if_pos hmem]
        set v := n77_s16_v s with hv
        have hvim : |v.im| < π := by
          rw [hv, n77_s16_v_im, abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
        have hP := n77_s13_P_strip hεm hx0 h0 h1 hxsec (v := v) (by rw [hv, n77_s16_v_re])
          hvim.le (n77_s13_ne_one (Or.inr hvim))
        rw [norm_mul, norm_mul, hamp, mul_one]
        have hKC : KP ≤ C := by rw [hC]; linarith
        have h1e : 1 ≤ Real.exp ((C + |c|) * |s|) := Real.one_le_exp (by positivity)
        calc ‖n74_f_P x v‖ * ‖cexp (-(v ^ 2 / (4 * t)))‖
            ≤ KP * ‖cexp (-Li2c (-cexp v) / t)‖ * ‖cexp (-(v ^ 2 / (4 * t)))‖ := by gcongr
          _ = KP * ‖cexp (n74_f_V v / t)‖ := by rw [mul_assoc, ← norm_mul, hexpV]
          _ ≤ C * Real.exp ((C + |c|) * |s|) * ‖cexp (n74_f_V v / t)‖ := by
            gcongr
            calc KP = KP * 1 := (mul_one _).symm
              _ ≤ C * Real.exp ((C + |c|) * |s|) := by gcongr
      · rw [n77_s16_f, indicator_of_notMem hmem, norm_zero]; positivity)
    (fun s hs ↦ by
      have hmem := hmemr s hs
      have hs5 : |s| ≤ 1 / 5 := hs.trans (min_le_right _ _)
      rw [n77_s16_f, indicator_of_mem hmem]
      simp only [n77_s16_V, if_pos hmem]
      set w := n77_s16_v s with hw
      have hwre : w.re = 0 := n77_s16_v_re s
      have hwim : w.im = -(2 * π / 3) - s := n77_s16_v_im s
      have hs5' := abs_le.1 hs5
      have hw1 : |w.im| ≤ π - π / 6 := by
        rw [hwim, abs_le]; constructor <;> linarith
      have hD : fadD x w ≠ 0 := n74_f_fadD_ne hxi (by
        rw [hwre, hwim]; nlinarith)
      have hPe := n77_s11_P_eq_exp hxi hxre hcx (hw1.trans (by linarith)) hD
      have hB := hS x hx0 harg hxsec w hw1
      have hA0 : cexp (Li2c (-cexp w) / t) ≠ 0 := exp_ne_zero _
      have h := n77_s11_inv_sub hA0 hTC₁ (by rw [mul_assoc] at hB; linarith [hB])
      have e1 : (cexp (-fadInt x w (1 / 2)))⁻¹ = n74_f_P x w := by
        rw [hPe, ← Complex.exp_neg, neg_neg]
      have e2 : (cexp (Li2c (-cexp w) / t))⁻¹ = cexp (-Li2c (-cexp w) / t) := by
        rw [← Complex.exp_neg, neg_div]
      rw [e1, e2] at h
      rw [← hexpV w]
      have e3 : n74_f_P x w * cexp (-(w ^ 2 / (4 * t))) * cexp (c * (-I) * s) -
          cexp (-Li2c (-cexp w) / t) * cexp (-(w ^ 2 / (4 * t))) * cexp (c * (-I) * s) =
          (n74_f_P x w - cexp (-Li2c (-cexp w) / t)) * cexp (-(w ^ 2 / (4 * t))) *
            cexp (c * (-I) * s) := by ring
      rw [e3, norm_mul, norm_mul, norm_mul (cexp (-Li2c (-cexp w) / t)), hamp, mul_one]
      have hE := norm_nonneg (cexp (-(w ^ 2 / (4 * t))))
      have hE2 := norm_nonneg (cexp (-Li2c (-cexp w) / t))
      have h1e : 1 ≤ Real.exp (|c| * |s|) := Real.one_le_exp (by positivity)
      have h2C : 2 * C₁ ≤ C := by rw [hC]; linarith
      calc ‖n74_f_P x w - cexp (-Li2c (-cexp w) / t)‖ * ‖cexp (-(w ^ 2 / (4 * t)))‖
          ≤ 2 * (C₁ * T) * ‖cexp (-Li2c (-cexp w) / t)‖ * ‖cexp (-(w ^ 2 / (4 * t)))‖ := by
            gcongr
        _ ≤ C * T * Real.exp (|c| * |s|) * (‖cexp (-Li2c (-cexp w) / t)‖ *
            ‖cexp (-(w ^ 2 / (4 * t)))‖) := by
            have h0' : 0 ≤ T * (‖cexp (-Li2c (-cexp w) / t)‖ * ‖cexp (-(w ^ 2 / (4 * t)))‖) :=
              by positivity
            have := mul_le_mul h2C h1e zero_le_one hC0
            nlinarith)
  obtain ⟨hfi, hbd⟩ := hlap
  -- the horizontal piece
  set Ev := n77_s11_E (arg x) V0 with hEv
  have hJ1 := n77_s13_J1 hεm hx0 h0 h1 hxsec c (H := Ev - 0.16 * Real.cos (arg x)) hcd0 le_rfl
    (fun y hy ↦ by
      have h := (h2a (arg x) h0.le (by linarith)).2 (-y) (by linarith)
      rw [abs_neg, abs_of_pos hy] at h
      have hm : min ((4 * π / 3 + y) ^ 2) (4 * π / 3 + y) = 4 * π / 3 + y :=
        min_eq_right (by nlinarith)
      rw [hm] at h
      have ev : ((-y : ℝ) : ℂ) + n74_f_ws = -(y : ℂ) + n74_f_ws := by push_cast; ring
      rw [ev] at h
      have hcρ : c * (-y) * (2 * π * ‖x‖) ≤ cd * y := by
        rw [← htn]
        have : c * (-y) * T ≤ |c| * T * y := by
          have := neg_abs_le c
          nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hy.le hT0.le)]
        nlinarith
      rw [sub_zero, max_eq_right hy.le]
      have hc4 : 2 * cd ≤ 0.04 * Real.cos (arg x) := by rw [hcd]; linarith
      have hcx0 : 0 ≤ Real.cos (arg x) := by linarith
      nlinarith)
  have hHeq : ∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I) =
      ∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y) := by
    have e := integral_comp_neg_Ioi (0 : ℝ)
      (fun s : ℝ ↦ n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I))
    rw [neg_zero] at e
    rw [← e]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [n74_f_ws]; push_cast; ring_nf
  set H := ∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I) with hH
  have hnE : ‖cexp (V0 / t)‖ = Real.exp (Ev / T) := by
    rw [n77_s13_norm_exp hx0, htn]
  have hHb : ‖H‖ ≤ KP / (cd * δ) * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ := by
    rw [hHeq]
    refine hJ1.trans ?_
    rw [← htn, hnE, zero_add]
    have hsm : Real.exp ((Ev - 0.16 * Real.cos (arg x)) / T) ≤
        Real.exp (Ev / T) * (T / δ) := by
      have hd : δ ≤ 0.16 * Real.cos (arg x) := by rw [hδ]; linarith
      calc Real.exp ((Ev - 0.16 * Real.cos (arg x)) / T)
          ≤ Real.exp ((Ev - δ) / T) := by gcongr
        _ = Real.exp (Ev / T) * Real.exp (-δ / T) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Ev / T) * (T / δ) := by gcongr; exact n77_s16_exp_neg_le hδ0 hT0
    have hTs : T ≤ √T := by
      calc T = √(T ^ 2) := (Real.sqrt_sq hT0.le).symm
        _ ≤ √T := Real.sqrt_le_sqrt (by nlinarith)
    have h1c : (1 : ℝ) ≤ 1 + c ^ 2 := by nlinarith [sq_nonneg c]
    have hEe := Real.exp_pos (Ev / T)
    calc KP * Real.exp ((Ev - 0.16 * Real.cos (arg x)) / T) * (T / cd)
        ≤ KP * (Real.exp (Ev / T) * (T / δ)) * (T / cd) := by gcongr
      _ = KP / (cd * δ) * (T * T) * Real.exp (Ev / T) := by field_simp
      _ ≤ KP / (cd * δ) * (1 + c ^ 2) * (T * √T) * Real.exp (Ev / T) := by
        have : T * T ≤ (1 + c ^ 2) * (T * √T) := by
          calc T * T ≤ T * √T := by gcongr
            _ = 1 * (T * √T) := (one_mul _).symm
            _ ≤ (1 + c ^ 2) * (T * √T) := by gcongr
        have hp : 0 ≤ KP / (cd * δ) := by positivity
        calc KP / (cd * δ) * (T * T) * Real.exp (Ev / T)
            ≤ KP / (cd * δ) * ((1 + c ^ 2) * (T * √T)) * Real.exp (Ev / T) := by gcongr
          _ = _ := by ring
  -- assembly
  have hroot : (π / (-A / (2 * t))) ^ (1 / 2 : ℂ) = ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x := by
    have e1 : π / (-A / (2 * t)) = 2 * π * (-2 * π * I * x) / -(I * ((√3 / 2 : ℝ) : ℂ)) := by
      have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hA, ht_def]; push_cast; field_simp
    rw [e1]; exact n74_f_root hxi
  have hax := n77_s16_axis x c
  have hT1 : n77_s12_T1 x c - (-I) * cexp (-(c * n74_f_ws)) * (((2 * π * n74_d_κ : ℝ) : ℂ) *
      z9_b x * cexp (V0 / t)) = H - I * cexp (c * (-n74_f_ws)) *
        ((∫ s, n77_s16_f x c s) - cexp (V0 / t) * (π / (-A / (2 * t))) ^ (1 / 2 : ℂ)) := by
    rw [n77_s12_T1, hax, hroot, show (c : ℂ) * (-n74_f_ws) = -(c * n74_f_ws) by ring]
    ring
  change ‖_‖ ≤ Kc * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖
  rw [hT1]
  have hnc : ‖I * cexp (c * (-n74_f_ws))‖ = 1 := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp]; simp [n74_f_ws]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hnc, one_mul]
  rw [sq_abs] at hbd
  have hK' : K ≤ |K| := le_abs_self K
  have hN : 0 ≤ (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ := by positivity
  calc ‖H‖ + ‖(∫ s, n77_s16_f x c s) - cexp (V0 / t) * (π / (-A / (2 * t))) ^ (1 / 2 : ℂ)‖
      ≤ KP / (cd * δ) * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ +
        K * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ := add_le_add hHb hbd
    _ ≤ Kc * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ := by
      rw [hKc]
      have := mul_le_mul_of_nonneg_right hK' hN
      nlinarith

end MockTheta.N77
