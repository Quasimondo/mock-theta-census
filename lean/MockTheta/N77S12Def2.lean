module

public import MockTheta.N77S12Def
import Mathlib.Tactic

/-!
# v281 Lemma P389 (2): the deformation identity and the whole of (2)

Notation of `MockTheta.N77S12Def`. On `25° ≤ arg x ≤ ε_max < 90°`, `0 < |x| ≤ min(¼, ½cos ε_max)`,
for every real `c`:

* `n77_s12_T1_eq`: `∫_{Λ_L} E₀ = ∫_{L″} E₀` (Cauchy's theorem on `Re v ≤ 0`,
  `−2π ≤ Im v ≤ 2π/3`), i.e. `T₁` of the text;
* `n77_s12_right_eq`: `∫₀^∞ G₂(iπ + ρe₄) dρ = K∫₀^∞ E₀χ(−iπ + ρe₄) dρ`;
* `n77_s12_deform`: `e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹K(T₁ + T₂ + T₃)` with
  `T₁ = ∫_{L″}E₀ dv` (`n77_s12_T1`), `T₂ = −∫_{Λ_L}E₀ξ²/(1 + ξ²) dv` (`n77_s12_T2`),
  `T₃ = ∫_{Λ_R}E₀/(1 + ξ²) dv` (`n77_s12_T3`); together with the integrability of the
  horizontal pieces;
* `n77_s12_P389_2` (tagged): Lemma P389 (2) whole — the deformation with (2a), (2b), (2c) of
  `MockTheta.N77S11C`, `MockTheta.N77S11D`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

/-- `T₁ = ∫_{L″} E₀ dv`: the line `Im v = 2π/3` from `−∞` to `v₊`, then the imaginary axis
from `v₊` down to `−iπ`. -/
def n77_s12_T1 (x : ℂ) (c : ℝ) : ℂ :=
  (∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I)) -
    I * ∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)

/-- `T₂ = −∫_{Λ_L} E₀ξ²/(1 + ξ²) dv`, `Λ_L` from `−∞ − 2πi` to `−2πi`, then up to `−iπ`. -/
def n77_s12_T2 (x : ℂ) (c : ℝ) : ℂ :=
  -((∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
      (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))) +
    I * ∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) *
      (n77_s12_xi x ((0 : ℝ) + y * I) / (1 + n77_s12_xi x ((0 : ℝ) + y * I))))

/-- `T₃ = ∫_{Λ_R} E₀/(1 + ξ²) dv`, `Λ_R = {−iπ + ρe₄ : ρ ≥ 0}`. -/
def n77_s12_T3 (x : ℂ) (c : ℝ) : ℂ :=
  n77_s12_e4 * ∫ ρ in Ioi (0 : ℝ), n77_s12_E0 x c (-(π * I) + ρ * n77_s12_e4) /
    (1 + n77_s12_xi x (-(π * I) + ρ * n77_s12_e4))

lemma n77_s12_xi_bot (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x) (h90 : arg x ≤ π / 2)
    (hx4 : ‖x‖ ≤ 1 / 4) {s : ℝ} (hs : s ≤ 0) :
    1 / 2 ≤ ‖1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)‖ := by
  have := n77_s11_xi_piece2 hx0 h0 h90 hx4 (r := -s) (by linarith)
  rw [n77_s12_xi]
  rwa [show (-((-s : ℝ) : ℂ) - 2 * π * I + π * I) = (s + ((-(2 * π) : ℝ) : ℂ) * I) + π * I by
    push_cast; ring] at this

lemma n77_s12_xi_ax (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x) (h90 : arg x ≤ π / 2) {y : ℝ}
    (hy : y ≤ -π) : 1 / 2 ≤ ‖1 + n77_s12_xi x ((0 : ℝ) + y * I)‖ := by
  have := n77_s11_xi_piece1 hx0 h0 h90 (s := -y - π) (by linarith)
  rw [n77_s12_xi]
  rwa [show (-(((π + (-y - π) : ℝ) : ℂ) * I) + π * I) = ((0 : ℝ) + y * I) + π * I by
    push_cast; ring] at this

/-- **`T₁`**: `∫_{Λ_L} E₀ = ∫_{L″} E₀`, with integrability of both horizontal pieces and
continuity on the axis. -/
theorem n77_s12_T1_eq {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I)) (Iic 0) ∧
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I)) (Iic 0) ∧
    ContinuousOn (fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I)) (Icc (-(2 * π)) (2 * π / 3)) ∧
    (∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I)) +
        I * ∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) = n77_s12_T1 x c := by
  have hpi := Real.pi_pos
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
  obtain ⟨CP, hCP0, hCP⟩ := n77_s12_P_strip hεm hx0 h0 h1 hx
  set k := (-2 * π * I * x)⁻¹
  have hk1 := n77_s12_inv_t_re_pos hxi
  have hdiff : ∀ z : ℂ, z.re ≤ 0 → z.im ≤ π → DifferentiableAt ℂ (n77_s12_E0 x c) z :=
    fun z hre him ↦ by
      have hD := n77_s11_fadD_ne hxi hxr hre him
      unfold n77_s12_E0
      have := n77_s12_P_diff hxi hD
      fun_prop
  obtain ⟨hIa, hIb, hC⟩ := halfStrip_cauchy (f := n77_s12_E0 x c) (a := -(2 * π))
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
  have hcont : ContinuousOn (fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I))
      (Icc (-(2 * π)) (2 * π / 3)) := fun y hy ↦
    ((hdiff _ (by simp) (by simp; linarith [hy.2])).continuousAt.comp
      (by fun_prop)).continuousWithinAt
  refine ⟨hIa, hIb, hcont, ?_⟩
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I)) volume
      (-(2 * π)) (-π) :=
    (hcont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I)) volume
      (-π) (2 * π / 3) :=
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [n77_s12_T1, hC, ← hsplit]
  ring

/-- The exceptional set `{ρ : D(a + ρe₄) = 0}` is null. -/
lemma n77_s12_null (hxi : 0 < x.im) (hxr : 0 < x.re) (a : ℂ) :
    volume {ρ : ℝ | fadD x (a + ρ * n77_s12_e4) = 0} = 0 := by
  have hpi := Real.pi_pos
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  refine Set.Countable.measure_zero ((Set.countable_range (fun n : ℕ ↦
    (2 * π * x.im * (n + 1 / 2) - a.re * x.re - a.im * x.im) /
      (√2 / 2 * (x.re + x.im)))).mono ?_) _
  intro ρ hρ
  simp only [Set.mem_ofPred_eq] at hρ
  rw [← n74_f_D_eq hxi, n74_f_D, ← z9_pt_coord hxi ((a + ρ * n77_s12_e4) / (2 * π * z9_b x))]
    at hρ
  obtain ⟨n, k, hn, -⟩ := z9_D_eq_zero hxi hρ
  rw [n74_f_cN_eq hxi, n77_s12_e4_eq] at hn
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, I_re,
    I_im] at hn
  refine ⟨n, ?_⟩
  simp only
  rw [div_eq_iff (by positivity)] at hn
  rw [div_eq_iff (by positivity)]
  nlinarith

/-- **The ray `Λ_R`**: `∫₀^∞ G₂(iπ + ρe₄) dρ = K∫₀^∞ E₀χ(−iπ + ρe₄) dρ`. -/
theorem n77_s12_right_eq (hx0 : x ≠ 0) (h0 : 0 < arg x) (h90 : arg x < π / 2) (c : ℝ) :
    ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I + ρ * n77_s12_e4) =
      n77_s12_K x c * ∫ ρ in Ioi (0 : ℝ), n77_s12_E0 x c (-(π * I) + ρ * n77_s12_e4) /
        (1 + n77_s12_xi x (-(π * I) + ρ * n77_s12_e4)) := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  have hxi : 0 < x.im := by
    rw [← Complex.norm_mul_sin_arg x]
    exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))
  have hxr : 0 < x.re := by
    rw [← Complex.norm_mul_cos_arg x]
    exact mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, h90⟩)
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hnull := n77_s12_null hxi hxr (π * I)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hae : ∀ᵐ ρ : ℝ ∂volume, fadD x (π * I + ρ * n77_s12_e4) ≠ 0 := by
    rw [ae_iff]; simpa using hnull
  filter_upwards [hae] with ρ hD hρ
  have hξ : 1 + n77_s12_xi x (-(π * I) + ρ * n77_s12_e4) ≠ 0 := by
    intro h
    have h3 := n77_s11_xi_right hx0 h0.le h90.le (s := ρ) (le_of_lt hρ)
    rw [n77_s12_xi, n77_s12_e4] at h
    rw [h, norm_zero] at h3
    have : 0 < ‖cexp ((-(π * I) + ρ * cexp ((π / 4 : ℝ) * I) + π * I) / x)‖ :=
      norm_pos_iff.2 (Complex.exp_ne_zero _)
    linarith
  have hD' : fadD x (-(π * I) + ρ * n77_s12_e4 + 2 * π * I) ≠ 0 := by
    rwa [show -(π * I) + ρ * n77_s12_e4 + 2 * π * I = π * I + ρ * n77_s12_e4 by ring]
  rw [← n77_s12_G2_shift hxi c hD' hξ]
  congr 1; ring

/-- **The deformation of v281 Lemma P389 (2)**: on `25° ≤ arg x ≤ ε_max < 90°`,
`0 < |x| ≤ min(¼, ½cos ε_max)`, for every real `c`,
`e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹K(T₁ + T₂ + T₃)`, `A = π²/(12t) + iπc − t(1/48 + c/2)`,
`K = e^{2πic − π²/t}`; and the horizontal pieces of `T₁`, `T₂` are integrable. -/
theorem n77_s12_deform {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I)) (Iic 0) ∧
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I)) (Iic 0) ∧
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
      (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))) (Iic 0) ∧
    cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
        π ^ 2 / z7_t x) * n74_d_N x c =
      (2 * π * z9_b x)⁻¹ * n77_s12_K x c * (n77_s12_T1 x c + n77_s12_T2 x c + n77_s12_T3 x c) := by
  have hpi := Real.pi_pos
  have hεm0 : 0 < arg x := by linarith
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 hεm0 h1 hx
  have hx4 : ‖x‖ ≤ 1 / 4 := hx.trans (min_le_left _ _)
  have h90 : arg x ≤ π / 2 := by linarith
  obtain ⟨hL, hLeq⟩ := n77_s12_left_eq hεm hx0 h0 h1 hx c
  obtain ⟨hIa, hIb, hcont, hT1⟩ := n77_s12_T1_eq hεm hx0 hεm0 h1 hx c
  have hR := n77_s12_right_eq hx0 hεm0 (by linarith) c
  set ξb := fun s : ℝ ↦ n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)
  set Eb := fun s : ℝ ↦ n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I)
  -- `E₀χ = E₀ − E₀ξ²/(1 + ξ²)` on the bottom
  have hpb : ∀ s : ℝ, s ≤ 0 → Eb s / (1 + ξb s) = Eb s - Eb s * (ξb s / (1 + ξb s)) :=
    fun s hs ↦ by
      have h := n77_s12_xi_bot hx0 h0 h90 hx4 hs
      have hne : 1 + ξb s ≠ 0 := fun e ↦ by
        simp only [ξb] at e; rw [e, norm_zero] at h; linarith
      field_simp; ring
  have hIx : IntegrableOn (fun s : ℝ ↦ Eb s * (ξb s / (1 + ξb s))) (Iic 0) := by
    have := hIa.sub hL
    refine this.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    simp only [Pi.sub_apply]
    rw [hpb s hs]; ring
  refine ⟨hIa, hIb, hIx, ?_⟩
  -- the same on the axis
  set ξa := fun y : ℝ ↦ n77_s12_xi x ((0 : ℝ) + y * I)
  set Ea := fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I)
  have hpa : ∀ y : ℝ, y ≤ -π → Ea y / (1 + ξa y) = Ea y - Ea y * (ξa y / (1 + ξa y)) :=
    fun y hy ↦ by
      have h := n77_s12_xi_ax hx0 h0 h90 hy
      have hne : 1 + ξa y ≠ 0 := fun e ↦ by
        simp only [ξa] at e; rw [e, norm_zero] at h; linarith
      field_simp; ring
  have hcξ : ContinuousOn (fun y : ℝ ↦ ξa y / (1 + ξa y)) (Icc (-(2 * π)) (-π)) := by
    have hc : Continuous ξa := by simp only [ξa, n77_s12_xi]; fun_prop
    refine ContinuousOn.div hc.continuousOn (continuous_const.add hc).continuousOn fun y hy ↦ ?_
    have h := n77_s12_xi_ax hx0 h0 h90 hy.2
    intro e; simp only [ξa] at e; rw [e, norm_zero] at h; linarith
  have hcE : ContinuousOn Ea (Icc (-(2 * π)) (-π)) :=
    hcont.mono (Icc_subset_Icc le_rfl (by linarith))
  have hia1 : IntervalIntegrable Ea volume (-(2 * π)) (-π) :=
    hcE.intervalIntegrable_of_Icc (by linarith)
  have hia2 : IntervalIntegrable (fun y ↦ Ea y * (ξa y / (1 + ξa y))) volume (-(2 * π)) (-π) :=
    (hcE.mul hcξ).intervalIntegrable_of_Icc (by linarith)
  have hax : ∫ y in (-(2 * π))..(-π), Ea y / (1 + ξa y) =
      (∫ y in (-(2 * π))..(-π), Ea y) - ∫ y in (-(2 * π))..(-π), Ea y * (ξa y / (1 + ξa y)) := by
    rw [← intervalIntegral.integral_sub hia1 hia2]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact hpa y hy.2
  have hbt : ∫ s in Iic (0 : ℝ), Eb s / (1 + ξb s) =
      (∫ s in Iic (0 : ℝ), Eb s) - ∫ s in Iic (0 : ℝ), Eb s * (ξb s / (1 + ξb s)) := by
    rw [← integral_sub hIa hIx]
    exact setIntegral_congr_fun measurableSet_Iic hpb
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
  rw [eR, eL, hR, hLeq]
  simp only [ξb, Eb, ξa, Ea] at hax hbt hT1
  rw [hax, hbt, n77_s12_T2, n77_s12_T3, ← hT1]
  ring

/-- **v281 Lemma P389 (2)** (pure-paper contours for `N_c` on `[25°, ε_max]`): for
`0 < ε_max < 90°`: (deformation) for `25° ≤ arg x ≤ ε_max`, `0 < |x| ≤ min(¼, ½cos ε_max)` and
every real `c`, deforming `v120`'s `Λ` to `Λ_L ∪ Λ_R` gives
`e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹K(T₁ + T₂ + T₃)` with `T₁ = ∫_{L″}E₀`,
`T₂ = −∫_{Λ_L}E₀ξ²/(1 + ξ²)`, `T₃ = ∫_{Λ_R}E₀/(1 + ξ²)`; (a) the descent on `L″`; (b) the bounds
on `Λ_L`; (c) the bounds on `Λ_R` (as `n77_s11_P389_2a`, `n77_s11_P389_2b`, `n77_s11_P389_2c`).

Scope: `Φ_b` is the product formula (`n74_f_P`); the deformation is Theorem 120 of v110 on the
contour with apex `iπ` and rays `iπ − ρ`, `iπ + ρe^{iπ/4}` (`n77_s12_N_rep`), Cauchy's theorem in
the `w`-plane (`n77_s12_left_eq`) and on `Re v ≤ 0`, `−2π ≤ Im v ≤ 2π/3` (`n77_s12_T1_eq`),
instead of a deformation of `v120`'s own `Λ` (which coincides with ours on `Λ_L`'s old part);
constants of (a)–(c) as in those theorems.
[formalises: v281 Lemma P389 (2)] -/
theorem n77_s12_P389_2 {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    (∀ x : ℂ, x ≠ 0 → 5 * π / 36 ≤ arg x → arg x ≤ εm →
      ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) → ∀ c : ℝ,
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
          π ^ 2 / z7_t x) * n74_d_N x c =
        (2 * π * z9_b x)⁻¹ * n77_s12_K x c *
          (n77_s12_T1 x c + n77_s12_T2 x c + n77_s12_T3 x c)) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ π / 2 →
      (∀ η : ℝ, -π ≤ η → η ≤ 2 * π / 3 →
        n77_s11_E ε (n74_f_V ((η : ℂ) * I)) - n77_s11_E ε (n74_f_V (-n74_f_ws)) ≤
          -(0.04 * Real.cos ε * min (|η + 2 * π / 3| ^ 2) |η + 2 * π / 3|)) ∧
      (∀ r : ℝ, r ≤ 0 →
        n77_s11_E ε (n74_f_V (r + n74_f_ws)) - n77_s11_E ε (n74_f_V (-n74_f_ws)) ≤
          -(0.04 * Real.cos ε * min ((4 * π / 3 + |r|) ^ 2) (4 * π / 3 + |r|)))) ∧
    (∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 5 * π / 36 ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      (∀ s : ℝ, 0 ≤ s → s ≤ π →
        1 / 2 ≤ ‖1 + cexp ((-(((π + s : ℝ) : ℂ) * I) + π * I) / x)‖) ∧
      (∀ r : ℝ, 0 ≤ r → 1 / 2 ≤ ‖1 + cexp ((-(r : ℂ) - 2 * π * I + π * I) / x)‖) ∧
      (∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ -π →
        ‖n74_f_P x v‖ ≤ C * ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ π → ∀ v : ℂ, v = -(((π + s : ℝ) : ℂ) * I) →
        n77_s11_E (arg x) (n74_f_V v) +
            ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ =
          π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) -
            Cl2 s * Real.cos (arg x) ∧
        π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) - Cl2 s * Real.cos (arg x) ≤
          n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - Cl2 (π / 3) * Real.cos (arg x) -
            π * s * Real.sin (arg x)) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ v : ℂ, v = -(r : ℂ) - 2 * π * I →
        n77_s11_E (arg x) (n74_f_V v) +
            ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
          -(π * r * Real.cos (arg x)) - 11 * π ^ 2 / 12 * Real.sin (arg x) -
            r ^ 2 / 4 * Real.sin (arg x))) ∧
    (∃ C r₀ c₁ : ℝ, 0 < r₀ ∧ 0 < c₁ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∀ s : ℝ, 0 ≤ s → ∀ v : ℂ, v = -(π * I) + s * cexp ((π / 4 : ℝ) * I) →
        0.79 * ‖cexp ((v + π * I) / x)‖ ≤ ‖1 + cexp ((v + π * I) / x)‖ ∧
        ‖n74_f_P x v‖ ≤ C * Real.exp (C * s) *
          ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖ ∧
        n77_s11_E (arg x) (n74_f_Vp v) -
            ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
          n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 0.13 * Cl2 (π / 3) * Real.cos (arg x) -
            c₁ * s) :=
  ⟨fun _ hx0 h0 h1 hx c ↦ (n77_s12_deform hεm hx0 h0 h1 hx c).2.2.2, n77_s11_P389_2a,
    n77_s11_P389_2b hεm0 hεm, n77_s11_P389_2c hεm0 hεm⟩

end MockTheta.N77
