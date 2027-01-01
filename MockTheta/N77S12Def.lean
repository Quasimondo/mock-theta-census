module

public import MockTheta.N77S12Ctr
public import MockTheta.N77S11D
public import QSeries.Analytic.HalfStripCauchy
import Mathlib.Tactic

/-!
# v281 Lemma P389 (2): the deformation of `Λ` to `Λ_L ∪ Λ_R`

Notation of v120 and `MockTheta.N77S12Ctr`: `t = −2πix`, `P(v) = Φ_b(v/(2πb))` (`n74_f_P`,
the product formula), `E₀(v) = P(v)e^{−v²/(4t)}e^{cv}` (`n77_s12_E0`),
`ξ² = e^{(v + iπ)/x} = e^{−2πi(v + iπ)/t}` (`n77_s12_xi`), `χ = 1/(1 + ξ²)`,
`K = e^{2πic − π²/t}`, `e₄ = e^{iπ/4}`. On the sector `25° ≤ arg x ≤ ε_max < 90°`,
`|x| ≤ min(¼, ½cos ε_max)`:

* `n77_s12_left_eq`: the left half `∫₀^∞ G₂(iπ − ρ) dρ` of `n77_s12_N_rep` is moved by
  Cauchy's theorem on the half-strip `Re w ≤ 0`, `0 ≤ Im w ≤ π` (no pole of `Φ_b` there:
  `n77_s11_fadD_ne`) to the negative real axis and the segment `[0, iπ]`; with `w = v + 2πi`
  and `P(v + 2πi) = P(v)χ(v)` this is `K∫_{Λ_L} E₀χ dv`,
  `Λ_L = {−x − 2πi : x ≥ 0} ∪ {−i(π + s) : 0 ≤ s ≤ π}` (`|1 + ξ²| ≥ ½` there);
* `n77_s12_T1_eq`: Cauchy's theorem on `Re v ≤ 0`, `−2π ≤ Im v ≤ 2π/3`: `∫_{Λ_L} E₀ = ∫_{L″} E₀`;
* `n77_s12_right_eq`: on the ray, `G₂(iπ + ρe₄) = K·E₀χ(−iπ + ρe₄)` off a countable set;
* `n77_s12_deform`: **`e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹K(T₁ + T₂ + T₃)`** with `T₁ = ∫_{L″}E₀`,
  `T₂ = −∫_{Λ_L}E₀ξ²/(1 + ξ²)`, `T₃ = ∫_{Λ_R}E₀/(1 + ξ²)`, `Λ_R = {−iπ + se₄ : s ≥ 0}`.

The poles of `χ` at `−iπ − t(m + ½)` are never met: in the `w`-plane only `Φ_b` appears, whose
poles lie in `Re w < 0`, `Im w > π`; for `m < 0` these points are zeros of `Φ_b(v)` (v120).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

/-- `E₀(v) = Φ_b(v)e^{−v²/(4t)}e^{cv}` with the product formula for `Φ_b`. -/
def n77_s12_E0 (x : ℂ) (c : ℝ) (v : ℂ) : ℂ :=
  n74_f_P x v * cexp (-(v ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * v)

/-- `ξ² = e^{(v + iπ)/x}`. -/
def n77_s12_xi (x v : ℂ) : ℂ := cexp ((v + π * I) / x)

/-- `K = e^{2πic − π²/t}`. -/
def n77_s12_K (x : ℂ) (c : ℝ) : ℂ := cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x))

/-- The integrand of `n77_s12_N_rep`. -/
def n77_s12_G2 (x : ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  n74_f_P x w * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * w) *
    cexp (π * I * w / (-2 * π * I * x))

/-! ### The shift `w = v + 2πi` -/

lemma n77_s12_t_ne (hx0 : x ≠ 0) : (-2 * π * I * x) ≠ 0 := by
  simp [hx0, Real.pi_ne_zero, I_ne_zero]

/-- `G₂(v + 2πi) = K·E₀(v)/(1 + ξ²(v))` where `D(v + 2πi) ≠ 0` and `1 + ξ² ≠ 0`. -/
lemma n77_s12_G2_shift (hxi : 0 < x.im) (c : ℝ) {v : ℂ} (hD : fadD x (v + 2 * π * I) ≠ 0)
    (hξ : 1 + n77_s12_xi x v ≠ 0) :
    n77_s12_G2 x c (v + 2 * π * I) = n77_s12_K x c * (n77_s12_E0 x c v / (1 + n77_s12_xi x v)) := by
  have hx0 := z9_ne_zero hxi
  have ht := n77_s12_t_ne hx0
  have hs := n74_f_P_shift hxi hD
  rw [show v + 2 * π * I - 2 * π * I = v by ring] at hs
  have ha : 1 - n74_f_aD x (v + 2 * π * I) = 1 + n77_s12_xi x v := by
    rw [n74_f_aD, n77_s12_xi, neg_mul, sub_neg_eq_add, ← Complex.exp_add]
    congr 2; field_simp; ring
  rw [ha] at hs
  have hP : n74_f_P x (v + 2 * π * I) = n74_f_P x v / (1 + n77_s12_xi x v) := by
    rw [hs, mul_div_cancel_right₀ _ hξ]
  rw [n77_s12_G2, n77_s12_E0, n77_s12_K, hP]
  have he : cexp (-((v + 2 * π * I) ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * (v + 2 * π * I)) *
      cexp (π * I * (v + 2 * π * I) / (-2 * π * I * x)) =
      cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
        (cexp (-(v ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * v)) := by
    simp only [← Complex.exp_add]
    congr 1
    field_simp
    ring_nf
    simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring,
      show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num]
    ring
  calc n74_f_P x v / (1 + n77_s12_xi x v) * cexp (-((v + 2 * π * I) ^ 2 /
        (4 * (-2 * π * I * x)))) * cexp (c * (v + 2 * π * I)) *
        cexp (π * I * (v + 2 * π * I) / (-2 * π * I * x))
      = n74_f_P x v / (1 + n77_s12_xi x v) *
        (cexp (-((v + 2 * π * I) ^ 2 / (4 * (-2 * π * I * x)))) *
          cexp (c * (v + 2 * π * I)) * cexp (π * I * (v + 2 * π * I) / (-2 * π * I * x))) := by
        ring
    _ = _ := by rw [he]; ring

/-! ### Holomorphy and Gaussian bounds on the left half-strips -/

lemma n77_s12_P_diff (hxi : 0 < x.im) {v : ℂ} (hD : fadD x v ≠ 0) :
    DifferentiableAt ℂ (n74_f_P x) v := by
  have h2pb := n74_f_two_pi_b_ne hxi
  have hD' : z9_D x (v / (2 * π * z9_b x)) ≠ 0 := by
    rw [show z9_D x (v / (2 * π * z9_b x)) = n74_f_D x v from rfl, n74_f_D_eq hxi]; exact hD
  have hl : DifferentiableAt ℂ (fun w : ℂ ↦ w / (2 * π * z9_b x)) v :=
    (differentiableAt_id).div_const _
  have := ((z9_differentiable_N hxi).differentiableAt.comp v hl).div
    ((z9_differentiable_D hxi).differentiableAt.comp v hl) hD'
  exact this

lemma n77_s12_inv_t_re_pos (hxi : 0 < x.im) : 0 < ((-2 * π * I * x)⁻¹).re := by
  have hx0 := z9_ne_zero hxi
  rw [inv_re]
  apply div_pos _ (normSq_pos.2 (n77_s12_t_ne hx0))
  simp; nlinarith [Real.pi_pos]

/-- `|e^{−w²/(4t)}| ≤ e^{k₁Y²/4}·e^{−(k₁/4)(Re w)² + (|k₂|Y/2)|Re w|}`, `k = 1/t`, `|Im w| ≤ Y`. -/
lemma n77_s12_gauss_le (hxi : 0 < x.im) {Y : ℝ} {w : ℂ} (hY : |w.im| ≤ Y) :
    ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ ≤
      Real.exp (((-2 * π * I * x)⁻¹).re * Y ^ 2 / 4) *
        Real.exp (-(((-2 * π * I * x)⁻¹).re / 4) * w.re ^ 2 +
          (|((-2 * π * I * x)⁻¹).im| * Y / 2) * |w.re|) := by
  set k := (-2 * π * I * x)⁻¹
  have hk1 := n77_s12_inv_t_re_pos hxi
  have e : w ^ 2 / (4 * (-2 * π * I * x)) = w ^ 2 * k / 4 := by
    simp only [k]; field_simp
  rw [← Real.exp_add, Complex.norm_exp, e]
  apply Real.exp_le_exp.2
  have hre : (-(w ^ 2 * k / 4)).re = -((w.re ^ 2 - w.im ^ 2) * k.re - 2 * w.re * w.im * k.im) / 4 :=
    by simp [sq, mul_re, mul_im]; ring
  rw [hre]
  have h1 : w.im ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hY 2
  have h2 : 2 * w.re * w.im * k.im ≤ 2 * (|k.im| * Y) * |w.re| := by
    have : |2 * w.re * w.im * k.im| = 2 * |w.re| * |w.im| * |k.im| := by
      simp [abs_mul]
    have h3 := le_abs_self (2 * w.re * w.im * k.im)
    have h4 : 2 * |w.re| * |w.im| * |k.im| ≤ 2 * |w.re| * Y * |k.im| := by
      gcongr
    nlinarith [abs_nonneg w.re, abs_nonneg k.im]
  nlinarith

lemma n77_s12_norm_exp_mul_le (c : ℝ) (w : ℂ) : ‖cexp (c * w)‖ ≤ Real.exp (|c| * |w.re|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : ((c : ℂ) * w).re = c * w.re := by simp
  rw [this]
  exact (le_abs_self _).trans (by rw [abs_mul])

lemma n77_s12_norm_exp_pi_le (x : ℂ) {Y : ℝ} {w : ℂ} (hY : |w.im| ≤ Y) :
    ‖cexp (π * I * w / (-2 * π * I * x))‖ ≤
      Real.exp (π * ‖(-2 * π * I * x)⁻¹‖ * Y) *
        Real.exp (π * ‖(-2 * π * I * x)⁻¹‖ * |w.re|) := by
  rw [← Real.exp_add]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_I,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  have hw := Complex.norm_le_abs_re_add_abs_im w
  have h0 := norm_nonneg (-2 * π * I * x)⁻¹
  have hp := Real.pi_pos
  have h3 : ‖w‖ ≤ |w.re| + Y := hw.trans (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ π * ‖(-2 * π * I * x)⁻¹‖)
  calc π * ‖w‖ * ‖(-2 * π * I * x)⁻¹‖ = π * ‖(-2 * π * I * x)⁻¹‖ * ‖w‖ := by ring
    _ ≤ _ := by linarith

/-- `|P(v)| ≤ C` on `Re v ≤ 0`, `−2π ≤ Im v ≤ π` (for fixed `x`). -/
lemma n77_s12_P_strip {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ π → ‖n74_f_P x v‖ ≤ C := by
  have hpi := Real.pi_pos
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
  set C₁ := (10 * n77_p9_kap εm + 1) * π
  have hC₁ : 0 ≤ C₁ := by have := n77_p9_kap_ge εm; positivity
  set L := ‖(-2 * π * I * x)⁻¹‖ * (π ^ 2 / 6)
  have hL : 0 ≤ L := by positivity
  have hLi : ∀ v : ℂ, v.re ≤ 0 → ‖-V210.Li2 (-cexp v) / (-2 * π * I * x)‖ ≤ L := fun v hv ↦ by
    rw [div_eq_mul_inv, norm_mul, norm_neg, mul_comm]
    show _ ≤ ‖(-2 * π * I * x)⁻¹‖ * (π ^ 2 / 6)
    refine mul_le_mul_of_nonneg_left (n46_norm_Li2_le ?_) (norm_nonneg _)
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hv
  refine ⟨2 * Real.exp C₁ * Real.exp L, by positivity, fun v hre him0 him1 ↦ ?_⟩
  rcases le_or_gt v.im (-π) with hlo | hhi
  · refine (n77_s11_P_left hεm hx0 h0 h1 hx hre him0 hlo).trans ?_
    gcongr
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hLi v hre))
  · have hD := n77_s11_fadD_ne hxi hxr hre him1
    rw [n77_s11_P_eq_exp hxi hxr (n77_s11_half_lt_inv_re hx0 hx2)
      (by rw [abs_le]; constructor <;> linarith) hD]
    have hF := (n77_p9_lemmaP382 hεm).2.1 x hx0 harg hx v hre
      (by rw [abs_le]; constructor <;> linarith)
    have hE : Real.exp (v.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hΛ : ‖fadInt x v (1 / 2)‖ ≤ C₁ + L := by
      have e : fadInt x v (1 / 2) = (fadInt x v (1 / 2) + V210.Li2 (-cexp v) /
          (-2 * π * I * x)) + (-V210.Li2 (-cexp v) / (-2 * π * I * x)) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have := hLi v hre
      nlinarith
    calc ‖cexp (fadInt x v (1 / 2))‖ ≤ Real.exp (C₁ + L) :=
          (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 hΛ)
      _ ≤ 2 * Real.exp C₁ * Real.exp L := by
          rw [Real.exp_add]; nlinarith [Real.exp_pos C₁, Real.exp_pos L]

/-! ### The left part: Cauchy in the `w`-plane, then `w = v + 2πi` -/

/-- **The move of `Λ_L`**: `∫₀^∞ G₂(iπ − ρ) dρ = K(∫_{−∞}^0 E₀χ(s − 2πi) ds +
i∫_{−2π}^{−π} E₀χ(iy) dy)`, with integrability of `E₀χ` on the horizontal piece. -/
theorem n77_s12_left_eq {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (c : ℝ) :
    IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) /
      (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I))) (Iic 0) ∧
    ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I - ρ) =
      n77_s12_K x c * ((∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I))) +
        I * ∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) /
          (1 + n77_s12_xi x ((0 : ℝ) + y * I))) := by
  have hpi := Real.pi_pos
  have hεm0 : 0 < arg x := by linarith
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 hεm0 h1 hx
  have hx4 : ‖x‖ ≤ 1 / 4 := hx.trans (min_le_left _ _)
  have h90 : arg x ≤ π / 2 := by linarith
  obtain ⟨CP, hCP0, hCP⟩ := n77_s12_P_strip hεm hx0 hεm0 h1 hx
  set k := (-2 * π * I * x)⁻¹
  have hk1 := n77_s12_inv_t_re_pos hxi
  -- Cauchy for `G₂` on `Re w ≤ 0`, `0 ≤ Im w ≤ π`
  obtain ⟨hI0, hIπ, hC⟩ := halfStrip_cauchy (f := n77_s12_G2 x c) (a := 0) (b := π)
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
  -- the horizontal side
  have hneg : ∫ ρ in Ioi (0 : ℝ), n77_s12_G2 x c (π * I - ρ) =
      ∫ s in Iic (0 : ℝ), n77_s12_G2 x c (s + (π : ℝ) * I) := by
    have := integral_comp_neg_Ioi (E := ℂ) (0 : ℝ)
      (fun s : ℝ ↦ n77_s12_G2 x c (s + (π : ℝ) * I))
    rw [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    congr 1; push_cast; ring
  -- pointwise identities
  have hbot : ∀ s : ℝ, s ≤ 0 → n77_s12_G2 x c (s + ((0 : ℝ) : ℂ) * I) =
      n77_s12_K x c * (n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I))) := fun s hs ↦ by
    have hD : fadD x ((s + ((-(2 * π) : ℝ) : ℂ) * I) + 2 * π * I) ≠ 0 :=
      n77_s11_fadD_ne hxi hxr (by simpa using hs) (by simp; linarith)
    have hξ : 1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) ≠ 0 := by
      intro h
      have := n77_s11_xi_piece2 hx0 h0 h90 hx4 (r := -s) (by linarith)
      rw [n77_s12_xi] at h
      rw [show (-((-s : ℝ) : ℂ) - 2 * π * I + π * I) = (s + ((-(2 * π) : ℝ) : ℂ) * I) + π * I by
        push_cast; ring, h, norm_zero] at this
      linarith
    rw [← n77_s12_G2_shift hxi c hD hξ]
    congr 1; push_cast; ring
  have hax : ∀ y : ℝ, y ∈ Icc (-(2 * π)) (-π) →
      n77_s12_G2 x c ((0 : ℝ) + ((y + 2 * π : ℝ) : ℂ) * I) =
      n77_s12_K x c * (n77_s12_E0 x c ((0 : ℝ) + y * I) /
        (1 + n77_s12_xi x ((0 : ℝ) + y * I))) := fun y hy ↦ by
    have hD : fadD x (((0 : ℝ) : ℂ) + y * I + 2 * π * I) ≠ 0 :=
      n77_s11_fadD_ne hxi hxr (by simp) (by simp; linarith [hy.2])
    have hξ : 1 + n77_s12_xi x ((0 : ℝ) + y * I) ≠ 0 := by
      intro h
      have := n77_s11_xi_piece1 hx0 h0 h90 (s := -y - π) (by linarith [hy.2])
      rw [n77_s12_xi] at h
      rw [show (-(((π + (-y - π) : ℝ) : ℂ) * I) + π * I) = ((0 : ℝ) + y * I) + π * I by
        push_cast; ring, h, norm_zero] at this
      linarith
    rw [← n77_s12_G2_shift hxi c hD hξ]
    congr 1; push_cast; ring
  -- integrability of `E₀χ` on the horizontal piece
  have hint : IntegrableOn (fun s : ℝ ↦ n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) /
      (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I))) (Iic 0) := by
    have hK : n77_s12_K x c ≠ 0 := Complex.exp_ne_zero _
    have h2 : IntegrableOn (fun s : ℝ ↦ (n77_s12_K x c)⁻¹ *
        n77_s12_G2 x c (s + ((0 : ℝ) : ℂ) * I)) (Iic 0) := hI0.const_mul _
    refine h2.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    simp only
    rw [hbot s hs, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]
  refine ⟨hint, ?_⟩
  rw [hneg, hC]
  -- rewrite the two pieces
  have hb2 : ∫ s in Iic (0 : ℝ), n77_s12_G2 x c (s + ((0 : ℝ) : ℂ) * I) =
      n77_s12_K x c * ∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic hbot
  have ha2 : ∫ y in (0 : ℝ)..π, n77_s12_G2 x c ((0 : ℝ) + y * I) =
      n77_s12_K x c * ∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) /
        (1 + n77_s12_xi x ((0 : ℝ) + y * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_add_right
      (fun y : ℝ ↦ n77_s12_G2 x c ((0 : ℝ) + y * I)) (2 * π) (a := -(2 * π)) (b := -π)
    rw [show -(2 * π) + 2 * π = (0 : ℝ) by ring, show -π + 2 * π = π by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact hax y hy
  rw [hb2, ha2]
  ring

end MockTheta.N77
