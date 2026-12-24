module

public import MockTheta.N71A185
public import MockTheta.LemmaP189bd
public import MockTheta.N48EP266
import Mathlib.Tactic

/-!
# v217 Lemma P267 (b) for `σ ≤ 0` and (c): `g_i` and `g₁` in the wide sector `𝒮_Λ`

The bound (★) of the proof of Lemma P189 of v189 (`V189.star_bound`) with `|σ| ≤ Λ` in the place
of `|σ| ≤ √15` (`n71_a2_star_bound`): only the product lemma P185 (b) uses the sector, and it
holds in `𝒮_Λ` with the constant `M²/3 = (1 + Λ²)/3` (`MockTheta/N71A185.lean`). With Lemma P266
(`N48.n48_eP266`) it gives `|g_i(τ)| ≤ C·t^{−2}·e^{0.035/t}` for `−Λ ≤ σ ≤ 0` (part (b), second
case); with `Re Φ₁(u) − s·Im Φ₁(u) ≤ π²/12 + (π/6)|s|e^{−π/(2|s|)}` (`n71_a2_P267c1`) it gives
`|g₁(τ)| ≤ C·t^{−2}·e^{b(σ)/t}` for `|σ| ≤ Λ` (part (c)). The Gaussian decay needed by (★) comes
from `Re Φ ≤ −u²/2 + π²/12` resp. Lemma P187 (a) and `|Im Φ| ≤ V/2`.
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-! ### The bound (★) in `𝒮_Λ` -/

/-- The integrand of `gc_eq_integral_line` on `ℝ + it/2`, bounded by a Gaussian (`|σ| ≤ Λ`). -/
lemma n71_a2_integrand_le {Λ : ℝ} {c : ℂ} (hc : ‖c‖ = 1) {t σ E K κ : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ Λ) (hκ : 0 < κ)
    (hΦ : ∀ v : ℝ, ((-(v : ℂ) ^ 2 / 2 + V210.Li2 (c * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re ≤ E / t + K - κ * v ^ 2) (v : ℝ) :
    ‖cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I) / 2) *
        cexp (-(v + ((t / 2 : ℝ) : ℂ) * I) ^ 2 / (2 * (t * (1 + σ * I)))) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I)) *
          cexp (-2 * (t * (1 + σ * I))) ^ k))⁻¹‖ ≤
      4 / t * Real.exp (K + 1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3 + 1 / (8 * κ)) *
        Real.exp (E / t) * Real.exp (-(κ / 2) * v ^ 2) := by
  set τ : ℂ := t * (1 + σ * I) with hτdef
  set L : ℝ := t / 2 with hLdef
  have hL : 0 < L := by positivity
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hSec : τ ∈ n71_Sec Λ := ⟨by rw [hre]; exact ht, by
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith⟩
  have hnτ : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  set u : ℂ := c * cexp (I * v)
  have hu : ‖u‖ = 1 := by rw [norm_mul, hc, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  set w : ℂ := c * cexp (I * (v + (L : ℂ) * I))
  have hwu : w = (Real.exp (-L) : ℂ) * u := by
    simp only [w, u]
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ‖w‖ = Real.exp (-L) := by
    rw [hwu, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hw1 (norm_Q_lt (hre ▸ ht : 0 < τ.re))
  have hprod : (∏' k : ℕ, (1 - w * cexp (-2 * τ) ^ k))⁻¹ = cexp (V210.logPoch w τ) := by
    rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]; rfl
  rw [hprod, n71_a_logPoch_formula hSec hw1, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp]
  set Φv : ℂ := -(v : ℂ) ^ 2 / 2 + V210.Li2 u / 2
  set D : ℂ := (-((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2) / 2 + (V210.Li2 w - V210.Li2 u) / 2
  have hsplit : I * (v + (L : ℂ) * I) / 2 + -(v + (L : ℂ) * I) ^ 2 / (2 * τ) +
      (V210.Li2 w / (2 * τ) - Complex.log (1 - w) / 2 + Rrem w τ) =
      I * (v + (L : ℂ) * I) / 2 + Φv / τ + D / τ - Complex.log (1 - w) / 2 + Rrem w τ := by
    simp only [Φv, D]; field_simp; ring
  rw [hsplit]
  simp only [add_re, sub_re]
  have e1 : (I * (v + (L : ℂ) * I) / 2).re = -L / 2 := by simp
  have e2 := hΦ v
  have e3 : (D / τ).re ≤ |v| / 2 + t / 8 + (3 + Real.log (2 / t)) / 4 := by
    have hD : ‖D‖ ≤ |v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2 := by
      have hq : -((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2 = -(2 * v * L * I) + (L : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      have hq' : ‖-(2 * (v : ℂ) * L * I) + (L : ℂ) ^ 2‖ ≤ 2 * |v| * L + L ^ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_of_pos hL]
      have hli := norm_Li2_sub_le hL (by linarith) hu
      rw [← hwu] at hli
      simp only [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_ofNat, hq]
      linarith
    have hLt : L * (3 + Real.log (1 / L)) / 2 / t = (3 + Real.log (2 / t)) / 4 := by
      simp only [hLdef]; rw [show 1 / (t / 2) = 2 / t by field_simp]; field_simp; ring
    calc (D / τ).re ≤ ‖D / τ‖ := Complex.re_le_norm _
      _ = ‖D‖ / ‖τ‖ := norm_div _ _
      _ ≤ ‖D‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hnτ
      _ ≤ (|v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2) / t := by gcongr
      _ = |v| / 2 + t / 8 + L * (3 + Real.log (1 / L)) / 2 / t := by
          simp only [hLdef]; field_simp; ring
      _ = _ := by rw [hLt]
  have e4 : (-(Complex.log (1 - w) / 2)).re ≤ Real.log (4 / t) / 2 := by
    have h1w : L / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, hwn] at this
      linarith [one_sub_exp_neg_ge hL.le (by linarith : L ≤ 1)]
    have : (-(Complex.log (1 - w) / 2)).re = -Real.log ‖1 - w‖ / 2 := by
      simp [Complex.log_re]; ring
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (L / 2) = -Real.log (4 / t) := by
      rw [← Real.log_inv]; congr 1; simp only [hLdef]; field_simp; norm_num
    linarith
  have e5 : (Rrem w τ).re ≤ n71_a_M Λ ^ 2 / 3 :=
    (Complex.re_le_norm _).trans (n71_a_norm_Rrem_le_const hSec (by rw [hwn, hre]))
  have hlog : Real.log (2 / t) ≤ Real.log (4 / t) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog0 : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hv : |v| / 2 - κ * v ^ 2 ≤ -(κ / 2) * v ^ 2 + 1 / (8 * κ) := by
    have : 0 ≤ (κ / 2) * (|v| - 1 / (2 * κ)) ^ 2 := by positivity
    have e : (κ / 2) * (|v| - 1 / (2 * κ)) ^ 2 = κ / 2 * v ^ 2 - |v| / 2 + 1 / (8 * κ) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have htot : -L / 2 + (Φv / τ).re + (D / τ).re + (-(Complex.log (1 - w) / 2)).re +
      (Rrem w τ).re ≤ Real.log (4 / t) + ((K + 1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3 +
        1 / (8 * κ)) + (E / t + -(κ / 2) * v ^ 2)) := by
    linarith
  rw [show (-(Complex.log (1 - w) / 2)).re = -(Complex.log (1 - w) / 2).re by simp] at htot
  rw [e1]
  calc Real.exp _ ≤ Real.exp (Real.log (4 / t) + ((K + 1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3 +
        1 / (8 * κ)) + (E / t + -(κ / 2) * v ^ 2))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; simp only [Real.exp_add]; ring

/-- The bound (★) of the proof of Lemma P189 of v189 in `𝒮_Λ`: if `Re(Φ_c(v)/τ) ≤ E/t + K − κv²`
on the real line, then `|g_c(τ)| ≤ C·t^{−2}·e^{E/t}` for `τ = t(1 + iσ)`, `0 < t ≤ 1/2`,
`|σ| ≤ Λ`, with `C` depending only on `Λ`, `κ` and `K`. -/
theorem n71_a2_star_bound (Λ : ℝ) {κ K : ℝ} (hκ : 0 < κ) : ∃ C, ∀ (c : ℂ) (t σ E : ℝ),
    ‖c‖ = 1 → 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
    (∀ v : ℝ, ((-(v : ℂ) ^ 2 / 2 + V210.Li2 (c * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re ≤ E / t + K - κ * v ^ 2) →
    ‖gc c (t * (1 + σ * I))‖ ≤ C / t ^ 2 * Real.exp (E / t) := by
  set M := Real.exp (K + 1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3 + 1 / (8 * κ))
  refine ⟨Real.exp 1 * 4 * M * √(π / (κ / 2)), fun c t σ E hc ht ht2 hσ hΦ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have hτ : 0 < τ.re := hre ▸ ht
  rw [gc_eq_integral_line hc.le hτ (L := t / 2) (by positivity)]
  set G : ℝ → ℝ := fun v ↦ 4 / t * M * Real.exp (E / t) * Real.exp (-(κ / 2) * v ^ 2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hI := norm_integral_le_of_norm_le hG
    (ae_of_all _ (n71_a2_integrand_le hc ht ht2 hσ hκ hΦ))
  have hIG : ∫ v, G v = 4 / t * M * Real.exp (E / t) * √(π / (κ / 2)) := by
    simp only [G]; rw [integral_const_mul, integral_gaussian]
  rw [hIG] at hI
  have hP : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ ≤ 1 / t := by
    rw [norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← one_div]
    have hn : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
    have h1 : t ^ 2 ≤ 2 * π * ‖τ‖ := by nlinarith [Real.pi_gt_three]
    have h2 : t ≤ √(2 * π * ‖τ‖) := Real.le_sqrt_of_sq_le h1
    exact one_div_le_one_div_of_le ht h2
  have hE : ‖cexp (τ / 8)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    rw [Complex.div_ofNat_re, hre]; linarith
  rw [norm_mul, norm_mul]
  calc _ ≤ 1 / t * Real.exp 1 * (4 / t * M * Real.exp (E / t) * √(π / (κ / 2))) := by
        gcongr
    _ = _ := by field_simp

/-- The case split behind the hypothesis of (★): from `X ≤ E·d` (`E ≥ 0`) and the Gaussian bound
`X ≤ A − k·v²`, `X/(t·d) ≤ E/t + A/D − (k/D)·v²` whenever `0 < t·d ≤ D`. -/
lemma n71_a2_split {X E A k t d D v : ℝ} (ht : 0 < t) (hd : 0 < d) (hdD : t * d ≤ D)
    (hE0 : 0 ≤ E) (hE : X ≤ E * d) (hG : X ≤ A - k * v ^ 2) :
    X / (t * d) ≤ E / t + A / D - k / D * v ^ 2 := by
  have htd : 0 < t * d := mul_pos ht hd
  have hD : 0 < D := htd.trans_le hdD
  have hAD : A / D - k / D * v ^ 2 = (A - k * v ^ 2) / D := by field_simp
  rw [add_sub_assoc, hAD]
  have hEt : 0 ≤ E / t := div_nonneg hE0 ht.le
  by_cases hX : X ≤ 0
  · have h1 : X / (t * d) ≤ X / D := by
      rw [div_le_div_iff₀ htd hD]; nlinarith [mul_le_mul_of_nonpos_left hdD hX]
    have h2 : X / D ≤ (A - k * v ^ 2) / D := div_le_div_of_nonneg_right hG hD.le
    linarith
  · push Not at hX
    have h1 : X / (t * d) ≤ E / t := by
      rw [div_le_div_iff₀ htd ht]; nlinarith
    have h2 : 0 ≤ (A - k * v ^ 2) / D := div_nonneg (by linarith) hD.le
    linarith

/-! ### Part (b) for `−Λ ≤ σ ≤ 0` -/

/-- Scope: `τ = t(1 + iσ)` (`n71_tau`), `g_i = gc i` the series, any real `Λ`, `t₀ = 1/2` and the
power `t^{−2}` (the text has `t^{−C}`): `|g_i(τ)| ≤ C·t^{−2}·e^{0.035/t}` for `0 < t ≤ 1/2`,
`−Λ ≤ σ ≤ 0`. From the bound (★) in `𝒮_Λ` (`n71_a2_star_bound`), Lemma P266
(`N48.n48_eP266`) with `s = −σ`, and Lemma P187 (a) for the Gaussian decay. The first case of (b)
(the expansion for `0 ≤ σ ≤ Λ`) is not formalised here.
[formalises: v217 Lemma P267 (b, for −Λ ≤ σ ≤ 0)] -/
theorem n71_a2_P267b2 (Λ : ℝ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → -Λ ≤ σ → σ ≤ 0 →
    ‖gc I (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.035 / t) := by
  set D : ℝ := (1 + Λ ^ 2) / 2
  have hD : 0 < D := by positivity
  set A : ℝ := 0.11 + Λ * V210.Vcl / 2
  obtain ⟨C, hC⟩ := n71_a2_star_bound Λ (κ := 3 / 16 / D) (K := A / D) (by positivity)
  refine ⟨C, fun t σ ht ht2 hσ1 hσ2 ↦ ?_⟩
  have hσ : |σ| ≤ Λ := abs_le.2 ⟨hσ1, by linarith⟩
  refine hC I t σ 0.035 (by simp) ht ht2 hσ fun v ↦ ?_
  change ((PhiI v) / _).re ≤ _
  rw [re_div_sector _ ht]
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  have hdD : t * (1 + σ ^ 2) ≤ D := by simp only [D]; nlinarith
  have hb := N48.n48_eP266 v (-σ) (by linarith)
  have hE : (PhiI v).re + σ * (PhiI v).im ≤ 0.035 * (1 + σ ^ 2) := by
    rw [neg_sq] at hb; linarith
  obtain ⟨hre, -, hIm, -⟩ := lemmaP187_a
  have hr := hre v
  obtain ⟨-, him⟩ := hIm v
  have hl := (abs_le.1 him).1
  have hG : (PhiI v).re + σ * (PhiI v).im ≤ A - 3 / 16 * v ^ 2 := by
    have hp := Real.pi_lt_d4
    have h1 : -(3 / 8) * (v + π / 6) ^ 2 ≤ -(3 / 16) * v ^ 2 + (3 / 8) * (π / 6) ^ 2 := by
      nlinarith [sq_nonneg (v + 2 * (π / 6))]
    have h2 : σ * (PhiI v).im ≤ -σ * (V210.Vcl / 2) := by nlinarith
    have h3 : -σ * (V210.Vcl / 2) ≤ Λ * V210.Vcl / 2 := by
      have := V210.Vcl_ge; nlinarith
    have h4 : (3 / 8) * (π / 6) ^ 2 ≤ 0.11 := by nlinarith [Real.pi_pos]
    simp only [A]; linarith
  exact n71_a2_split ht (by positivity) hdD (by norm_num) hE hG

/-- Lemma P267 (b) for `−Λ ≤ σ ≤ 0` at `Λ = √224`. -/
theorem n71_a2_P267b2_224 : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → -√224 ≤ σ → σ ≤ 0 →
    ‖gc I (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.035 / t) :=
  n71_a2_P267b2 √224

/-! ### Part (c) -/

/-- `b(σ) = (π²/12 + (π/6)|σ|e^{−π/(2|σ|)})/(1 + σ²)` (`b(0) = π²/12`). -/
def n71_a2_b (σ : ℝ) : ℝ :=
  (π ^ 2 / 12 + π / 6 * |σ| * Real.exp (-(π / (2 * |σ|)))) / (1 + σ ^ 2)

/-- The core of (c), first sentence, for `s ≥ 0`, in terms of `Cl₂` and `Cc₂`. -/
lemma n71_a2_c1_core (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    -u ^ 2 / 2 + Cc2 u / 2 - s * (Cl2 u / 2) ≤
      π ^ 2 / 12 + π / 6 * s * Real.exp (-(π / (2 * s))) := by
  have hp3 := Real.pi_gt_d4
  have hp4 := Real.pi_lt_d4
  have hCc := Cc2_le u
  have hEp := Real.exp_pos (-(π / (2 * s)))
  have hR0 : 0 ≤ π / 6 * s * Real.exp (-(π / (2 * s))) := by positivity
  rcases hs.eq_or_lt with h0 | hs0
  · subst h0; nlinarith [sq_nonneg u]
  by_cases hc : 0 ≤ Cl2 u
  · nlinarith [mul_nonneg hs hc, sq_nonneg u]
  push Not at hc
  by_cases hu : π ≤ |u|
  · have hu2 : π ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (by linarith) hu 2
    have hV := V210.Vcl_le
    have habs := abs_Cl2_le u
    rw [← V210.Vcl_eq] at habs
    have hl := (abs_le.1 habs).1
    have hlin : π / 6 * s - π ^ 2 / 12 ≤ π / 6 * s * Real.exp (-(π / (2 * s))) := by
      have he := Real.add_one_le_exp (-(π / (2 * s)))
      have : π / 6 * s * (-(π / (2 * s)) + 1) = π / 6 * s - π ^ 2 / 12 := by
        field_simp; ring
      rw [← this]; gcongr
    nlinarith [mul_le_mul_of_nonneg_left hl hs]
  push Not at hu
  have hu0 : u < 0 := by
    by_contra h; push Not at h
    have := (Cl2_Icc h (by linarith [le_abs_self u])).1; linarith
  set y := -u with hy
  have hy0 : 0 < y := by linarith
  have hyπ : y < π := by linarith [(abs_lt.1 hu).1]
  have hu' : u = -y := by rw [hy]; ring
  have hc2 := Cc2_eq (x := y) hy0.le (by linarith)
  rw [hu', Cl2_neg, Cc2_neg, hc2]
  have hm := m_bound hs0 hy0 hyπ
  nlinarith [sq_nonneg y]

/-- Scope: `Φ₁(u) = −u²/2 + Li₂(e^{iu})/2` with the series of `Li₂` (`V210.Phi`), for all real `u`
and `s`: `Re Φ₁(u) − s·Im Φ₁(u) ≤ π²/12 + (π/6)|s|e^{−π/(2|s|)}`; at `s = 0` Lean's
`π/(2·0) = 0` makes the right side `π²/12 + 0`, as in the text. Nothing is left out.
[formalises: v217 Lemma P267 (c, first sentence)] -/
theorem n71_a2_P267c1 (u s : ℝ) :
    (V210.Phi u).re - s * (V210.Phi u).im ≤
      π ^ 2 / 12 + π / 6 * |s| * Real.exp (-(π / (2 * |s|))) := by
  rw [(Phi_re_im u).1, (Phi_re_im u).2]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact n71_a2_c1_core u hs
  · rw [abs_of_nonpos hs]
    have := n71_a2_c1_core (-u) (s := -s) (by linarith)
    rw [Cl2_neg, Cc2_neg, neg_sq] at this
    linarith

/-- Scope: `τ = t(1 + iσ)` (`n71_tau`), `g₁ = gc 1` the series, any real `Λ`, `t₀ = 1/2` and the
power `t^{−2}` (the text has `t^{−C}`): `|g₁(τ)| ≤ C·t^{−2}·e^{b(σ)/t}` for `0 < t ≤ 1/2`,
`|σ| ≤ Λ`, with `b = n71_a2_b`. From the bound (★) in `𝒮_Λ` (`n71_a2_star_bound`) and the first
sentence (`n71_a2_P267c1`) with `s = −σ`; the Gaussian decay from `Re Φ₁(u) ≤ −u²/2 + π²/12`
and `|Im Φ₁| ≤ V/2`. Nothing is left out.
[formalises: v217 Lemma P267 (c, second sentence)] -/
theorem n71_a2_P267c2 (Λ : ℝ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
    ‖gc 1 (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (n71_a2_b σ / t) := by
  set D : ℝ := (1 + Λ ^ 2) / 2
  have hD : 0 < D := by positivity
  set A : ℝ := π ^ 2 / 12 + Λ * V210.Vcl / 2
  obtain ⟨C, hC⟩ := n71_a2_star_bound Λ (κ := 1 / 2 / D) (K := A / D) (by positivity)
  refine ⟨C, fun t σ ht ht2 hσ ↦ ?_⟩
  refine hC 1 t σ (n71_a2_b σ) (by simp) ht ht2 hσ fun v ↦ ?_
  simp only [one_mul]
  change ((V210.Phi v) / _).re ≤ _
  rw [re_div_sector _ ht]
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  have hdD : t * (1 + σ ^ 2) ≤ D := by simp only [D]; nlinarith
  have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have hb0 : 0 ≤ n71_a2_b σ := by unfold n71_a2_b; positivity
  have hE : (V210.Phi v).re + σ * (V210.Phi v).im ≤ n71_a2_b σ * (1 + σ ^ 2) := by
    have h := n71_a2_P267c1 v (-σ)
    rw [abs_neg] at h
    unfold n71_a2_b; rw [div_mul_cancel₀ _ hd.ne']; linarith
  have hG : (V210.Phi v).re + σ * (V210.Phi v).im ≤ A - 1 / 2 * v ^ 2 := by
    rw [(Phi_re_im v).1, (Phi_re_im v).2]
    have hCc := Cc2_le v
    have habs := abs_Cl2_le v
    rw [← V210.Vcl_eq] at habs
    have hm : |σ * Cl2 v| ≤ Λ * V210.Vcl := by
      rw [abs_mul]; exact mul_le_mul hσ habs (abs_nonneg _) ((abs_nonneg σ).trans hσ)
    have := (abs_le.1 hm).2
    simp only [A]; nlinarith
  exact n71_a2_split ht hd hdD hb0 hE hG

/-- Lemma P267 (c), second sentence, at `Λ = √224`. -/
theorem n71_a2_P267c2_224 : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ √224 →
    ‖gc 1 (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (n71_a2_b σ / t) :=
  n71_a2_P267c2 √224

/-- Scope: the conjunction of `n71_a2_P267c1` (all real `u`, `s`) and `n71_a2_P267c2` (any real `Λ`,
`t₀ = 1/2`, power `t^{−2}` in the place of `t^{−C}`); see their scope lines.
[formalises: v217 Lemma P267 (c)] -/
theorem n71_a2_P267c (Λ : ℝ) :
    (∀ u s : ℝ, (V210.Phi u).re - s * (V210.Phi u).im ≤
      π ^ 2 / 12 + π / 6 * |s| * Real.exp (-(π / (2 * |s|)))) ∧
    ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
      ‖gc 1 (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (n71_a2_b σ / t) :=
  ⟨n71_a2_P267c1, n71_a2_P267c2 Λ⟩

end MockTheta.N71
