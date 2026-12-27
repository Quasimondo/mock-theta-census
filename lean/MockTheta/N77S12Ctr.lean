module

public import MockTheta.N74FC122
public import MockTheta.N74FC123b
public import MockTheta.N77S11A
import Mathlib.Tactic

/-!
# v281 Lemma P389: the contours `Γ` (for `M_c`) and `Λ` (for `N_c`) on `0 < arg x < 90°`

Notation of v118/v120 (`MockTheta.N74FC122`, `MockTheta.N74FC123b`): `Im x > 0`, `t = −2πix`,
`b = x^{1/2}`, `β = arg b`, `P(w) = Φ_b(w/(2πb))` (`n74_f_P`), `e₄ = e^{iπ/4}`.
For `Re x > 0` the contour of Theorem 120 of v110 with apex `y₀ = w₀/(2πb)`, incoming angle
`θ₁ = π − β` and outgoing angle `θ₂ = π/4 − β` is, in the plane of `w = 2πby`, the horizontal
ray `w₀ − ρ` (`ρ ≥ 0`, traversed towards `w₀`) followed by the ray `w₀ + ρe₄`. For
`Re w₀ ≥ 0`, `Im w₀ ≤ π` all poles lie in its open cone (`n77_s12_poles`), and
`n77_s12_IC_eq` writes the contour integral in the parameter `ρ`. Hence:

* `n77_s12_M_rep`: with `w₀ = w₊ = 2πi/3` (the contour `Γ = Γ₋ ∪ Γ₊` of Lemma P389 (1)),
  `e^{A}M_c = (2πb)⁻¹(e₄∫₀^∞ G(w₊ + ρe₄) dρ + ∫₀^∞ G(w₊ − ρ) dρ)`, `G(w) =
  P(w)e^{−w²/(4t)}e^{cw}`, `A = π²/(12t) + iπc − t(1/48 + c/2)` (Lemma P99 (ii) of v118);
* `n77_s12_N_rep`: with `w₀ = iπ` (the contour `Λ` of v120 with `Λ_R` replaced by the ray
  `−iπ + ρe₄` of Lemma P389 (2), in the variable `v = w − 2πi`),
  `e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹(e₄∫₀^∞ G₂(iπ + ρe₄) dρ + ∫₀^∞ G₂(iπ − ρ) dρ)`,
  `G₂(w) = G(w)e^{iπw/t}` (Theorem 120 at `u = (ct + iπ)/(2πb)`, `n74_f_R120_u2`).

Both hold for every `0 < arg x < 90°` (no smallness of `|x|`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-- `e₄ = e^{iπ/4}`. -/
def n77_s12_e4 : ℂ := cexp (((π / 4 : ℝ) : ℂ) * I)

lemma n77_s12_e4_eq : n77_s12_e4 = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := n77_s11_exp_pi_four

lemma n77_s12_sqrt2_e4 : ((√2 : ℝ) : ℂ) * n77_s12_e4 = 1 + I := by
  rw [n77_s12_e4_eq, ← mul_assoc, ← ofReal_mul]
  have : √2 * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [this, ofReal_one, one_mul]

lemma n77_s12_norm_e4 : ‖n77_s12_e4‖ = 1 := by
  rw [n77_s12_e4, Complex.norm_exp_ofReal_mul_I]

/-- **The poles lie in the open cone** of the contour with apex `w₀/(2πb)` and angles
`π − β`, `π/4 − β`, when `Re w₀ ≥ 0`, `Im w₀ ≤ π`. -/
lemma n77_s12_poles (hx : 0 < x.im) (hxr : 0 < x.re) {w₀ : ℂ} (h0 : 0 ≤ w₀.re)
    (h1 : w₀.im ≤ π) (m n : ℕ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z9_pt x (m + 1 / 2) (n + 1 / 2) =
      w₀ / (2 * π * z9_b x) + s * cexp ((π - arg (z9_b x) : ℝ) * I) +
        t * cexp ((π / 4 - arg (z9_b x) : ℝ) * I) := by
  have hb := z9_b_ne_zero hx
  have hB : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  set B := ‖z9_b x‖
  set β := arg (z9_b x)
  set Wi : ℝ := 2 * π * ((m + 1 / 2) * x.re + (n + 1 / 2)) with hWi
  set Wr : ℝ := -(2 * π * (m + 1 / 2) * x.im) with hWr
  have hWi3 : π < Wi := by
    have : 0 < (m + 1 / 2 : ℝ) * x.re := by positivity
    have : (1 / 2 : ℝ) ≤ n + 1 / 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    rw [hWi]; nlinarith
  set τ : ℝ := Wi - w₀.im with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hWr0 : Wr ≤ 0 := by
    have : 0 ≤ 2 * π * (m + 1 / 2) * x.im := by positivity
    rw [hWr]; linarith
  set S : ℝ := w₀.re + τ - Wr with hS
  have hS0 : 0 < S := by rw [hS]; linarith
  refine ⟨S / (2 * π * B), τ * √2 / (2 * π * B), by positivity, by positivity, ?_⟩
  have h2pb := n74_f_two_pi_b_ne hx
  have key : 2 * π * z9_b x * z9_pt x (m + 1 / 2) (n + 1 / 2) =
      w₀ - S + τ * (((√2 : ℝ) : ℂ) * n77_s12_e4) := by
    rw [mul_assoc, z9_b_mul_pt hx, n77_s12_sqrt2_e4]
    apply Complex.ext
    · simp only [mul_re, mul_im, add_re, add_im, sub_re, ofReal_re, ofReal_im, I_re, I_im,
        re_ofNat, im_ofNat, one_re, one_im]
      rw [hS, hτ, hWr]; ring_nf
    · simp only [mul_re, mul_im, add_re, add_im, sub_im, ofReal_re, ofReal_im, I_re, I_im,
        re_ofNat, im_ofNat, one_re, one_im]
      rw [hτ, hWi]; ring
  have e1 : cexp ((π - β : ℝ) * I) = -cexp (-(β * I)) := by
    rw [show ((π - β : ℝ) : ℂ) * I = π * I + -(β * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e2 : cexp ((π / 4 - β : ℝ) * I) = n77_s12_e4 * cexp (-(β * I)) := by
    rw [n77_s12_e4, ← Complex.exp_add]; congr 1; push_cast; ring
  have hbB : z9_b x * cexp (-(β * I)) = B := n74_f_mul_exp_neg_arg _
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ h2pb
  rw [key, mul_add, mul_add, mul_div_cancel₀ _ h2pb, e1, e2]
  have k1 : 2 * π * z9_b x * (((S / (2 * π * B) : ℝ) : ℂ) * -cexp (-(β * I))) = -S := by
    rw [show 2 * π * z9_b x * (((S / (2 * π * B) : ℝ) : ℂ) * -cexp (-(β * I))) =
      -(((S / (2 * π * B) : ℝ) : ℂ) * (2 * π) * (z9_b x * cexp (-(β * I)))) by ring, hbB]
    push_cast; field_simp
  have k2 : 2 * π * z9_b x * (((τ * √2 / (2 * π * B) : ℝ) : ℂ) *
      (n77_s12_e4 * cexp (-(β * I)))) = τ * (((√2 : ℝ) : ℂ) * n77_s12_e4) := by
    rw [show 2 * π * z9_b x * (((τ * √2 / (2 * π * B) : ℝ) : ℂ) *
      (n77_s12_e4 * cexp (-(β * I)))) = ((τ * √2 / (2 * π * B) : ℝ) : ℂ) * (2 * π) *
        n77_s12_e4 * (z9_b x * cexp (-(β * I))) by ring, hbB]
    push_cast; field_simp
  rw [k1, k2]; ring

/-- **The contour integral in the parameter `ρ`**: with `G(w) = F(w/(2πb))`,
`∫_C F = (2πb)⁻¹(e₄∫₀^∞ G(w₀ + ρe₄) dρ + ∫₀^∞ G(w₀ − ρ) dρ)`. -/
theorem n77_s12_IC_eq (hx : 0 < x.im) (u w₀ : ℂ) :
    z9_IC x u (w₀ / (2 * π * z9_b x)) (π - arg (z9_b x)) (π / 4 - arg (z9_b x)) =
      (2 * π * z9_b x)⁻¹ *
        (n77_s12_e4 * (∫ ρ in Ioi (0 : ℝ), z9_F x u ((w₀ + ρ * n77_s12_e4) / (2 * π * z9_b x))) +
          ∫ ρ in Ioi (0 : ℝ), z9_F x u ((w₀ - ρ) / (2 * π * z9_b x))) := by
  have hb := z9_b_ne_zero hx
  have hB : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have h2pb := n74_f_two_pi_b_ne hx
  set B := ‖z9_b x‖
  set β := arg (z9_b x)
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2piB : 0 < 2 * π * B := by positivity
  have hbB : z9_b x * cexp (-(β * I)) = B := n74_f_mul_exp_neg_arg _
  set G1 : ℝ → ℂ := fun ρ ↦ z9_F x u ((w₀ + ρ * n77_s12_e4) / (2 * π * z9_b x))
  set G2 : ℝ → ℂ := fun ρ ↦ z9_F x u ((w₀ - ρ) / (2 * π * z9_b x))
  have e1 : cexp ((π - β : ℝ) * I) = -cexp (-(β * I)) := by
    rw [show ((π - β : ℝ) : ℂ) * I = π * I + -(β * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e2 : cexp ((π / 4 - β : ℝ) * I) = n77_s12_e4 * cexp (-(β * I)) := by
    rw [n77_s12_e4, ← Complex.exp_add]; congr 1; push_cast; ring
  have r2 : ∀ r : ℝ, w₀ / (2 * π * z9_b x) + r * cexp ((π / 4 - β : ℝ) * I) =
      (w₀ + ((2 * π * B * r : ℝ) : ℂ) * n77_s12_e4) / (2 * π * z9_b x) := fun r ↦ by
    rw [e2, eq_div_iff h2pb, add_mul, div_mul_cancel₀ _ h2pb]
    push_cast
    linear_combination (2 * π * r * n77_s12_e4) * hbB
  have r1 : ∀ r : ℝ, w₀ / (2 * π * z9_b x) + r * cexp ((π - β : ℝ) * I) =
      (w₀ - ((2 * π * B * r : ℝ) : ℂ)) / (2 * π * z9_b x) := fun r ↦ by
    rw [e1, eq_div_iff h2pb, add_mul, div_mul_cancel₀ _ h2pb]
    push_cast
    linear_combination (-(2 * π * r)) * hbB
  have I2 : ∫ r in Ioi (0 : ℝ), z9_F x u (w₀ / (2 * π * z9_b x) +
      r * cexp ((π / 4 - β : ℝ) * I)) * cexp ((π / 4 - β : ℝ) * I) =
      cexp ((π / 4 - β : ℝ) * I) * (2 * π * B : ℝ)⁻¹ * ∫ ρ in Ioi (0 : ℝ), G1 ρ := by
    simp_rw [r2]
    rw [integral_mul_const, integral_comp_mul_left_Ioi G1 0 h2piB, mul_zero, real_smul,
      ofReal_inv]
    ring
  have I1 : ∫ r in Ioi (0 : ℝ), z9_F x u (w₀ / (2 * π * z9_b x) +
      r * cexp ((π - β : ℝ) * I)) * cexp ((π - β : ℝ) * I) =
      cexp ((π - β : ℝ) * I) * (2 * π * B : ℝ)⁻¹ * ∫ ρ in Ioi (0 : ℝ), G2 ρ := by
    simp_rw [r1]
    rw [integral_mul_const, integral_comp_mul_left_Ioi G2 0 h2piB, mul_zero, real_smul,
      ofReal_inv]
    ring
  rw [z9_IC, show ((π / 4 - arg (z9_b x) : ℝ) : ℂ) = ((π / 4 - β : ℝ) : ℂ) from rfl, I2, I1, e1,
    e2]
  have hBm : cexp (-(β * I)) = B / z9_b x := by rw [← hbB]; field_simp
  rw [hBm]
  push_cast
  field_simp
  ring

lemma n77_s12_angles (hx : 0 < x.im) (hxr : 0 < x.re) :
    π / 2 + arg (z9_b x) < π - arg (z9_b x) ∧ π - arg (z9_b x) < π ∧
      0 < π / 4 - arg (z9_b x) ∧ π / 4 - arg (z9_b x) < π / 2 - arg (z9_b x) := by
  have hβ := n74_f_beta hx hxr
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **`M_c` on the contour `Γ`** (Lemma P99 (ii) of v118 at apex `w₊ = 2πi/3`):
`e^{A}M_c = (2πb)⁻¹(e₄∫₀^∞ G(w₊ + ρe₄) dρ + ∫₀^∞ G(w₊ − ρ) dρ)`,
`G(w) = P(w)e^{−w²/(4t)}e^{cw}`, for every `Re x > 0`, `Im x > 0`. -/
theorem n77_s12_M_rep (hxi : 0 < x.im) (hxr : 0 < x.re) (c : ℝ) :
    cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c =
      (2 * π * z9_b x)⁻¹ *
        (n77_s12_e4 * (∫ ρ in Ioi (0 : ℝ), n74_f_P x (n74_f_ws + ρ * n77_s12_e4) *
            cexp (-((n74_f_ws + ρ * n77_s12_e4) ^ 2 / (4 * (-2 * π * I * x)))) *
            cexp (c * (n74_f_ws + ρ * n77_s12_e4))) +
          ∫ ρ in Ioi (0 : ℝ), n74_f_P x (n74_f_ws - ρ) *
            cexp (-((n74_f_ws - ρ) ^ 2 / (4 * (-2 * π * I * x)))) *
            cexp (c * (n74_f_ws - ρ))) := by
  obtain ⟨a1, a2, a3, a4⟩ := n77_s12_angles hxi hxr
  have hws0 : 0 ≤ n74_f_ws.re := by simp [n74_f_ws]
  have hws1 : n74_f_ws.im ≤ π := by
    simp [n74_f_ws]; nlinarith [Real.pi_pos]
  have h := (z9_lemmaP99_ii hxi c).2 _ _ _ a1 a2 a3 a4 (n77_s12_poles hxi hxr hws0 hws1)
  rw [← h, n77_s12_IC_eq hxi]
  simp_rw [n74_f_F_eq hxi]

/-- **`N_c` on the contour `Λ_L(v120) ∪ Λ_R`** (Theorem 120 at `u = (ct + iπ)/(2πb)`, apex
`iπ`): `e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹(e₄∫₀^∞ G₂(iπ + ρe₄) dρ + ∫₀^∞ G₂(iπ − ρ) dρ)`,
`G₂(w) = P(w)e^{−w²/(4t)}e^{cw}e^{iπw/t}`, for every `Re x > 0`, `Im x > 0`. -/
theorem n77_s12_N_rep (hxi : 0 < x.im) (hxr : 0 < x.re) (c : ℝ) :
    cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
        π ^ 2 / z7_t x) * n74_d_N x c =
      (2 * π * z9_b x)⁻¹ *
        (n77_s12_e4 * (∫ ρ in Ioi (0 : ℝ), n74_f_P x (π * I + ρ * n77_s12_e4) *
            cexp (-((π * I + ρ * n77_s12_e4) ^ 2 / (4 * (-2 * π * I * x)))) *
            cexp (c * (π * I + ρ * n77_s12_e4)) *
            cexp (π * I * (π * I + ρ * n77_s12_e4) / (-2 * π * I * x))) +
          ∫ ρ in Ioi (0 : ℝ), n74_f_P x (π * I - ρ) *
            cexp (-((π * I - ρ) ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * (π * I - ρ)) *
            cexp (π * I * (π * I - ρ) / (-2 * π * I * x))) := by
  obtain ⟨a1, a2, a3, a4⟩ := n77_s12_angles hxi hxr
  have hw0 : 0 ≤ ((π : ℂ) * I).re := by simp
  have hw1 : ((π : ℂ) * I).im ≤ π := by simp
  have h := (z9_theorem120 hxi (n74_f_u2 x c)).2 _ _ _ a1 a2 a3 a4
    (n77_s12_poles hxi hxr hw0 hw1)
  rw [← n74_f_R120_u2 hxi c, ← h, n77_s12_IC_eq hxi]
  simp_rw [n74_f_F2_eq hxi]

end MockTheta.N77
