module

public import MockTheta.N62SBound
public import MockTheta.N77M9WP2R
import Mathlib.Tactic

/-!
# v276 Lemma P377 (2) on the cone `|arg x| ≤ 60°`: v16 Lemmas D and F for general `α`

`MockTheta.N49D` and `MockTheta.N62SBound` (v16 §3–§4, `δ = 10°`) for every admissible contour:
`x = b²`, `t = −2πix`, contour angle `δ > 0`, `α = arg x/2 − δ`, `γ = arg x/2 + δ`, and
`c₀ ≤ min(cos γ, cos α·cos(arg x))` (the identity `cos γ − sin α·sin ε = cos α·cos ε` of the
proof of Lemma P377 (2)):

* `n77_m9_C_key`: the exponent of a factor of Lemma D's product is `≤ −c₀ρ/|x|`;
* `n77_m9_C_P_sub_one`: `|P_N(w) − 1| ≤ ¼` on `w = −ρe^{iα}` when `|x| ≤ c₀/8`;
* `n77_m9_Cleft`, `n77_m9_Cright`: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}` on the two
  halves `w = ∓ρe^{iα}` (Lemma F at `w − 2πiN`; the right half by the inversion relation).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N54 MockTheta.N62

/-- The cone hypotheses: `0 < c₀ ≤ 1`, `x ≠ 0`, `|arg x| ≤ 60°`, `|x| ≤ c₀/8`, the contour `δ`
admissible, `c₀ ≤ cos γ` and `c₀ ≤ cos α·cos(arg x)`. -/
def n77_m9_Ch (c0 : ℝ) (x : ℂ) (δ : ℝ) : Prop :=
  (0 < c0 ∧ c0 ≤ 1) ∧ x ≠ 0 ∧ |arg x| ≤ π / 3 ∧ ‖x‖ ≤ c0 / 8 ∧ 0 < δ ∧
    δ < π / 2 - |arg x / 2| ∧ c0 ≤ Real.cos (arg x / 2 + δ) ∧
    c0 ≤ Real.cos (arg x / 2 - δ) * Real.cos (arg x)

variable {c0 δ : ℝ} {x : ℂ}

lemma n77_m9_Ch_x4 (h : n77_m9_Ch c0 x δ) : ‖x‖ ≤ 1 / 4 :=
  h.2.2.2.1.trans (by linarith [h.1.2])

lemma n77_m9_Ch_re (h : n77_m9_Ch c0 x δ) : 0 < x.re := n49_D_re_pos h.2.1 h.2.2.1

lemma n77_m9_Ch_cos_alpha (h : n77_m9_Ch c0 x δ) : 0 < Real.cos (arg x / 2 - δ) := by
  obtain ⟨-, -, -, -, hδ, hδ', -⟩ := h
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [le_abs_self (arg x / 2), neg_abs_le (arg x / 2)]

/-- The key inequality of Lemma D for general `α`: if `π|m| ≤ ρ|sin α|` and `m·sin α ≤ 0`, then
`−ρ·cos(α − φ) − mπ·sin φ ≤ −c₀ρ` for `c₀ ≤ cos(φ − α)`, `c₀ ≤ cos α·cos φ`. -/
lemma n77_m9_C_key {φ α ρ m c : ℝ} (hρ : 0 ≤ ρ) (hm : π * |m| ≤ ρ * |Real.sin α|)
    (hms : m * Real.sin α ≤ 0) (hc1 : c ≤ Real.cos (φ - α))
    (hc2 : c ≤ Real.cos α * Real.cos φ) :
    -ρ * (Real.cos α * Real.cos φ + Real.sin α * Real.sin φ) - m * π * Real.sin φ ≤ -(c * ρ) := by
  have hpi := Real.pi_pos
  have e : Real.cos α * Real.cos φ + Real.sin α * Real.sin φ = Real.cos (φ - α) := by
    rw [Real.cos_sub]; ring
  rw [e]
  rcases le_or_gt 0 (m * Real.sin φ) with h | h
  · have : 0 ≤ m * π * Real.sin φ := by nlinarith
    nlinarith
  · -- here `sin α·sin φ ≥ 0` and `−mπ sin φ ≤ ρ·sin α·sin φ`
    have hss : 0 ≤ Real.sin α * Real.sin φ := by
      have h1 : 0 ≤ (m * Real.sin φ) * (m * Real.sin α) := by nlinarith
      have hm0 : m ≠ 0 := by rintro rfl; simp at h
      have h2 : 0 < m ^ 2 := by positivity
      nlinarith
    have h3 : -(m * π * Real.sin φ) ≤ ρ * (Real.sin α * Real.sin φ) := by
      have ha : |m * Real.sin φ| = -(m * Real.sin φ) := abs_of_neg h
      have hb : |Real.sin α * Real.sin φ| = Real.sin α * Real.sin φ := abs_of_nonneg hss
      rw [abs_mul] at ha hb
      have h4 : π * |m| * |Real.sin φ| ≤ ρ * |Real.sin α| * |Real.sin φ| :=
        mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      nlinarith
    have e2 : Real.cos (φ - α) - Real.sin α * Real.sin φ = Real.cos α * Real.cos φ := by
      rw [Real.cos_sub]; ring
    nlinarith

/-- Each factor `1 + r` of `P_N` has `|r| ≤ e^{−c₀ρ/|x|}`. -/
lemma n77_m9_C_norm_exp (h : n77_m9_Ch c0 x δ) {ρ : ℝ} (hρ : 0 ≤ ρ) {j : ℤ}
    (hj : π * |2 * (j : ℝ) + 1| ≤ ρ * |Real.sin (arg x / 2 - δ)|)
    (hs : (2 * (j : ℝ) + 1) * Real.sin (arg x / 2 - δ) ≤ 0) :
    ‖cexp ((-(ρ : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) - 2 * π * I * (j : ℂ) - π * I) /
      x)‖ ≤ Real.exp (-(c0 * ρ / ‖x‖)) := by
  have hx0 := h.2.1
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [Complex.norm_exp, n49_D_re hx0, Real.exp_le_exp, div_le_iff₀ hn]
  have hk := n77_m9_C_key (φ := arg x) (m := 2 * (j : ℝ) + 1) hρ hj hs
    (by rw [show arg x - (arg x / 2 - δ) = arg x / 2 + δ by ring]; exact h.2.2.2.2.2.2.1)
    h.2.2.2.2.2.2.2
  have : -(c0 * ρ / ‖x‖) * ‖x‖ = -(c0 * ρ) := by field_simp
  rw [this]
  linarith

/-- **Lemma D for general `α`**: on `w = −ρe^{iα}`, `|P_N(w) − 1| ≤ ¼` when `|x| ≤ c₀/8`. -/
theorem n77_m9_C_P_sub_one (h : n77_m9_Ch c0 x δ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := -(ρ : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I)
    ‖n29_P x w (n29_N w) - 1‖ ≤ 1 / 4 := by
  intro w
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hx0 := h.2.1
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨hc0, hc1⟩ := h.1
  have hxc := h.2.2.2.1
  have hspec := n29_N_spec w
  set N := n29_N w with hNdef
  set q := Real.exp (-(c0 * ρ / ‖x‖)) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  rcases eq_or_ne N 0 with h0 | h0
  · rw [h0, show n29_P x w 0 = 1 by simp [n29_P], sub_self, norm_zero]; norm_num
  set n := N.natAbs with hndef
  have hn1 : 1 ≤ n := Int.natAbs_pos.2 h0
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnN : (n : ℝ) = |(N : ℝ)| := by rw [hndef, Nat.cast_natAbs, Int.cast_abs]
  have hwim_eq : w.im = -(ρ * Real.sin (arg x / 2 - δ)) := by
    simp only [w]; rw [neg_mul, neg_im, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hwim : π * (2 * n - 1) ≤ |w.im| := by
    rw [hnN]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have : (N : ℝ) < 0 := by exact_mod_cast hneg
      rw [abs_of_neg this]
      linarith [neg_le_abs w.im, hspec.2]
    · have : (0 : ℝ) < N := by exact_mod_cast hpos
      rw [abs_of_pos this]
      linarith [le_abs_self w.im, hspec.1]
  have hwim1 : |w.im| = ρ * |Real.sin (arg x / 2 - δ)| := by
    rw [hwim_eq, abs_neg, abs_mul, abs_of_nonneg hρ]
  have hwimρ : |w.im| ≤ ρ := by
    rw [hwim1]; exact mul_le_of_le_one_right hρ (Real.abs_sin_le_one _)
  have hπρ : π * n ≤ ρ := by nlinarith
  have hfac : ∀ j : ℤ, |2 * (j : ℝ) + 1| ≤ 2 * n - 1 →
      (2 * (j : ℝ) + 1) * Real.sin (arg x / 2 - δ) ≤ 0 →
      ‖cexp ((w - 2 * π * I * (j : ℂ) - π * I) / x)‖ ≤ q := fun j hj hs ↦ by
    have h1 : π * |2 * (j : ℝ) + 1| ≤ ρ * |Real.sin (arg x / 2 - δ)| := by
      rw [← hwim1]; exact (mul_le_mul_of_nonneg_left hj hpi.le).trans hwim
    exact n77_m9_C_norm_exp h hρ h1 hs
  have hq : q ≤ 2 / 3 := by
    have hs : 1 / 2 ≤ c0 * ρ / ‖x‖ := by
      rw [le_div_iff₀ hr]
      have h1 : π ≤ ρ := by nlinarith
      have h2 : c0 * π ≤ c0 * ρ := mul_le_mul_of_nonneg_left h1 hc0.le
      nlinarith
    have := Real.add_one_le_exp (c0 * ρ / ‖x‖)
    rw [hqdef, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  -- the sign of `sin α` against the sign of `N`
  have hsinN : ∀ j : ℤ, (0 < N → 0 ≤ j) → (N < 0 → j < 0) →
      (2 * (j : ℝ) + 1) * Real.sin (arg x / 2 - δ) ≤ 0 := by
    intro j hj1 hj2
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hjn : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by have := hj2 hneg; omega)
      have hN' : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
      have him : w.im < 0 := by nlinarith [hspec.2]
      have hs : 0 < Real.sin (arg x / 2 - δ) := by
        rw [hwim_eq] at him
        by_contra hc; push_neg at hc; nlinarith
      nlinarith
    · have hjn : (0 : ℝ) ≤ j := by exact_mod_cast hj1 hpos
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have him : 0 < w.im := by nlinarith [hspec.1]
      have hs : Real.sin (arg x / 2 - δ) < 0 := by
        rw [hwim_eq] at him
        by_contra hc; push_neg at hc; nlinarith
      nlinarith
  obtain ⟨a, ha, hPa⟩ : ∃ a : ℕ → ℂ, (∀ k < n, ‖a k‖ ≤ 3 * q) ∧
      n29_P x w N = ∏ k ∈ Finset.range n, (1 + a k) := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · refine ⟨fun k ↦ (n29_f x w (-1 - k))⁻¹ - 1, fun k hk ↦ ?_, ?_⟩
      · have hr := hfac (-1 - k) (by
          have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
          push_cast
          rw [show 2 * (-1 - (k : ℝ)) + 1 = -(2 * k + 1) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
          linarith) (hsinN _ (fun hp ↦ absurd hp (not_lt.2 hneg.le)) (fun _ ↦ by omega))
        refine (n49_D_inv_sub_one (hr.trans hq)).trans ?_
        linarith
      · rw [n29_P, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ N), ← Finset.prod_inv_distrib,
          show (-N).toNat = n by omega]
        simp
    · refine ⟨fun k ↦ cexp ((w - 2 * π * I * ((k : ℤ) : ℂ) - π * I) / x), fun k hk ↦ ?_, ?_⟩
      · refine (hfac _ ?_ (hsinN _ (fun _ ↦ by omega)
          (fun hn ↦ absurd hn (not_lt.2 hpos.le)))).trans (by linarith)
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        push_cast
        rw [abs_of_nonneg (by positivity)]
        linarith
      · rw [n29_P, ite_eq_left (by omega : (0 : ℤ) ≤ N), show N.toNat = n by omega]
        rfl
  -- `n·3q ≤ 1/8`
  have hy : (n : ℝ) * (3 * q) ≤ 1 / 8 := by
    set y := c0 * ρ / ‖x‖ with hydef
    have hy0 : 0 ≤ y := by positivity
    have hye : y * Real.exp (-y) ≤ 1 := by
      have := Real.add_one_le_exp y
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hρy : ρ = y * ‖x‖ / c0 := by rw [hydef]; field_simp
    have hn' : (n : ℝ) ≤ ρ / π := by rw [le_div_iff₀ hpi]; linarith
    calc (n : ℝ) * (3 * q) ≤ ρ / π * (3 * q) := by gcongr
      _ = 3 * ‖x‖ / (π * c0) * (y * Real.exp (-y)) := by
          rw [hρy, hqdef]; field_simp
      _ ≤ 3 * ‖x‖ / (π * c0) * 1 := by gcongr
      _ ≤ 1 / 8 := by
          rw [mul_one, div_le_iff₀ (by positivity)]
          nlinarith
  rw [hPa]
  calc ‖∏ k ∈ Finset.range n, (1 + a k) - 1‖ ≤ (1 + 3 * q) ^ n - 1 :=
        n49_D_prod_sub_one a (by positivity) n ha
    _ ≤ n * (3 * q) * Real.exp (n * (3 * q)) := n49_D_pow_sub_one (by positivity) n
    _ ≤ 1 / 8 * Real.exp (1 / 8) := by
        gcongr
    _ ≤ 1 / 4 := by
        have : Real.exp (1 / 8) ≤ 2 := by
          have h1 := Real.add_one_le_exp (-(1 / 8) : ℝ)
          have h2 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 8 : ℝ)]
        linarith

/-- The continuation `Ψ(w/(2πb)) = e^{−Λ(w − 2πiN)}·P_N(w)` (the definition of `n29_Psi`). -/
lemma n77_m9_C_Psi (w : ℂ) (hb : z9_b x ≠ 0) :
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) =
      cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2)) * n29_P x w (n29_N w) := by
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hw : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  rw [n29_Psi, hw, n29_T]

/-- The left half: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`, `w = −ρe^{iα}`,
`G = n49_GL`, `K = 2e^{1 + 21π}`, on the cone `n77_m9_Ch`. -/
theorem n77_m9_Cleft (h : n77_m9_Ch c0 x δ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wL ρ (arg x / 2 - δ)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      Real.exp (1 + 21 * π) * 2 * Real.exp ((n49_GL w / n62_s_t x).re) := by
  intro w
  have hpi := Real.pi_pos
  have hx0 := h.2.1
  have hx := n77_m9_Ch_x4 h
  have harg := h.2.2.1
  have hPsi := n77_m9_C_Psi (x := x) (-(ρ : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I))
    (n29_b_ne (n77_m9_Ch_re h))
  have hP := n77_m9_C_P_sub_one h hρ
  simp only at hPsi hP
  have hwdef : -(ρ : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) = w := rfl
  rw [hwdef] at hPsi hP
  set N := n29_N w
  set w' := w - 2 * π * I * N
  set P := n29_P x w N
  have hre : w'.re = w.re := by simp [w']
  have hwre : w.re ≤ 0 := by
    have hc : 0 < Real.cos (arg x / 2 - δ) := n77_m9_Ch_cos_alpha h
    simp only [w]; rw [n49_wL_re]; nlinarith
  have him : |w'.im| ≤ π := by
    have := n29_N_spec w
    simp only [w', n29_im_shift]
    rw [abs_le]; constructor <;> linarith
  have hF := n49_lemmaF hx0 hx harg (w := w') (by rw [hre]; exact hwre) him
  rw [n29_cexp_shift] at hF
  set E := fadInt x w' (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)
  have hE : ‖E‖ ≤ 21 * π := by
    have : Real.exp (w'.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hre]; linarith)
    nlinarith
  have hPn : ‖P‖ ≤ 2 := by
    have h2 : ‖P‖ ≤ ‖P - 1‖ + 1 := by
      have := norm_add_le (P - 1) 1; simpa using this
    linarith
  have ht := n62_s_t_ne hx0
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))
      = cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 - E)) * (P / ((√2 : ℝ) : ℂ)) := by
    have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
        -fadInt x w' (1 / 2) = n49_GL w / n62_s_t x + (n62_s_t x / 24 - E) := by
      simp only [E, n49_GL]
      rw [show (-2 * π * I * x : ℂ) = n62_s_t x from rfl]
      field_simp
      ring
    rw [n62_s_Psi, hPsi, n62_s_C0, ← he]
    simp only [Complex.exp_add]
    ring
  rw [hkey, norm_mul]
  have hb := n49_norm_exp_le_of (a := n49_GL w / n62_s_t x + (n62_s_t x / 24 - E))
    (b := n49_GL w / n62_s_t x) (E := n62_s_t x / 24 - E) rfl (M := 1 + 21 * π)
    ((norm_sub_le _ _).trans (by linarith [n62_s_norm_t_div hx]))
  rw [Complex.norm_exp (n49_GL w / n62_s_t x)] at hb
  have hs : ‖P / ((√2 : ℝ) : ℂ)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact (div_le_self (norm_nonneg _) this).trans hPn
  calc ‖cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 - E))‖ * ‖P / ((√2 : ℝ) : ℂ)‖
      ≤ (Real.exp (1 + 21 * π) * Real.exp ((n49_GL w / n62_s_t x).re)) * 2 := by gcongr
    _ = _ := by ring

/-- The point `y = w/(2πb)` for `w = ρe^{iα}`, `α = arg x/2 − δ`, lies on the line
`e^{−iδ}ℝ`: `y = (ρ/(2π|b|))·e^{−iδ}`. -/
lemma n77_m9_Cy_line (h : n77_m9_Ch c0 x δ) (ρ : ℝ) :
    n49_wR ρ (arg x / 2 - δ) / (2 * π * z9_b x) =
      ((ρ / (2 * π * ‖z9_b x‖) : ℝ) : ℂ) * cexp (-(((δ : ℝ) : ℂ) * I)) := by
  have hx0 := h.2.1
  have hb : z9_b x ≠ 0 := n29_b_ne (n77_m9_Ch_re h)
  have hbn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
  have hbe := Complex.norm_mul_exp_arg_mul_I (z9_b x)
  rw [n54_s_arg_b hx0] at hbe
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have he : cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) =
      cexp (((arg x / 2 : ℝ) : ℂ) * I) * cexp (-(((δ : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [n49_wR, he]
  conv_lhs => rw [← hbe]
  have := Complex.exp_ne_zero (((arg x / 2 : ℝ) : ℂ) * I)
  push_cast
  field_simp

/-- The right half: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`, `w = ρe^{iα}`,
`G = n49_GR`, `K = 2e^{1 + 63π}`, on the cone `n77_m9_Ch` (inversion relation,
Lemma D at `−w` and Lemma F at `−w − 2πiN` and at `0`). -/
theorem n77_m9_Cright (h : n77_m9_Ch c0 x δ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wR ρ (arg x / 2 - δ)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      2 * Real.exp (1 + 63 * π) * Real.exp ((n49_GR w / n62_s_t x).re) := by
  intro w
  have hpi := Real.pi_pos
  have hx0 := h.2.1
  have harg := h.2.2.1
  have hx4 : ‖x‖ ≤ 1 / 4 := n77_m9_Ch_x4 h
  have hxr := n77_m9_Ch_re h
  have hcx := half_lt_inv_re_cone hx0 hx4 (n49_cone_of_arg harg)
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set b := z9_b x with hbdef
  set y := w / (2 * π * b) with hydef
  have hy := n77_m9_Cy_line h ρ
  rw [← hbdef] at hy
  -- the inversion relation on the line `e^{−iδ}ℝ`
  have hinv := n29_Psi_inversion hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx
    (δ := δ) h.2.2.2.2.1 (by
      rw [← hbdef, n54_s_arg_b hx0]
      exact h.2.2.2.2.2.1) (ρ / (2 * π * ‖b‖))
  rw [← hy] at hinv
  -- Lemma D at `−w`
  have hPsi := n77_m9_C_Psi (x := x) (-(ρ : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I))
    (n29_b_ne hxr)
  have hP := n77_m9_C_P_sub_one h hρ
  simp only at hPsi hP
  have hwdef : -(ρ : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) = -w := by
    simp only [w, n49_wR]; ring
  rw [hwdef, ← hbdef] at hPsi
  rw [hwdef] at hP
  have hmy : -y = -w / (2 * π * b) := by rw [hydef, neg_div]
  rw [← hmy] at hPsi
  set N := n29_N (-w)
  set w' := -w - 2 * π * I * N
  set P := n29_P x (-w) N
  have hP2 : ‖P - 1‖ ≤ 1 / 2 := hP.trans (by norm_num)
  have hPn : 1 / 2 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - P)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, norm_zero] at hPn; linarith
  -- Lemma F at `w' = −w − 2πiN` and at `0`
  have hwre : (-w).re ≤ 0 := by
    have hc : 0 < Real.cos (arg x / 2 - δ) := n77_m9_Ch_cos_alpha h
    rw [← hwdef, ← n49_wL, n49_wL_re]; nlinarith
  have hre : w'.re = (-w).re := by simp [w']
  have him : |w'.im| ≤ π := by
    have := n29_N_spec (-w)
    simp only [w', n29_im_shift]
    rw [abs_le]; constructor <;> linarith
  have hF := n49_lemmaF hx0 hx4 harg (w := w') (by rw [hre]; exact hwre) him
  rw [n29_cexp_shift] at hF
  set E1 := fadInt x w' (1 / 2) + V210.Li2 (-cexp (-w)) / (-2 * π * I * x)
  have hE1 : ‖E1‖ ≤ 21 * π := by
    have : Real.exp (w'.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hre]; linarith)
    nlinarith
  have hF0 : ‖fadInt x 0 (1 / 2) + V210.Li2 (-cexp 0) / (-2 * π * I * x)‖ ≤
      21 * π * Real.exp ((0 : ℂ).re / 2) := n49_lemmaF hx0 hx4 harg (by simp) (by simp; linarith)
  rw [zero_re, zero_div, Real.exp_zero, mul_one] at hF0
  set E0 := fadInt x 0 (1 / 2) + V210.Li2 (-cexp 0) / (-2 * π * I * x)
  have hPsi0 : n29_Psi x (1 / 2) 0 = cexp (-fadInt x 0 (1 / 2)) := by
    have h := n49_Psi_strip hxr (w := 0) (by simp; linarith)
    rwa [zero_div] at h
  rw [hPsi0, hPsi] at hinv
  -- `Ψ(y)` from the inversion relation
  have hQ : cexp (-fadInt x w' (1 / 2)) * P ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hP0
  have hPsiy : n62_s_Psi x y = cexp (-fadInt x 0 (1 / 2)) ^ 2 * cexp (-(π * I * y ^ 2)) /
      (cexp (-fadInt x w' (1 / 2)) * P) := by
    rw [n62_s_Psi, eq_div_iff hQ, hinv]
  have hy2 : π * I * y ^ 2 = w ^ 2 / (2 * n62_s_t x) := by
    rw [hydef, n62_s_t, ← hb2]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have ht := n62_s_t_ne hx0
  have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
      (-fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2)) + -(w ^ 2 / (2 * n62_s_t x)) -
      -fadInt x w' (1 / 2) = n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1) := by
    simp only [E0, E1, n49_GR, Complex.exp_zero, MockTheta.Z8.z8_Li2_neg_one]
    rw [show (-2 * π * I * x : ℂ) = n62_s_t x from rfl]
    field_simp
    ring
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x y =
      cexp (n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1)) *
        (1 / (((√2 : ℝ) : ℂ) * P)) := by
    rw [hPsiy, hy2, n62_s_C0, ← he]
    simp only [Complex.exp_add, Complex.exp_sub, pow_two]
    have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    field_simp
  rw [hkey, norm_mul]
  have hb' := n49_norm_exp_le_of (a := n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1))
    (b := n49_GR w / n62_s_t x) (E := n62_s_t x / 24 - 2 * E0 + E1) rfl (M := 1 + 63 * π) (by
      have h1 := norm_add_le (n62_s_t x / 24 - 2 * E0) E1
      have h2 := norm_sub_le (n62_s_t x / 24) (2 * E0)
      rw [norm_mul, Complex.norm_ofNat] at h2
      linarith [n62_s_norm_t_div hx4])
  rw [Complex.norm_exp (n49_GR w / n62_s_t x)] at hb'
  have hs : ‖1 / (((√2 : ℝ) : ℂ) * P)‖ ≤ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 two_pos), div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    nlinarith
  calc ‖cexp (n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1))‖ *
        ‖1 / (((√2 : ℝ) : ℂ) * P)‖
      ≤ (Real.exp (1 + 63 * π) * Real.exp ((n49_GR w / n62_s_t x).re)) * 2 := by gcongr
    _ = _ := by ring

end MockTheta.N77
