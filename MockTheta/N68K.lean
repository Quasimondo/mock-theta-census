module

public import MockTheta.N68KNum
public import MockTheta.N63D5
import Mathlib.Tactic

/-!
# v252 Theorem 279 (3) with its numerical remarks, and Theorem 279 as a whole

From the one-variable reduction and the certified inequalities of `MockTheta.N68KNum`:

* `n68_k_half_sq`, `n68_k_half`: `|K(½)|² = 247π²/972`, `1.58365 ≤ |K(½)| ≤ 1.58375`
  (`|K(½)| = 1.583671…`);
* `n68_k_le`: `|K(a)| ≤ 1.63275` on `(0, 1)`; `n68_k_ge`: `|K(0.441)| ≥ 1.63265`; so the
  supremum is `1.6327` to four decimals (numerically `1.632682…`);
* `n68_k_argmax`: `|K(a)| < |K(0.441)|` for `0 < a < 1`, `|a − 0.441| ≥ 0.00005`, so every
  maximiser lies in `(0.44095, 0.44105)` (numerically `a* = 0.440984…`);
* `n68_k_thm279_three` (tagged): `n63_g_thm279_three` together with these remarks;
* `n68_k_t279` (tagged): v252 Theorem 279 as a whole, with (3) including the numerical remarks.
-/

@[expose] public section

open Complex Filter Topology Set Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N68

open MockTheta.N46 MockTheta.N47 MockTheta.N63

lemma n68_k_D_pos (p : ℝ) : 0 < n68_k_D p := by
  rw [n68_k_D]; nlinarith [sq_nonneg (p - 1)]

/-- `|K|² < π²L` from `p²G < 36LD³`. -/
lemma n68_k_sq_lt {K p L : ℝ} (hK : 36 * n68_k_D p ^ 3 * K ^ 2 = π ^ 2 * (p ^ 2 * n68_k_G p))
    (h : p ^ 2 * n68_k_G p < 36 * L * n68_k_D p ^ 3) : K ^ 2 < π ^ 2 * L := by
  have hD := pow_pos (n68_k_D_pos p) 3
  have hpi : 0 < π ^ 2 := by positivity
  have : 36 * n68_k_D p ^ 3 * K ^ 2 < 36 * n68_k_D p ^ 3 * (π ^ 2 * L) := by
    rw [hK]; nlinarith
  exact lt_of_mul_lt_mul_left this (by positivity)

/-- `|K|² > π²L` from `p²G > 36LD³`. -/
lemma n68_k_sq_gt {K p L : ℝ} (hK : 36 * n68_k_D p ^ 3 * K ^ 2 = π ^ 2 * (p ^ 2 * n68_k_G p))
    (h : 36 * L * n68_k_D p ^ 3 < p ^ 2 * n68_k_G p) : π ^ 2 * L < K ^ 2 := by
  have hD := pow_pos (n68_k_D_pos p) 3
  have hpi : 0 < π ^ 2 := by positivity
  have : 36 * n68_k_D p ^ 3 * (π ^ 2 * L) < 36 * n68_k_D p ^ 3 * K ^ 2 := by
    rw [hK]; nlinarith
  exact lt_of_mul_lt_mul_left this (by positivity)

/-- `|K(½)|² = 247π²/972` (here `p = 4`, `W = e^{2πi/3}`). -/
theorem n68_k_half_sq : ‖n63_d_K (1 / 2)‖ ^ 2 = 247 * π ^ 2 / 972 := by
  obtain ⟨p, s, hp, hs, hsc, hrel, h4, h4', hK⟩ := n68_k_param (a := 1 / 2) (by norm_num)
    (by norm_num)
  have hp4 : p = 4 := le_antisymm (h4 le_rfl) (h4' le_rfl)
  rw [hp4, n68_k_D, n68_k_G] at hK
  norm_num at hK
  linear_combination hK / 497664

/-- **`1.58365 ≤ |K(½)| ≤ 1.58375`** (`|K(½)| = 1.583671…`). -/
theorem n68_k_half : 1.58365 ≤ ‖n63_d_K (1 / 2)‖ ∧ ‖n63_d_K (1 / 2)‖ ≤ 1.58375 := by
  have h := n68_k_half_sq
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h0 := norm_nonneg (n63_d_K (1 / 2))
  constructor <;> nlinarith

/-- **`|K(a)| ≤ 1.63275`** on `(0, 1)`. -/
theorem n68_k_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ‖n63_d_K a‖ ≤ 1.63275 := by
  obtain ⟨p, s, hp, hs, hsc, hrel, -, -, hK⟩ := n68_k_param h0 h1
  obtain ⟨hl, hr⟩ := n68_k_p_range hp hs hsc (Real.cos_le_one _) hrel
  have hP := n68_k_Pup_pos hl hr
  have hD := pow_pos (n68_k_D_pos p) 3
  have hG : 0 ≤ p ^ 2 * n68_k_G p := by
    have : 0 ≤ π ^ 2 * (p ^ 2 * n68_k_G p) := by rw [← hK]; positivity
    exact nonneg_of_mul_nonneg_right (a := π ^ 2) (by linarith) (by positivity)
  have hpi : π ^ 2 ≤ 3.141593 ^ 2 := by
    have := Real.pi_lt_d6; have := Real.pi_pos; nlinarith
  have hK2 : ‖n63_d_K a‖ ^ 2 < 1.63275 ^ 2 := by
    have : 36 * n68_k_D p ^ 3 * ‖n63_d_K a‖ ^ 2 < 36 * n68_k_D p ^ 3 * 1.63275 ^ 2 := by
      rw [hK]; nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hK2).le

/-- `|K(0.441)|² > π²·0.270087045`. -/
lemma n68_k_mid_gt : π ^ 2 * 0.270087045 < ‖n63_d_K 0.441‖ ^ 2 := by
  obtain ⟨p, s, hp, hs, hsc, hrel, h4, -, hK⟩ := n68_k_param (a := 0.441) (by norm_num)
    (by norm_num)
  have hp4 := h4 (by norm_num)
  obtain ⟨hc1, hc2⟩ := n68_k_cos_0
  have ha := n68_k_gt_of_cos (r := 8098964249 / 2500000000) hp hp4 hs hsc hrel (by norm_num)
    (by norm_num) (by norm_num; linarith)
  have hb := n68_k_lt_of_cos (r := 32395856997 / 10000000000) hp hp4 hs hsc hrel (by norm_num)
    (by norm_num) (by norm_num; linarith)
  exact n68_k_sq_gt hK (n68_k_mid ha.le hb.le)

/-- **`|K(0.441)| ≥ 1.63265`**. -/
theorem n68_k_ge : 1.63265 ≤ ‖n63_d_K 0.441‖ := by
  have h := n68_k_mid_gt
  have h1 := Real.pi_gt_d6
  have h0 := norm_nonneg (n63_d_K 0.441)
  nlinarith

/-- **The location of the maximum**: `|K(a)| < |K(0.441)|` for `0 < a < 1`,
`|a − 0.441| ≥ 0.00005`. -/
theorem n68_k_argmax {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (h : 0.00005 ≤ |a - 0.441|) :
    ‖n63_d_K a‖ < ‖n63_d_K 0.441‖ := by
  obtain ⟨p, s, hp, hs, hsc, hrel, h4, h4', hK⟩ := n68_k_param h0 h1
  have hmid := n68_k_mid_gt
  obtain ⟨hl, hr⟩ := n68_k_p_range hp hs hsc (Real.cos_le_one _) hrel
  have hpi := Real.pi_pos
  suffices hlt : ‖n63_d_K a‖ ^ 2 < π ^ 2 * 0.270087045 by
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (hlt.trans hmid)
  rcases le_or_gt a 0.44095 with ha | ha
  · -- left of the maximum: `cos 2πa ≥ cos 2π·0.44095`
    have hc : Real.cos (2 * π * 0.44095) ≤ Real.cos (2 * π * a) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    have hc' := n68_k_cos_L
    have hpL := n68_k_lt_of_cos (r := 16195119461 / 5000000000) hp (h4 (by linarith)) hs hsc
      hrel (by norm_num) (by norm_num) (by norm_num; linarith)
    exact n68_k_sq_lt hK (n68_k_left hl hpL.le)
  · have ha' : 0.44105 ≤ a := by
      by_contra hh; push Not at hh
      rcases le_total a 0.441 with h2 | h2
      · rw [abs_of_nonpos (by linarith)] at h; linarith
      · rw [abs_of_nonneg (by linarith)] at h; linarith
    rcases le_total a (1 / 2) with hb | hb
    · have hc : Real.cos (2 * π * a) ≤ Real.cos (2 * π * 0.44105) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
      have hc' := n68_k_cos_R
      have hpR := n68_k_gt_of_cos (r := 32401476463 / 10000000000) hp (h4 hb) hs hsc hrel
        (by norm_num) (by norm_num) (by norm_num; linarith)
      exact n68_k_sq_lt hK (n68_k_right hpR.le hr)
    · exact n68_k_sq_lt hK (n68_k_right (by linarith [h4' hb]) hr)

/-- Scope: `n63_g_thm279_three` (for every `0 < a < 1`) together with the numerical remarks of
(3), stated as certified bounds: `|K| ≤ 1.63275` on `(0, 1)` and `|K(0.441)| ≥ 1.63265` (maximum
`1.6327` to four decimals), `|K(a)| < |K(0.441)|` whenever `|a − 0.441| ≥ 0.00005` (the maximum
is at `a ≈ 0.441`), and `1.58365 ≤ |K(½)| ≤ 1.58375` (`|K(½)| = 1.5837`).
[formalises: v252 Theorem 279 (3)] -/
theorem n68_k_thm279_three {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℂ) * (N51.n51_F a M / N53.n53_Pi a (2 * M : ℕ) - 1))
      atTop (𝓝 (n63_d_K a)) ∧
    n63_d_K a = -(π * I * (N46.n46_W a + 1) * (20 * N46.n46_W a ^ 2 + 9 * N46.n46_W a + 2)) /
      (6 * (2 * N46.n46_W a + 1) ^ 3) ∧
    ContinuousOn n63_d_K (Ioo 0 1) ∧
    Tendsto n63_d_K (𝓝[>] 0) (𝓝 (-(11 * π * I / 30))) ∧
    Tendsto n63_d_K (𝓝[<] 1) (𝓝 (-(11 * π * I / 30))) ∧ ‖n63_d_K a‖ ≤ 1.633 ∧
    ‖n63_d_K a‖ ≤ 1.63275 ∧ 1.63265 ≤ ‖n63_d_K 0.441‖ ∧
    (∀ b : ℝ, 0 < b → b < 1 → 0.00005 ≤ |b - 0.441| → ‖n63_d_K b‖ < ‖n63_d_K 0.441‖) ∧
    1.58365 ≤ ‖n63_d_K (1 / 2)‖ ∧ ‖n63_d_K (1 / 2)‖ ≤ 1.58375 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := n63_g_thm279_three ha0 ha1
  exact ⟨h1, h2, h3, h4, h5, h6, n68_k_le ha0 ha1, n68_k_ge, fun _ hb0 hb1 hb ↦
    n68_k_argmax hb0 hb1 hb, n68_k_half.1, n68_k_half.2⟩

/-- Scope: the conjunction of `n63_c_t279_one`, `n63_c_t279_two` and `n68_k_thm279_three`, with
their scopes: (1) at `X = 2M`, (2) for every natural `X ≥ 1` (both parities) with the `Θ` stated
as an upper bound for all `X` and a lower bound at some even `X`, (3) with the limit along
`X = 2M` and continuity on `(0, 1)` plus the one-sided end limits, and the numerical remarks as
certified bounds (`|K| ≤ 1.63275`, `|K(0.441)| ≥ 1.63265`, `|K(a)| < |K(0.441)|` for
`|a − 0.441| ≥ 0.00005`, `1.58365 ≤ |K(½)| ≤ 1.58375`).
[formalises: v252 Theorem 279] -/
theorem n68_k_t279 :
    (∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ M : ℕ, 0 < M → ∀ a : ℝ, 0 < a → a < 1 →
      ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / N53.n53_Pi a (2 * M : ℕ) - 1‖ ≤
        C / (2 * M : ℕ) + N53.n53_TJ a (2 * M : ℕ) + C' * N53.n53_Tdec a (2 * M : ℕ) ∧
      (a ≤ 0.15 →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / N53.n53_Pi a (2 * M : ℕ) - 1‖ ≤
        C / (2 * M : ℕ) + N53.n53_TJ a (2 * M : ℕ))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 → ∃ ρ₂c : ℂ,
        n63_c_E0 a X = n63_c_L0 a X * (1 + ρ₂c) ∧ ‖ρ₂c‖ ≤ C₀ / X ∧
        |‖n63_c_E0 a X‖ / (‖N53.n53_Pi a X‖ * N53.n53_Tdec a X) - 1| ≤ C₀ / X) ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0.15 ≤ a → a < 1 →
        ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤ C₀ / X * ‖N53.n53_Pi a X‖) ∧
      (∀ a₀ : ℝ, 0 < a₀ → ∃ C : ℝ, ∀ X : ℕ, 0 < X → ∀ a : ℝ, a₀ ≤ a → a < 1 →
        ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤ C / X * ‖N53.n53_Pi a X‖) ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a ≤ 0.15 →
        ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤
          (C₀ / X + (1 + C₀ / X) * N53.n53_Tdec a X) * ‖N53.n53_Pi a X‖) ∧
      (∃ c C : ℝ, 0 < c ∧
        (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
          ‖n63_c_R1 a X - N53.n53_Pi a X‖ ≤ C / (X * N53.n53_Vol a) * ‖N53.n53_Pi a X‖) ∧
        ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a : ℝ, 0 < a → a < a₁ → ∃ X : ℕ, Even X ∧ 2 ≤ X ∧
          c / (X * N53.n53_Vol a) * ‖N53.n53_Pi a X‖ ≤ ‖n63_c_R1 a X - N53.n53_Pi a X‖) ∧
      Tendsto (fun a ↦ 1 / N53.n53_Vol a) (𝓝[>] 0) atTop) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun M : ℕ ↦ ((2 * M : ℕ) : ℂ) * (N51.n51_F a M / N53.n53_Pi a (2 * M : ℕ) - 1))
        atTop (𝓝 (n63_d_K a)) ∧
      n63_d_K a = -(π * I * (N46.n46_W a + 1) * (20 * N46.n46_W a ^ 2 + 9 * N46.n46_W a + 2)) /
        (6 * (2 * N46.n46_W a + 1) ^ 3) ∧
      ContinuousOn n63_d_K (Ioo 0 1) ∧
      Tendsto n63_d_K (𝓝[>] 0) (𝓝 (-(11 * π * I / 30))) ∧
      Tendsto n63_d_K (𝓝[<] 1) (𝓝 (-(11 * π * I / 30))) ∧ ‖n63_d_K a‖ ≤ 1.633 ∧
      ‖n63_d_K a‖ ≤ 1.63275 ∧ 1.63265 ≤ ‖n63_d_K 0.441‖ ∧
      (∀ b : ℝ, 0 < b → b < 1 → 0.00005 ≤ |b - 0.441| → ‖n63_d_K b‖ < ‖n63_d_K 0.441‖) ∧
      1.58365 ≤ ‖n63_d_K (1 / 2)‖ ∧ ‖n63_d_K (1 / 2)‖ ≤ 1.58375) :=
  ⟨n63_c_t279_one, n63_c_t279_two, fun _ h0 h1 ↦ n68_k_thm279_three h0 h1⟩

end MockTheta.N68
