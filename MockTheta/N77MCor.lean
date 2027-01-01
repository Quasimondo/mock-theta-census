module

public import MockTheta.N77MUnif
public import MockTheta.N77KCor
import Mathlib.Tactic

/-!
# v267–v270 Corollaries 134, 135, 136, 137 with `K = T_ker·(1 + O(|x|))` expanded

The corollaries `n77_kk_cor134` etc. (`MockTheta.N77KCor`) carry the kernel integral
`K = i·P·e^{−πia}·I(a/b)`. With v26 Theorem 7′ uniformly in `a` on compact subsets of `(0, 1)`
(`n77_mm_thm7_unif`), `K = T_ker·(1 + O(|x|))` uniformly on `a ∈ [a₁, a₂]`, `0 < arg x ≤ 60°`
(`n77_mm_K_unif`), and the exponentially small factors `1 + δ₂`, `1 + δ₃` are absorbed into
`1 + O(|x|)` (`n77_mm_absorb`, `arg x ≥ ε₀ > 0`). So the corollaries hold in the form of the text:
`p·T·T_ker·(1 + O(|x|))` and `T_ker·(1 + O(|x|))`, with
`T_ker = n77_mm_Tker a x = i·P·e^{−πia}·(2πb)^{−1}·(2πt(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V_a(w₁)/t}`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33
  MockTheta.N45 MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67

/-- The saddle value of the kernel integral (v264 §0, v265 Corollary 132):
`T_ker = i·P·e^{−πia}·(2πb)^{−1}·(2πt(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V_a(w₁)/t}`, `W₁ = W₁(a)` the
root of `W² + W = e^{−2πia}` with `Im W₁ < 0`, `t = −2πix`, `b = √x`. -/
def n77_mm_Tker (a : ℝ) (x : ℂ) : ℂ :=
  I * n33_P x * cexp (-(π * I * a)) * n54_s_M a (n46_W1 a) x

/-- **`K = T_ker·(1 + O(t))` uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`**, `0 < arg x ≤ 60°`. -/
theorem n77_mm_K_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 ≤ C ∧ 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 < arg x →
      arg x ≤ π / 3 →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) - n77_mm_Tker a x‖ ≤
        C * ‖x‖ * ‖n77_mm_Tker a x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n77_mm_thm7_unif h0 h1
  refine ⟨|C|, x₁, abs_nonneg C, hx₁, fun a ha x hx0 hxx h0' h1' ↦ ?_⟩
  have hb := h a ha (π / 18) (by positivity) (by linarith) x hx0 hxx h0' h1'
  rw [n77_mm_Tker, ← mul_sub, norm_mul, norm_mul (I * n33_P x * cexp (-(π * I * a)))]
  calc ‖I * n33_P x * cexp (-(π * I * a))‖ *
        ‖n29_FI (π / 18) x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
      ‖I * n33_P x * cexp (-(π * I * a))‖ * (|C| * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖) := by
        gcongr
        exact hb.trans (by gcongr; exact le_abs_self C)
    _ = _ := by ring

/-- `e^{−y/X} ≤ X/y` for `y, X > 0`. -/
lemma n77_mm_exp_le {y X : ℝ} (hy : 0 < y) (hX : 0 < X) : Real.exp (-(y / X)) ≤ X / y := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hy]
  have := Real.add_one_le_exp (y / X)
  have e : X * (y / X) = y := by field_simp
  nlinarith

/-- An exponentially small `δ` is `O(|x|)`: `|δ| ≤ 2e^{−k sin θ/X}`, `k ≥ k₀ > 0`,
`sin θ ≥ s₀ > 0` give `|δ| ≤ (2/(k₀s₀))·X`. -/
lemma n77_mm_dbound {δ : ℂ} {k k₀ s₀ θ X : ℝ} (hk₀ : 0 < k₀) (hs₀ : 0 < s₀) (hk : k₀ ≤ k)
    (hθ : s₀ ≤ Real.sin θ) (hX : 0 < X) (hδ : ‖δ‖ ≤ 2 * Real.exp (-(k * Real.sin θ / X))) :
    ‖δ‖ ≤ 2 / (k₀ * s₀) * X := by
  have hy : k₀ * s₀ ≤ k * Real.sin θ := mul_le_mul hk hθ hs₀.le (by linarith)
  have h1 : Real.exp (-(k * Real.sin θ / X)) ≤ Real.exp (-(k₀ * s₀ / X)) := by
    gcongr
  have h2 := n77_mm_exp_le (mul_pos hk₀ hs₀) hX
  calc ‖δ‖ ≤ 2 * (X / (k₀ * s₀)) := hδ.trans (by gcongr; exact h1.trans h2)
    _ = _ := by ring

/-- `sin θ ≥ sin(min ε₀ 60°) > 0` for `ε₀ ≤ θ ≤ 60°`. -/
lemma n77_mm_sin {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (h0 : ε₀ ≤ θ) (h1 : θ ≤ π / 3) :
    0 < Real.sin (min ε₀ (π / 3)) ∧ Real.sin (min ε₀ (π / 3)) ≤ Real.sin θ := by
  have hpi := Real.pi_pos
  have hm0 : 0 < min ε₀ (π / 3) := lt_min hε₀ (by positivity)
  have hm1 : min ε₀ (π / 3) ≤ π / 3 := min_le_right _ _
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith), ?_⟩
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
    ((min_le_left _ _).trans h0)

/-- **Absorbing the factor**: `|K − T| ≤ C·X·|T|`, `|δ| ≤ D·X`, `0 ≤ X ≤ 1` give
`K·(1 + δ) = T·(1 + δ′)` with `|δ′| ≤ (C + D + C·D)·X`. -/
lemma n77_mm_absorb {K T δ : ℂ} {C D X : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (hX1 : X ≤ 1) (hK : ‖K - T‖ ≤ C * X * ‖T‖) (hδ : ‖δ‖ ≤ D * X) :
    ∃ δ' : ℂ, K * (1 + δ) = T * (1 + δ') ∧ ‖δ'‖ ≤ (C + D + C * D) * X := by
  rcases eq_or_ne T 0 with hT | hT
  · have : K = 0 := by
      rw [hT, norm_zero, mul_zero, sub_zero] at hK; exact norm_le_zero_iff.1 hK
    exact ⟨0, by rw [this, hT]; ring, by rw [norm_zero]; positivity⟩
  set κ := (K - T) / T with hκ
  have hKe : K = T * (1 + κ) := by simp only [κ]; field_simp; ring
  have hκn : ‖κ‖ ≤ C * X := by
    rw [hκ, norm_div, div_le_iff₀ (norm_pos_iff.2 hT)]; exact hK
  refine ⟨κ + δ + κ * δ, by rw [hKe]; ring, ?_⟩
  have hκδ : ‖κ * δ‖ ≤ C * D * X := by
    rw [norm_mul]
    calc ‖κ‖ * ‖δ‖ ≤ (C * X) * (D * X) := by gcongr
      _ ≤ (C * X) * (D * 1) := by gcongr
      _ = C * D * X := by ring
  calc ‖κ + δ + κ * δ‖ ≤ ‖κ‖ + ‖δ‖ + ‖κ * δ‖ := norm_add₃_le
    _ ≤ C * X + D * X + C * D * X := by gcongr
    _ = _ := by ring

/-- One step of the expansion for the corollaries: on `a ∈ [a₁, a₂]`, `ε₀ ≤ arg x ≤ 60°`,
`K·(1 + δ) = T_ker·(1 + δ′)` with `|δ′| ≤ C·|x|` whenever `|δ| ≤ 2e^{−k sin(arg x)/|x|}`,
`k ≥ k₀ > 0`. -/
theorem n77_mm_step {a₁ a₂ ε₀ k₀ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) (hε₀ : 0 < ε₀)
    (hk₀ : 0 < k₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a₁ a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ π / 3 →
      ‖x‖ ≤ x₁ → ∀ k : ℝ, k₀ ≤ k → ∀ δ : ℂ,
      ‖δ‖ ≤ 2 * Real.exp (-(k * Real.sin (arg x) / ‖x‖)) →
      ∃ δ' : ℂ, I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ) =
        n77_mm_Tker a x * (1 + δ') ∧ ‖δ'‖ ≤ C * ‖x‖ := by
  obtain ⟨C, x₁, hC, hx₁, h⟩ := n77_mm_K_unif h0 h1
  set s₀ := Real.sin (min ε₀ (π / 3))
  have hs₀ : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ (by positivity))
    (by linarith [min_le_right ε₀ (π / 3), Real.pi_pos])
  set D := 2 / (k₀ * s₀)
  have hD : 0 ≤ D := by positivity
  refine ⟨C + D + C * D, min x₁ 1, lt_min hx₁ one_pos,
    fun a ha x hx0 harg0 harg1 hxx k hk δ hδ ↦ ?_⟩
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨-, hsin⟩ := n77_mm_sin hε₀ harg0 harg1
  have hδ' := n77_mm_dbound hk₀ hs₀ hk hsin hxp hδ
  exact n77_mm_absorb hC hD hxp.le (hxx.trans (min_le_right _ _))
    (h a ha x hx0 (hxx.trans (min_le_left _ _)) (hε₀.trans_le harg0) harg1) hδ'

/-- **Corollary 134** of v267, from Theorem 299 and v265 Corollary 132. For `0.30 ≤ a ≤ 0.95`,
`ε₀ ≤ arg x ≤ 60°`, uniformly: `F = T_grow·(1 + O(|x|)) + p·T·T_ker·(1 + O(|x|)) + 1/(1 − 2z) +
O(|x|)`; and on every compact set of `(a, arg x)` with also `arg x > arctan(a/γ) − 45°`:
`F = T_grow·(1 + O(|x|)) + T_ker·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|)`.

Scope: as `n77_kk_cor134` with `K = i·P·e^{−πia}·I(a/b)` replaced by its saddle value
`T_ker = n77_mm_Tker a x` (v26 Theorem 7′ uniformly in `a`, `n77_mm_thm7_unif`) and the
exponentially small `δ₂`, `δ₃` absorbed into `O(|x|)`. Supersedes `n77_kk_cor134`.
[formalises: v267 Corollary 134] -/
theorem n77_mm_cor134 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) * n77_mm_Tker a x * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
    ∀ S : Set (ℝ × ℝ), IsCompact S → (∀ p ∈ S, p.1 ∈ Icc (0.30 : ℝ) 0.95 ∧ ε₀ ≤ p.2 ∧
      p.2 ≤ π / 3 ∧ Real.arctan (p.1 / n45_gamma) < p.2 + π / 4) →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₁ →
      ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n77_mm_Tker a x * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖ := by
  obtain ⟨h1', h2'⟩ := n77_kk_cor134 hε₀
  obtain ⟨C₂, y₂, hy₂, hs⟩ := n77_mm_step (a₁ := 0.30) (a₂ := 0.95) (by norm_num) (by norm_num)
    hε₀ Real.pi_pos
  obtain ⟨C₃, y₃, hy₃, hs3⟩ := n77_mm_step (a₁ := 0.30) (a₂ := 0.95) (k₀ := 2 * π * (1 - 0.95))
    (by norm_num) (by norm_num) hε₀ (by positivity)
  refine ⟨?_, fun S hS hSp ↦ ?_⟩
  · obtain ⟨C, x₁, hx₁, h⟩ := h1'
    refine ⟨max C C₂, min x₁ y₂, lt_min hx₁ hy₂, fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
    obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
    obtain ⟨δ', he, hδ'⟩ := hs a ha x hx0 h0 h1 (hxx.trans (min_le_right _ _)) π le_rfl δ hδ
    exact ⟨η, δ', R, by rw [hF]; linear_combination (n21_p x * cexp (π * I * (2 * a - 1) / x)) * he,
      hη.trans (by gcongr; exact le_max_left _ _), hδ'.trans (by gcongr; exact le_max_right _ _),
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨C, x₁, hx₁, h⟩ := h2' S hS hSp
    refine ⟨max C C₃, min x₁ y₃, lt_min hx₁ hy₃, fun a x hS' hx0 hxx ↦ ?_⟩
    obtain ⟨ha, h0, h1, -⟩ := hSp _ hS'
    replace ha : a ∈ Icc (0.30 : ℝ) 0.95 := ha
    replace h0 : ε₀ ≤ arg x := h0
    replace h1 : arg x ≤ π / 3 := h1
    obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := h a x hS' hx0 (hxx.trans (min_le_left _ _))
    obtain ⟨δ', he, hδ'⟩ := hs3 a ha x hx0 h0 h1 (hxx.trans (min_le_right _ _))
      (2 * π * (1 - a)) (by nlinarith [ha.2, Real.pi_pos]) δ hδ
    exact ⟨η, δ', R, by rw [hF]; linear_combination he,
      hη.trans (by gcongr; exact le_max_left _ _), hδ'.trans (by gcongr; exact le_max_right _ _),
      hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 135** of v268, from Theorems 299 and 300 and v265 Corollary 132. For
`0.05 ≤ a ≤ 0.95` and `ε₀ ≤ arg x ≤ ε₁(a)` (`ε₁(a) = 60°` for `a ≥ 0.30`), uniformly:
`F = T_grow·(1 + O(|x|)) + p·T·T_ker·(1 + O(|x|)) + 1/(1 − 2z) + O(|x|)`.

Scope: as `n77_kk_cor135` with `K` replaced by its saddle value `T_ker = n77_mm_Tker a x`
(`n77_mm_thm7_unif`) and the exponentially small `δ₂` absorbed into `O(|x|)`. Supersedes
`n77_kk_cor135`.
[formalises: v268 Corollary 135] -/
theorem n77_mm_cor135 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ (if a < 0.30 then n76_h_eps1 a else π / 3) → ‖x‖ ≤ x₁ →
      ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) * n77_mm_Tker a x * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖ := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_kk_cor135 hε₀
  obtain ⟨C₂, y₂, hy₂, hs⟩ := n77_mm_step (a₁ := 0.05) (a₂ := 0.95) (by norm_num) (by norm_num)
    hε₀ Real.pi_pos
  refine ⟨max C C₂, min x₁ y₂, lt_min hx₁ hy₂, fun a ha x hx0 h0 h1e hxx ↦ ?_⟩
  have h1 : arg x ≤ π / 3 := h1e.trans (n77_kk_eps_le a)
  obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := h a ha x hx0 h0 h1e (hxx.trans (min_le_left _ _))
  obtain ⟨δ', he, hδ'⟩ := hs a ha x hx0 h0 h1 (hxx.trans (min_le_right _ _)) π le_rfl δ hδ
  exact ⟨η, δ', R, by rw [hF]; linear_combination (n21_p x * cexp (π * I * (2 * a - 1) / x)) * he,
    hη.trans (by gcongr; exact le_max_left _ _), hδ'.trans (by gcongr; exact le_max_right _ _),
    hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 136** of v269, from Theorem 301 and v265 Corollary 132. For `0.05 ≤ a ≤ 0.99`
and `ε₀ ≤ arg x ≤ 60°`, uniformly: `F = T_grow·(1 + O(|x|)) + S + 1/(1 − 2z) + O(|x|)` with
`S = T_ker·(1 + O(|x|))` where `arg x ≥ arctan(a/γ) − 40°` and `S = p·T·T_ker·(1 + O(|x|))` where
`arg x ≤ arctan(a/γ) − 40°`.

Scope: as `n77_kk_cor136` with `K` replaced by its saddle value `T_ker = n77_mm_Tker a x`
(`n77_mm_thm7_unif`) and the exponentially small `δ₂`, `δ₃` absorbed into `O(|x|)`. Supersedes
`n77_kk_cor136`.
[formalises: v269 Corollary 136] -/
theorem n77_mm_cor136 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
            n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n77_mm_Tker a x * (1 + δ₃) +
            1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
            n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n21_p x * cexp (π * I * (2 * a - 1) / x) * n77_mm_Tker a x * (1 + δ₂) +
            1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_kk_cor136 hε₀
  obtain ⟨C₂, y₂, hy₂, hs⟩ := n77_mm_step (a₁ := 0.05) (a₂ := 0.99) (by norm_num) (by norm_num)
    hε₀ Real.pi_pos
  obtain ⟨C₃, y₃, hy₃, hs3⟩ := n77_mm_step (a₁ := 0.05) (a₂ := 0.99) (k₀ := 2 * π * (1 - 0.99))
    (by norm_num) (by norm_num) hε₀ (mul_pos (by positivity) (by linarith))
  refine ⟨max C (max C₂ C₃), min x₁ (min y₂ y₃), lt_min hx₁ (lt_min hy₂ hy₃),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  obtain ⟨hA, hB⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hA hc
    obtain ⟨δ', he, hδ'⟩ := hs3 a ha x hx0 h0 h1
      (hxx.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (2 * π * (1 - a)) (by nlinarith [ha.2, Real.pi_pos]) δ hδ
    exact ⟨η, δ', R, by rw [hF]; linear_combination he,
      hη.trans (by gcongr; exact le_max_left _ _),
      hδ'.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)),
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hB hc
    obtain ⟨δ', he, hδ'⟩ := hs a ha x hx0 h0 h1
      (hxx.trans ((min_le_right _ _).trans (min_le_left _ _))) π le_rfl δ hδ
    exact ⟨η, δ', R, by rw [hF]; linear_combination (n21_p x * cexp (π * I * (2 * a - 1) / x)) * he,
      hη.trans (by gcongr; exact le_max_left _ _),
      hδ'.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
      hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 137 (ii)** of v270, from Theorem 302 and v265 Corollary 132: the statement of
Corollary 136 (with `T_ker`) on `0.05 ≤ a ≤ a₂` for every `a₂ < 1`.

Scope: as `n77_kk_cor137_ii` with `K` replaced by its saddle value `T_ker = n77_mm_Tker a x`
(`n77_mm_thm7_unif`) and the exponentially small `δ₂`, `δ₃` absorbed into `O(|x|)`. Supersedes
`n77_kk_cor137_ii`.
[formalises: v270 Corollary 137 (ii)] -/
theorem n77_mm_cor137_ii {ε₀ a₂ : ℝ} (hε₀ : 0 < ε₀) (ha₂ : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
            n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n77_mm_Tker a x * (1 + δ₃) +
            1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
            n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n21_p x * cexp (π * I * (2 * a - 1) / x) * n77_mm_Tker a x * (1 + δ₂) +
            1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) := by
  obtain ⟨C, x₁, hx₁, h⟩ := n77_kk_cor137_ii hε₀ ha₂
  obtain ⟨C₂, y₂, hy₂, hs⟩ := n77_mm_step (a₁ := 0.05) (a₂ := a₂) (by norm_num) ha₂
    hε₀ Real.pi_pos
  obtain ⟨C₃, y₃, hy₃, hs3⟩ := n77_mm_step (a₁ := 0.05) (a₂ := a₂) (k₀ := 2 * π * (1 - a₂))
    (by norm_num) ha₂ hε₀ (mul_pos (by positivity) (by linarith))
  refine ⟨max C (max C₂ C₃), min x₁ (min y₂ y₃), lt_min hx₁ (lt_min hy₂ hy₃),
    fun a ha x hx0 h0 h1 hxx ↦ ?_⟩
  obtain ⟨hA, hB⟩ := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _))
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hA hc
    obtain ⟨δ', he, hδ'⟩ := hs3 a ha x hx0 h0 h1
      (hxx.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (2 * π * (1 - a)) (by nlinarith [ha.2, Real.pi_pos]) δ hδ
    exact ⟨η, δ', R, by rw [hF]; linear_combination he,
      hη.trans (by gcongr; exact le_max_left _ _),
      hδ'.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)),
      hR.trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := hB hc
    obtain ⟨δ', he, hδ'⟩ := hs a ha x hx0 h0 h1
      (hxx.trans ((min_le_right _ _).trans (min_le_left _ _))) π le_rfl δ hδ
    exact ⟨η, δ', R, by rw [hF]; linear_combination (n21_p x * cexp (π * I * (2 * a - 1) / x)) * he,
      hη.trans (by gcongr; exact le_max_left _ _),
      hδ'.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
      hR.trans (by gcongr; exact le_max_left _ _)⟩

/-- **Corollary 137** of v270: (i) `n77_kk_cor137_i` and (ii) `n77_mm_cor137_ii`.

Scope: as in the parts: `T_grow` in closed form; in (i) `K = O(|x|)` as in the text, in (ii)
`K = T_ker·(1 + O(|x|))` expanded. Supersedes `n77_kk_cor137`.
[formalises: v270 Corollary 137] -/
theorem n77_mm_cor137 :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 2 * π / 9 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)‖ ≤ C * ‖x‖ ∧
      ∃ η R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n76_h_W1 a) x * (1 + η) + 1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
    ∀ {ε₀ a₂ : ℝ}, 0 < ε₀ → a₂ < 1 →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
            n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n77_mm_Tker a x * (1 + δ₃) +
            1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
            n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n21_p x * cexp (π * I * (2 * a - 1) / x) * n77_mm_Tker a x * (1 + δ₂) +
            1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ C * ‖x‖) :=
  ⟨n77_kk_cor137_i, fun hε₀ ha₂ ↦ n77_mm_cor137_ii hε₀ ha₂⟩

end MockTheta.N77
