module

public import MockTheta.N76LT238c
import Mathlib.Tactic

/-!
# v228 Corollary 93: the dual factor law at `q = −1`

For `τ ∈ 𝒰` (`τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`) and `J ≥ 1`, with
`𝔰_J = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + ε′) = K₊` (Theorem 238 (c)):

* (a) `G(i; q) = e₁𝔰_J − o₂K₋`, `G(−i; q) = −o₁𝔰_J + e₂K₋`,
  `𝒪(−q) = ½(1 + i)𝒪(−p)𝔰_J + ½(1 − i)A₃(p)K₋`, `K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ₋)`;
* (b) on `|p| ≤ p₀ < 1`: the expansions of `𝒪(−q)e^{−iV/(2τ)}`, `G(±i; q)e^{−iV/(2τ)}` with the
  factors `½(1 + i)𝒪(−p)`, `e₁(p)`, `−o₁(p)`;
* (c) the lower directions;
* (d) `|G(−i; e^{−τ})| ≤ C(|p|e^{V sin φ/(2|τ|)} + e^{−V sin φ/(2|τ|)}) ≤ Ce^{0.00652/t}`.

`𝒪(−q) = gc 1 (τ − πi)`, `𝒪(−p) = e₁ + i·o₁`, `A₃(p) = e₂ − i·o₂`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.V189 MockTheta.N71

/-- `𝔰_J(τ, ε′) = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + ε′)`. -/
def n76_lx_s (J : ℕ) (τ ε : ℂ) : ℂ :=
  ((√(2 / √3) : ℝ) : ℂ) * cexp (I * Vcl / (2 * τ)) *
    (∑ j ∈ Finset.range J, V190.bP j * τ ^ j + ε)

/-- **Corollary 93 (a)** of v228: for `τ ∈ 𝒰` and `J ≥ 1`, with `𝔰_J` built from the `ε′` of
Theorem 238 (c) (`|ε′| ≤ C_J|τ|^J`): `K₊ = 𝔰_J`, `G(i; q) = e₁𝔰_J − o₂K₋`,
`G(−i; q) = −o₁𝔰_J + e₂K₋`, `𝒪(−q) = ½(1 + i)𝒪(−p)𝔰_J + ½(1 − i)A₃(p)K₋`, and
`K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ₋)`, `|θ₋| ≤ C|τ|`.

Scope: `𝒪(−q) = gc 1 (τ − πi)`, `𝒪(−p) = e₁ + i·o₁`, `A₃(p) = e₂ − i·o₂`; the constants do not
depend on `p`.

[formalises: v228 Corollary 93 (a)] -/
theorem n76_C93a (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C Cm : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ ε θ : ℂ, ‖ε‖ ≤ C * ρ ^ J ∧ ‖θ‖ ≤ Cm * ρ ∧
        n76_Kp (ρ * cexp (φ * I)) = n76_lx_s J (ρ * cexp (φ * I)) ε ∧
        gc I (ρ * cexp (φ * I)) = n76_e1 (ρ * cexp (φ * I)) * n76_lx_s J (ρ * cexp (φ * I)) ε -
          n76_o2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I)) ∧
        gc (-I) (ρ * cexp (φ * I)) =
          -n76_o1 (ρ * cexp (φ * I)) * n76_lx_s J (ρ * cexp (φ * I)) ε +
          n76_e2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I)) ∧
        gc 1 (ρ * cexp (φ * I) - π * I) = (1 + I) / 2 *
            (n76_e1 (ρ * cexp (φ * I)) + I * n76_o1 (ρ * cexp (φ * I))) *
            n76_lx_s J (ρ * cexp (φ * I)) ε +
          (1 - I) / 2 * (n76_e2 (ρ * cexp (φ * I)) - I * n76_o2 (ρ * cexp (φ * I))) *
            n76_Km (ρ * cexp (φ * I)) ∧
        n76_Km (ρ * cexp (φ * I)) = ((√(2 / √3) : ℝ) : ℂ) *
          cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * (1 + θ) := by
  obtain ⟨C, hC⟩ := n76_T238c J hJ
  obtain ⟨Cm, hCm⟩ := n76_T237c
  refine ⟨C, Cm, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨ε, hε, hK⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  obtain ⟨θ, hθ, hθb⟩ := hCm ρ φ hρ hρ2 hφ1 hφ2
  have hτ : 0 < (ρ * cexp (φ * I) : ℂ).re := by
    rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩)
  obtain ⟨-, h1, h2, h3⟩ := n76_C92a_exact hτ
  have hs : n76_Kp (ρ * cexp (φ * I)) = n76_lx_s J (ρ * cexp (φ * I)) ε := hK
  refine ⟨ε, θ, hε, hθb, hs, ?_, ?_, ?_, ?_⟩
  · rw [← hs]; exact h1
  · rw [← hs]; exact h2
  · rw [← hs]; exact h3
  · rw [hθ]

/-! ### The dual series on `|p| ≤ p₀` -/

/-- On `|p| ≤ p₀ < 1` each part of `G(i; p)`, `G(ip; p)` is at most `e^{p₀²/(1−p₀²)²}/(1 − p₀)`. -/
lemma n76_lx_part_le {τ : ℂ} (hτ : 0 < τ.re) {p₀ : ℝ} (hp₀ : p₀ < 1) (hp : ‖n76_p τ‖ ≤ p₀)
    (s : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑' n : ℕ, if P n then n76_dt s τ n else 0‖ ≤
      Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀) := by
  have hp0 := norm_nonneg (n76_p τ)
  have hq : ‖n76_p2 τ‖ ≤ p₀ ^ 2 := by
    rw [← n76_iv_p_sq, norm_pow]; exact pow_le_pow_left₀ hp0 hp 2
  have hq1 : p₀ ^ 2 < 1 := by nlinarith
  set L := Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2)
  have hb : ∀ n, ‖if P n then n76_dt s τ n else 0‖ ≤ L * p₀ ^ n := by
    intro n
    have h1 : ‖if P n then n76_dt s τ n else 0‖ ≤ ‖n76_dt s τ n‖ := by split_ifs <;> simp
    refine h1.trans ((n76_norm_dt_le hτ s n).trans ?_)
    have hq0 := norm_nonneg (n76_p2 τ)
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (pow_le_pow_left₀ (Real.exp_pos _).le
      (by rw [← n76_iv_norm_p_eq]; exact hp) n) (by positivity) (Real.exp_pos _).le
    · have h2 : 0 < 1 - ‖n76_p2 τ‖ := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (1 - p₀ ^ 2) ^ 2 ≤ (1 - ‖n76_p2 τ‖) ^ 2 := by
        gcongr
      calc ‖n76_p2 τ‖ * (1 - p₀ ^ 2) ^ 2 ≤ p₀ ^ 2 * (1 - ‖n76_p2 τ‖) ^ 2 :=
            mul_le_mul hq h3 (by positivity) (by positivity)
        _ = _ := rfl
  have hg : Summable fun n : ℕ ↦ L * p₀ ^ n :=
    (summable_geometric_of_lt_one (hp0.trans hp) hp₀).mul_left L
  calc ‖∑' n : ℕ, if P n then n76_dt s τ n else 0‖
      ≤ ∑' n : ℕ, L * p₀ ^ n := tsum_of_norm_bounded hg.hasSum hb
    _ = L / (1 - p₀) := by rw [tsum_mul_left, tsum_geometric_of_lt_one (hp0.trans hp) hp₀]; ring

lemma n76_lx_bounds {τ : ℂ} (hτ : 0 < τ.re) {p₀ : ℝ} (hp₀ : p₀ < 1) (hp : ‖n76_p τ‖ ≤ p₀) :
    ‖n76_e1 τ‖ ≤ Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀) ∧
    ‖n76_o1 τ‖ ≤ Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀) ∧
    ‖n76_e2 τ‖ ≤ Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀) ∧
    ‖n76_o2 τ‖ ≤ Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀) := by
  have hO : ∀ s, (fun n : ℕ ↦ if Even n then (0 : ℂ) else n76_dt s τ n) =
      fun n ↦ if ¬ Even n then n76_dt s τ n else 0 := fun s ↦ funext fun n ↦ by
    split_ifs <;> rfl
  refine ⟨n76_lx_part_le hτ hp₀ hp 0 _, ?_, n76_lx_part_le hτ hp₀ hp 1 _, ?_⟩
  · rw [n76_o1, hO]; exact n76_lx_part_le hτ hp₀ hp 0 _
  · rw [n76_o2, hO]; exact n76_lx_part_le hτ hp₀ hp 1 _

/-- `|K₋e^{−iV/(2τ)}| ≤ C_J|τ|^J` on `𝒰`. -/
lemma n76_lx_Km_small (J : ℕ) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ‖n76_Km (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I))))‖ ≤ C * ρ ^ J := by
  have hpi := Real.pi_pos
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have hs12 := n76_lp_sin12
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  set a := Vcl * Real.sin (π / 12)
  have ha : 0 < a := by positivity
  refine ⟨|Cb| * (J.factorial / a ^ J), fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  have hKm := hCb ρ φ hρ hρ2 hφ1 hφ2
  have hsin : Real.sin (π / 12) ≤ Real.sin φ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ2.le hφ1
  rw [norm_mul, n76_gt_norm_V hρ]
  calc ‖n76_Km (ρ * cexp (φ * I))‖ * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))
      ≤ (|Cb| * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) *
        Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
        gcongr; exact hKm.trans (by gcongr; exact le_abs_self _)
    _ = |Cb| * Real.exp (-(Vcl * Real.sin φ / ρ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    _ ≤ |Cb| * Real.exp (-(a / ρ)) := by
        gcongr; exact mul_le_mul_of_nonneg_left hsin hV.le
    _ ≤ |Cb| * (J.factorial / a ^ J * ρ ^ J) := by
        gcongr; exact n76_lw_expsmall ha hρ J
    _ = _ := by ring

/-- **Corollary 93 (b)** of v228 (horocycles): for `0 < p₀ < 1`, `J ≥ 1` there is `C(J, p₀)` with:
for `τ ∈ 𝒰` with `|p| ≤ p₀`,
`|𝒪(−e^{−τ})e^{−iV/(2τ)} − ½(1 + i)(2/√3)^{1/2}𝒪(−p)Σ_{j<J} β_jτ^j| ≤ C(J, p₀)|τ|^J`, and the
same for `G(i; q)` with `e₁(p)` and for `G(−i; q)` with `−o₁(p)`.

Scope: `𝒪(−p) = e₁ + i·o₁`; `p₀ > 0` is not needed.

[formalises: v228 Corollary 93 (b)] -/
theorem n76_C93b (J : ℕ) (hJ : 1 ≤ J) {p₀ : ℝ} (hp₀ : p₀ < 1) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ‖n76_p (ρ * cexp (φ * I))‖ ≤ p₀ →
      ‖gc 1 (ρ * cexp (φ * I) - π * I) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
          (1 + I) / 2 * ((√(2 / √3) : ℝ) : ℂ) *
            (n76_e1 (ρ * cexp (φ * I)) + I * n76_o1 (ρ * cexp (φ * I))) *
            ∑ j ∈ Finset.range J, V190.bP j * (ρ * cexp (φ * I)) ^ j‖ ≤ C * ρ ^ J ∧
      ‖gc I (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
          n76_e1 (ρ * cexp (φ * I)) * ((√(2 / √3) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range J, V190.bP j * (ρ * cexp (φ * I)) ^ j‖ ≤ C * ρ ^ J ∧
      ‖gc (-I) (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
          -n76_o1 (ρ * cexp (φ * I)) * ((√(2 / √3) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range J, V190.bP j * (ρ * cexp (φ * I)) ^ j‖ ≤ C * ρ ^ J := by
  have hpi := Real.pi_pos
  obtain ⟨C, Cm, hC⟩ := n76_C93a J hJ
  obtain ⟨Ck, hCk⟩ := n76_lx_Km_small J
  set B := Real.exp (p₀ ^ 2 / (1 - p₀ ^ 2) ^ 2) / (1 - p₀)
  have hB0 : 0 ≤ B := div_nonneg (Real.exp_pos _).le (by linarith)
  set c := √(2 / √3)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set K := 2 * B * (c * |C| + |Ck|)
  refine ⟨K, fun ρ φ hρ hρ2 hφ1 hφ2 hp ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hτr : 0 < τ.re := by
    rw [hτ, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩)
  obtain ⟨ε, θ, hε, -, -, h1, h2, h3, -⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  rw [← hτ] at h1 h2 h3
  have hk := hCk ρ φ hρ hρ2 hφ1 hφ2
  rw [← hτ] at hk
  obtain ⟨be1, bo1, be2, bo2⟩ := n76_lx_bounds hτr hp₀ hp
  set E := cexp (I * Vcl / (2 * τ))
  set E' := cexp (-(I * Vcl) / (2 * τ))
  have hEE : E * E' = 1 := n76_lw_EE τ
  set Sb := ∑ j ∈ Finset.range J, V190.bP j * τ ^ j
  have hsE : n76_lx_s J τ ε * E' = (c : ℂ) * Sb + (c : ℂ) * ε := by
    simp only [n76_lx_s]
    linear_combination ((c : ℂ) * (Sb + ε)) * hEE
  have hεn : ‖(c : ℂ) * ε‖ ≤ c * |C| * ρ ^ J := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, mul_assoc]
    gcongr; exact hε.trans (by gcongr; exact le_abs_self _)
  have hk' : ‖n76_Km τ * E'‖ ≤ |Ck| * ρ ^ J := hk.trans (by gcongr; exact le_abs_self _)
  have hρJ : 0 ≤ ρ ^ J := by positivity
  have hI2 : ‖(1 + I) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num)]
    exact (norm_add_le _ _).trans (by simp; norm_num)
  have hI2' : ‖(1 - I) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num)]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hO : ‖n76_e1 τ + I * n76_o1 τ‖ ≤ 2 * B :=
    (norm_add_le _ _).trans (by rw [norm_mul, norm_I, one_mul]; linarith)
  have hA : ‖n76_e2 τ - I * n76_o2 τ‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by rw [norm_mul, norm_I, one_mul]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, show ((1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * n76_lx_s J τ ε +
        (1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * n76_Km τ) * E' -
        (1 + I) / 2 * (c : ℂ) * (n76_e1 τ + I * n76_o1 τ) * Sb =
        (1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * (n76_lx_s J τ ε * E' - (c : ℂ) * Sb) +
        (1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * (n76_Km τ * E') by ring, hsE,
      add_sub_cancel_left]
    calc _ ≤ ‖(1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * ((c : ℂ) * ε)‖ +
          ‖(1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * (n76_Km τ * E')‖ := norm_add_le _ _
      _ ≤ 1 * (2 * B) * (c * |C| * ρ ^ J) + 1 * (2 * B) * (|Ck| * ρ ^ J) := by
          have hB2 : (0 : ℝ) ≤ 1 * (2 * B) := by linarith
          rw [norm_mul ((1 + I) / 2 * _), norm_mul ((1 - I) / 2 * _)]
          refine add_le_add (mul_le_mul ?_ hεn (norm_nonneg _) hB2)
            (mul_le_mul ?_ hk' (norm_nonneg _) hB2)
          · rw [norm_mul]; exact mul_le_mul hI2 hO (norm_nonneg _) zero_le_one
          · rw [norm_mul]; exact mul_le_mul hI2' hA (norm_nonneg _) zero_le_one
      _ = K * ρ ^ J := by simp only [K]; ring
  · rw [h1, show (n76_e1 τ * n76_lx_s J τ ε - n76_o2 τ * n76_Km τ) * E' -
        n76_e1 τ * (c : ℂ) * Sb = n76_e1 τ * (n76_lx_s J τ ε * E' - (c : ℂ) * Sb) -
          n76_o2 τ * (n76_Km τ * E') by ring, hsE, add_sub_cancel_left]
    calc _ ≤ ‖n76_e1 τ * ((c : ℂ) * ε)‖ + ‖n76_o2 τ * (n76_Km τ * E')‖ := norm_sub_le _ _
      _ ≤ B * (c * |C| * ρ ^ J) + B * (|Ck| * ρ ^ J) := by
          rw [norm_mul (n76_e1 τ), norm_mul (n76_o2 τ)]
          exact add_le_add (mul_le_mul be1 hεn (norm_nonneg _) hB0)
            (mul_le_mul bo2 hk' (norm_nonneg _) hB0)
      _ ≤ K * ρ ^ J := by
          simp only [K]
          have : 0 ≤ B * (c * |C| + |Ck|) * ρ ^ J := by positivity
          nlinarith
  · rw [h2, show (-n76_o1 τ * n76_lx_s J τ ε + n76_e2 τ * n76_Km τ) * E' -
        -n76_o1 τ * (c : ℂ) * Sb = -n76_o1 τ * (n76_lx_s J τ ε * E' - (c : ℂ) * Sb) +
          n76_e2 τ * (n76_Km τ * E') by ring, hsE, add_sub_cancel_left]
    calc _ ≤ ‖-n76_o1 τ * ((c : ℂ) * ε)‖ + ‖n76_e2 τ * (n76_Km τ * E')‖ := norm_add_le _ _
      _ ≤ B * (c * |C| * ρ ^ J) + B * (|Ck| * ρ ^ J) := by
          rw [norm_mul (-n76_o1 τ), norm_mul (n76_e2 τ), norm_neg]
          exact add_le_add (mul_le_mul bo1 hεn (norm_nonneg _) hB0)
            (mul_le_mul be2 hk' (norm_nonneg _) hB0)
      _ ≤ K * ρ ^ J := by
          simp only [K]
          have : 0 ≤ B * (c * |C| + |Ck|) * ρ ^ J := by positivity
          nlinarith

/-- **Corollary 93 (c)** of v228 (the lower directions): for `J ≥ 1` there are `C_J`, `C` with:
for `τ = ρe^{−iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`,
`𝒪(−q) = ½(1 − i)𝒪(−p)(2/√3)^{1/2}e^{−iV/(2τ)}(Σ_{j<J} conj(β_j)τ^j + ε) + ½(1 + i)A₃(p)J₁`,
`|ε| ≤ C_J|τ|^J`, with `J₁ = e₁G(i; q) − o₁G(−i; q) = (2/√3)^{1/2}e^{iV/(2τ)}(1 + θ)`,
`|θ| ≤ C|τ|`.

Scope: `J₁` written out (Theorem 237 (d) of v227); `O(·)` made explicit. The proof combines
Theorem 238 (d) and Theorem 237 (d) by `e₁e₂ − o₁o₂ = 1` instead of conjugating (a).

[formalises: v228 Corollary 93 (c)] -/
theorem n76_C93c (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C C₁ : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ ε θ : ℂ, ‖ε‖ ≤ C * ρ ^ J ∧ ‖θ‖ ≤ C₁ * ρ ∧
        gc 1 (ρ * cexp (-(φ * I)) - π * I) = (1 - I) / 2 *
            (n76_e1 (ρ * cexp (-(φ * I))) + I * n76_o1 (ρ * cexp (-(φ * I)))) *
            (((√(2 / √3) : ℝ) : ℂ) * cexp (-(I * Vcl) / (2 * (ρ * cexp (-(φ * I))))) *
              (∑ j ∈ Finset.range J, starRingEnd ℂ (V190.bP j) * (ρ * cexp (-(φ * I))) ^ j +
                ε)) +
          (1 + I) / 2 * (n76_e2 (ρ * cexp (-(φ * I))) - I * n76_o2 (ρ * cexp (-(φ * I)))) *
            (n76_e1 (ρ * cexp (-(φ * I))) * gc I (ρ * cexp (-(φ * I))) -
              n76_o1 (ρ * cexp (-(φ * I))) * gc (-I) (ρ * cexp (-(φ * I)))) ∧
        n76_e1 (ρ * cexp (-(φ * I))) * gc I (ρ * cexp (-(φ * I))) -
            n76_o1 (ρ * cexp (-(φ * I))) * gc (-I) (ρ * cexp (-(φ * I))) =
          ((√(2 / √3) : ℝ) : ℂ) * cexp (I * Vcl / (2 * (ρ * cexp (-(φ * I))))) * (1 + θ) := by
  obtain ⟨C, hC⟩ := n76_T238d J hJ
  obtain ⟨C₁, hC₁⟩ := n76_T237d
  refine ⟨C, C₁, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨ε, hε, hd⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  obtain ⟨θ, hθ, hθb⟩ := hC₁ ρ φ hρ hρ2 hφ1 hφ2
  set τ : ℂ := ρ * cexp (-(φ * I)) with hτ
  have hτr : 0 < τ.re := by
    rw [hτ, re_ofReal_mul, show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩)
  refine ⟨ε, θ, hε, hθb, ?_, hθ⟩
  rw [← hd, gc_sub_pi_I hτr]
  linear_combination (-((1 - I) / 2 * gc (-I) τ + (1 + I) / 2 * gc I τ)) * n76_iv_T31 hτr +
    (-(1 / 2) * (gc (-I) τ * (n76_o1 τ * n76_o2 τ - n76_e2 τ * n76_o1 τ) +
      gc I τ * (n76_o1 τ * n76_o2 τ - n76_e1 τ * n76_o2 τ))) * I_sq

/-! ### The size of the small half -/

/-- `(Vσ/2 − π²)/(1 + σ²) ≤ 0.00652`. -/
lemma n76_lx_quad (σ : ℝ) : Vcl * σ / 2 - π ^ 2 ≤ 0.00652 * (1 + σ ^ 2) := by
  have hV := V210.Vcl_le'
  have hV0 : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have hpi := Real.pi_gt_d6
  have hpi2 : 9.86959 ≤ π ^ 2 := by nlinarith
  nlinarith [sq_nonneg (0.00652 * 2 * σ - Vcl / 2), mul_le_mul hV hV hV0.le (by norm_num)]

/-- **Corollary 93 (d)** of v228 (the size of the small half): there is `C` with: for
`τ = t(1 + iσ)`, `t > 0`, `σ ≥ tan(π/12)`, `|τ| ≤ 1/2`, `|p| ≤ 1/2`:
`|G(−i; e^{−τ})| ≤ C(|p|e^{V sin φ/(2|τ|)} + e^{−V sin φ/(2|τ|)}) ≤ Ce^{0.00652/t}`.

Scope: `V sin φ/(2|τ|)` written as `Vσ/(2t(1 + σ²))`; `|τ| ≤ 1/2` as `t√(1 + σ²) ≤ 1/2`. The
equivalent statement for `g_i` at `σ ≤ −tan(π/12)` (by conjugation) is `n76_C93d_full`.

[formalises: v228 Corollary 93 (d, the bound for G(−i; q))] -/
theorem n76_C93d : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → Real.tan (π / 12) ≤ σ →
    t * √(1 + σ ^ 2) ≤ 1 / 2 → ‖n76_p (n71_tau t σ)‖ ≤ 1 / 2 →
    ‖gc (-I) (n71_tau t σ)‖ ≤ C * (‖n76_p (n71_tau t σ)‖ *
        Real.exp (Vcl * σ / (2 * (t * (1 + σ ^ 2)))) +
      Real.exp (-(Vcl * σ / (2 * (t * (1 + σ ^ 2)))))) ∧
    ‖gc (-I) (n71_tau t σ)‖ ≤ 2 * C * Real.exp (0.00652 / t) := by
  have hpi := Real.pi_pos
  obtain ⟨Cp, hCp⟩ := n76_T238c 1 le_rfl
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  set c := √(2 / √3)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set B := Real.exp ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) ^ 2) / (1 - 1 / 2)
  have hB0 : 0 ≤ B := by positivity
  set K := 4 * c * (‖V190.bP 0‖ + |Cp|) + B * |Cb|
  refine ⟨K, fun t σ ht hσ h hp ↦ ?_⟩
  obtain ⟨hn0, hn2, ha1, ha2, hpol⟩ := n76_iv_polar ht hσ h
  set τ := n71_tau t σ with hτdef
  set ρ := ‖τ‖
  set φ := arg τ
  have hτr : 0 < τ.re := by rw [hτdef, n76_iv_tau_re]; exact ht
  have hp0 := norm_nonneg (n76_p τ)
  -- `K₊` and `K₋`
  obtain ⟨ε, hε, hK⟩ := hCp ρ φ hn0 hn2 ha1 ha2
  rw [← hpol] at hK
  have hKm := hCb ρ φ hn0 hn2 ha1 ha2
  rw [← n76_gt_norm_V hn0, ← hpol] at hKm
  set x := Vcl * σ / (2 * (t * (1 + σ ^ 2)))
  have hE : ‖cexp (I * Vcl / (2 * τ))‖ = Real.exp x := by
    rw [hτdef, n76_iv_norm_E ht]
  have hE' : ‖cexp (-(I * Vcl) / (2 * τ))‖ = Real.exp (-x) := by
    rw [show -(I * Vcl) / (2 * τ) = I * ((-Vcl : ℝ) : ℂ) / (2 * n71_tau t σ) by
      rw [hτdef]; push_cast; ring, n76_iv_norm_E ht]
    congr 1; simp only [x]; ring
  have hKp : ‖n76_Kp τ‖ ≤ c * (‖V190.bP 0‖ + |Cp|) * Real.exp x := by
    rw [hK, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, hE]
    have h1 : ‖∑ j ∈ Finset.range 1, V190.bP j * τ ^ j + ε‖ ≤ ‖V190.bP 0‖ + |Cp| := by
      simp only [Finset.sum_range_one, pow_zero, mul_one]
      refine (norm_add_le _ _).trans (add_le_add le_rfl (hε.trans ?_))
      rw [pow_one]
      calc Cp * ρ ≤ |Cp| * ρ := by gcongr; exact le_abs_self _
        _ ≤ |Cp| * 1 := by gcongr; linarith
        _ = |Cp| := mul_one _
    calc c * Real.exp x * ‖∑ j ∈ Finset.range 1, V190.bP j * τ ^ j + ε‖
        ≤ c * Real.exp x * (‖V190.bP 0‖ + |Cp|) := by gcongr
      _ = _ := by ring
  have hKm' : ‖n76_Km τ‖ ≤ |Cb| * Real.exp (-x) := by
    rw [← hE']; exact hKm.trans (by gcongr; exact le_abs_self _)
  -- `o₁` and `e₂`
  have ht1 : n76_dt 0 τ 1 = I * n76_p τ / (1 - n76_p τ ^ 2) := by
    rw [n76_dt, n76_iv_p_sq, pochQ]
    simp only [pow_one, Finset.range_one, Finset.prod_singleton, zero_add, n76_p]
    congr 2
    · push_cast; ring_nf
  have hd1 : ‖n76_dt 0 τ 1‖ ≤ 4 / 3 * ‖n76_p τ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (n76_p τ ^ 2)
    rw [norm_one, norm_pow] at h
    rw [ht1, norm_div, norm_mul, norm_I, one_mul, div_le_iff₀ (by nlinarith)]
    nlinarith
  obtain ⟨-, -, -, -, -, ho1⟩ := n76_iv_bounds hτr hp
  have hp6 : ‖n76_p τ‖ ^ 6 ≤ ‖n76_p τ‖ := by
    have : ‖n76_p τ‖ ^ 5 ≤ 1 := pow_le_one₀ hp0 (by linarith)
    nlinarith [pow_succ (‖n76_p τ‖) 5]
  have ho1' : ‖n76_o1 τ‖ ≤ 4 * ‖n76_p τ‖ := by
    have h := norm_sub_norm_le (n76_o1 τ) (n76_dt 0 τ 1)
    linarith
  have he2 : ‖n76_e2 τ‖ ≤ B := (n76_lx_bounds hτr (by norm_num) hp).2.2.1
  -- the bound
  have hG : gc (-I) τ = -n76_o1 τ * n76_Kp τ + n76_e2 τ * n76_Km τ :=
    (n76_C92a_exact hτr).2.2.1
  have hb1 : ‖gc (-I) τ‖ ≤ K * (‖n76_p τ‖ * Real.exp x + Real.exp (-x)) := by
    rw [hG]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg]
    calc ‖n76_o1 τ‖ * ‖n76_Kp τ‖ + ‖n76_e2 τ‖ * ‖n76_Km τ‖
        ≤ (4 * ‖n76_p τ‖) * (c * (‖V190.bP 0‖ + |Cp|) * Real.exp x) +
          B * (|Cb| * Real.exp (-x)) := by gcongr
      _ ≤ K * (‖n76_p τ‖ * Real.exp x + Real.exp (-x)) := by
          simp only [K]
          have h1 : 0 ≤ 4 * c * (‖V190.bP 0‖ + |Cp|) * Real.exp (-x) := by positivity
          have h2 : 0 ≤ B * |Cb| * (‖n76_p τ‖ * Real.exp x) := by positivity
          nlinarith
  refine ⟨hb1, hb1.trans ?_⟩
  have hK0 : 0 ≤ K := by positivity
  have hs : 0 < 1 + σ ^ 2 := by positivity
  have h1 : ‖n76_p τ‖ * Real.exp x ≤ Real.exp (0.00652 / t) := by
    rw [hτdef, n76_iv_norm_p_tau ht, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [x]
    rw [show -(π ^ 2 / (t * (1 + σ ^ 2))) + Vcl * σ / (2 * (t * (1 + σ ^ 2))) =
      (Vcl * σ / 2 - π ^ 2) / (1 + σ ^ 2) / t by field_simp; ring]
    gcongr
    rw [div_le_iff₀ hs]
    exact n76_lx_quad σ
  have h2 : Real.exp (-x) ≤ Real.exp (0.00652 / t) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ x := by
      have hσ0 : 0 ≤ σ :=
        (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith)).trans hσ
      have hV0 : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
      positivity
    have : 0 ≤ 0.00652 / t := by positivity
    linarith
  calc K * (‖n76_p τ‖ * Real.exp x + Real.exp (-x))
      ≤ K * (Real.exp (0.00652 / t) + Real.exp (0.00652 / t)) := by gcongr
    _ = 2 * K * Real.exp (0.00652 / t) := by ring

/-- `|p|` is invariant under `τ ↦ τ̄`. -/
lemma n76_lx_norm_p_conj (τ : ℂ) : ‖n76_p (starRingEnd ℂ τ)‖ = ‖n76_p τ‖ := by
  have h : n76_p (starRingEnd ℂ τ) = starRingEnd ℂ (n76_p τ) := by
    simp only [n76_p, ← Complex.exp_conj, map_div₀, map_neg, map_pow, Complex.conj_ofReal]
  rw [h, Complex.norm_conj]

/-- **Corollary 93 (d)** of v228, with its equivalent form: the bound of `n76_C93d` for
`G(−i; e^{−τ})` at `σ ≥ tan(π/12)`, and `|g_i(τ)| ≤ C·e^{0.00652/t}` for `τ = t(1 + iσ)`,
`σ ≤ −tan(π/12)`, in the same range (`t√(1 + σ²) ≤ 1/2`, `|p| ≤ 1/2`).

Scope: as in `n76_C93d`; `g_i(τ) = gc I τ`, obtained from `n76_C93d` at `τ̄` by
`g_i(τ) = conj g_{−i}(τ̄)` (`V189.gc_conj`).

[formalises: v228 Corollary 93 (d)] -/
theorem n76_C93d_full : type_of% n76_C93d ∧
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → σ ≤ -Real.tan (π / 12) → t * √(1 + σ ^ 2) ≤ 1 / 2 →
      ‖n76_p (n71_tau t σ)‖ ≤ 1 / 2 → ‖gc I (n71_tau t σ)‖ ≤ C * Real.exp (0.00652 / t) := by
  refine ⟨n76_C93d, ?_⟩
  obtain ⟨C, hC⟩ := n76_C93d
  refine ⟨2 * C, fun t σ ht hσ h hp ↦ ?_⟩
  have hc : gc I (n71_tau t σ) = starRingEnd ℂ (gc (-I) (n71_tau t (-σ))) := by
    rw [← gc_conj, map_neg, Complex.conj_I, neg_neg, n76_iv_conj_tau]
  have hp' : ‖n76_p (n71_tau t (-σ))‖ ≤ 1 / 2 := by
    rw [← n76_lx_norm_p_conj, n76_iv_conj_tau]; exact hp
  have h' : t * √(1 + (-σ) ^ 2) ≤ 1 / 2 := by rwa [neg_sq]
  rw [hc, Complex.norm_conj]
  exact (hC t (-σ) ht (by linarith) h' hp').2

/-- **Corollary 93** of v228 (all parts): (a) the dual factor law on `𝒰`, (b) on horocycles,
(c) the lower directions, (d) the size of the small half.

Scope: as in `n76_C93a`, `n76_C93b`, `n76_C93c`, `n76_C93d_full`.

[formalises: v228 Corollary 93] -/
theorem n76_C93 :
    (∀ J : ℕ, ∀ hJ : 1 ≤ J, type_of% (n76_C93a J hJ)) ∧
    (∀ J : ℕ, ∀ hJ : 1 ≤ J, ∀ p₀ : ℝ, ∀ hp₀ : p₀ < 1, type_of% (n76_C93b J hJ hp₀)) ∧
    (∀ J : ℕ, ∀ hJ : 1 ≤ J, type_of% (n76_C93c J hJ)) ∧ type_of% n76_C93d_full :=
  ⟨n76_C93a, fun J hJ _ hp₀ ↦ n76_C93b J hJ hp₀, n76_C93c, n76_C93d_full⟩

end MockTheta.N76
