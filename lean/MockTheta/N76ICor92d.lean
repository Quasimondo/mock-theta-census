module

public import MockTheta.N76ICor92
public import MockTheta.N71AP267
import Mathlib.Tactic

/-!
# v227 Corollary 92 (b), (c), (d)

(b) from the exact relations of (a) with Theorem 237 (b); (c), (d) from (a), Theorem 237 (c)
and Lemma P267 (b) of v217 (`MockTheta.N71.n71_a_P267b1` with `J = 1`), on the rays
`τ = t(1 + σi)` (`MockTheta.N71.n71_tau`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N71

/-! ### Part (b) -/

lemma n76_iv_e1_ge {τ : ℂ} (hτ : 0 < τ.re) (hp : ‖n76_p τ‖ ≤ 1 / 2) :
    41 / 50 ≤ ‖n76_e1 τ‖ := by
  have h := (n76_iv_bounds hτ hp).1
  have h2 := norm_sub_norm_le (1 : ℂ) (1 - n76_e1 τ)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at h2
  norm_num at h ⊢
  linarith

/-- **Corollary 92 (b)** of v227: for `τ = ρe^{iφ}` with `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2` and
`|p| ≤ 1/2`: `|G(−i; q) + (o₁/e₁)G(i; q)|`, `|𝒪(−q) − ½(1 + i)(𝒪(−p)/e₁)G(i; q)|` are at most
`C·e^{−V sin φ/(2ρ)}` and `|G(i; q) − e₁K₊| ≤ C|p|²e^{−V sin φ/(2ρ)}`; the three differences are
`K₋/e₁`, `½(1 − i)K₋/e₁` and `−o₂K₋`, with `K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ)`, `|θ| ≤ Cρ`.
Scope: `τ ∈ 𝒰` is `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2` (as in Theorem 237).
[formalises: v227 Corollary 92 (b)] -/
theorem n76_C92b : ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
    ‖n76_p (ρ * cexp (φ * I))‖ ≤ 1 / 2 →
    (gc (-I) (ρ * cexp (φ * I)) + n76_o1 (ρ * cexp (φ * I)) / n76_e1 (ρ * cexp (φ * I)) *
        gc I (ρ * cexp (φ * I)) = n76_Km (ρ * cexp (φ * I)) / n76_e1 (ρ * cexp (φ * I)) ∧
      ‖gc (-I) (ρ * cexp (φ * I)) + n76_o1 (ρ * cexp (φ * I)) / n76_e1 (ρ * cexp (φ * I)) *
        gc I (ρ * cexp (φ * I))‖ ≤ C * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) ∧
    (gc 1 (ρ * cexp (φ * I) - π * I) - (1 + I) / 2 * ((n76_e1 (ρ * cexp (φ * I)) +
        I * n76_o1 (ρ * cexp (φ * I))) / n76_e1 (ρ * cexp (φ * I))) * gc I (ρ * cexp (φ * I)) =
        (1 - I) / 2 * (n76_Km (ρ * cexp (φ * I)) / n76_e1 (ρ * cexp (φ * I))) ∧
      ‖gc 1 (ρ * cexp (φ * I) - π * I) - (1 + I) / 2 * ((n76_e1 (ρ * cexp (φ * I)) +
        I * n76_o1 (ρ * cexp (φ * I))) / n76_e1 (ρ * cexp (φ * I))) * gc I (ρ * cexp (φ * I))‖ ≤
        C * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) ∧
    (gc I (ρ * cexp (φ * I)) - n76_e1 (ρ * cexp (φ * I)) * n76_Kp (ρ * cexp (φ * I)) =
        -(n76_o2 (ρ * cexp (φ * I)) * n76_Km (ρ * cexp (φ * I))) ∧
      ‖gc I (ρ * cexp (φ * I)) - n76_e1 (ρ * cexp (φ * I)) * n76_Kp (ρ * cexp (φ * I))‖ ≤
        C * ‖n76_p (ρ * cexp (φ * I))‖ ^ 2 * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) ∧
    ∃ θ : ℂ, n76_Km (ρ * cexp (φ * I)) = (Real.sqrt (2 / Real.sqrt 3) : ℂ) *
      cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * (1 + θ) ∧ ‖θ‖ ≤ C * ρ := by
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  obtain ⟨Cc, hCc⟩ := n76_T237c
  refine ⟨max (2 * Cb) (max Cc 0), fun ρ φ hρ hρ2 hφ1 hφ2 hp ↦ ?_⟩
  set τ := (ρ : ℂ) * cexp (φ * I) with hτdef
  have hτ : 0 < τ.re := by
    rw [hτdef, re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_pos hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩)
  have he := n76_iv_e1_ge hτ hp
  have he0 : n76_e1 τ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he; norm_num at he
  obtain ⟨h1, h2, h3⟩ := (n76_C92a_exact hτ).1 he0
  obtain ⟨hG, -⟩ := (n76_C92a_exact hτ).2
  have hb := hCb ρ φ hρ hρ2 hφ1 hφ2
  have hX : 0 ≤ Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := (Real.exp_pos _).le
  have hKe : ‖n76_Km τ / n76_e1 τ‖ ≤ 2 * Cb * Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    have hK0 := (norm_nonneg _).trans hb
    nlinarith
  have hmax : 2 * Cb ≤ max (2 * Cb) (max Cc 0) := le_max_left _ _
  have hKe' : ‖n76_Km τ / n76_e1 τ‖ ≤
      max (2 * Cb) (max Cc 0) * Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) :=
    hKe.trans (mul_le_mul_of_nonneg_right hmax hX)
  have hs2 : ‖(1 - I) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_one (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one, norm_I]; norm_num
  have eq1 : gc (-I) τ + n76_o1 τ / n76_e1 τ * gc I τ = n76_Km τ / n76_e1 τ := by
    rw [h1]; ring
  refine ⟨⟨eq1, by rw [eq1]; exact hKe'⟩,
    ⟨by rw [h2]; ring, ?_⟩, ⟨by rw [hG]; ring, ?_⟩, ?_⟩
  · rw [h2, add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs2).trans hKe'
  · rw [hG, sub_sub_cancel_left, norm_neg, norm_mul]
    have ho2 := (n76_iv_bounds hτ hp).2.2.2.2.1
    have hb' : ‖n76_Km τ‖ ≤ max (2 * Cb) (max Cc 0) / 2 *
        Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hX)
      have := le_max_left (2 * Cb) (max Cc 0); linarith
    calc ‖n76_o2 τ‖ * ‖n76_Km τ‖ ≤ (12 / 7 * ‖n76_p τ‖ ^ 2) * (max (2 * Cb) (max Cc 0) / 2 *
          Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) :=
          mul_le_mul ho2 hb' (norm_nonneg _) (by positivity)
      _ ≤ max (2 * Cb) (max Cc 0) * ‖n76_p τ‖ ^ 2 * Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
          have h0 : 0 ≤ max (2 * Cb) (max Cc 0) :=
            (le_max_right _ _).trans' (le_max_right Cc 0)
          have : 0 ≤ max (2 * Cb) (max Cc 0) * ‖n76_p τ‖ ^ 2 *
            Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))  := by positivity
          nlinarith
  · obtain ⟨θ, hθ, hθC⟩ := hCc ρ φ hρ hρ2 hφ1 hφ2
    refine ⟨θ, hθ, hθC.trans (mul_le_mul_of_nonneg_right ?_ hρ.le)⟩
    exact (le_max_left Cc 0).trans (le_max_right _ _)

/-! ### Parts (c), (d): the rays `τ = t(1 + σi)` -/

lemma n76_iv_tau_re (t σ : ℝ) : (n71_tau t σ).re = t := by simp [n71_tau]

lemma n76_iv_tau_im (t σ : ℝ) : (n71_tau t σ).im = t * σ := by simp [n71_tau]

lemma n76_iv_re_div {t : ℝ} (ht : 0 < t) (σ : ℝ) (z : ℂ) :
    (z / n71_tau t σ).re = (z.re + z.im * σ) / (t * (1 + σ ^ 2)) := by
  rw [div_re, normSq_apply, n76_iv_tau_re, n76_iv_tau_im]
  have : 0 < 1 + σ ^ 2 := by positivity
  field_simp

lemma n76_iv_norm_tau {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    t ≤ ‖n71_tau t σ‖ ∧ ‖n71_tau t σ‖ = t * √(1 + σ ^ 2) := by
  refine ⟨by have := re_le_norm (n71_tau t σ); rwa [n76_iv_tau_re] at this, ?_⟩
  rw [n71_tau, norm_mul, norm_real, Real.norm_of_nonneg ht.le, norm_def, normSq_apply]
  simp [sq]

lemma n76_iv_exp_le_div {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : Real.exp (-(x / t)) ≤ t / x := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith [Real.add_one_le_exp (x / t)]

lemma n76_iv_norm_p_tau {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    ‖n76_p (n71_tau t σ)‖ = Real.exp (-(π ^ 2 / (t * (1 + σ ^ 2)))) := by
  rw [n76_iv_norm_p_eq, n76_iv_re_div ht, show (π : ℂ) ^ 2 = ((π ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_re, ofReal_im, zero_mul, add_zero]

lemma n76_iv_norm_E {t : ℝ} (ht : 0 < t) (σ : ℝ) (c : ℝ) :
    ‖cexp (I * c / (2 * n71_tau t σ))‖ = Real.exp (c * σ / (2 * (t * (1 + σ ^ 2)))) := by
  rw [norm_exp, show I * c / (2 * n71_tau t σ) = (I * (c / 2 : ℝ)) / n71_tau t σ by push_cast; ring,
    n76_iv_re_div ht]
  simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, mul_im,
    one_mul, zero_add]
  congr 1
  field_simp

/-- The setting of (c), (d): `|p| ≤ 1/π²`, `|e₁| ≥ 41/50`, `|1/e₁ − 1| ≤ 3|p|`,
`|o₁ − ip/(1 − p²)| ≤ 2|p|⁶`, `|o₁| ≤ 4|p|`, `|p| ≤ (1 + σ²)t/π²`. -/
lemma n76_iv_setup {t σ : ℝ} (ht : 0 < t) (h1 : (1 + σ ^ 2) * t ≤ 1) :
    0 < (n71_tau t σ).re ∧ ‖n76_p (n71_tau t σ)‖ ≤ 1 / 2 ∧
    ‖n76_p (n71_tau t σ)‖ ≤ (1 + σ ^ 2) * t / π ^ 2 ∧
    41 / 50 ≤ ‖n76_e1 (n71_tau t σ)‖ ∧ ‖1 / n76_e1 (n71_tau t σ) - 1‖ ≤ 3 * ‖n76_p (n71_tau t σ)‖ ∧
    ‖n76_o1 (n71_tau t σ) - I * n76_p (n71_tau t σ) / (1 - n76_p (n71_tau t σ) ^ 2)‖ ≤
      2 * ‖n76_p (n71_tau t σ)‖ ^ 6 ∧
    ‖n76_o1 (n71_tau t σ)‖ ≤ 4 * ‖n76_p (n71_tau t σ)‖ := by
  set τ := n71_tau t σ with hτdef
  have hτ : 0 < τ.re := by rw [hτdef, n76_iv_tau_re]; exact ht
  have hs : 0 < 1 + σ ^ 2 := by positivity
  have hpi : 2 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpt : ‖n76_p τ‖ ≤ (1 + σ ^ 2) * t / π ^ 2 := by
    rw [hτdef, n76_iv_norm_p_tau ht, mul_comm (1 + σ ^ 2)]
    exact n76_iv_exp_le_div (by positivity) (by positivity)
  have hp : ‖n76_p τ‖ ≤ 1 / 2 := by
    refine hpt.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hp0 := norm_nonneg (n76_p τ)
  obtain ⟨-, -, -, he3, -, ho1⟩ := n76_iv_bounds hτ hp
  have he := n76_iv_e1_ge hτ hp
  have he0 : 0 < ‖n76_e1 τ‖ := by linarith
  have hp3 : ‖n76_p τ‖ ^ 3 ≤ ‖n76_p τ‖ := by
    have : ‖n76_p τ‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hp6 : ‖n76_p τ‖ ^ 6 ≤ ‖n76_p τ‖ := by
    have : ‖n76_p τ‖ ^ 5 ≤ 1 := pow_le_one₀ hp0 (by linarith)
    nlinarith [pow_succ (‖n76_p τ‖) 5]
  have ht1 : n76_dt 0 τ 1 = I * n76_p τ / (1 - n76_p τ ^ 2) := by
    rw [n76_dt, n76_iv_p_sq, pochQ]
    simp only [pow_one, Finset.range_one, Finset.prod_singleton, zero_add, n76_p]
    congr 2
    · push_cast; ring_nf
  have hd1 : ‖n76_dt 0 τ 1‖ ≤ 4 / 3 * ‖n76_p τ‖ := by
    rw [ht1, norm_div, norm_mul, norm_I, one_mul, div_le_iff₀]
    · have h := norm_sub_norm_le (1 : ℂ) (n76_p τ ^ 2)
      rw [norm_one, norm_pow] at h
      nlinarith
    · have h := norm_sub_norm_le (1 : ℂ) (n76_p τ ^ 2)
      rw [norm_one, norm_pow] at h
      nlinarith
  refine ⟨hτ, hp, hpt, he, ?_, ?_, ?_⟩
  · have he0' : n76_e1 τ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he0; exact lt_irrefl _ he0
    rw [show 1 / n76_e1 τ - 1 = (1 - n76_e1 τ) / n76_e1 τ by field_simp, norm_div,
      div_le_iff₀ he0, norm_sub_rev]
    nlinarith
  · rw [← ht1]; linarith [pow_nonneg hp0 6]
  · have h := norm_sub_norm_le (n76_o1 τ) (n76_dt 0 τ 1)
    linarith

lemma n76_iv_polar {t σ : ℝ} (ht : 0 < t) (hσ : Real.tan (π / 12) ≤ σ)
    (h : t * √(1 + σ ^ 2) ≤ 1 / 2) :
    0 < ‖n71_tau t σ‖ ∧ ‖n71_tau t σ‖ ≤ 1 / 2 ∧ π / 12 ≤ arg (n71_tau t σ) ∧
    arg (n71_tau t σ) < π / 2 ∧
    n71_tau t σ = (‖n71_tau t σ‖ : ℂ) * cexp ((arg (n71_tau t σ) : ℂ) * I) := by
  obtain ⟨h1, h2⟩ := n76_iv_norm_tau ht σ
  have hre : 0 < (n71_tau t σ).re := by rw [n76_iv_tau_re]; exact ht
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  refine ⟨by linarith, by linarith, ?_, ha.2, (norm_mul_exp_arg_mul_I _).symm⟩
  by_contra hc
  push_neg at hc
  have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two ha.1 (by linarith [Real.pi_pos]) hc
  rw [tan_arg, n76_iv_tau_re, n76_iv_tau_im, mul_div_cancel_left₀ _ ht.ne'] at this
  linarith

lemma n76_iv_sqrt_le {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- The common choice of `t₀` for (c), (d). -/
lemma n76_iv_t0 {Λ t σ : ℝ} (ht : 0 < t) (ht0 : t ≤ min (1 / 20) (1 / (5 * (1 + Λ ^ 2))))
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ Λ) :
    t ≤ 1 / 20 ∧ √(1 + Λ ^ 2) * t ≤ 1 / 5 ∧ (1 + σ ^ 2) * t ≤ 1 ∧ t * √(1 + σ ^ 2) ≤ 1 / 2 ∧
    1 + σ ^ 2 ≤ 1 + Λ ^ 2 := by
  have hL : 0 < 1 + Λ ^ 2 := by positivity
  have h1 : t ≤ 1 / (5 * (1 + Λ ^ 2)) := ht0.trans (min_le_right _ _)
  have h2 : (1 + Λ ^ 2) * t ≤ 1 / 5 := by
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hs : 1 + σ ^ 2 ≤ 1 + Λ ^ 2 := by nlinarith
  have hsq : √(1 + Λ ^ 2) * t ≤ 1 / 5 :=
    (mul_le_mul_of_nonneg_right (n76_iv_sqrt_le (by nlinarith)) ht.le).trans h2
  refine ⟨ht0.trans (min_le_left _ _), hsq, by nlinarith, ?_, hs⟩
  have := mul_le_mul_of_nonneg_right (n76_iv_sqrt_le (by nlinarith : (1 : ℝ) ≤ 1 + σ ^ 2)) ht.le
  nlinarith

lemma n76_iv_Ep_Em {τ : ℂ} :
    cexp (I * Vcl / (2 * τ)) * cexp (-(I * Vcl) / (2 * τ)) = 1 := by
  rw [← Complex.exp_add, show I * Vcl / (2 * τ) + -(I * Vcl) / (2 * τ) = 0 by ring, exp_zero]

lemma n76_iv_gcI {Cp t σ : ℝ} {ε : ℂ} (hε : ‖ε‖ ≤ Cp * ‖n71_tau t σ‖ ^ 1)
    (hg : gc I (n71_tau t σ) = cexp (I * Vcl / (2 * n71_tau t σ)) *
      (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ Finset.range 1, V190.bP j * n71_tau t σ ^ j + ε))) :
    gc I (n71_tau t σ) = cexp (I * Vcl / (2 * n71_tau t σ)) *
      (((√(2 / √3) : ℝ) : ℂ) * (1 + ε)) ∧ ‖ε‖ ≤ Cp * ‖n71_tau t σ‖ := by
  simp only [Finset.sum_range_one, V190.bP_zero, pow_zero, mul_one] at hg
  exact ⟨hg, by rwa [pow_one] at hε⟩

lemma n76_iv_conj_tau (t σ : ℝ) : starRingEnd ℂ (n71_tau t (-σ)) = n71_tau t σ := by
  simp only [n71_tau, map_mul, conj_ofReal, map_add, map_one, conj_I, ofReal_neg, map_neg]
  ring

/-- **Corollary 92 (c)** of v227: let `Λ₁ < π²/V`. There are `t₀ > 0`, `C` with: for
`0 < t ≤ t₀`, `τ = t(1 + σi)` and `tan(π/12) ≤ σ ≤ Λ₁`,
`G(−i; e^{−τ}) = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + ε)`, `|ε| ≤ C|τ|`; and for
`−Λ₁ ≤ σ ≤ −tan(π/12)`, `g_i(τ) = (2/√3)^{1/2}e^{iV/(2τ)}(1 + ε)`, `|ε| ≤ C|τ|`.
Scope: `t₀ = min(1/20, 1/(5(1 + Λ₁²)))`; the text's lower bound `tan(π/12) < Λ₁` is not needed.
[formalises: v227 Corollary 92 (c)] -/
theorem n76_C92c (Λ₁ : ℝ) (hΛ : Λ₁ < π ^ 2 / Vcl) :
    ∃ t₀ > 0, ∃ C : ℝ, (∀ t σ : ℝ, 0 < t → t ≤ t₀ → Real.tan (π / 12) ≤ σ → σ ≤ Λ₁ →
      ∃ ε : ℂ, gc (-I) (n71_tau t σ) = ((√(2 / √3) : ℝ) : ℂ) *
        cexp (-(I * Vcl) / (2 * n71_tau t σ)) * (1 + ε) ∧ ‖ε‖ ≤ C * ‖n71_tau t σ‖) ∧
    (∀ t σ : ℝ, 0 < t → t ≤ t₀ → -Λ₁ ≤ σ → σ ≤ -Real.tan (π / 12) →
      ∃ ε : ℂ, gc I (n71_tau t σ) = ((√(2 / √3) : ℝ) : ℂ) *
        cexp (I * Vcl / (2 * n71_tau t σ)) * (1 + ε) ∧ ‖ε‖ ≤ C * ‖n71_tau t σ‖) := by
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have htan : 0 < Real.tan (π / 12) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨Cp, hCp⟩ := n71_a_P267b1 Λ₁ 1
  obtain ⟨Cc, hCc⟩ := n76_T237c
  have hL : 0 < 1 + Λ₁ ^ 2 := by positivity
  have hVL : 0 < π ^ 2 - Vcl * Λ₁ := by
    rw [lt_div_iff₀ hV] at hΛ; linarith
  set a := (π ^ 2 - Vcl * Λ₁) / (1 + Λ₁ ^ 2) with ha
  have ha0 : 0 < a := div_pos hVL hL
  set C := 50 / 41 * |Cc| + 3 * (1 + Λ₁ ^ 2) / π ^ 2 + 50 / 41 * 4 * (1 + |Cp| / 2) / a with hCdef
  have main : ∀ t σ : ℝ, 0 < t → t ≤ min (1 / 20) (1 / (5 * (1 + Λ₁ ^ 2))) →
      Real.tan (π / 12) ≤ σ → σ ≤ Λ₁ →
      ∃ ε : ℂ, gc (-I) (n71_tau t σ) = ((√(2 / √3) : ℝ) : ℂ) *
        cexp (-(I * Vcl) / (2 * n71_tau t σ)) * (1 + ε) ∧ ‖ε‖ ≤ C * ‖n71_tau t σ‖ := by
    intro t σ ht ht0 hσ1 hσ2
    have hσ0 : 0 ≤ σ := htan.le.trans hσ1
    obtain ⟨h20, h5, h1, h12, hs⟩ := n76_iv_t0 ht ht0 hσ0 hσ2
    obtain ⟨hτ, hp, hpt, he, he1, -, ho1⟩ := n76_iv_setup ht h1
    obtain ⟨hρ0, hρ, hφ1, hφ2, hpol⟩ := n76_iv_polar ht hσ1 h12
    obtain ⟨ε', hε'1, hε'2⟩ := hCp t σ ht h20 h5 hσ0 hσ2
    obtain ⟨hg, hε'⟩ := n76_iv_gcI hε'1 hε'2
    obtain ⟨θ, hθ, hθC⟩ := hCc ‖n71_tau t σ‖ (arg (n71_tau t σ)) hρ0 hρ hφ1 hφ2
    rw [← hpol] at hθ
    obtain ⟨htτ, -⟩ := n76_iv_norm_tau ht σ
    have hE : ‖n76_p (n71_tau t σ)‖ * ‖cexp (I * Vcl / (2 * n71_tau t σ))‖ ^ 2 ≤
        ‖n71_tau t σ‖ / a := by
      rw [n76_iv_norm_p_tau ht, n76_iv_norm_E ht, ← Real.exp_nat_mul, ← Real.exp_add]
      refine le_trans ?_ ((n76_iv_exp_le_div ha0 ht).trans
        (div_le_div_of_nonneg_right htτ ha0.le))
      refine Real.exp_le_exp.2 ?_
      have hs0 : 0 < 1 + σ ^ 2 := by positivity
      have key : a ≤ (π ^ 2 - Vcl * σ) / (1 + σ ^ 2) := by
        rw [ha]
        exact div_le_div₀ (by nlinarith) (by nlinarith) hs0 hs
      have : a / t ≤ (π ^ 2 - Vcl * σ) / (1 + σ ^ 2) / t := div_le_div_of_nonneg_right key ht.le
      have e : -(π ^ 2 / (t * (1 + σ ^ 2))) + ((2 : ℕ) : ℝ) * (Vcl * σ / (2 * (t * (1 + σ ^ 2))))
          = -((π ^ 2 - Vcl * σ) / (1 + σ ^ 2) / t) := by
        field_simp; ring
      rw [e]; linarith
    have hEE : cexp (I * Vcl / (2 * n71_tau t σ)) * cexp (-(I * Vcl) / (2 * n71_tau t σ)) = 1 :=
      n76_iv_Ep_Em
    have hB' : 3 * ‖n76_p (n71_tau t σ)‖ ≤ 3 * (1 + Λ₁ ^ 2) / π ^ 2 * ‖n71_tau t σ‖ := by
      have : (1 + σ ^ 2) * t / π ^ 2 ≤ (1 + Λ₁ ^ 2) / π ^ 2 * ‖n71_tau t σ‖ := by
        rw [div_mul_eq_mul_div]
        gcongr
      have e : 3 * (1 + Λ₁ ^ 2) / π ^ 2 * ‖n71_tau t σ‖ =
        3 * ((1 + Λ₁ ^ 2) / π ^ 2 * ‖n71_tau t σ‖) := by ring
      rw [e]; linarith
    have hexact := (n76_C92a_exact hτ).1
    generalize n71_tau t σ = τ at *
    generalize cexp (I * Vcl / (2 * τ)) = Ep at *
    generalize cexp (-(I * Vcl) / (2 * τ)) = Em at *
    generalize ((√(2 / √3) : ℝ) : ℂ) = A at *
    have hne : n76_e1 τ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he; norm_num at he
    have he0 : 0 < ‖n76_e1 τ‖ := by linarith
    refine ⟨(1 + θ) / n76_e1 τ - 1 - n76_o1 τ / n76_e1 τ * Ep ^ 2 * (1 + ε'), ?_, ?_⟩
    · rw [(hexact hne).1, hg, hθ]
      linear_combination (A * (n76_o1 τ / n76_e1 τ) * (1 + ε') * Ep) * hEE
    · have hτ0 := norm_nonneg τ
      have hA : ‖θ / n76_e1 τ‖ ≤ 50 / 41 * |Cc| * ‖τ‖ := by
        rw [norm_div, div_le_iff₀ he0]
        have : Cc * ‖τ‖ ≤ |Cc| * ‖τ‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hτ0
        have : 0 ≤ |Cc| * ‖τ‖ := by positivity
        nlinarith
      have hB : ‖1 / n76_e1 τ - 1‖ ≤ 3 * (1 + Λ₁ ^ 2) / π ^ 2 * ‖τ‖ := he1.trans hB'
      have hC' : 1 + ‖ε'‖ ≤ 1 + |Cp| / 2 := by
        have : Cp * ‖τ‖ ≤ |Cp| * (1 / 2) :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) hτ0).trans
            (mul_le_mul_of_nonneg_left hρ (abs_nonneg _))
        linarith
      have hD : ‖n76_o1 τ / n76_e1 τ * Ep ^ 2 * (1 + ε')‖ ≤
          50 / 41 * 4 * (1 + |Cp| / 2) / a * ‖τ‖ := by
        rw [norm_mul, norm_mul, norm_div, norm_pow]
        have h1e : 1 / ‖n76_e1 τ‖ ≤ 50 / 41 := by
          rw [div_le_iff₀ he0]; linarith
        have hn1 : ‖1 + ε'‖ ≤ 1 + |Cp| / 2 :=
          (norm_add_le _ _).trans (by rw [norm_one]; exact hC')
        have hX : ‖n76_o1 τ‖ * ‖Ep‖ ^ 2 ≤ 4 * (‖τ‖ / a) := by
          calc ‖n76_o1 τ‖ * ‖Ep‖ ^ 2 ≤ 4 * ‖n76_p τ‖ * ‖Ep‖ ^ 2 :=
                mul_le_mul_of_nonneg_right ho1 (by positivity)
            _ = 4 * (‖n76_p τ‖ * ‖Ep‖ ^ 2) := by ring
            _ ≤ 4 * (‖τ‖ / a) := by linarith
        calc ‖n76_o1 τ‖ / ‖n76_e1 τ‖ * ‖Ep‖ ^ 2 * ‖1 + ε'‖
            = 1 / ‖n76_e1 τ‖ * (‖n76_o1 τ‖ * ‖Ep‖ ^ 2) * ‖1 + ε'‖ := by ring
          _ ≤ 50 / 41 * (4 * (‖τ‖ / a)) * (1 + |Cp| / 2) :=
            mul_le_mul (mul_le_mul h1e hX (by positivity) (by norm_num)) hn1 (norm_nonneg _)
              (by positivity)
          _ = 50 / 41 * 4 * (1 + |Cp| / 2) / a * ‖τ‖ := by ring
      calc ‖(1 + θ) / n76_e1 τ - 1 - n76_o1 τ / n76_e1 τ * Ep ^ 2 * (1 + ε')‖
          ≤ ‖θ / n76_e1 τ‖ + ‖1 / n76_e1 τ - 1‖ + ‖n76_o1 τ / n76_e1 τ * Ep ^ 2 * (1 + ε')‖ := by
            rw [show (1 + θ) / n76_e1 τ - 1 - n76_o1 τ / n76_e1 τ * Ep ^ 2 * (1 + ε') =
              θ / n76_e1 τ + (1 / n76_e1 τ - 1) - n76_o1 τ / n76_e1 τ * Ep ^ 2 * (1 + ε') by ring]
            exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ C * ‖τ‖ := by
            have := add_le_add (add_le_add hA hB) hD
            rw [hCdef]; linarith
  refine ⟨min (1 / 20) (1 / (5 * (1 + Λ₁ ^ 2))), lt_min (by norm_num) (by positivity), C,
    main, fun t σ ht ht0 hσ1 hσ2 ↦ ?_⟩
  obtain ⟨ε, hε, hεC⟩ := main t (-σ) ht ht0 (by linarith) (by linarith)
  refine ⟨starRingEnd ℂ ε, ?_, ?_⟩
  · have h := congrArg (starRingEnd ℂ) hε
    rw [← gc_conj, n76_iv_conj_tau, map_neg, conj_I, neg_neg] at h
    rw [h, map_mul, map_mul, ← Complex.exp_conj, conj_ofReal, map_add, map_one]
    congr 3
    rw [map_div₀, map_neg, map_mul, map_mul, conj_I, conj_ofReal, n76_iv_conj_tau, map_ofNat]
    ring
  · rw [Complex.norm_conj]
    have e : ‖n71_tau t (-σ)‖ = ‖n71_tau t σ‖ := by
      rw [(n76_iv_norm_tau ht _).2, (n76_iv_norm_tau ht _).2, neg_sq]
    rwa [e] at hεC

lemma n76_iv_tan_lt : Real.tan (π / 12) < π ^ 2 / Vcl := by
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have h1 : Real.tan (π / 12) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2 : 1 < π ^ 2 / Vcl := by
    rw [lt_div_iff₀ hV]; nlinarith [Real.pi_gt_three, V210.Vcl_le]
  linarith

/-- **Corollary 92 (d)** of v227: let `π²/V < Λ₂` and `Λ` real. There are `t₀ > 0`, `C` with:
for `0 < t ≤ t₀`, `τ = t(1 + σi)` and `Λ₂ ≤ σ ≤ Λ`,
`G(−i; e^{−τ}) = −i·p·(2/√3)^{1/2}e^{iV/(2τ)}(1 + ε)`, `|ε| ≤ C|τ|`, `p = e^{−π²/τ}`.
Scope: `t₀ = min(1/20, 1/(5(1 + Λ²)))`; the text's `Λ₂ < Λ` is not needed.
[formalises: v227 Corollary 92 (d)] -/
theorem n76_C92d (Λ₂ Λ : ℝ) (hΛ₂ : π ^ 2 / Vcl < Λ₂) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → Λ₂ ≤ σ → σ ≤ Λ →
      ∃ ε : ℂ, gc (-I) (n71_tau t σ) = -I * n76_p (n71_tau t σ) * ((√(2 / √3) : ℝ) : ℂ) *
        cexp (I * Vcl / (2 * n71_tau t σ)) * (1 + ε) ∧ ‖ε‖ ≤ C * ‖n71_tau t σ‖ := by
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have htan := n76_iv_tan_lt
  obtain ⟨Cp, hCp⟩ := n71_a_P267b1 Λ 1
  obtain ⟨Cc, hCc⟩ := n76_T237c
  have hL : 0 < 1 + Λ ^ 2 := by positivity
  have hVL : 0 < Vcl * Λ₂ - π ^ 2 := by
    rw [div_lt_iff₀ hV] at hΛ₂; linarith
  set a := (Vcl * Λ₂ - π ^ 2) / (1 + Λ ^ 2) with ha
  have ha0 : 0 < a := div_pos hVL hL
  set C := (1 + |Cc| / 2) * (50 / 41) / a + 7 * (1 + Λ ^ 2) / π ^ 2 + 5 * |Cp| with hCdef
  refine ⟨min (1 / 20) (1 / (5 * (1 + Λ ^ 2))), lt_min (by norm_num) (by positivity), C,
    fun t σ ht ht0 hσ1 hσ2 ↦ ?_⟩
  have hσ0 : 0 ≤ σ := by
    have : 0 < π ^ 2 / Vcl := by positivity
    linarith
  obtain ⟨h20, h5, h1, h12, hs⟩ := n76_iv_t0 ht ht0 hσ0 hσ2
  obtain ⟨hτ, hp, hpt, he, -, ho1r, -⟩ := n76_iv_setup ht h1
  have he3 := (n76_iv_bounds hτ hp).2.2.2.1
  obtain ⟨hρ0, hρ, hφ1, hφ2, hpol⟩ := n76_iv_polar ht (by linarith) h12
  obtain ⟨ε', hε'1, hε'2⟩ := hCp t σ ht h20 h5 hσ0 hσ2
  obtain ⟨hg, hε'⟩ := n76_iv_gcI hε'1 hε'2
  obtain ⟨θ, hθ, hθC⟩ := hCc ‖n71_tau t σ‖ (arg (n71_tau t σ)) hρ0 hρ hφ1 hφ2
  rw [← hpol] at hθ
  obtain ⟨htτ, -⟩ := n76_iv_norm_tau ht σ
  have hE : ‖cexp (-(I * Vcl) / (2 * n71_tau t σ))‖ ≤ ‖n71_tau t σ‖ / a *
      (‖n76_p (n71_tau t σ)‖ * ‖cexp (I * Vcl / (2 * n71_tau t σ))‖) := by
    rw [show -(I * Vcl) / (2 * n71_tau t σ) = I * ((-Vcl : ℝ) : ℂ) / (2 * n71_tau t σ) by
      push_cast; ring, n76_iv_norm_p_tau ht, n76_iv_norm_E ht, n76_iv_norm_E ht,
      ← Real.exp_add]
    have hs0 : 0 < 1 + σ ^ 2 := by positivity
    have e : -Vcl * σ / (2 * (t * (1 + σ ^ 2))) = -((Vcl * σ - π ^ 2) / (1 + σ ^ 2) / t) +
        (-(π ^ 2 / (t * (1 + σ ^ 2))) + Vcl * σ / (2 * (t * (1 + σ ^ 2)))) := by
      field_simp; ring
    rw [e, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine le_trans ?_ ((n76_iv_exp_le_div ha0 ht).trans (div_le_div_of_nonneg_right htτ ha0.le))
    refine Real.exp_le_exp.2 ?_
    have key : a ≤ (Vcl * σ - π ^ 2) / (1 + σ ^ 2) := by
      rw [ha]
      exact div_le_div₀ (by nlinarith) (by nlinarith) hs0 hs
    have : a / t ≤ (Vcl * σ - π ^ 2) / (1 + σ ^ 2) / t := div_le_div_of_nonneg_right key ht.le
    linarith
  have hEE : cexp (I * Vcl / (2 * n71_tau t σ)) * cexp (-(I * Vcl) / (2 * n71_tau t σ)) = 1 :=
    n76_iv_Ep_Em
  have hpτ : ‖n76_p (n71_tau t σ)‖ ≤ (1 + Λ ^ 2) / π ^ 2 * ‖n71_tau t σ‖ := by
    refine hpt.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
  have hp0 : n76_p (n71_tau t σ) ≠ 0 := Complex.exp_ne_zero _
  have hexact := (n76_C92a_exact hτ).1
  generalize n71_tau t σ = τ at *
  generalize n76_p τ = P at *
  generalize cexp (I * Vcl / (2 * τ)) = Ep at *
  generalize cexp (-(I * Vcl) / (2 * τ)) = Em at *
  generalize ((√(2 / √3) : ℝ) : ℂ) = A at *
  have hne : n76_e1 τ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he; norm_num at he
  have he0 : 0 < ‖n76_e1 τ‖ := by linarith
  have hEp : Ep ≠ 0 := left_ne_zero_of_mul_eq_one hEE
  have hP : 0 < ‖P‖ := norm_pos_iff.2 hp0
  set w := n76_o1 τ / (n76_e1 τ * I * P) with hw
  refine ⟨(1 + θ) * Em / (n76_e1 τ * (-I * P) * Ep) + w * (1 + ε') - 1, ?_, ?_⟩
  · rw [(hexact hne).1, hg, hθ, hw]
    field_simp
    ring
  · have hτ0 := norm_nonneg τ
    have h1e : 1 / ‖n76_e1 τ‖ ≤ 50 / 41 := by
      rw [div_le_iff₀ he0]; linarith
    -- the first term
    have hT1 : ‖(1 + θ) * Em / (n76_e1 τ * (-I * P) * Ep)‖ ≤
        (1 + |Cc| / 2) * (50 / 41) / a * ‖τ‖ := by
      have hθ' : ‖1 + θ‖ ≤ 1 + |Cc| / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have : Cc * ‖τ‖ ≤ |Cc| * (1 / 2) :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) hτ0).trans
            (mul_le_mul_of_nonneg_left hρ (abs_nonneg _))
        linarith
      have hPE : 0 < ‖P‖ * ‖Ep‖ := mul_pos hP (norm_pos_iff.2 hEp)
      simp only [norm_div, norm_mul, norm_neg, norm_I, one_mul]
      rw [div_le_iff₀ (by positivity)]
      calc ‖1 + θ‖ * ‖Em‖ ≤ (1 + |Cc| / 2) * (‖τ‖ / a * (‖P‖ * ‖Ep‖)) :=
            mul_le_mul hθ' hE (norm_nonneg _) (by positivity)
        _ = (1 / ‖n76_e1 τ‖) * ‖n76_e1 τ‖ * ((1 + |Cc| / 2) * (‖τ‖ / a * (‖P‖ * ‖Ep‖))) := by
            field_simp
        _ ≤ 50 / 41 * ‖n76_e1 τ‖ * ((1 + |Cc| / 2) * (‖τ‖ / a * (‖P‖ * ‖Ep‖))) := by
            gcongr
        _ = (1 + |Cc| / 2) * (50 / 41) / a * ‖τ‖ * (‖n76_e1 τ‖ * ‖P‖ * ‖Ep‖) := by ring
    -- `w − 1` and `w`
    have hP2 : ‖P‖ ≤ 1 / 2 := hp
    have hx2 : ‖P‖ ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ hP.le hP2 2; norm_num at this; linarith
    have hnum : ‖n76_o1 τ - I * P * n76_e1 τ‖ ≤ 5 * ‖P‖ ^ 2 := by
      have hq : 3 / 4 ≤ ‖1 - P ^ 2‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (P ^ 2)
        rw [norm_one, norm_pow] at h
        linarith
      have hq0 : 1 - P ^ 2 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq; norm_num at hq
      have e : n76_o1 τ - I * P * n76_e1 τ = (n76_o1 τ - I * P / (1 - P ^ 2)) +
          I * P * P ^ 2 / (1 - P ^ 2) + I * P * (1 - n76_e1 τ) := by
        field_simp; ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      have hb2 : ‖I * P * P ^ 2 / (1 - P ^ 2)‖ ≤ 4 / 3 * ‖P‖ ^ 3 := by
        rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, norm_pow, div_le_iff₀ (by linarith)]
        have : 0 ≤ ‖P‖ ^ 3 := by positivity
        linarith [mul_le_mul_of_nonneg_left hq this, show ‖P‖ * ‖P‖ ^ 2 = ‖P‖ ^ 3 by ring]
      have hb3 : ‖I * P * (1 - n76_e1 τ)‖ ≤ ‖P‖ * (12 / 7 * ‖P‖ ^ 3) := by
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left he3 hP.le
      have hs2 : 0 ≤ ‖P‖ ^ 2 := by positivity
      have h6 : ‖P‖ ^ 6 ≤ ‖P‖ ^ 2 / 16 := by
        have : ‖P‖ ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hP.le hP2 4
        calc ‖P‖ ^ 6 = ‖P‖ ^ 2 * ‖P‖ ^ 4 := by ring
          _ ≤ ‖P‖ ^ 2 * (1 / 2) ^ 4 := mul_le_mul_of_nonneg_left this hs2
          _ = ‖P‖ ^ 2 / 16 := by ring
      have h3 : ‖P‖ ^ 3 ≤ ‖P‖ ^ 2 / 2 := by
        calc ‖P‖ ^ 3 = ‖P‖ ^ 2 * ‖P‖ := by ring
          _ ≤ ‖P‖ ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hP2 hs2
          _ = ‖P‖ ^ 2 / 2 := by ring
      have h4 : ‖P‖ * ‖P‖ ^ 3 ≤ ‖P‖ ^ 2 / 4 := by
        calc ‖P‖ * ‖P‖ ^ 3 = ‖P‖ ^ 2 * ‖P‖ ^ 2 := by ring
          _ ≤ ‖P‖ ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hx2 hs2
          _ = ‖P‖ ^ 2 / 4 := by ring
      linarith [ho1r, hb2, hb3, h6, h3, h4]
    have hw1 : ‖w - 1‖ ≤ 7 * ‖P‖ := by
      have e : w - 1 = (n76_o1 τ - I * P * n76_e1 τ) / (n76_e1 τ * I * P) := by
        rw [hw]; field_simp
      rw [e, norm_div, norm_mul, norm_mul, norm_I, mul_one, div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left he (sq_nonneg ‖P‖)
      have : 5 * ‖P‖ ^ 2 ≤ 7 * ‖P‖ * (‖n76_e1 τ‖ * ‖P‖) := by
        have e : 7 * ‖P‖ * (‖n76_e1 τ‖ * ‖P‖) = 7 * (‖P‖ ^ 2 * ‖n76_e1 τ‖) := by ring
        rw [e]; linarith only [hm, sq_nonneg ‖P‖]
      linarith only [this, hnum]
    have hwn : ‖w‖ ≤ 5 := by
      have h := norm_sub_norm_le w 1
      rw [norm_one] at h
      linarith only [h, hw1, hP2]
    have hT2 : ‖w * (1 + ε') - 1‖ ≤ 7 * (1 + Λ ^ 2) / π ^ 2 * ‖τ‖ + 5 * |Cp| * ‖τ‖ := by
      rw [show w * (1 + ε') - 1 = (w - 1) + w * ε' by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine hw1.trans ?_
        have e : 7 * (1 + Λ ^ 2) / π ^ 2 * ‖τ‖ = 7 * ((1 + Λ ^ 2) / π ^ 2 * ‖τ‖) := by ring
        rw [e]; linarith only [hw1, hpτ]
      · rw [norm_mul]
        have : ‖ε'‖ ≤ |Cp| * ‖τ‖ :=
          hε'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hτ0)
        calc ‖w‖ * ‖ε'‖ ≤ 5 * (|Cp| * ‖τ‖) := mul_le_mul hwn this (norm_nonneg _) (by norm_num)
          _ = 5 * |Cp| * ‖τ‖ := by ring
    calc ‖(1 + θ) * Em / (n76_e1 τ * (-I * P) * Ep) + w * (1 + ε') - 1‖
        ≤ ‖(1 + θ) * Em / (n76_e1 τ * (-I * P) * Ep)‖ + ‖w * (1 + ε') - 1‖ := by
          rw [add_sub_assoc]; exact norm_add_le _ _
      _ ≤ C * ‖τ‖ := by
          have := add_le_add hT1 hT2
          rw [hCdef]; linarith only [this]

/-- **Corollary 92** of v227, all parts: (a) `n76_C92a`, (b) `n76_C92b`, (c) `n76_C92c` for every
`Λ₁ < π²/V`, (d) `n76_C92d` for every `Λ₂ > π²/V` and every `Λ`.
Scope: see the four parts.
[formalises: v227 Corollary 92] -/
theorem n76_C92 :
    (∀ τ : ℂ, ∀ hτ : 0 < τ.re, type_of% (n76_C92a hτ)) ∧ type_of% n76_C92b ∧
    (∀ Λ₁ : ℝ, ∀ hΛ : Λ₁ < π ^ 2 / Vcl, type_of% (n76_C92c Λ₁ hΛ)) ∧
    (∀ Λ₂ Λ : ℝ, ∀ hΛ : π ^ 2 / Vcl < Λ₂, type_of% (n76_C92d Λ₂ Λ hΛ)) :=
  ⟨fun _ hτ ↦ n76_C92a hτ, n76_C92b, fun Λ₁ hΛ ↦ n76_C92c Λ₁ hΛ,
    fun Λ₂ Λ hΛ ↦ n76_C92d Λ₂ Λ hΛ⟩

end MockTheta.N76
