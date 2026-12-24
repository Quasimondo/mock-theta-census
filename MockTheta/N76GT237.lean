module

public import MockTheta.N76GP291
import Mathlib.Tactic

/-!
# v227 Theorem 237 (a), (b): `K₋` as an integral over `ℒ′`, and its size

Setting as in `MockTheta.N76.n76_P291`: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`,
`e = e^{iφ}`, `u = 7π/6 + λe` on `ℒ′`, `û = u + π/2`, `u_s = 7π/6`; part (a) of Lemma P289 is the
hypothesis on `F` of `n76_P291`.

* `n76_gt_Psi_us`: `Ψ(u_s) = π² − iV/2`, so `p·e^{Ψ(u_s)/τ} = e^{−iV/(2τ)}`.
* `n76_T237a`: `K₋ = −i·p·c₀·∫_{ℒ′}𝔑 = −i·c₀·e^{−iV/(2τ)}·e^{iφ}·∫ 𝔞·𝔅_φ·e^{−𝔣/τ} dλ`
  (Lemmas P288 (c), P291, P289 (b)).
* `n76_T237b`: `|K₋| ≤ C·e^{−V sin φ/(2|τ|)}` with an absolute constant (Lemmas P289 (c),
  P290 (d); `∫e^{−0.1 min(λ², |λ|)/ρ} ≤ (10πρ)^{1/2} + 20ρ`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-- `Ψ(u_s) = π² − iV/2` at the saddle `u_s = 7π/6`. -/
lemma n76_gt_Psi_us : n69_f_Psi (7 * π / 6) = π ^ 2 - Vcl / 2 * I := by
  have e1 : (7 * π / 6 : ℂ) + π / 2 = ((5 * π / 3 : ℝ) : ℂ) := by push_cast; ring
  have hL : n69_f_L ((5 * π / 3 : ℝ) : ℂ) = V210.Li2 (cexp (((5 * π / 3 : ℝ) : ℂ) * I)) := by
    simp only [n69_f_L, ofReal_im, le_refl, ↓reduceIte]
    rw [mul_comm]
  have hpi := Real.pi_pos
  have hc := Cc2_eq (x := 5 * π / 3) (by positivity) (by linarith)
  have hcl : Cl2 (5 * π / 3) = -Cl2 (π / 3) := by
    rw [show 5 * π / 3 = -(π / 3) + 2 * π by ring, Cl2_periodic, Cl2_neg]
  rw [n69_f_Psi, e1, hL, Li2_exp, hc, hcl, V210.Vcl_eq]
  push_cast
  ring

lemma n76_gt_p_exp {ρ φ : ℝ} (hρ : 0 < ρ) :
    n76_p (ρ * cexp (φ * I)) * cexp (n69_f_Psi (7 * π / 6) / (ρ * cexp (φ * I))) =
      cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) := by
  have hτ : (ρ : ℂ) * cexp (φ * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  rw [n76_p, ← Complex.exp_add, n76_gt_Psi_us]
  congr 1
  field_simp
  ring

/-- **Theorem 237 (a)** of v227, given part (a) of Lemma P289: `K₋ = −i·p·c₀·∫_{ℒ′}𝔑 du`, and
`K₋ = −i·c₀·e^{−iV/(2τ)}·e^{iφ}·∫_ℝ 𝔞(λ)𝔅_φ(û(λ))e^{−𝔣(λ)/τ} dλ` with
`𝔞 = e^{iu/2}(1 − z)^{−1/2}`, `𝔣 = Ψ(u_s) − Ψ(u)`.

Scope: `τ = ρe^{iφ}` with `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2` (the region `𝒰`); `K₋ = n76_Km`,
`p = n76_p`, `c₀ = n76_cz0`, `𝔑 = n76_N`, `V = Vcl`, the continued `(1 − z)^{−1/2}` and `Ψ` as in
Lemma P289 (b) (`n76_sq`, `n69_f_Psi`), `𝔅_φ = n48_fB`; part (a) of Lemma P289 (not formalised)
is the hypothesis on `F` of `n76_P291`; the formula for `𝔑` on `ℒ′` is Lemma P289 (b)
(`n76_P289b`).

[formalises: v227 Theorem 237 (a, given Lemma P289 (a))] -/
theorem n76_T237a {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π})
    (hFN : ∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      F u = n76_N (ρ * cexp (φ * I)) u) :
    n76_Km (ρ * cexp (φ * I)) = -I * n76_p (ρ * cexp (φ * I)) * n76_cz0 (ρ * cexp (φ * I)) *
      ∫ l : ℝ, n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) ∧
    n76_Km (ρ * cexp (φ * I)) = -I * n76_cz0 (ρ * cexp (φ * I)) *
      cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * cexp (φ * I) *
      ∫ l : ℝ, cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
        n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        n48_fB (ρ * cexp (φ * I)) φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) /
          (ρ * cexp (φ * I))) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  obtain ⟨-, h291⟩ := n76_P291 hρ hρ2 hφ1 hφ2 hF hFN
  have h1 : n76_Km τ = -I * n76_p τ * n76_cz0 τ *
      ∫ l : ℝ, n76_N τ (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) := by
    rw [n76_P288c hτr, h291]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hFG := n76_gc_FG hρ hφ0 hφ2 hτ hF hFN
  have hae : (fun l : ℝ ↦ n76_N τ (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I)) =ᵐ[volume]
      fun l : ℝ ↦ n76_gc_G ρ φ (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) := by
    filter_upwards [(n76_gc_count hρ hc hτ).ae_notMem volume] with l hl
    rw [← hFN _ hl, hFG]
    rw [show (7 * π / 6 : ℂ) + l * cexp (φ * I) + π / 2 =
      ((5 * π / 3 : ℝ) : ℂ) + (l : ℂ) * cexp (φ * I) by push_cast; ring]
    refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs] <;> linarith
  rw [integral_congr_ae hae]
  have e2 : ∀ l : ℝ, n76_gc_G ρ φ (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) =
      cexp (n69_f_Psi (7 * π / 6) / τ) * ((cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
        n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        n48_fB τ φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ)) *
        cexp (φ * I)) := by
    intro l
    rw [n76_gc_G]
    have : cexp (n69_f_Psi (7 * π / 6 + l * cexp (φ * I)) / τ) =
        cexp (n69_f_Psi (7 * π / 6) / τ) *
          cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  simp_rw [e2]
  rw [integral_const_mul, integral_mul_const]
  have hp := n76_gt_p_exp (φ := φ) hρ
  rw [← hτ] at hp
  rw [← hp]
  ring

/-- `‖e^{−iV/(2τ)}‖ = e^{−V sin φ/(2ρ)}`. -/
lemma n76_gt_norm_V {ρ φ : ℝ} (hρ : 0 < ρ) :
    ‖cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I))))‖ =
      Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
  rw [norm_exp, show -(I * Vcl) / (2 * (ρ * cexp (φ * I))) =
    ((-(Vcl / 2) : ℝ) : ℂ) * (I / (ρ * cexp (φ * I))) by push_cast; ring, re_ofReal_mul,
    n76_gc_re_div hρ rfl]
  simp only [I_re, I_im, zero_mul, one_mul, zero_add]
  congr 1; ring

/-- `‖c₀‖ ≤ (2πρ)^{−1/2}e^{1/16}`. -/
lemma n76_gt_norm_c0 {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ‖n76_cz0 (ρ * cexp (φ * I))‖ ≤ (Real.sqrt (2 * π * ρ))⁻¹ * Real.exp (1 / 16) := by
  have hpi := Real.pi_pos
  rw [n76_cz0, norm_mul]
  have hne : (2 * π * (ρ * cexp (φ * I)) : ℂ) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)) ?_
    exact mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  have hn : ‖(2 * π * (ρ * cexp (φ * I)) : ℂ)‖ = 2 * π * ρ := by
    rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hpi.le]
    simp
  have h1 : ‖(2 * π * (ρ * cexp (φ * I)) : ℂ) ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt (2 * π * ρ))⁻¹ := by
    rw [norm_cpow_of_ne_zero hne, hn]
    simp only [neg_re, div_re, one_re, re_ofNat, neg_im, div_im, one_im, im_ofNat]
    norm_num
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  rw [h1]
  gcongr
  rw [norm_exp]
  have : (ρ * cexp (φ * I) / 8 : ℂ).re = ρ * Real.cos φ / 8 := by
    rw [show (ρ * cexp (φ * I) / 8 : ℂ) = ((ρ / 8 : ℝ) : ℂ) * cexp (φ * I) by push_cast; ring,
      re_ofReal_mul, exp_ofReal_mul_I_re]; ring
  rw [this]
  exact Real.exp_le_exp.2 (by nlinarith [Real.cos_le_one φ])

/-- `∫e^{−0.1·min(λ², |λ|)/ρ} ≤ (10πρ)^{1/2} + 20ρ`, as a bound by an integrable majorant. -/
lemma n76_gt_exp_min_le (ρ l : ℝ) (hρ : 0 < ρ) :
    Real.exp (-(0.1 * min (l ^ 2) |l| / ρ)) ≤
      Real.exp (-(0.1 / ρ) * l ^ 2) + Real.exp (-(0.1 / ρ * |l|)) := by
  rcases min_choice (l ^ 2) |l| with h | h <;> rw [h]
  · have := Real.exp_pos (-(0.1 / ρ * |l|))
    have e : -(0.1 * l ^ 2 / ρ) = -(0.1 / ρ) * l ^ 2 := by ring
    rw [e]; linarith
  · have := Real.exp_pos (-(0.1 / ρ) * l ^ 2)
    have e : -(0.1 * |l| / ρ) = -(0.1 / ρ * |l|) := by ring
    rw [e]; linarith

/-- **Theorem 237 (b)** of v227, given part (a) of Lemma P289: `|K₋(τ)| ≤ C·e^{−V sin φ/(2|τ|)}`
on `𝒰` with an absolute constant `C`.

Scope: as in `n76_T237a`; `C` does not depend on `ρ`, `φ` or on the continuation `F`.

[formalises: v227 Theorem 237 (b, given Lemma P289 (a))] -/
theorem n76_T237b : ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π} →
    (∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      F u = n76_N (ρ * cexp (φ * I)) u) →
    ‖n76_Km (ρ * cexp (φ * I))‖ ≤ C * Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
  have hpi := Real.pi_pos
  set ℓ₀ := π / 3 * Real.sin (π / 12)
  have hℓ₀ : 0 < ℓ₀ := by
    have := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / 12) (by linarith)
    positivity
  set Cl := n76_Cl ℓ₀
  set K₀ := Cl * (1 + Cl / 2)
  refine ⟨23 * Real.exp (1 / 16) * K₀, fun ρ φ hρ hρ2 hφ1 hφ2 F hF hFN ↦ ?_⟩
  have hφ0 : 0 < φ := by linarith
  have hsl : Real.sin (π / 12) ≤ Real.sin φ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ2.le hφ1
  have hℓ : ℓ₀ ≤ π / 3 * Real.sin φ := by simp only [ℓ₀]; gcongr
  have hCl : 0 ≤ Cl := (norm_nonneg _).trans (n76_P289c hρ hρ2 hφ0 hφ2 hℓ₀ hℓ 0).2
  have hK₀ : 0 ≤ K₀ := by positivity
  obtain ⟨-, hK⟩ := n76_T237a hρ hρ2 hφ1 hφ2 hF hFN
  rw [hK]
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set H : ℝ → ℂ := fun l ↦ cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
        n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        n48_fB τ φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ)
  set M : ℝ → ℝ := fun l ↦ K₀ * (Real.exp (-(0.1 / ρ) * l ^ 2) + Real.exp (-(0.1 / ρ * |l|)))
  have hM : Integrable M := by
    have h1 := integrable_exp_neg_mul_sq (b := 0.1 / ρ) (by positivity)
    have h2 := integrable_exp_neg_mul_abs (a := 0.1 / ρ) (by positivity)
    exact (h1.add h2).const_mul K₀
  have hHM : ∀ l : ℝ, ‖H l‖ ≤ M l := by
    intro l
    obtain ⟨hB, hA⟩ := n76_P289c hρ hρ2 hφ0 hφ2 hℓ₀ hℓ l
    have e1 : (7 * π / 6 + l * cexp (φ * I) : ℂ) + π / 2 = 5 * π / 3 + l * cexp (φ * I) := by
      ring
    have e2 : I * (7 * π / 6 + l * cexp (φ * I) : ℂ) / 2 =
        I * ((5 * π / 3 + l * cexp (φ * I)) - π / 2) / 2 := by ring
    simp only [H]
    rw [e1, e2, norm_mul, norm_mul]
    have hBn : ‖n48_fB τ φ (5 * π / 3 + l * cexp (φ * I))‖ ≤ 1 + Cl / 2 := by
      have := norm_sub_norm_le (n48_fB τ φ (5 * π / 3 + l * cexp (φ * I))) 1
      rw [norm_one] at this
      have : Cl * ρ ≤ Cl / 2 := by nlinarith
      linarith
    have hE : ‖cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ)‖
        ≤ Real.exp (-(0.1 / ρ) * l ^ 2) + Real.exp (-(0.1 / ρ * |l|)) := by
      rw [norm_exp]
      refine le_trans (Real.exp_le_exp.2 ?_) (n76_gt_exp_min_le ρ l hρ)
      have e3 : -(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ =
          ((-(1 / ρ) : ℝ) : ℂ) * (cexp (-(φ * I)) * (n69_f_Psi (7 * π / 6) -
            n69_f_Psi (7 * π / 6 + l * cexp (φ * I)))) := by
        rw [hτ, Complex.exp_neg]; push_cast; field_simp
      rw [e3, re_ofReal_mul, ← n69_f_h]
      have := (n69_f_P290 hφ1 hφ2.le).2.2.2 l
      rw [show -(0.1 * min (l ^ 2) |l| / ρ) = -(1 / ρ) * (0.1 * min (l ^ 2) |l|) by ring]
      exact mul_le_mul_of_nonpos_left this (by have : 0 < 1 / ρ := (by positivity); linarith)
    calc ‖cexp (I * (5 * π / 3 + l * cexp (φ * I) - π / 2) / 2) *
          n76_sq (5 * π / 3 + l * cexp (φ * I))‖ *
          ‖n48_fB τ φ (5 * π / 3 + l * cexp (φ * I))‖ *
          ‖cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ)‖
        ≤ Cl * (1 + Cl / 2) * (Real.exp (-(0.1 / ρ) * l ^ 2) + Real.exp (-(0.1 / ρ * |l|))) := by
          gcongr
      _ = M l := by simp only [M, K₀]
  have hint : ‖∫ l : ℝ, H l‖ ≤ K₀ * (Real.sqrt (10 * π * ρ) + 20 * ρ) := by
    refine (norm_integral_le_of_norm_le hM (Eventually.of_forall hHM)).trans_eq ?_
    simp only [M]
    rw [integral_const_mul, integral_add (integrable_exp_neg_mul_sq (by positivity))
      (integrable_exp_neg_mul_abs (by positivity)), integral_gaussian,
      integral_exp_neg_mul_abs (by positivity)]
    congr 2
    · congr 1; field_simp; norm_num
    · field_simp; norm_num
  have hc0 := n76_gt_norm_c0 (φ := φ) hρ hρ2
  have hV := n76_gt_norm_V (φ := φ) hρ
  have hsq : (Real.sqrt (2 * π * ρ))⁻¹ * (Real.sqrt (10 * π * ρ) + 20 * ρ) ≤ 23 := by
    have h2 : 0 < Real.sqrt (2 * π * ρ) := Real.sqrt_pos.2 (by positivity)
    have h10 : Real.sqrt (10 * π * ρ) = Real.sqrt 5 * Real.sqrt (2 * π * ρ) := by
      rw [← Real.sqrt_mul (by norm_num)]; ring_nf
    have h5 : Real.sqrt 5 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hr : ρ ≤ Real.sqrt (2 * π * ρ) := by
      rw [Real.le_sqrt hρ.le (by positivity)]; nlinarith [Real.pi_gt_three]
    rw [h10, mul_add, ← mul_assoc, mul_comm _ (Real.sqrt 5), mul_assoc, inv_mul_cancel₀ h2.ne',
      mul_one]
    have : (Real.sqrt (2 * π * ρ))⁻¹ * (20 * ρ) ≤ 20 := by
      rw [inv_mul_le_iff₀ h2]; linarith
    linarith
  calc ‖-I * n76_cz0 τ * cexp (-(I * Vcl) / (2 * τ)) * cexp (φ * I) * ∫ l : ℝ, H l‖
      = ‖n76_cz0 τ‖ * ‖cexp (-(I * Vcl) / (2 * τ))‖ * ‖∫ l : ℝ, H l‖ := by
        simp only [norm_mul, norm_neg, Complex.norm_I, norm_exp_ofReal_mul_I, one_mul, mul_one]
    _ ≤ (Real.sqrt (2 * π * ρ))⁻¹ * Real.exp (1 / 16) *
        Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) * (K₀ * (Real.sqrt (10 * π * ρ) + 20 * ρ)) := by
        rw [hV]; gcongr
    _ = Real.exp (1 / 16) * K₀ * ((Real.sqrt (2 * π * ρ))⁻¹ * (Real.sqrt (10 * π * ρ) + 20 * ρ)) *
        Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by ring
    _ ≤ Real.exp (1 / 16) * K₀ * 23 * Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by gcongr
    _ = _ := by ring

end MockTheta.N76
