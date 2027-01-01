module

public import MockTheta.N73BT62b
public import MockTheta.N73BT53
public import QSeries.Analytic.QPochhammerJoint
public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic

/-!
# v71 Theorem 62 (f): `W₁(e^{−ε})/ρ₊ → ¼ + E(0)`

For `W₁ = W + E(Z)·s^h`: `Z(R) = Z(P)` and `s^h(R) = ρ₊·s^h(P)` (Lemmas P25, P26 of v67), with
`P = e^{−π²/ε} → 0`, `Z(P) → 0`, `s^h(P) → 1`, and `W(R)/ρ₊ → ¼` by Theorem 62 (b).
-/

@[expose] public section

open Complex Finset Filter Topology QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N26 MockTheta.N27 MockTheta.N55

/-- `s^h` written with `φ = (−t; t²)²∞(t²; t²)∞`, continuous at `t = 0`. -/
def n73b_t62f_sh (t : ℂ) : ℂ :=
  qPochhammerInf (-t) (t ^ 2) ^ 2 * qPochhammerInf (t ^ 2) (t ^ 2) *
    (qPochhammerInf t (t ^ 2) ^ 8 - 16 * t * qPochhammerInf (-t ^ 2) (t ^ 2) ^ 8) /
      qPochhammerInf (-t) (t ^ 2) ^ 4

lemma n73b_t62f_sh_eq {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) : n18_sh t = n73b_t62f_sh t := by
  rw [n18_sh, n73b_t62f_sh, n18_phi_eq_prod ht0 ht]

lemma n73b_t62f_sh_zero : n73b_t62f_sh 0 = 1 := by
  have h : qPochhammerInf (0 : ℂ) 0 = 1 := qPochhammerInf_zero_eq_one (by simp)
  simp [n73b_t62f_sh, h]

lemma n73b_t62f_sh_cont : ContinuousAt n73b_t62f_sh 0 := by
  have hq : ContinuousAt (fun t : ℂ ↦ t ^ 2) 0 := (continuous_pow 2).continuousAt
  have h0 : ‖(fun t : ℂ ↦ t ^ 2) 0‖ < 1 := by simp
  have c1 := continuousAt_qPochhammerInf_comp continuousAt_id.neg hq h0
  have c2 := continuousAt_qPochhammerInf_comp hq hq h0
  have c3 := continuousAt_qPochhammerInf_comp continuousAt_id hq h0
  have c4 := continuousAt_qPochhammerInf_comp hq.neg hq h0
  refine (((c1.pow 2).mul c2).mul ((c3.pow 8).sub
    ((continuousAt_const.mul continuousAt_id).mul (c4.pow 8)))).div (c1.pow 4) ?_
  have h : qPochhammerInf (0 : ℂ) 0 = 1 := qPochhammerInf_zero_eq_one (by simp)
  simp [h]

/-- `P = e^{−π²/ε} → 0` as `ε → 0⁺`. -/
lemma n73b_t62f_P_tendsto :
    Tendsto (fun ε : ℝ ↦ ((Real.exp (-(π ^ 2 / ε)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ π ^ 2 / ε) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
  rw [Complex.ofReal_zero] at h3
  exact h3

/-- **Theorem 62 (f)** of v71: for `W₁ = W + E(Z)·s^h` with `E` entire,
`W₁(e^{−ε})/ρ₊ → ¼ + E(0)` as `ε → 0⁺`.

Scope: `W`, `s^h`, `Z` are `n18_W`, `n18_sh`, `weberZR`; `W₁` is written out; `ρ₊` is
`−(π/ε)^{1/2}e^{−ε/6}e^{π²/(6ε)}`, its value at `u = iε/π`. Theorems 51 and 53 of the "given" are
proved (`n55b_theorem51`, `n73b_theorem53`); the latter is not needed for the limit itself, which
holds for every such `W₁`. The proof is the text's: `Z(R) = Z(P)`, `s^h(R) = ρ₊·s^h(P)`
(`n73b_Z_inv`, `n73b_sh_law`, from Lemmas P25, P26 of v67), `Z(P) → 0`, `s^h(P) → 1`, and (b).
[formalises: v71 Theorem 62 (f)] -/
theorem n73b_theorem62_f (E : ℂ → ℂ) (hE : Differentiable ℂ E) :
    Tendsto (fun ε : ℝ ↦ (n18_W (Real.exp (-ε) : ℂ) +
        E (weberZR (Real.exp (-ε) : ℂ)) * n18_sh (Real.exp (-ε) : ℂ)) /
          ((-(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε))) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (1 / 4 + E 0)) := by
  set ρ : ℝ → ℝ := fun ε ↦ -(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)))
  have hρ0 : ∀ ε : ℝ, 0 < ε → (ρ ε : ℂ) ≠ 0 := fun ε hε ↦ by
    rw [Ne, Complex.ofReal_eq_zero, neg_eq_zero]
    have : 0 < √(π / ε) := Real.sqrt_pos.2 (div_pos Real.pi_pos hε)
    positivity
  -- the W part
  obtain ⟨C, hC, hb⟩ := n73b_theorem62_b (ε₀ := 4) (by norm_num) le_rfl
  have hW : Tendsto (fun ε : ℝ ↦ n18_W (Real.exp (-ε) : ℂ) / (ρ ε : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / 4)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun ε : ℝ ↦ 1 / 4 * (C * Real.exp (-(11 / 10 / ε)))) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ 11 / 10 / ε) (𝓝[>] 0) atTop := by
        simp only [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
      have h3 := h2.const_mul (1 / 4)
      rw [mul_zero, mul_zero] at h3
      exact h3
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 4)] with ε hε
    obtain ⟨δ, hδ, hδb⟩ := hb ε hε.1 hε.2
    rw [hδ, show 1 / 4 * (ρ ε : ℂ) * (1 + δ) / (ρ ε : ℂ) - 1 / 4 = 1 / 4 * δ by
      field_simp [hρ0 ε hε.1]; ring]
    rw [norm_mul]
    norm_num
    linarith
  -- the s^h part
  set g : ℂ → ℂ := fun t ↦ E (weberZR t) * n73b_t62f_sh t
  have hg : ContinuousAt g 0 := by
    have hz : ContinuousAt weberZR 0 := (differentiableAt_weberZR (by simp)).continuousAt
    have hz0 : weberZR 0 = 0 := by simp [weberZR]
    refine ContinuousAt.mul ?_ n73b_t62f_sh_cont
    have hE0 : ContinuousAt E (weberZR 0) := hE.continuous.continuousAt
    exact hE0.comp hz
  have hg0 : g 0 = E 0 := by simp [g, weberZR, n73b_t62f_sh_zero]
  have hG := (hg0 ▸ hg.tendsto).comp n73b_t62f_P_tendsto
  have hS : ∀ ε : ℝ, 0 < ε → E (weberZR (Real.exp (-ε) : ℂ)) * n18_sh (Real.exp (-ε) : ℂ) /
      (ρ ε : ℂ) = g (Real.exp (-(π ^ 2 / ε)) : ℝ) := by
    intro ε hε
    obtain ⟨hτ, hR, hP, -, -, -⟩ := n73b_t62c_args hε
    set τ : ℂ := -(I * ((ε / π : ℝ) : ℂ))
    have hu : 0 < (-τ).im := by simpa using hτ
    have hl := n73b_sh_law hu
    have hZ := n73b_Z_inv hu
    have hRe : cexp (π * I * -τ) = n27_R τ := (n73b_R_neg τ).symm
    have hPe : cexp (π * I * (-1 / -τ)) = n27_P τ := by rw [n27_P]; congr 1; ring
    have hρe : n27_rhoP τ = (ρ ε : ℂ) := n73b_t62b_rho hε
    rw [hRe, hPe, ← n27_rhoP_neg hu, neg_neg, hρe, hR, hP] at hl
    rw [hRe, hPe, hR, hP] at hZ
    have hP0 : 0 < Real.exp (-(π ^ 2 / ε)) := Real.exp_pos _
    have hP1 : Real.exp (-(π ^ 2 / ε)) < 1 := by
      rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
    have hPn : ‖((Real.exp (-(π ^ 2 / ε)) : ℝ) : ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hP0.le]
    simp only [g]
    rw [← hZ, hl, ← n73b_t62f_sh_eq (by exact_mod_cast hP0.ne') hPn]
    field_simp [hρ0 ε hε]
  have hS' : Tendsto (fun ε : ℝ ↦ E (weberZR (Real.exp (-ε) : ℂ)) * n18_sh (Real.exp (-ε) : ℂ) /
      (ρ ε : ℂ)) (𝓝[>] 0) (𝓝 (E 0)) := by
    refine hG.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hS ε hε).symm
  refine (hW.add hS').congr fun ε ↦ ?_
  simp only [ρ]
  ring

end MockTheta.N73
