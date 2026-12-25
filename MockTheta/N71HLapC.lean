module

public import MockTheta.N71HLapB
import Mathlib.Tactic

/-!
# v212, Lemma P250 (b): the assembly

`n71_h_laplace`: for `0 < t ≤ 1/50`, `0 ≤ σ ≤ √15`,
`g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{0.2} e^{−σ/τ}σ^{−1/2}𝔟_i(σ) dσ + ε]`,
`|ε| ≤ C·t^{−1}·e^{−0.158ϰ}` (`ϰ = Re(1/τ) = 1/(t(1 + σ²))`), `𝔟_i = n71_e_bM n71_b_M`.
The exponents:
`(11/32)·0.68² = 0.15895` (far part), `1/4` (the tail of the Laplace integral), `(3/8)·0.68²`
(vertical pieces), `0.316/2 = 0.158` (segments of the `𝗌`-plane), `σ₁ = 0.2` (the double
integral); the smallest is `0.158`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N71

open V211 (A1 PhiW GdW FI brW HypL w0)

theorem n71_h_laplace : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 50 → 0 ≤ σ → σ ≤ √15 →
    ∃ ε : ℂ,
      V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
        cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * n71_e_bM n71_b_M x) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(0.158 * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨MA, ME, MΦ, Ma, ME2, hMA0, hME0, hMΦ0, hMa0, hME20, hMA, hME, hMΦ, hMa, hME2⟩ :=
    n71_h_bounds
  obtain ⟨Ce, hCe⟩ := V211.norm_epsL_le n71_h_hypL n71_h_r_pos n71_h_r_lt_R
  set d : ℝ := 0.68 with hd
  have hd0 : 0 < d := by norm_num
  set κ₀ : ℝ := 0.158 with hκ₀
  set C := V211.SaddleData.CF + 2 * d * MA * Real.exp (MΦ / 2) * V211.CT +
    MA * Real.exp (MΦ / 2) * (1 + ME) + 3 * (Ma * (1 + ME2)) + max Ce 0 +
    MA * Real.exp (MΦ / 2) * (1 + ME)
  refine ⟨C, fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  have ht1 : t ≤ 1 / 2 := by linarith
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set κ := 1 / (t * (1 + σ ^ 2))
  have hκ : 0 ≤ κ := by positivity
  set Ek := Real.exp (-(κ₀ * κ))
  set A := cexp (A1 / τ)
  set eA := Real.exp (A1 / τ).re
  have hA : ‖A‖ = eA := Complex.norm_exp _
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have heA : 0 < eA := Real.exp_pos _
  have he4 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
    rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set e4 := cexp (-(π / 4 : ℂ) * I)
  obtain ⟨Q, hQ⟩ := n71_h_exists_Q τ
  set Pm := n71_h_Pm τ Q
  have hPm : ∀ z ∈ n71_h_Kr, HasDerivAt Pm (V211.SaddleData.mW τ z) z :=
    fun z hz ↦ n71_h_hasDerivAt_Pm_Kr hQ hz
  set Iline := ∫ v : ℝ, FI τ (v + ((t / 2 : ℝ) : ℂ) * I)
  set Nn := ∫ v in (-d)..d, FI τ (((-(π / 6) + v : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
  set X := Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I)
  set Lap := ∫ x in (0 : ℝ)..(n71_h_r ^ 2 / 2), cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    V210.bB n71_h_uh x
  set Lap' := ∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    n71_e_bM n71_b_M x
  have hr2 : n71_h_r ^ 2 / 2 = 0.2 := by rw [n71_h_r_sq]; norm_num
  have hbM : n71_e_bM n71_b_M = fun x ↦ e4 * V210.bB n71_h_uh x := rfl
  have hLap : Lap' = e4 * Lap := by
    simp only [Lap', Lap, hr2, hbM]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have hG : ∫ s in (-n71_h_r)..n71_h_r, n71_h_gS τ s = Lap + V211.epsL n71_h_uh τ n71_h_r :=
    V211.piece_eqL n71_h_hypL n71_h_r_pos n71_h_r_lt_R τ
  refine ⟨A⁻¹ * Iline - Lap', ?_, ?_⟩
  · rw [V211.gc_eq_FI hτ (by positivity : (0 : ℝ) < t / 2)]
    change _ * Iline = _
    rw [mul_assoc _ A, add_sub_cancel, ← mul_assoc A, mul_inv_cancel₀ hA0, one_mul]
  -- the pieces
  have hF : ‖Iline - Nn‖ ≤ V211.SaddleData.CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) :=
    n71_h_line_split hd0 ht ht1 hσ0 hσ
  have hN : ‖Nn - e4 * X‖ ≤
      2 * d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (V211.CT * Real.exp (-κ / 4))) :=
    n71_h_near_model hd0 (le_of_eq hd.symm) ht ht0 hσ0 hσ hMA hMΦ hMΦ0 hPm
  have hU1 := n71_h_u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := d)
    (by rw [abs_of_pos hd0])
  have hU2 := n71_h_u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := -d)
    (by rw [abs_neg, abs_of_pos hd0])
  have e2 : w0 + ((-d : ℝ) : ℂ) = w0 - d := by push_cast; ring
  rw [e2, neg_sq] at hU2
  have hS := n71_h_s_outer ht hσ0 hQ hMa hME2
  have hC := n71_h_central hQ (τ := τ)
  rw [hG] at hC
  have hsp : Pm (w0 + d) = A * Q n71_h_sp := by
    have hs := n71_gp2a_u_sg n71_b_M n71_h_xp_mem.1 n71_h_xp_mem.2
    have e : w0 + (d : ℂ) = n71_h_uh n71_h_sp := by
      rw [n71_h_uh, n71_h_sp, hs.2, n71_h_xp, w0, hd]; push_cast; ring
    rw [e]; exact n71_h_Pm_uh τ Q hs.1
  have hsm : Pm (w0 - d) = A * Q n71_h_sm := by
    have hs := n71_gp2a_u_sg n71_b_M n71_h_xm_mem.1 n71_h_xm_mem.2
    have e : w0 - (d : ℂ) = n71_h_uh n71_h_sm := by
      rw [n71_h_uh, n71_h_sm, hs.2, n71_h_xm, w0, hd]; push_cast; ring
    rw [e]; exact n71_h_Pm_uh τ Q hs.1
  have hE := hCe t σ ht
  -- the decomposition
  have hLe : Lap = Q n71_h_r - Q ((-n71_h_r : ℝ) : ℂ) - V211.epsL n71_h_uh τ n71_h_r := by
    rw [hC]; ring
  have hdec : Iline - A * Lap' = (Iline - Nn) + (Nn - e4 * X) +
      e4 * ((Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + d)) -
        (Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - d))) +
      e4 * (A * ((Q n71_h_sp - Q n71_h_r) + (Q ((-n71_h_r : ℝ) : ℂ) - Q n71_h_sm))) +
      e4 * A * V211.epsL n71_h_uh τ n71_h_r := by
    rw [hLap, hLe, hsp, hsm]; ring
  have hU : ‖(Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + d)) -
        (Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - d))‖ ≤
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) :=
    (norm_sub_le _ _).trans (by linarith)
  have hS' : ‖e4 * (A * ((Q n71_h_sp - Q n71_h_r) + (Q ((-n71_h_r : ℝ) : ℂ) - Q n71_h_sm)))‖ ≤
      eA * (Real.exp (-(0.316 / 2 * κ)) * (Ma * (1 + ME2)) * 3) := by
    rw [norm_mul, norm_mul, he4, hA, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hS) heA.le
  have hsum : ‖Iline - A * Lap'‖ ≤
      V211.SaddleData.CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) +
      2 * d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (V211.CT * Real.exp (-κ / 4))) +
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) +
      eA * (Real.exp (-(0.316 / 2 * κ)) * (Ma * (1 + ME2)) * 3) +
      eA * (Ce * Real.exp (-(n71_h_r ^ 2 / 2 * κ))) := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add₃_le.trans ?_) hS')) ?_)
    · rw [norm_mul, he4, one_mul]
      linarith
    · rw [norm_mul, norm_mul, he4, hA, one_mul]
      exact mul_le_mul_of_nonneg_left hE heA.le
  -- each term
  have hCF : 0 ≤ V211.SaddleData.CF := by unfold V211.SaddleData.CF; positivity
  have hCT : 0 < V211.CT := by unfold V211.CT; positivity
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hKe : ∀ K : ℝ, 0 ≤ K → K ≤ K / t := fun K hK ↦ le_div_self hK ht (by linarith)
  have T1 : V211.SaddleData.CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) ≤
      eA * (V211.SaddleData.CF / t * Ek) := by
    have := V211.SaddleData.gain (show κ₀ ≤ 11 / 32 * d ^ 2 by norm_num) hκ
    rw [show V211.SaddleData.CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) =
      eA * (V211.SaddleData.CF / t * Real.exp (-(11 / 32 * d ^ 2 * κ))) by ring]
    gcongr
  have T2 : 2 * d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (V211.CT * Real.exp (-κ / 4))) ≤
      eA * (2 * d * MA * Real.exp (MΦ / 2) * V211.CT / t * Ek) := by
    have h := V211.SaddleData.gain (show κ₀ ≤ 1 / 4 by norm_num) hκ
    rw [show -(1 / 4 * κ) = -κ / 4 by ring] at h
    have hK := hKe (2 * d * MA * Real.exp (MΦ / 2) * V211.CT) (by positivity)
    rw [Real.exp_add]
    calc _ = eA * (2 * d * MA * Real.exp (MΦ / 2) * V211.CT * Real.exp (-κ / 4)) := by ring
      _ ≤ eA * (2 * d * MA * Real.exp (MΦ / 2) * V211.CT / t * Ek) := by gcongr
  have T3 : 2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * d ^ 2 * κ + MΦ / 2) * (1 + ME) *
      (t / 2)) ≤ eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
    have h := V211.SaddleData.gain (show κ₀ ≤ 3 / 8 * d ^ 2 by norm_num) hκ
    have hK0 : 0 ≤ MA * Real.exp (MΦ / 2) * (1 + ME) := by positivity
    have ht' : t ≤ 1 / t := by
      rw [le_div_iff₀ ht]; nlinarith
    rw [show (A1 / τ).re - 3 / 8 * d ^ 2 * κ + MΦ / 2 =
      (A1 / τ).re + (-(3 / 8 * d ^ 2 * κ)) + MΦ / 2 by ring, Real.exp_add, Real.exp_add]
    calc _ = eA * (MA * Real.exp (MΦ / 2) * (1 + ME) * t * Real.exp (-(3 / 8 * d ^ 2 * κ))) :=
          by ring
      _ ≤ eA * (MA * Real.exp (MΦ / 2) * (1 + ME) * (1 / t) * Ek) := by gcongr
      _ = _ := by ring
  have T4 : eA * (Real.exp (-(0.316 / 2 * κ)) * (Ma * (1 + ME2)) * 3) ≤
      eA * (3 * (Ma * (1 + ME2)) / t * Ek) := by
    have h := V211.SaddleData.gain (show κ₀ ≤ 0.316 / 2 by norm_num) hκ
    have hK := hKe (3 * (Ma * (1 + ME2))) (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ heA.le
    calc _ = 3 * (Ma * (1 + ME2)) * Real.exp (-(0.316 / 2 * κ)) := by ring
      _ ≤ 3 * (Ma * (1 + ME2)) / t * Ek := by gcongr
  have T5 : eA * (Ce * Real.exp (-(n71_h_r ^ 2 / 2 * κ))) ≤ eA * (max Ce 0 / t * Ek) := by
    have h := V211.SaddleData.gain (show κ₀ ≤ n71_h_r ^ 2 / 2 by rw [hr2]; norm_num) hκ
    have hK := hKe (max Ce 0) (le_max_right _ _)
    refine mul_le_mul_of_nonneg_left ?_ heA.le
    calc Ce * Real.exp (-(n71_h_r ^ 2 / 2 * κ)) ≤
          max Ce 0 * Real.exp (-(n71_h_r ^ 2 / 2 * κ)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max Ce 0 / t * Ek := by gcongr
  have hEk : 0 ≤ Ek := (Real.exp_pos _).le
  have hlast : 0 ≤ MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek := by positivity
  have htot : ‖Iline - A * Lap'‖ ≤ eA * (C / t * Ek) := by
    refine hsum.trans ?_
    have : eA * (C / t * Ek) = eA * (V211.SaddleData.CF / t * Ek) +
        eA * (2 * d * MA * Real.exp (MΦ / 2) * V211.CT / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) +
        eA * (3 * (Ma * (1 + ME2)) / t * Ek) + eA * (max Ce 0 / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
      simp only [C]; ring
    rw [this]
    linarith [mul_nonneg heA.le hlast]
  have e : A⁻¹ * Iline - Lap' = A⁻¹ * (Iline - A * Lap') := by field_simp
  rw [e, norm_mul, norm_inv, hA]
  calc eA⁻¹ * ‖Iline - A * Lap'‖ ≤ eA⁻¹ * (eA * (C / t * Ek)) := by gcongr
    _ = C / t * Ek := by field_simp

end MockTheta.N71
