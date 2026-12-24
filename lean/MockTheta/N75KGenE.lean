module

public import MockTheta.N75KGenD
import Mathlib.Tactic

/-!
# The Laplace form for an abstract amplitude and kernel (the assembly of Lemma P250 (b))

`n75_k_laplace`: let `A`, `Ke` satisfy `n75_k_Hyp A Ke G` and `n75_k_Geo G`, and let `H τ` be a
continuous integrand on the line `Im û = t/2` (in the variable `v = Re û − π/2`) which equals the
model `A(û)e^{Φ̂(û)/τ}(1 + ∫₀^{1/2} e^{−s/τ}Ke(û, s) ds + O(e^{−ϰ/4}))` for `|v + π/6| ≤ 0.68` and
satisfies the bound (★) `|H τ v| ≤ C·t^{−1}e^{Re(A₁/τ) − (11/32)cϰ}e^{−v²/1024}` for
`c ≤ (v + π/6)²`. Then for `0 < t ≤ 1/50`, `0 ≤ σ ≤ √15`:
`∫_ℝ H τ = e^{A₁/τ}[∫₀^{0.2} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ + ε]`, `|ε| ≤ C·t^{−1}e^{−0.158ϰ}`, with
`𝔟 = n75_k_bB A Ke û` (the proof of `N71.n71_h_laplace`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open V211 (A1 PhiW GdW w0)
open N71

variable {A : ℂ → ℂ} {Ke : ℂ × ℂ → ℂ} {G : Set ℂ}

/-- The hypotheses on the integrand `H` of the line (with constants `CT`, `CF0`). -/
structure n75_k_HypH (A : ℂ → ℂ) (Ke : ℂ × ℂ → ℂ) (H : ℂ → ℝ → ℂ) (CT CF0 : ℝ) : Prop where
  CT0 : 0 ≤ CT
  CF00 : 0 ≤ CF0
  cont : ∀ t σ : ℝ, 0 < t → t ≤ 1 / 50 → 0 ≤ σ → σ ≤ √15 →
    Continuous (H ((t : ℂ) * (1 + σ * I)))
  far : ∀ t σ : ℝ, 0 < t → t ≤ 1 / 50 → 0 ≤ σ → σ ≤ √15 → ∀ v c : ℝ, 0 ≤ c →
    c ≤ (v + π / 6) ^ 2 → ‖H ((t : ℂ) * (1 + σ * I)) v‖ ≤ CF0 / t *
      Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2)))) *
      Real.exp (-(V211.kap0 / 2) * v ^ 2)
  near : ∀ t σ : ℝ, 0 < t → t ≤ 1 / 50 → 0 ≤ σ → σ ≤ √15 → ∀ v : ℝ, |v| ≤ 0.68 →
    ∃ ε : ℂ, H ((t : ℂ) * (1 + σ * I)) (-(π / 6) + v) =
      A (w0 + v + ((t / 2 : ℝ) : ℂ) * I) *
        cexp (PhiW (w0 + v + ((t / 2 : ℝ) : ℂ) * I) / ((t : ℂ) * (1 + σ * I))) *
        (n75_k_brW Ke ((t : ℂ) * (1 + σ * I)) (w0 + v + ((t / 2 : ℝ) : ℂ) * I) + ε) ∧
      ‖ε‖ ≤ CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4)

theorem n75_k_laplace (hK : n75_k_Hyp A Ke G) (hg : n75_k_Geo G) {H : ℂ → ℝ → ℂ}
    {CT CF0 : ℝ} (hH : n75_k_HypH A Ke H CT CF0) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 50 → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
      ∫ v : ℝ, H ((t : ℂ) * (1 + σ * I)) v = cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
        ((∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          (((√x)⁻¹ : ℝ) : ℂ) * n75_k_bB A Ke n71_h_uh x) + ε) ∧
      ‖ε‖ ≤ C / t * Real.exp (-(0.158 * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨MA, ME, MΦ, Ma, ME2, hMA0, hME0, hMΦ0, hMa0, hME20, hMA, hME, hMΦ, hMa, hME2⟩ :=
    n75_k_bounds hK hg
  have hu := n75_k_hypL hg
  obtain ⟨Ce, hCe⟩ := n75_k_norm_epsL_le hK hu n71_h_r_pos n71_h_r_lt_R
  set d : ℝ := 0.68 with hd
  have hd0 : 0 < d := by norm_num
  set κ₀ : ℝ := 0.158 with hκ₀
  set CF := 2 * (CF0 * √(π / (V211.kap0 / 2)))
  set C := CF + 2 * d * MA * Real.exp (MΦ / 2) * CT +
    MA * Real.exp (MΦ / 2) * (1 + ME) + 3 * (Ma * (1 + ME2)) + max Ce 0 +
    MA * Real.exp (MΦ / 2) * (1 + ME)
  refine ⟨C, fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set κ := 1 / (t * (1 + σ ^ 2))
  have hκ : 0 ≤ κ := by positivity
  set Ek := Real.exp (-(κ₀ * κ))
  set Ae := cexp (A1 / τ)
  set eA := Real.exp (A1 / τ).re
  have hA : ‖Ae‖ = eA := Complex.norm_exp _
  have hA0 : Ae ≠ 0 := Complex.exp_ne_zero _
  have heA : 0 < eA := Real.exp_pos _
  obtain ⟨Q, hQ⟩ := n75_k_exists_Q hK hg τ
  set Pm := n71_h_Pm τ Q
  have hPm : ∀ z ∈ n71_h_Kr, HasDerivAt Pm (n75_k_mW A Ke τ z) z :=
    fun z hz ↦ n75_k_hasDerivAt_Pm_Kr hQ hz
  set Iline := ∫ v : ℝ, H τ v
  set Nn := ∫ v in (-d)..d, H τ (-(π / 6) + v)
  set X := Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I)
  set Lap := ∫ x in (0 : ℝ)..(n71_h_r ^ 2 / 2), cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    n75_k_bB A Ke n71_h_uh x
  set Lap' := ∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
    n75_k_bB A Ke n71_h_uh x
  have hr2 : n71_h_r ^ 2 / 2 = 0.2 := by rw [n71_h_r_sq]; norm_num
  have hLap : Lap' = Lap := by simp only [Lap', Lap, hr2]
  have hG : ∫ s in (-n71_h_r)..n71_h_r, n75_k_gS A Ke τ s =
      Lap + n75_k_epsL A Ke n71_h_uh τ n71_h_r :=
    n75_k_piece_eqL hK hu n71_h_r_pos n71_h_r_lt_R τ
  refine ⟨Ae⁻¹ * Iline - Lap', ?_, ?_⟩
  · rw [add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hA0, one_mul]
  -- the pieces
  have hF : ‖Iline - Nn‖ ≤ CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) :=
    n75_k_line_split (hH.cont t σ ht ht0 hσ0 hσ) hH.CF00 hd0 ht
      (hH.far t σ ht ht0 hσ0 hσ)
  have hN : ‖Nn - X‖ ≤
      2 * d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) :=
    n75_k_near_model hK hg (hH.cont t σ ht ht0 hσ0 hσ) hd0 (le_of_eq hd.symm) ht ht0 hσ0
      (hH.near t σ ht ht0 hσ0 hσ) hMA hMΦ hMΦ0 hPm
  have hU1 := n75_k_u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := d)
    (by rw [abs_of_pos hd0])
  have hU2 := n75_k_u_vert ht ht0 hσ0 hPm hMA hME hMΦ hMΦ0 (v := -d)
    (by rw [abs_neg, abs_of_pos hd0])
  have e2 : w0 + ((-d : ℝ) : ℂ) = w0 - d := by push_cast; ring
  rw [e2, neg_sq] at hU2
  have hS := n75_k_s_outer ht hσ0 hQ hMa hME2
  have hC := n75_k_central hK hg hQ (τ := τ)
  rw [hG] at hC
  have hsp : Pm (w0 + d) = Ae * Q n71_h_sp := by
    have hs := n71_gp2a_u_sg n71_b_M n71_h_xp_mem.1 n71_h_xp_mem.2
    have e : w0 + (d : ℂ) = n71_h_uh n71_h_sp := by
      rw [n71_h_uh, n71_h_sp, hs.2, n71_h_xp, w0, hd]; push_cast; ring
    rw [e]; exact n71_h_Pm_uh τ Q hs.1
  have hsm : Pm (w0 - d) = Ae * Q n71_h_sm := by
    have hs := n71_gp2a_u_sg n71_b_M n71_h_xm_mem.1 n71_h_xm_mem.2
    have e : w0 - (d : ℂ) = n71_h_uh n71_h_sm := by
      rw [n71_h_uh, n71_h_sm, hs.2, n71_h_xm, w0, hd]; push_cast; ring
    rw [e]; exact n71_h_Pm_uh τ Q hs.1
  have hE := hCe t σ ht
  -- the decomposition
  have hLe : Lap = Q n71_h_r - Q ((-n71_h_r : ℝ) : ℂ) - n75_k_epsL A Ke n71_h_uh τ n71_h_r := by
    rw [hC]; ring
  have hdec : Iline - Ae * Lap' = (Iline - Nn) + (Nn - X) +
      ((Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + d)) -
        (Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - d))) +
      Ae * ((Q n71_h_sp - Q n71_h_r) + (Q ((-n71_h_r : ℝ) : ℂ) - Q n71_h_sm)) +
      Ae * n75_k_epsL A Ke n71_h_uh τ n71_h_r := by
    rw [hLap, hLe, hsp, hsm]; ring
  have hU : ‖(Pm (w0 + d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 + d)) -
        (Pm (w0 - d + ((t / 2 : ℝ) : ℂ) * I) - Pm (w0 - d))‖ ≤
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) :=
    (norm_sub_le _ _).trans (by linarith)
  have hS' : ‖Ae * ((Q n71_h_sp - Q n71_h_r) + (Q ((-n71_h_r : ℝ) : ℂ) - Q n71_h_sm))‖ ≤
      eA * (Real.exp (-(0.316 / 2 * κ)) * (Ma * (1 + ME2)) * 3) := by
    rw [norm_mul, hA]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hS) heA.le
  have hsum : ‖Iline - Ae * Lap'‖ ≤
      CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) +
      2 * d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) +
      2 * (MA * Real.exp ((A1 / τ).re - 3 / 8 * d ^ 2 * κ + MΦ / 2) * (1 + ME) * (t / 2)) +
      eA * (Real.exp (-(0.316 / 2 * κ)) * (Ma * (1 + ME2)) * 3) +
      eA * (Ce * Real.exp (-(n71_h_r ^ 2 / 2 * κ))) := by
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add₃_le.trans ?_) hS')) ?_)
    · linarith
    · rw [norm_mul, hA]
      exact mul_le_mul_of_nonneg_left hE heA.le
  -- each term
  have hCF : 0 ≤ CF := by have := hH.CF00; positivity
  have hCT := hH.CT0
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hKe : ∀ K : ℝ, 0 ≤ K → K ≤ K / t := fun K hK ↦ le_div_self hK ht (by linarith)
  have T1 : CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) ≤ eA * (CF / t * Ek) := by
    have := V211.SaddleData.gain (show κ₀ ≤ 11 / 32 * d ^ 2 by norm_num) hκ
    rw [show CF / t * eA * Real.exp (-(11 / 32 * d ^ 2 * κ)) =
      eA * (CF / t * Real.exp (-(11 / 32 * d ^ 2 * κ))) by ring]
    gcongr
  have T2 : 2 * d * (MA * Real.exp ((A1 / τ).re + MΦ / 2) * (CT * Real.exp (-κ / 4))) ≤
      eA * (2 * d * MA * Real.exp (MΦ / 2) * CT / t * Ek) := by
    have h := V211.SaddleData.gain (show κ₀ ≤ 1 / 4 by norm_num) hκ
    rw [show -(1 / 4 * κ) = -κ / 4 by ring] at h
    have hK := hKe (2 * d * MA * Real.exp (MΦ / 2) * CT) (by positivity)
    rw [Real.exp_add]
    calc _ = eA * (2 * d * MA * Real.exp (MΦ / 2) * CT * Real.exp (-κ / 4)) := by ring
      _ ≤ eA * (2 * d * MA * Real.exp (MΦ / 2) * CT / t * Ek) := by gcongr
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
  have htot : ‖Iline - Ae * Lap'‖ ≤ eA * (C / t * Ek) := by
    refine hsum.trans ?_
    have : eA * (C / t * Ek) = eA * (CF / t * Ek) +
        eA * (2 * d * MA * Real.exp (MΦ / 2) * CT / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) +
        eA * (3 * (Ma * (1 + ME2)) / t * Ek) + eA * (max Ce 0 / t * Ek) +
        eA * (MA * Real.exp (MΦ / 2) * (1 + ME) / t * Ek) := by
      simp only [C]; ring
    rw [this]
    linarith [mul_nonneg heA.le hlast]
  have e : Ae⁻¹ * Iline - Lap' = Ae⁻¹ * (Iline - Ae * Lap') := by field_simp
  rw [e, norm_mul, norm_inv, hA]
  calc eA⁻¹ * ‖Iline - Ae * Lap'‖ ≤ eA⁻¹ * (eA * (C / t * Ek)) := by gcongr
    _ = C / t * Ek := by field_simp

end MockTheta.N75
