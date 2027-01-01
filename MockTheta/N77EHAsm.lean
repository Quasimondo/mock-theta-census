module

public import MockTheta.N77EHPaths
public import MockTheta.N71GP2DFI
public import MockTheta.N77EH2CModel
public import MockTheta.N77EH2AXm
public import MockTheta.N71CC
import Mathlib.Tactic

/-!
# v225, Lemma P286: assembly of steps 1–5 from the pieces

`n77_e_hgp_S15_of`: `n77_e_S15 M` from the pieces of steps 1–5 (as hypotheses in the form proved by
the files `N71GP2*`): the line integral splits at `x⁻` and `x₀`; to the right of `x₀` the line
is moved onto `Λ_R ∪ Γ_R` (step 1); `Λ_R` splits at `y⁺`; the far parts (left of `x⁻`, `Λ_R`
beyond `P⁺`, `Γ_R`) are small (step 3); on the near part `N` the integrand is replaced by the
model (step 4); the model integral over `N + it/2` is the integral over the lifts of `[0, v]` up
to the small pieces of the polygon (step 5).
-/

@[expose] public section

open Complex Set Metric MeasureTheory
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- `C/t^k ≤ |C|/t^K` for `0 < t ≤ 1`, `k ≤ K`. -/
lemma n77_e_hgp_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (C : ℝ) {k K : ℕ} (hk : k ≤ K) :
    C / t ^ k ≤ |C| / t ^ K := by
  have h1 : t ^ K ≤ t ^ k := pow_le_pow_of_le_one ht.le ht1 hk
  calc C / t ^ k ≤ |C| / t ^ k := by gcongr; exact le_abs_self C
    _ ≤ |C| / t ^ K := by gcongr

/-- `deriv u` is continuous on the disc of `M`. -/
lemma n77_e_hgp_deriv_cont {ρ : ℝ} (M : n77_e_MorseInv ρ) :
    ContinuousOn (deriv M.u) (ball (0 : ℂ) √(2 * ρ)) :=
  ((M.diff.analyticOnNhd isOpen_ball).deriv).continuousOn

/-- Interval integrability of `g ∘ p` for a continuous path and `g` continuous along it. -/
lemma n77_e_hgp_ii_comp {g : ℂ → ℂ} {p : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hp : ContinuousOn p (Icc c d)) (hg : ∀ y ∈ Icc c d, ContinuousAt g (p y)) :
    IntervalIntegrable (fun y ↦ g (p y)) volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hcd]
  exact fun y hy ↦ (hg y hy).comp_continuousWithinAt (hp y hy)

/-- The integrand on `Λ_R + it/2` is interval integrable on `[c, d] ⊆ [0, y*]`. -/
lemma n77_e_hgp_ii_lam {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {g : ℂ → ℂ} {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ n77_e_ys) (t : ℝ)
    (hg : ∀ y ∈ Icc c d, ContinuousAt g (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) :
    IntervalIntegrable (fun y : ℝ ↦ g (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) *
      deriv M.u (y * n77_e_eh) * n77_e_eh) volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hcd]
  have hmaps : MapsTo (fun y : ℝ ↦ (y : ℂ) * n77_e_eh) (Icc c d) (ball (0 : ℂ) √(2 * ρ)) :=
    fun y hy ↦ (n77_e_hgp_f_lam hρ M (hc.trans hy.1) (hy.2.trans hd)).1
  have hp : ContinuousOn (fun y : ℝ ↦ (y : ℂ) * n77_e_eh) (Icc c d) :=
    (by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) * n77_e_eh).continuousOn
  have hu : ContinuousOn (fun y : ℝ ↦ M.u (y * n77_e_eh)) (Icc c d) :=
    M.diff.continuousOn.comp hp hmaps
  have hdu : ContinuousOn (fun y : ℝ ↦ deriv M.u (y * n77_e_eh)) (Icc c d) :=
    (n77_e_hgp_deriv_cont M).comp hp hmaps
  have hgu : ContinuousOn (fun y : ℝ ↦ g (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) (Icc c d) :=
    fun y hy ↦ (hg y hy).comp_continuousWithinAt
      (f := fun y : ℝ ↦ M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)
      ((hu y hy).add continuousWithinAt_const)
  exact (hgu.mul hdu).mul continuousOn_const

/-- Steps 1–5 of the proof of Lemma P286 from the pieces. -/
theorem n77_e_hgp_S15_of {ρ : ℝ}
    (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ)
    (hLam : M.u (n77_e_ys * n77_e_eh) = n76_kk_p ∧ ∀ y ∈ Ioc (0 : ℝ) n77_e_ys,
      0 < (M.u (y * n77_e_eh)).im ∧ n71_gp_x0 < (M.u (y * n77_e_eh)).re)
    (hleft : ∀ x : ℝ, n77_e_xb ≤ x → x < n71_gp_x0 →
      M.u (-(2 * n71_fi x) ^ (1 / 2 : ℂ)) = x)
    (hlow : ∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → arg (n77_e_w σ) < Real.arctan σ →
      ∀ l ∈ Icc (0 : ℝ) 1,
        (M.u (-(2 * (n77_e_w σ + l * (n77_e_v σ - n77_e_w σ))) ^ (1 / 2 : ℂ))).im ≤ 0)
    (hInt : ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
      Integrable (fun v : ℝ ↦ V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I)))
    (hL1 : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ a : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ →
      σ ≤ 20 → a ≤ 0 → (∀ x : ℝ, x ≤ a → n76_ss_gam σ ≤ n71_gp_g σ x) →
      ‖∫ v in Iic a, V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I)‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)))
    (hray : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
      ‖∫ r in Ioi (0 : ℝ), V211.FI (n71_tau t σ) (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I) *
          n71_c_w6‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)))
    (hshift : ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
      ∫ v in Ioi n71_gp_x0, V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I) =
        (∫ y in (0 : ℝ)..n77_e_ys, V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh) +
        ∫ r in Ioi (0 : ℝ), V211.FI (n71_tau t σ) (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I) *
          n71_c_w6)
    (hfar : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
      ‖∫ y in (n77_e_yp σ)..n77_e_ys, V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)))
    (hnr : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ a : ℝ, 0 < t → t ≤ 1 / 1000 → 0.35 ≤ σ → σ ≤ 20 →
      n77_e_xb ≤ a → a ≤ n71_gp_x0 →
      (∀ x ∈ Icc a n71_gp_x0, (x : ℂ) + (t / 2 : ℝ) * I + π / 2 ∈
        N52.n52_rot_Dphi (Real.arctan σ)) →
      ‖∫ x in a..n71_gp_x0, (V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I) -
          n71_e_model (n71_tau t σ) (Real.arctan σ) ((x : ℂ) + (t / 2 : ℝ) * I))‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)))
    (hnl : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 1000 → 0.35 ≤ σ → σ ≤ 20 →
      n77_e_yp σ ≤ n77_e_ys →
      (∀ y ∈ Icc (0 : ℝ) (n77_e_yp σ), M.u (y * n77_e_eh) + (t / 2 : ℝ) * I + π / 2 ∈
        N52.n52_rot_Dphi (Real.arctan σ)) →
      ‖∫ y in (0 : ℝ)..(n77_e_yp σ), (V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I) - n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I)) * deriv M.u (y * n77_e_eh) * n77_e_eh‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)))
    (hpoly : ∃ C : ℝ, ∀ t σ a : ℝ, 0 < t → t ≤ 1 / 1000 → 0.35 ≤ σ → σ ≤ 20 → a ≤ -(π / 6) →
      n71_gp_g σ a = n76_ss_gam σ → ‖n71_fi a‖ ≤ 0.4790 →
      M.u (-(2 * n71_fi a) ^ (1 / 2 : ℂ)) = a →
      0 < Real.cos (n76_ss_th - Real.arctan σ) → ‖n77_e_Xp σ‖ ≤ 0.4790 →
      0 ≤ (M.u (n77_e_yp σ * n77_e_eh)).im →
      (∀ s ∈ Icc (0 : ℝ) (t / 2), n77_e_good σ ((a : ℂ) + (s : ℂ) * I)) →
      (∀ l ∈ Icc (0 : ℝ) 1, n77_e_good σ
        (M.u (-(2 * (n71_fi a + l * (n77_e_v σ - n71_fi a))) ^ (1 / 2 : ℂ)))) →
      (∀ y ∈ Icc (-√(2 * n76_ss_gam σ)) √(2 * n76_ss_gam σ),
        n77_e_good σ (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)))) →
      (∀ l ∈ Icc (0 : ℝ) 1, n77_e_good σ
        (M.u ((2 * (n77_e_v σ + l * (n77_e_Xp σ - n77_e_v σ))) ^ (1 / 2 : ℂ)))) →
      (∀ s ∈ Icc (0 : ℝ) (t / 2),
        n77_e_good σ (M.u (n77_e_yp σ * n77_e_eh) + (s : ℂ) * I)) →
      (∀ x ∈ Icc a (-(π / 6)), n77_e_good σ ((x : ℂ) + (t / 2 : ℝ) * I)) →
      (∀ y ∈ Icc (0 : ℝ) (n77_e_yp σ),
        n77_e_good σ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) →
      ‖(∫ x in a..(-(π / 6)), n71_e_model (n71_tau t σ) (Real.arctan σ)
          ((x : ℂ) + (t / 2 : ℝ) * I)) +
        (∫ y in (0 : ℝ)..(n77_e_yp σ), n71_e_model (n71_tau t σ) (Real.arctan σ)
          (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh) -
        n77_e_liftI M t σ‖ ≤
        C * (‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)))) :
    n77_e_S15 M := by
  obtain ⟨C1, k1, h1⟩ := hL1
  obtain ⟨C2, k2, h2⟩ := hray
  obtain ⟨C3, k3, h3⟩ := hfar
  obtain ⟨C4, k4, h4⟩ := hnr
  obtain ⟨C5, k5, h5⟩ := hnl
  obtain ⟨C6, h6⟩ := hpoly
  set K := k1 + k2 + k3 + k4 + k5
  refine ⟨1 / 1000, by norm_num, |C1| + |C2| + |C3| + |C4| + |C5| + |C6|, K,
    fun t σ ht ht0 hσ0 hσ1 ↦ ?_⟩
  have ht2 : t ≤ 1 / 2 := ht0.trans (by norm_num)
  have ht1 : t ≤ 1 := ht0.trans (by norm_num)
  have hts : t / 2 ≤ 0.001 := by linarith
  have hσp : 0 < σ := by linarith
  set τ := n71_tau t σ with hτ
  set φ := Real.arctan σ with hφ
  set Ex := ‖cexp (V211.A1 / τ)‖ * Real.exp (-(n76_ss_gam σ / ‖τ‖)) with hEx
  have hEx0 : 0 ≤ Ex := by positivity
  have hτre : 0 < τ.re := by simp [τ, n71_tau, ht]
  -- the data of `σ`
  obtain ⟨hxb, hx0, hga, hle, -⟩ := n77_e_hgp2a_xm_spec hσ0 hσ1
  set a := n77_e_xm σ with ha
  have hwn : ‖n71_fi a‖ ≤ 0.4790 := n77_e_hgp2a_norm_le hxb.le hx0.le
  obtain ⟨hc, -, hXn, -, -, hyp0, hyps, -⟩ := n77_e_hgp_Xp_facts hσ0 hσ1
  have ha0 : a ≤ 0 := by
    have : n71_gp_x0 < 0 := by rw [n71_gp_x0]; linarith [Real.pi_pos]
    linarith
  have hx0' : n71_gp_x0 = -(π / 6) := rfl
  have hΛ' : ∀ y ∈ Icc (0 : ℝ) n77_e_ys,
      0 ≤ (M.u (y * n77_e_eh)).im ∧ n71_gp_x0 ≤ (M.u (y * n77_e_eh)).re := by
    intro y hy
    rcases hy.1.eq_or_lt with h | h
    · subst h; simp [M.zero, n71_gp_x0]
    · exact ⟨(hLam.2 y ⟨h, hy.2⟩).1.le, (hLam.2 y ⟨h, hy.2⟩).2.le⟩
  -- good points
  have gR : ∀ x ∈ Icc a n71_gp_x0, n77_e_good σ ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I) :=
    fun x hx ↦ n77_e_hgp_good_real hσ0 (hxb.le.trans hx.1) hx.2 (by positivity) hts
  have gL : ∀ y ∈ Icc (0 : ℝ) (n77_e_yp σ),
      n77_e_good σ (M.u (y * n77_e_eh) + ((t / 2 : ℝ) : ℂ) * I) :=
    fun y hy ↦ n77_e_hgp_good_lam hρ M hσ0 hσ1 hy.1 hy.2 (by positivity) hts
  have hDR : ∀ x ∈ Icc a n71_gp_x0, (x : ℂ) + (t / 2 : ℝ) * I + π / 2 ∈
      N52.n52_rot_Dphi φ := fun x hx ↦ (n77_e_good_spec hσ0 (gR x hx)).1
  have hDL : ∀ y ∈ Icc (0 : ℝ) (n77_e_yp σ), M.u (y * n77_e_eh) + (t / 2 : ℝ) * I + π / 2 ∈
      N52.n52_rot_Dphi φ := fun y hy ↦ (n77_e_good_spec hσ0 (gL y hy)).1
  have hW := (n77_e_hgp2c_U_open_convex hσp).1
  have hMc : ∀ u : ℂ, u + π / 2 ∈ N52.n52_rot_Dphi φ →
      ContinuousAt (n71_e_model τ φ) u := fun u hu ↦
    ((n77_e_hgp2c_model_diff ht hσp).differentiableAt (hW.mem_nhds hu)).continuousAt
  -- the pieces
  have hP1 := h1 t σ a ht ht2 hσ0 hσ1 ha0 hle
  have hP2 := h2 t σ ht ht2 hσ0 hσ1
  have hP3 := h3 t σ ht ht2 hσ0 hσ1
  have hP4 := h4 t σ a ht ht0 hσ0 hσ1 hxb.le hx0.le hDR
  have hP5 := h5 t σ ht ht0 hσ0 hσ1 hyps hDL
  have hP6 := h6 t σ a ht ht0 hσ0 hσ1 (hx0'.symm ▸ hx0.le) hga hwn
    (hleft a hxb.le hx0) hc hXn (hΛ' _ ⟨hyp0.le, hyps⟩).1
    (fun s hs ↦ n77_e_hgp_good_real hσ0 hxb.le hx0.le hs.1 (hs.2.trans hts))
    (fun l hl ↦ n77_e_hgp_good_minus hρ M hσ0 hσ1 hxb.le hx0 hga hwn
      (hlow σ hσ0 hσ1) hl.1 hl.2)
    (fun y hy ↦ by
      obtain ⟨hℓ, hG⟩ := n77_e_hell_lift hρ M hσ0 hσ1 (abs_le.2 hy)
      simpa using n77_e_hgood_of_ell hσ0 hG (by linarith) (le_refl 0)
        (by norm_num : (0 : ℝ) ≤ 0.001))
    (fun l hl ↦ n77_e_hgp_good_plus hρ M hσ0 hσ1 hl.1 hl.2)
    (fun s hs ↦ n77_e_hgp_good_lam hρ M hσ0 hσ1 hyp0.le le_rfl hs.1 (hs.2.trans hts))
    (fun x hx ↦ gR x hx) gL
  -- splitting the line integral
  set F : ℝ → ℂ := fun v ↦ V211.FI τ ((v : ℂ) + (t / 2 : ℝ) * I) with hF
  have hFi := hInt t σ ht ht2 hσ0 hσ1
  have e1 : ∫ v, F v = (∫ v in Iic a, F v) + ∫ v in Ioi a, F v :=
    (intervalIntegral.integral_Iic_add_Ioi hFi.integrableOn hFi.integrableOn).symm
  have e2 : ∫ v in Ioi a, F v = (∫ v in a..n71_gp_x0, F v) + ∫ v in Ioi n71_gp_x0, F v := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hFi.integrableOn hFi.integrableOn]; ring
  set Λf : ℝ → ℂ := fun y ↦ V211.FI τ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) *
    deriv M.u (y * n77_e_eh) * n77_e_eh with hΛf
  set Λm : ℝ → ℂ := fun y ↦ n71_e_model τ φ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) *
    deriv M.u (y * n77_e_eh) * n77_e_eh with hΛm
  have hcontF : ∀ y ∈ Icc (0 : ℝ) n77_e_ys,
      ContinuousAt (V211.FI τ) (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) := fun y hy ↦
    n71_gp2d_contAt_FI hτre (by simp; linarith [(hΛ' y hy).1])
  have hΛi1 : IntervalIntegrable Λf volume 0 (n77_e_yp σ) :=
    n77_e_hgp_ii_lam hρ M le_rfl hyp0.le hyps t
      (fun y hy ↦ hcontF y ⟨hy.1, hy.2.trans hyps⟩)
  have hΛi2 : IntervalIntegrable Λf volume (n77_e_yp σ) n77_e_ys :=
    n77_e_hgp_ii_lam hρ M hyp0.le hyps le_rfl t
      (fun y hy ↦ hcontF y ⟨hyp0.le.trans hy.1, hy.2⟩)
  have hΛmi : IntervalIntegrable Λm volume 0 (n77_e_yp σ) :=
    n77_e_hgp_ii_lam hρ M le_rfl hyp0.le hyps t (fun y hy ↦ hMc _ (hDL y hy))
  have hFii : IntervalIntegrable F volume a n71_gp_x0 := hFi.intervalIntegrable
  have hMii : IntervalIntegrable (fun x : ℝ ↦ n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I))
      volume a n71_gp_x0 :=
    n77_e_hgp_ii_comp hx0.le (by fun_prop) (fun x hx ↦ hMc _ (hDR x hx))
  have e4 : ∫ y in (0 : ℝ)..n77_e_ys, Λf y =
      (∫ y in (0 : ℝ)..(n77_e_yp σ), Λf y) + ∫ y in (n77_e_yp σ)..n77_e_ys, Λf y :=
    (intervalIntegral.integral_add_adjacent_intervals hΛi1 hΛi2).symm
  have e5 : ∫ v in a..n71_gp_x0, F v =
      (∫ x in a..n71_gp_x0, (F x - n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I))) +
        ∫ x in a..n71_gp_x0, n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I) := by
    rw [intervalIntegral.integral_sub hFii hMii]; ring
  have e6 : ∫ y in (0 : ℝ)..(n77_e_yp σ), Λf y =
      (∫ y in (0 : ℝ)..(n77_e_yp σ), (V211.FI τ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) -
        n71_e_model τ φ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) *
          deriv M.u (y * n77_e_eh) * n77_e_eh) + ∫ y in (0 : ℝ)..(n77_e_yp σ), Λm y := by
    have e : (fun y : ℝ ↦ (V211.FI τ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) -
        n71_e_model τ φ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) *
          deriv M.u (y * n77_e_eh) * n77_e_eh) = fun y ↦ Λf y - Λm y := by
      funext y; simp only [Λf, Λm]; ring
    rw [e, intervalIntegral.integral_sub hΛi1 hΛmi]; ring
  have hsh := hshift t σ ht ht2 hσ0 hσ1
  -- the total
  set R := ∫ r in Ioi (0 : ℝ), V211.FI τ (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6
  have htot : (∫ v, F v) - n77_e_liftI M t σ =
      (∫ v in Iic a, F v) +
      (∫ x in a..n71_gp_x0, (F x - n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I))) +
      (∫ y in (0 : ℝ)..(n77_e_yp σ), (V211.FI τ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) -
        n71_e_model τ φ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) *
          deriv M.u (y * n77_e_eh) * n77_e_eh) +
      ((∫ x in a..n71_gp_x0, n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I)) +
        (∫ y in (0 : ℝ)..(n77_e_yp σ), Λm y) - n77_e_liftI M t σ) +
      (∫ y in (n77_e_yp σ)..n77_e_ys, Λf y) + R := by
    rw [e1, e2, e5, hsh, e4, e6]; ring
  change ‖(∫ v, F v) - n77_e_liftI M t σ‖ ≤ _
  rw [htot]
  have hk1 := n77_e_hgp_pow_le ht ht1 C1 (k := k1) (K := K) (by omega)
  have hk2 := n77_e_hgp_pow_le ht ht1 C2 (k := k2) (K := K) (by omega)
  have hk3 := n77_e_hgp_pow_le ht ht1 C3 (k := k3) (K := K) (by omega)
  have hk4 := n77_e_hgp_pow_le ht ht1 C4 (k := k4) (K := K) (by omega)
  have hk5 := n77_e_hgp_pow_le ht ht1 C5 (k := k5) (K := K) (by omega)
  have hk6 : C6 ≤ |C6| / t ^ K := by
    have := n77_e_hgp_pow_le ht ht1 C6 (k := 0) (K := K) (by omega)
    simpa using this
  have hX := Real.exp_pos (-(n76_ss_gam σ / ‖τ‖))
  have hA := norm_nonneg (cexp (V211.A1 / τ))
  have b1 : C1 / t ^ k1 * ‖cexp (V211.A1 / τ)‖ * Real.exp (-(n76_ss_gam σ / ‖τ‖)) ≤
      |C1| / t ^ K * Ex := by rw [hEx, ← mul_assoc]; gcongr
  have b2 : C2 / t ^ k2 * ‖cexp (V211.A1 / τ)‖ * Real.exp (-(n76_ss_gam σ / ‖τ‖)) ≤
      |C2| / t ^ K * Ex := by rw [hEx, ← mul_assoc]; gcongr
  have b3 : C3 / t ^ k3 * ‖cexp (V211.A1 / τ)‖ * Real.exp (-(n76_ss_gam σ / ‖τ‖)) ≤
      |C3| / t ^ K * Ex := by rw [hEx, ← mul_assoc]; gcongr
  have b4 : C4 / t ^ k4 * ‖cexp (V211.A1 / τ)‖ * Real.exp (-(n76_ss_gam σ / ‖τ‖)) ≤
      |C4| / t ^ K * Ex := by rw [hEx, ← mul_assoc]; gcongr
  have b5 : C5 / t ^ k5 * ‖cexp (V211.A1 / τ)‖ * Real.exp (-(n76_ss_gam σ / ‖τ‖)) ≤
      |C5| / t ^ K * Ex := by rw [hEx, ← mul_assoc]; gcongr
  have b6 : C6 * Ex ≤ |C6| / t ^ K * Ex := mul_le_mul_of_nonneg_right hk6 hEx0
  calc _ ≤ ‖∫ v in Iic a, F v‖ +
        ‖∫ x in a..n71_gp_x0, (F x - n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I))‖ +
        ‖∫ y in (0 : ℝ)..(n77_e_yp σ), (V211.FI τ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) -
          n71_e_model τ φ (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I)) *
            deriv M.u (y * n77_e_eh) * n77_e_eh‖ +
        ‖(∫ x in a..n71_gp_x0, n71_e_model τ φ ((x : ℂ) + (t / 2 : ℝ) * I)) +
          (∫ y in (0 : ℝ)..(n77_e_yp σ), Λm y) - n77_e_liftI M t σ‖ +
        ‖∫ y in (n77_e_yp σ)..n77_e_ys, Λf y‖ + ‖R‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ |C1| / t ^ K * Ex + |C4| / t ^ K * Ex + |C5| / t ^ K * Ex + |C6| / t ^ K * Ex +
        |C3| / t ^ K * Ex + |C2| / t ^ K * Ex := by
        gcongr
        · exact hP1.trans b1
        · exact hP4.trans b4
        · exact hP5.trans b5
        · rw [hx0']; exact hP6.trans b6
        · exact hP3.trans b3
        · exact hP2.trans b2
    _ = (|C1| + |C2| + |C3| + |C4| + |C5| + |C6|) / t ^ K * ‖cexp (V211.A1 / τ)‖ *
        Real.exp (-(n76_ss_gam σ / ‖τ‖)) := by rw [hEx]; ring

end MockTheta.N77
