module

public import MockTheta.MinusSaddle
public import MockTheta.LemmaP242
public import MockTheta.LemmaP189bd
import Mathlib.Tactic

/-!
# v211: the saddle data and the integrand at `q = −1` (Lemmas P244, P245, soft forms)

In the variable `û = u + π/2` the saddle of `Φ_i` is `û₀ = π/3`, `z = i·e^{iu} = e^{iû}`, and
`Φ_i(u) = Φ̂(û)` with `Φ̂(û) = Φ_i(û − π/2)` (`PhiW`, the continuation of `Li₂`). The Morse lemma
gives the map `û(𝗌)` with `Φ̂(û(𝗌)) = A₁ − 𝗌²/2` on a disc, and two real points
`û(𝗌^±) = π/3 ± d` whose coordinates `𝗌^±` lie in the cones `0 < Im 𝗌⁺`, `2(Im 𝗌⁺)² ≤ (Re 𝗌⁺)²`
(and the reflected one for `𝗌⁻`): `SaddleData`. The integrand of Lemma P184 at `c = i` on the
line `Im u = t/2` is `e^{−iπ/4}A(û)e^{Φ_i(u)/τ}(1 + ∫₀^∞ e^{−s/τ}E(û, s) ds)` (Lemma P239 (b)),
and the part `s > 1/2` of the integral is `O(e^{−ϰ/4})` (Lemma P244 (b)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.V211

/-- `A₁ = iV/2`. -/
def A1 : ℂ := V210.Vcl / 2 * I

/-- `Φ̂(û) = Φ_i(û − π/2)`, with the continuation of `Li₂`. -/
def PhiW (w : ℂ) : ℂ := V189.PhiIc (w - π / 2)

/-- Where `A`, `Φ̂` are holomorphic and `(û, s) ∈ Ω` for `|s| ≤ 1/2` (the cut `s₁ = 1/2`). -/
def GdW : Set ℂ := {w | 1 - cexp (I * w) ∈ slitPlane ∧ 1 / 2 < π * infDist w V210.S2pi}

/-- `û₀ = π/3`. -/
def w0 : ℂ := ((π / 3 : ℝ) : ℂ)

lemma cexp_I_pi_div_two : cexp (I * (π / 2 : ℂ)) = I := by
  rw [mul_comm, Complex.exp_mul_I,
    show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, ← ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma I_mul_cexp (u : ℂ) : I * cexp (I * u) = cexp (I * (u + π / 2)) := by
  rw [mul_add, Complex.exp_add, cexp_I_pi_div_two, mul_comm]

lemma isOpen_GdW : IsOpen GdW :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_infDist_pt _)))

lemma norm_w0 : ‖w0‖ = π / 3 := by
  rw [w0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma w0_mem : w0 ∈ GdW := by
  refine ⟨mem_slitPlane_iff.2 (Or.inl ?_), ?_⟩
  · rw [w0, mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three]
    simp only [sub_re, one_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_zero]
    norm_num
  · rw [V210.infDist_S2pi (by rw [norm_w0]; linarith [Real.pi_pos]), norm_w0]
    nlinarith [Real.pi_gt_three]

lemma differentiableAt_PhiW {w : ℂ} (hw : 1 - cexp (I * w) ∈ slitPlane) :
    DifferentiableAt ℂ PhiW w := by
  have h : I * cexp (I * (w - π / 2)) ∈ V189.Uslit := by
    change 1 - I * cexp (I * (w - π / 2)) ∈ slitPlane
    rwa [I_mul_cexp, sub_add_cancel]
  exact ((V189.hasDerivAt_PhiIc h).comp_sub_const w (π / 2 : ℂ)).differentiableAt

lemma differentiableAt_Aamp' {w : ℂ} (hw : 1 - cexp (I * w) ∈ slitPlane) :
    DifferentiableAt ℂ V210.Aamp w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - cexp (I * w)) w := by fun_prop
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * w / 2)) w).mul
    (h1.cpow (differentiableAt_const _) hw)

/-! ### The saddle data -/

/-- The output of the soft Lemma P245: the map `û(𝗌)` on `|𝗌| < R ≤ 1` with values in a closed
disc about `π/3` inside `GdW`, `Φ̂(û(𝗌)) = A₁ − 𝗌²/2`, and the two real points
`π/3 ± d = û(𝗌^±)` with `𝗌^±` in the cones. -/
structure SaddleData where
  uh : ℂ → ℂ
  R : ℝ
  ρ1 : ℝ
  d : ℝ
  sp : ℂ
  sm : ℂ
  hR : 0 < R
  hR1 : R ≤ 1
  hρ1 : 0 < ρ1
  hball : closedBall w0 ρ1 ⊆ GdW
  diff : DifferentiableOn ℂ uh (ball 0 R)
  maps : MapsTo uh (ball 0 R) (ball w0 ρ1)
  phi : ∀ s ∈ ball (0 : ℂ) R, PhiW (uh s) = A1 - s ^ 2 / 2
  hd : 0 < d
  hdρ : d < 3 * ρ1 / 4
  sp_norm : ‖sp‖ < R
  sm_norm : ‖sm‖ < R
  sp_eq : uh sp = w0 + d
  sm_eq : uh sm = w0 - d
  sp_re : 0 < sp.re
  sp_im : 0 < sp.im
  sp_cone : 2 * sp.im ^ 2 ≤ sp.re ^ 2
  sm_re : sm.re < 0
  sm_im : sm.im < 0
  sm_cone : 2 * sm.im ^ 2 ≤ sm.re ^ 2

/-- The open cone `0 < Re z`, `0 < Im z`, `2(Im z)² < (Re z)²`. -/
def Kcone : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ 2 * z.im ^ 2 < z.re ^ 2}

lemma isOpen_Kcone : IsOpen Kcone :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (f := fun z : ℂ ↦ 2 * z.im ^ 2) (g := fun z : ℂ ↦ z.re ^ 2) (by fun_prop)
      (by fun_prop)))

lemma βA_slit : V189.βA ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  rw [V189.βA, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, ofReal_re, ofReal_im, add_re, mul_im, I_re, I_im, add_im, mul_zero,
    sub_zero, zero_mul, mul_one, zero_add]
  have := Real.cos_pos_of_mem_Ioo (x := π / 6)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

lemma βA_sqrt_mem : V189.βA ^ (1 / 2 : ℂ) ∈ Kcone := by
  set L : ℂ := ((Real.log (√3 / 2) : ℝ) : ℂ) + ((π / 6 : ℝ) : ℂ) * I
  have hL : cexp L = V189.βA := by
    rw [V189.βA, Complex.exp_add, ← ofReal_exp, Real.exp_log (by positivity)]
  have hLim : L.im = π / 6 := by simp [L]
  have hβ0 : V189.βA ≠ 0 := by rw [← hL]; exact Complex.exp_ne_zero _
  have e : V189.βA ^ (1 / 2 : ℂ) = cexp (L / 2) := by
    rw [cpow_def_of_ne_zero hβ0, ← hL, Complex.log_exp (by rw [hLim]; linarith [Real.pi_pos])
      (by rw [hLim]; linarith [Real.pi_pos])]
    ring_nf
  have hre : (L / 2).re = Real.log (√3 / 2) / 2 := by simp [L]
  have him : (L / 2).im = π / 12 := by
    rw [Complex.div_ofNat_im, hLim]; ring
  rw [e]
  set a := Real.exp (Real.log (√3 / 2) / 2)
  have ha : 0 < a := Real.exp_pos _
  have hs0 : 0 < Real.sin (π / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc0 : 0 < Real.cos (π / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs1 : Real.sin (π / 12) < 0.27 :=
    (Real.sin_lt (by positivity)).trans (by linarith [Real.pi_lt_d2])
  have hsc := Real.sin_sq_add_cos_sq (π / 12)
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.exp_re, hre, him]; positivity
  · rw [Complex.exp_im, hre, him]; positivity
  · rw [Complex.exp_re, Complex.exp_im, hre, him, mul_pow, mul_pow]
    have : 2 * Real.sin (π / 12) ^ 2 < Real.cos (π / 12) ^ 2 := by nlinarith
    have ha2 : 0 < a ^ 2 := by positivity
    nlinarith

lemma zA_eq (x : ℂ) : V189.zA x = cexp (I * (w0 + x)) := by
  rw [V189.zA, I_mul_cexp]; congr 2; rw [w0]; push_cast; ring

lemma PsiA_eq (x : ℂ) : V189.PsiA x = PhiW (w0 + x) - A1 := by
  rw [V189.PsiA, PhiW, A1]; congr 2; rw [w0]; push_cast; ring

theorem exists_saddleData : Nonempty SaddleData := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_GdW w0 w0_mem
  set ρ1 := ε / 2 with hρ1def
  have hρ1 : 0 < ρ1 := by positivity
  have hcb : closedBall w0 ρ1 ⊆ GdW :=
    (closedBall_subset_ball (by rw [hρ1def]; linarith)).trans hεs
  have hmem : ∀ x ∈ ball (0 : ℂ) ρ1, w0 + x ∈ GdW := fun x hx ↦ by
    refine hcb ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.1 hx).le
  have hdiff : DifferentiableOn ℂ V189.PsiA (ball 0 ρ1) := fun x hx ↦ by
    have h : V189.zA x ∈ V189.Uslit := by
      change 1 - V189.zA x ∈ slitPlane
      rw [zA_eq]; exact (hmem x hx).1
    exact (V189.hasDerivAt_PsiA h).differentiableAt.differentiableWithinAt
  have M := (morse_exists hρ1 hdiff V189.PsiA_zero V189.deriv_PsiA_zero
    V189.deriv2_PsiA_zero βA_slit).some
  set Rm := min M.R 1
  have hRm : 0 < Rm := lt_min M.hR one_pos
  have hsub : ball (0 : ℂ) Rm ⊆ ball 0 M.R := ball_subset_ball (min_le_left _ _)
  -- the choice of `d`
  have hw : ∀ᶠ v in 𝓝 (0 : ℂ), M.w v ∈ Kcone :=
    M.wcont.eventually_mem (isOpen_Kcone.mem_nhds (by rw [M.w0]; exact βA_sqrt_mem))
  have hSc : ContinuousAt (fun v : ℂ ↦ v * M.w v) 0 := continuousAt_id.mul M.wcont
  have hS : ∀ᶠ v in 𝓝 (0 : ℂ), v * M.w v ∈ ball (0 : ℂ) Rm :=
    hSc.eventually_mem (by rw [zero_mul]; exact ball_mem_nhds 0 hRm)
  have hd0 : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ ball (0 : ℂ) M.d0 := ball_mem_nhds 0 M.hd0
  obtain ⟨ε', hε', hε's⟩ := Metric.eventually_nhds_iff_ball.1 ((hw.and hS).and hd0)
  set d := min (ε' / 2) (ρ1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdε : d < ε' := (min_le_left _ _).trans_lt (by linarith)
  have hp : (d : ℂ) ∈ ball (0 : ℂ) ε' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hd.le]; exact hdε
  have hm : (-(d : ℂ)) ∈ ball (0 : ℂ) ε' := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hd.le]; exact hdε
  obtain ⟨⟨hpK, hpS⟩, hpd⟩ := hε's _ hp
  obtain ⟨⟨hmK, hmS⟩, hmd⟩ := hε's _ hm
  have hpl := (M.left _ hpd).2
  have hml := (M.left _ hmd).2
  refine ⟨⟨fun s ↦ w0 + M.U s, Rm, ρ1, d, (d : ℂ) * M.w d, -(d : ℂ) * M.w (-(d : ℂ)), hRm,
    min_le_right _ _, hρ1, hcb, ?_, ?_, ?_, hd, (min_le_right _ _).trans_lt (by linarith), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (differentiableOn_const _).add (M.diff.mono hsub)
  · intro s hs
    have h := M.maps (hsub hs)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 h
  · intro s hs
    have h := M.eq s (hsub hs)
    rw [PsiA_eq] at h; linear_combination h
  · exact mem_ball_zero_iff.1 hpS
  · exact mem_ball_zero_iff.1 hmS
  · simp only [hpl]
  · simp only [hml]; ring
  · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; exact mul_pos hd hpK.1
  · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; exact mul_pos hd hpK.2.1
  · simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, mul_pow]
    nlinarith [hpK.2.2, sq_nonneg d]
  · simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith [mul_pos hd hmK.1]
  · simp only [neg_mul, neg_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    linarith [mul_pos hd hmK.2.1]
  · simp only [neg_mul, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, neg_sq, mul_pow]
    nlinarith [hmK.2.2, sq_nonneg d]

/-! ### The integrand of Lemma P184 at `c = i` on the line `Im u = L` -/

/-- The integrand of Lemma P184 at `c = i`. -/
def FI (τ u : ℂ) : ℂ := cexp (I * u / 2) * cexp (-u ^ 2 / (2 * τ)) *
  (∏' k : ℕ, (1 - I * cexp (I * u) * cexp (-2 * τ) ^ k))⁻¹

lemma gc_eq_FI {τ : ℂ} (hτ : 0 < τ.re) {L : ℝ} (hL : 0 < L) :
    V189.gc I τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * ∫ v : ℝ, FI τ (v + L * I) :=
  V189.gc_eq_integral_line (by simp) hτ hL

/-- Lemma P239 (b) at `û = u + π/2`: the integrand is
`e^{−iπ/4}A(û)e^{Φ̂(û)/τ}(1 + ∫₀^∞ e^{−s/τ}E(û, s) ds)`. -/
lemma FI_eq {τ u : ℂ} (hτ : 0 < τ.re) (hu : 0 < u.im) :
    FI τ u = cexp (-(π / 4 : ℂ) * I) * V210.Aamp (u + π / 2) *
      cexp (PhiW (u + π / 2) / τ) * (1 + V210.LapE τ (u + π / 2)) := by
  have hû : 0 < (u + π / 2 : ℂ).im := by simpa using hu
  obtain ⟨h1, h2, -⟩ := V210.lemmaP239_b hû hτ
  have hz : I * cexp (I * u) = cexp (I * (u + π / 2)) := I_mul_cexp u
  have hzn : ‖cexp (I * (u + π / 2))‖ < 1 := V210.norm_exp_Iu_lt hû
  have hz1 : cexp (I * (u + π / 2)) ≠ 1 := fun h ↦ by
    rw [h, norm_one] at hzn; exact lt_irrefl _ hzn
  have hPhi : PhiW (u + π / 2) = -u ^ 2 / 2 + V210.Li2 (cexp (I * (u + π / 2))) / 2 := by
    rw [PhiW, add_sub_cancel_right, V189.PhiIc, hz, V189.Li2c_eq_Li2 hzn.le hz1]
  rw [FI, hz, h1.tprod_eq, h2, V210.Aamp, V210.LapE, hPhi]
  have e1 : cexp (-(π / 4 : ℂ) * I) * cexp (I * (u + π / 2) / 2) = cexp (I * u / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-u ^ 2 / (2 * τ)) * cexp (V210.Li2 (cexp (I * (u + π / 2))) / (2 * τ)) =
      cexp ((-u ^ 2 / 2 + V210.Li2 (cexp (I * (u + π / 2))) / 2) / τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← e1, ← e2]; ring

/-! ### Lemma P244 (b): the part `s > 1/2` of the Laplace integral -/

lemma cz_le_line {w : ℂ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hw : w.im = t / 2) :
    V210.cz (cexp (I * w)) ≤ 2 / (3 * t) := by
  have hn : ‖cexp (I * w)‖ = Real.exp (-(t / 2)) := by rw [V210.norm_cexp_I_mul, hw]
  have h1 := V189.one_sub_exp_neg_ge (L := t / 2) (by positivity) (by linarith)
  have h2 : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [V210.cz, hn]
  calc Real.exp (-(t / 2)) / (6 * (1 - Real.exp (-(t / 2)))) ≤ 1 / (6 * (t / 2 / 2)) :=
        div_le_div₀ zero_le_one h2 (by positivity) (by linarith)
    _ = 2 / (3 * t) := by field_simp; ring

/-- The constant of Lemma P244 (b). -/
def CT : ℝ := 64 / 3 * Real.exp (64 / 3)

/-- **Lemma P244 (b)**, the tail: on `Im û = t/2`, `|∫_{1/2}^∞ e^{−s/τ}E(û, s) ds| ≤ C·e^{−ϰ/4}`. -/
lemma lapE_tail {w : ℂ} {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : σ ^ 2 ≤ 15)
    (hw : w.im = t / 2) :
    ‖V210.LapE ((t : ℂ) * (1 + σ * I)) w -
        ∫ s in (0 : ℝ)..(1 / 2), cexp (-(s : ℂ) / ((t : ℂ) * (1 + σ * I))) *
          V210.Econv (w, (s : ℂ))‖ ≤
      CT * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  have hw0 : 0 < w.im := by rw [hw]; positivity
  have hz := V210.norm_exp_Iu_lt hw0
  set c := V210.cz (cexp (I * w))
  have hc : 0 ≤ c := V210.cz_nonneg hz
  have hc2 : c ≤ 2 / (3 * t) := cz_le_line ht ht1 hw
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκre : (1 / τ).re = κ := V210.re_inv_tau ht
  have hκt : 1 / κ ≤ 16 * t := by rw [hκ, one_div_one_div]; nlinarith
  have hcκ : c / (κ / 2) ≤ 64 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : c * (1 / κ) ≤ 2 / (3 * t) * (16 * t) := mul_le_mul hc2 hκt (by positivity)
      (by positivity)
    have e : 2 / (3 * t) * (16 * t) = 32 / 3 := by field_simp; ring
    rw [e] at this
    have : c = c * (1 / κ) * κ := by field_simp
    nlinarith
  have hi := V210.integrableOn_lapE hw0 hτ
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsplit : V210.LapE τ w - ∫ s in (0 : ℝ)..(1 / 2), cexp (-(s : ℂ) / τ) *
      V210.Econv (w, (s : ℂ)) =
        ∫ s in Ioi (1 / 2 : ℝ), cexp (-(s : ℂ) / τ) * V210.Econv (w, (s : ℂ)) := by
    rw [V210.LapE, ← Ioc_union_Ioi_eq_Ioi h12, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi h12)), intervalIntegral.integral_of_le h12]
    ring
  rw [hsplit]
  set K := c * Real.exp (64 / 3)
  have hint := (exp_neg_integrableOn_Ioi (1 / 2) (by positivity : 0 < κ / 2)).const_mul K
  refine (norm_integral_le_of_norm_le hint ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := h12.trans (le_of_lt hs)
    rw [norm_mul, V210.norm_cexp_neg_div, hκre]
    have h1 := V210.norm_Econv_real_le hz s
    rw [abs_of_nonneg hs0] at h1
    have h2 : 2 * √(c * s) ≤ κ / 2 * s + c / (κ / 2) := V210.two_sqrt_le hc hs0 (by positivity)
    calc Real.exp (-κ * s) * ‖V210.Econv (w, (s : ℂ))‖
        ≤ Real.exp (-κ * s) * (c * Real.exp (κ / 2 * s + 64 / 3)) := by
          gcongr; exact h1.trans (by gcongr; linarith)
      _ = K * Real.exp (-(κ / 2) * s) := by
          simp only [K]
          rw [Real.exp_add, show -(κ / 2) * s = -κ * s + κ / 2 * s by ring, Real.exp_add]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq]
    simp only [K, CT]
    have e : Real.exp (-(κ / 2) * (1 / 2)) = Real.exp (-κ / 4) := by ring_nf
    rw [e]
    have hc' : c * (1 / (κ / 2)) ≤ 64 / 3 := by rw [mul_one_div]; exact hcκ
    calc c * Real.exp (64 / 3) * (Real.exp (-κ / 4) / (κ / 2))
        = c * (1 / (κ / 2)) * Real.exp (64 / 3) * Real.exp (-κ / 4) := by ring
      _ ≤ 64 / 3 * Real.exp (64 / 3) * Real.exp (-κ / 4) := by gcongr
      _ = 64 / 3 * Real.exp (64 / 3) * Real.exp (-(1 / (t * (1 + σ ^ 2))) / 4) := by
          rw [hκ]

/-! ### The real axis (Lemma P245 (e)) -/

lemma re_PhiI_sub_A1 (v : ℝ) {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) :
    ((V189.PhiI v - A1) / ((t : ℂ) * (1 + σ * I))).re ≤
      -(3 / 8) * (v + π / 6) ^ 2 * (1 / (t * (1 + σ ^ 2))) := by
  obtain ⟨h1, -, h3, -⟩ := V189.lemmaP187_a
  rw [V189.re_div_sector _ ht]
  have hre : (V189.PhiI v - A1).re = (V189.PhiI v).re := by simp [A1]
  have him : (V189.PhiI v - A1).im = (V189.PhiI v).im - V210.Vcl / 2 := by simp [A1]
  rw [hre, him]
  have a := h1 v
  have b := (abs_le.1 (h3 v).2).2
  have hp : 0 < t * (1 + σ ^ 2) := by positivity
  rw [div_le_iff₀ hp]
  have : 1 / (t * (1 + σ ^ 2)) * (t * (1 + σ ^ 2)) = 1 := by field_simp
  nlinarith [mul_nonneg hσ (show 0 ≤ V210.Vcl / 2 - (V189.PhiI v).im by linarith)]

lemma PhiW_real {v : ℝ} (h : cexp (I * ((v : ℂ) + π / 2)) ≠ 1) :
    PhiW ((v : ℂ) + π / 2) = V189.PhiI v := by
  rw [PhiW, add_sub_cancel_right, V189.PhiIc, V189.PhiI, I_mul_cexp,
    V189.Li2c_eq_Li2 (by rw [V210.norm_cexp_I_mul]; simp) h]

end MockTheta.V211

namespace MockTheta.V189

/-- `integrand_le` with the hypothesis on `Φ_c` at the point `v` only. -/
lemma integrand_le_pt {c : ℂ} (hc : ‖c‖ = 1) {t σ E K κ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hσ : |σ| ≤ √15) (hκ : 0 < κ)
    {v : ℝ} (hΦ : ((-(v : ℂ) ^ 2 / 2 + V210.Li2 (c * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re ≤ E / t + K - κ * v ^ 2) :
    ‖cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I) / 2) *
        cexp (-(v + ((t / 2 : ℝ) : ℂ) * I) ^ 2 / (2 * (t * (1 + σ * I)))) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I)) *
          cexp (-2 * (t * (1 + σ * I))) ^ k))⁻¹‖ ≤
      4 / t * Real.exp (K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ)) * Real.exp (E / t) *
        Real.exp (-(κ / 2) * v ^ 2) := by
  set τ : ℂ := t * (1 + σ * I) with hτdef
  set L : ℝ := t / 2 with hLdef
  have hL : 0 < L := by positivity
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hSec : τ ∈ Sec := ⟨by rw [hre]; exact ht, by
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hSec.1; rw [h, Complex.zero_re] at this; linarith
  have hnτ : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  set u : ℂ := c * cexp (I * v)
  have hu : ‖u‖ = 1 := by rw [norm_mul, hc, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  set w : ℂ := c * cexp (I * (v + (L : ℂ) * I))
  have hwu : w = (Real.exp (-L) : ℂ) * u := by
    simp only [w, u]
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ‖w‖ = Real.exp (-L) := by
    rw [hwu, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hw1 (norm_Q_lt (hre ▸ ht : 0 < τ.re))
  have hprod : (∏' k : ℕ, (1 - w * cexp (-2 * τ) ^ k))⁻¹ = cexp (V210.logPoch w τ) := by
    rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]; rfl
  rw [hprod, logPoch_formula hSec hw1, ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  set Φv : ℂ := -(v : ℂ) ^ 2 / 2 + V210.Li2 u / 2
  set D : ℂ := (-((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2) / 2 + (V210.Li2 w - V210.Li2 u) / 2
  have hsplit : I * (v + (L : ℂ) * I) / 2 + -(v + (L : ℂ) * I) ^ 2 / (2 * τ) +
      (V210.Li2 w / (2 * τ) - Complex.log (1 - w) / 2 + Rrem w τ) =
      I * (v + (L : ℂ) * I) / 2 + Φv / τ + D / τ - Complex.log (1 - w) / 2 + Rrem w τ := by
    simp only [Φv, D]; field_simp; ring
  rw [hsplit]
  simp only [add_re, sub_re]
  -- the pieces
  have e1 : (I * (v + (L : ℂ) * I) / 2).re = -L / 2 := by simp
  have e2 := hΦ
  have e3 : (D / τ).re ≤ |v| / 2 + t / 8 + (3 + Real.log (2 / t)) / 4 := by
    have hD : ‖D‖ ≤ |v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2 := by
      have hq : -((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2 = -(2 * v * L * I) + (L : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      have hq' : ‖-(2 * (v : ℂ) * L * I) + (L : ℂ) ^ 2‖ ≤ 2 * |v| * L + L ^ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_of_pos hL]
      have hli := norm_Li2_sub_le hL (by linarith) hu
      rw [← hwu] at hli
      simp only [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_ofNat, hq]
      linarith
    have hLt : L * (3 + Real.log (1 / L)) / 2 / t = (3 + Real.log (2 / t)) / 4 := by
      simp only [hLdef]; rw [show 1 / (t / 2) = 2 / t by field_simp]; field_simp; ring
    calc (D / τ).re ≤ ‖D / τ‖ := Complex.re_le_norm _
      _ = ‖D‖ / ‖τ‖ := norm_div _ _
      _ ≤ ‖D‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hnτ
      _ ≤ (|v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2) / t := by gcongr
      _ = |v| / 2 + t / 8 + L * (3 + Real.log (1 / L)) / 2 / t := by
          simp only [hLdef]; field_simp; ring
      _ = _ := by rw [hLt]
  have e4 : (-(Complex.log (1 - w) / 2)).re ≤ Real.log (4 / t) / 2 := by
    have h1w : L / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, hwn] at this
      linarith [one_sub_exp_neg_ge hL.le (by linarith : L ≤ 1)]
    have : (-(Complex.log (1 - w) / 2)).re = -Real.log ‖1 - w‖ / 2 := by
      simp [Complex.log_re]; ring
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (L / 2) = -Real.log (4 / t) := by
      rw [← Real.log_inv]; congr 1; simp only [hLdef]; field_simp; norm_num
    linarith
  have e5 : (Rrem w τ).re ≤ 16 / 3 :=
    (Complex.re_le_norm _).trans (norm_Rrem_le_const hSec (by rw [hwn, hre]))
  -- assembling
  have hlog : Real.log (2 / t) ≤ Real.log (4 / t) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog0 : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hv : |v| / 2 - κ * v ^ 2 ≤ -(κ / 2) * v ^ 2 + 1 / (8 * κ) := by
    have : 0 ≤ (κ / 2) * (|v| - 1 / (2 * κ)) ^ 2 := by positivity
    have e : (κ / 2) * (|v| - 1 / (2 * κ)) ^ 2 = κ / 2 * v ^ 2 - |v| / 2 + 1 / (8 * κ) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have htot : -L / 2 + (Φv / τ).re + (D / τ).re + (-(Complex.log (1 - w) / 2)).re +
      (Rrem w τ).re ≤ Real.log (4 / t) + ((K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ)) +
        (E / t + -(κ / 2) * v ^ 2)) := by
    linarith
  rw [show (-(Complex.log (1 - w) / 2)).re = -(Complex.log (1 - w) / 2).re by simp] at htot
  rw [e1]
  calc Real.exp _ ≤ Real.exp (Real.log (4 / t) + ((K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ)) +
        (E / t + -(κ / 2) * v ^ 2))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; simp only [Real.exp_add]; ring

end MockTheta.V189
