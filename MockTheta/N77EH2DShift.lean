module

public import MockTheta.N77EH2DShiftA
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 1: the line `Im u = t/2` moved onto `Λ_R ∪ Γ_R`

For `0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20` and `τ = t(1 + iσ)`:

  `∫_{x₀}^∞ 𝔦(v + it/2) dv = ∫_{Λ_R + it/2} 𝔦 + ∫_{Γ_R + it/2} 𝔦`,

with `Λ_R : y ↦ u(y·e^{iθ*/2})`, `0 ≤ y ≤ y*`, from `x₀` to `p`, and `Γ_R : r ↦ p + re^{iπ/6}`
(`n77_e_hgp2d_shift`). For `R = n` the integrand has a primitive on a disc `ball(iK, K)` in the
upper half-plane that contains the line piece `[x₀, X] + it/2`, `Λ_R + it/2`, `Γ_R[0, R] + it/2`
and the vertical segment from `X + it/2` to `q_R + it/2`, `q_R = p + Re^{iπ/6}`, `X = Re q_R`
(a point `z` with `Im z ≥ t/2`, `|z| ≤ D` lies in it for `K = D²/t + 1`); as `n → ∞` the vertical
piece tends to `0` and the other two integrals converge (`N71GP2DShiftA`).
-/

@[expose] public section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- A point with `Im z ≥ t/2` and `|z| ≤ D` lies in `ball(iK, K)`, `K = D²/t + 1`. -/
lemma n77_e_hgp2d_mem_disc {t D : ℝ} (ht : 0 < t) {z : ℂ} (h1 : t / 2 ≤ z.im) (h2 : ‖z‖ ≤ D) :
    z ∈ ball (((D ^ 2 / t + 1 : ℝ) : ℂ) * I) (D ^ 2 / t + 1) := by
  set K := D ^ 2 / t + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKt : K * t = D ^ 2 + t := by rw [hK]; field_simp
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hD2 : ‖z‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hz0 h2 2
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖z - (K : ℂ) * I‖ ^ 2 < K ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_mul, add_zero]
    nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hK0.le two_ne_zero).1 hsq

/-- `ball(iK, K)` lies in the upper half-plane. -/
lemma n77_e_hgp2d_disc_sub {K : ℝ} : ball ((K : ℂ) * I) K ⊆ {u : ℂ | 0 < u.im} := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h := (abs_im_le_norm (z - (K : ℂ) * I)).trans_lt hz
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
    add_zero] at h
  show 0 < z.im
  rw [abs_lt] at h; linarith [h.1]

/-- The fundamental theorem of calculus along a path, for a primitive on `U`. -/
lemma n77_e_hgp2d_ftc {P F : ℂ → ℂ} {U : Set ℂ} (hP : ∀ z ∈ U, HasDerivAt P (F z) z)
    {g g' : ℝ → ℂ} {a b : ℝ} (hg : ∀ r ∈ uIcc a b, HasDerivAt g (g' r) r)
    (hU : ∀ r ∈ uIcc a b, g r ∈ U)
    (hint : IntervalIntegrable (fun r ↦ F (g r) * g' r) volume a b) :
    ∫ r in a..b, F (g r) * g' r = P (g b) - P (g a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P ∘ g)
    (fun r hr ↦ (hP _ (hU r hr)).comp r (hg r hr)) hint

lemma n77_e_hgp2d_sqrt3 : √3 / 2 ≤ 1 := by
  have : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma n77_e_hgp2d_norm_le {z : ℂ} {a b : ℝ} (ha : |z.re| ≤ a) (hb : |z.im| ≤ b) : ‖z‖ ≤ a + b :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ha hb)

/-- `y* < √(2ρ)` for `ρ ≥ 0.482`. -/
lemma n77_e_hgp2d_ys_lt {ρ : ℝ} (hρ : 0.482 ≤ ρ) : n77_e_ys < √(2 * ρ) := by
  have h := (abs_lt.1 n77_e_hXi_norm).2
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num at h ⊢; linarith)

lemma n77_e_hgp2d_norm_eh : ‖n77_e_eh‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma n77_e_hgp2d_mem_ball {ρ : ℝ} (hρ : 0.482 ≤ ρ) {y : ℝ} (hy : y ∈ uIcc 0 n77_e_ys) :
    (y : ℂ) * n77_e_eh ∈ ball (0 : ℂ) (√(2 * ρ)) := by
  have hys0 : 0 ≤ n77_e_ys := Real.sqrt_nonneg _
  rw [uIcc_of_le hys0] at hy
  rw [mem_ball_zero_iff, norm_mul, n77_e_hgp2d_norm_eh, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hy.1]
  exact hy.2.trans_lt (n77_e_hgp2d_ys_lt hρ)

/-- The path `Λ_R + it/2` and its derivative. -/
lemma n77_e_hgp2d_lam_deriv {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) (L : ℝ) {y : ℝ}
    (hy : y ∈ uIcc 0 n77_e_ys) :
    HasDerivAt (fun y : ℝ ↦ M.u ((y : ℂ) * n77_e_eh) + (L : ℂ) * I)
      (deriv M.u ((y : ℂ) * n77_e_eh) * n77_e_eh) y := by
  have hd : DifferentiableAt ℂ M.u ((y : ℂ) * n77_e_eh) :=
    M.diff.differentiableAt (isOpen_ball.mem_nhds (n77_e_hgp2d_mem_ball hρ hy))
  have h1 : HasDerivAt (fun w : ℂ ↦ w * n77_e_eh) n77_e_eh (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).mul_const n77_e_eh
  have h2 := (hd.hasDerivAt.comp (y : ℂ) h1).add_const ((L : ℂ) * I)
  exact h2.comp_ofReal

/-- The integrand on `Λ_R + it/2` is continuous on `[0, y*]`. -/
lemma n77_e_hgp2d_lam_cont {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {τ : ℂ}
    (hτ : 0 < τ.re) {L : ℝ} (hL : 0 < L)
    (hΛ : ∀ y ∈ Icc (0 : ℝ) n77_e_ys, 0 ≤ (M.u (y * n77_e_eh)).im) :
    ContinuousOn (fun y : ℝ ↦ V211.FI τ (M.u ((y : ℂ) * n77_e_eh) + (L : ℂ) * I) *
      deriv M.u ((y : ℂ) * n77_e_eh) * n77_e_eh) (uIcc 0 n77_e_ys) := by
  intro y hy
  have hys0 : 0 ≤ n77_e_ys := Real.sqrt_nonneg _
  have hb := n77_e_hgp2d_mem_ball hρ hy
  have hcu : ContinuousAt (fun y : ℝ ↦ M.u ((y : ℂ) * n77_e_eh) + (L : ℂ) * I) y :=
    (n77_e_hgp2d_lam_deriv hρ M L hy).continuousAt
  have him : 0 < (M.u ((y : ℂ) * n77_e_eh) + (L : ℂ) * I).im := by
    have := hΛ y (by rwa [uIcc_of_le hys0] at hy)
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero]
    linarith
  have hF := (n71_gp2d_contAt_FI hτ him).comp
    (f := fun y : ℝ ↦ M.u ((y : ℂ) * n77_e_eh) + (L : ℂ) * I) hcu
  have hdd : ContinuousAt (deriv M.u) ((y : ℂ) * n77_e_eh) :=
    ((M.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
  have hD : ContinuousAt (fun y : ℝ ↦ deriv M.u ((y : ℂ) * n77_e_eh)) y :=
    hdd.comp (f := fun y : ℝ ↦ (y : ℂ) * n77_e_eh) (by fun_prop)
  exact ((hF.mul hD).mul continuousAt_const).continuousWithinAt

/-- The identity for `R = n`: `∫_{x₀}^{X} = ∫_Λ + ∫_{Γ[0,n]} − ∫_vert`. -/
lemma n77_e_hgp2d_shift_n {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ)
    (hΛ : ∀ y ∈ Icc (0 : ℝ) n77_e_ys,
      0 ≤ (M.u (y * n77_e_eh)).im ∧ n71_gp_x0 ≤ (M.u (y * n77_e_eh)).re)
    (hp : M.u (n77_e_ys * n77_e_eh) = n76_kk_p) {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (hσ : 0 ≤ σ) (n : ℕ) :
    ∫ v in n71_gp_x0..(n76_kk_p + (n : ℝ) * n71_c_w6).re,
        V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I) =
      (∫ y in (0 : ℝ)..n77_e_ys, V211.FI (n71_tau t σ)
          (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh) +
        (∫ r in (0 : ℝ)..(n : ℝ), V211.FI (n71_tau t σ)
          (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6) -
        ∫ s in (0 : ℝ)..(n76_kk_p + (n : ℝ) * n71_c_w6).im, V211.FI (n71_tau t σ)
          (((n76_kk_p + (n : ℝ) * n71_c_w6).re : ℂ) + (t / 2 : ℝ) * I + (s : ℂ) * I) * I := by
  set τ := n71_tau t σ with hτdef
  have hτ : 0 < τ.re := n71_gp2d_tau_re ht σ
  set L : ℝ := t / 2 with hLdef
  have hL : 0 < L := by positivity
  set R : ℝ := (n : ℝ) with hRdef
  have hR : 0 ≤ R := Nat.cast_nonneg n
  set q := n76_kk_p + (R : ℂ) * n71_c_w6 with hqdef
  have hqre : q.re = 0.475371213849 + R * (√3 / 2) := by
    simpa [hqdef] using n77_e_hgp2d_ray_re R 0
  have hqim : q.im = 0.347123554234 + R / 2 := by simpa [hqdef] using n77_e_hgp2d_ray_im R 0
  have hs3 := n77_e_hgp2d_sqrt3
  have hs30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  set D : ℝ := 4 + 2 * R with hD
  set K : ℝ := D ^ 2 / t + 1 with hK
  obtain ⟨P, hP⟩ := ((n71_gp2d_diff_FI hτ).mono (n77_e_hgp2d_disc_sub (K := K))).isExactOn_ball
  have hmem : ∀ z : ℂ, L ≤ z.im → |z.re| ≤ 2 + R → |z.im| ≤ 2 + R →
      z ∈ ball ((K : ℂ) * I) K := fun z h1 h2 h3 ↦
    n77_e_hgp2d_mem_disc ht (by linarith) ((n77_e_hgp2d_norm_le h2 h3).trans (by linarith))
  have hys0 : 0 ≤ n77_e_ys := Real.sqrt_nonneg _
  -- the line piece
  have E1 : ∫ v in n71_gp_x0..q.re, V211.FI τ ((v : ℂ) + (L : ℂ) * I) =
      P ((q.re : ℂ) + (L : ℂ) * I) - P ((n71_gp_x0 : ℂ) + (L : ℂ) * I) := by
    have h := n77_e_hgp2d_ftc hP (g := fun v : ℝ ↦ (v : ℂ) + (L : ℂ) * I) (g' := fun _ ↦ 1)
      (a := n71_gp_x0) (b := q.re)
      (fun r _ ↦ by simpa using ((hasDerivAt_id (r : ℂ)).add_const ((L : ℂ) * I)).comp_ofReal)
      (fun r hr ↦ by
        have hr' : r ∈ Icc n71_gp_x0 q.re := by
          rw [uIcc_of_le (by
          rw [hqre, n71_gp_x0]; have : 0 ≤ R * (√3 / 2) := by positivity
          linarith)] at hr; exact hr
        obtain ⟨h1, h2⟩ := hr'
        rw [n71_gp_x0] at h1
        refine hmem _ (by simp) ?_ (by simp [abs_of_pos hL]; linarith)
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
          add_zero, mul_one, zero_mul, sub_self]
        rw [abs_le]; constructor <;> nlinarith)
      (by simpa using (V211.SaddleData.continuous_FI_line hτ hL).intervalIntegrable _ _)
    simpa using h
  -- the curve `Λ_R`
  have E2 : ∫ y in (0 : ℝ)..n77_e_ys, V211.FI τ (M.u (y * n77_e_eh) + (L : ℂ) * I) *
      deriv M.u (y * n77_e_eh) * n77_e_eh =
      P (n76_kk_p + (L : ℂ) * I) - P ((n71_gp_x0 : ℂ) + (L : ℂ) * I) := by
    have h := n77_e_hgp2d_ftc hP (g := fun y : ℝ ↦ M.u ((y : ℂ) * n77_e_eh) + (L : ℂ) * I)
      (g' := fun y ↦ deriv M.u ((y : ℂ) * n77_e_eh) * n77_e_eh)
      (a := 0) (b := n77_e_ys) (fun r hr ↦ n77_e_hgp2d_lam_deriv hρ M L hr)
      (fun r hr ↦ by
        have hG := M.mapsTo (n77_e_hgp2d_mem_ball hρ hr)
        have hr' : r ∈ Icc 0 n77_e_ys := by rwa [uIcc_of_le hys0] at hr
        have him := (hΛ r hr').1
        obtain ⟨g1, g2, g3, g4⟩ := hG
        refine hmem _ ?_ ?_ ?_
        · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
            add_zero]
          linarith
        · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
            add_zero, mul_one, zero_mul, sub_self]
          rw [abs_le]; constructor <;> linarith
        · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
            add_zero]
          rw [abs_le]; constructor <;> linarith)
      (by
        have := (n77_e_hgp2d_lam_cont hρ M hτ hL (fun y hy ↦ (hΛ y hy).1)).intervalIntegrable
          (μ := volume)
        simpa only [mul_assoc] using this)
    simp only [mul_assoc] at h ⊢
    rw [h, hp, ofReal_zero, zero_mul, M.zero, n71_gp_x0]
  -- the ray `Γ_R[0, R]`
  have E3 : ∫ r in (0 : ℝ)..R, V211.FI τ (n76_kk_p + r * n71_c_w6 + (L : ℂ) * I) * n71_c_w6 =
      P (q + (L : ℂ) * I) - P (n76_kk_p + (L : ℂ) * I) := by
    have hmemr : ∀ r ∈ uIcc 0 R, n76_kk_p + r * n71_c_w6 + (L : ℂ) * I ∈ ball ((K : ℂ) * I) K :=
      fun r hr ↦ by
        rw [uIcc_of_le hR] at hr
        obtain ⟨h1, h2⟩ := hr
        refine hmem _ (by rw [n77_e_hgp2d_ray_im]; linarith) ?_ ?_
        · rw [n77_e_hgp2d_ray_re, abs_le]; constructor <;> nlinarith
        · rw [n77_e_hgp2d_ray_im, abs_le]; constructor <;> linarith
    have h := n77_e_hgp2d_ftc hP (g := fun r : ℝ ↦ n76_kk_p + r * n71_c_w6 + (L : ℂ) * I)
      (g' := fun _ ↦ n71_c_w6) (a := 0) (b := R)
      (fun r _ ↦ by
        have := ((((hasDerivAt_id (r : ℂ)).mul_const n71_c_w6).const_add n76_kk_p).add_const
          ((L : ℂ) * I)).comp_ofReal
        simpa using this)
      hmemr
      (ContinuousOn.intervalIntegrable ((n77_e_hgp2d_contOn_path hτ (by fun_prop) fun r hr ↦
        n77_e_hgp2d_disc_sub (hmemr r hr)).mul continuousOn_const))
    simpa using h
  -- the vertical piece
  have E4 : ∫ s in (0 : ℝ)..q.im, V211.FI τ ((q.re : ℂ) + (L : ℂ) * I + (s : ℂ) * I) * I =
      P (q + (L : ℂ) * I) - P ((q.re : ℂ) + (L : ℂ) * I) := by
    have hmemv : ∀ s ∈ uIcc 0 q.im, (q.re : ℂ) + (L : ℂ) * I + (s : ℂ) * I ∈
        ball ((K : ℂ) * I) K := fun s hs ↦ by
      rw [uIcc_of_le (by rw [hqim]; linarith)] at hs
      obtain ⟨h1, h2⟩ := hs
      rw [hqim] at h2
      refine hmem _ (by simp; linarith) ?_ ?_
      · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
          add_zero, mul_one, zero_mul, sub_self]
        rw [hqre, abs_le]; constructor <;> nlinarith
      · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
          add_zero, zero_add]
        rw [abs_le]; constructor <;> linarith
    have h := n77_e_hgp2d_ftc hP (g := fun s : ℝ ↦ (q.re : ℂ) + (L : ℂ) * I + (s : ℂ) * I)
      (g' := fun _ ↦ I) (a := 0) (b := q.im)
      (fun r _ ↦ by
        have := (((hasDerivAt_id (r : ℂ)).mul_const I).const_add
          ((q.re : ℂ) + (L : ℂ) * I)).comp_ofReal
        simpa using this)
      hmemv
      (ContinuousOn.intervalIntegrable ((n77_e_hgp2d_contOn_path hτ (by fun_prop) fun r hr ↦
        n77_e_hgp2d_disc_sub (hmemv r hr)).mul continuousOn_const))
    have e : (q.re : ℂ) + (L : ℂ) * I + (q.im : ℂ) * I = q + (L : ℂ) * I := by
      conv_rhs => rw [← Complex.re_add_im q]
      ring
    simpa [e] using h
  rw [E1, E2, E3, E4]
  ring

/-- **Step 1 of the proof of Lemma P286**: the line integral over `v > x₀` equals the integral
over `Λ_R + it/2` plus the integral over `Γ_R + it/2`, for `0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20`.
The hypotheses `hΛ` (the curve `Λ_R` lies in `Im u ≥ 0`, `Re u ≥ x₀`) and `hp` (its end point
is `p`) are proved elsewhere. -/
theorem n77_e_hgp2d_shift {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ)
    (hΛ : ∀ y ∈ Icc (0 : ℝ) n77_e_ys,
      0 ≤ (M.u (y * n77_e_eh)).im ∧ n71_gp_x0 ≤ (M.u (y * n77_e_eh)).re)
    (hp : M.u (n77_e_ys * n77_e_eh) = n76_kk_p) :
    ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
      ∫ v in Ioi n71_gp_x0, V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I) =
        (∫ y in (0 : ℝ)..n77_e_ys, V211.FI (n71_tau t σ)
            (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh) +
          ∫ r in Ioi (0 : ℝ), V211.FI (n71_tau t σ)
            (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6 := by
  intro t σ ht ht1 hσ0 _
  have hσ : 0 ≤ σ := by linarith
  have hs3 : 1 / 2 ≤ √3 / 2 := by
    have : 1 ≤ √3 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hX : Tendsto (fun n : ℕ ↦ (n76_kk_p + (n : ℝ) * n71_c_w6).re) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    rw [show (n76_kk_p + (n : ℝ) * n71_c_w6).re = 0.475371213849 + (n : ℝ) * (√3 / 2) by
      simpa using n77_e_hgp2d_ray_re (n : ℝ) 0]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h1 := intervalIntegral_tendsto_integral_Ioi n71_gp_x0
    (n77_e_hgp2d_line_int (σ := σ) ht).integrableOn hX
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 (n77_e_hgp2d_ray_int ht ht1 hσ)
    tendsto_natCast_atTop_atTop
  have h3 := n77_e_hgp2d_vert_tendsto ht ht1 hσ
  set ΛI := ∫ y in (0 : ℝ)..n77_e_ys, V211.FI (n71_tau t σ)
    (M.u (y * n77_e_eh) + (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh with hΛI
  have h4 := ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ΛI) atTop (𝓝 ΛI)).add h2).sub h3
  rw [sub_zero] at h4
  refine tendsto_nhds_unique h1 (h4.congr fun n ↦ ?_)
  exact (n77_e_hgp2d_shift_n hρ M hΛ hp ht ht1 hσ n).symm

end MockTheta.N77
