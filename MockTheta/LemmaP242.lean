module

public import MockTheta.LemmaP239
public import MockTheta.LemmaP241
public import MockTheta.LemmaP189c
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# v210: Lemma P242, the Laplace integral

(a) `𝔟(σ) = ã(σ) + σ∫₀¹ϑ^{−1/2}ẽ(ϑσ, (1 − ϑ)σ) dϑ` is analytic and bounded on `|σ| ≤ ρ = 0.26`,
`𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}`. (b) For `τ = t(1 + iσ)`, `0 < t ≤ 1/2`, `|σ| ≤ λ`:
`g₁(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₀/τ}[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ + ε₁] + ε₂`,
`|ε₁| ≤ Ct·e^{−σ₁ϰ}`, `|ε₂| ≤ Ct^{−1/2}e^{0.2445/t}`.

The integrand of Lemma P184 is `A(u)e^{Φ(u)/τ}(1 + ∫₀^∞ e^{−s/τ}E(u, s) ds)` (Lemma P239 (b)). The
line is moved to `Γ_L + Γ₀ + Γ_R` through a primitive on a disc in the upper half-plane; on the
tails Lemma P241 gives `e^{0.2445/t}` and the Gaussian decay. On `Γ₀ = u([−𝗌₁, 𝗌₁])` the two halves
are folded, the Laplace integral is split at `s = σ₁ − 𝗌²/2`, and the near part is rearranged by
Fubini and the substitutions `σ = r + s`, `r = y²σ`, `σ = W²/2`; the far part is `ε₁`. Holomorphy of
`𝔟`: the integrand in `y` is holomorphic near `{|w|²/2 ≤ ρ} × [0, 1]` by Lemma P240 (c) and P239
(a), and `𝔟(σ) = Bw((2σ)^{1/2})` with `Bw` even. Lemmas P240 and P241 (b) are hypotheses (`Hyp240`,
`Hyp241b`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval ComplexConjugate

noncomputable section

namespace MockTheta.V210

/-! ### Constants and the hypotheses (Lemmas P240 and P241 (b)) -/

/-- `A₀ = π²/20 = Φ(u₀)`. -/
def A0 : ℝ := π ^ 2 / 20

/-- `σ₁ = 1/4`, the end of the piece of the path. -/
def sig1 : ℝ := 1 / 4

/-- `ρ = 0.26`. -/
def rhoB : ℝ := 0.26

/-- The radius `(2ρ_G)^{1/2}`, `ρ_G = 0.27`, of the disc of Lemma P240 (b). -/
def RG : ℝ := √(2 * 0.27)

/-- `𝗌₁ = (2σ₁)^{1/2}`. -/
def s1 : ℝ := √(2 * sig1)

/-- `λ = √15`. -/
def lamB : ℝ := √15

/-- The rectangle `G = {|Re u| < 0.8, 0.005 < Im u < 1.3}`. -/
def Gset : Set ℂ := {u | |u.re| < 0.8 ∧ 0.005 < u.im ∧ u.im < 1.3}

/-- What the proof of Lemma P242 uses of Lemma P240: the inverse `u(𝗌)` of `𝗌 = (2f)^{1/2}`,
`f = A₀ − Φ`, on the disc `|𝗌| < (2ρ_G)^{1/2}`. -/
structure Hyp240 (u : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ u (ball 0 RG)
  mapsTo : ∀ s ∈ ball (0 : ℂ) RG, u s ∈ Gset
  phi : ∀ s ∈ ball (0 : ℂ) RG, Phi (u s) = A0 - s ^ 2 / 2
  zero : u 0 = I * Real.log goldenRatio
  deriv0 : ∃ c : ℝ, 0 < c ∧ deriv u 0 = c
  symm1 : u (-s1) = -conj (u s1)
  disc : ∀ s : ℂ, ‖s‖ ^ 2 / 2 ≤ rhoB → rhoB < ‖s‖ ^ 2 / 2 + π * ‖u s‖

/-- What the proof of Lemma P242 uses of Lemma P241 (b), for `u₁ = u(𝗌₁)`. -/
structure Hyp241b (u : ℂ → ℂ) : Prop where
  H_le : ∀ x : ℝ, 0 ≤ x → Hf (u s1 + x) ≤ 0.2445
  far : ∀ x : ℝ, 0 ≤ x → ∀ t σ : ℝ, 0 < t → |σ| ≤ lamB → 8 ≤ (u s1 + x).re →
    (Phi (u s1 + x) / ((t : ℂ) * (1 + σ * I))).re ≤ -(u s1 + x).re ^ 2 / (64 * t)

/-! ### The integrand -/

lemma norm_one_sub_pow_ge {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) : 1 - ‖Q‖ ≤ ‖1 - Q ^ (m + 1)‖ := by
  have h1 : ‖Q‖ ^ (m + 1) ≤ ‖Q‖ := pow_le_of_le_one (norm_nonneg _) hQ.le (by omega)
  have h2 := norm_sub_norm_le (1 : ℂ) (Q ^ (m + 1))
  rw [norm_one, norm_pow] at h2
  linarith

lemma differentiableOn_logPoch {τ : ℂ} (hτ : 0 < τ.re) :
    DifferentiableOn ℂ (fun z ↦ logPoch z τ) (ball 0 1) := by
  intro z0 hz0
  have hz0' : ‖z0‖ < 1 := by simpa using hz0
  set r := (‖z0‖ + 1) / 2
  have hr1 : r < 1 := by simp only [r]; linarith
  have hr0 : 0 ≤ r := by positivity
  have hQ := norm_q_lt hτ
  have hd : DifferentiableOn ℂ (fun z ↦ logPoch z τ) (ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ ↦ r ^ (m + 1) / (1 - ‖cexp (-2 * τ)‖))
      (((summable_geometric_of_lt_one hr0 hr1).mul_left (r / (1 - ‖cexp (-2 * τ)‖))).congr
        fun m ↦ by rw [pow_succ]; ring) (fun m ↦ by
          have : ((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1)) ≠ 0 := mul_ne_zero
            (succ_ne m) (fun h ↦ by
              have := norm_one_sub_pow_ge hQ m; rw [h, norm_zero] at this; linarith)
          fun_prop (disch := exact this)) isOpen_ball fun m z hz ↦ ?_
    have hz' : ‖z‖ ≤ r := by simpa using (mem_ball_zero_iff.1 hz).le
    rw [norm_div, norm_pow, norm_mul]
    have h1 : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    have h2 := norm_one_sub_pow_ge hQ m
    have h3 : 0 < 1 - ‖cexp (-2 * τ)‖ := by linarith
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) h3]
    calc ‖z‖ ^ (m + 1) * (1 - ‖cexp (-2 * τ)‖) ≤ r ^ (m + 1) * (1 - ‖cexp (-2 * τ)‖) := by
          gcongr
      _ ≤ r ^ (m + 1) * (‖(m : ℂ) + 1‖ * ‖1 - cexp (-2 * τ) ^ (m + 1)‖) := by
          gcongr; nlinarith
  exact (hd z0 (by rw [mem_ball_zero_iff]; simp only [r]; linarith)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; simp only [r]; linarith)))

/-- The integrand `e^{iu/2}e^{−u²/(2τ)}/(e^{iu}; Q)_∞` of Lemma P184 (`c = 1`). -/
def Fint (τ u : ℂ) : ℂ :=
  cexp (I * u / 2) * cexp (-u ^ 2 / (2 * τ)) * cexp (logPoch (cexp (I * u)) τ)

/-- The open upper half-plane. -/
def UH : Set ℂ := {u | 0 < u.im}

lemma norm_exp_Iu_lt {u : ℂ} (hu : 0 < u.im) : ‖cexp (I * u)‖ < 1 := by
  rw [norm_cexp_I_mul]; exact Real.exp_lt_one_iff.2 (by linarith)

lemma differentiableOn_Fint {τ : ℂ} (hτ : 0 < τ.re) : DifferentiableOn ℂ (Fint τ) UH := by
  intro u hu
  have hz : cexp (I * u) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact norm_exp_Iu_lt hu
  have hL0 : DifferentiableAt ℂ (fun z ↦ logPoch z τ) (cexp (I * u)) :=
    (differentiableOn_logPoch hτ _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hL : DifferentiableAt ℂ (fun u ↦ logPoch (cexp (I * u)) τ) u :=
    DifferentiableAt.comp (g := fun z ↦ logPoch z τ) (f := fun u : ℂ ↦ cexp (I * u)) u hL0
      (by fun_prop)
  have hτ0 : (2 : ℂ) * τ ≠ 0 := mul_ne_zero two_ne_zero fun h ↦ by simp [h] at hτ
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (I * u / 2)) u := by fun_prop
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (-u ^ 2 / (2 * τ))) u :=
    ((((differentiableAt_id.pow 2).neg).div_const (2 * τ))).cexp
  have h3 := hL.cexp
  have h4 := (h1.mul h2).mul h3
  exact h4.differentiableWithinAt

/-- `A(u) = e^{iu/2}(1 − e^{iu})^{−1/2}`. -/
def Aamp (u : ℂ) : ℂ := cexp (I * u / 2) * (1 - cexp (I * u)) ^ (-1 / 2 : ℂ)

/-- `∫₀^∞ e^{−s/τ}E(u, s) ds`. -/
def LapE (τ u : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * Econv (u, (s : ℂ))

lemma Fint_eq {τ u : ℂ} (hτ : 0 < τ.re) (hu : 0 < u.im) :
    Fint τ u = Aamp u * cexp (Phi u / τ) * (1 + LapE τ u) := by
  obtain ⟨-, h2, -⟩ := lemmaP239_b hu hτ
  rw [← Complex.exp_neg, neg_neg] at h2
  rw [Fint, h2, Aamp, Phi, LapE]
  have e : cexp (-u ^ 2 / (2 * τ)) * cexp (Li2 (cexp (I * u)) / (2 * τ)) =
      cexp ((-u ^ 2 / 2 + Li2 (cexp (I * u)) / 2) / τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← e]; ring

/-- Lemma P184 on the line `ℝ + iL`, with the integrand `Fint`. -/
lemma gc_eq_Fint {τ : ℂ} (hτ : 0 < τ.re) {L : ℝ} (hL : 0 < L) :
    V189.gc 1 τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      ∫ v : ℝ, Fint τ (v + L * I) := by
  rw [V189.gc_eq_integral_line (by simp) hτ hL]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hu : 0 < ((v : ℂ) + L * I).im := by simpa using hL
  obtain ⟨h1, -, -⟩ := lemmaP239_b hu hτ
  simp only [one_mul]
  rw [h1.tprod_eq, ← Complex.exp_neg, neg_neg, Fint]


/-! ### Integrability on the line -/

lemma norm_logPoch_le {z τ : ℂ} (hz : ‖z‖ < 1) (hτ : 0 < τ.re) :
    ‖logPoch z τ‖ ≤ ‖z‖ / ((1 - ‖z‖) * (1 - ‖cexp (-2 * τ)‖)) := by
  have hQ := norm_q_lt hτ
  have h3 : 0 < 1 - ‖cexp (-2 * τ)‖ := by linarith
  have hb : ∀ m : ℕ, ‖z ^ (m + 1) / (((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1)))‖ ≤
      ‖z‖ ^ (m + 1) / (1 - ‖cexp (-2 * τ)‖) := fun m ↦ by
    rw [norm_div, norm_pow, norm_mul]
    have h1 : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    have h2 := norm_one_sub_pow_ge hQ m
    exact div_le_div_of_nonneg_left (by positivity) h3 (by nlinarith)
  have hs : Summable fun m : ℕ ↦ ‖z‖ ^ (m + 1) / (1 - ‖cexp (-2 * τ)‖) :=
    (((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left
      (‖z‖ / (1 - ‖cexp (-2 * τ)‖))).congr fun m ↦ by rw [pow_succ]; ring)
  have hsum : HasSum (fun m : ℕ ↦ ‖z‖ ^ (m + 1) / (1 - ‖cexp (-2 * τ)‖))
      (‖z‖ / ((1 - ‖z‖) * (1 - ‖cexp (-2 * τ)‖))) := by
    have := ((hasSum_geometric_of_lt_one (norm_nonneg _) hz).mul_left
      (‖z‖ / (1 - ‖cexp (-2 * τ)‖)))
    convert this using 1
    · funext m; rw [pow_succ]; ring
    · field_simp
  rw [logPoch]
  refine (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb)).trans ?_
  rw [← hsum.tsum_eq]
  exact (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb).tsum_le_tsum hb hs

lemma continuousOn_Fint {τ : ℂ} (hτ : 0 < τ.re) : ContinuousOn (Fint τ) UH :=
  (differentiableOn_Fint hτ).continuousOn

lemma line_mem_UH {L : ℝ} (hL : 0 < L) (v : ℝ) : (v : ℂ) + L * I ∈ UH := by
  change 0 < ((v : ℂ) + L * I).im; simpa using hL

lemma continuous_Fint_line {τ : ℂ} (hτ : 0 < τ.re) {L : ℝ} (hL : 0 < L) :
    Continuous fun v : ℝ ↦ Fint τ (v + L * I) :=
  continuous_iff_continuousAt.2 fun v ↦
    ContinuousAt.comp (g := Fint τ) (f := fun v : ℝ ↦ (v : ℂ) + L * I)
      ((continuousOn_Fint hτ).continuousAt ((isOpen_lt continuous_const continuous_im).mem_nhds
      (line_mem_UH hL v))) (by fun_prop)

lemma integrable_Fint_line {τ : ℂ} (hτ : 0 < τ.re) {L : ℝ} (hL : 0 < L) :
    Integrable fun v : ℝ ↦ Fint τ (v + L * I) := by
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  set G : ℝ → ℂ := fun v ↦ cexp (-(1 / (2 * τ)) * v ^ 2 + (-(I * L / τ)) * v +
    (L : ℂ) ^ 2 / (2 * τ))
  have hGi : Integrable G := integrable_cexp_quadratic' hb _ _
  set z0 := Real.exp (-L)
  have hz0 : z0 < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set K := Real.exp (z0 / ((1 - z0) * (1 - ‖cexp (-2 * τ)‖)))
  refine (hGi.norm.const_mul K).mono' (continuous_Fint_line hτ hL).aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  have hu := line_mem_UH hL v
  have hzn : ‖cexp (I * ((v : ℂ) + L * I))‖ = z0 := by
    rw [norm_cexp_I_mul]; simp [z0]
  rw [Fint, norm_mul, norm_mul]
  have e1 : ‖cexp (I * ((v : ℂ) + L * I) / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.2; simp; linarith
  have e2 : cexp (-((v : ℂ) + L * I) ^ 2 / (2 * τ)) = G v := by
    simp only [G]; congr 1; ring_nf; rw [I_sq]; ring
  have e3 : ‖cexp (logPoch (cexp (I * ((v : ℂ) + L * I))) τ)‖ ≤ K := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
    have h := norm_logPoch_le (z := cexp (I * ((v : ℂ) + L * I))) (by rw [hzn]; exact hz0) hτ
    rwa [hzn] at h
  rw [e2]
  calc ‖cexp (I * ((v : ℂ) + L * I) / 2)‖ * ‖G v‖ * ‖cexp (logPoch _ τ)‖
      ≤ 1 * ‖G v‖ * K := by gcongr
    _ = K * ‖G v‖ := by ring

/-! ### The contour: the segment `[−ū₁, u₁]` replaced by `u([−𝗌₁, 𝗌₁])` -/

lemma s1_lt_RG : s1 < RG := by
  unfold s1 RG sig1; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma s1_pos : 0 < s1 := by unfold s1 sig1; positivity

lemma mem_ball_RG {s : ℝ} (hs : |s| ≤ s1) : (s : ℂ) ∈ ball (0 : ℂ) RG := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact hs.trans_lt s1_lt_RG

/-- A disc in the upper half-plane that contains `G`. -/
def Dbig : Set ℂ := ball (666 * I) (666 - 1 / 400)

lemma Dbig_sub : Dbig ⊆ UH := by
  intro z hz
  rw [Dbig, mem_ball] at hz
  change 0 < z.im
  have h := (abs_im_le_norm (z - 666 * I)).trans_lt (by rwa [← dist_eq_norm])
  simp only [sub_im, mul_im, I_re, I_im, mul_zero, mul_one] at h
  norm_num at h
  rw [abs_lt] at h
  linarith [h.1]

lemma mem_Dbig {z : ℂ} (h1 : |z.re| < 0.8) (h2 : 0.005 < z.im) (h3 : z.im < 1.3) : z ∈ Dbig := by
  rw [Dbig, mem_ball, dist_eq_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 666 - 1 / 400),
    Complex.norm_def]
  refine Real.sqrt_lt_sqrt (normSq_nonneg _) ?_
  rw [normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one]
  norm_num
  have : z.re ^ 2 < 0.64 := by nlinarith [abs_nonneg z.re, sq_abs z.re]
  nlinarith

lemma Gset_sub_Dbig : Gset ⊆ Dbig := fun _ h ↦ mem_Dbig h.1 h.2.1 h.2.2

lemma contour {u : ℂ → ℂ} (hu : Hyp240 u) {τ : ℂ} (hτ : 0 < τ.re) :
    ∫ v in (-(u s1).re)..(u s1).re, Fint τ (v + (u s1).im * I) =
      ∫ s in (-s1)..s1, Fint τ (u s) * deriv u s := by
  obtain ⟨P, hP⟩ := ((differentiableOn_Fint hτ).mono Dbig_sub).isExactOn_ball
  have hG1 := hu.mapsTo _ (mem_ball_RG (le_of_eq (abs_of_pos s1_pos)))
  set a := (u s1).re
  set L := (u s1).im
  have hseg : ∀ v ∈ [[-a, a]], (v : ℂ) + L * I ∈ Dbig := fun v hv ↦ by
    have hv' : |v| ≤ |a| := by
      rcases Set.mem_uIcc.1 hv with h | h <;>
        exact abs_le.2 ⟨by linarith [neg_abs_le a, neg_le_abs a, le_abs_self a, h.1, h.2],
          by linarith [le_abs_self a, neg_le_abs a, h.1, h.2]⟩
    have hre : ((v : ℂ) + L * I).re = v := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
    have him : ((v : ℂ) + L * I).im = L := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
    refine mem_Dbig ?_ ?_ ?_
    · rw [hre]; exact hv'.trans_lt hG1.1
    · rw [him]; exact hG1.2.1
    · rw [him]; exact hG1.2.2
  have h1 : ∫ v in (-a)..a, Fint τ (v + L * I) = P (a + L * I) - P (-a + L * I) := by
    have hd : ∀ v ∈ [[-a, a]], HasDerivAt (fun v : ℝ ↦ P (v + L * I)) (Fint τ (v + L * I)) v :=
      fun v hv ↦ by
        have h := (hP _ (hseg v hv)).comp_add_const (v : ℂ) (L * I)
        exact h.comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_Fint_line hτ (by linarith [hG1.2.1] : (0 : ℝ) < L)).intervalIntegrable _ _)]
    push_cast; ring_nf
  have hball : ∀ s ∈ [[-s1, s1]], (s : ℂ) ∈ ball (0 : ℂ) RG := fun s hs ↦ by
    rw [uIcc_of_le (by linarith [s1_pos])] at hs
    exact mem_ball_RG (abs_le.2 hs)
  have hdu : ∀ s ∈ [[-s1, s1]], DifferentiableAt ℂ u s := fun s hs ↦
    hu.diff.differentiableAt (isOpen_ball.mem_nhds (hball s hs))
  have hdd : DifferentiableOn ℂ (deriv u) (ball 0 RG) := hu.diff.deriv isOpen_ball
  have h2 : ∫ s in (-s1)..s1, Fint τ (u s) * deriv u s = P (u s1) - P (u (-s1)) := by
    have hd : ∀ s ∈ [[-s1, s1]], HasDerivAt (fun s : ℝ ↦ P (u s)) (Fint τ (u s) * deriv u s) s :=
      fun s hs ↦ by
        have h := (hP _ (Gset_sub_Dbig (hu.mapsTo _ (hball s hs)))).comp (s : ℂ)
          (hdu s hs).hasDerivAt
        exact h.comp_ofReal
    have hc : ContinuousOn (fun s : ℝ ↦ Fint τ (u s) * deriv u s) [[-s1, s1]] := fun s hs ↦ by
      have hmem := hu.mapsTo _ (hball s hs)
      have hF : ContinuousAt (Fint τ) (u s) := (continuousOn_Fint hτ).continuousAt
        ((isOpen_lt continuous_const continuous_im).mem_nhds (show 0 < (u s).im by
          linarith [hmem.2.1]))
      have h1 : ContinuousAt (fun s : ℝ ↦ Fint τ (u s)) s :=
        ContinuousAt.comp (g := Fint τ ∘ u) (f := fun s : ℝ ↦ (s : ℂ))
          (hF.comp (hdu s hs).continuousAt) (by fun_prop)
      have h2 : ContinuousAt (fun s : ℝ ↦ deriv u s) s :=
        ContinuousAt.comp (g := deriv u) (f := fun s : ℝ ↦ (s : ℂ))
          ((hdd _ (hball s hs)).differentiableAt (isOpen_ball.mem_nhds (hball s hs))).continuousAt
          (by fun_prop)
      exact (h1.mul h2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
    push_cast; rfl
  have e1 : u s1 = a + L * I := (re_add_im _).symm
  have e2 : u (-s1) = -a + L * I := by
    rw [hu.symm1, e1]; apply Complex.ext <;> simp
  rw [h1, h2, e1, ← e2]


/-! ### The tails `Γ_L`, `Γ_R` -/

lemma Li2_conj (z : ℂ) : Li2 (conj z) = conj (Li2 z) := by
  rw [Li2, Li2, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [map_div₀, map_pow, map_pow]; congr 2; simp

lemma Phi_neg_conj (w : ℂ) : Phi (-conj w) = conj (Phi w) := by
  have e : cexp (I * -conj w) = conj (cexp (I * w)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  rw [Phi, Phi, e, Li2_conj]; simp [map_div₀, map_neg, map_pow, map_ofNat]

lemma re_inv_tau {t σ : ℝ} (ht : 0 < t) :
    (1 / ((t : ℂ) * (1 + σ * I))).re = 1 / (t * (1 + σ ^ 2)) := by
  have h1 : (1 : ℝ) + σ ^ 2 ≠ 0 := by positivity
  rw [one_div, inv_re, normSq_apply]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, I_re, I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add]
  field_simp

lemma norm_Aamp_le {w : ℂ} (hw : 0 < w.im) :
    ‖Aamp w‖ ≤ (√(1 - Real.exp (-w.im)))⁻¹ := by
  have hz : ‖cexp (I * w)‖ = Real.exp (-w.im) := norm_cexp_I_mul w
  have hz1 : Real.exp (-w.im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : 1 - Real.exp (-w.im) ≤ ‖1 - cexp (I * w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (I * w)); rw [norm_one, hz] at this; exact this
  rw [Aamp, norm_mul, show (-1 / 2 : ℂ) = -(1 / 2) by ring, V189.norm_cpow_neg_half]
  have e1 : ‖cexp (I * w / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_one_iff.2; simp; linarith
  calc ‖cexp (I * w / 2)‖ * (√‖1 - cexp (I * w)‖)⁻¹ ≤ 1 * (√(1 - Real.exp (-w.im)))⁻¹ := by
        gcongr
    _ = _ := one_mul _

lemma norm_one_add_LapE_le {w : ℂ} (hw : 0 < w.im) {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hσ : |σ| ≤ lamB) :
    ‖1 + LapE ((t : ℂ) * (1 + σ * I)) w‖ ≤ Real.exp (16 * cz (cexp (I * w))) := by
  have hτ : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  obtain ⟨-, -, h3⟩ := lemmaP239_b hw hτ
  refine h3.trans (Real.exp_le_exp.2 ?_)
  rw [re_inv_tau ht]
  have hc : 0 ≤ cz (cexp (I * w)) := by
    have := norm_exp_Iu_lt hw
    exact div_nonneg (norm_nonneg _) (by linarith)
  have hs : σ ^ 2 ≤ 15 := by
    have := sq_le_sq' (neg_le_of_abs_le hσ) (le_of_abs_le hσ)
    rwa [lamB, Real.sq_sqrt (by norm_num)] at this
  rw [div_div_eq_mul_div, div_one]
  have : t * (1 + σ ^ 2) ≤ 16 := by nlinarith
  nlinarith

/-- The constant of the tail bound. -/
def KT (L : ℝ) : ℝ := (√(1 - Real.exp (-L)))⁻¹ * Real.exp (16 * (Real.exp (-L) /
  (6 * (1 - Real.exp (-L))))) * Real.exp 1

lemma re_phi_tail {w : ℂ} {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {v : ℝ} (hv8 : -8 ≤ v)
    (h1 : (Phi w / ((t : ℂ) * (1 + σ * I))).re ≤ 0.2445 / t)
    (h2 : 8 ≤ v → (Phi w / ((t : ℂ) * (1 + σ * I))).re ≤ -v ^ 2 / (64 * t)) :
    (Phi w / ((t : ℂ) * (1 + σ * I))).re ≤ 1 + 0.2445 / t + -v ^ 2 / 64 := by
  have hp : 0 ≤ 0.2445 / t := by positivity
  rcases le_or_gt 8 v with h | h
  · have := h2 h
    have : -v ^ 2 / (64 * t) ≤ -v ^ 2 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg v]
    linarith
  · have : v ^ 2 ≤ 64 := by nlinarith
    linarith

lemma norm_Fint_tail {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) {t σ : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hσ : |σ| ≤ lamB) {v : ℝ} (hv : (u s1).re ≤ v ∨ v ≤ -(u s1).re) :
    ‖Fint ((t : ℂ) * (1 + σ * I)) (v + (u s1).im * I)‖ ≤
      KT (u s1).im * Real.exp (0.2445 / t) * Real.exp (-v ^ 2 / 64) := by
  have hG1 := hu.mapsTo _ (mem_ball_RG (le_of_eq (abs_of_pos s1_pos)))
  set a := (u s1).re
  set L := (u s1).im
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set w : ℂ := v + L * I
  have hw : 0 < w.im := by simp [w]; linarith [hG1.2.1]
  have hwL : w.im = L := by simp [w]
  have hzn : ‖cexp (I * w)‖ = Real.exp (-L) := by rw [norm_cexp_I_mul, hwL]
  have hre : (Phi w / τ).re ≤ 1 + 0.2445 / t + -v ^ 2 / 64 := by
    have ha8 : |a| < 0.8 := hG1.1
    rcases hv with hv | hv
    · set x := v - a
      have hx : 0 ≤ x := by simp only [x]; linarith
      have hwx : w = u s1 + x := by
        apply Complex.ext <;> simp [w, x, a, L]
      have hrex : (u s1 + x).re = v := by simp [x, a]
      refine re_phi_tail ht ht1 (by linarith [abs_lt.1 ha8]) ?_ ?_
      · rw [hwx]
        have := (lemmaP241_a (u s1 + x) (σ := σ) ht)
        rw [le_div_iff₀ ht]
        linarith [this.1, this.2, hb.H_le x hx]
      · intro h8
        rw [hwx, ← hrex]
        exact hb.far x hx t σ ht hσ (by rw [hrex]; exact h8)
    · set x := -v - a
      have hx : 0 ≤ x := by simp only [x]; linarith
      have hwx : w = -conj (u s1 + x) := by
        apply Complex.ext <;> simp [w, x, a, L]
      have hrex : (u s1 + x).re = -v := by simp [x, a]
      set σ' : ℝ := -σ with hσ'
      have hconj : (Phi w / τ).re = (Phi (u s1 + x) / ((t : ℂ) * (1 + (σ' : ℂ) * I))).re := by
        have hct : (t : ℂ) * (1 + (σ' : ℂ) * I) = conj τ := by
          simp [τ, σ', map_mul, map_add]
        rw [hwx, Phi_neg_conj, hct]
        rw [show conj (Phi (u s1 + x)) / τ = conj (Phi (u s1 + x) / conj τ) by
          rw [map_div₀, Complex.conj_conj], conj_re]
      rw [hconj]
      refine re_phi_tail (v := -v) ht ht1 (by linarith [abs_lt.1 ha8]) ?_ ?_ |>.trans
        (by rw [neg_sq])
      · have := (lemmaP241_a (u s1 + x) (σ := σ') ht)
        rw [le_div_iff₀ ht]
        linarith [this.1, this.2, hb.H_le x hx]
      · intro h8
        rw [← hrex]
        exact hb.far x hx t σ' ht (by rwa [hσ', abs_neg]) (by rw [hrex]; exact h8)
  rw [Fint_eq hτ hw, norm_mul, norm_mul, Complex.norm_exp]
  have hA := norm_Aamp_le hw
  rw [hwL] at hA
  have hLp := norm_one_add_LapE_le hw ht ht1 hσ
  rw [cz, hzn] at hLp
  calc ‖Aamp w‖ * Real.exp (Phi w / τ).re * ‖1 + LapE τ w‖
      ≤ (√(1 - Real.exp (-L)))⁻¹ * Real.exp (1 + 0.2445 / t + -v ^ 2 / 64) *
          Real.exp (16 * (Real.exp (-L) / (6 * (1 - Real.exp (-L))))) := by
        gcongr
    _ = _ := by
        rw [KT, Real.exp_add, Real.exp_add]; ring


/-! ### The Laplace integral of `E` along `[0, ∞)` -/

lemma measurable_Econv_real {u : ℂ} (hz : ‖cexp (I * u)‖ < 1) :
    Measurable fun s : ℝ ↦ Econv (u, (s : ℂ)) :=
  Measurable.tsum fun n ↦ ((continuous_convR hz n).div_const _).measurable

lemma cz_nonneg {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ cz z :=
  div_nonneg (norm_nonneg _) (by linarith)

lemma norm_Econv_real_le {u : ℂ} (hz : ‖cexp (I * u)‖ < 1) (s : ℝ) :
    ‖Econv (u, (s : ℂ))‖ ≤ cz (cexp (I * u)) * Real.exp (2 * √(cz (cexp (I * u)) * |s|)) := by
  have h := (lemmaP239_a).2 u s (cz (cexp (I * u))) fun t _ ↦ by
    rw [show (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) by push_cast; rfl]
    exact norm_rhoHat_le hz _
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

lemma two_sqrt_le {c s ε : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hε : 0 < ε) :
    2 * √(c * s) ≤ ε * s + c / ε := by
  have h1 : (2 * √(c * s)) ^ 2 ≤ (ε * s + c / ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : ε * s * (c / ε) = c * s := by field_simp
    nlinarith [sq_nonneg (ε * s - c / ε)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1

lemma norm_cexp_neg_div (τ : ℂ) (s : ℝ) : ‖cexp (-(s : ℂ) / τ)‖ = Real.exp (-(1 / τ).re * s) := by
  rw [Complex.norm_exp]; congr 1
  rw [show -(s : ℂ) / τ = ((-s : ℝ) : ℂ) * (1 / τ) by push_cast; ring, re_ofReal_mul]; ring

lemma integrableOn_lapE {u τ : ℂ} (hu : 0 < u.im) (hτ : 0 < τ.re) :
    IntegrableOn (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * Econv (u, (s : ℂ))) (Ioi 0) := by
  have hz := norm_exp_Iu_lt hu
  set c := cz (cexp (I * u))
  have hc : 0 ≤ c := cz_nonneg hz
  set κ := (1 / τ).re
  have hκ : 0 < κ := inv_re_pos hτ
  have hb := (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < κ / 2)).const_mul
    (c * Real.exp (2 * c / κ))
  refine hb.mono' (((by fun_prop : Continuous fun s : ℝ ↦ cexp (-(s : ℂ) / τ)).measurable.mul
    (measurable_Econv_real hz)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [norm_mul, norm_cexp_neg_div]
  have h1 := norm_Econv_real_le hz s
  rw [abs_of_nonneg hs0] at h1
  have h2 : 2 * √(c * s) ≤ κ / 2 * s + c / (κ / 2) := two_sqrt_le hc hs0 (by positivity)
  calc Real.exp (-κ * s) * ‖Econv (u, (s : ℂ))‖
      ≤ Real.exp (-κ * s) * (c * Real.exp (κ / 2 * s + c / (κ / 2))) := by
        gcongr; exact h1.trans (by gcongr)
    _ = c * Real.exp (2 * c / κ) * Real.exp (-(κ / 2) * s) := by
        rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; field_simp; ring

/-! ### The functions `ã`, `ẽ`, `𝔟` -/

/-- `a(𝗌) = A(u(𝗌))·u′(𝗌)`. -/
def aS (u : ℂ → ℂ) (s : ℂ) : ℂ := Aamp (u s) * deriv u s

/-- `a(𝗌)E(u(𝗌), s) + a(−𝗌)E(u(−𝗌), s)`, that is `√2·ẽ(𝗌²/2, s)`. -/
def mS (u : ℂ → ℂ) (w s : ℂ) : ℂ := aS u w * Econv (u w, s) + aS u (-w) * Econv (u (-w), s)

/-- `𝔟(w²/2)`: `ã(σ) + 2σ∫₀¹ẽ(y²σ, (1 − y²)σ) dy` at `σ = w²/2`. -/
def Bw (u : ℂ → ℂ) (w : ℂ) : ℂ :=
  (aS u w + aS u (-w)) / √2 +
    w ^ 2 * ∫ y in (0 : ℝ)..1, mS u (y * w) ((1 - y ^ 2) * w ^ 2 / 2) / √2

/-- `𝔟(σ) = ã(σ) + σ∫₀¹ϑ^{−1/2}ẽ(ϑσ, (1 − ϑ)σ) dϑ`, written with `ϑ = y²`. -/
def bB (u : ℂ → ℂ) (σ : ℂ) : ℂ := Bw u ((2 * σ) ^ (1 / 2 : ℂ))

/-! ### The piece `Γ₀` -/

lemma Fint_path {u : ℂ → ℂ} (hu : Hyp240 u) {τ : ℂ} (hτ : 0 < τ.re) {s : ℝ} (hs : |s| ≤ s1) :
    Fint τ (u s) * deriv u s =
      cexp (A0 / τ) * (cexp (-(s : ℂ) ^ 2 / (2 * τ)) * (aS u s * (1 + LapE τ (u s)))) := by
  have hb := mem_ball_RG hs
  have hG := hu.mapsTo _ hb
  rw [Fint_eq hτ (by linarith [hG.2.1]), hu.phi _ hb, aS]
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have e : cexp ((A0 - (s : ℂ) ^ 2 / 2) / τ) = cexp (A0 / τ) * cexp (-(s : ℂ) ^ 2 / (2 * τ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [e]; ring

lemma fold_integral {k : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hk : ContinuousOn k (Icc (-b) b)) :
    ∫ s in (-b)..b, k s = ∫ s in (0 : ℝ)..b, (k s + k (-s)) := by
  have h1 : IntervalIntegrable k volume (-b) 0 :=
    (hk.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hb)).intervalIntegrable
  have h2 : IntervalIntegrable k volume 0 b :=
    (hk.mono (by rw [uIcc_of_le hb]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have h3 : IntervalIntegrable (fun s ↦ k (-s)) volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hb]
    exact hk.comp continuous_neg.continuousOn fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add h2 h3, add_comm]
  congr 1
  rw [intervalIntegral.integral_comp_neg]; simp


/-! ### `Ω` near the path -/

lemma infDist_S2pi {v : ℂ} (hv : ‖v‖ ≤ π) : infDist v S2pi = ‖v‖ := by
  have h0 : (0 : ℂ) ∈ S2pi := ⟨0, by simp⟩
  refine le_antisymm ((infDist_le_dist_of_mem h0).trans (by rw [dist_zero_right])) ?_
  refine (le_infDist ⟨0, h0⟩).2 fun y hy ↦ ?_
  obtain ⟨k, rfl⟩ := hy
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have h2 : ‖(2 * π * k : ℂ)‖ = 2 * π * |(k : ℝ)| := by
      rw [show (2 * π * k : ℂ) = ((2 * π * k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have h3 := norm_sub_norm_le (2 * π * k : ℂ) v
    change ‖v‖ ≤ dist v (2 * π * k)
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [Real.pi_pos]

lemma norm_le_pi_of_G {v : ℂ} (hv : v ∈ Gset) : ‖v‖ ≤ π := by
  have h := Complex.norm_le_abs_re_add_abs_im v
  have h1 : |v.im| < 1.3 := abs_lt.2 ⟨by linarith [hv.2.1], hv.2.2⟩
  linarith [hv.1, Real.pi_gt_three]

lemma mem_ball_of_disc {s : ℂ} (hs : ‖s‖ ^ 2 / 2 ≤ rhoB) : s ∈ ball (0 : ℂ) RG := by
  rw [mem_ball_zero_iff, RG]
  exact Real.lt_sqrt (norm_nonneg _) |>.2 (by unfold rhoB at hs; linarith)

lemma mem_Omega_u {u : ℂ → ℂ} (hu : Hyp240 u) {s x : ℂ} (hs : ‖s‖ ^ 2 / 2 ≤ rhoB)
    (hx : ‖x‖ ≤ rhoB - ‖s‖ ^ 2 / 2) : ((u s, x) : ℂ × ℂ) ∈ Omega := by
  change ‖x‖ < π * infDist (u s) S2pi
  rw [infDist_S2pi (norm_le_pi_of_G (hu.mapsTo _ (mem_ball_of_disc hs)))]
  linarith [hu.disc s hs]

lemma continuousAt_Econv {p : ℂ × ℂ} (hp : p ∈ Omega) : ContinuousAt Econv p :=
  ((lemmaP239_a).1.differentiableAt (isOpen_Omega.mem_nhds hp)).continuousAt

lemma slit_of_UH {w : ℂ} (hw : 0 < w.im) : 1 - cexp (I * w) ∈ slitPlane := by
  refine Or.inl ?_
  have h1 := norm_exp_Iu_lt hw
  have h2 := re_le_norm (cexp (I * w))
  simp only [sub_re, one_re]
  linarith

lemma differentiableAt_Aamp {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ Aamp w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - cexp (I * w)) w := by fun_prop
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * w / 2)) w).mul
    (h1.cpow (differentiableAt_const _) (slit_of_UH hw))

lemma differentiableAt_aS {u : ℂ → ℂ} (hu : Hyp240 u) {s : ℂ} (hs : s ∈ ball (0 : ℂ) RG) :
    DifferentiableAt ℂ (aS u) s := by
  have hdu := hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hG := hu.mapsTo s hs
  have h1 : DifferentiableAt ℂ (fun s ↦ Aamp (u s)) s :=
    DifferentiableAt.comp (g := Aamp) (f := u) s (differentiableAt_Aamp (by linarith [hG.2.1]))
      hdu
  exact h1.mul (((hu.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs))

lemma continuousAt_mS {X : Type*} [TopologicalSpace X] {u : ℂ → ℂ} (hu : Hyp240 u)
    {f g : X → ℂ} {x0 : X} (hf : ContinuousAt f x0) (hg : ContinuousAt g x0)
    (hs : ‖f x0‖ ^ 2 / 2 ≤ rhoB) (hx : ‖g x0‖ ≤ rhoB - ‖f x0‖ ^ 2 / 2) :
    ContinuousAt (fun x ↦ mS u (f x) (g x)) x0 := by
  have hb := mem_ball_of_disc hs
  have hs' : ‖-f x0‖ ^ 2 / 2 ≤ rhoB := by rwa [norm_neg]
  have hb' := mem_ball_of_disc hs'
  have hu1 : ContinuousAt u (f x0) :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
  have hu2 : ContinuousAt u (-f x0) :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb')).continuousAt
  have hO1 := mem_Omega_u hu hs hx
  have hO2 := mem_Omega_u hu (x := g x0) hs' (by rw [norm_neg]; exact hx)
  have c1 : ContinuousAt (fun x ↦ aS u (f x)) x0 :=
    ContinuousAt.comp (g := aS u) (f := f) (differentiableAt_aS hu hb).continuousAt hf
  have c2 : ContinuousAt (fun x ↦ aS u (-f x)) x0 :=
    ContinuousAt.comp (g := aS u) (f := fun x ↦ -f x)
      (differentiableAt_aS hu hb').continuousAt hf.neg
  have c3 : ContinuousAt (fun x ↦ Econv (u (f x), g x)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((u (f x), g x) : ℂ × ℂ))
      (continuousAt_Econv hO1) ((ContinuousAt.comp (g := u) (f := f) hu1 hf).prodMk hg)
  have c4 : ContinuousAt (fun x ↦ Econv (u (-f x), g x)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((u (-f x), g x) : ℂ × ℂ))
      (continuousAt_Econv hO2) ((ContinuousAt.comp (g := u) (f := fun x ↦ -f x) hu2
        hf.neg).prodMk hg)
  exact (c1.mul c3).add (c2.mul c4)


/-! ### The part `r + s ≤ σ₁` of the double integral -/

lemma s1_sq : s1 ^ 2 = 2 * sig1 := by unfold s1; rw [Real.sq_sqrt (by norm_num [sig1])]

lemma sig1_le_rho : sig1 ≤ rhoB := by norm_num [sig1, rhoB]

lemma sig1_pos : 0 < sig1 := by norm_num [sig1]

/-- `e^{−σ/τ}·√2·ẽ(W²/2, σ − W²/2)` at `p = (W, σ)`. -/
def Fz (u : ℂ → ℂ) (τ : ℂ) (p : ℝ × ℝ) : ℂ :=
  cexp (-(p.2 : ℂ) / τ) * mS u p.1 ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)

/-- `{(W, σ) : W²/2 ≤ σ}`. -/
def Sset : Set (ℝ × ℝ) := {p | p.1 ^ 2 / 2 ≤ p.2}

/-- The closed region `0 ≤ W ≤ 𝗌₁`, `W²/2 ≤ σ ≤ σ₁`. -/
def Rset : Set (ℝ × ℝ) := (Icc 0 s1 ×ˢ Icc 0 sig1) ∩ Sset

lemma isClosed_Sset : IsClosed Sset := isClosed_le (by fun_prop) (by fun_prop)

lemma isCompact_Rset : IsCompact Rset :=
  (isCompact_Icc.prod isCompact_Icc).inter_right isClosed_Sset

lemma W_sq_le {W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ s1) : W ^ 2 / 2 ≤ sig1 := by
  have := pow_le_pow_left₀ h0 h1 2; rw [s1_sq] at this; linarith

lemma continuousOn_Fz {u : ℂ → ℂ} (hu : Hyp240 u) (τ : ℂ) : ContinuousOn (Fz u τ) Rset := by
  rintro p ⟨⟨⟨h1, h2⟩, ⟨-, h4⟩⟩, h5⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / τ)).continuousAt.mul ?_
  have hW := W_sq_le h1 h2
  have h5' : p.1 ^ 2 / 2 ≤ p.2 := h5
  refine continuousAt_mS hu (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
    (g := fun p : ℝ × ℝ ↦ ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)) (by fun_prop) (by fun_prop) ?_ ?_
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; linarith [sig1_le_rho]
  · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [abs_of_nonneg (by linarith)]; linarith [sig1_le_rho]

/-- The box `(0, 𝗌₁] × (0, σ₁]`. -/
def Tbox : Set (ℝ × ℝ) := Ioc 0 s1 ×ˢ Ioc 0 sig1

lemma integrable_ind {u : ℂ → ℂ} (hu : Hyp240 u) (τ : ℂ) :
    Integrable (Sset.indicator (Fz u τ))
      ((volume.restrict (Ioc (0 : ℝ) s1)).prod (volume.restrict (Ioc (0 : ℝ) sig1))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := isCompact_Rset.exists_bound_of_continuousOn (continuousOn_Fz hu τ)
  have hsub : Tbox ⊆ Icc 0 s1 ×ˢ Icc 0 sig1 := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume Tbox < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := isClosed_Sset.measurableSet
  have hmT : MeasurableSet Tbox := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ Tbox ⊆ Rset := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact ((continuousOn_Fz hu τ).mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

/-- `N(W) = ∫₀^{σ₁ − W²/2} e^{−s/τ}·√2·ẽ(W²/2, s) ds`. -/
def Nf (u : ℂ → ℂ) (τ : ℂ) (W : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..(sig1 - W ^ 2 / 2), cexp (-(s : ℂ) / τ) * mS u W s

lemma slice_W {u : ℂ → ℂ} (τ : ℂ) {W : ℝ} (hW : W ∈ Ioc 0 s1) :
    ∫ σ in Ioc (0 : ℝ) sig1, Sset.indicator (Fz u τ) (W, σ) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W := by
  have hW2 := W_sq_le hW.1.le hW.2
  have hpos : 0 < W ^ 2 / 2 := by have := hW.1; positivity
  have e1 : (fun σ ↦ Sset.indicator (Fz u τ) (W, σ)) =
      (Ici (W ^ 2 / 2)).indicator (fun σ ↦ Fz u τ (W, σ)) := by
    funext σ
    by_cases h : W ^ 2 / 2 ≤ σ
    · rw [indicator_of_mem (show (W, σ) ∈ Sset from h), indicator_of_mem (show σ ∈ Ici _ from h)]
    · rw [indicator_of_notMem (show (W, σ) ∉ Sset from h),
        indicator_of_notMem (show σ ∉ Ici _ from h)]
  rw [e1, setIntegral_indicator measurableSet_Ici]
  have e2 : Ioc 0 sig1 ∩ Ici (W ^ 2 / 2) = Icc (W ^ 2 / 2) sig1 := by
    ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW2, Nf,
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (fun σ ↦ Fz u τ (W, σ)) (W ^ 2 / 2)
    (a := 0) (b := sig1 - W ^ 2 / 2)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hτ : ∀ z : ℂ, cexp z = cexp z := fun _ ↦ rfl
  simp only [Fz]
  rw [show ((x + W ^ 2 / 2 - W ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) by push_cast; ring,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `h(σ) = e^{−σ/τ}·(2σ)^{1/2}∫₀¹ √2·ẽ(y²σ, (1 − y²)σ) dy`. -/
def hS (u : ℂ → ℂ) (τ : ℂ) (σ : ℝ) : ℂ :=
  cexp (-(σ : ℂ) / τ) * ((√(2 * σ) : ℂ) *
    ∫ y in (0 : ℝ)..1, mS u ((y : ℂ) * (√(2 * σ) : ℂ)) ((1 - (y : ℂ) ^ 2) * σ))

lemma slice_sigma {u : ℂ → ℂ} (τ : ℂ) {σ : ℝ} (hσ : σ ∈ Ioc 0 sig1) :
    ∫ W in Ioc (0 : ℝ) s1, Sset.indicator (Fz u τ) (W, σ) = hS u τ σ := by
  set c := √(2 * σ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hc2 : c ^ 2 = 2 * σ := Real.sq_sqrt (by linarith [hσ.1])
  have hcs : c ≤ s1 := by
    unfold s1; exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e0 : ∫ W in Ioc (0 : ℝ) s1, Sset.indicator (Fz u τ) (W, σ) =
      ∫ W in Ioc (0 : ℝ) s1, (Iic c).indicator (fun W ↦ Fz u τ (W, σ)) W := by
    refine setIntegral_congr_fun measurableSet_Ioc fun W hW ↦ ?_
    have hiff : W ^ 2 / 2 ≤ σ ↔ W ≤ c := by
      rw [hc, Real.le_sqrt hW.1.le (by linarith [hσ.1])]; constructor <;> intro h <;> linarith
    by_cases h : W ≤ c
    · rw [indicator_of_mem (show W ∈ Iic c from h), indicator_of_mem
        (show (W, σ) ∈ Sset from hiff.2 h)]
    · rw [indicator_of_notMem (show W ∉ Iic c from h), indicator_of_notMem
        (show (W, σ) ∉ Sset from fun h' ↦ h (hiff.1 h'))]
  rw [e0, setIntegral_indicator measurableSet_Iic,
    show Ioc 0 s1 ∩ Iic c = Ioc 0 c by
      ext W; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hcs⟩, h3⟩,
    ← intervalIntegral.integral_of_le hc0.le]
  have h := intervalIntegral.integral_comp_mul_left (fun W ↦ Fz u τ (W, σ)) hc0.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have h' : ∫ W in (0 : ℝ)..c, Fz u τ (W, σ) = c • ∫ y in (0 : ℝ)..1, Fz u τ (c * y, σ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  rw [h', hS, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [Fz]
  have e3 : (((σ - (c * y) ^ 2 / 2 : ℝ)) : ℂ) = (1 - (y : ℂ) ^ 2) * σ := by
    rw [mul_pow, hc2]; push_cast; ring
  rw [e3, show ((c * y : ℝ) : ℂ) = (y : ℂ) * (c : ℂ) by push_cast; ring]
  ring

lemma near_eq {u : ℂ → ℂ} (hu : Hyp240 u) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W) volume 0 s1 ∧
    IntervalIntegrable (hS u τ) volume 0 sig1 ∧
    ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W =
      ∫ σ in (0 : ℝ)..sig1, hS u τ σ := by
  have hI := integrable_ind hu τ
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) s1)),
      ∫ σ in Ioc (0 : ℝ) sig1, Sset.indicator (Fz u τ) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ slice_W τ hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) sig1)),
      ∫ W in Ioc (0 : ℝ) s1, Sset.indicator (Fz u τ) (W, σ) = hS u τ σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ slice_sigma τ hσ
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le s1_pos.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le sig1_pos.le).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le s1_pos.le, intervalIntegral.integral_of_le sig1_pos.le,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (Fz u τ) (W, σ)) hI


/-! ### The substitution `σ = W²/2` -/

/-- `J(W) = ∫₀¹ √2·ẽ(y²W²/2, (1 − y²)W²/2) dy`. -/
def Jf (u : ℂ → ℂ) (W : ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..1, mS u ((y : ℂ) * W) ((1 - (y : ℂ) ^ 2) * W ^ 2 / 2)

lemma subst_sq {g : ℝ → ℂ} :
    ∫ W in (0 : ℝ)..s1, (W : ℝ) • g (W ^ 2 / 2) = ∫ σ in (0 : ℝ)..sig1, g σ ∧
    (IntervalIntegrable (fun W : ℝ ↦ (W : ℝ) • g (W ^ 2 / 2)) volume 0 s1 ↔
      IntervalIntegrable g volume 0 sig1) := by
  have hf : ContinuousOn (fun W : ℝ ↦ W ^ 2 / 2) [[0, s1]] := by fun_prop
  have hff' : ∀ x ∈ Ioo (min 0 s1) (max 0 s1),
      HasDerivAt (fun W : ℝ ↦ W ^ 2 / 2) x x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).pow 2).div_const 2
  have hf' : ∀ x ∈ Ioo (min 0 s1) (max 0 s1), (0 : ℝ) ≤ x := fun x hx ↦ by
    rw [min_eq_left s1_pos.le] at hx; exact hx.1.le
  have e0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  have e1 : s1 ^ 2 / 2 = sig1 := by rw [s1_sq]; ring
  have h1 := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hf hff' hf'
  have h2 := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g) hf hff' hf'
  simp only [Function.comp_def, e0, e1] at h1 h2
  exact ⟨h1, h2⟩

lemma hS_sq {u : ℂ → ℂ} (τ : ℂ) {W : ℝ} (hW : 0 ≤ W) :
    (W : ℝ) • hS u τ (W ^ 2 / 2) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := by
  have e : √(2 * (W ^ 2 / 2)) = W := by
    rw [show 2 * (W ^ 2 / 2) = W ^ 2 by ring, Real.sqrt_sq hW]
  rw [hS, e, Complex.real_smul, Jf]
  have e2 : ∀ y : ℝ, (1 - (y : ℂ) ^ 2) * ((W ^ 2 / 2 : ℝ) : ℂ) = (1 - (y : ℂ) ^ 2) * W ^ 2 / 2 :=
    fun y ↦ by push_cast; ring
  simp_rw [e2]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / τ) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) := by
    congr 1; push_cast; ring
  rw [e3]; ring

lemma near_eq_J {u : ℂ → ℂ} (hu : Hyp240 u) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W) volume 0 s1 ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W))
      volume 0 s1 ∧
    ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W =
      ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := by
  obtain ⟨h1, h2, h3⟩ := near_eq hu τ
  obtain ⟨h4, h5⟩ := subst_sq (g := hS u τ)
  have hc : ∀ W ∈ [[(0 : ℝ), s1]], (W : ℝ) • hS u τ (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := fun W hW ↦ by
    rw [uIcc_of_le s1_pos.le] at hW; exact hS_sq τ hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc


/-! ### Assembling the piece `Γ₀` -/

lemma cpow_sq_half {W : ℝ} (hW : 0 ≤ W) : ((W : ℂ) ^ 2) ^ (1 / 2 : ℂ) = W := by
  rw [show (W : ℂ) ^ 2 = ((W ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hW]

lemma sqrt2_Bw (u : ℂ → ℂ) (W : ℂ) :
    (√2 : ℂ) * Bw u W = (aS u W + aS u (-W)) + W ^ 2 * Jf u W := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [Bw, Jf, intervalIntegral.integral_div]
  field_simp

/-- The main term `∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ` in the variable `W = (2σ)^{1/2}`. -/
lemma main_eq (u : ℂ → ℂ) (τ : ℂ) :
    ∫ σ in (0 : ℝ)..sig1, cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB u σ =
      ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) *
        ((aS u W + aS u (-W)) + (W : ℂ) ^ 2 * Jf u W) := by
  rw [← (subst_sq (g := fun σ : ℝ ↦ cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB u σ)).1]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun W hW ↦ ?_)
  rw [uIoc_of_le s1_pos.le] at hW
  have hW0 := hW.1
  have e1 : √(W ^ 2 / 2) = W / √2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hW0.le]
  have e2 : bB u ((W ^ 2 / 2 : ℝ) : ℂ) = Bw u W := by
    rw [bB, show 2 * ((W ^ 2 / 2 : ℝ) : ℂ) = (W : ℂ) ^ 2 by push_cast; ring, cpow_sq_half hW0.le]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / τ) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, ← sqrt2_Bw, Complex.real_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  push_cast
  field_simp

/-- `∫_{σ₁ − W²/2}^∞ e^{−s/τ}·√2·ẽ(W²/2, s) ds`, the part `r + s > σ₁`. -/
def Far (u : ℂ → ℂ) (τ : ℂ) (W : ℝ) : ℂ :=
  ∫ s : ℝ in Ioi (sig1 - W ^ 2 / 2), cexp (-(s : ℂ) / τ) * mS u W s

lemma im_u_pos {u : ℂ → ℂ} (hu : Hyp240 u) {s : ℝ} (hs : |s| ≤ s1) : 0 < (u s).im := by
  linarith [(hu.mapsTo _ (mem_ball_RG hs)).2.1]

lemma lap_split {u : ℂ → ℂ} (hu : Hyp240 u) {τ : ℂ} (hτ : 0 < τ.re) {W : ℝ} (hW0 : 0 ≤ W)
    (hW1 : W ≤ s1) :
    aS u W * LapE τ (u W) + aS u (-W) * LapE τ (u (-W)) = Nf u τ W + Far u τ W := by
  have hp := im_u_pos hu (s := W) (by rwa [abs_of_nonneg hW0])
  have hm := im_u_pos hu (s := -W) (by rwa [abs_neg, abs_of_nonneg hW0])
  rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl] at hm
  have i1 := (integrableOn_lapE hp hτ).const_mul (aS u W)
  have i2 := (integrableOn_lapE hm hτ).const_mul (aS u (-W))
  have hX : 0 ≤ sig1 - W ^ 2 / 2 := by linarith [W_sq_le hW0 hW1]
  have hsum : IntegrableOn (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * mS u W s) (Ioi 0) :=
    IntegrableOn.congr_fun (i1.add i2) (fun s _ ↦ by simp only [Pi.add_apply, mS]; ring)
      measurableSet_Ioi
  rw [LapE, LapE, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  rw [show (∫ s in Ioi (0 : ℝ), (aS u W * (cexp (-(s : ℂ) / τ) * Econv (u W, s)) +
      aS u (-W) * (cexp (-(s : ℂ) / τ) * Econv (u (-W), s)))) =
      ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * mS u W s from
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp only [mS]; ring]
  rw [← Ioc_union_Ioi_eq_Ioi hX, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hsum.mono_set Ioc_subset_Ioi_self) (hsum.mono_set (Ioi_subset_Ioi hX)),
    Nf, Far, intervalIntegral.integral_of_le hX]

lemma continuousOn_path {u : ℂ → ℂ} (hu : Hyp240 u) {τ : ℂ} (hτ : 0 < τ.re) :
    ContinuousOn (fun s : ℝ ↦ Fint τ (u s) * deriv u s) (Icc (-s1) s1) := fun s hs ↦ by
  have hb := mem_ball_RG (abs_le.2 hs)
  have hmem := hu.mapsTo _ hb
  have hdu := hu.diff.differentiableAt (isOpen_ball.mem_nhds hb)
  have hF : ContinuousAt (Fint τ) (u s) := (continuousOn_Fint hτ).continuousAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds (show 0 < (u s).im by
      linarith [hmem.2.1]))
  have h1 : ContinuousAt (fun s : ℝ ↦ Fint τ (u s)) s :=
    ContinuousAt.comp (g := Fint τ ∘ u) (f := fun s : ℝ ↦ (s : ℂ))
      (hF.comp hdu.continuousAt) (by fun_prop)
  have h2 : ContinuousAt (fun s : ℝ ↦ deriv u s) s :=
    ContinuousAt.comp (g := deriv u) (f := fun s : ℝ ↦ (s : ℂ))
      (((hu.diff.deriv isOpen_ball) _ hb).differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
      (by fun_prop)
  exact (h1.mul h2).continuousWithinAt

/-- `ε₁ = ∫₀^{𝗌₁} e^{−W²/(2τ)}·(the part r + s > σ₁) dW`. -/
def eps1 (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Far u τ W

lemma piece_eq {u : ℂ → ℂ} (hu : Hyp240 u) {τ : ℂ} (hτ : 0 < τ.re) :
    ∫ s in (-s1)..s1, Fint τ (u s) * deriv u s = cexp (A0 / τ) *
      ((∫ σ in (0 : ℝ)..sig1, cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB u σ) +
        eps1 u τ) := by
  have hc := continuousOn_path hu hτ
  rw [fold_integral s1_pos.le hc, main_eq]
  set E0 := cexp (A0 / τ)
  have hE0 : E0 ≠ 0 := Complex.exp_ne_zero _
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ))
  have hT : ∀ W ∈ [[(0 : ℝ), s1]], Fint τ (u W) * deriv u W + Fint τ (u (-W : ℝ)) * deriv u (-W : ℝ)
      = E0 * (g W * (aS u W + aS u (-W)) + g W * Nf u τ W + g W * Far u τ W) := by
    intro W hW
    rw [uIcc_of_le s1_pos.le] at hW
    have h1 : |W| ≤ s1 := by rw [abs_of_nonneg hW.1]; exact hW.2
    have h2 : |-W| ≤ s1 := by rwa [abs_neg]
    rw [Fint_path hu hτ h1, Fint_path hu hτ h2]
    have hs := lap_split hu hτ hW.1 hW.2
    simp only [g]
    rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl, neg_sq]
    linear_combination (E0 * cexp (-(W : ℂ) ^ 2 / (2 * τ))) * hs
  obtain ⟨hN, hJ, hNJ⟩ := near_eq_J hu τ
  have hgc : Continuous g := by fun_prop
  have haS : ContinuousOn (fun W : ℝ ↦ aS u W + aS u (-W)) [[0, s1]] := fun W hW ↦ by
    rw [uIcc_of_le s1_pos.le] at hW
    have h1 : ‖(W : ℂ)‖ < RG := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW.1]
      exact hW.2.trans_lt s1_lt_RG
    have hb : (W : ℂ) ∈ ball (0 : ℂ) RG := mem_ball_zero_iff.2 h1
    have hb' : -(W : ℂ) ∈ ball (0 : ℂ) RG := mem_ball_zero_iff.2 (by rwa [norm_neg])
    exact (((differentiableAt_aS hu hb).continuousAt.comp (f := fun W : ℝ ↦ (W : ℂ))
      (by fun_prop)).add ((differentiableAt_aS hu hb').continuousAt.comp
        (f := fun W : ℝ ↦ -(W : ℂ)) (by fun_prop))).continuousWithinAt
  have hA : IntervalIntegrable (fun W ↦ g W * (aS u W + aS u (-W))) volume 0 s1 :=
    (hgc.continuousOn.mul haS).intervalIntegrable
  have htot : IntervalIntegrable (fun W : ℝ ↦ Fint τ (u W) * deriv u W +
      Fint τ (u (-W : ℝ)) * deriv u (-W : ℝ)) volume 0 s1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le s1_pos.le]
    refine (hc.mono (Icc_subset_Icc (by linarith [s1_pos]) le_rfl)).add ?_
    exact (hc.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1, s1_pos]⟩)
  have hF : IntervalIntegrable (fun W ↦ g W * Far u τ W) volume 0 s1 := by
    have h := ((htot.const_mul E0⁻¹).sub hA).sub hN
    refine h.congr fun W hW ↦ ?_
    have := hT W (uIoc_subset_uIcc hW)
    rw [this, inv_mul_cancel_left₀ hE0]; simp only [g]; ring
  rw [intervalIntegral.integral_congr hT, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hA.add hN) hF, intervalIntegral.integral_add hA hN, hNJ,
    ← intervalIntegral.integral_add hA hJ, eps1]
  congr 2
  · refine intervalIntegral.integral_congr fun W _ ↦ ?_
    simp only [g]; ring


/-! ### The bound for `ε₁` -/

/-- `c₀ = e^{−0.005}/(6(1 − e^{−0.005}))`, the constant `c` of `|E(u, s)| ≤ c·e^{2(cs)^{1/2}}` on
`G`. -/
def c0 : ℝ := Real.exp (-0.005) / (6 * (1 - Real.exp (-0.005)))

lemma exp_small_lt : Real.exp (-0.005) < 1 := by rw [Real.exp_lt_one_iff]; norm_num

lemma c0_nonneg : 0 ≤ c0 :=
  div_nonneg (Real.exp_pos _).le (by linarith [exp_small_lt])

lemma norm_exp_Iu_eq (w : ℂ) : ‖cexp (I * w)‖ = Real.exp (-w.im) := by
  rw [Complex.norm_exp]; simp

lemma cz_le_c0 {w : ℂ} (hw : 0.005 < w.im) : cz (cexp (I * w)) ≤ c0 := by
  rw [cz, c0, norm_exp_Iu_eq]
  have h1 : Real.exp (-w.im) ≤ Real.exp (-0.005) := Real.exp_le_exp.2 (by linarith)
  have h2 := exp_small_lt
  exact div_le_div₀ (Real.exp_pos _).le h1 (by linarith) (by linarith)

lemma norm_Econv_G {w : ℂ} (hw : w ∈ Gset) {s : ℝ} (hs : 0 ≤ s) :
    ‖Econv (w, (s : ℂ))‖ ≤ c0 * Real.exp (2 * √(c0 * s)) := by
  have hz := norm_exp_Iu_lt (show 0 < w.im by linarith [hw.2.1])
  have h1 := norm_Econv_real_le hz s
  have h2 := cz_le_c0 hw.2.1
  rw [abs_of_nonneg hs] at h1
  have h0 := c0_nonneg
  refine h1.trans ?_
  gcongr

lemma bound_aS {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ Ma, 0 ≤ Ma ∧ ∀ s : ℝ, |s| ≤ s1 → ‖aS u s‖ ≤ Ma := by
  have hc : ContinuousOn (fun s : ℝ ↦ aS u s) (Icc (-s1) s1) := fun s hs ↦ by
    have hb := mem_ball_RG (abs_le.2 hs)
    exact ((differentiableAt_aS hu hb).continuousAt.comp (f := fun s : ℝ ↦ (s : ℂ))
      (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM s (abs_le.1 hs)).trans (le_max_left _ _)⟩

lemma norm_mS_le {u : ℂ → ℂ} (hu : Hyp240 u) {Ma : ℝ}
    (hMa : ∀ s : ℝ, |s| ≤ s1 → ‖aS u s‖ ≤ Ma) {W : ℝ} (hW : |W| ≤ s1) {s : ℝ} (hs : 0 ≤ s) :
    ‖mS u W s‖ ≤ 2 * Ma * (c0 * Real.exp (2 * √(c0 * s))) := by
  have hW' : |-W| ≤ s1 := by rwa [abs_neg]
  have g1 := hu.mapsTo _ (mem_ball_RG hW)
  have g2 := hu.mapsTo _ (mem_ball_RG hW')
  have e1 := norm_Econv_G g1 hs
  have e2 := norm_Econv_G g2 hs
  rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl] at e2
  have a1 := hMa W hW
  have a2 := hMa (-W) hW'
  rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl] at a2
  rw [mS]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hE : 0 ≤ c0 * Real.exp (2 * √(c0 * s)) := mul_nonneg c0_nonneg (Real.exp_pos _).le
  have hM : 0 ≤ Ma := (norm_nonneg _).trans a1
  have m1 := mul_le_mul a1 e1 (norm_nonneg _) hM
  have m2 := mul_le_mul a2 e2 (norm_nonneg _) hM
  linarith

lemma norm_Far_le {u : ℂ → ℂ} (hu : Hyp240 u) {Ma : ℝ} (hMa0 : 0 ≤ Ma)
    (hMa : ∀ s : ℝ, |s| ≤ s1 → ‖aS u s‖ ≤ Ma) {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (hσ : σ ^ 2 ≤ 15) {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ s1) :
    ‖Far u ((t : ℂ) * (1 + σ * I)) W‖ ≤ 2 * Ma * c0 * Real.exp (16 * c0) *
      (Real.exp (-((1 - t) * (1 / (t * (1 + σ ^ 2))) * (sig1 - W ^ 2 / 2))) /
        ((1 - t) * (1 / (t * (1 + σ ^ 2))))) := by
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hc0 := c0_nonneg
  have hκ0 : 0 < κ := by positivity
  have htκ : t * κ = 1 / (1 + σ ^ 2) := by rw [hκ]; field_simp
  have hk : 0 < (1 - t) * κ := mul_pos (by linarith) hκ0
  set K := 2 * Ma * c0 * Real.exp (16 * c0)
  have hX : 0 ≤ sig1 - W ^ 2 / 2 := by linarith [W_sq_le hW0 hW1]
  have hint := (exp_neg_integrableOn_Ioi (sig1 - W ^ 2 / 2) hk).const_mul K
  rw [Far]
  refine (norm_integral_le_of_norm_le hint ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := hX.trans (le_of_lt hs)
    rw [norm_mul, norm_cexp_neg_div, re_inv_tau ht]
    have h1 := norm_mS_le hu hMa (W := W) (by rwa [abs_of_nonneg hW0]) hs0
    have h2 : 2 * √(c0 * s) ≤ t * κ * s + c0 / (t * κ) :=
      two_sqrt_le c0_nonneg hs0 (by positivity)
    have h3 : c0 / (t * κ) ≤ 16 * c0 := by
      rw [htκ, div_div_eq_mul_div, div_one]
      nlinarith [c0_nonneg]
    calc Real.exp (-κ * s) * ‖mS u W s‖
        ≤ Real.exp (-κ * s) * (2 * Ma * (c0 * Real.exp (t * κ * s + 16 * c0))) := by
          gcongr
          exact h1.trans (by gcongr; linarith)
      _ = K * Real.exp (-((1 - t) * κ) * s) := by
          simp only [K]
          rw [show t * κ * s + 16 * c0 = 16 * c0 + t * κ * s by ring, Real.exp_add]
          have : Real.exp (-((1 - t) * κ) * s) = Real.exp (-κ * s) * Real.exp (t * κ * s) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _]
    rw [neg_mul, neg_div_neg_eq]


lemma norm_gauss_W (t σ W : ℝ) (ht : 0 < t) :
    ‖cexp (-(W : ℂ) ^ 2 / (2 * ((t : ℂ) * (1 + σ * I))))‖ =
      Real.exp (-(1 / (t * (1 + σ ^ 2))) * (W ^ 2 / 2)) := by
  have e : ∀ τ : ℂ, -(W : ℂ) ^ 2 / (2 * τ) = -((W ^ 2 / 2 : ℝ) : ℂ) / τ := fun τ ↦ by
    push_cast; ring
  rw [e, norm_cexp_neg_div, re_inv_tau ht]

lemma norm_eps1_le {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → σ ^ 2 ≤ 15 →
      ‖eps1 u ((t : ℂ) * (1 + σ * I))‖ ≤ C * t * Real.exp (-(sig1 * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨Ma, hMa0, hMa⟩ := bound_aS hu
  set K := 2 * Ma * c0 * Real.exp (16 * c0)
  have hK : 0 ≤ K := by have := c0_nonneg; positivity
  refine ⟨K * Real.exp (1 / 4) * 32 * s1, fun t σ ht ht1 hσ ↦ ?_⟩
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have htκ : t * κ = 1 / (1 + σ ^ 2) := by rw [hκ]; field_simp
  have htκ1 : t * κ ≤ 1 := by rw [htκ, div_le_one (by positivity)]; nlinarith
  have hk : 0 < (1 - t) * κ := mul_pos (by linarith) hκ0
  have hinv : 1 / ((1 - t) * κ) ≤ 32 * t := by
    rw [div_le_iff₀ hk]
    have h16 : 1 / 16 ≤ t * κ := by
      rw [htκ]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    nlinarith
  rw [eps1]
  have hb : ∀ W ∈ uIoc (0 : ℝ) s1, ‖cexp (-(W : ℂ) ^ 2 / (2 * ((t : ℂ) * (1 + σ * I)))) *
      Far u ((t : ℂ) * (1 + σ * I)) W‖ ≤ K * Real.exp (1 / 4) * 32 * t *
        Real.exp (-(sig1 * κ)) := by
    intro W hW
    rw [uIoc_of_le s1_pos.le] at hW
    have hW0 := hW.1.le
    have hr := W_sq_le hW0 hW.2
    rw [norm_mul, norm_gauss_W t σ W ht]
    have hF := norm_Far_le hu hMa0 hMa ht ht1 hσ hW0 hW.2
    rw [← hκ] at hF ⊢
    have hE : -κ * (W ^ 2 / 2) + -((1 - t) * κ * (sig1 - W ^ 2 / 2)) ≤
        1 / 4 + -(sig1 * κ) := by
      have hr0 : 0 ≤ W ^ 2 / 2 := by positivity
      have : t * κ * (sig1 - W ^ 2 / 2) ≤ 1 / 4 := by
        calc t * κ * (sig1 - W ^ 2 / 2) ≤ 1 * (sig1 - W ^ 2 / 2) := by
              gcongr
          _ ≤ 1 / 4 := by unfold sig1; linarith
      nlinarith
    calc Real.exp (-κ * (W ^ 2 / 2)) * ‖Far u ((t : ℂ) * (1 + σ * I)) W‖
        ≤ Real.exp (-κ * (W ^ 2 / 2)) * (K * (Real.exp (-((1 - t) * κ * (sig1 - W ^ 2 / 2))) /
            ((1 - t) * κ))) := by gcongr
      _ = K * Real.exp (-κ * (W ^ 2 / 2) + -((1 - t) * κ * (sig1 - W ^ 2 / 2))) *
            (1 / ((1 - t) * κ)) := by rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (1 / 4 + -(sig1 * κ)) * (32 * t) := by
          gcongr
      _ = K * Real.exp (1 / 4) * 32 * t * Real.exp (-(sig1 * κ)) := by
          rw [Real.exp_add]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos s1_pos]; ring


/-! ### Lemma P242 (b) -/

lemma tail_bound {G : ℝ → ℂ} (hF : Integrable G) {B : ℝ → ℝ} (hB : Integrable B)
    (hB0 : ∀ v, 0 ≤ B v) {a : ℝ} (h : ∀ v, (a ≤ v ∨ v ≤ -a) → ‖G v‖ ≤ B v) :
    ‖(∫ v : ℝ, G v) - ∫ v in (-a)..a, G v‖ ≤ 2 * ∫ v, B v := by
  have hIB : 0 ≤ ∫ v, B v := integral_nonneg hB0
  rcases le_or_gt 0 a with ha | ha
  · have hs : (∫ v, G v) - ∫ v in Ioc (-a) a, G v = ∫ v in (Ioc (-a) a)ᶜ, G v := by
      rw [← integral_add_compl measurableSet_Ioc hF]; ring
    rw [intervalIntegral.integral_of_le (by linarith), hs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : ∫ v in (Ioc (-a) a)ᶜ, ‖G v‖ ≤ ∫ v in (Ioc (-a) a)ᶜ, B v := by
      refine setIntegral_mono_on hF.norm.integrableOn hB.integrableOn
        measurableSet_Ioc.compl fun v hv ↦ h v ?_
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with hv | hv
      · exact Or.inr hv
      · exact Or.inl hv.le
    have h2 : ∫ v in (Ioc (-a) a)ᶜ, B v ≤ ∫ v, B v :=
      setIntegral_le_integral hB (ae_of_all _ hB0)
    linarith
  · have hall : ∀ v, ‖G v‖ ≤ B v := fun v ↦ h v (by
      rcases le_or_gt a v with hv | hv
      · exact Or.inl hv
      · exact Or.inr (by linarith))
    have h1 : ‖∫ v, G v‖ ≤ ∫ v, B v :=
      (norm_integral_le_integral_norm _).trans (integral_mono hF.norm hB hall)
    have h2 : ‖∫ v in (-a)..a, G v‖ ≤ ∫ v, B v :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        ((setIntegral_mono hF.norm.integrableOn hB.integrableOn hall).trans
          (setIntegral_le_integral hB (ae_of_all _ hB0)))
    have h3 := norm_sub_le (∫ v, G v) (∫ v in (-a)..a, G v)
    linarith

lemma sq_le_15 {σ : ℝ} (hσ : |σ| ≤ lamB) : σ ^ 2 ≤ 15 := by
  have h := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
  rwa [sq_abs, lamB, Real.sq_sqrt (by norm_num)] at h

lemma norm_pref_le {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    ‖(2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) * (1 + σ * I) / 8)‖ ≤
      Real.exp 1 * (√t)⁻¹ := by
  rw [norm_mul, V189.norm_cpow_neg_half, Complex.norm_exp]
  have hre : ((t : ℂ) * (1 + σ * I) / 8).re = t / 8 := by simp
  rw [hre, mul_comm]
  have h1 : Real.exp (t / 8) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have h2 : (√‖2 * π * ((t : ℂ) * (1 + σ * I))‖)⁻¹ ≤ (√t)⁻¹ := by
    have hn : t ≤ ‖2 * π * ((t : ℂ) * (1 + σ * I))‖ := by
      have := Complex.re_le_norm (2 * π * ((t : ℂ) * (1 + σ * I)))
      have hr : (2 * π * ((t : ℂ) * (1 + σ * I))).re = 2 * π * t := by simp
      rw [hr] at this
      nlinarith [Real.pi_gt_three]
    exact inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt hn)
  gcongr

/-- **Lemma P242 (b)** of v210, from the hypotheses `Hyp240`, `Hyp241b`.

[formalises: v210 Lemma P242 (b)]

Scope: `t₀ = 1/2`; for `τ = t(1 + iσ)`, `0 < t ≤ 1/2`, `|σ| ≤ λ = √15`:
`g₁(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₀/τ}[∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ + ε₁] + ε₂` with
`|ε₁| ≤ Ct·e^{−σ₁ϰ}`, `ϰ = Re(1/τ)`, and `|ε₂| ≤ Ct^{−1/2}e^{0.2445/t}`; `g₁ = gc 1` the series of
Lemma P184, `𝔟 = bB u` as in (a). Lemmas P240 (b), (c) and P241 (b) enter as the hypotheses
`Hyp240` and `Hyp241b` on `u` (certified computations, not formalised); Lemmas P238, P239, P241 (a)
and P184 are used as formalised. The line of Lemma P184 is moved to the path `Γ_L + Γ₀ + Γ_R` by a
primitive on a disc in `Im u > 0` that contains `G`, for every `t`; the part `r + s ≤ σ₁` of the
double integral is rearranged in the variables `W = 𝗌`, `σ = r + s`, `W = y(2σ)^{1/2}`. -/
theorem lemmaP242_b {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB →
      ∃ ε₁ ε₂ : ℂ,
        ‖ε₁‖ ≤ C * t * Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
        ‖ε₂‖ ≤ C * (√t)⁻¹ * Real.exp (0.2445 / t) ∧
        V189.gc 1 ((t : ℂ) * (1 + σ * I)) =
          (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) * (1 + σ * I) / 8) *
            cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
            ((∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / ((t : ℂ) * (1 + σ * I))) *
              (((√x)⁻¹ : ℝ) : ℂ) * bB u x) + ε₁) + ε₂ := by
  obtain ⟨C1, hC1⟩ := norm_eps1_le hu
  have hG1 := hu.mapsTo _ (mem_ball_RG (le_of_eq (abs_of_pos s1_pos)))
  set L := (u s1).im
  have hL : 0 < L := by linarith [hG1.2.1]
  have hKT : 0 ≤ KT L := by unfold KT; positivity
  set C2 := Real.exp 1 * (2 * (KT L * √(π / (1 / 64))))
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨max C1 C2, fun t σ ht ht1 hσ ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτ : 0 < τ.re := by simpa [τ] using ht
  set P := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  set T := (∫ v : ℝ, Fint τ (v + L * I)) - ∫ v in (-(u s1).re)..(u s1).re, Fint τ (v + L * I)
  refine ⟨eps1 u τ, P * T, ?_, ?_, ?_⟩
  · rw [re_inv_tau ht]
    refine (hC1 t σ ht ht1 (sq_le_15 hσ)).trans ?_
    gcongr
    exact le_max_left _ _
  · set B : ℝ → ℝ := fun v ↦ KT L * Real.exp (0.2445 / t) * Real.exp (-(1 / 64) * v ^ 2)
    have hB : Integrable B := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
    have hTb : ‖T‖ ≤ 2 * ∫ v, B v := by
      refine tail_bound (G := fun w : ℝ ↦ Fint τ (w + L * I)) (a := (u s1).re)
        (integrable_Fint_line hτ hL) hB (fun v ↦ by positivity) (fun v hv ↦ ?_)
      have h := norm_Fint_tail hu hb ht (by linarith) hσ hv
      refine h.trans (le_of_eq ?_)
      simp only [B]; congr 2; ring
    have hIB : ∫ v, B v = KT L * Real.exp (0.2445 / t) * √(π / (1 / 64)) := by
      simp only [B]; rw [integral_const_mul, integral_gaussian]
    rw [norm_mul]
    have hP := norm_pref_le (σ := σ) ht ht1
    calc ‖P‖ * ‖T‖ ≤ (Real.exp 1 * (√t)⁻¹) * (2 * (KT L * Real.exp (0.2445 / t) *
          √(π / (1 / 64)))) := by
          rw [← hIB]; gcongr
      _ = C2 * (√t)⁻¹ * Real.exp (0.2445 / t) := by simp only [C2]; ring
      _ ≤ max C1 C2 * (√t)⁻¹ * Real.exp (0.2445 / t) := by gcongr; exact le_max_right _ _
  · rw [gc_eq_Fint hτ hL]
    have hc := contour hu hτ
    have hp := piece_eq hu hτ
    have e : ∫ v : ℝ, Fint τ (v + L * I) =
        (∫ v in (-(u s1).re)..(u s1).re, Fint τ (v + L * I)) + T := by
      simp only [T]; ring
    rw [e, hc, hp]
    simp only [P]; ring


/-! ### Holomorphy of `𝔟` -/

/-- `w ↦ ∫₀¹ k(w, y) dy` is holomorphic where `k` is, for all `y ∈ [0, 1]`. -/
lemma integral_holo {k : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hk : DifferentiableOn ℂ k V) {U : Set ℂ} (hU : IsOpen U)
    (hUV : ∀ w ∈ U, ∀ y ∈ Icc (0 : ℝ) 1, ((w, (y : ℂ)) : ℂ × ℂ) ∈ V) :
    DifferentiableOn ℂ (fun w ↦ ∫ y in (0 : ℝ)..1, k (w, (y : ℂ))) U := by
  intro x0 hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x0 hx0
  set r := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall x0 (2 * r) ⊆ U :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hball
  set L := (fun q : ℂ × ℝ ↦ ((q.1, (q.2 : ℂ)) : ℂ × ℂ)) '' (closedBall x0 (2 * r) ×ˢ Icc 0 1)
  have hL : IsCompact L := ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hLV : L ⊆ V := by
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩; exact hUV _ (hcb h1) _ h2
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (hk.continuousOn.mono hLV)
  have hdA : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ k (x, (t : ℂ)) :=
    fun x hx t ht ↦ (hk _ (hUV x hx t ht)).differentiableAt (hV.mem_nhds (hUV x hx t ht))
  set F' : ℂ → ℝ → ℂ := fun x t ↦ fderiv ℂ k (x, (t : ℂ)) (1, 0)
  have hpair : ∀ (x : ℂ) (t : ℝ), HasDerivAt (fun w : ℂ ↦ ((w, (t : ℂ)) : ℂ × ℂ)) (1, 0) x :=
    fun x t ↦ (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, HasDerivAt (fun w ↦ k (w, (t : ℂ))) (F' x t) x :=
    fun t ht x hx ↦ (hdA x hx t ht).hasFDerivAt.comp_hasDerivAt x (hpair x t)
  have hIoc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  have hcont : ∀ x ∈ U, ContinuousOn (fun t : ℝ ↦ k (x, (t : ℂ))) (Icc 0 1) :=
    fun x hx t ht ↦ (ContinuousAt.comp (g := k) (f := fun t : ℝ ↦ ((x, (t : ℂ)) : ℂ × ℂ))
      (hdA x hx t ht).continuousAt (by fun_prop)).continuousWithinAt
  have hsub : ∀ x ∈ ball x0 r, closedBall x r ⊆ closedBall x0 (2 * r) := fun x hx z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    have := dist_triangle z x x0
    rw [mem_ball] at hx
    linarith
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball x0 r, ‖F' x t‖ ≤ M / r := by
    intro t ht x hx
    have hxU : x ∈ U := hcb (hsub x hx (mem_closedBall_self hr.le))
    rw [← (hd t ht x hxU).deriv]
    have hdc : DiffContOnCl ℂ (fun w ↦ k (w, (t : ℂ))) (ball x r) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hr.ne']
      exact fun z hz ↦ (hd t ht z (hcb (hsub x hx hz))).differentiableAt.differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc fun z hz ↦
      hM _ ⟨(z, t), ⟨hsub x hx (sphere_subset_closedBall hz), ht⟩, rfl⟩
  have hmeas : AEStronglyMeasurable (F' x0) (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hm : Measurable fun t : ℝ ↦ fderiv ℂ k (x0, (t : ℂ)) :=
      (measurable_fderiv ℂ k).comp (by fun_prop)
    exact ((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).continuous.measurable.comp
      hm).aestronglyMeasurable
  have hI := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x t ↦ k (x, (t : ℂ))) (F' := F') (x₀ := x0) (bound := fun _ ↦ M / r)
    (ball_mem_nhds x0 hr)
    (eventually_of_mem (hU.mem_nhds hx0) fun x hx ↦
      ((hcont x hx).mono fun t ht ↦ hIoc t ht).aestronglyMeasurable measurableSet_uIoc)
    ((hcont x0 hx0).intervalIntegrable_of_Icc zero_le_one) hmeas
    (ae_of_all _ fun t ht x hx ↦ hbound t (hIoc t ht) x hx) intervalIntegrable_const
    (ae_of_all _ fun t ht x hx ↦ hd t (hIoc t ht) x
      (hcb (hsub x hx (mem_closedBall_self hr.le))))
  exact hI.2.differentiableAt.differentiableWithinAt


/-- The integrand of `J` at `p = (w, y)`. -/
def kJ (u : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := mS u (p.2 * p.1) ((1 - p.2 ^ 2) * p.1 ^ 2 / 2)

/-- `{(w, y) : ±yw ∈ B(0, R_G)}`. -/
def Aset : Set (ℂ × ℂ) := {p | p.2 * p.1 ∈ ball (0 : ℂ) RG ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) RG}

/-- `(w, y) ↦ (u(±yw), (1 − y²)w²/2)`. -/
def fV (u : ℂ → ℂ) (e : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (u (e * (p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)

/-- Where `kJ` is holomorphic. -/
def Vg (u : ℂ → ℂ) : Set (ℂ × ℂ) := (Aset ∩ fV u 1 ⁻¹' Omega) ∩ fV u (-1) ⁻¹' Omega

lemma isOpen_Aset : IsOpen Aset :=
  (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ p.2 * p.1)).inter
    (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ -(p.2 * p.1)))

lemma continuousOn_fV {u : ℂ → ℂ} (hu : Hyp240 u) {e : ℂ} (he : e = 1 ∨ e = -1) :
    ContinuousOn (fV u e) Aset := by
  have hm : MapsTo (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) Aset (ball (0 : ℂ) RG) := by
    intro p hp
    rcases he with rfl | rfl
    · simpa using hp.1
    · simpa using hp.2
  have c0 : ContinuousOn (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) Aset :=
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ e * (p.2 * p.1)).continuousOn
  have c1 : ContinuousOn (fun p : ℂ × ℂ ↦ u (e * (p.2 * p.1))) Aset :=
    ContinuousOn.comp (g := u) (f := fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (t := ball 0 RG)
      hu.diff.continuousOn c0 hm
  have c2 : Continuous fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2 := by fun_prop
  exact c1.prodMk c2.continuousOn

lemma isOpen_Vg {u : ℂ → ℂ} (hu : Hyp240 u) : IsOpen (Vg u) := by
  have h1 := (continuousOn_fV hu (Or.inl rfl)).isOpen_inter_preimage isOpen_Aset isOpen_Omega
  exact ((continuousOn_fV hu (Or.inr rfl)).mono inter_subset_left).isOpen_inter_preimage h1
    isOpen_Omega

lemma differentiableOn_kJ {u : ℂ → ℂ} (hu : Hyp240 u) : DifferentiableOn ℂ (kJ u) (Vg u) := by
  rintro p ⟨⟨⟨hs1, hs2⟩, hO1'⟩, hO2'⟩
  have hO1 : ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [fV] using hO1'
  have hO2 : ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [fV] using hO2'
  refine DifferentiableAt.differentiableWithinAt ?_
  have hE := (lemmaP239_a).1
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) p := by fun_prop
  have hn : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p := by fun_prop
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2) p := by fun_prop
  have du1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs1)) hm
  have du2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs2)) hn
  have da1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (differentiableAt_aS hu hs1) hm
  have da2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (differentiableAt_aS hu hs2) hn
  have de1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO1).differentiableAt (isOpen_Omega.mem_nhds hO1)) (du1.prodMk hx)
  have de2 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO2).differentiableAt (isOpen_Omega.mem_nhds hO2)) (du2.prodMk hx)
  exact (da1.mul de1).add (da2.mul de2)

/-- `R₀ = (2ρ)^{1/2}`. -/
def R0 : ℝ := √(2 * rhoB)

lemma R0_pos : 0 < R0 := by unfold R0 rhoB; positivity

lemma R0_lt_RG : R0 < RG := by
  unfold R0 RG rhoB; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma mem_Vg {u : ℂ → ℂ} (hu : Hyp240 u) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R0) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ((w, (y : ℂ)) : ℂ × ℂ) ∈ Vg u := by
  rw [mem_closedBall, dist_zero_right] at hw
  have hw2 : ‖w‖ ^ 2 / 2 ≤ rhoB := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [R0, Real.sq_sqrt (by norm_num [rhoB])] at this; linarith
  have hny : ‖(y : ℂ) * w‖ = y * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hs : ‖(y : ℂ) * w‖ ^ 2 / 2 ≤ rhoB := by
    rw [hny, mul_pow]; nlinarith [sq_nonneg ‖w‖, sq_nonneg y]
  have hs' : ‖-((y : ℂ) * w)‖ ^ 2 / 2 ≤ rhoB := by rwa [norm_neg]
  have hx : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ ≤ rhoB - ‖(y : ℂ) * w‖ ^ 2 / 2 := by
    rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_pow, hny, mul_pow]
    simp only [RCLike.norm_ofNat]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg y]
  have hx' : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ ≤ rhoB - ‖-((y : ℂ) * w)‖ ^ 2 / 2 := by
    rwa [norm_neg]
  refine ⟨⟨⟨mem_ball_of_disc hs, mem_ball_of_disc hs'⟩, ?_⟩, ?_⟩
  · simpa [fV] using mem_Omega_u hu hs hx
  · simpa [fV] using mem_Omega_u hu hs' hx'

lemma Bw_eq (u : ℂ → ℂ) : Bw u = fun w ↦ ((aS u w + aS u (-w)) + w ^ 2 * Jf u w) / √2 := by
  funext w
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [← sqrt2_Bw]; field_simp

lemma exists_Bw_diff {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ R1, R0 < R1 ∧ DifferentiableOn ℂ (Bw u) (ball 0 R1) := by
  set K := (fun q : ℂ × ℝ ↦ ((q.1, (q.2 : ℂ)) : ℂ × ℂ)) '' (closedBall (0 : ℂ) R0 ×ˢ Icc 0 1)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hKV : K ⊆ Vg u := by rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩; exact mem_Vg hu h1 h2
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open (isOpen_Vg hu) hKV
  set δ' := min δ (RG - R0)
  have hδ' : 0 < δ' := lt_min hδ (by linarith [R0_lt_RG])
  refine ⟨δ' + R0, by linarith, ?_⟩
  have hU : ∀ w ∈ ball (0 : ℂ) (δ' + R0), ∀ y ∈ Icc (0 : ℝ) 1, ((w, (y : ℂ)) : ℂ × ℂ) ∈ Vg u := by
    intro w hw y hy
    rw [← thickening_closedBall hδ' R0_pos.le, mem_thickening_iff] at hw
    obtain ⟨w0, hw0, hd⟩ := hw
    refine hδV (mem_thickening_iff.2 ⟨(w0, (y : ℂ)), ⟨(w0, y), ⟨hw0, hy⟩, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hd.trans_le (min_le_left _ _)
  have hJ : DifferentiableOn ℂ (Jf u) (ball 0 (δ' + R0)) :=
    integral_holo (isOpen_Vg hu) (differentiableOn_kJ hu) isOpen_ball hU
  have hsub : ball (0 : ℂ) (δ' + R0) ⊆ ball 0 RG :=
    ball_subset_ball (by linarith [min_le_right δ (RG - R0)])
  have ha : DifferentiableOn ℂ (aS u) (ball 0 (δ' + R0)) := fun w hw ↦
    (differentiableAt_aS hu (hsub hw)).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ aS u (-w)) (ball 0 (δ' + R0)) := fun w hw ↦ by
    have : -w ∈ ball (0 : ℂ) RG := by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 (hsub hw)
    exact (DifferentiableAt.comp (g := aS u) (f := fun w : ℂ ↦ -w) w
      (differentiableAt_aS hu this) (by fun_prop)).differentiableWithinAt
  rw [Bw_eq]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hJ)).div_const _


lemma mS_neg (u : ℂ → ℂ) (w x : ℂ) : mS u (-w) x = mS u w x := by
  simp only [mS, neg_neg]; ring

lemma Bw_neg (u : ℂ → ℂ) (w : ℂ) : Bw u (-w) = Bw u w := by
  simp only [Bw, neg_neg, neg_sq, mul_neg, mS_neg]; ring

lemma sq_cpow_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at h

lemma Bw_of_sq (u : ℂ → ℂ) {w z : ℂ} (h : w ^ 2 = z) : Bw u w = Bw u (z ^ (1 / 2 : ℂ)) := by
  have h2 := sq_cpow_half z
  have : (w - z ^ (1 / 2 : ℂ)) * (w + z ^ (1 / 2 : ℂ)) = 0 := by
    linear_combination h - h2
  rcases mul_eq_zero.1 this with h3 | h3
  · rw [sub_eq_zero.1 h3]
  · rw [eq_neg_of_add_eq_zero_left h3, Bw_neg]

lemma norm_cpow_half (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, sq_cpow_half]

lemma differentiableAt_bB {u : ℂ → ℂ} {R1 : ℝ} (hR : 0 < R1)
    (hd : DifferentiableOn ℂ (Bw u) (ball 0 R1))
    {σ0 : ℂ} (hσ0 : σ0 ≠ 0) (hσ : ‖σ0‖ < R1 ^ 2 / 2) : DifferentiableAt ℂ (bB u) σ0 := by
  set c := (2 * σ0) ^ (1 / 2 : ℂ) with hc
  have hc2 : c ^ 2 = 2 * σ0 := sq_cpow_half _
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h] at hc2
    have : (2 : ℂ) * σ0 = 0 := by rw [← hc2]; ring
    exact hσ0 ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  have hcc : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  set g : ℂ → ℂ := fun σ ↦ c * (2 * σ / c ^ 2) ^ (1 / 2 : ℂ)
  have hg : bB u = Bw u ∘ g := by
    funext σ
    simp only [Function.comp, bB, g]
    refine (Bw_of_sq u ?_).symm
    rw [mul_pow, sq_cpow_half (2 * σ / c ^ 2)]; exact mul_div_cancel₀ _ hcc
  have hg0 : g σ0 = c := by
    simp only [g]; rw [← hc2, div_self hcc, one_cpow, mul_one]
  have hgd : DifferentiableAt ℂ g σ0 := by
    have h1 : 2 * σ0 / c ^ 2 ∈ slitPlane := by rw [← hc2, div_self hcc]; exact one_mem_slitPlane
    exact (differentiableAt_const _).mul
      ((by fun_prop : DifferentiableAt ℂ (fun σ ↦ 2 * σ / c ^ 2) σ0).cpow
        (differentiableAt_const _) h1)
  have hcR : c ∈ ball (0 : ℂ) R1 := by
    rw [mem_ball_zero_iff]
    have h1 : ‖c‖ ^ 2 < R1 ^ 2 := by
      rw [hc, norm_cpow_half, norm_mul]; simp only [RCLike.norm_ofNat]; linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h1
  rw [hg]
  refine DifferentiableAt.comp (g := Bw u) (f := g) σ0 ?_ hgd
  rw [hg0]; exact hd.differentiableAt (isOpen_ball.mem_nhds hcR)

lemma exists_bB_diff {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ ρ', rhoB < ρ' ∧ DifferentiableOn ℂ (bB u) (ball 0 ρ') := by
  obtain ⟨R1, hR1, hd⟩ := exists_Bw_diff hu
  have hR0 : R0 ^ 2 = 2 * rhoB := by rw [R0, Real.sq_sqrt (by norm_num [rhoB])]
  have hρ : rhoB < R1 ^ 2 / 2 := by nlinarith [R0_pos]
  refine ⟨R1 ^ 2 / 2, hρ, ?_⟩
  have hρ0 : (0 : ℝ) < rhoB := by norm_num [rhoB]
  have hpos : (0 : ℝ) < R1 ^ 2 / 2 := by linarith
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 hpos)).1 ⟨fun σ hσ ↦ ?_, ?_⟩
  · exact (differentiableAt_bB (R0_pos.trans hR1) hd hσ.2
      (mem_ball_zero_iff.1 hσ.1)).differentiableWithinAt
  · have h0 : (2 * (0 : ℂ)) ^ (1 / 2 : ℂ) = 0 := by
      rw [mul_zero, zero_cpow (by norm_num)]
    have hR1 : (0 : ℝ) < R1 := R0_pos.trans hR1
    have hB : ContinuousAt (Bw u) ((2 * (0 : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [h0]; exact (hd.differentiableAt (ball_mem_nhds 0 hR1)).continuousAt
    have hs : ContinuousAt (fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) 0 := by
      have := Complex.continuousAt_cpow_const_of_re_pos (z := 2 * (0 : ℂ)) (w := 1 / 2)
        (Or.inl (by simp)) (by norm_num)
      exact this.comp (f := fun σ : ℂ ↦ 2 * σ) (by fun_prop)
    exact ContinuousAt.comp (g := Bw u) (f := fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) hB hs

/-! ### The value `𝔟(0)` -/

lemma deriv_u_zero {u : ℂ → ℂ} (hu : Hyp240 u) :
    deriv u 0 = (((√(1 + goldenRatio / 2))⁻¹ : ℝ) : ℂ) := by
  obtain ⟨c, hc, hdc⟩ := hu.deriv0
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) RG := mem_ball_self (by unfold RG; positivity)
  have hu0 : u 0 = (Real.log goldenRatio : ℂ) * I := by rw [hu.zero, mul_comm]
  have hP := V189.lemmaP187_c (s := 0) (by simp)
  have him0 : 0 < (u 0).im := by
    rw [hu0]; simpa using Real.log_pos one_lt_goldenRatio
  have hz : V189.Phi1' (u 0) = 0 := by
    rw [hu0] at him0 ⊢
    exact (V189.hasDerivAt_Phi him0).unique hP.2.2.2.2.1
  have hdu : HasDerivAt u (deriv u 0) 0 :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
  have hdu2 : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 :=
    (((hu.diff.deriv isOpen_ball) 0 hb0).differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
  have hH : ∀ s ∈ ball (0 : ℂ) RG, V189.Phi1' (u s) * deriv u s = -s := by
    intro s hs
    have hims : 0 < (u s).im := by linarith [(hu.mapsTo s hs).2.1]
    have hds : HasDerivAt u (deriv u s) s :=
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
    have h1 : HasDerivAt (fun s ↦ Phi (u s)) (V189.Phi1' (u s) * deriv u s) s :=
      (V189.hasDerivAt_Phi hims).comp s hds
    have hev : (fun s ↦ Phi (u s)) =ᶠ[𝓝 s] fun s ↦ (A0 : ℂ) - s ^ 2 / 2 :=
      eventually_of_mem (isOpen_ball.mem_nhds hs) fun x hx ↦ hu.phi x hx
    have h2 : HasDerivAt (fun s : ℂ ↦ (A0 : ℂ) - s ^ 2 / 2) (-s) s := by
      have := ((hasDerivAt_pow 2 s).div_const 2).const_sub (A0 : ℂ)
      convert this using 1; push_cast; ring
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hev0 : (fun s ↦ V189.Phi1' (u s) * deriv u s) =ᶠ[𝓝 0] fun s ↦ -s :=
    eventually_of_mem (isOpen_ball.mem_nhds hb0) hH
  have hA : HasDerivAt (fun s ↦ V189.Phi1' (u s) * deriv u s) (-1) 0 :=
    (hasDerivAt_neg 0).congr_of_eventuallyEq hev0
  have h3 : HasDerivAt V189.Phi1' (-(1 + goldenRatio / 2)) (u 0) := by
    rw [hu0]; exact hP.2.2.2.2.2
  have hB : HasDerivAt (fun s ↦ V189.Phi1' (u s) * deriv u s)
      (-(1 + goldenRatio / 2) * deriv u 0 * deriv u 0 + V189.Phi1' (u 0) * deriv (deriv u) 0) 0 :=
    (h3.comp 0 hdu).mul hdu2
  have heq := hA.unique hB
  rw [hz, hdc, zero_mul, add_zero] at heq
  have hr : (1 + goldenRatio / 2) * c ^ 2 = 1 := by
    have h' : (((1 + goldenRatio / 2) * c ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [ofReal_mul, ofReal_pow, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat]
      linear_combination heq
    exact ofReal_injective h'
  have hc2 : c ^ 2 = (1 + goldenRatio / 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hr)
  rw [hdc]
  congr 1
  rw [← Real.sqrt_inv, ← hc2, Real.sqrt_sq hc.le]

lemma Aamp_u0 : Aamp (I * Real.log goldenRatio) = ((√goldenRatio : ℝ) : ℂ) := by
  have hφ := goldenRatio_pos
  have e1 : cexp (I * (I * Real.log goldenRatio) / 2) = (((√goldenRatio)⁻¹ : ℝ) : ℂ) := by
    rw [show I * (I * Real.log goldenRatio) / 2 = ((-(Real.log goldenRatio / 2) : ℝ) : ℂ) by
      rw [← mul_assoc, I_mul_I]; push_cast; ring, ← ofReal_exp]
    congr 1
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hφ]; ring_nf
  have e2 : 1 - cexp (I * (I * Real.log goldenRatio)) = ((goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, I_mul_I, neg_one_mul, ← ofReal_neg, ← ofReal_exp, Real.exp_neg,
      Real.exp_log hφ, ← ofReal_one, ← ofReal_sub]
    congr 1
    have h1 := goldenRatio_sq
    have hinv : goldenRatio⁻¹ = goldenRatio - 1 :=
      inv_eq_of_mul_eq_one_right (by linear_combination h1)
    rw [hinv]
    linear_combination -1 * h1
  rw [Aamp, e1, e2, show (-1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity), ← ofReal_mul]
  congr 1
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity), inv_inv]
  have hs : 0 < √goldenRatio := Real.sqrt_pos.2 hφ
  have h := Real.mul_self_sqrt hφ.le
  calc (√goldenRatio)⁻¹ * goldenRatio = (√goldenRatio)⁻¹ * (√goldenRatio * √goldenRatio) := by
        rw [h]
    _ = √goldenRatio := by field_simp

lemma bB_zero {u : ℂ → ℂ} (hu : Hyp240 u) :
    bB u 0 = ((√2 * √goldenRatio * (√(1 + goldenRatio / 2))⁻¹ : ℝ) : ℂ) := by
  have h0 : (2 * (0 : ℂ)) ^ (1 / 2 : ℂ) = 0 := by rw [mul_zero, zero_cpow (by norm_num)]
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [bB, h0, Bw_eq]
  simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero]
  rw [aS, hu.zero, Aamp_u0, deriv_u_zero hu]
  have h22 : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [ofReal_mul, ofReal_mul]
  generalize ((√goldenRatio : ℝ) : ℂ) = a
  generalize (((√(1 + goldenRatio / 2))⁻¹ : ℝ) : ℂ) = b
  rw [div_eq_iff h2]
  linear_combination (-(a * b)) * h22

lemma bB_zero_gamma :
    √2 * √goldenRatio * (√(1 + goldenRatio / 2))⁻¹ * Real.Gamma (1 / 2) / √(2 * π) =
      √(2 / √5) := by
  have hφ := goldenRatio_pos
  rw [Real.Gamma_one_half_eq, Real.sqrt_mul (by norm_num)]
  have h1 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 0 < √2 := by positivity
  have h3 : √goldenRatio * (√(1 + goldenRatio / 2))⁻¹ = √(2 / √5) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul hφ.le]
    congr 1
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5p : 0 < √5 := by positivity
    rw [goldenRatio]
    field_simp
    nlinarith
  rw [← h3]
  field_simp


/-- **Lemma P242 (a)** of v210, from the hypothesis `Hyp240`.

[formalises: v210 Lemma P242 (a)]

Scope: `𝔟 = bB u` is analytic at every point of the closed disc `|σ| ≤ ρ = 0.26` (it is
holomorphic on a larger disc), bounded there, `𝔟(0) = √2·φ^{1/2}(1 + φ/2)^{−1/2}`, and
`𝔟(0)Γ(½)/(2π)^{1/2} = (2/√5)^{1/2}`. `𝔟` is written in the variable `ϑ = y²`:
`𝔟(σ) = ã(σ) + 2σ∫₀¹ ẽ(y²σ, (1 − y²)σ) dy`, `𝗌 = (2σ)^{1/2}` (principal branch; `𝔟` does not depend
on it, `Bw_neg`), which is the `𝔟` of the lemma. Lemmas P240 (b), (c) enter as the hypothesis
`Hyp240` on `u`: `u` analytic on `|𝗌| < (2ρ_G)^{1/2}` with values in `G`, `Φ(u(𝗌)) = A₀ − 𝗌²/2`,
`u(0) = u₀`, `u′(0) > 0`, `u(−𝗌₁) = −\overline{u(𝗌₁)}` and the inequality of (c); these are
certified computations and are not formalised. -/
theorem lemmaP242_a {u : ℂ → ℂ} (hu : Hyp240 u) :
    AnalyticOnNhd ℂ (bB u) (closedBall 0 rhoB) ∧
    (∃ K, ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ K) ∧
    bB u 0 = ((√2 * √goldenRatio * (√(1 + goldenRatio / 2))⁻¹ : ℝ) : ℂ) ∧
    bB u 0 * Real.Gamma (1 / 2) / √(2 * π) = ((√(2 / √5) : ℝ) : ℂ) := by
  obtain ⟨ρ', hρ', hd⟩ := exists_bB_diff hu
  have hsub : closedBall (0 : ℂ) rhoB ⊆ ball 0 ρ' := closedBall_subset_ball hρ'
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) rhoB).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  refine ⟨(hd.analyticOnNhd isOpen_ball).mono hsub, ⟨K, hK⟩, bB_zero hu, ?_⟩
  rw [bB_zero hu, ← bB_zero_gamma, ← ofReal_mul, ← ofReal_div]

end MockTheta.V210
