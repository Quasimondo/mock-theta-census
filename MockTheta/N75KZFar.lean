module

public import MockTheta.N75KZKer
public import MockTheta.N75C1P257
import Mathlib.Tactic

/-!
# v219 Lemma P273: the integrand of `G_{±z}` on the line, the bound (★₄)

`n75_k_Hz θ τ′ v = 𝔦_c(ũ)` at `τ = τ′/4`, `ũ = (v + i·Re τ′/2)/2` (so `û = 2ũ + π/2` runs over
the line `Im û = t′/2`, `v = Re û − π/2`).

`n75_k_far_pt`: for `τ′ = t′(1 + iσ)`, `0 < t′ ≤ 1/2`, `0 ≤ σ ≤ √15` and `0 ≤ c ≤ (v + π/6)²`:
`|𝔦_c(ũ)| ≤ C·t′^{−1}e^{Re(A₁/τ′) − (11/32)cϰ′}e^{−v²/1024}` (the bound (★₄) of v215: Lemma P257 (b)
of v215, `|R⁽⁴⁾| ≤ 80/3` for `|w| ≤ e^{−t/2}`, the bound for `Li₂(e^{−a}z) − Li₂(z)`, and
`Φ⁽⁴⁾(x) = ¼Φ_i(2x)` with the bound of Lemma P245 (e) of v211 for `Φ_i` on the real line).
`n75_k_Hz_cont`: `v ↦ 𝔦_c(ũ)` is continuous.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N75

open V211 (A1)

/-- The integrand on the line `Im û = Re τ′/2`, in the variable `v = Re û − π/2`. -/
def n75_k_Hz (θ : ℝ) (τ' : ℂ) (v : ℝ) : ℂ :=
  n75_k_ig θ (τ' / 4) (((v : ℂ) + ((τ'.re / 2 : ℝ) : ℂ) * I) / 2)

/-- The constant of (★₄). -/
def n75_k_CF0 : ℝ := 8 * Real.exp (V211.K0 + 3 / 4 + 80 / 3 + 1 / (8 * V211.kap0))

lemma n75_k_CF0_nonneg : 0 ≤ n75_k_CF0 := by unfold n75_k_CF0; positivity

lemma n75_k_re_tau (t σ : ℝ) : ((t : ℂ) * (1 + σ * I)).re = t := by simp

lemma n75_k_w_eq (θ : ℝ) (τ' : ℂ) (v : ℝ) :
    n75_k_cz θ * cexp (I * (((v : ℂ) + ((τ'.re / 2 : ℝ) : ℂ) * I) / 2)) =
      cexp (I * ((((v : ℂ) + ((τ'.re / 2 : ℝ) : ℂ) * I) + π / 2) / 2 + θ)) := by
  rw [n75_k_cz_mul]; congr 2; ring

lemma n75_k_Hz_cont (θ : ℝ) {τ' : ℂ} (hτ : 0 < τ'.re) : Continuous (n75_k_Hz θ τ') := by
  set L : ℝ := τ'.re / 2
  have hτ4 : 0 < (τ' / 4).re := by simp; linarith
  set ν : ℝ → ℂ := fun v ↦ (((v : ℂ) + (L : ℂ) * I) + π / 2) / 2 + θ
  have hνi : ∀ v, 0 < (ν v).im := fun v ↦ by simp [ν, L]; linarith
  have e : n75_k_Hz θ τ' = fun v : ℝ ↦ cexp (I * (((v : ℂ) + (L : ℂ) * I) / 2) / 2) *
      cexp (-(((v : ℂ) + (L : ℂ) * I) / 2) ^ 2 / (2 * (τ' / 4))) *
      cexp (N48.n48_fL4 (cexp (I * ν v)) (τ' / 4)) := by
    funext v
    rw [n75_k_Hz, n75_k_ig, n75_k_w_eq]
    obtain ⟨hP, -⟩ := N48.n48_fP272_b.2.2.2.2.2 (ν v) (τ' / 4) (hνi v) hτ4
    simp_rw [neg_one_mul]
    rw [hP.tprod_eq, ← Complex.exp_neg, neg_neg]
  rw [e]
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  have hz : cexp (I * ν v) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, V210.norm_cexp_I_mul]
    exact Real.exp_lt_one_iff.2 (by linarith [hνi v])
  have hz' : -cexp (I * ν v) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hz
  have h2τ : 0 < (2 * (τ' / 4)).re := by simp; linarith
  have d1 := (V210.differentiableOn_logPoch h2τ).differentiableAt (isOpen_ball.mem_nhds hz)
  have d2 := (V210.differentiableOn_logPoch hτ4).differentiableAt (isOpen_ball.mem_nhds hz')
  have d3 := (V210.differentiableOn_logPoch h2τ).differentiableAt (isOpen_ball.mem_nhds hz')
  have hL : ContinuousAt (fun z ↦ N48.n48_fL4 z (τ' / 4)) (cexp (I * ν v)) := by
    have c2 : ContinuousAt (fun z ↦ V210.logPoch (-z) (τ' / 4)) (cexp (I * ν v)) :=
      d2.continuousAt.comp (f := fun z : ℂ ↦ -z) continuous_neg.continuousAt
    have c3 : ContinuousAt (fun z ↦ V210.logPoch (-z) (2 * (τ' / 4))) (cexp (I * ν v)) :=
      d3.continuousAt.comp (f := fun z : ℂ ↦ -z) continuous_neg.continuousAt
    exact (d1.continuousAt.add c2).sub c3
  have hc : ContinuousAt (fun v : ℝ ↦ N48.n48_fL4 (cexp (I * ν v)) (τ' / 4)) v :=
    hL.comp (f := fun v : ℝ ↦ cexp (I * ν v)) (by fun_prop)
  exact ((by fun_prop : ContinuousAt (fun v : ℝ ↦ cexp (I * (((v : ℂ) + (L : ℂ) * I) / 2) / 2) *
    cexp (-(((v : ℂ) + (L : ℂ) * I) / 2) ^ 2 / (2 * (τ' / 4)))) v)).mul hc.cexp

/-- **The bound (★₄)** for the integrand of `G_{±z}` on the line. -/
theorem n75_k_far_pt {θ : ℝ} (hθ : θ = 0 ∨ θ = π) {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ √15) (v : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (v + π / 6) ^ 2) :
    ‖n75_k_Hz θ ((t : ℂ) * (1 + σ * I)) v‖ ≤ n75_k_CF0 / t *
      Real.exp ((A1 / ((t : ℂ) * (1 + σ * I))).re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2)))) *
      Real.exp (-(V211.kap0 / 2) * v ^ 2) := by
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := pow_le_pow_left₀ hσ0 hσ 2; rwa [Real.sq_sqrt (by norm_num)] at this
  set τ' : ℂ := (t : ℂ) * (1 + σ * I) with hτ'
  set L : ℝ := t / 4 with hL
  have hL0 : 0 < L := by positivity
  set τ : ℂ := (L : ℂ) * (1 + σ * I) with hτdef
  have hττ : τ' / 4 = τ := by simp only [τ', τ, L]; push_cast; ring
  have hre : τ.re = L := by simp [τ]
  have him : τ.im = L * σ := by simp [τ]
  have hSec : τ ∈ V189.Sec := ⟨by rw [hre]; exact hL0, by
    rw [him, hre, abs_mul, abs_of_pos hL0, abs_of_nonneg hσ0]
    nlinarith [hσ, hL0]⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hSec.1; rw [h, Complex.zero_re] at this; linarith
  have hnτ : L ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  set ũ : ℂ := ((v : ℂ) + ((t / 2 : ℝ) : ℂ) * I) / 2 with hũ
  have hũL : ũ = ((v / 2 : ℝ) : ℂ) + (L : ℂ) * I := by
    simp only [ũ, L]; push_cast; ring
  set w : ℂ := cexp (I * ((((v : ℂ) + ((t / 2 : ℝ) : ℂ) * I) + π / 2) / 2 + θ)) with hw
  set u₂ : ℂ := I * cexp (I * v) with hu₂
  have hu₂n : ‖u₂‖ = 1 := by
    rw [hu₂, norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hwn : ‖w‖ = Real.exp (-L) := by
    rw [hw, V210.norm_cexp_I_mul]; congr 1; simp [L]; ring
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hw2 : w ^ 2 = ((Real.exp (-(2 * L)) : ℝ) : ℂ) * u₂ := by
    rw [hw, ← Complex.exp_nat_mul, hu₂, Complex.ofReal_exp]
    have e : ((2 : ℕ) : ℂ) * (I * ((((v : ℂ) + ((t / 2 : ℝ) : ℂ) * I) + π / 2) / 2 + θ)) =
        ((-(2 * L) : ℝ) : ℂ) + (I * (π / 2) + I * v) + I * (2 * θ) := by
      simp only [L]; push_cast; ring_nf; rw [I_sq]; ring
    rw [e, Complex.exp_add, n75_k_cexp_two_theta hθ, mul_one, Complex.exp_add,
      Complex.exp_add, V211.cexp_I_pi_div_two]
  have hne1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw1; exact lt_irrefl _ hw1
  have hnem : w ≠ -1 := fun h ↦ by rw [h, norm_neg, norm_one] at hw1; exact lt_irrefl _ hw1
  obtain ⟨hP, hR, -⟩ := MockTheta.N75.n75_c1_P257_b hSec
  have hprod : (∏' k : ℕ, (1 - n75_k_cz θ * cexp (I * ũ) * (-1 * cexp (-2 * τ)) ^ k))⁻¹ =
      cexp (V210.Li2 (w ^ 2) / (8 * τ) - Complex.log (1 - w) / 2 + n75_c1_R4 w τ) := by
    have hcz : n75_k_cz θ * cexp (I * ũ) = w := by
      rw [hũ, n75_k_cz_mul]; congr 2; ring
    rw [hcz]
    simp_rw [neg_one_mul]
    rw [(hP w hw1.le hne1 hnem).tprod_eq, ← Complex.exp_neg, neg_neg]
  have hRb : ‖n75_c1_R4 w τ‖ ≤ 80 / 3 := hR w (by
    rw [hwn, hre]; exact Real.exp_le_exp.2 (by linarith))
  have hHz : n75_k_Hz θ τ' v = n75_k_ig θ τ ũ := by
    rw [n75_k_Hz, hττ, n75_k_re_tau]
  rw [hHz, n75_k_ig, hprod, ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  -- the splitting
  set x : ℝ := v / 2
  set Φv : ℂ := -(x : ℂ) ^ 2 / 2 + V210.Li2 u₂ / 8
  set D : ℂ := (-ũ ^ 2 + (x : ℂ) ^ 2) / 2 + (V210.Li2 (w ^ 2) - V210.Li2 u₂) / 8
  have hsplit : I * ũ / 2 + -ũ ^ 2 / (2 * τ) +
      (V210.Li2 (w ^ 2) / (8 * τ) - Complex.log (1 - w) / 2 + n75_c1_R4 w τ) =
      I * ũ / 2 + Φv / τ + D / τ - Complex.log (1 - w) / 2 + n75_c1_R4 w τ := by
    simp only [Φv, D]; field_simp; ring
  rw [hsplit]
  simp only [add_re, sub_re]
  -- the pieces
  have e1 : (I * ũ / 2).re = -L / 2 := by rw [hũL]; simp
  have hΦ : Φv / τ = V189.PhiI v / τ' := by
    have e : V189.PhiI v = 4 * Φv := by
      simp only [V189.PhiI, Φv, x, u₂]; push_cast; ring
    rw [e, ← hττ]; field_simp
  have e2 := V211.hPhi_bound v ht ht2 hσ0 hσ2 hc0 hc
  rw [← hΦ] at e2
  have e3 : (D / τ).re ≤ |v| / 2 + L / 2 + (3 + Real.log (1 / (2 * L))) / 4 := by
    have hD : ‖D‖ ≤ |x| * L + L ^ 2 / 2 + 2 * L * (3 + Real.log (1 / (2 * L))) / 8 := by
      have hq : -ũ ^ 2 + (x : ℂ) ^ 2 = -(2 * x * L * I) + (L : ℂ) ^ 2 := by
        rw [hũL]; ring_nf; rw [I_sq]; ring
      have hq' : ‖-(2 * (x : ℂ) * L * I) + (L : ℂ) ^ 2‖ ≤ 2 * |x| * L + L ^ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_of_pos hL0]
      have hli := V189.norm_Li2_sub_le (a := 2 * L) (by positivity) (by linarith) hu₂n
      rw [← hw2] at hli
      simp only [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, hq]
      linarith
    have hx : |x| = |v| / 2 := by simp only [x]; rw [abs_div, abs_two]
    calc (D / τ).re ≤ ‖D / τ‖ := Complex.re_le_norm _
      _ = ‖D‖ / ‖τ‖ := norm_div _ _
      _ ≤ ‖D‖ / L := div_le_div_of_nonneg_left (norm_nonneg _) hL0 hnτ
      _ ≤ (|x| * L + L ^ 2 / 2 + 2 * L * (3 + Real.log (1 / (2 * L))) / 8) / L := by gcongr
      _ = |v| / 2 + L / 2 + (3 + Real.log (1 / (2 * L))) / 4 := by
          rw [hx]; field_simp; ring
  have e4 : (-(Complex.log (1 - w) / 2)).re ≤ Real.log (2 / L) / 2 := by
    have h1w : L / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, hwn] at this
      linarith [V189.one_sub_exp_neg_ge hL0.le (by linarith : L ≤ 1)]
    have : (-(Complex.log (1 - w) / 2)).re = -Real.log ‖1 - w‖ / 2 := by
      simp [Complex.log_re]; ring
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (L / 2) = -Real.log (2 / L) := by
      rw [← Real.log_inv]; congr 1; field_simp
    linarith
  have e5 : (n75_c1_R4 w τ).re ≤ 80 / 3 := (Complex.re_le_norm _).trans hRb
  -- assembling
  have hlog : Real.log (1 / (2 * L)) ≤ Real.log (2 / L) :=
    Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith)
  have hlog0 : 0 ≤ Real.log (2 / L) := Real.log_nonneg (by rw [le_div_iff₀ hL0]; linarith)
  have hκ : 0 < V211.kap0 := by norm_num [V211.kap0]
  have hv : |v| / 2 - V211.kap0 * v ^ 2 ≤ -(V211.kap0 / 2) * v ^ 2 + 1 / (8 * V211.kap0) := by
    have : 0 ≤ (V211.kap0 / 2) * (|v| - 1 / (2 * V211.kap0)) ^ 2 := by positivity
    have e : (V211.kap0 / 2) * (|v| - 1 / (2 * V211.kap0)) ^ 2 =
        V211.kap0 / 2 * v ^ 2 - |v| / 2 + 1 / (8 * V211.kap0) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have hLt : 2 / L = 8 / t := by simp only [L]; field_simp; ring
  set E := (A1 / τ').re - 11 / 32 * c * (1 / (t * (1 + σ ^ 2)))
  have htot : -L / 2 + (Φv / τ).re + (D / τ).re + (-(Complex.log (1 - w) / 2)).re +
      (n75_c1_R4 w τ).re ≤ Real.log (8 / t) + ((V211.K0 + 3 / 4 + 80 / 3 +
        1 / (8 * V211.kap0)) + (E + -(V211.kap0 / 2) * v ^ 2)) := by
    rw [← hLt]; linarith
  rw [show (-(Complex.log (1 - w) / 2)).re = -(Complex.log (1 - w) / 2).re by simp] at htot
  rw [e1]
  calc Real.exp _ ≤ Real.exp (Real.log (8 / t) + ((V211.K0 + 3 / 4 + 80 / 3 +
        1 / (8 * V211.kap0)) + (E + -(V211.kap0 / 2) * v ^ 2))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity), n75_k_CF0]
        simp only [Real.exp_add, E]; ring

end MockTheta.N75
