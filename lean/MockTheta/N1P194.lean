module

public import MockTheta.Z7P194
public import QSeries.Analytic.HankelPath
import Mathlib.Tactic

/-!
# v190 Lemma P194 (a) for general contours

`(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)` for every contour `H` from `−∞` to `−∞` once around `0`
in the positive sense on which the integral converges absolutely (`n1_IsHankelGen`): a path
`γ : ℝ → ℂ` in the slit plane `ℂ ∖ (−∞, 0]`, continuous, with derivative `γ'` off a countable set
(so every piecewise `C¹` path), `Re γ(s) → −∞` as `s → ±∞`, below the cut at `−∞` and above it at
`+∞`, with `∫ |e^{A/γ+nγ}γ^j γ'| < ∞`.

The proof, with `F(z) = Φ(log z)` for a primitive `Φ` of `w ↦ g(e^w)e^w` (`g = e^{A/τ+nτ}τ^j`):

* along the path, `∫_a^b g(γ)γ' = F(γ(b)) − F(γ(a))`, so `F(γ(s))` has limits `L^±` at `±∞` and
  the integral is `L⁺ − L⁻`;
* `F(−X ± i) → U_±` as `X → ∞`, and `U₊ − U₋ = 2πi𝔅_j(A, n)` by the ray contour of
  `lemmaP194_a` (`a = b = 1`, joined by the segment from `1 − i` to `1 + i`);
* for `Re z ≤ −1` on the same side of the cut as `±i`: `|F(z) − U_±| ≤ K|z|^j e^{n Re z}
  ≤ K′|g(z)|` (integrate along the horizontal ray from `−∞` to `z`, and close with a vertical
  segment far to the left, which tends to `0`);
* since the path has infinite length and `g(γ)γ'` is integrable, `|g(γ(s))|` is small for
  arbitrarily large `s` (`QSeries.Analytic.false_of_le_norm_of_integrable`); so `L^± = U_±`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric QSeries.Analytic
open scoped Interval Nat

noncomputable section

namespace MockTheta.N1

open MockTheta.V210 MockTheta.Z7

/-- A contour from `−∞` to `−∞` once around `0` in the positive sense, in the slit plane: `γ`
continuous, with derivative `γ'` off a countable set, `γ(ℝ) ⊆ ℂ ∖ (−∞, 0]`, `Re γ(s) → −∞` as
`s → ±∞`, `Im γ(s) < 0` for `s` near `−∞` and `Im γ(s) > 0` for `s` near `+∞`. -/
def n1_IsHankelGen (γ γ' : ℝ → ℂ) : Prop :=
  Continuous γ ∧ (∃ C : Set ℝ, C.Countable ∧ ∀ s ∉ C, HasDerivAt γ (γ' s) s) ∧
    (∀ s, γ s ∈ slitPlane) ∧ Tendsto (fun s ↦ (γ s).re) atTop atBot ∧
    Tendsto (fun s ↦ (γ s).re) atBot atBot ∧ (∀ᶠ s in atTop, 0 < (γ s).im) ∧
    (∀ᶠ s in atBot, (γ s).im < 0)

/-! ### Bounds for the integrand -/

/-- `|e^{A/z+nz}z^j| ≥ e^{−|A|}|z|^j e^{n Re z}` for `|z| ≥ 1`. -/
lemma n1_norm_bI_ge (A : ℂ) (n : ℝ) (j : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    Real.exp (-‖A‖) * (‖z‖ ^ j * Real.exp (n * z.re)) ≤ ‖bI A n j z‖ := by
  rw [bI, norm_mul, Complex.norm_exp, norm_pow, add_re, re_ofReal_mul, Real.exp_add]
  have h1 : -‖A‖ ≤ (A / z).re := by
    have := (abs_le.1 (Complex.abs_re_le_norm (A / z))).1
    have h2 : ‖A / z‖ ≤ ‖A‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) hz
    linarith
  have h3 := Real.exp_le_exp.2 h1
  have h4 : 0 ≤ ‖z‖ ^ j * Real.exp (n * z.re) := by positivity
  calc Real.exp (-‖A‖) * (‖z‖ ^ j * Real.exp (n * z.re))
      ≤ Real.exp (A / z).re * (‖z‖ ^ j * Real.exp (n * z.re)) := by gcongr
    _ = _ := by ring

/-- On the horizontal line through `z` (`Re z ≤ −1`), left of `z`:
`|g(t + i Im z)| ≤ e^{|A|} j! (2/n)^j e^{n/2} |z|^j e^{n Re z/2} e^{nt/2}`. -/
lemma n1_norm_bI_line (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {z : ℂ} (hzre : z.re ≤ -1) {t : ℝ}
    (ht : t ≤ z.re) :
    ‖bI A n j (t + z.im * I)‖ ≤ Real.exp ‖A‖ * (j ! * (2 / n) ^ j) * Real.exp (n / 2) *
      ‖z‖ ^ j * Real.exp (n * z.re / 2) * Real.exp (n * t / 2) := by
  set τ : ℂ := t + z.im * I
  have hτre : τ.re = t := by simp [τ]
  have hτ1 : 1 ≤ ‖τ‖ := by
    have := Complex.abs_re_le_norm τ
    rw [hτre, abs_of_neg (by linarith)] at this; linarith
  have hz1 : 1 ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z
    rw [abs_of_neg (by linarith)] at this; linarith
  set u := z.re - t
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hτz : ‖τ‖ ≤ ‖z‖ * (1 + u) := by
    have e : τ = z - (u : ℂ) := by
      apply Complex.ext <;> simp [τ, u]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    nlinarith
  have hpow : ‖τ‖ ^ j ≤ ‖z‖ ^ j * (j ! * (2 / n) ^ j * Real.exp (n * (1 + u) / 2)) := by
    calc ‖τ‖ ^ j ≤ (‖z‖ * (1 + u)) ^ j := by gcongr
      _ = ‖z‖ ^ j * (1 + u) ^ j := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact z7_pow_le_exp hn j (by linarith)
  have hre : (A / τ + n * τ).re ≤ ‖A‖ + n * t := by
    rw [add_re, re_ofReal_mul, hτre]
    have h1 := Complex.re_le_norm (A / τ)
    have h2 : ‖A / τ‖ ≤ ‖A‖ := by rw [norm_div]; exact div_le_self (norm_nonneg _) hτ1
    linarith
  rw [bI, norm_mul, Complex.norm_exp, norm_pow]
  calc Real.exp (A / τ + n * τ).re * ‖τ‖ ^ j
      ≤ Real.exp (‖A‖ + n * t) * (‖z‖ ^ j * (j ! * (2 / n) ^ j * Real.exp (n * (1 + u) / 2))) := by
        gcongr
    _ = _ := by
        have key : Real.exp (‖A‖ + n * t) * Real.exp (n * (1 + u) / 2) = Real.exp ‖A‖ *
            Real.exp (n / 2) * Real.exp (n * z.re / 2) * Real.exp (n * t / 2) := by
          simp only [← Real.exp_add, u]; congr 1; ring
        calc Real.exp (‖A‖ + n * t) * (‖z‖ ^ j * (j ! * (2 / n) ^ j *
              Real.exp (n * (1 + u) / 2)))
            = (Real.exp (‖A‖ + n * t) * Real.exp (n * (1 + u) / 2)) *
              (‖z‖ ^ j * (j ! * (2 / n) ^ j)) := by ring
          _ = _ := by rw [key]; ring

/-- The constant `K = e^{|A|} j! (2/n)^j e^{n/2}·(2/n)`. -/
def n1_K (A : ℂ) (n : ℝ) (j : ℕ) : ℝ :=
  Real.exp ‖A‖ * (j ! * (2 / n) ^ j) * Real.exp (n / 2) * (2 / n)

lemma n1_K_pos (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) : 0 < n1_K A n j := by
  unfold n1_K; positivity

/-! ### The primitive along horizontal and vertical segments -/

section Prim

variable (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {Φ : ℂ → ℂ}
  (hΦ : ∀ w, HasDerivAt Φ (bI A n j (cexp w) * cexp w) w)
include hn hΦ

/-- `|F(z) − F(−X + i Im z)| ≤ K|z|^j e^{n Re z}` for `Re z ≤ −1`, `Im z ≠ 0`, `−X ≤ Re z`. -/
lemma n1_F_sub_le {z : ℂ} (hzre : z.re ≤ -1) (hzim : z.im ≠ 0) {X : ℝ} (hX : -X ≤ z.re) :
    ‖Φ (Complex.log z) - Φ (Complex.log (-X + z.im * I))‖ ≤
      n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) := by
  have hslit : ∀ t : ℝ, (t : ℂ) + z.im * I ∈ slitPlane := fun t ↦
    mem_slitPlane_iff.2 (Or.inr (by simpa using hzim))
  have hcont : Continuous fun t : ℝ ↦ bI A n j (t + z.im * I) :=
    continuous_iff_continuousAt.2 fun t ↦ (z7_continuousAt_bI A n j
      (slitPlane_ne_zero (hslit t))).comp (f := fun t : ℝ ↦ (t : ℂ) + z.im * I) (by fun_prop)
  have hd : ∀ t ∈ [[-X, z.re]], HasDerivAt (fun t : ℝ ↦ (t : ℂ) + z.im * I) 1 t := fun t _ ↦ by
    simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal.add_const (z.im * I)
  have h := integral_slit_eq_logPrim_sub hΦ hd (fun t _ ↦ hslit t)
    ((hcont.mul continuous_const).intervalIntegrable _ _)
  simp only [mul_one, Complex.re_add_im] at h
  rw [show (((-X : ℝ) : ℂ) + z.im * I) = -X + z.im * I by push_cast; ring] at h
  rw [← h]
  set B := Real.exp ‖A‖ * (j ! * (2 / n) ^ j) * Real.exp (n / 2) * ‖z‖ ^ j *
    Real.exp (n * z.re / 2)
  have hB : 0 ≤ B := by positivity
  have hle := intervalIntegral.norm_integral_le_of_norm_le hX
    (ae_of_all _ fun t ht ↦ n1_norm_bI_line A hn j hzre ht.2)
    ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable
      (μ := volume) (-X) z.re)
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hX]
  have hI : ∫ t in Ioc (-X) z.re, Real.exp (n * t / 2) ≤ Real.exp (n / 2 * z.re) / (n / 2) := by
    rw [← integral_exp_mul_Iic (half_pos hn) z.re]
    have e : (fun t : ℝ ↦ Real.exp (n * t / 2)) = fun t ↦ Real.exp (n / 2 * t) := by
      funext t; ring_nf
    rw [e]
    exact setIntegral_mono_set (integrableOn_exp_mul_Iic (half_pos hn) z.re)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun t ht ↦ Ioc_subset_Iic_self ht)
  calc B * ∫ t in Ioc (-X) z.re, Real.exp (n * t / 2)
      ≤ B * (Real.exp (n / 2 * z.re) / (n / 2)) := by gcongr
    _ = n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) := by
        have e1 : Real.exp (n * z.re) = Real.exp (n * z.re / 2) * Real.exp (n / 2 * z.re) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1]; simp only [B, n1_K]; field_simp

/-- The value `U_c = F(1 + ic) − ∫_{−∞}^1 g(x + ic) dx = lim_{X→∞} F(−X + ic)`. -/
def n1_U (A : ℂ) (n : ℝ) (j : ℕ) (Φ : ℂ → ℂ) (c : ℝ) : ℂ :=
  Φ (Complex.log (1 + c * I)) - ∫ x in Iic (1 : ℝ), bI A n j (x + c * I)

lemma n1_tendsto_U {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun X : ℝ ↦ Φ (Complex.log (-X + c * I))) atTop (𝓝 (n1_U A n j Φ c)) := by
  have hslit : ∀ t : ℝ, (t : ℂ) + c * I ∈ slitPlane := fun t ↦
    mem_slitPlane_iff.2 (Or.inr (by simpa using hc))
  have hcont : Continuous fun t : ℝ ↦ bI A n j (t + c * I) :=
    continuous_iff_continuousAt.2 fun t ↦ (z7_continuousAt_bI A n j
      (slitPlane_ne_zero (hslit t))).comp (f := fun t : ℝ ↦ (t : ℂ) + c * I) (by fun_prop)
  have hlim := intervalIntegral_tendsto_integral_Iic 1 (z7_integrableOn_ray A hn j hc 1)
    tendsto_neg_atTop_atBot
  refine (tendsto_const_nhds.sub hlim).congr fun X ↦ ?_
  have hd : ∀ t ∈ [[-X, 1]], HasDerivAt (fun t : ℝ ↦ (t : ℂ) + c * I) 1 t := fun t _ ↦ by
    simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal.add_const (c * I)
  have h := integral_slit_eq_logPrim_sub hΦ hd (fun t _ ↦ hslit t)
    ((hcont.mul continuous_const).intervalIntegrable _ _)
  simp only [mul_one] at h
  rw [h]; push_cast; ring

/-- `F(−X + iy) − F(−X + ic) → 0` for `y`, `c` on the same side of `0`. -/
lemma n1_tendsto_vert {y c : ℝ} (hyc : 0 < y * c) :
    Tendsto (fun X : ℝ ↦ Φ (Complex.log (-X + y * I)) - Φ (Complex.log (-X + c * I))) atTop
      (𝓝 0) := by
  have hne : ∀ t ∈ [[c, y]], t ≠ 0 := fun t ht ↦ by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hyc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro h; have h3 := ht.1; rw [h] at h3; exact absurd h3 (not_le.2 (lt_min h2 h1))
    · intro h; have h3 := ht.2; rw [h] at h3; exact absurd h3 (not_le.2 (max_lt h2 h1))
  have h0 := (z7_tendsto_segment A hn j (-c) y).const_mul I
  rw [mul_zero] at h0
  refine h0.congr fun X ↦ ?_
  have hslit : ∀ t ∈ [[c, y]], -(X : ℂ) + t * I ∈ slitPlane := fun t ht ↦
    mem_slitPlane_iff.2 (Or.inr (by simpa using hne t ht))
  have hd : ∀ t ∈ [[c, y]], HasDerivAt (fun t : ℝ ↦ -(X : ℂ) + t * I) I t := fun t _ ↦ by
    simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (-(X : ℂ))
  have hcont : ContinuousOn (fun t : ℝ ↦ bI A n j (-(X : ℂ) + t * I) * I) [[c, y]] :=
    fun t ht ↦ ((z7_continuousAt_bI A n j (slitPlane_ne_zero (hslit t ht))).comp
      (f := fun t : ℝ ↦ -(X : ℂ) + t * I) (by fun_prop)).continuousWithinAt.mul
        continuousWithinAt_const
  have h := integral_slit_eq_logPrim_sub hΦ hd hslit hcont.intervalIntegrable
  rw [← h, intervalIntegral.integral_mul_const, neg_neg, mul_comm]

/-- `|F(z) − U_c| ≤ K|z|^j e^{n Re z}` for `Re z ≤ −1` and `Im z` of the sign of `c`. -/
lemma n1_F_U_le {c : ℝ} (hc : c ≠ 0) {z : ℂ} (hzre : z.re ≤ -1) (hzc : 0 < z.im * c) :
    ‖Φ (Complex.log z) - n1_U A n j Φ c‖ ≤ n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) := by
  have hzim : z.im ≠ 0 := by rintro h; rw [h, zero_mul] at hzc; exact lt_irrefl _ hzc
  set e : ℝ → ℂ := fun X ↦ (Φ (Complex.log (-X + z.im * I)) - Φ (Complex.log (-X + c * I))) +
    (Φ (Complex.log (-X + c * I)) - n1_U A n j Φ c)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (n1_tendsto_vert A hn j hΦ hzc).add
      ((n1_tendsto_U A hn j hΦ hc).sub_const (n1_U A n j Φ c))
    rw [sub_self, add_zero] at h
    exact h
  have hlim : Tendsto (fun X ↦ n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) + ‖e X‖) atTop
      (𝓝 (n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re))) := by
    simpa using tendsto_const_nhds.add he.norm
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (-z.re)] with X hX
  have h1 := n1_F_sub_le A hn j hΦ hzre hzim (X := X) (by linarith)
  calc ‖Φ (Complex.log z) - n1_U A n j Φ c‖
      = ‖(Φ (Complex.log z) - Φ (Complex.log (-X + z.im * I))) + e X‖ := by
        simp only [e]; ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr)

/-- The end of a path: if `F(γ(s)) → L` and `γ` goes to `−∞` on the side of `c`, then
`L = U_c`. -/
lemma n1_end_eq {γ γ' : ℝ → ℂ} (hγ : Continuous γ) {C : Set ℝ} (hC : C.Countable)
    (hd : ∀ s ∉ C, HasDerivAt γ (γ' s) s) (hre : Tendsto (fun s ↦ (γ s).re) atTop atBot)
    {c : ℝ} (hc : c ≠ 0) (him : ∀ᶠ s in atTop, 0 < (γ s).im * c)
    (hi : Integrable (fun s ↦ bI A n j (γ s) * γ' s)) {L : ℂ}
    (hL : Tendsto (fun s ↦ Φ (Complex.log (γ s))) atTop (𝓝 L)) : L = n1_U A n j Φ c := by
  by_contra hne
  set ε := ‖L - n1_U A n j Φ c‖
  have hε : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hK := n1_K_pos A hn j
  set δ := ε / 2 / (n1_K A n j * Real.exp ‖A‖)
  have hδ : 0 < δ := by positivity
  have hinf : Tendsto (fun s ↦ ‖γ s‖) atTop atTop := by
    refine tendsto_atTop_mono (fun s ↦ ?_) (tendsto_neg_atBot_atTop.comp hre)
    have := (abs_le.1 (Complex.abs_re_le_norm (γ s))).1
    simp only [Function.comp]; linarith
  have hev : ∀ᶠ s in atTop, δ ≤ ‖bI A n j (γ s)‖ := by
    filter_upwards [(hL.eventually (Metric.ball_mem_nhds L (half_pos hε))), him,
      hre.eventually (eventually_le_atBot (-1))] with s hs1 hs2 hs3
    rw [dist_eq_norm] at hs1
    have hz1 : 1 ≤ ‖γ s‖ := by
      have := (abs_le.1 (Complex.abs_re_le_norm (γ s))).1; linarith
    have h1 := n1_F_U_le A hn j hΦ hc hs3 hs2
    have h2 := n1_norm_bI_ge A n j hz1
    have h3 : ε ≤ ‖Φ (Complex.log (γ s)) - n1_U A n j Φ c‖ +
        ‖Φ (Complex.log (γ s)) - L‖ := by
      have := norm_sub_le (Φ (Complex.log (γ s)) - n1_U A n j Φ c)
        (Φ (Complex.log (γ s)) - L)
      simp only [ε]
      calc ‖L - n1_U A n j Φ c‖
          = ‖(Φ (Complex.log (γ s)) - n1_U A n j Φ c) - (Φ (Complex.log (γ s)) - L)‖ := by
            ring_nf
        _ ≤ _ := this
    have h5 : ‖γ s‖ ^ j * Real.exp (n * (γ s).re) ≤ Real.exp ‖A‖ * ‖bI A n j (γ s)‖ := by
      have e : ‖γ s‖ ^ j * Real.exp (n * (γ s).re) = Real.exp ‖A‖ *
          (Real.exp (-‖A‖) * (‖γ s‖ ^ j * Real.exp (n * (γ s).re))) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e]; gcongr
    have h4 : n1_K A n j * ‖γ s‖ ^ j * Real.exp (n * (γ s).re) ≤
        n1_K A n j * Real.exp ‖A‖ * ‖bI A n j (γ s)‖ := by
      rw [mul_assoc (n1_K A n j), mul_assoc (n1_K A n j)]
      exact mul_le_mul_of_nonneg_left h5 hK.le
    simp only [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev
  exact false_of_le_norm_of_integrable hγ hC hd hinf hi hδ hs₀

end Prim

/-! ### Lemma P194 (a) -/

/-- **Lemma P194 (a)** of v190, for general contours: `(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)`
for every contour `H` of `n1_IsHankelGen` on which the integral converges absolutely. -/
theorem n1_hankelGen (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {γ γ' : ℝ → ℂ}
    (hH : n1_IsHankelGen γ γ') (hi : Integrable (fun s ↦ bI A n j (γ s) * γ' s)) :
    (2 * π * I)⁻¹ * ∫ s, bI A n j (γ s) * γ' s = z7_bess A n j := by
  obtain ⟨hγ, ⟨C, hC, hd⟩, hslit, hreT, hreB, himT, himB⟩ := hH
  obtain ⟨Φ, hΦ⟩ := exists_logPrim (differentiableOn_Bj_integrand A n j)
  have hΦ' : ∀ w, HasDerivAt Φ (bI A n j (cexp w) * cexp w) w := hΦ
  -- the fundamental theorem along the path
  have hftc : ∀ a b : ℝ, ∫ s in a..b, bI A n j (γ s) * γ' s =
      Φ (Complex.log (γ b)) - Φ (Complex.log (γ a)) := fun a b ↦
    integral_slit_eq_logPrim_sub_of_countable hΦ' hγ.continuousOn hC
      (fun s hs ↦ hd s hs.2) (fun s _ ↦ hslit s) hi.intervalIntegrable
  -- the limits at `±∞`
  have hLp : Tendsto (fun S ↦ Φ (Complex.log (γ S))) atTop
      (𝓝 (Φ (Complex.log (γ 0)) + ∫ s in Ioi 0, bI A n j (γ s) * γ' s)) := by
    refine (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
      tendsto_id)).congr fun S ↦ ?_
    simp only [id, hftc]; ring
  have hLm : Tendsto (fun S ↦ Φ (Complex.log (γ (-S)))) atTop
      (𝓝 (Φ (Complex.log (γ 0)) - ∫ s in Iic 0, bI A n j (γ s) * γ' s)) := by
    refine (tendsto_const_nhds.sub (intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn
      tendsto_neg_atTop_atBot)).congr fun S ↦ ?_
    simp only [hftc]; ring
  have hUp := n1_end_eq A hn j hΦ' hγ hC hd hreT one_ne_zero (by simpa using himT) hi hLp
  -- the reversed path for the lower end
  have hUm : Φ (Complex.log (γ 0)) - ∫ s in Iic 0, bI A n j (γ s) * γ' s =
      n1_U A n j Φ (-1) := by
    refine n1_end_eq A hn j hΦ' (γ' := fun s ↦ -γ' (-s)) (C := Neg.neg ⁻¹' C)
      (hγ.comp continuous_neg) (hC.preimage neg_injective) (fun s hs ↦ ?_)
      (hreB.comp tendsto_neg_atTop_atBot) (by norm_num) ?_ ?_ hLm
    · have h := (hd (-s) hs).scomp s (hasDerivAt_neg s)
      simpa using h
    · filter_upwards [tendsto_neg_atTop_atBot.eventually himB] with s hs
      simp only [Function.comp]; linarith
    · refine (hi.comp_neg.neg).congr (ae_of_all _ fun s ↦ ?_)
      simp only [Function.comp, Pi.neg_apply]; ring
  -- the integral is `U₊ − U₋`
  have hint : ∫ s, bI A n j (γ s) * γ' s = n1_U A n j Φ 1 - n1_U A n j Φ (-1) := by
    have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
    have h2 : Tendsto (fun S : ℝ ↦ ∫ s in (-S)..id S, bI A n j (γ s) * γ' s) atTop
        (𝓝 (n1_U A n j Φ 1 - n1_U A n j Φ (-1))) := by
      rw [← hUp, ← hUm]
      refine (hLp.sub hLm).congr fun S ↦ ?_
      simp only [id, hftc]
    exact tendsto_nhds_unique h1 h2
  -- `U₊ − U₋ = 2πi𝔅_j` by the ray contour of `lemmaP194_a`
  set γ₀ : ℝ → ℂ := fun s ↦ 1 - I + 2 * (s : ℂ) * I
  have hγ₀d : ∀ s, HasDerivAt γ₀ (2 * I) s := fun s ↦ by
    have := (((hasDerivAt_id (s : ℂ)).comp_ofReal.const_mul 2).mul_const I).const_add (1 - I)
    simpa [γ₀, mul_assoc] using this
  have hγ₀s : ∀ s, γ₀ s ∈ slitPlane := fun s ↦ mem_slitPlane_iff.2 (Or.inl (by simp [γ₀]))
  have hHk : z7_IsHankel 1 1 1 1 γ₀ (fun _ ↦ 2 * I) :=
    ⟨one_pos, one_pos, fun s _ ↦ hγ₀d s, continuousOn_const, fun s _ ↦ hγ₀s s,
      by simp [γ₀], by simp [γ₀]; ring⟩
  have hray := ((lemmaP194_a A hn j).2 1 1 1 1 γ₀ _ hHk).2.2
  have hseg : ∫ s in (0 : ℝ)..1, bI A n j (γ₀ s) * (2 * I) =
      Φ (Complex.log (1 + (1 : ℝ) * I)) - Φ (Complex.log (1 + ((-1 : ℝ) : ℂ) * I)) := by
    have hcont : Continuous fun s ↦ bI A n j (γ₀ s) * (2 * I) :=
      (continuous_iff_continuousAt.2 fun s ↦ (z7_continuousAt_bI A n j
        (slitPlane_ne_zero (hγ₀s s))).comp (hγ₀d s).continuousAt).mul continuous_const
    rw [integral_slit_eq_logPrim_sub hΦ' (fun s _ ↦ hγ₀d s) (fun s _ ↦ hγ₀s s)
      (hcont.intervalIntegrable _ _)]
    congr 3 <;> simp [γ₀] <;> ring
  rw [z7_hankel, hseg] at hray
  rw [hint, ← hray, n1_U, n1_U]
  have e : (fun x : ℝ ↦ bI A n j (x + ((-1 : ℝ) : ℂ) * I)) =
      fun x : ℝ ↦ bI A n j (x - ((1 : ℝ) : ℂ) * I) := by
    funext x; congr 1; push_cast; ring
  rw [e]; ring

/-- **Lemma P194 (a)** of v190.

Scope: for every complex `A`, real `n > 0` (the text: `n ≥ 1`) and `j ≥ 0`: the circle integral
`B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ` equals the series `𝔅_j(A, n) =
Σ_m A^{m+j+1}nᵐ/(m!(m + j + 1)!)` (`z7_bess`; Mathlib has no `I_ν`, so the Bessel form is not
stated), and `(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)` for every contour `H` from `−∞` to `−∞`
once around `0` in the positive sense on which the integral converges absolutely. "Contour" is
read as `n1_IsHankelGen`: a path `γ : ℝ → ℂ` in the slit plane `ℂ ∖ (−∞, 0]`, continuous, with
derivative `γ'` off a countable set (every piecewise `C¹` path), with `Re γ(s) → −∞` as `s → ±∞`,
`Im γ < 0` near `−∞` and `Im γ > 0` near `+∞` (once around `0` in the positive sense), and
`∫_ℝ |g(γ(s))γ'(s)| ds < ∞` (absolute convergence). Contours that cross the negative real axis
are not covered. The ray contours of `lemmaP194_a` are of this kind after reparametrisation.

[formalises: v190 Lemma P194 (a, for contours in the slit plane)] -/
theorem lemmaP194_a_gen (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    Bj A n j = z7_bess A n j ∧
    ∀ γ γ' : ℝ → ℂ, n1_IsHankelGen γ γ' → Integrable (fun s ↦ bI A n j (γ s) * γ' s) →
      (2 * π * I)⁻¹ * ∫ s, bI A n j (γ s) * γ' s = z7_bess A n j :=
  ⟨z7_Bj_eq_bess A n j, fun _ _ hH hi ↦ n1_hankelGen A hn j hH hi⟩

/-- **Lemma P194** of v190, the whole lemma.

Scope: (a) as in `lemmaP194_a_gen` (general contours in the slit plane with absolutely
convergent integral); (b) and (c) as in `MockTheta.V210.lemmaP194_b`, `lemmaP194_c` and
`MockTheta.Z7.lemmaP194`: (b) for the whole segment from `t(1 − iλ)` to `t(1 + iλ)` with the
exponent `0.75√(Vn)` (text: `0.7421√(Vn)`) and the constant `4^{j+1}`, (c) with the exponent
`1.054√n` and the constant `2^{j+1}`.

[formalises: v190 Lemma P194 (a in the slit plane, b and c)] -/
theorem lemmaP194 (j : ℕ) :
    (∀ (A : ℂ) (n : ℝ), 0 < n →
      Bj A n j = z7_bess A n j ∧
      ∀ γ γ' : ℝ → ℂ, n1_IsHankelGen γ γ' → Integrable (fun s ↦ bI A n j (γ s) * γ' s) →
        (2 * π * I)⁻¹ * ∫ s, bI A n j (γ s) * γ' s = z7_bess A n j) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖(2 * π * I)⁻¹ * (∫ σ in (-lamB)..lamB, bI (I * (Vcl / 2 : ℝ)) n j
        ((tn Vcl n : ℂ) * (1 + σ * I)) * ((tn Vcl n : ℂ) * I)) -
          z7_bess (I * (Vcl / 2 : ℝ)) n j‖ ≤ 4 ^ (j + 1) * Real.exp (0.75 * √(Vcl * n))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖(2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
        ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) - z7_bess A0 n j‖ ≤
          2 ^ (j + 1) * Real.exp (1.054 * √(n : ℝ))) :=
  ⟨fun A _ hn ↦ lemmaP194_a_gen A hn j, (Z7.lemmaP194 j).2.1, (Z7.lemmaP194 j).2.2⟩

end MockTheta.N1
