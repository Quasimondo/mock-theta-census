module

public import QSeries.Borel.Fourier
import Mathlib.Tactic

/-!
# The Nevanlinna–Sokal theorem

Let `f` be holomorphic on `C_R = {z : Re(1/z) > 1/R}` with Gevrey-`1` asymptotics
`f(z) = Σ_{k<N} cₖzᵏ + R_N(z)`, `‖R_N(z)‖ ≤ A·σᴺ·N!·‖z‖ᴺ` for all `N` and all `z ∈ C_R`
(`GevreyAsymp f c A σ R`). Main results:

* `nevanlinna_sokal` (= `GevreyAsymp.borel_summable`): **the Nevanlinna–Sokal theorem**
  (A. D. Sokal, J. Math. Phys. 21 (1980) 261–263). There is `B`, holomorphic on the strip
  `{dist(ζ, [0, ∞)) < 1/σ}`, with `B(ζ) = Σ cₖζᵏ/k!` (convergent) on `‖ζ‖ < 1/σ`,
  `‖B(ζ)‖ ≤ K·e^{‖ζ‖/R}` on every strip `{dist < 1/σ'}`, `σ' > σ`, with the explicit
  `K = sokalConst A σ σ' R = A/(1 − σ/σ') + AσR/(2(1 − σ/σ')²)`, and
  `f(z) = (1/z)∫₀^∞ e^{−t/z}B(t) dt` (absolutely convergent) for `z ∈ C_R`;
* `nevanlinna_sokal_coeff`: `‖cₖ‖ ≤ A·σᵏ·k!`;
* `nevanlinna_sokal_rotated`: the same in direction `θ`: for `f` on `e^{iθ}C_R`, `B` lives on
  the rotated strip and `f = borelSum θ B` (Borel sum along `e^{iθ}[0, ∞)`) on `e^{iθ}C_R`;
* `GevreyAsymp.eqOn`: **Watson–Nevanlinna uniqueness**: two functions with Gevrey asymptotics to
  the same series on `C_R` coincide there.

The proof is Sokal's. In the variable `w = 1/z` the remainders `ρ_N(w) = f(1/w) − Σ_{k<N}cₖw⁻ᵏ`
are `O(|w|⁻ᴺ)` on the half-plane `Re w > 1/R`, and the derivatives of `B` on `[0, ∞)` are the
inverse Laplace integrals `B⁽ⁿ⁾(t) = cₙ + (2π)⁻¹∫ e^{t(a+iy)} wⁿ⁻¹ρ_{n+1}(w) dy` (`sokalD`,
`GevreyAsymp.D_eq`, `GevreyAsymp.D_hasDerivAt_eq`), which give
`‖B⁽ⁿ⁾(t)‖ ≤ Aσⁿn!·(1 + σR(n+1)e^{t/R}/2)` (`GevreyAsymp.D_bound`; let `a ↓ 1/R`). By Taylor's
theorem (`GevreyAsymp.taylor_hasSum`) the Taylor series of `B` at each `x ≥ 0` has radius
`≥ 1/σ` and represents `B` on `[0, ∞)`; the local sums glue (identity theorem,
`GevreyAsymp.TS_consistent`) to the continuation `sokalB` on the strip. The Laplace identity is
`LineDecay.laplace_lineInt` (Fourier inversion) applied to `ρ₁(w)/w`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory Topology Metric
open scoped Real

noncomputable section

namespace QSeries.Borel

/-! ### Borel transforms with coefficients `O((n+1)σⁿn!)` -/

lemma hasSum_lin_geom {P Q q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    HasSum (fun n : ℕ => (P + Q * (n + 1)) * q ^ n) (P / (1 - q) + Q / (1 - q) ^ 2) := by
  have h1 := hasSum_geometric_of_lt_one hq0 hq
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := q)
    (by rwa [Real.norm_of_nonneg hq0])
  have h3 := ((h1.mul_left P).add ((h2.add h1).mul_left Q))
  have hq1 : (1 - q) ≠ 0 := by linarith
  convert h3 using 1
  · funext n; ring
  · field_simp; ring

lemma norm_borel_term_le_lin {a : ℕ → ℂ} {P Q σ : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ (P + Q * (n + 1)) * σ ^ n * n.factorial) (ζ : ℂ) (n : ℕ) :
    ‖a n * ζ ^ n / (n.factorial : ℂ)‖ ≤ (P + Q * (n + 1)) * (σ * ‖ζ‖) ^ n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_iff₀ hf, mul_pow]
  calc ‖a n‖ * ‖ζ‖ ^ n ≤ (P + Q * (n + 1)) * σ ^ n * n.factorial * ‖ζ‖ ^ n := by
        gcongr; exact ha n
    _ = _ := by ring

lemma hasSum_borelTransform_lin {a : ℕ → ℂ} {P Q σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ n, ‖a n‖ ≤ (P + Q * (n + 1)) * σ ^ n * n.factorial) {ζ : ℂ} (hζ : ‖ζ‖ < σ⁻¹) :
    HasSum (fun n => a n * ζ ^ n / (n.factorial : ℂ)) (borelTransform a ζ) := by
  have hq : σ * ‖ζ‖ < 1 := by
    have := mul_lt_mul_of_pos_left hζ hσ; rwa [mul_inv_cancel₀ hσ.ne'] at this
  exact (Summable.of_norm_bounded (hasSum_lin_geom (P := P) (Q := Q)
    (by positivity) hq).summable (norm_borel_term_le_lin ha ζ)).hasSum

lemma norm_borelTransform_le_lin {a : ℕ → ℂ} {P Q σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ n, ‖a n‖ ≤ (P + Q * (n + 1)) * σ ^ n * n.factorial) {ζ : ℂ} (hζ : ‖ζ‖ < σ⁻¹) :
    ‖borelTransform a ζ‖ ≤ P / (1 - σ * ‖ζ‖) + Q / (1 - σ * ‖ζ‖) ^ 2 := by
  have hq : σ * ‖ζ‖ < 1 := by
    have := mul_lt_mul_of_pos_left hζ hσ; rwa [mul_inv_cancel₀ hσ.ne'] at this
  exact tsum_of_norm_bounded (hasSum_lin_geom (by positivity) hq) (norm_borel_term_le_lin ha ζ)

lemma differentiableOn_borelTransform_lin {a : ℕ → ℂ} {P Q σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ n, ‖a n‖ ≤ (P + Q * (n + 1)) * σ ^ n * n.factorial) :
    DifferentiableOn ℂ (borelTransform a) (ball 0 σ⁻¹) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set r := (‖z‖ + σ⁻¹) / 2 with hr
  have hzr : ‖z‖ < r := by rw [hr]; linarith
  have hrσ : r < σ⁻¹ := by rw [hr]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hq : σ * r < 1 := by
    have := mul_lt_mul_of_pos_left hrσ hσ; rwa [mul_inv_cancel₀ hσ.ne'] at this
  have hd : DifferentiableOn ℂ (borelTransform a) (ball 0 r) := by
    refine differentiableOn_tsum_of_summable_norm
      (hasSum_lin_geom (P := P) (Q := Q) (by positivity) hq).summable
      (fun k => by fun_prop) isOpen_ball (fun k w hw => ?_)
    refine (norm_borel_term_le_lin ha w k).trans ?_
    have hP : 0 ≤ P + Q * (k + 1) := by
      have := (norm_nonneg (a k)).trans (ha k)
      have h2 : (0 : ℝ) < σ ^ k * k.factorial := by
        have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
        positivity
      rw [mul_assoc] at this
      exact nonneg_of_mul_nonneg_left this h2
    rw [mem_ball_zero_iff] at hw
    gcongr
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt

lemma borelTransform_zero (a : ℕ → ℂ) : borelTransform a 0 = a 0 := by
  rw [borelTransform, tsum_eq_single 0]
  · simp
  · intro k hk; simp [hk]

/-! ### The construction -/

/-- Gevrey-`1` asymptotics `f ~ Σ cₖzᵏ` on `C_R` with constants `A`, `σ`. -/
structure GevreyAsymp (f : ℂ → ℂ) (c : ℕ → ℂ) (A σ R : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (borelDisc R)
  rem : ∀ N : ℕ, ∀ z ∈ borelDisc R,
    ‖f z - ∑ k ∈ Finset.range N, c k * z ^ k‖ ≤ A * σ ^ N * N.factorial * ‖z‖ ^ N

/-- The remainder in the variable `w = 1/z`. -/
def sokalRem (f : ℂ → ℂ) (c : ℕ → ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  f w⁻¹ - ∑ k ∈ Finset.range N, c k * w⁻¹ ^ k

/-- `w^m·w⁻¹·(remainder of order N)`. -/
def sokalH (f : ℂ → ℂ) (c : ℕ → ℂ) (m N : ℕ) (w : ℂ) : ℂ :=
  w ^ m * w⁻¹ * sokalRem f c N w

/-- The `n`-th derivative of the Borel transform on `[0, ∞)`. -/
def sokalD (f : ℂ → ℂ) (c : ℕ → ℂ) (R : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  c n + c (n + 1) * t + (2 * π : ℂ)⁻¹ * lineInt (sokalH f c n (n + 2)) t (2 / R)

/-- The analytic continuation of the Borel transform to the strip. -/
def sokalB (f : ℂ → ℂ) (c : ℕ → ℂ) (R : ℝ) (ζ : ℂ) : ℂ :=
  borelTransform (fun n => sokalD f c R n (max ζ.re 0)) (ζ - (max ζ.re 0 : ℝ))

lemma inv_mem_borelDisc {R : ℝ} {w : ℂ} (hw : 1 / R < w.re) : w⁻¹ ∈ borelDisc R := by
  change 1 / R < (w⁻¹⁻¹).re; rw [inv_inv]; exact hw

lemma ne_zero_of_mem_borelDisc {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ borelDisc R) : z ≠ 0 := by
  rintro rfl
  have : 1 / R < ((0 : ℂ)⁻¹).re := hz
  rw [inv_zero, zero_re] at this
  have : 0 < 1 / R := by positivity
  linarith

lemma isOpen_borelDisc {R : ℝ} (hR : 0 < R) : IsOpen (borelDisc R) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hc : ContinuousAt (fun w : ℂ => (w⁻¹).re) z :=
    Complex.continuous_re.continuousAt.comp (continuousAt_inv₀ (ne_zero_of_mem_borelDisc hR hz))
  exact hc.eventually (lt_mem_nhds hz)

lemma ofReal_mem_borelDisc {R x : ℝ} (hx : 0 < x) (hxR : x < R) : (x : ℂ) ∈ borelDisc R := by
  change 1 / R < (((x : ℝ) : ℂ)⁻¹).re
  rw [← ofReal_inv, ofReal_re, one_div]; exact inv_strictAnti₀ hx hxR

lemma sokalH_succ (f : ℂ → ℂ) (c : ℕ → ℂ) (m N : ℕ) (w : ℂ) :
    sokalH f c m N w = c N * (w ^ m * w⁻¹ * w⁻¹ ^ N) + sokalH f c m (N + 1) w := by
  simp only [sokalH, sokalRem, Finset.sum_range_succ]; ring

lemma lineInt_congr {G₁ G₂ : ℂ → ℂ} {t a : ℝ} (h : ∀ y : ℝ, G₁ (a + y * I) = G₂ (a + y * I)) :
    lineInt G₁ t a = lineInt G₂ t a := by
  simp only [lineInt, h]

lemma lineInt_add {P Q : ℂ → ℂ} {t a : ℝ} (k : ℂ)
    (hP : Integrable fun y : ℝ => cexp (t * (a + y * I)) * P (a + y * I))
    (hQ : Integrable fun y : ℝ => cexp (t * (a + y * I)) * Q (a + y * I)) :
    lineInt (fun w => k * P w + Q w) t a = k * lineInt P t a + lineInt Q t a := by
  simp only [lineInt]
  rw [← integral_const_mul, ← integral_add (hP.const_mul k) hQ]
  congr 1; funext y; ring

namespace GevreyAsymp

variable {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ}

lemma A_nonneg (h : GevreyAsymp f c A σ R) (hR : 0 < R) : 0 ≤ A := by
  have hz : ((R / 2 : ℝ) : ℂ) ∈ borelDisc R := ofReal_mem_borelDisc (by positivity) (by linarith)
  have := (norm_nonneg _).trans (h.rem 0 _ hz)
  simpa using this

lemma coeff_bound (h : GevreyAsymp f c A σ R) (hR : 0 < R) (N : ℕ) :
    ‖c N‖ ≤ A * σ ^ N * N.factorial := by
  have hA := h.A_nonneg hR
  have key : ∀ x : ℝ, 0 < x → x < R →
      ‖c N‖ ≤ A * σ ^ N * N.factorial + A * σ ^ (N + 1) * (N + 1).factorial * x := by
    intro x hx hxR
    have hz : (x : ℂ) ∈ borelDisc R := ofReal_mem_borelDisc hx hxR
    have h1 := h.rem N _ hz
    have h2 := h.rem (N + 1) _ hz
    rw [Finset.sum_range_succ] at h2
    have e : c N * (x : ℂ) ^ N = (f x - ∑ k ∈ Finset.range N, c k * (x : ℂ) ^ k) -
        (f x - (∑ k ∈ Finset.range N, c k * (x : ℂ) ^ k + c N * (x : ℂ) ^ N)) := by ring
    have h3 : ‖c N * (x : ℂ) ^ N‖ ≤ A * σ ^ N * N.factorial * x ^ N +
        A * σ ^ (N + 1) * (N + 1).factorial * x ^ (N + 1) := by
      rw [e]; refine (norm_sub_le _ _).trans ?_
      simp only [Complex.norm_real, Real.norm_of_nonneg hx.le] at h1 h2
      linarith
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le] at h3
    have hxN : 0 < x ^ N := pow_pos hx N
    have : ‖c N‖ * x ^ N ≤ (A * σ ^ N * N.factorial +
        A * σ ^ (N + 1) * (N + 1).factorial * x) * x ^ N := by
      calc ‖c N‖ * x ^ N ≤ _ := h3
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hxN
  have hlim : Tendsto (fun x : ℝ => A * σ ^ N * N.factorial +
      A * σ ^ (N + 1) * (N + 1).factorial * x) (𝓝[>] 0)
      (𝓝 (A * σ ^ N * N.factorial + A * σ ^ (N + 1) * (N + 1).factorial * 0)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  have : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < R :=
    nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [this, self_mem_nhdsWithin] with x hxR hx
  exact key x hx hxR

lemma rem_bound (h : GevreyAsymp f c A σ R) (N : ℕ) {w : ℂ} (hw : 1 / R < w.re) :
    ‖sokalRem f c N w‖ ≤ A * σ ^ N * N.factorial / ‖w‖ ^ N := by
  have := h.rem N _ (inv_mem_borelDisc hw)
  rwa [norm_inv, inv_pow, ← div_eq_mul_inv] at this

lemma diff_rem (h : GevreyAsymp f c A σ R) (hR : 0 < R) (N : ℕ) :
    DifferentiableOn ℂ (sokalRem f c N) {w : ℂ | 1 / R < w.re} := by
  intro w hw
  have hw0 : w ≠ 0 := by
    have := ne_zero_of_mem_borelDisc hR (inv_mem_borelDisc hw)
    exact fun h0 => this (by rw [h0, inv_zero])
  have hinv : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) w := differentiableAt_inv hw0
  have hf : DifferentiableAt ℂ f w⁻¹ := by
    refine (h.diff _ (inv_mem_borelDisc hw)).differentiableAt ?_
    exact (isOpen_borelDisc hR).mem_nhds (inv_mem_borelDisc hw)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold sokalRem
  refine (hf.comp w hinv).sub ?_
  exact DifferentiableAt.fun_sum fun k _ => (hinv.pow k).const_mul _

lemma K_nonneg (h : GevreyAsymp f c A σ R) (hR : 0 < R) (N : ℕ) :
    0 ≤ A * σ ^ N * N.factorial := by
  have hz : ((R / 2 : ℝ) : ℂ) ∈ borelDisc R := ofReal_mem_borelDisc (by positivity) (by linarith)
  have h1 := (norm_nonneg _).trans (h.rem N _ hz)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

lemma one_div_pos_R (hR : 0 < R) : (0 : ℝ) ≤ 1 / R := by positivity

lemma ne_zero_of_re {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 1 / R < w.re) : w ≠ 0 := by
  rintro rfl; rw [zero_re] at hw; have : 0 < 1 / R := by positivity
  linarith

lemma lineDecay_H (h : GevreyAsymp f c A σ R) (hR : 0 < R) {m N : ℕ} (hmN : m + 1 ≤ N) :
    LineDecay (sokalH f c m N) (1 / R) (A * σ ^ N * N.factorial * R ^ (N - m - 1)) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hw0 := ne_zero_of_re hR hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ m * w⁻¹) w :=
      (differentiableAt_pow m).mul (differentiableAt_inv hw0)
    exact h1.differentiableWithinAt.mul (h.diff_rem hR N w hw)
  · have hA := h.A_nonneg hR
    have hw0 := ne_zero_of_re hR hw
    obtain ⟨j, rfl⟩ : ∃ j, N = m + 1 + j := ⟨N - m - 1, by omega⟩
    have hj : m + 1 + j - m - 1 = j := by omega
    rw [hj]
    set r := ‖w‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hw0
    have hrR : r⁻¹ ≤ R := by
      have : 1 / R < r := hw.trans_le (Complex.re_le_norm w)
      rw [one_div] at this
      exact (inv_le_comm₀ hR hr0).1 this.le
    set K := A * σ ^ (m + 1 + j) * ((m + 1 + j).factorial : ℝ) with hK
    have hK0 : 0 ≤ K := h.K_nonneg hR _
    calc ‖sokalH f c m (m + 1 + j) w‖ = r ^ m * r⁻¹ * ‖sokalRem f c (m + 1 + j) w‖ := by
          simp [sokalH, norm_pow, norm_inv, hr]
      _ ≤ r ^ m * r⁻¹ * (K / r ^ (m + 1 + j)) := by
          gcongr; exact h.rem_bound _ hw
      _ = (K / r ^ 2) * r⁻¹ ^ j := by rw [inv_pow]; field_simp; ring
      _ ≤ (K / r ^ 2) * R ^ j := by gcongr
      _ = K * R ^ j / r ^ 2 := by ring

lemma pow_inv_aux (w : ℂ) (hw : w ≠ 0) (n : ℕ) :
    w ^ n * w⁻¹ * w⁻¹ ^ (n + 1) = (w ^ 2)⁻¹ := by
  rw [inv_pow]; field_simp; ring

lemma line_ne_zero {a : ℝ} (ha : 0 < a) (y : ℝ) : (a : ℂ) + y * I ≠ 0 := by
  intro h0; have := congrArg Complex.re h0; simp at this; linarith

lemma D_eq (h : GevreyAsymp f c A σ R) (hR : 0 < R) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {a : ℝ}
    (ha : 1 / R < a) :
    sokalD f c R n t = c n + (2 * π : ℂ)⁻¹ * lineInt (sokalH f c n (n + 1)) t a := by
  have hb := one_div_pos_R hR
  have hapos : 0 < a := by linarith
  have h1 : lineInt (sokalH f c n (n + 1)) t a =
      lineInt (fun w => c (n + 1) * (w ^ 2)⁻¹ + sokalH f c n (n + 2) w) t a := by
    refine lineInt_congr fun y => ?_
    rw [sokalH_succ, pow_inv_aux _ (line_ne_zero hapos y)]
  have h2 := lineInt_add (P := fun w : ℂ => (w ^ 2)⁻¹) (Q := sokalH f c n (n + 2))
    (t := t) (a := a) (c (n + 1))
    (lineDecay_inv_sq.integrable_line le_rfl hapos t)
    ((h.lineDecay_H hR (m := n) (N := n + 2) (by omega)).integrable_line hb ha t)
  have h4 := (h.lineDecay_H hR (m := n) (N := n + 2) (by omega)).lineInt_eq hb t ha
    (show 1 / R < 2 / R by gcongr; norm_num)
  rw [h1, h2, lineInt_inv_sq hapos ht, h4, sokalD]
  have hπ : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hπ' : (2 * π : ℂ)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ hπ
  linear_combination (-(c (n + 1) * t)) * hπ'

lemma D_zero (h : GevreyAsymp f c A σ R) (hR : 0 < R) (n : ℕ) : sokalD f c R n 0 = c n := by
  have h0 := (h.lineDecay_H hR (m := n) (N := n + 2) (by omega)).lineInt_eq_zero
    (one_div_pos_R hR) le_rfl (show 1 / R < 2 / R by gcongr; norm_num)
  simp [sokalD, h0]

lemma D_hasDerivAt (h : GevreyAsymp f c A σ R) (hR : 0 < R) (n : ℕ) (t : ℝ) :
    HasDerivAt (sokalD f c R n)
      (c (n + 1) + (2 * π : ℂ)⁻¹ * lineInt (sokalH f c (n + 1) (n + 2)) t (2 / R)) t := by
  have hb := one_div_pos_R hR
  have ha : 1 / R < 2 / R := by gcongr; norm_num
  have hG := h.lineDecay_H hR (m := n) (N := n + 2) (by omega)
  have hfun : (fun w => w * sokalH f c n (n + 2) w) = sokalH f c (n + 1) (n + 2) := by
    funext w; simp only [sokalH]; ring
  have hG' := h.lineDecay_H hR (m := n + 1) (N := n + 2) (by omega)
  rw [← hfun] at hG'
  have hd := hG.hasDerivAt_lineInt hG' hb ha t
  rw [hfun] at hd
  have hlin : HasDerivAt (fun t : ℝ => c (n + 1) * (t : ℂ)) (c (n + 1) * 1) t :=
    (hasDerivAt_id t).ofReal_comp.const_mul _
  have := ((hasDerivAt_const t (c n)).add hlin).add (hd.const_mul (2 * π : ℂ)⁻¹)
  rw [zero_add, mul_one] at this
  exact this

lemma D_hasDerivAt_eq (h : GevreyAsymp f c A σ R) (hR : 0 < R) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (sokalD f c R n) (sokalD f c R (n + 1) t) t := by
  rw [h.D_eq hR (n + 1) ht (show 1 / R < 2 / R by gcongr; norm_num)]
  exact h.D_hasDerivAt hR n t

lemma D_bound (h : GevreyAsymp f c A σ R) (hR : 0 < R) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖sokalD f c R n t‖ ≤
      (A + A * σ * R / 2 * Real.exp (t / R) * (n + 1)) * σ ^ n * n.factorial := by
  have hb := one_div_pos_R hR
  have hA := h.A_nonneg hR
  set K := A * σ ^ (n + 1) * ((n + 1).factorial : ℝ) * R ^ (n + 1 - n - 1) with hK
  set g : ℝ → ℝ := fun a => A * σ ^ n * n.factorial + (2 * π)⁻¹ * (Real.exp (t * a) * K * π / a)
    with hg
  have hle : ∀ a : ℝ, 1 / R < a → ‖sokalD f c R n t‖ ≤ g a := by
    intro a ha
    have hapos : 0 < a := by linarith
    rw [h.D_eq hR n ht ha]
    refine (norm_add_le _ _).trans (add_le_add (h.coeff_bound hR n) ?_)
    rw [norm_mul]
    have h1 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv]; congr 1; rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h1]
    gcongr
    exact (h.lineDecay_H hR (m := n) (N := n + 1) le_rfl).norm_lineInt_le hb ha t
  have hcont : ContinuousAt g (1 / R) := by
    have : (1 / R) ≠ 0 := by positivity
    simp only [hg]
    fun_prop (disch := assumption)
  have hlim : Tendsto g (𝓝[>] (1 / R)) (𝓝 (g (1 / R))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun a ha => hle a ha)
  refine this.trans (le_of_eq ?_)
  simp only [hg, hK]
  rw [show n + 1 - n - 1 = 0 by omega, pow_zero, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Taylor polynomial of `D 0` at `u`, evaluated at `y`. -/
lemma taylor_deriv (h : GevreyAsymp f c A σ R) (hR : 0 < R) (y : ℝ) (N : ℕ) {u : ℝ}
    (hu : 0 ≤ u) :
    HasDerivWithinAt (fun u : ℝ => ∑ n ∈ Finset.range (N + 1),
        sokalD f c R n u * ((y : ℂ) - u) ^ n / (n.factorial : ℂ))
      (sokalD f c R (N + 1) u * ((y : ℂ) - u) ^ N / (N.factorial : ℂ)) (Ici 0) u := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    exact (h.D_hasDerivAt_eq hR 0 hu).hasDerivWithinAt
  | succ N ih =>
    have h0 : HasDerivAt (fun u : ℝ => (y : ℂ) - u) (-1) u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_sub (y : ℂ)
    have hp := h0.pow (N + 1)
    have ht := ((h.D_hasDerivAt_eq hR (N + 1) hu).mul hp).div_const
      ((N + 1).factorial : ℂ)
    have := ih.add ht.hasDerivWithinAt
    have e : (fun u : ℝ => ∑ n ∈ Finset.range (N + 1 + 1),
        sokalD f c R n u * ((y : ℂ) - u) ^ n / (n.factorial : ℂ)) =
        fun u : ℝ => (∑ n ∈ Finset.range (N + 1),
          sokalD f c R n u * ((y : ℂ) - u) ^ n / (n.factorial : ℂ)) +
          sokalD f c R (N + 1) u * ((y : ℂ) - u) ^ (N + 1) / ((N + 1).factorial : ℂ) :=
      funext fun u => Finset.sum_range_succ _ _
    rw [e]
    refine this.congr_deriv ?_
    have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma tendsto_poly_geom {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * ((N : ℝ) + 2) * q ^ N) atTop (𝓝 0) := by
  have hq' : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hq'
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hq'
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
  have := (h2.add (h1.const_mul 3)).add (h0.const_mul 2)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun N => ?_
  ring

/-- **Taylor expansion of `D 0`** around `x ≥ 0`, at `y ≥ 0` with `σ|y − x| < 1`. -/
lemma taylor_hasSum (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : σ * |y - x| < 1) :
    HasSum (fun n => sokalD f c R n x * ((y - x : ℝ) : ℂ) ^ n / (n.factorial : ℂ))
      (sokalD f c R 0 y) := by
  have hA := h.A_nonneg hR
  set q := σ * |y - x| with hq
  have hq0 : 0 ≤ q := by positivity
  set Q := A * σ * R / 2 * Real.exp ((x + y) / R) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hsum : Summable fun n => sokalD f c R n x * ((y - x : ℝ) : ℂ) ^ n / (n.factorial : ℂ) := by
    refine Summable.of_norm_bounded (hasSum_lin_geom (P := A)
      (Q := A * σ * R / 2 * Real.exp (x / R)) hq0 ?_).summable fun n => ?_
    · exact hxy
    · have := norm_borel_term_le_lin (fun n => h.D_bound hR n hx) ((y - x : ℝ) : ℂ) n
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
  set S := fun N : ℕ => ∑ n ∈ Finset.range N,
    sokalD f c R n x * ((y - x : ℝ) : ℂ) ^ n / (n.factorial : ℂ) with hS
  -- error bound
  set s := uIcc x y with hs
  have hsub : s ⊆ Ici 0 := fun u hu => by
    rcases mem_uIcc.1 hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans hx h1
    · exact le_trans hy h1
  have herr : ∀ N : ℕ, ‖sokalD f c R 0 y - S (N + 1)‖ ≤
      (A + Q) * σ * |y - x| * (((N : ℝ) + 1) * ((N : ℝ) + 2) * q ^ N) := by
    intro N
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => ∑ n ∈ Finset.range (N + 1),
        sokalD f c R n u * ((y : ℂ) - u) ^ n / (n.factorial : ℂ))
      (f' := fun u => sokalD f c R (N + 1) u * ((y : ℂ) - u) ^ N / (N.factorial : ℂ))
      (C := (A + Q * ((N + 1 : ℕ) + 1)) * σ ^ (N + 1) * (N + 1).factorial * |y - x| ^ N /
        N.factorial)
      (fun u hu => (h.taylor_deriv hR y N (hsub hu)).mono hsub) ?_ (convex_uIcc x y)
      (left_mem_uIcc) (right_mem_uIcc)
    · have hy' : (∑ n ∈ Finset.range (N + 1),
          sokalD f c R n y * ((y : ℂ) - y) ^ n / (n.factorial : ℂ)) = sokalD f c R 0 y := by
        rw [Finset.sum_range_succ']
        simp
      have hx' : (∑ n ∈ Finset.range (N + 1),
          sokalD f c R n x * ((y : ℂ) - x) ^ n / (n.factorial : ℂ)) = S (N + 1) := by
        simp only [hS]; push_cast; rfl
      rw [hy', hx', Real.norm_eq_abs] at hmvt
      refine hmvt.trans ?_
      have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
      have eC : (A + Q * ((N + 1 : ℕ) + 1)) * σ ^ (N + 1) * ((N + 1).factorial : ℝ) *
          |y - x| ^ N / N.factorial * |y - x| =
          (A + Q * ((N : ℝ) + 2)) * (σ * |y - x| * (((N : ℝ) + 1) * q ^ N)) := by
        rw [Nat.factorial_succ, hq, mul_pow]; push_cast; field_simp; ring
      rw [eC]
      have hX : 0 ≤ σ * |y - x| * (((N : ℝ) + 1) * q ^ N) := by positivity
      have h1 : A + Q * ((N : ℝ) + 2) ≤ (A + Q) * ((N : ℝ) + 2) := by nlinarith
      calc (A + Q * ((N : ℝ) + 2)) * (σ * |y - x| * (((N : ℝ) + 1) * q ^ N))
          ≤ (A + Q) * ((N : ℝ) + 2) * (σ * |y - x| * (((N : ℝ) + 1) * q ^ N)) :=
            mul_le_mul_of_nonneg_right h1 hX
        _ = _ := by ring
    · intro u hu
      have hu0 := hsub hu
      have hux : u ≤ x + y := by
        rcases mem_uIcc.1 hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      have hyu : ‖(y : ℂ) - u‖ ≤ |y - x| := by
        rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hD := h.D_bound hR (N + 1) hu0
      have hD' : ‖sokalD f c R (N + 1) u‖ ≤
          (A + Q * ((N + 1 : ℕ) + 1)) * σ ^ (N + 1) * (N + 1).factorial := by
        refine hD.trans ?_
        gcongr
        rw [hQ]; gcongr
      have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      gcongr
  have hlim : Tendsto (fun N => S (N + 1)) atTop (𝓝 (sokalD f c R 0 y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := (tendsto_poly_geom hq0 hxy).const_mul ((A + Q) * σ * |y - x|)
    rw [mul_zero] at this
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) this
    rw [norm_sub_rev]; exact herr N
  have h2 := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have := tendsto_nhds_unique h2 hlim
  rw [← this]; exact hsum.hasSum

lemma TS_diff (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableOn ℂ (borelTransform fun n => sokalD f c R n x) (ball 0 σ⁻¹) :=
  differentiableOn_borelTransform_lin hσ fun n => h.D_bound hR n hx

lemma TS_real (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : ‖(y : ℂ) - x‖ < σ⁻¹) :
    borelTransform (fun n => sokalD f c R n x) ((y : ℂ) - x) = sokalD f c R 0 y := by
  have h1 : σ * |y - x| < 1 := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hxy
    have := mul_lt_mul_of_pos_left hxy hσ; rwa [mul_inv_cancel₀ hσ.ne'] at this
  have := h.taylor_hasSum hσ hR hx hy h1
  rw [← ofReal_sub]
  exact this.tsum_eq

/-- Two local power series of the continuation agree where both converge. -/
lemma TS_consistent (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {x x' : ℝ}
    (hx : 0 ≤ x) (hx' : 0 ≤ x') {ζ : ℂ} (h1 : ‖ζ - x‖ < σ⁻¹) (h2 : ‖ζ - x'‖ < σ⁻¹) :
    borelTransform (fun n => sokalD f c R n x) (ζ - x) =
      borelTransform (fun n => sokalD f c R n x') (ζ - x') := by
  rcases eq_or_ne x x' with rfl | hne
  · rfl
  set E := ball (x : ℂ) σ⁻¹ ∩ ball (x' : ℂ) σ⁻¹ with hE
  have hEo : IsOpen E := isOpen_ball.inter isOpen_ball
  have hEc : IsPreconnected E := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hd : ∀ x₀ : ℝ, 0 ≤ x₀ → DifferentiableOn ℂ
      (fun ζ => borelTransform (fun n => sokalD f c R n x₀) (ζ - x₀)) (ball (x₀ : ℂ) σ⁻¹) := by
    intro x₀ hx₀
    refine (h.TS_diff hσ hR hx₀).comp (differentiableOn_id.sub_const _) fun ζ hζ => ?_
    simpa [mem_ball, dist_eq_norm] using hζ
  have ha1 := ((hd x hx).mono inter_subset_left).analyticOnNhd hEo
  have ha2 := ((hd x' hx').mono inter_subset_right).analyticOnNhd hEo
  have hζE : ζ ∈ E := ⟨by simpa [mem_ball, dist_eq_norm] using h1,
    by simpa [mem_ball, dist_eq_norm] using h2⟩
  set m : ℝ := (x + x') / 2 with hm
  have hmpos : 0 < m := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [hm]; linarith
    · rw [hm]; linarith
  have hxx' : |x - x'| < 2 * σ⁻¹ := by
    have := norm_sub_le (ζ - x') (ζ - x)
    rw [sub_sub_sub_cancel_left, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hmE : (m : ℂ) ∈ E := by
    constructor
    · rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hm]
      rw [show (x + x') / 2 - x = -(x - x') / 2 by ring, abs_div, abs_neg]
      norm_num; linarith
    · rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hm]
      rw [show (x + x') / 2 - x' = (x - x') / 2 by ring, abs_div]
      norm_num; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ),
      borelTransform (fun n => sokalD f c R n x) (z - x) =
        borelTransform (fun n => sokalD f c R n x') (z - x') := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    obtain ⟨ε', hε', hε'E⟩ := Metric.mem_nhds_iff.1 (hEo.mem_nhds hmE)
    set δ := min (min ε ε') m / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hm1 := min_le_left (min ε ε') m
    have hm2 := min_le_right (min ε ε') m
    have hm3 := min_le_left ε ε'
    have hm4 := min_le_right ε ε'
    have hδε : δ < ε := by rw [hδ]; linarith
    have hδε' : δ < ε' := by rw [hδ]; linarith
    have hδm : δ < m := by rw [hδ]; linarith
    have hdist : dist ((m + δ : ℝ) : ℂ) (m : ℂ) = δ := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [show m + δ - m = δ by ring, abs_of_pos hδ0]
    refine ⟨((m + δ : ℝ) : ℂ), hεU ⟨by rw [mem_ball, hdist]; exact hδε, ?_⟩, ?_⟩
    · intro h0
      have := congrArg Complex.re (show ((m + δ : ℝ) : ℂ) = (m : ℂ) from h0)
      simp at this; linarith
    · have hzE : ((m + δ : ℝ) : ℂ) ∈ E := hε'E (by rw [mem_ball, hdist]; exact hδε')
      have hz0 : 0 ≤ m + δ := by linarith
      rw [h.TS_real hσ hR hx hz0 (by simpa [mem_ball, dist_eq_norm] using hzE.1),
        h.TS_real hσ hR hx' hz0 (by simpa [mem_ball, dist_eq_norm] using hzE.2)]
  exact ha1.eqOn_of_preconnected_of_frequently_eq ha2 hEc hmE hfreq hζE

end GevreyAsymp

lemma norm_sub_max_re_le (ζ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖ζ - ((max ζ.re 0 : ℝ) : ℂ)‖ ≤ ‖ζ - t‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  rcases le_total 0 ζ.re with hr | hr
  · rw [max_eq_left hr]; nlinarith
  · rw [max_eq_right hr]; nlinarith

lemma norm_sub_max_re_lt {ρ : ℝ} {ζ : ℂ} (hζ : ζ ∈ borelStrip ρ) :
    ‖ζ - ((max ζ.re 0 : ℝ) : ℂ)‖ < ρ := by
  obtain ⟨t, ht, hlt⟩ := hζ
  exact (norm_sub_max_re_le ζ ht).trans_lt hlt

lemma max_re_le_norm (ζ : ℂ) : max ζ.re 0 ≤ ‖ζ‖ :=
  max_le (Complex.re_le_norm ζ) (norm_nonneg ζ)

lemma borelStrip_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : borelStrip ρ ⊆ borelStrip ρ' :=
  fun _ ⟨t, ht, hlt⟩ => ⟨t, ht, hlt.trans_le h⟩

lemma ball_subset_borelStrip (ρ : ℝ) : ball (0 : ℂ) ρ ⊆ borelStrip ρ :=
  fun ζ hζ => ⟨0, le_rfl, by simpa using hζ⟩

lemma convex_borelStrip (ρ : ℝ) : Convex ℝ (borelStrip ρ) := by
  intro ζ₁ ⟨t₁, ht₁, h₁⟩ ζ₂ ⟨t₂, ht₂, h₂⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, by positivity, ?_⟩
  have e : a • ζ₁ + b • ζ₂ - ((a * t₁ + b * t₂ : ℝ) : ℂ) =
      (a : ℂ) * (ζ₁ - t₁) + (b : ℂ) * (ζ₂ - t₂) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using h₂
  · have h3 := mul_lt_mul_of_pos_left h₁ ha'
    have h4 := mul_le_mul_of_nonneg_left h₂.le hb
    have h5 : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
    linarith

namespace GevreyAsymp

variable {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ}

lemma B_local (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {ζ : ℂ}
    (hζ : ζ ∈ borelStrip σ⁻¹) {x : ℝ} (hx : 0 ≤ x) (hζx : ‖ζ - x‖ < σ⁻¹) :
    sokalB f c R ζ = borelTransform (fun n => sokalD f c R n x) (ζ - x) :=
  h.TS_consistent hσ hR (le_max_right _ _) hx (norm_sub_max_re_lt hζ) hζx

theorem B_diff (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) :
    DifferentiableOn ℂ (sokalB f c R) (borelStrip σ⁻¹) := by
  intro ζ₀ hζ₀
  set x₀ := max ζ₀.re 0 with hx₀
  have hx₀0 : 0 ≤ x₀ := le_max_right _ _
  have hlt := norm_sub_max_re_lt hζ₀
  have hd : DifferentiableAt ℂ
      (fun ζ => borelTransform (fun n => sokalD f c R n x₀) (ζ - x₀)) ζ₀ := by
    have h1 := (h.TS_diff hσ hR hx₀0).differentiableAt
      (isOpen_ball.mem_nhds (show ζ₀ - x₀ ∈ ball (0 : ℂ) σ⁻¹ by simpa using hlt))
    exact h1.comp ζ₀ (differentiableAt_id.sub_const _)
  have hev : sokalB f c R =ᶠ[𝓝 ζ₀]
      fun ζ => borelTransform (fun n => sokalD f c R n x₀) (ζ - x₀) := by
    have hV : ball (x₀ : ℂ) σ⁻¹ ∩ borelStrip σ⁻¹ ∈ 𝓝 ζ₀ :=
      (isOpen_ball.inter (isOpen_borelStrip _)).mem_nhds
        ⟨by simpa [mem_ball, dist_eq_norm] using hlt, hζ₀⟩
    filter_upwards [hV] with ζ hζ
    exact h.B_local hσ hR hζ.2 hx₀0 (by simpa [mem_ball, dist_eq_norm] using hζ.1)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

theorem B_hasSum (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) σ⁻¹) :
    HasSum (fun n => c n * ζ ^ n / (n.factorial : ℂ)) (sokalB f c R ζ) := by
  have h1 := h.B_local hσ hR (ball_subset_borelStrip _ hζ) le_rfl
    (by simpa using hζ)
  have hc : (fun n => sokalD f c R n 0) = c := funext (h.D_zero hR)
  rw [h1, ofReal_zero, sub_zero, hc]
  exact hasSum_borelTransform hσ (h.coeff_bound hR) (by simpa using hζ)

theorem B_bound (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) {σ' : ℝ}
    (hσ' : σ < σ') {ζ : ℂ} (hζ : ζ ∈ borelStrip σ'⁻¹) :
    ‖sokalB f c R ζ‖ ≤ (A / (1 - σ / σ') + A * σ * R / 2 / (1 - σ / σ') ^ 2) *
      Real.exp (‖ζ‖ / R) := by
  have hA := h.A_nonneg hR
  have hσ'0 : 0 < σ' := hσ.trans hσ'
  set x := max ζ.re 0 with hx
  set u := ζ - (x : ℂ) with hu
  have hlt : ‖u‖ < σ'⁻¹ := norm_sub_max_re_lt hζ
  have hlt' : ‖u‖ < σ⁻¹ := hlt.trans (inv_strictAnti₀ hσ hσ')
  have h1 := norm_borelTransform_le_lin hσ (fun n => h.D_bound hR n (le_max_right ζ.re 0)) hlt'
  change ‖borelTransform _ u‖ ≤ _
  refine h1.trans ?_
  set q := σ / σ' with hq
  have hq1 : q < 1 := by rw [hq, div_lt_one hσ'0]; exact hσ'
  have hσu : σ * ‖u‖ ≤ q := by
    rw [hq, le_div_iff₀ hσ'0]
    have := mul_le_mul_of_nonneg_left hlt.le hσ.le
    calc σ * ‖u‖ * σ' = σ' * (σ * ‖u‖) := by ring
      _ ≤ σ' * (σ * σ'⁻¹) := by gcongr
      _ = σ := by field_simp
  have hd1 : 0 < 1 - q := by linarith
  have hd2 : 1 - q ≤ 1 - σ * ‖u‖ := by linarith
  have hE : Real.exp (x / R) ≤ Real.exp (‖ζ‖ / R) := by
    gcongr; exact max_re_le_norm ζ
  have hE1 : 1 ≤ Real.exp (‖ζ‖ / R) := Real.one_le_exp (by positivity)
  have t1 : A / (1 - σ * ‖u‖) ≤ A / (1 - q) * Real.exp (‖ζ‖ / R) := by
    calc A / (1 - σ * ‖u‖) ≤ A / (1 - q) := div_le_div_of_nonneg_left hA hd1 hd2
      _ ≤ A / (1 - q) * Real.exp (‖ζ‖ / R) := le_mul_of_one_le_right (by positivity) hE1
  have t2 : A * σ * R / 2 * Real.exp (x / R) / (1 - σ * ‖u‖) ^ 2 ≤
      A * σ * R / 2 / (1 - q) ^ 2 * Real.exp (‖ζ‖ / R) := by
    calc A * σ * R / 2 * Real.exp (x / R) / (1 - σ * ‖u‖) ^ 2
        ≤ A * σ * R / 2 * Real.exp (‖ζ‖ / R) / (1 - q) ^ 2 := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
          exact pow_le_pow_left₀ hd1.le hd2 2
      _ = _ := by ring
  linarith

lemma B_ofReal {t : ℝ} (ht : 0 ≤ t) :
    sokalB f c R t = sokalD f c R 0 t := by
  simp only [sokalB, ofReal_re, max_eq_left ht, sub_self]
  exact borelTransform_zero _

/-- **The Laplace identity** `f(z) = (1/z)∫₀^∞ e^{−t/z}B(t) dt`. -/
theorem B_laplace (h : GevreyAsymp f c A σ R) (hR : 0 < R) {z : ℂ} (hz : z ∈ borelDisc R) :
    IntegrableOn (fun t : ℝ => cexp (-(t / z)) * sokalB f c R t) (Ioi 0) ∧
      f z = z⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(t / z)) * sokalB f c R t := by
  have hb := one_div_pos_R hR
  set s := z⁻¹ with hsdef
  have hs : 1 / R < s.re := hz
  have hs0 : 0 < s.re := lt_of_le_of_lt hb hs
  have hsne : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hs0; exact lt_irrefl _ hs0
  have ha : 1 / R < 2 / R := by gcongr; norm_num
  have hG := h.lineDecay_H hR (m := 0) (N := 1) le_rfl
  obtain ⟨hgi, hGs⟩ := hG.laplace_lineInt hb hs ha
  have hci := (integrableOn_exp_mul_pow hs0 0).const_mul (c 0)
  have heq : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) → cexp (-(t / z)) * sokalB f c R t =
      c 0 * (cexp (-(s * t)) * (t : ℂ) ^ 0) +
        cexp (-(s * t)) * ((2 * π : ℂ)⁻¹ * lineInt (sokalH f c 0 1) t (2 / R)) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [B_ofReal ht0, h.D_eq hR 0 ht0 ha, div_eq_mul_inv, mul_comm (t : ℂ) z⁻¹]
    ring
  have hint : IntegrableOn (fun t : ℝ => c 0 * (cexp (-(s * t)) * (t : ℂ) ^ 0) +
      cexp (-(s * t)) * ((2 * π : ℂ)⁻¹ * lineInt (sokalH f c 0 1) t (2 / R))) (Ioi 0) :=
    hci.add hgi
  refine ⟨hint.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add hci hgi, integral_const_mul,
    integral_exp_mul_pow hs0 0, ← hGs]
  simp only [sokalH, sokalRem, pow_zero, Finset.range_one, Finset.sum_singleton, one_mul,
    Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, hsdef, inv_inv]
  have hz0 : z ≠ 0 := ne_zero_of_mem_borelDisc hR hz
  field_simp
  ring

end GevreyAsymp

/-- The constant `K = A/(1 − q) + AσR/(2(1 − q)²)`, `q = σ/σ'`, of the bound
`‖B(ζ)‖ ≤ K·e^{‖ζ‖/R}` on the strip of width `1/σ'`. -/
def sokalConst (A σ σ' R : ℝ) : ℝ :=
  A / (1 - σ / σ') + A * σ * R / 2 / (1 - σ / σ') ^ 2

/-- **The Nevanlinna–Sokal theorem**, for `f` with Gevrey asymptotics on `C_R`
(structure form). -/
theorem GevreyAsymp.borel_summable {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ}
    (h : GevreyAsymp f c A σ R) (hσ : 0 < σ) (hR : 0 < R) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (borelStrip σ⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k => c k * ζ ^ k / (k.factorial : ℂ)) (B ζ)) ∧
      (∀ σ' > σ, ∀ ζ ∈ borelStrip σ'⁻¹, ‖B ζ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ζ‖ / R)) ∧
      (∀ z ∈ borelDisc R, IntegrableOn (fun t : ℝ => cexp (-(t / z)) * B t) (Ioi 0) ∧
        f z = borelSum 0 B z) := by
  refine ⟨sokalB f c R, h.B_diff hσ hR, fun ζ hζ => h.B_hasSum hσ hR hζ,
    fun σ' hσ' ζ hζ => h.B_bound hσ hR hσ' hζ, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := h.B_laplace hR hz
  exact ⟨h1, by rw [borelSum, laplaceRay_zero]; exact h2⟩

/-- **The Nevanlinna–Sokal theorem** (Nevanlinna 1918; Sokal, J. Math. Phys. 21 (1980)). Let `f`
be holomorphic on `C_R = {Re(1/z) > 1/R}` with `f(z) = Σ_{k<N} cₖzᵏ + R_N(z)`,
`‖R_N(z)‖ ≤ A·σᴺ·N!·‖z‖ᴺ` for all `N` and `z ∈ C_R`. Then there is `B`, holomorphic on the
strip `{dist(ζ, [0, ∞)) < 1/σ}`, equal to `Σ cₖζᵏ/k!` on `‖ζ‖ < 1/σ`, with
`‖B(ζ)‖ ≤ K·e^{‖ζ‖/R}` on every narrower strip `{dist < 1/σ'}`, `σ' > σ`, where
`K = sokalConst A σ σ' R`, and `f(z) = (1/z)∫₀^∞ e^{−t/z}B(t) dt` (absolutely convergent)
for `z ∈ C_R`. -/
theorem nevanlinna_sokal {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (borelDisc R))
    (hrem : ∀ N : ℕ, ∀ z ∈ borelDisc R,
      ‖f z - ∑ k ∈ Finset.range N, c k * z ^ k‖ ≤ A * σ ^ N * N.factorial * ‖z‖ ^ N) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (borelStrip σ⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k => c k * ζ ^ k / (k.factorial : ℂ)) (B ζ)) ∧
      (∀ σ' > σ, ∀ ζ ∈ borelStrip σ'⁻¹, ‖B ζ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ζ‖ / R)) ∧
      (∀ z ∈ borelDisc R, IntegrableOn (fun t : ℝ => cexp (-(t / z)) * B t) (Ioi 0) ∧
        f z = borelSum 0 B z) :=
  GevreyAsymp.borel_summable ⟨hf, hrem⟩ hσ hR

/-- Under the hypotheses of `nevanlinna_sokal`, `‖cₖ‖ ≤ A·σᵏ·k!`, so the Borel transform
`Σ cₖζᵏ/k!` converges on `‖ζ‖ < 1/σ`. -/
theorem nevanlinna_sokal_coeff {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (borelDisc R))
    (hrem : ∀ N : ℕ, ∀ z ∈ borelDisc R,
      ‖f z - ∑ k ∈ Finset.range N, c k * z ^ k‖ ≤ A * σ ^ N * N.factorial * ‖z‖ ^ N)
    (k : ℕ) : ‖c k‖ ≤ A * σ ^ k * k.factorial :=
  GevreyAsymp.coeff_bound ⟨hf, hrem⟩ hR k

lemma norm_cexp_mul_I_mul (θ : ℝ) (x : ℂ) : ‖cexp (θ * I) * x‖ = ‖x‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma norm_cexp_neg_mul_I_mul (θ : ℝ) (x : ℂ) : ‖cexp (-(θ * I)) * x‖ = ‖x‖ := by
  rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma cexp_mul_I_mul_neg (θ : ℝ) : cexp (θ * I) * cexp (-(θ * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- **The Nevanlinna–Sokal theorem in direction `θ`**: for `f` holomorphic on `e^{iθ}C_R` with
Gevrey asymptotics there, the Borel transform continues to the rotated strip
`e^{iθ}{dist(ζ, [0, ∞)) < 1/σ}` with the exponential bounds, and `f` is its Borel sum along
`e^{iθ}[0, ∞)`: `f(x) = (1/x)∫₀^{∞e^{iθ}} e^{−ξ/x}B(ξ) dξ` for `x ∈ e^{iθ}C_R`. -/
theorem nevanlinna_sokal_rotated {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ} (θ : ℝ) (hσ : 0 < σ)
    (hR : 0 < R) (hf : DifferentiableOn ℂ f {x : ℂ | cexp (-(θ * I)) * x ∈ borelDisc R})
    (hrem : ∀ N : ℕ, ∀ x : ℂ, cexp (-(θ * I)) * x ∈ borelDisc R →
      ‖f x - ∑ k ∈ Finset.range N, c k * x ^ k‖ ≤ A * σ ^ N * N.factorial * ‖x‖ ^ N) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k => c k * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      (∀ σ' > σ, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
      (∀ x : ℂ, cexp (-(θ * I)) * x ∈ borelDisc R → f x = borelSum θ B x) := by
  set u := cexp (θ * I) with hu
  set v := cexp (-(θ * I)) with hv
  have huv : u * v = 1 := cexp_mul_I_mul_neg θ
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hnu : ∀ x, ‖u * x‖ = ‖x‖ := norm_cexp_mul_I_mul θ
  have hnv : ∀ x, ‖v * x‖ = ‖x‖ := norm_cexp_neg_mul_I_mul θ
  have hG : GevreyAsymp (fun z => f (u * z)) (fun k => c k * u ^ k) A σ R := by
    refine ⟨?_, fun N z hz => ?_⟩
    · refine hf.comp ((differentiable_id.const_mul u).differentiableOn) fun z hz => ?_
      change v * (u * z) ∈ borelDisc R
      rwa [← mul_assoc, hvu, one_mul]
    · have h1 := hrem N (u * z) (by rwa [← mul_assoc, hvu,
        one_mul])
      rw [hnu] at h1
      convert h1 using 3
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
  obtain ⟨B₀, hd, hs, hb, hl⟩ := hG.borel_summable hσ hR
  refine ⟨fun ξ => B₀ (v * ξ), ?_, ?_, ?_, ?_⟩
  · exact hd.comp ((differentiable_id.const_mul v).differentiableOn) fun ξ hξ => hξ
  · intro ξ hξ
    have hvξ : v * ξ ∈ ball (0 : ℂ) σ⁻¹ := by
      rw [mem_ball_zero_iff, hnv]; exact mem_ball_zero_iff.1 hξ
    have h1 := hs (v * ξ) hvξ
    convert h1 using 1
    funext k
    rw [mul_pow, ← mul_assoc, mul_assoc (c k) (u ^ k), ← mul_pow, huv, one_pow, mul_one]
  · intro σ' hσ' ξ hξ
    have := hb σ' hσ' (v * ξ) hξ
    rwa [hnv] at this
  · intro x hx
    have h1 := (hl (v * x) hx).2
    have e1 : u * (v * x) = x := by rw [← mul_assoc, huv, one_mul]
    simp only [e1] at h1
    rw [h1, borelSum, borelSum, laplaceRay_zero, laplaceRay]
    change (v * x)⁻¹ * _ = x⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(u * t / x)) * B₀ (v * (u * t)) * u
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hx; exact ne_zero_of_mem_borelDisc hR hx rfl
    have hv0 : v ≠ 0 := Complex.exp_ne_zero _
    rw [integral_mul_const]
    have hu' : v⁻¹ = u := by rw [inv_eq_of_mul_eq_one_right hvu]
    have e : ∀ t : ℝ, cexp (-(u * t / x)) * B₀ (v * (u * t)) = cexp (-(t / (v * x))) * B₀ t := by
      intro t
      have e2 : v * (u * t) = t := by rw [← mul_assoc, hvu, one_mul]
      have e3 : u * (t : ℂ) / x = t / (v * x) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, hu']; ring
      rw [e2, e3]
    simp_rw [e]
    rw [mul_inv, hu']
    ring

/-- **Watson–Nevanlinna uniqueness**: two functions on `C_R` with Gevrey asymptotics to the same
series coincide on `C_R`. -/
theorem GevreyAsymp.eqOn {f g : ℂ → ℂ} {c : ℕ → ℂ} {A₁ σ₁ A₂ σ₂ R : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hR : 0 < R) (hf : GevreyAsymp f c A₁ σ₁ R) (hg : GevreyAsymp g c A₂ σ₂ R) :
    EqOn f g (borelDisc R) := by
  set σ := max σ₁ σ₂ with hσdef
  have hσ : 0 < σ := lt_max_of_lt_left hσ₁
  have hA₁ := hf.A_nonneg hR
  have hA₂ := hg.A_nonneg hR
  have hh : GevreyAsymp (fun z => f z - g z) (fun _ => 0) (A₁ + A₂) σ R := by
    refine ⟨hf.diff.sub hg.diff, fun N z hz => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    have e : f z - g z = (f z - ∑ k ∈ Finset.range N, c k * z ^ k) -
        (g z - ∑ k ∈ Finset.range N, c k * z ^ k) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hf.rem N z hz
    have h2 := hg.rem N z hz
    have hX : 0 ≤ (N.factorial : ℝ) * ‖z‖ ^ N := by positivity
    have s1 : σ₁ ^ N ≤ σ ^ N := pow_le_pow_left₀ hσ₁.le (le_max_left _ _) N
    have s2 : σ₂ ^ N ≤ σ ^ N := pow_le_pow_left₀ hσ₂.le (le_max_right _ _) N
    calc ‖f z - ∑ k ∈ Finset.range N, c k * z ^ k‖ + ‖g z - ∑ k ∈ Finset.range N, c k * z ^ k‖
        ≤ A₁ * σ₁ ^ N * N.factorial * ‖z‖ ^ N + A₂ * σ₂ ^ N * N.factorial * ‖z‖ ^ N :=
          add_le_add h1 h2
      _ = A₁ * σ₁ ^ N * (N.factorial * ‖z‖ ^ N) + A₂ * σ₂ ^ N * (N.factorial * ‖z‖ ^ N) := by
          ring
      _ ≤ A₁ * σ ^ N * (N.factorial * ‖z‖ ^ N) + A₂ * σ ^ N * (N.factorial * ‖z‖ ^ N) := by
          gcongr
      _ = (A₁ + A₂) * σ ^ N * N.factorial * ‖z‖ ^ N := by ring
  obtain ⟨B, hd, hs, -, hl⟩ := hh.borel_summable hσ hR
  have hB0 : EqOn B 0 (borelStrip σ⁻¹) := by
    refine (hd.analyticOnNhd (isOpen_borelStrip _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_borelStrip _).isPreconnected (ball_subset_borelStrip _ (mem_ball_self
        (inv_pos.2 hσ))) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (inv_pos.2 hσ))] with ζ hζ
    have := hs ζ hζ
    simp only [zero_mul, zero_div] at this
    exact (hasSum_zero.unique this).symm
  intro z hz
  have h1 := (hl z hz).2
  rw [borelSum, laplaceRay_zero] at h1
  have h2 : ∫ t in Ioi (0 : ℝ), cexp (-(t / z)) * B t = 0 := by
    rw [← integral_zero ℝ ℂ]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hB0 ⟨t, le_of_lt ht, by simpa using inv_pos.2 hσ⟩, Pi.zero_apply, mul_zero]
  rw [h2, mul_zero] at h1
  exact sub_eq_zero.1 h1

end QSeries.Borel
