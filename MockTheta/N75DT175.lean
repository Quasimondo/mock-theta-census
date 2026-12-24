module

public import MockTheta.N60CP170
public import QSeries.Analytic.AltRectSum
import Mathlib.Tactic

/-!
# v176 Theorem 175: the alternating sum over `m` with the factor `(−q)_m`

With `q = e^{−t}`, `P(s) = (−q; q)_∞/(−q^{s+1}; q)_∞` (`n57_P`, Lemma P170 of v176),
`g_n(s) = q^{(as²+ds)/2+bns}·P(s)` (`n75_d_g`), `I_n = Σ_{m≥0} (−1)^m g_n(m)` (`n75_d_I`),
`θ₀ = π/(a + ½)`, `τ₀ = θ₀/t` and `L_n = ½∫_{−τ₀}^{τ₀} g_n(−½ + iτ)/cosh(πτ) dτ` (`n75_d_L`),
`G(u; v) = −au²/2 − bvu + B(u)`, `M(v) = sup_{u≥0} G(u; v)` (`n75_d_G`, `n75_d_M`).

The proof is the text's: `Σ_{m≤K} (−1)^m g_n(m)` is the boundary integral of
`g_n(s)/(2i·sin πs)` over `[−½, K + ½] × [−τ₀, τ₀]` (`QSeries.Analytic.alt_sum_eq_rectInt`); the
left side is `L_n`, the right side tends to `0`, and the horizontal sides are bounded by
Lemma P170 (b) and `B(u) ≤ u·log 2`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-! ### Definitions -/

/-- `g_n(s) = q^{(as²+ds)/2+bns}·P(s)` with `q^w = e^{−tw}`. -/
def n75_d_g (a b d t : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  cexp (-(t * ((a * s ^ 2 + d * s) / 2 + b * n * s))) * n57_P t s

/-- `I_n = Σ_{m≥0} (−1)^m g_n(m)`. -/
def n75_d_I (a b d t : ℝ) (n : ℕ) : ℂ := ∑' m : ℕ, (-1) ^ m * n75_d_g a b d t n m

/-- `θ₀ = π/(a + ½)`. -/
def n75_d_th0 (a : ℝ) : ℝ := π / (a + 1 / 2)

/-- `L_n = ½∫_{−τ₀}^{τ₀} g_n(−½ + iτ)/cosh(πτ) dτ`, `τ₀ = θ₀/t`. -/
def n75_d_L (a b d t : ℝ) (n : ℕ) : ℂ :=
  (1 / 2) * ∫ τ : ℝ in (-(n75_d_th0 a / t))..(n75_d_th0 a / t),
    n75_d_g a b d t n (((-1 / 2 : ℝ) : ℂ) + τ * I) / (Real.cosh (π * τ) : ℂ)

/-- `G(u; v) = −au²/2 − bvu + B(u)`. -/
def n75_d_G (a b u v : ℝ) : ℝ := -(a * u ^ 2 / 2) - b * v * u + n60c_B u

/-- `M(v) = sup_{u≥0} G(u; v)`. -/
def n75_d_M (a b v : ℝ) : ℝ := ⨆ u : Ici (0 : ℝ), n75_d_G a b u v

/-! ### `B(u) ≤ u·log 2` and the function `G` -/

lemma n75_d_B_le {u : ℝ} (hu : 0 ≤ u) : n60c_B u ≤ u * Real.log 2 := by
  have hmono : MonotoneOn (fun u ↦ u * Real.log 2 - n60c_B u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuousOn_id.mul continuousOn_const).sub n60c_continuousOn_B
    · intro x hx
      rw [interior_Ici] at hx
      exact (((hasDerivAt_id x).mul_const (Real.log 2)).sub
        (n60c_hasDerivAt_B hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun u ↦ u * Real.log 2 - n60c_B u) (1 * Real.log 2 - n60c_h x) x :=
        ((hasDerivAt_id x).mul_const (Real.log 2)).sub (n60c_hasDerivAt_B hx)
      rw [hd.deriv]
      have := n60c_h_le_log_two (le_of_lt hx)
      linarith
  have := hmono (Set.mem_Ici.2 le_rfl) hu hu
  simp only [zero_mul, n60c_B_zero, sub_zero] at this
  linarith

lemma n75_d_G_le {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    n75_d_G a b u v ≤ -(a * u ^ 2 / 2) + (|b| * v + Real.log 2) * u := by
  have h1 := n75_d_B_le hu
  have h2 : -(b * v * u) ≤ |b| * v * u := by
    have := neg_abs_le b
    have : -(b * v * u) = (-b) * (v * u) := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_right (neg_le_abs b) (by positivity)
  unfold n75_d_G; nlinarith

lemma n75_d_G_bdd {a b v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    BddAbove (range fun u : Ici (0 : ℝ) ↦ n75_d_G a b u v) := by
  refine ⟨(|b| * v + Real.log 2) ^ 2 / (2 * a), ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have h := n75_d_G_le (a := a) (b := b) hu hv
  simp only
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * u - (|b| * v + Real.log 2))]

lemma n75_d_G_le_M {a b u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    n75_d_G a b u v ≤ n75_d_M a b v :=
  le_ciSup (f := fun u : Ici (0 : ℝ) ↦ n75_d_G a b u v) (n75_d_G_bdd ha hv) ⟨u, hu⟩

lemma n75_d_M_nonneg {a b v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) : 0 ≤ n75_d_M a b v := by
  have := n75_d_G_le_M (b := b) ha le_rfl hv
  simpa [n75_d_G, n60c_B_zero] using this

/-- `R(v) = 2(|b|v + log 2 + |d| + 1)/a`. -/
def n75_d_R (a b d v : ℝ) : ℝ := 2 * (|b| * v + Real.log 2 + |d| + 1) / a

lemma n75_d_R_pos {a b d v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) : 0 < n75_d_R a b d v := by
  unfold n75_d_R
  have := Real.log_pos one_lt_two
  positivity

/-- For `u ≥ R(v)`: `G(u; v) ≤ −(|d| + 1)u`. -/
lemma n75_d_G_far {a b d u v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hu : n75_d_R a b d v ≤ u) :
    n75_d_G a b u v ≤ -((|d| + 1) * u) := by
  have hu0 : 0 ≤ u := (n75_d_R_pos (d := d) (b := b) ha hv).le.trans hu
  have h := n75_d_G_le (a := a) (b := b) hu0 hv
  have h2 : |b| * v + Real.log 2 + |d| + 1 ≤ a * u / 2 := by
    unfold n75_d_R at hu
    rw [div_le_iff₀ ha] at hu; linarith
  nlinarith

/-- For `u ≥ R(v)` and `0 < t ≤ 1`: `G(u; v)/t + |d|u/2 ≤ −u/t`. -/
lemma n75_d_G_far_t {a b d u v t : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hu : n75_d_R a b d v ≤ u)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    n75_d_G a b u v / t + |d| * u / 2 ≤ -(u / t) := by
  have hu0 : 0 ≤ u := (n75_d_R_pos (d := d) (b := b) ha hv).le.trans hu
  have h := n75_d_G_far (d := d) ha hv hu
  rw [div_add' _ _ _ ht.ne', div_le_iff₀ ht, neg_mul, div_mul_cancel₀ _ ht.ne']
  have : |d| * u / 2 * t ≤ |d| * u := by
    have : 0 ≤ |d| * u := by positivity
    nlinarith
  linarith

/-! ### Bounds for `g_n` -/

lemma n75_d_th0_pos {a : ℝ} (ha : 1 ≤ a) : 0 < n75_d_th0 a := by
  unfold n75_d_th0; have := Real.pi_pos; positivity

lemma n75_d_th0_lt_pi {a : ℝ} (ha : 1 ≤ a) : n75_d_th0 a < π := by
  unfold n75_d_th0
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- The constant of Lemma P170 (b) at `θ₁ = θ₀`. -/
def n75_d_CP (a : ℝ) : ℝ := 2 * Real.exp (n60c_K (n75_d_th0 a) / 2)

lemma n75_d_CP_pos (a : ℝ) : 0 < n75_d_CP a := by unfold n75_d_CP; positivity

lemma n75_d_norm_cexp_g (a b d t : ℝ) (n : ℕ) (s : ℂ) :
    ‖cexp (-(t * ((a * s ^ 2 + d * s) / 2 + b * n * s)))‖ =
      Real.exp (-(t * ((a * (s.re ^ 2 - s.im ^ 2) + d * s.re) / 2 + b * n * s.re))) := by
  rw [Complex.norm_exp]; congr 1
  simp [sq, Complex.mul_re, Complex.mul_im]

/-- `|g_n(s)| ≤ C_P·|q^{…}|·e^{(B(u⁺)+θ²/4)/t}` (Lemma P170 (b)). -/
lemma n75_d_norm_g_le {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (n : ℕ) {s : ℂ}
    (hσ : -1 / 2 ≤ s.re) (hθ : t * |s.im| ≤ n75_d_th0 a) :
    ‖n75_d_g a b d t n s‖ ≤ n75_d_CP a *
      Real.exp (-(t * ((a * (s.re ^ 2 - s.im ^ 2) + d * s.re) / 2 + b * n * s.re)) +
        (n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t) := by
  rw [n75_d_g, norm_mul, n75_d_norm_cexp_g, Real.exp_add]
  have h := n60c_P_bound (n75_d_th0_lt_pi ha) ht hσ hθ
  rw [n75_d_CP]
  calc _ ≤ Real.exp (-(t * ((a * (s.re ^ 2 - s.im ^ 2) + d * s.re) / 2 + b * n * s.re))) *
        (2 * Real.exp (n60c_K (n75_d_th0 a) / 2) *
          Real.exp ((n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

/-- For `Re s ≥ 0`: `|g_n(s)| ≤ C_P·e^{(G(tσ; nt) + (a/2+¼)θ²)/t + |d|tσ/2}`. -/
lemma n75_d_norm_g_le_pos {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (n : ℕ) {s : ℂ}
    (hσ : 0 ≤ s.re) (hθ : t * |s.im| ≤ n75_d_th0 a) :
    ‖n75_d_g a b d t n s‖ ≤ n75_d_CP a * Real.exp ((n75_d_G a b (t * s.re) (n * t) +
      (a / 2 + 1 / 4) * (t * s.im) ^ 2) / t + |d| * (t * s.re) / 2) := by
  refine (n75_d_norm_g_le ha ht n (by linarith) hθ).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (n75_d_CP_pos a).le
  rw [max_eq_left (by positivity)]
  have hd : -(d * (t * s.re)) / 2 ≤ |d| * (t * s.re) / 2 := by
    have : -(d * (t * s.re)) ≤ |d| * (t * s.re) := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs d) (by positivity)
    linarith
  have e : -(t * ((a * (s.re ^ 2 - s.im ^ 2) + d * s.re) / 2 + b * n * s.re)) +
      (n60c_B (t * s.re) + (t * s.im) ^ 2 / 4) / t =
      (n75_d_G a b (t * s.re) (n * t) + (a / 2 + 1 / 4) * (t * s.im) ^ 2) / t +
        -(d * (t * s.re)) / 2 := by
    unfold n75_d_G; field_simp; ring
  rw [e]; linarith

/-- For `−½ ≤ Re s ≤ 0`: `|g_n(s)| ≤ C_P·e^{(a/2+¼)θ²/t + |b|nt/2 + |d|t/4}`. -/
lemma n75_d_norm_g_le_neg {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (n : ℕ) {s : ℂ}
    (hσ : -1 / 2 ≤ s.re) (hσ0 : s.re ≤ 0) (hθ : t * |s.im| ≤ n75_d_th0 a) :
    ‖n75_d_g a b d t n s‖ ≤ n75_d_CP a * Real.exp ((a / 2 + 1 / 4) * (t * s.im) ^ 2 / t +
      |b| * (n * t) / 2 + |d| * t / 4) := by
  refine (n75_d_norm_g_le ha ht n hσ hθ).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (n75_d_CP_pos a).le
  rw [max_eq_right (by nlinarith), n60c_B_zero]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have habs : |s.re| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : -(d * s.re) ≤ |d| / 2 := by
    calc -(d * s.re) ≤ |d * s.re| := neg_le_abs _
      _ = |d| * |s.re| := abs_mul _ _
      _ ≤ |d| * (1 / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg d)
      _ = |d| / 2 := by ring
  have h2 : -(b * n * s.re) ≤ |b| * n / 2 := by
    calc -(b * n * s.re) ≤ |b * n * s.re| := neg_le_abs _
      _ = |b| * n * |s.re| := by rw [abs_mul, abs_mul, abs_of_nonneg hn]
      _ ≤ |b| * n * (1 / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = |b| * n / 2 := by ring
  have e : (0 + (t * s.im) ^ 2 / 4) / t = t * s.im ^ 2 / 4 := by field_simp; ring
  have e2 : (a / 2 + 1 / 4) * (t * s.im) ^ 2 / t = t * (a * s.im ^ 2 / 2 + s.im ^ 2 / 4) := by
    field_simp
  rw [e, e2]
  have : 0 ≤ a * s.re ^ 2 := by nlinarith [sq_nonneg s.re]
  nlinarith

/-! ### Holomorphy and the contour identity -/

lemma n75_d_g_diffOn (a b d : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    DifferentiableOn ℂ (n75_d_g a b d t n) {s : ℂ | -1 < s.re} := by
  have hP := (n57_lemmaP170_ad.1 t ht).differentiableOn
  intro s hs
  exact ((by fun_prop : DifferentiableAt ℂ
    (fun s : ℂ ↦ cexp (-(t * ((a * s ^ 2 + d * s) / 2 + b * n * s)))) s).mul
    (hP.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs))
    ).differentiableWithinAt

lemma n75_d_g_contAt (a b d : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) {s : ℂ} (hs : -1 < s.re) :
    ContinuousAt (n75_d_g a b d t n) s :=
  ((n75_d_g_diffOn a b d ht n).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)).continuousAt

/-- A horizontal side `∫_{−½}^{K+½} g_n(x + iy)·A(x + iy) dx`. -/
def n75_d_hor (a b d t : ℝ) (n : ℕ) (y : ℝ) (K : ℕ) : ℂ :=
  ∫ x : ℝ in (-1 / 2)..((K : ℝ) + 1 / 2), n75_d_g a b d t n (x + y * I) * altKer (x + y * I)

/-- The right side `∫_{−τ₀}^{τ₀} g_n(K + ½ + iy)·A(K + ½ + iy) dy`. -/
def n75_d_right (a b d t : ℝ) (n : ℕ) (K : ℕ) : ℂ :=
  ∫ y : ℝ in (-(n75_d_th0 a / t))..(n75_d_th0 a / t),
    n75_d_g a b d t n ((((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) *
      altKer ((((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)

lemma n75_d_left (f : ℂ → ℂ) (T : ℝ) :
    -(I * ∫ y : ℝ in (-T)..T, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
        altKer (((-1 / 2 : ℝ) : ℂ) + y * I)) =
      (1 / 2) * ∫ y : ℝ in (-T)..T, f (((-1 / 2 : ℝ) : ℂ) + y * I) / (Real.cosh (π * y) : ℂ) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  congr 1; funext y
  rw [altKer_left]
  have hc : (Real.cosh (π * y) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  field_simp
  ring_nf; rw [I_sq]; ring

/-- **The contour identity.** `Σ_{m≤K} (−1)^m g_n(m) = (bottom) − (top) + i·(right) + L_n`. -/
lemma n75_d_sum_eq {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (n K : ℕ) :
    ∑ m ∈ Finset.range (K + 1), (-1) ^ m * n75_d_g a b d t n m =
      n75_d_hor a b d t n (-(n75_d_th0 a / t)) K - n75_d_hor a b d t n (n75_d_th0 a / t) K +
        I * n75_d_right a b d t n K + n75_d_L a b d t n := by
  have hτ : 0 < n75_d_th0 a / t := div_pos (n75_d_th0_pos ha) ht
  rw [alt_sum_eq_rectInt (U := {s : ℂ | -1 < s.re})
    (isOpen_lt continuous_const Complex.continuous_re) (n75_d_g_diffOn a b d ht n) hτ K
    (fun x h1 _ _ ↦ by simp only [mem_setOf_eq]; linarith)]
  rw [rectInt, n75_d_L, ← n75_d_left]
  simp only [n75_d_hor, n75_d_right]
  ring

/-! ### The kernel on the horizontal sides and the exponent -/

/-- `(a/2 + ¼)θ₀² − πθ₀ = −π²/(2a + 1)`. -/
lemma n75_d_th0_identity {a : ℝ} (ha : 1 ≤ a) :
    (a / 2 + 1 / 4) * n75_d_th0 a ^ 2 - π * n75_d_th0 a = -(π ^ 2 / (2 * a + 1)) := by
  unfold n75_d_th0
  have : a + 1 / 2 ≠ 0 := by linarith
  have : 2 * a + 1 ≠ 0 := by linarith
  field_simp; ring

/-- `K_c = 1/(1 − e^{−2πθ₀})`. -/
def n75_d_Kc (a : ℝ) : ℝ := 1 / (1 - Real.exp (-(2 * π * n75_d_th0 a)))

lemma n75_d_Kc_pos {a : ℝ} (ha : 1 ≤ a) : 0 < n75_d_Kc a := by
  unfold n75_d_Kc
  have := n75_d_th0_pos ha
  have : Real.exp (-(2 * π * n75_d_th0 a)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  exact div_pos one_pos (by linarith)

lemma n75_d_norm_altKer_hor {a t y : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1)
    (hy : |y| = n75_d_th0 a / t) (x : ℝ) :
    ‖altKer (x + y * I)‖ ≤ n75_d_Kc a * Real.exp (-(π * (n75_d_th0 a / t))) := by
  have h0 := n75_d_th0_pos ha
  have hy0 : y ≠ 0 := fun h ↦ by rw [h, abs_zero] at hy; exact (div_pos h0 ht).ne' hy.symm
  have h := norm_altKer_le (x := (x : ℂ) + y * I) (by simpa using hy0)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at h
  rw [hy] at h
  refine h.trans ?_
  rw [n75_d_Kc, div_eq_mul_one_div, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hle : n75_d_th0 a ≤ n75_d_th0 a / t := by rw [le_div_iff₀ ht]; nlinarith
  have h1 : Real.exp (-(2 * π * (n75_d_th0 a / t))) ≤ Real.exp (-(2 * π * n75_d_th0 a)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h2 : Real.exp (-(2 * π * n75_d_th0 a)) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- On a horizontal side, for `x ∈ [−½, 0]`. -/
lemma n75_d_hor_pt_neg {a b d t y : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ)
    (hy : |y| = n75_d_th0 a / t) {x : ℝ} (hx : -1 / 2 ≤ x) (hx0 : x ≤ 0) :
    ‖n75_d_g a b d t n (x + y * I) * altKer (x + y * I)‖ ≤
      n75_d_CP a * n75_d_Kc a * Real.exp (-(π ^ 2 / (2 * a + 1)) / t) *
        Real.exp (|b| * (n * t) / 2 + |d| / 4) := by
  have hθ : t * |((x : ℂ) + y * I).im| = n75_d_th0 a := by
    simp [hy]; field_simp
  have hg := n75_d_norm_g_le_neg (b := b) (d := d) ha ht n (s := (x : ℂ) + y * I)
    (by simpa using hx) (by simpa using hx0) hθ.le
  have hk := n75_d_norm_altKer_hor ha ht ht1 hy x
  rw [norm_mul]
  have him : (t * ((x : ℂ) + y * I).im) ^ 2 = n75_d_th0 a ^ 2 := by
    rw [← hθ, mul_pow, mul_pow, sq_abs]
  rw [him] at hg
  calc _ ≤ (n75_d_CP a * Real.exp ((a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t + |b| * (n * t) / 2 +
        |d| * t / 4)) * (n75_d_Kc a * Real.exp (-(π * (n75_d_th0 a / t)))) :=
        mul_le_mul hg hk (norm_nonneg _) (mul_nonneg (n75_d_CP_pos a).le (Real.exp_pos _).le)
    _ ≤ _ := by
      have e : (a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t + |b| * (n * t) / 2 + |d| * t / 4 +
          -(π * (n75_d_th0 a / t)) =
          -(π ^ 2 / (2 * a + 1)) / t + (|b| * (n * t) / 2 + |d| * t / 4) := by
        rw [← n75_d_th0_identity ha]; field_simp; ring
      have hdt : |d| * t / 4 ≤ |d| / 4 := by
        have := abs_nonneg d; nlinarith
      calc _ = n75_d_CP a * n75_d_Kc a * Real.exp ((a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t +
            |b| * (n * t) / 2 + |d| * t / 4 + -(π * (n75_d_th0 a / t))) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
        _ = n75_d_CP a * n75_d_Kc a * (Real.exp (-(π ^ 2 / (2 * a + 1)) / t) *
            Real.exp (|b| * (n * t) / 2 + |d| * t / 4)) := by rw [e, Real.exp_add]
        _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ?_
          have := n75_d_CP_pos a; have := n75_d_Kc_pos ha; positivity

/-- On a horizontal side, for `x ≥ 0`. -/
lemma n75_d_hor_pt_pos {a b d t y : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ)
    (hy : |y| = n75_d_th0 a / t) {x : ℝ} (hx : 0 ≤ x) :
    ‖n75_d_g a b d t n (x + y * I) * altKer (x + y * I)‖ ≤
      n75_d_CP a * n75_d_Kc a * Real.exp (-(π ^ 2 / (2 * a + 1)) / t) *
        Real.exp (n75_d_G a b (t * x) (n * t) / t + |d| * (t * x) / 2) := by
  have hθ : t * |((x : ℂ) + y * I).im| = n75_d_th0 a := by
    simp [hy]; field_simp
  have hg := n75_d_norm_g_le_pos (b := b) (d := d) ha ht n (s := (x : ℂ) + y * I)
    (by simpa using hx) hθ.le
  have hk := n75_d_norm_altKer_hor ha ht ht1 hy x
  rw [norm_mul]
  have him : (t * ((x : ℂ) + y * I).im) ^ 2 = n75_d_th0 a ^ 2 := by
    rw [← hθ, mul_pow, mul_pow, sq_abs]
  rw [him] at hg
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero] at hg
  calc _ ≤ (n75_d_CP a * Real.exp ((n75_d_G a b (t * x) (n * t) +
        (a / 2 + 1 / 4) * n75_d_th0 a ^ 2) / t + |d| * (t * x) / 2)) *
        (n75_d_Kc a * Real.exp (-(π * (n75_d_th0 a / t)))) :=
        mul_le_mul hg hk (norm_nonneg _) (mul_nonneg (n75_d_CP_pos a).le (Real.exp_pos _).le)
    _ = _ := by
      have e : (n75_d_G a b (t * x) (n * t) + (a / 2 + 1 / 4) * n75_d_th0 a ^ 2) / t +
          |d| * (t * x) / 2 + -(π * (n75_d_th0 a / t)) =
          -(π ^ 2 / (2 * a + 1)) / t + (n75_d_G a b (t * x) (n * t) / t + |d| * (t * x) / 2) := by
        rw [← n75_d_th0_identity ha]; field_simp; ring
      calc _ = n75_d_CP a * n75_d_Kc a * Real.exp ((n75_d_G a b (t * x) (n * t) +
            (a / 2 + 1 / 4) * n75_d_th0 a ^ 2) / t + |d| * (t * x) / 2 +
            -(π * (n75_d_th0 a / t))) := by rw [mul_mul_mul_comm, ← Real.exp_add]
        _ = _ := by rw [e, Real.exp_add]; ring

/-! ### The horizontal sides -/

lemma n75_d_hor_contAt (a b d : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) {y : ℝ} (hy0 : y ≠ 0) {x : ℝ}
    (hx : -1 / 2 ≤ x) :
    ContinuousAt (fun x : ℝ ↦ n75_d_g a b d t n (x + y * I) * altKer (x + y * I)) x := by
  have h1 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + y * I) x := by fun_prop
  have hg := n75_d_g_contAt a b d ht n (s := (x : ℂ) + y * I) (by simp; linarith)
  have hk : ContinuousAt altKer ((x : ℂ) + y * I) := by
    unfold altKer
    exact (by fun_prop : ContinuousAt (fun z : ℂ ↦ cexp (π * I * z)) _).mul
      (continuousAt_sumKer (ne_int_of_im_ne (by simpa using hy0)))
  exact (hg.comp (f := fun x : ℝ ↦ (x : ℂ) + y * I) h1).mul
    (hk.comp (f := fun x : ℝ ↦ (x : ℂ) + y * I) h1)

lemma n75_d_hor_intble (a b d : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) {y : ℝ} (hy0 : y ≠ 0) {α β : ℝ}
    (hα : -1 / 2 ≤ α) (hβ : -1 / 2 ≤ β) :
    IntervalIntegrable (fun x : ℝ ↦ n75_d_g a b d t n (x + y * I) * altKer (x + y * I))
      volume α β := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have : -1 / 2 ≤ x := by
    rcases le_total α β with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  exact (n75_d_hor_contAt a b d ht n hy0 this).continuousWithinAt

/-- **The horizontal sides.** For `|y| = τ₀` and `0 < t ≤ 1`:
`|∫_{−½}^{K+½} g_n(x + iy)A(x + iy) dx| ≤ C_P K_c e^{−π²/((2a+1)t)}·(e^{|b|v/2+|d|/4}/2 +
(R/t)e^{|d|R/2}e^{M(v)/t} + 1)`, `v = nt`, `R = R(v)`. -/
lemma n75_d_hor_bound {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n K : ℕ) {y : ℝ}
    (hy : |y| = n75_d_th0 a / t) :
    ‖n75_d_hor a b d t n y K‖ ≤ n75_d_CP a * n75_d_Kc a * Real.exp (-(π ^ 2 / (2 * a + 1)) / t) *
      (Real.exp (|b| * (n * t) / 2 + |d| / 4) / 2 +
        n75_d_R a b d (n * t) / t * Real.exp (|d| * n75_d_R a b d (n * t) / 2) *
          Real.exp (n75_d_M a b (n * t) / t) + 1) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hv : (0 : ℝ) ≤ n * t := by positivity
  have hy0 : y ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hy; exact (div_pos (n75_d_th0_pos ha) ht).ne' hy.symm
  set A := n75_d_CP a * n75_d_Kc a * Real.exp (-(π ^ 2 / (2 * a + 1)) / t) with hA
  have hA0 : 0 ≤ A := by have := n75_d_CP_pos a; have := n75_d_Kc_pos ha; positivity
  set R := n75_d_R a b d (n * t) with hR
  set M := n75_d_M a b (n * t) with hM
  have hR0 : 0 < R := n75_d_R_pos ha0 hv
  set f := fun x : ℝ ↦ n75_d_g a b d t n (x + y * I) * altKer (x + y * I) with hf
  set Y := min ((K : ℝ) + 1 / 2) (R / t) with hY
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 / 2 := by positivity
  have hY0 : 0 ≤ Y := le_min hK0 (by positivity)
  have hYK : Y ≤ (K : ℝ) + 1 / 2 := min_le_left _ _
  have hYR : Y ≤ R / t := min_le_right _ _
  have i1 := n75_d_hor_intble a b d ht n hy0 (α := -1 / 2) (β := 0) le_rfl (by norm_num)
  have i2 := n75_d_hor_intble a b d ht n hy0 (α := 0) (β := Y) (by norm_num) (by linarith)
  have i3 := n75_d_hor_intble a b d ht n hy0 (α := Y) (β := (K : ℝ) + 1 / 2) (by linarith)
    (by linarith)
  have hsplit : n75_d_hor a b d t n y K = (∫ x in (-1 / 2 : ℝ)..0, f x) + (∫ x in (0 : ℝ)..Y, f x) +
      ∫ x in Y..((K : ℝ) + 1 / 2), f x := by
    rw [n75_d_hor, ← integral_add_adjacent_intervals i1 (i2.trans i3),
      ← integral_add_adjacent_intervals i2 i3]
    ring
  -- the three pieces
  have b1 : ‖∫ x in (-1 / 2 : ℝ)..0, f x‖ ≤ A * Real.exp (|b| * (n * t) / 2 + |d| / 4) / 2 := by
    have := norm_integral_le_of_norm_le_const (a := -1 / 2) (b := 0)
      (C := A * Real.exp (|b| * (n * t) / 2 + |d| / 4)) (f := f) (fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        exact n75_d_hor_pt_neg ha ht ht1 n hy (by linarith [hx.1]) hx.2)
    refine this.trans (le_of_eq ?_)
    norm_num; ring
  have b2 : ‖∫ x in (0 : ℝ)..Y, f x‖ ≤
      A * (Real.exp (M / t) * Real.exp (|d| * R / 2)) * (R / t) := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := Y)
      (C := A * (Real.exp (M / t) * Real.exp (|d| * R / 2))) (f := f) (fun x hx ↦ by
        rw [uIoc_of_le hY0] at hx
        have hx0 : 0 ≤ x := hx.1.le
        refine (n75_d_hor_pt_pos ha ht ht1 n hy hx0).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hA0
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : n75_d_G a b (t * x) (n * t) ≤ M := n75_d_G_le_M ha0 (by positivity) hv
        have h2 : t * x ≤ R := by
          have : x ≤ R / t := hx.2.trans hYR
          rwa [le_div_iff₀ ht, mul_comm] at this
        have h3 : n75_d_G a b (t * x) (n * t) / t ≤ M / t := div_le_div_of_nonneg_right h1 ht.le
        have h4 : |d| * (t * x) / 2 ≤ |d| * R / 2 := by
          have := abs_nonneg d; nlinarith
        linarith)
    refine this.trans ?_
    rw [sub_zero, abs_of_nonneg hY0]
    exact mul_le_mul_of_nonneg_left hYR (by positivity)
  have b3 : ‖∫ x in Y..((K : ℝ) + 1 / 2), f x‖ ≤ A := by
    have hint : IntervalIntegrable (fun x : ℝ ↦ A * Real.exp (-x)) volume Y ((K : ℝ) + 1 / 2) :=
      (by fun_prop : Continuous fun x : ℝ ↦ A * Real.exp (-x)).intervalIntegrable _ _
    have := intervalIntegral.norm_integral_le_of_norm_le hYK (f := f)
      (g := fun x ↦ A * Real.exp (-x)) (Eventually.of_forall fun x hx ↦ by
        have hxR : R / t ≤ x := by
          rcases le_total ((K : ℝ) + 1 / 2) (R / t) with h | h
          · rw [hY, min_eq_left h] at hx; linarith [hx.1, hx.2]
          · rw [hY, min_eq_right h] at hx; exact hx.1.le
        have hx0 : 0 ≤ x := hY0.trans hx.1.le
        refine (n75_d_hor_pt_pos ha ht ht1 n hy hx0).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
        have hRx : R ≤ t * x := by rwa [div_le_iff₀ ht, mul_comm] at hxR
        have := n75_d_G_far_t (d := d) (b := b) ha0 hv hRx ht ht1
        rw [mul_div_cancel_left₀ _ ht.ne'] at this
        exact this) hint
    refine this.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have e : ∫ x in Y..((K : ℝ) + 1 / 2), Real.exp (-x) =
        Real.exp (-Y) - Real.exp (-((K : ℝ) + 1 / 2)) := by
      rw [intervalIntegral.integral_comp_neg (fun x ↦ Real.exp x), integral_exp]
    rw [e]
    have h1 : Real.exp (-Y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-((K : ℝ) + 1 / 2))
    nlinarith
  rw [hsplit]
  calc _ ≤ ‖∫ x in (-1 / 2 : ℝ)..0, f x‖ + ‖∫ x in (0 : ℝ)..Y, f x‖ +
        ‖∫ x in Y..((K : ℝ) + 1 / 2), f x‖ := norm_add₃_le
    _ ≤ A * Real.exp (|b| * (n * t) / 2 + |d| / 4) / 2 +
        A * (Real.exp (M / t) * Real.exp (|d| * R / 2)) * (R / t) + A := by gcongr
    _ = _ := by ring

/-! ### The right side and the summability of `I_n` -/

lemma n75_d_right_bound {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (n K : ℕ) :
    ‖n75_d_right a b d t n K‖ ≤
      n75_d_CP a * Real.exp ((n75_d_G a b (t * ((K : ℝ) + 1 / 2)) (n * t) +
      (a / 2 + 1 / 4) * n75_d_th0 a ^ 2) / t + |d| * (t * ((K : ℝ) + 1 / 2)) / 2) *
      |n75_d_th0 a / t - -(n75_d_th0 a / t)| := by
  refine norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  have h0 := n75_d_th0_pos ha
  have hy' : |y| ≤ n75_d_th0 a / t := by
    rw [uIoc_of_le (by linarith [div_pos h0 ht])] at hy
    exact abs_le.2 ⟨hy.1.le, hy.2⟩
  have hθ : t * |((((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I).im| ≤ n75_d_th0 a := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    rwa [le_div_iff₀ ht, mul_comm] at hy'
  have hg := n75_d_norm_g_le_pos (b := b) (d := d) ha ht n
    (s := (((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) (by simp; positivity) hθ
  have hk := norm_altKer_le_one_of_re_half (x := (((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) (k := K)
    (by simp)
  rw [norm_mul]
  calc _ ≤ ‖n75_d_g a b d t n ((((K : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)‖ * 1 :=
        mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one]
      refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (n75_d_CP_pos a).le)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      have : (t * y) ^ 2 ≤ n75_d_th0 a ^ 2 := by
        have h1 : |t * y| ≤ n75_d_th0 a := by rw [abs_mul, abs_of_pos ht]; exact hθ.trans' (by simp)
        nlinarith [sq_abs (t * y), abs_nonneg (t * y)]
      have : (a / 2 + 1 / 4) * (t * y) ^ 2 ≤ (a / 2 + 1 / 4) * n75_d_th0 a ^ 2 :=
        mul_le_mul_of_nonneg_left this (by linarith)
      have := div_le_div_of_nonneg_right (add_le_add_right this (n75_d_G a b (t * ((K : ℝ) + 1 / 2))
        (n * t))) ht.le
      linarith

lemma n75_d_right_tendsto {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    Tendsto (fun K : ℕ ↦ ‖n75_d_right a b d t n K‖) atTop (𝓝 0) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hv : (0 : ℝ) ≤ n * t := by positivity
  set c := n75_d_CP a * Real.exp ((a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t) *
    |n75_d_th0 a / t - -(n75_d_th0 a / t)| with hc
  have hlim : Tendsto (fun K : ℕ ↦ c * Real.exp (-((K : ℝ) + 1 / 2))) atTop (𝓝 0) := by
    have : Tendsto (fun K : ℕ ↦ Real.exp (-((K : ℝ) + 1 / 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using this.const_mul c
  refine squeeze_zero' (Eventually.of_forall fun K ↦ norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ K : ℕ in atTop, n75_d_R a b d (n * t) / t ≤ (K : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev] with K hK
  refine (n75_d_right_bound ha ht n K).trans ?_
  have hRu : n75_d_R a b d (n * t) ≤ t * ((K : ℝ) + 1 / 2) := by
    rw [div_le_iff₀ ht] at hK; nlinarith
  have h := n75_d_G_far_t (d := d) (b := b) ha0 hv hRu ht ht1
  rw [mul_div_cancel_left₀ _ ht.ne'] at h
  rw [hc]
  have e : (n75_d_G a b (t * ((K : ℝ) + 1 / 2)) (n * t) + (a / 2 + 1 / 4) * n75_d_th0 a ^ 2) / t +
      |d| * (t * ((K : ℝ) + 1 / 2)) / 2 = (a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t +
      (n75_d_G a b (t * ((K : ℝ) + 1 / 2)) (n * t) / t + |d| * (t * ((K : ℝ) + 1 / 2)) / 2) := by
    ring
  rw [e, Real.exp_add]
  have hx := Real.exp_le_exp.2 h
  have h0 : 0 ≤ n75_d_CP a * Real.exp ((a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t) :=
    mul_nonneg (n75_d_CP_pos a).le (Real.exp_pos _).le
  calc _ = n75_d_CP a * Real.exp ((a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t) *
        Real.exp (n75_d_G a b (t * ((K : ℝ) + 1 / 2)) (n * t) / t +
          |d| * (t * ((K : ℝ) + 1 / 2)) / 2) * |n75_d_th0 a / t - -(n75_d_th0 a / t)| := by ring
    _ ≤ n75_d_CP a * Real.exp ((a / 2 + 1 / 4) * n75_d_th0 a ^ 2 / t) *
        Real.exp (-((K : ℝ) + 1 / 2)) * |n75_d_th0 a / t - -(n75_d_th0 a / t)| := by gcongr
    _ = _ := by ring

/-- `I_n` converges absolutely. -/
lemma n75_d_summable {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ m * n75_d_g a b d t n m := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hv : (0 : ℝ) ≤ n * t := by positivity
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_exp_neg_nat).mul_left (n75_d_CP a)) ?_
  have hev : ∀ᶠ m : ℕ in atTop, n75_d_R a b d (n * t) / t ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev] with m hm
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hg := n75_d_norm_g_le_pos (b := b) (d := d) ha ht n (s := (m : ℂ)) (by simp)
    (by simp only [natCast_im, abs_zero, mul_zero]; exact (n75_d_th0_pos ha).le)
  simp only [natCast_re, natCast_im, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (n75_d_CP_pos a).le)
  have hRu : n75_d_R a b d (n * t) ≤ t * m := by rw [div_le_iff₀ ht] at hm; linarith
  have h := n75_d_G_far_t (d := d) (b := b) ha0 hv hRu ht ht1
  rwa [mul_div_cancel_left₀ _ ht.ne'] at h

/-! ### The bound for `T_n = I_n − L_n` -/

lemma n75_d_IL_le_two_hor {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    ‖n75_d_I a b d t n - n75_d_L a b d t n‖ ≤ 2 * (n75_d_CP a * n75_d_Kc a *
      Real.exp (-(π ^ 2 / (2 * a + 1)) / t) *
      (Real.exp (|b| * (n * t) / 2 + |d| / 4) / 2 +
        n75_d_R a b d (n * t) / t * Real.exp (|d| * n75_d_R a b d (n * t) / 2) *
          Real.exp (n75_d_M a b (n * t) / t) + 1)) := by
  set H := n75_d_CP a * n75_d_Kc a * Real.exp (-(π ^ 2 / (2 * a + 1)) / t) *
      (Real.exp (|b| * (n * t) / 2 + |d| / 4) / 2 +
        n75_d_R a b d (n * t) / t * Real.exp (|d| * n75_d_R a b d (n * t) / 2) *
          Real.exp (n75_d_M a b (n * t) / t) + 1) with hH
  have hτ : |n75_d_th0 a / t| = n75_d_th0 a / t := abs_of_pos (div_pos (n75_d_th0_pos ha) ht)
  have hτ' : |-(n75_d_th0 a / t)| = n75_d_th0 a / t := by rw [abs_neg, hτ]
  have hS : Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (K + 1), (-1 : ℂ) ^ m * n75_d_g a b d t n m)
      atTop (𝓝 (n75_d_I a b d t n)) :=
    ((n75_d_summable ha ht ht1 n).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun K : ℕ ↦ ‖∑ m ∈ Finset.range (K + 1), (-1 : ℂ) ^ m * n75_d_g a b d t n m -
      n75_d_L a b d t n‖) atTop (𝓝 ‖n75_d_I a b d t n - n75_d_L a b d t n‖) :=
    (hS.sub_const _).norm
  have h2 : Tendsto (fun K : ℕ ↦ 2 * H + ‖n75_d_right a b d t n K‖) atTop (𝓝 (2 * H)) := by
    simpa using (n75_d_right_tendsto (b := b) (d := d) ha ht ht1 n).const_add (2 * H)
  refine le_of_tendsto_of_tendsto' h1 h2 fun K ↦ ?_
  rw [n75_d_sum_eq ha ht n K, add_sub_cancel_right]
  have b1 := n75_d_hor_bound (b := b) (d := d) ha ht ht1 n K hτ'
  have b2 := n75_d_hor_bound (b := b) (d := d) ha ht ht1 n K hτ
  calc _ ≤ ‖n75_d_hor a b d t n (-(n75_d_th0 a / t)) K‖ +
        ‖n75_d_hor a b d t n (n75_d_th0 a / t) K‖ +
        ‖I * n75_d_right a b d t n K‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr; exact norm_sub_le _ _
    _ ≤ H + H + ‖n75_d_right a b d t n K‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]; gcongr
    _ = _ := by ring

/-- **The bound for `T_n`** with explicit constants:
`|I_n − L_n| ≤ (C/t)·e^{C₁v}·e^{(M(v) − π²/(2a+1))/t}`, `v = nt`, for `0 < t ≤ 1`. -/
lemma n75_d_T_bound {a : ℝ} (b d : ℝ) (ha : 1 ≤ a) : ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      ‖n75_d_I a b d t n - n75_d_L a b d t n‖ ≤
        C / t * Real.exp (C₁ * (n * t)) *
          Real.exp ((n75_d_M a b (n * t) - π ^ 2 / (2 * a + 1)) / t) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hl2 := Real.log_pos one_lt_two
  set c := Real.log 2 + |d| + 1 with hc
  have hc1 : 1 ≤ c := by have := abs_nonneg d; linarith
  set C₁ := |b| + |d| * |b| / a + 1 with hC₁
  set Z := Real.exp (|d| / 4) / 2 + 2 * c / a * Real.exp (|d| * c / a) + 1 with hZ
  have hZ0 : 0 < Z := by positivity
  have hCP := n75_d_CP_pos a
  have hKc := n75_d_Kc_pos ha
  refine ⟨2 * n75_d_CP a * n75_d_Kc a * Z, C₁, by positivity, by positivity, fun t ht ht1 n ↦ ?_⟩
  refine (n75_d_IL_le_two_hor (b := b) (d := d) ha ht ht1 n).trans ?_
  set v : ℝ := n * t with hv
  have hv0 : 0 ≤ v := by positivity
  set R := n75_d_R a b d v with hR
  set M := n75_d_M a b v with hM
  have hM0 : 0 ≤ M := n75_d_M_nonneg ha0 hv0
  set E := Real.exp (-(π ^ 2 / (2 * a + 1)) / t) with hE
  set EM := Real.exp (M / t) with hEM
  have hEM1 : 1 ≤ EM := Real.one_le_exp (div_nonneg hM0 ht.le)
  have ht1' : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hEC : 1 ≤ Real.exp (C₁ * v) := Real.one_le_exp (by positivity)
  -- the three terms of the bracket
  have hX : Real.exp (|b| * v / 2 + |d| / 4) ≤ Real.exp (|d| / 4) * Real.exp (C₁ * v) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have : |b| * v / 2 ≤ C₁ * v := by
      have h1 : |b| / 2 ≤ C₁ := by
        have := abs_nonneg b; have : 0 ≤ |d| * |b| / a := by positivity
        linarith
      nlinarith
    linarith
  have hRY : R * Real.exp (|d| * R / 2) ≤ 2 * c / a * Real.exp (|d| * c / a) *
      Real.exp (C₁ * v) := by
    have hR1 : R ≤ 2 * c / a * Real.exp (|b| * v) := by
      rw [hR, n75_d_R]
      have h1 := Real.add_one_le_exp (|b| * v)
      have h2 : |b| * v + c ≤ c * Real.exp (|b| * v) := by
        have : 0 ≤ |b| * v := by positivity
        nlinarith
      rw [div_le_iff₀ ha0]
      have : 2 * c / a * Real.exp (|b| * v) * a = 2 * (c * Real.exp (|b| * v)) := by
        field_simp
      rw [this]; linarith
    have hY : Real.exp (|d| * R / 2) = Real.exp (|d| * c / a) * Real.exp (|d| * |b| * v / a) := by
      rw [← Real.exp_add]; congr 1; rw [hR, n75_d_R]; field_simp; ring
    rw [hY]
    calc R * (Real.exp (|d| * c / a) * Real.exp (|d| * |b| * v / a)) ≤
        (2 * c / a * Real.exp (|b| * v)) * (Real.exp (|d| * c / a) *
          Real.exp (|d| * |b| * v / a)) := by gcongr
      _ = 2 * c / a * Real.exp (|d| * c / a) * Real.exp (|b| * v + |d| * |b| * v / a) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          have : |d| * |b| * v / a = |d| * |b| / a * v := by ring
          rw [this]; nlinarith
  have hbr : Real.exp (|b| * v / 2 + |d| / 4) / 2 + R / t * Real.exp (|d| * R / 2) * EM + 1 ≤
      1 / t * EM * (Z * Real.exp (C₁ * v)) := by
    have hR0 : 0 < R := n75_d_R_pos ha0 hv0
    have e1 : Real.exp (|b| * v / 2 + |d| / 4) / 2 ≤
        1 / t * EM * (Real.exp (|d| / 4) / 2 * Real.exp (C₁ * v)) := by
      have : 1 ≤ 1 / t * EM := by nlinarith
      have h0 : 0 ≤ Real.exp (|d| / 4) / 2 * Real.exp (C₁ * v) := by positivity
      nlinarith
    have e2 : R / t * Real.exp (|d| * R / 2) * EM ≤
        1 / t * EM * (2 * c / a * Real.exp (|d| * c / a) * Real.exp (C₁ * v)) := by
      have : R / t * Real.exp (|d| * R / 2) * EM = 1 / t * EM * (R * Real.exp (|d| * R / 2)) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hRY (by positivity)
    have e3 : (1 : ℝ) ≤ 1 / t * EM * (1 * Real.exp (C₁ * v)) := by
      have : 1 ≤ 1 / t * EM := by nlinarith
      nlinarith
    calc _ ≤ 1 / t * EM * (Real.exp (|d| / 4) / 2 * Real.exp (C₁ * v)) +
        1 / t * EM * (2 * c / a * Real.exp (|d| * c / a) * Real.exp (C₁ * v)) +
        1 / t * EM * (1 * Real.exp (C₁ * v)) := by linarith
      _ = _ := by rw [hZ]; ring
  have hfin : EM * E = Real.exp ((M - π ^ 2 / (2 * a + 1)) / t) := by
    rw [hEM, hE, ← Real.exp_add]; congr 1; ring
  calc 2 * (n75_d_CP a * n75_d_Kc a * E * (Real.exp (|b| * v / 2 + |d| / 4) / 2 +
        R / t * Real.exp (|d| * R / 2) * EM + 1)) ≤
      2 * (n75_d_CP a * n75_d_Kc a * E * (1 / t * EM * (Z * Real.exp (C₁ * v)))) := by gcongr
    _ = 2 * n75_d_CP a * n75_d_Kc a * Z / t * Real.exp (C₁ * v) * (EM * E) := by ring
    _ = _ := by rw [hfin]

/-! ### `L_n`: the dominating function `cosh(3πτ/4)/cosh(πτ)` -/

/-- `D(τ) = cosh(3πτ/4)/cosh(πτ)`. -/
def n75_d_D (τ : ℝ) : ℝ := Real.cosh (3 * π / 4 * τ) / Real.cosh (π * τ)

lemma n75_d_D_integrable : Integrable n75_d_D := by
  have h := integrable_cosh_mul_div_cosh_mul (b := 3 * π / 4) (c := π) Real.pi_pos
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  exact h

lemma n75_d_D_nonneg (τ : ℝ) : 0 ≤ n75_d_D τ := by
  unfold n75_d_D; exact div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le

lemma n75_d_exp_abs_le_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]

lemma n75_d_inv_cosh_le_D (τ : ℝ) : 1 / Real.cosh (π * τ) ≤ n75_d_D τ := by
  unfold n75_d_D
  exact div_le_div_of_nonneg_right (Real.one_le_cosh _) (Real.cosh_pos _).le

/-- `e^{κ|τ|}/cosh(πτ) ≤ 2e^{(κ − 3π/4)|τ|}·D(τ)`, used with `κ = π/2`. -/
lemma n75_d_exp_div_cosh_le (κ τ : ℝ) :
    Real.exp (κ * |τ|) / Real.cosh (π * τ) ≤
      2 * Real.exp ((κ - 3 * π / 4) * |τ|) * n75_d_D τ := by
  unfold n75_d_D
  have h := n75_d_exp_abs_le_cosh (3 * π / 4 * τ)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * π / 4)] at h
  have hc := Real.cosh_pos (π * τ)
  rw [div_le_iff₀ hc, show 2 * Real.exp ((κ - 3 * π / 4) * |τ|) *
    (Real.cosh (3 * π / 4 * τ) / Real.cosh (π * τ)) * Real.cosh (π * τ) =
    Real.exp ((κ - 3 * π / 4) * |τ|) * (2 * Real.cosh (3 * π / 4 * τ)) by field_simp]
  calc Real.exp (κ * |τ|) = Real.exp ((κ - 3 * π / 4) * |τ|) * Real.exp (3 * π / 4 * |τ|) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- On `Re s = −½`: `|g_n(−½ + iτ)| ≤ C_P·e^{|d|/4}·e^{bv/2}·e^{π|τ|/2}` for `t|τ| ≤ θ₀`. -/
lemma n75_d_g_left {a b d t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) {τ : ℝ}
    (hτ : t * |τ| ≤ n75_d_th0 a) :
    ‖n75_d_g a b d t n (((-1 / 2 : ℝ) : ℂ) + τ * I)‖ ≤
      n75_d_CP a * Real.exp (|d| / 4) * Real.exp (b * (n * t) / 2) * Real.exp (π / 2 * |τ|) := by
  have hg := n75_d_norm_g_le (b := b) (d := d) ha ht n (s := ((-1 / 2 : ℝ) : ℂ) + τ * I)
    (by simp) (by simpa using hτ)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hg
  rw [max_eq_right (by linarith), n60c_B_zero] at hg
  refine hg.trans ?_
  rw [show n75_d_CP a * Real.exp (|d| / 4) * Real.exp (b * (n * t) / 2) * Real.exp (π / 2 * |τ|) =
    n75_d_CP a * Real.exp (|d| / 4 + b * (n * t) / 2 + π / 2 * |τ|) by
    rw [Real.exp_add, Real.exp_add]; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (n75_d_CP_pos a).le
  have h1 : (a / 2 + 1 / 4) * n75_d_th0 a = π / 2 := by
    unfold n75_d_th0; field_simp; ring
  have h2 : t * τ ^ 2 * (a / 2 + 1 / 4) ≤ π / 2 * |τ| := by
    rw [← h1, ← sq_abs τ]
    have : t * |τ| ^ 2 = (t * |τ|) * |τ| := by ring
    rw [this]
    have := abs_nonneg τ
    have h3 : t * |τ| * |τ| ≤ n75_d_th0 a * |τ| := mul_le_mul_of_nonneg_right hτ this
    have h4 : (0 : ℝ) ≤ a / 2 + 1 / 4 := by linarith
    nlinarith
  have hd : t * d / 4 ≤ |d| / 4 := by
    have := le_abs_self d; have := abs_nonneg d; nlinarith
  have e : -(t * ((a * ((-1 / 2) ^ 2 - τ ^ 2) + d * (-1 / 2)) / 2 + b * n * (-1 / 2))) +
      (0 + (t * τ) ^ 2 / 4) / t =
      -(t * a / 8) + t * d / 4 + b * (n * t) / 2 + t * τ ^ 2 * (a / 2 + 1 / 4) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ t * a / 8 := by positivity
  linarith

/-- The integrand of `L_n` is continuous. -/
lemma n75_d_L_integrand_contAt (a b d : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) (τ : ℝ) :
    ContinuousAt (fun τ : ℝ ↦
      n75_d_g a b d t n (((-1 / 2 : ℝ) : ℂ) + τ * I) / (Real.cosh (π * τ) : ℂ)) τ := by
  have h1 : ContinuousAt (fun τ : ℝ ↦ ((-1 / 2 : ℝ) : ℂ) + τ * I) τ := by fun_prop
  have hg := (n75_d_g_contAt a b d ht n (s := ((-1 / 2 : ℝ) : ℂ) + τ * I) (by simp; norm_num)).comp
    (f := fun τ : ℝ ↦ ((-1 / 2 : ℝ) : ℂ) + τ * I) h1
  refine hg.div (by fun_prop) ?_
  exact_mod_cast (Real.cosh_pos _).ne'

/-- **The bound for `L_n`**: `|L_n| ≤ C·e^{bv/2}`. -/
lemma n75_d_L_bound {a : ℝ} (b d : ℝ) (ha : 1 ≤ a) : ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ, ‖n75_d_L a b d t n‖ ≤ C * Real.exp (b * (n * t) / 2) := by
  set J := ∫ τ, n75_d_D τ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg n75_d_D_nonneg
  have hCP := n75_d_CP_pos a
  refine ⟨n75_d_CP a * Real.exp (|d| / 4) * J + 1, by positivity, fun t ht ht1 n ↦ ?_⟩
  set c := n75_d_CP a * Real.exp (|d| / 4) * Real.exp (b * (n * t) / 2) with hc
  have h0 := n75_d_th0_pos ha
  have hτ0 : -(n75_d_th0 a / t) ≤ n75_d_th0 a / t := by linarith [div_pos h0 ht]
  have hint : IntervalIntegrable (fun τ ↦ 2 * c * n75_d_D τ) volume (-(n75_d_th0 a / t))
      (n75_d_th0 a / t) := (n75_d_D_integrable.const_mul (2 * c)).intervalIntegrable
  have hb := intervalIntegral.norm_integral_le_of_norm_le hτ0 (g := fun τ ↦ 2 * c * n75_d_D τ)
    (f := fun τ : ℝ ↦ n75_d_g a b d t n (((-1 / 2 : ℝ) : ℂ) + τ * I) / (Real.cosh (π * τ) : ℂ))
    (Eventually.of_forall fun τ hτ ↦ by
      have hτ' : t * |τ| ≤ n75_d_th0 a := by
        have : |τ| ≤ n75_d_th0 a / t := abs_le.2 ⟨hτ.1.le, hτ.2⟩
        rwa [le_div_iff₀ ht, mul_comm] at this
      have hg := n75_d_g_left (b := b) (d := d) ha ht ht1 n hτ'
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
      have hD := n75_d_exp_div_cosh_le (π / 2) τ
      have hneg : Real.exp ((π / 2 - 3 * π / 4) * |τ|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, abs_nonneg τ])
      calc _ ≤ c * Real.exp (π / 2 * |τ|) / Real.cosh (π * τ) :=
            div_le_div_of_nonneg_right hg (Real.cosh_pos _).le
        _ = c * (Real.exp (π / 2 * |τ|) / Real.cosh (π * τ)) := by ring
        _ ≤ c * (2 * Real.exp ((π / 2 - 3 * π / 4) * |τ|) * n75_d_D τ) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ ≤ c * (2 * 1 * n75_d_D τ) := by gcongr; exact n75_d_D_nonneg τ
        _ = _ := by ring) hint
  have hle : ∫ τ in (-(n75_d_th0 a / t))..(n75_d_th0 a / t), 2 * c * n75_d_D τ ≤ 2 * c * J := by
    rw [intervalIntegral.integral_of_le hτ0, MeasureTheory.integral_const_mul, hJ]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral n75_d_D_integrable
      (Eventually.of_forall n75_d_D_nonneg)) (by positivity)
  rw [n75_d_L, norm_mul]
  calc _ ≤ ‖(1 / 2 : ℂ)‖ * (2 * c * J) := by gcongr; exact hb.trans hle
    _ = c * J := by norm_num; ring
    _ ≤ _ := by
      rw [hc]
      have := Real.exp_pos (b * (n * t) / 2)
      nlinarith

end MockTheta.N75
