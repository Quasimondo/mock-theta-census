module

public import MockTheta.Clausen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# v280 Lemma P387: the analytic part of the box engine

The exponents of v280 Lemma P386 on every contour piece are of the form
`f(ε, p) = Re(i·e^{−iε}·K(W(ε, p))) + κ·N(ε, p)` with
`W(ε, p) = p·A·e^{i k_A ε} + B·e^{i k_B ε}` (a straight ray, `L₁`, `L₂`, `R₁` or `R₂`),
`K(w) = −q w² + σ(Li₂(−e^{σw}) + π²/12) − 2πi a w` (`G − 2πiaw`, `G = G_L` for `(q, σ) = (½, 1)`,
`G = G_R` for `(1, −1)`, `Li₂ = Li2c`, the principal dilogarithm) and `N = p` (rays) or `|W|`.

* `n77_q9_taylor2`: `φ(1) ≤ φ(0) + φ′(0) + M/2` if `|φ″| ≤ M` on `[0, 1]`;
* `n77_q9_hasDerivAt_K`, `n77_q9_hasDerivAt_K1`: `K′ = K₁ = −2qw − log(1 + e^{σw}) − 2πia`,
  `K₁′ = K₂ = −2q − σe^{σw}/(1 + e^{σw})` where `1 + e^{σw}` lies in the cut plane;
* `n77_q9_path_taylor`: the second-order bound for `φ(s) = Re(U(s)K(W(s)) + cW(s)) + ls` along a
  segment `(ε, p) = (ε_c + s·dε, p_c + s·dp)` from bounds of `|K|, |K₁|, |K₂|` on a disc;
* `n77_q9_norm_lin`: `|w| ≤ Re(conj v·w)/|v| + |w − v|²/(2|v|)`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189

/-! ### Second-order Taylor bound in one real variable -/

/-- `φ(1) ≤ φ(0) + φ′(0) + M/2` if `φ′ = φ₁`, `φ₁′ = φ₂` and `|φ₂| ≤ M` on `[0, 1]`. -/
theorem n77_q9_taylor2 {φ φ1 φ2 : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 s) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 s) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ2 s| ≤ M) :
    φ 1 ≤ φ 0 + φ1 0 + M / 2 := by
  -- `φ₁(s) − φ₁(0) ≤ M s`
  have hlin : ∀ s ∈ Icc (0 : ℝ) 1, φ1 s - φ1 0 ≤ M * s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0; simp
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ1 φ2 h0
        ((fun x hx ↦ (h2 x ⟨hx.1, hx.2.trans hs.2⟩).continuousAt.continuousWithinAt))
        (fun x hx ↦ h2 x ⟨hx.1.le, hx.2.le.trans hs.2⟩)
      have hcM := hM c ⟨hc.1.le, hc.2.le.trans hs.2⟩
      rw [sub_zero] at hc'
      have : φ1 s - φ1 0 = φ2 c * s := by rw [hc']; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcM) h0.le
  set g : ℝ → ℝ := fun s ↦ φ s - φ 0 - s * φ1 0 - M * s ^ 2 / 2
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (φ1 s - φ1 0 - M * s) s := by
    intro s hs
    have ha := ((h1 s hs).sub_const (φ 0)).sub ((hasDerivAt_id s).mul_const (φ1 0))
    have hb : HasDerivAt (fun s : ℝ ↦ M * s ^ 2 / 2) (M * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul M).div_const 2
      convert this using 1; push_cast; ring
    have := ha.sub hb
    convert this using 1
    · funext x; simp [g]
    · ring
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g _ (zero_lt_one' ℝ)
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg x ⟨hx.1.le, hx.2.le⟩)
  have hneg : φ1 c - φ1 0 - M * c ≤ 0 := by linarith [hlin c ⟨hc.1.le, hc.2.le⟩]
  rw [hc'] at hneg
  simp only [g, sub_zero, div_one] at hneg
  nlinarith

/-! ### The function `K` and its derivatives -/

/-- `K(w) = −q w² + σ(Li₂(−e^{σw}) + π²/12) − 2πi a w`. -/
def n77_q9_K (q σ a : ℝ) (w : ℂ) : ℂ :=
  -((q : ℂ) * w ^ 2) + (σ : ℂ) * (Li2c (-cexp ((σ : ℂ) * w)) + (π : ℂ) ^ 2 / 12) -
    2 * π * I * a * w

/-- `K₁(w) = −2qw − log(1 + e^{σw}) − 2πia`. -/
def n77_q9_K1 (q σ a : ℝ) (w : ℂ) : ℂ :=
  -(2 * (q : ℂ) * w) - Complex.log (1 + cexp ((σ : ℂ) * w)) - 2 * π * I * a

/-- `K₂(w) = −2q − σe^{σw}/(1 + e^{σw})`. -/
def n77_q9_K2 (q σ : ℝ) (w : ℂ) : ℂ :=
  -(2 * (q : ℂ)) - (σ : ℂ) * cexp ((σ : ℂ) * w) / (1 + cexp ((σ : ℂ) * w))

lemma n77_q9_slit_ne {u : ℂ} (h : u ∈ slitPlane) : u ≠ 0 := slitPlane_ne_zero h

theorem n77_q9_hasDerivAt_K {q σ a : ℝ} (hσ : σ ^ 2 = 1) {w : ℂ}
    (hw : 1 + cexp ((σ : ℂ) * w) ∈ slitPlane) :
    HasDerivAt (n77_q9_K q σ a) (n77_q9_K1 q σ a w) w := by
  have hU : -cexp ((σ : ℂ) * w) ∈ Uslit := by
    change 1 - -cexp ((σ : ℂ) * w) ∈ slitPlane
    rwa [sub_neg_eq_add]
  have hsl : HasDerivAt (fun w : ℂ ↦ (σ : ℂ) * w) (σ : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (σ : ℂ)
  have hE : HasDerivAt (fun w ↦ -cexp ((σ : ℂ) * w)) (-(cexp ((σ : ℂ) * w) * σ)) w :=
    hsl.cexp.fun_neg
  have hL := (hasDerivAt_Li2c hU).comp w hE
  have hne : -cexp ((σ : ℂ) * w) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  rw [fL_eq hne] at hL
  have hq0 : HasDerivAt (fun w : ℂ ↦ (q : ℂ) * w ^ 2) ((q : ℂ) * (2 * w)) w := by
    have := (hasDerivAt_pow 2 w).const_mul (q : ℂ)
    convert this using 1; push_cast; ring
  have hl : HasDerivAt (fun w : ℂ ↦ 2 * π * I * a * w) (2 * π * I * a) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * π * I * a : ℂ)
  have h := (hq0.fun_neg.fun_add ((hL.add_const ((π : ℂ) ^ 2 / 12)).const_mul (σ : ℂ))).fun_sub hl
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have he := Complex.exp_ne_zero ((σ : ℂ) * w)
  refine h.congr_deriv ?_
  have key : -Complex.log (1 - -cexp ((σ : ℂ) * w)) / -cexp ((σ : ℂ) * w) *
      -(cexp ((σ : ℂ) * w) * σ) = -Complex.log (1 + cexp ((σ : ℂ) * w)) * σ := by
    rw [sub_neg_eq_add]; field_simp
  rw [key, n77_q9_K1]
  linear_combination (-Complex.log (1 + cexp ((σ : ℂ) * w))) * hσc

theorem n77_q9_hasDerivAt_K1 {q σ a : ℝ} {w : ℂ} (hw : 1 + cexp ((σ : ℂ) * w) ∈ slitPlane) :
    HasDerivAt (n77_q9_K1 q σ a) (n77_q9_K2 q σ w) w := by
  have hsl : HasDerivAt (fun w : ℂ ↦ (σ : ℂ) * w) (σ : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (σ : ℂ)
  have hE : HasDerivAt (fun w ↦ 1 + cexp ((σ : ℂ) * w)) (cexp ((σ : ℂ) * w) * σ) w :=
    hsl.cexp.const_add 1
  have hL := hE.clog hw
  have hq0 : HasDerivAt (fun w : ℂ ↦ 2 * (q : ℂ) * w) (2 * (q : ℂ)) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * (q : ℂ))
  have h := (hq0.fun_neg.fun_sub hL).sub_const (2 * π * I * a)
  refine h.congr_deriv ?_
  simp only [n77_q9_K2]
  ring

/-! ### The path and its derivatives -/

/-- `U(s) = i·e^{−iE}`, `E = ε_c + s·dε`. -/
def n77_q9_U (ec de s : ℝ) : ℂ := I * cexp (-(((ec + s * de : ℝ) : ℂ) * I))

/-- `W(s) = P·A·e^{i k_A E} + B·e^{i k_B E}`, `E = ε_c + s·dε`, `P = p_c + s·dp`. -/
def n77_q9_Wp (A B : ℂ) (ka kb ec de pc dp s : ℝ) : ℂ :=
  ((pc + s * dp : ℝ) : ℂ) * A * cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) +
    B * cexp ((kb : ℂ) * ((ec + s * de : ℝ) : ℂ) * I)

/-- `W′(s)`. -/
def n77_q9_W1 (A B : ℂ) (ka kb ec de pc dp s : ℝ) : ℂ :=
  (dp : ℂ) * A * cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) +
    ((pc + s * dp : ℝ) : ℂ) * A * ((ka : ℂ) * de * I) *
      cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) +
    B * ((kb : ℂ) * de * I) * cexp ((kb : ℂ) * ((ec + s * de : ℝ) : ℂ) * I)

/-- `W″(s)`. -/
def n77_q9_W2 (A B : ℂ) (ka kb ec de pc dp s : ℝ) : ℂ :=
  2 * ((dp : ℂ) * A * ((ka : ℂ) * de * I)) * cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) +
    ((pc + s * dp : ℝ) : ℂ) * A * ((ka : ℂ) * de * I) ^ 2 *
      cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) +
    B * ((kb : ℂ) * de * I) ^ 2 * cexp ((kb : ℂ) * ((ec + s * de : ℝ) : ℂ) * I)

lemma n77_q9_hasDerivAt_lin (c d s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (((c + s * d : ℝ)) : ℂ)) (d : ℂ) s := by
  have := ((hasDerivAt_id s).mul_const d).const_add c
  simpa using (this.ofReal_comp)

lemma n77_q9_hasDerivAt_expk (k c d s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp ((k : ℂ) * ((c + s * d : ℝ) : ℂ) * I))
      (((k : ℂ) * d * I) * cexp ((k : ℂ) * ((c + s * d : ℝ) : ℂ) * I)) s := by
  have h := (((n77_q9_hasDerivAt_lin c d s).const_mul (k : ℂ)).mul_const I).cexp
  refine h.congr_deriv ?_
  ring

theorem n77_q9_hasDerivAt_W (A B : ℂ) (ka kb ec de pc dp s : ℝ) :
    HasDerivAt (n77_q9_Wp A B ka kb ec de pc dp) (n77_q9_W1 A B ka kb ec de pc dp s) s := by
  have h1 := ((n77_q9_hasDerivAt_lin pc dp s).mul_const A).fun_mul
    (n77_q9_hasDerivAt_expk ka ec de s)
  have h2 := (n77_q9_hasDerivAt_expk kb ec de s).const_mul B
  exact (h1.fun_add h2).congr_deriv (by simp only [n77_q9_W1]; ring)

theorem n77_q9_hasDerivAt_W1 (A B : ℂ) (ka kb ec de pc dp s : ℝ) :
    HasDerivAt (n77_q9_W1 A B ka kb ec de pc dp) (n77_q9_W2 A B ka kb ec de pc dp s) s := by
  have e1 := n77_q9_hasDerivAt_expk ka ec de s
  have e2 := n77_q9_hasDerivAt_expk kb ec de s
  have h1 := e1.const_mul ((dp : ℂ) * A)
  have h2 := ((n77_q9_hasDerivAt_lin pc dp s).mul_const (A * ((ka : ℂ) * de * I))).fun_mul e1
  have h3 := e2.const_mul (B * ((kb : ℂ) * de * I))
  have h := (h1.fun_add h2).fun_add h3
  have hf : n77_q9_W1 A B ka kb ec de pc dp = fun s ↦ (dp : ℂ) * A *
      cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) + ((pc + s * dp : ℝ) : ℂ) *
      (A * ((ka : ℂ) * de * I)) * cexp ((ka : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) +
      B * ((kb : ℂ) * de * I) * cexp ((kb : ℂ) * ((ec + s * de : ℝ) : ℂ) * I) := by
    funext s; simp only [n77_q9_W1]; ring
  rw [hf]
  exact h.congr_deriv (by simp only [n77_q9_W2]; ring)

theorem n77_q9_hasDerivAt_U (ec de s : ℝ) :
    HasDerivAt (n77_q9_U ec de) ((de : ℂ) * cexp (-(((ec + s * de : ℝ) : ℂ) * I))) s := by
  have h := (((n77_q9_hasDerivAt_lin ec de s).mul_const I).fun_neg).cexp.const_mul I
  exact h.congr_deriv (by ring_nf; rw [I_sq]; ring)

theorem n77_q9_hasDerivAt_U1 (ec de s : ℝ) :
    HasDerivAt (fun s ↦ (de : ℂ) * cexp (-(((ec + s * de : ℝ) : ℂ) * I)))
      (-(I * (de : ℂ) ^ 2) * cexp (-(((ec + s * de : ℝ) : ℂ) * I))) s := by
  have h := (((n77_q9_hasDerivAt_lin ec de s).mul_const I).fun_neg).cexp.const_mul (de : ℂ)
  exact h.congr_deriv (by ring)

/-! ### Bounds on a disc -/

/-- Mean value bound for a function with derivative bounded by `C` on a closed disc. -/
lemma n77_q9_mvt_disc {f f' : ℂ → ℂ} {c : ℂ} {r C : ℝ}
    (hf : ∀ w ∈ closedBall c r, HasDerivAt f (f' w) w) (hC : ∀ w ∈ closedBall c r, ‖f' w‖ ≤ C)
    {w : ℂ} (hw : w ∈ closedBall c r) : ‖f w - f c‖ ≤ C * ‖w - c‖ := by
  have hc : c ∈ closedBall c r := mem_closedBall_self (le_trans dist_nonneg hw)
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hf x hx).hasDerivWithinAt) hC hc hw

/-- `|e^{σw} − e^{σW₀}| ≤ |e^{σW₀}|(r + r²)` for `|w − W₀| ≤ r ≤ 1`, `σ² = 1`. -/
lemma n77_q9_exp_near {σ : ℝ} (hσ : σ ^ 2 = 1) {w W0 : ℂ} {r : ℝ} (hw : ‖w - W0‖ ≤ r)
    (hr : r ≤ 1) :
    ‖cexp ((σ : ℂ) * w) - cexp ((σ : ℂ) * W0)‖ ≤ ‖cexp ((σ : ℂ) * W0)‖ * (r + r ^ 2) := by
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  set v := (σ : ℂ) * (w - W0)
  have hv : ‖v‖ ≤ r := by simp only [v, norm_mul, hσn, one_mul]; exact hw
  have he : cexp ((σ : ℂ) * w) - cexp ((σ : ℂ) * W0) = cexp ((σ : ℂ) * W0) * (cexp v - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; simp only [v]; ring
  rw [he, norm_mul]
  gcongr
  have h1 := Complex.norm_exp_sub_one_sub_id_le (hv.trans hr)
  calc ‖cexp v - 1‖ = ‖(cexp v - 1 - v) + v‖ := by ring_nf
    _ ≤ ‖cexp v - 1 - v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ ‖v‖ ^ 2 + ‖v‖ := by linarith
    _ ≤ r + r ^ 2 := by nlinarith [norm_nonneg v]

/-- The disc data: on `|w − W₀| ≤ r` the point `1 + e^{σw}` lies in a closed disc about
`1 + e^{σW₀}` of radius `|e^{σW₀}|E` inside the cut plane and at distance `≥ m` from `0`. -/
structure n77_q9_Disc (σ : ℝ) (W0 : ℂ) (r E m : ℝ) : Prop where
  hσ : σ ^ 2 = 1
  hr0 : 0 ≤ r
  hr1 : r ≤ 1
  hE : r + r ^ 2 ≤ E
  hslit : ∀ ζ : ℂ, ‖ζ - (1 + cexp ((σ : ℂ) * W0))‖ ≤ ‖cexp ((σ : ℂ) * W0)‖ * E → ζ ∈ slitPlane
  hm : 0 < m
  hm2 : m ≤ ‖1 + cexp ((σ : ℂ) * W0)‖ - ‖cexp ((σ : ℂ) * W0)‖ * E

namespace n77_q9_Disc

variable {σ : ℝ} {W0 : ℂ} {r E m : ℝ} (D : n77_q9_Disc σ W0 r E m)
include D

lemma exp_near {w : ℂ} (hw : w ∈ closedBall W0 r) :
    ‖(1 + cexp ((σ : ℂ) * w)) - (1 + cexp ((σ : ℂ) * W0))‖ ≤ ‖cexp ((σ : ℂ) * W0)‖ * E := by
  rw [add_sub_add_left_eq_sub]
  refine (n77_q9_exp_near D.hσ (by rwa [← dist_eq_norm]) D.hr1).trans ?_
  gcongr; exact D.hE

lemma slit {w : ℂ} (hw : w ∈ closedBall W0 r) : 1 + cexp ((σ : ℂ) * w) ∈ slitPlane :=
  D.hslit _ (D.exp_near hw)

lemma ball_ge {ζ : ℂ} (hζ : ‖ζ - (1 + cexp ((σ : ℂ) * W0))‖ ≤ ‖cexp ((σ : ℂ) * W0)‖ * E) :
    m ≤ ‖ζ‖ := by
  have := norm_sub_norm_le (1 + cexp ((σ : ℂ) * W0)) ζ
  rw [norm_sub_rev] at hζ
  linarith [D.hm2]

lemma ge {w : ℂ} (hw : w ∈ closedBall W0 r) : m ≤ ‖1 + cexp ((σ : ℂ) * w)‖ :=
  D.ball_ge (D.exp_near hw)

lemma exp_le {w : ℂ} (hw : w ∈ closedBall W0 r) :
    ‖cexp ((σ : ℂ) * w)‖ ≤ ‖cexp ((σ : ℂ) * W0)‖ * (1 + E) := by
  have h := D.exp_near hw
  rw [add_sub_add_left_eq_sub] at h
  have := norm_le_insert' (cexp ((σ : ℂ) * w)) (cexp ((σ : ℂ) * W0))
  nlinarith [norm_sub_norm_le (cexp ((σ : ℂ) * w)) (cexp ((σ : ℂ) * W0))]

lemma log_near {w : ℂ} (hw : w ∈ closedBall W0 r) :
    ‖Complex.log (1 + cexp ((σ : ℂ) * w)) - Complex.log (1 + cexp ((σ : ℂ) * W0))‖ ≤
      ‖cexp ((σ : ℂ) * W0)‖ * E / m := by
  set c := 1 + cexp ((σ : ℂ) * W0)
  set R := ‖cexp ((σ : ℂ) * W0)‖ * E
  have hmem : 1 + cexp ((σ : ℂ) * w) ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq_norm]; exact D.exp_near hw
  have hcR : c ∈ closedBall c R := mem_closedBall_self (le_trans dist_nonneg hmem)
  have h := (convex_closedBall c R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.log) (f' := fun ζ ↦ ζ⁻¹) (C := m⁻¹)
    (fun ζ hζ ↦ (Complex.hasDerivAt_log (D.hslit ζ (by rwa [mem_closedBall, dist_eq_norm] at hζ))
      ).hasDerivWithinAt)
    (fun ζ hζ ↦ by
      rw [norm_inv]
      exact inv_anti₀ D.hm (D.ball_ge (by rwa [mem_closedBall, dist_eq_norm] at hζ))) hcR hmem
  refine h.trans ?_
  rw [div_eq_inv_mul]
  gcongr
  · exact inv_nonneg.2 D.hm.le
  · rw [mem_closedBall, dist_eq_norm] at hmem; exact hmem

end n77_q9_Disc

/-- Bounds of `K₂`, `K₁`, `K` on the disc. -/
theorem n77_q9_disc_bounds {q σ a : ℝ} {W0 : ℂ} {r E m K1b K2b Kb : ℝ}
    (D : n77_q9_Disc σ W0 r E m)
    (hK1 : 2 * |q| * (‖W0‖ + r) + ‖Complex.log (1 + cexp ((σ : ℂ) * W0))‖ +
      ‖cexp ((σ : ℂ) * W0)‖ * E / m + 2 * π * |a| ≤ K1b)
    (hK2 : 2 * |q| + ‖cexp ((σ : ℂ) * W0)‖ * (1 + E) / m ≤ K2b)
    (hK : ‖n77_q9_K q σ a W0‖ + r * K1b ≤ Kb) {w : ℂ} (hw : w ∈ closedBall W0 r) :
    ‖n77_q9_K2 q σ w‖ ≤ K2b ∧ ‖n77_q9_K1 q σ a w‖ ≤ K1b ∧ ‖n77_q9_K q σ a w‖ ≤ Kb := by
  have hσn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact D.hσ
    nlinarith [abs_nonneg σ]
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have han : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hpin : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hK1w : ∀ w ∈ closedBall W0 r, ‖n77_q9_K1 q σ a w‖ ≤ K1b := by
    intro w hw
    have hwn : ‖w‖ ≤ ‖W0‖ + r := by
      have := norm_le_insert' w W0
      rw [mem_closedBall, dist_eq_norm] at hw; linarith
    have hl := D.log_near hw
    have hl2 : ‖Complex.log (1 + cexp ((σ : ℂ) * w))‖ ≤
        ‖Complex.log (1 + cexp ((σ : ℂ) * W0))‖ + ‖cexp ((σ : ℂ) * W0)‖ * E / m := by
      have := norm_le_insert' (Complex.log (1 + cexp ((σ : ℂ) * w)))
        (Complex.log (1 + cexp ((σ : ℂ) * W0)))
      linarith
    unfold n77_q9_K1
    calc ‖-(2 * (q : ℂ) * w) - Complex.log (1 + cexp ((σ : ℂ) * w)) - 2 * π * I * a‖
        ≤ ‖2 * (q : ℂ) * w‖ + ‖Complex.log (1 + cexp ((σ : ℂ) * w))‖ + ‖2 * π * I * (a : ℂ)‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ 2 * |q| * (‖W0‖ + r) + (‖Complex.log (1 + cexp ((σ : ℂ) * W0))‖ +
            ‖cexp ((σ : ℂ) * W0)‖ * E / m) + 2 * π * |a| := by
          have e1 : ‖2 * (q : ℂ) * w‖ = 2 * |q| * ‖w‖ := by
            rw [norm_mul, norm_mul, hqn]; norm_num
          have e2 : ‖2 * π * I * (a : ℂ)‖ = 2 * π * |a| := by
            rw [norm_mul, norm_mul, norm_mul, hpin, han, Complex.norm_I]; norm_num
          rw [e1, e2]
          gcongr
      _ ≤ K1b := by linarith
  refine ⟨?_, hK1w w hw, ?_⟩
  · unfold n77_q9_K2
    have hge := D.ge hw
    have hel := D.exp_le hw
    calc ‖-(2 * (q : ℂ)) - (σ : ℂ) * cexp ((σ : ℂ) * w) / (1 + cexp ((σ : ℂ) * w))‖
        ≤ ‖2 * (q : ℂ)‖ + ‖(σ : ℂ) * cexp ((σ : ℂ) * w) / (1 + cexp ((σ : ℂ) * w))‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
      _ ≤ 2 * |q| + ‖cexp ((σ : ℂ) * W0)‖ * (1 + E) / m := by
          rw [norm_div, norm_mul (σ : ℂ), hσn, one_mul, norm_mul, hqn]
          norm_num
          have hE0 : 0 ≤ E := le_trans (by nlinarith [D.hr0]) D.hE
          exact div_le_div₀ (by positivity) hel D.hm hge
      _ ≤ K2b := hK2
  · have h := n77_q9_mvt_disc (f := n77_q9_K q σ a) (f' := n77_q9_K1 q σ a)
      (fun w hw ↦ n77_q9_hasDerivAt_K D.hσ (D.slit hw)) hK1w hw
    have hwn : ‖w - W0‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hw
    have hK1b0 : 0 ≤ K1b := le_trans (norm_nonneg _) (hK1w W0 (mem_closedBall_self D.hr0))
    have := norm_le_insert' (n77_q9_K q σ a w) (n77_q9_K q σ a W0)
    nlinarith

/-! ### The second-order bound on a box -/

/-- The contour point `W(ε, p) = p·A·e^{i k_A ε} + B·e^{i k_B ε}`. -/
def n77_q9_Wf (A B : ℂ) (ka kb ε p : ℝ) : ℂ :=
  (p : ℂ) * A * cexp ((ka : ℂ) * (ε : ℂ) * I) + B * cexp ((kb : ℂ) * (ε : ℂ) * I)

/-- The certified function `f(ε, p) = Re(i e^{−iε} K(W(ε, p))) + κ(p + off)`. -/
def n77_q9_f (q σ a κ off : ℝ) (A B : ℂ) (ka kb ε p : ℝ) : ℝ :=
  (I * cexp (-((ε : ℂ) * I)) * n77_q9_K q σ a (n77_q9_Wf A B ka kb ε p)).re + κ * (p + off)

lemma n77_q9_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ (f x).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

lemma n77_q9_norm_expI (x : ℝ) : ‖cexp ((x : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma n77_q9_norm_expnI (x : ℝ) : ‖cexp (-((x : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma n77_q9_norm_expkI (k x : ℝ) : ‖cexp ((k : ℂ) * (x : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

lemma n77_q9_nr (x : ℝ) : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]

lemma n77_q9_lin_le {x h y : ℝ} (hx : |x| ≤ h) : x * y ≤ |y| * h :=
  (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg x])

lemma n77_q9_re_lin (Z X Y : ℂ) (de dp κ : ℝ) (h : Z = de * X + dp * Y) :
    Z.re + κ * dp = de * X.re + dp * (Y.re + κ) := by
  rw [h]; simp; ring

/-- **The box bound.** For `|ε − ε_c| ≤ h_ε`, `|p − p_c| ≤ h_p`:
`f(ε, p) ≤ f(ε_c, p_c) + |g_ε|h_ε + |g_p|h_p + M/2` with the exact gradient at the centre and
`M = h_ε²K_b + 2h_εK₁_bW₁ + K₂_bW₁² + K₁_bW₂` from bounds of `|K|, |K₁|, |K₂|` on the disc
`|w − W₀| ≤ r` (`r ≥ W₁ ≥ |W′|`, `W₂ ≥ |W″|` along the segment). -/
theorem n77_q9_box {q σ a κ off : ℝ} {A B : ℂ} {ka kb ec pc he hp r E m K1b K2b Kb W1b W2b : ℝ}
    (D : n77_q9_Disc σ (n77_q9_Wf A B ka kb ec pc) r E m)
    (hK1 : 2 * |q| * (‖n77_q9_Wf A B ka kb ec pc‖ + r) +
      ‖Complex.log (1 + cexp ((σ : ℂ) * n77_q9_Wf A B ka kb ec pc))‖ +
      ‖cexp ((σ : ℂ) * n77_q9_Wf A B ka kb ec pc)‖ * E / m + 2 * π * |a| ≤ K1b)
    (hK2 : 2 * |q| + ‖cexp ((σ : ℂ) * n77_q9_Wf A B ka kb ec pc)‖ * (1 + E) / m ≤ K2b)
    (hK : ‖n77_q9_K q σ a (n77_q9_Wf A B ka kb ec pc)‖ + r * K1b ≤ Kb)
    (hW1 : ‖A‖ * hp + (|pc| + hp) * ‖A‖ * |ka| * he + ‖B‖ * |kb| * he ≤ W1b)
    (hW1r : W1b ≤ r)
    (hW2 : 2 * hp * ‖A‖ * |ka| * he + (|pc| + hp) * ‖A‖ * ka ^ 2 * he ^ 2 +
      ‖B‖ * kb ^ 2 * he ^ 2 ≤ W2b)
    {ε p : ℝ} (hε : |ε - ec| ≤ he) (hp' : |p - pc| ≤ hp) :
    n77_q9_f q σ a κ off A B ka kb ε p ≤ n77_q9_f q σ a κ off A B ka kb ec pc +
      |(cexp (-((ec : ℂ) * I)) * n77_q9_K q σ a (n77_q9_Wf A B ka kb ec pc) +
        I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a (n77_q9_Wf A B ka kb ec pc) *
        (I * ((pc : ℂ) * A * ka * cexp ((ka : ℂ) * (ec : ℂ) * I) +
          B * kb * cexp ((kb : ℂ) * (ec : ℂ) * I)))).re| * he +
      |(I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a (n77_q9_Wf A B ka kb ec pc) * A *
        cexp ((ka : ℂ) * (ec : ℂ) * I)).re + κ| * hp +
      (he ^ 2 * Kb + 2 * he * K1b * W1b + K2b * W1b ^ 2 + K1b * W2b) / 2 := by
  set de := ε - ec
  set dp := p - pc
  set W0 := n77_q9_Wf A B ka kb ec pc
  have hWp : ∀ s, n77_q9_Wp A B ka kb ec de pc dp s = n77_q9_Wf A B ka kb (ec + s * de)
      (pc + s * dp) := fun s ↦ rfl
  have hAn := norm_nonneg A
  have hBn := norm_nonneg B
  have hhe : 0 ≤ he := le_trans (abs_nonneg _) hε
  have hhp : 0 ≤ hp := le_trans (abs_nonneg _) hp'
  -- bounds on `W′` and `W″`
  have hPs : ∀ s ∈ Icc (0 : ℝ) 1, |pc + s * dp| ≤ |pc| + hp := by
    intro s hs
    have : |s * dp| ≤ hp := by
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [abs_nonneg dp, hs.2]
    exact (abs_add_le _ _).trans (by linarith)
  have hW1s : ∀ s ∈ Icc (0 : ℝ) 1, ‖n77_q9_W1 A B ka kb ec de pc dp s‖ ≤ W1b := by
    intro s hs
    unfold n77_q9_W1
    refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
    simp only [norm_mul, n77_q9_norm_expkI, n77_q9_nr, Complex.norm_I, mul_one]
    have h1 := hPs s hs
    have : |dp| * ‖A‖ + |pc + s * dp| * ‖A‖ * (|ka| * |de|) + ‖B‖ * (|kb| * |de|) ≤
        ‖A‖ * hp + (|pc| + hp) * ‖A‖ * |ka| * he + ‖B‖ * |kb| * he := by
      have := abs_nonneg ka; have := abs_nonneg kb; have := abs_nonneg de
      have := abs_nonneg (pc + s * dp)
      have e1 : |dp| * ‖A‖ ≤ ‖A‖ * hp := by nlinarith
      have e2 : |pc + s * dp| * ‖A‖ * (|ka| * |de|) ≤ (|pc| + hp) * ‖A‖ * |ka| * he := by
        have : |pc + s * dp| * |de| ≤ (|pc| + hp) * he := by
          apply mul_le_mul h1 hε (abs_nonneg _); positivity
        nlinarith [mul_nonneg hAn (abs_nonneg ka)]
      have e3 : ‖B‖ * (|kb| * |de|) ≤ ‖B‖ * |kb| * he := by
        nlinarith [mul_nonneg hBn (abs_nonneg kb)]
      linarith
    linarith
  have hW2s : ∀ s ∈ Icc (0 : ℝ) 1, ‖n77_q9_W2 A B ka kb ec de pc dp s‖ ≤ W2b := by
    intro s hs
    unfold n77_q9_W2
    refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
    simp only [norm_mul, norm_pow, n77_q9_norm_expkI, n77_q9_nr, Complex.norm_I, mul_one,
      Complex.norm_ofNat]
    have h1 := hPs s hs
    have := abs_nonneg ka; have := abs_nonneg kb; have := abs_nonneg de
    have := abs_nonneg (pc + s * dp); have := abs_nonneg dp
    have hde2 : |de| ^ 2 ≤ he ^ 2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) hε 2
    have e1 : 2 * (|dp| * ‖A‖ * (|ka| * |de|)) ≤ 2 * hp * ‖A‖ * |ka| * he := by
      have : |dp| * |de| ≤ hp * he := mul_le_mul hp' hε (abs_nonneg _) hhp
      nlinarith [mul_nonneg hAn (abs_nonneg ka)]
    have e2 : |pc + s * dp| * ‖A‖ * (|ka| * |de|) ^ 2 ≤ (|pc| + hp) * ‖A‖ * ka ^ 2 * he ^ 2 := by
      have : |pc + s * dp| * |de| ^ 2 ≤ (|pc| + hp) * he ^ 2 :=
        mul_le_mul h1 hde2 (by positivity) (by positivity)
      have hk : |ka| ^ 2 = ka ^ 2 := sq_abs ka
      rw [mul_pow, hk]
      nlinarith [mul_nonneg hAn (sq_nonneg ka)]
    have e3 : ‖B‖ * (|kb| * |de|) ^ 2 ≤ ‖B‖ * kb ^ 2 * he ^ 2 := by
      have hk : |kb| ^ 2 = kb ^ 2 := sq_abs kb
      rw [mul_pow, hk]
      nlinarith [mul_nonneg hBn (sq_nonneg kb)]
    linarith
  -- the path stays in the disc
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, n77_q9_Wp A B ka kb ec de pc dp s ∈ closedBall W0 r := by
    intro s hs
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := n77_q9_Wp A B ka kb ec de pc dp)
      (a := 0) (b := 1) (C := W1b)
      (fun x _ ↦ (n77_q9_hasDerivAt_W A B ka kb ec de pc dp x).hasDerivWithinAt)
      (fun x hx ↦ hW1s x (Ico_subset_Icc_self hx)) s hs
    have h0 : n77_q9_Wp A B ka kb ec de pc dp 0 = W0 := by
      rw [hWp]; simp [W0]
    rw [h0] at h
    rw [mem_closedBall, dist_eq_norm]
    have hW1b0 : 0 ≤ W1b := le_trans (norm_nonneg _) (hW1s 0 ⟨le_rfl, zero_le_one⟩)
    nlinarith [hs.2]
  -- the bounds of `K`, `K₁`, `K₂` along the path
  have hB := fun s hs ↦ n77_q9_disc_bounds (q := q) (a := a) D hK1 hK2 hK (hnear s hs)
  -- the function along the segment and its derivatives
  set U := n77_q9_U ec de
  set U1 : ℝ → ℂ := fun s ↦ (de : ℂ) * cexp (-(((ec + s * de : ℝ) : ℂ) * I))
  set U2 : ℝ → ℂ := fun s ↦ -(I * (de : ℂ) ^ 2) * cexp (-(((ec + s * de : ℝ) : ℂ) * I))
  set Wp := n77_q9_Wp A B ka kb ec de pc dp
  set W1 := n77_q9_W1 A B ka kb ec de pc dp
  set W2 := n77_q9_W2 A B ka kb ec de pc dp
  set φ : ℝ → ℝ := fun s ↦ (U s * n77_q9_K q σ a (Wp s)).re + κ * ((pc + s * dp) + off)
  set φ1 : ℝ → ℝ := fun s ↦ (U1 s * n77_q9_K q σ a (Wp s) +
    U s * (n77_q9_K1 q σ a (Wp s) * W1 s)).re + κ * dp
  set φ2 : ℝ → ℝ := fun s ↦ (U2 s * n77_q9_K q σ a (Wp s) +
    U1 s * (n77_q9_K1 q σ a (Wp s) * W1 s) + (U1 s * (n77_q9_K1 q σ a (Wp s) * W1 s) +
    U s * (n77_q9_K2 q σ (Wp s) * W1 s * W1 s + n77_q9_K1 q σ a (Wp s) * W2 s))).re
  have hslit : ∀ s ∈ Icc (0 : ℝ) 1, 1 + cexp ((σ : ℂ) * Wp s) ∈ slitPlane :=
    fun s hs ↦ D.slit (hnear s hs)
  have hd1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 s) s := by
    intro s hs
    have hK := (n77_q9_hasDerivAt_K (q := q) (a := a) D.hσ (hslit s hs)).comp s
      (n77_q9_hasDerivAt_W A B ka kb ec de pc dp s)
    have h := n77_q9_hasDerivAt_re ((n77_q9_hasDerivAt_U ec de s).mul hK)
    have hl : HasDerivAt (fun s : ℝ ↦ κ * ((pc + s * dp) + off)) (κ * dp) s := by
      have := (((hasDerivAt_id s).mul_const dp).const_add pc).add_const off |>.const_mul κ
      simpa using this
    exact h.add hl
  have hd2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 s) s := by
    intro s hs
    have hK := (n77_q9_hasDerivAt_K (q := q) (a := a) D.hσ (hslit s hs)).comp s
      (n77_q9_hasDerivAt_W A B ka kb ec de pc dp s)
    have hK1 := (n77_q9_hasDerivAt_K1 (q := q) (a := a) (hslit s hs)).comp s
      (n77_q9_hasDerivAt_W A B ka kb ec de pc dp s)
    have hW1d := n77_q9_hasDerivAt_W1 A B ka kb ec de pc dp s
    have h1 := (n77_q9_hasDerivAt_U1 ec de s).mul hK
    have h2 := (n77_q9_hasDerivAt_U ec de s).mul (hK1.mul hW1d)
    have h := n77_q9_hasDerivAt_re (h1.add h2)
    refine (h.add_const (κ * dp)).congr_deriv ?_
    simp only [φ2, U2, U1, Function.comp_apply, Pi.mul_apply]
    rfl
  -- the bound of `φ″`
  have hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ2 s| ≤ he ^ 2 * Kb + 2 * he * K1b * W1b + K2b * W1b ^ 2 +
      K1b * W2b := by
    intro s hs
    obtain ⟨b2, b1, b0⟩ := hB s hs
    have nU : ‖U s‖ = 1 := by
      simp only [U, n77_q9_U, norm_mul, Complex.norm_I, one_mul, n77_q9_norm_expnI]
    have nU1 : ‖U1 s‖ = |de| := by
      simp only [U1, norm_mul, n77_q9_norm_expnI, mul_one, n77_q9_nr]
    have nU2 : ‖U2 s‖ = de ^ 2 := by
      simp only [U2, norm_mul, norm_neg, Complex.norm_I, one_mul, n77_q9_norm_expnI, mul_one,
        norm_pow, n77_q9_nr, sq_abs]
    have w1 := hW1s s hs
    have w2 := hW2s s hs
    have hde2 : de ^ 2 ≤ he ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hε 2
    refine (Complex.abs_re_le_norm _).trans ?_
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)) ?_
    simp only [norm_mul, nU, nU1, nU2, one_mul]
    refine le_trans (add_le_add le_rfl (add_le_add le_rfl (norm_add_le _ _))) ?_
    simp only [norm_mul]
    have := norm_nonneg (W1 s); have := norm_nonneg (W2 s)
    have := norm_nonneg (n77_q9_K q σ a (Wp s)); have := norm_nonneg (n77_q9_K1 q σ a (Wp s))
    have := norm_nonneg (n77_q9_K2 q σ (Wp s)); have := abs_nonneg de
    have hK1b0 : 0 ≤ K1b := le_trans (norm_nonneg _) b1
    have hK2b0 : 0 ≤ K2b := le_trans (norm_nonneg _) b2
    have hKb0 : 0 ≤ Kb := le_trans (norm_nonneg _) b0
    have hW1b0 : 0 ≤ W1b := le_trans (norm_nonneg _) w1
    have e1 : de ^ 2 * ‖n77_q9_K q σ a (Wp s)‖ ≤ he ^ 2 * Kb :=
      mul_le_mul hde2 b0 (norm_nonneg _) (sq_nonneg _)
    have e2 : |de| * (‖n77_q9_K1 q σ a (Wp s)‖ * ‖W1 s‖) ≤ he * (K1b * W1b) :=
      mul_le_mul hε (mul_le_mul b1 w1 (norm_nonneg _) hK1b0) (by positivity) hhe
    have e3 : ‖n77_q9_K2 q σ (Wp s)‖ * ‖W1 s‖ * ‖W1 s‖ ≤ K2b * W1b ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul b2 w1 (norm_nonneg _) hK2b0) w1 (norm_nonneg _)
        (by positivity)
    have e4 : ‖n77_q9_K1 q σ a (Wp s)‖ * ‖W2 s‖ ≤ K1b * W2b :=
      mul_le_mul b1 w2 (norm_nonneg _) hK1b0
    linarith
  have hT := n77_q9_taylor2 hd1 hd2 hM
  -- evaluate
  have hφ1 : φ 1 = n77_q9_f q σ a κ off A B ka kb ε p := by
    simp only [φ, U, n77_q9_U, n77_q9_f, Wp, hWp, one_mul, de, dp]
    congr 2 <;> ring_nf
  have hφ0 : φ 0 = n77_q9_f q σ a κ off A B ka kb ec pc := by
    simp only [φ, U, n77_q9_U, n77_q9_f, Wp, hWp, zero_mul, add_zero]
  have hφ10 : φ1 0 = de * (cexp (-((ec : ℂ) * I)) * n77_q9_K q σ a W0 +
        I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a W0 *
        (I * ((pc : ℂ) * A * ka * cexp ((ka : ℂ) * (ec : ℂ) * I) +
          B * kb * cexp ((kb : ℂ) * (ec : ℂ) * I)))).re +
      dp * ((I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a W0 * A *
        cexp ((ka : ℂ) * (ec : ℂ) * I)).re + κ) := by
    have hW0 : Wp 0 = W0 := by simp only [Wp, hWp, zero_mul, add_zero, W0]
    simp only [φ1, U1, U, n77_q9_U, hW0, W1, n77_q9_W1, zero_mul, add_zero]
    exact n77_q9_re_lin _ _ _ _ _ _ (by ring)
  rw [← hφ1]
  refine hT.trans ?_
  rw [hφ0, hφ10]
  have l1 := n77_q9_lin_le (y := (cexp (-((ec : ℂ) * I)) * n77_q9_K q σ a W0 +
        I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a W0 *
        (I * ((pc : ℂ) * A * ka * cexp ((ka : ℂ) * (ec : ℂ) * I) +
          B * kb * cexp ((kb : ℂ) * (ec : ℂ) * I)))).re) hε
  have l2 := n77_q9_lin_le (y := (I * cexp (-((ec : ℂ) * I)) * n77_q9_K1 q σ a W0 * A *
        cexp ((ka : ℂ) * (ec : ℂ) * I)).re + κ) hp'
  linarith

end MockTheta.N77
