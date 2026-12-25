module

public import MockTheta.N76HBound
public import MockTheta.N76HTaylor
public import MockTheta.N67UMain
public import MockTheta.N54SShift
public import QSeries.Analytic.PolylineShift
public import QSeries.Analytic.LaplaceAmp
import Mathlib.Tactic

/-!
# The saddle point method on a certified polygonal contour (engine of v267–v270)

Notation of v267: `t = −2πix`, `V = n51_gV a`, `F = n54_s_F x ((a−1)/b)` (the integrand of
`I((a−1)/b)` in the variable `w`), `w₀ = log W`, `D(w) = V(w) − V(w₀)`.

`n76_h_good a c x w₀ w` is the condition at one point `w` of a contour, as delivered by the
certificates of Lemmas P362–P365:

* `−π < Im w < 3π`, and above the strip `Re w ≤ 0` and `Re((w − iπ)/x) ≤ 0` (Lemma P362 (ii));
* `Re(D(w)·|t|/t) ≤ −c·min(d², d)`, `d = |w − w₀|` (Lemma P362 (i) turned into (L1) of v19
  Lemma L at the angle `arg x`, as in the proof of Theorem 299).

`n76_h_path a c x B s₀ N W d` says that there is a contour of the shape of v267–v270: a horizontal
ray from `−∞` at a height `≥ 0`, at most `N` segments, a horizontal ray to `+∞` at a height
`≤ 0`, with all points good, vertices within `B` of `w₀`, one segment (the core)
`[w₀ + s₀d, w₀ − s₀d]` through `w₀`, and all other points at distance `≥ s₀` from `w₀`.

`n76_h_engine`: given such contours, `I((a−1)/b) = n67_u_M a W x·(1 + O(|x|))` uniformly
(constants depending only on `c`, `ρ`, `B`, `s₀`, `N`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-- The condition at a point `w` of a certified contour (see the module docstring). -/
def n76_h_good (a c : ℝ) (x w₀ w : ℂ) : Prop :=
  -π < w.im ∧ w.im < 3 * π ∧ (π ≤ w.im → w.re ≤ 0 ∧ ((w - π * I) / x).re ≤ 0) ∧
    ((n51_gV a w - n51_gV a w₀) * (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
      -(c * min (‖w - w₀‖ ^ 2) ‖w - w₀‖)

/-- A certified contour for `I((a − 1)/b)` at `x` (see the module docstring). -/
def n76_h_path (a c : ℝ) (x : ℂ) (B s₀ : ℝ) (N : ℕ) (W d : ℂ) : Prop :=
  ∃ n j : ℕ, ∃ p : ℕ → ℂ, n ≤ N ∧ j < n ∧
    p j = Complex.log W + s₀ * d ∧ p (j + 1) = Complex.log W - s₀ * d ∧
    0 ≤ (p 0).im ∧ (p n).im ≤ 0 ∧ (∀ i ≤ n, ‖p i - Complex.log W‖ ≤ B) ∧
    (∀ i < n, ∀ τ ∈ Icc (0 : ℝ) 1,
      n76_h_good a c x (Complex.log W) (p i + τ * (p (i + 1) - p i))) ∧
    (∀ r : ℝ, 0 ≤ r → n76_h_good a c x (Complex.log W) (p 0 - r) ∧
      n76_h_good a c x (Complex.log W) (p n + r)) ∧
    (∀ i < n, i ≠ j → ∀ τ ∈ Icc (0 : ℝ) 1,
      s₀ ≤ ‖p i + τ * (p (i + 1) - p i) - Complex.log W‖) ∧
    (∀ r : ℝ, 0 ≤ r → s₀ ≤ ‖p 0 - r - Complex.log W‖ ∧ s₀ ≤ ‖p n + r - Complex.log W‖)

/-- **(L2) with (L1)** at a good point: `|F(w)| ≤ 2e^{63π}·|e^{V(w₀)/t}|·e^{−c·min(d², d)/|t|}`. -/
lemma n76_h_good_le {a c : ℝ} {x w₀ w : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4)
    (harg : |arg x| ≤ π / 3) (hxi : 0 ≤ x.im) (h : n76_h_good a c x w₀ w) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (n51_gV a w₀ / (-2 * π * I * x))‖ *
        Real.exp (-(c * min (‖w - w₀‖ ^ 2) ‖w - w₀‖) / ‖-2 * π * I * x‖) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [t, hx0, this, I_ne_zero]
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hL2 := n76_h_F_L2 hx0 hx harg hxi a h1 h2 h3
  refine hL2.trans ?_
  rw [mul_assoc (2 * Real.exp (63 * π))]
  gcongr
  set D : ℂ := (n51_gV a w - n51_gV a w₀) * (((‖t‖ : ℝ) : ℂ) / t)
  have e : n51_gV a w / t = n51_gV a w₀ / t + D * ((1 / ‖t‖ : ℝ) : ℂ) := by
    have hTc : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [D]; push_cast
    field_simp
    ring
  rw [e, Complex.norm_exp, Complex.norm_exp, Complex.add_re, Real.exp_add]
  gcongr
  rw [Complex.re_mul_ofReal]
  have := mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 hT.le)
  simpa [div_eq_mul_inv] using this

/-- **Lemma B (ii)** in the form used near the saddle: for `|Im w| ≤ π − ρ`,
`|F(w) − e^{V(w)/t}| ≤ C·|t|·|e^{V(w)/t}|`. -/
theorem n76_h_near {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → ‖x‖ ≤ 2 * x.re → ∀ (a : ℝ) (w : ℂ),
      |w.im| ≤ π - ρ →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w - cexp (n51_gV a w / (-2 * π * I * x))‖ ≤
        C * ‖(-2 * π * I * x : ℂ)‖ * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  obtain ⟨C, hC, hB⟩ := n49_lemmaB_ii_cone hρ
  refine ⟨C, hC, fun x hx0 hx hcone a w hw ↦ ?_⟩
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hw1 : -π < w.im := by linarith [(abs_le.1 hw).1]
  have hw2 : w.im ≤ π := by linarith [(abs_le.1 hw).2]
  set t : ℂ := -2 * π * I * x
  rw [n62_v_F_strip_eq hxr hcx a hw1 hw2, ← n62_v_expV, ← mul_sub, norm_mul,
    norm_mul (cexp _)]
  have := hB x hx0 hx hcone w hw
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / t)‖ *
        (C * ‖t‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by gcongr
    _ = _ := by ring

/-- The core segment as a real integral. -/
lemma n76_h_seg_core (h : ℂ → ℂ) (w₀ d : ℂ) {s₀ : ℝ} (hs : 0 < s₀) :
    segInt h (w₀ + s₀ * d) (w₀ - s₀ * d) = ∫ s in (-s₀)..s₀, h (w₀ - s * d) * (-d) := by
  set G : ℝ → ℂ := fun s ↦ h (w₀ - s * d) * (-d)
  have e : ∀ τ : ℝ, h (w₀ + s₀ * d + τ * ((w₀ - s₀ * d) - (w₀ + s₀ * d))) *
      ((w₀ - s₀ * d) - (w₀ + s₀ * d)) = ((2 * s₀ : ℝ) : ℂ) * G (2 * s₀ * τ - s₀) := by
    intro τ
    simp only [G]
    rw [show w₀ + s₀ * d + τ * ((w₀ - s₀ * d) - (w₀ + s₀ * d)) =
      w₀ - ((2 * s₀ * τ - s₀ : ℝ) : ℂ) * d by push_cast; ring]
    push_cast; ring
  unfold segInt
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub G
    (by positivity : (2 * s₀ : ℝ) ≠ 0)]
  rw [show 2 * s₀ * 0 - s₀ = -s₀ by ring, show 2 * s₀ * 1 - s₀ = s₀ by ring, real_smul,
    ← mul_assoc]
  push_cast
  have h2 : (2 : ℂ) * s₀ ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hs.ne')
  rw [mul_inv_cancel₀ h2, one_mul]

/-- A ray integral with an exponentially decaying bound. -/
lemma n76_h_ray {g : ℝ → ℂ} {M κ β : ℝ} (hκ : 0 < κ)
    (hg : ∀ r : ℝ, 0 ≤ r → ‖g r‖ ≤ M * Real.exp (-(κ * (r - β)))) :
    ‖∫ r in Ioi (0 : ℝ), g r‖ ≤ M * Real.exp (κ * β) / κ := by
  have e : ∀ r : ℝ, M * Real.exp (-(κ * (r - β))) =
      M * Real.exp (κ * β) * Real.exp ((-κ) * r) := fun r ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint : IntegrableOn (fun r : ℝ ↦ M * Real.exp (κ * β) * Real.exp ((-κ) * r))
      (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine (norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioi).mono
    fun r hr ↦ (e r) ▸ hg r (le_of_lt hr))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- `e^{−κ/τ} ≤ 2τ²/κ²`. -/
lemma n76_h_exp_small {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    Real.exp (-(κ / τ)) ≤ 2 / κ ^ 2 * τ ^ 2 := by
  have hy : 0 < κ / τ := div_pos hκ hτ
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : 2 / κ ^ 2 * τ ^ 2 * (κ / τ) ^ 2 = 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 / κ ^ 2 * τ ^ 2)]

/-- Splitting the decay at a point of distance `≥ s₀`: for `0 < T ≤ 1`, `m ≥ min(s₀², s₀)`. -/
lemma n76_h_rest_pt {c s₀ T m : ℝ} (hc : 0 < c) (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : min (s₀ ^ 2) s₀ ≤ m) (hm0 : 0 ≤ min (s₀ ^ 2) s₀) :
    Real.exp (-(c * m) / T) ≤
      Real.exp (-(c * min (s₀ ^ 2) s₀ / 2 / T)) * Real.exp (-(c * m / 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  set m₀ := min (s₀ ^ 2) s₀
  have h1 : c * m / 2 ≤ c * m / 2 / T := by
    rw [le_div_iff₀ hT]
    have : 0 ≤ c * m / 2 := by have := hm0.trans hm; positivity
    nlinarith
  have h2 : -(c * m) / T = -(c * m / 2 / T) - c * m / 2 / T := by field_simp; ring
  have h3 : c * m₀ / 2 / T ≤ c * m / 2 / T := by gcongr
  rw [h2]; linarith

lemma n76_h_min_le {s₀ d : ℝ} (hs : 0 ≤ s₀) (hd : s₀ ≤ d) :
    min (s₀ ^ 2) s₀ ≤ min (d ^ 2) d :=
  min_le_min (pow_le_pow_left₀ hs hd 2) hd

lemma n76_h_min_ge (d : ℝ) : d - 1 ≤ min (d ^ 2) d :=
  le_min (by nlinarith [sq_nonneg (d - 1 / 2)]) (by linarith)

end MockTheta.N76
