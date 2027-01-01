module

public import MockTheta.N76IP289a
public import QSeries.Analytic.LaplaceAmp
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# v227 Theorem 237 (c): `K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ)`, `|θ| ≤ C|τ|`, on `𝒰`

Setting as in `MockTheta.N76.n76_T237a_full`: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`,
`e = e^{iφ}`, `u = u_s + λe` on `ℒ′`, `u_s = 7π/6`.

The integral of Theorem 237 (a) is evaluated by `QSeries.Analytic.laplace_amp` (Laplace's method
with complex `t` and an amplitude, constants uniform in the data) with `t = τ`,
`V(λ) = Ψ(u) − Ψ(u_s)`, amplitude `g = 𝔞 = e^{iu/2}(1 − z)^{−1/2}` and `f = 𝔞𝔅_φe^{V/τ}`:

* near the saddle `Ψ` is the principal `Ψ₁(u) = −u²/2 + Li₂(e^{iû})/2 + πû` (`n76_it_P1`), with
  `Ψ₁′(u_s) = 0`, `Ψ₁″(u_s) = −1 − e^{−2πi/3}/2 = −(√3/2)e^{−iπ/6}`; the Taylor bounds of order 4
  for `Ψ₁(u_s + w)` and order 2 for `𝔞(u_s + w)` on `|w| ≤ 1/4` come from Cauchy's estimate
  (`QSeries.Analytic.norm_sub_taylor_le_of_sphere`), so `A₂ = Ψ₁″(u_s)e^{2iφ}`,
  `A₃ = Ψ₁‴(u_s)e^{3iφ}/6`, `g₁ = 𝔞′(u_s)e^{iφ}` have φ-independent bounds;
* (L1) is Lemma P290 (d) (`h ≥ 0.1·min(λ², |λ|)`), the bounds on `𝔞`, `𝔅_φ` are Lemma P289 (c);
* the leading term: `−i·c₀·e^{iφ}·(2πτ/(−A₂))^{1/2}·𝔞(u_s) = (2/√3)^{1/2}e^{τ/8}`
  (`n76_it_main`), with `𝔞(u_s) = e^{5πi/12}`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-! ### `Ψ` and `𝔞` near the saddle -/

/-- `Ψ₁(u) = −u²/2 + Li₂(e^{iû})/2 + πû` with the principal `Li₂`. -/
def n76_it_P1 (u : ℂ) : ℂ := -u ^ 2 / 2 + n69_f_A1 (u + π / 2) / 2 + π * (u + π / 2)

/-- `Ψ₁′(u)`. -/
def n76_it_dP1 (u : ℂ) : ℂ := -u + n69_f_D1 (u + π / 2) / 2 + π

/-- `Ψ₁″(u)`. -/
def n76_it_d2P1 (u : ℂ) : ℂ := -1 + n69_f_S (u + π / 2) / 2

/-- `𝔞₁(u) = e^{iu/2}(1 − e^{iû})^{−1/2}`, principal root. -/
def n76_it_a1 (u : ℂ) : ℂ := cexp (I * u / 2) * n76_sqA (u + π / 2)

/-- `Ψ₁(u_s + w) − Ψ₁(u_s)`. -/
def n76_it_G (w : ℂ) : ℂ := n76_it_P1 (7 * π / 6 + w) - n76_it_P1 (7 * π / 6)

/-- `𝔞₁(u_s + w)`. -/
def n76_it_Ga (w : ℂ) : ℂ := n76_it_a1 (7 * π / 6 + w)

lemma n76_it_hasDerivAt_P1 {u : ℂ} (hu : u + π / 2 ∈ n76_W) :
    HasDerivAt n76_it_P1 (n76_it_dP1 u) u := by
  have hA := (n69_f_hasDerivAt_A1 (n69_f_mem_of_strip hu)).comp u ((hasDerivAt_id u).add_const
    ((π : ℂ) / 2))
  have h := (((hasDerivAt_id u).pow 2).neg.div_const 2).add (hA.div_const 2) |>.add
    (((hasDerivAt_id u).add_const ((π : ℂ) / 2)).const_mul (π : ℂ))
  refine h.congr_deriv ?_
  simp only [n76_it_dP1, id]
  ring

lemma n76_it_hasDerivAt_dP1 {u : ℂ} (hu : u + π / 2 ∈ n76_W) :
    HasDerivAt n76_it_dP1 (n76_it_d2P1 u) u := by
  have hD := (n69_f_hasDerivAt_D1 (n69_f_mem_of_strip hu)).comp u ((hasDerivAt_id u).add_const
    ((π : ℂ) / 2))
  have h := ((hasDerivAt_id u).neg.add (hD.div_const 2)).add_const (π : ℂ)
  refine h.congr_deriv ?_
  simp only [n76_it_d2P1, id]
  ring

/-- The open set `{w : u_s + w + π/2 ∈ W}`. -/
def n76_it_Ow : Set ℂ := {w | 7 * π / 6 + w + π / 2 ∈ n76_W}

lemma n76_it_isOpen_Ow : IsOpen n76_it_Ow :=
  n76_isOpen_W.preimage (by fun_prop)

lemma n76_it_ball_sub {w : ℂ} (hw : ‖w‖ < 1) : w ∈ n76_it_Ow := by
  have hpi := Real.pi_gt_three
  have h1 := abs_re_le_norm w
  simp only [n76_it_Ow, n76_W, mem_ofPred_eq, add_re, ofReal_re, div_ofNat_re, mul_re,
    re_ofNat, im_ofNat, ofReal_im, mul_zero, sub_zero]
  have h2 := abs_le.1 (h1.trans hw.le)
  rw [abs_lt]
  constructor <;> linarith

lemma n76_it_hasDerivAt_G {w : ℂ} (hw : w ∈ n76_it_Ow) :
    HasDerivAt n76_it_G (n76_it_dP1 (7 * π / 6 + w)) w := by
  have h := (n76_it_hasDerivAt_P1 (u := 7 * π / 6 + w) hw).comp_const_add (7 * π / 6 : ℂ) w
  exact h.sub_const (n76_it_P1 (7 * π / 6))

lemma n76_it_hasDerivAt_dG {w : ℂ} (hw : w ∈ n76_it_Ow) :
    HasDerivAt (fun w ↦ n76_it_dP1 (7 * π / 6 + w)) (n76_it_d2P1 (7 * π / 6 + w)) w := by
  exact (n76_it_hasDerivAt_dP1 (u := 7 * π / 6 + w) hw).comp_const_add (7 * π / 6 : ℂ) w

lemma n76_it_diff_G : DifferentiableOn ℂ n76_it_G n76_it_Ow := fun w hw ↦
  (n76_it_hasDerivAt_G hw).differentiableAt.differentiableWithinAt

lemma n76_it_diff_Ga : DifferentiableOn ℂ n76_it_Ga n76_it_Ow := by
  intro w hw
  have h1 : DifferentiableAt ℂ n76_sqA (7 * π / 6 + w + π / 2) :=
    (n76_sqA_diff.differentiableAt (((isOpen_lt continuous_const continuous_im).union
      n76_isOpen_W).mem_nhds (Or.inr hw)))
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ n76_sqA (7 * π / 6 + w + π / 2)) w :=
    h1.comp (f := fun w : ℂ ↦ 7 * π / 6 + w + π / 2) w (by fun_prop)
  exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * (7 * π / 6 + w) / 2)) w).mul
    h2).differentiableWithinAt

lemma n76_it_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `1 − e^{5πi/3} = e^{πi/3}`. -/
lemma n76_it_one_sub : 1 - cexp (I * (5 * π / 3)) = cexp (I * (π / 3)) := by
  have h := n69_f_log_s
  have h1 : 1 - cexp (I * (5 * π / 3)) ≠ 0 := by
    intro h0; rw [h0, Complex.log_zero] at h
    have := congrArg Complex.im h
    simp at this
    linarith [Real.pi_pos]
  rw [← h, Complex.exp_log h1]

lemma n76_it_e53 : cexp (I * (5 * π / 3)) = cexp (-(I * (π / 3))) := by
  rw [show I * (5 * π / 3) = -(I * (π / 3)) + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- `Ψ₁′(u_s) = 0`. -/
lemma n76_it_dP1_s : n76_it_dP1 (7 * π / 6) = 0 := by
  have e : (7 * π / 6 : ℂ) + π / 2 = 5 * π / 3 := by ring
  rw [n76_it_dP1, e, n69_f_D1, n69_f_log_s]
  ring_nf
  rw [I_sq]; ring

/-- `Ψ₁″(u_s) = −1 − e^{−2πi/3}/2`. -/
lemma n76_it_d2P1_s : n76_it_d2P1 (7 * π / 6) = -1 - cexp (-(I * (2 * π / 3))) / 2 := by
  have e : (7 * π / 6 : ℂ) + π / 2 = 5 * π / 3 := by ring
  rw [n76_it_d2P1, e, n69_f_S, n76_it_one_sub, n76_it_e53, neg_div, ← Complex.exp_sub]
  ring_nf

/-- `1 + e^{−2πi/3}/2 = (√3/2)e^{−iπ/6}`. -/
lemma n76_it_F2 : 1 + cexp (-(I * (2 * π / 3))) / 2 =
    ((Real.sqrt 3 / 2 : ℝ) : ℂ) * cexp (-(π / 6) * I) := by
  have h1 : cexp (-(I * (2 * π / 3))) = ((-(1 / 2) : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2)) : ℝ) * I := by
    rw [show -(I * (2 * π / 3)) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
  have h2 : cexp (-(π / 6) * I) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((-(1 / 2)) : ℝ) * I := by
    rw [show -(π / 6 : ℂ) * I = ((-(π / 6)) : ℝ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
  rw [h1, h2]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, n76_it_sqrt3]; norm_num
  push_cast
  linear_combination (-1 / 4) * h3

/-- `(re^{iθ})^s = e^{(log r + iθ)s}` for `r > 0`, `−π < θ ≤ π`. -/
lemma n76_it_cpow {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) (s : ℂ) :
    ((r : ℂ) * cexp (θ * I)) ^ s = cexp ((Real.log r + θ * I) * s) := by
  have hne : (r : ℂ) * cexp (θ * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  rw [cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using h1) (by simpa using h2)]

/-- `𝔞(u_s) = e^{5πi/12}`. -/
lemma n76_it_Ga0 : n76_it_Ga 0 = cexp (5 * π / 12 * I) := by
  have e : (7 * π / 6 : ℂ) + 0 + π / 2 = 5 * π / 3 := by ring
  rw [n76_it_Ga, n76_it_a1, n76_sqA, e, n76_it_one_sub]
  have h : cexp (I * (π / 3)) ^ (-1 / 2 : ℂ) = cexp (-(π / 6) * I) := by
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
    · congr 1; ring
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  rw [h, ← Complex.exp_add]
  congr 1; ring

/-- The leading term: `−i·c₀·e^{iφ}·(2πτ/(−A₂))^{1/2}·𝔞(u_s) = (2/√3)^{1/2}e^{τ/8}` with
`A₂ = Ψ₁″(u_s)e^{2iφ}`. -/
lemma n76_it_main {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    -I * n76_cz0 (ρ * cexp (φ * I)) * cexp (φ * I) *
      ((2 * π * (ρ * cexp (φ * I)) / (-(n76_it_d2P1 (7 * π / 6) * cexp (φ * I) ^ 2))) ^
        (1 / 2 : ℂ) * n76_it_Ga 0) =
      (Real.sqrt (2 / Real.sqrt 3) : ℂ) * cexp (ρ * cexp (φ * I) / 8) := by
  have hpi := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e1 : 2 * π * (ρ * cexp (φ * I)) / (-(n76_it_d2P1 (7 * π / 6) * cexp (φ * I) ^ 2)) =
      ((4 * π * ρ / Real.sqrt 3 : ℝ) : ℂ) * cexp ((π / 6 - φ : ℝ) * I) := by
    rw [n76_it_d2P1_s, show -((-1 - cexp (-(I * (2 * π / 3))) / 2) * cexp (φ * I) ^ 2) =
      (1 + cexp (-(I * (2 * π / 3))) / 2) * cexp (φ * I) ^ 2 by ring, n76_it_F2]
    have hne : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * cexp (-(π / 6) * I) * cexp (φ * I) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _))
        (pow_ne_zero _ (Complex.exp_ne_zero _))
    rw [div_eq_iff hne]
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs3.ne'
    have hx : cexp ((π / 6 - φ : ℝ) * I) * cexp (-(π / 6) * I) * cexp (φ * I) ^ 2 =
        cexp (φ * I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [show ((4 * π * ρ / Real.sqrt 3 : ℝ) : ℂ) * cexp ((π / 6 - φ : ℝ) * I) *
        (((Real.sqrt 3 / 2 : ℝ) : ℂ) * cexp (-(π / 6) * I) * cexp (φ * I) ^ 2) =
        (((4 * π * ρ / Real.sqrt 3) * (Real.sqrt 3 / 2) : ℝ) : ℂ) *
          (cexp ((π / 6 - φ : ℝ) * I) * cexp (-(π / 6) * I) * cexp (φ * I) ^ 2) by
        push_cast; ring, hx,
      show (4 * π * ρ / Real.sqrt 3) * (Real.sqrt 3 / 2) = 2 * π * ρ by field_simp; ring]
    push_cast; ring
  have e2 : (2 * π * (ρ * cexp (φ * I)) : ℂ) = ((2 * π * ρ : ℝ) : ℂ) * cexp (φ * I) := by
    push_cast; ring
  rw [e1, n76_it_cpow (by positivity) (by linarith) (by linarith), n76_it_Ga0, n76_cz0, e2,
    n76_it_cpow (by positivity) (by linarith) (by linarith)]
  have hI : -I = cexp (-(π / 2) * I) := by
    rw [show (-(π / 2 : ℂ)) * I = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  have hsq : (Real.sqrt (2 / Real.sqrt 3) : ℂ) =
      cexp (((Real.log (4 * π * ρ / Real.sqrt 3) - Real.log (2 * π * ρ)) / 2 : ℝ)) := by
    rw [← ofReal_exp]
    congr 1
    have hl : Real.log (4 * π * ρ / Real.sqrt 3) = Real.log (2 / Real.sqrt 3) +
        Real.log (2 * π * ρ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp; ring
    rw [hl, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1; ring
  rw [hI, hsq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### Taylor bounds near the saddle -/

lemma n76_it_cball_sub : closedBall (0 : ℂ) (1 / 2) ⊆ n76_it_Ow := fun w hw ↦
  n76_it_ball_sub (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) (by norm_num))

lemma n76_it_bound_sphere {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F n76_it_Ow) :
    ∃ B : ℝ, ∀ z ∈ sphere (0 : ℂ) (1 / 2), ‖F z‖ ≤ B :=
  (isCompact_sphere (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hF.mono (sphere_subset_closedBall.trans n76_it_cball_sub)).continuousOn)

lemma n76_it_zero_mem : (0 : ℂ) ∈ n76_it_Ow := n76_it_ball_sub (by simp)

lemma n76_it_deriv_G_eq : deriv n76_it_G =ᶠ[𝓝 0] fun w ↦ n76_it_dP1 (7 * π / 6 + w) :=
  Filter.eventuallyEq_of_mem (n76_it_isOpen_Ow.mem_nhds n76_it_zero_mem)
    fun _ hw ↦ (n76_it_hasDerivAt_G hw).deriv

/-- `|Ψ₁(u_s + w) − Ψ₁(u_s) − Ψ₁″(u_s)w²/2 − Ψ₁‴(u_s)w³/6| ≤ C₄|w|⁴` for `|w| ≤ 1/4`. -/
lemma n76_it_taylor_G : ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ w : ℂ, ‖w‖ ≤ 1 / 4 →
    ‖n76_it_G w - n76_it_d2P1 (7 * π / 6) / 2 * w ^ 2 - iteratedDeriv 3 n76_it_G 0 / 6 * w ^ 3‖ ≤
      C₄ * ‖w‖ ^ 4 := by
  obtain ⟨B, hB⟩ := n76_it_bound_sphere n76_it_diff_G
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (1 / 2) (by simp))
  refine ⟨32 * B, by positivity, fun w hw ↦ ?_⟩
  have h := norm_sub_taylor_le_of_sphere (by norm_num : (0 : ℝ) < 1 / 2)
    (n76_it_diff_G.mono n76_it_cball_sub) hB 4 (z := w) (by linarith)
  have h0 : n76_it_G 0 = 0 := by simp [n76_it_G]
  have h1 : iteratedDeriv 1 n76_it_G 0 = 0 := by
    rw [iteratedDeriv_one, (n76_it_hasDerivAt_G n76_it_zero_mem).deriv, add_zero, n76_it_dP1_s]
  have h2 : iteratedDeriv 2 n76_it_G 0 = n76_it_d2P1 (7 * π / 6) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, n76_it_deriv_G_eq.deriv_eq,
      (n76_it_hasDerivAt_dG n76_it_zero_mem).deriv, add_zero]
  have hs : ∑ n ∈ Finset.range 4, iteratedDeriv n n76_it_G 0 / n.factorial * w ^ n =
      n76_it_d2P1 (7 * π / 6) / 2 * w ^ 2 + iteratedDeriv 3 n76_it_G 0 / 6 * w ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, iteratedDeriv_zero,
      h0, h1, h2]
    simp [Nat.factorial]
  rw [hs] at h
  rw [sub_sub]
  refine h.trans (le_of_eq ?_)
  rw [div_pow]; field_simp; ring

/-- `|𝔞₁(u_s + w) − 𝔞₁(u_s) − 𝔞₁′(u_s)w| ≤ L|w|²` for `|w| ≤ 1/4`. -/
lemma n76_it_taylor_Ga : ∃ L : ℝ, 0 ≤ L ∧ ∀ w : ℂ, ‖w‖ ≤ 1 / 4 →
    ‖n76_it_Ga w - n76_it_Ga 0 - deriv n76_it_Ga 0 * w‖ ≤ L * ‖w‖ ^ 2 := by
  obtain ⟨B, hB⟩ := n76_it_bound_sphere n76_it_diff_Ga
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (1 / 2) (by simp))
  refine ⟨8 * B, by positivity, fun w hw ↦ ?_⟩
  have h := norm_sub_taylor_le_of_sphere (by norm_num : (0 : ℝ) < 1 / 2)
    (n76_it_diff_Ga.mono n76_it_cball_sub) hB 2 (z := w) (by linarith)
  have hs : ∑ n ∈ Finset.range 2, iteratedDeriv n n76_it_Ga 0 / n.factorial * w ^ n =
      n76_it_Ga 0 + deriv n76_it_Ga 0 * w := by
    simp [Finset.sum_range_succ]
  rw [hs, ← sub_sub] at h
  refine h.trans (le_of_eq ?_)
  rw [div_pow]; field_simp; ring

/-! ### The line `ℒ′` -/

lemma n76_it_Psi_eq {u : ℂ} (hu : u + π / 2 ∈ n76_W) : n69_f_Psi u = n76_it_P1 u := by
  rw [n69_f_Psi, n76_it_P1, n76_L_eq_W hu]; rfl

lemma n76_it_mem_S {φ : ℝ} (hs : 0 < Real.sin φ) (s : ℝ) :
    (7 * π / 6 + s * cexp (φ * I) + π / 2 : ℂ) ∈ n76_Sphi φ := by
  rw [show (7 * π / 6 + s * cexp (φ * I) + π / 2 : ℂ) = ((5 * π / 3 : ℝ) : ℂ) + s * cexp (φ * I) by
    push_cast; ring]
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs] <;> linarith

lemma n76_it_cont {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ2 : φ < π / 2) :
    Continuous (fun s : ℝ ↦ n69_f_Psi (7 * π / 6 + s * cexp (φ * I))) ∧
    Continuous (fun s : ℝ ↦ n76_sq (7 * π / 6 + s * cexp (φ * I) + π / 2)) ∧
    Continuous (fun s : ℝ ↦
      n48_fB (ρ * cexp (φ * I)) φ (7 * π / 6 + s * cexp (φ * I) + π / 2)) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hl : Continuous (fun s : ℝ ↦ (7 * π / 6 + s * cexp (φ * I) + π / 2 : ℂ)) := by fun_prop
  have h289 := n76_P289b hρ hφ0 hφ2
  refine ⟨continuous_iff_continuousAt.2 fun l ↦ (n69_f_hasDerivAt_Psi hs l).continuousAt,
    h289.2.2.1.continuousOn.comp_continuous hl (n76_it_mem_S hs),
    h289.1.continuousOn.comp_continuous hl (n76_it_mem_S hs)⟩

set_option maxHeartbeats 1000000 in
/-- **Theorem 237 (c)** of v227: on `𝒰`, `K₋(τ) = (2/√3)^{1/2}·e^{−iV/(2τ)}·(1 + θ(τ))` with
`|θ(τ)| ≤ C·|τ|`, `C` absolute.

Scope: `τ = ρe^{iφ}` with `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2` (the region `𝒰`); `K₋ = n76_Km`,
`V = Vcl`; the proof is Laplace's method (`QSeries.Analytic.laplace_amp`) applied to Theorem 237
(a), not the text's explicit odd-term cancellation (which `laplace_amp` contains).

[formalises: v227 Theorem 237 (c)] -/
theorem n76_T237c : ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
    ∃ θ : ℂ, n76_Km (ρ * cexp (φ * I)) = (Real.sqrt (2 / Real.sqrt 3) : ℂ) *
      cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * (1 + θ) ∧ ‖θ‖ ≤ C * ρ := by
  have hpi := Real.pi_pos
  obtain ⟨C₄, hC₄, hT⟩ := n76_it_taylor_G
  obtain ⟨L, hL, hTa⟩ := n76_it_taylor_Ga
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  set ℓ₀ := π / 3 * Real.sin (π / 12) with hℓ₀def
  have hs12 : 0 < Real.sin (π / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hℓ₀ : 0 < ℓ₀ := by positivity
  set Cl := n76_Cl ℓ₀
  have hCl : 0 ≤ Cl := by
    have hs4 : Real.sin (π / 12) ≤ Real.sin (π / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    exact (norm_nonneg _).trans (n76_P289c (ρ := 1 / 4) (φ := π / 4) (by norm_num) (by norm_num)
      (by positivity) (by linarith) hℓ₀ (by simp only [ℓ₀]; gcongr) 0).2
  set Cc := Cl * (1 + Cl) + 1 with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp (c := 0.1) (r := 1 / 4) (C₄ := C₄)
    (Φ3 := ‖iteratedDeriv 3 n76_it_G 0‖ / 6) (C := Cc) (G0 := ‖n76_it_Ga 0‖)
    (G1 := ‖deriv n76_it_Ga 0‖) (L := L) (by norm_num) (by norm_num) hC₄ (by positivity) hCc0
    (norm_nonneg _) (norm_nonneg _) hL
  set c := Real.sqrt (2 / Real.sqrt 3) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  set C₁ := 1 / 4 + Real.exp (1 / 16) * |K| / (c * Real.sqrt (2 * π)) with hC₁
  set C₂ := (|Cb| / c + 1) / T₀ with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set E := cexp (-(I * Vcl) / (2 * τ)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hφ0 : 0 < φ := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hnτ : ‖τ‖ = ρ := n76_gc_norm_tau hρ hτ
  have hτ0 : τ ≠ 0 := by intro h; rw [h, norm_zero] at hnτ; linarith
  have hne : ‖cexp (φ * I)‖ = 1 := norm_exp_ofReal_mul_I φ
  have hd : ((‖τ‖ : ℝ) : ℂ) / τ = cexp (-(φ * I)) := by
    have hρC : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    rw [hnτ, hτ, Complex.exp_neg]; field_simp
  by_cases hρT : ρ ≤ T₀
  · -- Laplace's method
    set V : ℝ → ℂ := fun s ↦
      -(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + s * cexp (φ * I))) with hV
    set g : ℝ → ℂ := fun s ↦ cexp (I * (7 * π / 6 + s * cexp (φ * I)) / 2) *
      n76_sq (7 * π / 6 + s * cexp (φ * I) + π / 2) with hg
    set Bf : ℝ → ℂ := fun s ↦ n48_fB τ φ (7 * π / 6 + s * cexp (φ * I) + π / 2) with hBf
    set f : ℝ → ℂ := fun s ↦ g s * Bf s * cexp (V s / τ) with hf
    set A2 := n76_it_d2P1 (7 * π / 6) * cexp (φ * I) ^ 2 with hA2
    set A3 := iteratedDeriv 3 n76_it_G 0 / 6 * cexp (φ * I) ^ 3 with hA3
    set g1 := deriv n76_it_Ga 0 * cexp (φ * I) with hg1
    obtain ⟨hcΨ, hcsq, hcB⟩ := n76_it_cont hρ hφ0 hφ2
    have hcV : Continuous V := continuous_const.sub hcΨ |>.neg
    have hcg : Continuous g := (by fun_prop : Continuous fun s : ℝ ↦
      cexp (I * (7 * π / 6 + s * cexp (φ * I)) / 2)).mul hcsq
    have hcf : Continuous f := (hcg.mul hcB).mul (hcV.div_const τ).cexp
    have hW : ∀ s : ℝ, |s| ≤ 1 / 4 → (s : ℂ) * cexp (φ * I) ∈ n76_it_Ow := fun s hs' ↦
      n76_it_ball_sub (by rw [norm_mul, hne, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hWs : (7 * π / 6 : ℂ) + π / 2 ∈ n76_W := by
      have := n76_it_zero_mem; simp only [n76_it_Ow, mem_ofPred_eq, add_zero] at this; exact this
    have hℓ : ℓ₀ ≤ π / 3 * Real.sin φ := by
      simp only [ℓ₀]; gcongr
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ2.le hφ1
    have h289 : ∀ s : ℝ, ‖Bf s - 1‖ ≤ Cl * ρ ∧ ‖g s‖ ≤ Cl := fun s ↦ by
      obtain ⟨h1, h2⟩ := n76_P289c hρ hρ2 hφ0 hφ2 hℓ₀ hℓ s
      have e1 : (7 * π / 6 + s * cexp (φ * I) : ℂ) + π / 2 = 5 * π / 3 + s * cexp (φ * I) := by ring
      have e2 : I * (7 * π / 6 + s * cexp (φ * I) : ℂ) / 2 =
          I * ((5 * π / 3 + s * cexp (φ * I)) - π / 2) / 2 := by
        ring
      simp only [Bf, g, e1, e2]
      exact ⟨h1, h2⟩
    have hBb : ∀ s : ℝ, ‖Bf s‖ ≤ 1 + Cl / 2 := fun s ↦ by
      have h1 := norm_sub_norm_le (Bf s) 1
      rw [norm_one] at h1
      have : Cl * ρ ≤ Cl / 2 := by nlinarith
      linarith [(h289 s).1]
    have hexp1 : ∀ s : ℝ, 1 ≤ Real.exp (Cc * |s|) := fun s ↦
      Real.one_le_exp (by positivity)
    obtain ⟨hint, hbd⟩ := hK τ hτ0 (by rw [hnτ]; exact hρT) 0 A2 A3 (n76_it_Ga 0) g1 V f g
      (by rw [hA3, norm_mul, norm_pow, hne, one_pow, mul_one, norm_div]; simp)
      le_rfl (by rw [hg1, norm_mul, hne, mul_one]) hcV.measurable hcg.measurable
      hcf.aestronglyMeasurable
      (fun s hs' ↦ by
        have hVs : V s = n76_it_G (s * cexp (φ * I)) := by
          simp only [V, n76_it_G]
          rw [n76_it_Psi_eq hWs, n76_it_Psi_eq (by simpa [n76_it_Ow] using hW s hs')]
          ring
        have h := hT (s * cexp (φ * I)) (by
          rw [norm_mul, hne, Complex.norm_real, Real.norm_eq_abs]; linarith)
        rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs,
          (by decide : Even 4).pow_abs] at h
        rw [hVs, hA2, hA3]
        refine le_of_eq_of_le ?_ h
        congr 1; ring)
      (fun s ↦ by
        rw [hd, sub_zero]
        have h1 := (n69_f_P290 hφ1 hφ2.le).2.2.2 s
        have e3 : (V s * cexp (-(φ * I))).re = -n69_f_h φ s := by
          simp only [V, n69_f_h]; rw [← neg_re]; ring_nf
        rw [e3]; linarith)
      (fun s hs' ↦ by
        have hgs : g s = n76_it_Ga (s * cexp (φ * I)) := by
          simp only [g, n76_it_Ga, n76_it_a1]
          rw [n76_sq_eq_W (by simpa [n76_it_Ow] using hW s hs')]
          rfl
        have h := hTa (s * cexp (φ * I)) (by
          rw [norm_mul, hne, Complex.norm_real, Real.norm_eq_abs]; linarith)
        rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
        rw [hgs, hg1]
        refine le_of_eq_of_le ?_ h
        congr 1; ring)
      (fun s ↦ by
        have h2 : Cl ≤ Cc := by nlinarith
        exact (h289 s).2.trans (h2.trans (le_mul_of_one_le_right hCc0 (hexp1 s))))
      (fun s ↦ by
        simp only [f, norm_mul]
        have h4 : Cl * (1 + Cl / 2) ≤ Cc := by nlinarith
        have h5 : ‖g s‖ * ‖Bf s‖ ≤ Cl * (1 + Cl / 2) :=
          mul_le_mul (h289 s).2 (hBb s) (norm_nonneg _) hCl
        have h6 : Cc ≤ Cc * Real.exp (Cc * |s|) := le_mul_of_one_le_right hCc0 (hexp1 s)
        exact mul_le_mul_of_nonneg_right (h5.trans (h4.trans h6)) (norm_nonneg _))
      (fun s _ ↦ by
        have e4 : f s - cexp (V s / τ) * g s = g s * (Bf s - 1) * cexp (V s / τ) := by
          simp only [f]; ring
        rw [e4, norm_mul, norm_mul, hnτ]
        have h4 : Cl * Cl ≤ Cc := by nlinarith
        have h5 : ‖g s‖ * ‖Bf s - 1‖ ≤ Cl * (Cl * ρ) :=
          mul_le_mul (h289 s).2 (h289 s).1 (norm_nonneg _) hCl
        have h6 : Cl * (Cl * ρ) ≤ Cc * ρ := by rw [← mul_assoc]; gcongr
        exact mul_le_mul_of_nonneg_right (h5.trans h6) (norm_nonneg _))
    set M := (2 * π * τ / (-A2)) ^ (1 / 2 : ℂ) * cexp (0 / τ) * n76_it_Ga 0 with hM
    have hmain := n76_it_main hρ hφ1 hφ2
    rw [← hτ, ← hA2] at hmain
    have hM' : -I * n76_cz0 τ * cexp (φ * I) * M = c * cexp (τ / 8) := by
      rw [hM, zero_div, Complex.exp_zero, mul_one, hmain]
    have hKm := (n76_T237a_full hρ hρ2 hφ1 hφ2).2
    rw [← hτ, ← hE] at hKm
    have hfe : (∫ l : ℝ, cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
        n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        n48_fB τ φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ)) =
        ∫ s, f s := rfl
    rw [hfe] at hKm
    refine ⟨(cexp (τ / 8) - 1) + (-I * n76_cz0 τ * cexp (φ * I)) * ((∫ s, f s) - M) / c, ?_, ?_⟩
    · rw [hKm]
      have : -I * n76_cz0 τ * E * cexp (φ * I) * ∫ s, f s =
          E * ((-I * n76_cz0 τ * cexp (φ * I) * M) +
            (-I * n76_cz0 τ * cexp (φ * I)) * ((∫ s, f s) - M)) := by ring
      rw [this, hM']
      field_simp
      ring
    · have hb1 : ‖cexp (τ / 8) - 1‖ ≤ ρ / 4 := by
        have h := Complex.norm_exp_sub_one_le (x := τ / 8) (by
          rw [norm_div, hnτ]; simp; linarith)
        rw [norm_div, hnτ] at h; simp at h; linarith
      have hc0 := n76_gt_norm_c0 (φ := φ) hρ hρ2
      rw [← hτ] at hc0
      have hbd' : ‖(∫ s, f s) - M‖ ≤ |K| * ρ ^ (3 / 2 : ℝ) := by
        refine hbd.trans ?_
        rw [hnτ, zero_div, Complex.exp_zero, norm_one, mul_one]
        gcongr; exact le_abs_self K
      have hr32 : ρ ^ (3 / 2 : ℝ) = ρ * Real.sqrt ρ := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hρ, Real.rpow_one,
          Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (2 * π * ρ) = Real.sqrt (2 * π) * Real.sqrt ρ :=
        Real.sqrt_mul (by positivity) ρ
      have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
      have hs2 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
      have hb2 : ‖(-I * n76_cz0 τ * cexp (φ * I)) * ((∫ s, f s) - M) / c‖ ≤
          Real.exp (1 / 16) * |K| / (c * Real.sqrt (2 * π)) * ρ := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, hne, one_mul,
          mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
        calc ‖n76_cz0 τ‖ * ‖(∫ s, f s) - M‖ / c
            ≤ (Real.sqrt (2 * π * ρ))⁻¹ * Real.exp (1 / 16) * (|K| * ρ ^ (3 / 2 : ℝ)) / c := by
              gcongr
          _ = _ := by
              rw [hr32, hsq]; field_simp
      calc ‖(cexp (τ / 8) - 1) + (-I * n76_cz0 τ * cexp (φ * I)) * ((∫ s, f s) - M) / c‖
          ≤ ρ / 4 + Real.exp (1 / 16) * |K| / (c * Real.sqrt (2 * π)) * ρ :=
            (norm_add_le _ _).trans (add_le_add hb1 hb2)
        _ = C₁ * ρ := by rw [hC₁]; ring
        _ ≤ (C₁ + C₂) * ρ := by nlinarith
  · -- `ρ > T₀`: the bound of (b)
    push Not at hρT
    refine ⟨n76_Km τ / (c * E) - 1, by field_simp; ring, ?_⟩
    have hb := hCb ρ φ hρ hρ2 hφ1 hφ2
    rw [← hτ, ← n76_gt_norm_V (φ := φ) hρ, ← hτ, ← hE] at hb
    have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
    have h1 : ‖n76_Km τ / (c * E) - 1‖ ≤ |Cb| / c + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      refine add_le_add ?_ le_rfl
      rw [div_le_div_iff₀ (by positivity) hc]
      calc ‖n76_Km τ‖ * c ≤ Cb * ‖E‖ * c := by gcongr
        _ ≤ |Cb| * (c * ‖E‖) := by
          rw [show Cb * ‖E‖ * c = Cb * (c * ‖E‖) by ring]
          exact mul_le_mul_of_nonneg_right (le_abs_self Cb) (by positivity)
    have h2 : |Cb| / c + 1 ≤ C₂ * ρ := by
      rw [hC₂, div_mul_eq_mul_div, le_div_iff₀ hT₀]
      have : 0 ≤ |Cb| / c + 1 := by positivity
      nlinarith
    nlinarith

end MockTheta.N76
