module

public import MockTheta.N48FP268
public import QSeries.Analytic.SectorRotation
public import QSeries.Analytic.LineStrip
import Mathlib.Tactic

/-!
# v218 Lemma P268 (a): rotating the Laplace contour of `ρ̂` across the poles

For `τ = ρe^{iφ}` (`ρ > 0`, `0 < φ < π/2`) and `Im û > 0`, the Laplace integral
`∫₀^∞ e^{−s/τ}ρ̂(e^{iû}, s) ds` is moved to the ray of direction `φ`. Term by term,
`e^{−s/τ}·rhoTerm_n(s) = c_n(G₁/D₁ + G₂/D₂)` with `G, D` entire; `D₁` has no zero in the closed
sector `ℝ₊ + ℝ₊e^{iφ}`, the zeros of `D₂` there are the simple zeros
`s_{n,k} = πn(û − 2πk)`, `k ≤ k₀` (in oblique coordinates `s = a + ce^{iφ}`: `c = πn·Im û/sin φ`,
`a = πn(A(û) − 2πk)` with `A(x) = Re x − Im x·cot φ`). The parallelograms `[0, R_M]·(1, e^{iφ})`
with `R_M = πn(β + 2πM + π)`, `β = A(û) − 2πk₀ ∈ (0, 2π)`, contain the zeros with
`k₀ − M ≤ k ≤ k₀`, their far sides keep a fixed distance from the poles, and
`pgramInt_div_eq_sum_residues` gives the boundary integral `Σ_{j ≤ M} (z̃_{k₀}p^j)^n/n`,
`p = e^{−2π²/τ}`; `integral_ray_sub_ray_of_pgram_exp` gives the rotation for each `n`. The sum
over `n` is taken under both integrals (the bounds of Lemma P268 (c)), and the double series
`Σ_{n,j} (z̃_{k₀}p^j)^n/n` is summed over `n` first: `Σ_j −log(1 − z̃_{k₀ − j})`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N52

open MockTheta.V210 MockTheta.N48

/-! ### Oblique coordinates -/

/-- The oblique coordinate `A(x) = Re x − Im x·cot φ`: `x = A(x) + (Im x/sin φ)e^{iφ}`. -/
def n52_rot_A (φ : ℝ) (x : ℂ) : ℝ := x.re - x.im * Real.cos φ / Real.sin φ

lemma n52_rot_obl {φ : ℝ} (hs : Real.sin φ ≠ 0) (x : ℂ) :
    x = (n52_rot_A φ x : ℂ) + ((x.im / Real.sin φ : ℝ) : ℂ) * cexp (φ * I) := by
  apply Complex.ext
  · simp only [n52_rot_A, add_re, ofReal_re, mul_re, ofReal_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, zero_mul, sub_zero]
    field_simp; ring
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      zero_mul, add_zero, zero_add]
    field_simp

lemma n52_rot_A_add {φ : ℝ} (hs : Real.sin φ ≠ 0) (x : ℂ) (a t : ℝ) :
    n52_rot_A φ (x + a + t * cexp (φ * I)) = n52_rot_A φ x + a := by
  simp only [n52_rot_A, add_re, ofReal_re, mul_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_mul, sub_zero, add_im, mul_im, add_zero]
  field_simp; ring

lemma n52_rot_A_sub_int (φ : ℝ) (x : ℂ) (k : ℤ) :
    n52_rot_A φ (x - 2 * π * k) = n52_rot_A φ x - 2 * π * k := by
  simp only [n52_rot_A, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, intCast_re,
    intCast_im, re_ofNat, im_ofNat]
  ring

/-- `sin φ·|A(x) − 2πk| ≤ |x − 2πk|`. -/
lemma n52_rot_dist {φ : ℝ} (hs : 0 < Real.sin φ) (x : ℂ) (k : ℤ) :
    Real.sin φ * |n52_rot_A φ x - 2 * π * k| ≤ ‖x - 2 * π * k‖ := by
  set y := x - 2 * π * k with hy
  have hre : y.re = x.re - 2 * π * k := by simp [hy]
  have him : y.im = x.im := by simp [hy]
  have e : Real.sin φ * |n52_rot_A φ x - 2 * π * k| =
      |y.re * Real.sin φ - y.im * Real.cos φ| := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, hre, him, n52_rot_A]
    congr 1; field_simp; ring
  rw [e]
  have h : (y.re * Real.sin φ - y.im * Real.cos φ) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (y.re * Real.cos φ + y.im * Real.sin φ), Real.sin_sq_add_cos_sq φ]
  exact (sq_le_sq.1 h).trans_eq (abs_norm y)

lemma n52_rot_dist_im (x : ℂ) (k : ℤ) : |x.im| ≤ ‖x - 2 * π * k‖ := by
  have := abs_im_le_norm (x - 2 * π * k)
  simpa using this

lemma n52_rot_one_sub_ne {ℓ : ℝ} (hℓ : 0 < ℓ) {ζ : ℂ} (h : ∀ k : ℤ, ℓ ≤ ‖ζ - 2 * π * k‖) :
    1 - cexp (I * ζ) ≠ 0 := fun h0 ↦ by
  have h1 := n48_fone_sub_exp_ge hℓ h
  rw [h0, norm_zero] at h1
  linarith [n48_fm_pos hℓ]

/-! ### One term of `ρ̂` -/

/-- `1/(πn)` (with `n + 1` for `n`). -/
def n52_rot_a (n : ℕ) : ℂ := 1 / (π * ((n : ℂ) + 1))

/-- `1/(2π²n²)` (with `n + 1` for `n`). -/
def n52_rot_c (n : ℕ) : ℂ := 1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2)

/-- The numerator `e^{−s/τ}e^{i(û + as)}`. -/
def n52_rot_G (τ u a s : ℂ) : ℂ := cexp (-s / τ) * cexp (I * (u + a * s))

/-- The denominator `1 − e^{i(û + as)}`. -/
def n52_rot_D (u a s : ℂ) : ℂ := 1 - cexp (I * (u + a * s))

lemma n52_rot_f_eq (τ u s : ℂ) (n : ℕ) :
    cexp (-s / τ) * rhoTerm (cexp (I * u)) s n = n52_rot_c n *
      (n52_rot_G τ u (n52_rot_a n) s / n52_rot_D u (n52_rot_a n) s +
        n52_rot_G τ u (-n52_rot_a n) s / n52_rot_D u (-n52_rot_a n) s) := by
  rw [rhoTerm_eq]
  simp only [gy, yf, n52_rot_G, n52_rot_D, n52_rot_a, n52_rot_c]
  ring

lemma n52_rot_differentiable_G (τ u a : ℂ) : Differentiable ℂ (n52_rot_G τ u a) := by
  unfold n52_rot_G; fun_prop

lemma n52_rot_differentiable_D (u a : ℂ) : Differentiable ℂ (n52_rot_D u a) := by
  unfold n52_rot_D; fun_prop

/-- `s` is a good point for the `n`-th term: `û ± s/(πn)` keep the distance `ℓ` from `2πℤ`. -/
def n52_rot_good (ℓ : ℝ) (u : ℂ) (n : ℕ) (s : ℂ) : Prop :=
  (∀ k : ℤ, ℓ ≤ ‖u + n52_rot_a n * s - 2 * π * k‖) ∧
    ∀ k : ℤ, ℓ ≤ ‖u + -n52_rot_a n * s - 2 * π * k‖

lemma n52_rot_norm_c (n : ℕ) : ‖n52_rot_c n‖ = 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  rw [n52_rot_c, show (1 / (2 * (π : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2)) =
    ((1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) by push_cast; rfl, norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The bound of the `n`-th term at a good point. -/
lemma n52_rot_term_le {ℓ : ℝ} (hℓ : 0 < ℓ) {u s : ℂ} {n : ℕ} (h : n52_rot_good ℓ u n s) :
    ‖rhoTerm (cexp (I * u)) s n‖ ≤ (1 + 1 / n48_fm ℓ) / (π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  rw [rhoTerm_eq, norm_mul]
  have g1 := n48_fgy_le hℓ h.1
  have g2 := n48_fgy_le hℓ h.2
  have hc := n52_rot_norm_c n
  simp only [n52_rot_c] at hc
  simp only [n52_rot_a] at g1 g2
  rw [hc]
  calc 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * ‖gy (u + 1 / (π * ((n : ℂ) + 1)) * s) +
        gy (u + -(1 / (π * ((n : ℂ) + 1))) * s)‖
      ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * ((1 + 1 / n48_fm ℓ) + (1 + 1 / n48_fm ℓ)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add g1 g2)) (by positivity)
    _ = _ := by field_simp; ring

lemma n52_rot_term_cont {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℂ) {u s : ℂ} {n : ℕ}
    (h : n52_rot_good ℓ u n s) :
    ContinuousAt (fun s ↦ cexp (-s / τ) * rhoTerm (cexp (I * u)) s n) s := by
  have e : (fun s ↦ cexp (-s / τ) * rhoTerm (cexp (I * u)) s n) = fun s ↦ n52_rot_c n *
      (n52_rot_G τ u (n52_rot_a n) s / n52_rot_D u (n52_rot_a n) s +
        n52_rot_G τ u (-n52_rot_a n) s / n52_rot_D u (-n52_rot_a n) s) := by
    funext s; exact n52_rot_f_eq τ u s n
  rw [e]
  have h1 : n52_rot_D u (n52_rot_a n) s ≠ 0 := n52_rot_one_sub_ne hℓ h.1
  have h2 : n52_rot_D u (-n52_rot_a n) s ≠ 0 := n52_rot_one_sub_ne hℓ h.2
  exact continuousAt_const.mul
    (((n52_rot_differentiable_G _ _ _).continuous.continuousAt.div
      (n52_rot_differentiable_D _ _).continuous.continuousAt h1).add
    ((n52_rot_differentiable_G _ _ _).continuous.continuousAt.div
      (n52_rot_differentiable_D _ _).continuous.continuousAt h2))

/-- `|e^{−(x + ye^{iφ})/(ρe^{iφ})}| = e^{−(x cos φ + y)/ρ}`. -/
lemma n52_rot_norm_exp {ρ φ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    ‖cexp (-((x : ℂ) + y * cexp (φ * I)) / (ρ * cexp (φ * I)))‖ =
      Real.exp (-((x * Real.cos φ + y) / ρ)) := by
  have hne : cexp (φ * I) ≠ 0 := Complex.exp_ne_zero _
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have e : -((x : ℂ) + y * cexp (φ * I)) / (ρ * cexp (φ * I)) =
      -((x : ℂ) * cexp (-(φ * I)) + y) / ρ := by
    rw [Complex.exp_neg]; field_simp
  rw [e, Complex.norm_exp]
  congr 1
  rw [show -((x : ℂ) * cexp (-(φ * I)) + y) / ρ = -((x : ℂ) * cexp (((-φ : ℝ) : ℂ) * I) + y) *
    ((1 / ρ : ℝ) : ℂ) by push_cast; ring_nf]
  simp only [mul_re, neg_re, add_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, neg_im, add_im, mul_im, zero_mul, sub_zero, add_zero, mul_zero,
    Real.cos_neg]
  field_simp

lemma n52_rot_good_mono {ℓ ℓ' : ℝ} (h : ℓ' ≤ ℓ) {u : ℂ} {n : ℕ} {s : ℂ}
    (hg : n52_rot_good ℓ u n s) : n52_rot_good ℓ' u n s :=
  ⟨fun k ↦ h.trans (hg.1 k), fun k ↦ h.trans (hg.2 k)⟩

/-- `1/(πn)` as a real number. -/
def n52_rot_ar (n : ℕ) : ℝ := 1 / (π * ((n : ℝ) + 1))

lemma n52_rot_ar_pos (n : ℕ) : 0 < n52_rot_ar n := by unfold n52_rot_ar; positivity

lemma n52_rot_a_eq (n : ℕ) : n52_rot_a n = (n52_rot_ar n : ℂ) := by
  simp only [n52_rot_a, n52_rot_ar]; push_cast; rfl

/-- The points `û + b(x + ye^{iφ})`: imaginary part and oblique coordinate. -/
lemma n52_rot_zeta {φ : ℝ} (hs : Real.sin φ ≠ 0) (u : ℂ) (b x y : ℝ) :
    (u + (b : ℂ) * ((x : ℂ) + y * cexp (φ * I))).im = u.im + b * y * Real.sin φ ∧
    n52_rot_A φ (u + (b : ℂ) * ((x : ℂ) + y * cexp (φ * I))) = n52_rot_A φ u + b * x := by
  have e : u + (b : ℂ) * ((x : ℂ) + y * cexp (φ * I)) =
      u + ((b * x : ℝ) : ℂ) + ((b * y : ℝ) : ℂ) * cexp (φ * I) := by push_cast; ring
  rw [e, n52_rot_A_add hs]
  refine ⟨?_, rfl⟩
  simp only [add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    zero_mul, add_zero]

/-- A criterion for good points: for each `k`, either the imaginary part or the oblique
coordinate of `û ± s/(πn)` keeps the distance. -/
lemma n52_rot_good_of {φ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} {n : ℕ} {ℓ x y : ℝ}
    (h1 : ∀ k : ℤ, ℓ ≤ |u.im + n52_rot_ar n * y * Real.sin φ| ∨
      ℓ ≤ Real.sin φ * |n52_rot_A φ u + n52_rot_ar n * x - 2 * π * k|)
    (h2 : ∀ k : ℤ, ℓ ≤ |u.im + -n52_rot_ar n * y * Real.sin φ| ∨
      ℓ ≤ Real.sin φ * |n52_rot_A φ u + -n52_rot_ar n * x - 2 * π * k|) :
    n52_rot_good ℓ u n ((x : ℂ) + y * cexp (φ * I)) := by
  have key : ∀ b : ℝ, (∀ k : ℤ, ℓ ≤ |u.im + b * y * Real.sin φ| ∨
      ℓ ≤ Real.sin φ * |n52_rot_A φ u + b * x - 2 * π * k|) →
      ∀ k : ℤ, ℓ ≤ ‖u + (b : ℂ) * ((x : ℂ) + y * cexp (φ * I)) - 2 * π * k‖ := by
    intro b hb k
    obtain ⟨e1, e2⟩ := n52_rot_zeta hs.ne' u b x y
    rcases hb k with h | h
    · rw [← e1] at h; exact h.trans (n52_rot_dist_im _ k)
    · rw [← e2] at h; exact h.trans (n52_rot_dist hs _ k)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [n52_rot_a_eq]; exact key _ h1 k
  · rw [n52_rot_a_eq, ← ofReal_neg]; exact key _ h2 k

lemma n52_rot_good_real {u : ℂ} (hu : 0 < u.im) (n : ℕ) (r : ℝ) :
    n52_rot_good u.im u n (r : ℂ) := by
  have e : (r : ℂ) = (r : ℂ) + ((0 : ℝ) : ℂ) * cexp ((π / 4 : ℝ) * I) := by simp
  have hs : 0 < Real.sin (π / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith
    [Real.pi_pos])
  rw [e]
  refine n52_rot_good_of hs (fun k ↦ Or.inl ?_) (fun k ↦ Or.inl ?_) <;>
    simp [abs_of_pos hu]

lemma n52_rot_good_tilt {φ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} {δ : ℝ}
    (hδ : ∀ k : ℤ, δ ≤ |n52_rot_A φ u - 2 * π * k|) (n : ℕ) (r : ℝ) :
    n52_rot_good (Real.sin φ * δ) u n ((r : ℂ) * cexp (φ * I)) := by
  have e : (r : ℂ) * cexp (φ * I) = ((0 : ℝ) : ℂ) + r * cexp (φ * I) := by simp
  rw [e]
  refine n52_rot_good_of hs (fun k ↦ Or.inr ?_) (fun k ↦ Or.inr ?_) <;>
    simpa using mul_le_mul_of_nonneg_left (hδ k) hs.le

lemma n52_rot_good_farA {φ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} (hu : 0 < u.im) {n : ℕ} {R : ℝ}
    (hR : ∀ k : ℤ, π ≤ |n52_rot_A φ u - n52_rot_ar n * R - 2 * π * k|) {y : ℝ} (hy : 0 ≤ y) :
    n52_rot_good (min u.im (π * Real.sin φ)) u n ((R : ℂ) + y * cexp (φ * I)) := by
  have ha := n52_rot_ar_pos n
  refine n52_rot_good_of hs (fun k ↦ Or.inl ?_) (fun k ↦ Or.inr ?_)
  · refine (min_le_left _ _).trans ?_
    rw [abs_of_pos (by positivity)]
    have : 0 ≤ n52_rot_ar n * y * Real.sin φ := by positivity
    linarith
  · refine (min_le_right _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (hR k) hs.le
    rw [show n52_rot_A φ u + -n52_rot_ar n * R - 2 * π * k =
      n52_rot_A φ u - n52_rot_ar n * R - 2 * π * k by ring]
    linarith

lemma n52_rot_good_farC {φ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} (hu : 0 < u.im) {n : ℕ} {R : ℝ}
    (hR : 2 * u.im ≤ n52_rot_ar n * R * Real.sin φ) (x : ℝ) :
    n52_rot_good u.im u n ((x : ℂ) + R * cexp (φ * I)) := by
  have ha := n52_rot_ar_pos n
  refine n52_rot_good_of hs (fun k ↦ Or.inl ?_) (fun k ↦ Or.inl ?_)
  · have h0 : 0 ≤ n52_rot_ar n * R * Real.sin φ := by linarith
    rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith

/-- In the closed upper half-plane of `s` the first denominator does not vanish. -/
lemma n52_rot_good_plus {φ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} (hu : 0 < u.im) (n : ℕ) {x y : ℝ}
    (hy : 0 ≤ y) (k : ℤ) :
    u.im ≤ ‖u + n52_rot_a n * ((x : ℂ) + y * cexp (φ * I)) - 2 * π * k‖ := by
  rw [n52_rot_a_eq]
  obtain ⟨e1, -⟩ := n52_rot_zeta hs.ne' u (n52_rot_ar n) x y
  have ha := n52_rot_ar_pos n
  have h0 : 0 ≤ n52_rot_ar n * y * Real.sin φ := by positivity
  refine le_trans ?_ (n52_rot_dist_im _ k)
  rw [e1, abs_of_pos (by linarith)]; linarith

/-- The bound `B_ℓ/n²` (with `n + 1` for `n`). -/
def n52_rot_B (ℓ : ℝ) (n : ℕ) : ℝ := (1 + 1 / n48_fm ℓ) / (π ^ 2 * ((n : ℝ) + 1) ^ 2)

lemma n52_rot_B_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) : 0 ≤ n52_rot_B ℓ n := by
  have := n48_fm_pos hℓ
  unfold n52_rot_B; positivity

lemma n52_rot_f_le {ρ φ : ℝ} (hρ : 0 < ρ) {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℂ} {n : ℕ} {x y : ℝ}
    (h : n52_rot_good ℓ u n ((x : ℂ) + y * cexp (φ * I))) :
    ‖cexp (-((x : ℂ) + y * cexp (φ * I)) / (ρ * cexp (φ * I))) *
      rhoTerm (cexp (I * u)) ((x : ℂ) + y * cexp (φ * I)) n‖ ≤
      n52_rot_B ℓ n * Real.exp (-((x * Real.cos φ + y) / ρ)) := by
  rw [norm_mul, n52_rot_norm_exp hρ, mul_comm]
  exact mul_le_mul_of_nonneg_right (n52_rot_term_le hℓ h) (Real.exp_pos _).le

/-! ### The poles -/

lemma n52_rot_N_ne (n : ℕ) : (π : ℂ) * ((n : ℂ) + 1) ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (by exact_mod_cast Nat.succ_ne_zero n)

/-- The zeros of `D₂(s) = 1 − e^{i(û − s/(πn))}` are `s = πn(û − 2πm)`. -/
lemma n52_rot_D_eq_zero {u s : ℂ} {n : ℕ} (h : n52_rot_D u (-n52_rot_a n) s = 0) :
    ∃ m : ℤ, s = π * ((n : ℂ) + 1) * (u - 2 * π * m) := by
  have hN := n52_rot_N_ne n
  rw [n52_rot_D, sub_eq_zero, eq_comm, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hm' : u + -n52_rot_a n * s = 2 * π * m := by
    have := congrArg (fun x ↦ x / I) hm
    simp only [mul_div_assoc] at this
    field_simp at this
    linear_combination this
  simp only [n52_rot_a] at hm'
  field_simp at hm'
  linear_combination -hm'

lemma n52_rot_D_zero {u : ℂ} {n : ℕ} (m : ℤ) :
    n52_rot_D u (-n52_rot_a n) (π * ((n : ℂ) + 1) * (u - 2 * π * m)) = 0 := by
  have hN := n52_rot_N_ne n
  rw [n52_rot_D, sub_eq_zero, eq_comm]
  have e : I * (u + -n52_rot_a n * (π * ((n : ℂ) + 1) * (u - 2 * π * m))) =
      m * (2 * π * I) := by
    simp only [n52_rot_a]; field_simp; ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma n52_rot_hasDerivAt_D (u b s : ℂ) :
    HasDerivAt (n52_rot_D u b) (-(cexp (I * (u + b * s)) * (I * b))) s := by
  have h1 : HasDerivAt (fun s ↦ I * (u + b * s)) (I * b) s := by
    have := ((hasDerivAt_id s).const_mul b).const_add u
    simpa using this.const_mul I
  exact (h1.cexp.const_sub 1)

/-- Oblique coordinates of the pole `πn(û − 2πm)`. -/
lemma n52_rot_pole_obl {φ : ℝ} (hs : Real.sin φ ≠ 0) (u : ℂ) (n : ℕ) (m : ℤ) :
    π * ((n : ℂ) + 1) * (u - 2 * π * m) =
      (((π * ((n : ℝ) + 1)) * (n52_rot_A φ u - 2 * π * m) : ℝ) : ℂ) +
        (((π * ((n : ℝ) + 1)) * u.im / Real.sin φ : ℝ) : ℂ) * cexp (φ * I) := by
  have h := n52_rot_obl hs (u - 2 * π * m)
  rw [n52_rot_A_sub_int] at h
  have him : (u - 2 * π * m).im = u.im := by simp
  rw [him] at h
  rw [h]
  push_cast
  ring

/-- `z̃_k = e^{−π(û − 2πk)/τ}`. -/
def n52_rot_zt (τ u : ℂ) (k : ℤ) : ℂ := cexp (-(π * (u - 2 * π * k)) / τ)

/-- `e^{−πn(û − 2πm)/τ} = z̃_m^n`, and `z̃_{k₀ − j} = z̃_{k₀}p^j` with `p = e^{−2π²/τ}`. -/
lemma n52_rot_zt_pow (τ u : ℂ) (n : ℕ) (m : ℤ) :
    cexp (-(π * ((n : ℂ) + 1) * (u - 2 * π * m)) / τ) = n52_rot_zt τ u m ^ (n + 1) := by
  rw [n52_rot_zt, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma n52_rot_zt_sub (τ u : ℂ) (k₀ : ℤ) (j : ℕ) :
    n52_rot_zt τ u (k₀ - j) = n52_rot_zt τ u k₀ * cexp (-(2 * π ^ 2) / τ) ^ j := by
  rw [n52_rot_zt, n52_rot_zt, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n52_rot_norm_p {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) :
    ‖cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))‖ < 1 := by
  have e : -(2 * (π : ℂ) ^ 2) / (ρ * cexp (φ * I)) =
      -(((2 * π ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * cexp (φ * I)) / (ρ * cexp (φ * I)) := by
    push_cast; ring
  rw [e, n52_rot_norm_exp hρ, Real.exp_lt_one_iff]
  have : 0 < 2 * π ^ 2 * Real.cos φ := by positivity
  rw [neg_lt_zero]; positivity

lemma n52_rot_norm_zt {ρ φ : ℝ} (hρ : 0 < ρ) (hs : 0 < Real.sin φ) (hc : 0 < Real.cos φ)
    {u : ℂ} (hu : 0 < u.im) {k : ℤ} (hk : 0 < n52_rot_A φ u - 2 * π * k) :
    ‖n52_rot_zt (ρ * cexp (φ * I)) u k‖ < 1 := by
  have h := n52_rot_obl hs.ne' (u - 2 * π * k)
  rw [n52_rot_A_sub_int] at h
  have him : (u - 2 * π * k).im = u.im := by simp
  rw [him] at h
  have e : -(π * (u - 2 * π * k)) / (ρ * cexp (φ * I)) =
      -(((π * (n52_rot_A φ u - 2 * π * k) : ℝ) : ℂ) +
        ((π * (u.im / Real.sin φ) : ℝ) : ℂ) * cexp (φ * I)) / (ρ * cexp (φ * I)) := by
    conv_lhs => rw [h]
    push_cast; ring
  rw [n52_rot_zt, e, n52_rot_norm_exp hρ, Real.exp_lt_one_iff, neg_lt_zero]
  have : 0 < π * (u.im / Real.sin φ) := by positivity
  have : 0 < π * (n52_rot_A φ u - 2 * π * k) * Real.cos φ := by positivity
  positivity

/-! ### The rotation for one term -/

lemma n52_rot_delta {φ : ℝ} {u : ℂ} {k₀ : ℤ} (hb1 : 0 < n52_rot_A φ u - 2 * π * k₀)
    (hb2 : n52_rot_A φ u - 2 * π * k₀ < 2 * π) (k : ℤ) :
    min (n52_rot_A φ u - 2 * π * k₀) (2 * π - (n52_rot_A φ u - 2 * π * k₀)) ≤
      |n52_rot_A φ u - 2 * π * k| := by
  have hp := Real.pi_pos
  rcases le_or_gt k k₀ with h | h
  · have : (k : ℝ) ≤ k₀ := by exact_mod_cast h
    refine (min_le_left _ _).trans ?_
    rw [abs_of_pos (by nlinarith)]
    nlinarith
  · have : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast h
    refine (min_le_right _ _).trans ?_
    rw [abs_of_neg (by nlinarith)]
    nlinarith

lemma n52_rot_farA_cond (A : ℝ) (k₀ : ℤ) (M : ℕ) (k : ℤ) :
    π ≤ |A - (A - 2 * π * k₀ + 2 * π * M + π) - 2 * π * k| := by
  have hp := Real.pi_pos
  have e : A - (A - 2 * π * k₀ + 2 * π * M + π) - 2 * π * k =
      2 * π * ((k₀ - M - k : ℤ) : ℝ) - π := by push_cast; ring
  rw [e]
  rcases le_or_gt (k₀ - M - k) 0 with h | h
  · have : ((k₀ - M - k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_neg (by nlinarith)]; nlinarith
  · have : (1 : ℝ) ≤ ((k₀ - M - k : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_of_pos (by nlinarith)]; nlinarith

lemma n52_rot_T_summable {w p : ℂ} (hw : ‖w‖ < 1) (hp : ‖p‖ < 1) : Summable (Tkm w p) := by
  have hg : Summable fun q : ℕ × ℕ ↦ ‖p‖ ^ q.1 * ‖w‖ ^ (q.2 + 1) :=
    Summable.mul_of_nonneg (f := fun k : ℕ ↦ ‖p‖ ^ k) (g := fun m : ℕ ↦ ‖w‖ ^ (m + 1))
      (summable_geometric_of_lt_one (norm_nonneg _) hp)
      (((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left ‖w‖).congr fun m ↦ by ring)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded hg fun q ↦ ?_
  simp only [Tkm]
  rw [norm_div, mul_pow, norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul]
  have h1 : 1 ≤ ‖(q.2 : ℂ) + 1‖ := by
    rw [show (q.2 : ℂ) + 1 = ((q.2 + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos _
  have h2 : ‖p‖ ^ (q.1 * (q.2 + 1)) ≤ ‖p‖ ^ q.1 :=
    pow_le_pow_of_le_one (norm_nonneg _) hp.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  calc ‖w‖ ^ (q.2 + 1) * ‖p‖ ^ (q.1 * (q.2 + 1)) / ‖(q.2 : ℂ) + 1‖
      ≤ ‖w‖ ^ (q.2 + 1) * ‖p‖ ^ (q.1 * (q.2 + 1)) := div_le_self (by positivity) h1
    _ ≤ ‖w‖ ^ (q.2 + 1) * ‖p‖ ^ q.1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

lemma n52_rot_T_summable_n {w p : ℂ} (hw : ‖w‖ < 1) (hp : ‖p‖ < 1) (n : ℕ) :
    Summable fun j : ℕ ↦ Tkm w p (j, n) := by
  have := ((Equiv.prodComm ℕ ℕ).summable_iff.2 (n52_rot_T_summable hw hp)).prod_factor n
  simpa using this

/-- **The rotation for one term of `ρ̂`**: `∫₀^∞ e^{−s/τ}F_n − ∫₀^{∞e^{iφ}} e^{−s/τ}F_n` is the sum
of the residues, `Σ_{j ≥ 0} (z̃_{k₀}p^j)^n/n` (with `n + 1` for `n`). -/
theorem n52_rot_term_rot {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ}
    (hu : 0 < u.im) {k₀ : ℤ} (hb1 : 0 < n52_rot_A φ u - 2 * π * k₀)
    (hb2 : n52_rot_A φ u - 2 * π * k₀ < 2 * π) (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), cexp (-(r : ℂ) / (ρ * cexp (φ * I))) * rhoTerm (cexp (I * u)) r n) -
      (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (φ * I)) / (ρ * cexp (φ * I))) *
        rhoTerm (cexp (I * u)) (r * cexp (φ * I)) n * cexp (φ * I)) =
      ∑' j : ℕ, Tkm (n52_rot_zt (ρ * cexp (φ * I)) u k₀)
        (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) (j, n) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set e : ℂ := cexp (φ * I) with he
  set β := n52_rot_A φ u - 2 * π * k₀ with hβ
  set ar := n52_rot_ar n with har_def
  have har := n52_rot_ar_pos n
  set Nr : ℝ := π * ((n : ℝ) + 1) with hNr
  have hNr0 : 0 < Nr := by positivity
  have harN : ar * Nr = 1 := by simp only [ar, n52_rot_ar, Nr]; field_simp
  set R : ℕ → ℝ := fun M ↦ Nr * (β + 2 * π * M + π) with hR
  have hR0 : ∀ M, 0 ≤ R M := fun M ↦ by simp only [R]; positivity
  have harR : ∀ M, ar * R M = β + 2 * π * M + π := fun M ↦ by
    simp only [R]; rw [← mul_assoc, harN, one_mul]
  set f : ℂ → ℂ := fun s ↦ cexp (-s / τ) * rhoTerm (cexp (I * u)) s n with hf
  set δ := min β (2 * π - β) with hδ
  have hδ0 : 0 < δ := lt_min hb1 (by linarith)
  set ℓ := min (min u.im (Real.sin φ * δ)) (π * Real.sin φ) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (lt_min hu (by positivity)) (by positivity)
  set w := n52_rot_zt τ u k₀ with hw_def
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hw : ‖w‖ < 1 := n52_rot_norm_zt hρ hs hc hu hb1
  have hp : ‖p‖ < 1 := n52_rot_norm_p hρ hc
  -- good points
  have gR : ∀ r : ℝ, n52_rot_good ℓ u n (r : ℂ) := fun r ↦
    n52_rot_good_mono ((min_le_left _ _).trans (min_le_left _ _)) (n52_rot_good_real hu n r)
  have gT : ∀ r : ℝ, n52_rot_good ℓ u n ((r : ℂ) * e) := fun r ↦
    n52_rot_good_mono ((min_le_left _ _).trans (min_le_right _ _))
      (n52_rot_good_tilt hs (n52_rot_delta hb1 hb2) n r)
  have gA : ∀ M : ℕ, ∀ y : ℝ, 0 ≤ y → n52_rot_good ℓ u n ((R M : ℂ) + y * e) := by
    intro M y hy
    refine n52_rot_good_mono (le_min ((min_le_left _ _).trans (min_le_left _ _))
      (min_le_right _ _)) (n52_rot_good_farA hs hu (fun k ↦ ?_) hy)
    rw [harR]; exact n52_rot_farA_cond _ k₀ M k
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (u.im / (π * Real.sin φ))
  have hMc : ∀ M, M₀ ≤ M → 2 * u.im ≤ ar * R M * Real.sin φ := by
    intro M hM
    rw [harR]
    have h1 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : u.im < π * Real.sin φ * M₀ := by
      rw [div_lt_iff₀ (by positivity)] at hM₀; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ π * Real.sin φ)
    nlinarith [mul_pos hb1 hs, mul_pos hpi hs]
  have gC : ∀ M, M₀ ≤ M → ∀ x : ℝ, n52_rot_good ℓ u n ((x : ℂ) + R M * e) := fun M hM x ↦
    n52_rot_good_mono ((min_le_left _ _).trans (min_le_left _ _))
      (n52_rot_good_farC hs hu (hMc M hM) x)
  have hpt : ∀ s t : ℝ, (0 : ℂ) + s * 1 + t * e = (s : ℂ) + t * e := fun s t ↦ by ring
  have gB : ∀ M, M₀ ≤ M → ∀ s ∈ Icc 0 (R M), ∀ t ∈ Icc 0 (R M),
      (s = 0 ∨ s = R M ∨ t = 0 ∨ t = R M) → n52_rot_good ℓ u n ((0 : ℂ) + s * 1 + t * e) := by
    intro M hM s hs' t ht hb
    rw [hpt]
    rcases hb with h | h | h | h
    · subst h; simpa using gT t
    · rw [h]; exact gA M t ht.1
    · subst h; simpa using gR s
    · rw [h]; exact gC M hM s
  set a := n52_rot_a n with ha_def
  set c := n52_rot_c n with hc_def
  have hfe : f = fun s ↦ c * (n52_rot_G τ u a s / n52_rot_D u a s +
      n52_rot_G τ u (-a) s / n52_rot_D u (-a) s) := funext fun s ↦ n52_rot_f_eq τ u s n
  have cont1 : ∀ s, n52_rot_good ℓ u n s →
      ContinuousAt (fun s ↦ n52_rot_G τ u a s / n52_rot_D u a s) s := fun s hg ↦
    (n52_rot_differentiable_G _ _ _).continuous.continuousAt.div
      (n52_rot_differentiable_D _ _).continuous.continuousAt (n52_rot_one_sub_ne hℓ0 hg.1)
  have cont2 : ∀ s, n52_rot_good ℓ u n s →
      ContinuousAt (fun s ↦ n52_rot_G τ u (-a) s / n52_rot_D u (-a) s) s := fun s hg ↦
    (n52_rot_differentiable_G _ _ _).continuous.continuousAt.div
      (n52_rot_differentiable_D _ _).continuous.continuousAt (n52_rot_one_sub_ne hℓ0 hg.2)
  have he' : 0 < (e / 1).im := by
    rw [div_one, he, exp_ofReal_mul_I_im]; exact hs
  have hptZ : ∀ j : ℕ, (0 : ℂ) + ((Nr * (β + 2 * π * j) : ℝ) : ℂ) * 1 +
      ((Nr * u.im / Real.sin φ : ℝ) : ℂ) * e =
      π * ((n : ℂ) + 1) * (u - 2 * π * ((k₀ - j : ℤ) : ℂ)) := by
    intro j
    rw [n52_rot_pole_obl hs.ne' u n (k₀ - j)]
    simp only [hβ, Nr]; push_cast; ring
  have hpg : ∀ M, M₀ ≤ M →
      pgramInt f 0 1 e (R M) (R M) = ∑ j ∈ Finset.range (M + 1), Tkm w p (j, n) := by
    intro M hM
    have P1 : pgramInt (fun s ↦ n52_rot_G τ u a s / n52_rot_D u a s) 0 1 e (R M) (R M) = 0 :=
      pgramInt_eq_zero (hR0 M) (hR0 M) fun s _ t ht ↦ by
        rw [hpt]
        exact ((n52_rot_differentiable_G _ _ _) _).div ((n52_rot_differentiable_D _ _) _)
          (n52_rot_one_sub_ne hu fun k ↦ n52_rot_good_plus hs hu n ht.1 k)
    set Z : Finset (ℝ × ℝ) := (Finset.range (M + 1)).image
      fun j : ℕ ↦ (Nr * (β + 2 * π * j), Nr * u.im / Real.sin φ) with hZ_def
    have hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 < R M ∧ 0 < z.2 ∧ z.2 < R M := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      have hj' : (j : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine ⟨by positivity, ?_, by positivity, ?_⟩
      · exact mul_lt_mul_of_pos_left (by nlinarith) hNr0
      · have h1 := hMc M hM
        rw [harR] at h1
        rw [mul_div_assoc]
        refine mul_lt_mul_of_pos_left ?_ hNr0
        rw [div_lt_iff₀ hs]; linarith
    have hZ0 : ∀ z ∈ Z, n52_rot_D u (-a) (0 + z.1 * 1 + z.2 * e) = 0 := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hptZ]; exact n52_rot_D_zero _
    have hX : ∀ m : ℤ, cexp (I * (u + -a * (π * ((n : ℂ) + 1) * (u - 2 * π * m)))) = 1 := by
      intro m
      have h := n52_rot_D_zero (u := u) (n := n) m
      rw [n52_rot_D, sub_eq_zero] at h; exact h.symm
    have ha0 : a ≠ 0 := by
      rw [ha_def, n52_rot_a_eq]; exact ofReal_ne_zero.2 har.ne'
    have hZ' : ∀ z ∈ Z, deriv (n52_rot_D u (-a)) (0 + z.1 * 1 + z.2 * e) ≠ 0 := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hptZ, (n52_rot_hasDerivAt_D _ _ _).deriv, hX]
      simp [ha0]
    have hzero : ∀ s ∈ Icc 0 (R M), ∀ t ∈ Icc 0 (R M),
        n52_rot_D u (-a) (0 + s * 1 + t * e) = 0 → (s, t) ∈ Z := by
      intro s hs' t ht h0
      obtain ⟨m, hm⟩ := n52_rot_D_eq_zero h0
      rw [n52_rot_pole_obl hs.ne' u n m] at hm
      have hm' : (0 : ℂ) + s * 1 + t * e = 0 + ((π * ((n : ℝ) + 1) *
          (n52_rot_A φ u - 2 * π * m) : ℝ) : ℂ) * 1 +
          ((π * ((n : ℝ) + 1) * u.im / Real.sin φ : ℝ) : ℂ) * e := by
        rw [hm]; ring
      obtain ⟨h1, h2⟩ := pgram_pt_inj he' hm'
      set j' : ℤ := k₀ - m with hj'
      have hA : n52_rot_A φ u - 2 * π * m = β + 2 * π * j' := by
        simp only [hβ, hj']; push_cast; ring
      rw [hA] at h1
      have hj0 : 0 ≤ j' := by
        by_contra hneg
        have : (j' : ℝ) ≤ -1 := by exact_mod_cast (show j' ≤ -1 by omega)
        have : β + 2 * π * j' < 0 := by nlinarith
        have : s < 0 := by rw [h1]; exact mul_neg_of_pos_of_neg hNr0 this
        linarith [hs'.1]
      have hjM : j' ≤ M := by
        have h3 : Nr * (β + 2 * π * j') ≤ Nr * (β + 2 * π * M + π) := by
          rw [← h1]; exact hs'.2
        have h4 : β + 2 * π * j' ≤ β + 2 * π * M + π := le_of_mul_le_mul_left h3 hNr0
        have h5 : (j' : ℝ) < M + 1 := by nlinarith
        have h6 : j' < (M : ℤ) + 1 := by exact_mod_cast h5
        omega
      refine Finset.mem_image.2 ⟨j'.toNat, Finset.mem_range.2 (by omega), ?_⟩
      have hc' : ((j'.toNat : ℕ) : ℝ) = (j' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
      rw [hc', h1, h2]
    have P2 := pgramInt_div_eq_sum_residues (G := n52_rot_G τ u (-a)) (D := n52_rot_D u (-a))
      he' (hR0 M) (hR0 M) (n52_rot_differentiable_G _ _ _) (n52_rot_differentiable_D _ _) Z hZ
      hZ0 hZ' hzero
    have hinj : ∀ x ∈ Finset.range (M + 1), ∀ y ∈ Finset.range (M + 1),
        (Nr * (β + 2 * π * (x : ℝ)), Nr * u.im / Real.sin φ) =
          (Nr * (β + 2 * π * (y : ℝ)), Nr * u.im / Real.sin φ) → x = y := by
      intro x _ y _ hxy
      have h1 := (Prod.mk.inj hxy).1
      have h2 : (x : ℝ) = y := by
        have := mul_left_cancel₀ hNr0.ne' h1
        have hpi2 : (2 * π) ≠ 0 := by positivity
        have h3 : 2 * π * (x : ℝ) = 2 * π * y := by linarith
        exact mul_left_cancel₀ hpi2 h3
      exact_mod_cast h2
    rw [hfe, pgramInt_const_mul, pgramInt_add (hR0 M) (hR0 M)
      (fun s hs' t ht hb ↦ cont1 _ (gB M hM s hs' t ht hb))
      (fun s hs' t ht hb ↦ cont2 _ (gB M hM s hs' t ht hb)), P1, P2, zero_add,
      Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only
    rw [hptZ j, (n52_rot_hasDerivAt_D _ _ _).deriv, n52_rot_G, hX, n52_rot_zt_pow,
      n52_rot_zt_sub]
    simp only [Tkm, hc_def, ha_def, n52_rot_c, n52_rot_a]
    have hN := n52_rot_N_ne n
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hpi' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    rw [hw_def, hp_def, neg_div]
  have hlim : Tendsto (fun M ↦ pgramInt f 0 1 e (R M) (R M)) atTop
      (𝓝 (∑' j, Tkm w p (j, n))) := by
    have t := (n52_rot_T_summable_n hw hp n).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact (hpg M hM).symm
  have hκ : 0 < Real.cos φ / ρ := by positivity
  have hB := n52_rot_B_nonneg hℓ0 n
  have hb1 : ∀ᶠ M in atTop, ∀ c' ∈ Icc 0 (R M),
      ‖f (0 + R M * 1 + c' * e)‖ ≤ n52_rot_B ℓ n * Real.exp (-(Real.cos φ / ρ * R M)) := by
    filter_upwards with M c' hc'
    rw [hpt]
    refine (n52_rot_f_le hρ hℓ0 (gA M c' hc'.1)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    rw [neg_le_neg_iff, show Real.cos φ / ρ * R M = (R M * Real.cos φ) / ρ by ring]
    exact div_le_div_of_nonneg_right (by linarith [hc'.1]) hρ.le
  have hb2 : ∀ᶠ M in atTop, ∀ a' ∈ Icc 0 (R M),
      ‖f (0 + a' * 1 + R M * e)‖ ≤ n52_rot_B ℓ n * Real.exp (-(Real.cos φ / ρ * R M)) := by
    filter_upwards [eventually_ge_atTop M₀] with M hM a' ha'
    rw [hpt]
    refine (n52_rot_f_le hρ hℓ0 (gC M hM a')).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    rw [neg_le_neg_iff, show Real.cos φ / ρ * R M = (R M * Real.cos φ) / ρ by ring]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have h1 : 0 ≤ a' * Real.cos φ := mul_nonneg ha'.1 hc.le
    have h2 : R M * Real.cos φ ≤ R M := mul_le_of_le_one_right (hR0 M) hc1
    linarith
  have hiv : IntegrableOn (fun r : ℝ ↦ f (0 + r * 1) * 1) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := n52_rot_B ℓ n) (r₀ := 0) (fun r _ ↦ ?_) hκ
      fun r _ ↦ ?_
    · rw [show (0 : ℂ) + r * 1 = r by ring]; exact n52_rot_term_cont hℓ0 τ (gR r)
    · rw [show (0 : ℂ) + r * 1 = (r : ℂ) + ((0 : ℝ) : ℂ) * e by simp]
      refine (n52_rot_f_le hρ hℓ0 (by simpa using gR r)).trans_eq ?_
      congr 2; ring
  have hiw : IntegrableOn (fun r : ℝ ↦ f (0 + r * e) * e) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := n52_rot_B ℓ n) (r₀ := 0) (κ := 1 / ρ)
      (fun r _ ↦ ?_) (by positivity) fun r _ ↦ ?_
    · rw [show (0 : ℂ) + r * e = r * e by ring]; exact n52_rot_term_cont hℓ0 τ (gT r)
    · rw [show (0 : ℂ) + r * e = ((0 : ℝ) : ℂ) + r * e by simp]
      refine (n52_rot_f_le hρ hℓ0 (by simpa using gT r)).trans_eq ?_
      congr 2; ring
  have hRt : Tendsto R atTop atTop := by
    have t := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by positivity : (0 : ℝ) < Nr * (2 * π))
    refine (t.atTop_add (tendsto_const_nhds (x := Nr * (β + π)))).congr fun M ↦ ?_
    simp only [R]; ring
  have key := integral_ray_sub_ray_of_pgram_exp hκ hR0 hRt hiv hiw hlim hb1 hb2
  simp only [zero_add, mul_one] at key
  exact key

/-! ### The sum over `n` -/

/-- The Laplace integral along the real axis, `∫₀^∞ e^{−s/τ}ρ̂(e^{iû}, s) ds`. -/
def n52_rot_Lreal (τ u : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat (cexp (I * u)) s

/-- The Laplace integral along the ray of direction `φ`,
`∫₀^{∞e^{iφ}} e^{−s/τ}ρ̂(e^{iû}, s) ds = ∫₀^∞ e^{−re^{iφ}/τ}ρ̂(e^{iû}, re^{iφ})e^{iφ} dr`. -/
def n52_rot_Lray (τ : ℂ) (φ : ℝ) (u : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (φ * I)) / τ) *
    rhoHat (cexp (I * u)) (r * cexp (φ * I)) * cexp (φ * I)

/-- Integrability of one term along a ray `ℝ₊v` of good points, and the bound of its
`L¹` norm. -/
lemma n52_rot_int_bound {τ v : ℂ} {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) {u : ℂ} {n : ℕ}
    (hg : ∀ r : ℝ, n52_rot_good ℓ u n ((r : ℂ) * v))
    (he : ∀ r : ℝ, ‖cexp (-((r : ℂ) * v) / τ)‖ ≤ Real.exp (-(κ * r))) :
    Integrable (fun r : ℝ ↦ cexp (-((r : ℂ) * v) / τ) * rhoTerm (cexp (I * u)) (r * v) n * v)
        (volume.restrict (Ioi 0)) ∧
      ∫ r in Ioi (0 : ℝ), ‖cexp (-((r : ℂ) * v) / τ) * rhoTerm (cexp (I * u)) (r * v) n * v‖ ≤
        n52_rot_B ℓ n * ‖v‖ / κ := by
  have hB := n52_rot_B_nonneg hℓ n
  have hpt : ∀ r : ℝ, ‖cexp (-((r : ℂ) * v) / τ) * rhoTerm (cexp (I * u)) (r * v) n * v‖ ≤
      n52_rot_B ℓ n * ‖v‖ * (r ^ 0 * Real.exp (-κ * r)) := fun r ↦ by
    rw [norm_mul, norm_mul, pow_zero, one_mul, neg_mul]
    calc ‖cexp (-((r : ℂ) * v) / τ)‖ * ‖rhoTerm (cexp (I * u)) (r * v) n‖ * ‖v‖
        ≤ Real.exp (-(κ * r)) * n52_rot_B ℓ n * ‖v‖ := by
          gcongr
          · exact he r
          · exact n52_rot_term_le hℓ (hg r)
      _ = _ := by ring
  have hint : Integrable (fun r : ℝ ↦ cexp (-((r : ℂ) * v) / τ) *
      rhoTerm (cexp (I * u)) (r * v) n * v) (volume.restrict (Ioi 0)) := by
    have h := integrableOn_ray_of_bound_exp (f := fun s ↦ cexp (-s / τ) *
      rhoTerm (cexp (I * u)) s n) (y₀ := 0) (v := v) (C := n52_rot_B ℓ n) (r₀ := 0)
      (fun r _ ↦ by rw [zero_add]; exact n52_rot_term_cont hℓ τ (hg r)) hκ fun r _ ↦ by
        rw [zero_add, norm_mul]
        calc ‖cexp (-((r : ℂ) * v) / τ)‖ * ‖rhoTerm (cexp (I * u)) (r * v) n‖
            ≤ Real.exp (-(κ * r)) * n52_rot_B ℓ n := by
              gcongr
              · exact he r
              · exact n52_rot_term_le hℓ (hg r)
          _ = _ := by ring
    have h' : IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * v) / τ) *
        rhoTerm (cexp (I * u)) (r * v) n * v) (Ioi 0) := by simpa only [zero_add] using h
    exact h'
  refine ⟨hint, ?_⟩
  have hbi := (integrableOn_pow_exp 0 hκ).const_mul (n52_rot_B ℓ n * ‖v‖)
  have h := integral_mono_of_nonneg (ae_of_all _ fun r ↦ norm_nonneg _) hbi
    (ae_of_all _ hpt)
  rw [integral_const_mul, integral_pow_exp 0 hκ, Nat.factorial_zero, Nat.cast_one, zero_add,
    pow_one, mul_one_div] at h
  exact h

/-- **The rotation of the Laplace integral** in the form used below: with `β = A(û) − 2πk₀ ∈
(0, 2π)`, `w = z̃_{k₀}`, `p = e^{−2π²/τ}`:
`Σ_{j ≥ 0} log(1 − wp^j) = ∫₀^{∞e^{iφ}} e^{−s/τ}ρ̂ ds − ∫₀^∞ e^{−s/τ}ρ̂ ds`. -/
theorem n52_rot_main {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ}
    (hu : 0 < u.im) {k₀ : ℤ} (hb1 : 0 < n52_rot_A φ u - 2 * π * k₀)
    (hb2 : n52_rot_A φ u - 2 * π * k₀ < 2 * π) :
    ‖n52_rot_zt (ρ * cexp (φ * I)) u k₀‖ < 1 ∧ ‖cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))‖ < 1 ∧
    HasSum (fun j : ℕ ↦ log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k₀ *
        cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I))) ^ j))
      (n52_rot_Lray (ρ * cexp (φ * I)) φ u - n52_rot_Lreal (ρ * cexp (φ * I)) u) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set e : ℂ := cexp (φ * I) with he
  set w := n52_rot_zt τ u k₀ with hw_def
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hw : ‖w‖ < 1 := n52_rot_norm_zt hρ hs hc hu hb1
  have hp : ‖p‖ < 1 := n52_rot_norm_p hρ hc
  refine ⟨hw, hp, ?_⟩
  set δ := min (n52_rot_A φ u - 2 * π * k₀) (2 * π - (n52_rot_A φ u - 2 * π * k₀))
  have hδ0 : 0 < δ := lt_min hb1 (by linarith)
  set ℓ := min u.im (Real.sin φ * δ) with hℓ
  have hℓ0 : 0 < ℓ := lt_min hu (by positivity)
  have gR : ∀ (n : ℕ) (r : ℝ), n52_rot_good ℓ u n ((r : ℂ) * 1) := fun n r ↦ by
    rw [mul_one]; exact n52_rot_good_mono (min_le_left _ _) (n52_rot_good_real hu n r)
  have gT : ∀ (n : ℕ) (r : ℝ), n52_rot_good ℓ u n ((r : ℂ) * e) := fun n r ↦
    n52_rot_good_mono (min_le_right _ _) (n52_rot_good_tilt hs (n52_rot_delta hb1 hb2) n r)
  have eR : ∀ r : ℝ, ‖cexp (-((r : ℂ) * 1) / τ)‖ ≤ Real.exp (-(Real.cos φ / ρ * r)) :=
    fun r ↦ by
      rw [show ((r : ℂ) * 1) = (r : ℂ) + ((0 : ℝ) : ℂ) * e by simp, hτ, n52_rot_norm_exp hρ]
      exact le_of_eq (by congr 1; ring)
  have eT : ∀ r : ℝ, ‖cexp (-((r : ℂ) * e) / τ)‖ ≤ Real.exp (-(1 / ρ * r)) := fun r ↦ by
    rw [show ((r : ℂ) * e) = ((0 : ℝ) : ℂ) + r * e by simp, hτ, n52_rot_norm_exp hρ]
    exact le_of_eq (by congr 1; ring)
  have hκR : 0 < Real.cos φ / ρ := by positivity
  have hκT : 0 < 1 / ρ := by positivity
  have bR := fun n ↦ n52_rot_int_bound (τ := τ) hℓ0 hκR (gR n) eR
  have bT := fun n ↦ n52_rot_int_bound (τ := τ) hℓ0 hκT (gT n) eT
  have hsB : ∀ C : ℝ, Summable fun n : ℕ ↦ n52_rot_B ℓ n * C := fun C ↦ by
    have := (summable_inv_sq.mul_left ((1 + 1 / n48_fm ℓ) / π ^ 2 * C))
    refine this.congr fun n ↦ ?_
    simp only [n52_rot_B]; field_simp
  have sR := hasSum_integral_of_summable_integral_norm (fun n ↦ (bR n).1)
    (Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ (bR n).2)
      ((hsB (‖(1 : ℂ)‖ / (Real.cos φ / ρ))).congr fun n ↦ by ring))
  have sT := hasSum_integral_of_summable_integral_norm (fun n ↦ (bT n).1)
    (Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ (bT n).2)
      ((hsB (‖e‖ / (1 / ρ))).congr fun n ↦ by ring))
  have eLR : ∫ r in Ioi (0 : ℝ), ∑' n : ℕ, cexp (-((r : ℂ) * 1) / τ) *
      rhoTerm (cexp (I * u)) (r * 1) n * 1 = n52_rot_Lreal τ u := by
    rw [n52_rot_Lreal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [mul_one]
    rw [tsum_mul_left, rhoHat]
  have eLT : ∫ r in Ioi (0 : ℝ), ∑' n : ℕ, cexp (-((r : ℂ) * e) / τ) *
      rhoTerm (cexp (I * u)) (r * e) n * e = n52_rot_Lray τ φ u := by
    rw [n52_rot_Lray]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [tsum_mul_right, tsum_mul_left, rhoHat]
  rw [eLR] at sR
  rw [eLT] at sT
  have hdiff := sR.sub sT
  have hterm : ∀ n : ℕ, (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * 1) / τ) *
      rhoTerm (cexp (I * u)) (r * 1) n * 1) - (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * e) / τ) *
      rhoTerm (cexp (I * u)) (r * e) n * e) = ∑' j : ℕ, Tkm w p (j, n) := fun n ↦ by
    have h := n52_rot_term_rot hρ hφ0 hφ1 hu hb1 hb2 n
    simp only [mul_one]
    exact h
  simp only [hterm] at hdiff
  have hT := n52_rot_T_summable hw hp
  have hM : ∀ n : ℕ, HasSum (fun j ↦ (Tkm w p ∘ Equiv.prodComm ℕ ℕ) (n, j))
      (∑' j : ℕ, Tkm w p (j, n)) := fun n ↦ by
    have := (n52_rot_T_summable_n hw hp n).hasSum
    simpa using this
  have h1 := ((Equiv.hasSum_iff _).2 hT.hasSum).prod_fiberwise hM
  have h2 := hT.hasSum.prod_fiberwise fun j ↦ (hasSum_log_succ (z := w * p ^ j) (by
    rw [norm_mul, norm_pow]
    calc ‖w‖ * ‖p‖ ^ j ≤ ‖w‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hp.le) (norm_nonneg _)
      _ < 1 := by linarith))
  have h3 := h2.neg
  simp only [neg_neg] at h3
  rw [← hdiff.unique h1] at h3
  convert h3 using 1
  ring

/-! ### The set `K` and Lemma P268 (a) -/

/-- For `Im x > 0`: `0 < arg x`, and `arg x < φ` (resp. `= φ`) iff `A(x) > 0` (resp. `= 0`). -/
lemma n52_rot_arg {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {x : ℂ} (hx : 0 < x.im) :
    0 < arg x ∧ (arg x < φ ↔ 0 < n52_rot_A φ x) ∧ (arg x = φ ↔ n52_rot_A φ x = 0) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hx
  have hθ0 : 0 < arg x := by
    rcases (Complex.arg_nonneg_iff.2 hx.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hx.ne'
  have hθπ : arg x < π := Complex.arg_lt_pi_iff.2 (Or.inr hx.ne')
  have key : Real.sin φ * n52_rot_A φ x = ‖x‖ * Real.sin (φ - arg x) := by
    have e : Real.sin φ * n52_rot_A φ x = Real.sin φ * x.re - x.im * Real.cos φ := by
      rw [n52_rot_A]; field_simp
    rw [e, Real.sin_sub, ← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x]
    ring
  have hlt : arg x < φ → 0 < Real.sin φ * n52_rot_A φ x := fun h ↦ by
    rw [key]; exact mul_pos hx0 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hgt : φ < arg x → Real.sin φ * n52_rot_A φ x < 0 := fun h ↦ by
    rw [key]; exact mul_neg_of_pos_of_neg hx0 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith))
  refine ⟨hθ0, ⟨fun h ↦ (mul_pos_iff_of_pos_left hs).1 (hlt h), fun h ↦ ?_⟩,
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hc
    have hc' : φ ≤ arg x := not_lt.1 hc
    have : Real.sin (φ - arg x) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have h3 := mul_pos hs h
    rw [key] at h3
    nlinarith
  · have : Real.sin φ * n52_rot_A φ x = 0 := by rw [key, h, sub_self, Real.sin_zero, mul_zero]
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  · rcases lt_trichotomy (arg x) φ with h' | h' | h'
    · have h3 := hlt h'; rw [h, mul_zero] at h3; exact absurd h3 (lt_irrefl _)
    · exact h'
    · have h3 := hgt h'; rw [h, mul_zero] at h3; exact absurd h3 (lt_irrefl _)

/-- `K = {k ∈ ℤ : 0 < arg(û − 2πk) < φ}`. -/
def n52_rot_K (φ : ℝ) (u : ℂ) : Set ℤ :=
  {k | 0 < arg (u - 2 * π * k) ∧ arg (u - 2 * π * k) < φ}

lemma n52_rot_mem_K {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ} (hu : 0 < u.im) (k : ℤ) :
    k ∈ n52_rot_K φ u ↔ 0 < n52_rot_A φ u - 2 * π * k := by
  have hx : 0 < (u - 2 * π * k).im := by simpa using hu
  obtain ⟨h0, h1, -⟩ := n52_rot_arg hφ0 hφ1 hx
  rw [← n52_rot_A_sub_int]
  simp only [n52_rot_K, mem_ofPred_eq]
  exact ⟨fun h ↦ h1.1 h.2, fun h ↦ ⟨h0, h1.2 h⟩⟩

/-- **Lemma P268 (a)** of v218: rotating the Laplace integral of `ρ̂` to the ray of direction `φ`
across the poles.

[formalises: v218 Lemma P268 (a)]

Scope: `τ = ρe^{iφ}` with `ρ > 0`, `0 < φ < π/2`; `ρ̂ = V210.rhoHat` at `z = e^{iû}`,
`z̃_k = e^{−π(û − 2πk)/τ}` (`n52_rot_zt`), `K = {k ∈ ℤ : 0 < arg(û − 2πk) < φ}` (`n52_rot_K`,
`arg` the principal argument, so the condition `0 < arg` is automatic for `Im û > 0`), `log` the
principal branch. The integral along the ray is the Bochner integral over `r > 0` of
`e^{−re^{iφ}/τ}ρ̂(z, re^{iφ})e^{iφ}`, the real one as in Lemma P238 (a) of v210. The sum over the
infinite set `K` is a `tsum` over the subtype, and its convergence (`Summable`) is part of the
statement. The proof is the text's, with the arcs replaced by the far sides of the parallelograms
`[0, R]·(1, e^{iφ})` (`QSeries.Analytic.integral_ray_sub_ray_of_pgram_exp`) for radii `R` between
consecutive poles of each term (in the text: arcs of radii away from the poles). -/
theorem n52_rot_P268_a {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ}
    (hu : 0 < u.im) (harg : ∀ k : ℤ, arg (u - 2 * π * k) ≠ φ) :
    (∀ k ∈ n52_rot_K φ u, ‖n52_rot_zt (ρ * cexp (φ * I)) u k‖ < 1) ∧
    Summable (fun k : n52_rot_K φ u ↦ log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k)) ∧
    ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / (ρ * cexp (φ * I))) * rhoHat (cexp (I * u)) s =
      (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (φ * I)) / (ρ * cexp (φ * I))) *
        rhoHat (cexp (I * u)) (r * cexp (φ * I)) * cexp (φ * I)) -
      ∑' k : n52_rot_K φ u, log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  set A := n52_rot_A φ u with hA_def
  have hA : ∀ k : ℤ, A ≠ 2 * π * k := fun k h ↦ by
    have hx : 0 < (u - 2 * π * k).im := by simpa using hu
    exact harg k ((n52_rot_arg hφ0 hφ1 hx).2.2.2 (by rw [n52_rot_A_sub_int, ← hA_def, h]; ring))
  set x := A / (2 * π) with hx_def
  set k₀ : ℤ := ⌈x⌉ - 1 with hk₀
  have hk1 : 0 < A - 2 * π * k₀ := by
    have h1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
    have h2 : (k₀ : ℝ) < x := by rw [hk₀]; push_cast; linarith
    have h3 : 2 * π * (k₀ : ℝ) < 2 * π * x := mul_lt_mul_of_pos_left h2 (by positivity)
    rw [hx_def, mul_div_cancel₀ _ (by positivity)] at h3
    linarith
  have hk2 : A - 2 * π * k₀ < 2 * π := by
    have h1 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
    have h3 : 2 * π * x ≤ 2 * π * ((⌈x⌉ : ℤ) : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hx_def, mul_div_cancel₀ _ (by positivity)] at h3
    have h4 := hA ⌈x⌉
    have h5 : A < 2 * π * ((⌈x⌉ : ℤ) : ℝ) := lt_of_le_of_ne h3 h4
    rw [hk₀]; push_cast; linarith
  obtain ⟨-, -, hsum⟩ := n52_rot_main hρ hφ0 hφ1 hu hk1 hk2
  have hmemK := n52_rot_mem_K hφ0 hφ1 hu
  have hKle : ∀ k : ℤ, k ∈ n52_rot_K φ u ↔ k ≤ k₀ := fun k ↦ by
    rw [hmemK, ← hA_def, sub_pos]
    constructor
    · intro h
      have h1 : (k : ℝ) < x := by
        rw [hx_def, lt_div_iff₀ (by positivity)]; linarith
      have h2 : k < ⌈x⌉ := Int.lt_ceil.2 h1
      omega
    · intro h
      have h1 : (k : ℝ) ≤ k₀ := by exact_mod_cast h
      nlinarith
  let eqv : ℕ ≃ n52_rot_K φ u :=
    { toFun := fun j ↦ ⟨k₀ - j, (hKle _).2 (by omega)⟩
      invFun := fun k ↦ (k₀ - k).toNat
      left_inv := fun j ↦ by simp
      right_inv := fun k ↦ by
        have := (hKle k).1 k.2
        ext; simp only; omega }
  have hf : (fun k : n52_rot_K φ u ↦ log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k)) ∘ eqv =
      fun j : ℕ ↦ log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k₀ *
        cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I))) ^ j) := by
    funext j
    simp only [Function.comp, eqv, Equiv.coe_fn_mk]
    rw [n52_rot_zt_sub]
  have hK : HasSum (fun k : n52_rot_K φ u ↦ log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k))
      (n52_rot_Lray (ρ * cexp (φ * I)) φ u - n52_rot_Lreal (ρ * cexp (φ * I)) u) := by
    rw [← eqv.hasSum_iff, hf]; exact hsum
  refine ⟨fun k hk ↦ n52_rot_norm_zt hρ hs hc hu ((hmemK k).1 hk), hK.summable, ?_⟩
  rw [hK.tsum_eq]
  simp only [n52_rot_Lray, n52_rot_Lreal]
  ring

end MockTheta.N52
