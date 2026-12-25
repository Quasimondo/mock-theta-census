module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# Zwegers' transformation formula (S) for the completed indefinite theta function

The completed function `Φ̂_{a,b}` of (2.7) in Bringmann–Lovejoy–Rolen, as quoted in v95 §1, for the
quadratic form `Q(r) = (N₁r₁² − N₂r₂²)/2` of `A = diag(N₁, −N₂)`, is formalised along an arbitrary
continuous path `c` with `Q(c(x)) = −1`, and its law under `τ ↦ −1/τ` is proved:

  `Φ̂_{a,b}(−1/τ) = e(B(a, b))/√(N₁N₂)·Σ_{P ∈ A⁻¹ℤ²/ℤ²} Φ̂_{−b+P, a}(τ)`   (formula (S)).

The proof is the one of Zwegers: for each `x` the series is a Siegel theta function of the
positive definite majorant `Q(r) + B(r, c(x))²/2`, whose law under `τ ↦ −1/τ` is two-dimensional
Poisson summation. That is obtained here from Mathlib's one-dimensional Poisson summation for
Gaussians (`Complex.tsum_exp_neg_quadratic`), applied twice; the positivity needed for the
Fubini step is `PD.partial`. The sum and the integral are interchanged by uniform convergence.

Nothing here depends on v209; the file is used by `MockTheta.Theorem219Analytic`.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace MockTheta.ZwegersS

noncomputable def G (α β γ b₁ b₂ : ℂ) (n : ℤ × ℤ) : ℂ :=
  cexp (-π * (α * n.1 ^ 2 + 2 * β * n.1 * n.2 + γ * n.2 ^ 2) + 2 * π * (b₁ * n.1 + b₂ * n.2))

/-- A real binary quadratic form `a x² + 2bxy + cy²` is positive definite. -/
def PD (a b c : ℝ) : Prop := 0 < a ∧ 0 < c ∧ b ^ 2 < a * c

lemma PD.lower {a b c : ℝ} (h : PD a b c) (x y : ℝ) :
    (a * c - b ^ 2) / (a + c) * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  obtain ⟨ha, hc, hb⟩ := h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (a * x + b * y), sq_nonneg (b * x + c * y)]

lemma norm_G (α β γ b₁ b₂ : ℂ) (n : ℤ × ℤ) : ‖G α β γ b₁ b₂ n‖ =
    rexp (-π * (α.re * n.1 ^ 2 + 2 * β.re * n.1 * n.2 + γ.re * n.2 ^ 2) +
      2 * π * (b₁.re * n.1 + b₂.re * n.2)) := by
  rw [G, Complex.norm_exp]
  congr 1
  simp only [add_re, mul_re, neg_re, ofReal_re, ofReal_im, neg_im, re_ofNat, im_ofNat,
    intCast_re, intCast_im, pow_two, mul_im, add_im]
  ring

lemma summable_G {α β γ : ℂ} (h : PD α.re β.re γ.re) (b₁ b₂ : ℂ) :
    Summable (G α β γ b₁ b₂) := by
  set δ := (α.re * γ.re - β.re ^ 2) / (α.re + γ.re)
  have hδ : 0 < δ := div_pos (by linarith [h.2.2]) (by linarith [h.1, h.2.1])
  have hs : ∀ (c : ℝ), Summable fun n : ℤ ↦ rexp (-π * δ * n ^ 2 + 2 * π * c * n) := by
    intro c
    have := (summable_jacobiTheta₂_term_iff (-I * c) (I * δ)).2 (by simpa using hδ)
    refine this.norm.congr fun n ↦ ?_
    rw [norm_jacobiTheta₂_term]
    congr 1
    simp
    ring
  refine Summable.of_norm_bounded ((hs b₁.re).mul_of_nonneg (hs b₂.re) (fun _ ↦ (exp_pos _).le)
    (fun _ ↦ (exp_pos _).le)) fun n ↦ ?_
  rw [norm_G, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have := h.lower n.1 n.2
  nlinarith [Real.pi_pos]

lemma partial_re (α β γ : ℂ) (hγ : γ ≠ 0) (x y : ℝ) :
    (α - β ^ 2 / γ).re * x ^ 2 + 2 * (-I * β / γ).re * x * y + (1 / γ).re * y ^ 2 =
      α.re * x ^ 2 + 2 * β.re * x * ((-β * x - I * y) / γ).re +
        γ.re * ((-β * x - I * y) / γ).re ^ 2 + γ.re * ((-β * x - I * y) / γ).im ^ 2 := by
  have hn : normSq γ ≠ 0 := normSq_eq_zero.not.2 hγ
  simp only [sub_re, div_re, div_im, mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re,
    ofReal_im, pow_two, one_re, one_im, sub_im, normSq_apply] at *
  have hn2 : γ.re ^ 2 + γ.im ^ 2 ≠ 0 := by rw [pow_two, pow_two]; exact hn
  field_simp
  ring

lemma PD.of_pos {a b c : ℝ}
    (h : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    PD a b c := by
  have ha := h 1 0 (by norm_num)
  have hc := h 0 1 (by norm_num)
  norm_num at ha hc
  refine ⟨ha, hc, ?_⟩
  have := h (-b) a (Or.inr ha.ne')
  nlinarith

lemma PD.swap {a b c : ℝ} (h : PD a b c) : PD c b a := ⟨h.2.1, h.1, by linarith [h.2.2]⟩

lemma PD.partial {α β γ : ℂ} (h : PD α.re β.re γ.re) :
    PD (α - β ^ 2 / γ).re (-I * β / γ).re (1 / γ).re := by
  have hγ : γ ≠ 0 := fun e ↦ by have := h.2.1; rw [e] at this; simp at this
  refine PD.of_pos fun x y hxy ↦ ?_
  rw [partial_re α β γ hγ]
  set t := (-β * x - I * y) / γ
  have hδ : 0 < (α.re * γ.re - β.re ^ 2) / (α.re + γ.re) :=
    div_pos (by linarith [h.2.2]) (by linarith [h.1, h.2.1])
  have hl := h.lower x t.re
  have hc := h.2.1
  rcases hxy with hx | hy
  · have : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg t.re, sq_nonneg t.im, mul_pos hδ this]
  · by_cases hx : x = 0
    · subst hx
      have ht : t ≠ 0 := by
        simp only [t, ofReal_zero, mul_zero, zero_sub, ne_eq, div_eq_zero_iff, neg_eq_zero,
          mul_eq_zero, I_ne_zero, ofReal_eq_zero, false_or, not_or]
        exact ⟨hy, hγ⟩
      have : 0 < t.re ^ 2 + t.im ^ 2 := by
        have := normSq_pos.2 ht; rw [normSq_apply] at this; nlinarith
      nlinarith
    · have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg t.re, sq_nonneg t.im, mul_pos hδ this]

lemma G_swap (α β γ b₁ b₂ : ℂ) (n : ℤ × ℤ) : G α β γ b₁ b₂ n = G γ β α b₂ b₁ n.swap := by
  simp only [G, Prod.fst_swap, Prod.snd_swap]; congr 1; ring

/-- The inner Poisson step, in the second variable. -/
lemma tsum_G_snd {α β γ : ℂ} (hγ : 0 < γ.re) (b₁ b₂ : ℂ) (n₁ : ℤ) :
    ∑' n₂ : ℤ, G α β γ b₁ b₂ (n₁, n₂) = 1 / γ ^ (1 / 2 : ℂ) * cexp (π * b₂ ^ 2 / γ) *
      ∑' m₂ : ℤ,
        G (α - β ^ 2 / γ) (-I * β / γ) (1 / γ) (b₁ - β * b₂ / γ) (-I * b₂ / γ) (n₁, m₂) := by
  have hγ0 : γ ≠ 0 := fun h ↦ by simp [h] at hγ
  have e1 : ∀ n₂ : ℤ, G α β γ b₁ b₂ (n₁, n₂) = cexp (-π * α * n₁ ^ 2 + 2 * π * b₁ * n₁) *
      cexp (-π * γ * n₂ ^ 2 + 2 * π * (b₂ - β * n₁) * n₂) := fun n₂ ↦ by
    rw [G, ← Complex.exp_add]; congr 1; ring
  simp_rw [e1]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic hγ, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left]
  congr 1; funext m₂
  simp only [G]
  rw [show ∀ (A B c : ℂ), cexp A * (c * cexp B) = c * cexp (A + B) from fun A B c ↦ by
    rw [Complex.exp_add]; ring, mul_assoc (1 / γ ^ (1 / 2 : ℂ)), ← Complex.exp_add]
  congr 2
  field_simp
  ring_nf
  rw [I_sq]
  ring


lemma re_ne_zero {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun e ↦ by rw [e] at h; simp at h

/-- Poisson summation for the 2-D Gaussian with positive definite real part. -/
theorem tsum_G {α β γ : ℂ} (h : PD α.re β.re γ.re) (b₁ b₂ : ℂ) :
    ∑' n, G α β γ b₁ b₂ n = 1 / (γ ^ (1 / 2 : ℂ) * (α - β ^ 2 / γ) ^ (1 / 2 : ℂ)) *
      cexp (π * (γ * b₁ ^ 2 - 2 * β * b₁ * b₂ + α * b₂ ^ 2) / (α * γ - β ^ 2)) *
      ∑' m, G (γ / (α * γ - β ^ 2)) (-β / (α * γ - β ^ 2)) (α / (α * γ - β ^ 2))
        (-I * (γ * b₁ - β * b₂) / (α * γ - β ^ 2)) (-I * (α * b₂ - β * b₁) / (α * γ - β ^ 2))
        m := by
  have hγ := re_ne_zero h.2.1
  have h' := h.partial
  have hs := re_ne_zero h'.1
  set s := α - β ^ 2 / γ with hs_def
  have hd : α * γ - β ^ 2 = γ * s := by rw [hs_def]; field_simp
  rw [(summable_G h b₁ b₂).tsum_prod]
  simp_rw [tsum_G_snd h.2.1]
  rw [tsum_mul_left, ← hs_def]
  have e2 := Summable.tsum_comm
    (f := fun a b ↦ G s (-I * β / γ) (1 / γ) (b₁ - β * b₂ / γ) (-I * b₂ / γ) (a, b))
    (summable_G h' (b₁ - β * b₂ / γ) (-I * b₂ / γ))
  rw [← e2]
  simp_rw [G_swap s, Prod.swap_prod_mk, tsum_G_snd h'.1]
  rw [tsum_mul_left]
  set d := α * γ - β ^ 2 with hd'
  have hI : I ^ 2 = -1 := I_sq
  have P1 : 1 / γ - (-I * β / γ) ^ 2 / s = α / d := by
    rw [hd]; field_simp; rw [hs_def]; field_simp; linear_combination (-β ^ 2) * hI
  have P2 : -I * (-I * β / γ) / s = -β / d := by
    rw [hd]; field_simp; linear_combination β * hI
  have P3 : 1 / s = γ / d := by rw [hd]; field_simp
  have hN : PD (γ / d).re (-β / d).re (α / d).re := by
    have := h'.swap.partial; rw [P1, P2, P3] at this; exact this.swap
  rw [(summable_G hN _ _).tsum_prod, ← Summable.tsum_comm (f := fun a b ↦ G (γ / d) (-β / d)
    (α / d) (-I * (γ * b₁ - β * b₂) / d) (-I * (α * b₂ - β * b₁) / d) (a, b)) (summable_G hN _ _)]
  simp_rw [G_swap (γ / d), Prod.swap_prod_mk]
  have P4 : -I * b₂ / γ - -I * β / γ * (b₁ - β * b₂ / γ) / s = -I * (α * b₂ - β * b₁) / d := by
    rw [hd]; field_simp; rw [hs_def]; field_simp; ring
  have P5 : -I * (b₁ - β * b₂ / γ) / s = -I * (γ * b₁ - β * b₂) / d := by
    rw [hd]; field_simp
  have E : (π : ℂ) * b₂ ^ 2 / γ + π * (b₁ - β * b₂ / γ) ^ 2 / s =
      π * (γ * b₁ ^ 2 - 2 * β * b₁ * b₂ + α * b₂ ^ 2) / d := by
    rw [hd]; field_simp; rw [hs_def]; field_simp; ring
  rw [P1, P2, P3, P4, P5, ← E, Complex.exp_add]
  ring

section Siegel

variable (P P' : ℝ)

/-- `Q(r) = (P r₁² − P' r₂²)/2`, the form of `A = diag(P, −P')`. -/
def Qf (r : ℝ × ℝ) : ℝ := (P * r.1 ^ 2 - P' * r.2 ^ 2) / 2

/-- `B(r, s) = P r₁s₁ − P' r₂s₂`. -/
def Bf (r s : ℝ × ℝ) : ℝ := P * r.1 * s.1 - P' * r.2 * s.2

/-- The term `q^{Q(r)}·e^{−πvB(r,c)²}·e(B(r,b))` of a Siegel theta function. -/
noncomputable def thT (τ : ℂ) (c b r : ℝ × ℝ) : ℂ :=
  cexp (2 * π * I * τ * Qf P P' r - π * τ.im * (Bf P P' r c) ^ 2 + 2 * π * I * Bf P P' r b)

/-- The entries of the matrix `M` with `thT = exp(−π rᵀMr + …)`. -/
def m11 (c : ℝ × ℝ) (τ v : ℂ) : ℂ := -I * τ * P + v * P ^ 2 * c.1 ^ 2
def m12 (c : ℝ × ℝ) (v : ℂ) : ℂ := -v * P * P' * c.1 * c.2
def m22 (c : ℝ × ℝ) (τ v : ℂ) : ℂ := I * τ * P' + v * P' ^ 2 * c.2 ^ 2

lemma thT_eq (τ : ℂ) (c a b : ℝ × ℝ) (n : ℤ × ℤ) :
    thT P P' τ c b (a + ((n.1 : ℝ), (n.2 : ℝ))) =
      cexp (-π * (m11 P c τ τ.im * a.1 ^ 2 + 2 * m12 P P' c τ.im * a.1 * a.2 +
        m22 P' c τ τ.im * a.2 ^ 2) + 2 * π * I * Bf P P' a b) *
      G (m11 P c τ τ.im) (m12 P P' c τ.im) (m22 P' c τ τ.im)
        (-(m11 P c τ τ.im * a.1 + m12 P P' c τ.im * a.2) + I * P * b.1)
        (-(m12 P P' c τ.im * a.1 + m22 P' c τ τ.im * a.2) - I * P' * b.2) n := by
  rw [thT, G, ← Complex.exp_add]
  congr 1
  simp only [Qf, Bf, m11, m12, m22, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

lemma pd_m (τ : ℂ) (hτ : 0 < τ.im) (hP : 0 < P) (hP' : 0 < P') (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) :
    PD (m11 P c τ τ.im).re (m12 P P' c τ.im).re (m22 P' c τ τ.im).re := by
  have e1 : (m11 P c τ τ.im).re = τ.im * (P + P ^ 2 * c.1 ^ 2) := by
    simp [m11, pow_two]; ring
  have e2 : (m12 P P' c τ.im).re = -τ.im * P * P' * c.1 * c.2 := by
    simp [m12]
  have e3 : (m22 P' c τ τ.im).re = τ.im * (P' ^ 2 * c.2 ^ 2 - P') := by
    simp [m22, pow_two]; ring
  rw [e1, e2, e3]
  have h2 : P' * c.2 ^ 2 = P * c.1 ^ 2 + 2 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · have : P' ^ 2 * c.2 ^ 2 - P' = P' * (P * c.1 ^ 2 + 1) := by linear_combination P' * h2
    rw [this]; positivity
  · have : τ.im * (P + P ^ 2 * c.1 ^ 2) * (τ.im * (P' ^ 2 * c.2 ^ 2 - P')) -
        (-τ.im * P * P' * c.1 * c.2) ^ 2 = τ.im ^ 2 * P * P' := by
      linear_combination (τ.im ^ 2 * P * P') * h2
    nlinarith [mul_pos (mul_pos (pow_pos hτ 2) hP) hP']

/-- The exponent identity behind the S-law of the Siegel theta function, for abstract `M`,
its inverse `N` and `R = A·N·A`. -/
lemma expo_id (al be ga N11 N12 N22 R11 R12 R22 P P' a1 a2 b1 b2 m1 m2 mu1 mu2 : ℂ)
    (hN1 : al * N11 + be * N12 = 1) (hN2 : al * N12 + be * N22 = 0)
    (hN3 : be * N11 + ga * N12 = 0) (hN4 : be * N12 + ga * N22 = 1)
    (hR1 : R11 = P ^ 2 * N11) (hR2 : R12 = -P * P' * N12) (hR3 : R22 = P' ^ 2 * N22)
    (hm1 : m1 = P * mu1) (hm2 : m2 = -P' * mu2) :
    let bt1 := -(al * a1 + be * a2) + I * P * b1
    let bt2 := -(be * a1 + ga * a2) - I * P' * b2
    (-π * (al * a1 ^ 2 + 2 * be * a1 * a2 + ga * a2 ^ 2) + 2 * π * I * (P * a1 * b1 - P' * a2 * b2))
      + π * (N11 * bt1 ^ 2 + 2 * N12 * bt1 * bt2 + N22 * bt2 ^ 2)
      + (-π * (N11 * m1 ^ 2 + 2 * N12 * m1 * m2 + N22 * m2 ^ 2)
        + 2 * π * (-I * (N11 * bt1 + N12 * bt2) * m1 + -I * (N12 * bt1 + N22 * bt2) * m2)) =
    2 * π * I * (P * a1 * b1 - P' * a2 * b2)
      + (-π * (R11 * (mu1 - b1) ^ 2 + 2 * R12 * (mu1 - b1) * (mu2 - b2) + R22 * (mu2 - b2) ^ 2)
        + 2 * π * I * (P * (mu1 - b1) * a1 - P' * (mu2 - b2) * a2)) := by
  intro bt1 bt2
  have hJ : I ^ 2 = -1 := I_sq
  simp only [bt1, bt2]
  linear_combination (a1*π*(-2*I*P*b1 + 2*I*m1 + a1*al + 2*a2*be)) * hN1
    + (a1*π*(2*I*P'*b2 + 2*I*m2 + a1*be + 2*a2*ga)) * hN2
    + (a2*π*(-2*I*P*b1 + 2*I*m1 + a2*be)) * hN3 + (a2*π*(2*I*P'*b2 + 2*I*m2 + a2*ga)) * hN4
    + (π*(b1 - mu1)^2) * hR1 + (2*π*(b1 - mu1)*(b2 - mu2)) * hR2 + (π*(b2 - mu2)^2) * hR3
    + (π*(-2*I^2*N11*P*b1 + 2*I^2*N12*P'*b2 + 2*I*a1 - N11*P*mu1 - N11*m1 - 2*N12*m2)) * hm1
    + (π*(-2*I^2*N12*P*b1 + 2*I^2*N22*P'*b2 + 2*I*a2 - 2*N12*P*mu1 + N22*P'*mu2 - N22*m2)) * hm2
    + (π*(N11*P^2*b1^2 - 2*N11*P^2*b1*mu1 - 2*N12*P*P'*b1*b2 + 2*N12*P*P'*b1*mu2
      + 2*N12*P*P'*b2*mu1 + N22*P'^2*b2^2 - 2*N22*P'^2*b2*mu2)) * hJ

lemma neg_inv_eq (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    -1 / ((x : ℂ) + y * I) = ((-x + y * I) / (x ^ 2 + y ^ 2) : ℂ) := by
  have h' : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  have h'' : (x : ℂ) + y * I ≠ 0 := by
    intro e; apply h'; linear_combination ((x : ℂ) - y * I) * e + y ^ 2 * I_sq
  field_simp
  linear_combination (-(y : ℂ) ^ 2) * I_sq

lemma det_id (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) (c : ℝ × ℝ) (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) :
    let tp : ℂ := (-x + y * I) / (x ^ 2 + y ^ 2)
    let vp : ℂ := y / (x ^ 2 + y ^ 2)
    m11 P c tp vp * m22 P' c tp vp - m12 P P' c vp ^ 2 = P * P' / (x ^ 2 + y ^ 2) := by
  intro tp vp
  have h' : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  have hc' : (P : ℂ) * c.1 ^ 2 - P' * c.2 ^ 2 = -2 := by exact_mod_cast hc
  simp only [tp, vp, m11, m12, m22]
  field_simp
  linear_combination (-I * P * P' * y * (-I * y + x)) * hc'
    + (-P * P' * (I ^ 2 * y ^ 2 - 2 * I * x * y + x ^ 2 + y ^ 2)) * I_sq

lemma inv_ids (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) :
    let tp : ℂ := (-x + y * I) / (x ^ 2 + y ^ 2)
    let vp : ℂ := y / (x ^ 2 + y ^ 2)
    let τ : ℂ := x + y * I
    m11 P c τ y * P' = P * m22 P' c tp vp * (x ^ 2 + y ^ 2) ∧
    m12 P P' c y = m12 P P' c vp * (x ^ 2 + y ^ 2) ∧
    m22 P' c τ y * P = P' * m11 P c tp vp * (x ^ 2 + y ^ 2) := by
  intro tp vp τ
  have h' : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  have hc' : (P : ℂ) * c.1 ^ 2 - P' * c.2 ^ 2 = -2 := by exact_mod_cast hc
  simp only [tp, vp, τ, m11, m12, m22]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (P * P' * y : ℂ) * hc' + (-2 * P * P' * y : ℂ) * I_sq
  · field_simp
  · field_simp
    linear_combination (-P * P' * y : ℂ) * hc' + (2 * P * P' * y : ℂ) * I_sq

lemma aux_exp {S ρ K E X Bab Y : ℂ} (h1 : 1 / S = ρ) (h2 : K + E + X = Bab + Y) :
    cexp K * (1 / S * cexp E * cexp X) = ρ * cexp Bab * cexp Y := by
  rw [h1, show Bab = K + E + X - Y by rw [h2]; ring, Complex.exp_sub, Complex.exp_add,
    Complex.exp_add]
  field_simp

lemma im_neg_inv (τ : ℂ) : (-1 / τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
  simp [Complex.div_im, normSq_apply, pow_two]; ring

theorem siegel_S (hP : 0 < P) (hP' : 0 < P') (c : ℝ × ℝ) (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2)
    (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    ∑' n : ℤ × ℤ, thT P P' (-1 / τ) c b (a + ((n.1 : ℝ), (n.2 : ℝ))) =
      ((‖τ‖ / √(P * P') : ℝ) : ℂ) * cexp (2 * π * I * Bf P P' a b) *
        ∑' m : ℤ × ℤ, thT P P' τ c a (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) := by
  set x := τ.re
  set y := τ.im
  have hn : 0 < x ^ 2 + y ^ 2 := by positivity
  have hτxy : τ = x + y * I := (re_add_im τ).symm
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; positivity
  simp_rw [thT_eq P P' (-1 / τ) c a b]
  rw [tsum_mul_left, tsum_G (pd_m P P' _ hτ' hP hP' c hc)]
  set α := m11 P c (-1 / τ) ((-1 / τ).im)
  set β := m12 P P' c ((-1 / τ).im)
  set γ := m22 P' c (-1 / τ) ((-1 / τ).im)
  have hpd := pd_m P P' _ hτ' hP hP' c hc
  have htp : -1 / τ = ((-x + y * I) / (x ^ 2 + y ^ 2) : ℂ) := by
    rw [hτxy, neg_inv_eq x y hn.ne']
  have hvp : (((-1 / τ).im : ℝ) : ℂ) = (y / (x ^ 2 + y ^ 2) : ℂ) := by
    rw [im_neg_inv]; push_cast; rfl
  have hdet : α * γ - β ^ 2 = P * P' / (x ^ 2 + y ^ 2) := by
    have := det_id P P' x y hn.ne' c hc
    simp only at this
    simp only [α, β, γ]
    rw [hvp, htp, ← this]
  have hR := inv_ids P P' x y hn.ne' c hc
  simp only at hR
  rw [← htp, ← hvp, ← hτxy] at hR
  obtain ⟨hR1, hR2, hR3⟩ := hR
  set d := α * γ - β ^ 2 with hd_def
  have hn' : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hn.ne'
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hP'c : (P' : ℂ) ≠ 0 := by exact_mod_cast hP'.ne'
  have hd0 : d ≠ 0 := by rw [hdet]; exact div_ne_zero (mul_ne_zero hPc hP'c) hn'
  have hRR1 : m11 P c τ y = P ^ 2 * (γ / d) := by
    rw [hdet]; field_simp; linear_combination hR1
  have hRR2 : m12 P P' c y = -P * P' * (-β / d) := by
    rw [hdet]; field_simp; linear_combination hR2
  have hRR3 : m22 P' c τ y = P' ^ 2 * (α / d) := by
    rw [hdet]; field_simp; linear_combination hR3
  have hγ0 : γ ≠ 0 := re_ne_zero hpd.2.1
  have hN1 : α * (γ / d) + β * (-β / d) = 1 := by field_simp; linear_combination -hd_def
  have hN2 : α * (-β / d) + β * (α / d) = 0 := by field_simp; ring
  have hN3 : β * (γ / d) + γ * (-β / d) = 0 := by field_simp; ring
  have hN4 : β * (-β / d) + γ * (α / d) = 1 := by field_simp; linear_combination -hd_def
  have hsq : 1 / (γ ^ (1 / 2 : ℂ) * (α - β ^ 2 / γ) ^ (1 / 2 : ℂ)) =
      ((‖τ‖ / √(P * P') : ℝ) : ℂ) := by
    have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hpd.2.1)
    have h2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hpd.partial.1)
    rw [← mul_cpow ⟨by linarith [abs_lt.1 h1, abs_lt.1 h2],
      by linarith [abs_lt.1 h1, abs_lt.1 h2, Real.pi_pos]⟩]
    have e : γ * (α - β ^ 2 / γ) = ((P * P' / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      push_cast; rw [← hdet, hd_def]; field_simp
    rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
      norm_eq_sqrt_sq_add_sq]
    push_cast
    field_simp
    rfl
  simp only [← tsum_mul_left]
  congr 1
  funext m
  rw [G, thT]
  refine aux_exp hsq ?_
  have hm1 : ((m.1 : ℤ) : ℂ) = P * ((m.1 : ℂ) / P) := by field_simp
  have hm2 : ((m.2 : ℤ) : ℂ) = -P' * (-(m.2 : ℂ) / P') := by field_simp
  have key := expo_id α β γ (γ / d) (-β / d) (α / d) (m11 P c τ y) (m12 P P' c y)
    (m22 P' c τ y) P P' a.1 a.2 b.1 b.2 m.1 m.2 _ _ hN1 hN2 hN3 hN4 hRR1 hRR2 hRR3 hm1 hm2
  simp only at key
  simp only [Qf, Bf, m11, m12, m22, Prod.fst_sub, Prod.snd_sub] at key ⊢
  push_cast
  linear_combination key

end Siegel

lemma norm_thT (τ : ℂ) (c b r : ℝ × ℝ) : ‖thT P P' τ c b r‖ = rexp (-π * τ.im *
    ((P + P ^ 2 * c.1 ^ 2) * r.1 ^ 2 + 2 * (-P * P' * c.1 * c.2) * r.1 * r.2 +
      (P' ^ 2 * c.2 ^ 2 - P') * r.2 ^ 2)) := by
  rw [thT, Complex.norm_exp]
  congr 1
  simp only [Qf, Bf, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat, mul_im]
  rw [← ofReal_pow, ofReal_re]
  ring

lemma thT_bound (τ : ℂ) (hτ : 0 < τ.im) (hP : 0 < P) (hP' : 0 < P') (c b r : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) {K : ℝ} (hK : c.1 ^ 2 + c.2 ^ 2 ≤ K) :
    ‖thT P P' τ c b r‖ ≤
      rexp (-π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) * (r.1 ^ 2 + r.2 ^ 2)) := by
  rw [norm_thT]
  apply Real.exp_le_exp.2
  have h2 : P' * c.2 ^ 2 = P * c.1 ^ 2 + 2 := by linarith
  have hpd : PD (P + P ^ 2 * c.1 ^ 2) (-P * P' * c.1 * c.2) (P' ^ 2 * c.2 ^ 2 - P') := by
    refine ⟨by positivity, ?_, ?_⟩
    · have : P' ^ 2 * c.2 ^ 2 - P' = P' * (P * c.1 ^ 2 + 1) := by linear_combination P' * h2
      rw [this]; positivity
    · nlinarith [mul_pos hP hP']
  have hdet : (P + P ^ 2 * c.1 ^ 2) * (P' ^ 2 * c.2 ^ 2 - P') - (-P * P' * c.1 * c.2) ^ 2 =
      P * P' := by linear_combination (P * P') * h2
  have hl := hpd.lower r.1 r.2
  rw [hdet] at hl
  have htr : 0 < (P + P ^ 2 * c.1 ^ 2) + (P' ^ 2 * c.2 ^ 2 - P') := by
    linarith [hpd.1, hpd.2.1]
  have htrK : (P + P ^ 2 * c.1 ^ 2) + (P' ^ 2 * c.2 ^ 2 - P') ≤ P + (P ^ 2 + P' ^ 2) * K := by
    nlinarith [sq_nonneg c.1, sq_nonneg c.2, sq_nonneg P, sq_nonneg P']
  have hq : 0 ≤ r.1 ^ 2 + r.2 ^ 2 := by positivity
  have hstep : P * P' / (P + (P ^ 2 + P' ^ 2) * K) * (r.1 ^ 2 + r.2 ^ 2) ≤
      P * P' / ((P + P ^ 2 * c.1 ^ 2) + (P' ^ 2 * c.2 ^ 2 - P')) * (r.1 ^ 2 + r.2 ^ 2) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) htr htrK) hq
  have := mul_le_mul_of_nonneg_left (hstep.trans hl) (mul_nonneg Real.pi_pos.le hτ.le)
  have e1 : -π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) * (r.1 ^ 2 + r.2 ^ 2) =
      -(π * τ.im * (P * P' / (P + (P ^ 2 + P' ^ 2) * K) * (r.1 ^ 2 + r.2 ^ 2))) := by ring
  rw [e1]
  linarith

lemma summable_gauss1 {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : s ≠ 0) (o : ℝ) :
    Summable fun m : ℤ ↦ rexp (-π * δ * (s * m + o) ^ 2) := by
  have := (summable_jacobiTheta₂_term_iff (I * ((δ * s * o : ℝ) : ℂ))
    (I * ((δ * s ^ 2 : ℝ) : ℂ))).2 (by
      simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
      exact mul_pos hδ (pow_pos (abs_pos.2 hs) 2 |>.trans_eq (sq_abs s)))
  refine (this.norm.mul_left (rexp (-π * δ * o ^ 2))).congr fun n ↦ ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
  ring

lemma summable_gauss2 {δ : ℝ} (hδ : 0 < δ) {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (o₁ o₂ : ℝ) :
    Summable fun m : ℤ × ℤ ↦
      rexp (-π * δ * ((s₁ * m.1 + o₁) ^ 2 + (s₂ * m.2 + o₂) ^ 2)) := by
  refine ((summable_gauss1 hδ h₁ o₁).mul_of_nonneg (summable_gauss1 hδ h₂ o₂)
    (fun _ ↦ (exp_pos _).le) (fun _ ↦ (exp_pos _).le)).congr fun m ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Splitting a sum over `ℤ²` into the `N₁N₂` cosets of `N₁ℤ × N₂ℤ`. -/
lemma tsum_coset (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (F : ℤ × ℤ → ℂ) (hF : Summable F) :
    ∑' m, F m = ∑ j : Fin N1, ∑ l : Fin N2, ∑' n : ℤ × ℤ, F (n.1 * N1 + j, n.2 * N2 + l) := by
  let e : (Fin N1 × Fin N2) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    ((Equiv.prodProdProdComm (Fin N1) (Fin N2) ℤ ℤ).trans
      ((Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _))).trans
      ((Int.divModEquiv N1).symm.prodCongr (Int.divModEquiv N2).symm)
  rw [← e.tsum_eq]
  have hs : Summable (fun p ↦ F (e p)) := e.summable_iff.2 hF
  rw [hs.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  rfl

section Phi

variable (P P' : ℝ)

/-- Zwegers' completed indefinite theta function, (2.7) of Bringmann–Lovejoy–Rolen as quoted in
v95 §1, for the form `Q` of `A = diag(P, −P')`, along an arbitrary path `c`:
`Φ̂_{a,b}(τ) = √v·Σ_{r ∈ a+ℤ²} q^{Q(r)}·e(B(r, b))·∫_{t₁}^{t₂} e^{−πvB(r, c(x))²} dx`. -/
def Phihat (c : ℝ → ℝ × ℝ) (t₁ t₂ : ℝ) (a b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  (√τ.im : ℂ) * ∑' n : ℤ × ℤ,
    cexp (2 * π * I * τ * Qf P P' (a + ((n.1 : ℝ), (n.2 : ℝ)))) *
    cexp (2 * π * I * Bf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) b) *
    ∫ x in t₁..t₂, cexp (-(π * τ.im * (Bf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) (c x)) ^ 2 : ℝ))

lemma exists_bound_c {c : ℝ → ℝ × ℝ} (hc : Continuous c) (t₁ t₂ : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Set.uIcc t₁ t₂, (c x).1 ^ 2 + (c x).2 ^ 2 ≤ K := by
  have hcont : Continuous fun x ↦ (c x).1 ^ 2 + (c x).2 ^ 2 :=
    ((continuous_fst.comp hc).pow 2).add ((continuous_snd.comp hc).pow 2)
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := t₁) (b := t₂)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

lemma continuous_thT {c : ℝ → ℝ × ℝ} (hc : Continuous c) (τ : ℂ) (b r : ℝ × ℝ) :
    Continuous fun x ↦ thT P P' τ (c x) b r := by
  unfold thT Bf; fun_prop

/-- The bound on `[t₁, t₂]` that gives the uniform convergence. -/
lemma thT_bound_path {c : ℝ → ℝ × ℝ} (hP : 0 < P) (hP' : 0 < P') {t₁ t₂ : ℝ}
    (hcQ : ∀ x ∈ Set.uIcc t₁ t₂, P * (c x).1 ^ 2 - P' * (c x).2 ^ 2 = -2) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x ∈ Set.uIcc t₁ t₂, (c x).1 ^ 2 + (c x).2 ^ 2 ≤ K) (τ : ℂ) (hτ : 0 < τ.im)
    (a b : ℝ × ℝ) :
    let δ := τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)
    0 < δ ∧ Summable (fun n : ℤ × ℤ ↦
      rexp (-π * δ * ((1 * n.1 + a.1) ^ 2 + (1 * n.2 + a.2) ^ 2))) ∧
    ∀ n : ℤ × ℤ, ∀ x ∈ Set.uIcc t₁ t₂, ‖thT P P' τ (c x) b (a + ((n.1 : ℝ), (n.2 : ℝ)))‖ ≤
      rexp (-π * δ * ((1 * n.1 + a.1) ^ 2 + (1 * n.2 + a.2) ^ 2)) := by
  intro δ
  have hδ : 0 < δ := by positivity
  refine ⟨hδ, summable_gauss2 hδ one_ne_zero one_ne_zero _ _, fun n x hx ↦ ?_⟩
  refine (thT_bound τ hτ hP hP' (c x) b _ (hcQ x hx) (hK x hx)).trans_eq ?_
  simp only [δ, Prod.fst_add, Prod.snd_add]
  ring_nf

lemma Phihat_eq {c : ℝ → ℝ × ℝ} (hc : Continuous c) (hP : 0 < P) (hP' : 0 < P') {t₁ t₂ : ℝ}
    (hcQ : ∀ x ∈ Set.uIcc t₁ t₂, P * (c x).1 ^ 2 - P' * (c x).2 ^ 2 = -2) (a b : ℝ × ℝ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    Phihat P P' c t₁ t₂ a b τ = (√τ.im : ℂ) *
      ∫ x in t₁..t₂, ∑' n : ℤ × ℤ, thT P P' τ (c x) b (a + ((n.1 : ℝ), (n.2 : ℝ))) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_c hc t₁ t₂
  obtain ⟨hδ, hu, hb⟩ := thT_bound_path P P' hP hP' hcQ hK0 hK τ hτ a b
  let f : ℤ × ℤ → C(ℝ, ℂ) := fun n ↦
    ⟨fun x ↦ thT P P' τ (c x) b (a + ((n.1 : ℝ), (n.2 : ℝ))), continuous_thT P P' hc τ b _⟩
  have hs : Summable fun n ↦
      ‖(f n).restrict (⟨Set.uIcc t₁ t₂, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hu
    exact (ContinuousMap.norm_le _ (exp_pos _).le).2 fun x ↦ hb n x x.2
  have hI := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hs
  simp only [f, ContinuousMap.coe_mk] at hI
  rw [Phihat, ← hI]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [thT]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma dual_split (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (τ : ℂ) (hτ : 0 < τ.im) (c : ℝ × ℝ)
    (hc : (N1 : ℝ) * c.1 ^ 2 - N2 * c.2 ^ 2 = -2) (a b : ℝ × ℝ) :
    ∑' m : ℤ × ℤ, thT N1 N2 τ c a (((m.1 : ℝ) / N1, -(m.2 : ℝ) / N2) - b) =
      ∑ j : Fin N1, ∑ l : Fin N2, ∑' n : ℤ × ℤ,
        thT N1 N2 τ c a ((-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) +
          ((n.1 : ℝ), (n.2 : ℝ))) := by
  have hN1 : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2 : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  set g : ℤ × ℤ → ℂ := fun m ↦ thT N1 N2 τ c a (((m.1 : ℝ) / N1, (m.2 : ℝ) / N2) - b) with hg
  have e1 : ∑' m : ℤ × ℤ, thT N1 N2 τ c a (((m.1 : ℝ) / N1, -(m.2 : ℝ) / N2) - b) =
      ∑' m : ℤ × ℤ, g ((Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) m) := by
    refine tsum_congr fun m ↦ ?_
    simp only [hg, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq,
      Equiv.neg_apply, Int.cast_neg, neg_div]
  rw [e1, Equiv.tsum_eq]
  have hs : Summable g := by
    refine Summable.of_norm_bounded (summable_gauss2 (o₁ := -b.1) (o₂ := -b.2)
      (by positivity : 0 < τ.im * (N1 * N2) / (N1 + (N1 ^ 2 + N2 ^ 2) * (c.1 ^ 2 + c.2 ^ 2)))
      (inv_ne_zero hN1.ne') (inv_ne_zero hN2.ne')) fun m ↦ ?_
    refine (thT_bound τ hτ hN1 hN2 c a _ hc le_rfl).trans_eq ?_
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring_nf
  rw [tsum_coset N1 N2 g hs]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ tsum_congr fun n ↦ ?_
  simp only [hg]
  congr 1
  ext <;> simp <;> field_simp <;> ring

lemma intervalIntegrable_theta {c : ℝ → ℝ × ℝ} (hc : Continuous c) (hP : 0 < P) (hP' : 0 < P')
    {t₁ t₂ : ℝ} (hcQ : ∀ x ∈ Set.uIcc t₁ t₂, P * (c x).1 ^ 2 - P' * (c x).2 ^ 2 = -2)
    (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    IntervalIntegrable (fun x ↦ ∑' n : ℤ × ℤ, thT P P' τ (c x) b (a + ((n.1 : ℝ), (n.2 : ℝ))))
      MeasureTheory.volume t₁ t₂ := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_c hc t₁ t₂
  obtain ⟨-, hu, hb⟩ := thT_bound_path P P' hP hP' hcQ hK0 hK τ hτ a b
  exact (continuousOn_tsum (fun n ↦ (continuous_thT P P' hc τ b _).continuousOn) hu
    (fun n x hx ↦ hb n x hx)).intervalIntegrable

/-- **Zwegers' formula (S)** for the completed function (2.7), for `A = diag(N₁, −N₂)` and any
continuous path `c` with `Q(c(x)) = −1` on `[t₁, t₂]`. -/
theorem Phihat_S (N1 N2 : ℕ) [NeZero N1] [NeZero N2] {c : ℝ → ℝ × ℝ} (hc : Continuous c)
    {t₁ t₂ : ℝ} (hcQ : ∀ x ∈ Set.uIcc t₁ t₂, (N1 : ℝ) * (c x).1 ^ 2 - N2 * (c x).2 ^ 2 = -2)
    (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Phihat N1 N2 c t₁ t₂ a b (-1 / τ) =
      cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ) *
        ∑ j : Fin N1, ∑ l : Fin N2,
          Phihat N1 N2 c t₁ t₂ (-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) a τ := by
  have hN1 : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2 : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have hτ' : 0 < (-1 / τ).im := by
    rw [im_neg_inv]; have := hτ; positivity
  rw [Phihat_eq _ _ hc hN1 hN2 hcQ a b _ hτ']
  simp_rw [Phihat_eq _ _ hc hN1 hN2 hcQ _ a τ hτ]
  rw [intervalIntegral.integral_congr (g := fun x ↦ ((‖τ‖ / √((N1 : ℝ) * N2) : ℝ) : ℂ) *
      cexp (2 * π * I * Bf N1 N2 a b) * ∑ j : Fin N1, ∑ l : Fin N2, ∑' n : ℤ × ℤ,
        thT N1 N2 τ (c x) a ((-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) +
          ((n.1 : ℝ), (n.2 : ℝ)))) fun x hx ↦ by
    simp only
    rw [siegel_S _ _ hN1 hN2 _ (hcQ x hx) a b τ hτ, dual_split N1 N2 τ hτ _ (hcQ x hx)]]
  rw [intervalIntegral.integral_const_mul]
  have hI : ∀ (j : Fin N1) (l : Fin N2), IntervalIntegrable (fun x ↦ ∑' n : ℤ × ℤ,
      thT N1 N2 τ (c x) a ((-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) +
        ((n.1 : ℝ), (n.2 : ℝ)))) MeasureTheory.volume t₁ t₂ := fun j l ↦
    intervalIntegrable_theta (N1 : ℝ) (N2 : ℝ) hc hN1 hN2 hcQ _ a τ hτ
  have hI2 : ∀ j : Fin N1, IntervalIntegrable (fun x ↦ ∑ l : Fin N2, ∑' n : ℤ × ℤ,
      thT N1 N2 τ (c x) a ((-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) +
        ((n.1 : ℝ), (n.2 : ℝ)))) MeasureTheory.volume t₁ t₂ := by
    intro j
    have := IntervalIntegrable.sum Finset.univ (fun l _ ↦ hI j l)
    refine this.congr fun x _ ↦ ?_
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hI2 j)]
  simp_rw [intervalIntegral.integral_finsetSum (fun l _ ↦ hI _ l)]
  simp_rw [← Finset.mul_sum]
  have hv : √((-1 / τ).im) * (‖τ‖ / √((N1 : ℝ) * N2)) = √τ.im / √((N1 : ℝ) * N2) := by
    rw [im_neg_inv, norm_eq_sqrt_sq_add_sq, Real.sqrt_div hτ.le]
    have : 0 < √(τ.re ^ 2 + τ.im ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, hv]
  push_cast
  ring

end Phi

end MockTheta.ZwegersS


end
