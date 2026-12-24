module

public import MockTheta.G3RadialTail
public import MockTheta.G3FermatDeriv
public import MockTheta.G3Taylor
public import MockTheta.G3BoundaryAux
import Mathlib.Tactic

/-!
# The block functions of the boundary radial limit (v242 §3)

With `X = X₀e^{−At}`, `Q = Q₀e^{−Bt}`, `Q₀` a primitive `m`-th root of unity, the `s`-th blocks
of `g₃(X, Q)` and of `X^{−2} g̃(X, Q)` are, with `η = smBt` and `T = m²Bt`,
`e^{−s²T} Π_s^{−1} F(η, t)` and `Π_s G(η, t)`, `Π_s = Π_{r<s} P(rmBt, t)`, for the functions
`P = g3_PP`, `F = g3_FF`, `G = g3_GG` of `(η, t) ∈ ℝ²`, smooth near `0`, with
`P(η, 0) = ρ(mη)`, `F(η, 0) = S_fwd(e^{−η})`, `G(η, 0) = S_tail(e^{−η})`.
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.G3

/-- `e^{−(aη + ct)}` at `p = (η, t)`. -/
def g3_E2 (a c : ℝ) (p : ℝ × ℝ) : ℂ := Complex.exp ((-(a * p.1 + c * p.2) : ℝ) : ℂ)

/-- The factor `1 − X₀Q₀^i e^{−(η + (iB + A)t)}`. -/
def g3_f1 (Q₀ X₀ : ℂ) (A : ℤ) (B i : ℕ) (p : ℝ × ℝ) : ℂ :=
  1 - X₀ * Q₀ ^ i * g3_E2 1 (i * B + A) p

/-- The factor `1 − X₀^{−1}Q₀^{i+1} e^{−(η + ((i+1)B − A)t)}`. -/
def g3_f2 (Q₀ X₀ : ℂ) (A : ℤ) (B i : ℕ) (p : ℝ × ℝ) : ℂ :=
  1 - X₀⁻¹ * Q₀ ^ (i + 1) * g3_E2 1 ((i + 1) * B - A) p

/-- `P(η, t) = Π_{i<m} f₂ᵢ f₁ᵢ`, so that `P_r(t) = P(rmBt, t)`. -/
def g3_PP (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∏ i ∈ range m, (g3_f2 Q₀ X₀ A B i p * g3_f1 Q₀ X₀ A B i p)

/-- The forward block function `F(η, t)`. -/
def g3_FF (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑ j ∈ range m, Q₀ ^ (j * (j + 1)) * g3_E2 (2 * j + 1) (j * (j + 1) * B) p /
    ((∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i p) * ∏ i ∈ range (j + 1), g3_f2 Q₀ X₀ A B i p)

/-- The tail block function `G(η, t)`. -/
def g3_GG (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B : ℕ) (p : ℝ × ℝ) : ℂ :=
  X₀⁻¹ ^ 2 * g3_E2 0 (-(2 * A)) p * ∑ j ∈ range m, (∏ i ∈ range j, g3_f2 Q₀ X₀ A B i p) *
    (∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i p) * Q₀ ^ (j + 1) * g3_E2 1 ((j + 1) * B) p

variable {m B : ℕ} {Q₀ X₀ : ℂ} {A : ℤ}

lemma g3_E2_eq (a c : ℝ) (p : ℝ × ℝ) :
    g3_E2 a c p = ((Real.exp (-(a * p.1 + c * p.2)) : ℝ) : ℂ) := by
  rw [g3_E2, ofReal_exp]

/-! ### The blocks -/

lemma g3_f_eq (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s i : ℕ) :
    1 - g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (s * m) * g3_Qt Q₀ B t ^ i =
        g3_f2 Q₀ X₀ A B i (s * m * B * t, t) ∧
    1 - g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (s * m) * g3_Qt Q₀ B t ^ i =
        g3_f1 Q₀ X₀ A B i (s * m * B * t, t) := by
  obtain ⟨h1, h2⟩ := g3_factors (A := A) (B := B) hq hX t s i
  rw [h1, h2, g3_f1, g3_f2, g3_E2_eq, g3_E2_eq, ← Real.exp_add, ← Real.exp_add]
  constructor <;> congr 4 <;> ring

lemma g3_P_eq (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s : ℕ) :
    g3_P Q₀ X₀ A B m s t = g3_PP m Q₀ X₀ A B (s * m * B * t, t) := by
  rw [g3_P, qPochhammer, qPochhammer, ← prod_mul_distrib, g3_PP]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [mul_assoc _ (g3_Qt Q₀ B t ^ (s * m)), ← mul_assoc, (g3_f_eq hq hX t s i).1,
    mul_assoc (g3_Xt X₀ A t), ← mul_assoc (g3_Xt X₀ A t), (g3_f_eq hq hX t s i).2]

lemma g3_poch_f1 (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s n : ℕ) :
    (g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (s * m); g3_Qt Q₀ B t)_n =
      ∏ i ∈ range n, g3_f1 Q₀ X₀ A B i (s * m * B * t, t) := by
  rw [qPochhammer]; exact prod_congr rfl fun i _ ↦ (g3_f_eq hq hX t s i).2

lemma g3_poch_f2 (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s n : ℕ) :
    (g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (s * m); g3_Qt Q₀ B t)_n =
      ∏ i ∈ range n, g3_f2 Q₀ X₀ A B i (s * m * B * t, t) := by
  rw [qPochhammer]; exact prod_congr rfl fun i _ ↦ (g3_f_eq hq hX t s i).1

lemma g3_Q0_pow_block (hq : IsPrimitiveRoot Q₀ m) (s j : ℕ) :
    Q₀ ^ ((s * m + j + 1) * (s * m + j)) = Q₀ ^ (j * (j + 1)) ∧
      Q₀ ^ (s * m + j + 1) = Q₀ ^ (j + 1) := by
  constructor
  · rw [show (s * m + j + 1) * (s * m + j) = j * (j + 1) + m * (s * (s * m + 2 * j + 1)) by ring,
      pow_add, pow_mul Q₀ m, hq.pow_eq_one, one_pow, mul_one]
  · rw [show s * m + j + 1 = (j + 1) + m * s by ring, pow_add, pow_mul Q₀ m, hq.pow_eq_one,
      one_pow, mul_one]

/-- **The forward block**: `Σ_{j<m}` of the terms `sm + j` of `g₃(X, Q)` is
`e^{−s²T} Π_s^{−1} F(smBt, t)`, `T = m²Bt`. -/
lemma g3_fwd_block (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s : ℕ) :
    ∑ j ∈ range m, g3_Qt Q₀ B t ^ ((s * m + j + 1) * (s * m + j)) /
      ((g3_Xt X₀ A t; g3_Qt Q₀ B t)_(s * m + j + 1) *
        (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_(s * m + j + 1)) =
      ((Real.exp (-(s ^ 2 * (m ^ 2 * B * t))) : ℝ) : ℂ) *
        (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t)⁻¹ * g3_FF m Q₀ X₀ A B (s * m * B * t, t) := by
  rw [g3_FF, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have b1 := g3_poch_blocks (g3_Xt X₀ A t) (g3_Qt Q₀ B t) m s (j + 1)
  have b2 := g3_poch_blocks (g3_Qt Q₀ B t / g3_Xt X₀ A t) (g3_Qt Q₀ B t) m s (j + 1)
  rw [show s * m + j + 1 = s * m + (j + 1) by ring] at *
  rw [b1, b2, g3_poch_f1 hq hX, g3_poch_f2 hq hX, g3_Qt_pow]
  rw [show s * m + (j + 1) = s * m + j + 1 by ring] at *
  rw [(g3_Q0_pow_block hq s j).1, g3_E2_eq]
  have hP : ∀ r, g3_P Q₀ X₀ A B m r t =
      (g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m); g3_Qt Q₀ B t)_m *
        (g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m); g3_Qt Q₀ B t)_m := fun r ↦ rfl
  simp only [hP, prod_mul_distrib]
  have he : ((Real.exp (-(((s * m + j + 1) * (s * m + j) : ℕ) * B * t)) : ℝ) : ℂ) =
      ((Real.exp (-(s ^ 2 * (m ^ 2 * B * t))) : ℝ) : ℂ) *
        ((Real.exp (-((2 * j + 1) * (s * m * B * t, t).1 + j * (j + 1) * B * (s * m * B * t,
          t).2)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.exp_add]; congr 2; push_cast; ring
  rw [he]
  simp only [div_eq_mul_inv, mul_inv]
  push_cast
  ring

/-- **The tail block**: `X^{−2} Σ_{j<m} u_{sm+j}(t) = Π_s G(smBt, t)`. -/
lemma g3_tail_block (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s : ℕ) :
    (g3_Xt X₀ A t)⁻¹ ^ 2 * ∑ j ∈ range m, g3_u Q₀ X₀ A B (s * m + j) t =
      (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t) * g3_GG m Q₀ X₀ A B (s * m * B * t, t) := by
  simp only [g3_u_block, ← mul_sum]
  rw [g3_GG]
  simp only [g3_poch_f1 hq hX]
  simp only [g3_poch_f2 hq hX]
  simp only [g3_Qt_pow]
  have hj : ∀ j ∈ range m, Q₀ ^ (s * m + j + 1) *
      ((Real.exp (-(((s * m + j + 1 : ℕ) : ℝ) * B * t)) : ℝ) : ℂ) =
      Q₀ ^ (j + 1) * g3_E2 1 ((j + 1) * B) (s * m * B * t, t) := fun j _ ↦ by
    rw [(g3_Q0_pow_block hq s j).2, g3_E2_eq]; congr 3; push_cast; ring
  rw [sum_congr rfl fun j hj' ↦ by rw [mul_assoc, hj j hj']]
  have hXi : (g3_Xt X₀ A t)⁻¹ ^ 2 = X₀⁻¹ ^ 2 * g3_E2 0 (-(2 * A)) (s * m * B * t, t) := by
    rw [g3_Xt, g3_E2_eq, mul_inv, mul_pow, ← ofReal_inv, ← ofReal_pow, ← Real.exp_neg,
      ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  rw [hXi]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Smoothness -/

lemma g3_E2_contDiff (a c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (g3_E2 a c) := by
  unfold g3_E2; fun_prop

lemma g3_f1_contDiff (i : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (g3_f1 Q₀ X₀ A B i) := by
  unfold g3_f1; exact contDiff_const.sub (contDiff_const.mul (g3_E2_contDiff _ _))

lemma g3_f2_contDiff (i : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (g3_f2 Q₀ X₀ A B i) := by
  unfold g3_f2; exact contDiff_const.sub (contDiff_const.mul (g3_E2_contDiff _ _))

lemma g3_PP_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (g3_PP m Q₀ X₀ A B) := by
  unfold g3_PP
  exact contDiff_prod fun i _ ↦ (g3_f2_contDiff i).mul (g3_f1_contDiff i)

lemma g3_f_ne (hq : IsPrimitiveRoot Q₀ m) (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) (i : ℕ)
    (hi : i < m) : g3_f1 Q₀ X₀ A B i 0 ≠ 0 ∧ g3_f2 Q₀ X₀ A B i 0 ≠ 0 := by
  have h := g3_roots_ne hq hω i (mem_range.2 hi)
  have e : ∀ c, g3_E2 1 c 0 = 1 := fun c ↦ by simp [g3_E2]
  simp only [g3_f1, g3_f2, e, mul_one]
  exact h

lemma g3_FF_contDiffAt (hq : IsPrimitiveRoot Q₀ m) (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (g3_FF m Q₀ X₀ A B) 0 := by
  unfold g3_FF
  refine ContDiffAt.sum fun j hj ↦ ?_
  simp only [div_eq_mul_inv]
  refine (contDiffAt_const.mul (g3_E2_contDiff _ _).contDiffAt).mul (ContDiffAt.inv
    ((contDiffAt_prod fun i _ ↦
        (g3_f1_contDiff (Q₀ := Q₀) (X₀ := X₀) (A := A) (B := B) i).contDiffAt).mul
      (contDiffAt_prod fun i _ ↦
        (g3_f2_contDiff (Q₀ := Q₀) (X₀ := X₀) (A := A) (B := B) i).contDiffAt)) ?_)
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i hi ↦ ?_) (prod_ne_zero_iff.2 fun i hi ↦ ?_)
  · exact (g3_f_ne hq hω i (by have := mem_range.1 hi; have := mem_range.1 hj; omega)).1
  · exact (g3_f_ne hq hω i (by have := mem_range.1 hi; have := mem_range.1 hj; omega)).2

lemma g3_GG_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (g3_GG m Q₀ X₀ A B) := by
  unfold g3_GG
  refine (contDiff_const.mul (g3_E2_contDiff _ _)).mul (ContDiff.sum fun j _ ↦ ?_)
  exact (((contDiff_prod fun i _ ↦
    g3_f2_contDiff (Q₀ := Q₀) (X₀ := X₀) (A := A) (B := B) i).mul
    (contDiff_prod fun i _ ↦ g3_f1_contDiff (Q₀ := Q₀) (X₀ := X₀) (A := A) (B := B) i)).mul
      contDiff_const).mul (g3_E2_contDiff _ _)

/-! ### Values at `t = 0` -/

lemma g3_E2_t0 (a c η : ℝ) : g3_E2 a c (η, 0) = ((Real.exp (-(a * η)) : ℝ) : ℂ) := by
  rw [g3_E2_eq]; simp

lemma g3_PP_t0 (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0)
    (η : ℝ) : g3_PP m Q₀ X₀ A B (η, 0) = ((g3_rhoB (m * η) : ℝ) : ℂ) := by
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; norm_num at hω
  have hωi := g3_ω_inv hω
  set Y : ℂ := ((Real.exp (-η) : ℝ) : ℂ)
  have e1 := g3_poch_root hm hq (X₀⁻¹ * Q₀ * Y)
  have e2 := g3_poch_root hm hq (X₀ * Y)
  rw [qPochhammer] at e1 e2
  rw [g3_PP, prod_mul_distrib]
  simp only [g3_f1, g3_f2, g3_E2_t0, one_mul]
  rw [show ∏ i ∈ range m, (1 - X₀⁻¹ * Q₀ ^ (i + 1) * Y) =
      ∏ i ∈ range m, (1 - X₀⁻¹ * Q₀ * Y * Q₀ ^ i) from prod_congr rfl fun i _ ↦ by ring,
    show ∏ i ∈ range m, (1 - X₀ * Q₀ ^ i * Y) =
      ∏ i ∈ range m, (1 - X₀ * Y * Q₀ ^ i) from prod_congr rfl fun i _ ↦ by ring, e1, e2,
    mul_pow, mul_pow, mul_pow, hq.pow_eq_one, inv_pow, hωi]
  have hY : Y ^ m = cexp (-(↑m * ↑η)) := by
    simp only [Y]; rw [ofReal_exp, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hY2 : cexp (-(2 * (↑m * ↑η))) = Y ^ m * Y ^ m := by
    rw [hY, ← Complex.exp_add]; ring_nf
  rw [g3_rhoB]; push_cast
  rw [hY2, ← hY]
  linear_combination -(Y ^ m) ^ 2 * hω

lemma g3_FF_t0 (η : ℝ) :
    g3_FF m Q₀ X₀ A B (η, 0) = g3_Sfwd m Q₀ X₀ ((Real.exp (-η) : ℝ) : ℂ) := by
  rw [g3_FF, g3_Sfwd]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [g3_f1, g3_f2, g3_E2_t0, one_mul, qPochhammer]
  congr 1
  · congr 1
    rw [← ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  · congr 1 <;> exact prod_congr rfl fun i _ ↦ by ring

lemma g3_GG_t0 (η : ℝ) :
    g3_GG m Q₀ X₀ A B (η, 0) = g3_Stail m Q₀ X₀ ((Real.exp (-η) : ℝ) : ℂ) := by
  rw [g3_GG, g3_Stail, mul_sum, mul_sum]
  simp only [g3_f1, g3_f2, g3_E2_t0, one_mul, zero_mul, neg_zero, Real.exp_zero, ofReal_one,
    mul_one, qPochhammer]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show ∏ i ∈ range j, (1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Real.exp (-η) : ℝ) : ℂ)) =
      ∏ i ∈ range j, (1 - Q₀ * ((Real.exp (-η) : ℝ) : ℂ) / X₀ * Q₀ ^ i) from
      prod_congr rfl fun i _ ↦ by ring,
    show ∏ i ∈ range (j + 1), (1 - X₀ * Q₀ ^ i * ((Real.exp (-η) : ℝ) : ℂ)) =
      ∏ i ∈ range (j + 1), (1 - X₀ * ((Real.exp (-η) : ℝ) : ℂ) * Q₀ ^ i) from
      prod_congr rfl fun i _ ↦ by ring]
  ring

/-- `η ↦ (F + G)(η, 0)` has derivative `−(S_fwd + S_tail)′(1)` at `0`. -/
lemma g3_FG_deriv (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) + fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) =
      -deriv (fun Y ↦ g3_Sfwd m Q₀ X₀ Y + g3_Stail m Q₀ X₀ Y) 1 := by
  have hc : HasDerivAt (fun η : ℝ ↦ ((η, (0 : ℝ)) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hF := ((g3_FF_contDiffAt (A := A) (B := B) hq hω (n := 1)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
  have hG := (((g3_GG_contDiff (m := m) (Q₀ := Q₀) (X₀ := X₀) (A := A) (B := B)
    (n := 1)).differentiable (by norm_num)) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
  have h1 := hF.add hG
  -- the same derivative through `S_fwd + S_tail`
  have hS := (g3_Ssum_differentiableAt hm hq hω).hasDerivAt
  have hE : HasDerivAt (fun z : ℂ ↦ cexp (-z)) (-1) (((0 : ℝ) : ℂ)) := by
    have := (hasDerivAt_id (0 : ℂ)).neg.cexp
    simpa using this
  have hE1 : cexp (-(((0 : ℝ) : ℂ))) = 1 := by simp
  rw [← hE1] at hS
  have h2 := (HasDerivAt.comp (h := fun z : ℂ ↦ cexp (-z)) _ hS hE).comp_ofReal
  have e : ∀ η : ℝ, ((g3_FF m Q₀ X₀ A B ∘ fun η : ℝ ↦ ((η, (0 : ℝ)) : ℝ × ℝ)) +
      (g3_GG m Q₀ X₀ A B ∘ fun η : ℝ ↦ ((η, (0 : ℝ)) : ℝ × ℝ))) η =
      ((fun Y ↦ g3_Sfwd m Q₀ X₀ Y + g3_Stail m Q₀ X₀ Y) ∘ fun z : ℂ ↦ cexp (-z)) (η : ℂ) := by
    intro η
    simp only [Pi.add_apply, Function.comp_apply, g3_FF_t0, g3_GG_t0, ofReal_exp, ofReal_neg]
  have h1' := h1.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ (e η).symm)
  have hu := h2.unique h1'
  rw [← hu, hE1]; ring

/-- `∂ₜP(0, 0) = s_B B + s_A A`. -/
lemma g3_PP_deriv_t (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) = g3_sB m Q₀ X₀ * B + g3_sA m Q₀ X₀ * A := by
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; norm_num at hω
  set c1 : ℕ → ℂ := fun i ↦ (i : ℂ) * B + A
  set c2 : ℕ → ℂ := fun i ↦ ((i : ℂ) + 1) * B - A
  set φ : ℕ → ℂ → ℂ := fun i z ↦ (1 - X₀⁻¹ * Q₀ ^ (i + 1) * cexp (-(c2 i * z))) *
    (1 - X₀ * Q₀ ^ i * cexp (-(c1 i * z)))
  set φ' : ℕ → ℂ → ℂ := fun i z ↦ (X₀⁻¹ * Q₀ ^ (i + 1) * (c2 i * cexp (-(c2 i * z)))) *
      (1 - X₀ * Q₀ ^ i * cexp (-(c1 i * z))) +
    (1 - X₀⁻¹ * Q₀ ^ (i + 1) * cexp (-(c2 i * z))) * (X₀ * Q₀ ^ i * (c1 i * cexp (-(c1 i * z))))
  have hφ : ∀ i ∈ range m, HasDerivAt (φ i) (φ' i 0) 0 := fun i _ ↦ by
    have a1 := (((hasDerivAt_id (0 : ℂ)).const_mul (c2 i)).neg.cexp.const_mul
      (X₀⁻¹ * Q₀ ^ (i + 1))).const_sub 1
    have a2 := (((hasDerivAt_id (0 : ℂ)).const_mul (c1 i)).neg.cexp.const_mul
      (X₀ * Q₀ ^ i)).const_sub 1
    have := a1.mul a2
    refine this.congr_deriv ?_
    simp only [φ', id, Pi.neg_apply, mul_one, mul_zero, neg_zero, Complex.exp_zero]; ring
  have hroots := g3_roots_ne hq hω
  have hφ0 : ∀ i ∈ range m, φ i 0 ≠ 0 := fun i hi ↦ by
    simp only [φ, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    exact mul_ne_zero (hroots i hi).2 (hroots i hi).1
  have hprod := g3_prod_hasDerivAt (range m) φ φ' hφ hφ0
  have hPP00 : g3_PP m Q₀ X₀ A B (0, 0) = 1 := by
    rw [g3_PP_t0 hm hq hω]; simp [g3_rhoB]
  have hP0 : ∏ i ∈ range m, φ i 0 = 1 := by
    rw [← hPP00]
    simp only [g3_PP, g3_f1, g3_f2, g3_E2_t0, φ, mul_zero, neg_zero, Complex.exp_zero,
      Real.exp_zero, ofReal_one, mul_one]
  have hsum : ∑ i ∈ range m, φ' i 0 / φ i 0 = g3_sB m Q₀ X₀ * B + g3_sA m Q₀ X₀ * A := by
    rw [g3_sB, g3_sA, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := hroots i hi
    simp only [φ, φ', c1, c2, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    generalize X₀ * Q₀ ^ i = z at h1 ⊢
    generalize X₀⁻¹ * Q₀ ^ (i + 1) = w at h2 ⊢
    field_simp
    ring
  rw [hP0, one_mul, hsum] at hprod
  rw [← ofReal_zero] at hprod
  have h2 := hprod.comp_ofReal
  have hc : HasDerivAt (fun t : ℝ ↦ (((0 : ℝ), t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  have h1 := ((g3_PP_contDiff (m := m) (Q₀ := Q₀) (X₀ := X₀) (A := A) (B := B)
    (n := 1)).differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
  have e : ∀ t : ℝ, (g3_PP m Q₀ X₀ A B ∘ fun t : ℝ ↦ (((0 : ℝ), t) : ℝ × ℝ)) t =
      ∏ i ∈ range m, φ i (t : ℂ) := fun t ↦ by
    simp only [Function.comp_apply, g3_PP, g3_f1, g3_f2, g3_E2, φ, c1, c2]
    refine prod_congr rfl fun i _ ↦ ?_
    push_cast; ring_nf
  have h1' := h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (e t).symm)
  exact (h2.unique h1').symm

end MockTheta.G3
