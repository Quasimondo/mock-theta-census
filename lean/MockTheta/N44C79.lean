module

public import MockTheta.N44C77
import Mathlib.Tactic

/-!
# v216 Corollary 79: the cancellation behind `d⁺₀ = 0`

`w_j = e^{−5πi/9}ω^j`, `u_j = (1 − w_j)^{1/3}` (principal), `T_k = u_{k+1}u_{k+2}²` (indices
modulo 3), `a′ = (a′₀, a′₁, a′₂) = ((2 + ω²)/3, (1 + 2ω)/3, (2 + ω²)/3)` (`V216.a6`): then
`Σ_k a′_k T_k = 0`. With `a = 2 sin(π/18)`, `b = 2 sin(5π/18)`, `c = 2 sin(7π/18)`:
`1 − w₀ = b·e^{2πi/9}`, `1 − w₁ = a·e^{−4πi/9}`, `1 − w₂ = c·e^{−iπ/9}`, so
`√3·Σ_k a′_kT_k = e^{−7πi/18}(a^{1/3}c^{2/3} + a^{2/3}b^{1/3} − b^{2/3}c^{1/3})`, and the bracket
vanishes by `abc = 1` and `ab = b − 1`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V216

/-- `w_j = e^{−5πi/9}ω^j`. -/
def n44_w (j : ℕ) : ℂ := cexp (-(5 * π / 9 : ℝ) * I) * om ^ j

/-- `u_j = (1 − w_j)^{1/3}`, the principal cube root. -/
def n44_u (j : ℕ) : ℂ := (1 - n44_w j) ^ (1 / 3 : ℂ)

/-- `T_k = u_{k+1}u_{k+2}²`, indices modulo 3. -/
def n44_T : Fin 3 → ℂ := ![n44_u 1 * n44_u 2 ^ 2, n44_u 2 * n44_u 0 ^ 2, n44_u 0 * n44_u 1 ^ 2]

lemma n44_w_mul_om (j : ℕ) : n44_w j * om = n44_w (j + 1) := by
  simp only [n44_w, pow_succ]; ring

/-- `1 − e^{iθ} = 2 sin(θ/2)·e^{i(θ/2 − π/2)}`. -/
lemma n44_one_sub_exp (θ : ℝ) :
    1 - cexp (θ * I) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * cexp ((θ / 2 - π / 2 : ℝ) * I) := by
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, show 2 * (θ / 2) / 2 = θ / 2 by ring]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hs, hc]
  generalize Real.sin (θ / 2) = x
  generalize Real.cos (θ / 2) = y
  apply Complex.ext <;> simp [-ofReal_pow]; ring

lemma n44_w0 : n44_w 0 = cexp ((13 * π / 9 : ℝ) * I) := by
  rw [n44_w, pow_zero, mul_one, show ((13 * π / 9 : ℝ) : ℂ) * I =
    ((-(5 * π / 9) : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]
  push_cast; ring_nf

lemma n44_w1 : n44_w 1 = cexp ((π / 9 : ℝ) * I) := by
  rw [n44_w, pow_one, om, ← Complex.exp_add]; congr 1; push_cast; ring

lemma n44_w2 : n44_w 2 = cexp ((7 * π / 9 : ℝ) * I) := by
  rw [n44_w, om, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `u = (r·e^{iφ})^{1/3} = r^{1/3}e^{iφ/3}`. -/
lemma n44_cbrt {r φ : ℝ} (hr : 0 < r) (h1 : -π < φ) (h2 : φ ≤ π) :
    ((r : ℂ) * cexp (φ * I)) ^ (1 / 3 : ℂ) =
      ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ) * cexp ((φ / 3 : ℝ) * I) := by
  rw [n44_cpow_polar hr h1 h2, Complex.ofReal_cpow hr.le]
  push_cast; ring_nf

/-- `2 sin x sin y = cos(x − y) − cos(x + y)`. -/
lemma n44_two_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- `a = 2 sin(π/18)`, `b = 2 sin(5π/18)`, `c = 2 sin(7π/18)`: `ab = b − 1`, `bc = c + 1`. -/
lemma n44_abc : (2 * Real.sin (π / 18)) * (2 * Real.sin (5 * π / 18)) =
      2 * Real.sin (5 * π / 18) - 1 ∧
    (2 * Real.sin (5 * π / 18)) * (2 * Real.sin (7 * π / 18)) = 2 * Real.sin (7 * π / 18) + 1 := by
  have h1 := n44_two_sin_mul_sin (π / 18) (5 * π / 18)
  have h2 := n44_two_sin_mul_sin (5 * π / 18) (7 * π / 18)
  have c1 : Real.cos (π / 18 - 5 * π / 18) = Real.sin (5 * π / 18) := by
    rw [show π / 18 - 5 * π / 18 = -(4 * π / 18) by ring, Real.cos_neg,
      ← Real.sin_pi_div_two_sub]; congr 1; ring
  have c2 : Real.cos (π / 18 + 5 * π / 18) = 1 / 2 := by
    rw [show π / 18 + 5 * π / 18 = π / 3 by ring, Real.cos_pi_div_three]
  have c3 : Real.cos (5 * π / 18 - 7 * π / 18) = Real.sin (7 * π / 18) := by
    rw [show 5 * π / 18 - 7 * π / 18 = -(2 * π / 18) by ring, Real.cos_neg,
      ← Real.sin_pi_div_two_sub]; congr 1; ring
  have c4 : Real.cos (5 * π / 18 + 7 * π / 18) = -(1 / 2) := by
    rw [show 5 * π / 18 + 7 * π / 18 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  constructor <;> nlinarith

lemma n44_e3 {x y z w : ℝ} (h : x + y + 2 * z = w) :
    cexp ((x : ℂ) * I) * cexp ((y : ℂ) * I) * cexp ((z : ℂ) * I) ^ 2 = cexp ((w : ℂ) * I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← h]; push_cast; ring_nf

/-- **Corollary 79** of v216, the cancellation of its proof: `Σ_k a′_k·T_k = 0`, where
`T_k = u_{k+1}u_{k+2}²`, `u_j = (1 − w_j)^{1/3}`, `w_j = e^{−5πi/9}ω^j`, `a′₀ = a′₂ = (2 + ω²)/3`,
`a′₁ = (1 + 2ω)/3`.

[formalises: v216 Corollary 79 (the cancellation Σ a′_k T_k = 0 of the proof)]

Scope: only the identity `Σ_k a′_k T_k = 0` (`V216.a6`, `n44_T`, principal cube roots); that the
three constants `𝔠(ω, −iω^k)` differ by the factors `T_k` only (so that `d⁺₀` is a non-zero
multiple of this sum) concerns the recipe `(R₃)`, which is not formalised. -/
theorem n44_C79 : ∑ k : Fin 3, a6 k * n44_T k = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨hab, hbc⟩ := n44_abc
  set a := 2 * Real.sin (π / 18) with had
  set b := 2 * Real.sin (5 * π / 18) with hbd
  set c := 2 * Real.sin (7 * π / 18) with hcd
  have ha : 0 < a := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := π / 18) (by positivity) (by linarith); positivity
  have hb : 0 < b := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 5 * π / 18) (by positivity) (by linarith)
    positivity
  have hc : 0 < c := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 7 * π / 18) (by positivity) (by linarith)
    positivity
  -- `1 − w_j` in polar form
  have hw0 : 1 - n44_w 0 = (b : ℂ) * cexp ((2 * π / 9 : ℝ) * I) := by
    rw [n44_w0, n44_one_sub_exp, show 13 * π / 9 / 2 = π - 5 * π / 18 by ring, Real.sin_pi_sub]
    congr 2; push_cast; ring
  have hw1 : 1 - n44_w 1 = (a : ℂ) * cexp ((-(4 * π / 9) : ℝ) * I) := by
    rw [n44_w1, n44_one_sub_exp, show π / 9 / 2 = π / 18 by ring]
    congr 2; push_cast; ring
  have hw2 : 1 - n44_w 2 = (c : ℂ) * cexp ((-(π / 9)) * I) := by
    rw [n44_w2, n44_one_sub_exp, show 7 * π / 9 / 2 = 7 * π / 18 by ring]
    congr 2; push_cast; ring
  set α := a ^ (1 / 3 : ℝ)
  set β := b ^ (1 / 3 : ℝ)
  set γ := c ^ (1 / 3 : ℝ)
  have hu0 : n44_u 0 = (β : ℂ) * cexp ((2 * π / 27 : ℝ) * I) := by
    rw [n44_u, hw0, n44_cbrt hb (by linarith) (by linarith)]; congr 3; ring_nf
  have hu1 : n44_u 1 = (α : ℂ) * cexp ((-(4 * π / 27) : ℝ) * I) := by
    rw [n44_u, hw1, n44_cbrt ha (by linarith) (by linarith)]; congr 3; ring_nf
  have hu2 : n44_u 2 = (γ : ℂ) * cexp ((-(π / 27) : ℝ) * I) := by
    rw [n44_u, hw2, show -((π : ℂ) / 9) = ((-(π / 9) : ℝ) : ℂ) by push_cast; ring,
      n44_cbrt hc (by linarith) (by linarith)]; congr 3; ring_nf
  -- the coefficients
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : (0 : ℝ) < √3 := by positivity
  have hom : om = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := om_eq
  have ha0 : (2 + om ^ 2) / 3 = ((1 / √3 : ℝ) : ℂ) * cexp ((-(π / 6) : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six, hom]
    apply Complex.ext <;> simp [sq] <;> field_simp <;> nlinarith
  have ha1 : (1 + 2 * om) / 3 = ((1 / √3 : ℝ) : ℂ) * cexp ((π / 2 : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hom]
    apply Complex.ext <;> simp <;> field_simp
    nlinarith
  rw [Fin.sum_univ_three]
  simp only [a6, n44_T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [ha0, ha1, hu0, hu1, hu2]
  set E := cexp ((-(7 * π / 18) : ℝ) * I)
  have e1 : cexp ((-(π / 6) : ℝ) * I) * cexp ((-(4 * π / 27) : ℝ) * I) *
      cexp ((-(π / 27) : ℝ) * I) ^ 2 = E := n44_e3 (by ring)
  have e2 : cexp ((π / 2 : ℝ) * I) * cexp ((-(π / 27) : ℝ) * I) *
      cexp ((2 * π / 27 : ℝ) * I) ^ 2 = -E := by
    rw [n44_e3 (w := -(7 * π / 18) + π) (by ring), show ((-(7 * π / 18) + π : ℝ) : ℂ) * I =
      ((-(7 * π / 18) : ℝ) : ℂ) * I + π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have e3 : cexp ((-(π / 6) : ℝ) * I) * cexp ((2 * π / 27 : ℝ) * I) *
      cexp ((-(4 * π / 27) : ℝ) * I) ^ 2 = E := n44_e3 (by ring)
  -- the real identity `αγ² + α²β − β²γ = 0`
  have hα3 : α ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have hβ3 : β ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hγ3 : γ ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hα0 : 0 < α := Real.rpow_pos_of_pos ha _
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hb _
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hc _
  have habc : a * b * c = 1 := by nlinarith
  have hp : α * β * γ = 1 := by
    have h1 : (α * β * γ) ^ 3 = 1 := by rw [mul_pow, mul_pow, hα3, hβ3, hγ3, habc]
    have h2 : 0 < α * β * γ := by positivity
    have : (α * β * γ - 1) * ((α * β * γ) ^ 2 + α * β * γ + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  have key : α * γ ^ 2 + α ^ 2 * β - β ^ 2 * γ = 0 := by
    have hm : (α * γ ^ 2 + α ^ 2 * β - β ^ 2 * γ) * (α * β ^ 2) = 0 := by
      linear_combination (α * β * γ + 1 - β ^ 3) * hp + hab + a * hβ3 + β ^ 3 * hα3 - hβ3
    rcases mul_eq_zero.1 hm with h | h
    · exact h
    · exfalso; have : 0 < α * β ^ 2 := by positivity
      linarith
  calc ((1 / √3 : ℝ) : ℂ) * cexp ((-(π / 6) : ℝ) * I) *
        ((α : ℂ) * cexp ((-(4 * π / 27) : ℝ) * I) * ((γ : ℂ) * cexp ((-(π / 27) : ℝ) * I)) ^ 2) +
      ((1 / √3 : ℝ) : ℂ) * cexp ((π / 2 : ℝ) * I) *
        ((γ : ℂ) * cexp ((-(π / 27) : ℝ) * I) * ((β : ℂ) * cexp ((2 * π / 27 : ℝ) * I)) ^ 2) +
      ((1 / √3 : ℝ) : ℂ) * cexp ((-(π / 6) : ℝ) * I) *
        ((β : ℂ) * cexp ((2 * π / 27 : ℝ) * I) * ((α : ℂ) * cexp ((-(4 * π / 27) : ℝ) * I)) ^ 2) =
      ((1 / √3 * α * γ ^ 2 : ℝ) : ℂ) * (cexp ((-(π / 6) : ℝ) * I) *
          cexp ((-(4 * π / 27) : ℝ) * I) * cexp ((-(π / 27) : ℝ) * I) ^ 2) +
        ((1 / √3 * γ * β ^ 2 : ℝ) : ℂ) * (cexp ((π / 2 : ℝ) * I) *
          cexp ((-(π / 27) : ℝ) * I) * cexp ((2 * π / 27 : ℝ) * I) ^ 2) +
        ((1 / √3 * β * α ^ 2 : ℝ) : ℂ) * (cexp ((-(π / 6) : ℝ) * I) *
          cexp ((2 * π / 27 : ℝ) * I) * cexp ((-(4 * π / 27) : ℝ) * I) ^ 2) := by
        push_cast; ring
    _ = ((1 / √3 * (α * γ ^ 2 + α ^ 2 * β - β ^ 2 * γ) : ℝ) : ℂ) * E := by
        rw [e1, e2, e3]; push_cast; ring
    _ = 0 := by rw [key]; simp

end MockTheta.N44
