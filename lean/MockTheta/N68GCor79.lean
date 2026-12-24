module

public import MockTheta.N48T229
public import MockTheta.N44C79
import Mathlib.Tactic

/-!
# v216 Corollary 79: `d⁺₀ = 0`, and the leading term of `𝒪(ζe^{−τ})` at `ζ = e^{iπ/3}`

The constants `𝔠⁺_k = 𝔠(ω, −iω^k)` of Lemma P263 (a) (`N48.n48_ccp263`) are
`(2/√3)^{1/2}e^{−iπ/12}e^{iu₀/2}·exp(q₀(w₀))`, `u₀ = −π/18`, `w₀ = −iω^k·e^{iu₀} = w_k`
(`w_j = e^{−5πi/9}ω^j`, `N44.n44_w`), `q₀(w) = Σ_{r<3} (r/3 − ½)·log(1 − wω^r)`. With
`L_j = log(1 − w_j)` (indices modulo 3), `q₀(w_k) = −½(L₀ + L₁ + L₂) + ⅓L_{k+1} + ⅔L_{k+2}`, so
`𝔠⁺_k = K·T_k` with `T_k = u_{k+1}u_{k+2}²`, `u_j = (1 − w_j)^{1/3}` (`N44.n44_T`) and one
constant `K`. Hence `d⁺₀ = ½(1 − i)Σ_k a′_k𝔠⁺_k = ½(1 − i)·K·Σ_k a′_kT_k = 0` by the cancellation
`N44.n44_C79`; Theorem 229 (`N48.n48_T229`) with `J = 2` gives the leading term `τ·d⁺₁`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N68

open MockTheta.V215 MockTheta.V216 MockTheta.V210 MockTheta.N44 MockTheta.N48

/-- `L_j = log(1 − w_j)`. -/
def n68_g_L (j : ℕ) : ℂ := Complex.log (1 - n44_w j)

lemma n68_g_w_add_three (j : ℕ) : n44_w (j + 3) = n44_w j := by
  simp only [n44_w, pow_add, n44_om_cube, mul_one]

lemma n68_g_L_add_three (j : ℕ) : n68_g_L (j + 3) = n68_g_L j := by
  simp only [n68_g_L, n68_g_w_add_three]

lemma n68_g_exp_ne_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) : cexp (θ * I) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hθ : θ = 2 * π * n := by
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hp := Real.pi_pos
  have a : (0 : ℝ) < n := by
    by_contra hc; push Not at hc; nlinarith
  have b : (n : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < (1 : ℤ) := by exact_mod_cast b
  omega

lemma n68_g_one_sub_ne (j : ℕ) (hj : j < 3) : 1 - n44_w j ≠ 0 := by
  have hp := Real.pi_pos
  rw [sub_ne_zero]
  intro h
  interval_cases j
  · rw [n44_w0] at h; exact n68_g_exp_ne_one (by positivity) (by linarith) h.symm
  · rw [n44_w1] at h; exact n68_g_exp_ne_one (by positivity) (by linarith) h.symm
  · rw [n44_w2] at h; exact n68_g_exp_ne_one (by positivity) (by linarith) h.symm

lemma n68_g_u_eq (j : ℕ) (hj : j < 3) : n44_u j = cexp (n68_g_L j / 3) := by
  rw [n44_u, Complex.cpow_def_of_ne_zero (n68_g_one_sub_ne j hj), n68_g_L]
  congr 1; ring

/-- `−iω^k·e^{iu₀} = w_k`, `u₀ = −π/18`. -/
lemma n68_g_w0_eq (k : ℕ) : -I * om ^ k * cexp (I * (n48_cu0 3 : ℂ)) = n44_w k := by
  have hI : -I = cexp ((-(π / 2) : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [n44_w, hI, mul_comm (cexp _) (om ^ k), mul_assoc, ← Complex.exp_add, n48_cu0]
  rw [mul_comm (om ^ k)]
  congr 2
  push_cast; ring

lemma n68_g_gam (r : ℕ) : n48_gam 3 r 0 = 1 / 2 - (r : ℂ) / 3 := by
  simp [n48_gam]; ring

/-- `q₀(w_k) = −½L_k − ⅙L_{k+1} + ⅙L_{k+2}`. -/
lemma n68_g_qc (k : ℕ) : n48_qc 3 om (n44_w k) 0 =
    -(1 / 2) * n68_g_L k - 1 / 6 * n68_g_L (k + 1) + 1 / 6 * n68_g_L (k + 2) := by
  have e : ∀ r : ℕ, n44_w k * om ^ r = n44_w (k + r) := fun r ↦ by
    simp only [n44_w, pow_add]; ring
  simp only [n48_qc, Finset.sum_range_succ, Finset.sum_range_zero, n68_g_gam, n48_Lc, e,
    n68_g_L]
  push_cast; ring_nf

/-- The common factor `K` of the three constants `𝔠⁺_k`. -/
def n68_g_K : ℂ := ((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) *
  cexp (I * (n48_cu0 3 : ℂ) / 2) * cexp (-(n68_g_L 0 + n68_g_L 1 + n68_g_L 2) / 2)

lemma n68_g_exp3 (x y z : ℂ) : cexp x * (cexp y * cexp z ^ 2) = cexp (x + y + 2 * z) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf

/-- `exp(q₀(w_k)) = exp(−½(L₀ + L₁ + L₂))·T_k`. -/
lemma n68_g_expq (k : Fin 3) : cexp (-(1 / 2) * n68_g_L k - 1 / 6 * n68_g_L (k + 1) +
    1 / 6 * n68_g_L (k + 2)) = cexp (-(n68_g_L 0 + n68_g_L 1 + n68_g_L 2) / 2) * n44_T k := by
  have u0 := n68_g_u_eq 0 (by norm_num)
  have u1 := n68_g_u_eq 1 (by norm_num)
  have u2 := n68_g_u_eq 2 (by norm_num)
  have l3 : n68_g_L 3 = n68_g_L 0 := n68_g_L_add_three 0
  have l4 : n68_g_L 4 = n68_g_L 1 := n68_g_L_add_three 1
  fin_cases k
  · change cexp (-(1 / 2) * n68_g_L 0 - 1 / 6 * n68_g_L (0 + 1) + 1 / 6 * n68_g_L (0 + 2)) =
      _ * (n44_u 1 * n44_u 2 ^ 2)
    rw [u1, u2, n68_g_exp3]; congr 1; norm_num; ring
  · change cexp (-(1 / 2) * n68_g_L 1 - 1 / 6 * n68_g_L (1 + 1) + 1 / 6 * n68_g_L (1 + 2)) =
      _ * (n44_u 2 * n44_u 0 ^ 2)
    rw [u2, u0, n68_g_exp3]; congr 1; norm_num [l3]; ring
  · change cexp (-(1 / 2) * n68_g_L 2 - 1 / 6 * n68_g_L (2 + 1) + 1 / 6 * n68_g_L (2 + 2)) =
      _ * (n44_u 0 * n44_u 1 ^ 2)
    rw [u0, u1, n68_g_exp3]; congr 1; norm_num [l3, l4]; ring

/-- `𝔠⁺_k = K·T_k`. -/
theorem n68_g_ccp_eq (k : Fin 3) : n48_ccp263 k = n68_g_K * n44_T k := by
  rw [n48_ccp263, n48_cK_eq, mul_assoc (-I) (om ^ (k : ℕ)), ← mul_assoc,
    n68_g_w0_eq, n68_g_qc, n68_g_expq, n68_g_K]
  ring

/-- `d⁺₀ = 0`. -/
theorem n68_g_d0 : n44_d6p n48_ccp263 n48_bp263 0 = 0 := by
  have h : ∀ k : Fin 3, a6 k * n48_ccp263 k * n48_bp263 k 0 = n68_g_K * (a6 k * n44_T k) := by
    intro k
    rw [n48_bp263, n48_cb_zero, n68_g_ccp_eq]; ring
  rw [n44_d6p, Finset.sum_congr rfl fun k _ ↦ h k, ← Finset.mul_sum, n44_C79]
  simp

/-- **Corollary 79** of v216: `d⁺₀ = 0`; so there are `t₀`, `C` such that for `0 < t ≤ t₀` and
`0 ≤ σ ≤ λ`, `τ = t(1 + iσ)`: `𝒪(ζe^{−τ}) = τ·e^{iV/(18τ)}·(d⁺₁ + ε) + 𝔈` with `|ε| ≤ C|τ|`
and `|𝔈| ≤ C·t^{−C}·e^{V/(72t)}`, `ζ = e^{iπ/3}`.

Scope: `d^+_j` are `n44_d6p` of the constants `n48_ccp263` and the Laplace coefficients
`n48_bp263` of Lemma P263 (a), as in Theorem 229 (`n48_T229`); `λ = √15`, `V = Cl₂(π/3)`,
`𝒪 = V215.oeF`; the values of `d⁺₁`, `d⁻₀` stated after the corollary are not part of it.
[formalises: v216 Corollary 79] -/
theorem n68_g_C79 : n44_d6p n48_ccp263 n48_bp263 0 = 0 ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
      ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        n44_tau t σ * cexp (I * Vcl / (18 * n44_tau t σ)) *
          (n44_d6p n48_ccp263 n48_bp263 1 + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)) := by
  refine ⟨n68_g_d0, ?_⟩
  obtain ⟨t₀, C, ht₀, h⟩ := n48_T229.1 2 (by norm_num)
  refine ⟨t₀, C, ht₀, fun t σ ht htt h0 h1 ↦ ?_⟩
  obtain ⟨ε, E, he, hε, hE⟩ := (h t σ ht htt).1 h0 h1
  set τ := n44_tau t σ
  have hτ : τ ≠ 0 := by
    intro h0'; have := congrArg Complex.re h0'; simp [τ, n44_tau_re] at this; linarith
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  refine ⟨ε / τ, E, ?_, ?_, hE⟩
  · rw [he, Finset.sum_range_succ, Finset.sum_range_one, n68_g_d0]
    field_simp
    ring
  · rw [norm_div, div_le_iff₀ hτn]
    calc ‖ε‖ ≤ C * ‖τ‖ ^ 2 := hε
      _ = C * ‖τ‖ * ‖τ‖ := by ring

end MockTheta.N68
