module

public import MockTheta.N48T229
public import MockTheta.N44C79
import Mathlib.Tactic

/-!
# v216 Corollary 79, whole: `d⁺₀ = 0`

The constants of Lemma P263 (a) for `c = −iω^k` are
`𝔠(ω, −iω^k) = (2/√3)^{1/2}e^{−iπ/12}e^{iu₀/2}·exp(Σ_r (r/3 − ½)·log(1 − w₀ω^r))`
(`N48.n48_cK_eq`), `u₀ = −π/18`, `w₀ = −iω^k·e^{iu₀} = w_k = e^{−5πi/9}ω^k`, and `w_kω^r = w_{k+r}`.
So `𝔠(ω, −iω^k) = K₀·Π_j (1 − w_j)^{−1/2}·T_k` with `T_k = u_{k+1}u_{k+2}²`,
`u_j = (1 − w_j)^{1/3}`, and `d⁺₀ = ½(1 − i)Σ_k a′_k𝔠(ω, −iω^k)` is a multiple of
`Σ_k a′_kT_k = 0` (`N44.n44_C79`). With Theorem 229 (`N48.n48_T229`, `J = 2`) this gives the
expansion `𝒪(ζe^{−τ}) = τ·e^{iV/(18τ)}(d⁺₁ + O(|τ|)) + O(t^{−C}e^{V/(72t)})` for `0 ≤ σ ≤ λ`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N69

open MockTheta.V215 MockTheta.V216 MockTheta.V210 MockTheta.N44 MockTheta.N48

/-- `L_j = log(1 − w_j)`. -/
def n69_d_L (j : ℕ) : ℂ := Complex.log (1 - n44_w j)

lemma n69_d_w_add_three (j : ℕ) : n44_w (j + 3) = n44_w j := by
  simp only [n44_w, pow_add, om_cube, mul_one]

lemma n69_d_point (k r : ℕ) :
    -I * om ^ k * cexp (I * ((n48_cu0 3 : ℝ) : ℂ)) * om ^ r = n44_w (k + r) := by
  have h : cexp (-((5 * π / 9 : ℝ) : ℂ) * I) = -I * cexp (I * ((n48_cu0 3 : ℝ) : ℂ)) := by
    rw [show -((5 * π / 9 : ℝ) : ℂ) * I = -(π / 2 * I) + I * ((n48_cu0 3 : ℝ) : ℂ) by
      simp only [n48_cu0]; push_cast; ring, Complex.exp_add, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [n44_w, h, pow_add]; ring

lemma n69_d_one_sub_w_ne (j : ℕ) (hj : j < 3) : 1 - n44_w j ≠ 0 := by
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, 0 < θ → θ < 2 * π → 1 - cexp (θ * I) ≠ 0 := by
    intro θ h0 h1
    rw [n44_one_sub_exp]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    have := Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith) (by linarith)
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.sin (θ / 2)).ne'
  interval_cases j
  · rw [n44_w0]; exact key _ (by positivity) (by linarith)
  · rw [n44_w1]; exact key _ (by positivity) (by linarith)
  · rw [n44_w2]; exact key _ (by positivity) (by linarith)

lemma n69_d_u (j : ℕ) (hj : j < 3) : n44_u j = cexp (n69_d_L j / 3) := by
  rw [n44_u, Complex.cpow_def_of_ne_zero (n69_d_one_sub_w_ne j hj), n69_d_L]; ring_nf

/-- `q₀(w_k) = −½(L_k + L_{k+1} + L_{k+2}) + L_{k+1}/3 + 2L_{k+2}/3`. -/
lemma n69_d_qc (k : ℕ) :
    n48_qc 3 om (-I * om ^ k * cexp (I * ((n48_cu0 3 : ℝ) : ℂ))) 0 =
      -(n69_d_L k + n69_d_L (k + 1) + n69_d_L (k + 2)) / 2 + n69_d_L (k + 1) / 3 +
        2 * n69_d_L (k + 2) / 3 := by
  simp only [n48_qc, n48_Lc, sum_range_succ, sum_range_zero, n69_d_point, n69_d_L, n48_gam]
  simp
  ring

/-- `𝔠(ω, −iω^k) = K₀·e^{−(L₀ + L₁ + L₂)/2}·T_k`. -/
lemma n69_d_ccp (k : Fin 3) :
    n48_ccp263 k = ((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) *
      cexp (I * ((n48_cu0 3 : ℝ) : ℂ) / 2) *
      cexp (-(n69_d_L 0 + n69_d_L 1 + n69_d_L 2) / 2) * n44_T k := by
  rw [n48_ccp263, n48_cK_eq, n69_d_qc]
  have L3 : n69_d_L 3 = n69_d_L 0 := by rw [n69_d_L, n69_d_w_add_three 0, n69_d_L]
  have L4 : n69_d_L 4 = n69_d_L 1 := by rw [n69_d_L, n69_d_w_add_three 1, n69_d_L]
  rw [mul_assoc _ (cexp _) (n44_T k)]
  congr 1
  fin_cases k <;>
    simp only [n44_T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    simp only [n69_d_u 0 (by norm_num), n69_d_u 1 (by norm_num), n69_d_u 2 (by norm_num), sq,
      ← Complex.exp_add] <;>
    norm_num [L3, L4] <;> congr 1 <;> ring

/-- `d⁺₀ = 0`. -/
theorem n69_d_dp0 : n44_d6p n48_ccp263 n48_bp263 0 = 0 := by
  have h : ∀ k : Fin 3, a6 k * n48_ccp263 k * n48_bp263 k 0 =
      (((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) * cexp (I * ((n48_cu0 3 : ℝ) : ℂ) / 2) *
        cexp (-(n69_d_L 0 + n69_d_L 1 + n69_d_L 2) / 2)) * (a6 k * n44_T k) := fun k ↦ by
    rw [n69_d_ccp, n48_bp263, n48_cb_zero]; ring
  rw [n44_d6p, sum_congr rfl fun k _ ↦ h k, ← mul_sum, n44_C79, mul_zero, mul_zero]

/-- **v216 Corollary 79 (the vanishing constant).** `d⁺₀ = 0`. So for `0 ≤ σ ≤ λ`:
`𝒪(ζ·e^{−τ}) = τ·e^{iV/(18τ)}·(d⁺₁ + O(|τ|)) + O(t^{−C}e^{V/(72t)})`, `ζ = e^{iπ/3}`,
`τ = t(1 + iσ)`: there are `t₀`, `C` such that for `0 < t ≤ t₀`, `0 ≤ σ ≤ λ` one has
`𝒪(ζe^{−τ}) = τ·e^{iV/(18τ)}(d⁺₁ + ε) + 𝔈` with `|ε| ≤ C|τ|`, `|𝔈| ≤ C·t^{−C}·e^{V/(72t)}`.

Scope: `d⁺_j` are `n44_d6p` of the constants `𝔠(ω, −iω^k)` (`N48.n48_ccp263`, the explicit
`N48.n48_cK`) and the Laplace coefficients (`N48.n48_bp263`) of Lemma P263 (a), as in
`N48.n48_T229` (the recipe `(R₃)` is not formalised, only `c⁽³⁾_0 = 1` is used); `λ = √15`,
`V = Cl₂(π/3)` (`V210.Vcl`), `𝒪` is `V215.oeF`; the cancellation is `N44.n44_C79`.
[formalises: v216 Corollary 79] -/
theorem n69_d_C79 : n44_d6p n48_ccp263 n48_bp263 0 = 0 ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
      ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        n44_tau t σ * cexp (I * Vcl / (18 * n44_tau t σ)) *
          (n44_d6p n48_ccp263 n48_bp263 1 + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)) := by
  refine ⟨n69_d_dp0, ?_⟩
  obtain ⟨t₀, C, ht₀, h⟩ := n48_T229.1 2 (by norm_num)
  refine ⟨t₀, C, ht₀, fun t σ ht htt h0 h1 ↦ ?_⟩
  obtain ⟨ε, E, he, hε, hE⟩ := (h t σ ht htt).1 h0 h1
  have hτ : n44_tau t σ ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; rw [n44_tau_re] at this; simp at this; linarith
  have hn : 0 < ‖n44_tau t σ‖ := norm_pos_iff.2 hτ
  refine ⟨ε / n44_tau t σ, E, ?_, ?_, hE⟩
  · rw [he]
    simp only [sum_range_succ, sum_range_zero, n69_d_dp0]
    field_simp
    ring
  · rw [norm_div, div_le_iff₀ hn]
    calc ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ 2 := hε
      _ = C * ‖n44_tau t σ‖ * ‖n44_tau t σ‖ := by ring

end MockTheta.N69
