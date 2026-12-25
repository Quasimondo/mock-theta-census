module

public import MockTheta.N73DT63c
public import MockTheta.N73BT54
public import MockTheta.N26T75a
public import MockTheta.T5078d
import Mathlib.Tactic

/-!
# v75 Theorem 71: the bilateral sum below the axis

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}` and the candidates
`G₁ = ½𝔱V₋ + ½(W + E(Z)s^h)V₊` (`n73d_G1E E`), `Ψ[G₁] = 𝒩 + ℳ·G₁(−P)`:
(a) `Ψ[G₁] = (X + E(Z)σ^h)U₊ + Y·U₋`, and every solution of the continued law is a `G₁`;
(b) `Y = (−Q; Q)∞(½ + Λ)`;
(c) `Ψ[G₁(E)] − Ψ[G₁(Ě)] = (E − Ě)(Z)·σ^h·U₊` and `U₊ = (−Q; Q)∞·(R₀(Q), −Q·R₁(Q))`;
(d) `E = 0` is the only candidate whose `U₊`-component is a power series in `Q` without constant
term, and `W` is the solution of slowest growth.
-/

@[expose] public section

open Complex Set Metric Filter Topology QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N65

/-- Euler: `(−q; q)∞·(q; q²)∞ = 1`. -/
lemma n73d_euler {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 := by
  have h1 := qPochhammerInf_mul_neg_sq q hq
  have h2 := n18_e1_eq hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have h0 := n73d_poch_ne hq2 hq2
  rw [h2] at h1
  apply mul_right_cancel₀ h0
  linear_combination h1

/-- `U₊ = (−Q; Q)∞·(R₀, −Q·R₁)` with the Nahm sums `R_i = Σ_j (−1)ʲQ^{j²+ij}/(Q; Q)_j`. -/
lemma n73d_Up_eq {q : ℂ} (hq : ‖q‖ < 1) :
    T5.cUp q = qPochhammerInf (-q) q • (V76C.cnu q 0, -(q * V76C.cnu q 1)) := by
  obtain ⟨h0, h1⟩ := T5.t5d_P37 hq
  have he := n73d_euler hq
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [h0]; linear_combination (-(T5.cUp q).1) * he
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [h1]; linear_combination (-(T5.cUp q).2) * he

lemma n73d_negP_ne {x : ℂ} (hx : x.im < 0) : -n27_P x ≠ 0 :=
  neg_ne_zero.2 (Complex.exp_ne_zero _)

lemma n73d_negP_norm {x : ℂ} (hx : x.im < 0) : ‖-n27_P x‖ < 1 := by
  rw [n73d_negP hx]
  exact n73b_norm_cexp (n65a_im_cusp_pos (n73d_negx_im hx))

/-- **Theorem 71** (v75). Let `Im x < 0`.
(a) For `E` entire, `Ψ[G₁] = 𝒩 + ℳ·G₁(−P) = (X + E(Z)·σ^h(Q))·U₊(Q) + Y(Q)·U₋(Q)`; these are
all the candidates: every `½𝔱V₋ + ½W₁V₊` solving the continued law is a `G₁`.
(b) The `U₋`-component `Y = (−Q; Q)∞·(½ + Λ)` is common to all candidates.
(c) The difference of two candidates is `(E − Ě)(Z)·σ^h(Q)·U₊(Q)`, and
`U₊(Q) = (−Q; Q)∞·(R₀(Q), −Q·R₁(Q))`.
(d) `Ψ[G]` (`E = 0`) is the only candidate whose `U₊`-component is a power series in `Q` without
constant term, and `G` is the solution of slowest growth.

Scope: `G₁` is `n73d_G1E E`, `X + E(Z)σ^h` is `n73d_X1 E x`, `σ^h = ½κ₊s^h(−P)` (`n73d_sigh`,
explicit in `n73d_theorem63_c`); `Λ = Σ_{j≥1}(−1)ʲQ^{j²+j}/((Q; Q)_j(1 + Qʲ))` (`T5.cLam`);
`R_i = Σ_j (−1)ʲQ^{j²+ij}/(Q; Q)_j` (`V76C.cnu Q i`). The continued law is that of
`n73b_theorem53`; "power series without constant term" is as in `n73d_theorem63_c`; "slowest
growth" is Theorem 54 (c) (`n73b_theorem54`). The assignments of (d) (`f₁* ↦ 2Ψ₁`, …) are the
text's definition of the other side and are not a statement; the bilateral sum `0` for `E = Ě`
is the case `E = Ě` of (c). No hypotheses: Theorems 20, 37, 38 and Proposition Q enter through
the proved Theorems 53, 64, 67 (`n73b_theorem53`, `n27_theorem64`, `n27_theorem67`).
[formalises: v75 Theorem 71] -/
theorem n73d_theorem71 :
    -- (a)
    (∀ E : ℂ → ℂ, ∀ x : ℂ, x.im < 0 → n27_calN x + n27_calM x (n73d_G1E E (-n27_P x)) =
      n73d_X1 E x • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x)) ∧
    (∀ W₁ : ℂ → ℂ, DifferentiableOn ℂ W₁ (ball 0 1) →
      (∀ τ : ℂ, τ.im < 0 → n73b_G1 W₁ τ = n27_N τ + n27_M τ (n73b_G1 W₁ (-1 / τ))) →
      ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
        (1 / 2 * n20_frt t) • n20_Vm t + (1 / 2 * W₁ t) • n20_Vp t = n73d_G1E E t) ∧
    -- (b)
    (∀ x : ℂ, x.im < 0 → n26_t75_Y (n27_Q x) =
      qPochhammerInf (-n27_Q x) (n27_Q x) * (1 / 2 + T5.cLam (n27_Q x))) ∧
    -- (c)
    (∀ E E' : ℂ → ℂ, ∀ x : ℂ, x.im < 0 →
      (n27_calN x + n27_calM x (n73d_G1E E (-n27_P x))) -
          (n27_calN x + n27_calM x (n73d_G1E E' (-n27_P x))) =
        ((E (weberZR (-n27_P x)) - E' (weberZR (-n27_P x))) * n73d_sigh x) •
          T5.cUp (n27_Q x) ∧
      T5.cUp (n27_Q x) = qPochhammerInf (-n27_Q x) (n27_Q x) •
        (V76C.cnu (n27_Q x) 0, -(n27_Q x * V76C.cnu (n27_Q x) 1))) ∧
    -- (d)
    (∀ E : ℂ → ℂ, Differentiable ℂ E →
      ((∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧ F 0 = 0 ∧
        ∀ x : ℂ, x.im < 0 → ‖n27_Q x‖ < r → n73d_X1 E x = F (n27_Q x)) ↔ E = 0)) ∧
    (∀ W₁ : ℂ → ℂ, DifferentiableOn ℂ W₁ (ball 0 1) →
      (((∀ τ : ℂ, τ.im < 0 → n73b_G1 W₁ τ = n27_N τ + n27_M τ (n73b_G1 W₁ (-1 / τ))) ∧
        ∃ C κ : ℝ, κ < 5 * π ^ 2 / 12 ∧ ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 →
          ‖W₁ R‖ ≤ C * Real.exp (κ / Real.log (1 / ‖R‖))) ↔
      ∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → W₁ R = n18_W R)) := by
  refine ⟨fun E x hx ↦ n73d_G1E_identity E hx, fun W₁ hW hlaw ↦ ?_, fun x hx ↦ ?_,
    fun E E' x hx ↦ ⟨?_, n73d_Up_eq (n73d_Q_norm_lt hx)⟩,
    fun E hE ↦ (n73d_theorem63_c E hE).2.2.2.2.2, n73b_theorem54.2.2⟩
  · obtain ⟨E, hE, hWE⟩ := (n73b_theorem53 W₁ hW).1 hlaw
    refine ⟨E, hE, fun t ht0 ht ↦ ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := n73b_R_surj ht0 ht
    rw [n73d_G1E, hWE τ hτ]
  · rw [n26_t75_Y, n26_t75_lemmaP39 n73d_Q_ne (n73d_Q_norm_lt hx)]; ring
  · rw [n73d_G1E_identity E hx, n73d_G1E_identity E' hx, n73d_X1, n73d_X1]
    module

end MockTheta.N73
