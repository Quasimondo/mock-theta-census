module

public import MockTheta.N75PK
public import MockTheta.N75SCor
public import MockTheta.N75DC42
import Mathlib.Tactic

/-!
# v178 Corollary 43, the analytic part

(i) Theorem 182 for `α = 1` (`N75.n75_p_cor43`, first part); (ii) Theorem 182 for `α = 3`,
`b = −1, 1, 2` without hypotheses (Corollary 45 of v179, `N75.n75_s_cor45`, with Lemma P173 (b)
formalised); (iii) the analytic content of the explanation of the growing sign-twist functions:
Theorem 176 at `q = 1` for the 19 forms (`N75.n75_d_cor41_lim`) and Theorem 182 at the roots of
even order for the classes of (i) and (ii).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75

/-- **v178 Corollary 43, the analytic part.** (i) For `α = 1`, `|b| ≤ 1`, at every primitive root
`ζ` of even order `2M`: `f/E → C_f(ζ)`, `t·log|f| → π²/(15(2M)²)` where `C_f(ζ) ≠ 0`, and
`C_f(−1) ≠ 0` (`n75_p_cor43`; its second part is the case `α = 3` given `S < π²/15`). (ii) For
`α = 3` and `b = −1, 1, 2` the same holds without hypotheses (`n75_s_cor45`). (iii) At `q = 1`
the functions `(−, +; (−q)_m, (−q)_n)` with the 19 forms satisfy `f/ψ → 1/(1 + 2e^{−bv_c})` and
`t·log|f| → k_c(v_c)` (Theorem 176); with (i), (ii) this is the analytic content of (iii).

Scope: as in `n75_p_cor43`, `n75_s_cor45` (quoted by `type_of%`) and `n75_d_cor41_lim`. Not
formalised: the 15 classes and 144 functions, the 186 cells, the identification with Theorems
157, 160 and Corollary 35, and in (iii) the census classification ("neither", R type) and counts
(166, 28, 144, 172), which are numerical data of the census.
[formalises: v178 Corollary 43 (the analytic part)] -/
theorem n77_hh_cor43 :
    type_of% @n75_p_cor43 ∧ type_of% @n75_s_cor45 ∧
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℝ,
      ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
        Tendsto (fun t ↦ n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ)) (𝓝[>] 0)
          (𝓝 (1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)))) ∧
        Tendsto (fun t ↦ t * Real.log ‖n75_d_f176 a b c d e t‖) (𝓝[>] 0)
          (𝓝 (n75_d_k c vc))) :=
  ⟨@n75_p_cor43, @n75_s_cor45, fun a b c h d e ↦ (n75_d_cor41_lim a b c h d e).2⟩

end MockTheta.N77
