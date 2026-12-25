module

public import MockTheta.N73GLemma4
import Mathlib.Tactic

/-!
# v15 Lemma 4′ whole: the expansion in the window and the conclusion

v15 §2 says that Lemma 4′ (the expansion in the window, with the complex variable `w = its`) and
the conclusion are those of v14 §2.5–2.6. The expansion is `MockTheta.N73.n73g_lemma4`; the
conclusion, the asymptotic expansion `P·J = Σ_{k<K} aₖtᵏ + O(|t|ᴷ)` of `ψ₁*` and `ψ₀*` on the
sector with the coefficients `aₖ` of the formal series of v13, is v15 Theorem 2, formalised as
`MockTheta.N67.n67_a_thm2_whole`. Here the two are combined.
-/

@[expose] public section

open Complex Finset

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62 MockTheta.N67

/-- **v15 Lemma 4′ (expansion in the window) and the conclusion.** (1) For `N ≥ 0`, `λ, μ ∈ ℂ`,
`ε > 0` there are `C`, `t₀ > 0` with
`e^{t/8 + μt}·H(s)·e^{λw} = h₀(s)·[Σ_{m≤N} tᵐP_m(s) + E]`, `|E| ≤ C|t|^{N+1}(1 + |s|)^{2N+2}`,
for `x` in the sector of Theorem 2, `|t| ≤ t₀`, `|t|·|s|² ≤ 1`, `w = its` (`n73g_lemma4`).
(2) The conclusion: for every `K` there is `C` with `|P·J − Σ_{k<K} aₖtᵏ| ≤ C|t|ᴷ` on the sector,
for `ψ₁*` and for `ψ₀*` (with `a⁰ₖ`), the `aₖ` the coefficients of the formal series of v13.

Scope: (1) as in `n73g_lemma4` (`s` any complex number with `|t||s|² ≤ 1`, the sector
`n73g_Sec ε`); (2) is v15 Theorem 2 as in `N67.n67_a_thm2_whole` (sector `n67_a_S`, `t₀ = 0.01`,
the wedge around `arg t = −90°` included), proved there by the route of v17 Theorem 4, not by the
moment argument of v14 §2.6 (the moments of `h₀` over the ray are not formalised separately).
[formalises: v15 Lemma 4′] -/
theorem n73g_lemma4_whole :
    (∀ (N : ℕ) (lam mu : ℂ) {ε : ℝ}, 0 < ε →
      ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ x ∈ n73g_Sec ε, ‖n62_s_t x‖ ≤ t₀ → ∀ s : ℂ,
        ‖n62_s_t x‖ * ‖s‖ ^ 2 ≤ 1 → ∃ E : ℂ,
          ‖E‖ ≤ C * ‖n62_s_t x‖ ^ (N + 1) * (1 + ‖s‖) ^ (2 * (N + 1)) ∧
          cexp (n62_s_t x / 8 + mu * n62_s_t x) * n67_a_H x s *
              cexp (lam * (I * n62_s_t x * s)) =
            n73g_h0 s * (∑ m ∈ range (N + 1), (n73g_P N lam mu m).eval s * n62_s_t x ^ m + E)) ∧
    ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n67_a_S,
      ‖n33_P x * n29_FJ (Real.pi / 18) x (1 / (2 * z9_b x)) -
          ∑ k ∈ range K, n67_c_phi k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
      ‖n33_P x * QSeries.Modular.qOf (x / 2) *
            n29_FJ (Real.pi / 18) x (z9_b x + 1 / (2 * z9_b x)) -
          ∑ k ∈ range K, n67_c_phi0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K :=
  ⟨fun N lam mu _ hε ↦ n73g_lemma4 N lam mu hε, n67_a_thm2_whole⟩

end MockTheta.N73
