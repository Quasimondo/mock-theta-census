module

public import MockTheta.N65EP95i
public import MockTheta.N55EP95
public import MockTheta.N60EP95
import Mathlib.Tactic

/-!
# v114 Lemma P95, all four parts

(i) and (iii) analytically (`MockTheta.N65EP95i`, `0 < |p| < 1`), (ii) and (iv) formally in
`K⸨X⸩` (`MockTheta.N55EP95`, `MockTheta.N60EP95`); the last value of (ii) also analytically
(`n65e_hasSum_ftT_neginv`).
-/

open Complex Filter Topology
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.N65

open MockTheta.Theorem31 QSeries.Identities MockTheta.V115 MockTheta.V113 MockTheta.N55
  MockTheta.N60

/-- **Lemma P95** of v114: (i) the convergence, holomorphy, simple poles at `−p^{2i+1}`,
recurrence and decay at `∞` of `ℱ̃`; (ii) its four special values; (iii) the theta quotient
`ℱ − ℱ̃ = (1 − p)·j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞)` and the uniqueness of `ℱ̃`; (iv) the
decomposition `G(ε) = α_εℋ(ε) + β_εℋ(ε/p) + G′(ε)` with the double sum `G′`.

Scope: (i) and (iii) are analytic, for `p ∈ ℂ`, `0 < |p| < 1`, with the deviations stated at
`n65e_lemmaP95_i` and `n65e_lemmaP95_iii` (uniqueness for singularities on a countable
`p²`-invariant set); (ii) and (iv) are formal, in `K⸨X⸩` with `p = X` (`K` a field of
characteristic `≠ 2`), as in `N55.n55e_lemmaP95_ii` and `N60.n60_lemmaP95_iv`; the value
`ℱ̃(−1/p)` of (ii) is also proved analytically (`n65e_hasSum_ftT_neginv`).
[formalises: v114 Lemma P95] -/
theorem n65e_lemmaP95 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {p : ℂ} (hp : ‖p‖ < 1)
    (hp0 : p ≠ 0) :
    -- (i)
    ((∀ y : ℂ, y ≠ 0 → (n65e_P p y = 0 ↔ ∃ i : ℕ, y = -p ^ (2 * i + 1))) ∧
      (∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → Summable (n65e_ftT p y)) ∧
      DifferentiableOn ℂ (n65e_Ft p) {y | y ≠ 0 ∧ n65e_P p y ≠ 0} ∧
      (∀ i : ℕ, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g (-p ^ (2 * i + 1)) ∧
        ∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → (y - -p ^ (2 * i + 1)) * n65e_Ft p y = g y) ∧
      (∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 → y ≠ -1 / p →
        n65e_Ft p y = (1 - p) + p * (1 + y * p) * n65e_Ft p (p ^ 2 * y)) ∧
      Tendsto (n65e_Ft p) (Bornology.cobounded ℂ) (𝓝 0)) ∧
    -- (ii)
    (ve_Ftil (K := K) 1 = -(1 - pp) * n55e_nu ∧
      ve_Ftil (K := K) (pp⁻¹) = -(1 - pp) * (n55e_phi - 1) ∧
      ve_Ftil (K := K) pp = -(1 - pp) * (n55e_phi / (2 * pp)) ∧
      ve_Ftil (K := K) (-pp⁻¹) = -(1 - pp) * (((pp : K⸨X⸩); pp ^ 2)_∞ - 1) ∧
      n65e_Ft p (-1 / p) = -(1 - p) * (qPochhammerInf p (p ^ 2) - 1)) ∧
    -- (iii)
    ((∀ y : ℂ, y ≠ 0 → n65e_P p y ≠ 0 →
      n65e_F p y - n65e_Ft p y =
        (1 - p) * n65e_j (-y * p ^ 2) (p ^ 2) / (qPochhammerInf p (p ^ 2) * n65e_P p y)) ∧
      ∀ (g : ℂ → ℂ) (Z : Set ℂ), Z.Countable → IsClosed (insert 0 Z) →
        (∀ y, p ^ 2 * y ∈ Z ↔ y ∈ Z) → DifferentiableOn ℂ g (insert 0 Z)ᶜ →
        (∀ y, y ∉ insert 0 Z → g y = (1 - p) + p * (1 + y * p) * g (p ^ 2 * y)) →
        ∀ R : ℝ, 0 < R →
        (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y, y ∉ insert 0 Z → ‖y‖ = R / ‖p‖ ^ (2 * n) →
          ‖g y‖ ≤ ε) →
        ∀ y, y ∉ insert 0 Z → n65e_P p y ≠ 0 → g y = n65e_Ft p y) ∧
    -- (iv)
    (∀ ε : K⸨X⸩, (ε = 1 ∨ ε = -1) →
      ve_G ε = ve_α ε * (ve_F ε - ve_Ftil ε) + ve_β ε * (ve_F (ε / pp) - ve_Ftil (ε / pp)) +
        ve_G' ε ∧
      ve_G' ε = -(1 - pp) * ∑' s : ℕ, ∑' k : ℕ, ε ^ (k + 1) *
        (pp : K⸨X⸩) ^ (s * (s + 1) / 2 + s * (k + 1) + (k + 1) * k) /
          (((pp : K⸨X⸩) ^ 2; pp ^ 2)_s * (-ε * pp ^ (s + 1); (pp : K⸨X⸩) ^ 2)_(k + 1))) := by
  refine ⟨n65e_lemmaP95_i hp hp0, ?_, n65e_lemmaP95_iii hp hp0, fun ε hε ↦ n60_lemmaP95_iv hε⟩
  obtain ⟨a, b, c, d⟩ := n55e_lemmaP95_ii (K := K) h2
  refine ⟨a, b, c, d, ?_⟩
  rw [n65e_Ft, (n65e_hasSum_ftT_neginv hp hp0).tsum_eq]

end MockTheta.N65
