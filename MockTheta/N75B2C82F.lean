module

public import MockTheta.N75B2C82
public import MockTheta.N71FFinal
import Mathlib.Tactic

/-!
# v218 Corollary 82 with Theorem 231 discharged by `N71.n71_f_theorem231`

Theorem 231 of v218 is proved in Lean (`MockTheta.N71.n71_f_theorem231`) given Lemma P271 (a), (b)
of v218 and Lemma P250 (c) of v212 (`n71_f_H271a`, `n71_f_H271`, `n71_f_H250`). Its statement
(with an explicit constant for `n ≥ 1`) gives the hypothesis `n75_b2_T231` of `N75B2C82`.
-/

@[expose] public section

open Real Filter

noncomputable section

namespace MockTheta.N75

open MockTheta.N44 MockTheta.N71

/-- Theorem 231 of v218 in the form `n75_b2_T231`, from `N71.n71_f_theorem231`. -/
lemma n75_b2_T231_holds (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250) :
    n75_b2_T231 := by
  obtain ⟨K, hK⟩ := n71_f_theorem231 h271 h271a h250
  exact ⟨K, 1, hK⟩

/-- **Corollary 82 (a)** of v218: `c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{w})` and
`limsup |c(n) − C_{J(n)}(n)|·√n·e^{−w} = (a₊ + a₋)/√2`, `w = √(Vn)/2`.

Scope: `n75_b2_C82a` with Theorem 231 supplied by `N71.n71_f_theorem231`, whose hypotheses
(Lemmas P271 and P250) remain.
[formalises: v218 Corollary 82 (a, given Lemmas P271 and P250)] -/
theorem n75_b2_C82a_P (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - n71_f_C n| ≤ K * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n))) ∧
    limsup (fun n : ℕ ↦ |N55.n55_c n - n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n))
      atTop = (n44_ap + n44_am) / √2 :=
  n75_b2_C82a (n75_b2_T231_holds h271 h271a h250)

/-- **Corollary 82** of v218, both parts: (a) as in `n75_b2_C82a_P`; (b) under (L1),
`−2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.

Scope: `n75_b2_C82` with Theorem 231 supplied by `N71.n71_f_theorem231` (hypotheses Lemmas P271
and P250); `V₁`, `p` arbitrary real sequences with Ramanujan's identity (L1) (literature).
[formalises: v218 Corollary 82 (given Lemmas P271 and P250)] -/
theorem n75_b2_C82_P (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) :
    ((∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - n71_f_C n| ≤ K * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n))) ∧
    limsup (fun n : ℕ ↦ |N55.n55_c n - n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n))
      atTop = (n44_ap + n44_am) / √2) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - (n71_f_C n + n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n44_wn n)) :=
  n75_b2_C82 V1 p hL1 (n75_b2_T231_holds h271 h271a h250)

end MockTheta.N75
