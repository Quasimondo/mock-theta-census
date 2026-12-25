module

public import MockTheta.N75B2C82
public import MockTheta.N71ZT231
import Mathlib.Tactic

/-!
# v218 Corollary 82 without hypotheses on Theorem 231

Theorem 231 of v218 is proved in Lean without hypotheses (`MockTheta.N71.n71_z_T231`); it gives the
hypothesis `n75_b2_T231` of `N75B2C82`, so Corollary 82 holds as in the text.
-/

@[expose] public section

open Real Filter

noncomputable section

namespace MockTheta.N75

open MockTheta.N44 MockTheta.N71

/-- Theorem 231 of v218 in the form `n75_b2_T231`, from `N71.n71_z_T231`. -/
lemma n75_b2_T231_proved : n75_b2_T231 := by
  obtain ⟨K, hK⟩ := n71_z_T231
  exact ⟨K, 1, hK⟩

/-- **Corollary 82 (a)** of v218: `c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{(√V/2)√n})` with
`J(n) = ⌊√n/2⌋`, and `limsup |c(n) − C_{J(n)}(n)|·√n·e^{−(√V/2)√n} = (a₊ + a₋)/√2`.

Scope: `c(n) = N55.n55_c`, `C_{J(n)} = N71.n71_f_C`, `a_± = N44.n44_ap`, `N44.n44_am`; the limsup
is `Filter.limsup` (the sequence is bounded by the first clause); no hypotheses.
[formalises: v218 Corollary 82 (a)] -/
theorem n75_b2_C82a_Z :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - n71_f_C n| ≤ K * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n))) ∧
    limsup (fun n : ℕ ↦ |N55.n55_c n - n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n))
      atTop = (n44_ap + n44_am) / √2 :=
  n75_b2_C82a n75_b2_T231_proved

/-- **Corollary 82** of v218: (a) as in `n75_b2_C82a_Z`, and (b) under Ramanujan's identity (L1)
`−2p(n) = c(n) − (−1)ⁿV₁(n)`: `−2p(n) = C_J(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{(√V/2)√n})`.

Scope: `V₁`, `p` are arbitrary real sequences and (L1) is a hypothesis, as in the text ("(b) also
given the identity (L1)"); Theorem 231 is `N71.n71_z_T231`, without hypotheses.
[formalises: v218 Corollary 82] -/
theorem n75_b2_C82_Z (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) :
    ((∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n| ≤ K * ((√(n : ℝ))⁻¹ * Real.exp (n44_wn n))) ∧
    limsup (fun n : ℕ ↦ |N55.n55_c n - N71.n71_f_C n| * √(n : ℝ) * Real.exp (-n44_wn n))
      atTop = (n44_ap + n44_am) / √2) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - (N71.n71_f_C n + n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (n44_wn n)) :=
  n75_b2_C82 V1 p hL1 n75_b2_T231_proved

end MockTheta.N75
