module

public import MockTheta.N77R11T322g
public import MockTheta.N77R11P3
import Mathlib.Tactic

/-!
# v281 Theorem 322 given Lemma P391 (1) and (2)

Lemma P391 (3) is proved (`n77_r11_P391_three`), so the hypothesis `n77_r10_P391 h k` of the
R10 theorems reduces to parts (1) and (2) at odd cusps.
-/

open Complex Finset QSeries.Modular MockTheta.N74

@[expose] public section

namespace MockTheta.N77

/-- `n77_r10_P391 h k` from its parts (1) and (2), for odd `k` and `gcd(h, k) = 1`. -/
theorem n77_r11_P391_of_12 {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1)
    (h1 : ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖n74_d_a (cuspQ h k t) n - n77_r10_A0 h k * n77_r10_B h k n * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ * ‖cexp (n77_r10_X k t)‖)
    (h2 : ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n : ℕ,
      ‖n74_d_a (cuspQ h k t) n‖ ≤ C * ‖cexp (n77_r10_X k t)‖) :
    n77_r10_P391 h k :=
  ⟨h1, h2, n77_r11_P391_three hk hc⟩

/-- **v281 Theorem 322 given Lemma P391 (1), (2).** `n77_r11_T322` (Theorem 322 given the
hypothesis `n77_r10_P391 h k`, with `C_{h,k,ε} ≠ 0` for all odd `k ≤ 45`), together with
`n77_r11_P391_of_12`: at odd `k`, `gcd(h, k) = 1`, that hypothesis follows from parts (1) and (2)
of Lemma P391, part (3) being `n77_r11_P391_three`.

Scope: part (1) of Lemma P391 is used with an absolute error (see `n77_r10_P391`).
[formalises: v281 Theorem 322 (given Lemma P391 parts 1 and 2)] -/
theorem n77_r11_T322_12 :
    type_of% @n77_r11_T322 ∧ type_of% @n77_r11_P391_of_12 :=
  ⟨@n77_r11_T322, @n77_r11_P391_of_12⟩

end MockTheta.N77
