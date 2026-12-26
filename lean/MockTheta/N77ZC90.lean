module

public import MockTheta.N77SC90
public import MockTheta.N77ZFMRS
import Mathlib.Tactic

/-!
# v224 Corollary 90 without the hypothesis of Folsom, Males, Rolen and Storzer

The bound `V₁(n) = O(e^{(√V/2)√n})` is `n77_zz_FMRS` (from Theorems 231 and 233 and (L1)), so
`n77_ss_C90` holds with the identity `V₃(n) = (−1)ⁿV₁(n) + 2p(n)` as the only hypothesis
(`n77_zz_C90`); it supersedes `n77_ss_C90`.
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N75

/-- **Corollary 90** of v224: with `κ = 17√(3V)/432`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) +
O(1/n)]`, and the same for `−2p(n) = 2V₄(n)` and for `−V₃(n)`; the bracket is
`(1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) + O(1/n)`.

Scope: as `n77_ss_C90` (`p`, `V₁`, `V₄` the coefficients of `P`, `v₁`, `v₄`), now with the bound
`V₁(n) = O(e^{(√V/2)√n})` proved (`n77_zz_FMRS`); `V₃` enters only through the identity
`V₃(n) = (−1)ⁿV₁(n) + 2p(n)` (`T = v₁(−q) + 2P`, identity (10) of KKSW, (19.7.1) of the lost
notebook), a hypothesis; this supersedes `n77_ss_C90`.
[formalises: v224 Corollary 90 (given the identity for V₃)] -/
theorem n77_zz_C90 (V1 p V3 V4 : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hV4 : n75_b3_coeff V4 n77_ss_v4)
    (hT : ∀ n, V3 n = (-1) ^ n * V1 n + 2 * p n) :
    n75_b2_C90form N55.n55_c ∧ n75_b2_C90form (fun n ↦ -2 * p n) ∧
    n75_b2_C90form (fun n ↦ 2 * V4 n) ∧ n75_b2_C90form (fun n ↦ -V3 n) ∧
    ∀ n : ℕ, 1 ≤ n → |n75_b2_br n - (1 + n75_b2_kappa / √(n : ℝ)) *
      Real.cos (√(Vcl * n) + π / 4 - n75_b2_kappa / √(n : ℝ))| ≤ 3 * n75_b2_kappa ^ 2 / n :=
  n77_ss_C90 V1 p V3 V4 hp hv hV4 hT (n77_zz_FMRS V1 p hp hv)

end MockTheta.N77
