module

public import MockTheta.V92T95
public import MockTheta.V92CT
import Mathlib.Tactic

/-!
# v92 Theorem 95, all five forms of `𝔐`

Forms (i)–(iv) are proved in `K⸨X⸩` with `Q = X⁴` (`MockTheta.V92T94`, `MockTheta.V92T95`), form
(v) over `ℂ` for `0 < |q| < 1` (`MockTheta.V92CT`, through the continuation `F̃ = G` of
Theorem 96).
-/

@[expose] public section

namespace MockTheta.V92

open Finset PowerSeries Filter WithZero QSeries.Identities MockTheta.Theorem31 MockTheta.V85
open scoped QTheory LaurentSeries

/-- **Theorem 95** (v92): the five forms of `𝔐`.

Scope: (i)–(iv) in `K⸨X⸩` for any field `K`, with `Q = X⁴` and `X`-adic sums, as in
`theorem95_i`, `theorem95_ii`, `theorem95_iii`, `theorem95_iv`; (v) over `ℂ` for every `q` with
`0 < |q| < 1`, as in `MockTheta.V92C.theorem95_v` (`𝔐 = (q)∞·Σ_{a,b≥1} q^{ab}/(q)_{a+b−1}`).
[formalises: v92 Theorem 95] -/
theorem theorem95 (K : Type*) [Field K] :
    (HasSum (fun n : ℕ ↦ (ve_Q ^ (n * (n + 1)))⁻¹ *
      (((ve_Q : K⸨X⸩); ve_Q)_n - ve_E * ∑ N ∈ range (n + 1), ve_Q ^ ((n + 1) * N) /
        (ve_Q; ve_Q)_N)) ve_M) ∧
    (HasSum (fun N ↦ ve_w (N + 1) * ve_Φ N) (ve_M : K⸨X⸩) ∧ HasSum (ve_w (K := K)) 1) ∧
    HasSum (fun j ↦ ve_h j * ve_Dj j) (ve_M : K⸨X⸩) ∧
    (HasSum (fun N ↦ ve_L N * ve_H N) (ve_M : K⸨X⸩) ∧
      HasSum (fun N ↦ (ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1)) * ve_H N) (ve_D : K⸨X⸩) ∧
      HasSum (fun N ↦ -(2 * ((ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1)) * ve_H N /
        (1 - ve_Q ^ (N + 1))))) (ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1))) ∧
    ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → V92C.cM q = (V92C.cE q)⁻¹ *
      ∑' m : ℕ, q ^ ((m + 1) ^ 2) * V92C.cJ q (m + 1) / qPochhammer q q (m + 1) :=
  ⟨theorem95_i, theorem95_ii, theorem95_iii, theorem95_iv,
    fun _ hq0 hq ↦ V92C.theorem95_v hq0 hq⟩

end MockTheta.V92
