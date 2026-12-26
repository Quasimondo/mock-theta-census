module

public import MockTheta.N77QRK4a
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 for `k = 4`, and the corollary

The 52 interval certificates of `n77_qr_k4_L1`, …, `n77_qr_k4_L13` cover
`[2^{−16}, 6]` and pass the check (`n77_qr_Dat.check`), so `n77_qr_R_of_dat` gives (R)
and `n77_xx_corollary6` the corollary.
-/

@[expose] public section

open Complex Filter Topology QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real

namespace MockTheta.N77

/-- The interval certificates for `k = 4`. -/
def n77_qr_k4_L : List n77_qr_Dat :=
  n77_qr_k4_L1 ++ n77_qr_k4_L2 ++ n77_qr_k4_L3 ++ n77_qr_k4_L4 ++ n77_qr_k4_L5 ++ n77_qr_k4_L6
    ++ n77_qr_k4_L7 ++ n77_qr_k4_L8 ++ n77_qr_k4_L9 ++ n77_qr_k4_L10 ++ n77_qr_k4_L11 ++
    n77_qr_k4_L12 ++ n77_qr_k4_L13

/-- All intervals for `k = 4` pass the check. -/
theorem n77_qr_k4_chk : (n77_qr_k4_L).all (n77_qr_Dat.check 4) = true := by
  simp only [n77_qr_k4_L, List.all_append, n77_qr_k4_chk1, n77_qr_k4_chk2, n77_qr_k4_chk3,
    n77_qr_k4_chk4, n77_qr_k4_chk5, n77_qr_k4_chk6, n77_qr_k4_chk7, n77_qr_k4_chk8,
    n77_qr_k4_chk9, n77_qr_k4_chk10, n77_qr_k4_chk11, n77_qr_k4_chk12, n77_qr_k4_chk13,
    Bool.and_self]

/-- **(R) for `F₁(4, ℓ; q)` and `F₃(4, ℓ; q)`**: at every root of unity the radial limits are the
finite sums. -/
theorem n77_qr_R_k4 (ℓ : ℕ) : n77_xx_R1 4 ℓ ∧ n77_xx_R3 4 ℓ :=
  n77_qr_R_of_dat (r := 2) (by norm_num) n77_qr_k4_L n77_qr_k4_chk 4294967296
    (by norm_num [n77_qr_D]) (by decide +kernel) ℓ

/-- **v99 Corollary 6 for `k = 4`**: for `1 ≤ ℓ ≤ 4` and every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(4, ℓ; ζ⁻¹)` for `(α, β) = (9, 9 − 2ℓ)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(4, ℓ; ζ⁻¹)` for `(α, β) = (1, 9 − 2ℓ)`, with `F_j(4, ℓ; ξ)` the finite
sums up to the order of `ξ`.

Scope: `k = 4` only, no hypotheses: (P) is `n77_xx_P1`, `n77_xx_P3` and (R) is `n77_qr_R_k4`
(Tannery's theorem with the dominating sequence of `n77_qr_terms`, the rate `−1/1000` checked
on 52 intervals of `u = εν` by `n77_qr_Dat.check`); `N_a^−` and the cone filter are those of
`N73.n73f_corollary6`.
[formalises: v99 Corollary 6 (k = 4)] -/
theorem n77_qr_corollary6_k4 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 4) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 4 (n77_xx_i1 4 ℓ h1 h2)) *
        n73f_Nminus 4 (n73f_cls 4 (n77_xx_i1 4 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin 4 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 4 (n77_xx_i3 4 ℓ h1 h2)) *
        n73f_Nminus 4 (n73f_cls 4 (n77_xx_i3 4 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin 4 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) :=
  n77_xx_corollary6 4 ℓ h1 h2 (n77_qr_R_k4 ℓ).1 (n77_qr_R_k4 ℓ).2 w₀ K

end MockTheta.N77
