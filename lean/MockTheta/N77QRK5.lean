module

public import MockTheta.N77QRK5a
public import MockTheta.N77QRK5b
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 for `k = 5`, and the corollary

The 114 interval certificates of `n77_qr_k5_L1`, …, `n77_qr_k5_L29` cover
`[2^{−25}, 6]` and pass the check (`n77_qr_Dat.check`), so `n77_qr_R_of_dat` gives (R)
and `n77_xx_corollary6` the corollary.
-/

@[expose] public section

open Complex Filter Topology QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real

namespace MockTheta.N77

/-- The interval certificates for `k = 5`. -/
def n77_qr_k5_L : List n77_qr_Dat :=
  n77_qr_k5_L1 ++ n77_qr_k5_L2 ++ n77_qr_k5_L3 ++ n77_qr_k5_L4 ++ n77_qr_k5_L5 ++ n77_qr_k5_L6
    ++ n77_qr_k5_L7 ++ n77_qr_k5_L8 ++ n77_qr_k5_L9 ++ n77_qr_k5_L10 ++ n77_qr_k5_L11 ++
    n77_qr_k5_L12 ++ n77_qr_k5_L13 ++ n77_qr_k5_L14 ++ n77_qr_k5_L15 ++ n77_qr_k5_L16 ++
    n77_qr_k5_L17 ++ n77_qr_k5_L18 ++ n77_qr_k5_L19 ++ n77_qr_k5_L20 ++ n77_qr_k5_L21 ++
    n77_qr_k5_L22 ++ n77_qr_k5_L23 ++ n77_qr_k5_L24 ++ n77_qr_k5_L25 ++ n77_qr_k5_L26 ++
    n77_qr_k5_L27 ++ n77_qr_k5_L28 ++ n77_qr_k5_L29

/-- All intervals for `k = 5` pass the check. -/
theorem n77_qr_k5_chk : (n77_qr_k5_L).all (n77_qr_Dat.check 5) = true := by
  simp only [n77_qr_k5_L, List.all_append, n77_qr_k5_chk1, n77_qr_k5_chk2, n77_qr_k5_chk3,
    n77_qr_k5_chk4, n77_qr_k5_chk5, n77_qr_k5_chk6, n77_qr_k5_chk7, n77_qr_k5_chk8,
    n77_qr_k5_chk9, n77_qr_k5_chk10, n77_qr_k5_chk11, n77_qr_k5_chk12, n77_qr_k5_chk13,
    n77_qr_k5_chk14, n77_qr_k5_chk15, n77_qr_k5_chk16, n77_qr_k5_chk17, n77_qr_k5_chk18,
    n77_qr_k5_chk19, n77_qr_k5_chk20, n77_qr_k5_chk21, n77_qr_k5_chk22, n77_qr_k5_chk23,
    n77_qr_k5_chk24, n77_qr_k5_chk25, n77_qr_k5_chk26, n77_qr_k5_chk27, n77_qr_k5_chk28,
    n77_qr_k5_chk29, Bool.and_self]

/-- **(R) for `F₁(5, ℓ; q)` and `F₃(5, ℓ; q)`**: at every root of unity the radial limits are the
finite sums. -/
theorem n77_qr_R_k5 (ℓ : ℕ) : n77_xx_R1 5 ℓ ∧ n77_xx_R3 5 ℓ :=
  n77_qr_R_of_dat (r := 3) (by norm_num) n77_qr_k5_L n77_qr_k5_chk 8388608
    (by norm_num [n77_qr_D]) (by decide +kernel) ℓ

/-- **v99 Corollary 6 for `k = 5`**: for `1 ≤ ℓ ≤ 5` and every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(5, ℓ; ζ⁻¹)` for `(α, β) = (11, 11 − 2ℓ)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(5, ℓ; ζ⁻¹)` for `(α, β) = (1, 11 − 2ℓ)`, with `F_j(5, ℓ; ξ)` the finite
sums up to the order of `ξ`.

Scope: `k = 5` only, no hypotheses: (P) is `n77_xx_P1`, `n77_xx_P3` and (R) is `n77_qr_R_k5`
(Tannery's theorem with the dominating sequence of `n77_qr_terms`, the rate `−1/1000` checked
on 114 intervals of `u = εν` by `n77_qr_Dat.check`); `N_a^−` and the cone filter are those of
`N73.n73f_corollary6`.
[formalises: v99 Corollary 6 (k = 5)] -/
theorem n77_qr_corollary6_k5 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 5) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 5 (n77_xx_i1 5 ℓ h1 h2)) *
        n73f_Nminus 5 (n73f_cls 5 (n77_xx_i1 5 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin 5 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 5 (n77_xx_i3 5 ℓ h1 h2)) *
        n73f_Nminus 5 (n73f_cls 5 (n77_xx_i3 5 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin 5 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) :=
  n77_xx_corollary6 5 ℓ h1 h2 (n77_qr_R_k5 ℓ).1 (n77_qr_R_k5 ℓ).2 w₀ K

end MockTheta.N77
