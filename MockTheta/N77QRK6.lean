module

public import MockTheta.N77QRK6a
public import MockTheta.N77QRK6b
public import MockTheta.N77QRK6c
public import MockTheta.N77QRK6d
public import MockTheta.N77QRK6e
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 for `k = 6`, and the corollary

The 375 interval certificates of `n77_qr_k6_L1`, …, `n77_qr_k6_L94` cover
`[2^{−36}, 6]` and pass the check (`n77_qr_Dat.check`), so `n77_qr_R_of_dat` gives (R)
and `n77_xx_corollary6` the corollary.
-/

@[expose] public section

open Complex Filter Topology QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real

namespace MockTheta.N77

/-- The interval certificates for `k = 6`. -/
def n77_qr_k6_L : List n77_qr_Dat :=
  n77_qr_k6_L1 ++ n77_qr_k6_L2 ++ n77_qr_k6_L3 ++ n77_qr_k6_L4 ++ n77_qr_k6_L5 ++ n77_qr_k6_L6
    ++ n77_qr_k6_L7 ++ n77_qr_k6_L8 ++ n77_qr_k6_L9 ++ n77_qr_k6_L10 ++ n77_qr_k6_L11 ++
    n77_qr_k6_L12 ++ n77_qr_k6_L13 ++ n77_qr_k6_L14 ++ n77_qr_k6_L15 ++ n77_qr_k6_L16 ++
    n77_qr_k6_L17 ++ n77_qr_k6_L18 ++ n77_qr_k6_L19 ++ n77_qr_k6_L20 ++ n77_qr_k6_L21 ++
    n77_qr_k6_L22 ++ n77_qr_k6_L23 ++ n77_qr_k6_L24 ++ n77_qr_k6_L25 ++ n77_qr_k6_L26 ++
    n77_qr_k6_L27 ++ n77_qr_k6_L28 ++ n77_qr_k6_L29 ++ n77_qr_k6_L30 ++ n77_qr_k6_L31 ++
    n77_qr_k6_L32 ++ n77_qr_k6_L33 ++ n77_qr_k6_L34 ++ n77_qr_k6_L35 ++ n77_qr_k6_L36 ++
    n77_qr_k6_L37 ++ n77_qr_k6_L38 ++ n77_qr_k6_L39 ++ n77_qr_k6_L40 ++ n77_qr_k6_L41 ++
    n77_qr_k6_L42 ++ n77_qr_k6_L43 ++ n77_qr_k6_L44 ++ n77_qr_k6_L45 ++ n77_qr_k6_L46 ++
    n77_qr_k6_L47 ++ n77_qr_k6_L48 ++ n77_qr_k6_L49 ++ n77_qr_k6_L50 ++ n77_qr_k6_L51 ++
    n77_qr_k6_L52 ++ n77_qr_k6_L53 ++ n77_qr_k6_L54 ++ n77_qr_k6_L55 ++ n77_qr_k6_L56 ++
    n77_qr_k6_L57 ++ n77_qr_k6_L58 ++ n77_qr_k6_L59 ++ n77_qr_k6_L60 ++ n77_qr_k6_L61 ++
    n77_qr_k6_L62 ++ n77_qr_k6_L63 ++ n77_qr_k6_L64 ++ n77_qr_k6_L65 ++ n77_qr_k6_L66 ++
    n77_qr_k6_L67 ++ n77_qr_k6_L68 ++ n77_qr_k6_L69 ++ n77_qr_k6_L70 ++ n77_qr_k6_L71 ++
    n77_qr_k6_L72 ++ n77_qr_k6_L73 ++ n77_qr_k6_L74 ++ n77_qr_k6_L75 ++ n77_qr_k6_L76 ++
    n77_qr_k6_L77 ++ n77_qr_k6_L78 ++ n77_qr_k6_L79 ++ n77_qr_k6_L80 ++ n77_qr_k6_L81 ++
    n77_qr_k6_L82 ++ n77_qr_k6_L83 ++ n77_qr_k6_L84 ++ n77_qr_k6_L85 ++ n77_qr_k6_L86 ++
    n77_qr_k6_L87 ++ n77_qr_k6_L88 ++ n77_qr_k6_L89 ++ n77_qr_k6_L90 ++ n77_qr_k6_L91 ++
    n77_qr_k6_L92 ++ n77_qr_k6_L93 ++ n77_qr_k6_L94

/-- All intervals for `k = 6` pass the check. -/
theorem n77_qr_k6_chk : (n77_qr_k6_L).all (n77_qr_Dat.check 6) = true := by
  simp only [n77_qr_k6_L, List.all_append, n77_qr_k6_chk1, n77_qr_k6_chk2, n77_qr_k6_chk3,
    n77_qr_k6_chk4, n77_qr_k6_chk5, n77_qr_k6_chk6, n77_qr_k6_chk7, n77_qr_k6_chk8,
    n77_qr_k6_chk9, n77_qr_k6_chk10, n77_qr_k6_chk11, n77_qr_k6_chk12, n77_qr_k6_chk13,
    n77_qr_k6_chk14, n77_qr_k6_chk15, n77_qr_k6_chk16, n77_qr_k6_chk17, n77_qr_k6_chk18,
    n77_qr_k6_chk19, n77_qr_k6_chk20, n77_qr_k6_chk21, n77_qr_k6_chk22, n77_qr_k6_chk23,
    n77_qr_k6_chk24, n77_qr_k6_chk25, n77_qr_k6_chk26, n77_qr_k6_chk27, n77_qr_k6_chk28,
    n77_qr_k6_chk29, n77_qr_k6_chk30, n77_qr_k6_chk31, n77_qr_k6_chk32, n77_qr_k6_chk33,
    n77_qr_k6_chk34, n77_qr_k6_chk35, n77_qr_k6_chk36, n77_qr_k6_chk37, n77_qr_k6_chk38,
    n77_qr_k6_chk39, n77_qr_k6_chk40, n77_qr_k6_chk41, n77_qr_k6_chk42, n77_qr_k6_chk43,
    n77_qr_k6_chk44, n77_qr_k6_chk45, n77_qr_k6_chk46, n77_qr_k6_chk47, n77_qr_k6_chk48,
    n77_qr_k6_chk49, n77_qr_k6_chk50, n77_qr_k6_chk51, n77_qr_k6_chk52, n77_qr_k6_chk53,
    n77_qr_k6_chk54, n77_qr_k6_chk55, n77_qr_k6_chk56, n77_qr_k6_chk57, n77_qr_k6_chk58,
    n77_qr_k6_chk59, n77_qr_k6_chk60, n77_qr_k6_chk61, n77_qr_k6_chk62, n77_qr_k6_chk63,
    n77_qr_k6_chk64, n77_qr_k6_chk65, n77_qr_k6_chk66, n77_qr_k6_chk67, n77_qr_k6_chk68,
    n77_qr_k6_chk69, n77_qr_k6_chk70, n77_qr_k6_chk71, n77_qr_k6_chk72, n77_qr_k6_chk73,
    n77_qr_k6_chk74, n77_qr_k6_chk75, n77_qr_k6_chk76, n77_qr_k6_chk77, n77_qr_k6_chk78,
    n77_qr_k6_chk79, n77_qr_k6_chk80, n77_qr_k6_chk81, n77_qr_k6_chk82, n77_qr_k6_chk83,
    n77_qr_k6_chk84, n77_qr_k6_chk85, n77_qr_k6_chk86, n77_qr_k6_chk87, n77_qr_k6_chk88,
    n77_qr_k6_chk89, n77_qr_k6_chk90, n77_qr_k6_chk91, n77_qr_k6_chk92, n77_qr_k6_chk93,
    n77_qr_k6_chk94, Bool.and_self]

/-- **(R) for `F₁(6, ℓ; q)` and `F₃(6, ℓ; q)`**: at every root of unity the radial limits are the
finite sums. -/
theorem n77_qr_R_k6 (ℓ : ℕ) : n77_xx_R1 6 ℓ ∧ n77_xx_R3 6 ℓ :=
  n77_qr_R_of_dat (r := 4) (by norm_num) n77_qr_k6_L n77_qr_k6_chk 4096
    (by norm_num [n77_qr_D]) (by decide +kernel) ℓ

/-- **v99 Corollary 6 for `k = 6`**: for `1 ≤ ℓ ≤ 6` and every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(6, ℓ; ζ⁻¹)` for `(α, β) = (13, 13 − 2ℓ)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(6, ℓ; ζ⁻¹)` for `(α, β) = (1, 13 − 2ℓ)`, with `F_j(6, ℓ; ξ)` the finite
sums up to the order of `ξ`.

Scope: `k = 6` only, no hypotheses: (P) is `n77_xx_P1`, `n77_xx_P3` and (R) is `n77_qr_R_k6`
(Tannery's theorem with the dominating sequence of `n77_qr_terms`, the rate `−1/1000` checked
on 375 intervals of `u = εν` by `n77_qr_Dat.check`); `N_a^−` and the cone filter are those of
`N73.n73f_corollary6`.
[formalises: v99 Corollary 6 (k = 6)] -/
theorem n77_qr_corollary6_k6 (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 6) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 6 (n77_xx_i1 6 ℓ h1 h2)) *
        n73f_Nminus 6 (n73f_cls 6 (n77_xx_i1 6 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin 6 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 6 (n77_xx_i3 6 ℓ h1 h2)) *
        n73f_Nminus 6 (n73f_cls 6 (n77_xx_i3 6 ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin 6 ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) :=
  n77_xx_corollary6 6 ℓ h1 h2 (n77_qr_R_k6 ℓ).1 (n77_qr_R_k6 ℓ).2 w₀ K

end MockTheta.N77
