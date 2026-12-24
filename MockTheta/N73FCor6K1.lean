module

public import MockTheta.N73FT104W
public import MockTheta.N73FT109
import Mathlib.Tactic

/-!
# v99 Corollary 6 for `k = 1`, without hypotheses

For `k = 1` the two classes of `𝒜₁` are `(α, β) = (3, 1)` (`F₁`, index `n73f_i1`, class
`(3/10, 1/6)`, `Q(a) = 11/60`) and `(1, 1)` (`F₃`, index `n73f_i3`, class `(1/10, 1/6)`,
`Q(a) = −1/60`). Hypothesis (P) of `n73f_corollary6` is Lemma P74 (iii) of v95
(`N64.n64_lemmaP74_iii`): `N⁺_a(q) = q^{11/60}𝒢(−1; q)` and `N⁺_a(q) = q^{59/60}𝒢(−q; q)`, that is
`F₁(1, 1; q) = 𝒢(−1; q)` and `−F₃(1, 1; q) = q·𝒢(−q; q)`; hypothesis (R) is Lemma P76 of v97
(`N55.n55d_lemmaP76`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N60 MockTheta.N64
open scoped Real

noncomputable section

namespace MockTheta.N73

lemma n73f_kap_i1 : n73f_kap 1 n73f_i1 = 11 / 60 := by
  rw [n73f_kap, n73f_cls1, n60f_a1_eq, n60f_Q_eq]; norm_num

lemma n73f_kap_i3 : n73f_kap 1 n73f_i3 = -(1 / 60) := by
  rw [n73f_kap, n73f_cls3, n60f_Q_eq]; norm_num

/-- `c(ξ) = 𝒢(−ξʲ; ξ)` as the finite sum up to the order of `ξ`. -/
def n73f_c6 (j : ℕ) (ξ : ℂ) : ℂ := n73fG (-(ξ ^ j)) ξ (orderOf ξ)

/-- (R) for `𝒢(−qʲ; q)` (Lemma P76). -/
lemma n73f_R6 (j : ℕ) (x₀ : ℚ) :
    Tendsto (fun ρ : ℝ ↦ n64_G (-(((ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ))) ^ j))
      ((ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ)))) (𝓝[<] 1)
      (𝓝 (n73f_c6 j (cexp (2 * π * I * (x₀ : ℂ))))) := by
  have hξ := n73f_xi_prim x₀
  have hP := (N55.n55d_lemmaP76 hξ x₀.den_pos j).2.2
  rw [n73f_c6, ← hξ.eq_orderOf, n73f_G_fin]
  exact hP.congr fun ρ ↦ (n73f_G_t j _).symm

lemma n73f_ord_inv (w₀ : ℚ) : orderOf (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ = w₀.den := by
  rw [← (n73f_xi_prim w₀).inv.eq_orderOf]

/-- **v99 Corollary 6 for `k = 1`.** For every root of unity `ζ = e(w₀)` (`w₀` rational, `ζ` of
order `m`), as `Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(1, 1; ζ⁻¹) = −𝒢(−1; ζ⁻¹)` for `(α, β) = (3, 1)`, and
`Q^{Q(a)}·N_a^−(Q) → +F₃(1, 1; ζ⁻¹) = −ζ⁻¹·𝒢(−ζ⁻¹; ζ⁻¹)` for `(α, β) = (1, 1)`, with the finite
sums `𝒢(z; ξ) = Σ_{n<m} zⁿξ^{n(n+1)/2}(ξ; ξ)ₙ`.

Scope: `k = 1` only; (P) is Lemma P74 (iii) of v95 and (R) is Lemma P76 of v97, both formalised,
so no hypotheses remain; `F₁(1, 1; q) = 𝒢(−1; q)`, `F₃(1, 1; q) = −q𝒢(−q; q)` are read off from
(P); the cone filter is that of `n73f_corollary6`. (P) and (R) for `k ≥ 2` are not formalised.
[formalises: v99 Corollary 6 (k = 1)] -/
theorem n73f_corollary6_k1 (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 1 n73f_i1) *
        n73f_Nminus 1 (n73f_cls 1 n73f_i1) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n73fG (-1) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap 1 n73f_i3) *
        n73f_Nminus 1 (n73f_cls 1 n73f_i3) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-((cexp (2 * π * I * (w₀ : ℂ)))⁻¹ * n73fG (-(cexp (2 * π * I * (w₀ : ℂ)))⁻¹)
        (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den))) := by
  constructor
  · have h := n73f_corollary6 (k := 1) n73f_i1 1 (fun q ↦ n64_G (-(q ^ 0)) q) (n73f_c6 0)
      (fun z hz ↦ by
        rw [n73f_cls1, n73f_gp_Nplus, (n64_lemmaP74_iii hz).1, n73f_kap_i1]
        simp)
      (fun x₀ ↦ n73f_R6 0 x₀) w₀ K
    convert h using 2
    rw [n73f_c6, n73f_ord_inv]; simp
  · have h := n73f_corollary6 (k := 1) n73f_i3 1
      (fun q ↦ q * n64_G (-(q ^ 1)) q) (fun ξ ↦ ξ * n73f_c6 1 ξ)
      (fun z hz ↦ by
        rw [n73f_gp3, (n64_lemmaP74_iii hz).2, n73f_kap_i3, one_mul, pow_one, ← mul_assoc,
          ← Complex.exp_add]
        congr 2
        push_cast; ring)
      (fun x₀ ↦ by
        refine Tendsto.mul ?_ (n73f_R6 1 x₀)
        have h : Continuous fun ρ : ℝ ↦ (ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ)) := by fun_prop
        have := h.tendsto 1
        simp only [ofReal_one, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds)
      w₀ K
    convert h using 2
    rw [n73f_c6, n73f_ord_inv]; simp

end MockTheta.N73
