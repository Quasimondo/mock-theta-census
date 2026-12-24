module

public import MockTheta.N39Glue
import Mathlib.Tactic

/-!
# v34 Proposition E′: holomorphy of the kernel integral on lines through `0`

Notation of v34, v35 (`MockTheta.N37Defs`, `MockTheta.N39Glue`). For `x ∈ ℂ \ (−∞, 0]` a line
`e^{−iδ}ℝ` through `0` is admissible for `(c₀, x)` (v34 (Adm)) if it passes between the kernel
poles `s₋₁` and `s₀` and above the poles of `1/Φ_b`: `n34_l_adm x c₀ 0 δ 0`. `J(v; w̃)` on such a
line is `n39_J δ 0 x c₀ v` (built from `1/Φ_b` on the cut plane, `n34_e_iPhi`).

* `n54_y_J34_indep`: `J(v; w̃)` does not depend on the admissible line through `0`;
* `n54_y_J34`: the common value, `0` where no line through `0` is admissible;
* `n54_y_J34_diff`: it is holomorphic in `(x, c₀, v)` on the (open) set of all `x` in the cut plane
  and `c₀` for which some line through `0` is admissible;
* `n54_y_propE`: **Proposition E′** of v34.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N37
  MockTheta.N39

/-- Two admissible lines through `0` give the same kernel integral. -/
theorem n54_y_J34_indep {x c₀ : ℂ} (hx : x ∈ slitPlane) (v : ℂ) {δ δ' : ℝ}
    (h1 : n34_l_adm x c₀ 0 δ 0) (h2 : n34_l_adm x c₀ 0 δ' 0) :
    n39_J δ 0 x c₀ v = n39_J δ' 0 x c₀ v := by
  have e := n39_J_sub hx v h1 h2
  simp only [n39_Sb, Finset.Ico_self, Finset.sum_empty, sub_zero] at e
  exact sub_eq_zero.1 e

/-- The set of `(x, c₀)`, `x` in the cut plane, with an admissible line through `0`. -/
def n54_y_A34 : Set (ℂ × ℂ) := {p | p.1 ∈ slitPlane ∧ ∃ δ : ℝ, n34_l_adm p.1 p.2 0 δ 0}

lemma n54_y_A34_open : IsOpen n54_y_A34 := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, δ, hδ⟩ ↦ ?_
  filter_upwards [(n39_dom_open 0 δ 0).mem_nhds ⟨hp, hδ⟩] with q hq using ⟨hq.1, δ, hq.2⟩

/-- `J(v; w̃)` on an admissible line through `0` (`0` where there is none). -/
def n54_y_J34 (x c₀ v : ℂ) : ℂ :=
  open Classical in
  if h : ∃ δ : ℝ, n34_l_adm x c₀ 0 δ 0 then n39_J h.choose 0 x c₀ v else 0

theorem n54_y_J34_eq {x c₀ : ℂ} (hx : x ∈ slitPlane) (v : ℂ) {δ : ℝ}
    (hδ : n34_l_adm x c₀ 0 δ 0) : n54_y_J34 x c₀ v = n39_J δ 0 x c₀ v := by
  have h : ∃ δ : ℝ, n34_l_adm x c₀ 0 δ 0 := ⟨δ, hδ⟩
  simp only [n54_y_J34, h, ↓reduceDIte]
  exact n54_y_J34_indep hx v h.choose_spec hδ

/-- **`J(v; w̃)` is holomorphic in `(x, c₀, v)`** on the set where some line through `0` is
admissible. -/
theorem n54_y_J34_diff :
    DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n54_y_J34 q.1.1 q.1.2 q.2) (n54_y_A34 ×ˢ univ) := by
  rintro ⟨p, v⟩ ⟨⟨hp, δ, hδ⟩, -⟩
  have hD : {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 p.2 0 δ 0} ×ˢ (univ : Set ℂ) ∈
      𝓝 (p, v) :=
    ((n39_dom_open 0 δ 0).prod isOpen_univ).mem_nhds ⟨⟨hp, hδ⟩, mem_univ v⟩
  refine (((n39_J_diff 0 δ 0).differentiableAt hD).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hD] with q hq
  exact n54_y_J34_eq hq.1.1 q.2 hq.1.2

/-- **Proposition E′** of v34. `J(v; w̃)` is holomorphic in `(v, c₀, x)` on the set of all
`x ∈ ℂ \ (−∞, 0]` and `c₀` for which some line through `0` is admissible. Hence `W(P)` is
meromorphic in `(a, c₀, x)` there, with poles only at the poles of `Φ_b(iκ/b)`.

Scope: a line through `0` is `e^{−iδ}ℝ` with `n34_l_adm x c₀ 0 δ 0` (`0 < δ < π/2 − |arg b|`, the
line between `s₋₁` and `s₀` and above the poles of `1/Φ_b`, which for `Im x > 0` is (Adm) of v34,
`n34_l_g_adm_zero_iff`); `J` is `n39_J δ 0` (`1/Φ_b` on the cut plane), equal to the product-formula
integral `n33_m_Jup` of v34 for `Im x > 0`. Clauses: the line-independence; holomorphy of the common
value `n54_y_J34` on the open set `n54_y_A34 × ℂ`; the identification with the first row of `W`
there, `𝒥(a) = ν(a)·J(a₁/b; w̃)` off `P`; and meromorphy of every entry of `W = R·𝐒_y` (`n39_Mer`:
holomorphic off `P = {(m + ½)x + n + ½}`, the poles of `Φ_b(iκ/b)`, and locally a holomorphic
multiple). The meromorphy is that of Proposition M (iii) of v35 (`n39_W_mer`), on the whole cut
plane and for all `c₀`, which contains the set of the text. That the points of `P` are poles is not
claimed.
[formalises: v34 Proposition E′] -/
theorem n54_y_propE :
    (∀ (x c₀ v : ℂ) (δ δ' : ℝ), x ∈ slitPlane → n34_l_adm x c₀ 0 δ 0 → n34_l_adm x c₀ 0 δ' 0 →
      n39_J δ 0 x c₀ v = n39_J δ' 0 x c₀ v) ∧
    IsOpen n54_y_A34 ∧
    DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n54_y_J34 q.1.1 q.1.2 q.2) (n54_y_A34 ×ˢ univ) ∧
    (∀ (x c₀ v : ℂ) (δ : ℝ), x ∈ slitPlane → n34_l_adm x c₀ 0 δ 0 →
      n54_y_J34 x c₀ v = n39_J δ 0 x c₀ v) ∧
    (∀ (x c₀ v : ℂ) (δ : ℝ), 0 < x.im → n34_l_adm x c₀ 0 δ 0 →
      n54_y_J34 x c₀ v = n33_m_Jup x c₀ δ 0 v) ∧
    (∀ x a c₀ : ℂ, (x, c₀) ∈ n54_y_A34 → c₀ + x / 2 ∉ n34_mc_P x →
      n39_cJ x a c₀ = n39_nu x a c₀ * n54_y_J34 x c₀ ((a - c₀) / z9_b x)) ∧
    (∀ i j : Fin 3,
      n39_Mer (fun q ↦ (n37_R q.1 q.2.1 q.2.2 * n39_Sy q.1 q.2.1 q.2.2) i j)) := by
  refine ⟨fun _ _ v _ _ hx h1 h2 ↦ n54_y_J34_indep hx v h1 h2, n54_y_A34_open, n54_y_J34_diff,
    fun _ _ v _ hx h ↦ n54_y_J34_eq hx v h, fun x c₀ v δ hx h ↦ ?_, ?_, n39_W_mer⟩
  · rw [n54_y_J34_eq (n39_slit_of_im hx) v h, n39_J_upper hx]
  · rintro x a c₀ ⟨hx, δ, hδ⟩ hP
    rw [n39_cJ_eq hx le_rfl hδ ((n39_P_iff hx c₀).2 hP), n39_G, n54_y_J34_eq hx _ hδ,
      n34_mc_tsum_zero, add_zero]

end MockTheta.N54
