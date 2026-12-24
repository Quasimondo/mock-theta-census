module

public import MockTheta.N71CD
public import MockTheta.N71CC
public import MockTheta.N71CBflat
public import MockTheta.N71C2Real
public import MockTheta.N71C2Vert
public import MockTheta.N71C2Left
public import MockTheta.N71C3E
public import MockTheta.N71C3E5
import Mathlib.Tactic

/-!
# Lemma P269 (b) to (e) of v218, and the elementary facts (i) to (iv)

Notation: `f = n71_fi`, `x₀ = −π/6`, `x_♭ = −π/2 + 0.19` (`n71_c_xflat`),
`p = 0.369790446711 + 0.304340200999·i` (`n71_c_p`), `Ξ* = f(p)` (`n71_c_Xi`),
`θ* = arg Ξ*`, `φ = arctan σ`, `γ = n71_gam σ`, `û = u + π/2`, `e^{iπ/6} = n71_c_w6`.
The proofs are in `N71CB.lean`, `N71CBflat.lean`, `N71CC.lean`, `N71CD.lean` (with the
quadtree in `N71CDCheck.lean`, `N71CDQ0.lean` … `N71CDQ3.lean`), `N71C2*.lean`, `N71C3*.lean`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

/-- **Lemma P269 (b)**: `|f(x_♭)| ≤ 0.3752`; `p ∈ G_i`; `Ξ* = f(p) = ρ*e^{iθ*}` with
`|ρ* − 0.375| < 10⁻⁹`, `|θ* − π/3| < 10⁻⁹`; `Re p̂ > π/3` and `arg p̂ = 8.91°` (precisely
`8.91° ≤ arg p̂ ≤ 8.92°`).
[formalises: v218 Lemma P269 (b)] -/
theorem n71_c_P269b : ‖n71_fi n71_c_xflat‖ ≤ 0.3752 ∧ n71_c_p ∈ n71_Gi ∧
    |‖n71_c_Xi‖ - 0.375| < 1 / 10 ^ 9 ∧ |arg n71_c_Xi - Real.pi / 3| < 1 / 10 ^ 9 ∧
    Real.pi / 3 < (n71_c_p + (Real.pi / 2 : ℝ)).re ∧
    891 / 100 / 180 * Real.pi ≤ arg (n71_c_p + (Real.pi / 2 : ℝ)) ∧
    arg (n71_c_p + (Real.pi / 2 : ℝ)) ≤ 892 / 100 / 180 * Real.pi := by
  obtain ⟨h1, h2, h3⟩ := n71_c_phat
  refine ⟨n71_c_xflat_norm, n71_c_p_mem, n71_c_Xi_polar.1, n71_c_Xi_polar.2, h1, ?_, ?_⟩
  · convert h2 using 1; ring
  · convert h3 using 1; ring

/-- **Lemma P269 (c)**: on the ray `Γ_R = {p + re^{iπ/6} : r ≥ 0}`, `|f| ≥ 0.37` and
`55° ≤ arg f ≤ 68°`; for `r ≥ 14`, `f = (r²/2)e^{iπ/3}(1 + δ)` with `|δ| ≤ 0.075`.
[formalises: v218 Lemma P269 (c)] -/
theorem n71_c_P269c {r : ℝ} (hr : 0 ≤ r) :
    0.37 ≤ ‖n71_fi (n71_c_p + r * n71_c_w6)‖ ∧
    55 / 180 * Real.pi ≤ arg (n71_fi (n71_c_p + r * n71_c_w6)) ∧
    arg (n71_fi (n71_c_p + r * n71_c_w6)) ≤ 68 / 180 * Real.pi ∧
    (14 ≤ r → ∃ δ : ℂ, ‖δ‖ ≤ 0.075 ∧ n71_fi (n71_c_p + r * n71_c_w6) =
      (r ^ 2 / 2 : ℝ) * cexp (((Real.pi / 3 : ℝ) : ℂ) * I) * (1 + δ)) := by
  obtain ⟨h1, h2, h3⟩ := n71_c_ray_prop hr
  refine ⟨h1, by convert h2 using 1; ring, by convert h3 using 1; ring, fun h14 => ?_⟩
  have he : cexp (((Real.pi / 3 : ℝ) : ℂ) * I) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast; ring
  set c : ℂ := (r ^ 2 / 2 : ℝ) * cexp (((Real.pi / 3 : ℝ) : ℂ) * I) with hc
  have hr2 : 0 < r ^ 2 / 2 := by have : 0 < r := by linarith
                                 positivity
  have hcn : ‖c‖ = r ^ 2 / 2 := by
    rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr2.le]
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hcn]; exact hr2.ne'
  refine ⟨(n71_fi (n71_c_p + r * n71_c_w6) - c) / c, ?_, ?_⟩
  · rw [norm_div, hcn, div_le_iff₀ hr2]
    have := n71_c_far h14
    rw [← he] at this
    exact this
  · field_simp; ring

/-- **The set `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` and `Z`**: `n71_c_Yset1 σ`, `n71_c_Yset2 σ` are the sets
`Y⁽¹⁾_φ`, `Y⁽²⁾_φ` of v218 §2 (`Y⁽²⁾_φ` is empty for `φ ≤ θ*`), and `n71_c_Z` is
`Z = {u ∈ Ḡ_i : Im û ≥ tan 20°·Re û}` (`Ḡ_i` the closed rectangle).
**Lemma P269 (d)** (`(K)`): for `u ∈ Z` and `0.4 ≤ σ ≤ 8`, `f(u) ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`.
[formalises: v218 Lemma P269 (d)] -/
theorem n71_c_P269d {u : ℂ} (hu : u ∈ n71_c_Z) {σ : ℝ} (hσ : σ ∈ Set.Icc (0.4 : ℝ) 8) :
    n71_fi u ∉ n71_c_Yset1 σ ∪ n71_c_Yset2 σ :=
  n71_c_K hu hσ

/-- **Lemma P269 (e)**: for `0.4 ≤ σ ≤ 8`: (e1) `Re(e^{−iφ}f(x_♭)) ≥ γ + 0.016`;
(e2) `ρ*cos(θ* − φ) ≥ γ + 0.04`; (e3) `0.37·min(cos(55° − φ), cos(68° − φ)) ≥ γ + 0.03`;
(e4) `(π²/3)cos φ ≥ γ + 0.38`; (e5) `Re(e^{−iφ}f(x)) + π·x̂·cos φ ≥ γ + 0.18` for real `x`
with `0.19 ≤ x̂ ≤ π/3`.
[formalises: v218 Lemma P269 (e)] -/
theorem n71_c_P269e {σ : ℝ} (hσ : σ ∈ Set.Icc (0.4 : ℝ) 8) :
    n71_gam σ + 0.016 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi n71_c_xflat).re ∧
    n71_gam σ + 0.04 ≤ ‖n71_c_Xi‖ * Real.cos (arg n71_c_Xi - Real.arctan σ) ∧
    n71_gam σ + 0.03 ≤ 0.37 * min (Real.cos (55 / 180 * Real.pi - Real.arctan σ))
      (Real.cos (68 / 180 * Real.pi - Real.arctan σ)) ∧
    n71_gam σ + 0.38 ≤ Real.pi ^ 2 / 3 * Real.cos (Real.arctan σ) ∧
    ∀ x : ℝ, 0.19 ≤ x + Real.pi / 2 → x + Real.pi / 2 ≤ Real.pi / 3 →
      n71_gam σ + 0.18 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi x).re +
        Real.pi * (x + Real.pi / 2) * Real.cos (Real.arctan σ) := by
  obtain ⟨a1, -, a3, -⟩ := n71_c_xflat_bounds
  obtain ⟨b1, -, b3, -⟩ := n71_c_Xi_re_im
  have hV : (1.01494 : ℝ) ≤ V210.Vcl := by have := n71_c_V_bounds.1; norm_num at this ⊢; linarith
  refine ⟨n71_c3_e1 hσ a1 a3, ?_, n71_c3_e3 hσ, n71_c3_e4 hσ, fun x h1 h2 => n71_c3_e5 hV hσ h1 h2⟩
  have h := n71_c3_e2 hσ (Ξ := n71_c_Xi) (by linarith) (by linarith)
  have hrot : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_c_Xi).re =
      ‖n71_c_Xi‖ * Real.cos (arg n71_c_Xi - Real.arctan σ) := by
    rw [n71_c3_rot_re, Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
    have e1 := Complex.norm_mul_cos_arg n71_c_Xi
    have e2 := Complex.norm_mul_sin_arg n71_c_Xi
    have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
    rw [← e1, ← e2]; ring
  rw [← hrot]; exact h

/-- **Lemma P269 (b), (c), (d), (e)** together (see `n71_c_P269b` … `n71_c_P269e`).
[formalises: v218 Lemma P269 (b and c and d and e)] -/
theorem n71_c_P269bcde :
    (‖n71_fi n71_c_xflat‖ ≤ 0.3752 ∧ n71_c_p ∈ n71_Gi ∧
      |‖n71_c_Xi‖ - 0.375| < 1 / 10 ^ 9 ∧ |arg n71_c_Xi - Real.pi / 3| < 1 / 10 ^ 9 ∧
      Real.pi / 3 < (n71_c_p + (Real.pi / 2 : ℝ)).re ∧
      891 / 100 / 180 * Real.pi ≤ arg (n71_c_p + (Real.pi / 2 : ℝ)) ∧
      arg (n71_c_p + (Real.pi / 2 : ℝ)) ≤ 892 / 100 / 180 * Real.pi) ∧
    (∀ r : ℝ, 0 ≤ r → 0.37 ≤ ‖n71_fi (n71_c_p + r * n71_c_w6)‖ ∧
      55 / 180 * Real.pi ≤ arg (n71_fi (n71_c_p + r * n71_c_w6)) ∧
      arg (n71_fi (n71_c_p + r * n71_c_w6)) ≤ 68 / 180 * Real.pi ∧
      (14 ≤ r → ∃ δ : ℂ, ‖δ‖ ≤ 0.075 ∧ n71_fi (n71_c_p + r * n71_c_w6) =
        (r ^ 2 / 2 : ℝ) * cexp (((Real.pi / 3 : ℝ) : ℂ) * I) * (1 + δ))) ∧
    (∀ u ∈ n71_c_Z, ∀ σ ∈ Set.Icc (0.4 : ℝ) 8, n71_fi u ∉ n71_c_Yset1 σ ∪ n71_c_Yset2 σ) ∧
    (∀ σ ∈ Set.Icc (0.4 : ℝ) 8,
      n71_gam σ + 0.016 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi n71_c_xflat).re ∧
      n71_gam σ + 0.04 ≤ ‖n71_c_Xi‖ * Real.cos (arg n71_c_Xi - Real.arctan σ) ∧
      n71_gam σ + 0.03 ≤ 0.37 * min (Real.cos (55 / 180 * Real.pi - Real.arctan σ))
        (Real.cos (68 / 180 * Real.pi - Real.arctan σ)) ∧
      n71_gam σ + 0.38 ≤ Real.pi ^ 2 / 3 * Real.cos (Real.arctan σ) ∧
      ∀ x : ℝ, 0.19 ≤ x + Real.pi / 2 → x + Real.pi / 2 ≤ Real.pi / 3 →
        n71_gam σ + 0.18 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi x).re +
          Real.pi * (x + Real.pi / 2) * Real.cos (Real.arctan σ)) :=
  ⟨n71_c_P269b, fun _ hr => n71_c_P269c hr, fun _ hu _ hσ => n71_c_P269d hu hσ,
    fun _ hσ => n71_c_P269e hσ⟩

/-- **The elementary facts (i) to (iv) of v218 §2** (before Lemma P270; untagged, as the text
gives them no number). (i) For real `x ∈ G_i`, `f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂))`;
for `x < x₀`, `30° ≤ arg f(x) < 45°`; for `x > x₀`, `0 < arg f(x) ≤ 30°`. (ii) For
`−π/2 < x < x₀`, `f` restricted to the real line has the derivative
`D = (3/4)(x − x₀) + (i/2)log(2 sin(x̂/2))`, and `−D` lies in the open first quadrant.
(iii) For `0 < y ≤ 1`, `Re(e^{−iθ*}f(x₀ + iy)) < 0`. (iv) For real `x ≤ x_♭` and
`0.4 ≤ σ ≤ 8`, `Re(e^{−iφ}f(x)) ≥ γ + 0.016`. -/
theorem n71_c_elementary :
    (∀ x : ℝ, (x : ℂ) ∈ n71_Gi →
      n71_fi x = ((3 / 8 * (x + Real.pi / 6) ^ 2 : ℝ) : ℂ) +
        (((V210.Vcl - V189.Cl2 (x + Real.pi / 2)) / 2 : ℝ) : ℂ) * I ∧
      (x < -(Real.pi / 6) → Real.pi / 6 ≤ arg (n71_fi x) ∧ arg (n71_fi x) < Real.pi / 4) ∧
      (-(Real.pi / 6) < x → 0 < arg (n71_fi x) ∧ arg (n71_fi x) ≤ Real.pi / 6)) ∧
    (∀ x : ℝ, -(Real.pi / 2) < x → x < -(Real.pi / 6) →
      HasDerivAt (fun t : ℝ ↦ n71_fi t) (((3 / 4 * (x + Real.pi / 6) : ℝ) : ℂ) +
        ((Real.log (2 * Real.sin ((x + Real.pi / 2) / 2)) / 2 : ℝ) : ℂ) * I) x ∧
      0 < (-(((3 / 4 * (x + Real.pi / 6) : ℝ) : ℂ) +
        ((Real.log (2 * Real.sin ((x + Real.pi / 2) / 2)) / 2 : ℝ) : ℂ) * I)).re ∧
      0 < (-(((3 / 4 * (x + Real.pi / 6) : ℝ) : ℂ) +
        ((Real.log (2 * Real.sin ((x + Real.pi / 2) / 2)) / 2 : ℝ) : ℂ) * I)).im) ∧
    (∀ y : ℝ, 0 < y → y ≤ 1 → (cexp (-((arg n71_c_Xi : ℝ) : ℂ) * I) *
      n71_fi ((-(Real.pi / 6) : ℝ) + y * I)).re < 0) ∧
    (∀ x : ℝ, x ≤ -(Real.pi / 2) + 0.19 → ∀ σ ∈ Set.Icc (0.4 : ℝ) 8,
      n71_gam σ + 0.016 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi x).re) := by
  refine ⟨fun x hx => ⟨n71_c2_fi_real hx, fun h => n71_c2_arg_left hx h,
    fun h => n71_c2_arg_right hx h⟩, fun x h1 h2 => ⟨n71_c2_hasDerivAt_real h1 (by
      linarith [Real.pi_pos]), n71_c2_deriv_quadrant h1 h2⟩, fun y hy hy1 => ?_,
    n71_c2_fact_iv n71_c_E1⟩
  refine n71_c2_fact_iii ?_ hy hy1
  exact le_of_lt (lt_of_lt_of_le n71_c_Xi_polar.2 (by norm_num))

end MockTheta.N71
