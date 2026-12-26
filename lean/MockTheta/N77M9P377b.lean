module

public import MockTheta.N77M9PhiC
public import MockTheta.N77M9PhiW
import Mathlib.Tactic

/-!
# v276 Lemma P377 (2): the uniform `Φ_b` bound on general admissible contours

`x = b²`, `t = −2πix = |t|e^{iθ}`, `ε = arg x`, `θ = ε − 90°`; the contour `Γ_γ` is
`s = r·e^{−iγ}` with `γ = arg x/2 + δ`, `α = arg x/2 − δ` (so `α + γ = ε` and `α < γ` iff `δ > 0`),
`w = i·t·s = 2πxs`, and `1/Φ_b = n34_e_iPhi` (product formulas off the real `x`-axis, Faddeev's
integral on it). `G = N49.n49_GL` on the left half (`r ≤ 0`) and `N49.n49_GR` on the right half.

* `n77_m9_PhiS x δ r = C₀·e^{ts²/2}·(1/Φ_b)(bs)`, `n77_m9_Gs x δ r = G(w)`;
* `n77_m9_PhiS_cone`: the bound on `|arg x| ≤ 60°` (v16 Lemmas D and F, `MockTheta.N77M9PhiC`);
* `n77_m9_PhiS_wedge`: the bound on `s₀|x| ≤ |Im x|` (v15 Lemmas 1′, A, 2′,
  `MockTheta.N77M9PhiW`);
* `n77_m9_lemP377_two` (tagged): Lemma P377 (2).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N54 MockTheta.N62

/-- `C₀·e^{ts²/2}·(1/Φ_b)(bs)` at `s = r·e^{−iγ}`. -/
def n77_m9_PhiS (x : ℂ) (δ r : ℝ) : ℂ :=
  n62_s_C0 x * cexp (n62_s_t x * ((r : ℂ) * n62_s_eg x δ) ^ 2 / 2) *
    n34_e_iPhi x (z9_b x * ((r : ℂ) * n62_s_eg x δ))

/-- `G(w)` at `w = i·t·s`, `s = r·e^{−iγ}`: `G_L` for `r ≤ 0`, `G_R` for `r > 0`. -/
def n77_m9_Gs (x : ℂ) (δ r : ℝ) : ℂ :=
  if r ≤ 0 then n49_GL (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ))
  else n49_GR (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ))

variable {x : ℂ} {δ : ℝ}

/-- `w = i·t·s` on the two halves: `w = −ρe^{iα}` for `r ≤ 0`, `w = ρe^{iα}` for `r ≥ 0`,
`ρ = 2π|x||r|`. -/
lemma n77_m9_w_halves (x : ℂ) (δ r : ℝ) :
    (r ≤ 0 → I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) =
      n49_wL (2 * π * ‖x‖ * |r|) (arg x / 2 - δ)) ∧
    (0 ≤ r → I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) =
      n49_wR (2 * π * ‖x‖ * |r|) (arg x / 2 - δ)) := by
  have hw := n62_s_w_eq x δ r
  rw [← n62_s_eg] at hw
  rw [n62_s_its, hw]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [n49_wL, abs_of_nonpos hr]; push_cast; ring
  · rw [n49_wR, abs_of_nonneg hr]

/-- The split `C₀·e^{ts²/2}·F(bs) = C₀·e^{−w²/(2t)}·F(w/(2πb))`, `w = 2πxs`. -/
lemma n77_m9_PhiS_eq (hx0 : x ≠ 0) (r : ℝ) :
    n77_m9_PhiS x δ r = n62_s_C0 x *
      cexp (-((I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)) ^ 2 / (2 * n62_s_t x))) *
      n34_e_iPhi x (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) / (2 * π * z9_b x)) := by
  have hb := MockTheta.Z7.z7_sqrt_ne hx0
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n77_m9_PhiS, n62_s_gauss hx0, n62_s_its]
  congr 2
  calc z9_b x * ((r : ℂ) * n62_s_eg x δ) =
        2 * π * z9_b x ^ 2 * ((r : ℂ) * n62_s_eg x δ) / (2 * π * z9_b x) := by field_simp
    _ = _ := by rw [hb2]

/-- `b·e^{−iγ} = |b|·e^{−iδ}`. -/
lemma n77_m9_b_eg (hx0 : x ≠ 0) :
    z9_b x * n62_s_eg x δ = ((‖z9_b x‖ : ℝ) : ℂ) * cexp (-(δ * I)) := by
  have hbe := Complex.norm_mul_exp_arg_mul_I (z9_b x)
  rw [n54_s_arg_b hx0] at hbe
  conv_lhs => rw [← hbe]
  rw [n62_s_eg, n62_s_gam, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **The cone** `|arg x| ≤ 60°`: `|C₀e^{ts²/2}/Φ_b(bs)| ≤ 2e^{1 + 63π}·e^{Re(G(w)/t)}`. -/
theorem n77_m9_PhiS_cone {c0 : ℝ} (h : n77_m9_Ch c0 x δ) (r : ℝ) :
    ‖n77_m9_PhiS x δ r‖ ≤ 2 * Real.exp (1 + 63 * π) *
      Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re) := by
  have hpi := Real.pi_pos
  have hx0 := h.2.1
  have hxr := n77_m9_Ch_re h
  have hx4 := n77_m9_Ch_x4 h
  have hcx := half_lt_inv_re_cone hx0 hx4 (n49_cone_of_arg h.2.2.1)
  set w := I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) with hwdef
  -- `1/Φ_b = Ψ` on the contour
  have hg : n29_good x (w / (2 * π * z9_b x)) := by
    have e : w / (2 * π * z9_b x) = ((‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-(δ * I)) := by
      rw [hwdef, n62_s_its, ← n62_s_bs hxr,
        show z9_b x * ((r : ℂ) * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring,
        n77_m9_b_eg hx0]
      push_cast; ring
    rw [e]
    exact n29_good_line hxr h.2.2.2.2.1 (by rw [n54_s_arg_b hx0]; exact h.2.2.2.2.2.1) _
  have hiP := n34_e_iPhi_eq_Psi (c := 1 / 2) hxr (by norm_num) (by norm_num) hcx hg
  rw [n77_m9_PhiS_eq hx0, ← hwdef, hiP]
  have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
  obtain ⟨hL, hR⟩ := n77_m9_w_halves x δ r
  rcases le_or_gt r 0 with hr | hr
  · have hwL := hL hr
    rw [← hwdef] at hwL
    have hb := n77_m9_Cleft h hρ
    simp only at hb
    rw [← hwL] at hb
    simp only [n77_m9_Gs, hr, ↓reduceIte, ← hwdef]
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : Real.exp (1 + 21 * π) ≤ Real.exp (1 + 63 * π) := Real.exp_le_exp.2 (by linarith)
    linarith
  · have hwR := hR hr.le
    rw [← hwdef] at hwR
    have hb := n77_m9_Cright h hρ
    simp only at hb
    rw [← hwR] at hb
    simp only [n77_m9_Gs, not_le.2 hr, ↓reduceIte, ← hwdef]
    exact hb

/-- **The wedge** `s₀|x| ≤ |Im x|`: `|C₀e^{ts²/2}/Φ_b(bs)| ≤ e^{7 + 3B₀}·e^{Re(G(w)/t)}`. -/
theorem n77_m9_PhiS_wedge {μ s0 : ℝ} (h : n77_m9_Wh μ s0 x δ) (r : ℝ) :
    ‖n77_m9_PhiS x δ r‖ ≤ n77_m9_WK μ s0 * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re) := by
  have hpi := Real.pi_pos
  have hx0 := n77_m9_Wh_x0 h
  set w := I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) with hwdef
  rw [n77_m9_PhiS_eq hx0, ← hwdef]
  have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
  obtain ⟨hL, hR⟩ := n77_m9_w_halves x δ r
  rcases le_or_gt r 0 with hr | hr
  · have hwL := hL hr
    rw [← hwdef] at hwL
    have hb := n77_m9_Wleft h hρ
    simp only at hb
    rw [← hwL] at hb
    simp only [n77_m9_Gs, hr, ↓reduceIte, ← hwdef]
    exact hb
  · have hwR := hR hr.le
    rw [← hwdef] at hwR
    have hb := n77_m9_Wright h hρ
    simp only at hb
    rw [← hwR] at hb
    simp only [n77_m9_Gs, not_le.2 hr, ↓reduceIte, ← hwdef]
    exact hb

/-- `cos u ≥ cos m` for `|u| ≤ m ≤ π`. -/
lemma n77_m9_cos_ge {u m : ℝ} (hu : |u| ≤ m) (hm : m ≤ π) : Real.cos m ≤ Real.cos u := by
  rw [← Real.cos_abs u]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hm hu

/-- `sin u ≥ min(sin a, sin b)` for `u ∈ [a, b] ⊆ [0, π]` (concavity). -/
lemma n77_m9_sin_ge_min {a b u : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hu1 : a ≤ u) (hu2 : u ≤ b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin u := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  refine hc.ge_on_segment ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ ?_
  rw [segment_eq_Icc (hu1.trans hu2)]; exact ⟨hu1, hu2⟩

/-- **v276 Lemma P377 (2)**: for `0 < α_max, γ_max < 90°` and `0 < ε_max < 180°` there are
`C_Φ, x₀ > 0` such that for all `x` with `0 < |x| ≤ x₀` (`|t| = 2π|x|`), `|ε| ≤ ε_max`, every
admissible `(α, γ)` with `|α| ≤ α_max`, `|γ| ≤ γ_max`, `α + γ = ε` and every `s ∈ Γ_γ`,
`|C₀e^{ts²/2}/Φ_b(bs)| ≤ C_Φ·exp(Re(e^{−iθ}G(w))/|t|)`.

Scope: the contour is `s = r·e^{−iγ}` with `γ = ε/2 + δ`, `α = ε/2 − δ`, `δ > 0`; `1/Φ_b` is
`n34_e_iPhi` (product formulas off the real `x`-axis, Faddeev's integral on it); `θ = ε − 90°`.
The two regimes of the proof: `|ε| ≤ 60°` (Lemmas D, F of v16) and `60° < |ε| ≤ ε_max`
(Lemmas 1′, A, 2′ of v15 with `s₀ = min(½, sin ε_max)`).
[formalises: v276 Lemma P377 (2)] -/
theorem n77_m9_lemP377_two {αm γm εm : ℝ} (hαm : 0 < αm) (hαm' : αm < π / 2) (hγm : 0 < γm)
    (hγm' : γm < π / 2) (hεm : 0 < εm) (hεm' : εm < π) :
    ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
      ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm → ∀ r : ℝ,
        ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((cexp (-((arg x - π / 2 : ℝ) : ℂ) * I) *
          n77_m9_Gs x δ r).re / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  have hcα : 0 < Real.cos αm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαm'⟩
  have hcγ : 0 < Real.cos γm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγm'⟩
  have hsε : 0 < Real.sin εm := Real.sin_pos_of_pos_of_lt_pi hεm hεm'
  set c0 := min (Real.cos γm) (Real.cos αm / 2) with hc0
  set s0 := min (1 / 2) (Real.sin εm) with hs0
  set μ := min s0 (Real.cos αm) with hμ
  have hc0p : 0 < c0 := lt_min hcγ (by linarith)
  have hc01 : c0 ≤ 1 := (min_le_left _ _).trans (Real.cos_le_one _)
  have hs0p : 0 < s0 := lt_min (by norm_num) hsε
  have hμp : 0 < μ := lt_min hs0p hcα
  refine ⟨max (2 * Real.exp (1 + 63 * π)) (n77_m9_WK μ s0), min (c0 / 8) (s0 / 200),
    lt_max_of_lt_left (by positivity), lt_min (by positivity) (by positivity), ?_⟩
  intro x hx0 hxs hε δ hδ hα hγ r
  have hθ : (n77_m9_Gs x δ r / n62_s_t x).re = (cexp (-((arg x - π / 2 : ℝ) : ℂ) * I) *
      n77_m9_Gs x δ r).re / ‖n62_s_t x‖ := by
    rw [n62_s_re_div_t hx0, n62_s_norm_t, show 2 * (arg x / 2) = arg x by ring]
  rw [← hθ]
  have hE := (Real.exp_pos ((n77_m9_Gs x δ r / n62_s_t x).re)).le
  have hδ' : δ < π / 2 - |arg x / 2| := by
    have h1 := abs_le.1 hα; have h2 := abs_le.1 hγ
    rcases abs_cases (arg x / 2) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith
  have hcosα : Real.cos αm ≤ Real.cos (arg x / 2 - δ) := n77_m9_cos_ge hα (by linarith)
  have hcosγ : Real.cos γm ≤ Real.cos (arg x / 2 + δ) := n77_m9_cos_ge hγ (by linarith)
  rcases le_or_gt |arg x| (π / 3) with harg | harg
  · -- the cone
    have hcε : 1 / 2 ≤ Real.cos (arg x) := by
      rw [← Real.cos_pi_div_three]; exact n77_m9_cos_ge harg (by linarith)
    have hch : n77_m9_Ch c0 x δ := by
      refine ⟨⟨hc0p, hc01⟩, hx0, harg, hxs.trans (min_le_left _ _), hδ, hδ',
        (min_le_left _ _).trans hcosγ, ?_⟩
      calc c0 ≤ Real.cos αm / 2 := min_le_right _ _
        _ ≤ Real.cos (arg x / 2 - δ) * Real.cos (arg x) := by nlinarith
    exact (n77_m9_PhiS_cone hch r).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  · -- the wedge
    have hsin : s0 ≤ |Real.sin (arg x)| := by
      have habs : |Real.sin (arg x)| = Real.sin |arg x| := by
        rcases abs_cases (arg x) with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by
            linarith [abs_nonneg (arg x)]) (by linarith [Complex.arg_le_pi x]))
        · rw [h1, Real.sin_neg]
          exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
            (Complex.neg_pi_lt_arg x).le)
      rw [habs]
      have := n77_m9_sin_ge_min (a := π / 3) (b := εm) (by positivity) hεm'.le harg.le hε
      rw [Real.sin_pi_div_three] at this
      have h3 : (1 / 2 : ℝ) ≤ √3 / 2 := by
        have : (1 : ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
        linarith
      calc s0 ≤ min (√3 / 2) (Real.sin εm) := min_le_min h3 le_rfl
        _ ≤ _ := this
    have hn := norm_pos_iff.2 hx0
    have him : s0 * ‖x‖ ≤ |x.im| := by
      have e : |x.im| = ‖x‖ * |Real.sin (arg x)| := by
        rw [Complex.sin_arg, abs_div, abs_of_pos hn]; field_simp
      rw [e]; nlinarith
    have himne : x.im ≠ 0 := by
      intro h0; rw [h0, abs_zero] at him; nlinarith
    have hwh : n77_m9_Wh μ s0 x δ := by
      refine ⟨⟨hμp, min_le_left _ _, min_le_left _ _ |>.trans (by norm_num)⟩,
        ⟨himne, ?_, hδ, hδ', ?_⟩, hxs.trans (min_le_right _ _), him,
        (min_le_right _ _).trans hcosα⟩
      · refine hxs.trans ((min_le_right _ _).trans ?_)
        have : s0 ≤ 1 / 2 := min_le_left _ _
        linarith
      · exact lt_of_le_of_lt hα hαm'
    exact (n77_m9_PhiS_wedge hwh r).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)

end MockTheta.N77
