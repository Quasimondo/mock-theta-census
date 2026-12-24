module

public import MockTheta.N62UThm19
public import MockTheta.N53VVol
import Mathlib.Tactic

/-!
# v28 Theorem 19 (c): no modular growth at `0`

Notation of `MockTheta.N62UThm19`: `ψ₁* = n21_F q (−1)`, `ψ₀* = q·n21_F q (−q)`,
`f₁* = n21_Fc q (−1)`, `f₀* = n21_Fc q (−q⁻¹)` at `q = e(x)`, `x = r·e^{iε}`.

* `n66_modGrowth g`: modular growth at `0` in the cone `0 < arg x ≤ ε₀`: `|g(x)| ≤ C·e^{D·Im(−1/x)}`
  (`Im(−1/x) = sin ε/r` on the ray `x = r·e^{iε}`) for `0 < arg x ≤ ε₀`, `0 < |x| ≤ r₀`;
* `n66_not_bound`: a function with `|g| ~ A·(2πr)^{−1/2}·e^{λ/(2πr)}` as `r → 0⁺` is not
  `O(e^{c/r})` when `c < λ/(2π)`;
* `n66_thm19c` (tagged): none of `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*` has modular growth at `0`
  (Theorem 19 (a), (b) on a ray `ε` so small that `λⱼ(ε) > 2πD·sin ε`; `Cl₂(π/3) ≥ 1 > 0`).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N66

open MockTheta.N21 MockTheta.N62 MockTheta.V189 MockTheta.N53

/-- **Modular growth at `0`** in a cone `0 < arg x ≤ ε₀`: there are `C`, `D` with
`|g(x)| ≤ C·e^{D·Im(−1/x)}` for `x = r·e^{iε}`, `0 < ε ≤ ε₀`, `0 < r ≤ r₀`
(`Im(−1/x) = sin ε/r`). -/
def n66_modGrowth (g : ℂ → ℂ) : Prop :=
  ∃ C D ε₀ r₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ ∀ ε r : ℝ, 0 < ε → ε ≤ ε₀ → 0 < r → r ≤ r₀ →
    ‖g (r * cexp (ε * I))‖ ≤ C * Real.exp (D * Real.sin ε / r)

/-- If `g(r)/(A·(2πr)^{−1/2}·e^{λ/(2πr)}) → 1` as `r → 0⁺` (`A > 0`) and `c < λ/(2π)`, then
`g(r) ≤ C·e^{c/r}` fails for arbitrarily small `r`. -/
theorem n66_not_bound {g : ℝ → ℝ} {A lam c : ℝ} (hA : 0 < A)
    (hlim : Tendsto (fun r : ℝ ↦ g r / (A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
      Real.exp (lam / (2 * π * r)))) (𝓝[>] 0) (𝓝 1))
    (hc : c < lam / (2 * π)) (C : ℝ) : ¬ ∀ᶠ r in 𝓝[>] 0, g r ≤ C * Real.exp (c / r) := by
  intro hb
  have hpi := Real.pi_pos
  set a := lam / (2 * π) - c
  have ha : 0 < a := by simp only [a]; linarith
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < g r / (A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
      Real.exp (lam / (2 * π * r))) := hlim.eventually (lt_mem_nhds (by norm_num))
  set m := min (1 / (2 * π)) (A * a / (2 * (|C| + 1)))
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < m :=
    (nhdsWithin_le_nhds (s := Ioi 0)) (gt_mem_nhds hm)
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr0⟩ := ((h1.and (hb.and h2)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have hrp : 1 ≤ (2 * π * r) ^ (-(1 / 2) : ℝ) := by
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) _ (by norm_num)
    have : r ≤ 1 / (2 * π) := hr3.le.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set P := A * (2 * π * r) ^ (-(1 / 2) : ℝ) * Real.exp (lam / (2 * π * r))
  have hP : 0 < P := by positivity
  rw [lt_div_iff₀ hP] at hr1
  -- `P/2 > C·e^{c/r}`
  have he : Real.exp (lam / (2 * π * r)) = Real.exp (a / r) * Real.exp (c / r) := by
    rw [← Real.exp_add]; congr 1; simp only [a]; field_simp; ring
  have hea : a / r ≤ Real.exp (a / r) := by linarith [Real.add_one_le_exp (a / r)]
  have hrm : r ≤ A * a / (2 * (|C| + 1)) := hr3.le.trans (min_le_right _ _)
  have hk : |C| + 1 ≤ A / 2 * (a / r) := by
    rw [le_div_iff₀ (by positivity)] at hrm
    rw [show A / 2 * (a / r) = A * a / (2 * r) by field_simp]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hec := Real.exp_pos (c / r)
  have k1 : (|C| + 1) * Real.exp (c / r) ≤ P / 2 := by
    simp only [P]; rw [he]
    have : A / 2 * Real.exp (a / r) ≤ A / 2 * ((2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp (a / r)) := by
      gcongr; nlinarith [Real.exp_pos (a / r)]
    nlinarith [mul_le_mul_of_nonneg_right hk hec.le,
      mul_le_mul_of_nonneg_left hea (by positivity : (0 : ℝ) ≤ A / 2)]
  have : C * Real.exp (c / r) < (|C| + 1) * Real.exp (c / r) := by
    have := le_abs_self C; nlinarith
  linarith

/-- A ray `ε ∈ (0, ε₁]` on which `Cl₂(π/3)·cos ε − (7π²/3 + 2πD)·sin ε > 0`. -/
lemma n66_good_ray (D : ℝ) {ε₁ : ℝ} (h1 : 0 < ε₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧
      2 * π * D * Real.sin ε < Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε := by
  set f : ℝ → ℝ := fun ε ↦ Cl2 (π / 3) * Real.cos ε - (7 * π ^ 2 / 3 + 2 * π * D) * Real.sin ε
  have hf : Continuous f := by fun_prop
  have h0 : 0 < f 0 := by simp only [f, Real.cos_zero, Real.sin_zero]; linarith [n53_vv_Cl2_pos]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds h0))
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₁ := nhdsWithin_le_nhds (gt_mem_nhds h1)
  obtain ⟨ε, ⟨hf1, hε1⟩, hε0⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε0, hε1.le, ?_⟩
  simp only [f] at hf1; linarith

/-- **v28 Theorem 19 (c), the growth statement**: none of `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*` (as
functions of `x`, `q = e(x)`) has modular growth at `0`: there are no `C`, `D`, `ε₀`, `r₀` with
`|f(x)| ≤ C·e^{D·Im(−1/x)}` for all `0 < arg x ≤ ε₀`, `0 < |x| ≤ r₀`.

Scope: the growth statement of (c) and its proof (limsup `|t|·log|f| = λⱼ(ε) → Cl₂ > 0`
against `2πD·sin ε → 0`), with modular growth stated in the cone `0 < arg x ≤ ε₀` as in the
proof. Not formalised: the conclusion that none of the four functions is a weakly holomorphic
modular form, mock modular form, false theta function or mixed mock modular form, which needs
the Lemma of v28 §1 (those have modular growth).
[formalises: v28 Theorem 19 (c, the growth statement)] -/
theorem n66_thm19c :
    ¬ n66_modGrowth (fun x ↦ n21_F (qOf x) (-1)) ∧
    ¬ n66_modGrowth (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
    ¬ n66_modGrowth (fun x ↦ n21_Fc (qOf x) (-1)) ∧
    ¬ n66_modGrowth (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  -- the common argument
  have key : ∀ (g : ℂ → ℂ) (κ : ℝ), κ ≤ 7 * π ^ 2 / 3 →
      (∀ ε : ℝ, 0 < ε → ε ≤ π / 72 → ∃ A' : ℝ, 0 < A' ∧
        Tendsto (fun r : ℝ ↦ ‖g (r * cexp (ε * I))‖ / (A' * (2 * π * r) ^ (-(1 / 2) : ℝ) *
          Real.exp ((Cl2 (π / 3) * Real.cos ε - κ * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1)) → ¬ n66_modGrowth g := by
    rintro g κ hκ hT ⟨C, D, ε₀, r₀, hε₀, hr₀, hb⟩
    obtain ⟨ε, hε, hε1, hgood⟩ := n66_good_ray D (lt_min hε₀ (by positivity : 0 < π / 72))
    obtain ⟨A', hA', hlim⟩ := hT ε hε (hε1.trans (min_le_right _ _))
    have hs : 0 ≤ Real.sin ε :=
      Real.sin_nonneg_of_nonneg_of_le_pi hε.le (by linarith [hε1.trans (min_le_right _ _)])
    refine n66_not_bound (g := fun r ↦ ‖g (r * cexp (ε * I))‖) hA' hlim
      (c := D * Real.sin ε) ?_ C ?_
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr₀)] with r hr hr'
      exact hb ε r hε (hε1.trans (min_le_left _ _)) hr hr'.le
  have hT := fun ε (h0 : 0 < ε) ↦ n62_u_thm19 h0
  refine ⟨key _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦ ⟨n62_A, hA, ((hT ε h0).1
      (h1.trans (by linarith))).1⟩, key _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦
      ⟨n62_A, hA, ((hT ε h0).1 (h1.trans (by linarith))).2⟩, key _ (7 * π ^ 2 / 3) le_rfl
      fun ε h0 h1 ↦ ⟨2 * n62_A, by positivity, ?_⟩, key _ (7 * π ^ 2 / 3) le_rfl
      fun ε h0 h1 ↦ ⟨2 * n62_A, by positivity, ?_⟩⟩
  · simpa [mul_assoc] using ((hT ε h0).2 h1).1
  · simpa [mul_assoc] using ((hT ε h0).2 h1).2

end MockTheta.N66
