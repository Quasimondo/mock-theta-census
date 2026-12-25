module

public import MockTheta.N67CThm19
public import MockTheta.N74NT124
public import MockTheta.N74FCor13
import Mathlib.Tactic

/-!
# v115 Corollary 11, v118 Corollary 12, v120 Corollary 13, v121 Corollary 14: the classes

The four corollaries end with "so none of these functions is a weakly holomorphic modular form,
a mock modular form, a false or partial theta function, or a finite sum of products of these".
Their growth statements are proved (`N74.n74_f_cor12`, `N74.n74_f_cor13`, `N74.n74_n_cor14`;
for Corollary 11 the conclusion is that of Corollary 14, proved without Observation M22). Here the
classes are added, through the Lemma of v28 (`N67.n67_c_lemma`), with the classes defined at the
cusp `0` of the local variable `x`, `p = −e^{πix}` (the cusp `p = −1`):

* `n77_gg_mg_of_n67`: modular growth in the sense of v28 §1 (`n67_c_modGrowth`) implies modular
  growth in the sense of v121 §2 (`n74_d_modGrowth`, with `D/2` in place of `D`);
* `n77_gg_not_mixed`: a function without modular growth (v121) is not in `n67_c_Mixed`;
* `n77_gg_cor11`, `n77_gg_cor12`, `n77_gg_cor13`, `n77_gg_cor14` (tagged).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N67 MockTheta.N74 MockTheta.V118C MockTheta.V189

/-- Modular growth at `0` in the sense of v28 §1 implies it in the sense of v121 §2. -/
theorem n77_gg_mg_of_n67 {f : ℂ → ℂ} (hf : n67_c_modGrowth f) : n74_d_modGrowth f := by
  obtain ⟨D, -, hD⟩ := hf
  have hpi := Real.pi_pos
  refine ⟨D / 2, fun δ hδ ↦ ?_⟩
  set ε := min δ (π / 4) with hεdef
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hε2 : ε < π / 2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C, B, h⟩ := hD ε hε hε2
  refine ⟨C, B, 1, one_pos, fun x hx h1 h2 hr ↦ ?_⟩
  have hx' : x ∈ n67_c_cone ε := by
    refine ⟨hx, ?_, ?_, hr⟩
    · rcases le_total δ (π / 4) with hd | hd
      · rw [hεdef, min_eq_left hd]; exact h1
      · rw [hεdef, min_eq_right hd]; linarith
    · rcases le_total δ (π / 4) with hd | hd
      · rw [hεdef, min_eq_left hd]; exact h2
      · rw [hεdef, min_eq_right hd]; linarith
  have hb := h x hx'
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have heq : D * Real.sin (arg x) / ‖x‖ = 2 * (D / 2) * x.im / ‖x‖ ^ 2 := by
    rw [← Complex.norm_mul_sin_arg x]; field_simp
  rwa [heq] at hb

/-- A function without modular growth at the cusp (v121 §2) is not a finite sum of products of
weakly holomorphic modular forms, mock modular forms and false theta functions (classes of the
Lemma of v28, defined at the cusp `0` of `x`). -/
theorem n77_gg_not_mixed {f : ℂ → ℂ} (hf : ¬ n74_d_modGrowth f) : ¬ n67_c_Mixed f :=
  fun h ↦ hf (n77_gg_mg_of_n67 (n67_c_lemma h))

/-- Modular growth (v121 §2) is preserved by `f ↦ −f`. -/
theorem n77_gg_mg_neg {f : ℂ → ℂ} (hf : n74_d_modGrowth f) : n74_d_modGrowth fun x ↦ -f x := by
  obtain ⟨D, hD⟩ := hf
  refine ⟨D, fun δ hδ ↦ ?_⟩
  obtain ⟨C, B, r, hr, h⟩ := hD δ hδ
  exact ⟨C, B, r, hr, fun x hx h1 h2 h3 ↦ by rw [norm_neg]; exact h x hx h1 h2 h3⟩

/-- **v121 Corollary 14.** The functions `S₊ = G(1)`, `S₋ = −G(−1)`, `G′(1)`, `G′(−1)` of `p` on
the unit disc do not have modular growth at the cusp `p = −1`; so none of them is a weakly
holomorphic modular form, a mock modular form in the sense of the Lemma of v28, a false or partial
theta function, or a finite sum of products of these, of any weight and level.

Scope: as `N74.n74_n_cor14` (the variable `x`, `p = −e^{πix}`, modular growth `n74_d_modGrowth`);
the classes are those of the Lemma of v28 (`N67.n67_c_Mixed`), defined through their behaviour at
the cusp `0` of `x`, with weight, cusp width and multiplier arbitrary. Not formalised: that every
form of the text's classes (in the variable `X` with `p = e(X)`) has this behaviour at `X = ½`.
[formalises: v121 Corollary 14 (with the classes defined at the cusp p = −1)] -/
theorem n77_gg_cor14 :
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_G 1 (n74_d_p x))) ∧
    (¬ n74_d_modGrowth (fun x ↦ -n74_d_G (-1) (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ -n74_d_G (-1) (n74_d_p x))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_Gp 1 (n74_d_p x))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_Gp (-1) (n74_d_p x))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n74_n_cor14
  exact ⟨⟨h1, n77_gg_not_mixed h1⟩, ⟨h2, n77_gg_not_mixed h2⟩, ⟨h3, n77_gg_not_mixed h3⟩,
    ⟨h4, n77_gg_not_mixed h4⟩⟩

/-- **v115 Corollary 11.** None of `G′(1)`, `G′(−1)`, `G(1)`, `G(−1)` (as functions of `x`,
`p = −e^{πix}`) has modular growth at the cusp `p = −1`; so none of them is a weakly holomorphic
modular form, a mock modular form in the sense of the Lemma of v28, a false or partial theta
function, or a finite sum of products of these, for any weight, level and multiplier system.

Scope: the text derives this from the law of Observation M22 (iv), (v) (its hypothesis); here the
conclusion is proved without it, from Theorem 124 of v121 and Lemma P101 (`N74.n74_n_cor14`), so
the implication of the text holds a fortiori. The classes are those of `N67.n67_c_Mixed`, defined
at the cusp `0` of `x`. Not formalised: that every form of the text's classes has this behaviour
at that cusp, and the clause "in particular" (Hecke-type double sums over cones with rational
data and Appell–Lerch sums divided by modular forms lie in the classes).
[formalises: v115 Corollary 11 (with the classes at p = −1, without the clause in particular)] -/
theorem n77_gg_cor11 :
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_G 1 (n74_d_p x))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_G (-1) (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_G (-1) (n74_d_p x))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_Gp 1 (n74_d_p x))) ∧
    (¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) ∧
      ¬ n67_c_Mixed (fun x ↦ n74_d_Gp (-1) (n74_d_p x))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n77_gg_cor14
  have h2' : ¬ n74_d_modGrowth (fun x ↦ n74_d_G (-1) (n74_d_p x)) := fun h ↦
    h2.1 (n77_gg_mg_neg h)
  exact ⟨h1, ⟨h2', n77_gg_not_mixed h2'⟩, h3, h4⟩

/-- **v118 Corollary 12.** Let `n` be an integer. (i) On every sector `ε₁ ≤ arg x ≤ arctan ½`:
`max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`, and the sum of the moduli of
`ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` is at least `(2√2/κ)·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`. (ii) At
`p = −p₀`: `|B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2`. (iii) The four functions
`ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` do not all have modular growth at the cusp `p = −1`, so they are
not all in the classes of the Lemma of v28 (finite sums of products included).

Scope: (i), (ii) and the growth statement of (iii) are `N74.n74_f_cor12`; the classes are those of
`N67.n67_c_Mixed`, defined at the cusp `0` of `x` (`p = −e^{πix}`). Not formalised: that every form
of the text's classes has this behaviour at that cusp.
[formalises: v118 Corollary 12 (i, ii and iii with the classes defined at the cusp p = −1)] -/
theorem n77_gg_cor12 (n : ℤ) :
    (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        max ‖cB x (((n : ℝ) + 1) / 2)‖ ‖cB x (((n : ℝ) + 2) / 2)‖ ∧
      2 * √2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖ +
          ‖cω (n74_d_p x) (n74_d_p x ^ (n + 2))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 2)))‖) ∧
    (∀ x : ℂ, 0 < x.im → ‖cB x (((n : ℝ) + 1) / 2)‖ ≤
      (‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ +
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖) / √2) ∧
    ¬ (n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 2))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 2))))) ∧
    ¬ (n67_c_Mixed (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      n67_c_Mixed (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
      n67_c_Mixed (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 2))) ∧
      n67_c_Mixed (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 2))))) := by
  obtain ⟨h1, h2, h3⟩ := n74_f_cor12 n
  refine ⟨h1, h2, h3, fun ⟨a, b, c, d⟩ ↦ h3 ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    exact n77_gg_mg_of_n67 (n67_c_lemma ‹_›)

/-- **v120 Corollary 13.** Let `0 < ε₁ ≤ arg x ≤ arctan ½`, `x → 0`, `c` real and `n` an
integer. Then (i) `W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`; (ii) `W(i·Q^c) =
κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) + i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)·(1 + O(|t|))`;
(iii) `ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·(1 + O(|t|))`, `s = (−1)^{n+1}`,
so each of `ω₀(p^{n+1})`, `ω₀(−p^{n+1})` lacks modular growth at `p = −1` and is not a modular
form, a mock modular form, a false theta function or a finite sum of products of such.

Scope: (i), (ii) and the growth statement of (iii) are `N74.n74_f_cor13` (errors uniform on
`ε₁ ≤ arg x ≤ arctan ½`); the classes are those of `N67.n67_c_Mixed`, defined at the cusp `0` of
`x` (`p = −e^{πix}`). Not formalised: that every form of the text's classes has this behaviour.
[formalises: v120 Corollary 13 (i, ii and iii with the classes defined at the cusp p = −1)] -/
theorem n77_gg_cor13 :
    (∀ (c : ℝ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        C * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
    (∀ (n : ℤ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ n : ℤ, (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
        ¬ n67_c_Mixed (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1)))) ∧
      (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
        ¬ n67_c_Mixed (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))))) := by
  obtain ⟨h1, h2, h3⟩ := n74_f_cor13
  exact ⟨h1, h2, fun n ↦ ⟨⟨(h3 n).1, n77_gg_not_mixed (h3 n).1⟩,
    ⟨(h3 n).2, n77_gg_not_mixed (h3 n).2⟩⟩⟩

end MockTheta.N77
