module

public import MockTheta.N77KTgrow
public import MockTheta.N77CP362
public import MockTheta.N77CP363
public import MockTheta.N77CP364b
public import MockTheta.N77CP364c
public import MockTheta.N77JT302
import Mathlib.Tactic

/-!
# v267 Theorem 299, v268 Theorem 300, v269 Theorem 301, v270 Theorem 302: both forms

The theorems were formalised in the second ("equivalently") form
`|I((a − 1)/b) − n67_u_M a W₀ x| ≤ C·|x|·|n67_u_M a W₀ x|` (`n77_c_thm299` etc.). With
`n77_kk_first` (`T_g = e^{t/6}·T_grow`, `MockTheta.N77KTgrow`) the first form
`|G − T_grow| ≤ C·|x|·|T_grow|`, `G = −i·P·e^{−πia}·I((a−1)/b)` and `T_grow` the closed form of
v267 §0 (`n77_kk_Tgrow`), follows; here both forms are stated together, with one `C` and `x₁`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N67 MockTheta.N76

/-- Adding the first form to a theorem in the second form, on a set `A` of `a` and angles
`lo a ≤ arg x ≤ hi a` inside `[0, 90°]`. -/
theorem n77_kk_lift {A : Set ℝ} {lo hi : ℝ → ℝ} (Wf : ℝ → ℂ)
    (hg : ∀ a ∈ A, n77_kk_good a (Wf a)) (hlo : ∀ a ∈ A, 0 ≤ lo a)
    (hhi : ∀ a ∈ A, hi a ≤ π / 2)
    (h : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ A, ∀ x : ℂ, x ≠ 0 → lo a ≤ arg x → arg x ≤ hi a →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (Wf a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (Wf a) x‖) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ A, ∀ x : ℂ, x ≠ 0 → lo a ≤ arg x → arg x ≤ hi a →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (Wf a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (Wf a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (Wf a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (Wf a) x‖ := by
  obtain ⟨C, x₁, hx₁, h⟩ := h
  refine ⟨max C (2 * |C| + 3), min x₁ (1 / 4), lt_min hx₁ (by norm_num),
    fun a ha x hx0 h0 h1 hxx δ hδ hδ3 ↦ ?_⟩
  have hxn := norm_nonneg x
  have h2 := h a ha x hx0 h0 h1 (hxx.trans (min_le_left _ _)) δ hδ hδ3
  refine ⟨h2.trans ?_, (n77_kk_first (hg a ha) hx0 ((hlo a ha).trans h0) (h1.trans (hhi a ha))
    (hxx.trans (min_le_right _ _)) h2).trans ?_⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- `W₀ = n46_W a` satisfies the hypotheses on `[lo, hi] ⊆ (0, 1)`. -/
lemma n77_kk_good_Icc {lo hi : ℝ} (h0 : 0 < lo) (h1 : hi < 1) :
    ∀ a ∈ Icc lo hi, n77_kk_good a (n46_W a) := fun a ha ↦
  n77_kk_good_W (by linarith [ha.1]) (by linarith [ha.2])

/-- **Theorem 299** of v267. Uniformly for `0.30 ≤ a ≤ 0.95`, `0 ≤ arg x ≤ 60°`,
`0 < |x| ≤ x₁`: `|G/T_grow − 1| ≤ C|x|`, equivalently
`I((a − 1)/b) = (2πb)^{−1}·(2πt/(−V″(w₀)))^{1/2}·e^{V(w₀)/t}·(1 + O(|x|))`.

Scope: `G = −i·P·e^{−πia}·I((a−1)/b)` with `P = n33_P x`, `I = n29_FI δ x` for every line angle
`0 < δ < π/3`, `T_grow = n77_kk_Tgrow a W₀ x`, `W₀ = n46_W a`; the first form as
`|G − T_grow| ≤ C|x||T_grow|`; the second form as `n77_c_thm299` (whose Lemma P362 is for a
contour of our own). Supersedes `n77_c_thm299`.
[formalises: v267 Theorem 299] -/
theorem n77_kk_thm299 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖ :=
  n77_kk_lift (lo := fun _ ↦ 0) (hi := fun _ ↦ π / 3) n46_W
    (n77_kk_good_Icc (by norm_num) (by norm_num)) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by linarith [Real.pi_pos]) n77_c_thm299

/-- **Theorem 300** of v268. Uniformly for `0.05 ≤ a ≤ 0.30`, `0 ≤ arg x ≤ ε₁(a)` (the staircase
`15°, 20°, 30°, 40°, 50°`, `n76_h_eps1`): `|G/T_grow − 1| ≤ C|x|` and the second form.

Scope: as for `n77_kk_thm299`; the second form is `n77_c_thm300`. Supersedes `n77_c_thm300`.
[formalises: v268 Theorem 300] -/
theorem n77_kk_thm300 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ n76_h_eps1 a → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖ :=
  n77_kk_lift (lo := fun _ ↦ 0) (hi := n76_h_eps1) n46_W
    (n77_kk_good_Icc (by norm_num) (by norm_num)) (fun _ _ ↦ le_rfl)
    (fun a _ ↦ (n76_h_eps1_le a).trans (by linarith [Real.pi_pos])) n77_c_thm300

/-- **Theorem 301 (a)** of v269. Uniformly for `0.05 ≤ a ≤ 0.30`, `15° ≤ arg x ≤ 60°`:
`|G/T_grow − 1| ≤ C|x|` and the second form.

Scope: as for `n77_kk_thm299`; the second form is `n77_c_thm301a`. Supersedes `n77_c_thm301a`.
[formalises: v269 Theorem 301 (a)] -/
theorem n77_kk_thm301a :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → π / 12 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖ :=
  n77_kk_lift (lo := fun _ ↦ π / 12) (hi := fun _ ↦ π / 3) n46_W
    (n77_kk_good_Icc (by norm_num) (by norm_num)) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by linarith [Real.pi_pos]) n77_c_thm301a

/-- **Theorem 301 (b)** of v269. Uniformly for `0.95 ≤ a ≤ 0.99`, `0 ≤ arg x ≤ 60°`:
`|G/T_grow − 1| ≤ C|x|` and the second form.

Scope: as for `n77_kk_thm299`; the second form is `n77_c_thm301b`. Supersedes `n77_c_thm301b`.
[formalises: v269 Theorem 301 (b)] -/
theorem n77_kk_thm301b :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖ :=
  n77_kk_lift (lo := fun _ ↦ 0) (hi := fun _ ↦ π / 3) n46_W
    (n77_kk_good_Icc (by norm_num) (by norm_num)) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by linarith [Real.pi_pos]) n77_c_thm301b

/-- **Theorem 301** of v269: (a) `n77_kk_thm301a`, (b) `n77_kk_thm301b`, and with Theorems 299
and 300 the bound `|G/T_grow − 1| ≤ C|x|` (and the second form) for all `0.05 ≤ a ≤ 0.99`,
`0 ≤ arg x ≤ 60°`.

Scope: as for `n77_kk_thm299`; the last part from `n77_c_thm301`. Supersedes `n77_c_thm301`.
[formalises: v269 Theorem 301] -/
theorem n77_kk_thm301 :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → π / 12 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖) :=
  ⟨n77_kk_thm301a, n77_kk_thm301b,
    n77_kk_lift (lo := fun _ ↦ 0) (hi := fun _ ↦ π / 3) n46_W
      (n77_kk_good_Icc (by norm_num) (by norm_num)) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by linarith [Real.pi_pos]) n77_c_thm301⟩

/-- **Theorem 302** of v270. Uniformly for `0.95 ≤ a ≤ 1`, `0 ≤ arg x ≤ 60°`, `0 < |x| ≤ x₁`:
`|G/T_grow − 1| ≤ C|x|` (and the second form), with the analytic branch `W₀` (`W₀(1) = 1/φ`).

Scope: as for `n77_kk_thm299` with `W₀ = n76_h_W1 a`; the second form is `n77_jj_thm302`.
Supersedes `n77_jj_thm302`.
[formalises: v270 Theorem 302] -/
theorem n77_kk_thm302 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n76_h_W1 a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n76_h_W1 a) x‖ :=
  n77_kk_lift (lo := fun _ ↦ 0) (hi := fun _ ↦ π / 3) n76_h_W1
    (fun _ ha ↦ n77_kk_good_W1 ha.1 ha.2) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by linarith [Real.pi_pos]) n77_jj_thm302

end MockTheta.N77
