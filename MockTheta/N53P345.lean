module

public import MockTheta.N50P345
public import MockTheta.N49B
import Mathlib.Tactic

/-!
# v256 Lemma P345 in the variable `w = 2πby`

Real `x > 0`, `b = √x`, `t = −2πix`, `X = 1/x`, `I(u) = n29_FI δ x u`, `J(u) = n29_FJ δ x u`
along `L = e^{−iδ}ℝ` (`0 < δ < π/2`), `Ψ = n29_Psi x (n29_c x)` the continuation of `1/Φ_b`,
`σ(s) = e^s/(1 + e^s)` (`N45.n45_sigma`), `Q_a(w) = −w²/2 − 2πiaw`, and

  `f(w) = (2πb)^{−1}·e^{Q_a(w)/t}·Ψ(w/(2πb))`  (`n53_p345_f`),

which is `(2πb)^{−1}·e^{Q_a(w)/t − Λ(w)}` on the strip `|Im w| < π` (`n53_p345_f_strip`,
`Λ(w) = fadInt x w (1/2)`, for `x ≤ 1`).

* `n53_p345_w`: `J(a/b) − I(a/b) = −∫_L f(w)·σ(Xw) dw`, the line `L` parametrised by
  `w = s·e^{−iδ}`, `s ∈ ℝ`; from `N50.n50_lemmaP345` by the substitution `w = 2πb·y`;
* `n53_p345` (tagged): both forms.
-/

@[expose] public section

open Complex MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N50

/-- `f(w) = (2πb)^{−1}·e^{Q_a(w)/t}·Ψ(w/(2πb))`, `Q_a(w) = −w²/2 − 2πiaw`, `t = −2πix`. -/
def n53_p345_f (x a : ℝ) (w : ℂ) : ℂ :=
  (2 * π * z9_b x)⁻¹ * cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
    n29_Psi x (n29_c x) (w / (2 * π * z9_b x))

/-- On the strip, `f(w) = (2πb)^{−1}·e^{Q_a(w)/t − Λ(w)}` (for `x ≤ 1`, where `n29_c x = ½`). -/
lemma n53_p345_f_strip {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (a : ℝ) {w : ℂ} (hw : |w.im| < π) :
    n53_p345_f x a w = (2 * π * z9_b x)⁻¹ *
      cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x) - fadInt x w (1 / 2)) := by
  have hc : n29_c (x : ℂ) = 1 / 2 := by
    rw [n29_c]
    have : (((x : ℝ) : ℂ)⁻¹).re = x⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [this, min_eq_left (by rw [le_inv_comm₀ one_pos hx, inv_one]; exact hx1)]
  rw [n53_p345_f, hc, n49_Psi_strip (by simpa using hx) hw, mul_assoc, ← Complex.exp_add,
    ← sub_eq_add_neg]

lemma n53_p345_pt {x : ℝ} (hx : 0 < x) (δ a r : ℝ) :
    n53_p345_f x a ((2 * π * Real.sqrt x * r : ℝ) * cexp (-(δ * I))) *
        N45.n45_sigma (((x⁻¹ : ℝ) : ℂ) * ((2 * π * Real.sqrt x * r : ℝ) * cexp (-(δ * I)))) *
        cexp (-(δ * I)) =
      (2 * π * Real.sqrt x)⁻¹ * (n29_gI x (n29_c x) δ (a / z9_b x) r *
        N45.n45_sigma (2 * π * (r * cexp (-(δ * I))) / z9_b x)) := by
  have hb := n29_b_real hx
  have hβ : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hβ0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hβ2 : (Real.sqrt x : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  rw [n53_p345_f, n29_gI, hb]
  generalize cexp (-(δ * I)) = e
  have h1 : ((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e / (2 * π * (Real.sqrt x : ℂ)) = r * e := by
    push_cast; field_simp
  have h2 : ((x⁻¹ : ℝ) : ℂ) * (((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e) =
      2 * π * (r * e) / (Real.sqrt x : ℂ) := by
    push_cast; field_simp; rw [hβ2]
  have h3 : (-((((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e) ^ 2 / 2) -
      2 * π * I * a * (((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e)) / (-2 * π * I * x) =
      -(π * I * (r * e) ^ 2) + 2 * π * (a / (Real.sqrt x : ℂ)) * (r * e) := by
    push_cast
    field_simp
    rw [← hβ2]
    ring_nf
    rw [I_sq]
    ring
  rw [h1, h2, h3]
  push_cast
  ring

/-- **v256 Lemma P345 in `w`**: `J(a/b) − I(a/b) = −∫_L f(w)·σ(Xw) dw`, `X = 1/x`, with `L`
parametrised by `w = s·e^{−iδ}`. -/
theorem n53_p345_w {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (a : ℝ) :
    n29_FJ δ x (a / z9_b x) - n29_FI δ x (a / z9_b x) =
      -∫ s : ℝ, n53_p345_f x a (s * cexp (-(δ * I))) *
        N45.n45_sigma (((x⁻¹ : ℝ) : ℂ) * (s * cexp (-(δ * I)))) * cexp (-(δ * I)) := by
  have hb := n29_b_real hx
  have hβ : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hpi := Real.pi_pos
  have hk : 0 < 2 * π * Real.sqrt x := by positivity
  have hP := n50_lemmaP345 hx hδ0 hδ (a / Real.sqrt x)
  have hu : ((a / Real.sqrt x : ℝ) : ℂ) = (a : ℂ) / z9_b x := by rw [hb]; push_cast; ring
  rw [hu] at hP
  rw [hP]
  congr 1
  set G : ℝ → ℂ := fun s ↦ n53_p345_f x a (s * cexp (-(δ * I))) *
    N45.n45_sigma (((x⁻¹ : ℝ) : ℂ) * (s * cexp (-(δ * I)))) * cexp (-(δ * I)) with hG
  have hc := Measure.integral_comp_mul_left G (2 * π * Real.sqrt x)
  have hpt : ∀ r : ℝ, G (2 * π * Real.sqrt x * r) = (2 * π * Real.sqrt x)⁻¹ *
      (n29_gI x (n29_c x) δ (a / z9_b x) r *
        N45.n45_sigma (2 * π * (r * cexp (-(δ * I))) / z9_b x)) := fun r ↦ by
    simp only [hG]
    have := n53_p345_pt hx δ a r
    push_cast at this ⊢
    rw [← this]
  simp only [hpt] at hc
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hk)] at hc
  have hk' : ((2 * π * Real.sqrt x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Complex.real_smul] at hc
  have hc' : ((2 * π * Real.sqrt x : ℝ) : ℂ)⁻¹ * ∫ r, n29_gI x (n29_c x) δ (a / z9_b x) r *
      N45.n45_sigma (2 * π * (r * cexp (-(δ * I))) / z9_b x) =
      ((2 * π * Real.sqrt x : ℝ) : ℂ)⁻¹ * ∫ s, G s := by
    rw [← Complex.ofReal_inv]
    push_cast at hc ⊢
    exact hc
  exact mul_right_injective₀ (inv_ne_zero hk') hc'

/-- For `a = c/X`, `x = 1/X`: `Q_a(w)/t = −w²/(2t) + c·w`. -/
lemma n53_p345_Q {X : ℝ} (hX : X ≠ 0) (c : ℝ) (w : ℂ) :
    (-(w ^ 2 / 2) - 2 * π * I * ((c / X : ℝ) : ℂ) * w) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) =
      -(w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))) + c * w := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp
  ring

/-- **v256 Lemma P345**: for real `x > 0` and real `a` (the text: `0 < a < 1`),
`J(a/b) − I(a/b) = −∫_L g_u(y)·e^{2πy/b}/(1 + e^{2πy/b}) dy` (`u = a/b`), and in `w = 2πby`,
with `f(w) = (2πb)^{−1}e^{Q_a(w)/t}Ψ(w/(2πb))` (`= (2πb)^{−1}e^{Q_a(w)/t − Λ(w)}` on the strip),
`J − I = −∫_L f(w)·σ(Xw) dw`, `σ(s) = e^s/(1 + e^s)`, `X = 1/x`; for `a = c/X`,
`Q_a(w)/t = −w²/(2t) + c·w` (`n53_p345_Q`, a separate lemma since `a` is general here).

[formalises: v256 Lemma P345]

Scope: `I = n29_FI δ x`, `J = n29_FJ δ x` along `e^{−iδ}ℝ` (any `0 < δ < π/2`), `Ψ = n29_Psi`
the continuation of `1/Φ_b` (the text writes `e^{−Λ(w)}`; the two agree on `|Im w| < π` for
`x ≤ 1`, `n53_p345_f_strip`); the `y`-line is `y = r·e^{−iδ}`, the `w`-line `w = s·e^{−iδ}`.
Every real `a` (the text: `0 < a < 1`). -/
theorem n53_p345 {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (a : ℝ) :
    n29_FJ δ x (a / z9_b x) - n29_FI δ x (a / z9_b x) = -∫ r : ℝ,
        n29_gI x (n29_c x) δ (a / z9_b x) r *
          N45.n45_sigma (2 * π * (r * cexp (-(δ * I))) / z9_b x) ∧
    n29_FJ δ x (a / z9_b x) - n29_FI δ x (a / z9_b x) =
      -∫ s : ℝ, n53_p345_f x a (s * cexp (-(δ * I))) *
        N45.n45_sigma (((x⁻¹ : ℝ) : ℂ) * (s * cexp (-(δ * I)))) * cexp (-(δ * I)) := by
  refine ⟨?_, n53_p345_w hx hδ0 hδ a⟩
  have hb := n29_b_real hx
  have h := n50_lemmaP345 hx hδ0 hδ (a / Real.sqrt x)
  have hu : ((a / Real.sqrt x : ℝ) : ℂ) = (a : ℂ) / z9_b x := by rw [hb]; push_cast; ring
  rwa [hu] at h

end MockTheta.N53
