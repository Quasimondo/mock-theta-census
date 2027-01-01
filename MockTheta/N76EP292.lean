module

public import MockTheta.N76EP289
import Mathlib.Tactic

/-!
# v228 Lemma P292 (c) and v227 Lemma P289 (c): bounds for `𝔅` on lines avoiding `2πℤ`

`𝔅_θ(û) = 1 + ∫₀^{∞e^{iθ}} e^{−s/τ}E(û, s) ds` is `MockTheta.N48.n48_fB τ θ û` for any `τ` and
any direction `θ`. If the line `û + e^{iθ}ℝ` keeps the distance `ℓ` from `2πℤ`
(`MockTheta.N48.n48_fLine ℓ θ û`), Lemma P268 (c) of v218 (`MockTheta.N48.n48_fP268_c`) gives
`|E(û, re^{iθ})| ≤ c_ℓe^{2(c_ℓr)^{1/2}}`, and with `a = Re(e^{iθ}/τ) > 0` (`= cos(φ − θ)/|τ|`
for `τ = |τ|e^{iφ}`) and `2(c_ℓr)^{1/2} ≤ ar/2 + 2c_ℓ/a`:
`|𝔅_θ(û) − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a}` (`n76_P292c`). Lemma P289 (c) of v227 is the case `θ = φ`
on the line `ℒ′` (`n76_P289c`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189

/-- `2(cr)^{1/2} ≤ ar/2 + 2c/a`. -/
lemma n76_sqrt_le {c a r : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hr : 0 ≤ r) :
    2 * √(c * r) ≤ a * r / 2 + 2 * c / a := by
  set s := √(c * r) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = c * r := Real.sq_sqrt (by positivity)
  rcases hc.lt_or_eq with hc' | hc'
  · have h1 : 0 ≤ (a * s - 2 * c) ^ 2 := sq_nonneg _
    have h2 : 2 * a * s * (2 * c) ≤ a ^ 2 * (c * r) + 4 * c ^ 2 := by nlinarith
    have h3 : 2 * s * (2 * c * a) ≤ (a * r / 2 + 2 * c / a) * (2 * c * a) := by
      field_simp; nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  · have h0 : s = 0 := by rw [hs, ← hc', zero_mul, Real.sqrt_zero]
    rw [h0, ← hc']
    have := mul_nonneg ha.le hr
    simp only [mul_zero, zero_div, add_zero]
    linarith

/-- The Laplace integral of a function bounded by `ce^{2(cr)^{1/2}}e^{−ar}`. -/
lemma n76_norm_int_le {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ∀ r : ℝ, 0 < r → ‖f r‖ ≤ c * Real.exp (2 * √(c * r)) * Real.exp (-(a * r))) :
    ‖∫ r in Ioi (0 : ℝ), f r‖ ≤ 2 * c / a * Real.exp (2 * c / a) := by
  have hg : IntegrableOn (fun r : ℝ ↦ c * Real.exp (2 * c / a) * Real.exp (-(a / 2) * r))
      (Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
  have h := norm_integral_le_of_norm_le hg (by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr ↦ ?_)
    refine (hf r hr).trans ?_
    have h1 := n76_sqrt_le hc ha (le_of_lt hr)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc)
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- **Lemma P292 (c)** of v228 (any `τ`, any direction `θ` with `a = Re(e^{iθ}/τ) > 0`): if
the line `û + e^{iθ}ℝ` keeps the distance `ℓ > 0` from `2πℤ`, then
`|E(û, re^{iθ})| ≤ c_ℓe^{2(c_ℓr)^{1/2}}` for `r ≥ 0` and `|𝔅_θ(û) − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a}`.

Scope: `E = V210.Econv`, `𝔅_θ = n48_fB τ θ`, `c_ℓ = n48_fcl ℓ` as in Lemma P268 (c) of v218
(`n48_fP268_c`); `a = Re(e^{iθ}/τ)`, which is `cos(φ − θ)/|τ|` for `τ = |τ|e^{iφ}`
(`n76_re_exp_div`); the hypothesis `0 < θ ≤ φ < π/2` of the text is not needed beyond `a > 0`.

[formalises: v228 Lemma P292 (c)] -/
theorem n76_P292c {ℓ : ℝ} (hℓ : 0 < ℓ) {τ : ℂ} {θ : ℝ} (ha : 0 < (cexp (θ * I) / τ).re)
    {w : ℂ} (hL : n48_fLine ℓ θ w) :
    (∀ r : ℝ, 0 ≤ r →
      ‖Econv (w, r * cexp (θ * I))‖ ≤ n48_fcl ℓ * Real.exp (2 * √(n48_fcl ℓ * r))) ∧
    ‖n48_fB τ θ w - 1‖ ≤ 2 * n48_fcl ℓ / (cexp (θ * I) / τ).re *
      Real.exp (2 * n48_fcl ℓ / (cexp (θ * I) / τ).re) := by
  obtain ⟨hc0, hP⟩ := n48_fP268_c hℓ
  obtain ⟨-, hE, -⟩ := hP θ w hL
  refine ⟨fun r hr ↦ by simpa [abs_of_nonneg hr] using hE r, ?_⟩
  rw [n48_fB, add_sub_cancel_left]
  refine n76_norm_int_le hc0 ha fun r hr ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_exp]
  have e : (-((r : ℂ) * cexp (θ * I)) / τ).re = -((cexp (θ * I) / τ).re * r) := by
    rw [show -((r : ℂ) * cexp (θ * I)) / τ = -((r : ℂ) * (cexp (θ * I) / τ)) by ring,
      neg_re, re_ofReal_mul, mul_comm]
  rw [e, mul_comm]
  gcongr
  simpa [abs_of_pos hr] using hE r

/-- `Re(e^{iθ}/(ρe^{iφ})) = cos(φ − θ)/ρ`. -/
lemma n76_re_exp_div {ρ : ℝ} (hρ : 0 < ρ) (φ θ : ℝ) :
    (cexp (θ * I) / (ρ * cexp (φ * I))).re = Real.cos (φ - θ) / ρ := by
  rw [show cexp (θ * I) / (ρ * cexp (φ * I)) = ((1 / ρ : ℝ) : ℂ) * cexp (((θ - φ : ℝ)) * I) by
    rw [show ((θ - φ : ℝ) : ℂ) * I = θ * I - φ * I by push_cast; ring, Complex.exp_sub]
    push_cast; field_simp]
  rw [re_ofReal_mul, exp_ofReal_mul_I_re, ← Real.cos_neg, neg_sub]
  ring

/-! ### Lemma P289 (c) -/

/-- The line `ℒ′ = 5π/3 + e^{iφ}ℝ` keeps the distance `(π/3)·sin φ` from `2πℤ`. -/
lemma n76_line_Lp {φ : ℝ} (hs : 0 < Real.sin φ) {ℓ : ℝ} (hℓ : ℓ ≤ π / 3 * Real.sin φ) (l : ℝ) :
    n48_fLine ℓ φ (5 * π / 3 + l * cexp (φ * I)) := by
  intro x k
  have hpi := Real.pi_pos
  have h := n52_rot_dist hs (5 * π / 3 + l * cexp (φ * I) + x * cexp (φ * I)) k
  have hA : n52_rot_A φ (5 * π / 3 + l * cexp (φ * I) + x * cexp (φ * I)) = 5 * π / 3 := by
    have := n52_rot_A_add hs.ne' (5 * π / 3 : ℂ) 0 (l + x)
    simp only [ofReal_zero, add_zero] at this
    rw [show (5 * π / 3 + l * cexp (φ * I) + x * cexp (φ * I) : ℂ) =
      5 * π / 3 + ((l + x : ℝ) : ℂ) * cexp (φ * I) by push_cast; ring, this]
    simp [n52_rot_A]
  rw [hA] at h
  have hk : π / 3 ≤ |5 * π / 3 - 2 * π * k| := by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
  calc ℓ ≤ π / 3 * Real.sin φ := hℓ
    _ ≤ Real.sin φ * |5 * π / 3 - 2 * π * k| := by nlinarith
    _ ≤ _ := h

/-- The amplitude `e^{iu/2}(1 − z)^{−1/2}` (continued) at a point at the distance `ℓ` from
`2πℤ`: at most `m_ℓ^{−1/2}`. -/
lemma n76_amp_le {ℓ : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hw : ∀ k : ℤ, ℓ ≤ ‖w - 2 * π * k‖) :
    ‖cexp (I * (w - π / 2) / 2) * n76_sq w‖ ≤ n48_fm ℓ ^ (-1 / 2 : ℝ) := by
  have hm := n48_fm_pos hℓ
  have hnorm : ∀ x : ℂ, x ≠ 0 → ‖x ^ (-1 / 2 : ℂ)‖ = ‖x‖ ^ (-1 / 2 : ℝ) := fun x hx ↦ by
    rw [norm_cpow_of_ne_zero hx]; norm_num
  have hmono : ∀ y : ℝ, n48_fm ℓ ≤ y → y ^ (-1 / 2 : ℝ) ≤ n48_fm ℓ ^ (-1 / 2 : ℝ) := fun y hy ↦
    Real.rpow_le_rpow_of_nonpos hm hy (by norm_num)
  by_cases h : 0 ≤ w.im
  · have h1 := n48_fone_sub_exp_ge hℓ hw
    have hne : 1 - cexp (I * w) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1; linarith
    simp only [n76_sq, h, if_true, n76_sqA, norm_mul, hnorm _ hne]
    have he : ‖cexp (I * (w - π / 2) / 2)‖ ≤ 1 := by
      rw [norm_exp, Real.exp_le_one_iff]; simp; linarith
    calc _ ≤ 1 * n48_fm ℓ ^ (-1 / 2 : ℝ) :=
          mul_le_mul he (hmono _ h1) (by positivity) zero_le_one
      _ = _ := one_mul _
  · have hw' : ∀ k : ℤ, ℓ ≤ ‖-w - 2 * π * k‖ := fun k ↦ by
      have := hw (-k)
      rw [show -w - 2 * π * k = -(w - 2 * π * ((-k : ℤ) : ℂ)) by push_cast; ring, norm_neg]
      exact this
    have h1 := n48_fone_sub_exp_ge hℓ hw'
    rw [show I * -w = -(I * w) by ring] at h1
    have hne : 1 - cexp (-(I * w)) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1; linarith
    simp only [n76_sq, h, if_false, n76_sqB, ← mul_assoc, norm_mul, hnorm _ hne,
      ← Complex.exp_add]
    have he : ‖cexp (I * (w - π / 2) / 2 + -(I * (w - π)) / 2)‖ = 1 := by
      rw [norm_exp]; simp <;> ring
    rw [he, one_mul]
    exact hmono _ h1

/-- `C_ℓ = 2c_ℓe^{c_ℓ} + m_ℓ^{−1/2}`, the constant of Lemma P289 (c). -/
def n76_Cl (ℓ : ℝ) : ℝ := 2 * n48_fcl ℓ * Real.exp (n48_fcl ℓ) + n48_fm ℓ ^ (-1 / 2 : ℝ)

/-- **Lemma P289 (c)** of v227: for `û ∈ ℒ′` and `τ = |τ|e^{iφ}`, `|τ| ≤ 1/2`:
`|𝔅_φ(û) − 1| ≤ C_ℓ|τ|` and `|e^{iu/2}(1 − z)^{−1/2}| ≤ C_ℓ`, for every `0 < ℓ₀ ≤ ℓ`,
`ℓ = (π/3)·sin φ`, with `C_{ℓ₀} = n76_Cl ℓ₀` depending on `ℓ₀` only.

Scope: `𝔅_φ = n48_fB (ρe^{iφ}) φ`, `(1 − z)^{−1/2}` continued as in Lemma P289 (b) (`n76_sq`),
`u = û − π/2`. "`C_ℓ` decreases in `ℓ`" is replaced by the bound with `C_{ℓ₀}` for every
`ℓ₀ ≤ ℓ` (what is used: a constant for all `φ` with `sin φ` bounded below).

[formalises: v227 Lemma P289 (c)] -/
theorem n76_P289c {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ0 : 0 < φ) (hφ1 : φ < π / 2)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ ≤ π / 3 * Real.sin φ) (l : ℝ) :
    ‖n48_fB (ρ * cexp (φ * I)) φ (5 * π / 3 + l * cexp (φ * I)) - 1‖ ≤ n76_Cl ℓ₀ * ρ ∧
    ‖cexp (I * ((5 * π / 3 + l * cexp (φ * I)) - π / 2) / 2) *
      n76_sq (5 * π / 3 + l * cexp (φ * I))‖ ≤ n76_Cl ℓ₀ := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hL := n76_line_Lp hs hℓ l
  have hc0 := (n48_fP268_c hℓ₀).1
  have hm0 : 0 ≤ n48_fm ℓ₀ ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (n48_fm_pos hℓ₀).le _
  have ha : (cexp (φ * I) / (ρ * cexp (φ * I))).re = 1 / ρ := by
    rw [n76_re_exp_div hρ, sub_self, Real.cos_zero]
  refine ⟨?_, ?_⟩
  · have h := (n76_P292c hℓ₀ (by rw [ha]; positivity) hL).2
    rw [ha] at h
    refine h.trans ?_
    have e : 2 * n48_fcl ℓ₀ / (1 / ρ) = 2 * n48_fcl ℓ₀ * ρ := by field_simp
    rw [e]
    have h2 : Real.exp (2 * n48_fcl ℓ₀ * ρ) ≤ Real.exp (n48_fcl ℓ₀) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc 2 * n48_fcl ℓ₀ * ρ * Real.exp (2 * n48_fcl ℓ₀ * ρ)
        ≤ 2 * n48_fcl ℓ₀ * ρ * Real.exp (n48_fcl ℓ₀) := by gcongr
      _ ≤ n76_Cl ℓ₀ * ρ := by
        rw [n76_Cl]; nlinarith [Real.exp_pos (n48_fcl ℓ₀)]
  · refine (n76_amp_le hℓ₀ fun k ↦ by simpa using hL 0 k).trans ?_
    rw [n76_Cl]
    have := Real.exp_pos (n48_fcl ℓ₀)
    nlinarith

end MockTheta.N76
