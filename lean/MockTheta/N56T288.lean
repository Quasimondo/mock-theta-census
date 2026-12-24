module

public import MockTheta.N56U3
public import MockTheta.N45P350
public import MockTheta.N53VVol
import Mathlib.Tactic

/-!
# v258 Theorem 288: the coefficient `c_X(a)` does not vanish on compact sets for large `X`

Notation of v257, v258 §0: `X` odd, `x = 1/X`, `b = √x` (`z9_b x`), `z = e^{2πia}`,
`θ = arg z^X`, `Y₊ = Y₊(θ)` (`N45.n45_Yp θ`, v257 Lemma P347 (c)), the state integrals
`I(u) = n29_FI δ x u` (along `e^{−iδ}ℝ`, any `0 < δ < π/2`), and

  `c_X(a) = −I((a − 1)/b) + z^X·I(a/b)/Y₊(θ)` (`n56_cX δ X a`).

* `n56_norm_W_le_gold`: `|W₀| ≤ φ` (from `|W|² − |W| ≤ |W² + W| = 1`);
* `n56_thm288`: **v258 Theorem 288**: for `K = [a₁, a₂] ⊂ (0, 1)`, with `m_K = min_K Vol > 0`,
  there is `X₀` such that for all odd `X ≥ X₀` and `a ∈ K`:
  `c_X(a) = −I((a−1)/b)·(1 + ρ)`, `|ρ| = |I(a/b)|/(|Y₊|·|I((a−1)/b)|) ≤ 2φe^{−Vol·X/π} ≤
  2φe^{−m_K·X/π} < 1`, so `c_X(a) ≠ 0` and `I((a−1)/b) ≠ 0`. Proof as in v258: Lemma P351 (3)
  (`n56_lemmaP351`), `|Y₊| ≥ 1` (`N45.n45_one_le_norm_Yp`), `|W₀| ≤ φ`.
-/

@[expose] public section

open Complex Set
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N56

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N45 MockTheta.N46 MockTheta.N51
  MockTheta.N53

/-- `c_X(a) = −I((a − 1)/b) + z^X·I(a/b)/Y₊(θ)` at `x = 1/X`, `z = e^{2πia}`, `θ = arg z^X`. -/
def n56_cX (δ : ℝ) (X : ℕ) (a : ℝ) : ℂ :=
  -n29_FI δ ((1 / X : ℝ) : ℂ) ((a - 1) / z9_b ((1 / X : ℝ) : ℂ)) +
    cexp (2 * π * I * a) ^ X * n29_FI δ ((1 / X : ℝ) : ℂ) (a / z9_b ((1 / X : ℝ) : ℂ)) /
      n45_Yp (arg (cexp (2 * π * I * a) ^ X))

/-- `|W₀| ≤ φ`. -/
lemma n56_norm_W_le_gold (a : ℝ) : ‖n46_W a‖ ≤ φ := by
  have hW := n46_W_eq a
  have h1 : ‖cexp (-(2 * π * a * I))‖ = 1 := by
    rw [show -(2 * π * a * I) = ((-(2 * π * a) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖n46_W a‖ ^ 2 ≤ 1 + ‖n46_W a‖ := by
    have := norm_sub_le (n46_W a ^ 2 + n46_W a) (n46_W a)
    rw [add_sub_cancel_right, norm_pow, hW, h1] at this
    exact this
  have hg := Real.goldenRatio_sq
  have hg1 := Real.one_lt_goldenRatio
  nlinarith [norm_nonneg (n46_W a)]

/-- [formalises: v258 Theorem 288]

Scope: `K` is a closed interval `[a₁, a₂]` with `0 < a₁ ≤ a₂ < 1` (every compact `K ⊂ (0, 1)`
lies in one; `m_K` is the minimum of `Vol = n53_Vol` on it, attained at some `a₀`); the state
integrals are `n29_FI δ x` at `x = 1/X`, any `0 < δ < π/2` (one `X₀` for all `δ`), `b = z9_b x`,
`z^X = e^{2πiaX}`, `θ = arg z^X`, `Y₊ = n45_Yp θ`, `c_X = n56_cX δ X a`, `φ` the golden ratio.
`X₀` is not explicit, as in the text. Oddness of `X` is not used in the proof. -/
theorem n56_thm288 {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) (h12 : a₁ ≤ a₂) :
    ∃ mK : ℝ, 0 < mK ∧ (∃ a₀ ∈ Icc a₁ a₂, n53_Vol a₀ = mK) ∧
      (∀ a ∈ Icc a₁ a₂, mK ≤ n53_Vol a) ∧
      ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a ∈ Icc a₁ a₂, ∀ δ : ℝ, 0 < δ → δ < π / 2 →
        ∃ ρ : ℂ, n56_cX δ X a =
            -n29_FI δ ((1 / X : ℝ) : ℂ) ((a - 1) / z9_b ((1 / X : ℝ) : ℂ)) * (1 + ρ) ∧
          ‖ρ‖ = ‖n29_FI δ ((1 / X : ℝ) : ℂ) (a / z9_b ((1 / X : ℝ) : ℂ))‖ /
            (‖n45_Yp (arg (cexp (2 * π * I * a) ^ X))‖ *
              ‖n29_FI δ ((1 / X : ℝ) : ℂ) ((a - 1) / z9_b ((1 / X : ℝ) : ℂ))‖) ∧
          ‖ρ‖ ≤ 2 * φ * Real.exp (-(n53_Vol a * X / π)) ∧
          2 * φ * Real.exp (-(n53_Vol a * X / π)) ≤ 2 * φ * Real.exp (-(mK * X / π)) ∧
          2 * φ * Real.exp (-(mK * X / π)) < 1 ∧ n56_cX δ X a ≠ 0 ∧
          n29_FI δ ((1 / X : ℝ) : ℂ) ((a - 1) / z9_b ((1 / X : ℝ) : ℂ)) ≠ 0 := by
  have hpi := Real.pi_pos
  have hg1 := Real.one_lt_goldenRatio
  obtain ⟨xK, hxK, CK, hP⟩ := n56_lemmaP351 h0 h1
  have hc : ContinuousOn n53_Vol (Icc a₁ a₂) := fun a ha ↦
    (n53_vv_hasDerivAt_Vol (by linarith [ha.1])
      (by linarith [ha.2])).continuousAt.continuousWithinAt
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h12) hc
  set mK := n53_Vol a₀ with hmK
  have hmK0 : 0 < mK := n53_vv_Vol_pos (by linarith [ha₀.1]) (by linarith [ha₀.2])
  set L := Real.log (2 * φ) with hL
  set X₀ : ℕ := ⌈max (max (1 / xK) (12 * π * |CK|)) (π * L / mK)⌉₊ + 1 with hX₀
  refine ⟨mK, hmK0, ⟨a₀, ha₀, rfl⟩, fun a ha ↦ hmin ha, X₀,
    fun X _hX hXX a ha δ hδ hδ2 ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  -- the size of `X`
  have hXr : max (max (1 / xK) (12 * π * |CK|)) (π * L / mK) < X := by
    have h1 := Nat.le_ceil (max (max (1 / xK) (12 * π * |CK|)) (π * L / mK))
    have h2 : ((⌈max (max (1 / xK) (12 * π * |CK|)) (π * L / mK)⌉₊ + 1 : ℕ) : ℝ) ≤ X := by
      exact_mod_cast hXX
    push_cast at h2
    linarith
  have hX1 : 1 / xK < X := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hXr
  have hX2 : 12 * π * |CK| < X := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hXr
  have hX3 : π * L / mK < X := lt_of_le_of_lt (le_max_right _ _) hXr
  have hX0 : (0 : ℝ) < X := lt_of_le_of_lt (by positivity) hX1
  set x : ℝ := 1 / X with hxdef
  have hx : 0 < x := by positivity
  have hxx : x ≤ xK := by
    rw [hxdef, div_le_iff₀ hX0]; rw [div_lt_iff₀ hxK] at hX1; linarith
  obtain ⟨r₁, r₀, r, -, -, -, -, hr, hq⟩ := hP a ha x hx hxx δ hδ hδ2
  rw [n51_dec_norm_t hx] at hr
  have hr2 : |r| ≤ 1 / 2 := by
    refine hr.trans ?_
    have e : 3 * CK * (2 * π * x) ≤ 6 * π * |CK| * x := by
      have := le_abs_self CK
      have : 0 ≤ 6 * π * x := by positivity
      nlinarith
    have e2 : 6 * π * |CK| * x ≤ 1 / 2 := by
      rw [hxdef, mul_one_div, div_le_iff₀ hX0]; linarith
    linarith
  have hr' := abs_le.1 hr2
  set Ip := n29_FI δ ((1 / X : ℝ) : ℂ) (a / z9_b ((1 / X : ℝ) : ℂ)) with hIp
  set Im := n29_FI δ ((1 / X : ℝ) : ℂ) ((a - 1) / z9_b ((1 / X : ℝ) : ℂ)) with hIm
  have hWp : 0 < ‖n46_W a‖ := norm_pos_iff.2 (n46_W_ne ha0 ha1)
  have hIm0 : Im ≠ 0 := by
    intro h
    rw [h, norm_zero, div_zero] at hq
    have : 0 < ‖n46_W a‖ * Real.exp (-(n53_Vol a / (π * x))) * (1 + r) := by
      have := Real.exp_pos (-(n53_Vol a / (π * x)))
      have : 0 < 1 + r := by linarith
      positivity
    linarith
  have hImn : 0 < ‖Im‖ := norm_pos_iff.2 hIm0
  set zX := cexp (2 * π * I * a) ^ X with hzX
  have hzXn : ‖zX‖ = 1 := by
    rw [hzX, norm_pow, show 2 * π * I * a = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  set θ := arg zX with hθ
  have hθπ : |θ| ≤ π := abs_le.2 ⟨by linarith [neg_pi_lt_arg zX], arg_le_pi zX⟩
  set Y := n45_Yp θ with hY
  have hY0 : Y ≠ 0 := n45_Yp_ne_zero θ hθπ
  have hY1 : 1 ≤ ‖Y‖ := n45_one_le_norm_Yp θ hθπ
  set ρ : ℂ := -(zX * Ip / (Y * Im)) with hρ
  have hcρ : n56_cX δ X a = -Im * (1 + ρ) := by
    simp only [n56_cX, ← hIp, ← hIm, ← hzX, ← hθ, ← hY, hρ]
    field_simp
    ring
  have hρn : ‖ρ‖ = ‖Ip‖ / (‖Y‖ * ‖Im‖) := by
    rw [hρ, norm_neg, norm_div, norm_mul, norm_mul, hzXn, one_mul]
  -- the bound
  have hVx : n53_Vol a / (π * x) = n53_Vol a * X / π := by
    rw [hxdef]; field_simp
  have hEa := Real.exp_pos (-(n53_Vol a * X / π))
  have hb1 : ‖ρ‖ ≤ 2 * φ * Real.exp (-(n53_Vol a * X / π)) := by
    rw [hρn]
    have h1 : ‖Ip‖ / (‖Y‖ * ‖Im‖) ≤ ‖Ip‖ / ‖Im‖ :=
      div_le_div_of_nonneg_left (norm_nonneg _) hImn (le_mul_of_one_le_left hImn.le hY1)
    refine h1.trans ?_
    rw [hq, hVx]
    have hW := n56_norm_W_le_gold a
    have h2 : 1 + r ≤ 2 := by linarith
    have h3 : 0 ≤ 1 + r := by linarith
    calc ‖n46_W a‖ * Real.exp (-(n53_Vol a * X / π)) * (1 + r)
        ≤ φ * Real.exp (-(n53_Vol a * X / π)) * 2 := by gcongr
      _ = _ := by ring
  have hb2 : 2 * φ * Real.exp (-(n53_Vol a * X / π)) ≤ 2 * φ * Real.exp (-(mK * X / π)) := by
    have : mK ≤ n53_Vol a := hmin ha
    gcongr
  have hb3 : 2 * φ * Real.exp (-(mK * X / π)) < 1 := by
    have h2φ : 0 < 2 * φ := by positivity
    have hLX : L < mK * X / π := by
      rw [div_lt_iff₀ hmK0] at hX3
      rw [lt_div_iff₀ hpi]; linarith
    have : Real.exp (-(mK * X / π)) < Real.exp (-L) := Real.exp_lt_exp.2 (by linarith)
    have hE : Real.exp (-L) = (2 * φ)⁻¹ := by rw [Real.exp_neg, hL, Real.exp_log h2φ]
    rw [hE] at this
    calc 2 * φ * Real.exp (-(mK * X / π)) < 2 * φ * (2 * φ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h2φ.ne'
  refine ⟨ρ, hcρ, hρn, hb1, hb2, hb3, ?_, hIm0⟩
  rw [hcρ]
  refine mul_ne_zero (neg_ne_zero.2 hIm0) fun h ↦ ?_
  have : ρ = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hb1
  linarith

end MockTheta.N56
