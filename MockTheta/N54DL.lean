module

public import MockTheta.N27DSeries
import Mathlib.Tactic

/-!
# v40 Lemma L (the normalisation of the covector) and v41 Proposition G′ (iii), (v)

Notation of v39–v41: `|r| < 1` (for the laws `r = e^{πiτ}`, `Im τ > 0`), signs of period 4
`ε = (+, +, −, −)`, `ε′ = (+, −, −, +)` (`n20_eps`, `n20_epsp`),

  `A₁ = Σ ε_m r^{m(m+1)/2}/(r²;r²)_m`, `B₁ = Σ ε′_m r^{m(m+1)/2}/(r²;r²)_m` (`n20_A1`, `n20_B1`),
  `A₃ = Σ ε_m r^{m(m+3)/2}/(r²;r²)_m`, `A₂ = Σ ε′_m r^{m(m+3)/2}/(r²;r²)_m` (`n54_d_A3`,
  `n54_d_A2`).

* `n54_d_A3_eq`, `n54_d_A2_eq`: `A₃, A₂` as combinations of `G(±ir)`, `G(x) = n20_hh r x`;
* `n54_d_casoratian`: `A₁·A₃ + A₂·B₁ = 2` over `ℂ` (Lemma W of v30 at `z = i`; Theorem 31 (c)
  of v41 analytically);
* `n54_d_lemmaL`: the covector `ℓ = ½r^{1/12}(A₃, −r·B₁)/(r²;r²)∞` satisfies `ℓ·D₊ = 1` and
  `ℓ·D₋ = 0` for `D₊ = r^{−1/12}(r²;r²)∞(A₁, −A₂/r)`, `D₋ = (B₁, A₃/r)`;
* `n54_d_negInv_cpow`: `τ^{−1/2}·(−1/τ)^{−1/2} = −i` for `Im τ > 0` (principal branches);
* `n54_d_propGp`: Proposition G′ (iii) `λ₊λ₊′ = 1`, `λ₋λ₋′ = −1`, and (v)
  `w = ½(μ₊·D̂₊ + μ₋·D̂₋)` with `μ_± = m_±·w`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

open MockTheta.N20 MockTheta.N27 MockTheta.N18 QSeries.Analytic QSeries.Modular

/-! ### The series `A₃`, `A₂` -/

/-- `A₃ = Σ_m ε_m r^{m(m+3)/2}/(r²; r²)_m` (v40). -/
def n54_d_A3 (r : ℂ) : ℂ :=
  ∑' m : ℕ, n20_eps m * r ^ ((m + 1).choose 2 + m) / qPochhammer (r ^ 2) (r ^ 2) m

/-- `A₂ = Σ_m ε′_m r^{m(m+3)/2}/(r²; r²)_m` (v40). -/
def n54_d_A2 (r : ℂ) : ℂ :=
  ∑' m : ℕ, n20_epsp m * r ^ ((m + 1).choose 2 + m) / qPochhammer (r ^ 2) (r ^ 2) m

/-- `A₃ = ½[(1 + i)G(−ir) + (1 − i)G(ir)]`. -/
lemma n54_d_A3_eq {r : ℂ} (hr : ‖r‖ < 1) :
    n54_d_A3 r = ((1 + I) * n20_hh r (-I * r) + (1 - I) * n20_hh r (I * r)) / 2 := by
  rw [n54_d_A3]
  refine HasSum.tsum_eq ?_
  convert (((n20_summable_hh hr (-I * r)).hasSum.mul_left (1 + I)).add
    ((n20_summable_hh hr (I * r)).hasSum.mul_left (1 - I))).div_const 2 using 1
  all_goals first
  | rfl
  | ext m
    rw [(n27_d_eps m).1, mul_pow, mul_pow, pow_add]
    ring

/-- `A₂ = ½[(1 − i)G(−ir) + (1 + i)G(ir)]`. -/
lemma n54_d_A2_eq {r : ℂ} (hr : ‖r‖ < 1) :
    n54_d_A2 r = ((1 - I) * n20_hh r (-I * r) + (1 + I) * n20_hh r (I * r)) / 2 := by
  rw [n54_d_A2]
  refine HasSum.tsum_eq ?_
  convert (((n20_summable_hh hr (-I * r)).hasSum.mul_left (1 - I)).add
    ((n20_summable_hh hr (I * r)).hasSum.mul_left (1 + I))).div_const 2 using 1
  all_goals first
  | rfl
  | ext m
    rw [(n27_d_eps m).2, mul_pow, mul_pow, pow_add]
    ring

/-- The Casoratian `A₁·A₃ + A₂·B₁ = 2` over `ℂ`, `|r| < 1` (v40 §1, v41 Theorem 31 (c)). -/
theorem n54_d_casoratian {r : ℂ} (hr : ‖r‖ < 1) :
    n20_A1 r * n54_d_A3 r + n54_d_A2 r * n20_B1 r = 2 := by
  have hw := n20_hh_wronskian hr I
  rw [n27_d_A1 hr, n27_d_B1 hr, n54_d_A3_eq hr, n54_d_A2_eq hr]
  have hI2 : I ^ 2 = -1 := I_sq
  rw [show -I * r = -(I * r) by ring] at *
  linear_combination hw + ((n20_hh r (-I) * n20_hh r (-(I * r)) + n20_hh r I * n20_hh r (I * r)) -
    (n20_hh r (-I) * n20_hh r (I * r) + n20_hh r I * n20_hh r (-(I * r)))) / 2 * hI2

/-! ### Lemma L: the normalisation -/

lemma n54_d_norm_r {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_im]
  nlinarith [Real.pi_pos]

/-- The row `m₊ = (A₃, −r·B₁)`, the columns `D̂₊ = (A₁, −A₂/r)`, `D̂₋ = (B₁, A₃/r)` (v41 §2):
`m₊·D̂₊ = 2`, `m₊·D̂₋ = 0`; and for `m₋ = (A₂, r·A₁)`: `m₋·D̂₋ = 2`, `m₋·D̂₊ = 0`. -/
theorem n54_d_rows {r : ℂ} (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    n54_d_A3 r * n20_A1 r + (-(r * n20_B1 r)) * (-(n54_d_A2 r / r)) = 2 ∧
    n54_d_A3 r * n20_B1 r + (-(r * n20_B1 r)) * (n54_d_A3 r / r) = 0 ∧
    n54_d_A2 r * n20_B1 r + r * n20_A1 r * (n54_d_A3 r / r) = 2 ∧
    n54_d_A2 r * n20_A1 r + r * n20_A1 r * (-(n54_d_A2 r / r)) = 0 := by
  have h := n54_d_casoratian hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination h
  · field_simp; ring
  · field_simp; linear_combination h
  · field_simp; ring

/-- **Lemma L** of v40, the normalisation. For `Im τ > 0`, `r = e^{πiτ}`, `r^{1/12} = e^{πiτ/12}`,
the row `ℓ = ½·r^{1/12}·(A₃, −r·B₁)/(r²; r²)∞` satisfies `ℓ·D₊ = 1` for
`D₊ = r^{−1/12}·(r²; r²)∞·(A₁, −A₂/r)ᵀ`, and `ℓ·D₋ = 0` for `D₋ = (B₁, A₃/r)ᵀ`.

Scope: only the algebraic part of the lemma: the two products, by the identity
`A₁·A₃ + A₂·B₁ = 2` (`n54_d_casoratian`, proved over `ℂ` for `|r| < 1` from Lemma W of v30).
Not included: that `D₊`, `D₋` are the `(±1)`-eigenvectors of `E = M·M′` and hence `ℓ·E = ℓ`
(proved in `N54DGp.lean`, `n54_d_lemmaL_whole`, which carries the tag of Lemma L). -/
theorem n54_d_lemmaL {τ : ℂ} (hτ : 0 < τ.im) :
    let r := cexp (π * I * τ)
    let J := qPochhammerInf (r ^ 2) (r ^ 2)
    let ℓ : ℂ × ℂ := (1 / 2 * cexp (π * I * τ / 12) * n54_d_A3 r / J,
      -(1 / 2 * cexp (π * I * τ / 12) * (r * n20_B1 r) / J))
    let Dp : ℂ × ℂ := (cexp (-(π * I * τ / 12)) * J * n20_A1 r,
      -(cexp (-(π * I * τ / 12)) * J * (n54_d_A2 r / r)))
    let Dm : ℂ × ℂ := (n20_B1 r, n54_d_A3 r / r)
    ℓ.1 * Dp.1 + ℓ.2 * Dp.2 = 1 ∧ ℓ.1 * Dm.1 + ℓ.2 * Dm.2 = 0 := by
  intro r J ℓ Dp Dm
  have hr := n54_d_norm_r hτ
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hJ : J ≠ 0 := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hr)
  have he : cexp (π * I * τ / 12) * cexp (-(π * I * τ / 12)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h := n54_d_casoratian hr
  simp only [ℓ, Dp, Dm]
  constructor
  · field_simp
    linear_combination ((n20_A1 r * n54_d_A3 r + n54_d_A2 r * n20_B1 r) * he + h)
  · field_simp
    ring

/-! ### Proposition G′ (iii), (v) -/

/-- `τ^{−1/2}·(−1/τ)^{−1/2} = −i` for `Im τ > 0` (principal branches). -/
theorem n54_d_negInv_cpow {τ : ℂ} (hτ : 0 < τ.im) :
    τ ^ (-(1 / 2) : ℂ) * (-1 / τ) ^ (-(1 / 2) : ℂ) = -I := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ1 : -1 / τ ≠ 0 := div_ne_zero (by norm_num) hτ0
  have hinv : (τ⁻¹).im < 0 := by
    rw [inv_im]
    exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.2 hτ0)
  have harg : arg τ ≠ π := fun h ↦ by
    rw [arg_eq_pi_iff] at h; linarith [h.2]
  have hlog : Complex.log τ + Complex.log (-1 / τ) = π * I := by
    have e : -1 / τ = -τ⁻¹ := by ring
    apply Complex.ext
    · simp only [add_re, log_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
      rw [e, norm_neg, norm_inv, Real.log_inv]
      ring
    · simp only [add_im, log_im, mul_im, ofReal_re, I_re, ofReal_im, I_im]
      rw [e, arg_neg_eq_arg_add_pi_of_im_neg hinv, arg_inv, ite_eq_right harg]
      ring
  rw [cpow_def_of_ne_zero hτ0, cpow_def_of_ne_zero hτ1, ← Complex.exp_add, ← add_mul, hlog,
    show (π : ℂ) * I * -(1 / 2) = -(π / 2 * I) by ring, Complex.exp_neg, exp_pi_div_two_mul_I,
    inv_I]

/-- `λ₊ = e^{πi/4}·τ^{−1/2}·(r̃/r)^{1/6}` (v41 §2), with `(r̃/r)^{1/6} = e^{−πi(τ + 1/τ)/6}`. -/
def n54_d_lamP (τ : ℂ) : ℂ :=
  cexp (π * I / 4) * τ ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ)) / 6)

/-- `λ₋ = e^{3πi/4}·τ^{−1/2}·(r̃/r)^{1/6}` (v41 §2). -/
def n54_d_lamM (τ : ℂ) : ℂ :=
  cexp (3 * π * I / 4) * τ ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ)) / 6)

/-- **Proposition G′** of v41, parts (iii) and (v). (iii) For `Im τ > 0`: `λ₊(τ)·λ₊(−1/τ) = 1` and
`λ₋(τ)·λ₋(−1/τ) = −1`. (v) For `|r| < 1` and every `w = (u, v)`, with `μ₊ = m₊·w = A₃·u − r·B₁·v`
and `μ₋ = m₋·w = A₂·u + r·A₁·v`: `w = ½(μ₊·D̂₊ + μ₋·D̂₋)`, `D̂₊ = (A₁, −A₂/r)`,
`D̂₋ = (B₁, A₃/r)`.

Scope: `τ^{−1/2}` is the principal branch and `(r̃/r)^{1/6}` is `e^{−πi(τ + 1/τ)/6}`; (v) is
proved for every vector `w ∈ ℂ²` (in the text `w = (u, v)` is the pair of sign twists), from the
identity `A₁·A₃ + A₂·B₁ = 2` over `ℂ` (`n54_d_casoratian`). Not included: (i), (ii), (iv), which
need the matrix `M` of v39 above the axis and the law `w = N + M·w′`; (i) is proved in
`N54DGp.lean`, where `n54_d_propGp_whole` carries the tag of (i), (iii), (v). -/
theorem n54_d_propGp :
    (∀ τ : ℂ, 0 < τ.im → n54_d_lamP τ * n54_d_lamP (-1 / τ) = 1 ∧
      n54_d_lamM τ * n54_d_lamM (-1 / τ) = -1) ∧
    (∀ r : ℂ, ‖r‖ < 1 → r ≠ 0 → ∀ u v : ℂ,
      let μp := n54_d_A3 r * u - r * n20_B1 r * v
      let μm := n54_d_A2 r * u + r * n20_A1 r * v
      (u, v) = (1 / 2 : ℂ) • (μp • (n20_A1 r, -(n54_d_A2 r / r)) +
        μm • (n20_B1 r, n54_d_A3 r / r))) := by
  refine ⟨fun τ hτ ↦ ?_, fun r hr hr0 u v ↦ ?_⟩
  · have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    have hc := n54_d_negInv_cpow hτ
    have he : cexp (-(π * I * (τ + 1 / τ)) / 6) *
        cexp (-(π * I * (-1 / τ + 1 / (-1 / τ))) / 6) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      field_simp
      ring
    have h4 : cexp (π * I / 4) * cexp (π * I / 4) = I := by
      rw [← Complex.exp_add, show (π : ℂ) * I / 4 + π * I / 4 = π / 2 * I by ring,
        exp_pi_div_two_mul_I]
    have h34 : cexp (3 * π * I / 4) * cexp (3 * π * I / 4) = -I := by
      rw [← Complex.exp_add, show 3 * (π : ℂ) * I / 4 + 3 * π * I / 4 =
        π * I + π / 2 * I by ring, Complex.exp_add, exp_pi_div_two_mul_I,
        Complex.exp_pi_mul_I]
      ring
    simp only [n54_d_lamP, n54_d_lamM]
    constructor
    · linear_combination
        (cexp (π * I / 4) * cexp (π * I / 4) * (τ ^ (-(1 / 2) : ℂ) *
          (-1 / τ) ^ (-(1 / 2) : ℂ))) * he +
        (cexp (π * I / 4) * cexp (π * I / 4)) * hc + (-I) * h4 + 0 * I_sq - I_sq
    · linear_combination
        (cexp (3 * π * I / 4) * cexp (3 * π * I / 4) * (τ ^ (-(1 / 2) : ℂ) *
          (-1 / τ) ^ (-(1 / 2) : ℂ))) * he +
        (cexp (3 * π * I / 4) * cexp (3 * π * I / 4)) * hc + (-I) * h34 + I_sq
  · have h := n54_d_casoratian hr
    intro μp μm
    simp only [μp, μm, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · linear_combination (-(u / 2)) * h
    · field_simp
      linear_combination (-(r * v)) * h

end MockTheta.N54
