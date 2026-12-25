module

public import MockTheta.N62DUpper
public import MockTheta.N51Vol
public import MockTheta.N51GrowDefs
import Mathlib.Tactic

/-!
# v19 Theorem 7 at complex `x`, and the decaying half of v19 Theorem 6 at complex `x`

Notation of v19 §1, §3, §4: `x ≠ 0`, `b = √x` (`z9_b`), `t = −2πix`, `I(u) = n29_FI δ x u` the
state integral along `e^{−iδ}ℝ` (any `0 < δ < π/3`, admissible on the whole sector), `0 < a < 1`,
`W² + W = e^{−2πia}`, `Im W < 0`, `w₁ = Log W`, `V = n51_dV a`,
`M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}` (`N54.n54_s_M`).

* `n62_d_sector`: for `0 ≤ κ ≤ 1`, uniformly for `0 ≤ arg x ≤ 60°`:
  `I(κb + a/b) = e^{κw₁}·M(x)·(1 + O(x))` (the upper half-plane `n62_d_upper` and the real axis
  `N51.n51_dec_gen`);
* `n62_d_vol`: `Im V(w₁) = Vol(z) > 0`, with `Vol(z) = −Im V₁₃(w₀)` the volume at the growing
  saddle `W₀ = −1 − W` (`N51.n51_vol_rel`, `N51.n51_vol_pos`);
* `n62_thm7` (**v19 Theorem 7**, with `ε(a) = 60°`);
* `n62_d_pref`, `n62_dM6`: the main term at `a = ½`, `W = e^{−2πi/3}` at complex `x`:
  `M(x) = (t/2π)^{1/2}·3^{−1/4}·e^{iπ/12}·b^{−1}·exp((−5π²/12 + i·Cl₂(π/3))/t)`;
* `n62_d_thm6`: the decaying half of v19 Theorem 6 for `0 ≤ arg x ≤ 60°`:
  `I(1/(2b)) = M₆(x)·(1 + O(x))`, `I(b + 1/(2b)) = e^{−2πi/3}·M₆(x)·(1 + O(x))`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N54 MockTheta.V189

/-- **The decaying integral with the factor `e^{κw}`** on the sector `0 ≤ arg x ≤ 60°`. -/
theorem n62_d_sector {a κ : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖n29_FI δ x ((κ * x + a) / z9_b x) - cexp (κ * Complex.log W) * n54_s_M a W x‖ ≤
        C * ‖x‖ * ‖cexp (κ * Complex.log W) * n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n62_d_upper ha0 ha1 hW hWi hκ0 hκ1
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n51_dec_gen ha0 ha1 hW hWi hκ0 hκ1 hδ (by linarith)
  refine ⟨max C₁ C₂, min x₁ x₂, lt_min hx₁ hx₂, fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · have hcone := n54_s_cone hx0 harg0 harg1
    have hb : |arg (z9_b x)| = arg x / 2 := by
      rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
    have := h1 x hxi hcone (hxx.trans (min_le_left _ _)) δ hδ (by rw [hb]; linarith)
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)) (norm_nonneg _))
  · have hre : 0 < x.re := by
      rcases lt_trichotomy x.re 0 with h | h | h
      · have := arg_eq_pi_iff.2 ⟨h, hxi.symm⟩; linarith
      · exact absurd (Complex.ext h hxi.symm) hx0
      · exact h
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hre
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
    have hxr : 0 < (r : ℂ).re := by simpa using hre
    have hu : ((κ : ℂ) * r + a) / z9_b r = κ * z9_b r + a / z9_b r := by
      have hb := n29_b_ne hxr
      have hb2 := n29_b_sq hxr
      generalize z9_b (r : ℂ) = b at hb hb2 ⊢
      rw [← hb2]; field_simp
    have hM : n54_s_M a W r = n51_dM a W r := rfl
    rw [hn] at hxx ⊢
    rw [hu, hM]
    refine (h2 r hre (hxx.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

/-- **The volume at the decaying saddle**: `Im V(w₁) = −Im V₁₃(w₀) > 0`, where
`V₁₃(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` and `w₀ = Log(−1 − W)` is the growing saddle
(`Im(−1 − W) > 0`), so `Im V(w₁) = Vol(z)` in the notation `Vol(z) = −Im V₁₃(w₀)` of v22. -/
theorem n62_d_vol {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) :
    (n51_dV a (Complex.log W)).im = -(n51_gV a (Complex.log (-1 - W))).im ∧
      0 < (n51_dV a (Complex.log W)).im := by
  set W₀ := -1 - W with hW₀
  have hW₀i : 0 < W₀.im := by simp [W₀]; linarith
  have hW₀e : W₀ ^ 2 + W₀ = cexp (-(2 * π * I * a)) := by
    rw [← hW]; simp only [W₀]; ring
  have hWW : -1 - W₀ = W := by simp only [W₀]; ring
  have hr := n51_vol_rel ha0 ha1 hW₀e hW₀i
  have hp := n51_vol_pos ha0 ha1 hW₀e hW₀i
  rw [hWW] at hr
  have e1 : n51_dV a (Complex.log W) = -(Complex.log W ^ 2 / 2) -
      2 * π * I * a * Complex.log W + Li2c (-cexp (Complex.log W)) := rfl
  have e2 : n51_gV a (Complex.log W₀) = -(Complex.log W₀ ^ 2 / 2) -
      2 * π * I * (a - 1) * Complex.log W₀ + Li2c (-cexp (Complex.log W₀)) := rfl
  rw [e1, e2]
  exact ⟨hr, by rw [hr]; linarith⟩

/-- **Theorem 7** of v19. Let `0 < a < 1`, `W` the root of `W² + W = e^{−2πia}` with
`Im W < 0`, `w₁ = Log W`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`. There is `ε(a) > 0` (here
`ε = 60°` for every `a`) such that, uniformly for `0 ≤ arg x ≤ ε(a)`, `x → 0`,
`I(a/b) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}·(1 + O(t))` with the principal
root, and `−Im V(w₁) = −Vol(z) < 0`.

Scope: `b = √x` principal, `t = −2πix`, `I(u) = n29_FI δ x u` along `e^{−iδ}ℝ` for a fixed
`0 < δ < π/3` (admissible on the whole sector; the text's `I` does not depend on it);
`Li₂ = V189.Li2c`; `(1 + O(t))` as `|I − M| ≤ C·|x|·|M|`; `Vol(z)` is `−Im V₁₃(w₀)` at the growing
saddle `w₀ = Log(−1 − W)` (v22), not the Bloch–Wigner value. The asymptotics is v26 Theorem 7′
(`N54.n54_s_thm7`).
[formalises: v19 Theorem 7] -/
theorem n62_thm7 {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) :
    ∃ ε > 0, (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ ε →
      ‖n29_FI δ x (a / z9_b x) - 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp (n51_dV a (Complex.log W) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp (n51_dV a (Complex.log W) / (-2 * π * I * x))‖) ∧
      -(n51_dV a (Complex.log W)).im = (n51_gV a (Complex.log (-1 - W))).im ∧
      (n51_gV a (Complex.log (-1 - W))).im < 0 := by
  obtain ⟨hv, hp⟩ := n62_d_vol ha0 ha1 hW hWi
  refine ⟨π / 3, by positivity, ?_, by rw [hv]; ring, by linarith⟩
  exact n54_s_thm7 ha0 ha1 hW hWi hδ hδ2

/-! ### The case `a = ½` -/

/-- The main term of the decaying half of v19 Theorem 6 at complex `x`:
`(t/2π)^{1/2}·3^{−1/4}·e^{iπ/12}·b^{−1}·exp((−5π²/12 + i·Cl₂(π/3))/t)`, `t = −2πix`. -/
def n62_dM6 (x : ℂ) : ℂ :=
  ((-2 * π * I * x) / (2 * π)) ^ (1 / 2 : ℂ) * (3 : ℂ) ^ (-(1 / 4 : ℂ)) * cexp (π * I / 12) /
    z9_b x * cexp ((-(5 * π ^ 2 / 12 : ℝ) + (Cl2 (π / 3) : ℂ) * I) / (-2 * π * I * x))

/-- **The prefactor** at `a = ½` for `0 ≤ arg x ≤ π/3`. -/
lemma n62_d_pref {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + cexp (-(2 * π * I / 3))) /
      (1 + 2 * cexp (-(2 * π * I / 3)))) ^ (1 / 2 : ℂ) =
    ((-2 * π * I * x) / (2 * π)) ^ (1 / 2 : ℂ) * (3 : ℂ) ^ (-(1 / 4 : ℂ)) *
      cexp (π * I / 12) / z9_b x := by
  have hpi := Real.pi_pos
  have hs3 : 0 < Real.sqrt 3 := by positivity
  set ρ := ‖x‖ with hρ
  set φ := arg x with hφ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hx0
  have hxp : x = (ρ : ℂ) * cexp (φ * I) := (norm_mul_exp_arg_mul_I x).symm
  have hs3c : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs3.ne'
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast n51_dh_sqrt3
  have hA : 2 * π * (-2 * π * I * x) * (1 + cexp (-(2 * π * I / 3))) /
      (1 + 2 * cexp (-(2 * π * I / 3))) =
      ((4 * π ^ 2 * ρ / Real.sqrt 3 : ℝ) : ℂ) * cexp ((φ - π / 3 : ℝ) * I) := by
    have hE : cexp ((φ - π / 3 : ℝ) * I) = cexp (φ * I) * (1 / 2 - (Real.sqrt 3 / 2 : ℝ) * I) := by
      rw [show ((φ - π / 3 : ℝ) : ℂ) * I = φ * I + ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_add, exp_mul_I (((-(π / 3) : ℝ) : ℂ)), ← ofReal_cos, ← ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    rw [hE, n51_dh_W, hxp]
    have h1 : (1 : ℂ) + 2 * (-(1 / 2) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) =
        -((Real.sqrt 3 : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : (1 : ℂ) + (-(1 / 2) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) =
        1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by ring
    rw [h1, h2, div_eq_iff (mul_ne_zero (neg_ne_zero.2 hs3c) I_ne_zero)]
    push_cast
    field_simp
    ring_nf
  have hB : (-2 * π * I * x) / (2 * π) = ((ρ : ℝ) : ℂ) * cexp ((φ - π / 2 : ℝ) * I) := by
    rw [show ((φ - π / 2 : ℝ) : ℂ) * I = φ * I + -(((π / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, exp_mul_I (((π / 2 : ℝ) : ℂ)), ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two, hxp]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [hA, hB, n51_dh_sqrt_polar (by positivity) (by linarith) (by linarith),
    n51_dh_sqrt_polar hρ0 (by linarith) (by linarith)]
  have h34 : (3 : ℂ) ^ (-(1 / 4 : ℂ)) = ((1 / Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (-(1 / 4 : ℂ)) = ((-(1 / 4) : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_cpow (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), Real.rpow_neg
      (by norm_num), one_div]
    norm_num
  have hss : Real.sqrt (4 * π ^ 2 * ρ / Real.sqrt 3) =
      2 * π * Real.sqrt ρ / Real.sqrt (Real.sqrt 3) := by
    rw [Real.sqrt_div' _ hs3.le, Real.sqrt_mul' _ hρ0.le, Real.sqrt_mul' _ (by positivity),
      Real.sqrt_sq_eq_abs, abs_of_pos hpi, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h34, hss]
  have hq : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 hs3
  have hexp : cexp (((φ - π / 2 : ℝ) / 2 : ℝ) * I) * cexp (π * I / 12) =
      cexp (((φ - π / 3 : ℝ) / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hb : z9_b x ≠ 0 := n29_b_ne (n49_re_pos hx0 (n54_s_cone hx0 h0 h1))
  have hqc : ((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  rw [← hexp]
  push_cast
  field_simp

lemma n62_d_M6 {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    n54_s_M (1 / 2) (cexp (-(2 * π * I / 3))) x = n62_dM6 x := by
  rw [n54_s_M, n62_dM6, n62_d_pref hx0 h0 h1, n51_dh_V0]

/-- **The decaying half of v19 Theorem 6 at complex `x`**: uniformly for `0 ≤ arg x ≤ 60°`,
`I(1/(2b)) = M₆(x)·(1 + O(x))` and `I(b + 1/(2b)) = e^{−2πi/3}·M₆(x)·(1 + O(x))`,
`M₆ = n62_dM6`. -/
theorem n62_d_thm6 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖n29_FI δ x (1 / (2 * z9_b x)) - n62_dM6 x‖ ≤ C * ‖x‖ * ‖n62_dM6 x‖ ∧
      ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) * n62_dM6 x‖ ≤
        C * ‖x‖ * ‖cexp (-(2 * π * I / 3)) * n62_dM6 x‖ := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, x₁, hx₁, h⟩ :=
    n62_d_sector ha0 ha1 n51_dh_eq n51_dh_im le_rfl zero_le_one hδ hδ2
  obtain ⟨C', x₂, hx₂, h'⟩ :=
    n62_d_sector ha0 ha1 n51_dh_eq n51_dh_im zero_le_one le_rfl hδ hδ2
  refine ⟨max C C', min x₁ x₂, lt_min hx₁ hx₂, fun x hx0 hxx h0 h1 ↦ ⟨?_, ?_⟩⟩
  · have := h x hx0 (hxx.trans (min_le_left _ _)) h0 h1
    simp only [ofReal_zero, zero_mul, zero_add, Complex.exp_zero, one_mul,
      n62_d_M6 hx0 h0 h1] at this
    have e : ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by
      push_cast; field_simp
    rw [e] at this
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  · have := h' x hx0 (hxx.trans (min_le_right _ _)) h0 h1
    have hxr : 0 < x.re := n49_re_pos hx0 (n54_s_cone hx0 h0 h1)
    have e : (x + ((1 / 2 : ℝ) : ℂ)) / z9_b x = z9_b x + 1 / (2 * z9_b x) := by
      have hb := n29_b_ne hxr
      have hb2 := n29_b_sq hxr
      generalize z9_b x = b at hb hb2 ⊢
      rw [← hb2]; push_cast; field_simp
    simp only [ofReal_one, one_mul, n51_dh_log, n62_d_M6 hx0 h0 h1] at this
    rw [e] at this
    refine this.trans ?_
    gcongr
    exact le_max_right _ _

end MockTheta.N62
