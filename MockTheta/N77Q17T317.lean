module

public import MockTheta.N77Q16T317
public import MockTheta.N24Series
public import QSeries.Analytic.SqSeriesCasoratian
import Mathlib.Tactic

/-!
# v280 Theorem 317 (1) whole and Theorem 317 whole: the non-vanishing for small `t > 0`

At `t > 0` (`x = it/2π`, `arg x = 90°`) the two jump values `PI(1/(2b)) = (κ/2)𝓑₂` and
`q^{1/2}PI(b + 1/(2b)) = −iq^{1/4}(κ/2)𝓑₁` do not vanish (`0 < t ≤ π²`). The proof is exact, not
asymptotic: with `G(y) = H(y; q) = Σ yᵐq^{m²/4}/(q; q)_m` (v6 §1),
`𝓑₂ = H_e(i)E₊(p) + H_o(i)E₊′(p)` and `𝓑₁ = H_e(iq^{1/2})E₊′(p) + H_o(iq^{1/2})E₊(p)`. At real
`q, p ∈ (0, 1)` the values `E₊(p)`, `E₊′(p)` are real and nonzero (`p ≤ ¼`), `H(−y) = conj H(y)`
for `y ∈ iℝ`, so `𝓑₂ = 0` forces `H(i) = H(−i) = 0` and `𝓑₁ = 0` forces
`H(iq^{1/2}) = H(−iq^{1/2}) = 0`; both contradict the Casoratian
`H(y)H(−q^{1/2}y) + H(−y)H(q^{1/2}y) = 2` (`QSeries.Analytic.sqSeries_casoratian`, i.e.
`X(q)N₀(q) + N₁(q)Y(q) = 1`).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
  QSeries.Modular
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- `H(y; q) = G(q^{1/4}; y)`. -/
lemma n77_q17_H_eq (x y : ℂ) : n21_H x y = sqSeries (qOf (x / 4)) y := by
  rw [n21_H, sqSeries]
  have e4 : qOf x = qOf (x / 4) ^ 4 := by rw [qOf_pow]; congr 1; push_cast; ring
  rw [e4]
  refine tsum_congr fun m ↦ ?_
  have : qOf (x / 4) ^ (m ^ 2) = qOf (m ^ 2 * x / 4) := by
    rw [qOf_pow]; congr 1; push_cast; ring
  rw [this]

/-- The point `x = it/2π`. -/
lemma n77_q17_im {s : ℝ} (hs : 0 < s) : 0 < (I * (s : ℂ) / (2 * π)).im := by
  have : (I * (s : ℂ) / (2 * π)).im = s / (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im,
      mul_im, I_re, I_im]
    simp
  rw [this]; positivity

lemma n77_q17_Q {s : ℝ} : qOf (I * (s : ℂ) / (2 * π) / 4) = ((Real.exp (-s / 4) : ℝ) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [qOf, Complex.ofReal_exp]; congr 1
  push_cast
  field_simp
  linear_combination (s : ℂ) * I_sq

lemma n77_q17_p {s : ℝ} (hs : 0 < s) :
    n21_p (I * (s : ℂ) / (2 * π)) = ((Real.exp (-(2 * π ^ 2 / s)) : ℝ) : ℂ) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [n21_p, qOf, Complex.ofReal_exp]; congr 1
  push_cast
  field_simp

/-- `conj` fixes `Σ sᵐ p^{m(m+1)/2}/(p²; p²)_m` for real `s`, `p`. -/
lemma n77_q17_conj_half {p s : ℂ} (hp : conj p = p) (hs : conj s = s) :
    conj (∑' m : ℕ, s ^ m * p ^ (m * (m + 1) / 2) / qPochhammer (p ^ 2) (p ^ 2) m) =
      ∑' m : ℕ, s ^ m * p ^ (m * (m + 1) / 2) / qPochhammer (p ^ 2) (p ^ 2) m := by
  rw [Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [map_div₀, map_mul, map_pow, qPochhammer, map_prod, map_sub, map_one, hp, hs]

lemma n77_q17_Epc (p : ℂ) : n24_Epc p =
    ∑' m : ℕ, (1 : ℂ) ^ m * p ^ (m * (m + 1) / 2) / qPochhammer (p ^ 2) (p ^ 2) m := by
  rw [n24_Epc]; simp only [one_pow, one_mul]

/-- `E₊(p)`, `E₊′(p)` at `p = e^{−2π²/t}` (`0 < t ≤ π²`): real and nonzero. -/
lemma n77_q17_E {s : ℝ} (hs : 0 < s) (hs1 : s ≤ π ^ 2) :
    conj (n24_Ep (n21_p (I * (s : ℂ) / (2 * π)))) = n24_Ep (n21_p (I * (s : ℂ) / (2 * π))) ∧
    conj (n24_Epc (n21_p (I * (s : ℂ) / (2 * π)))) = n24_Epc (n21_p (I * (s : ℂ) / (2 * π))) ∧
    n24_Ep (n21_p (I * (s : ℂ) / (2 * π))) ≠ 0 ∧ n24_Epc (n21_p (I * (s : ℂ) / (2 * π))) ≠ 0 := by
  have hpi := Real.pi_pos
  rw [n77_q17_p hs]
  set e := Real.exp (-(2 * π ^ 2 / s))
  have hc : conj (e : ℂ) = e := Complex.conj_ofReal e
  have hn : ‖(e : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : 2 ≤ 2 * π ^ 2 / s := by rw [le_div_iff₀ hs]; nlinarith
    have h3 : e ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h5 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [h5] at h3
    calc e ≤ (Real.exp 2)⁻¹ := h3
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n24_Ep]; exact n77_q17_conj_half hc (by simp)
  · rw [n77_q17_Epc]; exact n77_q17_conj_half hc (by simp)
  · rw [n24_Ep]; exact halfTri_ne_zero hn (by simp)
  · rw [n77_q17_Epc]; exact halfTri_ne_zero hn (by simp)

/-- If `g = H(y)`, `conj g = H(−y)` and `E`, `E′` are real and nonzero, then
`H_e(y)E + H_o(y)E′ = 0` forces `g = 0`. -/
lemma n77_q17_comb {g E F : ℂ} (hE : conj E = E) (hF : conj F = F) (hE0 : E ≠ 0) (hF0 : F ≠ 0)
    (h : (g + conj g) / 2 * E + (g - conj g) / 2 * F = 0) : g = 0 := by
  have hEr : E = (E.re : ℂ) := (Complex.conj_eq_iff_re.1 hE).symm
  have hFr : F = (F.re : ℂ) := (Complex.conj_eq_iff_re.1 hF).symm
  have hEr0 : E.re ≠ 0 := fun h0 ↦ hE0 (by rw [hEr, h0]; simp)
  have hFr0 : F.re ≠ 0 := fun h0 ↦ hF0 (by rw [hFr, h0]; simp)
  rw [hEr, hFr] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [add_re, mul_re, div_ofNat_re, conj_re, add_self_div_two, ofReal_re, div_ofNat_im,
    add_im, conj_im, add_neg_cancel, zero_div, ofReal_im, mul_zero, sub_zero, sub_re, sub_self,
    zero_mul, sub_im, sub_neg_eq_add, add_zero, zero_re, mul_eq_zero, mul_im, zero_add,
    zero_im] at h1 h2
  apply Complex.ext
  · rcases h1 with h1 | h1
    · simpa using h1
    · exact absurd h1 hEr0
  · rcases h2 with h2 | h2
    · simpa using h2
    · exact absurd h2 hFr0

/-- **`𝓑₂ ≠ 0`, `𝓑₁ ≠ 0` and `κ ≠ 0` at `x = it/2π`, `0 < t ≤ π²`.** -/
theorem n77_q17_B_ne {s : ℝ} (hs : 0 < s) (hs1 : s ≤ π ^ 2) :
    n24_B2 (I * (s : ℂ) / (2 * π)) ≠ 0 ∧ n24_B1 (I * (s : ℂ) / (2 * π)) ≠ 0 ∧
    n24_kappa (I * (s : ℂ) / (2 * π)) ≠ 0 := by
  set x := I * (s : ℂ) / (2 * π) with hxdef
  have hx := n77_q17_im hs
  obtain ⟨cE, cF, hE0, hF0⟩ := n77_q17_E hs hs1
  set Q := qOf (x / 4) with hQdef
  have hQr : conj Q = Q := by rw [hQdef, n77_q17_Q]; exact Complex.conj_ofReal _
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hQ1 : ‖Q‖ < 1 := by
    rw [hQdef, n77_q17_Q, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hcas := sqSeries_casoratian hQ0 hQ1 I
  have hconj : ∀ y : ℂ, conj (n21_H x y) = n21_H x (conj y) := fun y ↦ by
    rw [n77_q17_H_eq, n77_q17_H_eq, conj_sqSeries hQr]
  have hQ2 : qOf (x / 2) = Q ^ 2 := by
    rw [hQdef, qOf_pow]; congr 1; push_cast; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `𝓑₂ = H_e(i)E₊ + H_o(i)E₊′`
    rw [n24_B2, ← n24_He_I hx, ← n24_Ho_I hx, n21_He, n21_Ho] at h
    have hm : n21_H x (-I) = conj (n21_H x I) := by rw [hconj, conj_I]
    rw [hm] at h
    have g0 := n77_q17_comb cE cF hE0 hF0 h
    have g1 : n21_H x (-I) = 0 := by rw [hm, g0, map_zero]
    rw [n77_q17_H_eq] at g0 g1
    rw [g0, g1] at hcas
    norm_num at hcas
  · -- `𝓑₁ = H_e(iq^{1/2})E₊′ + H_o(iq^{1/2})E₊`
    have e1 : n24_B1 x = n21_He x (I * qOf (x / 2)) * n24_Epc (n21_p x) +
        n21_Ho x (I * qOf (x / 2)) * n24_Ep (n21_p x) := by
      rw [n24_B1, n24_He_Iq hx, n24_Ho_Iq hx]
    rw [e1, n21_He, n21_Ho] at h
    have hm : n21_H x (-(I * qOf (x / 2))) = conj (n21_H x (I * qOf (x / 2))) := by
      rw [hconj, map_mul, conj_I, hQ2, map_pow, hQr]; ring_nf
    rw [hm] at h
    have g0 := n77_q17_comb cF cE hF0 hE0 h
    have g1 : n21_H x (-(I * qOf (x / 2))) = 0 := by rw [hm, g0, map_zero]
    rw [hQ2, n77_q17_H_eq, ← hQdef, mul_comm I] at g0 g1
    rw [g0, g1] at hcas
    norm_num at hcas
  · -- `c·p^{1/8} = κ/(2P)` with `c ≠ 0`
    have hk := n24_c_kappa hx
    rw [h, zero_div] at hk
    have hc : n21_c x ≠ 0 := by
      unfold n21_c
      refine mul_ne_zero (mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) ?_)
        (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
      exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    exact mul_ne_zero hc (Complex.exp_ne_zero _) hk

/-- **The non-vanishing for small `t > 0`** (`arg x = 90°`): for `0 < t ≤ π²`,
`PI(1/(2b)) ≠ 0` and `q^{1/2}PI(b + 1/(2b)) ≠ 0` at `x = it/2π`.
Scope: the text argues via v279 Theorem 313 and analytic continuation from `ε < 90°`; here the
proof is exact (Casoratian `X(q)N₀(q) + N₁(q)Y(q) = 1` with the reality of `X, N₁, E₊, E₊′`).
[formalises: v280 Theorem 317 (1, the non-vanishing for small t > 0)] -/
theorem n77_q17_nonvanish (s : ℝ) (hs : 0 < s) (hs1 : s ≤ π ^ 2) :
    n33_P (I * (s : ℂ) / (2 * π)) *
      n33_FI (I * (s : ℂ) / (2 * π)) (1 / (2 * z9_b (I * (s : ℂ) / (2 * π)))) ≠ 0 ∧
    n77_q16_V0 s ≠ 0 := by
  have hx := n77_q17_im hs
  obtain ⟨h2, h1, hk⟩ := n77_q17_B_ne hs hs1
  refine ⟨?_, ?_⟩
  · rw [n77_q15_PI_B2 hx]
    exact mul_ne_zero (div_ne_zero hk two_ne_zero) h2
  · rw [n77_q16_V0, n77_q16_PI_B1 hx]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
      (Complex.exp_ne_zero _)) (div_ne_zero hk two_ne_zero)) h1

/-- **v280 Theorem 317 (1)**: `n77_q16_thm317_one` (the jumps of `ψ₁*` and `ψ₀*` across
`[−19°, −16°]` and `[16°, 19°]`, their `𝓑₂`, `𝓑₁` forms, the non-vanishing at small real `x > 0`
and the singularities in both wedges) together with the non-vanishing of `PI(1/(2b))` and
`q^{1/2}PI(b + 1/(2b))` for `0 < t ≤ π²` (`n77_q17_nonvanish`).
Scope: as in `n77_q16_thm317_one`; supersedes it.
[formalises: v280 Theorem 317 (1)] -/
theorem n77_q17_thm317_one :
    ((n77_q15_T317h ∧
    (∀ t : ℂ, 0 < t.re → n33_P (I * t / (2 * π)) *
      n33_FI (I * t / (2 * π)) (1 / (2 * z9_b (I * t / (2 * π)))) =
        n24_kappa (I * t / (2 * π)) / 2 * n24_B2 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (((1 / 2 : ℝ) : ℂ) / z9_b x) ≠ 0) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg 16) (n77_m9_deg 19)) ∧
    ((∃ R : ℝ, 0 < R ∧ n77_q16_Jump0 R (n77_m9_deg (-19)) (n77_m9_deg (-16)) n77_q16_V0 ∧
      n77_q16_Jump0 R (n77_m9_deg 16) (n77_m9_deg 19) (fun t ↦ -conj (n77_q16_V0 (conj t))) ∧
      (∀ s : ℝ, 0 < s → s < R * Real.cos (n77_m9_deg 19) →
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg 16) (n77_m9_deg 19)) ∧
      (∀ x : ℝ, 0 < x → 2 * π * x < R * Real.sin (n77_m9_deg 16) →
        n62_s_t x ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)))) ∧
    (∀ t : ℂ, 0 < t.re → n77_q16_V0 t = -I * qOf (I * t / (2 * π) / 4) *
      (n24_kappa (I * t / (2 * π)) / 2) * n24_B1 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) ≠ 0) ∧
    n77_q16_NoCont0 (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q16_NoCont0 (n77_m9_deg 16) (n77_m9_deg 19))) ∧
    (∀ s : ℝ, 0 < s → s ≤ π ^ 2 →
      n33_P (I * (s : ℂ) / (2 * π)) *
        n33_FI (I * (s : ℂ) / (2 * π)) (1 / (2 * z9_b (I * (s : ℂ) / (2 * π)))) ≠ 0 ∧
      n77_q16_V0 s ≠ 0) :=
  ⟨n77_q16_thm317_one, n77_q17_nonvanish⟩

/-- **v280 Theorem 317**: part (1) (`n77_q17_thm317_one`) and part (2) with the literal state
integral (`n77_q13_thm317_twoL`).
Scope: as in the two parts (part (2) with the corrected pair `(−45°, −13°)`).
[formalises: v280 Theorem 317] -/
theorem n77_q17_thm317 :
    (((n77_q15_T317h ∧
    (∀ t : ℂ, 0 < t.re → n33_P (I * t / (2 * π)) *
      n33_FI (I * t / (2 * π)) (1 / (2 * z9_b (I * t / (2 * π)))) =
        n24_kappa (I * t / (2 * π)) / 2 * n24_B2 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (((1 / 2 : ℝ) : ℂ) / z9_b x) ≠ 0) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q13_NoCont (1 / 2) (n77_m9_deg 16) (n77_m9_deg 19)) ∧
    ((∃ R : ℝ, 0 < R ∧ n77_q16_Jump0 R (n77_m9_deg (-19)) (n77_m9_deg (-16)) n77_q16_V0 ∧
      n77_q16_Jump0 R (n77_m9_deg 16) (n77_m9_deg 19) (fun t ↦ -conj (n77_q16_V0 (conj t))) ∧
      (∀ s : ℝ, 0 < s → s < R * Real.cos (n77_m9_deg 19) →
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
        (s : ℂ) ∈ n77_q13_ovl R (n77_m9_deg 16) (n77_m9_deg 19)) ∧
      (∀ x : ℝ, 0 < x → 2 * π * x < R * Real.sin (n77_m9_deg 16) →
        n62_s_t x ∈ n77_q13_ovl R (n77_m9_deg (-19)) (n77_m9_deg (-16)))) ∧
    (∀ t : ℂ, 0 < t.re → n77_q16_V0 t = -I * qOf (I * t / (2 * π) / 4) *
      (n24_kappa (I * t / (2 * π)) / 2) * n24_B1 (I * t / (2 * π))) ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ →
      n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) ≠ 0) ∧
    n77_q16_NoCont0 (n77_m9_deg (-19)) (n77_m9_deg (-16)) ∧
    n77_q16_NoCont0 (n77_m9_deg 16) (n77_m9_deg 19))) ∧
    (∀ s : ℝ, 0 < s → s ≤ π ^ 2 →
      n33_P (I * (s : ℂ) / (2 * π)) *
        n33_FI (I * (s : ℂ) / (2 * π)) (1 / (2 * z9_b (I * (s : ℂ) / (2 * π)))) ≠ 0 ∧
      n77_q16_V0 s ≠ 0)) ∧
    ((∀ a : ℝ, 1 / 20 ≤ a → a ≤ 3 / 25 →
      n77_q13_JumpL a (n77_m9_deg (-150)) (n77_m9_deg (-25)) ∧
      n77_q13_T317C a (n77_m9_deg (-150)) (n77_m9_deg (-25))) ∧
    (∀ a : ℝ, 3 / 25 ≤ a → a ≤ 11 / 50 →
      n77_q13_JumpL a (n77_m9_deg (-110)) (n77_m9_deg (-20)) ∧
      n77_q13_T317C a (n77_m9_deg (-110)) (n77_m9_deg (-20))) ∧
    (∀ a : ℝ, 1 / 5 ≤ a → a ≤ 2 / 5 → n77_q13_JumpL a (n77_m9_deg (-70)) (n77_m9_deg (-15)) ∧
      n77_q13_T317C a (n77_m9_deg (-70)) (n77_m9_deg (-15))) ∧
    (∀ a : ℝ, 7 / 20 ≤ a → a ≤ 11 / 20 →
      n77_q13_JumpL a (n77_m9_deg (-45)) (n77_m9_deg (-13)) ∧
      n77_q13_T317C a (n77_m9_deg (-45)) (n77_m9_deg (-13)))) :=
  ⟨n77_q17_thm317_one, n77_q13_thm317_twoL⟩

end MockTheta.N77
