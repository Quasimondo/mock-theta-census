module

public import MockTheta.N75HT188g
import Mathlib.Tactic

/-!
# v181 Theorem 188: both cases

The case `b < 0` with `(a − ½)c ≥ b²` and `|b|v_c < log 2` (`n75_h_thm188_neg`), and the whole
theorem (`n75_h_thm188_all`), with the case `b ≥ 0` of `n75_h_thm188`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60 MockTheta.N74

/-- From the window estimate and the upper bound: the bounds for `|E|`, `f/E → Ω` and
`N²t·log|f| → k`. -/
lemma n75_h_conclude {N : ℕ} (hNr : (0 : ℝ) < N) {f E : ℝ → ℂ} {Ω : ℂ} {k c₂ Cu : ℝ}
    (hc₂ : 0 < c₂) (hCu : 0 < Cu)
    (hmain : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₂ / 4 * Real.exp (k / (N ^ 2 * t)) ≤ ‖E t‖ ∧ ‖f t - Ω * E t‖ ≤ 4 * η * ‖E t‖)
    (hup : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖E t‖ ≤ Cu / Real.sqrt t * Real.exp (k / (N ^ 2 * t))) :
    (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₁ * Real.exp (k / (N ^ 2 * t)) ≤ ‖E t‖ ∧
      ‖E t‖ ≤ C / Real.sqrt t * Real.exp (k / (N ^ 2 * t))) ∧
    Tendsto (fun t ↦ f t / E t) (𝓝[>] 0) (𝓝 Ω) ∧
    (Ω ≠ 0 → Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖f t‖) (𝓝[>] 0) (𝓝 k)) := by
  have hbounds : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₂ / 4 * Real.exp (k / (N ^ 2 * t)) ≤ ‖E t‖ ∧
      ‖E t‖ ≤ Cu / Real.sqrt t * Real.exp (k / (N ^ 2 * t)) := by
    filter_upwards [hmain 1 one_pos le_rfl, Ioo_mem_nhdsGT one_pos] with t h ht
    exact ⟨h.1, hup t ht.1 ht.2.le⟩
  have hlim : Tendsto (fun t ↦ f t / E t) (𝓝[>] 0) (𝓝 Ω) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hmain (min 1 (ε / 8)) (by positivity) (min_le_left _ _)] with t h
    have hEp : 0 < ‖E t‖ := lt_of_lt_of_le (by positivity) h.1
    have hE0 : E t ≠ 0 := norm_pos_iff.1 hEp
    rw [dist_eq_norm, show f t / E t - Ω = (f t - Ω * E t) / E t by field_simp, norm_div,
      div_lt_iff₀ hEp]
    calc _ ≤ 4 * min 1 (ε / 8) * ‖E t‖ := h.2
      _ ≤ 4 * (ε / 8) * ‖E t‖ := by gcongr; exact min_le_right _ _
      _ < ε * ‖E t‖ := by nlinarith
  refine ⟨⟨c₂ / 4, Cu, by positivity, hCu, hbounds⟩, hlim, fun hΩ ↦ ?_⟩
  have hl := n75_d_log_limit2 (A := Cu) (c₁ := c₂ / 4) (κ := k / N ^ 2) hCu
    (by positivity) hΩ ?_ hlim
  · have := hl.const_mul ((N : ℝ) ^ 2)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    refine this.congr fun t ↦ ?_
    ring
  · filter_upwards [hbounds, Ioo_mem_nhdsGT one_pos] with t h ht
    rw [div_div]
    refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
    have hst : Real.sqrt t ≥ t := by
      have := Real.sqrt_le_sqrt ht.2.le
      rw [Real.sqrt_one] at this
      nlinarith [Real.sq_sqrt ht.1.le, Real.sqrt_nonneg t]
    exact div_le_div_of_nonneg_left hCu.le ht.1 hst

/-- **Theorem 188** of v181, the case `b < 0`: if `(a − ½)c ≥ b²` and `|b|·v_c < log 2`, then
`c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}`, `f/E_β → Ω⁺(ζ)`, and where
`Ω⁺(ζ) ≠ 0`, `N²t·log|f| → k_c(v_c)`.

Scope: notation and setting of `n75_h_thm188`, with `b < 0`; the double series converges
absolutely (Lemma P167 of v174, `N74.n74_b_norm_f_le`), and `f = Σ_n β_n I_n` is its sum. The
bounds for `|E_β|` hold for small `t`. Not formalised: the identification of `κ(ζ)` with the census
exponent, and the remarks on `N = 1` and on Theorem 166.
[formalises: v181 Theorem 188 (b < 0)] -/
theorem n75_h_thm188_neg {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e))
    (hD : 0 < a * c - b ^ 2) (hs : s = 1 ∨ s = -1) (hb : b < 0)
    (hab : (b : ℝ) ^ 2 ≤ ((a : ℝ) - 1 / 2) * c) {vc : ℝ} (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc))) (hlog : |(b : ℝ)| * vc < Real.log 2) :
    (∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n) ∧
      Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k))) ∧
    (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₁ * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
      ‖n75_d_Eb N ζ c e t‖ ≤ C / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t))) ∧
    Tendsto (fun t ↦ n75_h_f188 ζ s a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
      (𝓝 (n75_h_Omega188 N ζ s a b c d e vc)) ∧
    (n75_h_Omega188 N ζ s a b c d e vc ≠ 0 →
      Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_h_f188 ζ s a b c d e t‖) (𝓝[>] 0)
        (𝓝 (n75_d_k c vc))) := by
  have hc : 0 < c := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg b]
  have hD' : b ^ 2 < a * c := by linarith
  have hvc' : c * vc = n60c_h vc := hvc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
    nlinarith
  obtain ⟨c₂, hc₂, hmain⟩ := n75_h_main188_neg hN hζ ha had hce hc hD' hs hb hab hvc0 hvc' hlog
  obtain ⟨Cu, hCu, hup⟩ := n75_h_Eb_upper hN hζ hc hce hvc0 hvc'
  refine ⟨fun t ht ht1 ↦ ?_, n75_h_conclude hNr hc₂ hCu hmain fun t ht ht1 ↦ (hup t ht ht1).2⟩
  have htt : t ≤ 1 := by nlinarith
  exact ⟨(n75_h_decomp_neg hN hζ ha had hce hc hD' hs ht htt).2.1, (hup t ht htt).1.of_norm⟩

/-- **Theorem 188** of v181 (a factor `(−q)` without a sign and a factor `1/(−q)`): suppose
`b ≥ 0`, or `b < 0` with `(a − ½)c ≥ b²` and `|b|·v_c < log 2`. Then
`c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}` and `f/E_β → Ω⁺(ζ)`; where
`Ω⁺(ζ) ≠ 0`, `N²t·log|f| → k_c(v_c)` (so `κ(ζ) = k_c(v_c)/(4π²)`).

Scope: `ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`; integers `a > 0`, `b, c, d,
e` with `a + d`, `c + e` even and `ac > b²`, `s = ±1`; `f = n75_h_f188 = Σ_n β_n I_n` (the double
series summed over `m` first; it converges absolutely), `β_n = q^{E₂(n)}(−q)_n`,
`I_n = Σ_m s^m q^{E₁(m)+bmn}/(−q)_m`, `E_β = n75_d_Eb`; `v_c > 0` with `c·v_c = log(1 + e^{−v_c})`,
`k_c = n75_d_k c`; `Ω⁺(ζ) = n75_h_Omega188` (sums over `ZMod N`, `x = e^{−v_c/N}`). The bounds for
`|E_β|` hold for small `t`. The closing remarks of the statement (`N = 1` is Theorem 169 of v174,
`(2, 1, 1)` with `s = +1` is Theorem 166 of v172) are consistency remarks and not restated.
[formalises: v181 Theorem 188] -/
theorem n75_h_thm188_all {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e))
    (hD : 0 < a * c - b ^ 2) (hs : s = 1 ∨ s = -1) {vc : ℝ} (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc)))
    (hyp : 0 ≤ b ∨ (b < 0 ∧ (b : ℝ) ^ 2 ≤ ((a : ℝ) - 1 / 2) * c ∧
      |(b : ℝ)| * vc < Real.log 2)) :
    (∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n) ∧
      Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k))) ∧
    (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₁ * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
      ‖n75_d_Eb N ζ c e t‖ ≤ C / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t))) ∧
    Tendsto (fun t ↦ n75_h_f188 ζ s a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
      (𝓝 (n75_h_Omega188 N ζ s a b c d e vc)) ∧
    (n75_h_Omega188 N ζ s a b c d e vc ≠ 0 →
      Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_h_f188 ζ s a b c d e t‖) (𝓝[>] 0)
        (𝓝 (n75_d_k c vc))) := by
  rcases hyp with hb | ⟨hb, hab, hlog⟩
  · exact n75_h_thm188 hN hζ ha had hce hD hs hb hvc0 hvc
  · exact n75_h_thm188_neg hN hζ ha had hce hD hs hb hab hvc0 hvc hlog

end MockTheta.N75
