module

public import MockTheta.N75HT188c
public import MockTheta.N74BP165c
import Mathlib.Tactic

/-!
# v181 Theorem 188 for `b ≥ 0`: a factor `(−q)` without a sign and a factor `1/(−q)`

`ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, `f = Σ_n β_n I_n` with
`β_n = q^{E₂(n)}(−q)_n`, `I_n = Σ_m s^m q^{E₁(m)+bmn}/(−q)_m`, `E_β = Σ_k β_{Nk}`. For `b ≥ 0`:
`c₁e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)e^{k_c(v_c)/(N²t)}` (`n75_h_Eb_upper` for the upper bound,
a Gaussian sum over the blocks), `f/E_β → Ω⁺(ζ)`, and `N²t·log|f| → k_c(v_c)` where `Ω⁺ ≠ 0`
(`n75_h_thm188`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- The exponent of the Gaussian bound: `|e|v/2 − c(v − v_c/N)²/(2t) ≤ M + 1/4 − a₀|k − y|`
with `v = Nkt`, `a₀ = √c·N·√t/2`, `y = v_c/(N²t)`. -/
lemma n75_h_gauss_exp {N : ℕ} (hN : 0 < N) {c e : ℝ} (hc : 0 < c) {vc t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (k : ℕ) :
    |e| / 2 * (((N * k : ℕ) : ℝ) * t) - c / 2 * (((N * k : ℕ) : ℝ) * t - vc / N) ^ 2 / t ≤
      |e| * vc / (2 * N) + e ^ 2 / (4 * c) + 1 / 4 -
        Real.sqrt c * N * Real.sqrt t / 2 * |(k : ℝ) - vc / (N ^ 2 * t)| := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set x : ℝ := ((N * k : ℕ) : ℝ) * t - vc / N with hx
  set z : ℝ := (k : ℝ) - vc / (N ^ 2 * t) with hz
  have hxz : x = N * t * z := by rw [hx, hz]; push_cast; field_simp
  set a₀ : ℝ := Real.sqrt c * N * Real.sqrt t / 2 with ha₀
  have ha₀2 : a₀ ^ 2 = c * N ^ 2 * t / 4 := by
    rw [ha₀, div_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt ht.le]; ring
  -- step 1
  have h1 : |e| / 2 * (((N * k : ℕ) : ℝ) * t) = |e| / 2 * x + |e| * vc / (2 * N) := by
    rw [hx]; field_simp; ring
  -- step 2: `|e|x/2 ≤ cx²/(4t) + e²/(4c)`
  have h2 : |e| / 2 * x ≤ c * x ^ 2 / (4 * t) + e ^ 2 / (4 * c) := by
    have hsq : 0 ≤ c / (4 * t) * (x - |e| * t / c) ^ 2 := by positivity
    have e1 : c / (4 * t) * (x - |e| * t / c) ^ 2 =
        c * x ^ 2 / (4 * t) - |e| / 2 * x + |e| ^ 2 * t / (4 * c) := by field_simp; ring
    have e2 : |e| ^ 2 * t / (4 * c) ≤ e ^ 2 / (4 * c) := by
      rw [sq_abs]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg e) ht1) (by positivity)
    linarith
  -- step 3: `cx²/(4t) = a₀²z² ≥ a₀|z| − 1/4`
  have h3 : c * x ^ 2 / (4 * t) = a₀ ^ 2 * z ^ 2 := by
    rw [ha₀2, hxz]; field_simp
  have h4 : a₀ * |z| - 1 / 4 ≤ a₀ ^ 2 * z ^ 2 := by
    have := sq_nonneg (a₀ * |z| - 1 / 2)
    have e1 : (a₀ * |z|) ^ 2 = a₀ ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith
  have h5 : c / 2 * x ^ 2 / t = 2 * (c * x ^ 2 / (4 * t)) := by field_simp; ring
  rw [h1, h5]
  linarith

/-- The upper bound `|E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}` for `0 < t ≤ 1`. -/
lemma n75_h_Eb_upper {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hc : 0 < c) (hce : Even (c + e)) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun k ↦ ‖n75_d_beta180 ζ c e t (N * k)‖) ∧
      ‖n75_d_Eb N ζ c e t‖ ≤ C / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t)) := by
  obtain ⟨C₀, hC₀, hb⟩ := n75_d_beta180_gauss hN hζ hce hvc0 hvc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  set M : ℝ := |(e : ℝ)| * vc / (2 * N) + (e : ℝ) ^ 2 / (4 * c) + 1 / 4 with hM
  set σ₁ : ℝ := Real.sqrt c * N / 2 with hσ₁
  have hsc : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 hc'
  refine ⟨Real.exp C₀ * Real.exp M * (2 * Real.exp σ₁ * (1 + 2 / (Real.sqrt c * N))),
    by positivity, fun t ht ht1 ↦ ?_⟩
  set Ek := Real.exp (n75_d_k c vc / (N ^ 2 * t)) with hEk
  set a₀ : ℝ := Real.sqrt c * N * Real.sqrt t / 2 with ha₀
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have ha₀0 : 0 < a₀ := by positivity
  set y : ℝ := vc / (N ^ 2 * t) with hy
  have hterm : ∀ k : ℕ, ‖n75_d_beta180 ζ c e t (N * k)‖ ≤
      Real.exp C₀ * Ek * Real.exp M * Real.exp (-(a₀ * |(k : ℝ) - y|)) := by
    intro k
    refine (hb t ht (N * k)).trans ?_
    rw [mul_assoc (Real.exp C₀ * Ek), ← Real.exp_add M]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := n75_h_gauss_exp hN.pos (e := (e : ℝ)) hc' (vc := vc) ht ht1 k
    rw [← ha₀, ← hy] at this
    rw [hM]
    linarith
  obtain ⟨hgs, hgle⟩ := MockTheta.N74.n74_b_two_sided ha₀0 y
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    (hgs.mul_left (Real.exp C₀ * Ek * Real.exp M))
  refine ⟨hs, ?_⟩
  rw [n75_d_Eb]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum hterm (hgs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h1 : Real.exp a₀ ≤ Real.exp σ₁ := Real.exp_le_exp.2 (by
    rw [ha₀, hσ₁]
    have : Real.sqrt c * N * Real.sqrt t ≤ Real.sqrt c * N * 1 :=
      mul_le_mul_of_nonneg_left hst1 (by positivity)
    linarith)
  have h2 : 1 + 1 / a₀ ≤ (1 + 2 / (Real.sqrt c * N)) / Real.sqrt t := by
    rw [le_div_iff₀ hst, add_mul, one_mul]
    have e1 : 1 / a₀ * Real.sqrt t = 2 / (Real.sqrt c * N) := by
      rw [ha₀]; field_simp
    rw [e1]
    linarith
  calc Real.exp C₀ * Ek * Real.exp M * ∑' k : ℕ, Real.exp (-(a₀ * |(k : ℝ) - y|)) ≤
      Real.exp C₀ * Ek * Real.exp M * (2 * Real.exp a₀ * (1 + 1 / a₀)) :=
        mul_le_mul_of_nonneg_left hgle (by positivity)
    _ ≤ Real.exp C₀ * Ek * Real.exp M *
        (2 * Real.exp σ₁ * ((1 + 2 / (Real.sqrt c * N)) / Real.sqrt t)) := by
        gcongr
    _ = _ := by rw [hEk]; field_simp

/-- **Theorem 188** of v181, the case `b ≥ 0`: let `F₁ = 1/(−q)_m` with the sign `s = ±1` on `m`,
`F₂ = (−q)_n` without a sign, `ac > b²`, `β_n = q^{E₂(n)}(−q)_n`, `E_β = Σ_k β_{Nk}`. Then
`c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}`, `f/E_β → Ω⁺(ζ)`, and where
`Ω⁺(ζ) ≠ 0`, `N²t·log|f| → k_c(v_c)`.

Scope: `ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, integers `a > 0`, `b ≥ 0`,
`c, d, e` with `a + d`, `c + e` even and `ac − b² > 0`; `f = n75_h_f188 = Σ_n β_n I_n` (summed
over `m` first), `I_n = Σ_m s^m q^{E₁(m)+bmn}/(−q)_m`; `E_β = n75_d_Eb`; `v_c > 0` with
`c·v_c = log(1 + e^{−v_c})`, `k_c = n75_d_k c`; `Ω⁺(ζ) = n75_h_Omega188` (sums over `ZMod N`). The
bounds for `|E_β|` hold for small `t`. Not formalised: the case `b < 0`, the identification of
`κ(ζ)` with the census exponent, and the remarks on `N = 1` and on Theorem 166.
[formalises: v181 Theorem 188 (b ≥ 0)] -/
theorem n75_h_thm188 {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e))
    (hD : 0 < a * c - b ^ 2) (hs : s = 1 ∨ s = -1) (hb : 0 ≤ b) {vc : ℝ} (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc))) :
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
  have hvc' : c * vc = n60c_h vc := hvc
  obtain ⟨A, CI, hA, hCI, hblk⟩ := n75_h_f188_blocks hN hζ ha had hce hc hs hb hvc0 hvc'
  obtain ⟨c₂, hc₂, hmain⟩ := n75_h_main188 hN hζ ha had hce hc hs hb hvc0 hvc'
  obtain ⟨Cu, hCu, hup⟩ := n75_h_Eb_upper hN hζ hc hce hvc0 hvc'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hbounds : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₂ / 4 * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
      ‖n75_d_Eb N ζ c e t‖ ≤ Cu / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t)) := by
    filter_upwards [hmain 1 one_pos le_rfl, Ioo_mem_nhdsGT one_pos] with t h ht
    exact ⟨h.1, (hup t ht.1 ht.2.le).2⟩
  have hlim : Tendsto (fun t ↦ n75_h_f188 ζ s a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
      (𝓝 (n75_h_Omega188 N ζ s a b c d e vc)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hmain (min 1 (ε / 8)) (by positivity) (min_le_left _ _)] with t h
    have hEp : 0 < ‖n75_d_Eb N ζ c e t‖ := lt_of_lt_of_le (by positivity) h.1
    have hE0 : n75_d_Eb N ζ c e t ≠ 0 := norm_pos_iff.1 hEp
    rw [dist_eq_norm, show n75_h_f188 ζ s a b c d e t / n75_d_Eb N ζ c e t -
      n75_h_Omega188 N ζ s a b c d e vc = (n75_h_f188 ζ s a b c d e t -
        n75_h_Omega188 N ζ s a b c d e vc * n75_d_Eb N ζ c e t) / n75_d_Eb N ζ c e t by
      field_simp, norm_div, div_lt_iff₀ hEp]
    calc _ ≤ 4 * min 1 (ε / 8) * ‖n75_d_Eb N ζ c e t‖ := h.2
      _ ≤ 4 * (ε / 8) * ‖n75_d_Eb N ζ c e t‖ := by gcongr; exact min_le_right _ _
      _ < ε * ‖n75_d_Eb N ζ c e t‖ := by nlinarith
  refine ⟨fun t ht ht1 ↦ ⟨(hblk t ht ht1).2.2.2.1, (hblk t ht ht1).2.2.2.2.1⟩,
    ⟨c₂ / 4, Cu, by positivity, hCu, hbounds⟩, hlim, fun hΩ ↦ ?_⟩
  have hl := n75_d_log_limit2 (A := Cu) (c₁ := c₂ / 4) (κ := n75_d_k c vc / N ^ 2) hCu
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

end MockTheta.N75
