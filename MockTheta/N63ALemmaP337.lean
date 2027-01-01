module

public import QSeries.Analytic.LaplaceAllOrders
import Mathlib.Tactic

/-!
# v248 Lemma P337: Laplace's method with complex `t` to all orders

The tagged form of `QSeries.Analytic.lao_laplace_all_orders`, with the coefficients
`c_k = QSeries.Analytic.lao_coeff N A₂ A B k` and the "in particular" clause
(`lao_coeff_zero`, `lao_coeff_one`).

Notation: the contour is parametrised by `s ∈ ℝ`, on the straight piece through the saddle
`w = w* + s·d`; `V` and the integrand `E` (times `dw/ds`) are functions of `s`. The Taylor data
at the saddle are `A₂ = V″(w*)d²`, `A_j = V^{(j)}(w*)d^j/j!` (`3 ≤ j ≤ 2N + 1`) and
`B_{m,l} = a_m^{(l)}(w*)d^l/l!` (`l < 2N`), so the amplitude `a_m(w* + sd)` is written
`a m s`.

* `n63_a_lemmaP337`: if `|V(s) − V₀ − A₂s²/2 − Σ_j A_j s^j| ≤ C|s|^{2N+2}`,
  `|a_m(s) − Σ_{l<2N} B_{m,l}s^l| ≤ C|s|^{2N}` and `|E − e^{V/t}Σ_{m<N} a_m t^m| ≤ C|t|^N|e^{V/t}|`
  near `s = 0`, (L1) and the global bound of (L2), then
  `∫ E ds = (2πt/(−A₂))^{1/2}e^{V₀/t}(Σ_{k<N} c_k t^k + O(|t|^N))` uniformly, with
  `c₀ = B₀₀` and, for `N ≥ 2`, the closed form of `c₁/c₀` of the text.
-/

@[expose] public section

open Complex MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N63

/-- The closed form of `c₁/a₀(w*)` of Lemma P337, in the derivatives at the saddle
(`V2 = V″(w*)`, `V3 = V‴(w*)`, `V4 = V⁗(w*)`, `a01 = a₀′(w*)`, `a02 = a₀″(w*)`), from the
`s`-coefficients `A₂ = V2·d²`, `A₃ = V3·d³/6`, `A₄ = V4·d⁴/24`, `B₀₁ = a01·d`, `B₀₂ = a02·d²/2`;
it does not depend on `d`. -/
theorem n63_a_c1_closed {N : ℕ} (hN : 2 ≤ N) (A2 : ℂ) (Aj : ℕ → ℂ) (B : ℕ → ℕ → ℂ)
    (d V2 V3 V4 a01 a02 : ℂ) (hd : d ≠ 0) (hV2 : V2 ≠ 0) (ha0 : B 0 0 ≠ 0)
    (hA2 : A2 = V2 * d ^ 2) (hA3 : Aj 3 = V3 * d ^ 3 / 6) (hA4 : Aj 4 = V4 * d ^ 4 / 24)
    (hB1 : B 0 1 = a01 * d) (hB2 : B 0 2 = a02 * d ^ 2 / 2) :
    lao_coeff N A2 Aj B 1 / B 0 0 = B 1 0 / B 0 0 + 1 / (-V2) * (a02 / (2 * B 0 0) -
      V3 * a01 / (2 * V2 * B 0 0) - V4 / (8 * V2) + 5 * V3 ^ 2 / (24 * V2 ^ 2)) := by
  rw [lao_coeff_one hN, hA2, hA3, hA4, hB1, hB2]
  field_simp
  ring

/-- **Lemma P337** of v248 (all-orders Laplace's method with a `t`-dependent amplitude): with
`M = (2πt/(−A₂))^{1/2}e^{V₀/t}`, `∫ E ds = M·(Σ_{k<N} c_k t^k + O(|t|^N))` uniformly, where
`c_k = lao_coeff N A₂ A B k` is the formal Gaussian expectation of the text written out as a finite
sum of products of the Taylor coefficients (independent of `t`, `d` and `arg x`); `c₀ = B₀₀`; for
`N ≥ 2`, `c₁` is given by `lao_coeff_one` and its quotient by `c₀` by `n63_a_c1_closed`.

Scope: the contour is parametrised by `s ∈ ℝ`, `w = w* + s·d` near `w*`, and (L1), (L2) are
stated in `s` (a contour of several pieces is reparametrised over `ℝ`, the factor `dw/ds` put
into `E`); the sector `0 ≤ arg x ≤ ε₀` is covered by uniformity in complex `t` with
`0 < |t| ≤ T₀`, the constants depending only on `N, c, r, C, A`. The holomorphy of `V` and
`a_m` on the disc enters only through the Taylor bounds `|V − V₀ − A₂s²/2 − Σ_{j≤2N+1} A_j s^j|
≤ C|s|^{2N+2}`, `|a_m − Σ_{l<2N} B_{m,l}s^l| ≤ C|s|^{2N}` with `|A_j|, |B_{m,l}| ≤ C`
(`A₂ = V″(w*)d²`, `A_j = V^{(j)}(w*)d^j/j!`, `B_{m,l} = a_m^{(l)}(w*)d^l/l!`), which is what
holomorphy gives; the Cauchy estimates are not formalised. `|A₂| ≤ A` is assumed. Principal
square root, which for `d = 1` is the one of the text (otherwise `d` is put into `E`).
[formalises: v248 Lemma P337] -/
theorem n63_a_lemmaP337 {N : ℕ} (hN : 1 ≤ N) {c r C A : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ →
      ∀ (V0 A2 : ℂ) (Aj : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (a : ℕ → ℝ → ℂ) (V E : ℝ → ℂ),
      ‖A2‖ ≤ A → (∀ j < 2 * N - 1, ‖Aj (j + 3)‖ ≤ C) → (∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C) →
      AEStronglyMeasurable E →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 -
        ∑ j ∈ Finset.range (2 * N - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
          C * |s| ^ (2 * N + 2)) →
      (∀ m < N, ∀ s : ℝ, |s| ≤ r →
        ‖a m s - ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l‖ ≤ C * |s| ^ (2 * N)) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖E s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖E s - cexp (V s / t) * ∑ m ∈ Finset.range N, a m s * t ^ m‖ ≤
        C * ‖t‖ ^ N * ‖cexp (V s / t)‖) →
      Integrable E ∧
      ‖(∫ s, E s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) *
          ∑ k ∈ Finset.range N, lao_coeff N A2 Aj B k * t ^ k‖ ≤
        K * ‖t‖ ^ N * ‖(2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ ∧
      lao_coeff N A2 Aj B 0 = B 0 0 ∧
      (2 ≤ N → lao_coeff N A2 Aj B 1 = B 1 0 + B 0 2 * (-1 / A2) +
        3 * B 0 1 * Aj 3 * (-1 / A2) ^ 2 + 3 * B 0 0 * Aj 4 * (-1 / A2) ^ 2 +
        15 / 2 * B 0 0 * Aj 3 ^ 2 * (-1 / A2) ^ 3) := by
  have hC' : 0 ≤ (N + 1 : ℝ) * C := by positivity
  have hCC : C ≤ (N + 1 : ℝ) * C := by
    have : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith
  obtain ⟨T₀, hT₀, K, hK⟩ := lao_laplace_all_orders hN hc hr hC' hA
  refine ⟨min T₀ 1, by positivity, K, fun t ht htT V0 A2 Aj B a V E hA2 hAj hB hEm hTay ha hL1
    hEb hEl ↦ ?_⟩
  have hT1 : ‖t‖ ≤ 1 := htT.trans (min_le_right _ _)
  suffices hamp : ∀ s : ℝ, |s| ≤ r → ‖E s - cexp (V s / t) * ∑ m ∈ Finset.range N,
      ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l * t ^ m‖ ≤
        (N + 1 : ℝ) * C * (‖t‖ + s ^ 2) ^ N * ‖cexp (V s / t)‖ by
    obtain ⟨h1, h2⟩ := hK t ht (htT.trans (min_le_left _ _)) V0 A2 Aj B V E hA2
      (fun j hj ↦ (hAj j hj).trans hCC) (fun m hm l hl ↦ (hB m hm l hl).trans hCC) hEm
      (fun s hs ↦ (hTay s hs).trans (by gcongr)) hL1
      (fun s ↦ (hEb s).trans (by gcongr)) hamp
    exact ⟨h1, h2, lao_coeff_zero hN A2 Aj B, fun h ↦ lao_coeff_one h A2 Aj B⟩
  intro s hs
  -- the amplitude: `E − e^{V/t}P = (E − e^{V/t}Σ a_m t^m) + e^{V/t}Σ (a_m − Σ B s^l) t^m`
  set e := cexp (V s / t)
  have hsplit : E s - e * ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N),
      B m l * (s : ℂ) ^ l * t ^ m = (E s - e * ∑ m ∈ Finset.range N, a m s * t ^ m) +
      e * ∑ m ∈ Finset.range N, (a m s - ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l) *
        t ^ m := by
    simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hσ : |s| ^ (2 * N) = (s ^ 2) ^ N := by rw [pow_mul, sq_abs]
  have hT0 : 0 ≤ ‖t‖ := norm_nonneg _
  have h1 : ‖t‖ ^ N ≤ (‖t‖ + s ^ 2) ^ N := pow_le_pow_left₀ hT0 (by nlinarith [sq_nonneg s]) N
  have h2 : (s ^ 2) ^ N ≤ (‖t‖ + s ^ 2) ^ N :=
    pow_le_pow_left₀ (sq_nonneg s) (by linarith) N
  have hsum : ‖∑ m ∈ Finset.range N, (a m s - ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l) *
      t ^ m‖ ≤ N * (C * (‖t‖ + s ^ 2) ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range N, ‖(a m s - ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l) *
        t ^ m‖ ≤ C * (‖t‖ + s ^ 2) ^ N := by
      intro m hm
      rw [norm_mul, norm_pow]
      have hm1 : ‖t‖ ^ m ≤ 1 := pow_le_one₀ hT0 hT1
      calc _ ≤ C * |s| ^ (2 * N) * 1 :=
            mul_le_mul (ha m (Finset.mem_range.1 hm) s hs) hm1 (by positivity) (by positivity)
        _ ≤ _ := by rw [mul_one, hσ]; gcongr
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : 0 ≤ ‖e‖ := norm_nonneg _
  calc _ ≤ ‖E s - e * ∑ m ∈ Finset.range N, a m s * t ^ m‖ + ‖e‖ * ‖∑ m ∈ Finset.range N,
        (a m s - ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l) * t ^ m‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ C * ‖t‖ ^ N * ‖e‖ + ‖e‖ * (N * (C * (‖t‖ + s ^ 2) ^ N)) := by
        gcongr; exact hEl s hs
    _ ≤ C * (‖t‖ + s ^ 2) ^ N * ‖e‖ + ‖e‖ * (N * (C * (‖t‖ + s ^ 2) ^ N)) := by gcongr
    _ = _ := by ring

end MockTheta.N63
