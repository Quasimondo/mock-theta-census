module

public import MockTheta.N77R14Lap
public import MockTheta.N77R11T322h
import Mathlib.Tactic

/-!
# v281 Lemma P391 and Theorem 322 without hypotheses

By `n77_r12_dec`, `ω₀`'s coefficient is `a_n = Σ_{r<k} ζ^{c_r}/(q; q)_∞ · Σ'_j F_r(j)`. The sum over
`j` is the main-ray integral `∫_{(ε,∞)} F_r(u/t')du/t'` up to `O(|t||(q; q)_∞||e^X|)`
(`n77_r14_rest`, uniformly in `n`); the main ray is
`(q; q)_∞·amp·G_r(w*)e^X + O(|t||(q; q)_∞||e^X|)` for fixed `n` (`n77_r14_lap1`) and
`O(|(q; q)_∞||e^X|)` uniformly in `n` (`n77_r14_lap2`); and
`Σ_r ζ^{c_r}·amp·G_r(w*) = A₀B(n)` (`n77_r14_const`). This gives Lemma P391 (1), (2), hence the
whole lemma (`n77_r11_P391_of_12`) and Theorem 322 without hypotheses.
-/

open Complex Finset Set Filter Topology MeasureTheory QSeries.Modular QSeries.Analytic
open MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

lemma n77_r14_norm_zeta (h : ℤ) (k : ℕ) (c : ℕ) : ‖qOf ((h : ℂ) / k) ^ c‖ = 1 := by
  rw [norm_pow, show ((h : ℂ) / k) = (((h : ℝ) / k : ℝ) : ℂ) by push_cast; rfl,
    norm_qOf_ofReal, one_pow]

/-- **v281 Lemma P391 (1), (2).** For odd `k`, `gcd(h, k) = 1`, on the sector `|arg t| ≤ π/4`:
(1) for each `n`, `a_n(t) = A₀B(n)e^X + O(|t||e^X|)`; (2) `|a_n(t)| ≤ C|e^X|` uniformly in `n`,
where `a_n` is the `n`-th coefficient of `ω₀` at the cusp `h/k` and `X = π²/(20k²t)`.

Scope: (1) is stated with an absolute error `O(|t||e^X|)` (the text's relative form
`A₀B(n)e^X(1 + O(t))` does not hold literally when `B(n) = 0`).
[formalises: v281 Lemma P391 (1 and 2)] -/
theorem n77_r14_P391_12 {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    (∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖n74_d_a (cuspQ h k t) n - n77_r10_A0 h k * n77_r10_B h k n * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ * ‖cexp (n77_r10_X k t)‖) ∧
    (∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n : ℕ,
      ‖n74_d_a (cuspQ h k t) n‖ ≤ C * ‖cexp (n77_r10_X k t)‖) := by
  obtain ⟨ε, hε, hε1, C1, δ1, hδ1, hR⟩ := n77_r14_rest (h := h) hk hc
  obtain ⟨C3, δ3, hδ3, hL2⟩ := n77_r14_lap2 (h := h) hk hc hε
  constructor
  · intro n
    obtain ⟨C2, δ2, hδ2, hL1⟩ := n77_r14_lap1 (h := h) hk hc hε hε1 n
    refine ⟨k * (C1 + C2), min δ1 δ2, lt_min hδ1 hδ2, fun t ht htd ↦ ?_⟩
    have htre := n77_r10_Sec_re ht
    have hQ0 := n77_r12_qq_ne h k htre
    set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)
    rw [n77_r12_dec hk htre, ← n77_r14_const hk hc n, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r ∈ range k, ‖qOf ((h : ℂ) / k) ^ n77_r12_c n r / Q *
        ∑' j : ℕ, n77_r12_F h k n r t j - qOf ((h : ℂ) / k) ^ n77_r12_c n r *
          ((n77_r14_amp k : ℂ) * n77_r14_G h k n r (n77_r13_ws : ℂ)) * cexp (n77_r10_X k t)‖ ≤
        (C1 + C2) * ‖t‖ * ‖cexp (n77_r10_X k t)‖ := by
      intro r hr
      have hr' := Finset.mem_range.1 hr
      set I := ∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)
      have e : qOf ((h : ℂ) / k) ^ n77_r12_c n r / Q * ∑' j : ℕ, n77_r12_F h k n r t j -
          qOf ((h : ℂ) / k) ^ n77_r12_c n r *
            ((n77_r14_amp k : ℂ) * n77_r14_G h k n r (n77_r13_ws : ℂ)) * cexp (n77_r10_X k t) =
          qOf ((h : ℂ) / k) ^ n77_r12_c n r / Q * (((∑' j : ℕ, n77_r12_F h k n r t j) - I) +
            (I - Q * ((n77_r14_amp k : ℂ) * n77_r14_G h k n r (n77_r13_ws : ℂ)) *
              cexp (n77_r10_X k t))) := by
        field_simp; ring
      rw [e, norm_mul, norm_div, n77_r14_norm_zeta]
      have h1 := hR t ht (htd.trans_le (min_le_left _ _)) n r hr'
      have h2 := hL1 r hr' t ht (htd.trans_le (min_le_right _ _))
      have hQ := norm_pos_iff.2 hQ0
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hQ]
      calc _ ≤ C1 * ‖t‖ * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ +
            C2 * ‖t‖ * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = _ := by ring
    calc _ ≤ ∑ r ∈ range k, (C1 + C2) * ‖t‖ * ‖cexp (n77_r10_X k t)‖ := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · refine ⟨k * (C1 + C3), min (min δ1 δ3) 1, lt_min (lt_min hδ1 hδ3) one_pos,
      fun t ht htd n ↦ ?_⟩
    have htre := n77_r10_Sec_re ht
    have hQ0 := n77_r12_qq_ne h k htre
    have hT1 : ‖t‖ ≤ 1 := htd.le.trans (min_le_right _ _)
    set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)
    rw [n77_r12_dec hk htre]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r ∈ range k, ‖qOf ((h : ℂ) / k) ^ n77_r12_c n r / Q *
        ∑' j : ℕ, n77_r12_F h k n r t j‖ ≤ (C1 + C3) * ‖cexp (n77_r10_X k t)‖ := by
      intro r hr
      have hr' := Finset.mem_range.1 hr
      set I := ∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)
      have h1 := hR t ht (htd.trans_le ((min_le_left _ _).trans (min_le_left _ _))) n r hr'
      have h2 := hL2 t ht (htd.trans_le ((min_le_left _ _).trans (min_le_right _ _))) n r hr'
      have hQ := norm_pos_iff.2 hQ0
      rw [norm_mul, norm_div, n77_r14_norm_zeta, div_mul_eq_mul_div, one_mul, div_le_iff₀ hQ,
        show (∑' j : ℕ, n77_r12_F h k n r t j) = ((∑' j : ℕ, n77_r12_F h k n r t j) - I) + I by
          ring]
      have hC1 : 0 ≤ C1 := by
        have := (norm_nonneg _).trans h1
        by_contra hneg; push Not at hneg
        have : C1 * ‖t‖ * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ < 0 := by
          have := norm_pos_iff.2 ht.1
          have := norm_pos_iff.2 (Complex.exp_ne_zero (n77_r10_X k t))
          have : C1 * ‖t‖ < 0 := mul_neg_of_neg_of_pos hneg (by assumption)
          nlinarith [mul_neg_of_neg_of_pos this hQ]
        linarith
      have hE := norm_nonneg (cexp (n77_r10_X k t))
      calc _ ≤ C1 * ‖t‖ * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ +
            C3 * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ C1 * 1 * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ + C3 * ‖Q‖ * ‖cexp (n77_r10_X k t)‖ := by
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ r ∈ range k, (C1 + C3) * ‖cexp (n77_r10_X k t)‖ := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **v281 Lemma P391.** For odd `k` and `gcd(h, k) = 1`, `n77_r10_P391 h k` holds: parts (1),
(2) (`n77_r14_P391_12`) and (3) (`n77_r11_P391_three`), via `n77_r11_P391_of_12`.

Scope: (1) is stated with an absolute error `O(|t||e^X|)` (see `n77_r10_P391`).
[formalises: v281 Lemma P391] -/
theorem n77_r14_P391 {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) : n77_r10_P391 h k :=
  n77_r11_P391_of_12 hk hc (n77_r14_P391_12 hk hc).1 (n77_r14_P391_12 hk hc).2

lemma n77_r14_P391_one (h : ℤ) : n77_r10_P391 h 1 :=
  n77_r14_P391 odd_one (by simp)

/-- Theorem 322 (1) without hypotheses. -/
theorem n77_r14_T322_one {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖n74_d_Gp ε (cuspQ h k t) -
          n77_r10_C ε h k * (if k = 1 then t else 1) * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ ^ (if k = 1 then 2 else 1) * ‖cexp (n77_r10_X k t)‖ :=
  n77_r10_T322_one (n77_r14_P391 hk hc) hε

/-- Theorem 322 (2) without hypotheses: the log law whenever `C_{h,k,ε} ≠ 0`. -/
theorem n77_r14_T322_two {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (hC : n77_r10_C ε h k ≠ 0) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_Gp ε (cuspQ h k t) ≠ 0 ∧
      |Real.log ‖n74_d_Gp ε (cuspQ h k t)‖ - (n77_r10_X k t).re -
        (if k = 1 then Real.log ‖t‖ else 0) - Real.log ‖n77_r10_C ε h k‖| ≤ C * ‖t‖ :=
  n77_r10_T322_two (n77_r14_P391 hk hc) hε hC

/-- Theorem 322 (2) at all odd `k ≤ 45`, where `C_{h,k,ε} ≠ 0` is certified (`n77_r11_C_ne`). -/
theorem n77_r14_T322_two_45 {h : ℤ} {k : ℕ} (hk : Odd k) (hk45 : k ≤ 45)
    (hc : Int.gcd h k = 1) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_Gp ε (cuspQ h k t) ≠ 0 ∧
      |Real.log ‖n74_d_Gp ε (cuspQ h k t)‖ - (n77_r10_X k t).re -
        (if k = 1 then Real.log ‖t‖ else 0) - Real.log ‖n77_r10_C ε h k‖| ≤ C * ‖t‖ :=
  n77_r14_T322_two hk hc hε (n77_r11_C_ne hk hk45 hc hε)

/-- Theorem 322 (3), `G(−1)`, without hypotheses. -/
theorem n77_r14_T322_three_minus (h : ℤ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_G (-1) (cuspQ h 1 t) ≠ 0 ∧
      |Real.log ‖n74_d_G (-1) (cuspQ h 1 t)‖ - (π ^ 2 / (20 * t)).re - Real.log ‖t‖ -
        Real.log (√2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.goldenRatio⁻¹)| ≤ C * ‖t‖ :=
  n77_r10_T322_three_minus (n77_r14_P391_one h)

/-- Theorem 322 (3), `G(+1)`, on the sector, without hypotheses. -/
theorem n77_r14_T322_three_plus (h : ℤ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_G 1 (cuspQ h 1 t) ≠ 0 ∧
      |Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - (5 * π ^ 2 / (42 * t)).re -
        1 / 2 * Real.log ‖t‖| ≤ C :=
  n77_r10_T322_three_plus_sec (n77_r14_P391_one h)

/-- **v281 Theorem 322** (no hypotheses). For odd `k`, `gcd(h, k) = 1`, `ε = ±1`, on the sector
`|arg t| ≤ π/4`: (1) `n77_r14_T322_one`; (2) the log law whenever `C_{h,k,ε} ≠ 0`
(`n77_r14_T322_two`), with `C_{h,k,ε} ≠ 0` certified at all odd `k ≤ 45`
(`n77_r14_T322_two_45`); the value `C_{h,1,ε}` and its non-vanishing; (3) the laws for `G(∓1)`
at `k = 1` (`n77_r14_T322_three_minus`, `n77_r14_T322_three_plus`). Supersedes the tags
`(given Lemma P391)` of `n77_r11_T322` and `(given Lemma P391 parts 1 and 2)` of
`n77_r11_T322_12`.

Scope: `A_ε ≠ 0` is stated as `C_{h,k,ε} = A₀A_ε ≠ 0`; `A₀(h, k)` uses principal powers; the error
in Lemma P391 (1) is absolute (see `n77_r10_P391`).
[formalises: v281 Theorem 322] -/
theorem n77_r14_T322 :
    type_of% @n77_r14_T322_one ∧ type_of% @n77_r14_T322_two ∧ type_of% @n77_r14_T322_two_45 ∧
      type_of% @n77_r10_C_one ∧ type_of% @n77_r10_C_one_ne ∧
        type_of% @n77_r14_T322_three_minus ∧ type_of% @n77_r14_T322_three_plus :=
  ⟨@n77_r14_T322_one, @n77_r14_T322_two, @n77_r14_T322_two_45, @n77_r10_C_one,
    @n77_r10_C_one_ne, @n77_r14_T322_three_minus, @n77_r14_T322_three_plus⟩

end MockTheta.N77
