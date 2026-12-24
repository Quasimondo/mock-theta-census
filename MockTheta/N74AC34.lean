module

public import MockTheta.N74AC35
import Mathlib.Tactic

/-!
# v167 Corollary 34: the twelve functions of the classes `(1, ±1, 2)` at `q = −1`

At `ζ = −1` (`N = 2`, `M = 1`): (i) from Corollary 33 of v166 (`n74_a_C33`), whose hypothesis
(H) is Theorem 159 (`n74_a_T159`); (ii) from Corollary 35 of v168 (`n74_a_C35`) divided by
`f₀/E → Λ₀ ≠ 0`, with `λ(e) = lim Φ(e)/f₀ = λ_e/Λ₀` computed from `Λ₂ = −φΛ₀`
(`n74_a_Lam_neg_one_facts`) and the recurrence `Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4}`; (iii) from
`n74_a_tlog`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69

/-- `λ(e) = λ_e/Λ₀` at `ζ = −1`: `λ(−2) = −φ²`, `λ(0) = 1`, `λ(2) = −φ`, `λ(4) = 1/φ`,
`λ(6) = −1`. -/
lemma n74_a_lam_neg_one_values :
    n74_a_lam 1 (-1) (-1) / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ^ 2 ∧
    n74_a_lam 1 (-1) 0 / n74_a_Lam 1 (-1) 0 = 1 ∧
    n74_a_lam 1 (-1) 1 / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ∧
    n74_a_lam 1 (-1) 2 / n74_a_Lam 1 (-1) 0 = (Real.goldenRatio : ℂ)⁻¹ ∧
    n74_a_lam 1 (-1) 3 / n74_a_Lam 1 (-1) 0 = -1 := by
  obtain ⟨hl0, hl1⟩ := n74_a_Lam_neg_one_facts
  have hL0 : n74_a_Lam 1 (-1) 0 = ((1 - n74_a_x 1 ^ 2 / (1 - n74_a_x 1) : ℝ) : ℂ) :=
    n74_a_Lam_neg_one_zero
  have hL0ne : n74_a_Lam 1 (-1) 0 ≠ 0 := by rw [hL0]; exact_mod_cast hl0.ne
  set φ : ℂ := (Real.goldenRatio : ℂ)
  have hφ2 : φ ^ 2 = φ + 1 := by simp only [φ]; exact_mod_cast Real.goldenRatio_sq
  have hφ0 : φ ≠ 0 := by simp only [φ]; exact_mod_cast Real.goldenRatio_pos.ne'
  have hφi : φ⁻¹ = φ - 1 := by simp only [φ]; exact_mod_cast n57b_inv_gold
  have hL1 : n74_a_Lam 1 (-1) 1 = -φ * n74_a_Lam 1 (-1) 0 := by
    rw [n74_a_Lam_neg_one_one, hl1, hL0, Complex.ofReal_mul, Complex.ofReal_neg]
  have r0 := n74_a_Lam_rec n74_a_neg_one_prim one_pos 0
  have r1 := n74_a_Lam_rec n74_a_neg_one_prim one_pos 1
  norm_num at r0 r1
  have hL2 : n74_a_Lam 1 (-1) 2 = φ⁻¹ * n74_a_Lam 1 (-1) 0 := by
    rw [hφi]; linear_combination r0 - hL1
  have hL3 : n74_a_Lam 1 (-1) 3 = -n74_a_Lam 1 (-1) 0 := by
    linear_combination -r1 + hL1 + hL2 + (hφi) * n74_a_Lam 1 (-1) 0
  have hlm1 : n74_a_lam 1 (-1) (-1) = -φ ^ 2 * n74_a_Lam 1 (-1) 0 := by
    rw [n74_a_lam_rec 1 (-1) (by norm_num : (-1 : ℤ) < 0)]
    norm_num
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      n74_a_lam_nat, n74_a_lam_nat, hL1, hφ2]
    ring
  have hn : ∀ k : ℕ, n74_a_lam 1 (-1) k = n74_a_Lam 1 (-1) k := n74_a_lam_nat 1 (-1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlm1]; field_simp
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hn]; exact div_self hL0ne
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, hn, hL1]; field_simp
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, hn, hL2]; field_simp
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, hn, hL3]; field_simp

lemma n74_a_Lam_neg_one_ne : n74_a_Lam 1 (-1) 0 ≠ 0 := by
  rw [n74_a_Lam_neg_one_zero]; exact_mod_cast n74_a_Lam_neg_one_facts.1.ne

/-- `F/E → L` gives `F/f₀ → L/Λ₀` at `ζ = −1`. -/
lemma n74_a_div_f0 {F : ℝ → ℂ} {L : ℂ}
    (hF : Tendsto (fun t ↦ F t / n74_a_E 1 (-1) t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t ↦ F t / n74_a_Phi (-1) t 0) (𝓝[>] 0) (𝓝 (L / n74_a_Lam 1 (-1) 0)) := by
  obtain ⟨-, hii, -, -⟩ := n74_a_T161 n74_a_neg_one_prim one_pos
  have h0 := hii 0
  refine (hF.div h0 n74_a_Lam_neg_one_ne).congr' ?_
  obtain ⟨c, t₀, hc, ht₀, hEl⟩ := n74_a_E_lower n74_a_neg_one_prim one_pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < t₀ :=
    mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t₀, ht₀, fun t ht ↦ ht⟩
  filter_upwards [hev] with t ht
  have hEp : 0 < ‖n74_a_E 1 (-1) t‖ :=
    lt_of_lt_of_le (by have := ht.1; positivity) (hEl t ht.1 ht.2.le)
  exact div_div_div_cancel_right₀ (norm_pos_iff.1 hEp) _ _

lemma n74_a_neg_one_zpow_sub (r : ℕ) :
    (-1 : ℂ) ^ (((0 + 1 : ℕ) : ℤ) * (1 - (r : ℤ))) = -(-1) ^ r := by
  rw [show (((0 + 1 : ℕ) : ℤ) * (1 - (r : ℤ))) = 1 - r by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
  have h : ((-1 : ℂ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h0 : ((-1 : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  linear_combination h

lemma n74_a_neg_one_zpow_sub_int (k₀ : ℤ) :
    (-1 : ℂ) ^ (((0 + 1 : ℕ) : ℤ) * (1 - k₀)) = (-1) ^ (k₀ - 1) := by
  rw [show (((0 + 1 : ℕ) : ℤ) * (1 - k₀)) = -(k₀ - 1) by push_cast; ring, zpow_neg]
  have h : ((-1 : ℂ) ^ (k₀ - 1)) * ((-1 : ℂ) ^ (k₀ - 1)) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; simp
  exact inv_eq_of_mul_eq_one_left h

/-- **v167 Corollary 34.** At `q = −e^{−t}`, `t → 0+`:
(i) `d259/f₀ → 3 + √5`, and `(d259 − 2f₀ + 2f₁)/(t·f₀) → 6φ + 4`;
(ii) with `λ(e) = lim Φ(e)/f₀` (which exists for every even `e`, so `Φ(e)/f₀` is bounded near
`q = −1`): `λ(−2) = −φ²`, `λ(0) = 1`, `λ(2) = −φ`, `λ(4) = 1/φ`, `λ(6) = −1`, and
`𝔉_B(2r − 1, e)/f₀ → 2(−1)^r λ(e − 2)` (`r ≥ 1`, `e ≥ 0`),
`𝔉_A(2k₀ − 1, e)/f₀ → 2(−1)^{k₀−1}λ(e + 2)` (`e ≥ 0`); for the census: d259, d287, d316 →
`2φ², −2, 2φ`; d346, d376, d404 → `−2φ², 2, −2φ`; d61, d81, d101 → `−2φ, 2/φ, −2`; d124, d147,
d170 → `2φ, −2/φ, 2`;
(iii) `t·log|𝔉| → π²/60` for these twelve functions.

Scope: `q = (−1)·e^{−t}`; `d259 = 𝔉_B(1, 0)`, `𝔉_B(2r − 1, 2k) = n74_a_FB (-1) t r k`,
`𝔉_A(2k₀ − 1, 2k) = n74_a_FA (-1) t k₀ k` (as in `n74_a_T160`), `f₀, f₁ = n74_a_Phi (-1) t 0, 1`;
`λ(2k) = λ_{2k}/Λ₀ = n74_a_lam 1 (-1) k / n74_a_Lam 1 (-1) 0`. The twelve census functions are
`r, k₀ ∈ {1, 2}`, `e = 2k ≤ 4`, and (iii) is proved for every `r ≥ 1`, every `k₀` and `k ≤ 2`;
the numerical values of the twelve limits are the substitution of the `λ` values. Nothing is
left out.
[formalises: v167 Corollary 34] -/
theorem n74_a_C34 :
    (Tendsto (fun t ↦ n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0) (𝓝[>] 0)
        (𝓝 ((3 + √5 : ℝ) : ℂ)) ∧
      Tendsto (fun t ↦ (n74_a_FB (-1) t 1 0 - 2 * n74_a_Phi (-1) t 0 + 2 * n74_a_Phi (-1) t 1) /
        (t * n74_a_Phi (-1) t 0)) (𝓝[>] 0) (𝓝 (6 * (Real.goldenRatio : ℂ) + 4))) ∧
    ((∀ k : ℤ, Tendsto (fun t ↦ n74_a_Phi (-1) t k / n74_a_Phi (-1) t 0) (𝓝[>] 0)
        (𝓝 (n74_a_lam 1 (-1) k / n74_a_Lam 1 (-1) 0))) ∧
      n74_a_lam 1 (-1) (-1) / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ^ 2 ∧
      n74_a_lam 1 (-1) 0 / n74_a_Lam 1 (-1) 0 = 1 ∧
      n74_a_lam 1 (-1) 1 / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ∧
      n74_a_lam 1 (-1) 2 / n74_a_Lam 1 (-1) 0 = (Real.goldenRatio : ℂ)⁻¹ ∧
      n74_a_lam 1 (-1) 3 / n74_a_Lam 1 (-1) 0 = -1 ∧
      (∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, Tendsto (fun t ↦ n74_a_FB (-1) t r k / n74_a_Phi (-1) t 0)
        (𝓝[>] 0) (𝓝 (2 * (-1) ^ r * (n74_a_lam 1 (-1) (k - 1) / n74_a_Lam 1 (-1) 0)))) ∧
      (∀ (k₀ : ℤ) (k : ℕ), Tendsto (fun t ↦ n74_a_FA (-1) t k₀ k / n74_a_Phi (-1) t 0)
        (𝓝[>] 0) (𝓝 (2 * (-1) ^ (k₀ - 1) * (n74_a_lam 1 (-1) (k + 1) / n74_a_Lam 1 (-1) 0))))) ∧
    ((∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, k ≤ 2 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FB (-1) t r k‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60))) ∧
      (∀ (k₀ : ℤ) (k : ℕ), k ≤ 2 →
        Tendsto (fun t ↦ t * Real.log ‖n74_a_FA (-1) t k₀ k‖) (𝓝[>] 0)
          (𝓝 (Real.pi ^ 2 / 60)))) := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := n74_a_lam_neg_one_values
  have hL0 := n74_a_Lam_neg_one_ne
  obtain ⟨hB, hA, -⟩ := n74_a_C35 n74_a_neg_one_prim one_pos
  have hφ0 : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_pos.ne'
  -- the limits of class B and A at `ζ = −1`
  have hBlim : ∀ r : ℕ, 1 ≤ r → ∀ k : ℕ,
      -2 * ∑ j ∈ range 1, qPochhammer (-(-1 : ℂ)) (-1) j *
        (-1 : ℂ) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_lam 1 (-1) (k - (j + 1 : ℕ)) =
      2 * (-1) ^ r * n74_a_lam 1 (-1) (k - 1) := by
    intro r _ k
    rw [sum_range_one, n74_a_neg_one_zpow_sub]
    simp; ring
  have hAlim : ∀ (k₀ : ℤ) (k : ℕ),
      2 * ∑ j ∈ range 1, (-1) ^ j * qPochhammer (-(-1 : ℂ)) (-1) j *
        (-1 : ℂ) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_lam 1 (-1) (k + (j + 1 : ℕ)) =
      2 * (-1) ^ (k₀ - 1) * n74_a_lam 1 (-1) (k + 1) := by
    intro k₀ k
    rw [sum_range_one, n74_a_neg_one_zpow_sub_int]
    simp; ring
  have hne : ∀ k : ℕ, k ≤ 3 → n74_a_lam 1 (-1) (k - 1) ≠ 0 := by
    intro k hk h
    interval_cases k
    · have := v1; rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, h, zero_div] at *
      exact (neg_ne_zero.2 (pow_ne_zero 2 hφ0)) this.symm
    · have := v2; rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num] at h; rw [h, zero_div] at this
      exact zero_ne_one this
    · have := v3; rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num] at h; rw [h, zero_div] at this
      exact (neg_ne_zero.2 hφ0) this.symm
    · have := v4; rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num] at h; rw [h, zero_div] at this
      exact (inv_ne_zero hφ0) this.symm
  have hne' : ∀ k : ℕ, k ≤ 2 → n74_a_lam 1 (-1) (k + 1) ≠ 0 := by
    intro k hk h
    interval_cases k
    · have := v3; rw [show ((0 : ℕ) : ℤ) + 1 = 1 by norm_num] at h; rw [h, zero_div] at this
      exact (neg_ne_zero.2 hφ0) this.symm
    · have := v4; rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num] at h; rw [h, zero_div] at this
      exact (inv_ne_zero hφ0) this.symm
    · have := v5; rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num] at h; rw [h, zero_div] at this
      exact zero_ne_one (neg_eq_zero.1 this.symm).symm |>.elim
  refine ⟨?_, ⟨n74_a_ratio_tendsto n74_a_neg_one_prim one_pos hL0, v1, v2, v3, v4, v5,
    fun r hr k ↦ ?_, fun k₀ k ↦ ?_⟩, fun r hr k hk ↦ ?_, fun k₀ k hk ↦ ?_⟩
  · -- (i)
    obtain ⟨hrat, c, t₁, hc, ht₁, hb⟩ := n74_a_T159
    have hH : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        c * t ^ a * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖ :=
      ⟨1 / 2, c, t₁, by norm_num, hc, ht₁, fun t ht htt ↦ by
        rw [← Real.sqrt_eq_rpow]; exact (hb t ht htt).2.2.1⟩
    have hρ : ∃ R t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0‖ ≤ R := by
      obtain ⟨t₀, ht₀, h⟩ := n74_a_ev_t0 (hrat.norm.eventually
        (eventually_le_nhds (lt_add_one ‖-(Real.goldenRatio : ℂ)‖)))
      exact ⟨_, t₀, ht₀, h⟩
    obtain ⟨C, t₂, ht₂, hC⟩ := n74_a_C33 hH hρ
    set ρ := fun t : ℝ ↦ n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0
    set D := fun t : ℝ ↦ n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0 -
      (2 - 2 * ρ t + (4 - 6 * ρ t) * t)
    have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
      refine n74_a_tendsto_zero_of_le (K := |C|) ⟨min t₂ 1, by positivity, fun t ht htt ↦ ?_⟩
      have h1 := hC t ht (htt.trans (min_le_left _ _))
      have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
      refine h1.trans ?_
      have : C * t ^ 2 ≤ |C| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h2 : |C| * t ^ 2 ≤ |C| * t :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C)
      linarith
    have hDt : Tendsto (fun t : ℝ ↦ D t / t) (𝓝[>] 0) (𝓝 0) := by
      refine n74_a_tendsto_zero_of_le (K := |C|) ⟨t₂, ht₂, fun t ht htt ↦ ?_⟩
      have h1 := hC t ht htt
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
      refine h1.trans ?_
      have : C * t ^ 2 ≤ |C| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      nlinarith
    have htc : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (Complex.continuous_ofReal.tendsto 0)
    have hgold : ((3 + √5 : ℝ) : ℂ) = 2 - 2 * (-(Real.goldenRatio : ℂ)) := by
      rw [Real.goldenRatio]; push_cast; ring
    refine ⟨?_, ?_⟩
    · have h := (hD.add ((tendsto_const_nhds (x := (2 : ℂ))).sub (hrat.const_mul 2))).add
        ((tendsto_const_nhds (x := (4 : ℂ)).sub (hrat.const_mul 6)).mul htc)
      rw [zero_add, mul_zero, add_zero, ← hgold] at h
      refine h.congr fun t ↦ ?_
      simp only [D, ρ]; ring
    · have h := hDt.add ((tendsto_const_nhds (x := (4 : ℂ))).sub (hrat.const_mul 6))
      rw [zero_add, show (4 : ℂ) - 6 * -(Real.goldenRatio : ℂ) = 6 * Real.goldenRatio + 4 by
        ring] at h
      refine h.congr' ?_
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < t₁ :=
        mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨t₁, ht₁, fun t ht ↦ ht⟩
      filter_upwards [hev] with t ht
      have hf : n74_a_Phi (-1) t 0 ≠ 0 := by
        intro h0
        have := (hb t ht.1 ht.2.le).2.1
        rw [h0] at this; simp at this
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      simp only [D, ρ]
      field_simp
      ring
  · have := n74_a_div_f0 (hB r hr k).1
    rw [hBlim r hr k] at this
    convert this using 2; ring
  · have := n74_a_div_f0 (hA k₀ k).1
    rw [hAlim k₀ k] at this
    convert this using 2; ring
  · have h := (hB r hr k).2 (by
      rw [hBlim r hr k]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))
        (hne k (by omega)))
    rwa [n74_a_H_one] at h
  · have h := (hA k₀ k).2 (by
      rw [hAlim k₀ k]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (zpow_ne_zero _ (by norm_num))) (hne' k hk))
    rwa [n74_a_H_one] at h

end MockTheta.N74
