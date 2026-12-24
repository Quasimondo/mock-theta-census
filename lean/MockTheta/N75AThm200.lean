module

public import MockTheta.N75AThm199
public import MockTheta.N75ASeq
public import QSeries.Analytic.OddRootRadial
import Mathlib.Tactic

/-!
# v191 Theorem 200: Rogers' false theta function at the roots of odd order

For `N` odd and `ζ` a primitive `N`-th root of unity: `Σ_m a_m(ζ)` converges,
`Ψ(ζe^{−t}) → Σ_m a_m(ζ) = (2/3)·Σ_{m<N} a_m(ζ) = (2/3)·Σ_{i<N} (−1)^i (−ζ; ζ)_i` as `t → 0+`.
The limit is taken term by term with the majorant of Lemma P196 (`N55.n55d_lemmaP196`); the
period relations `a_{m+N}(ζ) = −a_m(ζ)/2`, `a_{N−1−i}(ζ) = (−1)^i(−ζ; ζ)_i` are Lemma P183 (a),
(b) of v187 (`RK.rk_P183b_a`) applied to the sequence `n75_aZ ζ` on `ℤ`.
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.RK

lemma n75_am_eq_aZ (q : ℂ) (m : ℕ) : n55d_am q m = n75_aZ q m := rfl

variable {N : ℕ} {ζ : ℂ}

lemma n75_aZ_rec_zeta (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (m : ℤ) :
    n75_aZ ζ m * (1 + ζ ^ m) = -n75_aZ ζ (m - 1) * ζ ^ m :=
  n75_aZ_rec (rk_zeta_ne hζ hN) (rk_one_add_zeta_ne hζ hN two_ne_zero) m

/-- `a_{m+N}(ζ) = −a_m(ζ)/2` (Lemma P183 (b) of v187). -/
lemma n75_am_period (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    n55d_am ζ (m + N) = -n55d_am ζ m / 2 := by
  have h := rk_P183b_a hζ hN two_ne_zero (n75_aZ_zero ζ) (n75_aZ_rec_zeta hN hζ) m
  rw [n75_am_eq_aZ, n75_am_eq_aZ, show ((m + N : ℕ) : ℤ) = (m : ℤ) + N by push_cast; ring]
  linear_combination h / 2

/-- `a_{N−1−i}(ζ) = (−1)^i (−ζ; ζ)_i` for `i < N` (Lemma P183 (a), (b) of v187). -/
lemma n75_am_reflect (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) {i : ℕ} (hi : i < N) :
    n55d_am ζ (N - 1 - i) = (-1) ^ i * qPochhammer (-ζ) ζ i := by
  have h := rk_P183b_a hζ hN two_ne_zero (n75_aZ_zero ζ) (n75_aZ_rec_zeta hN hζ) (-1 - i)
  rw [n75_aZ_neg] at h
  rw [n75_am_eq_aZ, show ((N - 1 - i : ℕ) : ℤ) = -1 - i + N by omega]
  linear_combination h / 2

lemma n75_poch_zeta_ne (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    qPochhammer (-ζ) ζ m ≠ 0 := by
  rw [n75_poch_eq, prod_ne_zero_iff]
  intro j _
  have := rk_one_add_zeta_ne hζ hN two_ne_zero ((j + 1 : ℕ) : ℤ)
  rwa [zpow_natCast] at this

lemma n75_tendsto_q (ζ : ℂ) : Tendsto (fun t : ℝ ↦ ζ * cexp (-t)) (𝓝[>] 0) (𝓝 ζ) := by
  have hc : Continuous fun t : ℝ ↦ ζ * cexp (-t) := by fun_prop
  have := hc.tendsto 0
  simp only [ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Each `a_m` is continuous at `ζ`. -/
lemma n75_am_tendsto (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ n55d_am (ζ * cexp (-t)) m) (𝓝[>] 0) (𝓝 (n55d_am ζ m)) := by
  have hc : ContinuousAt (fun q : ℂ ↦ n55d_am q m) ζ := by
    unfold n55d_am
    refine ContinuousAt.div (by fun_prop) ?_ (n75_poch_zeta_ne hN hζ m)
    unfold qPochhammer
    fun_prop
  exact hc.tendsto.comp (n75_tendsto_q ζ)

/-- The majorant at `ζ` and on the radius. -/
lemma n75_am_bound (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∃ t₀ > 0, ∃ C : ℝ, (∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ m : ℕ,
      ‖n55d_am (ζ * cexp (-t)) m‖ ≤ C * (10 / 13) ^ (m / N)) ∧
      ∀ m : ℕ, ‖n55d_am ζ m‖ ≤ C * (10 / 13) ^ (m / N) := by
  obtain ⟨t₀, ht₀, C, hC⟩ := n55d_lemmaP196 hζ hN
  refine ⟨t₀, ht₀, C, hC, fun m ↦ ?_⟩
  refine le_of_tendsto (n75_am_tendsto hN hζ m).norm ?_
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
  exact hC t ht.1 ht.2 m

lemma n75_summable_bound (hN : Odd N) (C : ℝ) :
    Summable fun m : ℕ ↦ C * ((10 : ℝ) / 13) ^ (m / N) :=
  (summable_pow_natDiv (by norm_num) (by norm_num) hN.pos).mul_left C

/-- The series converges (absolutely) at `ζ`. -/
lemma n75_summable_am_zeta (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) : Summable (n55d_am ζ) := by
  obtain ⟨_, _, C, _, hC⟩ := n75_am_bound hN hζ
  exact Summable.of_norm_bounded (n75_summable_bound hN C) hC

/-- The limit `Ψ(ζe^{−t}) → Σ_m a_m(ζ)`. -/
lemma n75_Psi_tendsto_odd (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_Psi ζ)) := by
  obtain ⟨t₀, ht₀, C, hC, -⟩ := n75_am_bound hN hζ
  refine tendsto_tsum_of_dominated_convergence (n75_summable_bound hN C)
    (n75_am_tendsto hN hζ) ?_
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
  exact hC t ht.1 ht.2

/-- `Σ_m a_m(ζ) = (2/3)·Σ_{m<N} a_m(ζ)`. -/
lemma n75_Psi_zeta_block (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    n75_Psi ζ = 2 / 3 * ∑ m ∈ range N, n55d_am ζ m := by
  have hs := n75_summable_am_zeta hN hζ
  have h := hs.sum_add_tsum_nat_add N
  simp_rw [n75_am_period hN hζ] at h
  rw [tsum_div_const, tsum_neg] at h
  unfold n75_Psi
  linear_combination (-2 / 3 : ℂ) * h

/-- `Σ_{m<N} a_m(ζ) = Σ_{i<N} (−1)^i (−ζ; ζ)_i`. -/
lemma n75_block_eq (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    ∑ m ∈ range N, n55d_am ζ m = ∑ i ∈ range N, (-1) ^ i * qPochhammer (-ζ) ζ i := by
  rw [← sum_range_reflect]
  exact sum_congr rfl fun i hi ↦ n75_am_reflect hN hζ (mem_range.1 hi)

/-- **Theorem 200** (v191): let `N` be odd and `ζ` a primitive `N`-th root of unity. The series
`Σ_m a_m` converges at `q = ζ`, and `lim_{t→0+} Ψ(ζe^{−t}) = Σ_{m≥0} a_m(ζ) =
(2/3)·Σ_{m<N} a_m(ζ) = (2/3)·Σ_{i<N} (−1)^i (−ζ; ζ)_i = Ψ°(ζ)`, with `a_{N−1−i}(ζ) =
(−1)^i (−ζ; ζ)_i` for `0 ≤ i < N`. At `ζ = 1` (`N = 1`) the limit is `2/3`.

Scope: `Ψ(q) = n75_Psi q = Σ_m a_m(q)`, `a_m = N55.n55d_am`, `q = ζe^{−t}`; the value at `ζ` is
`n75_Psi ζ` (the series at `ζ`, which converges absolutely). No hypotheses beyond the text's.
[formalises: v191 Theorem 200] -/
theorem n75_thm200 (hN : Odd N) (hζ : IsPrimitiveRoot ζ N) :
    Summable (n55d_am ζ) ∧
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0) (𝓝 (n75_Psi ζ)) ∧
    n75_Psi ζ = 2 / 3 * ∑ m ∈ range N, n55d_am ζ m ∧
    (∀ i < N, n55d_am ζ (N - 1 - i) = (-1) ^ i * qPochhammer (-ζ) ζ i) ∧
    n75_Psi ζ = 2 / 3 * ∑ i ∈ range N, (-1) ^ i * qPochhammer (-ζ) ζ i ∧
    (N = 1 → n75_Psi ζ = 2 / 3) := by
  have h3 := n75_Psi_zeta_block hN hζ
  have h4 := n75_block_eq hN hζ
  refine ⟨n75_summable_am_zeta hN hζ, n75_Psi_tendsto_odd hN hζ, h3,
    fun i hi ↦ n75_am_reflect hN hζ hi, by rw [h3, h4], fun h1 ↦ ?_⟩
  rw [h3, h4, h1]
  simp [qPochhammer]

end MockTheta.N75
