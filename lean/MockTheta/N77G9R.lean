module

public import MockTheta.N77G9Core
public import MockTheta.N77G9B3b
public import MockTheta.N77XCor6
public import MockTheta.N73FT104W
import Mathlib.Tactic

/-!
# v99 Corollary 6 for every `k`

Statement (R) of v99 Corollary 6: the radial limits of `F₁(k, ℓ; q)` and `F₃(k, ℓ; q)` at every
root of unity `ξ` are the finite sums up to the order of `ξ` (`n77_g9_R1`, `n77_g9_R3`), for all
`1 ≤ ℓ ≤ k`. With (P) (`MockTheta.N77XCor6`) this gives the whole corollary
(`n77_g9_corollary6`).
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

lemma n77_g9_q_facts {ξ : ℂ} (hξ1 : ‖ξ‖ = 1) {t : ℝ} (ht : 0 < t) :
    ((Real.exp (-t) : ℝ) : ℂ) * ξ ≠ 0 ∧ ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ < 1 := by
  have hn : ‖((Real.exp (-t) : ℝ) : ℂ) * ξ‖ = Real.exp (-t) := by
    rw [norm_mul, hξ1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨?_, ?_⟩
  · rw [← norm_pos_iff, hn]; exact Real.exp_pos _
  · rw [hn]; exact Real.exp_lt_one_iff.mpr (by linarith)

lemma n77_g9_u1_diff (k ℓ : ℕ) (ξ : ℂ) (n : ℕ) :
    Differentiable ℂ fun y ↦ n77_g9_u1 k ℓ ξ y n := by
  simp only [n77_g9_u1]
  fun_prop

lemma n77_g9_u3_diff (k ℓ : ℕ) (ξ : ℂ) (n : ℕ) :
    Differentiable ℂ fun y ↦ n77_g9_u3 k ℓ ξ y n := by
  simp only [n77_g9_u3]
  fun_prop

/-- **Statement (R) for `F₁`**: `F₁(k, ℓ; ρζ) → F₁(k, ℓ; ζ)` (the finite sum) as `ρ → 1−`, for every
root of unity `ζ = e(x₀)` and `1 ≤ ℓ ≤ k`. -/
theorem n77_g9_R1 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : n77_xx_R1 k ℓ := by
  intro x₀
  set ξ := cexp (2 * π * I * (x₀ : ℂ))
  have hp : IsPrimitiveRoot ξ x₀.den := n73f_xi_prim x₀
  have hm := x₀.den_pos
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  set B : ℝ := 2 * 4 ^ ((k + 1) ^ 2)
  have hB : 1 ≤ B := by
    have : (1 : ℝ) ≤ 4 ^ ((k + 1) ^ 2) := one_le_pow₀ (by norm_num)
    simp only [B]; linarith
  have hfin : n77_xx_F1fin k ℓ ξ = ∑ n ∈ range x₀.den, n77_g9_u1 k ℓ ξ 0 n := by
    rw [n77_xx_F1fin, ← hp.eq_orderOf]
    exact sum_congr rfl fun n _ ↦ (n77_g9_u1_y0 k ℓ ξ n).symm
  rw [hfin]
  have hδ : 0 < min 1 (n77_g9_lam B x₀.den / 2 / x₀.den) := by
    have : 0 < n77_g9_lam B x₀.den := by simp only [n77_g9_lam]; positivity
    have : (0 : ℝ) < x₀.den := by exact_mod_cast hm
    exact lt_min one_pos (by positivity)
  refine n77_g9_radial _ ξ _ hδ fun t ht ht0 ht1 ↦ ?_
  have hc := n77_g9_core hm hp.pow_eq_one hξ1 (n77_g9_G1 k ℓ) (n77_g9_u1 k ℓ) (fun N ↦ N + 1)
    (fun N ↦ le_rfl) (fun N ↦ by omega)
    (fun s hs N ↦ n77_g9_G1_fin h1 h2 (n77_g9_q_facts hξ1 hs).1 (n77_g9_q_facts hξ1 hs).2 N)
    (fun s hs R hR ↦ n77_g9_G1_diff h2 (n77_g9_q_facts hξ1 hs).1 (n77_g9_q_facts hξ1 hs).2 hR)
    (fun R hR0 hR ↦ n77_g9_bd1 h2 hm hp hR0 hR) (n77_g9_u1_cont k ℓ) (n77_g9_u1_diff k ℓ ξ)
    (by positivity) hB (fun q y hq hy n ↦ n77_g9_u1_le k ℓ hq hy n) ht ht0 ht1
  refine hc.congr fun j ↦ ?_
  exact n77_g9_G1_zero h1 h2 (n77_g9_q_facts hξ1 (ht0 j)).1 (n77_g9_q_facts hξ1 (ht0 j)).2

/-- **Statement (R) for `F₃`**: `F₃(k, ℓ; ρζ) → F₃(k, ℓ; ζ)` (the finite sum) as `ρ → 1−`, for every
root of unity `ζ = e(x₀)` and `1 ≤ ℓ ≤ k`. -/
theorem n77_g9_R3 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : n77_xx_R3 k ℓ := by
  intro x₀
  set ξ := cexp (2 * π * I * (x₀ : ℂ))
  have hp : IsPrimitiveRoot ξ x₀.den := n73f_xi_prim x₀
  have hm := x₀.den_pos
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  set B : ℝ := 2 * 4 ^ ((k + 1) ^ 2)
  have hB : 1 ≤ B := by
    have : (1 : ℝ) ≤ 4 ^ ((k + 1) ^ 2) := one_le_pow₀ (by norm_num)
    simp only [B]; linarith
  have hfin : n77_xx_F3fin k ℓ ξ = ∑ n ∈ range x₀.den, n77_g9_u3 k ℓ ξ 0 n := by
    rw [n77_xx_F3fin, ← hp.eq_orderOf]
    exact sum_congr rfl fun n _ ↦ (n77_g9_u3_y0 k ℓ ξ n).symm
  rw [hfin]
  have hδ : 0 < min 1 (n77_g9_lam B x₀.den / 2 / x₀.den) := by
    have : 0 < n77_g9_lam B x₀.den := by simp only [n77_g9_lam]; positivity
    have : (0 : ℝ) < x₀.den := by exact_mod_cast hm
    exact lt_min one_pos (by positivity)
  refine n77_g9_radial _ ξ _ hδ fun t ht ht0 ht1 ↦ ?_
  have hc := n77_g9_core hm hp.pow_eq_one hξ1 (n77_g9_G3 k ℓ) (n77_g9_u3 k ℓ) (fun N ↦ N)
    (fun N ↦ by omega) (fun N ↦ by omega)
    (fun s hs N ↦ n77_g9_G3_fin h1 h2 (n77_g9_q_facts hξ1 hs).1 (n77_g9_q_facts hξ1 hs).2 N)
    (fun s hs R hR ↦ n77_g9_G3_diff h2 (n77_g9_q_facts hξ1 hs).1 (n77_g9_q_facts hξ1 hs).2 hR)
    (fun R hR0 hR ↦ n77_g9_bd3 h2 hm hp hR0 hR) (n77_g9_u3_cont k ℓ) (n77_g9_u3_diff k ℓ ξ)
    (by positivity) hB (fun q y hq hy n ↦ n77_g9_u3_le k ℓ hq hy n) ht ht0 ht1
  refine hc.congr fun j ↦ ?_
  exact n77_g9_G3_zero h1 h2 (n77_g9_q_facts hξ1 (ht0 j)).1 (n77_g9_q_facts hξ1 (ht0 j)).2

/-- **v99 Corollary 6**: for `1 ≤ ℓ ≤ k` and every root of unity `ζ = e(w₀)`, as `Q = e(w) → ζ`
with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; ζ⁻¹)` for `(α, β) = (2k + 1, 2k − 2ℓ + 1)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(k, ℓ; ζ⁻¹)` for `(α, β) = (1, 2k − 2ℓ + 1)`, with `F_j(k, ℓ; ξ)` the
finite sums up to the order of `ξ`.

Every `k ≥ 1`; `N_a^−` and the cone filter are those of `N73.n73f_corollary6`. (P) is
`n77_xx_P1`, `n77_xx_P3`; (R) is `n77_g9_R1`, `n77_g9_R3`, so no hypotheses remain.
[formalises: v99 Corollary 6] -/
theorem n77_g9_corollary6 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k (n77_xx_i1 k ℓ h1 h2)) *
        n73f_Nminus k (n73f_cls k (n77_xx_i1 k ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin k ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k (n77_xx_i3 k ℓ h1 h2)) *
        n73f_Nminus k (n73f_cls k (n77_xx_i3 k ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin k ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) :=
  n77_xx_corollary6 k ℓ h1 h2 (n77_g9_R1 k ℓ h1 h2) (n77_g9_R3 k ℓ h1 h2) w₀ K

end MockTheta.N77
