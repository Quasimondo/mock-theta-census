module

public import MockTheta.N77G9Vit
public import MockTheta.N77G9NSide
import Mathlib.Tactic

/-!
# Radial limits from a `y`-deformation: the abstract argument

Let `ξ` be an `m`-th root of unity and `G(q, y)` holomorphic in `|y| < 1` with
`G(q, q^{N+1}) = Σ_{n<c(N)} u(q, q^{N+1}; n)`, `|u(q, y; n)| ≤ A Bⁿ |(q)_n|` and `G(e^{−t}ξ, y)`
bounded for `0 < t ≤ 1`, `|y| ≤ R`, for every `R < 1`. Then `G(e^{−t}ξ, 0) → Σ_{n<m} u(ξ, 0; n)`
as `t → 0+` (`n77_g9_core`): along `y = q^{N+1} → x` with `N + 1 ≍ μ/t` the `n`-side gives the
limit `Σ_{n<m} u(ξ, x; n)` (`n77_g9_nside`), and the Vitali argument (`n77_g9_vitali`) moves it
to `y = 0`. `n77_g9_radial` turns sequences `t_j → 0+` into the radial limit `ρ → 1−`.
-/

@[expose] public section

open Finset Filter Topology Complex Metric
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- **The abstract radial limit along sequences.** -/
theorem n77_g9_core {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1)
    (G : ℂ → ℂ → ℂ) (u : ℂ → ℂ → ℕ → ℂ) (c : ℕ → ℕ) (hc : ∀ N, c N ≤ N + 1)
    (hc1 : ∀ N, N ≤ c N + 1)
    (hGfin : ∀ t : ℝ, 0 < t → ∀ N, G (((Real.exp (-t) : ℝ) : ℂ) * ξ)
      ((((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (N + 1)) = ∑ n ∈ range (c N),
        u (((Real.exp (-t) : ℝ) : ℂ) * ξ) ((((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (N + 1)) n)
    (hGd : ∀ t : ℝ, 0 < t → ∀ R : ℝ, R < 1 →
      DifferentiableOn ℂ (G (((Real.exp (-t) : ℝ) : ℂ) * ξ)) (ball 0 R))
    (hGb : ∀ R : ℝ, 0 ≤ R → R < 1 → ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : ℂ, ‖y‖ ≤ R →
      ‖G (((Real.exp (-t) : ℝ) : ℂ) * ξ) y‖ ≤ M)
    (hu_cont : ∀ n, Continuous fun p : ℂ × ℂ ↦ u p.1 p.2 n)
    (hu_diff : ∀ n, Differentiable ℂ fun y ↦ u ξ y n) {A B : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hu : ∀ q y : ℂ, ‖q‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ n, ‖u q y n‖ ≤ A * B ^ n * ‖(q; q)_n‖)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ j, 0 < t j)
    (ht1 : ∀ j, t j ≤ min 1 (n77_g9_lam B m / 2 / m)) :
    Tendsto (fun j ↦ G (((Real.exp (-t j) : ℝ) : ℂ) * ξ) 0) atTop
      (𝓝 (∑ n ∈ range m, u ξ 0 n)) := by
  set lam := n77_g9_lam B m with hlam
  have hlam0 : 0 < lam := by simp only [hlam, n77_g9_lam]; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have htle1 : ∀ j, t j ≤ 1 := fun j ↦ (ht1 j).trans (min_le_left _ _)
  have htm : ∀ j, m * t j ≤ lam / 2 := fun j ↦ by
    have := (ht1 j).trans (min_le_right _ _)
    rw [le_div_iff₀ hm'] at this; linarith
  set a := Real.exp (-(lam / 2))
  set b := Real.exp (-(lam / 4))
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set R := (1 + b) / 2
  have hbR : b < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  have hR0 : 0 ≤ R := by simp only [R]; linarith [(Real.exp_pos (-(lam / 4))).le]
  obtain ⟨M, hM⟩ := hGb R hR0 hR1
  set Mg := ∑ n ∈ range m, A * B ^ n * ‖(ξ; ξ)_n‖
  have hgb : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖∑ n ∈ range m, u ξ y n‖ ≤ Mg := fun y hy ↦
    (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ hu ξ y hξ1.le hy n)
  set q : ℕ → ℂ := fun j ↦ ((Real.exp (-t j) : ℝ) : ℂ) * ξ with hq
  have hv := n77_g9_vitali (R := R) (M := max M Mg) (fun j ↦ G (q j))
    (fun y ↦ ∑ n ∈ range m, u ξ y n) (fun j ↦ hGd (t j) (ht0 j) R hR1)
    ((Differentiable.fun_sum fun n _ ↦ hu_diff n).differentiableOn)
    (fun j y hy ↦ (hM (t j) (ht0 j) (htle1 j) y (mem_ball_zero_iff.mp hy).le).trans
      (le_max_left _ _))
    (fun y hy ↦ (hgb y ((mem_ball_zero_iff.mp hy).le.trans hR1.le)).trans (le_max_right _ _))
    hab (Real.exp_pos _).le hbR ?_
  · exact hv
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos _).trans hx.1
  set μ := -Real.log x with hμ
  have hμ0 : 0 < μ := by
    simp only [hμ]; have := Real.log_neg hx0 (hx.2.trans hb1); linarith
  have hμl : μ < lam / 2 := by
    simp only [hμ]
    have := Real.log_lt_log (Real.exp_pos _) hx.1
    rw [Real.log_exp] at this; linarith
  set n : ℕ → ℕ := fun j ↦ ⌈μ / (m * t j)⌉₊ with hn
  have hmt0 : ∀ j, 0 < m * t j := fun j ↦ mul_pos hm' (ht0 j)
  have hn1 : ∀ j, 1 ≤ n j := fun j ↦ Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos hμ0 (hmt0 j))).ne'
  have hnlo : ∀ j, μ ≤ m * t j * n j := fun j ↦ by
    have := Nat.le_ceil (μ / (m * t j))
    rw [div_le_iff₀ (hmt0 j)] at this; linarith
  have hnhi : ∀ j, m * t j * n j < μ + m * t j := fun j ↦ by
    have := Nat.ceil_lt_add_one (div_pos hμ0 (hmt0 j)).le
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (hmt0 j)] at this
    have e : (n j : ℝ) = ⌈μ / (m * t j)⌉₊ := rfl
    nlinarith
  set N : ℕ → ℕ := fun j ↦ m * n j - 1 with hN
  have hN1 : ∀ j, N j + 1 = m * n j := fun j ↦ by
    have : 1 ≤ m * n j :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm.ne' (by have := hn1 j; omega))
    simp only [hN]; omega
  set s : ℕ → ℝ := fun j ↦ m * t j * n j
  have hs : Tendsto s atTop (𝓝 μ) := by
    have hmt : Tendsto (fun j ↦ μ + m * t j) atTop (𝓝 μ) := by
      simpa using (ht.const_mul (m : ℝ)).const_add μ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmt hnlo
      fun j ↦ (hnhi j).le
  have hyq : ∀ j, q j ^ (N j + 1) = ((Real.exp (-s j) : ℝ) : ℂ) := fun j ↦ by
    rw [hN1, hq]
    simp only
    rw [mul_pow, pow_mul ξ, hξ, one_pow, mul_one, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  refine ⟨fun j ↦ q j ^ (N j + 1), ?_, ?_⟩
  · simp only [hyq]
    have : Tendsto (fun j ↦ Real.exp (-s j)) atTop (𝓝 (Real.exp (-μ))) :=
      (Real.continuous_exp.tendsto _).comp hs.neg
    rw [hμ, neg_neg, Real.exp_log hx0] at this
    exact (Complex.continuous_ofReal.tendsto _).comp this
  · have hfin : ∀ j, G (q j) (q j ^ (N j + 1)) - ∑ n ∈ range m, u ξ (q j ^ (N j + 1)) n =
        ∑ n ∈ range (c (N j)), u ((Real.exp (-t j) : ℝ) * ξ) (q j ^ (N j + 1)) n -
          ∑ n ∈ range m, u ξ (q j ^ (N j + 1)) n := fun j ↦ by
      rw [hq]; simp only; rw [hGfin (t j) (ht0 j)]
    simp only [hfin]
    refine n77_g9_nside hm hξ hξ1 u hu_cont hA hB hu (ρ := fun j ↦ Real.exp (-t j))
      (x := (x : ℂ)) ?_
      (fun j ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [ht0 j])⟩) ?_ ?_ ?_ ?_
    · have := (Real.continuous_exp.tendsto _).comp ht.neg
      rw [neg_zero, Real.exp_zero] at this
      exact this
    · -- `c(N_j) → ∞`
      have hinv : Tendsto (fun j ↦ μ / (m * t j)) atTop atTop := by
        have h1 : Tendsto (fun j ↦ m * t j) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j ↦ hmt0 j⟩
          simpa using ht.const_mul (m : ℝ)
        have := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hμ0
        simpa [div_eq_mul_inv] using this
      have hnr : Tendsto (fun j ↦ ((n j : ℕ) : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun j ↦ Nat.le_ceil _) hinv
      have hnn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.mp hnr
      refine tendsto_atTop_mono (fun j ↦ ?_) ((tendsto_sub_atTop_nat 2).comp hnn)
      have h1 := hc1 (N j)
      have h2 := hN1 j
      have h3 : n j ≤ m * n j := Nat.le_mul_of_pos_left _ hm
      simp only [Function.comp]; omega
    · intro j
      have h1 : (c (N j) : ℝ) ≤ m * n j := by
        have := hc (N j); rw [hN1] at this; exact_mod_cast this
      have h2 : 1 - Real.exp (-t j) ≤ t j := by linarith [Real.add_one_le_exp (-t j)]
      have h3 : 0 ≤ 1 - Real.exp (-t j) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith [ht0 j] : -t j < 0)]
      calc (c (N j) : ℝ) * (1 - Real.exp (-t j)) ≤ (m * n j) * t j :=
            mul_le_mul h1 h2 h3 (by positivity)
        _ = m * t j * n j := by ring
        _ ≤ lam := by linarith [hnhi j, htm j]
    · simp only [hyq]
      have : Tendsto (fun j ↦ Real.exp (-s j)) atTop (𝓝 (Real.exp (-μ))) :=
        (Real.continuous_exp.tendsto _).comp hs.neg
      rw [hμ, neg_neg, Real.exp_log hx0] at this
      exact (Complex.continuous_ofReal.tendsto _).comp this
    · intro j
      rw [hyq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ s j := by simp only [s]; have := hmt0 j; positivity
      linarith

/-- **From sequences to the radial limit.** -/
theorem n77_g9_radial (F : ℂ → ℂ) (ξ L : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) → (∀ j, 0 < t j) → (∀ j, t j ≤ δ) →
      Tendsto (fun j ↦ F (((Real.exp (-t j) : ℝ) : ℂ) * ξ)) atTop (𝓝 L)) :
    Tendsto (fun ρ : ℝ ↦ F ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 L) := by
  rw [tendsto_iff_seq_tendsto]
  intro ρs hρs
  have hmem : ∀ᶠ j in atTop, ρs j ∈ Set.Ioo (Real.exp (-δ)) 1 :=
    hρs (Ioo_mem_nhdsLT (Real.exp_lt_one_iff.mpr (by linarith)))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hmem
  have hρ1 : Tendsto ρs atTop (𝓝 1) := hρs.mono_right nhdsWithin_le_nhds
  have hpos : ∀ j, 0 < ρs (j + J) := fun j ↦ (Real.exp_pos _).trans (hJ (j + J) (by omega)).1
  set t : ℕ → ℝ := fun j ↦ -Real.log (ρs (j + J)) with ht
  have hexp : ∀ j, Real.exp (-t j) = ρs (j + J) := fun j ↦ by
    simp only [ht, neg_neg]; exact Real.exp_log (hpos j)
  have hH := H t ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [hexp] at hH
    exact (tendsto_add_atTop_iff_nat J).mp hH
  · have h1 : Tendsto (fun j ↦ ρs (j + J)) atTop (𝓝 1) := (tendsto_add_atTop_iff_nat J).mpr hρ1
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
    simpa [ht] using this
  · simp only [ht]
    have := Real.log_neg (hpos j) (hJ (j + J) (by omega)).2
    linarith
  · simp only [ht]
    have := Real.log_lt_log (Real.exp_pos _) (hJ (j + J) (by omega)).1
    rw [Real.log_exp] at this; linarith

end MockTheta.N77
