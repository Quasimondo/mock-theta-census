module

public import MockTheta.G3Radial
import Mathlib.Tactic

/-!
# Theorem 2.5 of Jang–Löbrich (the hypothesis `g3_JL25`)

`n77_g3_JL25 : MockTheta.G3.g3_JL25`: for `α = {k′(a/b + Ah/k)} ∈ (1/6, 5/6)` the radial limit
of `g₃(ζ_b^a q^A, q^B)` at `q = ζ_k^h e^{−t}`, `t → 0⁺`, is
`F_{k′}^{fwd}(X₀; Q₀) = (1 − Δ_{k′}(X₀)^{−1})^{−1} Σ_{j=1}^{k′} Q₀^{j(j−1)}/(X₀, Q₀/X₀; Q₀)_j`
(Jang–Löbrich, arXiv:1504.05365v3, Theorem 2.5).

Proof (normalized variables `X = X₀e^{−At}`, `Q = Q₀e^{−Bt}`, `‖X₀‖ = ‖Q₀‖ = 1`, `Q₀` a
primitive `m`-th root of unity, `Re X₀^m < 1/2`), by dominated convergence:

* `‖1 − ve^{−σ}‖ ≥ e^{−σ/2}‖1 − v‖` for `‖v‖ = 1` (`n77_norm_one_sub_ge`), hence
  `‖(X, Q/X; Q)_n‖ ≥ e^{−Bn²t/2}‖(X₀, Q₀/X₀; Q₀)_n‖` and the `n`-th term of `g₃` is at most
  `e^{Bt/2}/‖(X₀, Q₀/X₀; Q₀)_n‖`;
* `(X₀, Q₀/X₀; Q₀)_{n+m} = Δ (X₀, Q₀/X₀; Q₀)_n` with `Δ = |1 − X₀^m|² > 1`, so the bound is
  summable and the series at `t = 0` sums to `F_m^{fwd}(X₀; Q₀)` (geometric in blocks).
-/

@[expose] public section

open Finset Filter Topology Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.G3

/-- `‖1 − ve^{−σ}‖ ≥ e^{−σ/2}‖1 − v‖` for `‖v‖ = 1`: the difference of the squares is
`(1 − e^{−σ})²`. -/
theorem n77_norm_one_sub_ge {v : ℂ} (hv : ‖v‖ = 1) (σ : ℝ) :
    Real.exp (-σ / 2) * ‖1 - v‖ ≤ ‖1 - v * (Real.exp (-σ) : ℂ)‖ := by
  set e := Real.exp (-σ)
  have he : Real.exp (-σ / 2) ^ 2 = e := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v; rw [hv, Complex.normSq_apply] at this; nlinarith
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
  rw [mul_pow, he, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  nlinarith [sq_nonneg (1 - e)]

variable {m B : ℕ} {Q₀ X₀ : ℂ}

theorem n77_Xt_mul_pow (A : ℤ) (B : ℕ) (t : ℝ) (n : ℕ) :
    g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n =
      X₀ * Q₀ ^ n * (Real.exp (-((A + B * n) * t)) : ℂ) := by
  simp only [g3_Xt, g3_Qt, Complex.ofReal_exp, mul_pow, ← Complex.exp_nat_mul]
  rw [show X₀ * cexp (↑(-(↑A * t))) * (Q₀ ^ n * cexp (↑n * ↑(-(↑B * t)))) =
    X₀ * Q₀ ^ n * (cexp (↑(-(↑A * t))) * cexp (↑n * ↑(-(↑B * t)))) by ring, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem n77_QX_mul_pow (hX0 : X₀ ≠ 0) (A : ℤ) (B : ℕ) (t : ℝ) (n : ℕ) :
    g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n =
      Q₀ / X₀ * Q₀ ^ n * (Real.exp (-((B * (n + 1) - A) * t)) : ℂ) := by
  simp only [g3_Xt, g3_Qt, Complex.ofReal_exp, mul_pow, ← Complex.exp_nat_mul]
  have h1 : cexp (↑(-(↑A * t))) ≠ 0 := Complex.exp_ne_zero _
  rw [show Q₀ * cexp ↑(-(↑B * t)) / (X₀ * cexp ↑(-(↑A * t))) * (Q₀ ^ n * cexp (↑n * ↑(-(↑B * t))))
    = Q₀ / X₀ * Q₀ ^ n * (cexp ↑(-(↑B * t)) * cexp (↑n * ↑(-(↑B * t))) / cexp ↑(-(↑A * t))) by
      field_simp, ← Complex.exp_add, ← Complex.exp_sub]
  congr 2
  push_cast; ring

/-- `‖(X, Q/X; Q)_n‖ ≥ e^{−Bn²t/2}‖(X₀, Q₀/X₀; Q₀)_n‖` along the ray. -/
theorem n77_norm_D_ge (hX : ‖X₀‖ = 1) (hQ : ‖Q₀‖ = 1) (A : ℤ) (B : ℕ) (t : ℝ) (n : ℕ) :
    Real.exp (-(B * n ^ 2 * t / 2)) * ‖(X₀; Q₀)_n * (Q₀ / X₀; Q₀)_n‖ ≤
      ‖(g3_Xt X₀ A t; g3_Qt Q₀ B t)_n * (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_n‖ := by
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hX]; norm_num)
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    have h1 := n77_norm_one_sub_ge (v := X₀ * Q₀ ^ n) (by rw [norm_mul, norm_pow, hX, hQ]; simp)
      ((A + B * n) * t)
    have h2 := n77_norm_one_sub_ge (v := Q₀ / X₀ * Q₀ ^ n)
      (by rw [norm_mul, norm_div, norm_pow, hX, hQ]; simp) ((B * (n + 1) - A) * t)
    rw [← n77_Xt_mul_pow (Q₀ := Q₀) A B t n] at h1
    rw [← n77_QX_mul_pow hX0 A B t n] at h2
    simp only [qPochhammer, prod_range_succ] at ih ⊢
    have e : Real.exp (-(B * ((n + 1 : ℕ) : ℝ) ^ 2 * t / 2)) =
        Real.exp (-(B * (n : ℝ) ^ 2 * t / 2)) * (Real.exp (-((A + B * n) * t) / 2) *
          Real.exp (-((B * (n + 1) - A) * t) / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    rw [norm_mul, norm_mul] at ih
    calc _ = (Real.exp (-(B * (n : ℝ) ^ 2 * t / 2)) *
          (‖∏ i ∈ range n, (1 - X₀ * Q₀ ^ i)‖ * ‖∏ i ∈ range n, (1 - Q₀ / X₀ * Q₀ ^ i)‖)) *
          ((Real.exp (-((A + B * n) * t) / 2) * ‖1 - X₀ * Q₀ ^ n‖) *
          (Real.exp (-((B * (n + 1) - A) * t) / 2) * ‖1 - Q₀ / X₀ * Q₀ ^ n‖)) := by
          simp only [norm_mul]; ring
      _ ≤ (‖∏ i ∈ range n, (1 - g3_Xt X₀ A t * g3_Qt Q₀ B t ^ i)‖ *
          ‖∏ i ∈ range n, (1 - g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ i)‖) *
          (‖1 - g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n‖ *
            ‖1 - g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n‖) :=
          mul_le_mul ih (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) (by positivity)
            (by positivity)
      _ = _ := by simp only [norm_mul]; ring

/-- A nonnegative sequence with `f(i + m) = λ f(i)`, `0 ≤ λ < 1`, `m > 0`, is summable. -/
theorem n77_summable_of_shift {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {m : ℕ} (hm : 0 < m) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < 1) (h : ∀ i, f (i + m) = l * f i) : Summable f := by
  set C := ∑ i ∈ range m, f i
  have hC : 0 ≤ C := sum_nonneg fun i _ ↦ hf i
  have key : ∀ N, ∑ i ∈ range N, f i ≤ C / (1 - l) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N < m
      · calc ∑ i ∈ range N, f i ≤ C :=
              sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN.le) fun i _ _ ↦ hf i
          _ ≤ C / (1 - l) := le_div_self hC (by linarith) (by linarith)
      · obtain ⟨M, rfl⟩ : ∃ M, N = m + M := ⟨N - m, by omega⟩
        rw [sum_range_add]
        have e : ∑ x ∈ range M, f (m + x) = l * ∑ x ∈ range M, f x := by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by rw [add_comm, h]
        rw [e]
        have := ih M (by omega)
        have h1 : l * ∑ x ∈ range M, f x ≤ l * (C / (1 - l)) := mul_le_mul_of_nonneg_left this hl0
        have h2 : C + l * (C / (1 - l)) = C / (1 - l) := by
          field_simp [show (1 - l) ≠ 0 by linarith]; ring
        linarith
  exact summable_of_sum_range_le hf key

/-- `(a; q)_{n+m} = (a; q)_n (aqⁿ; q)_m`. -/
theorem n77_poch_add (a q : ℂ) (n k : ℕ) :
    (a; q)_(n + k) = (a; q)_n * (a * q ^ n; q)_k := by
  rw [qPochhammer, qPochhammer, qPochhammer, prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_add]; ring

/-- `‖Δ_m(X₀)‖ > 1` for `‖X₀‖ = 1` and `Re X₀^m < 1/2`: `Δ = |1 − X₀^m|² = 2 − 2 Re X₀^m`. -/
theorem n77_norm_Δ_gt (hX : ‖X₀‖ = 1) (hc : (X₀ ^ m).re < 1 / 2) : 1 < ‖g3_Δ m X₀‖ := by
  set w := X₀ ^ m
  have hw : ‖w‖ = 1 := by rw [norm_pow, hX, one_pow]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have e : ‖g3_Δ m X₀‖ = ‖1 - w‖ ^ 2 := by
    rw [g3_Δ, inv_pow, norm_mul, sq]
    congr 1
    rw [show 1 - w⁻¹ = -(w⁻¹ * (1 - w)) by field_simp; ring, norm_neg, norm_mul, norm_inv, hw,
      inv_one, one_mul]
  have hv2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

theorem n77_continuous_poch {a q : ℝ → ℂ} (ha : Continuous a) (hq : Continuous q) (n : ℕ) :
    Continuous fun t ↦ (a t; q t)_n := by
  induction n with
  | zero => simp only [qPochhammer, range_zero, prod_empty]; exact continuous_const
  | succ n ih =>
    simp only [qPochhammer, prod_range_succ] at ih ⊢
    exact ih.mul (continuous_const.sub (ha.mul (hq.pow n)))

/-- **Theorem 2.5 of Jang–Löbrich in the normalized variables**: for `‖X₀‖ = 1`, `Q₀` a
primitive `m`-th root of unity and `Re X₀^m < 1/2`,
`g₃(X₀e^{−At}, Q₀e^{−Bt}) → F_m^{fwd}(X₀; Q₀)` as `t → 0⁺`. -/
theorem n77_jl25_norm (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hc : (X₀ ^ m).re < 1 / 2) (A : ℤ) (B : ℕ) :
    Tendsto (fun t ↦ g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t)) (𝓝[>] 0)
      (𝓝 (g3_Ffwd m Q₀ X₀)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hX]; norm_num)
  have hQm : Q₀ ^ m = 1 := hq.pow_eq_one
  set Δ := g3_Δ m X₀ with hΔdef
  have hΔ : 1 < ‖Δ‖ := n77_norm_Δ_gt hX hc
  have hΔ0 : Δ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set D0 : ℕ → ℂ := fun n ↦ (X₀; Q₀)_n * (Q₀ / X₀; Q₀)_n with hD0def
  -- the denominators at `t = 0`
  have hXm : X₀ ^ m ≠ 1 := fun h ↦ by rw [h] at hc; norm_num at hc
  have hD0 : ∀ n, D0 n ≠ 0 := by
    intro n h0
    simp only [hD0def, qPochhammer, mul_eq_zero, prod_eq_zero_iff, mem_range] at h0
    rcases h0 with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · apply hXm
      have : (X₀ * Q₀ ^ j) ^ m = 1 := by
        rw [show X₀ * Q₀ ^ j = 1 by linear_combination -hj, one_pow]
      rwa [mul_pow, ← pow_mul, mul_comm j m, pow_mul, hQm, one_pow, mul_one] at this
    · apply hXm
      have h1 : X₀ = Q₀ ^ (j + 1) := by
        field_simp at hj; rw [pow_succ]; linear_combination hj
      rw [h1, ← pow_mul, mul_comm, pow_mul, hQm, one_pow]
  have hper : ∀ n, D0 (n + m) = D0 n * Δ := by
    intro n
    simp only [hD0def, n77_poch_add, g3_poch_root hm hq, hΔdef, g3_Δ]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm n m, pow_mul, hQm, one_pow, div_pow, hQm, inv_pow]
    ring
  -- the series at `t = 0`
  set u0 : ℕ → ℂ := fun i ↦ Q₀ ^ ((i + 1) * i) / D0 (i + 1) with hu0def
  have hu0per : ∀ i, u0 (i + m) = u0 i / Δ := by
    intro i
    simp only [hu0def]
    rw [show i + m + 1 = (i + 1) + m by ring, hper,
      show (i + 1 + m) * (i + m) = (i + 1) * i + m * (2 * i + 1 + m) by ring, pow_add,
      pow_mul Q₀ m, hQm, one_pow, mul_one]
    field_simp [hD0 (i + 1)]
  have hnorm : ∀ i, ‖u0 i‖ = ‖D0 (i + 1)‖⁻¹ := by
    intro i; simp only [hu0def]; rw [norm_div, norm_pow, hQ1, one_pow, one_div]
  set bnd : ℕ → ℝ := fun i ↦ Real.exp (B / 2) * ‖D0 (i + 1)‖⁻¹ with hbnd
  have hsb : Summable fun i ↦ ‖D0 (i + 1)‖⁻¹ := by
    refine n77_summable_of_shift (fun i ↦ by positivity) hm (l := ‖Δ‖⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hΔ) fun i ↦ ?_
    rw [show i + m + 1 = (i + 1) + m by ring, hper, norm_mul, mul_inv, mul_comm]
  have hsu : Summable u0 := Summable.of_norm (hsb.congr fun i ↦ (hnorm i).symm)
  -- its value
  have hval : ∑' i, u0 i = g3_Ffwd m Q₀ X₀ := by
    have hs := hsu.sum_add_tsum_nat_add m
    simp only [hu0per, tsum_div_const] at hs
    have h1 : (1 : ℂ) - Δ⁻¹ ≠ 0 := by
      intro h; apply hΔ.ne'
      have : Δ⁻¹ = 1 := by linear_combination -h
      rw [inv_eq_one.mp this, norm_one]
    rw [g3_Ffwd, ← hΔdef]
    have : ∑ i ∈ range m, u0 i =
        ∑ i ∈ range m, Q₀ ^ ((i + 1) * i) / ((X₀; Q₀)_(i + 1) * (Q₀ / X₀; Q₀)_(i + 1)) := rfl
    rw [← this, eq_comm, inv_mul_eq_iff_eq_mul₀ h1]
    linear_combination hs
  -- dominated convergence
  set f : ℝ → ℕ → ℂ := fun t i ↦ g3_Qt Q₀ B t ^ ((i + 1) * i) /
    ((g3_Xt X₀ A t; g3_Qt Q₀ B t)_(i + 1) *
      (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_(i + 1)) with hfdef
  have hXc : Continuous fun t ↦ g3_Xt X₀ A t := by unfold g3_Xt; fun_prop
  have hQc : Continuous fun t ↦ g3_Qt Q₀ B t := by unfold g3_Qt; fun_prop
  have hXt0 : ∀ t, g3_Xt X₀ A t ≠ 0 := fun t ↦
    mul_ne_zero hX0 (by exact_mod_cast (Real.exp_pos _).ne')
  have hab : ∀ i, Tendsto (f · i) (𝓝[>] 0) (𝓝 (u0 i)) := by
    intro i
    have hQX : Continuous fun t ↦ g3_Qt Q₀ B t / g3_Xt X₀ A t := hQc.div hXc hXt0
    have hden : Continuous fun t ↦ (g3_Xt X₀ A t; g3_Qt Q₀ B t)_(i + 1) *
        (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_(i + 1) :=
      (n77_continuous_poch hXc hQc _).mul (n77_continuous_poch hQX hQc _)
    have e0 : g3_Xt X₀ A 0 = X₀ := by simp [g3_Xt]
    have e1 : g3_Qt Q₀ B 0 = Q₀ := by simp [g3_Qt]
    have hden0 : (g3_Xt X₀ A 0; g3_Qt Q₀ B 0)_(i + 1) *
        (g3_Qt Q₀ B 0 / g3_Xt X₀ A 0; g3_Qt Q₀ B 0)_(i + 1) ≠ 0 := by
      rw [e0, e1]; exact hD0 (i + 1)
    have hca : ContinuousAt (f · i) 0 :=
      ((hQc.pow _).continuousAt).div hden.continuousAt hden0
    have h3 : Tendsto (f · i) (𝓝[>] 0) (𝓝 (f 0 i)) := hca.tendsto.mono_left nhdsWithin_le_nhds
    convert h3 using 2
    simp only [hfdef, hu0def, hD0def, e0, e1]
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖f t i‖ ≤ bnd i := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht i
    obtain ⟨ht0, ht1⟩ := ht
    have hD := n77_norm_D_ge hX hQ1 A B t (i + 1)
    set E := Real.exp (-(B * ((i + 1 : ℕ) : ℝ) ^ 2 * t / 2))
    have hD0p : 0 < ‖D0 (i + 1)‖ := norm_pos_iff.mpr (hD0 (i + 1))
    have hEp : 0 < E := Real.exp_pos _
    have hQn : ‖g3_Qt Q₀ B t‖ = Real.exp (-(B * t)) := by
      rw [g3_Qt, norm_mul, hQ1, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum : ‖g3_Qt Q₀ B t ^ ((i + 1) * i)‖ = Real.exp (-(B * t * ((i + 1) * i : ℕ))) := by
      rw [norm_pow, hQn, ← Real.exp_nat_mul]; congr 1; ring
    have hexp : Real.exp (-(B * t * ((i + 1) * i : ℕ))) / E ≤ Real.exp (B / 2) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      push_cast
      have hB0 : (0 : ℝ) ≤ B := by positivity
      have hx : ((i : ℝ) + 1) - ((i : ℝ) + 1) ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (i : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hB0 ht0.le),
        mul_le_mul_of_nonneg_left ht1 hB0]
    simp only [hfdef, hbnd]
    rw [norm_div, hnum]
    calc _ ≤ Real.exp (-(B * t * ((i + 1) * i : ℕ))) / (E * ‖D0 (i + 1)‖) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD
      _ = Real.exp (-(B * t * ((i + 1) * i : ℕ))) / E * ‖D0 (i + 1)‖⁻¹ := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)
  have := tendsto_tsum_of_dominated_convergence (hsb.mul_left (Real.exp (B / 2))) hab hbound
  rw [hval] at this
  exact this

/-- **Theorem 2.5 of Jang–Löbrich** (arXiv:1504.05365v3), the hypothesis `g3_JL25` of the
g₃ paper: for `α = {k′(a/b + Ah/k)} ∈ (1/6, 5/6)` the radial limit of `g₃(ζ_b^a q^A, q^B)` at
`q = ζ_k^h e^{−t}`, `t → 0⁺`, is `F_{k′}^{fwd}(X₀; Q₀)`. -/
theorem n77_g3_JL25 : g3_JL25 := by
  intro a b A B h k hb hab hB hBA hk hhk h1 h2
  obtain ⟨hk0, -, -, -⟩ := g3_kp_spec hk B
  have hc := g3_coprime_hBp hk hhk B
  have hq' : IsPrimitiveRoot (g3_Q0 B h k) (g3_kp k B) := by
    have := g3_e_prim hk0 hc
    rw [g3_Q0]; convert this using 2; push_cast; ring
  have hXs : g3_X0 a b A h k ^ g3_kp k B = g3_e (g3_alpha a b A B h k) := by
    rw [g3_X0, g3_e_pow, show g3_alpha a b A B h k =
      Int.fract ((g3_kp k B : ℝ) * ((a : ℝ) / b + A * h / k)) from rfl, Int.fract,
      sub_eq_add_neg, ← Int.cast_neg, g3_e_add_int]
  have hre : (g3_X0 a b A h k ^ g3_kp k B).re < 1 / 2 := by
    rw [hXs]; exact g3_cos_lt_half h1 h2
  simp only [g3_X_eq, g3_q_pow_B hk]
  exact n77_jl25_norm hk0 hq' (g3_norm_e _) hre A B

end MockTheta.N77
