module

public import MockTheta.N55DTau
import Mathlib.Tactic

/-!
# v166 Lemma P160 (b): the remainder `τ^{(J)}` at `q = −e^{−t}`

For `δ ≤ |z| ≤ 1`, `z` real: `|τ^{(J)}(z)| ≤ C₁·|(−q; q)_J| + C₂·t^{−1}e^{−c/t}` for small `t`, and
`|(−q; q)_J| ≤ 2^J·J!·t^{⌈J/2⌉}`. The proof of the text: two steps of the equation of `τ` at a
time, `|(w; q)₂| ≤ θ = 1 − δ′²/2` for `δ′ = δ/2 ≤ |w| ≤ 1`, and `⌊log 2/(2t)⌋` iterations.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N55

open MockTheta.RK

lemma n55d_neg_exp_pow_two_mul (t : ℝ) (p : ℕ) :
    (-(Real.exp (-t) : ℂ)) ^ (2 * p) = ((Real.exp (-t) ^ (2 * p) : ℝ) : ℂ) := by
  rw [neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]; push_cast; rfl

lemma n55d_norm_neg_exp (t : ℝ) : ‖(-(Real.exp (-t) : ℂ))‖ = Real.exp (-t) := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The remainder bound of Lemma P160 (b). -/
theorem n55d_P160_b_tau (J : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₁ C₂ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℝ, δ ≤ |z| → |z| ≤ 1 →
      ‖n55d_tau (-(Real.exp (-t) : ℂ)) J z‖ ≤
        C₁ * ‖qPochhammer (-(-(Real.exp (-t) : ℂ))) (-(Real.exp (-t) : ℂ)) J‖ +
          C₂ * t⁻¹ * Real.exp (-c / t) := by
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / 2 := by rw [hd]; linarith
  set θ := 1 - d ^ 2 / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; nlinarith
  have hθ1 : θ < 1 := by rw [hθ]; nlinarith
  set B := 2 * J * 2 ^ J * (d⁻¹) ^ J with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨6 * (2 / d) ^ J / (1 - θ), θ⁻¹ * (9 + B), d ^ 2 / 2 * (Real.log 2 / 2),
    min (d ^ 2 / 4) (1 / 4), by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
    by positivity, fun t ht htt z hzδ hz1 ↦ ?_⟩
  have ht4 : t ≤ 1 / 4 := htt.trans (min_le_right _ _)
  have htd : t ≤ d ^ 2 / 4 := htt.trans (min_le_left _ _)
  set x := Real.exp (-t) with hx
  set q : ℂ := -(x : ℂ) with hq
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxt : 1 - t ≤ x := by linarith [Real.add_one_le_exp (-t)]
  have hq1 : ‖q‖ < 1 := by rw [hq, n55d_norm_neg_exp]; exact hx1
  have hq0 : q ≠ 0 := by rw [hq]; exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hx0.ne')
  have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (fun h ↦ by
    rw [h, abs_zero] at hzδ; linarith)
  set A := ‖qPochhammer (-q) q J‖ with hA
  set P := ⌊Real.log 2 / (2 * t)⌋₊ with hP
  set w : ℕ → ℝ := fun p ↦ z * x ^ (2 * p) with hw
  have hzp : ∀ p, (z : ℂ) * q ^ (2 * p) = (w p : ℂ) := fun p ↦ by
    simp only [hw, hq, hx, n55d_neg_exp_pow_two_mul]; push_cast; ring
  have hw1 : ∀ p, |w p| ≤ 1 := fun p ↦ by
    simp only [hw]; rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le _)]
    nlinarith [pow_le_one₀ hx0.le hx1.le (n := 2 * p), pow_nonneg hx0.le (2 * p), abs_nonneg z]
  have hwd : ∀ p ≤ P, d ≤ |w p| := fun p hp ↦ by
    simp only [hw]; rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le _)]
    have hpt : (p : ℝ) * (2 * t) ≤ Real.log 2 := by
      have : (p : ℝ) ≤ Real.log 2 / (2 * t) :=
        (Nat.cast_le.2 hp).trans (Nat.floor_le (by positivity))
      rwa [le_div_iff₀ (by positivity)] at this
    have hx2 : 1 / 2 ≤ x ^ (2 * p) := by
      rw [hx, ← Real.exp_nat_mul]
      have : Real.exp (-Real.log 2) ≤ Real.exp ((2 * p : ℕ) * -t) :=
        Real.exp_le_exp.2 (by push_cast; nlinarith)
      rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at this
    rw [hd]; nlinarith [abs_nonneg z]
  -- the iteration
  set T : ℕ → ℂ := fun p ↦ n55d_tau q J (z * q ^ (2 * p)) with hT
  set a : ℕ → ℂ := fun p ↦ ∑ l ∈ range 2, (-1) ^ l * qPochhammer ((z : ℂ) * q ^ (2 * p)) q l *
    n55d_src q J ((z : ℂ) * q ^ (2 * p) * q ^ l) with ha
  set m : ℕ → ℂ := fun p ↦ (-1) ^ 2 * qPochhammer ((z : ℂ) * q ^ (2 * p)) q 2 with hm
  have hTrec : ∀ p, T p = a p + m p * T (p + 1) := fun p ↦ by
    have hzp0 : (z : ℂ) * q ^ (2 * p) ≠ 0 := mul_ne_zero hz0 (pow_ne_zero _ hq0)
    simp only [hT, ha, hm]
    rw [n55d_tau_unroll hq1 hq0 J hzp0 2, mul_assoc (z : ℂ), ← pow_add,
      show 2 * p + 2 = 2 * (p + 1) by ring]
  have hmb : ∀ p < P, ‖m p‖ ≤ θ := fun p hp ↦ by
    simp only [hm]
    rw [hzp, neg_one_sq, one_mul]
    have e : qPochhammer (w p : ℂ) q 2 = (((1 - w p) * (1 + w p * x) : ℝ) : ℂ) := by
      rw [qPochhammer_succ', qPochhammer_one, hq]; push_cast; ring
    have hwp := hw1 p
    have hpair := n55d_pair_le ht (by linarith) hwp
    rw [e, Complex.norm_real, Real.norm_of_nonneg hpair.1]
    have hwdp := hwd p hp.le
    have hw2 : d ^ 2 ≤ w p ^ 2 := by
      have := mul_self_le_mul_self hd0.le hwdp
      rw [← sq, ← sq, sq_abs] at this; exact this
    have hwa : -(w p * (1 - x)) ≤ 1 * t := by
      have : |w p * (1 - x)| ≤ 1 * t := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - x)]
        exact mul_le_mul hwp (by linarith) (by linarith) (by norm_num)
      linarith [neg_abs_le (w p * (1 - x))]
    have e2 : (1 - w p) * (1 + w p * x) = 1 - w p * (1 - x) - w p ^ 2 * x := by ring
    rw [e2, hθ]
    nlinarith
  have hab : ∀ p < P, ‖a p‖ ≤ 6 * A * (2 / d) ^ J := fun p hp ↦ by
    simp only [ha]
    rw [sum_range_succ, sum_range_one, pow_zero, qPochhammer_zero, one_mul, one_mul, pow_one,
      pow_one, qPochhammer_one, hzp, pow_zero, mul_one]
    have hwdp := hwd p hp.le
    have hwn : ‖(w p : ℂ)‖ = |w p| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hsrc : ∀ u : ℂ, d / 2 ≤ ‖u‖ → ‖n55d_src q J u‖ ≤ 2 * A * (2 / d) ^ J := fun u hu ↦ by
      have hu0 : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
      rw [n55d_src, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, ← hA, norm_pow, norm_inv]
      gcongr
      rw [inv_le_comm₀ hu0 (by positivity), inv_div]; exact hu
    have h1 : ‖n55d_src q J (w p : ℂ)‖ ≤ 2 * A * (2 / d) ^ J :=
      hsrc _ (by rw [hwn]; linarith)
    have h2 : ‖n55d_src q J ((w p : ℂ) * q)‖ ≤ 2 * A * (2 / d) ^ J := hsrc _ (by
      rw [norm_mul, hwn, hq, n55d_norm_neg_exp, ← hx]
      nlinarith)
    have h3 : ‖(1 : ℂ) - (w p : ℂ)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, hwn]; linarith [hw1 p]
    calc ‖n55d_src q J (w p : ℂ) + (-1) * (1 - (w p : ℂ)) * n55d_src q J ((w p : ℂ) * q)‖
        ≤ ‖n55d_src q J (w p : ℂ)‖ + 1 * ‖(1 : ℂ) - (w p : ℂ)‖ *
            ‖n55d_src q J ((w p : ℂ) * q)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, norm_one]
      _ ≤ 2 * A * (2 / d) ^ J + 1 * 2 * (2 * A * (2 / d) ^ J) := by gcongr
      _ = 6 * A * (2 / d) ^ J := by ring
  have hiter := n55d_iter_bound T a m hθ0.le hTrec P hab hmb
  have hT0 : T 0 = n55d_tau q J z := by simp only [hT, mul_zero, pow_zero, mul_one]
  have hTP : ‖T P‖ ≤ 9 / t + B := by
    simp only [hT]
    rw [hzp, n55d_tau]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact n55d_norm_G_le ht (by linarith) (hw1 P)
    · exact n55d_norm_PJ_le hq1.le J hd0 (by linarith) (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hwd P le_rfl)
  have hθe : θ ≤ Real.exp (-(d ^ 2 / 2)) := by
    rw [hθ]; linarith [Real.add_one_le_exp (-(d ^ 2 / 2))]
  have hPt : Real.log 2 / 2 / t ≤ P + 1 := by
    rw [div_div, mul_comm 2 t, ← div_div]
    have := Nat.lt_floor_add_one (Real.log 2 / (2 * t))
    rw [← hP, div_div, mul_comm t 2] at *
    linarith
  have hθP := n55d_theta_pow_le hθ0 hθe (by positivity) hPt
  have hgeo := n55d_geom_sum_le hθ0.le hθ1 P
  have hA0 : 0 ≤ A := norm_nonneg _
  rw [hT0] at hiter
  have h9 : 9 / t + B ≤ (9 + B) * t⁻¹ := by
    rw [add_mul, div_eq_mul_inv]
    have : B ≤ B * t⁻¹ := le_mul_of_one_le_right hB0 (one_le_inv_iff₀.2 ⟨ht, by linarith⟩)
    linarith
  calc ‖n55d_tau q J z‖ ≤ 6 * A * (2 / d) ^ J * ∑ k ∈ range P, θ ^ k + θ ^ P * ‖T P‖ := hiter
    _ ≤ 6 * A * (2 / d) ^ J * (1 / (1 - θ)) +
        θ⁻¹ * Real.exp (-(d ^ 2 / 2 * (Real.log 2 / 2)) / t) * ((9 + B) * t⁻¹) := by
        gcongr
        exact hTP.trans h9
    _ = _ := by rw [neg_div]; ring

/-- `|(−q; q)_J| ≤ 2^J J! t^{⌈J/2⌉}` at `q = −e^{−t}`. -/
theorem n55d_P160_b_poch {t : ℝ} (ht : 0 < t) (J : ℕ) :
    ‖qPochhammer (-(-(Real.exp (-t) : ℂ))) (-(Real.exp (-t) : ℂ)) J‖ ≤
      2 ^ J * J.factorial * t ^ ((J + 1) / 2) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have e : (-(Real.exp (-t) : ℂ)) = ((Real.exp (-t) : ℝ) : ℂ) * (-1) := by ring
  rw [e]
  refine (n55d_negPoch_le_fact hζ one_pos (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) J).trans ?_
  rw [show (J + 1) / (2 * 1) = (J + 1) / 2 by ring]
  gcongr
  · linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)]
  · linarith [Real.add_one_le_exp (-t)]

/-- **v166 Lemma P160 (b)**: let `q = −e^{−t}`, `J ≥ 0` and `0 < δ ≤ 1`. There are
`C₁, C₂, c, t₀ > 0` such that for `0 < t ≤ t₀` and real `z` with `δ ≤ |z| ≤ 1`:
`|τ^{(J)}(z)| ≤ C₁·|(−q; q)_J| + C₂·t^{−1}e^{−c/t}`, `τ^{(J)} = G − P^{(J)}`. And
`|(−q; q)_J| ≤ 2^J·J!·t^{⌈J/2⌉}`.

Scope: `G` is `n55d_G`, `P^{(J)}` is `MockTheta.RK.rk_PJ` (v166 Lemma P159); `C₁, C₂` are
real numbers (they are positive in the proof), `c, t₀ > 0`; the second bound holds for all
`t > 0`, with `⌈J/2⌉` written `⌊(J + 1)/2⌋`.
[formalises: v166 Lemma P160 (b)] -/
theorem n55d_lemmaP160_b (J : ℕ) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C₁ C₂ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ z : ℝ, δ ≤ |z| → |z| ≤ 1 →
      ‖n55d_tau (-(Real.exp (-t) : ℂ)) J z‖ ≤
        C₁ * ‖qPochhammer (-(-(Real.exp (-t) : ℂ))) (-(Real.exp (-t) : ℂ)) J‖ +
          C₂ * t⁻¹ * Real.exp (-c / t)) ∧
    (∀ t : ℝ, 0 < t → ‖qPochhammer (-(-(Real.exp (-t) : ℂ))) (-(Real.exp (-t) : ℂ)) J‖ ≤
      2 ^ J * J.factorial * t ^ ((J + 1) / 2)) :=
  ⟨fun _ hδ0 hδ1 ↦ n55d_P160_b_tau J hδ0 hδ1, fun _ ht ↦ n55d_P160_b_poch ht J⟩

end MockTheta.N55
