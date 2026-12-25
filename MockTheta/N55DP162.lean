module

public import MockTheta.N55DTau
import Mathlib.Tactic

/-!
# v168 Lemma P162 (a, b, c): bounds at `q = ζe^{−t}`, `ζ` of even order `N = 2M`

(a) `|(z; q)_i| ≤ C₀` for `z ∈ 𝓡` (`N55DP195`), and `|G(z)| ≤ (1 + 2C₀)/t`, from
`G(z) = 1 + z·Σ_i (−q)^i (z; q)_i` (`N55DP160`). (b) is `n55d_lemmaP162_ab`. (c) The remainder
`τ^{(J)} = G − P^{(J)}` with `N` steps of its equation at a time (`N55DTau`): for `z ∈ 𝓡` with
`|z| ≥ δ`, `|τ^{(J)}(z)| ≤ C₁|(−q)_J| + C₂t^{−1}e^{−c/t}`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N55

open MockTheta.RK

lemma n55d_one_sub_exp_ge {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have h := Real.add_one_le_exp t
  have hpos := Real.exp_pos t
  have e : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  rw [e]
  have : (Real.exp t)⁻¹ * Real.exp t = 1 := inv_mul_cancel₀ hpos.ne'
  have hinv : (Real.exp t)⁻¹ ≤ 1 / (1 + t) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [inv_pos.2 hpos]
  have : 1 / (1 + t) ≤ 1 - t / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- `|G(z)| ≤ (1 + 2C₀)/t` for `z ∈ 𝓡`, `0 < t ≤ 1`. -/
theorem n55d_P162_G {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) {z : ℂ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : z ^ (2 * M) = y) :
    ‖n55d_G (ζ * cexp (-t)) z‖ ≤ (1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))) / t := by
  have hN0 : 0 < 2 * M := by omega
  set C₀ := 2 ^ (2 * M) * Real.exp (n55d_D (2 * M)) with hC₀
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  rw [n55d_q_eq]
  set q : ℂ := (ρ : ℂ) * ζ with hq
  have hqn : ‖q‖ = ρ := by rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
    hζ.norm'_eq_one hN0.ne', mul_one]
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact hρ1
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  have hH : ‖n55d_H q z‖ ≤ C₀ / (1 - ρ) := by
    refine (norm_tsum_le_tsum_norm (n55d_summable_H hq1 z).norm).trans ?_
    calc ∑' i : ℕ, ‖(-q) ^ i * qPochhammer z q i‖ ≤ ∑' i : ℕ, C₀ * ρ ^ i := by
          refine (n55d_summable_H hq1 z).norm.tsum_le_tsum (fun i ↦ ?_) (hgeo.mul_left _)
          rw [norm_mul, norm_pow, norm_neg, hqn, mul_comm]
          exact mul_le_mul_of_nonneg_right (n55d_poch_R_le_C0 hζ hN0 hρ0
            hρ1.le hy0 hy1 hz i) (pow_nonneg hρ0 _)
      _ = C₀ / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hρt := n55d_one_sub_exp_ge ht ht1
  rw [← hρ] at hρt
  have hC₀0 : 0 ≤ C₀ := by positivity
  rw [n55d_G_eq hq1]
  calc ‖1 + z * n55d_H q z‖ ≤ 1 + 1 * (C₀ / (1 - ρ)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        gcongr
    _ ≤ 1 / t + C₀ / (t / 2) := by
        have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
        have : C₀ / (1 - ρ) ≤ C₀ / (t / 2) := div_le_div_of_nonneg_left hC₀0 (by positivity) hρt
        linarith
    _ = _ := by field_simp

/-- The remainder bound of Lemma P162 (c). -/
theorem n55d_P162_c {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (J : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₁ C₂ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ,
      (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) → δ ≤ ‖z‖ →
      ‖n55d_tau (ζ * cexp (-t)) J z‖ ≤
        C₁ * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ + C₂ * t⁻¹ * Real.exp (-c / t) := by
  set N := 2 * M with hNdef
  have hN0 : 0 < N := by omega
  have hN : Even N := even_two_mul M
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set C₀ := 2 ^ N * Real.exp (n55d_D N) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set D := n55d_D N with hD
  have hD0 : 0 < D := by rw [hD, n55d_D]; positivity
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / 2 := by rw [hd]; linarith
  have hdN0 : 0 < d ^ N := pow_pos hd0 N
  have hdN1 : d ^ N ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  set θ := 1 - d ^ N / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  set B := 2 * J * 2 ^ J * (d⁻¹) ^ J with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨N * C₀ * 2 * (2 / d) ^ J / (1 - θ), θ⁻¹ * ((1 + 2 * C₀) + B),
    d ^ N / 2 * (Real.log 2 / N), min (1 / (2 * N)) (d ^ N / (2 * D)),
    by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
    by positivity, fun t ht htt z ⟨y, hy0, hy1, hz⟩ hzδ ↦ ?_⟩
  have htN : t ≤ 1 / (2 * N) := htt.trans (min_le_left _ _)
  have htD : t ≤ d ^ N / (2 * D) := htt.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := htN.trans (by rw [div_le_one (by positivity)]; linarith)
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1ρ : 1 - ρ ≤ t := by linarith [Real.add_one_le_exp (-t)]
  rw [n55d_q_eq]
  set q : ℂ := (ρ : ℂ) * ζ with hq
  have hqn : ‖q‖ = ρ := by rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
    hζ.norm'_eq_one hN0.ne', mul_one]
  have hq1 : ‖q‖ < 1 := by rw [hqn]; exact hρ1
  have hq0 : q ≠ 0 := by rw [← norm_pos_iff, hqn]; exact hρ0
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff]; linarith
  set A := ‖qPochhammer (-q) q J‖ with hA
  set P := ⌊Real.log 2 / N / t⌋₊ with hP
  -- the points `z_p = zq^{Np} = zρ^{Np}`
  have hzp : ∀ p, z * q ^ (N * p) = z * ((ρ ^ (N * p) : ℝ) : ℂ) := fun p ↦ by
    rw [hq, mul_pow, pow_mul ζ, hζ.pow_eq_one, one_pow, mul_one]; push_cast; ring
  have hzpN : ∀ p, (z * q ^ (N * p)) ^ N = ((y * ρ ^ (N * p * N) : ℝ) : ℂ) := fun p ↦ by
    rw [hzp, mul_pow, hz, ← Complex.ofReal_pow, ← pow_mul]; push_cast; ring
  have hyp0 : ∀ p, 0 ≤ y * ρ ^ (N * p * N) := fun p ↦ mul_nonneg hy0 (pow_nonneg hρ0.le _)
  have hyp1 : ∀ p, y * ρ ^ (N * p * N) ≤ 1 := fun p ↦ by
    nlinarith [pow_le_one₀ hρ0.le hρ1.le (n := N * p * N), pow_nonneg hρ0.le (N * p * N)]
  have hzpn : ∀ p, ‖z * q ^ (N * p)‖ = ‖z‖ * ρ ^ (N * p) := fun p ↦ by
    rw [hzp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ0.le _)]
  have hz1 := n55d_norm_le_one_of_pow hN0 hy0 hy1 hz
  have hzpd : ∀ p ≤ P, d ≤ ‖z * q ^ (N * p)‖ := fun p hp ↦ by
    rw [hzpn]
    have hpt : (p : ℝ) * (N * t) ≤ Real.log 2 := by
      have : (p : ℝ) ≤ Real.log 2 / N / t :=
        (Nat.cast_le.2 hp).trans (Nat.floor_le (by positivity))
      rw [div_div, le_div_iff₀ (by positivity)] at this; linarith
    have hx2 : 1 / 2 ≤ ρ ^ (N * p) := by
      rw [hρ, ← Real.exp_nat_mul]
      have : Real.exp (-Real.log 2) ≤ Real.exp ((N * p : ℕ) * -t) :=
        Real.exp_le_exp.2 (by push_cast; nlinarith)
      rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at this
    rw [hd]; nlinarith [norm_nonneg z]
  have hρN : 1 / 2 ≤ ρ ^ N := by
    rw [hρ, ← Real.exp_nat_mul]
    have : 1 - (N : ℝ) * t ≤ Real.exp (N * -t) := by linarith [Real.add_one_le_exp (N * -t)]
    have : (N : ℝ) * t ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at htN; linarith
    linarith
  -- the iteration
  set T : ℕ → ℂ := fun p ↦ n55d_tau q J (z * q ^ (N * p)) with hT
  set a : ℕ → ℂ := fun p ↦ ∑ l ∈ range N, (-1) ^ l * qPochhammer (z * q ^ (N * p)) q l *
    n55d_src q J (z * q ^ (N * p) * q ^ l) with ha
  set m : ℕ → ℂ := fun p ↦ (-1) ^ N * qPochhammer (z * q ^ (N * p)) q N with hm
  have hTrec : ∀ p, T p = a p + m p * T (p + 1) := fun p ↦ by
    have hzp0 : z * q ^ (N * p) ≠ 0 := mul_ne_zero hz0 (pow_ne_zero _ hq0)
    simp only [hT, ha, hm]
    rw [n55d_tau_unroll hq1 hq0 J hzp0 N, mul_assoc z, ← pow_add,
      show N * p + N = N * (p + 1) by ring]
  have hmb : ∀ p < P, ‖m p‖ ≤ θ := fun p hp ↦ by
    simp only [hm]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hblk := n55d_block_R hζ hN0 hρ0.le hρ1.le (hyp0 p) (hyp1 p) (hzpN p) 0
    simp only [zero_mul, zero_add, pow_zero, mul_one] at hblk
    have hypd : d ^ N ≤ y * ρ ^ (N * p * N) := by
      have e : ‖(z * q ^ (N * p)) ^ N‖ = y * ρ ^ (N * p * N) := by
        rw [hzpN, Complex.norm_real, Real.norm_of_nonneg (hyp0 p)]
      rw [← e, norm_pow]
      exact pow_le_pow_left₀ hd0.le (hzpd p hp.le) N
    have hDt : D * (1 - ρ) ≤ d ^ N / 2 := by
      have : D * t ≤ d ^ N / 2 := by
        rw [le_div_iff₀ (by positivity)] at htD; linarith
      nlinarith
    unfold qPochhammer
    rw [← hq] at hblk
    rw [hθ]; linarith
  have hsrc : ∀ u : ℂ, d / 2 ≤ ‖u‖ → ‖n55d_src q J u‖ ≤ 2 * A * (2 / d) ^ J := fun u hu ↦ by
    have hu0 : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
    rw [n55d_src, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, ← hA, norm_pow, norm_inv]
    gcongr
    rw [inv_le_comm₀ hu0 (by positivity), inv_div]; exact hu
  have hab : ∀ p < P, ‖a p‖ ≤ N * (C₀ * (2 * A * (2 / d) ^ J)) := fun p hp ↦ by
    simp only [ha]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ range N, ‖(-1) ^ l * qPochhammer (z * q ^ (N * p)) q l *
          n55d_src q J (z * q ^ (N * p) * q ^ l)‖
        ≤ ∑ _l ∈ range N, C₀ * (2 * A * (2 / d) ^ J) := by
          refine sum_le_sum fun l hl ↦ ?_
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          refine mul_le_mul ?_ (hsrc _ ?_) (norm_nonneg _) hC₀0
          · have := n55d_poch_R_le_C0 hζ hN0 hρ0.le hρ1.le (hyp0 p) (hyp1 p) (hzpN p) l
            rwa [← hq] at this
          · rw [norm_mul, norm_pow, hqn]
            have hl' : l ≤ N := (mem_range.1 hl).le
            have : ρ ^ N ≤ ρ ^ l := pow_le_pow_of_le_one hρ0.le hρ1.le hl'
            have := hzpd p hp.le
            nlinarith [pow_nonneg hρ0.le l]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hiter := n55d_iter_bound T a m hθ0.le hTrec P hab hmb
  have hT0 : T 0 = n55d_tau q J z := by simp only [hT, mul_zero, pow_zero, mul_one]
  have hTP : ‖T P‖ ≤ (1 + 2 * C₀) / t + B := by
    simp only [hT]
    rw [n55d_tau]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have := n55d_P162_G hζ hM ht ht1 (hyp0 P) (hyp1 P) (hzpN P)
      rwa [n55d_q_eq] at this
    · exact n55d_norm_PJ_le hq1.le J hd0 (by linarith) (hzpd P le_rfl)
  have hθe : θ ≤ Real.exp (-(d ^ N / 2)) := by
    rw [hθ]; linarith [Real.add_one_le_exp (-(d ^ N / 2))]
  have hPt : Real.log 2 / N / t ≤ P + 1 := (Nat.lt_floor_add_one _).le
  have hθP := n55d_theta_pow_le hθ0 hθe (by positivity) hPt
  have hgeo := n55d_geom_sum_le hθ0.le hθ1 P
  have hA0 : 0 ≤ A := norm_nonneg _
  rw [hT0] at hiter
  have h9 : (1 + 2 * C₀) / t + B ≤ ((1 + 2 * C₀) + B) * t⁻¹ := by
    rw [add_mul, div_eq_mul_inv]
    have : B ≤ B * t⁻¹ := le_mul_of_one_le_right hB0 (one_le_inv_iff₀.2 ⟨ht, ht1⟩)
    linarith
  calc ‖n55d_tau q J z‖ ≤ N * (C₀ * (2 * A * (2 / d) ^ J)) * ∑ k ∈ range P, θ ^ k +
        θ ^ P * ‖T P‖ := hiter
    _ ≤ N * (C₀ * (2 * A * (2 / d) ^ J)) * (1 / (1 - θ)) +
        θ⁻¹ * Real.exp (-(d ^ N / 2 * (Real.log 2 / N)) / t) * (((1 + 2 * C₀) + B) * t⁻¹) := by
        gcongr
        exact hTP.trans h9
    _ = _ := by ring

/-- **v168 Lemma P162**, parts (a), (b), (c), at `q = ζe^{−t}`, `ζ` a primitive root of unity of
even order `N = 2M`, `C₀ = 2^N e^{2^N N²}`, `𝓡 = {z : z^N ∈ [0, 1]}`.
(a) `|(z; q)_i| ≤ C₀` for `z ∈ 𝓡`, `i ≥ 0`, and `|G(z)| ≤ (1 + 2C₀)/t` for `z ∈ 𝓡`.
(b) `|(−q)_J| ≤ 2^J (Jt)^{ν(J)}`, `ν(J) = ⌊(J + M)/N⌋`, and `|(−q)_j| ≤ C₀|(−q)_J|` for `j ≥ J`.
(c) For `J ≥ 0`, `0 < δ ≤ 1` there are `C₁, C₂` and `c, t₀ > 0` with
`|τ^{(J)}(z)| ≤ C₁|(−q)_J| + C₂t^{−1}e^{−c/t}` for `0 < t ≤ t₀`, `z ∈ 𝓡`, `|z| ≥ δ`.

Scope: in (a) the first bound for every `t > 0`, the bound for `G` for `0 < t ≤ 1` (the text:
`Nt ≤ 1`); `C₀ = 2^N e^{2^N N²}` (the text: `2^N e^{2K/N}`); `G = n55d_G`,
`τ^{(J)} = n55d_tau` with `P^{(J)} = MockTheta.RK.rk_PJ`. Not formalised: (d), the two-sided
bound of `|T_n(0)|` by the integral `h_N`.
[formalises: v168 Lemma P162 (a and b and c)] -/
theorem n55d_lemmaP162_abc {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ((∀ t : ℝ, 0 < t → ∀ z : ℂ, (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) → ∀ i : ℕ,
      ‖qPochhammer z (ζ * cexp (-t)) i‖ ≤ 2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) →
      ‖n55d_G (ζ * cexp (-t)) z‖ ≤ (1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))) / t)) ∧
    ((∀ t : ℝ, 0 < t → ∀ J : ℕ, ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ ≤
      2 ^ J * ((J : ℝ) * t) ^ ((J + M) / (2 * M))) ∧
    (∀ t : ℝ, 0 < t → ∀ J j : ℕ, J ≤ j →
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j‖ ≤
        2 ^ (2 * M) * Real.exp (n55d_D (2 * M)) *
          ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖)) ∧
    (∀ (J : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∃ C₁ C₂ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ,
      (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) → δ ≤ ‖z‖ →
      ‖n55d_tau (ζ * cexp (-t)) J z‖ ≤
        C₁ * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ +
          C₂ * t⁻¹ * Real.exp (-c / t)) := by
  obtain ⟨ha1, hb1, hb2⟩ := n55d_lemmaP162_ab hζ hM
  exact ⟨⟨ha1, fun t ht ht1 z ⟨y, hy0, hy1, hz⟩ ↦ n55d_P162_G hζ hM ht ht1 hy0 hy1 hz⟩,
    ⟨hb1, hb2⟩, fun J δ hδ0 hδ1 ↦ n55d_P162_c hζ hM J hδ0 hδ1⟩

end MockTheta.N55
