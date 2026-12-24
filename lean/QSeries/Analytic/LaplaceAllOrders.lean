module

public import QSeries.Analytic.LaplaceAllOrdersGauss
import Mathlib.Tactic

/-!
# Laplace's method with complex `t` to all orders

The all-orders form of `laplace_method` (`QSeries.Analytic.LaplaceMethod`): the contour is
parametrised by `s ∈ ℝ` with the saddle at `s = 0`, `t` is complex, `T = |t|`, `u = T/t`.
Fix `N ≥ 1`. Hypotheses (constants `c, r, C, A`):

* (Taylor) `|V(s) − V₀ − A₂s²/2 − Σ_{j=3}^{2N+1} A_j s^j| ≤ C|s|^{2N+2}` for `|s| ≤ r`,
  `|A_j| ≤ C`;
* (L1) `Re((V(s) − V₀)·u) ≤ −c·min(s², |s|)` for all `s`;
* (L2) `|f(s)| ≤ Ce^{C|s|}|e^{V(s)/t}|` for all `s`, and
  `|f(s) − e^{V(s)/t}·Σ_{m<N} Σ_{l<2N} B_{m,l}s^l t^m| ≤ C(T + s²)^N|e^{V(s)/t}|` for `|s| ≤ r`,
  `|B_{m,l}| ≤ C`.

Then (`lao_laplace_all_orders`) `f` is integrable and, with
`M = (2πt/(−A₂))^{1/2}e^{V₀/t}` (principal root) and `|A₂| ≤ A`,
`|∫ f − M·Σ_{k<N} c_k t^k| ≤ K·T^N·|M|` for `0 < T ≤ T₀`, where `c_k = lao_coeff N A₂ A B k`
(`QSeries.Analytic.LaplaceAllOrdersGauss`: explicit finite sums, the formal Gaussian
expectation; `c₀ = B₀₀`, `c₁` in `lao_coeff_one`) and `T₀`, `K` depend only on
`N, c, r, C, A`.

Proof: `Re(−A₂u) ≥ c` follows from (L1) and the Taylor bound (`lao_re_beta`). With
`g(s) = Σ_j A_j s^j`, `P = Σ B_{m,l}s^l t^m` and `Q = P·Σ_{p<2N}(g/t)^p/p!` (`lao_Q`), the
integrand is compared on the whole line with `e^{V₀/t}e^{A₂s²/(2t)}Q(s)`: on `|s| ≤ δ` the
difference is `O(T^N e^{−cs²/(8T)})|e^{V₀/t}|` (`lao_local`: amplitude error, Taylor error of
the exponent, truncation of the exponential series), and on `|s| > δ` both are
`O(T^N e^{−cδ|s|/(8T)})|e^{V₀/t}|`. The comparison function is integrated exactly by
`lao_integral_gauss` and truncated at order `N` by `lao_trunc`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-! ### Elementary bounds -/

lemma lao_exp_neg_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (n : ℕ) :
    Real.exp (-(a / T)) ≤ n.factorial * (1 / a) ^ n * T ^ n := by
  have h := Real.pow_div_factorial_le_exp (a / T) (by positivity) n
  have hp : 0 < (a / T) ^ n / n.factorial := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (a / T))⁻¹ ≤ ((a / T) ^ n / n.factorial)⁻¹ := inv_anti₀ hp h
    _ = _ := by rw [inv_div, div_pow, one_div_pow]; field_simp

lemma lao_far_split {a δ T s : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hT : 0 < T) (hs : δ ≤ |s|)
    (n : ℕ) :
    Real.exp (-(a * |s|) / T) ≤
      n.factorial * (2 / (a * δ)) ^ n * T ^ n * Real.exp (-(a / 2 * |s|) / T) := by
  have h1 := lao_exp_neg_le (a := a * δ / 2) (by positivity) hT n
  rw [show 1 / (a * δ / 2) = 2 / (a * δ) by field_simp] at h1
  have h2 : Real.exp (-(a * |s|) / T) ≤
      Real.exp (-(a * δ / 2 / T)) * Real.exp (-(a / 2 * |s|) / T) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    rw [show -(a * δ / 2 / T) + -(a / 2 * |s|) / T = -(a * δ / 2 + a / 2 * |s|) / T by ring,
      div_le_div_iff_of_pos_right hT]
    nlinarith
  calc _ ≤ _ := h2
    _ ≤ _ := by gcongr

/-- From the Taylor bound and (L1): `Re(−A₂u) ≥ c`. -/
lemma lao_re_beta {c ρ K3 : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK3 : 0 ≤ K3)
    {u V0 A2 : ℂ} {V : ℝ → ℂ} (hu : ‖u‖ = 1)
    (hTay : ∀ s : ℝ, |s| ≤ ρ → ‖V s - V0 - A2 / 2 * s ^ 2‖ ≤ K3 * |s| ^ 3)
    (hL1 : ∀ s : ℝ, ((V s - V0) * u).re ≤ -(c * min (s ^ 2) |s|)) :
    c ≤ (-A2 * u).re := by
  set s₀ : ℝ := min ρ (c / (2 * (K3 + 1))) with hs₀
  have hs₀p : 0 < s₀ := by positivity
  have hs₀ρ : s₀ ≤ ρ := min_le_left _ _
  have hs₀1 : s₀ ≤ 1 := hs₀ρ.trans hρ1
  have hs₀c : s₀ ≤ c / (2 * (K3 + 1)) := min_le_right _ _
  have hL := hL1 s₀
  have hmin : min (s₀ ^ 2) |s₀| = s₀ ^ 2 := by
    rw [abs_of_pos hs₀p]; exact min_eq_left (by nlinarith)
  rw [hmin] at hL
  have hR := hTay s₀ (by rw [abs_of_pos hs₀p]; exact hs₀ρ)
  rw [abs_of_pos hs₀p] at hR
  set R := V s₀ - V0 - A2 / 2 * s₀ ^ 2
  have e : (V s₀ - V0) * u = (A2 * u / 2) * ((s₀ ^ 2 : ℝ) : ℂ) + R * u := by
    simp only [R]; push_cast; ring
  rw [e, Complex.add_re, Complex.re_mul_ofReal] at hL
  have hRe1 : -(K3 * s₀ ^ 3) ≤ (R * u).re := by
    have := Complex.abs_re_le_norm (R * u)
    rw [norm_mul, hu, mul_one] at this
    have := neg_abs_le (R * u).re; linarith
  have hre : (A2 * u / 2).re = (A2 * u).re / 2 := by simp [Complex.div_ofNat_re]
  rw [hre] at hL
  have hK : K3 * s₀ ≤ c / 2 := by
    rw [le_div_iff₀ (by positivity)] at hs₀c; nlinarith
  have h3 : (A2 * u).re / 2 * s₀ ^ 2 ≤ (-(c / 2)) * s₀ ^ 2 := by
    have : K3 * s₀ ^ 3 = (K3 * s₀) * s₀ ^ 2 := by ring
    nlinarith [sq_nonneg s₀]
  have h4 := le_of_mul_le_mul_right h3 (by positivity)
  have : (-A2 * u).re = -(A2 * u).re := by simp [neg_mul]
  rw [this]; linarith

/-! ### Bounds for the polynomial parts -/

lemma lao_amp_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {B : ℕ → ℕ → ℂ}
    (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C) {t : ℂ} (ht1 : ‖t‖ ≤ 1) (s : ℝ) :
    ‖lao_amp N B t s‖ ≤ C * N * (2 * N) * (1 + |s|) ^ (2 * N) := by
  rw [lao_amp]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ m ∈ Finset.range N, ‖∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l * t ^ m‖ ≤
      (2 * N) * (C * (1 + |s|) ^ (2 * N)) := by
    intro m hm
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ l ∈ Finset.range (2 * N), ‖B m l * (s : ℂ) ^ l * t ^ m‖ ≤
        C * (1 + |s|) ^ (2 * N) := by
      intro l hl
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |s| ^ l ≤ (1 + |s|) ^ (2 * N) :=
        (pow_le_pow_left₀ (abs_nonneg s) (by linarith) l).trans
          (pow_le_pow_right₀ (by linarith [abs_nonneg s])
            (Finset.mem_range.1 hl).le)
      have h3 : ‖t‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) ht1
      have hb := hB m (Finset.mem_range.1 hm) l (Finset.mem_range.1 hl)
      calc ‖B m l‖ * |s| ^ l * ‖t‖ ^ m ≤ C * (1 + |s|) ^ (2 * N) * 1 := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum h2).trans ?_
    simp
  refine (Finset.sum_le_sum h).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; rfl

lemma lao_amp_le_loc {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {B : ℕ → ℕ → ℂ}
    (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C) {t : ℂ} (ht1 : ‖t‖ ≤ 1) {s : ℝ} (hs : |s| ≤ 1) :
    ‖lao_amp N B t s‖ ≤ C * N * (2 * N) := by
  rw [lao_amp]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ m ∈ Finset.range N, ‖∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l * t ^ m‖ ≤
      (2 * N) * C := by
    intro m hm
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ l ∈ Finset.range (2 * N), ‖B m l * (s : ℂ) ^ l * t ^ m‖ ≤ C := by
      intro l hl
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |s| ^ l ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
      have h3 : ‖t‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) ht1
      have hb := hB m (Finset.mem_range.1 hm) l (Finset.mem_range.1 hl)
      calc ‖B m l‖ * |s| ^ l * ‖t‖ ^ m ≤ C * 1 * 1 := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum h2).trans ?_
    simp
  refine (Finset.sum_le_sum h).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; rfl

lemma lao_cub_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {A : ℕ → ℂ}
    (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C) (s : ℝ) :
    ‖lao_cub N A s‖ ≤ C * (2 * N - 1 : ℕ) * (1 + |s|) ^ (2 * N + 1) := by
  rw [lao_cub]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ Finset.range (2 * N - 1), ‖A (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
      C * (1 + |s|) ^ (2 * N + 1) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |s| ^ (j + 3) ≤ (1 + |s|) ^ (2 * N + 1) :=
      (pow_le_pow_left₀ (abs_nonneg s) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg s]) (by omega))
    gcongr; exact hA j hj'
  refine (Finset.sum_le_sum h).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; rfl

lemma lao_cub_le_loc {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {A : ℕ → ℂ}
    (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C) {s : ℝ} (hs : |s| ≤ 1) :
    ‖lao_cub N A s‖ ≤ C * (2 * N - 1 : ℕ) * |s| ^ 3 := by
  rw [lao_cub]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ Finset.range (2 * N - 1), ‖A (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤ C * |s| ^ 3 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |s| ^ (j + 3) ≤ |s| ^ 3 := pow_le_pow_of_le_one (abs_nonneg s) hs (by omega)
    gcongr; exact hA j hj'
  refine (Finset.sum_le_sum h).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; rfl

lemma lao_expsum_le (n : ℕ) (z : ℂ) :
    ‖∑ p ∈ Finset.range n, z ^ p / (p.factorial : ℂ)‖ ≤ n * (1 + ‖z‖) ^ n := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ p ∈ Finset.range n, ‖z ^ p / (p.factorial : ℂ)‖ ≤ (1 + ‖z‖) ^ n := by
    intro p hp
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hf : (1 : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
    calc ‖z‖ ^ p / p.factorial ≤ ‖z‖ ^ p := div_le_self (by positivity) hf
      _ ≤ (1 + ‖z‖) ^ p := pow_le_pow_left₀ (norm_nonneg _) (by linarith) p
      _ ≤ (1 + ‖z‖) ^ n := pow_le_pow_right₀ (by linarith [norm_nonneg z])
          (Finset.mem_range.1 hp).le
  refine (Finset.sum_le_sum h).trans ?_
  simp

/-- The global bound `|Q(s, t)| ≤ K_Q(1 + |s|)^L/T^{2N}`. -/
lemma lao_Q_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C) {A : ℕ → ℂ} {B : ℕ → ℕ → ℂ}
    (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C) (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C)
    {t : ℂ} (ht : t ≠ 0) (ht1 : ‖t‖ ≤ 1) (s : ℝ) :
    ‖lao_Q N A B t s‖ ≤ C * N * (2 * N) * (2 * N * (1 + C * (2 * N - 1 : ℕ)) ^ (2 * N)) *
      (1 + |s|) ^ (2 * N + (2 * N + 1) * (2 * N)) / ‖t‖ ^ (2 * N) := by
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht
  set Φ : ℝ := C * (2 * N - 1 : ℕ) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  set X : ℝ := (1 + |s|) ^ (2 * N + 1) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith [abs_nonneg s])
  have hz : ‖lao_cub N A s / t‖ ≤ Φ * X / ‖t‖ := by
    rw [norm_div]; gcongr; exact lao_cub_le hC hA s
  have hz1 : 1 + ‖lao_cub N A s / t‖ ≤ (1 + Φ) * X / ‖t‖ := by
    have : 1 ≤ X / ‖t‖ := by rw [le_div_iff₀ hT]; nlinarith
    have e : (1 + Φ) * X / ‖t‖ = X / ‖t‖ + Φ * X / ‖t‖ := by ring
    rw [e]; linarith
  have hS := lao_expsum_le (2 * N) (lao_cub N A s / t)
  have hS2 : ‖∑ p ∈ Finset.range (2 * N), (lao_cub N A s / t) ^ p / (p.factorial : ℂ)‖ ≤
      2 * N * ((1 + Φ) ^ (2 * N) * X ^ (2 * N) / ‖t‖ ^ (2 * N)) := by
    refine hS.trans ?_
    push_cast
    rw [← mul_pow, ← div_pow]
    gcongr
  rw [lao_Q, norm_mul]
  have hP := lao_amp_le hC hB ht1 s
  have hXe : X ^ (2 * N) = (1 + |s|) ^ ((2 * N + 1) * (2 * N)) := by rw [hX, ← pow_mul]
  calc ‖lao_amp N B t s‖ * _ ≤ C * N * (2 * N) * (1 + |s|) ^ (2 * N) *
        (2 * N * ((1 + Φ) ^ (2 * N) * X ^ (2 * N) / ‖t‖ ^ (2 * N))) := by gcongr
    _ = _ := by rw [hXe, pow_add]; ring

/-! ### The local comparison -/

lemma lao_norm_gauss {A2 t : ℂ} {c T : ℝ} (hT : 0 < T) (htT : ‖t‖ = T)
    (hRe : c ≤ (-A2 * (((T : ℝ) : ℂ) / t)).re) (s : ℝ) :
    ‖cexp (A2 / (2 * t) * (s : ℂ) ^ 2)‖ ≤ Real.exp (-(c * s ^ 2) / (2 * T)) := by
  have ht : t ≠ 0 := by rw [← norm_pos_iff, htT]; exact hT
  have hT0 : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have e : A2 / (2 * t) * (s : ℂ) ^ 2 =
      -(-A2 * (((T : ℝ) : ℂ) / t)) * ((s ^ 2 / (2 * T) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e, Complex.re_mul_ofReal, Complex.neg_re]
  have h0 : 0 ≤ s ^ 2 / (2 * T) := by positivity
  have : -(c * s ^ 2) / (2 * T) = -c * (s ^ 2 / (2 * T)) := by ring
  rw [this]; nlinarith

/-- The real-variable part of the local bound. -/
lemma lao_loc_real {N : ℕ} (hN : 1 ≤ N) {c C Pb Φ T σ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hPb : 0 ≤ Pb) (hΦ : 0 ≤ Φ) (hT : 0 < T) (hσ : 0 ≤ σ) :
    C * (T + σ) ^ N * Real.exp (-c * σ / T) +
      Pb * (C * σ ^ (N + 1) / T) * Real.exp (-c * σ / (4 * T)) +
      Pb * (Φ ^ (2 * N) * σ ^ (3 * N) / T ^ (2 * N)) * Real.exp (-c * σ / (4 * T)) ≤
    T ^ N * ((C + Pb * C + Pb * Φ ^ (2 * N)) *
      ((3 * N).factorial * (8 / c) ^ (3 * N) * Real.exp (c / 8))) *
      Real.exp (-(c / (8 * T)) * σ) := by
  set y : ℝ := σ / T with hy
  have hy0 : 0 ≤ y := by positivity
  have hσy : σ = y * T := by rw [hy]; field_simp
  have e1 : (T + σ) ^ N = T ^ N * (1 + y) ^ N := by rw [hσy, ← mul_pow]; ring
  have e2 : C * σ ^ (N + 1) / T = C * (T ^ N * y ^ (N + 1)) := by
    rw [hσy, mul_pow, pow_succ T]; field_simp
  have e3 : Φ ^ (2 * N) * σ ^ (3 * N) / T ^ (2 * N) = Φ ^ (2 * N) * (T ^ N * y ^ (3 * N)) := by
    rw [hσy, mul_pow, show 3 * N = N + 2 * N by ring, pow_add T]; field_simp
  have x1 : Real.exp (-c * σ / T) ≤ Real.exp (-(c / 4) * y) := by
    apply Real.exp_le_exp.2; rw [hσy]; field_simp; nlinarith
  have x2 : Real.exp (-c * σ / (4 * T)) = Real.exp (-(c / 4) * y) := by
    congr 1; rw [hσy]; field_simp
  have p1 : (1 + y) ^ N ≤ (1 + y) ^ (3 * N) := pow_le_pow_right₀ (by linarith) (by omega)
  have p2 : y ^ (N + 1) ≤ (1 + y) ^ (3 * N) :=
    (pow_le_pow_left₀ hy0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have p3 : y ^ (3 * N) ≤ (1 + y) ^ (3 * N) := pow_le_pow_left₀ hy0 (by linarith) _
  have key : (1 + y) ^ (3 * N) * Real.exp (-(c / 4) * y) ≤
      (3 * N).factorial * (8 / c) ^ (3 * N) * Real.exp (c / 8) * Real.exp (-(c / 8) * y) := by
    have h := lao_pow_le_exp (c := c / 8) (by positivity) (by linarith : 0 ≤ 1 + y) (3 * N)
    rw [show 1 / (c / 8) = 8 / c by field_simp] at h
    calc (1 + y) ^ (3 * N) * Real.exp (-(c / 4) * y)
        ≤ (3 * N).factorial * (8 / c) ^ (3 * N) * Real.exp (c / 8 * (1 + y)) *
            Real.exp (-(c / 4) * y) := by gcongr
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc _ (Real.exp (c / 8)), ← Real.exp_add]; ring_nf
  have x3 : Real.exp (-(c / (8 * T)) * σ) = Real.exp (-(c / 8) * y) := by
    congr 1; rw [hσy]; field_simp
  rw [e1, e2, e3, x2, x3]
  set E := Real.exp (-(c / 4) * y)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hTN : 0 ≤ T ^ N := by positivity
  have hD : 0 ≤ C + Pb * C + Pb * Φ ^ (2 * N) := by positivity
  have hb1 : C * (T ^ N * (1 + y) ^ N) * Real.exp (-c * σ / T) ≤
      C * (T ^ N * (1 + y) ^ (3 * N)) * E := by gcongr
  have hb2 : Pb * (C * (T ^ N * y ^ (N + 1))) * E ≤ Pb * (C * (T ^ N * (1 + y) ^ (3 * N))) * E := by
    gcongr
  have hb3 : Pb * (Φ ^ (2 * N) * (T ^ N * y ^ (3 * N))) * E ≤
      Pb * (Φ ^ (2 * N) * (T ^ N * (1 + y) ^ (3 * N))) * E := by gcongr
  have hk : T ^ N * (C + Pb * C + Pb * Φ ^ (2 * N)) * ((1 + y) ^ (3 * N) * E) ≤
      T ^ N * (C + Pb * C + Pb * Φ ^ (2 * N)) *
        ((3 * N).factorial * (8 / c) ^ (3 * N) * Real.exp (c / 8) *
          Real.exp (-(c / 8) * y)) := by gcongr
  calc _ ≤ C * (T ^ N * (1 + y) ^ (3 * N)) * E + Pb * (C * (T ^ N * (1 + y) ^ (3 * N))) * E +
        Pb * (Φ ^ (2 * N) * (T ^ N * (1 + y) ^ (3 * N))) * E := add_le_add (add_le_add hb1 hb2) hb3
    _ = T ^ N * (C + Pb * C + Pb * Φ ^ (2 * N)) * ((1 + y) ^ (3 * N) * E) := by ring
    _ ≤ _ := hk
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- many norm estimates in one proof
/-- **The local comparison** at one point `s` with `|s| ≤ δ ≤ 1`. -/
lemma lao_local {N : ℕ} (hN : 1 ≤ N) {c C δ T : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hT : 0 < T)
    (hT1 : T ≤ 1) {t V0 A2 Vs fs : ℂ} {A : ℕ → ℂ} {B : ℕ → ℕ → ℂ} {s : ℝ} (htT : ‖t‖ = T)
    (hs1 : |s| ≤ 1) (hsδ : |s| ≤ δ) (hδ : (C * (2 * N - 1 : ℕ) + C) * δ ≤ c / 8)
    (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C) (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C)
    (hRe : c ≤ (-A2 * (((T : ℝ) : ℂ) / t)).re)
    (hTay : ‖Vs - V0 - A2 / 2 * (s : ℂ) ^ 2 - lao_cub N A s‖ ≤ C * |s| ^ (2 * N + 2))
    (hEV : ‖cexp (Vs / t)‖ ≤ ‖cexp (V0 / t)‖ * Real.exp (-c * s ^ 2 / T))
    (hamp : ‖fs - cexp (Vs / t) * lao_amp N B t s‖ ≤ C * (T + s ^ 2) ^ N * ‖cexp (Vs / t)‖) :
    ‖fs - cexp (V0 / t) * (cexp (A2 / (2 * t) * (s : ℂ) ^ 2) * lao_Q N A B t s)‖ ≤
      ‖cexp (V0 / t)‖ * (T ^ N * ((C + C * N * (2 * N) * C + C * N * (2 * N) *
        (C * (2 * N - 1 : ℕ)) ^ (2 * N)) * ((3 * N).factorial * (8 / c) ^ (3 * N) *
          Real.exp (c / 8))) * Real.exp (-(c / (8 * T)) * s ^ 2)) := by
  have ht : t ≠ 0 := by rw [← norm_pos_iff, htT]; exact hT
  have htc : (t : ℂ) ≠ 0 := ht
  set Φ : ℝ := C * (2 * N - 1 : ℕ) with hΦ
  set Pb : ℝ := C * N * (2 * N) with hPb
  have hΦ0 : 0 ≤ Φ := by positivity
  have hPb0 : 0 ≤ Pb := by positivity
  set E0 := cexp (V0 / t)
  set Gs := cexp (A2 / (2 * t) * (s : ℂ) ^ 2)
  set G := Vs - V0 - A2 / 2 * (s : ℂ) ^ 2
  set z := lao_cub N A s / t
  set w := G / t - z
  set P := lao_amp N B t s
  set S := ∑ p ∈ Finset.range (2 * N), z ^ p / (p.factorial : ℂ)
  have hQ : lao_Q N A B t s = P * S := rfl
  have hdec : cexp (Vs / t) = E0 * Gs * cexp (G / t) := by
    simp only [E0, Gs, G, ← Complex.exp_add]; congr 1; field_simp; ring
  have hGz : cexp (G / t) = cexp z * cexp w := by
    rw [← Complex.exp_add]; congr 1; simp only [w]; ring
  have hsplit : fs - E0 * (Gs * (P * S)) = (fs - cexp (Vs / t) * P) +
      E0 * Gs * P * (cexp z * (cexp w - 1)) + E0 * Gs * P * (cexp z - S) := by
    rw [hdec, hGz]; ring
  rw [hQ, hsplit]
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hσ : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  -- the small quantities
  have hδ0 : 0 ≤ δ := hs0.trans hsδ
  have hΦδ : Φ * δ ≤ c / 8 := by nlinarith [mul_nonneg hC hδ0]
  have hCδ : C * δ ≤ c / 8 := by nlinarith [mul_nonneg hΦ0 hδ0]
  have hz : ‖z‖ ≤ Φ * |s| ^ 3 / T := by
    simp only [z]; rw [norm_div, htT]; gcongr; exact lao_cub_le_loc hC hA hs1
  have hz8 : ‖z‖ ≤ c * s ^ 2 / (8 * T) := by
    refine hz.trans ?_
    rw [div_le_div_iff₀ hT (by positivity)]
    have h3 : |s| ^ 3 = |s| * s ^ 2 := by rw [hσ]; ring
    have : Φ * |s| ^ 3 ≤ c / 8 * s ^ 2 := by
      rw [h3]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsδ (sq_nonneg s)) hΦ0
      have := mul_le_mul_of_nonneg_right hΦδ (sq_nonneg s)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hT.le]
  have hw : ‖w‖ ≤ C * (s ^ 2) ^ (N + 1) / T := by
    have e : w = (G - lao_cub N A s) / t := by simp only [w, z]; ring
    rw [e, norm_div, htT, hσ, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring]
    gcongr
  have hw8 : ‖w‖ ≤ c * s ^ 2 / (8 * T) := by
    refine hw.trans ?_
    rw [div_le_div_iff₀ hT (by positivity)]
    have h0 : (s ^ 2) ^ N ≤ δ := by
      rw [hσ, ← pow_mul]
      calc |s| ^ (2 * N) ≤ |s| ^ 1 := pow_le_pow_of_le_one hs0 hs1 (by omega)
        _ ≤ δ := by rw [pow_one]; exact hsδ
    have h1 : (s ^ 2) ^ (N + 1) ≤ δ * s ^ 2 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h0 (sq_nonneg s)
    have : C * (s ^ 2) ^ (N + 1) ≤ c / 8 * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hC
      have := mul_le_mul_of_nonneg_right hCδ (sq_nonneg s)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hT.le]
  have hGs := lao_norm_gauss hT htT hRe s
  have hP : ‖P‖ ≤ Pb := lao_amp_le_loc hC hB (htT ▸ hT1) hs1
  have hez : ‖cexp z‖ ≤ Real.exp (c * s ^ 2 / (8 * T)) :=
    (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.2 hz8)
  have hew : ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp (c * s ^ 2 / (8 * T)) := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one] at h
    refine h.trans ?_
    gcongr
  have hzS : ‖cexp z - S‖ ≤ ‖z‖ ^ (2 * N) * Real.exp (c * s ^ 2 / (8 * T)) := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp z (2 * N)).trans ?_
    gcongr
  -- term (i)
  have b1 : ‖fs - cexp (Vs / t) * P‖ ≤ ‖E0‖ * (C * (T + s ^ 2) ^ N * Real.exp (-c * s ^ 2 / T)) :=
    hamp.trans (by
      calc C * (T + s ^ 2) ^ N * ‖cexp (Vs / t)‖ ≤
            C * (T + s ^ 2) ^ N * (‖E0‖ * Real.exp (-c * s ^ 2 / T)) := by gcongr
        _ = _ := by ring)
  -- the exponential bookkeeping
  have hexp1 : Real.exp (-(c * s ^ 2) / (2 * T)) * Real.exp (c * s ^ 2 / (8 * T)) *
      Real.exp (c * s ^ 2 / (8 * T)) = Real.exp (-c * s ^ 2 / (4 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have hexp2 : Real.exp (-(c * s ^ 2) / (2 * T)) * Real.exp (c * s ^ 2 / (8 * T)) ≤
      Real.exp (-c * s ^ 2 / (4 * T)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    rw [show -(c * s ^ 2) / (2 * T) + c * s ^ 2 / (8 * T) = -(3 * c * s ^ 2) / (8 * T) by
      field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s, mul_pos hc hT]
  -- term (ii)
  have b2 : ‖E0 * Gs * P * (cexp z * (cexp w - 1))‖ ≤
      ‖E0‖ * (Pb * (C * (s ^ 2) ^ (N + 1) / T) * Real.exp (-c * s ^ 2 / (4 * T))) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖E0‖ * ‖Gs‖ * ‖P‖ * (‖cexp z‖ * ‖cexp w - 1‖)
        ≤ ‖E0‖ * Real.exp (-(c * s ^ 2) / (2 * T)) * Pb * (Real.exp (c * s ^ 2 / (8 * T)) *
            (C * (s ^ 2) ^ (N + 1) / T * Real.exp (c * s ^ 2 / (8 * T)))) := by
          gcongr; exact hew.trans (by gcongr)
      _ = ‖E0‖ * (Pb * (C * (s ^ 2) ^ (N + 1) / T) * (Real.exp (-(c * s ^ 2) / (2 * T)) *
            Real.exp (c * s ^ 2 / (8 * T)) * Real.exp (c * s ^ 2 / (8 * T)))) := by ring
      _ = _ := by rw [hexp1]
  -- term (iii)
  have hz2 : ‖z‖ ^ (2 * N) ≤ Φ ^ (2 * N) * (s ^ 2) ^ (3 * N) / T ^ (2 * N) := by
    calc ‖z‖ ^ (2 * N) ≤ (Φ * |s| ^ 3 / T) ^ (2 * N) := by gcongr
      _ = _ := by
        rw [div_pow, mul_pow, hσ, ← pow_mul, ← pow_mul, show 3 * (2 * N) = 2 * (3 * N) by ring]
  have b3 : ‖E0 * Gs * P * (cexp z - S)‖ ≤
      ‖E0‖ * (Pb * (Φ ^ (2 * N) * (s ^ 2) ^ (3 * N) / T ^ (2 * N)) *
        Real.exp (-c * s ^ 2 / (4 * T))) := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖E0‖ * ‖Gs‖ * ‖P‖ * ‖cexp z - S‖
        ≤ ‖E0‖ * Real.exp (-(c * s ^ 2) / (2 * T)) * Pb *
            (Φ ^ (2 * N) * (s ^ 2) ^ (3 * N) / T ^ (2 * N) * Real.exp (c * s ^ 2 / (8 * T))) := by
          gcongr; exact hzS.trans (by gcongr)
      _ = ‖E0‖ * (Pb * (Φ ^ (2 * N) * (s ^ 2) ^ (3 * N) / T ^ (2 * N)) *
            (Real.exp (-(c * s ^ 2) / (2 * T)) * Real.exp (c * s ^ 2 / (8 * T)))) := by ring
      _ ≤ _ := by gcongr
  have hreal := lao_loc_real hN hc hC hPb0 hΦ0 hT (sq_nonneg s)
  calc ‖(fs - cexp (Vs / t) * P) + E0 * Gs * P * (cexp z * (cexp w - 1)) +
        E0 * Gs * P * (cexp z - S)‖
      ≤ ‖fs - cexp (Vs / t) * P‖ + ‖E0 * Gs * P * (cexp z * (cexp w - 1))‖ +
        ‖E0 * Gs * P * (cexp z - S)‖ := norm_add₃_le
    _ ≤ ‖E0‖ * (C * (T + s ^ 2) ^ N * Real.exp (-c * s ^ 2 / T)) +
        ‖E0‖ * (Pb * (C * (s ^ 2) ^ (N + 1) / T) * Real.exp (-c * s ^ 2 / (4 * T))) +
        ‖E0‖ * (Pb * (Φ ^ (2 * N) * (s ^ 2) ^ (3 * N) / T ^ (2 * N)) *
          Real.exp (-c * s ^ 2 / (4 * T))) := by gcongr
    _ = ‖E0‖ * (C * (T + s ^ 2) ^ N * Real.exp (-c * s ^ 2 / T) +
        Pb * (C * (s ^ 2) ^ (N + 1) / T) * Real.exp (-c * s ^ 2 / (4 * T)) +
        Pb * (Φ ^ (2 * N) * (s ^ 2) ^ (3 * N) / T ^ (2 * N)) *
          Real.exp (-c * s ^ 2 / (4 * T))) := by ring
    _ ≤ _ := by gcongr

/-! ### The comparison away from the saddle -/

/-- The constant of `lao_far`. -/
def lao_Kfar (N : ℕ) (c C δ : ℝ) : ℝ :=
  C * (N.factorial * (2 / (c * δ / 2 * δ)) ^ N) +
    C * N * (2 * N) * (2 * N * (1 + C * (2 * N - 1 : ℕ)) ^ (2 * N)) *
      ((3 * N).factorial * (2 / (c * δ / 2 * δ)) ^ (3 * N)) *
      ((2 * N + (2 * N + 1) * (2 * N)).factorial * (1 / (c * δ / 8)) ^
        (2 * N + (2 * N + 1) * (2 * N)) * Real.exp (c * δ / 8))

set_option maxHeartbeats 1000000 in
-- many norm estimates in one proof
/-- **The comparison away from the saddle**, at one point `s` with `|s| > δ`. -/
lemma lao_far {N : ℕ} {c C δ T : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1) (hTc : C * T ≤ c * δ / 4) {t V0 A2 Vs fs : ℂ} {A : ℕ → ℂ}
    {B : ℕ → ℕ → ℂ} {s : ℝ} (htT : ‖t‖ = T) (hs : δ < |s|)
    (hA : ∀ j < 2 * N - 1, ‖A (j + 3)‖ ≤ C) (hB : ∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C)
    (hRe : c ≤ (-A2 * (((T : ℝ) : ℂ) / t)).re)
    (hfb : ‖fs‖ ≤ C * Real.exp (C * |s|) * ‖cexp (Vs / t)‖)
    (hEn : ‖cexp (Vs / t)‖ ≤ ‖cexp (V0 / t)‖ * Real.exp (-(c * min (s ^ 2) |s|) / T)) :
    ‖fs - cexp (V0 / t) * (cexp (A2 / (2 * t) * (s : ℂ) ^ 2) * lao_Q N A B t s)‖ ≤
      ‖cexp (V0 / t)‖ * (T ^ N * lao_Kfar N c C δ * Real.exp (-(c * δ / 8 / T * |s|))) := by
  have ht : t ≠ 0 := by rw [← norm_pos_iff, htT]; exact hT
  set E0 := cexp (V0 / t)
  have hE0 : 0 ≤ ‖E0‖ := norm_nonneg _
  set a : ℝ := c * δ / 2 with ha
  have hap : 0 < a := by positivity
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hTN : 0 < T ^ N := by positivity
  set W := Real.exp (-(c * δ / 8 / T * |s|))
  -- `f`
  have hf : ‖fs‖ ≤ ‖E0‖ * (T ^ N * (C * (N.factorial * (2 / (a * δ)) ^ N)) * W) := by
    have hmin := lm_min_ge_mul hδ hδ1 hs.le
    have h1 : Real.exp (C * |s|) * Real.exp (-(c * min (s ^ 2) |s|) / T) ≤
        Real.exp (-(a * |s|) / T) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      rw [ha, show C * |s| + -(c * min (s ^ 2) |s|) / T =
        (C * T * |s| - c * min (s ^ 2) |s|) / T by field_simp; ring]
      rw [div_le_div_iff_of_pos_right hT]
      have := mul_le_mul_of_nonneg_right hTc hs0
      nlinarith [mul_le_mul_of_nonneg_left hmin hc.le]
    have h2 := lao_far_split hap hδ hT hs.le N
    have h3 : Real.exp (-(a / 2 * |s|) / T) ≤ W := by
      apply Real.exp_le_exp.2
      rw [ha, neg_div, show c * δ / 8 / T * |s| = c * δ / 8 * |s| / T by ring,
        neg_le_neg_iff, div_le_div_iff_of_pos_right hT]
      nlinarith [mul_pos hc hδ]
    calc ‖fs‖ ≤ C * Real.exp (C * |s|) * (‖E0‖ * Real.exp (-(c * min (s ^ 2) |s|) / T)) :=
          hfb.trans (by gcongr)
      _ = C * ‖E0‖ * (Real.exp (C * |s|) * Real.exp (-(c * min (s ^ 2) |s|) / T)) := by ring
      _ ≤ C * ‖E0‖ * (N.factorial * (2 / (a * δ)) ^ N * T ^ N * W) := by
          exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans
            (mul_le_mul_of_nonneg_left h3 (by positivity)))) (by positivity)
      _ = _ := by ring
  -- the comparison function
  set L := 2 * N + (2 * N + 1) * (2 * N)
  set KQ := C * N * (2 * N) * (2 * N * (1 + C * (2 * N - 1 : ℕ)) ^ (2 * N))
  have hKQ : 0 ≤ KQ := by positivity
  have hQ := lao_Q_le hC hA hB ht (htT ▸ hT1) s
  rw [htT] at hQ
  have hGs := lao_norm_gauss hT htT hRe s
  have hg1 : Real.exp (-(c * s ^ 2) / (2 * T)) ≤ Real.exp (-(a * |s|) / T) := by
    apply Real.exp_le_exp.2
    rw [ha, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hT (by positivity)]
    have : δ * |s| ≤ s ^ 2 := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hs.le hs0
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hc hT).le]
  have hg2 := lao_far_split hap hδ hT hs.le (3 * N)
  have hpoly : (1 + |s|) ^ L * Real.exp (-(a / 2 * |s|) / T) ≤
      L.factorial * (1 / (c * δ / 8)) ^ L * Real.exp (c * δ / 8) * W := by
    have h := lao_pow_le_exp (c := c * δ / 8) (by positivity) (by linarith : 0 ≤ 1 + |s|) L
    calc (1 + |s|) ^ L * Real.exp (-(a / 2 * |s|) / T)
        ≤ L.factorial * (1 / (c * δ / 8)) ^ L * Real.exp (c * δ / 8 * (1 + |s|)) *
            Real.exp (-(a / 2 * |s|) / T) := by gcongr
      _ = L.factorial * (1 / (c * δ / 8)) ^ L *
            Real.exp (c * δ / 8 + (c * δ / 8 * |s| + -(a / 2 * |s|) / T)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ L.factorial * (1 / (c * δ / 8)) ^ L * Real.exp (c * δ / 8 + -(c * δ / 8 / T * |s|)) := by
          gcongr
          rw [ha, show c * δ / 2 / 2 * |s| = c * δ / 8 * |s| + c * δ / 8 * |s| by ring,
            show -(c * δ / 8 * |s| + c * δ / 8 * |s|) / T =
              -(c * δ / 8 / T * |s|) - c * δ / 8 * |s| / T by field_simp; ring]
          have : c * δ / 8 * |s| ≤ c * δ / 8 * |s| / T := by
            rw [le_div_iff₀ hT]
            exact mul_le_of_le_one_right (by positivity) hT1
          linarith
      _ = _ := by rw [Real.exp_add]; ring
  have hF : ‖E0 * (cexp (A2 / (2 * t) * (s : ℂ) ^ 2) * lao_Q N A B t s)‖ ≤
      ‖E0‖ * (T ^ N * (KQ * ((3 * N).factorial * (2 / (a * δ)) ^ (3 * N)) *
        (L.factorial * (1 / (c * δ / 8)) ^ L * Real.exp (c * δ / 8))) * W) := by
    rw [norm_mul, norm_mul]
    gcongr ‖E0‖ * ?_
    have hTe : T ^ (3 * N) / T ^ (2 * N) = T ^ N := by
      rw [show 3 * N = N + 2 * N by ring, pow_add]; field_simp
    calc ‖cexp (A2 / (2 * t) * (s : ℂ) ^ 2)‖ * ‖lao_Q N A B t s‖
        ≤ Real.exp (-(a * |s|) / T) * (KQ * (1 + |s|) ^ L / T ^ (2 * N)) :=
          mul_le_mul (hGs.trans hg1) hQ (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ ((3 * N).factorial * (2 / (a * δ)) ^ (3 * N) * T ^ (3 * N) *
            Real.exp (-(a / 2 * |s|) / T)) * (KQ * (1 + |s|) ^ L / T ^ (2 * N)) := by
          gcongr
      _ = KQ * ((3 * N).factorial * (2 / (a * δ)) ^ (3 * N)) * (T ^ (3 * N) / T ^ (2 * N)) *
            ((1 + |s|) ^ L * Real.exp (-(a / 2 * |s|) / T)) := by ring
      _ ≤ KQ * ((3 * N).factorial * (2 / (a * δ)) ^ (3 * N)) * (T ^ (3 * N) / T ^ (2 * N)) *
            (L.factorial * (1 / (c * δ / 8)) ^ L * Real.exp (c * δ / 8) * W) := by gcongr
      _ = _ := by rw [hTe]; ring
  calc _ ≤ ‖fs‖ + ‖E0 * (cexp (A2 / (2 * t) * (s : ℂ) ^ 2) * lao_Q N A B t s)‖ :=
        norm_sub_le _ _
    _ ≤ _ := add_le_add hf hF
    _ = _ := by rw [lao_Kfar]; ring

/-! ### The theorem -/

set_option maxHeartbeats 2000000 in
-- one long assembly of the estimates
/-- **Laplace's method with complex `t` to all orders.** Under (Taylor), (L1) and (L2) (see the
module docstring), with `M = (2πt/(−A₂))^{1/2}e^{V₀/t}` (principal root) and
`c_k = lao_coeff N A₂ A B k`: `f` is integrable and `|∫ f − M·Σ_{k<N} c_k t^k| ≤ K·|t|^N·|M|`
for `0 < |t| ≤ T₀`; `T₀`, `K` depend only on `N, c, r, C, A`. -/
theorem lao_laplace_all_orders {N : ℕ} (hN : 1 ≤ N) {c r C A : ℝ} (hc : 0 < c)
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ →
      ∀ (V0 A2 : ℂ) (Aj : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (V f : ℝ → ℂ),
      ‖A2‖ ≤ A → (∀ j < 2 * N - 1, ‖Aj (j + 3)‖ ≤ C) → (∀ m < N, ∀ l < 2 * N, ‖B m l‖ ≤ C) →
      AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 -
        ∑ j ∈ Finset.range (2 * N - 1), Aj (j + 3) * (s : ℂ) ^ (j + 3)‖ ≤
          C * |s| ^ (2 * N + 2)) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t) *
        ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l * t ^ m‖ ≤
          C * (‖t‖ + s ^ 2) ^ N * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) *
          ∑ k ∈ Finset.range N, lao_coeff N A2 Aj B k * t ^ k‖ ≤
        K * ‖t‖ ^ N * ‖(2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ := by
  have hpi := Real.pi_pos
  set Φ : ℝ := C * (2 * N - 1 : ℕ) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  set ρ : ℝ := min r 1 with hρ
  have hρp : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r := min_le_left _ _
  set δ : ℝ := min ρ (c / (8 * (Φ + C + 1))) with hδdef
  have hδp : 0 < δ := by positivity
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδ1 : δ ≤ 1 := hδρ.trans hρ1
  have hδr : δ ≤ r := hδρ.trans hρr
  have hδc : (Φ + C) * δ ≤ c / 8 := by
    have h1 : δ ≤ c / (8 * (Φ + C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set T₀ : ℝ := min 1 (c * δ / (4 * (C + 1))) with hT₀
  have hT₀p : 0 < T₀ := by positivity
  set Pb : ℝ := C * N * (2 * N) with hPb
  set K1 : ℝ := (C + Pb * C + Pb * Φ ^ (2 * N)) *
    ((3 * N).factorial * (8 / c) ^ (3 * N) * Real.exp (c / 8)) with hK1
  set K2 : ℝ := lao_Kfar N c C δ with hK2
  set KD : ℝ := K1 * Real.sqrt (8 * π / c) + K2 * (16 / (c * δ)) with hKD
  refine ⟨T₀, hT₀p, KD * Real.sqrt (A / (2 * π)) + lao_Kt N c C,
    fun t ht htT V0 A2 Aj B V f hA2 hAj hB hfm hTay hL1 hfb hfl ↦ ?_⟩
  set T : ℝ := ‖t‖ with hTdef
  have hT : 0 < T := norm_pos_iff.2 ht
  have hT1 : T ≤ 1 := htT.trans (min_le_left _ _)
  have hTc : C * T ≤ c * δ / 4 := by
    have h := htT.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set u : ℂ := ((T : ℝ) : ℂ) / t with hu
  have hu1 : ‖u‖ = 1 := lm_norm_u ht
  -- `Re(−A₂u) ≥ c`
  have hRe : c ≤ (-A2 * u).re := by
    refine lao_re_beta (K3 := Φ + C) hc hρp hρ1 (by positivity) hu1 (fun s hs ↦ ?_) hL1
    have hs1 : |s| ≤ 1 := hs.trans hρ1
    have h1 := hTay s (hs.trans hρr)
    have h2 : ‖lao_cub N Aj s‖ ≤ Φ * |s| ^ 3 := lao_cub_le_loc hC hAj hs1
    have h3 : |s| ^ (2 * N + 2) ≤ |s| ^ 3 :=
      pow_le_pow_of_le_one (abs_nonneg s) hs1 (by omega)
    have e : V s - V0 - A2 / 2 * (s : ℂ) ^ 2 =
        (V s - V0 - A2 / 2 * (s : ℂ) ^ 2 - lao_cub N Aj s) + lao_cub N Aj s := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : C * |s| ^ (2 * N + 2) ≤ C * |s| ^ 3 := mul_le_mul_of_nonneg_left h3 hC
    have h1' : ‖V s - V0 - A2 / 2 * (s : ℂ) ^ 2 - lao_cub N Aj s‖ ≤ C * |s| ^ (2 * N + 2) := h1
    nlinarith
  have hA2c : c ≤ ‖A2‖ := by
    refine hRe.trans ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, norm_neg, hu1, mul_one]
  -- `|e^{V/t}| ≤ |e^{V₀/t}|e^{−c·min(s², |s|)/T}`
  set E0 := cexp (V0 / t) with hE0
  have hEn : ∀ s : ℝ, ‖cexp (V s / t)‖ ≤ ‖E0‖ * Real.exp (-(c * min (s ^ 2) |s|) / T) := by
    intro s
    rw [lm_exp_split ht V0 (V s), norm_mul]
    gcongr
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    rw [show (V s - V0) * u / (T : ℂ) = (V s - V0) * u * ((1 / T : ℝ) : ℂ) by push_cast; ring,
      Complex.re_mul_ofReal, div_eq_mul_one_div (-(c * _))]
    exact mul_le_mul_of_nonneg_right (hL1 s) (by positivity)
  -- the comparison function
  have hb : 0 < (-A2 / (2 * t)).re := by
    have e : -A2 / (2 * t) = (-A2 * u) * ((1 / (2 * T) : ℝ) : ℂ) := by
      have hT0 : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      simp only [hu]; push_cast; field_simp
    rw [e, Complex.re_mul_ofReal]
    exact mul_pos (lt_of_lt_of_le hc hRe) (by positivity)
  obtain ⟨hGi, hGint⟩ := lao_integral_gauss N ht hb Aj B
  set F : ℝ → ℂ := fun s ↦ E0 * (cexp (A2 / (2 * t) * (s : ℂ) ^ 2) * lao_Q N Aj B t s) with hF
  have hFi : Integrable F := hGi.const_mul E0
  -- the pointwise bound
  set κ : ℝ := c * δ / 8 / T with hκ
  have hκp : 0 < κ := by positivity
  have hb1 : 0 < c / (8 * T) := by positivity
  set D : ℝ → ℝ := fun s ↦ ‖E0‖ * (T ^ N * K1 * Real.exp (-(c / (8 * T)) * s ^ 2) +
    T ^ N * K2 * Real.exp (-(κ * |s|))) with hD
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by rw [hK2, lao_Kfar]; positivity
  have hpt : ∀ s : ℝ, ‖f s - F s‖ ≤ D s := by
    intro s
    have hW1 : 0 ≤ T ^ N * K1 * Real.exp (-(c / (8 * T)) * s ^ 2) := by positivity
    have hW2 : 0 ≤ T ^ N * K2 * Real.exp (-(κ * |s|)) := by positivity
    rcases le_or_gt |s| δ with hs | hs
    · have hs1 : |s| ≤ 1 := hs.trans hδ1
      have hmin : min (s ^ 2) |s| = s ^ 2 := by
        apply min_eq_left; rw [← sq_abs]; nlinarith [abs_nonneg s]
      have hEV : ‖cexp (V s / t)‖ ≤ ‖E0‖ * Real.exp (-c * s ^ 2 / T) := by
        refine (hEn s).trans (le_of_eq ?_); rw [hmin]; ring_nf
      have h := lao_local hN hc hC hT hT1 (A := Aj) (B := B) (fs := f s) rfl hs1 hs
        hδc hAj hB hRe (hTay s (hs.trans hδr)) hEV (hfl s (hs.trans hδr))
      refine h.trans ?_
      simp only [hD]
      gcongr
      linarith
    · have h := lao_far (N := N) hc hC hδp hδ1 hT hT1 hTc (A := Aj) (B := B) (V0 := V0)
        (fs := f s) rfl hs hAj hB hRe (hfb s) (hEn s)
      refine h.trans ?_
      simp only [hD, hκ]
      gcongr
      linarith
  -- integrability and the integral of the bound
  have hD1 : Integrable fun s : ℝ ↦ Real.exp (-(c / (8 * T)) * s ^ 2) :=
    integrable_exp_neg_mul_sq hb1
  have hD2 : Integrable fun s : ℝ ↦ Real.exp (-(κ * |s|)) := integrable_exp_neg_mul_abs hκp
  have hDi : Integrable D :=
    ((hD1.const_mul (T ^ N * K1)).add (hD2.const_mul (T ^ N * K2))).const_mul _
  have hDint : ∫ s, D s = ‖E0‖ * (T ^ N * K1 * Real.sqrt (π / (c / (8 * T))) +
      T ^ N * K2 * (2 / κ)) := by
    simp only [hD]
    rw [integral_const_mul, integral_add (hD1.const_mul _) (hD2.const_mul _), integral_const_mul,
      integral_const_mul, integral_gaussian, integral_exp_neg_mul_abs hκp]
  have hgm : AEStronglyMeasurable fun s ↦ f s - F s := hfm.sub hFi.aestronglyMeasurable
  have hgi : Integrable fun s ↦ f s - F s :=
    Integrable.mono' hDi hgm (Eventually.of_forall hpt)
  have hfi : Integrable f := (hgi.add hFi).congr (Eventually.of_forall fun s ↦ by simp)
  refine ⟨hfi, ?_⟩
  -- the error of the comparison
  have hgint : ‖∫ s, (f s - F s)‖ ≤ ‖E0‖ * (T ^ N * Real.sqrt T * KD) := by
    refine (norm_integral_le_of_norm_le hDi (Eventually.of_forall hpt)).trans ?_
    rw [hDint]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e1 : Real.sqrt (π / (c / (8 * T))) = Real.sqrt (8 * π / c) * Real.sqrt T := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have e2 : 2 / κ = 16 / (c * δ) * T := by rw [hκ]; field_simp; ring
    have hTs : T ≤ Real.sqrt T := by
      have h1 := Real.mul_self_sqrt hT.le
      have h2 : Real.sqrt T ≤ 1 := Real.sqrt_le_one.2 hT1
      nlinarith [Real.sqrt_nonneg T]
    rw [e1, e2, hKD]
    have : T ^ N * K2 * (16 / (c * δ) * T) ≤ T ^ N * K2 * (16 / (c * δ) * Real.sqrt T) := by
      gcongr
    nlinarith
  -- assemble
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) with hM0
  set Sall := ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ∑ p ∈ Finset.range (2 * N),
    ∑ f : Fin p → Fin (2 * N - 1),
      if Even (l + lao_jsum f) then lao_term A2 Aj B m l p f * t ^ lao_kidx m l p f else 0
    with hSall
  have hFint : ∫ s, F s = E0 * (M0 * Sall) := by
    simp only [hF]; rw [integral_const_mul, hGint]
  have hfeq : ∫ s, f s = (∫ s, (f s - F s)) + E0 * (M0 * Sall) := by
    rw [← hFint, ← integral_add hgi hFi]; congr 1; funext s; ring
  have htr := lao_trunc (N := N) hc hC hA2c hT1 (A := Aj) (B := B) hAj hB
  rw [hfeq]
  have e : (∫ s, (f s - F s)) + E0 * (M0 * Sall) -
      M0 * E0 * ∑ k ∈ Finset.range N, lao_coeff N A2 Aj B k * t ^ k =
      (∫ s, (f s - F s)) + M0 * E0 * (Sall - ∑ k ∈ Finset.range N,
        lao_coeff N A2 Aj B k * t ^ k) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  -- `|e^{V₀/t}|√T ≤ √(A/2π)·|M|`
  have hA2n : 0 < ‖A2‖ := lt_of_lt_of_le hc hA2c
  have hMn : ‖M0 * E0‖ = Real.sqrt (2 * π * T / ‖A2‖) * ‖E0‖ := by
    rw [norm_mul, hM0, lm_norm_sqrt, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_two, Real.norm_of_nonneg hpi.le]
  have hsq : Real.sqrt T ≤ Real.sqrt (A / (2 * π)) * Real.sqrt (2 * π * T / ‖A2‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [show A / (2 * π) * (2 * π * T / ‖A2‖) = T * (A / ‖A2‖) by field_simp]
    have : 1 ≤ A / ‖A2‖ := by rw [le_div_iff₀ hA2n]; linarith
    nlinarith
  have hKD0 : 0 ≤ KD := by rw [hKD]; positivity
  have h1 : ‖E0‖ * (T ^ N * Real.sqrt T * KD) ≤
      KD * Real.sqrt (A / (2 * π)) * T ^ N * ‖M0 * E0‖ := by
    rw [hMn]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ ‖E0‖ * T ^ N * KD)
    nlinarith
  have h2 : ‖M0 * E0 * (Sall - ∑ k ∈ Finset.range N, lao_coeff N A2 Aj B k * t ^ k)‖ ≤
      lao_Kt N c C * T ^ N * ‖M0 * E0‖ := by
    rw [norm_mul]
    calc ‖M0 * E0‖ * _ ≤ ‖M0 * E0‖ * (T ^ N * lao_Kt N c C) := by gcongr
      _ = _ := by ring
  calc _ ≤ ‖E0‖ * (T ^ N * Real.sqrt T * KD) +
        ‖M0 * E0 * (Sall - ∑ k ∈ Finset.range N, lao_coeff N A2 Aj B k * t ^ k)‖ := by
        gcongr
    _ ≤ KD * Real.sqrt (A / (2 * π)) * T ^ N * ‖M0 * E0‖ + lao_Kt N c C * T ^ N * ‖M0 * E0‖ :=
        add_le_add h1 h2
    _ = _ := by ring

end QSeries.Analytic
