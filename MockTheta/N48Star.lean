module

public import MockTheta.N48Expo
public import MockTheta.N44T227
import Mathlib.Tactic

/-!
# The general bound (★_N) for `G^ξ_c` (v215 Lemma P259 (b), v216 Lemmas P263 (b), P264 (b))

On the line `ℝ + iτ/2` the integrand of `G^ξ_c` is `e^{Φ(x)/τ}·e^{LA}` (`n48_GN_line`). Each of
the `N` terms of the amplitude exponent `LA` is bounded in the sector: the difference of `Li₂`
by `norm_Li2_sub_le'` (with `τ′ = (1 + 4r)τ`), `−½log(1 − z_r)` by `|1 − z_r| ≥ |τ|/16`, and
`R(z_r, Nτ)` by the second bound of Lemma P185 (b) of v189; so `|e^{LA}| ≤ B₀/|τ|^{3N}`
(`n48_bAA`). With a real translation of the line `ℝ + it/2` of `n48_Gx_line` this gives the bound
(★_N): if `Re(Φ(x)/τ) ≤ E/t + K − κx²` on the real line, then `|G^ξ_c(τ)| ≤ C·t^{−p}·e^{E/t}`
(`n48_bStar`). With Lemmas P258 and P262 (`MockTheta/N48Expo.lean`) it gives the three bounds
`n48_P259b`, `n48_P263b`, `n48_P264b`.
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189 MockTheta.V215

/-! ### The amplitude on the line `ℝ + iτ/2` -/

lemma n48_bterm {N : ℕ} (hN : 0 < N) {ξ τ w : ℂ} (hξ : ‖ξ‖ = 1) (hτ : τ ∈ Sec)
    (hτ1 : ‖τ‖ * (4 * N + 1) ≤ 2) (hw : ‖w‖ = 1) {r : ℕ} (hr : r < N) :
    ((V210.Li2 (n48_z ξ (cexp (-τ / 2) * w) τ r) - V210.Li2 (w * ξ ^ r)) / (2 * N * τ) -
      Complex.log (1 - n48_z ξ (cexp (-τ / 2) * w) τ r) / 2 +
      Rrem (n48_z ξ (cexp (-τ / 2) * w) τ r) (N * τ)).re ≤
      10 + 86 * N + 3 * (-Real.log ‖τ‖) := by
  set t := τ.re with htdef
  have ht : 0 < t := hτ.1
  have h4 : ‖τ‖ ≤ 4 * t := norm_le_four_re hτ
  have htn : t ≤ ‖τ‖ := Complex.re_le_norm τ
  have hn0 : 0 < ‖τ‖ := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : ‖τ‖ ≤ 2 / 5 := by nlinarith
  have hℓ : 0 ≤ -Real.log ‖τ‖ := by
    have := Real.log_nonpos hn0.le (by linarith); linarith
  set U := w * ξ ^ r with hUdef
  have hU : ‖U‖ = 1 := by rw [norm_mul, norm_pow, hw, hξ, one_pow, one_mul]
  set a : ℝ := 1 + 4 * r with hadef
  have ha1 : 1 ≤ a := by simp only [a]; have : (0 : ℝ) ≤ r := r.cast_nonneg; linarith
  have ha4 : a ≤ 4 * N := by
    have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
    simp only [a]; linarith
  set τ' : ℂ := (a : ℂ) * τ with hτ'def
  have hz : n48_z ξ (cexp (-τ / 2) * w) τ r = cexp (-τ' / 2) * U := by
    have e : cexp (-τ' / 2) = cexp (-τ / 2) * cexp (-2 * τ) ^ r := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; simp only [τ', a]; push_cast; ring
    rw [n48_z, n48_q, e, mul_pow]; simp only [U]; ring
  rw [hz]
  set z := cexp (-τ' / 2) * U with hzdef
  have hτ're : τ'.re = a * t := by simp only [τ']; rw [Complex.re_ofReal_mul]
  have hτ'n : ‖τ'‖ = a * ‖τ‖ := by
    simp only [τ']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hτ'0 : 0 < τ'.re := by rw [hτ're]; positivity
  have hτ'2 : ‖τ'‖ ≤ 2 := by rw [hτ'n]; nlinarith
  have hzn : ‖z‖ = Real.exp (-(τ'.re / 2)) := norm_w_le τ' hU
  have hz1 : ‖z‖ < 1 := by rw [hzn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hz1' : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz1; exact lt_irrefl _ hz1
  have h1z : ‖τ‖ / 16 ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, hzn, hτ're] at h
    have he : Real.exp (-(a * t / 2)) ≤ Real.exp (-(t / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := one_sub_exp_neg_ge (L := t / 2) (by linarith) (by linarith)
    linarith
  have h1z0 : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) h1z
  -- the three parts
  have hT1 : ((V210.Li2 z - V210.Li2 U) / (2 * N * τ)).re ≤ 2 * (4 + -Real.log ‖τ‖) := by
    have hL := norm_Li2_sub_le' hτ'0 hτ'2 hU
    have hτ'p : 0 < ‖τ'‖ := by rw [hτ'n]; positivity
    have hl2 : Real.log (1 / (‖τ'‖ / 2)) ≤ 1 + -Real.log ‖τ‖ := by
      rw [show 1 / (‖τ'‖ / 2) = 2 / ‖τ'‖ by field_simp, Real.log_div two_ne_zero hτ'p.ne', hτ'n,
        Real.log_mul (by linarith) hn0.ne']
      have := Real.log_nonneg ha1
      have := Real.log_two_lt_d9
      linarith
    have hl0 : 0 ≤ Real.log (1 / (‖τ'‖ / 2)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    calc _ ≤ ‖(V210.Li2 z - V210.Li2 U) / (2 * N * τ)‖ := Complex.re_le_norm _
      _ = ‖V210.Li2 z - V210.Li2 U‖ / (2 * N * ‖τ‖) := by
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      _ ≤ 2 * (‖τ'‖ / 2 * (3 + Real.log (1 / (‖τ'‖ / 2)))) / (2 * N * ‖τ‖) := by gcongr
      _ = a / (2 * N) * (3 + Real.log (1 / (‖τ'‖ / 2))) := by
          rw [hτ'n]; field_simp
      _ ≤ 2 * (3 + Real.log (1 / (‖τ'‖ / 2))) := by
          gcongr; rw [div_le_iff₀ (by positivity)]; linarith
      _ ≤ _ := by linarith
  have hT2 : (-Complex.log (1 - z) / 2).re ≤ 2 + -Real.log ‖τ‖ := by
    have e : (-Complex.log (1 - z) / 2).re = -Real.log ‖1 - z‖ / 2 := by
      simp [Complex.log_re]
    rw [e]
    have hl := Real.log_le_log (by positivity) h1z
    rw [Real.log_div hn0.ne' (by norm_num)] at hl
    have h16 : Real.log 16 ≤ 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    linarith
  have hT3 : (Rrem z (N * τ)).re ≤ 256 / 3 * N := by
    have hR := (lemmaP185_b (n48_Sec_nat hN hτ)).2.2.2 z hz1.le hz1'
    rw [norm_mul, Complex.norm_natCast] at hR
    calc _ ≤ ‖Rrem z (N * τ)‖ := Complex.re_le_norm _
      _ ≤ 16 / 3 * (N * ‖τ‖) / ‖1 - z‖ := hR
      _ ≤ 16 / 3 * (N * ‖τ‖) / (‖τ‖ / 16) := by gcongr
      _ = 256 / 3 * N := by field_simp; ring
  have e : (V210.Li2 z - V210.Li2 U) / (2 * N * τ) - Complex.log (1 - z) / 2 + Rrem z (N * τ) =
      (V210.Li2 z - V210.Li2 U) / (2 * N * τ) + -Complex.log (1 - z) / 2 + Rrem z (N * τ) := by
    ring
  rw [e, add_re, add_re]
  linarith

/-- **The amplitude bound** behind (★_N): `n48_AAHyp N ξ` holds for every `N > 0` and `ξ^N = 1`,
with `ρ = 2/(4N + 1)`, `B₀ = e^{N(10 + 86N)}` and `p = 3N`. -/
theorem n48_bAA {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hξ : ξ ^ N = 1) : n48_AAHyp N ξ := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  refine ⟨2 / (4 * N + 1), by positivity, Real.exp (N * (10 + 86 * N)), 3 * N,
    fun τ hτ hτρ c hc x ↦ ?_⟩
  have hn0 : 0 < ‖τ‖ := norm_pos_iff.2 fun h ↦ by have := hτ.1; rw [h] at this; simp at this
  have hτ1 : ‖τ‖ * (4 * N + 1) ≤ 2 := by
    rwa [le_div_iff₀ (by positivity)] at hτρ
  have hw : ‖c * cexp (I * x)‖ = 1 := by
    rw [norm_mul, hc, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [Complex.norm_exp, n48_LA, Complex.re_sum]
  have hs : ∑ r ∈ range N, ((V210.Li2 (n48_z ξ (cexp (-τ / 2) * (c * cexp (I * x))) τ r) -
      V210.Li2 (c * cexp (I * x) * ξ ^ r)) / (2 * N * τ) -
      Complex.log (1 - n48_z ξ (cexp (-τ / 2) * (c * cexp (I * x))) τ r) / 2 +
      Rrem (n48_z ξ (cexp (-τ / 2) * (c * cexp (I * x))) τ r) (N * τ)).re ≤
      ∑ r ∈ range N, (10 + 86 * (N : ℝ) + 3 * (-Real.log ‖τ‖)) :=
    Finset.sum_le_sum fun r hr ↦ n48_bterm hN hξn hτ hτ1 hw (Finset.mem_range.1 hr)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  calc Real.exp _ ≤ Real.exp (N * (10 + 86 * N) + (3 * N : ℕ) * (-Real.log ‖τ‖)) :=
        Real.exp_le_exp.2 (by push_cast; linarith)
    _ = Real.exp (N * (10 + 86 * N)) / ‖τ‖ ^ (3 * N) := by
        rw [Real.exp_add, ← Real.log_inv, ← Real.log_pow, Real.exp_log (by positivity),
          inv_pow, div_eq_mul_inv]

/-! ### The general bound (★_N) -/

lemma n48_bnorm_tau {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ √15) :
    N44.n44_tau t σ ∈ Sec ∧ t ≤ ‖N44.n44_tau t σ‖ ∧ ‖N44.n44_tau t σ‖ ≤ 4 * t := by
  have hS : N44.n44_tau t σ ∈ Sec := ⟨by rw [N44.n44_tau_re]; exact ht, by
    rw [N44.n44_tau_im, N44.n44_tau_re, abs_mul, abs_of_pos ht]; nlinarith⟩
  refine ⟨hS, ?_, ?_⟩
  · have := Complex.re_le_norm (N44.n44_tau t σ); rwa [N44.n44_tau_re] at this
  · have := norm_le_four_re hS; rwa [N44.n44_tau_re] at this

/-- **The bound (★_N)**: for `N > 0`, `ξ` primitive with `ξ^N = 1`, `κ > 0` and `K`, there are
`t₀`, `C`, `p` such that for `|c| = 1`, `τ = t(1 + iσ)`, `0 < t ≤ t₀`, `|σ| ≤ λ = √15`: if
`Re(Φ^{(N)}_{c^N}(x)/τ) ≤ E/t + K − κx²` for all real `x`, then `|G^ξ_c(τ)| ≤ C·t^{−p}·e^{E/t}`. -/
theorem n48_bStar {N : ℕ} (hN : 0 < N) {ξ : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1) {κ K : ℝ}
    (hκ : 0 < κ) : ∃ t₀ C : ℝ, ∃ p : ℕ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ (c : ℂ) (t σ E : ℝ), ‖c‖ = 1 → 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      (∀ x : ℝ, (n48_Phi N (c ^ N) x / N44.n44_tau t σ).re ≤ E / t + K - κ * x ^ 2) →
      ‖Gx ξ c (N44.n44_tau t σ)‖ ≤ C / t ^ p * Real.exp (E / t) := by
  obtain ⟨ρ, hρ, B0, p, hA⟩ := n48_bAA hN hξ
  have hξn : ‖ξ‖ = 1 := n48_norm_xi hN hξ
  set B := max B0 0
  refine ⟨min (1 / 2) (ρ / 4), Real.exp K * B * √(π / κ), p + 1, by positivity,
    min_le_left _ _, by positivity, fun c t σ E hc ht ht0 hσ hΦ ↦ ?_⟩
  obtain ⟨hS, htn, hn4⟩ := n48_bnorm_tau ht hσ
  set τ := N44.n44_tau t σ with hτdef
  have hre : τ.re = t := N44.n44_tau_re t σ
  have hτρ : ‖τ‖ ≤ ρ := by
    have := min_le_right (1 / 2) (ρ / 4)
    linarith
  rw [n48_Gx_line (L := t / 2) hξn.le hc.le (by rw [hre]; exact ht) (by positivity)]
  set h : ℝ → ℂ := fun x ↦ n48_GN ξ c τ (x + I * τ / 2)
  have hsh : (fun s : ℝ ↦ n48_GN ξ c τ (s + ((t / 2 : ℝ) : ℂ) * I)) =
      fun s : ℝ ↦ h (s + t * σ / 2) := by
    funext s; simp only [h, τ, N44.n44_tau]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  rw [hsh, integral_add_right_eq_self h (t * σ / 2)]
  set M := Real.exp (E / t + K) * (B / ‖τ‖ ^ p)
  set g : ℝ → ℝ := fun x ↦ M * Real.exp (-κ * x ^ 2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq hκ).const_mul _
  have hb : ∀ x : ℝ, ‖h x‖ ≤ g x := fun x ↦ by
    simp only [h, g]
    rw [n48_GN_line hN hP hξ hS hc x, norm_mul, Complex.norm_exp]
    have h1 : Real.exp (n48_Phi N (c ^ N) x / τ).re ≤ Real.exp (E / t + K) *
        Real.exp (-κ * x ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hΦ x])
    have h2 : ‖cexp (n48_LA N ξ (c * cexp (I * x)) (cexp (-τ / 2)) τ)‖ ≤ B / ‖τ‖ ^ p :=
      (hA τ hS hτρ c hc x).trans (by gcongr; exact le_max_left _ _)
    calc _ ≤ Real.exp (E / t + K) * Real.exp (-κ * x ^ 2) * (B / ‖τ‖ ^ p) := by gcongr
      _ = _ := by simp only [M]; ring
  have hI := norm_integral_le_of_norm_le hg (ae_of_all _ hb)
  have hIg : ∫ x, g x = M * √(π / κ) := by
    simp only [g]; rw [integral_const_mul, integral_gaussian]
  rw [hIg] at hI
  have hP2 : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ ≤ 1 / t := by
    rw [norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← one_div]
    have ht1 : t ≤ 1 / 2 := ht0.trans (min_le_left _ _)
    have h1 : t ^ 2 ≤ 2 * π * ‖τ‖ := by nlinarith [Real.pi_gt_three]
    exact one_div_le_one_div_of_le ht (Real.le_sqrt_of_sq_le h1)
  have hτp : 1 / ‖τ‖ ^ p ≤ 1 / t ^ p := one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hB : 0 ≤ B := le_max_right _ _
  rw [norm_mul]
  calc _ ≤ 1 / t * (M * √(π / κ)) := by gcongr
    _ = Real.exp K * B * √(π / κ) * (1 / ‖τ‖ ^ p) / t * Real.exp (E / t) := by
        simp only [M]; rw [Real.exp_add]; ring
    _ ≤ Real.exp K * B * √(π / κ) * (1 / t ^ p) / t * Real.exp (E / t) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

/-! ### From the exponent inequalities to the bounds -/

/-- If `X ≤ (1 + σ²)E` and `X ≤ −ax² + b`, then `X/(t(1 + σ²)) ≤ E/t + b/8 − (a/8)x²`. -/
lemma n48_bExpo {t σ X E a b x : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ : σ ^ 2 ≤ 15)
    (hE : 0 ≤ E) (h1 : X ≤ (1 + σ ^ 2) * E) (h2 : X ≤ -a * x ^ 2 + b) :
    X / (t * (1 + σ ^ 2)) ≤ E / t + b / 8 - a / 8 * x ^ 2 := by
  have hD0 : 0 < t * (1 + σ ^ 2) := by positivity
  have hD8 : t * (1 + σ ^ 2) ≤ 8 := by nlinarith
  have hEt : 0 ≤ E / t := by positivity
  by_cases hX : X ≤ 0
  · have : X / (t * (1 + σ ^ 2)) ≤ X / 8 := by
      rw [div_le_div_iff₀ hD0 (by norm_num)]; nlinarith
    linarith
  · push Not at hX
    have : X / (t * (1 + σ ^ 2)) ≤ E / t := by
      rw [div_le_div_iff₀ hD0 ht]; nlinarith
    linarith

/-- `C·t^{−p}·e ≤ D·t^{−D}·e` for `0 < t ≤ 1`, `0 ≤ C ≤ D`, `p ≤ D`, `e ≥ 0`. -/
lemma n48_bConv {t C D e : ℝ} {p : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hC0 : 0 ≤ C) (hC : C ≤ D)
    (hp : (p : ℝ) ≤ D) (he : 0 ≤ e) : C / t ^ p * e ≤ D * t ^ (-D) * e := by
  have h1 : t ^ (-(p : ℝ)) ≤ t ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  rw [Real.rpow_neg ht.le, Real.rpow_natCast] at h1
  rw [div_eq_mul_inv]
  gcongr
  linarith

/-- `C·t^{−C}·e ≤ D·t^{−D}·e` for `0 < t ≤ 1`, `0 ≤ C ≤ D`, `e ≥ 0`. -/
lemma n48_bMono {t C D e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC0 : 0 ≤ C) (hCD : C ≤ D)
    (he : 0 ≤ e) : C * t ^ (-C) * e ≤ D * t ^ (-D) * e := by
  have h1 : t ^ (-C) ≤ t ^ (-D) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hCD h1 (Real.rpow_nonneg ht.le _) (hC0.trans hCD)) he

lemma n48_bsigma {σ : ℝ} (hσ : |σ| ≤ √15) : σ ^ 2 ≤ 15 := by
  rw [← sq_abs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num), abs_nonneg σ, Real.sqrt_nonneg 15]

lemma n48_bre_div (z : ℂ) {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    (z / N44.n44_tau t σ).re = (z.re + σ * z.im) / (t * (1 + σ ^ 2)) := by
  rw [N44.n44_tau, re_div_sector _ ht]

lemma n48_bnegI_cube : (-I) ^ 3 = I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, I_sq]; ring

/-- **Lemma P259 (b)** of v215: for `c = ±z` (`z = e^{iπ/4}`) and `τ = t(1 + iσ)` with
`0 < t ≤ t₀` and `−λ ≤ σ ≤ 0`: `|G_c(τ)| ≤ C·t^{−C}·e^{V/(32t)}`.

[formalises: v215 Lemma P259 (b)]

Scope: `G_c = Gx (-1) c` (the series of Lemma P256 (c) in the base `−Q`), `z = zq`, `λ = √15`,
`V = Cl₂(π/3)` (`Vcl`), `τ = n44_tau t σ`; one pair `t₀, C` for both `c`, and the text's power
`t^{−C}` with the same `C`. The statement is `N44.n44_Hyp259b`. Proved from the general bound
(★₂) (`n48_bStar`, on the line `ℝ + iτ/2` with Lemma P185 (b) of v189 for the product in the base
`ξQ`, `ξ = −1`, as in v216 Lemma P260, instead of v215 Lemma P257), with `c² = i`, and Lemma P258
(a), (b) (`n48_P258a`, `n48_P258b`). -/
theorem n48_P259b : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
    ‖Gx (-1) zq (N44.n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (V210.Vcl / (32 * t)) ∧
    ‖Gx (-1) (-zq) (N44.n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (V210.Vcl / (32 * t)) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 2) two_pos n48_prim_neg_one
    (by norm_num) (κ := 3 / 128) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, fun t σ ht htt h1 h2 ↦ ?_⟩
  have hσ : |σ| ≤ √15 := abs_le.2 ⟨h1, by linarith [Real.sqrt_nonneg 15]⟩
  have hσ2 := n48_bsigma hσ
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  obtain ⟨hre, -, hIm, -⟩ := n48_P258a
  have key : ∀ c : ℂ, c ^ 2 = I → ‖c‖ = 1 → ‖Gx (-1) c (N44.n44_tau t σ)‖ ≤
      max C p * t ^ (-max C p) * Real.exp (V210.Vcl / (32 * t)) := fun c hc2 hc ↦ by
    rw [show V210.Vcl / (32 * t) = V210.Vcl / 32 / t by ring]
    refine (hS c t σ (V210.Vcl / 32) hc ht htt hσ fun x ↦ ?_).trans
      (n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity))
    rw [hc2, n48_bre_div _ ht]
    have hb := n48_P258b x (-σ) (by linarith) (by linarith)
    rw [neg_sq] at hb
    have hl := (abs_le.1 (hIm x).2).1
    have hr := hre x
    have hX : (n48_Phi 2 I x).re + σ * (n48_Phi 2 I x).im ≤ -(3 / 16) * x ^ 2 + 1 := by
      have e1 : -(3 / 8) * (x + π / 12) ^ 2 ≤ -(3 / 16) * x ^ 2 + (3 / 8) * (π / 12) ^ 2 := by
        nlinarith [sq_nonneg (x + 2 * (π / 12))]
      have e2 : σ * (n48_Phi 2 I x).im ≤ -σ * (V210.Vcl / 8) := by nlinarith
      have e3 : -σ * (V210.Vcl / 8) ≤ 0.5 := by nlinarith
      have e4 : (3 / 8) * (π / 12) ^ 2 ≤ 0.1 := by nlinarith [Real.pi_pos]
      linarith
    have := n48_bExpo (x := x) (E := V210.Vcl / 32) ht (by linarith) hσ2 (by linarith)
      (by rw [show (n48_Phi 2 I x).re + σ * (n48_Phi 2 I x).im = (n48_Phi 2 I x).re -
        -σ * (n48_Phi 2 I x).im by ring]; exact hb.trans_eq (by ring)) hX
    linarith
  exact ⟨key zq zq_sq norm_zq, key (-zq) (by rw [neg_sq, zq_sq]) (by rw [norm_neg, norm_zq])⟩

/-- `n48_P259b` is the hypothesis `N44.n44_Hyp259b` of `MockTheta/N44T227.lean`. -/
theorem n48_bHyp259b : N44.n44_Hyp259b := n48_P259b

lemma n48_bom2_cube : (V216.om ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, V216.om_cube, one_pow]

lemma n48_bnorm_om2 : ‖V216.om ^ 2‖ = 1 := V216.norm_om_pow 2

lemma n48_bc_cube {ζ : ℂ} (hζ : ζ ^ 3 = 1) (k : ℕ) : (-I * ζ ^ k) ^ 3 = I := by
  rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul, hζ, one_pow, mul_one, n48_bnegI_cube]

lemma n48_bc_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) (k : ℕ) : ‖-I * ζ ^ k‖ = 1 := by
  rw [norm_mul, norm_neg, Complex.norm_I, norm_pow, hζ, one_pow, mul_one]

/-- The bound of Lemma P263 (b) for one `ξ` (with `n48_bStar` for `N = 3`). -/
lemma n48_bP263_one {ξ : ℂ} (hP : n48_Prim 3 ξ) (hξ : ξ ^ 3 = 1) (hξn : ‖ξ‖ = 1) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    -√15 ≤ σ → σ ≤ 0 →
    ‖Gx ξ (-I * ξ ^ k) (N44.n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (V210.Vcl / (72 * t)) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 3) three_pos hP hξ
    (κ := 3 / 128) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, ht₀2, hC.trans (le_max_left _ _), fun k t σ ht htt h1 h2 ↦ ?_⟩
  have hσ : |σ| ≤ √15 := abs_le.2 ⟨h1, by linarith [Real.sqrt_nonneg 15]⟩
  have hσ2 := n48_bsigma hσ
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  obtain ⟨hre, -, hIm, -, -, -, -, hb0⟩ := n48_P262a
  rw [show V210.Vcl / (72 * t) = V210.Vcl / 72 / t by ring]
  refine (hS _ t σ (V210.Vcl / 72) (n48_bc_norm hξn k) ht htt hσ fun x ↦ ?_).trans
    (n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity))
  rw [n48_bc_cube hξ k, n48_bre_div _ ht]
  have hb := hb0 x (-σ) (by linarith) (by linarith)
  rw [neg_sq] at hb
  have hl := (abs_le.1 (hIm x).2).1
  have hr := hre x
  have hX : (n48_Phi 3 I x).re + σ * (n48_Phi 3 I x).im ≤ -(3 / 16) * x ^ 2 + 1 := by
    have e1 : -(3 / 8) * (x + π / 18) ^ 2 ≤ -(3 / 16) * x ^ 2 + (3 / 8) * (π / 18) ^ 2 := by
      nlinarith [sq_nonneg (x + 2 * (π / 18))]
    have e2 : σ * (n48_Phi 3 I x).im ≤ -σ * (V210.Vcl / 18) := by nlinarith
    have e3 : -σ * (V210.Vcl / 18) ≤ 0.5 := by nlinarith
    have e4 : (3 / 8) * (π / 18) ^ 2 ≤ 0.1 := by nlinarith [Real.pi_pos]
    linarith
  have := n48_bExpo (x := x) (E := V210.Vcl / 72) ht (by linarith) hσ2 (by linarith)
    (by rw [show (n48_Phi 3 I x).re + σ * (n48_Phi 3 I x).im = (n48_Phi 3 I x).re -
      -σ * (n48_Phi 3 I x).im by ring]; exact hb.trans_eq (by ring)) hX
  linarith

/-- **Lemma P263 (b)** of v216: for `ξ ∈ {ω, ω²}`, `c = −i·ξ^k` (`c³ = i`), `k = 0, 1, 2`, and
`τ = t(1 + iσ)` with `0 < t ≤ t₀` and `−λ ≤ σ ≤ 0`: `|G^ξ_c(τ)| ≤ C·t^{−C}·e^{V/(72t)}`.

[formalises: v216 Lemma P263 (b)]

Scope: `G^ξ_c = Gx ξ c` (the series of Lemma P261 (c)), `ω = om`, `λ = √15`, `V = Cl₂(π/3)`
(`Vcl`), `τ = n44_tau t σ`; one pair `t₀, C` for all six functions, and the text's power `t^{−C}`
with the same `C`. The text states (b) for `ξ ∈ {ω, ω²}` and all `c` with `c³ = i`; the six
functions covered are `G^ω_{−iω^k}` and `G^{ω²}_{−i(ω²)^k}`, the ones used by Theorem 229 (the set
`{−iω^k}` of all `c` with `c³ = i` is the same for both `ξ`, written as `−iξ^k`). Proved from the
general bound (★₃) (`n48_bStar`) and Lemma P262 (a) (`n48_P262a`). -/
theorem n48_P263b : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ →
    σ ≤ 0 →
    ‖Gx V216.om (-I * V216.om ^ (k : ℕ)) (N44.n44_tau t σ)‖ ≤
      C * t ^ (-C) * Real.exp (V210.Vcl / (72 * t)) ∧
    ‖Gx (V216.om ^ 2) (-I * (V216.om ^ 2) ^ (k : ℕ)) (N44.n44_tau t σ)‖ ≤
      C * t ^ (-C) * Real.exp (V210.Vcl / (72 * t)) := by
  obtain ⟨t₁, C₁, ht₁, ht₁2, hC₁, h1⟩ := n48_bP263_one n48_prim_om V216.om_cube V216.norm_om
  obtain ⟨t₂, C₂, ht₂, ht₂2, hC₂, h2⟩ := n48_bP263_one n48_prim_om2 n48_bom2_cube n48_bnorm_om2
  refine ⟨min t₁ t₂, max C₁ C₂, lt_min ht₁ ht₂, fun k t σ ht htt hσ1 hσ2 ↦ ⟨?_, ?_⟩⟩
  · have : t ≤ 1 := by linarith [min_le_left t₁ t₂]
    exact (h1 k t σ ht (htt.trans (min_le_left _ _)) hσ1 hσ2).trans
      (n48_bMono ht this hC₁ (le_max_left _ _) (Real.exp_pos _).le)
  · have : t ≤ 1 := by linarith [min_le_right t₁ t₂]
    exact (h2 k t σ ht (htt.trans (min_le_right _ _)) hσ1 hσ2).trans
      (n48_bMono ht this hC₂ (le_max_right _ _) (Real.exp_pos _).le)

/-- **Lemma P264 (b)** of v216: for `ξ = ω²`, `c = ω^k` (`c³ = 1`), `k = 0, 1, 2`, and
`τ = t(1 + iσ)` with `0 < t ≤ t₀` and `1 ≤ |σ| ≤ λ`: `|G^ξ_c(τ)| ≤ C·t^{−C}·e^{0.0537/t}`.

[formalises: v216 Lemma P264 (b)]

Scope: `G^ξ_c = Gx ξ c` (the series of Lemma P261 (c)), `ω = om`, `λ = √15`,
`τ = n44_tau t σ`; one pair `t₀, C` for the three `c`, and the text's power `t^{−C}` with the same
`C`. The text states (b) for `ξ ∈ {ω, ω²}`; here `ξ = ω²`, the case used by Theorem 228 (the case
`ξ = ω` is the same proof with `n48_prim_om`). Proved from the general bound (★₃) (`n48_bStar`)
and Lemma P262 (c) (`n48_P262c`): the exponent is at most `0.483/(9t)`, and `0.483/9 < 0.0537`. -/
theorem n48_P264b : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 1 ≤ |σ| →
    |σ| ≤ √15 →
    ‖Gx (V216.om ^ 2) (V216.om ^ (k : ℕ)) (N44.n44_tau t σ)‖ ≤
      C * t ^ (-C) * Real.exp (0.0537 / t) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 3) three_pos n48_prim_om2 n48_bom2_cube
    (κ := 1 / 32) (K := 1 / 4) (by norm_num)
  refine ⟨t₀, max C p, ht₀, fun k t σ ht htt h1 hσ ↦ ?_⟩
  have hσ2 := n48_bsigma hσ
  have hp := Real.pi_lt_d4
  have hc : ‖V216.om ^ (k : ℕ)‖ = 1 := V216.norm_om_pow k
  have hc3 : (V216.om ^ (k : ℕ)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, V216.om_cube, one_pow]
  obtain ⟨hd1, hd2⟩ := n48_P262c
  have hE : Real.exp (0.483 / 9 / t) ≤ Real.exp (0.0537 / t) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) ht.le)
  refine (hS _ t σ (0.483 / 9) hc ht htt hσ fun x ↦ ?_).trans ?_
  · rw [hc3, n48_bre_div _ ht]
    have hb := hd1 x (-σ) (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [neg_sq] at hb
    have hb' : (n48_Phi 3 1 x).re + σ * (n48_Phi 3 1 x).im ≤ (1 + σ ^ 2) * (0.483 / 9) := by
      rw [show (n48_Phi 3 1 x).re + σ * (n48_Phi 3 1 x).im = (n48_Phi 3 1 x).re -
        -σ * (n48_Phi 3 1 x).im by ring]
      exact hb.trans_eq (by ring)
    have hX : (n48_Phi 3 1 x).re + σ * (n48_Phi 3 1 x).im ≤ -(1 / 4) * x ^ 2 + 2 := by
      by_cases hx : 2 * π / 3 ≤ |x|
      · have := hd2 x (-σ) hx (by rwa [abs_neg])
        rw [show (n48_Phi 3 1 x).re + σ * (n48_Phi 3 1 x).im = (n48_Phi 3 1 x).re -
          -σ * (n48_Phi 3 1 x).im by ring]
        linarith
      · push Not at hx
        have hx2 : x ^ 2 ≤ (2 * π / 3) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx.le 2
        have hpi : (2 * π / 3) ^ 2 ≤ 4.39 := by nlinarith [Real.pi_pos]
        nlinarith
    have := n48_bExpo (x := x) (E := 0.483 / 9) ht (by linarith) hσ2 (by norm_num) hb' hX
    linarith
  · have : t ≤ 1 := by linarith
    calc C / t ^ p * Real.exp (0.483 / 9 / t) ≤ C / t ^ p * Real.exp (0.0537 / t) := by
          gcongr
      _ ≤ _ := n48_bConv ht this hC (le_max_left _ _) (le_max_right _ _) (Real.exp_pos _).le

end MockTheta.N48
