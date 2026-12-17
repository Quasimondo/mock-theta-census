module

public import MockTheta.LemmaP187
public import MockTheta.LemmaP189c
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Lemma P189 (b), (d) of v189

The bound (★) of the proof: if `Re(Φ_c(v)/τ) ≤ E/t + K − κv²` on the real line, then
`|g_c(τ)| ≤ C·t^{−2}·e^{E/t}` in the sector (`star_bound`). It is proved on the line `ℝ + it/2`
(`gc_eq_integral_line`), with Lemma P185 (b) for the product and
`|Li₂(e^{−a}z) − Li₂(z)| ≤ a(3 + log(1/a))` on the unit circle (harmonic numbers). With Lemma
P187 (a), (b) it gives (b), with Lemma P187 (d) it gives (d).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.V189

/-! ### `Li₂(e^{−a}z) − Li₂(z)` on the unit circle -/

lemma tail_inv_sq_le (N : ℕ) :
    ∑' m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun n ↦ ?_
  have h := sum_Ioo_inv_sq_le (α := ℝ) N (N + 1 + n)
  rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range,
    show N + 1 + n - (N + 1) = n by omega] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ ↦ ?_) h
  push_cast; rw [one_div]; ring_nf

lemma sum_one_sub_exp_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∑' m : ℕ, (1 - Real.exp (-a) ^ (m + 1)) / ((m : ℝ) + 1) ^ 2 ≤ a * (3 + Real.log (1 / a)) := by
  set f : ℕ → ℝ := fun m ↦ (1 - Real.exp (-a) ^ (m + 1)) / ((m : ℝ) + 1) ^ 2
  have hpow : ∀ m : ℕ, Real.exp (-a) ^ (m + 1) = Real.exp (-(a * ((m : ℝ) + 1))) := fun m ↦ by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hf0 : ∀ m, 0 ≤ f m := fun m ↦ div_nonneg (by
    rw [sub_nonneg]; exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)))
    (by positivity)
  have hf1 : ∀ m, f m ≤ 1 / ((m : ℝ) + 1) ^ 2 := fun m ↦
    div_le_div_of_nonneg_right (by linarith [pow_pos (Real.exp_pos (-a)) (m + 1)]) (by positivity)
  have hfa : ∀ m, f m ≤ a / ((m : ℝ) + 1) := fun m ↦ by
    simp only [f]
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.add_one_le_exp (-(a * ((m : ℝ) + 1)))
    have hm : 0 < (m : ℝ) + 1 := by positivity
    nlinarith [mul_pos ha hm]
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hf1 summable_inv_sq'
  set N := ⌊1 / a⌋₊
  rw [← hs.sum_add_tsum_nat_add N]
  have h1 : ∑ m ∈ Finset.range N, f m ≤ a * (1 + Real.log (1 / a)) := by
    calc ∑ m ∈ Finset.range N, f m ≤ ∑ m ∈ Finset.range N, a / ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun m _ ↦ hfa m
      _ = a * (harmonic N : ℝ) := by
          rw [harmonic]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [div_eq_mul_inv]
      _ ≤ a * (1 + Real.log (1 / a)) := by
          refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log N).trans ?_) ha.le
          refine add_le_add le_rfl ?_
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · rw [h0, Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
          · exact Real.log_le_log (by exact_mod_cast h0) (Nat.floor_le (by positivity))
  have h2 : ∑' m : ℕ, f (m + N) ≤ 2 * a := by
    refine (hs.comp_injective (add_left_injective N)).tsum_le_tsum (f := fun m ↦ f (m + N))
      (fun m ↦ (hf1 (m + N)).trans_eq (by push_cast; rfl)) ?_ |>.trans
      ((tail_inv_sq_le N).trans ?_)
    · exact (summable_inv_sq'.comp_injective (add_left_injective N)).congr fun m ↦ by
        simp only [Function.comp]
    · have hN : 1 / a < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ha] at hN; nlinarith
  linarith

lemma summable_Li2_circle {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
  refine Summable.of_norm_bounded summable_inv_sq' fun m ↦ ?_
  rw [norm_div, norm_pow, show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

lemma norm_Li2_sub_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖V210.Li2 (Real.exp (-a) * z) - V210.Li2 z‖ ≤ a * (3 + Real.log (1 / a)) := by
  have hr : ‖(Real.exp (-a) : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hs1 := summable_Li2_circle hr
  have hs2 := summable_Li2_circle hz.le
  rw [V210.Li2, V210.Li2, ← hs1.tsum_sub hs2]
  have hterm : ∀ m : ℕ, ‖((Real.exp (-a) : ℂ) * z) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 -
      z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ =
      (1 - Real.exp (-a) ^ (m + 1)) / ((m : ℝ) + 1) ^ 2 := fun m ↦ by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, mul_pow, ← sub_div,
      ← sub_one_mul, norm_div, norm_mul, norm_pow, hz, one_pow, mul_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    · ring
    · rw [sub_nonpos]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have hsn : Summable fun m : ℕ ↦ ‖((Real.exp (-a) : ℂ) * z) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 -
      z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ := (hs1.sub hs2).norm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  simp_rw [hterm]
  exact sum_one_sub_exp_le ha ha1

/-! ### The general bound (★) -/

lemma re_div_sector (z : ℂ) {t σ : ℝ} (ht : 0 < t) :
    (z / (t * (1 + σ * I))).re = (z.re + σ * z.im) / (t * (1 + σ ^ 2)) := by
  have h1 : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  rw [Complex.div_re]
  simp only [Complex.normSq_apply, mul_re, ofReal_re, add_re, one_re, mul_im, ofReal_im, I_re,
    I_im, add_im, one_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
  have hd : t * t + t * σ * (t * σ) ≠ 0 := by nlinarith [sq_nonneg (t * σ), mul_pos ht ht]
  rw [← add_div, div_eq_div_iff hd (by positivity)]
  ring

lemma one_sub_exp_neg_ge {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1) : L / 2 ≤ 1 - Real.exp (-L) := by
  have h := Real.add_one_le_exp L
  have he : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-L)
  nlinarith

/-- The integrand of `gc_eq_integral_line` on `ℝ + it/2`, bounded by a Gaussian. -/
lemma integrand_le {c : ℂ} (hc : ‖c‖ = 1) {t σ E K κ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hσ : |σ| ≤ √15) (hκ : 0 < κ)
    (hΦ : ∀ v : ℝ, ((-(v : ℂ) ^ 2 / 2 + V210.Li2 (c * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re ≤ E / t + K - κ * v ^ 2) (v : ℝ) :
    ‖cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I) / 2) *
        cexp (-(v + ((t / 2 : ℝ) : ℂ) * I) ^ 2 / (2 * (t * (1 + σ * I)))) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I)) *
          cexp (-2 * (t * (1 + σ * I))) ^ k))⁻¹‖ ≤
      4 / t * Real.exp (K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ)) * Real.exp (E / t) *
        Real.exp (-(κ / 2) * v ^ 2) := by
  set τ : ℂ := t * (1 + σ * I) with hτdef
  set L : ℝ := t / 2 with hLdef
  have hL : 0 < L := by positivity
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hSec : τ ∈ Sec := ⟨by rw [hre]; exact ht, by
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hSec.1; rw [h, Complex.zero_re] at this; linarith
  have hnτ : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  set u : ℂ := c * cexp (I * v)
  have hu : ‖u‖ = 1 := by rw [norm_mul, hc, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  set w : ℂ := c * cexp (I * (v + (L : ℂ) * I))
  have hwu : w = (Real.exp (-L) : ℂ) * u := by
    simp only [w, u]
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ‖w‖ = Real.exp (-L) := by
    rw [hwu, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hw1 (norm_Q_lt (hre ▸ ht : 0 < τ.re))
  have hprod : (∏' k : ℕ, (1 - w * cexp (-2 * τ) ^ k))⁻¹ = cexp (V210.logPoch w τ) := by
    rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]; rfl
  rw [hprod, logPoch_formula hSec hw1, ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  set Φv : ℂ := -(v : ℂ) ^ 2 / 2 + V210.Li2 u / 2
  set D : ℂ := (-((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2) / 2 + (V210.Li2 w - V210.Li2 u) / 2
  have hsplit : I * (v + (L : ℂ) * I) / 2 + -(v + (L : ℂ) * I) ^ 2 / (2 * τ) +
      (V210.Li2 w / (2 * τ) - Complex.log (1 - w) / 2 + Rrem w τ) =
      I * (v + (L : ℂ) * I) / 2 + Φv / τ + D / τ - Complex.log (1 - w) / 2 + Rrem w τ := by
    simp only [Φv, D]; field_simp; ring
  rw [hsplit]
  simp only [add_re, sub_re]
  -- the pieces
  have e1 : (I * (v + (L : ℂ) * I) / 2).re = -L / 2 := by simp
  have e2 := hΦ v
  have e3 : (D / τ).re ≤ |v| / 2 + t / 8 + (3 + Real.log (2 / t)) / 4 := by
    have hD : ‖D‖ ≤ |v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2 := by
      have hq : -((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2 = -(2 * v * L * I) + (L : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      have hq' : ‖-(2 * (v : ℂ) * L * I) + (L : ℂ) ^ 2‖ ≤ 2 * |v| * L + L ^ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_of_pos hL]
      have hli := norm_Li2_sub_le hL (by linarith) hu
      rw [← hwu] at hli
      simp only [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_ofNat, hq]
      linarith
    have hLt : L * (3 + Real.log (1 / L)) / 2 / t = (3 + Real.log (2 / t)) / 4 := by
      simp only [hLdef]; rw [show 1 / (t / 2) = 2 / t by field_simp]; field_simp; ring
    calc (D / τ).re ≤ ‖D / τ‖ := Complex.re_le_norm _
      _ = ‖D‖ / ‖τ‖ := norm_div _ _
      _ ≤ ‖D‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hnτ
      _ ≤ (|v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2) / t := by gcongr
      _ = |v| / 2 + t / 8 + L * (3 + Real.log (1 / L)) / 2 / t := by
          simp only [hLdef]; field_simp; ring
      _ = _ := by rw [hLt]
  have e4 : (-(Complex.log (1 - w) / 2)).re ≤ Real.log (4 / t) / 2 := by
    have h1w : L / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, hwn] at this
      linarith [one_sub_exp_neg_ge hL.le (by linarith : L ≤ 1)]
    have : (-(Complex.log (1 - w) / 2)).re = -Real.log ‖1 - w‖ / 2 := by
      simp [Complex.log_re]; ring
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (L / 2) = -Real.log (4 / t) := by
      rw [← Real.log_inv]; congr 1; simp only [hLdef]; field_simp; norm_num
    linarith
  have e5 : (Rrem w τ).re ≤ 16 / 3 :=
    (Complex.re_le_norm _).trans (norm_Rrem_le_const hSec (by rw [hwn, hre]))
  -- assembling
  have hlog : Real.log (2 / t) ≤ Real.log (4 / t) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog0 : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hv : |v| / 2 - κ * v ^ 2 ≤ -(κ / 2) * v ^ 2 + 1 / (8 * κ) := by
    have : 0 ≤ (κ / 2) * (|v| - 1 / (2 * κ)) ^ 2 := by positivity
    have e : (κ / 2) * (|v| - 1 / (2 * κ)) ^ 2 = κ / 2 * v ^ 2 - |v| / 2 + 1 / (8 * κ) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have htot : -L / 2 + (Φv / τ).re + (D / τ).re + (-(Complex.log (1 - w) / 2)).re +
      (Rrem w τ).re ≤ Real.log (4 / t) + ((K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ)) +
        (E / t + -(κ / 2) * v ^ 2)) := by
    linarith
  rw [show (-(Complex.log (1 - w) / 2)).re = -(Complex.log (1 - w) / 2).re by simp] at htot
  rw [e1]
  calc Real.exp _ ≤ Real.exp (Real.log (4 / t) + ((K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ)) +
        (E / t + -(κ / 2) * v ^ 2))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; simp only [Real.exp_add]; ring

/-- The bound (★) of the proof of Lemma P189: if `Re(Φ_c(v)/τ) ≤ E/t + K − κv²` on the real
line, then `|g_c(τ)| ≤ C·t^{−2}·e^{E/t}`, with `C` depending only on `κ` and `K`. -/
theorem star_bound {κ K : ℝ} (hκ : 0 < κ) : ∃ C, ∀ (c : ℂ) (t σ E : ℝ), ‖c‖ = 1 → 0 < t →
    t ≤ 1 / 2 → |σ| ≤ √15 →
    (∀ v : ℝ, ((-(v : ℂ) ^ 2 / 2 + V210.Li2 (c * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re ≤ E / t + K - κ * v ^ 2) →
    ‖gc c (t * (1 + σ * I))‖ ≤ C / t ^ 2 * Real.exp (E / t) := by
  set M := Real.exp (K + 1 / 16 + 3 / 4 + 16 / 3 + 1 / (8 * κ))
  refine ⟨Real.exp 1 * 4 * M * √(π / (κ / 2)), fun c t σ E hc ht ht2 hσ hΦ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have hτ : 0 < τ.re := hre ▸ ht
  rw [gc_eq_integral_line hc.le hτ (L := t / 2) (by positivity)]
  set G : ℝ → ℝ := fun v ↦ 4 / t * M * Real.exp (E / t) * Real.exp (-(κ / 2) * v ^ 2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hI := norm_integral_le_of_norm_le hG
    (ae_of_all _ (integrand_le hc ht ht2 hσ hκ hΦ))
  have hIG : ∫ v, G v = 4 / t * M * Real.exp (E / t) * √(π / (κ / 2)) := by
    simp only [G]; rw [integral_const_mul, integral_gaussian]
  rw [hIG] at hI
  have hP : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ ≤ 1 / t := by
    rw [norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← one_div]
    have hn : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
    have h1 : t ^ 2 ≤ 2 * π * ‖τ‖ := by nlinarith [Real.pi_gt_three]
    have h2 : t ≤ √(2 * π * ‖τ‖) := Real.le_sqrt_of_sq_le h1
    exact one_div_le_one_div_of_le ht h2
  have hE : ‖cexp (τ / 8)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    rw [Complex.div_ofNat_re, hre]; linarith
  rw [norm_mul, norm_mul]
  calc _ ≤ 1 / t * Real.exp 1 * (4 / t * M * Real.exp (E / t) * √(π / (κ / 2))) := by
        gcongr
    _ = _ := by field_simp

/-- **Lemma P189 (b)** of v189.

[formalises: v189 Lemma P189 (b)]

Scope: `t₀ = 1/2` and the power `t^{−2}` (the text has `t^{−C}`): for `τ = t(1 + iσ)` with
`0 < t ≤ 1/2` and `−λ ≤ σ ≤ 0`, `λ = √15`, `|g_i(τ)| ≤ C·t^{−2}·e^{V/(8t)}`, `g_i = gc i` the
series, `V = Cl₂(π/3)` (`Vcl`). The bound (★) is proved on the line `ℝ + it/2` from
`gc_eq_integral_line` (the form of the remark of §1), with Lemma P185 (b) for the product and
`|Li₂(e^{−a}z) − Li₂(z)| ≤ a(3 + log(1/a))` for `|z| = 1`; then Lemma P187 (a), (b). -/
theorem lemmaP189_b : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → -√15 ≤ σ → σ ≤ 0 →
    ‖gc I (t * (1 + σ * I))‖ ≤ C / t ^ 2 * Real.exp (V210.Vcl / (8 * t)) := by
  obtain ⟨C, hC⟩ := star_bound (κ := 3 / 256) (K := 1) (by norm_num)
  refine ⟨C, fun t σ ht ht2 hσ1 hσ2 ↦ ?_⟩
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hσ : |σ| ≤ √15 := abs_le.2 ⟨hσ1, by linarith [Real.sqrt_nonneg 15]⟩
  rw [show V210.Vcl / (8 * t) = V210.Vcl / 8 / t by ring]
  refine hC I t σ (V210.Vcl / 8) (by simp) ht ht2 hσ fun v ↦ ?_
  change ((PhiI v) / _).re ≤ _
  rw [re_div_sector _ ht]
  set X := (PhiI v).re + σ * (PhiI v).im
  have hD0 : 0 < t * (1 + σ ^ 2) := by positivity
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := (abs_le.1 hσ); nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)]
  have hD8 : t * (1 + σ ^ 2) ≤ 8 := by nlinarith
  have hb := lemmaP187_b v (-σ) (by linarith) (by linarith)
  have hXb : X ≤ (1 + σ ^ 2) * V210.Vcl / 8 := by
    simp only [X]; rw [neg_sq] at hb; linarith
  obtain ⟨hre, -, hIm, -⟩ := lemmaP187_a
  have hr := hre v
  obtain ⟨-, him⟩ := hIm v
  have hl := (abs_le.1 him).1
  have hXa : X ≤ -(3 / 16) * v ^ 2 + 2.11 := by
    have hp := Real.pi_lt_d4
    have h1 : -(3 / 8) * (v + π / 6) ^ 2 ≤ -(3 / 16) * v ^ 2 + (3 / 8) * (π / 6) ^ 2 := by
      nlinarith [sq_nonneg (v + 2 * (π / 6))]
    have h2 : σ * (PhiI v).im ≤ -σ * (V210.Vcl / 2) := by nlinarith
    have h3 : -σ * (V210.Vcl / 2) ≤ 1.985 := by
      have := (abs_le.1 hσ).1; nlinarith
    have h4 : (3 / 8) * (π / 6) ^ 2 ≤ 0.11 := by nlinarith [Real.pi_pos]
    simp only [X]; linarith
  have hVt : 0 ≤ V210.Vcl / 8 / t := by positivity
  by_cases hX : X ≤ 0
  · have : X / (t * (1 + σ ^ 2)) ≤ X / 8 := by
      rw [div_le_div_iff₀ hD0 (by norm_num)]; nlinarith
    nlinarith [sq_nonneg v]
  · push Not at hX
    have : X / (t * (1 + σ ^ 2)) ≤ V210.Vcl / 8 / t := by
      rw [div_le_div_iff₀ hD0 ht]; nlinarith
    nlinarith [sq_nonneg v]

/-- **Lemma P189 (d)** of v189.

[formalises: v189 Lemma P189 (d)]

Scope: `t₀ = 1/2` and the power `t^{−2}` (the text has `t^{−C}`): for `τ = t(1 + iσ)` with
`0 < t ≤ 1/2` and `1 ≤ |σ| ≤ λ = √15`, `|g₁(τ)| ≤ C·t^{−2}·e^{0.483/t}`, `g₁ = gc 1` the series.
From the bound (★) (see `lemmaP189_b`) and Lemma P187 (d). -/
theorem lemmaP189_d : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 1 ≤ |σ| → |σ| ≤ √15 →
    ‖gc 1 (t * (1 + σ * I))‖ ≤ C / t ^ 2 * Real.exp (0.483 / t) := by
  obtain ⟨C, hC⟩ := star_bound (κ := 1 / 64) (K := π ^ 2 / 16) (by norm_num)
  refine ⟨C, fun t σ ht ht2 hσ1 hσ ↦ hC 1 t σ 0.483 (by simp) ht ht2 hσ fun v ↦ ?_⟩
  simp only [one_mul]
  change ((V210.Phi v) / _).re ≤ _
  rw [re_div_sector _ ht]
  set X := (V210.Phi v).re + σ * (V210.Phi v).im
  have hD0 : 0 < t * (1 + σ ^ 2) := by positivity
  have hσ2 : σ ^ 2 ≤ 15 := by
    rw [← sq_abs]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num), abs_nonneg σ]
  have hD8 : t * (1 + σ ^ 2) ≤ 8 := by nlinarith
  have hd := lemmaP187_d
  have hXd : X ≤ 0.483 * (1 + σ ^ 2) := by
    have := hd.1 v (-σ) (by rwa [abs_neg]) (by rwa [abs_neg])
    simp only [X]; rw [neg_sq] at this; linarith
  have hp := Real.pi_pos
  by_cases hv : 2 * π ≤ |v|
  · have h1 := hd.2 v (-σ) hv (by rwa [abs_neg])
    have hX : X ≤ -v ^ 2 / 4 := by simp only [X]; linarith
    have : X / (t * (1 + σ ^ 2)) ≤ X / 8 := by
      rw [div_le_div_iff₀ hD0 (by norm_num)]; nlinarith [sq_nonneg v]
    have : 0 ≤ 0.483 / t := by positivity
    nlinarith [sq_nonneg v, sq_nonneg π]
  · push Not at hv
    have hv2 : v ^ 2 ≤ 4 * π ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg v]
    have : X / (t * (1 + σ ^ 2)) ≤ 0.483 / t := by
      rw [div_le_div_iff₀ hD0 ht]; nlinarith
    linarith

end MockTheta.V189
