module

public import QSeries.Modular.ThetaOddChar
import Mathlib.Tactic

/-!
# The theta series `F_c` of an odd periodic coefficient at the cusps `0` and `−k`

For a modulus `M ≥ 1` and `c : ℤ → ℂ` let `F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/M}`
(`QSeries.Modular.oddCharTheta`). We prove

* `oddCharTheta_add`: `F_c(z + w) = F_{c_w}(z)` with `c_w(n) = c(n)·e^{πin²w/M}` (no hypotheses);
* `periodic_twist`, `odd_twist`: for even `M` and an integer `k`, `c_k` is again `M`-periodic,
  and it is odd for odd `c`;
* `oddCharTheta_cusp_le`: for odd `M`-periodic `c` and `Y > 0` there is `C ≥ 0` with
  `|F_c(z)| ≤ C·|z|^{−3/2}·e^{−π·Im(−1/z)/M}` whenever `Im z > 0` and `Im(−1/z) ≥ Y` (from the
  `S`-law `oddCharTheta_S_inv` and the bound `oddCharTheta_norm_le` at `i∞`);
* `sector_im_inv_ge`: in the sector `δ ≤ arg z ≤ π − δ` with `|z| ≤ 1`, `Im(−1/z) ≥ sin δ`
  (so the bound holds there with `Y = sin δ`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- `F_c(z + w) = F_{c_w}(z)` with `c_w(n) = c(n)·e^{πin²w/M}`. -/
theorem oddCharTheta_add (M : ℕ) (c : ℤ → ℂ) (z w : ℂ) :
    oddCharTheta M c (z + w) =
      oddCharTheta M (fun n ↦ c n * cexp (π * I * (n : ℂ) ^ 2 * w / M)) z := by
  simp only [oddCharTheta]
  refine tsum_congr fun n ↦ ?_
  rw [show π * I * (n : ℂ) ^ 2 * (z + w) / M = π * I * (n : ℂ) ^ 2 * w / M +
    π * I * (n : ℂ) ^ 2 * z / M by ring, Complex.exp_add]
  push_cast
  ring

/-- For even `M` and an integer `k`, `n ↦ c(n)·e^{πin²k/M}` is `M`-periodic. -/
theorem periodic_twist {M : ℕ} (hM : Even M) {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    (k : ℤ) :
    Function.Periodic (fun n : ℤ ↦ c n * cexp (π * I * (n : ℂ) ^ 2 * k / M)) (M : ℤ) := by
  intro n
  simp only [hper n]
  congr 1
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · simp [h0]
  obtain ⟨L, hL⟩ := hM
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [← cexp_add_int_mul (π * I * (n : ℂ) ^ 2 * k / M) (n * k + L * k)]
  congr 1
  rw [hL] at hM0 ⊢
  push_cast at hM0 ⊢
  have hL0 : (L : ℂ) ≠ 0 := fun h ↦ hM0 (by rw [h]; ring)
  field_simp
  ring

/-- `n ↦ c(n)·e^{πin²w/M}` is odd for odd `c`. -/
theorem odd_twist {M : ℕ} {c : ℤ → ℂ} (hodd : ∀ n, c (-n) = -c n) (w : ℂ) (n : ℤ) :
    c (-n) * cexp (π * I * ((-n : ℤ) : ℂ) ^ 2 * w / M) =
      -(c n * cexp (π * I * (n : ℂ) ^ 2 * w / M)) := by
  rw [hodd]; push_cast; ring_nf

theorem norm_neg_I_mul_cpow (z : ℂ) :
    ‖(-I * z) ^ (-(3 : ℂ) / 2)‖ = ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  rw [show -(3 : ℂ) / 2 = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    norm_mul, norm_neg, norm_I, one_mul]

/-- **`F_c` at the cusp `0`.** For odd `M`-periodic `c` and `Y > 0` there is `C ≥ 0` with
`|F_c(z)| ≤ C·|z|^{−3/2}·e^{−π·Im(−1/z)/M}` for all `z` with `Im z > 0` and `Im(−1/z) ≥ Y`. -/
theorem oddCharTheta_cusp_le {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ}
    (hper : Function.Periodic c (M : ℤ)) (hodd : ∀ n, c (-n) = -c n) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → Y ≤ (-1 / z).im →
      ‖oddCharTheta M c z‖ ≤ C * ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / z).im / M) := by
  obtain ⟨C, hC, h⟩ := oddCharTheta_norm_le (M := M) hM
    (fun n ↦ periodic_norm_le hM (oddCharHat_periodic M c) n) hY
  refine ⟨C, hC, fun z hz hY' ↦ ?_⟩
  rw [oddCharTheta_S_inv hM hper hodd hz, norm_mul, norm_neg_I_mul_cpow]
  calc ‖z‖ ^ (-(3 / 2 : ℝ)) * ‖oddCharTheta M (oddCharHat M c) (-1 / z)‖
      ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) * (C * Real.exp (-π * (-1 / z).im / M)) :=
        mul_le_mul_of_nonneg_left (h _ hY') (by positivity)
    _ = _ := by ring

/-- In the sector `δ ≤ arg z ≤ π − δ` (`0 < δ ≤ π/2`): `z ≠ 0` and `Im z ≥ |z|·sin δ`. -/
theorem sector_im_ge {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {z : ℂ} (h1 : δ ≤ z.arg)
    (h2 : z.arg ≤ π - δ) : z ≠ 0 ∧ ‖z‖ * Real.sin δ ≤ z.im := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, arg_zero] at h1; linarith
  refine ⟨hz0, ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs : Real.sin δ ≤ Real.sin z.arg := by
    rcases le_total z.arg (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub z.arg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Complex.sin_arg, le_div_iff₀ hn] at hs
  linarith

theorem im_neg_inv (z : ℂ) : (-1 / z).im = z.im / ‖z‖ ^ 2 := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, Complex.normSq_eq_norm_sq]
  ring

/-- In the sector `δ ≤ arg z ≤ π − δ` with `|z| ≤ 1`: `Im z > 0` and `Im(−1/z) ≥ sin δ`. -/
theorem sector_im_inv_ge {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {z : ℂ} (h1 : δ ≤ z.arg)
    (h2 : z.arg ≤ π - δ) (h3 : ‖z‖ ≤ 1) : 0 < z.im ∧ Real.sin δ ≤ (-1 / z).im := by
  obtain ⟨hz0, hz⟩ := sector_im_ge hδ hδ' h1 h2
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  refine ⟨lt_of_lt_of_le (by positivity) hz, ?_⟩
  rw [im_neg_inv, le_div_iff₀ (by positivity)]
  have : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
  nlinarith

end QSeries.Modular
