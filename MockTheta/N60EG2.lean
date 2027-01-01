module

public import QSeries.Modular.ThetaOddChar
import Mathlib.Tactic

/-!
# The theta series `g₂` of v57 on the imaginary axis

`χ(n) = (−2/n)`: `+1` on `n ≡ 1, 3`, `−1` on `n ≡ 5, 7`, `0` on even `n` (mod 8) (`n60e_chiZ`,
`n60e_chi`), and `g₂(w) = Σ_{m odd > 0} m·(−2/m)·e^{πim²w/8} = F_χ(w)` in the notation of
`QSeries.Modular.oddCharTheta` (modulus `8`) (`n60e_g2`).

* `n60e_chi_hat`: `χ̂ = χ` (`(−2/·)` is odd and primitive mod 8, Gauss sum `i√8`);
* `n60e_g2_S`: `g₂(z) = (−iz)^{−3/2}·g₂(−1/z)` for `Im z > 0` (v57, Corollary (iii));
* `n60e_G`: `G(y) = Σ_{n≥0} n·χ(n)·e^{−πn²y/8}` (real), with `g₂(iy) = G(y)` (`n60e_g2_I_mul`);
* `n60e_G_bound`: `|G(y)| ≤ C·e^{−πy/8}` for all `y > 0` (from the `S`-law near `0`);
* `n60e_G_continuousOn`, `n60e_G_integrableOn`: `G` is continuous and integrable on `y > 0`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N60

/-- The integer-valued character `(−2/n)`. -/
def n60e_chiZ (n : ℤ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0

/-- `χ(n) = (−2/n)` as a complex number. -/
def n60e_chi (n : ℤ) : ℂ := (n60e_chiZ n : ℂ)

lemma n60e_chiZ_congr {k l : ℤ} (h : k % 8 = l % 8) : n60e_chiZ k = n60e_chiZ l := by
  rw [n60e_chiZ, n60e_chiZ, h]

lemma n60e_chi_periodic : Function.Periodic n60e_chi ((8 : ℕ) : ℤ) := by
  intro n
  change (n60e_chiZ (n + ((8 : ℕ) : ℤ)) : ℂ) = n60e_chiZ n
  rw [n60e_chiZ_congr (show (n + ((8 : ℕ) : ℤ)) % 8 = n % 8 by push_cast; omega)]

lemma n60e_chiZ_neg (n : ℤ) : n60e_chiZ (-n) = -n60e_chiZ n := by
  simp only [n60e_chiZ]
  split_ifs <;> omega

lemma n60e_chi_neg (n : ℤ) : n60e_chi (-n) = -n60e_chi n := by
  simp only [n60e_chi, n60e_chiZ_neg]; push_cast; ring

lemma n60e_abs_chiZ_le (n : ℤ) : |(n60e_chiZ n : ℝ)| ≤ 1 := by
  simp only [n60e_chiZ]
  split_ifs <;> norm_num

lemma n60e_norm_chi_le (n : ℤ) : ‖n60e_chi n‖ ≤ 1 := by
  rw [n60e_chi, show ((n60e_chiZ n : ℤ) : ℂ) = ((n60e_chiZ n : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]
  exact n60e_abs_chiZ_le n

lemma n60e_chiZ_zero : n60e_chiZ 0 = 0 := by decide

/-- The coefficient of `1` in `sin(kπ/4)` (the coefficient of `√2/2` is `χ(k)`). -/
def n60e_sinB (k : ℤ) : ℤ :=
  if k % 8 = 2 then 1 else if k % 8 = 6 then -1 else 0

lemma n60e_sinB_congr {k l : ℤ} (h : k % 8 = l % 8) : n60e_sinB k = n60e_sinB l := by
  rw [n60e_sinB, n60e_sinB, h]

/-- `sin(kπ/4) = (√2/2)·χ(k) + B(k)`. -/
theorem n60e_sin_int_mul_pi_div_four (k : ℤ) :
    Real.sin (k * π / 4) = √2 / 2 * n60e_chiZ k + n60e_sinB k := by
  have h1 : (k : ℝ) * π / 4 = ((k % 8 : ℤ) : ℝ) * π / 4 + ((k / 8 : ℤ) : ℝ) * (2 * π) := by
    have := Int.emod_add_mul_ediv k 8
    have h2 : (k : ℝ) = ((k % 8 : ℤ) : ℝ) + 8 * ((k / 8 : ℤ) : ℝ) := by exact_mod_cast this.symm
    rw [h2]; ring
  rw [h1, Real.sin_add_int_mul_two_pi, n60e_chiZ, n60e_sinB]
  have hr0 := Int.emod_nonneg k (show (8 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 8 by norm_num)
  generalize k % 8 = r at hr0 hr1
  have s1 : Real.sin (1 * π / 4) = √2 / 2 := by rw [one_mul, Real.sin_pi_div_four]
  have s2 : Real.sin (2 * π / 4) = 1 := by
    rw [show 2 * π / 4 = π / 2 by ring, Real.sin_pi_div_two]
  have s3 : Real.sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have s4 : Real.sin (4 * π / 4) = 0 := by rw [show 4 * π / 4 = π by ring, Real.sin_pi]
  have s5 : Real.sin (5 * π / 4) = -(√2 / 2) := by
    rw [show 5 * π / 4 = π / 4 + π by ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have s6 : Real.sin (6 * π / 4) = -1 := by
    rw [show 6 * π / 4 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have s7 : Real.sin (7 * π / 4) = -(√2 / 2) := by
    rw [show 7 * π / 4 = 2 * π - π / 4 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  interval_cases r <;> norm_num [s1, s2, s3, s4, s5, s6, s7]

/-- The finite sum `Σ_{a mod 8} χ(a)·f(a)`. -/
lemma n60e_sum_chi (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range 8, n60e_chi a * f a = f 1 + f 3 - f 5 - f 7 := by
  simp [Finset.sum_range_succ, n60e_chi, n60e_chiZ]
  ring

lemma n60e_chiZ_mul_sum (m : ℤ) :
    n60e_chiZ (m * 1) + n60e_chiZ (m * 3) - n60e_chiZ (m * 5) - n60e_chiZ (m * 7) =
      4 * n60e_chiZ m ∧
    n60e_sinB (m * 1) + n60e_sinB (m * 3) - n60e_sinB (m * 5) - n60e_sinB (m * 7) = 0 := by
  have hr0 := Int.emod_nonneg m (show (8 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 8 by norm_num)
  have c1 : (m * 1) % 8 = ((m % 8) * 1) % 8 := by omega
  have c3 : (m * 3) % 8 = ((m % 8) * 3) % 8 := by omega
  have c5 : (m * 5) % 8 = ((m % 8) * 5) % 8 := by omega
  have c7 : (m * 7) % 8 = ((m % 8) * 7) % 8 := by omega
  rw [n60e_chiZ_congr c1, n60e_chiZ_congr c3, n60e_chiZ_congr c5,
    n60e_chiZ_congr c7, n60e_sinB_congr c1, n60e_sinB_congr c3,
    n60e_sinB_congr c5, n60e_sinB_congr c7,
    n60e_chiZ_congr (Int.emod_emod_of_dvd m (dvd_refl 8)).symm]
  generalize m % 8 = r at hr0 hr1
  interval_cases r <;> decide

/-- `χ̂ = χ`. -/
theorem n60e_chi_hat : oddCharHat 8 n60e_chi = n60e_chi := by
  funext m
  rw [oddCharHat_eq_sin n60e_chi_periodic n60e_chi_neg, n60e_sum_chi]
  have e : ∀ a : ℕ, Real.sin (2 * π * m * (a : ℕ) / ((8 : ℕ) : ℝ)) =
      Real.sin (((m * a : ℤ) : ℝ) * π / 4) := fun a ↦ by push_cast; ring_nf
  simp only [e, n60e_sin_int_mul_pi_div_four]
  obtain ⟨h1, h2⟩ := n60e_chiZ_mul_sum m
  have h1' : ((n60e_chiZ (m * 1) : ℤ) : ℂ) + (n60e_chiZ (m * 3) : ℤ) - (n60e_chiZ (m * 5) : ℤ) -
      (n60e_chiZ (m * 7) : ℤ) = 4 * (n60e_chiZ m : ℤ) := by exact_mod_cast h1
  have h2' : ((n60e_sinB (m * 1) : ℤ) : ℂ) + (n60e_sinB (m * 3) : ℤ) - (n60e_sinB (m * 5) : ℤ) -
      (n60e_sinB (m * 7) : ℤ) = 0 := by exact_mod_cast h2
  have hs8 : ((√((8 : ℕ) : ℝ) : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ) := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    push_cast; ring
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [hs8, n60e_chi]
  push_cast
  field_simp
  linear_combination ((√2 : ℝ) : ℂ) * h1' + 2 * h2'

/-- `g₂(w) = Σ_{m odd > 0} m·(−2/m)·e^{πim²w/8}`. -/
def n60e_g2 (w : ℂ) : ℂ := oddCharTheta 8 n60e_chi w

/-- The `S`-law `g₂(z) = (−iz)^{−3/2}·g₂(−1/z)`. -/
theorem n60e_g2_S {z : ℂ} (hz : 0 < z.im) :
    n60e_g2 z = (-I * z) ^ (-(3 : ℂ) / 2) * n60e_g2 (-1 / z) := by
  have h := oddCharTheta_S_inv (by norm_num) n60e_chi_periodic n60e_chi_neg hz
  rwa [n60e_chi_hat] at h

/-- `G(y) = Σ_{n≥0} n·χ(n)·e^{−πn²y/8}`. -/
def n60e_G (y : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * n60e_chiZ n * Real.exp (-(π * (n : ℝ) ^ 2 / 8 * y))

lemma n60e_g2_term (n : ℕ) (y : ℝ) :
    (n : ℂ) * n60e_chi n * cexp (π * I * (n : ℂ) ^ 2 * (I * y) / ((8 : ℕ) : ℂ)) =
      (((n : ℝ) * n60e_chiZ n * Real.exp (-(π * (n : ℝ) ^ 2 / 8 * y)) : ℝ) : ℂ) := by
  rw [n60e_chi]
  push_cast
  congr 2
  ring_nf
  rw [I_sq]
  ring

/-- `g₂(iy) = G(y)`. -/
theorem n60e_g2_I_mul (y : ℝ) : n60e_g2 (I * y) = n60e_G y := by
  rw [n60e_g2, oddCharTheta, n60e_G, ofReal_tsum]
  exact tsum_congr fun n ↦ n60e_g2_term n y

lemma n60e_summable_G_term {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ ↦ (n : ℝ) * n60e_chiZ n * Real.exp (-(π * (n : ℝ) ^ 2 / 8 * y)) := by
  have hz : 0 < (I * (y : ℂ)).im := by simpa using hy
  have h := (summable_oddChar_nat (by norm_num) n60e_chi_periodic hz)
  simp only [n60e_g2_term] at h
  exact Complex.summable_ofReal.1 h

lemma n60e_hasSum_G {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * n60e_chiZ n * Real.exp (-(π * (n : ℝ) ^ 2 / 8 * y)))
      (n60e_G y) :=
  (n60e_summable_G_term hy).hasSum

/-- `|G(y)| ≤ C·e^{−πy/8}` for `Im` large: from `oddCharTheta_norm_le`. -/
lemma n60e_G_bound_ge_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
    |n60e_G y| ≤ C * Real.exp (-π * y / 8) := by
  obtain ⟨C, hC, h⟩ := oddCharTheta_norm_le (M := 8) (c := n60e_chi) (by norm_num)
    n60e_norm_chi_le (Y := 1) one_pos
  refine ⟨C, hC, fun y hy ↦ ?_⟩
  have h1 := h (I * y) (by simpa using hy)
  rw [← n60e_g2, n60e_g2_I_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  simpa using h1

/-- `y^{−3/2}·e^{−π/(8y)} ≤ 128/π²` for `0 < y ≤ 1`. -/
lemma n60e_rpow_exp_le {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    y ^ (-(3 : ℝ) / 2) * Real.exp (-π * (1 / y) / 8) ≤ 128 / π ^ 2 := by
  have h1 : y ^ (-(3 : ℝ) / 2) ≤ y ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy1 (by norm_num)
  have h2 : y ^ (-(2 : ℝ)) = (1 / y) ^ 2 := by
    rw [Real.rpow_neg hy.le, one_div, inv_pow]; norm_cast
  set s : ℝ := 1 / y with hs
  have hs0 : 0 < s := by positivity
  have h3 : (π * s / 8) ^ 2 / 2 ≤ Real.exp (π * s / 8) := by
    have := Real.pow_div_factorial_le_exp (x := π * s / 8) (by positivity) 2
    simpa using this
  have h4 : s ^ 2 * Real.exp (-π * s / 8) ≤ 128 / π ^ 2 := by
    rw [show -π * s / 8 = -(π * s / 8) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have hπ : 0 < π := Real.pi_pos
    calc s ^ 2 = 128 / π ^ 2 * ((π * s / 8) ^ 2 / 2) := by field_simp; ring
      _ ≤ 128 / π ^ 2 * Real.exp (π * s / 8) := by gcongr
  calc y ^ (-(3 : ℝ) / 2) * Real.exp (-π * s / 8)
      ≤ s ^ 2 * Real.exp (-π * s / 8) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := h4

/-- `|G(y)| ≤ C·e^{−πy/8}` for all `y > 0`. -/
theorem n60e_G_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
    |n60e_G y| ≤ C * Real.exp (-π * y / 8) := by
  obtain ⟨C, hC, h⟩ := n60e_G_bound_ge_one
  refine ⟨C * (128 / π ^ 2) * Real.exp (π / 8) + C, by positivity, fun y hy ↦ ?_⟩
  rcases le_or_gt 1 y with hy1 | hy1
  · have := h y hy1
    have : 0 ≤ C * (128 / π ^ 2) * Real.exp (π / 8) * Real.exp (-π * y / 8) := by positivity
    nlinarith
  -- `0 < y < 1`: the `S`-law
  have hz : 0 < (I * (y : ℂ)).im := by simpa using hy
  have hS := n60e_g2_S hz
  have e1 : -I * (I * (y : ℂ)) = (y : ℂ) := by ring_nf; rw [I_sq]; ring
  have e2 : -1 / (I * (y : ℂ)) = I * ((1 / y : ℝ) : ℂ) := by
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast; field_simp; rw [I_sq]
  rw [e1, e2, n60e_g2_I_mul, n60e_g2_I_mul] at hS
  have hS' : |n60e_G y| = y ^ (-(3 : ℝ) / 2) * |n60e_G (1 / y)| := by
    have := congrArg norm hS
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_cpow_eq_rpow_re_of_pos hy,
      Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]; congr 2; norm_num
  have h1y : 1 ≤ 1 / y := by rw [le_div_iff₀ hy]; linarith
  have hb := h (1 / y) h1y
  have hr := n60e_rpow_exp_le hy hy1.le
  have hpos : 0 ≤ y ^ (-(3 : ℝ) / 2) := by positivity
  have h5 : |n60e_G y| ≤ C * (128 / π ^ 2) := by
    rw [hS']
    calc y ^ (-(3 : ℝ) / 2) * |n60e_G (1 / y)|
        ≤ y ^ (-(3 : ℝ) / 2) * (C * Real.exp (-π * (1 / y) / 8)) :=
          mul_le_mul_of_nonneg_left hb hpos
      _ = C * (y ^ (-(3 : ℝ) / 2) * Real.exp (-π * (1 / y) / 8)) := by ring
      _ ≤ C * (128 / π ^ 2) := mul_le_mul_of_nonneg_left hr hC
  have h6 : 1 ≤ Real.exp (π / 8) * Real.exp (-π * y / 8) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
  have h7 : 0 ≤ C * (128 / π ^ 2) := by positivity
  have h8 : 0 ≤ C * Real.exp (-π * y / 8) := by positivity
  nlinarith

/-- `G` is continuous on `y > 0`. -/
theorem n60e_G_continuousOn : ContinuousOn n60e_G (Ioi 0) := by
  intro y₀ hy₀
  have hY : 0 < y₀ / 2 := by have : 0 < y₀ := hy₀; positivity
  have hs := (n60e_summable_G_term hY).abs
  have hc : ContinuousOn n60e_G (Ioi (y₀ / 2)) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) hs fun n y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul ((n : ℝ) * _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have : y₀ / 2 ≤ y := le_of_lt hy
    have : 0 ≤ π * (n : ℝ) ^ 2 / 8 := by positivity
    nlinarith
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith [show 0 < y₀ from hy₀]))).continuousWithinAt

/-- `G` is integrable on `y > 0`, with an exponentially decaying bound. -/
theorem n60e_G_integrableOn : IntegrableOn n60e_G (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := n60e_G_bound
  have hi : IntegrableOn (fun y : ℝ ↦ C * Real.exp (-π / 8 * y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0).const_mul C
  refine hi.mono' (n60e_G_continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, show -π / 8 * y = -π * y / 8 by ring]
  exact h y hy

end MockTheta.N60
