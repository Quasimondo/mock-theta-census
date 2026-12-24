module

public import MockTheta.N71FSum
import Mathlib.Tactic

/-!
# The cut segment completed to a Hankel contour, uniformly in `J = J(n)` (v218, Theorem 231)

With `t = t_n`, `J = J(n)`, `A₁ = iV/2`: the segment `τ = t(1 + iσ)`, `0 ≤ σ ≤ 8`, of the cut sum
`Σ_{j<J} β_j(t/2π)∫_0^8 e^{A₁/τ+nτ}τ^{j−1/2}dσ` differs from `Σ_{j<J} β_j𝔅^{½}_j(A₁, n)` by
`O(t^{−3}e^{0.1259/t})` (`n71_f3_hankel`). By Lemma P199 (a) (`N60.n60d_p199_a`, contour with
`a = t`, `b = t`, `c = 8t`) the difference for one `j` is `−(2πi)^{−1}` times the integrals over
the lower ray `τ = x − it`, the segment from `t − it` to `t` and the upper ray `τ = x + 8it`
(`x ≤ t`). Every point of these pieces satisfies `t ≤ |τ|` and

  `|e^{A₁/τ+nτ}τ^{j−1/2}| ≤ (√65·t)^j·e^{E}·e^x/√t`,  `E = nt + 4V/(65t) = (V/16 + 4V/65)/t`

(`n71_f3_one`): for `x ≤ 0` from `|x| + ct ≤ ct·e^{|x|/(ct)}` (`c = 4, 8`), `Re(A₁/τ) ≤ nt` and
`n − j/(4t) ≥ n/2 ≥ 1` (`j ≤ J ≤ κ_J/t`); for `0 ≤ x ≤ t` from `|τ| ≤ √65·t` and the monotonicity
of `nx + 4Vt/(x² + 64t²)` (`n71_f3_upper_expo`). Summing over `j < J` with
`Σ_{j<J} |β_j|(√65·t)^j ≤ K(1 + e)t^{−2}` (`n71_f3_sum_norm_le_t`, `κ_J√65 < eR`) and
`E ≤ 0.1259/t` (`V ≤ 1.01496`) gives the bound.
-/

@[expose] public section

open Complex Real Set MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V210 MockTheta.N60

/-- `Σ_{j<J} |β_j|r^j ≤ K(J + eJ²)` if `|β_j| ≤ K·j!·R^{−j}` and `J·r ≤ eR`, `R = 0.385`. -/
lemma n71_f3_sum_norm_le {K : ℝ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j)
    {J : ℕ} {r : ℝ} (hr : 0 ≤ r) (hz : J * r ≤ Real.exp 1 * 0.385) :
    ∑ j ∈ Finset.range J, ‖V190.bP j‖ * r ^ j ≤ K * (J + Real.exp 1 * J ^ 2) := by
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hterm : ∀ j ∈ Finset.range J, ‖V190.bP j‖ * r ^ j ≤ K * (1 + Real.exp 1 * J) := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
    have h1 : ‖V190.bP j‖ * r ^ j ≤ K * ((j.factorial : ℝ) * (r / 0.385) ^ j) := by
      calc ‖V190.bP j‖ * r ^ j ≤ K * j.factorial * (1 / 0.385) ^ j * r ^ j := by
            gcongr; exact hK j
        _ = K * ((j.factorial : ℝ) * (r / 0.385) ^ j) := by rw [div_pow, div_pow, one_pow]; ring
    have h0 : 0 ≤ K * (Real.exp 1 * J) := by positivity
    rcases Nat.eq_zero_or_pos j with h | hj1
    · subst h; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h1; linarith
    · have hjy : (j : ℝ) * (r / 0.385) ≤ Real.exp 1 := by
        rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]
        nlinarith
      have h2 := n71_f_fact_pow_le hj1 (by positivity) hjy
      have h3 : √(j : ℝ) ≤ J := by
        have : (j : ℝ) ≤ J := by linarith
        refine (Real.sqrt_le_sqrt this).trans ?_
        have hJ1 : (1 : ℝ) ≤ J := by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          linarith
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      calc ‖V190.bP j‖ * r ^ j ≤ K * ((j.factorial : ℝ) * (r / 0.385) ^ j) := h1
        _ ≤ K * (Real.exp 1 * √j) := by gcongr
        _ ≤ K * (Real.exp 1 * J) := by gcongr
        _ ≤ K * (1 + Real.exp 1 * J) := by linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- `Σ_{j<J(n)} |β_j|(√65·t)^j ≤ K(1 + e)t^{−2}` (`t = t_n ≤ 1`). -/
lemma n71_f3_sum_norm_le_t {K : ℝ}
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j)
    {n : ℕ} (hn : 1 ≤ n) (ht1 : n71_f_t n ≤ 1) :
    ∑ j ∈ Finset.range (n71_f_J n), ‖V190.bP j‖ * (√65 * n71_f_t n) ^ j ≤
      K * (1 + Real.exp 1) * (1 / n71_f_t n) ^ 2 := by
  have ht := n71_f_t_pos hn
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hJ := n71_f_J_le hn
  have hJz : (n71_f_J n : ℝ) * (√65 * n71_f_t n) ≤ Real.exp 1 * 0.385 := by
    calc (n71_f_J n : ℝ) * (√65 * n71_f_t n) ≤ √Vcl / 8 / n71_f_t n * (√65 * n71_f_t n) := by
          gcongr
      _ = √Vcl / 8 * √65 := by field_simp
      _ ≤ _ := n71_f_kappa_r
  refine (n71_f3_sum_norm_le hK (by positivity) hJz).trans ?_
  have hJt : (n71_f_J n : ℝ) ≤ 1 / n71_f_t n := by
    refine hJ.trans ?_
    gcongr
    linarith [sqrtV_le']
  have h1t : 1 ≤ 1 / n71_f_t n := by rw [le_div_iff₀ ht]; linarith
  have hJ2 : (n71_f_J n : ℝ) ^ 2 ≤ (1 / n71_f_t n) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJt 2
  have hJ1 : (n71_f_J n : ℝ) ≤ (1 / n71_f_t n) ^ 2 := hJt.trans (by nlinarith)
  calc K * ((n71_f_J n : ℝ) + Real.exp 1 * (n71_f_J n : ℝ) ^ 2)
      ≤ K * ((1 / n71_f_t n) ^ 2 + Real.exp 1 * (1 / n71_f_t n) ^ 2) := by gcongr
    _ = K * (1 + Real.exp 1) * (1 / n71_f_t n) ^ 2 := by ring

/-- `|e^{A/τ+nτ}τ^{j−1/2}| ≤ r^j·e^E/√t` if `t ≤ |τ| ≤ r·e^s` and `Re(A/τ) + n·Re τ + js ≤ E`. -/
lemma n71_f3_pt (A : ℂ) (n : ℝ) (j : ℕ) {τ : ℂ} {t r s E : ℝ} (hτ : τ ≠ 0) (ht : 0 < t)
    (h1 : t ≤ ‖τ‖) (hr : 0 ≤ r) (h2 : ‖τ‖ ≤ r * Real.exp s)
    (hE : (A / τ).re + n * τ.re + j * s ≤ E) :
    ‖n60d_g A n j τ‖ ≤ r ^ j * Real.exp E / √t := by
  rw [n60d_norm_g _ _ _ hτ]
  have h3 := n60d_rpow_le j ht h1 h2
  have e : (r * Real.exp s) ^ j = r ^ j * Real.exp (j * s) := by
    rw [mul_pow, Real.exp_nat_mul]
  calc _ ≤ Real.exp ((A / τ).re + n * τ.re) * ((r * Real.exp s) ^ j / √t) := by gcongr
    _ = r ^ j * Real.exp ((A / τ).re + n * τ.re + j * s) / √t := by
        rw [e, Real.exp_add (_ + _)]; ring
    _ ≤ _ := by gcongr

/-- `u + c ≤ c·e^{u/c}` (`c > 0`). -/
lemma n71_f3_lin_exp {c u : ℝ} (hc : 0 < c) : u + c ≤ c * Real.exp (u / c) := by
  have h := Real.add_one_le_exp (u / c)
  have e : c * (u / c + 1) = u + c := by field_simp
  nlinarith

/-- `nx + 4Vt/(x² + 64t²) ≤ nt + 4V/(65t)` for `x ≤ t`, `nt² = V/16`. -/
lemma n71_f3_upper_expo {t x n : ℝ} (ht : 0 < t) (hn : n * t ^ 2 = Vcl / 16)
    (hx : x ≤ t) :
    n * x + Vcl * (8 * t) / (2 * (x ^ 2 + (8 * t) ^ 2)) ≤ n * t + 4 * Vcl / (65 * t) := by
  have hV : 0 < Vcl := n71_f_Vpos
  have hD : 0 < x ^ 2 + (8 * t) ^ 2 := by positivity
  have hn' : n = Vcl / (16 * t ^ 2) := by field_simp; linarith
  have e : n * t + 4 * Vcl / (65 * t) -
      (n * x + Vcl * (8 * t) / (2 * (x ^ 2 + (8 * t) ^ 2))) =
      Vcl * (t - x) * (65 * (x ^ 2 + (8 * t) ^ 2) - 64 * t * (t + x)) /
        (1040 * t ^ 2 * (x ^ 2 + (8 * t) ^ 2)) := by
    rw [hn']; field_simp; ring
  have : 0 ≤ Vcl * (t - x) * (65 * (x ^ 2 + (8 * t) ^ 2) - 64 * t * (t + x)) /
      (1040 * t ^ 2 * (x ^ 2 + (8 * t) ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg hV.le (by linarith)) (by nlinarith)) (by positivity)
  linarith

/-- The exponent `E = nt + 4V/(65t)` of the bound. -/
def n71_f3_E (n : ℕ) : ℝ := n * n71_f_t n + 4 * Vcl / (65 * n71_f_t n)

/-- `E ≤ 0.1259/t`: `E = (V/16 + 4V/65)/t` and `V ≤ 1.01496`. -/
lemma n71_f3_E_le {n : ℕ} (hn : 1 ≤ n) : n71_f3_E n ≤ 0.1259 / n71_f_t n := by
  have ht := n71_f_t_pos hn
  have e : n71_f3_E n = Vcl * (1 / 16 + 4 / 65) / n71_f_t n := by
    rw [n71_f3_E, n71_f_nt hn]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by nlinarith [Vcl_le']) ht.le

set_option maxHeartbeats 1600000 in
-- one long proof with three contour pieces, as `N60.n60d_p199_b`
/-- One term `j ≤ J(n)`: `|(t/2π)∫_0^8 e^{A₁/τ+nτ}τ^{j−1/2}dσ − 𝔅^{½}_j(A₁, n)| ≤
(2π)^{−1}(2e + 1)(√65·t)^j·e^E/√t`, `τ = t(1 + iσ)`, `t = t_n ≤ 1`, `n ≥ 2`. -/
lemma n71_f3_one {n : ℕ} (hn : 2 ≤ n) (ht1 : n71_f_t n ≤ 1) {j : ℕ} (hj : j ≤ n71_f_J n) :
    ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((n71_f_t n : ℂ) * (1 + σ * I))) -
      n60d_B AV n j‖ ≤
      (2 * π)⁻¹ * (2 * Real.exp 1 + 1) *
        ((√65 * n71_f_t n) ^ j * Real.exp (n71_f3_E n) / √(n71_f_t n)) := by
  have hn1 : 1 ≤ n := by omega
  have hV : 0 < Vcl := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set t := n71_f_t n with htdef
  have ht : 0 < t := n71_f_t_pos hn1
  have htn : (n : ℝ) * t ^ 2 = Vcl / 16 := n71_f_t_sq hn1
  set Et := n71_f3_E n with hEtdef
  have hEt : Et = n * t + 4 * Vcl / (65 * t) := rfl
  have hntE : (n : ℝ) * t ≤ Et := by
    rw [hEt]; have : 0 ≤ 4 * Vcl / (65 * t) := by positivity
    linarith
  have hnt0 : 0 ≤ (n : ℝ) * t := by positivity
  have h65 : (8 : ℝ) ≤ √65 := Real.le_sqrt_of_sq_le (by norm_num)
  -- `n − j/(4t) ≥ 1`
  have hjt : (j : ℝ) / (4 * t) ≤ n / 2 := by
    have h1 : (j : ℝ) ≤ √Vcl / 8 / t := (Nat.cast_le.2 hj).trans (n71_f_J_le hn1)
    have h2 : √Vcl ≤ Vcl := by
      rw [Real.sqrt_le_left hV.le]; nlinarith [Vcl_ge]
    have h3 : (j : ℝ) * t ≤ √Vcl / 8 := by rwa [le_div_iff₀ ht] at h1
    have h4 : (j : ℝ) * t ≤ 2 * n * t * t := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have := le_of_mul_le_mul_right (a := t) (b := (j : ℝ)) (c := 2 * n * t) (by linarith) ht
    linarith
  have hl4 : 1 ≤ (n : ℝ) - j / (4 * t) := by linarith
  have hl8 : 1 ≤ (n : ℝ) - j / (8 * t) := by
    have : (j : ℝ) / (8 * t) ≤ j / (4 * t) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    linarith
  -- part (a)
  have ha := n60d_p199_a AV (n := n) hn0 ht ht (by positivity : 0 < 8 * t) j
  set g : ℂ → ℂ := n60d_g AV n j
  have hcv := n60d_continuous_g_vert AV n j ht
  have hvi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ ↦ g (t + y * I) * I) volume a b :=
    fun a b ↦ (hcv.mul continuous_const).intervalIntegrable a b
  set lo := ∫ x in Iic t, g (x - t * I)
  set up := ∫ x in Iic t, g (x + (8 * t : ℝ) * I)
  set vm := ∫ y in (-t)..0, g (t + y * I) * I
  set S := ∫ σ in (0 : ℝ)..8, g ((t : ℂ) * (1 + σ * I))
  have hsub : ∫ y in (0 : ℝ)..(8 * t), g (t + y * I) * I = t * I * S := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 8)
      (fun y : ℝ ↦ g (t + y * I) * I) ht.ne'
    rw [mul_zero, mul_comm t 8] at h
    have e : ∀ σ : ℝ, g (t + ((t * σ : ℝ) : ℂ) * I) * I = g ((t : ℂ) * (1 + σ * I)) * I :=
      fun σ ↦ by congr 2; push_cast; ring
    simp only [e, intervalIntegral.integral_mul_const] at h
    rw [Complex.real_smul] at h
    push_cast at h
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [intervalIntegral.integral_mul_const]
    have h2 : (∫ y in (0 : ℝ)..(8 * t), g (t + y * I)) * I = t * (S * I) := by
      simp only [S]; rw [h, ← mul_assoc, mul_inv_cancel₀ ht', one_mul]
    rw [h2]; ring
  have hH : n60d_H AV n j t t (8 * t) = lo + (vm + t * I * S) - up := by
    rw [n60d_H, ← intervalIntegral.integral_add_adjacent_intervals (hvi _ 0) (hvi 0 _), hsub]
  have hdiff : ((t / (2 * π) : ℝ) : ℂ) * S - n60d_B AV n j =
      -((2 * π * I)⁻¹ * (lo + vm - up)) := by
    rw [← ha, hH]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  set K : ℝ := (√65 * t) ^ j * Real.exp Et / √t
  have hK0 : 0 ≤ K := by positivity
  have hr0 : 0 ≤ √65 * t := by positivity
  have hconv : ∀ y : ℝ, (√65 * t) ^ j * Real.exp (Et + y) / √t = K * Real.exp y := by
    intro y; simp only [K]; rw [Real.exp_add]; ring
  -- the lower ray
  have hlo : ‖lo‖ ≤ K * Real.exp t := by
    refine n60d_ray_le fun y hy ↦ ?_
    have hτ : (y : ℂ) - t * I = y + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have hne : (y : ℂ) - t * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have h1 : t ≤ ‖(y : ℂ) - t * I‖ := by
      have h := Complex.abs_im_le_norm ((y : ℂ) - t * I)
      have him : ((y : ℂ) - t * I).im = -t := by simp
      rwa [him, abs_neg, abs_of_pos ht] at h
    have h2 : ‖(y : ℂ) - t * I‖ ≤ |y| + t := by
      refine (norm_sub_le _ _).trans ?_; simp [abs_of_pos ht]
    have hre : (AV / ((y : ℂ) - t * I)).re ≤ 0 := by
      rw [hτ, n60d_re_AV_div]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hτre : ((y : ℂ) - t * I).re = y := by simp
    rw [← hconv]
    rcases le_total y 0 with hy0 | hy0
    · refine n71_f3_pt AV n j (s := -y / (4 * t)) hne ht h1 hr0 ?_ ?_
      · rw [abs_of_nonpos hy0] at h2
        have := n71_f3_lin_exp (u := -y) (by positivity : 0 < 4 * t)
        have he : 0 ≤ Real.exp (-y / (4 * t)) := (Real.exp_pos _).le
        nlinarith
      · rw [hτre]
        have e : (j : ℝ) * (-y / (4 * t)) = -((j : ℝ) / (4 * t)) * y := by ring
        rw [e]
        have : ((n : ℝ) - j / (4 * t) - 1) * y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
        nlinarith
    · refine n71_f3_pt AV n j (s := 0) hne ht h1 hr0 ?_ ?_
      · rw [abs_of_nonneg hy0] at h2
        rw [Real.exp_zero, mul_one]; nlinarith
      · rw [hτre, mul_zero, add_zero]
        have : (n : ℝ) * y ≤ n * t := by nlinarith
        linarith
  -- the upper ray
  have hup : ‖up‖ ≤ K * Real.exp t := by
    refine n60d_ray_le fun y hy ↦ ?_
    have hne : (y : ℂ) + (8 * t : ℝ) * I ≠ 0 := fun h ↦ by
      have h' := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        zero_im] at h'
      linarith
    have him : ((y : ℂ) + (8 * t : ℝ) * I).im = 8 * t := by simp
    have h1 : t ≤ ‖(y : ℂ) + (8 * t : ℝ) * I‖ := by
      have := Complex.abs_im_le_norm ((y : ℂ) + (8 * t : ℝ) * I)
      rw [him, abs_of_pos (by positivity : 0 < 8 * t)] at this; linarith
    have hτre : ((y : ℂ) + (8 * t : ℝ) * I).re = y := by simp
    have hre : (AV / ((y : ℂ) + (8 * t : ℝ) * I)).re =
        Vcl * (8 * t) / (2 * (y ^ 2 + (8 * t) ^ 2)) := n60d_re_AV_div _ _
    rw [← hconv]
    rcases le_total y 0 with hy0 | hy0
    · refine n71_f3_pt AV n j (s := -y / (8 * t)) hne ht h1 hr0 ?_ ?_
      · have h2 : ‖(y : ℂ) + (8 * t : ℝ) * I‖ ≤ -y + 8 * t := by
          refine (norm_add_le _ _).trans ?_
          simp only [Complex.norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs]
          rw [abs_of_nonpos hy0, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := n71_f3_lin_exp (u := -y) (by positivity : 0 < 8 * t)
        have he : 0 ≤ Real.exp (-y / (8 * t)) := (Real.exp_pos _).le
        nlinarith
      · rw [hτre, hre]
        have hre2 : Vcl * (8 * t) / (2 * (y ^ 2 + (8 * t) ^ 2)) ≤ n * t := by
          rw [div_le_iff₀ (by positivity)]
          have e : (n : ℝ) * t * (2 * (y ^ 2 + (8 * t) ^ 2)) = 2 * n * t * y ^ 2 + 8 * Vcl * t := by
            linear_combination (128 * t) * htn
          rw [e]; nlinarith [sq_nonneg y]
        have e : (j : ℝ) * (-y / (8 * t)) = -((j : ℝ) / (8 * t)) * y := by ring
        rw [e]
        have : ((n : ℝ) - j / (8 * t) - 1) * y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0
        nlinarith
    · refine n71_f3_pt AV n j (s := 0) hne ht h1 hr0 ?_ ?_
      · rw [Real.exp_zero, mul_one, Complex.norm_add_mul_I, Real.sqrt_le_left hr0]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 65 by norm_num)]
      · rw [hτre, hre, mul_zero, add_zero]
        have := n71_f3_upper_expo ht htn hy
        rw [hEt]; linarith
  -- the segment from `t − it` to `t`
  have hvm : ‖vm‖ ≤ K * t := by
    have hb : ∀ y ∈ Ι (-t) 0, ‖g (t + y * I) * I‖ ≤ K := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hne : (t : ℂ) + y * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [norm_mul, norm_I, mul_one]
      have h1 : t ≤ ‖(t : ℂ) + y * I‖ := by
        have := Complex.re_le_norm ((t : ℂ) + y * I); simpa using this
      have h2 : ‖(t : ℂ) + y * I‖ ≤ 2 * t := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_real, norm_eq_abs, Complex.norm_mul, norm_I, mul_one]
        rw [abs_of_pos ht, abs_of_nonpos hy.2]; linarith [hy.1]
      have hre : (AV / ((t : ℂ) + y * I)).re ≤ 0 := by
        rw [n60d_re_AV_div]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hy.2]) (by positivity)
      have hτre : ((t : ℂ) + y * I).re = t := by simp
      refine n71_f3_pt AV n j (s := 0) hne ht h1 hr0 ?_ ?_
      · rw [Real.exp_zero, mul_one]; nlinarith
      · rw [hτre, mul_zero, add_zero]; linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [show (0 : ℝ) - -t = t by ring, abs_of_pos ht]
  -- assembling
  rw [hdiff, norm_neg, norm_mul, norm_inv]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  have het : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
  have hsum : ‖lo + vm - up‖ ≤ (2 * Real.exp 1 + 1) * K := by
    have hn1 : ‖lo + vm - up‖ ≤ ‖lo‖ + ‖vm‖ + ‖up‖ := by
      have := norm_sub_le (lo + vm) up; have := norm_add_le lo vm; linarith
    refine hn1.trans ?_
    have : K * Real.exp t ≤ K * Real.exp 1 := by gcongr
    have : K * t ≤ K * 1 := by gcongr
    nlinarith
  calc (2 * π)⁻¹ * ‖lo + vm - up‖ ≤ (2 * π)⁻¹ * ((2 * Real.exp 1 + 1) * K) := by gcongr
    _ = _ := by ring

/-- **The cut segment completed to a Hankel contour**, uniformly in the cut `J = J(n)`:
`|(t/2π)Σ_{j<J} β_j∫_0^8 e^{A₁/τ+nτ}τ^{j−1/2}dσ − Σ_{j<J} β_j𝔅^{½}_j(A₁, n)| ≤
C·t^{−k}·e^{0.1259/t}`, `τ = t(1 + iσ)`, `t = t_n`, `J = J(n) = ⌊√n/2⌋`, `A₁ = iV/2`.

Scope: the coefficient hypothesis is `|β_j| ≤ K·j!·0.385^{−j}` (Lemma P271 (a) of v218); the
contour is the three-piece contour of `N60.n60d_p199_a` with `a = b = t`, `c = 8t`, instead of
the arcs of v218 §5; the constants are `C = K(1 + e)(2e + 1)/(2π)`, `k = 3`, `N = 2`, and the
exponent `0.1259/t` comes from `E = (V/16 + 4V/65)/t = 0.125892/t`. -/
theorem n71_f3_hankel {K : ℝ}
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n), V190.bP j *
          (∫ σ in (0 : ℝ)..8, N60.n60d_g AV n j ((n71_f_t n : ℂ) * (1 + σ * I))) -
        ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * N60.n60d_B AV n j‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1259 / n71_f_t n) := by
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  refine ⟨(2 * π)⁻¹ * (2 * Real.exp 1 + 1) * (K * (1 + Real.exp 1)), 3, 2, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  set t := n71_f_t n with htdef
  have ht : 0 < t := n71_f_t_pos hn1
  have ht1 : t ≤ 1 := n71_f_t_le one_pos (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [Vcl_le])
  set c : ℝ := (2 * π)⁻¹ * (2 * Real.exp 1 + 1)
  have hc : 0 ≤ c := by positivity
  set X : ℝ := Real.exp (n71_f3_E n) / √t
  have e : ((t / (2 * π) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n), V190.bP j *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) -
      ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j =
      ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * (((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) - n60d_B AV n j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  have hterm : ∀ j ∈ Finset.range (n71_f_J n),
      ‖V190.bP j * (((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) - n60d_B AV n j)‖ ≤
      c * X * (‖V190.bP j‖ * (√65 * t) ^ j) := by
    intro j hj
    rw [norm_mul]
    have h := n71_f3_one hn ht1 (Finset.mem_range.1 hj).le
    calc ‖V190.bP j‖ * _ ≤ ‖V190.bP j‖ * (c * ((√65 * t) ^ j * Real.exp (n71_f3_E n) / √t)) :=
          by gcongr
      _ = c * X * (‖V190.bP j‖ * (√65 * t) ^ j) := by simp only [X]; ring
  have hS := n71_f3_sum_norm_le_t hK hn1 ht1
  have hX : X ≤ (1 / t) * Real.exp (0.1259 / t) := by
    have h1 : t ≤ √t := by rw [Real.le_sqrt' ht]; nlinarith
    have h2 : 1 / √t ≤ 1 / t := one_div_le_one_div_of_le ht h1
    have h3 := Real.exp_le_exp.2 (n71_f3_E_le hn1)
    calc X = Real.exp (n71_f3_E n) * (1 / √t) := by simp only [X]; ring
      _ ≤ Real.exp (0.1259 / t) * (1 / t) := by gcongr
      _ = _ := by ring
  have hX0 : 0 ≤ X := by positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  calc c * X * ∑ j ∈ Finset.range (n71_f_J n), ‖V190.bP j‖ * (√65 * t) ^ j
      ≤ c * ((1 / t) * Real.exp (0.1259 / t)) * (K * (1 + Real.exp 1) * (1 / t) ^ 2) := by
        gcongr
    _ = _ := by simp only [c]; ring

end MockTheta.N71
