module

public import MockTheta.N60DCauchy
public import MockTheta.N60DP199
import Mathlib.Tactic

/-!
# The circle for `c(n)` (v192, proof of Theorem 201)

Cauchy's formula `c(n) = (1/2π)∫θ₄(q)𝒪(q)q^{−n}dθ` (`n60d_c_eq_integral`) on `|q| = e^{−t}`,
`t = t_n`, is split as in Theorem 195 into the arc at `q = 1` (`|θ| ≤ λt`), the arc at `q = −1`
(`|θ − π| ≤ λt`) and the rest.

* The rest: `|θ₄(q)| ≤ θ₃(e^{−t}) ≤ 8t^{−1/2}` and Lemma P186 (c) give `O(e^{0.92√n})`
  (`n60d_rest_bound`).
* The arc at `q = 1`: Lemma P198 gives `|θ₄(e^{−τ})| ≤ 3|π/τ|^{1/2}e^{−π²/(4t(1+σ²))}`, and the
  bound (★) of Lemma P189 with `Re(Φ(v)/τ) ≤ (π²/12 + V|σ|/2)/(t(1 + σ²)) − v²/16` gives
  `|g₁(τ)| ≤ Ct^{−2}e^{(π²/12 + V|σ|/2)/(t(1+σ²))}`; since `−π²/6 + V|σ|/2 ≤ 0.1(1 + σ²)`, the
  arc is `O(t^{−3/2}e^{(V/4 + 0.1)/t}) = O(e^{0.71√(Vn)})` (`n60d_arc_one_bound`). The text's
  bounds `0.482`, `0.305` of Lemma P187 (d) are not needed.
* The arc at `q = −1` is `2π(−1)ⁿRe[(t/2π)(1 + i)∫_{−λ}^{λ}θ₃(e^{−τ})g_i(τ)e^{nτ}dσ]`
  (`n60d_arc_minus`), by `θ₄(−q) = θ₃(q)`, `g₁(τ − πi) = 𝒪(−e^{−τ})` and conjugation.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N60

open MockTheta.V189 MockTheta.V210

/-! ### `θ₃` and `θ₄` on the circle -/

lemma n60d_norm_pow_neg (t θ : ℝ) (m : ℕ) :
    ‖(-cexp (-((t : ℂ) - θ * I))) ^ m‖ = ‖cexp (-(t : ℂ)) ^ m‖ := by
  simp only [norm_pow, norm_neg, Complex.norm_exp]; congr 2; simp

lemma n60d_norm_theta3_real {t : ℝ} (ht : 0 < t) :
    ∑' k : ℤ, ‖cexp (-(t : ℂ)) ^ k.natAbs ^ 2‖ = ‖N14.n14_phi (cexp (-(t : ℂ)))‖ := by
  have e : ∀ k : ℤ, cexp (-(t : ℂ)) ^ k.natAbs ^ 2 = ((‖cexp (-(t : ℂ)) ^ k.natAbs ^ 2‖ : ℝ) : ℂ) :=
    fun k ↦ by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  rw [N14.n14_phi]
  conv_rhs => rw [tsum_congr e, ← Complex.ofReal_tsum]
  rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]

/-- `θ₃(e^{−t}) ≤ 8t^{−1/2}` for `0 < t ≤ 1` (Lemma P198). -/
lemma n60d_theta3_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖N14.n14_phi (cexp (-(t : ℂ)))‖ ≤ 8 / √t := by
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hy : 1 ≤ (1 / (t : ℂ)).re := by
    rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [le_div_iff₀ ht]; linarith
  obtain ⟨-, -, hP, -⟩ := N26.n26_lemmaP198 hτ
  obtain ⟨⟨ϑ, h3, hϑ⟩, -⟩ := hP hy
  rw [h3, norm_mul]
  have hp : ‖((π : ℂ) / t) ^ (1 / 2 : ℂ)‖ = √(π / t) := by
    rw [show (π : ℂ) / t = ((π / t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [hp]
  have hϑ1 : ‖1 + ϑ‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    have : Real.exp (-(π ^ 2 * (1 / (t : ℂ)).re)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    simp only [norm_one]; linarith
  have hsπ : √π ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rw [Real.sqrt_div' _ ht.le]
  calc √π / √t * ‖1 + ϑ‖ ≤ 2 / √t * 4 := by gcongr
    _ = 8 / √t := by ring

/-- `|θ₄(q)| ≤ θ₃(|q|) ≤ 8t^{−1/2}` on `|q| = e^{−t}`, `0 < t ≤ 1`. -/
lemma n60d_theta4_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (θ : ℝ) :
    ‖N14.n14_phi (-cexp (-((t : ℂ) - θ * I)))‖ ≤ 8 / √t := by
  have hs := (N26.n26_p198_summable_phi (τ := (t : ℂ)) (by simpa using ht)).1.norm
  have hs' : Summable fun k : ℤ ↦ ‖(-cexp (-((t : ℂ) - θ * I))) ^ k.natAbs ^ 2‖ :=
    hs.congr fun k ↦ (n60d_norm_pow_neg t θ _).symm
  rw [N14.n14_phi]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  simp_rw [n60d_norm_pow_neg]
  rw [n60d_norm_theta3_real ht]
  exact n60d_theta3_le ht ht1

/-- `θ₄(e^{−τ}) = jacobiTheta₂(½, iτ/π)` is continuous on the line `Re τ = t`. -/
lemma n60d_continuous_theta4 {t : ℝ} (ht : 0 < t) :
    Continuous fun θ : ℝ ↦ N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) := by
  simp_rw [N26.n26_p198_phi_neg_eq]
  refine continuous_iff_continuousAt.2 fun θ ↦ ?_
  have him : 0 < (I * ((t : ℂ) - θ * I) / π).im := N26.n26_p198_im_pos_left (by simpa using ht)
  exact (differentiableAt_jacobiTheta₂_snd (1 / 2) him).continuousAt.comp
    (f := fun θ : ℝ ↦ I * ((t : ℂ) - θ * I) / π) (by fun_prop)

/-! ### The integrand and the four pieces -/

/-- The integrand of Cauchy's formula for `c(n)`: `θ₄(q)𝒪(q)q^{−n}`, `q = e^{−t+iθ}`. -/
def n60d_F (t : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * cI t n θ

lemma n60d_continuous_F {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (n60d_F t n) :=
  (n60d_continuous_theta4 ht).mul (continuous_cI ht n)

lemma n60d_norm_F_le {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (n : ℕ) {θ : ℝ}
    (h1 : √15 * t ≤ |θ|) (h2 : |θ| ≤ π - √15 * t) :
    ‖n60d_F t n θ‖ ≤ 8 / √t * (Brest t * Real.exp (n * t)) := by
  rw [n60d_F, norm_mul]
  exact mul_le_mul (n60d_theta4_le ht (by linarith) θ) (norm_cI_le ht ht4 n h1 h2)
    (norm_nonneg _) (by positivity)

lemma n60d_norm_F_le_two {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (n : ℕ) {θ : ℝ}
    (h1 : √15 * t ≤ |θ - 2 * π|) (h2 : |θ - 2 * π| ≤ π - √15 * t) :
    ‖n60d_F t n θ‖ ≤ 8 / √t * (Brest t * Real.exp (n * t)) := by
  rw [n60d_F, norm_mul]
  exact mul_le_mul (n60d_theta4_le ht (by linarith) θ) (norm_cI_le' ht ht4 n h1 h2)
    (norm_nonneg _) (by positivity)

/-- The arcs at `q = ±1` and the rest: `c(n) = (1/2π)(A₊ + A₋) + R`, `|R| ≤ 8t^{−1/2}B(t)e^{nt}`. -/
lemma n60d_split {n : ℕ} {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (htπ : 2 * √15 * t ≤ π) :
    ‖(N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * ((∫ θ in (-(lamB * t))..(lamB * t), n60d_F t n θ) +
        ∫ θ in (π - lamB * t)..(π + lamB * t), n60d_F t n θ)‖ ≤
      8 / √t * (Brest t * Real.exp (n * t)) := by
  have hl : lamB = √15 := rfl
  have hc := n60d_c_eq_integral ht (-(lamB * t)) n
  have hi : ∀ a b, IntervalIntegrable (n60d_F t n) volume a b := fun a b ↦
    (n60d_continuous_F ht n).intervalIntegrable a b
  have hsplit : ∫ θ in (-(lamB * t))..(-(lamB * t)) + 2 * π, n60d_F t n θ =
      (∫ θ in (-(lamB * t))..(lamB * t), n60d_F t n θ) +
      (∫ θ in (lamB * t)..(π - lamB * t), n60d_F t n θ) +
      (∫ θ in (π - lamB * t)..(π + lamB * t), n60d_F t n θ) +
      (∫ θ in (π + lamB * t)..(-(lamB * t)) + 2 * π, n60d_F t n θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hF : (∫ θ in (-(lamB * t))..(-(lamB * t)) + 2 * π,
      N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * gc 1 ((t : ℂ) - θ * I) *
        cexp (n * ((t : ℂ) - θ * I))) =
      ∫ θ in (-(lamB * t))..(-(lamB * t)) + 2 * π, n60d_F t n θ := by
    simp only [n60d_F, cI, mul_assoc]
  rw [hF, hsplit] at hc
  set P2 := ∫ θ in (lamB * t)..(π - lamB * t), n60d_F t n θ
  set P4 := ∫ θ in (π + lamB * t)..(-(lamB * t)) + 2 * π, n60d_F t n θ
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have he : (N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * ((∫ θ in (-(lamB * t))..(lamB * t),
      n60d_F t n θ) + ∫ θ in (π - lamB * t)..(π + lamB * t), n60d_F t n θ) =
      (2 * π : ℂ)⁻¹ * (P2 + P4) := by
    rw [hc]; push_cast; field_simp; ring
  have hl0 : 0 ≤ lamB * t := by rw [hl]; positivity
  have hlt : lamB * t ≤ π - lamB * t := by rw [hl]; linarith
  have hB : ∀ θ ∈ Ι (lamB * t) (π - lamB * t),
      ‖n60d_F t n θ‖ ≤ 8 / √t * (Brest t * Real.exp (n * t)) := by
    intro θ hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have h0 : 0 ≤ θ := by linarith [hθ.1]
    exact n60d_norm_F_le ht ht4 n (by rw [abs_of_nonneg h0, ← hl]; linarith [hθ.1])
      (by rw [abs_of_nonneg h0, ← hl]; linarith [hθ.2])
  have hB' : ∀ θ ∈ Ι (π + lamB * t) (-(lamB * t) + 2 * π),
      ‖n60d_F t n θ‖ ≤ 8 / √t * (Brest t * Real.exp (n * t)) := by
    intro θ hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have h0 : θ - 2 * π ≤ 0 := by linarith [hθ.2]
    exact n60d_norm_F_le_two ht ht4 n (by rw [abs_of_nonpos h0, ← hl]; linarith [hθ.2])
      (by rw [abs_of_nonpos h0, ← hl]; linarith [hθ.1])
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hB
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const hB'
  rw [abs_of_nonneg (by linarith)] at h2 h4
  rw [he, norm_mul, norm_inv]
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hn2]
  have hBp : 0 ≤ 8 / √t * (Brest t * Real.exp (n * t)) := by unfold Brest; positivity
  calc (2 * π)⁻¹ * ‖P2 + P4‖ ≤ (2 * π)⁻¹ * (‖P2‖ + ‖P4‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (2 * π)⁻¹ * (8 / √t * (Brest t * Real.exp (n * t)) * (π - lamB * t - lamB * t) +
        8 / √t * (Brest t * Real.exp (n * t)) * (-(lamB * t) + 2 * π - (π + lamB * t))) := by
        gcongr
    _ ≤ (2 * π)⁻¹ * (8 / √t * (Brest t * Real.exp (n * t)) * (2 * π)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hBp hl0]) (by positivity)
    _ = _ := by field_simp

/-! ### The rest -/

/-- The rest is `O(e^{0.92√n})`. -/
lemma n60d_rest_bound {n : ℕ} (hn : (1e60 : ℝ) ≤ n) :
    8 / √(tn Vcl n) * (Brest (tn Vcl n) * Real.exp (n * tn Vcl n)) ≤
      16 * Real.exp (0.92 * √(n : ℝ)) := by
  have hV0 : 0 < Vcl := by linarith [Vcl_ge]
  have hn0 : (0 : ℝ) < n := by linarith
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV0 hn0
  have hsq := tn_sq hV0 hn0
  have hsn := sqrt_n hV0 hn0
  have ht30 : t ≤ 1e-30 := by
    have h1 := tn_le_inv_sqrt (V := Vcl) (by linarith [Vcl_le']) hn0
    have h2 : (1e30 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by
      have : ((1e30 : ℝ)) ^ 2 = 1e60 := by norm_num
      linarith)
    calc t ≤ 1 / √n := h1
      _ ≤ 1 / 1e30 := one_div_le_one_div_of_le (by norm_num) h2
      _ = 1e-30 := by norm_num
  have hlo := lower_order ht ht30
  have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hinv : (√t)⁻¹ ≤ Real.exp (0.000025 / t) := by
    refine le_trans ?_ hlo
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hk := expo_key
  have hs1 := sqrtV_ge'
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  have hexp : π ^ 2 / (48 * t) + n * t + 0.00005 / t ≤ 0.92 * √(n : ℝ) := by
    rw [hnt, hsn]
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
      (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < t ^ 2 := by positivity
    nlinarith [mul_pos this ht]
  unfold Brest
  rw [Real.exp_add]
  calc 8 / √t * (2 * (√t)⁻¹ * (Real.exp (π ^ 2 / (48 * t)) *
        Real.exp (20 * (√t)⁻¹ * Real.log (1 / t))) * Real.exp (n * t))
      = 16 * (√t)⁻¹ * ((√t)⁻¹ * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t))) *
          (Real.exp (π ^ 2 / (48 * t)) * Real.exp (n * t)) := by ring
    _ ≤ 16 * Real.exp (0.000025 / t) * Real.exp (0.000025 / t) *
          (Real.exp (π ^ 2 / (48 * t)) * Real.exp (n * t)) := by gcongr
    _ = 16 * Real.exp (π ^ 2 / (48 * t) + n * t + 0.00005 / t) := by
        rw [mul_assoc 16, ← Real.exp_add, Real.exp_add (π ^ 2 / (48 * t) + n * t),
          Real.exp_add (π ^ 2 / (48 * t))]
        ring_nf
    _ ≤ 16 * Real.exp (0.92 * √(n : ℝ)) := by gcongr

/-! ### The arc at `q = 1` -/

lemma n60d_norm_sqrt_pi_div {τ : ℂ} {t : ℝ} (ht : 0 < t) (htτ : t ≤ ‖τ‖) :
    ‖((π : ℂ) / τ) ^ (1 / 2 : ℂ)‖ ≤ √(π / t) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real, norm_div,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le ht htτ)

/-- `|g₁(τ)| ≤ Ct^{−2}e^{(π²/12 + V|σ|/2)/(t(1+σ²))}` on the sector, from the bound (★). -/
lemma n60d_g1_bound : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 16 → |σ| ≤ √15 →
    ‖gc 1 (t * (1 + σ * I))‖ ≤
      C / t ^ 2 * Real.exp ((π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2))) := by
  obtain ⟨C, hC⟩ := star_bound (κ := 1 / 16) (K := 0) (by norm_num)
  refine ⟨C, fun t σ ht ht16 hσ ↦ ?_⟩
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := sq_abs σ ▸ pow_le_pow_left₀ (abs_nonneg σ) hσ 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have e : (π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2)) =
      (π ^ 2 / 12 + Vcl * |σ| / 2) / (1 + σ ^ 2) / t := by field_simp
  rw [e]
  refine hC 1 t σ _ (by simp) ht (by linarith) hσ fun v ↦ ?_
  rw [one_mul]
  change ((V210.Phi (v : ℂ)) / _).re ≤ _
  rw [re_div_sector _ ht]
  obtain ⟨hre, him⟩ := Phi_re_im v
  rw [hre, him]
  have hc := Cc2_le v
  have hcl := abs_Cl2_le v
  rw [← Vcl_eq] at hcl
  have hσc : σ * (Cl2 v / 2) ≤ Vcl * |σ| / 2 := by
    have := abs_mul σ (Cl2 v)
    have h1 : σ * Cl2 v ≤ |σ * Cl2 v| := le_abs_self _
    rw [this] at h1
    have h2 : |σ| * |Cl2 v| ≤ |σ| * Vcl := mul_le_mul_of_nonneg_left hcl (abs_nonneg σ)
    linarith
  have hD1 : t * (1 + σ ^ 2) ≤ 1 := by nlinarith
  have hDp : 0 < t * (1 + σ ^ 2) := by positivity
  have hnum : -v ^ 2 / 2 + Cc2 v / 2 + σ * (Cl2 v / 2) ≤
      -v ^ 2 / 2 + (π ^ 2 / 12 + Vcl * |σ| / 2) := by linarith
  have e2 : (π ^ 2 / 12 + Vcl * |σ| / 2) / (1 + σ ^ 2) / t =
      (π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2)) := by field_simp
  rw [e2]
  have h3 : (-v ^ 2 / 2 + Cc2 v / 2 + σ * (Cl2 v / 2)) / (t * (1 + σ ^ 2)) ≤
      (-v ^ 2 / 2) / (t * (1 + σ ^ 2)) + (π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2)) := by
    have := (div_le_div_iff_of_pos_right hDp).2 hnum
    rwa [add_div (-v ^ 2 / 2) (π ^ 2 / 12 + Vcl * |σ| / 2)] at this
  have h4 : (-v ^ 2 / 2) / (t * (1 + σ ^ 2)) ≤ -(1 / 16) * v ^ 2 := by
    rw [div_le_iff₀ hDp]; nlinarith [sq_nonneg v, mul_nonneg (sq_nonneg v) hDp.le]
  linarith

/-- `−π²/6 + V|σ|/2 ≤ 0.1(1 + σ²)`. -/
lemma n60d_expo_one (σ : ℝ) : -(π ^ 2 / 6) + Vcl * |σ| / 2 ≤ 0.1 * (1 + σ ^ 2) := by
  have hV := Vcl_le
  have hπ : 3.14 ≤ π := by linarith [Real.pi_gt_d2]
  have hs : |σ| ^ 2 = σ ^ 2 := sq_abs σ
  nlinarith [sq_nonneg (|σ| - 2.5625), abs_nonneg σ, mul_nonneg (abs_nonneg σ) (by linarith :
    (0 : ℝ) ≤ 1.025 - Vcl)]

/-- The integrand at `q = 1`: `|θ₄g₁e^{nτ}| ≤ Kt^{−5/2}e^{0.1/t + nt}`. -/
lemma n60d_arc_one_pt : ∃ K, 0 ≤ K ∧ ∀ (n : ℕ) (t θ : ℝ), 0 < t → t ≤ 1 / 16 →
    |θ| ≤ lamB * t → ‖n60d_F t n θ‖ ≤ K / (t ^ 2 * √t) * Real.exp (0.1 / t + n * t) := by
  obtain ⟨C, hC⟩ := n60d_g1_bound
  refine ⟨3 * √π * |C|, by positivity, fun n t θ ht ht16 hθ ↦ ?_⟩
  set σ : ℝ := -θ / t
  have hτ : (t : ℂ) - θ * I = t * (1 + σ * I) := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [σ]; push_cast; field_simp; ring_nf
  have hσ : |σ| ≤ √15 := by
    simp only [σ]; rw [abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]; exact hθ
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
  obtain ⟨-, -, hP, hy⟩ := N26.n26_lemmaP198 hre
  have hy' := hy t σ ht (by ring)
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := sq_abs σ ▸ pow_le_pow_left₀ (abs_nonneg σ) hσ 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hy1 : 1 ≤ (1 / ((t : ℂ) * (1 + σ * I))).re := by
    rw [hy', le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨-, h4⟩ := hP hy1
  have hnorm : t ≤ ‖(t : ℂ) * (1 + σ * I)‖ := by
    have := Complex.re_le_norm ((t : ℂ) * (1 + σ * I)); simpa using this
  have hs := n60d_norm_sqrt_pi_div ht hnorm
  have hg := hC t σ ht ht16 hσ
  rw [n60d_F, cI, hτ, ← mul_assoc, norm_mul, norm_mul, Complex.norm_exp]
  have hnre : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = n * t := by simp
  rw [hnre, hy'] at *
  rw [hy'] at h4
  have hex := n60d_expo_one σ
  have hE : (π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2)) - π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4
      ≤ 0.1 / t := by
    rw [show (π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2)) - π ^ 2 * (1 / (t * (1 + σ ^ 2))) /
      4 = (-(π ^ 2 / 6) + Vcl * |σ| / 2) / (1 + σ ^ 2) / t by field_simp; ring]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hD).2 hex) ht.le
  have hsq : √(π / t) = √π / √t := Real.sqrt_div' _ ht.le
  calc ‖N14.n14_phi (-cexp (-((t : ℂ) * (1 + σ * I))))‖ * ‖gc 1 ((t : ℂ) * (1 + σ * I))‖ *
        Real.exp (n * t)
      ≤ (3 * √(π / t) * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4))) *
          (|C| / t ^ 2 * Real.exp ((π ^ 2 / 12 + Vcl * |σ| / 2) / (t * (1 + σ ^ 2)))) *
          Real.exp (n * t) := by
        gcongr
        · exact h4.trans (by gcongr)
        · exact hg.trans (by gcongr; exact le_abs_self C)
    _ = 3 * √π * |C| / (t ^ 2 * √t) * (Real.exp ((π ^ 2 / 12 + Vcl * |σ| / 2) /
          (t * (1 + σ ^ 2)) - π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4) * Real.exp (n * t)) := by
        rw [hsq, sub_eq_add_neg, Real.exp_add]; field_simp
    _ ≤ 3 * √π * |C| / (t ^ 2 * √t) * (Real.exp (0.1 / t) * Real.exp (n * t)) := by gcongr
    _ = _ := by rw [← Real.exp_add]

/-- The arc at `q = 1`: `|A₊| ≤ 8Kt^{−3/2}e^{0.1/t + nt}`. -/
lemma n60d_arc_one_bound : ∃ K, 0 ≤ K ∧ ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ 1 / 16 →
    ‖∫ θ in (-(lamB * t))..(lamB * t), n60d_F t n θ‖ ≤
      K / (t * √t) * Real.exp (0.1 / t + n * t) := by
  obtain ⟨K, hK0, hK⟩ := n60d_arc_one_pt
  refine ⟨8 * K, by positivity, fun n t ht ht16 ↦ ?_⟩
  have hl0 : 0 < lamB := Real.sqrt_pos.2 (by norm_num)
  have hl4 : lamB ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hb : ∀ θ ∈ Ι (-(lamB * t)) (lamB * t),
      ‖n60d_F t n θ‖ ≤ K / (t ^ 2 * √t) * Real.exp (0.1 / t + n * t) := by
    intro θ hθ
    rw [uIoc_of_le (by nlinarith)] at hθ
    exact hK n t θ ht ht16 (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [show lamB * t - -(lamB * t) = 2 * lamB * t by ring, abs_of_pos (by positivity)]
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have e : K / (t ^ 2 * √t) * Real.exp (0.1 / t + n * t) * (2 * lamB * t) =
      2 * lamB * K / (t * √t) * Real.exp (0.1 / t + n * t) := by field_simp
  rw [e]
  gcongr
  linarith

/-! ### The arc at `q = −1` -/

lemma n60d_theta3_conj (τ : ℂ) :
    N14.n14_phi (cexp (-(starRingEnd ℂ τ))) = starRingEnd ℂ (N14.n14_phi (cexp (-τ))) := by
  rw [N14.n14_phi, N14.n14_phi, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [map_pow, ← Complex.exp_conj, map_neg]

lemma n60d_continuous_theta3_line {t : ℝ} (ht : 0 < t) :
    Continuous fun σ : ℝ ↦ N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I)))) := by
  simp_rw [N26.n26_p198_phi_eq]
  refine continuous_iff_continuousAt.2 fun σ ↦ ?_
  have him : 0 < (I * ((t : ℂ) * (1 + σ * I)) / π).im :=
    N26.n26_p198_im_pos_left (by simpa using ht)
  exact (differentiableAt_jacobiTheta₂_snd 0 him).continuousAt.comp
    (f := fun σ : ℝ ↦ I * ((t : ℂ) * (1 + σ * I)) / π) (by fun_prop)

/-- The integrand at `q = −1`: `θ₃(e^{−τ})g_i(τ)e^{nτ}` on `τ = t(1 + iσ)`. -/
def n60d_G3 (t : ℝ) (n : ℕ) (σ : ℝ) : ℂ :=
  N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I)))) *
    (gc I ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))))

lemma n60d_continuous_G3 {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (n60d_G3 t n) :=
  (n60d_continuous_theta3_line ht).mul (continuous_gc_line (c := I) (by simp) ht n)

/-- The arc at `q = −1` is `2π(−1)ⁿRe[(t/2π)(1 + i)∫_{−λ}^{λ}θ₃(e^{−τ})g_i(τ)e^{nτ}dσ]`. -/
lemma n60d_arc_minus {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ θ in (π - lamB * t)..(π + lamB * t), n60d_F t n θ =
      2 * π * ((-1) ^ n * (((((t / (2 * π) : ℝ) : ℂ) *
        ((1 + I) * ∫ σ in (-lamB)..lamB, n60d_G3 t n σ)).re : ℝ) : ℂ)) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := -lamB) (b := lamB) (n60d_F t n)
    (c := t) ht.ne' π
  set H : ℝ → ℂ := fun σ ↦ N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I)))) *
    (gc (-I) ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))))
  have e : ∀ σ : ℝ, n60d_F t n (π - t * σ) =
      (-1) ^ n * ((1 + I) / 2 * n60d_G3 t n σ + (1 - I) / 2 * H σ) := fun σ ↦ by
    have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
    have e1 : (t : ℂ) - ((π - t * σ : ℝ) : ℂ) * I = (t : ℂ) * (1 + σ * I) - π * I := by
      push_cast; ring
    have e2 : -cexp (-((t : ℂ) * (1 + σ * I) - π * I)) = cexp (-((t : ℂ) * (1 + σ * I))) := by
      rw [show -((t : ℂ) * (1 + σ * I) - π * I) = -((t : ℂ) * (1 + σ * I)) + π * I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    simp only [n60d_F, cI, e1, e2, cexp_sub_pi_I, gc_sub_pi_I hre, n60d_G3, H]
    ring
  simp only [e] at h
  rw [show π - t * lamB = π - lamB * t by ring, show π - t * -lamB = π + lamB * t by ring] at h
  have hG := (n60d_continuous_G3 ht n).intervalIntegrable (μ := volume) (-lamB) lamB
  have hHc : Continuous H := (n60d_continuous_theta3_line ht).mul
    (continuous_gc_line (c := -I) (by simp) ht n)
  have hH := hHc.intervalIntegrable (μ := volume) (-lamB) lamB
  have hHG : ∀ σ : ℝ, H σ = starRingEnd ℂ (n60d_G3 t n (-σ)) := fun σ ↦ by
    have hc : starRingEnd ℂ ((t : ℂ) * (1 + ((-σ : ℝ) : ℂ) * I)) = (t : ℂ) * (1 + σ * I) := by
      simp [Complex.conj_ofReal]
    simp only [H, n60d_G3, map_mul, ← gc_conj, ← Complex.exp_conj, ← n60d_theta3_conj,
      hc, Complex.conj_I, Complex.conj_natCast]
  have hHi : ∫ σ in (-lamB)..lamB, H σ =
      starRingEnd ℂ (∫ σ in (-lamB)..lamB, n60d_G3 t n σ) := by
    simp_rw [hHG]
    rw [intervalIntegral.intervalIntegral_conj, intervalIntegral.integral_comp_neg, neg_neg]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hG.const_mul _)
    (hH.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hHi] at h
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h' : ∫ θ in (π - lamB * t)..(π + lamB * t), n60d_F t n θ = (t : ℂ) * ((-1) ^ n *
      ((1 + I) / 2 * (∫ σ in (-lamB)..lamB, n60d_G3 t n σ) + (1 - I) / 2 *
        starRingEnd ℂ (∫ σ in (-lamB)..lamB, n60d_G3 t n σ))) := by
    rw [h, Complex.real_smul]; push_cast; field_simp
  rw [h']
  generalize (∫ σ in (-lamB)..lamB, n60d_G3 t n σ) = X
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rcases neg_one_pow_eq_or ℂ n with hn | hn <;> rw [hn] <;> apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re,
      Complex.neg_im] <;> field_simp <;> ring

end MockTheta.N60
