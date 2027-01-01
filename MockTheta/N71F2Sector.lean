module

public import MockTheta.N71F2Side
import Mathlib.Tactic

/-!
# The sectors at `q = ±i` (v218, proof of Theorem 231)

With `t = t_n` (`nt² = V/16`) and `λ = √15`, the two sectors `|θ − π/2| ≤ λt`,
`|θ − 3π/2| ≤ λt` of Cauchy's formula for `c(n)` give `F₄(n) + O(n^{−1}e^{(√V/2)√n})`
(`n71_f2_sectors_i`). On the first, `θ = π/2 − tσ` and the integrand is `(−i)ⁿθ₄𝒪e^{nτ}`
(`n71_f2_F_sub`); the second is the complex conjugate (`n71_f2_F_conj`). Theorem 227 of v215
with `J = 1` (`N48.n48_T227`) and `n71_f2_side` reduce the sector at `i` to
`(−i)ⁿ·½(1 − i)√π·[d⁺₀(1/2πi)∫_{0≤σ≤λ} + d⁻₀(1/2πi)∫_{−λ≤σ≤0}]` of `e^{±iV/(8τ)+nτ}τ^{−1/2}`,
the segments are completed with `n71_f2_hankel_plus`, `n71_f2_hankel_minus` (the extra pieces
have the exponent `V/16 + V/(8λ) < V/10`), and `n71_f2_main` gives `F₄(n)`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.N60

/-- The sector at `q = i` in the variable `σ`: `∫ = t(−i)ⁿ∫_{−λ}^{λ}θ₄𝒪e^{nτ}dσ`. -/
lemma n71_f2_sector_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ =
      (t : ℂ) * ((-I) ^ n * ∫ σ in (-√15)..√15, n71_f2_G t n σ) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := -√15) (b := √15) (n60d_F t n)
    ht.ne' (π / 2)
  rw [show π / 2 - t * √15 = π / 2 - √15 * t by ring,
    show π / 2 - t * -√15 = π / 2 + √15 * t by ring] at h
  have e : ∀ σ : ℝ, n60d_F t n (π / 2 - t * σ) = (-I) ^ n * n71_f2_G t n σ := fun σ ↦ by
    rw [n71_f2_F_sub, n71_f2_G]
  simp only [e, intervalIntegral.integral_const_mul] at h
  rw [h, Complex.real_smul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp

/-- The sector at `q = −i` is the complex conjugate of the one at `q = i`. -/
lemma n71_f2_sector_conj (t : ℝ) (n : ℕ) :
    ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n60d_F t n θ =
      starRingEnd ℂ (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ) := by
  have h := intervalIntegral.integral_comp_sub_left (a := π / 2 - √15 * t)
    (b := π / 2 + √15 * t) (n60d_F t n) (2 * π)
  rw [show 2 * π - (π / 2 + √15 * t) = 3 * π / 2 - √15 * t by ring,
    show 2 * π - (π / 2 - √15 * t) = 3 * π / 2 + √15 * t by ring] at h
  rw [← h, ← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr fun θ _ ↦ n71_f2_F_conj t n θ

/-- The extra pieces of the completed contours: `3t^{−1/2}e^{nt + V/(8λt)} ≤ 18(40/V)³t²e^{V/(8t)}`
for `nt² = V/16`, `0 < t ≤ 1`. -/
lemma n71_f2_hankel_absorb {n t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hn : n * t ^ 2 = Vcl / 16) :
    3 * Real.exp (n * t + Vcl / 8 / (√15 * t)) / √t ≤
      18 * (40 / Vcl) ^ 3 * (t ^ 2 * Real.exp (Vcl / (8 * t))) := by
  have hV := n71_f_Vpos
  have hnt : n * t = Vcl / (16 * t) := by field_simp; linarith
  have h15 : (3.75 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  have hab := n71_f2_absorb 1 ht
  rw [pow_one] at hab
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hst : t ≤ √t := by
    calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
      _ ≤ √t * 1 := by gcongr; exact Real.sqrt_le_one.2 ht1
      _ = √t := mul_one _
  have hE : n * t + Vcl / 8 / (√15 * t) ≤ Vcl / (10 * t) := by
    rw [hnt]
    have h1 : Vcl / 8 / (√15 * t) ≤ Vcl / 30 / t := by
      rw [div_div, div_div]
      apply div_le_div_of_nonneg_left hV.le (by positivity)
      nlinarith
    have h2 : Vcl / (16 * t) + Vcl / 30 / t ≤ Vcl / (10 * t) := by
      rw [div_div, div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hV ht, mul_pos (mul_pos hV ht) ht]
    linarith
  calc 3 * Real.exp (n * t + Vcl / 8 / (√15 * t)) / √t
      ≤ 3 * Real.exp (Vcl / (10 * t)) / t := by
        gcongr
    _ = 3 * (t⁻¹ * Real.exp (Vcl / (10 * t))) := by ring
    _ ≤ 3 * ((1 + 2).factorial * (40 / Vcl) ^ (1 + 2) * (t ^ 2 * Real.exp (Vcl / (8 * t)))) := by
        gcongr
    _ = _ := by norm_num [Nat.factorial]; ring

/-- `t²e^{V/(8t)} = (V/16)·n^{−1}e^{w}` at `t = t_n`. -/
lemma n71_f2_T_eq {n : ℕ} (hn : 1 ≤ n) :
    n71_f_t n ^ 2 * Real.exp (Vcl / (8 * n71_f_t n)) =
      Vcl / 16 * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [n71_f_w_eq hn]
  have h := n71_f_t_sq hn
  rw [show n71_f_t n ^ 2 = Vcl / 16 / n by field_simp; linarith]
  ring

/-- `e^{−w}/√n ≤ n^{−1}e^{w}`. -/
lemma n71_f2_main_absorb {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-N44.n44_wn n) / √(n : ℝ) ≤ (n : ℝ)⁻¹ * Real.exp (N44.n44_wn n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have h2w : √(n : ℝ) ≤ 2 * N44.n44_wn n := by
    rw [N44.n44_wn, show 2 * (√(Vcl * n) / 2) = √(Vcl * n) by ring]
    exact Real.sqrt_le_sqrt (by nlinarith [Vcl_ge])
  have he : √(n : ℝ) ≤ Real.exp (2 * N44.n44_wn n) :=
    h2w.trans ((Real.add_one_le_exp _).trans' (by linarith))
  have hn' : (n : ℝ)⁻¹ = (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [hss]
  rw [hn', div_le_iff₀ hsn, show (√(n : ℝ) * √(n : ℝ))⁻¹ * Real.exp (N44.n44_wn n) * √(n : ℝ) =
    Real.exp (N44.n44_wn n) / √(n : ℝ) by field_simp, le_div_iff₀ hsn]
  have : Real.exp (-N44.n44_wn n) * Real.exp (2 * N44.n44_wn n) = Real.exp (N44.n44_wn n) := by
    rw [← Real.exp_add]; ring_nf
  rw [← this]
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

/-- **The sectors at `q = ±i`** (v218, proof of Theorem 231, the paragraph "The sector at
`q = i`"): with `t = t_n = (V/(16n))^{1/2}` and `λ = √15`, the parts of Cauchy's formula
`c(n) = (1/2π)∫_0^{2π}θ₄(q)𝒪(q)q^{−n}dθ`, `q = e^{−t+iθ}`, over `|θ − π/2| ≤ λt` and
`|θ − 3π/2| ≤ λt` are `F₄(n) + O(n^{−1}e^{w})`, `w = √(Vn)/2`,
`F₄(n) = e^{w}/√(2n)·[a₊cos(w + π/4 − πn/2) + a₋cos(w + π/4 + πn/2)]`.

Scope: the integrand is `N60.n60d_F` (`θ₄(q)𝒪(q)q^{−n}` with `𝒪 = g₁(t − iθ)`), `F₄` is
`N44.n44_F4`; the error `𝔈` of the expansion of `𝒪(ie^{−τ})` is taken from Theorem 227 of v215
(`N48.n48_T227`, `J = 1`, `|𝔈| ≤ Ct^{−C}e^{V/(32t)}`) instead of Theorem 230 (b) of v217 (both
suffice since `V/16 + V/32 < V/8`); `θ₄(ie^{−τ})` is written as `½(1 − i)θ₃(e^{−τ}) +
½(1 + i)θ₄(e^{−τ})` instead of `(1 + i)θ₃(e^{−4τ}) − iθ₃(e^{−τ})` (the same function). -/
theorem n71_f2_sectors_i : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖(2 * π : ℂ)⁻¹ * ((∫ θ in (π / 2 - √15 * n71_f_t n)..(π / 2 + √15 * n71_f_t n),
        n60d_F (n71_f_t n) n θ) +
      ∫ θ in (3 * π / 2 - √15 * n71_f_t n)..(3 * π / 2 + √15 * n71_f_t n),
        n60d_F (n71_f_t n) n θ) - (N44.n44_F4 n : ℂ)‖ ≤
      K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by
  obtain ⟨t₀, C, ht₀, hT⟩ := N48.n48_T227.1 1 le_rfl
  have hV := n71_f_Vpos
  have h15 : (0 : ℝ) < √15 := by positivity
  obtain ⟨Kp, hKp⟩ := n71_f2_side (a := 0) (b := √15) (s := 1) (C := C) (by norm_num) h15.le
    (by linarith) le_rfl (N48.n48_dp227 0)
  obtain ⟨Km, hKm⟩ := n71_f2_side (a := -√15) (b := 0) (s := -1) (C := C) (by norm_num)
    (by linarith) le_rfl h15.le (N48.n48_dm227 0)
  set cp : ℂ := ((√π : ℝ) : ℂ) * ((1 - I) / 2) * N48.n48_dp227 0
  set cm : ℂ := ((√π : ℝ) : ℂ) * ((1 - I) / 2) * N48.n48_dm227 0
  set ε₀ := min t₀ (1 / 64)
  have hε₀ : 0 < ε₀ := lt_min ht₀ (by norm_num)
  set KH := 18 * (40 / Vcl) ^ 3
  refine ⟨(N44.n44_ap + N44.n44_am) + 2 * ((‖cp‖ + ‖cm‖) * KH + Kp + Km) * (Vcl / 16),
    ⌈Vcl / (16 * ε₀ ^ 2)⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set t := n71_f_t n with htdef
  have ht : 0 < t := n71_f_t_pos hn1
  have htε : t ≤ ε₀ := n71_f_t_le hε₀ (by
    have h1 := Nat.le_ceil (Vcl / (16 * ε₀ ^ 2))
    have h2 : ((⌈Vcl / (16 * ε₀ ^ 2)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith)
  have htt₀ : t ≤ t₀ := htε.trans (min_le_left _ _)
  have ht64 : t ≤ 1 / 64 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hnt2 : (n : ℝ) * t ^ 2 = Vcl / 16 := n71_f_t_sq hn1
  set T := t ^ 2 * Real.exp (Vcl / (8 * t))
  -- the data of Theorem 227
  have hre : ∀ β σ : ℝ, (I * (β : ℂ) / N44.n44_tau t σ).re = β * σ / (t * (1 + σ ^ 2)) := by
    intro β σ
    rw [show N44.n44_tau t σ = (t : ℂ) + ((t * σ : ℝ) : ℂ) * I by
      simp only [N44.n44_tau]; push_cast; ring, n71_f2_re_div]
    have : 0 < 1 + σ ^ 2 := by positivity
    field_simp
  have hdP : ∀ σ ∈ Icc (0 : ℝ) √15, (I * ((Vcl / 8 : ℝ) : ℂ) / N44.n44_tau t σ).re =
      1 * (Vcl * σ / (8 * t * (1 + σ ^ 2))) ∧ ∃ ε E : ℂ, oeF (I * cexp (-N44.n44_tau t σ)) =
        cexp (I * ((Vcl / 8 : ℝ) : ℂ) / N44.n44_tau t σ) * (N48.n48_dp227 0 + ε) + E ∧
        ‖ε‖ ≤ C * ‖N44.n44_tau t σ‖ ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t)) := by
    intro σ hσ
    have hD : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    have hr : (I * ((Vcl / 8 : ℝ) : ℂ) / N44.n44_tau t σ).re =
        1 * (Vcl * σ / (8 * t * (1 + σ ^ 2))) := by
      rw [hre]; field_simp
    refine ⟨hr, ?_⟩
    obtain ⟨ε, E, hO, hε, hE⟩ := (hT t σ ht htt₀).1 hσ.1 hσ.2
    refine ⟨ε, E, ?_, by simpa using hε, hE⟩
    have e : I * ((Vcl / 8 : ℝ) : ℂ) / N44.n44_tau t σ = I * Vcl / (8 * N44.n44_tau t σ) := by
      push_cast; ring
    rw [e, hO]
    simp only [Finset.sum_range_one, pow_zero, mul_one]
  have hdM : ∀ σ ∈ Icc (-√15) 0, (-(I * ((Vcl / 8 : ℝ) : ℂ)) / N44.n44_tau t σ).re =
      -1 * (Vcl * σ / (8 * t * (1 + σ ^ 2))) ∧ ∃ ε E : ℂ, oeF (I * cexp (-N44.n44_tau t σ)) =
        cexp (-(I * ((Vcl / 8 : ℝ) : ℂ)) / N44.n44_tau t σ) * (N48.n48_dm227 0 + ε) + E ∧
        ‖ε‖ ≤ C * ‖N44.n44_tau t σ‖ ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t)) := by
    intro σ hσ
    have hD : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    have hr : (-(I * ((Vcl / 8 : ℝ) : ℂ)) / N44.n44_tau t σ).re =
        -1 * (Vcl * σ / (8 * t * (1 + σ ^ 2))) := by
      rw [show -(I * ((Vcl / 8 : ℝ) : ℂ)) = I * ((-(Vcl / 8) : ℝ) : ℂ) by push_cast; ring, hre]
      field_simp
    refine ⟨hr, ?_⟩
    obtain ⟨ε, E, hO, hε, hE⟩ := (hT t σ ht htt₀).2 hσ.1 hσ.2
    refine ⟨ε, E, ?_, by simpa using hε, hE⟩
    have e : -(I * ((Vcl / 8 : ℝ) : ℂ)) / N44.n44_tau t σ =
        -(I * Vcl) / (8 * N44.n44_tau t σ) := by
      push_cast; ring
    rw [e, hO]
    simp only [Finset.sum_range_one, pow_zero, mul_one]
  have hsp := hKp (I * ((Vcl / 8 : ℝ) : ℂ)) t ht ht64 n hnt2 hdP
  have hsm := hKm (-(I * ((Vcl / 8 : ℝ) : ℂ))) t ht ht64 n hnt2 hdM
  -- the completed segments
  have hL : (1 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have habs : 3 * Real.exp (n * t + Vcl / 8 / (√15 * t)) / √t ≤ KH * T :=
    n71_f2_hankel_absorb ht ht1 hnt2
  have hhp := (n71_f2_hankel_plus (α := Vcl / 8) (by positivity) hn1' ht ht1 hL).trans habs
  have hhm := (n71_f2_hankel_minus (α := Vcl / 8) (by positivity) hn1' ht ht1 hL).trans habs
  set Bc := n60d_B (I * ((Vcl / 8 : ℝ) : ℂ)) n 0
  have hBc : Bc = Complex.cosh ((1 + I) * (N44.n44_wn n : ℂ)) / ((√(π * n) : ℝ) : ℂ) :=
    n71_f2_B_plus hn0
  -- the main term
  have hdp : N48.n48_dp227 0 = I * (N44.n44_ap : ℂ) := N48.n48_C77.2.1
  have hdm : N48.n48_dm227 0 = (N44.n44_am : ℂ) := N48.n48_C77.2.2
  have hmain := n71_f2_main hn1
  set M := (-I) ^ n * (cp * Bc + cm * starRingEnd ℂ Bc)
  have hM : ‖M + starRingEnd ℂ M - (N44.n44_F4 n : ℂ)‖ ≤
      (N44.n44_ap + N44.n44_am) * Real.exp (-N44.n44_wn n) / √(n : ℝ) := by
    simp only [M, cp, cm]; rw [hBc, hdp, hdm]; exact hmain
  -- the integral as main term plus error
  set G := n71_f2_G t n
  have hGc := n71_f2_continuous_G ht n
  set gp : ℝ → ℂ := fun σ ↦ n60d_g (I * ((Vcl / 8 : ℝ) : ℂ)) n 0 (N44.n44_tau t σ)
  set gm : ℝ → ℂ := fun σ ↦ n60d_g (-(I * ((Vcl / 8 : ℝ) : ℂ))) n 0 (N44.n44_tau t σ)
  have hgp : Continuous gp := n71_f2_continuous_g_line _ _ ht
  have hgm : Continuous gm := n71_f2_continuous_g_line _ _ ht
  set SP := ∫ σ in (0 : ℝ)..√15, gp σ
  set SM := ∫ σ in (-√15)..0, gm σ
  set RP := ∫ σ in (0 : ℝ)..√15, (G σ - cp * gp σ)
  set RM := ∫ σ in (-√15)..0, (G σ - cm * gm σ)
  have hGP : ∫ σ in (0 : ℝ)..√15, G σ = cp * SP + RP := by
    simp only [RP, SP]
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _)
      ((hgp.const_mul cp).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    ring
  have hGM : ∫ σ in (-√15)..0, G σ = cm * SM + RM := by
    simp only [RM, SM]
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _)
      ((hgm.const_mul cm).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    ring
  have hsplit : ∫ σ in (-√15)..√15, G σ = (∫ σ in (-√15)..0, G σ) + ∫ σ in (0 : ℝ)..√15, G σ :=
    (intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _)
      (hGc.intervalIntegrable _ _)).symm
  set I1 := ∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ
  have hI1 : I1 = (t : ℂ) * ((-I) ^ n * ∫ σ in (-√15)..√15, G σ) := n71_f2_sector_eq ht n
  have hI2 := n71_f2_sector_conj t n
  set HP := ((t / (2 * π) : ℝ) : ℂ) * SP
  set HM := ((t / (2 * π) : ℝ) : ℂ) * SM
  set Err := (-I) ^ n * (cp * (HP - Bc) + cm * (HM - starRingEnd ℂ Bc) +
    (2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM))
  have hZ : (2 * π : ℂ)⁻¹ * I1 = M + Err := by
    rw [hI1, hsplit, hGP, hGM]
    simp only [M, Err, HP, HM]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hconj : starRingEnd ℂ ((2 * π : ℂ)⁻¹ * I1) = (2 * π : ℂ)⁻¹ * starRingEnd ℂ I1 := by
    rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]
  have hexpr : (2 * π : ℂ)⁻¹ * (I1 + starRingEnd ℂ I1) - (N44.n44_F4 n : ℂ) =
      (M + starRingEnd ℂ M - (N44.n44_F4 n : ℂ)) + (Err + starRingEnd ℂ Err) := by
    rw [mul_add, ← hconj, hZ, map_add]; ring
  -- the error
  have hpos : ∀ x : ℝ, 0 ≤ x → ‖(2 * π : ℂ)⁻¹‖ * x ≤ x := fun x hx ↦ by
    have : ‖(2 * π : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    exact mul_le_of_le_one_left hx this
  have hErr : ‖Err‖ ≤ ((‖cp‖ + ‖cm‖) * KH + Kp + Km) * T := by
    simp only [Err]
    rw [norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul]
    have hsp' : ‖(t : ℂ) * RP‖ ≤ Kp * T := hsp
    have hsm' : ‖(t : ℂ) * RM‖ ≤ Km * T := hsm
    have hhp' : ‖HP - Bc‖ ≤ KH * T := hhp
    have hhm' : ‖HM - starRingEnd ℂ Bc‖ ≤ KH * T := hhm
    have h1 : ‖cp * (HP - Bc)‖ ≤ ‖cp‖ * (KH * T) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hhp' (norm_nonneg _)
    have h2 : ‖cm * (HM - starRingEnd ℂ Bc)‖ ≤ ‖cm‖ * (KH * T) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hhm' (norm_nonneg _)
    have h3 : ‖(2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM)‖ ≤ Kp * T + Km * T := by
      rw [norm_mul]
      refine (hpos _ (norm_nonneg _)).trans ((norm_add_le _ _).trans (add_le_add hsp' hsm'))
    calc ‖cp * (HP - Bc) + cm * (HM - starRingEnd ℂ Bc) +
          (2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM)‖
        ≤ ‖cp * (HP - Bc)‖ + ‖cm * (HM - starRingEnd ℂ Bc)‖ +
          ‖(2 * π : ℂ)⁻¹ * ((t : ℂ) * RP + (t : ℂ) * RM)‖ := norm_add₃_le
      _ ≤ ‖cp‖ * (KH * T) + ‖cm‖ * (KH * T) + (Kp * T + Km * T) := by gcongr
      _ = _ := by ring
  -- assembling
  have hTeq : T = Vcl / 16 * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := n71_f2_T_eq hn1
  have hma := n71_f2_main_absorb hn1
  have hab0 : 0 ≤ N44.n44_ap + N44.n44_am := by
    have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have : 0 ≤ N44.n44_ap := by unfold N44.n44_ap; positivity
    have : 0 ≤ N44.n44_am := by unfold N44.n44_am; exact Real.rpow_nonneg (by linarith) _
    linarith
  rw [hI2, hexpr]
  set W := (n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)
  calc ‖(M + starRingEnd ℂ M - (N44.n44_F4 n : ℂ)) + (Err + starRingEnd ℂ Err)‖
      ≤ ‖M + starRingEnd ℂ M - (N44.n44_F4 n : ℂ)‖ + (‖Err‖ + ‖starRingEnd ℂ Err‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (N44.n44_ap + N44.n44_am) * Real.exp (-N44.n44_wn n) / √(n : ℝ) +
        2 * (((‖cp‖ + ‖cm‖) * KH + Kp + Km) * T) := by
        rw [Complex.norm_conj]; linarith
    _ ≤ (N44.n44_ap + N44.n44_am) * W + 2 * (((‖cp‖ + ‖cm‖) * KH + Kp + Km) * T) := by
        rw [mul_div_assoc]; gcongr
    _ = _ := by rw [hTeq]; ring

end MockTheta.N71
