module

public import MockTheta.Theorem222
public import MockTheta.MinusMorseX
import Mathlib.Tactic

/-!
# v212: Theorem 225 (Conjecture 1 with the explicit cuts `J(n) = ⌊0.5162√n⌋`, `J′(n) = ⌊√n/4⌋`)

The soft proof of Theorems 222 and 223 (`Theorem222.lean`) with explicit constants: the saddle
data `saddleX` (`MinusMorseX.lean`) give `κ₁ ≥ 0.0188` and `ρ = 0.16` in Lemma P247; with
`κ = √V/8` (so `J′(n) = ⌊√n/4⌋`) the integrand of `W*(n) − W_{J′}(n)` is bounded on the segment
`τ = t(1 + iσ)` by `t^{−C}e^{E/t}` with `E = 0.497√V − V/4 − 0.002`: for `0 ≤ σ ≤ 1.4` by Lemma
P247 (b), the term `J𝔐_J(ϰ)` through Stirling on `[0, 1]`, `[1, 1.2]`, `[1.2, 1.4]`; for
`1.4 ≤ σ ≤ √15` by Lemma P189 (a) of v189 and the Stirling bound of the partial sums; for
`σ ≤ 0` by Lemma P189 (b). With `n·t_n = V/(4t_n)` this gives `O(e^{0.994√n})`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval Nat

noncomputable section

namespace MockTheta.V211

open V210 (tn Bj circle_split th0 th0_nonneg th0_le_pi cos_arc lamB tn_pos gamma_stirling Vcl
  Bj_radius differentiableOn_Bj_integrand Jint Wstar Wstar_eq WJ)

/-! ### Stirling for the partial sums -/

lemma factorial_le_stirling (n : ℕ) :
    (n ! : ℝ) ≤ Real.exp 1 * (n + 1) * ((n : ℝ) / Real.exp 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  have hp : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hp] at h
  refine h.trans ?_
  have h2 : √(2 * ((m + 1 : ℕ) : ℝ)) = √2 * √((m + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
  have hs2 : 0 < √2 := by positivity
  have hsq : √((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  rw [h2]
  have hq : 0 ≤ (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  calc Real.exp 1 / √2 * (√2 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))
      = Real.exp 1 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        field_simp
    _ ≤ Real.exp 1 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        gcongr

/-- The partial sums for `|z| ≤ a·t`, `J ≤ κ/t`:
`|Σ_{j<J} b_jz^j| ≤ Ke·t^{−2}·e^{κ·max(0, q − 1)/t}` with `q = κa/(eρ)`. -/
lemma sum_bP_stirling {K ρ : ℝ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j) (hρ : 0 < ρ)
    {t κ a : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (ha : 0 ≤ a) {J : ℕ}
    (hJ : (J : ℝ) ≤ κ / t) {z : ℂ} (hz : ‖z‖ ≤ a * t) :
    ‖∑ j ∈ Finset.range J, V190.bP j * z ^ j‖ ≤
      K * Real.exp 1 * (1 / t) ^ 2 *
        Real.exp (κ * max 0 (κ * a / (Real.exp 1 * ρ) - 1) / t) := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0); simpa using this
  set e := Real.exp 1
  have he : 0 < e := Real.exp_pos 1
  set q := κ * a / (e * ρ)
  set M := max 0 (q - 1)
  have hJt : (J : ℝ) ≤ 1 / t := hJ.trans (by gcongr)
  have hterm : ∀ j ∈ Finset.range J, ‖V190.bP j * z ^ j‖ ≤
      K * e * (1 / t) * Real.exp (κ * M / t) := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
    have hjt : (j : ℝ) * t ≤ κ := by rw [le_div_iff₀ ht] at hJ; nlinarith
    have hq0 : 0 ≤ q := by positivity
    -- `(j·a·t/(eρ))^j ≤ q^j ≤ e^{jM} ≤ e^{κM/t}`
    have hb : (j : ℝ) * (a * t) / (e * ρ) ≤ q := by
      have : (j : ℝ) * (a * t) ≤ κ * a := by nlinarith
      exact div_le_div_of_nonneg_right this (by positivity)
    have hqj : q ^ j ≤ Real.exp (κ * M / t) := by
      have h1 : q ≤ Real.exp M := by
        have := Real.add_one_le_exp M
        have : q ≤ M + 1 := by have := le_max_right 0 (q - 1); linarith
        linarith
      calc q ^ j ≤ Real.exp M ^ j := pow_le_pow_left₀ hq0 h1 j
        _ = Real.exp (j * M) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (κ * M / t) := by
            refine Real.exp_le_exp.2 ?_
            have hM : 0 ≤ M := le_max_left _ _
            have : (j : ℝ) ≤ κ / t := by linarith
            calc (j : ℝ) * M ≤ κ / t * M := mul_le_mul_of_nonneg_right this hM
              _ = κ * M / t := by ring
    have hf := factorial_le_stirling j
    rw [norm_mul, norm_pow]
    calc ‖V190.bP j‖ * ‖z‖ ^ j ≤ K * j ! * ρ⁻¹ ^ j * (a * t) ^ j := by
          gcongr; exact hK j
      _ ≤ K * (e * (j + 1) * ((j : ℝ) / e) ^ j) * ρ⁻¹ ^ j * (a * t) ^ j := by gcongr
      _ = K * e * (j + 1) * ((j : ℝ) * (a * t) / (e * ρ)) ^ j := by
          rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]; field_simp; ring
      _ ≤ K * e * (1 / t) * q ^ j := by
          gcongr
          · linarith
      _ ≤ K * e * (1 / t) * Real.exp (κ * M / t) := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hX : 0 ≤ K * e * (1 / t) * Real.exp (κ * M / t) := by positivity
  calc (J : ℝ) * (K * e * (1 / t) * Real.exp (κ * M / t))
      ≤ (1 / t) * (K * e * (1 / t) * Real.exp (κ * M / t)) := by gcongr
    _ = K * e * (1 / t) ^ 2 * Real.exp (κ * M / t) := by ring


/-! ### The numbers -/

lemma sV_bounds : 1 ≤ √Vcl ∧ √Vcl ≤ 1.00746 := by
  constructor
  · rw [Real.one_le_sqrt]; exact V210.Vcl_ge
  · rw [Real.sqrt_le_left (by norm_num)]; linarith [V210.Vcl_le']

lemma Vcl_eq_sq : Vcl = √Vcl ^ 2 := (Real.sq_sqrt (by linarith [V210.Vcl_ge])).symm

/-- The exponent `E = 0.497√V − V/4 − 0.002` of the integrand on the segment. -/
def Ex : ℝ := 0.497 * √Vcl - Vcl / 4 - 0.002

lemma Ex_ge : 0.24496 ≤ Ex := by
  obtain ⟨h1, h2⟩ := sV_bounds
  have hV : Vcl = √Vcl ^ 2 := Vcl_eq_sq
  rw [Ex]
  generalize √Vcl = s at h1 h2 hV
  rw [hV]; nlinarith

/-- The gain `κ₁ ≥ 0.0188` beats `Re(A₁/τ)` by `0.002`: `Vσ/2 − k ≤ E(1 + σ²)`. -/
lemma quadA {k : ℝ} (hk : 0.0188 ≤ k) (σ : ℝ) : Vcl / 2 * σ - k ≤ Ex * (1 + σ ^ 2) := by
  obtain ⟨h1, h2⟩ := sV_bounds
  have hE := Ex_ge
  set s := √Vcl
  have hV : Vcl = s ^ 2 := Vcl_eq_sq
  have hs4 : s ^ 4 ≤ 1.0302 := by
    have : s ^ 2 ≤ 1.00746 ^ 2 := by nlinarith
    nlinarith
  have key : 16 * Ex * (Ex + k) ≥ s ^ 4 := by nlinarith
  rw [hV]
  have h4 : 0 ≤ (2 * Ex * σ - s ^ 2 / 2) ^ 2 := sq_nonneg _
  nlinarith

/-! ### Stirling for `fG` -/

/-- `fG(x) ≤ e³(x + ½)²e^{x(log(x/(ρϰ)) − 1)}` for `x ≥ ½`. -/
lemma BD.fG_le_gen (B : BD) {ϰ x : ℝ} (hϰ : 0 < ϰ) (hx : 1 / 2 ≤ x) :
    B.fG ϰ x ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * (Real.log (x / (B.ρ * ϰ)) - 1)) := by
  have hp := mul_pos B.ρ_pos hϰ
  have hx0 : 0 < x := by linarith
  rw [BD.fG, Real.rpow_def_of_pos hp]
  calc Real.Gamma (x + 1 / 2) * Real.exp (Real.log (B.ρ * ϰ) * -x)
      ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) *
          Real.exp (Real.log (B.ρ * ϰ) * -x) := by gcongr; exact gamma_stirling hx
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, Real.log_div hx0.ne' hp.ne']; congr 2; ring

/-- The end point `J` on `0 ≤ σ ≤ b`, with `κ(1 + b²)/ρ ≤ 1 + L + L²/2`, `0 ≤ L ≤ 1`. -/
lemma BD.fGJ_le (B : BD) {t κ σ b L : ℝ} {J : ℕ} (ht : 0 < t) (hσb : σ ^ 2 ≤ b ^ 2)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hy : κ * (1 + b ^ 2) / B.ρ ≤ 1 + L + L ^ 2 / 2)
    (hJ1 : 1 ≤ J) (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    B.fG (1 / (t * (1 + σ ^ 2))) J ≤
      Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * Real.exp (1 + κ * (L - 1) / t) := by
  have hρ := B.ρ_pos
  have hϰ : 0 < 1 / (t * (1 + σ ^ 2)) := by positivity
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  refine (B.fG_le_gen hϰ (by linarith)).trans ?_
  gcongr
  have hq : (J : ℝ) / (B.ρ * (1 / (t * (1 + σ ^ 2)))) ≤ Real.exp L := by
    have e : (J : ℝ) / (B.ρ * (1 / (t * (1 + σ ^ 2)))) = J * t * (1 + σ ^ 2) / B.ρ := by
      field_simp
    rw [e]
    refine le_trans ?_ (hy.trans (Real.quadratic_le_exp_of_nonneg hL0))
    have hJt : (J : ℝ) * t ≤ κ := by rw [le_div_iff₀ ht] at hJ; linarith
    gcongr
    nlinarith
  have hl : Real.log ((J : ℝ) / (B.ρ * (1 / (t * (1 + σ ^ 2))))) ≤ L := by
    rw [Real.log_le_iff_le_exp (by positivity)]; exact hq
  calc (J : ℝ) * (Real.log ((J : ℝ) / (B.ρ * (1 / (t * (1 + σ ^ 2))))) - 1)
      ≤ J * (L - 1) := by gcongr
    _ ≤ (κ / t - 1) * (L - 1) := by nlinarith
    _ = κ * (L - 1) / t + (1 - L) := by ring
    _ ≤ 1 + κ * (L - 1) / t := by linarith

/-- The lower end `x = 0.9σ₁ϰ ≥ ½`, `0.9σ₁ ≤ ρ`: `fG(x) ≤ e³(x + ½)²e^{−x}`. -/
lemma BD.fGlo_le (B : BD) {ϰ : ℝ} (hϰ : 0 < ϰ) (hx : 1 / 2 ≤ 0.9 * B.s1 * ϰ)
    (hs : 0.9 * B.s1 ≤ B.ρ) :
    B.fG ϰ (0.9 * B.s1 * ϰ) ≤
      Real.exp 3 * (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 * Real.exp (-(0.9 * B.s1 * ϰ)) := by
  have hρ := B.ρ_pos
  have hs1 := B.hs1
  refine (B.fG_le_gen hϰ hx).trans ?_
  gcongr
  have e : 0.9 * B.s1 * ϰ / (B.ρ * ϰ) = 0.9 * B.s1 / B.ρ := by field_simp
  rw [e]
  have hl : Real.log (0.9 * B.s1 / B.ρ) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hρ).2 hs)
  have : 0 ≤ 0.9 * B.s1 * ϰ := by positivity
  nlinarith


/-! ### The segment, `0 ≤ σ ≤ 1.4`: Lemma P247 (b) -/

lemma kappa_le (hκ : κ = √Vcl / 8) : 1 / 8 ≤ κ ∧ κ ≤ 0.1259325 := by
  obtain ⟨h1, h2⟩ := sV_bounds
  constructor <;> rw [hκ] <;> linarith

/-- `e^{Re(A₁/τ)}·fG(J) ≤ 4e⁴t^{−2}e^{E/t}` on `0 ≤ σ ≤ 1.4`. -/
lemma fGJ_exp (B : BD) (hρ : B.ρ = 0.16) {t κ σ : ℝ} {J : ℕ} (hκ : κ = √Vcl / 8)
    (ht : 0 < t) (ht1 : t ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1.4) (hJ1 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) * B.fG (1 / (t * (1 + σ ^ 2))) J ≤
      4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (Ex / t) := by
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  obtain ⟨hs1, hs2⟩ := sV_bounds
  have hV : Vcl = √Vcl ^ 2 := Vcl_eq_sq
  have hD : 0 < 1 + σ ^ 2 := by positivity
  -- the exponent
  have hmain : ∀ L m b : ℝ, 0 ≤ L → L ≤ 1 → σ ^ 2 ≤ b ^ 2 →
      κ * (1 + b ^ 2) / B.ρ ≤ 1 + L + L ^ 2 / 2 → σ ≤ 2 * m * (1 + σ ^ 2) →
      Vcl * m + κ * (L - 1) ≤ Ex →
      Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) * B.fG (1 / (t * (1 + σ ^ 2))) J ≤
        4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (Ex / t) := by
    intro L m b hL0 hL1 hσb hy hm hE
    have hf := B.fGJ_le ht hσb hL0 hL1 hy hJ1 hJ hJ'
    have hJ2 : (J : ℝ) + 1 / 2 ≤ 2 * (1 / t) := by
      have : κ / t ≤ 1 / t := by gcongr; linarith
      have : 1 / 2 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
      linarith
    have hsq : ((J : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
      calc ((J : ℝ) + 1 / 2) ^ 2 ≤ (2 * (1 / t)) ^ 2 := pow_le_pow_left₀ (by positivity) hJ2 2
        _ = 4 * (1 / t) ^ 2 := by ring
    have hex : Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) + κ * (L - 1) / t ≤ Ex / t := by
      have h1 : Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) ≤ Vcl * m / t := by
        have hq : σ / (1 + σ ^ 2) ≤ 2 * m := by rw [div_le_iff₀ hD]; linarith
        have hV0 : 0 ≤ Vcl := by linarith [V210.Vcl_ge]
        calc Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) = Vcl / 2 * (σ / (1 + σ ^ 2)) / t := by
              field_simp
          _ ≤ Vcl / 2 * (2 * m) / t := by gcongr
          _ = Vcl * m / t := by ring
      have h2 : Vcl * m / t + κ * (L - 1) / t ≤ Ex / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hE ht.le
      linarith
    calc Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) * B.fG (1 / (t * (1 + σ ^ 2))) J
        ≤ Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) *
          (Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * Real.exp (1 + κ * (L - 1) / t)) := by gcongr
      _ = Real.exp 3 * Real.exp 1 * ((J : ℝ) + 1 / 2) ^ 2 *
          Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) + κ * (L - 1) / t) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp 3 * Real.exp 1 * (4 * (1 / t) ^ 2) * Real.exp (Ex / t) := by gcongr
      _ = 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (Ex / t) := by
          rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]; ring
  rcases le_total σ 1.2 with h12 | h12
  · refine hmain 0.69 (1 / 4) 1.2 (by norm_num) (by norm_num) (by nlinarith) ?_ ?_ ?_
    · rw [hρ, div_le_iff₀ (by norm_num)]; nlinarith
    · nlinarith [sq_nonneg (σ - 1)]
    · rw [Ex]; generalize √Vcl = s at hs1 hs2 hκ hV; subst hκ; rw [hV]; nlinarith
  · refine hmain 0.92 0.24591 1.4 (by norm_num) (by norm_num) (by nlinarith) ?_ ?_ ?_
    · rw [hρ, div_le_iff₀ (by norm_num)]; nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h12) (show (0 : ℝ) ≤ σ - 0.8 by linarith)]
    · rw [Ex]; generalize √Vcl = s at hs1 hs2 hκ hV; subst hκ; rw [hV]; nlinarith


/-- `e^{Re(A₁/τ)}·e^{−kϰ} ≤ e^{E/t}` for `k ≥ 0.0188`. -/
lemma exp_gain {k t σ : ℝ} (hk : 0.0188 ≤ k) (ht : 0 < t) :
    Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) *
      Real.exp (-(k * (1 / (t * (1 + σ ^ 2))))) ≤ Real.exp (Ex / t) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have h := quadA hk σ
  have e : Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) + -(k * (1 / (t * (1 + σ ^ 2)))) =
      (Vcl / 2 * σ - k) / (1 + σ ^ 2) / t := by field_simp; ring
  rw [e, div_le_div_iff_of_pos_right ht, div_le_iff₀ hD]
  linarith

/-- The segment for `0 ≤ σ ≤ 1.4`, from Lemma P247 (b). -/
lemma seg_P247 (B : BD) {t₀ κ₁ C κ t σ : ℝ} {J : ℕ} (hP : H247 B t₀ κ₁ C)
    (hρ : B.ρ = 0.16) (hκ₁ : 0.0188 ≤ κ₁) (hs1 : 0.0188 ≤ 0.9 * B.s1)
    (hs1' : 0.9 * B.s1 ≤ B.ρ) (hκ : κ = √Vcl / 8) (ht : 0 < t) (ht0 : t ≤ t₀) (ht1 : t ≤ 1)
    (htlo : t ≤ 0.9 * B.s1 / 8) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1.4) (hJ1 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      |C| * (1 + 4 * Real.exp 4) * (1 / t) ^ 5 * Real.exp (Ex / t) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set ϰ := 1 / (t * (1 + σ ^ 2))
  have hϰ0 : 0 < ϰ := by positivity
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  have h15 : σ ≤ √15 := hσ.trans (by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  have h := hP t σ J ht ht0 hσ0 h15 hJ1
  have hre : (1 / τ).re = ϰ := V210.re_inv_tau ht
  rw [hre] at h
  have hA : ‖cexp (A1 / τ)‖ = Real.exp (Vcl / 2 * σ * ϰ) := by
    rw [Complex.norm_exp, re_A1_seg ht]
  rw [hA] at h
  set EA := Real.exp (Vcl / 2 * σ * ϰ)
  set X := Real.exp (Ex / t)
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hJt : (J : ℝ) ≤ 1 / t := hJ.trans (by gcongr; linarith)
  -- the end points of `𝔐_J`
  have hfJ : EA * B.fG ϰ J ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * X :=
    fGJ_exp B hρ hκ ht ht1 hσ0 hσ hJ1 hJ hJ'
  have hflo : EA * B.fG ϰ (min (J : ℝ) (0.9 * B.s1 * ϰ)) ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * X := by
    rcases min_choice (J : ℝ) (0.9 * B.s1 * ϰ) with hm | hm <;> rw [hm]
    · exact hfJ
    have hle : 0.9 * B.s1 * ϰ ≤ J := hm ▸ min_le_left _ _
    have hD : 1 + σ ^ 2 ≤ 2.96 := by nlinarith
    have hlo : 1 / 2 ≤ 0.9 * B.s1 * ϰ := by
      have hs0 := B.hs1
      have : 1 / (2.96 * t) ≤ ϰ := by
        simp only [ϰ]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc (1 : ℝ) / 2 ≤ 0.9 * B.s1 * (1 / (2.96 * t)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
        _ ≤ 0.9 * B.s1 * ϰ := by gcongr
    have hf := B.fGlo_le hϰ0 hlo hs1'
    have hJ2 : (J : ℝ) + 1 / 2 ≤ 2 * (1 / t) := by
      have : 1 / 2 ≤ 1 / t := by linarith
      linarith
    have hsq : (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
      calc (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 ≤ (2 * (1 / t)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 4 * (1 / t) ^ 2 := by ring
    have hg := exp_gain (k := 0.9 * B.s1) (σ := σ) hs1 ht
    calc EA * B.fG ϰ (0.9 * B.s1 * ϰ)
        ≤ EA * (Real.exp 3 * (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 * Real.exp (-(0.9 * B.s1 * ϰ))) := by
          gcongr
      _ = Real.exp 3 * (0.9 * B.s1 * ϰ + 1 / 2) ^ 2 *
          (EA * Real.exp (-(0.9 * B.s1 * ϰ))) := by ring
      _ ≤ Real.exp 3 * (4 * (1 / t) ^ 2) * X := by gcongr
      _ ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * X := by
          have : Real.exp 3 ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
          have : 0 ≤ (1 / t) ^ 2 * X := by positivity
          nlinarith
  have hM : EA * B.MJ J ϰ ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * X := by
    have := B.MJ_le_max hϰ0 J
    have hEA : 0 ≤ EA := (Real.exp_pos _).le
    calc EA * B.MJ J ϰ ≤ EA * max (B.fG ϰ (min (J : ℝ) (0.9 * B.s1 * ϰ))) (B.fG ϰ J) := by
          gcongr
      _ = max (EA * B.fG ϰ (min (J : ℝ) (0.9 * B.s1 * ϰ))) (EA * B.fG ϰ J) :=
          mul_max_of_nonneg _ _ hEA
      _ ≤ _ := max_le hflo hfJ
  have hk : EA * Real.exp (-(κ₁ * ϰ)) ≤ X := exp_gain hκ₁ ht
  have hW0 : 0 ≤ Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ := by
    have := B.MJ_nonneg (J := J) hϰ0; positivity
  have hCt : C / t ^ 2 ≤ |C| * (1 / t) ^ 2 := by
    rw [one_div_pow, mul_one_div]; gcongr; exact le_abs_self _
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hQ : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  have hQ3 : (1 / t) ^ 3 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  have hin : EA * (Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ) ≤
      (1 + 4 * Real.exp 4 * (1 / t) ^ 3) * X := by
    have hJM : (J : ℝ) * (EA * B.MJ J ϰ) ≤ (1 / t) * (4 * Real.exp 4 * (1 / t) ^ 2 * X) :=
      mul_le_mul hJt hM (by have := B.MJ_nonneg (J := J) hϰ0; positivity) (by positivity)
    nlinarith
  calc ‖V189.gc I τ - SJI J τ‖ ≤ C / t ^ 2 * EA * (Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ) := h
    _ ≤ |C| * (1 / t) ^ 2 * EA * (Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ) := by gcongr
    _ = |C| * (1 / t) ^ 2 * (EA * (Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ)) := by ring
    _ ≤ |C| * (1 / t) ^ 2 * ((1 + 4 * Real.exp 4 * (1 / t) ^ 3) * X) := by gcongr
    _ ≤ |C| * (1 + 4 * Real.exp 4) * (1 / t) ^ 5 * X := by
        have hC0 := abs_nonneg C
        have e1 : |C| * (1 / t) ^ 2 * ((1 + 4 * Real.exp 4 * (1 / t) ^ 3) * X) =
            |C| * X * ((1 / t) ^ 2 + 4 * Real.exp 4 * ((1 / t) ^ 2 * (1 / t) ^ 3)) := by ring
        have e2 : |C| * (1 + 4 * Real.exp 4) * (1 / t) ^ 5 * X =
            |C| * X * ((1 / t) ^ 5 + 4 * Real.exp 4 * (1 / t) ^ 5) := by ring
        rw [e1, e2, ← pow_add]
        gcongr


/-! ### The segment, `1.4 ≤ σ ≤ √15`: Lemma P189 (a) -/

/-- The hypothesis of Lemma P189 (a) of v189. -/
def H189a (C : ℝ) : Prop :=
  ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
    ‖ε‖ ≤ C * t ∧ V189.gc I (t * (1 + σ * I)) =
      cexp (I * Vcl / (2 * (t * (1 + σ * I)))) * (((√(2 / √3) : ℝ) : ℂ) + ε)

lemma re_le_m {t σ m : ℝ} (ht : 0 < t) (hm : σ ≤ 2 * m * (1 + σ ^ 2)) :
    Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) ≤ Vcl * m / t := by
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hq : σ / (1 + σ ^ 2) ≤ 2 * m := by rw [div_le_iff₀ hD]; linarith
  have hV0 : 0 ≤ Vcl := by linarith [V210.Vcl_ge]
  calc Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) = Vcl / 2 * (σ / (1 + σ ^ 2)) / t := by
        field_simp
    _ ≤ Vcl / 2 * (2 * m) / t := by gcongr
    _ = Vcl * m / t := by ring

lemma e_bounds : 2.7182818 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.7182819 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

lemma num_2365 : Vcl * 0.2365 ≤ Ex := by
  obtain ⟨hs1, hs2⟩ := sV_bounds
  have hV : Vcl = √Vcl ^ 2 := Vcl_eq_sq
  rw [Ex]; generalize √Vcl = s at hs1 hs2 hV; rw [hV]; nlinarith

lemma num_015 : Vcl * 0.15 + 0.02 ≤ Ex := by
  have hE := Ex_ge
  linarith [V210.Vcl_le']

lemma m_2365 {σ : ℝ} (h : 1.4 ≤ σ) : σ ≤ 2 * 0.2365 * (1 + σ ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ σ - 0.7 by linarith)]

lemma m_015 {σ : ℝ} (h : 3 ≤ σ) : σ ≤ 2 * 0.15 * (1 + σ ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ σ - 1 / 3 by linarith)]

/-- The segment for `1.4 ≤ σ ≤ √15`, from Lemma P189 (a). -/
lemma seg_P189a {C K ρ κ t σ : ℝ} {J : ℕ} (h189 : H189a C)
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j) (hρ : ρ = 0.16) (hκ : κ = √Vcl / 8)
    (ht : 0 < t) (ht20 : t ≤ 1 / 20) (hσ0 : 1.4 ≤ σ) (hσ : σ ≤ √15) (hJ : (J : ℝ) ≤ κ / t) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      2 * (√(2 / √3) + |C| + √(2 / √3) * (K * Real.exp 1) + 1) * (1 / t) ^ 5 *
        Real.exp (Ex / t) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set ϰ := 1 / (t * (1 + σ ^ 2))
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  obtain ⟨hs1, hs2⟩ := sV_bounds
  obtain ⟨he1, he2⟩ := e_bounds
  have hV : Vcl = √Vcl ^ 2 := Vcl_eq_sq
  have ht1 : t ≤ 1 := by linarith
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  obtain ⟨ε, hε, hg⟩ := h189 t σ ht ht20 (by linarith) hσ
  have hA1 : cexp (I * Vcl / (2 * (t * (1 + σ * I)))) = cexp (A1 / τ) := by
    rw [A1]; congr 1; simp only [τ]
    generalize ((t : ℂ) * (1 + σ * I)) = y
    rw [mul_comm (2 : ℂ) y, ← div_div]; ring
  rw [hA1] at hg
  have hA : ‖cexp (A1 / τ)‖ = Real.exp (Vcl / 2 * σ * ϰ) := by
    rw [Complex.norm_exp, re_A1_seg ht]
  set EA := Real.exp (Vcl / 2 * σ * ϰ)
  set X := Real.exp (Ex / t)
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  -- the partial sums and the exponent, in two ranges
  have key : EA * (1 + ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1)) ≤
      2 * (1 / t) ^ 2 * X := by
    have hsplit : ∀ a m : ℝ, 0 ≤ a → ‖τ‖ ≤ a * t → σ ≤ 2 * m * (1 + σ ^ 2) →
        Vcl * m + κ * max 0 (κ * a / (Real.exp 1 * ρ) - 1) ≤ Ex →
        EA * (1 + ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1)) ≤
          2 * (1 / t) ^ 2 * X := by
      intro a m ha hτa hm hE
      have hS := sum_bP_stirling hK hρ0 ht (by linarith) (by linarith) ha hJ hτa
      set M := max 0 (κ * a / (Real.exp 1 * ρ) - 1)
      have hM0 : 0 ≤ M := le_max_left _ _
      have hS' : ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1) ≤
          (1 / t) ^ 2 * Real.exp (κ * M / t) := by
        rw [div_le_iff₀ (by positivity)]
        refine hS.trans ?_
        have : 0 ≤ (1 / t) ^ 2 * Real.exp (κ * M / t) := by positivity
        nlinarith
      have hEA : EA ≤ Real.exp (Vcl * m / t) := Real.exp_le_exp.2 (re_le_m ht hm)
      have h2 : Real.exp (Vcl * m / t) * Real.exp (κ * M / t) ≤ X := by
        rw [← Real.exp_add, ← add_div]
        exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hE ht.le)
      have h3 : Real.exp (Vcl * m / t) ≤ X := by
        refine le_trans ?_ h2
        have := Real.one_le_exp (show 0 ≤ κ * M / t by positivity)
        nlinarith [Real.exp_pos (Vcl * m / t)]
      have hq2 : 1 ≤ (1 / t) ^ 2 := one_le_pow₀ h1t
      calc EA * (1 + ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1))
          ≤ Real.exp (Vcl * m / t) * (1 + (1 / t) ^ 2 * Real.exp (κ * M / t)) := by gcongr
        _ = Real.exp (Vcl * m / t) +
            (1 / t) ^ 2 * (Real.exp (Vcl * m / t) * Real.exp (κ * M / t)) := by ring
        _ ≤ (1 / t) ^ 2 * X + (1 / t) ^ 2 * X := by
            gcongr; nlinarith [Real.exp_pos (Ex / t)]
        _ = 2 * (1 / t) ^ 2 * X := by ring
    have hτn : ‖τ‖ = t * √(1 + σ ^ 2) := by
      simp only [τ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_eq_sqrt_sq_add_sq]
      simp
    have hσ2 : 0 ≤ σ := by linarith
    rcases le_total σ 3 with h3 | h3
    · refine hsplit 3.17 0.2365 (by norm_num) ?_ (m_2365 hσ0) ?_
      · have h9 : σ ^ 2 ≤ 9 := by
          have := pow_le_pow_left₀ hσ2 h3 2; norm_num at this; linarith
        rw [hτn, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ ht.le
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      · have hq : κ * 3.17 / (Real.exp 1 * ρ) - 1 ≤ 0 := by
          rw [hρ, sub_nonpos, div_le_one (by positivity)]; linarith
        rw [max_eq_left hq, mul_zero, add_zero]; exact num_2365
    · refine hsplit 4 0.15 (by norm_num) ?_ (m_015 h3) ?_
      · exact norm_tau_le ht (abs_le.2 ⟨by linarith [Real.sqrt_nonneg 15], hσ⟩)
      · have hq : κ * 4 / (Real.exp 1 * ρ) - 1 ≤ 0.1583 := by
          rw [hρ, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
        have hm : max 0 (κ * 4 / (Real.exp 1 * ρ) - 1) ≤ 0.1583 := max_le (by norm_num) hq
        have hM : κ * max 0 (κ * 4 / (Real.exp 1 * ρ) - 1) ≤ 0.1259325 * 0.1583 :=
          mul_le_mul hk2 hm (le_max_left _ _) (by norm_num)
        have := num_015
        linarith
  -- assemble
  have e : V189.gc I τ - SJI J τ =
      cexp (A1 / τ) * (((sq : ℝ) : ℂ) + ε - ((sq : ℝ) : ℂ) *
        ∑ j ∈ Finset.range J, V190.bP j * τ ^ j) := by
    rw [hg, SJI, sq3]; ring
  rw [e, norm_mul, hA]
  have hn : ‖((sq : ℝ) : ℂ) + ε - ((sq : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤
      sq + |C| + sq * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq0]
    have h1 := norm_add_le ((sq : ℝ) : ℂ) ε
    rw [Complex.norm_real, Real.norm_of_nonneg hsq0] at h1
    have h2 : ‖ε‖ ≤ |C| := hε.trans (by
      calc C * t ≤ |C| * t := by gcongr; exact le_abs_self _
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _)
    linarith
  set S := ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
  set Ks := K * Real.exp 1 + 1
  have hKs : 0 < Ks := by positivity
  have hb : sq + |C| + sq * S ≤ (sq + |C| + sq * (K * Real.exp 1) + 1) *
      (1 + S / Ks) := by
    have e2 : S = Ks * (S / Ks) := by field_simp
    have hS0 : 0 ≤ S / Ks := by positivity
    have hKe : 0 ≤ K * Real.exp 1 := by positivity
    calc sq + |C| + sq * S = sq + |C| + sq * Ks * (S / Ks) := by rw [mul_assoc, ← e2]
      _ ≤ (sq + |C| + sq * (K * Real.exp 1) + 1) * (1 + S / Ks) := by
          simp only [Ks]
          nlinarith [mul_nonneg (abs_nonneg C) hS0, mul_nonneg hsq0 hKe]
  have hEA0 : 0 ≤ EA := (Real.exp_pos _).le
  have hq5 : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  calc EA * ‖((sq : ℝ) : ℂ) + ε - ((sq : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
      ≤ EA * ((sq + |C| + sq * (K * Real.exp 1) + 1) * (1 + S / Ks)) := by
        gcongr; exact hn.trans hb
    _ = (sq + |C| + sq * (K * Real.exp 1) + 1) * (EA * (1 + S / Ks)) := by ring
    _ ≤ (sq + |C| + sq * (K * Real.exp 1) + 1) * (2 * (1 / t) ^ 2 * X) := by gcongr
    _ ≤ _ := by
        have hX0 : 0 ≤ X := (Real.exp_pos _).le
        have hc : 0 ≤ sq + |C| + sq * (K * Real.exp 1) + 1 := by positivity
        calc (sq + |C| + sq * (K * Real.exp 1) + 1) * (2 * (1 / t) ^ 2 * X)
            = 2 * (sq + |C| + sq * (K * Real.exp 1) + 1) * ((1 / t) ^ 2 * X) := by ring
          _ ≤ 2 * (sq + |C| + sq * (K * Real.exp 1) + 1) * ((1 / t) ^ 5 * X) := by gcongr
          _ = _ := by ring


/-! ### `σ ≤ 0`, the arc, and the partial sums on `|τ| ≤ 4t` -/

/-- `|Σ_{j<J} b_jτ^j| ≤ Ke·t^{−2}e^{0.02/t}` for `|τ| ≤ 4t`. -/
lemma sum4 {K ρ κ t : ℝ} {J : ℕ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j)
    (hρ : ρ = 0.16) (hκ : κ = √Vcl / 8) (ht : 0 < t) (hJ : (J : ℝ) ≤ κ / t) {z : ℂ}
    (hz : ‖z‖ ≤ 4 * t) :
    ‖∑ j ∈ Finset.range J, V190.bP j * z ^ j‖ ≤
      K * Real.exp 1 * (1 / t) ^ 2 * Real.exp (0.02 / t) := by
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  obtain ⟨he1, he2⟩ := e_bounds
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  refine (sum_bP_stirling hK hρ0 ht (by linarith) (by linarith) (by norm_num) hJ hz).trans ?_
  gcongr
  have hq : κ * 4 / (Real.exp 1 * ρ) - 1 ≤ 0.1583 := by
    rw [hρ, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have hm : max 0 (κ * 4 / (Real.exp 1 * ρ) - 1) ≤ 0.1583 := max_le (by norm_num) hq
  have := mul_le_mul hk2 hm (le_max_left _ _) (by norm_num)
  linarith

lemma num_8 : Vcl / 8 + 0.02 ≤ Ex := by
  have hE := Ex_ge
  linarith [V210.Vcl_le']

/-- The segment for `−√15 ≤ σ ≤ 0`, from Lemma P189 (b). -/
lemma seg_neg {C' K ρ κ t σ : ℝ} {J : ℕ} (h189 : H189 C')
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j) (hρ : ρ = 0.16) (hκ : κ = √Vcl / 8)
    (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ0 : σ ≤ 0) (hσ : -√15 ≤ σ) (hJ : (J : ℝ) ≤ κ / t) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      (|C'| + √(2 / √3) * (K * Real.exp 1)) * (1 / t) ^ 5 * Real.exp (Ex / t) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hq2 : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  set X := Real.exp (Ex / t)
  have hE := num_8
  have hX8 : Real.exp (Vcl / (8 * t)) ≤ X := Real.exp_le_exp.2 (by
    rw [show Vcl / (8 * t) = Vcl / 8 / t by ring]
    exact div_le_div_of_nonneg_right (by linarith) ht.le)
  have hX2 : Real.exp (0.02 / t) ≤ X := Real.exp_le_exp.2
    (div_le_div_of_nonneg_right (by linarith [V210.Vcl_ge]) ht.le)
  have hg : ‖V189.gc I τ‖ ≤ |C'| * (1 / t) ^ 5 * X := by
    refine (h189 t σ ht ht1 hσ hσ0).trans ?_
    have hC : C' / t ^ 2 ≤ |C'| * (1 / t) ^ 5 := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul (le_abs_self _) hq2 (by positivity) (abs_nonneg _)
    exact mul_le_mul hC hX8 (Real.exp_pos _).le (by positivity)
  have hσa : |σ| ≤ √15 := abs_le.2 ⟨hσ, by linarith [Real.sqrt_nonneg 15]⟩
  have hS := sum4 hK hρ hκ ht hJ (norm_tau_le ht hσa)
  have hSJ : ‖SJI J τ‖ ≤ sq * (K * Real.exp 1) * (1 / t) ^ 5 * X := by
    rw [SJI, norm_mul, norm_mul, sq3, Complex.norm_real, Real.norm_of_nonneg hsq0,
      Complex.norm_exp]
    have h1 : Real.exp (A1 / τ).re ≤ 1 := Real.exp_le_one_iff.2 (re_A1_le_neg ht hσ0)
    calc sq * Real.exp (A1 / τ).re * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
        ≤ sq * 1 * (K * Real.exp 1 * (1 / t) ^ 2 * Real.exp (0.02 / t)) := by gcongr
      _ ≤ sq * 1 * (K * Real.exp 1 * (1 / t) ^ 5 * X) := by gcongr
      _ = _ := by ring
  calc ‖V189.gc I τ - SJI J τ‖ ≤ ‖V189.gc I τ‖ + ‖SJI J τ‖ := norm_sub_le _ _
    _ ≤ |C'| * (1 / t) ^ 5 * X + sq * (K * Real.exp 1) * (1 / t) ^ 5 * X := add_le_add hg hSJ
    _ = _ := by ring

/-- The arc `|τ| = 4t`: `|S(τ)| ≤ (2/√3)^{1/2}Ke·t^{−5}e^{E/t}`. -/
lemma arc_S {K ρ κ t : ℝ} {J : ℕ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j)
    (hρ : ρ = 0.16) (hκ : κ = √Vcl / 8) (ht : 0 < t) (ht1 : t ≤ 1) (hJ : (J : ℝ) ≤ κ / t)
    (θ : ℝ) :
    ‖SJI J (circleMap 0 (4 * t) θ)‖ ≤
      √(2 / √3) * (K * Real.exp 1) * (1 / t) ^ 5 * Real.exp (Ex / t) := by
  set τ := circleMap 0 (4 * t) θ
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hq2 : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  have hτn : ‖τ‖ = 4 * t := by rw [norm_circleMap_zero, abs_of_pos (by linarith)]
  have hS := sum4 hK hρ hκ ht hJ hτn.le
  have hA : Real.exp (A1 / τ).re ≤ Real.exp (Vcl / (8 * t)) :=
    Real.exp_le_exp.2 (re_A1_arc ht)
  have hE := num_8
  have hX : Real.exp (Vcl / (8 * t)) * Real.exp (0.02 / t) ≤ Real.exp (Ex / t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show Vcl / (8 * t) + 0.02 / t = (Vcl / 8 + 0.02) / t by ring]
    exact div_le_div_of_nonneg_right hE ht.le
  rw [SJI, norm_mul, norm_mul, sq3, Complex.norm_real, Real.norm_of_nonneg hsq0, Complex.norm_exp]
  calc sq * Real.exp (A1 / τ).re * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
      ≤ sq * Real.exp (Vcl / (8 * t)) * (K * Real.exp 1 * (1 / t) ^ 2 * Real.exp (0.02 / t)) := by
        gcongr
    _ = sq * (K * Real.exp 1) * (1 / t) ^ 2 * (Real.exp (Vcl / (8 * t)) * Real.exp (0.02 / t)) := by
        ring
    _ ≤ sq * (K * Real.exp 1) * (1 / t) ^ 5 * Real.exp (Ex / t) := by gcongr


/-! ### The contour -/

/-- `‖𝒥 − M_J‖` from pointwise bounds `Cs·Q·X` on the segment and `Ds·Q·X` on the arc. -/
lemma Jstar_bound_gen {t n Cs Ds Q X : ℝ} {J : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hn : 0 ≤ n)
    (hseg : ∀ σ : ℝ, |σ| ≤ √15 →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤ Cs * Q * X)
    (harc : ∀ θ : ℝ, ‖SJI J (circleMap 0 (4 * t) θ)‖ ≤ Ds * Q * X) :
    ‖Jstar t n - MJI J n‖ ≤
      (2 * π)⁻¹ * (2 * √15 + 2 * π) * (Cs + 4 * Ds) * Q * X * Real.exp (n * t) := by
  set En := Real.exp (n * t)
  have hl : 0 ≤ lamB := Real.sqrt_nonneg _
  have hCs : 0 ≤ Cs * Q * X := (norm_nonneg _).trans (hseg 0 (by simp))
  have hDs : 0 ≤ Ds * Q * X := (norm_nonneg _).trans (harc 0)
  have hseg' : ‖∫ σ in (-lamB)..lamB, (V189.gc I ((t : ℂ) * (1 + σ * I)) -
      SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)‖ ≤
      Cs * Q * X * En * (2 * lamB) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -lamB) (b := lamB)
      (C := Cs * Q * X * En) (f := fun σ : ℝ ↦ (V189.gc I ((t : ℂ) * (1 + σ * I)) -
        SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I))
      (fun σ hσ ↦ ?_)
    · rwa [show |lamB - -lamB| = 2 * lamB by rw [abs_of_nonneg (by linarith)]; ring] at h
    · rw [uIoc_of_le (by linarith)] at hσ
      have hσ' : |σ| ≤ √15 := abs_le.2 ⟨hσ.1.le, hσ.2⟩
      have hp := hseg σ hσ'
      have hen : ‖cexp (n * ((t : ℂ) * (1 + σ * I)))‖ = En := by
        rw [Complex.norm_exp]; congr 1; simp
      have htI : ‖(t : ℂ) * I‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact ht1
      rw [norm_mul, norm_mul, hen]
      calc ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ * En *
            ‖(t : ℂ) * I‖ ≤ Cs * Q * X * En * 1 := by gcongr
        _ = Cs * Q * X * En := mul_one _
  have harc' : ‖∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
      (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))‖ ≤
      4 * (Ds * Q * X) * En * (2 * π) := by
    have hth : th0 ≤ 2 * π - th0 := by linarith [th0_le_pi]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := th0) (b := 2 * π - th0)
      (C := 4 * (Ds * Q * X) * En) (f := fun θ : ℝ ↦ (circleMap 0 (4 * t) θ * I) *
        (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))) (fun θ hθ ↦ ?_)
    · refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_of_nonneg (by linarith)]; linarith [th0_nonneg]
    · rw [uIoc_of_le hth] at hθ
      set τ := circleMap 0 (4 * t) θ
      have hτn : ‖τ‖ = 4 * t := by rw [norm_circleMap_zero, abs_of_pos (by linarith)]
      have hre : τ.re = 4 * t * Real.cos θ := by
        simp only [τ, circleMap, zero_add]
        rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
        ring
      have hc := cos_arc ⟨hθ.1.le, hθ.2⟩
      have hret : τ.re ≤ t := by rw [hre]; nlinarith
      have hen : ‖cexp (n * τ)‖ ≤ En := by
        rw [Complex.norm_exp, re_ofReal_mul]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hret hn)
      rw [norm_mul, norm_mul, hτn, Complex.norm_I, mul_one, norm_mul]
      calc 4 * t * (‖SJI J τ‖ * ‖cexp (n * τ)‖) ≤ 4 * 1 * ((Ds * Q * X) * En) := by
            gcongr
            exact harc θ
        _ = 4 * (Ds * Q * X) * En := by ring
  rw [Jstar_sub ht n J, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  rw [h2]
  have hlam : lamB = √15 := rfl
  have hEn : 0 ≤ En := (Real.exp_pos _).le
  calc (2 * π)⁻¹ * ‖(∫ σ in (-lamB)..lamB, (V189.gc I ((t : ℂ) * (1 + σ * I)) -
          SJI J ((t : ℂ) * (1 + σ * I))) * cexp (n * ((t : ℂ) * (1 + σ * I))) *
          ((t : ℂ) * I)) - ∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
          (SJI J (circleMap 0 (4 * t) θ) * cexp (n * circleMap 0 (4 * t) θ))‖
      ≤ (2 * π)⁻¹ * (Cs * Q * X * En * (2 * lamB) + 4 * (Ds * Q * X) * En * (2 * π)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hseg' harc')
    _ ≤ (2 * π)⁻¹ * ((Cs + 4 * Ds) * Q * X * En * (2 * lamB) +
          (Cs + 4 * Ds) * Q * X * En * (2 * π)) := by
        have h0 : 0 ≤ (2 * π)⁻¹ := by positivity
        have hl2 : 0 ≤ 2 * lamB := by positivity
        have hp2 : 0 ≤ 2 * π := by positivity
        have ha := mul_nonneg hCs hEn
        have hb := mul_nonneg hDs hEn
        refine mul_le_mul_of_nonneg_left ?_ h0
        have e1 : (Cs + 4 * Ds) * Q * X * En = Cs * Q * X * En + 4 * (Ds * Q * X * En) := by ring
        have e2 : 4 * (Ds * Q * X) * En = 4 * (Ds * Q * X * En) := by ring
        rw [e1, e2]
        have i1 : Cs * Q * X * En * (2 * lamB) ≤
            (Cs * Q * X * En + 4 * (Ds * Q * X * En)) * (2 * lamB) := by
          gcongr; linarith
        have i2 : 4 * (Ds * Q * X * En) * (2 * π) ≤
            (Cs * Q * X * En + 4 * (Ds * Q * X * En)) * (2 * π) := by
          gcongr; linarith
        linarith
    _ = _ := by rw [hlam]; ring


/-! ### The explicit data -/

lemma saddleX_rr : 0.27475 ≤ saddleX.rr ∧ saddleX.rr ≤ 0.3654 := by
  constructor
  · exact le_min saddleX_sp_re (by linarith [saddleX_sm_re])
  · refine (min_le_left _ _).trans ((re_le_norm _).trans ?_)
    change ‖spX 0.35‖ ≤ 0.3654
    refine (norm_spX (by norm_num [abs_of_pos])).trans ?_
    norm_num [abs_of_pos]

lemma saddleX_h1 : saddleX.rr ^ 2 / 2 < 0.16 := by
  obtain ⟨h1, h2⟩ := saddleX_rr; nlinarith

lemma saddleX_h2 : (0.16 : ℝ) < saddleX.R ^ 2 / 2 := by
  change (0.16 : ℝ) < 0.57 ^ 2 / 2; norm_num

/-- `𝔟_i` of the explicit saddle data, with `ρ = 0.16`. -/
def BX : BD := saddleX.bdR 0.16 saddleX_h1 saddleX_h2

lemma BX_ρ : BX.ρ = 0.16 := rfl

lemma BX_s1 : 0.0188 ≤ 0.9 * BX.s1 ∧ 0.9 * BX.s1 ≤ BX.ρ := by
  obtain ⟨h1, h2⟩ := saddleX_rr
  change 0.0188 ≤ 0.9 * (saddleX.rr ^ 2 / 2) ∧ 0.9 * (saddleX.rr ^ 2 / 2) ≤ 0.16
  constructor <;> nlinarith

lemma BX_κ₁ : 0.0188 ≤ min saddleX.κL BX.s1 := by
  obtain ⟨h1, h2⟩ := saddleX_rr
  have hs : BX.s1 = saddleX.rr ^ 2 / 2 := rfl
  have hd : saddleX.d = 0.35 := rfl
  refine le_min (le_trans ?_ saddleX.κL_ge) (by rw [hs]; nlinarith)
  refine le_min (le_min ?_ (by norm_num)) (by nlinarith)
  rw [hd]; norm_num

/-- `J′(n) = ⌊κ/t_n⌋ = ⌊√n/4⌋` for `κ = √V/8`. -/
lemma Jpn_eq {n : ℝ} (hn : 0 < n) : Jpn (√Vcl / 8) n = ⌊√n / 4⌋₊ := by
  rw [Jpn]
  congr 1
  have h := inv_two_tn hn
  have ht := tn_pos Vcl_pos hn
  have hs := Real.sqrt_pos.2 Vcl_pos
  have e : 1 / tn Vcl n = 2 * (√n / √Vcl) := by
    rw [← h]; field_simp
  rw [div_eq_mul_one_div, e]; field_simp; ring


/-! ### Theorems 224 (with the exponent 0.994) and 225 -/

/-- **Theorem 224** of v212, with the exponent `0.994` in place of `0.9·√V = 0.9067`.

[formalises: v212 Theorem 224 (exponent 0.994)]

Scope: `|W*(n) − W_{J′(n)}(n)| ≤ C·e^{0.994√n}` for `n ≥ N`, `J′(n) = ⌊√n/4⌋` (`= ⌊κ/t_n⌋` with
`κ = √V/8`, `Jpn_eq`); `W*`, `W_J` and `b_j` as in Theorem 222 (`theorem222`). v212 proves the
exponent `0.9067` (with a power of `n`) from the computer-assisted Lemma P248 (`ρ_i = 0.28`); here
the Morse map is the explicit one of `MinusMorseX.lean` (`ρ = 0.16`, `κ₁ ≥ 0.0188`), which
gives the exponent `0.994` that Theorem 225 needs. The constants `C`, `N` are not explicit. -/
theorem wstar_cut : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖Wstar Vcl n - (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤ C * Real.exp (0.994 * √(n : ℝ)) := by
  set D := saddleX
  set B := BX
  obtain ⟨t₀, ht₀, ht₀1, hF⟩ := D.hFormR 0.16 saddleX_h1 saddleX_h2
  obtain ⟨C, hC⟩ := B.P247_b ht₀ ht₀1 D.κL_pos hF
  obtain ⟨K, hK⟩ := B.bP_bound ht₀ D.κL_pos hF
  obtain ⟨C', hC'⟩ := V189.lemmaP189_b
  obtain ⟨C'', hC''⟩ := V189.lemmaP189_a
  have hP : H247 B t₀ (min D.κL B.s1) C := hC
  have h189 : H189 C' := hC'
  have h189a : H189a C'' := hC''
  have hρ : B.ρ = 0.16 := BX_ρ
  rw [hρ] at hK
  obtain ⟨hs1, hs1'⟩ := BX_s1
  have hκ₁ := BX_κ₁
  have hV := Vcl_pos
  set κ := √Vcl / 8 with hκ
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  set Ce := K * Real.exp 1
  have hCe : 0 ≤ Ce := by positivity
  set Cs := |C| * (1 + 4 * Real.exp 4) + 2 * (sq + |C''| + sq * Ce + 1) + (|C'| + sq * Ce)
  set Ds := sq * Ce
  set K0 := (2 * π)⁻¹ * (2 * √15 + 2 * π) * (Cs + 4 * Ds)
  set δ := min (min t₀ (1 / 20)) (0.9 * B.s1 / 8)
  have hs0 := B.hs1
  have hδ : 0 < δ := lt_min (lt_min ht₀ (by norm_num)) (by positivity)
  refine ⟨2 * |K0| * (Nat.factorial 5 * (1 / 0.002) ^ 5), Vcl / (4 * δ ^ 2) + 1,
    fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn0' : 0 < n := by exact_mod_cast hn0
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have htδ : t ≤ δ := by
    rw [show t = √(Vcl / (4 * n)) from rfl, Real.sqrt_le_left hδ.le,
      div_le_iff₀ (by positivity)]
    have : Vcl / (4 * δ ^ 2) ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have ht0 : t ≤ t₀ := htδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht20 : t ≤ 1 / 20 := htδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htlo : t ≤ 0.9 * B.s1 / 8 := htδ.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  set J := Jpn κ n
  have hJ : (J : ℝ) ≤ κ / t := Nat.floor_le (by positivity)
  have hJ' : κ / t - 1 ≤ J := by
    have := Nat.lt_floor_add_one (κ / t); simp only [J, Jpn]; linarith
  have hJ1 : 1 ≤ J := by
    have : 2 ≤ κ / t := by rw [le_div_iff₀ ht]; linarith
    have : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  set Q := (1 / t) ^ 5
  set X := Real.exp (Ex / t)
  have hQX : 0 ≤ Q * X := by positivity
  have hseg : ∀ σ : ℝ, |σ| ≤ √15 →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤ Cs * Q * X := by
    intro σ hσ
    have hσ1 := abs_le.1 hσ
    have c1 : 0 ≤ |C| * (1 + 4 * Real.exp 4) * Q * X := by positivity
    have c2 : 0 ≤ 2 * (sq + |C''| + sq * Ce + 1) * Q * X := by positivity
    have c3 : 0 ≤ (|C'| + sq * Ce) * Q * X := by positivity
    have e : Cs * Q * X = |C| * (1 + 4 * Real.exp 4) * Q * X +
        2 * (sq + |C''| + sq * Ce + 1) * Q * X + (|C'| + sq * Ce) * Q * X := by ring
    rw [e]
    rcases le_total σ 0 with h0 | h0
    · have := seg_neg h189 hK rfl hκ ht (by linarith) h0 hσ1.1 hJ
      linarith
    rcases le_total σ 1.4 with h14 | h14
    · have := seg_P247 B hP hρ hκ₁ hs1 hs1' hκ ht ht0 ht1 htlo h0 h14 hJ1 hJ hJ'
      linarith
    · have := seg_P189a h189a hK rfl hκ ht ht20 h14 hσ1.2 hJ
      linarith
  have harc : ∀ θ : ℝ, ‖SJI J (circleMap 0 (4 * t) θ)‖ ≤ Ds * Q * X :=
    fun θ ↦ arc_S hK rfl hκ ht ht1 hJ θ
  have hb := Jstar_bound_gen ht ht1 hn0.le hseg harc
  -- the exponent
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := n_mul_tn hn0
  have hXE : X * Real.exp (n * t) =
      Real.exp (-(0.002 / t)) * Real.exp (0.994 * √(n : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, hnt]
    congr 1
    have h2 : 1 / (2 * t) = √(n : ℝ) / √Vcl := inv_two_tn hn0
    have hsV := Real.sqrt_pos.2 hV
    have e : 0.994 * √(n : ℝ) = 0.497 * √Vcl / t := by
      have e1 : 1 / t = 2 * (√(n : ℝ) / √Vcl) := by rw [← h2]; field_simp
      rw [div_eq_mul_one_div, e1]; field_simp; ring
    rw [e, Ex]; field_simp; ring
  have hQ : Q * Real.exp (-(0.002 / t)) ≤ Nat.factorial 5 * (1 / 0.002) ^ 5 := by
    have h := V210.exp_neg_div_le (c := 0.002) (by norm_num) ht 5
    calc Q * Real.exp (-(0.002 / t)) ≤ (1 / t) ^ 5 * (Nat.factorial 5 * (t / 0.002) ^ 5) := by
          gcongr
      _ = Nat.factorial 5 * (1 / 0.002) ^ 5 := by
          rw [div_pow, div_pow, one_pow]; field_simp
  have hb' : ‖Jstar t n - MJI J n‖ ≤
      |K0| * (Nat.factorial 5 * (1 / 0.002) ^ 5) * Real.exp (0.994 * √(n : ℝ)) := by
    refine hb.trans ?_
    have e : K0 * Q * X * Real.exp (n * t) =
        K0 * (Q * Real.exp (-(0.002 / t))) * Real.exp (0.994 * √(n : ℝ)) := by
      rw [mul_assoc (K0 * Q), hXE]; ring
    rw [show (2 * π)⁻¹ * (2 * √15 + 2 * π) * (Cs + 4 * Ds) * Q * X * Real.exp (n * t) =
      K0 * Q * X * Real.exp (n * t) by rfl, e]
    have hq0 : 0 ≤ Q * Real.exp (-(0.002 / t)) := by positivity
    have hE := (Real.exp_pos (0.994 * √(n : ℝ))).le
    calc K0 * (Q * Real.exp (-(0.002 / t))) * Real.exp (0.994 * √(n : ℝ))
        ≤ |K0| * (Q * Real.exp (-(0.002 / t))) * Real.exp (0.994 * √(n : ℝ)) := by
          gcongr; exact le_abs_self _
      _ ≤ |K0| * (Nat.factorial 5 * (1 / 0.002) ^ 5) * Real.exp (0.994 * √(n : ℝ)) := by
          gcongr
  rw [← Jpn_eq hn0]
  refine (Wstar_sub hn0' J).trans ?_
  calc 2 * ‖Jstar t n - MJI J n‖ ≤ 2 * (|K0| * (Nat.factorial 5 * (1 / 0.002) ^ 5) *
        Real.exp (0.994 * √(n : ℝ))) := by gcongr
    _ = _ := by ring


/-- **Theorem 225** of v212 (Conjecture 1 with explicit cuts).

[formalises: v212 Theorem 225]

Scope: `|OE(n) − M_{J(n)}(n) − (−1)ⁿW_{J′(n)}(n)| ≤ C·e^{0.994√n}` for `n ≥ N`, with
`J′(n) = ⌊√n/4⌋` and `J(n) = ⌊0.26/t_n⌋ = ⌊0.26(4n/V)^{1/2}⌋` (`Jn`; v212 writes `⌊0.5162√n⌋`,
`0.52/√V = 0.51616…`). `M_J(n)` is `MJn` of v210 (the circle-integral form), `W_J(n)` is
`WJ bP` (as in Theorems 222 and 223), the Bessel forms are not formalised, and the coefficients
are those of the recipe (R) of v190 (`a_j = α_j`, `b_j = β_j` is Theorem 226 of v213). `C`, `N`
are not explicit. The proof: Corollary 73 (a) of v210 (`corollary73_a_final`) and `wstar_cut`. -/
theorem theorem225 : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖(V189.OE n : ℂ) - V210.MJn (V210.Jn Vcl n) n -
        (-1) ^ n * (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤ C * Real.exp (0.994 * √(n : ℝ)) := by
  obtain ⟨C₂, N₂, h2⟩ := wstar_cut
  obtain ⟨C₁, N₁, h1⟩ := V210.corollary73_a_final
  refine ⟨|C₁| + |C₂|, max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 := h1 n ((le_max_left _ _).trans hn)
  have hn2 := h2 n ((le_max_right _ _).trans hn)
  have hpm : ‖((-1 : ℂ)) ^ n‖ = 1 := by simp
  have e : (V189.OE n : ℂ) - V210.MJn (V210.Jn Vcl n) n -
      (-1) ^ n * (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ) =
      ((V189.OE n : ℂ) - V210.MJn (V210.Jn Vcl n) n - (-1) ^ n * Wstar Vcl n) +
        (-1) ^ n * (Wstar Vcl n - (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hpm, one_mul]
  have hE := (Real.exp_pos (0.994 * √(n : ℝ))).le
  calc _ ≤ C₁ * Real.exp (0.994 * √(n : ℝ)) + C₂ * Real.exp (0.994 * √(n : ℝ)) :=
        add_le_add hn1 hn2
    _ ≤ |C₁| * Real.exp (0.994 * √(n : ℝ)) + |C₂| * Real.exp (0.994 * √(n : ℝ)) := by
        gcongr <;> exact le_abs_self _
    _ = _ := by ring

end MockTheta.V211
