module

public import MockTheta.Theorem225
public import MockTheta.MinusMorseY
import Mathlib.Tactic

/-!
# v212: Theorem 224 (the cut `J′(n) = ⌊√n/4⌋` with the exponent `0.9·√V`)

The proof of `wstar_cut` (`Theorem225.lean`) with the saddle data `saddleY` (`MinusMorseY.lean`):
`ρ = 0.244` in Lemma P247 and `κ₁ ≥ 0.1142 ≥ 0.1125·V`. The integrand of `W*(n) − W_{J′}(n)` on
the segment `τ = t(1 + iσ)` is bounded by `t^{−5}e^{E/t}` with `E = V/5`, so that with
`n·t_n = V/(4t_n)` the bound is `O(n³e^{0.45V/t_n}) = O(n³e^{0.9√V√n})`:
for `0 ≤ σ ≤ 2` by Lemma P247 (b), where the gain `κ₁` beats `Re(A₁/τ) − E/t` (`quadY`) and the
end point `J` of `𝔐_J` needs `ρ ≥ 5κ/e` at `σ = 2` (`fGJ_expY`, four ranges of `σ`); for
`2 ≤ σ ≤ √15` by Lemma P189 (a), with `Re(A₁/τ) ≤ V/(5t)` there and `ρ ≥ 4κ/e` for the partial
sums; for `σ ≤ 0` and on the arc as in Theorem 225.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval Nat

noncomputable section

namespace MockTheta.V211

open V210 (tn Bj circle_split th0 th0_nonneg th0_le_pi cos_arc lamB tn_pos gamma_stirling Vcl
  Bj_radius differentiableOn_Bj_integrand Jint Wstar Wstar_eq WJ)

/-! ### The numbers -/

/-- The exponent `E = V/5` of the integrand on the segment. -/
def Ey : ℝ := Vcl / 5

/-- The gain `κ₁ ≥ 0.1142` beats `Re(A₁/τ)`: `Vσ/2 − k ≤ E(1 + σ²)`. -/
lemma quadY {k : ℝ} (hk : 0.1142 ≤ k) (σ : ℝ) : Vcl / 2 * σ - k ≤ Ey * (1 + σ ^ 2) := by
  have hV := V210.Vcl_le'
  have hV0 := V210.Vcl_ge
  rw [Ey]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Vcl) (sq_nonneg (σ - 5 / 4))]

/-- `e^{Re(A₁/τ)}·e^{−kϰ} ≤ e^{E/t}` for `k ≥ 0.1142`. -/
lemma exp_gainY {k t σ : ℝ} (hk : 0.1142 ≤ k) (ht : 0 < t) :
    Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) *
      Real.exp (-(k * (1 / (t * (1 + σ ^ 2))))) ≤ Real.exp (Ey / t) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have h := quadY hk σ
  have e : Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) + -(k * (1 / (t * (1 + σ ^ 2)))) =
      (Vcl / 2 * σ - k) / (1 + σ ^ 2) / t := by field_simp; ring
  rw [e, div_le_div_iff_of_pos_right ht, div_le_iff₀ hD]
  linarith

/-- The end point `J` on `0 ≤ σ ≤ b`, with `κ(1 + b²)/ρ ≤ Σ_{i<5}Lⁱ/i!`, `0 ≤ L ≤ 1`. -/
lemma BD.fGJ_le5 (B : BD) {t κ σ b L : ℝ} {J : ℕ} (ht : 0 < t) (hσb : σ ^ 2 ≤ b ^ 2)
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hy : κ * (1 + b ^ 2) / B.ρ ≤ ∑ i ∈ Finset.range 5, L ^ i / i !)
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
    refine le_trans ?_ (hy.trans (Real.sum_le_exp_of_nonneg hL0 5))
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

/-- `e^{Re(A₁/τ)}·fG(J) ≤ 4e⁴t^{−2}e^{E/t}` on `0 ≤ σ ≤ 2`. -/
lemma fGJ_expY (B : BD) (hρ : B.ρ = 0.244) {t κ σ : ℝ} {J : ℕ} (hκ : κ = √Vcl / 8)
    (ht : 0 < t) (ht1 : t ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 2) (hJ1 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) * B.fG (1 / (t * (1 + σ ^ 2))) J ≤
      4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (Ey / t) := by
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  obtain ⟨hs1, hs2⟩ := sV_bounds
  have hV : Vcl = √Vcl ^ 2 := Vcl_eq_sq
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hmain : ∀ L m b : ℝ, 0 ≤ L → L ≤ 1 → σ ^ 2 ≤ b ^ 2 →
      κ * (1 + b ^ 2) / B.ρ ≤ ∑ i ∈ Finset.range 5, L ^ i / i ! → σ ≤ 2 * m * (1 + σ ^ 2) →
      Vcl * m + κ * (L - 1) ≤ Ey →
      Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) * B.fG (1 / (t * (1 + σ ^ 2))) J ≤
        4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (Ey / t) := by
    intro L m b hL0 hL1 hσb hy hm hE
    have hf := B.fGJ_le5 ht hσb hL0 hL1 hy hJ1 hJ hJ'
    have hJ2 : (J : ℝ) + 1 / 2 ≤ 2 * (1 / t) := by
      have : κ / t ≤ 1 / t := by gcongr; linarith
      have : 1 / 2 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
      linarith
    have hsq : ((J : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
      calc ((J : ℝ) + 1 / 2) ^ 2 ≤ (2 * (1 / t)) ^ 2 := pow_le_pow_left₀ (by positivity) hJ2 2
        _ = 4 * (1 / t) ^ 2 := by ring
    have hex : Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) + κ * (L - 1) / t ≤ Ey / t := by
      have h1 := re_le_m ht hm
      have h2 : Vcl * m / t + κ * (L - 1) / t ≤ Ey / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hE ht.le
      linarith
    calc Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) * B.fG (1 / (t * (1 + σ ^ 2))) J
        ≤ Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2)))) *
          (Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * Real.exp (1 + κ * (L - 1) / t)) := by gcongr
      _ = Real.exp 3 * Real.exp 1 * ((J : ℝ) + 1 / 2) ^ 2 *
          Real.exp (Vcl / 2 * σ * (1 / (t * (1 + σ ^ 2))) + κ * (L - 1) / t) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp 3 * Real.exp 1 * (4 * (1 / t) ^ 2) * Real.exp (Ey / t) := by gcongr
      _ = 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (Ey / t) := by
          rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]; ring
  have hEy : ∀ m L : ℝ, √Vcl * (m - 1 / 5) + (L - 1) / 8 ≤ 0 → Vcl * m + κ * (L - 1) ≤ Ey := by
    intro m L h
    have hs0 : 0 < √Vcl := by linarith
    have h2 := mul_le_mul_of_nonneg_left h hs0.le
    rw [mul_zero] at h2
    have hV' : Vcl = √Vcl * √Vcl := (Real.mul_self_sqrt (by linarith [V210.Vcl_ge])).symm
    have h3 : Vcl * m = √Vcl * √Vcl * m := congrArg (· * m) hV'
    have h4 : Vcl / 5 = √Vcl * √Vcl / 5 := congrArg (· / 5) hV'
    rw [Ey, hκ]
    nlinarith
  have hy : ∀ b L : ℝ, 0.1259325 * (1 + b ^ 2) / 0.244 ≤
      ∑ i ∈ Finset.range 5, L ^ i / i ! → κ * (1 + b ^ 2) / B.ρ ≤
        ∑ i ∈ Finset.range 5, L ^ i / i ! := by
    intro b L h
    refine le_trans ?_ h
    rw [hρ]; gcongr
  rcases le_total σ 1.475 with h1 | h1
  · refine hmain 0.495 (1 / 4) 1.475 (by norm_num) (by norm_num) (by nlinarith)
      (hy _ _ (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by nlinarith [sq_nonneg (σ - 1)])
      (hEy _ _ (by nlinarith))
  rcases le_total σ 1.745 with h2 | h2
  · refine hmain 0.738 0.2323 1.745 (by norm_num) (by norm_num) (by nlinarith)
      (hy _ _ (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ σ - 0.7 by linarith)])
      (hEy _ _ (by nlinarith))
  rcases le_total σ 1.905 with h3 | h3
  · refine hmain 0.873 0.2157 1.905 (by norm_num) (by norm_num) (by nlinarith)
      (hy _ _ (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ σ - 0.6 by linarith)])
      (hEy _ _ (by nlinarith))
  · refine hmain 0.951 0.2058 2 (by norm_num) (by norm_num) (by nlinarith)
      (hy _ _ (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by nlinarith [mul_nonneg (sub_nonneg.2 h3) (show (0 : ℝ) ≤ σ - 0.53 by linarith)])
      (hEy _ _ (by nlinarith))


/-! ### The segment, `0 ≤ σ ≤ 2`: Lemma P247 (b) -/

/-- The segment for `0 ≤ σ ≤ 2`, from Lemma P247 (b). -/
lemma seg_P247Y (B : BD) {t₀ κ₁ C κ t σ : ℝ} {J : ℕ} (hP : H247 B t₀ κ₁ C)
    (hρ : B.ρ = 0.244) (hκ₁ : 0.1142 ≤ κ₁) (hs1 : 0.1142 ≤ 0.9 * B.s1)
    (hs1' : 0.9 * B.s1 ≤ B.ρ) (hκ : κ = √Vcl / 8) (ht : 0 < t) (ht0 : t ≤ t₀) (ht1 : t ≤ 1)
    (htlo : t ≤ 0.9 * B.s1 / 10) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 2) (hJ1 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ κ / t) (hJ' : κ / t - 1 ≤ J) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      |C| * (1 + 4 * Real.exp 4) * (1 / t) ^ 5 * Real.exp (Ey / t) := by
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
  set X := Real.exp (Ey / t)
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hJt : (J : ℝ) ≤ 1 / t := hJ.trans (by gcongr; linarith)
  have hfJ : EA * B.fG ϰ J ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * X :=
    fGJ_expY B hρ hκ ht ht1 hσ0 hσ hJ1 hJ hJ'
  have hflo : EA * B.fG ϰ (min (J : ℝ) (0.9 * B.s1 * ϰ)) ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * X := by
    rcases min_choice (J : ℝ) (0.9 * B.s1 * ϰ) with hm | hm <;> rw [hm]
    · exact hfJ
    have hle : 0.9 * B.s1 * ϰ ≤ J := hm ▸ min_le_left _ _
    have hD : 1 + σ ^ 2 ≤ 5 := by nlinarith
    have hlo : 1 / 2 ≤ 0.9 * B.s1 * ϰ := by
      have hs0 := B.hs1
      have : 1 / (5 * t) ≤ ϰ := by
        simp only [ϰ]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_left hD ht.le])
      calc (1 : ℝ) / 2 ≤ 0.9 * B.s1 * (1 / (5 * t)) := by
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
    have hg := exp_gainY (k := 0.9 * B.s1) (σ := σ) hs1 ht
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
  have hk : EA * Real.exp (-(κ₁ * ϰ)) ≤ X := exp_gainY hκ₁ ht
  have hCt : C / t ^ 2 ≤ |C| * (1 / t) ^ 2 := by
    rw [one_div_pow, mul_one_div]; gcongr; exact le_abs_self _
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hQ : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  have hin : EA * (Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ) ≤
      (1 + 4 * Real.exp 4 * (1 / t) ^ 3) * X := by
    have hJM : (J : ℝ) * (EA * B.MJ J ϰ) ≤ (1 / t) * (4 * Real.exp 4 * (1 / t) ^ 2 * X) :=
      mul_le_mul hJt hM (by have := B.MJ_nonneg (J := J) hϰ0; positivity) (by positivity)
    nlinarith
  have hW0 : 0 ≤ Real.exp (-(κ₁ * ϰ)) + J * B.MJ J ϰ := by
    have := B.MJ_nonneg (J := J) hϰ0; positivity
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


/-! ### The segment, `2 ≤ σ ≤ √15`: Lemma P189 (a) -/

lemma m_02 {σ : ℝ} (h : 2 ≤ σ) : σ ≤ 2 * 0.2 * (1 + σ ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ σ - 1 / 2 by linarith)]

/-- `κa/(eρ) ≤ 1` for `a ≤ 4`, `ρ = 0.244`. -/
lemma q_le_one {κ a : ℝ} (hκ : κ = √Vcl / 8) (ha : a ≤ 4) :
    κ * a / (Real.exp 1 * 0.244) - 1 ≤ 0 := by
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  obtain ⟨he1, he2⟩ := e_bounds
  rw [sub_nonpos, div_le_one (by positivity)]
  nlinarith

/-- The segment for `2 ≤ σ ≤ √15`, from Lemma P189 (a). -/
lemma seg_P189aY {C K ρ κ t σ : ℝ} {J : ℕ} (h189 : H189a C)
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j) (hρ : ρ = 0.244) (hκ : κ = √Vcl / 8)
    (ht : 0 < t) (ht20 : t ≤ 1 / 20) (hσ0 : 2 ≤ σ) (hσ : σ ≤ √15) (hJ : (J : ℝ) ≤ κ / t) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      2 * (√(2 / √3) + |C| + √(2 / √3) * (K * Real.exp 1) + 1) * (1 / t) ^ 5 *
        Real.exp (Ey / t) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set ϰ := 1 / (t * (1 + σ ^ 2))
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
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
  set X := Real.exp (Ey / t)
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  have key : EA * (1 + ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1)) ≤
      2 * (1 / t) ^ 2 * X := by
    have hS := sum_bP_stirling hK hρ0 ht (by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 4)
      hJ (norm_tau_le ht (abs_le.2 ⟨by linarith [Real.sqrt_nonneg 15], hσ⟩))
    rw [hρ, max_eq_left (q_le_one hκ le_rfl), mul_zero, zero_div, Real.exp_zero,
      mul_one] at hS
    have hS' : ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1) ≤
        (1 / t) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine hS.trans ?_
      have : 0 ≤ (1 / t) ^ 2 := by positivity
      nlinarith
    have hEA : EA ≤ X := by
      refine Real.exp_le_exp.2 ((re_le_m ht (m_02 hσ0)).trans (le_of_eq ?_))
      rw [Ey]; ring
    have hq2 : 1 ≤ (1 / t) ^ 2 := one_le_pow₀ h1t
    have hX0 : 0 ≤ X := (Real.exp_pos _).le
    calc EA * (1 + ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ / (K * Real.exp 1 + 1))
        ≤ X * (1 + (1 / t) ^ 2) := by gcongr
      _ ≤ 2 * (1 / t) ^ 2 * X := by nlinarith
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


/-! ### `σ ≤ 0` and the arc -/

/-- `|Σ_{j<J} b_jτ^j| ≤ Ke·t^{−2}` for `|τ| ≤ 4t`. -/
lemma sum4Y {K ρ κ t : ℝ} {J : ℕ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j)
    (hρ : ρ = 0.244) (hκ : κ = √Vcl / 8) (ht : 0 < t) (hJ : (J : ℝ) ≤ κ / t) {z : ℂ}
    (hz : ‖z‖ ≤ 4 * t) :
    ‖∑ j ∈ Finset.range J, V190.bP j * z ^ j‖ ≤ K * Real.exp 1 * (1 / t) ^ 2 := by
  obtain ⟨hk1, hk2⟩ := kappa_le hκ
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  have h := sum_bP_stirling hK hρ0 ht (by linarith) (by linarith) (by norm_num) hJ hz
  rwa [hρ, max_eq_left (q_le_one hκ le_rfl), mul_zero, zero_div, Real.exp_zero, mul_one] at h

lemma V8_le : Vcl / 8 ≤ Ey := by
  rw [Ey]; linarith [V210.Vcl_ge]

/-- The segment for `−√15 ≤ σ ≤ 0`, from Lemma P189 (b). -/
lemma seg_negY {C' K ρ κ t σ : ℝ} {J : ℕ} (h189 : H189 C')
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j) (hρ : ρ = 0.244) (hκ : κ = √Vcl / 8)
    (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ0 : σ ≤ 0) (hσ : -√15 ≤ σ) (hJ : (J : ℝ) ≤ κ / t) :
    ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - SJI J ((t : ℂ) * (1 + σ * I))‖ ≤
      (|C'| + √(2 / √3) * (K * Real.exp 1)) * (1 / t) ^ 5 * Real.exp (Ey / t) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hq2 : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  set X := Real.exp (Ey / t)
  have hX8 : Real.exp (Vcl / (8 * t)) ≤ X := Real.exp_le_exp.2 (by
    rw [show Vcl / (8 * t) = Vcl / 8 / t by ring]
    exact div_le_div_of_nonneg_right V8_le ht.le)
  have hX1 : 1 ≤ X := Real.one_le_exp (by rw [Ey]; have := V210.Vcl_ge; positivity)
  have hg : ‖V189.gc I τ‖ ≤ |C'| * (1 / t) ^ 5 * X := by
    refine (h189 t σ ht ht1 hσ hσ0).trans ?_
    have hC : C' / t ^ 2 ≤ |C'| * (1 / t) ^ 5 := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul (le_abs_self _) hq2 (by positivity) (abs_nonneg _)
    exact mul_le_mul hC hX8 (Real.exp_pos _).le (by positivity)
  have hσa : |σ| ≤ √15 := abs_le.2 ⟨hσ, by linarith [Real.sqrt_nonneg 15]⟩
  have hS := sum4Y hK hρ hκ ht hJ (norm_tau_le ht hσa)
  have hSJ : ‖SJI J τ‖ ≤ sq * (K * Real.exp 1) * (1 / t) ^ 5 * X := by
    rw [SJI, norm_mul, norm_mul, sq3, Complex.norm_real, Real.norm_of_nonneg hsq0,
      Complex.norm_exp]
    have h1 : Real.exp (A1 / τ).re ≤ 1 := Real.exp_le_one_iff.2 (re_A1_le_neg ht hσ0)
    calc sq * Real.exp (A1 / τ).re * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
        ≤ sq * 1 * (K * Real.exp 1 * (1 / t) ^ 2) := by gcongr
      _ ≤ sq * 1 * (K * Real.exp 1 * (1 / t) ^ 5 * X) := by
          have hKe : 0 ≤ K * Real.exp 1 := by positivity
          have h5 : K * Real.exp 1 * (1 / t) ^ 2 ≤ K * Real.exp 1 * (1 / t) ^ 5 * X := by
            calc K * Real.exp 1 * (1 / t) ^ 2 ≤ K * Real.exp 1 * (1 / t) ^ 5 * 1 := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_left hq2 hKe
              _ ≤ _ := mul_le_mul_of_nonneg_left hX1 (by positivity)
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  calc ‖V189.gc I τ - SJI J τ‖ ≤ ‖V189.gc I τ‖ + ‖SJI J τ‖ := norm_sub_le _ _
    _ ≤ |C'| * (1 / t) ^ 5 * X + sq * (K * Real.exp 1) * (1 / t) ^ 5 * X := add_le_add hg hSJ
    _ = _ := by ring

/-- The arc `|τ| = 4t`: `|S(τ)| ≤ (2/√3)^{1/2}Ke·t^{−5}e^{E/t}`. -/
lemma arc_SY {K ρ κ t : ℝ} {J : ℕ} (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j ! * ρ⁻¹ ^ j)
    (hρ : ρ = 0.244) (hκ : κ = √Vcl / 8) (ht : 0 < t) (ht1 : t ≤ 1) (hJ : (J : ℝ) ≤ κ / t)
    (θ : ℝ) :
    ‖SJI J (circleMap 0 (4 * t) θ)‖ ≤
      √(2 / √3) * (K * Real.exp 1) * (1 / t) ^ 5 * Real.exp (Ey / t) := by
  set τ := circleMap 0 (4 * t) θ
  set sq := √(2 / √3)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hq2 : (1 / t) ^ 2 ≤ (1 / t) ^ 5 := pow_le_pow_right₀ h1t (by norm_num)
  have hτn : ‖τ‖ = 4 * t := by rw [norm_circleMap_zero, abs_of_pos (by linarith)]
  have hS := sum4Y hK hρ hκ ht hJ hτn.le
  have hA : Real.exp (A1 / τ).re ≤ Real.exp (Ey / t) := by
    refine Real.exp_le_exp.2 ((re_A1_arc ht).trans ?_)
    rw [show Vcl / (8 * t) = Vcl / 8 / t by ring]
    exact div_le_div_of_nonneg_right V8_le ht.le
  rw [SJI, norm_mul, norm_mul, sq3, Complex.norm_real, Real.norm_of_nonneg hsq0, Complex.norm_exp]
  calc sq * Real.exp (A1 / τ).re * ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖
      ≤ sq * Real.exp (Ey / t) * (K * Real.exp 1 * (1 / t) ^ 2) := by gcongr
    _ ≤ sq * Real.exp (Ey / t) * (K * Real.exp 1 * (1 / t) ^ 5) := by gcongr
    _ = _ := by ring


/-! ### The explicit data -/

lemma saddleY_rr : 0.5196 ≤ saddleY.rr ∧ saddleY.rr ≤ 0.6264 := by
  obtain ⟨h1, h2⟩ := saddleY_sq_re
  have hp := saddleY.sp_re
  have hm := saddleY.sm_re
  constructor
  · refine le_min ?_ ?_
    · nlinarith [sq_nonneg saddleY.sp.im]
    · nlinarith [sq_nonneg saddleY.sm.im]
  · refine (min_le_left _ _).trans ((re_le_norm _).trans ?_)
    change ‖spX 0.6‖ ≤ 0.6264
    refine (norm_spX (by norm_num [abs_of_pos])).trans ?_
    norm_num [abs_of_pos]

lemma saddleY_h1 : saddleY.rr ^ 2 / 2 < 0.244 := by
  obtain ⟨h1, h2⟩ := saddleY_rr; nlinarith

lemma saddleY_h2 : (0.244 : ℝ) < saddleY.R ^ 2 / 2 := by
  change (0.244 : ℝ) < 0.70 ^ 2 / 2; norm_num

/-- `𝔟_i` of the saddle data `saddleY`, with `ρ = 0.244`. -/
def BY : BD := saddleY.bdR 0.244 saddleY_h1 saddleY_h2

lemma BY_ρ : BY.ρ = 0.244 := rfl

lemma BY_s1 : 0.1142 ≤ 0.9 * BY.s1 ∧ 0.9 * BY.s1 ≤ BY.ρ := by
  obtain ⟨h1, h2⟩ := saddleY_rr
  change 0.1142 ≤ 0.9 * (saddleY.rr ^ 2 / 2) ∧ 0.9 * (saddleY.rr ^ 2 / 2) ≤ 0.244
  constructor <;> nlinarith

lemma saddleY_κL : saddleY.κL = 0.12375 := by
  obtain ⟨h1, h2⟩ := saddleY_sq_re
  have hg : saddleY.gp = 0.27 := by rw [SaddleData.gp, h1, h2, min_self]
  have hd : saddleY.d = 0.6 := rfl
  rw [SaddleData.κL, hg, hd]; norm_num

lemma BY_κ₁ : 0.1142 ≤ min saddleY.κL BY.s1 := by
  obtain ⟨h1, h2⟩ := saddleY_rr
  have hs : BY.s1 = saddleY.rr ^ 2 / 2 := rfl
  rw [saddleY_κL, hs]
  exact le_min (by norm_num) (by nlinarith)


/-! ### Theorem 224 -/

/-- `t_n^{−5} ≤ 32n³` for `n ≥ 1`. -/
lemma inv_tn_pow_le {n : ℝ} (hn : 1 ≤ n) : (1 / tn Vcl n) ^ 5 ≤ 32 * n ^ 3 := by
  have hn0 : 0 < n := by linarith
  have h := inv_two_tn hn0
  have ht := tn_pos Vcl_pos hn0
  have hsV : 1 ≤ √Vcl := sV_bounds.1
  have e : 1 / tn Vcl n = 2 * (√n / √Vcl) := by rw [← h]; field_simp
  have h1 : √n / √Vcl ≤ √n := div_le_self (Real.sqrt_nonneg _) hsV
  have h2 : √n ^ 5 ≤ n ^ 3 := by
    have hs : √n ^ 2 = n := Real.sq_sqrt hn0.le
    have hs1 : √n ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    calc √n ^ 5 = (√n ^ 2) ^ 2 * √n := by ring
      _ = n ^ 2 * √n := by rw [hs]
      _ ≤ n ^ 2 * n := by gcongr
      _ = n ^ 3 := by ring
  rw [e, mul_pow]
  calc (2 : ℝ) ^ 5 * (√n / √Vcl) ^ 5 ≤ 2 ^ 5 * √n ^ 5 := by
        gcongr
    _ ≤ 32 * n ^ 3 := by norm_num; exact h2

/-- **Theorem 224** of v212.

[formalises: v212 Theorem 224]

Scope: `|W*(n) − W_{J′(n)}(n)| ≤ C·n³·e^{0.9√V√n}` for `n ≥ N`, `J′(n) = ⌊√n/4⌋` (`= ⌊κ/t_n⌋`
with `κ = √V/8`, `Jpn_eq`); `W*`, `W_J` and `b_j` as in Theorem 222 (`theorem222`). v212 states
`O(n^{C}e^{0.9√V√n})`; here the power is `n³`. The Morse map is the certified one of
`MinusMorseY.lean` (`ρ = 0.244`, `κ₁ ≥ 0.1142`) in place of the computer-assisted Lemma P248.
The constants `C`, `N` are not explicit. -/
theorem theorem224 : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖Wstar Vcl n - (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤
      C * (n : ℝ) ^ 3 * Real.exp (0.9 * √Vcl * √(n : ℝ)) := by
  set D := saddleY
  set B := BY
  obtain ⟨t₀, ht₀, ht₀1, hF⟩ := D.hFormR 0.244 saddleY_h1 saddleY_h2
  obtain ⟨C, hC⟩ := B.P247_b ht₀ ht₀1 D.κL_pos hF
  obtain ⟨K, hK⟩ := B.bP_bound ht₀ D.κL_pos hF
  obtain ⟨C', hC'⟩ := V189.lemmaP189_b
  obtain ⟨C'', hC''⟩ := V189.lemmaP189_a
  have hP : H247 B t₀ (min D.κL B.s1) C := hC
  have h189 : H189 C' := hC'
  have h189a : H189a C'' := hC''
  have hρ : B.ρ = 0.244 := BY_ρ
  rw [hρ] at hK
  obtain ⟨hs1, hs1'⟩ := BY_s1
  have hκ₁ := BY_κ₁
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
  set δ := min (min t₀ (1 / 20)) (0.9 * B.s1 / 10)
  have hs0 := B.hs1
  have hδ : 0 < δ := lt_min (lt_min ht₀ (by norm_num)) (by positivity)
  refine ⟨2 * |K0| * 32, Vcl / (4 * δ ^ 2) + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn0' : 0 < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0'
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have htδ : t ≤ δ := by
    rw [show t = √(Vcl / (4 * n)) from rfl, Real.sqrt_le_left hδ.le,
      div_le_iff₀ (by positivity)]
    have : Vcl / (4 * δ ^ 2) ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have ht0 : t ≤ t₀ := htδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht20 : t ≤ 1 / 20 := htδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htlo : t ≤ 0.9 * B.s1 / 10 := htδ.trans (min_le_right _ _)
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
  set X := Real.exp (Ey / t)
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
    · have := seg_negY h189 hK rfl hκ ht (by linarith) h0 hσ1.1 hJ
      linarith
    rcases le_total σ 2 with h2 | h2
    · have := seg_P247Y B hP hρ hκ₁ hs1 hs1' hκ ht ht0 ht1 htlo h0 h2 hJ1 hJ hJ'
      linarith
    · have := seg_P189aY h189a hK rfl hκ ht ht20 h2 hσ1.2 hJ
      linarith
  have harc : ∀ θ : ℝ, ‖SJI J (circleMap 0 (4 * t) θ)‖ ≤ Ds * Q * X :=
    fun θ ↦ arc_SY hK rfl hκ ht ht1 hJ θ
  have hb := Jstar_bound_gen ht ht1 hn0.le hseg harc
  -- the exponent
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := n_mul_tn hn0
  have hXE : X * Real.exp (n * t) = Real.exp (0.9 * √Vcl * √(n : ℝ)) := by
    rw [← Real.exp_add, hnt]
    congr 1
    have h2 : 1 / (2 * t) = √(n : ℝ) / √Vcl := inv_two_tn hn0
    have hsV := Real.sqrt_pos.2 hV
    have hV2 : Vcl = √Vcl ^ 2 := Vcl_eq_sq
    have e1 : √(n : ℝ) = √Vcl / (2 * t) := by
      rw [div_eq_mul_one_div, h2]; field_simp
    rw [e1, Ey]
    field_simp
    linarith [Real.sq_sqrt hV.le]
  have hQ : Q ≤ 32 * (n : ℝ) ^ 3 := inv_tn_pow_le hn1
  have hb' : ‖Jstar t n - MJI J n‖ ≤
      |K0| * 32 * (n : ℝ) ^ 3 * Real.exp (0.9 * √Vcl * √(n : ℝ)) := by
    refine hb.trans ?_
    rw [show (2 * π)⁻¹ * (2 * √15 + 2 * π) * (Cs + 4 * Ds) * Q * X * Real.exp (n * t) =
      K0 * Q * (X * Real.exp (n * t)) by simp only [K0]; ring, hXE]
    have hE := (Real.exp_pos (0.9 * √Vcl * √(n : ℝ))).le
    have hQ0 : 0 ≤ Q := by positivity
    calc K0 * Q * Real.exp (0.9 * √Vcl * √(n : ℝ))
        ≤ |K0| * Q * Real.exp (0.9 * √Vcl * √(n : ℝ)) := by gcongr; exact le_abs_self _
      _ ≤ |K0| * (32 * (n : ℝ) ^ 3) * Real.exp (0.9 * √Vcl * √(n : ℝ)) := by gcongr
      _ = _ := by ring
  rw [← Jpn_eq hn0]
  refine (Wstar_sub hn0' J).trans ?_
  calc 2 * ‖Jstar t n - MJI J n‖ ≤ 2 * (|K0| * 32 * (n : ℝ) ^ 3 *
        Real.exp (0.9 * √Vcl * √(n : ℝ))) := by gcongr
    _ = _ := by ring

end MockTheta.V211
