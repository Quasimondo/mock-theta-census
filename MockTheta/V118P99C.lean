module

public import QSeries.Analytic.EulerExpansion
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Lemma P99 (i), (iii) of v118 over `ℂ`: the Wronskian identity of `ω₀`

For `|p| < 1`, `q = p²`, `ω₀(Y) = Σ_s p^{s(s+1)/2}Yˢ/(q; q)_s` (`cω p Y`, an entire function of
`Y`). (i): `ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2` for every `Y`, by the proof of the text:
`C(Y) = C(pY)` from `ω₀(Y) = ω₀(qY) + pY·ω₀(pY)`, and `C(pⁿY) → C(0) = 2`
(`cω_wronskian`); at the nome `p₀ = e^{πix}` and `Y = i·p₀^{n+1}` this is
`A_n·B_{n+1} + A_{n+1}·B_n = 2`. (iii): with `Ẽ`, `Õ` the even and odd parts of `ω(Y; Q̃)`,
`m_n = A_n·Ẽ₀ + (−1)ⁿB_n·Õ₀` and `m_n·B_{n+1} + m_{n+1}·B_n = 2·Ẽ₀`.

The formal counterpart of (i) is `MockTheta.V119.lemmaP99_i`.
-/

@[expose] public section

open scoped QTheory

namespace MockTheta.V118C

open QSeries.Analytic Finset Filter Topology Metric Complex
open scoped Real

/-! ### `ω₀` over `ℂ` -/

/-- The term `p^{s(s+1)/2}Yˢ/(q; q)_s` of `ω₀(Y)` (`q = p²`). -/
noncomputable def cωt (p Y : ℂ) (s : ℕ) : ℂ :=
  p ^ (s + 1).choose 2 * Y ^ s / qPochhammer (p ^ 2) (p ^ 2) s

/-- `ω₀(Y) = Σ_s p^{s(s+1)/2}Yˢ/(q; q)_s`, `q = p²`. -/
noncomputable def cω (p Y : ℂ) : ℂ := ∑' s : ℕ, cωt p Y s

variable {p : ℂ}

lemma norm_sq_lt_one (hp : ‖p‖ < 1) : ‖p ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg p]

/-- `ρ = max(‖p‖, ½)`, a base for the bounds. -/
noncomputable def cρ (p : ℂ) : ℝ := max ‖p‖ (1 / 2)

lemma cρ_pos : 0 < cρ p := lt_max_of_lt_right (by norm_num)

lemma cρ_lt_one (hp : ‖p‖ < 1) : cρ p < 1 := max_lt hp (by norm_num)

lemma norm_cωt_le (hp : ‖p‖ < 1) {R : ℝ} {Y : ℂ} (hY : ‖Y‖ ≤ R) (s : ℕ) :
    ‖cωt p Y s‖ ≤ cρ p ^ s.choose 2 * R ^ s / qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖ := by
  have hq := norm_sq_lt_one hp
  rw [cωt, mul_div_assoc, norm_mul, mul_div_assoc]
  refine mul_le_mul ?_ (norm_pow_div_qPochhammer_le hq hY s) (norm_nonneg _)
    (pow_nonneg cρ_pos.le _)
  rw [norm_pow]
  calc ‖p‖ ^ (s + 1).choose 2 ≤ ‖p‖ ^ s.choose 2 :=
        pow_le_pow_of_le_one (norm_nonneg p) hp.le (Nat.choose_le_choose 2 (Nat.le_succ s))
    _ ≤ cρ p ^ s.choose 2 := pow_le_pow_left₀ (norm_nonneg p) (le_max_left _ _) _

lemma summable_bound (hp : ‖p‖ < 1) (R : ℝ) :
    Summable fun s : ℕ ↦ cρ p ^ s.choose 2 * R ^ s / qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖ :=
  (summable_pow_choose_two_mul_pow cρ_pos (cρ_lt_one hp) R).div_const _

lemma summable_cωt (hp : ‖p‖ < 1) (Y : ℂ) : Summable (cωt p Y) :=
  Summable.of_norm_bounded (summable_bound hp ‖Y‖) (norm_cωt_le hp le_rfl)

lemma hasSum_cω (hp : ‖p‖ < 1) (Y : ℂ) : HasSum (cωt p Y) (cω p Y) :=
  (summable_cωt hp Y).hasSum

lemma cω_zero (p : ℂ) : cω p 0 = 1 := by
  rw [cω, tsum_eq_single 0 fun s hs ↦ by simp [cωt, zero_pow hs]]
  simp [cωt, qPochhammer]

lemma continuousOn_cω (hp : ‖p‖ < 1) : ContinuousOn (cω p) (closedBall 0 1) :=
  continuousOn_tsum (fun s ↦ ((continuous_const.mul (continuous_pow s)).div_const _).continuousOn)
    (summable_bound hp 1) fun s Y hY ↦ norm_cωt_le hp (by simpa using hY) s

lemma continuousAt_cω_zero (hp : ‖p‖ < 1) : ContinuousAt (cω p) 0 :=
  (continuousOn_cω hp).continuousAt (closedBall_mem_nhds 0 one_pos)

/-- `ω₀(Y) = ω₀(qY) + pY·ω₀(pY)`. -/
theorem cω_rec (hp : ‖p‖ < 1) (Y : ℂ) :
    cω p Y = cω p (p ^ 2 * Y) + p * Y * cω p (p * Y) := by
  have hq := norm_sq_lt_one hp
  have hd := (hasSum_cω hp Y).sub (hasSum_cω hp (p ^ 2 * Y))
  rw [← hasSum_nat_add_iff' 1] at hd
  have e : ∀ s : ℕ, cωt p Y (s + 1) - cωt p (p ^ 2 * Y) (s + 1) = p * Y * cωt p (p * Y) s :=
    fun s ↦ by
      have h0 := qPochhammer_self_ne_zero hq s
      have h1 : (1 : ℂ) - p ^ 2 * (p ^ 2) ^ s ≠ 0 := by
        have := qPochhammer_self_ne_zero hq (s + 1)
        rw [qPochhammer_succ'] at this
        exact right_ne_zero_of_mul this
      simp only [cωt, qPochhammer_succ', choose_two_succ']
      field_simp
      ring
  have h0 : cωt p Y 0 - cωt p (p ^ 2 * Y) 0 = 0 := by simp [cωt, qPochhammer]
  rw [Finset.sum_range_one, h0, sub_zero] at hd
  have hd' : HasSum (fun n ↦ p * Y * cωt p (p * Y) n) (cω p Y - cω p (p ^ 2 * Y)) := by
    simpa only [e] using hd
  have := hd'.unique ((hasSum_cω hp (p * Y)).mul_left (p * Y))
  linear_combination this

/-- Lemma P99 (i) over `ℂ`: `ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2` for every `Y`. -/
theorem cω_wronskian (hp : ‖p‖ < 1) (Y : ℂ) :
    cω p Y * cω p (-(p * Y)) + cω p (-Y) * cω p (p * Y) = 2 := by
  set C : ℂ → ℂ := fun Y ↦ cω p Y * cω p (-(p * Y)) + cω p (-Y) * cω p (p * Y) with hC
  have hstep : ∀ Y, C Y = C (p * Y) := fun Y ↦ by
    have h1 := cω_rec hp Y
    have h2 := cω_rec hp (-Y)
    simp only [hC]
    rw [h1, h2, show p ^ 2 * Y = p * (p * Y) by ring, show p ^ 2 * -Y = -(p * (p * Y)) by ring,
      show -(p * Y) = -(p * Y) from rfl, show p * -Y = -(p * Y) by ring]
    ring
  have hn : ∀ n : ℕ, C Y = C (p ^ n * Y) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hstep, ← mul_assoc, ← pow_succ']
  have ht : Tendsto (fun n : ℕ ↦ p ^ n * Y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const Y
  have hc : ContinuousAt C 0 := by
    have h0 := continuousAt_cω_zero hp
    have hneg : ContinuousAt (fun Y : ℂ ↦ cω p (-Y)) 0 :=
      ContinuousAt.comp (g := cω p) (by simpa using h0) continuous_neg.continuousAt
    have hmul : ContinuousAt (fun Y : ℂ ↦ cω p (p * Y)) 0 :=
      ContinuousAt.comp (g := cω p) (by simpa using h0)
        (continuous_const.mul continuous_id).continuousAt
    have hmn : ContinuousAt (fun Y : ℂ ↦ cω p (-(p * Y))) 0 :=
      ContinuousAt.comp (g := cω p) (by simpa using h0)
        (continuous_const.mul continuous_id).neg.continuousAt
    exact (h0.mul hmn).add (hneg.mul hmul)
  have hlim := hc.tendsto.comp ht
  have hC0 : C 0 = 2 := by simp only [hC, mul_zero, neg_zero, cω_zero]; norm_num
  rw [hC0] at hlim
  have : (fun n ↦ C (p ^ n * Y)) = fun _ ↦ C Y := funext fun n ↦ (hn n).symm
  rw [Function.comp_def, this] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-! ### The nome `p₀ = e^{πix}` and the dual nome -/

/-- `p₀ = e^{πix}`. -/
noncomputable def cp0 (x : ℂ) : ℂ := cexp (π * I * x)

/-- `Q^c = e^{2πicx}` for real `c`. -/
noncomputable def cQc (x : ℂ) (c : ℝ) : ℂ := cexp (2 * π * I * c * x)

/-- `A_c = W(i·Q^c)`, `W = ω₀` at the nome `p₀`. -/
noncomputable def cA (x : ℂ) (c : ℝ) : ℂ := cω (cp0 x) (I * cQc x c)

/-- `B_c = W(−i·Q^c)`. -/
noncomputable def cB (x : ℂ) (c : ℝ) : ℂ := cω (cp0 x) (-I * cQc x c)

/-- `ω(Y; q) = Σ_s q^{s²/4}Yˢ/(q; q)_s` with `q^{1/4} = r`. -/
noncomputable def cωq (r Y : ℂ) : ℂ := ∑' s : ℕ, r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s

/-- The even part `E` of `ω(·; q)`, `q^{1/4} = r`. -/
noncomputable def cE (r Y : ℂ) : ℂ := (cωq r Y + cωq r (-Y)) / 2

/-- The odd part `O` of `ω(·; q)`, `q^{1/4} = r`. -/
noncomputable def cO (r Y : ℂ) : ℂ := (cωq r Y - cωq r (-Y)) / 2

/-- `Q̃^{1/4} = e^{−πi/(2x)}` (`Q̃ = e(−1/x)`). -/
noncomputable def crt (x : ℂ) : ℂ := cexp (-(π * I / (2 * x)))

/-- `Ỹ_c = −i·e^{2πic}·Q̃^{1/4}`. -/
noncomputable def cYt (x : ℂ) (c : ℝ) : ℂ := -I * cexp (2 * π * I * c) * crt x

/-- `M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c)`, `Ẽ`, `Õ` at the nome `Q̃`. -/
noncomputable def cM (x : ℂ) (c : ℝ) : ℂ :=
  cA x c * cE (crt x) (cYt x c) + cB x c * cO (crt x) (cYt x c)

lemma norm_cp0_lt_one {x : ℂ} (hx : 0 < x.im) : ‖cp0 x‖ < 1 := by
  rw [cp0, norm_exp, Real.exp_lt_one_iff]
  have : (π * I * x).re = -(π * x.im) := by simp
  rw [this]; nlinarith [Real.pi_pos]

lemma norm_crt_lt_one {x : ℂ} (hx : 0 < x.im) : ‖crt x‖ < 1 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  rw [crt, norm_exp, Real.exp_lt_one_iff]
  have : (-(π * I / (2 * x))).re = -(π * x.im / (2 * Complex.normSq x)) := by
    rw [div_eq_mul_inv, mul_inv, Complex.neg_re, Complex.mul_re, Complex.mul_re]
    simp [Complex.inv_re, Complex.inv_im]
    field_simp
  rw [this, neg_lt_zero]
  positivity

lemma crt_ne_zero (x : ℂ) : crt x ≠ 0 := Complex.exp_ne_zero _

/-- The terms of `ω(Y; r⁴)` are those of `ω₀(Y/r)` at the nome `r²`. -/
lemma cωq_term {r : ℂ} (hr : r ≠ 0) (Y : ℂ) (s : ℕ) :
    r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s = cωt (r ^ 2) (Y / r) s := by
  rw [cωt, ← pow_mul, show r ^ 4 = (r ^ 2) ^ 2 by ring]
  have e : r ^ (2 * (s + 1).choose 2) = r ^ (s ^ 2) * r ^ s := by
    rw [← pow_add]; congr 1
    induction s with
    | zero => rfl
    | succ n ih => rw [choose_two_succ', mul_add, ih]; ring
  rw [e, div_pow]
  field_simp

/-- `ω(Y; r⁴) = ω₀(Y/r)` at the nome `r²`. -/
lemma cωq_eq {r : ℂ} (hr : r ≠ 0) (Y : ℂ) : cωq r Y = cω (r ^ 2) (Y / r) :=
  tsum_congr (cωq_term hr Y)

/-- `ω(Y; q)` converges for `|q| < 1` (`q^{1/4} = r`). -/
lemma hasSum_cωq {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (Y : ℂ) :
    HasSum (fun s : ℕ ↦ r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s) (cωq r Y) := by
  rw [cωq_eq hr0]
  simpa only [cωq_term hr0] using hasSum_cω (norm_sq_lt_one hr) (Y / r)

/-! ### The half-integer points `c = (n + 1)/2` -/

lemma cp0_ne_zero (x : ℂ) : cp0 x ≠ 0 := Complex.exp_ne_zero _

lemma cQc_half (x : ℂ) (n : ℤ) : cQc x (((n : ℝ) + 1) / 2) = cp0 x ^ (n + 1) := by
  rw [cQc, cp0, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma cexp_half (n : ℤ) : cexp (2 * π * I * (((n : ℝ) + 1) / 2 : ℝ)) = (-1) ^ (n + 1) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma neg_one_zpow_succ (n : ℤ) : ((-1 : ℂ)) ^ (n + 1) = -(-1) ^ n := by
  rw [zpow_add₀ (by norm_num), zpow_one, mul_neg_one]

lemma cYt_half (x : ℂ) (n : ℤ) : cYt x (((n : ℝ) + 1) / 2) = (-1) ^ n * (I * crt x) := by
  rw [cYt, cexp_half, neg_one_zpow_succ]
  ring

lemma neg_one_zpow_cases (n : ℤ) : ((-1 : ℂ)) ^ n = 1 ∨ ((-1 : ℂ)) ^ n = -1 := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

lemma cE_sign (r y : ℂ) (n : ℤ) : cE r ((-1) ^ n * y) = cE r y := by
  rcases neg_one_zpow_cases n with h | h <;> rw [h]
  · rw [one_mul]
  · rw [cE, cE, neg_one_mul, neg_neg, add_comm]

lemma cO_sign (r y : ℂ) (n : ℤ) : cO r ((-1) ^ n * y) = (-1) ^ n * cO r y := by
  rcases neg_one_zpow_cases n with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [cO, cO, neg_one_mul, neg_neg]; ring

/-- `A_n·B_{n+1} + A_{n+1}·B_n = 2`, Lemma P99 (i) at the nome `p₀` and `Y = i·p₀^{n+1}`. -/
theorem cA_cB_wronskian {x : ℂ} (hx : 0 < x.im) (n : ℤ) :
    cA x (((n : ℝ) + 1) / 2) * cB x (((n : ℝ) + 2) / 2) +
      cA x (((n : ℝ) + 2) / 2) * cB x (((n : ℝ) + 1) / 2) = 2 := by
  have e2 : ((n : ℝ) + 2) / 2 = (((n + 1 : ℤ) : ℝ) + 1) / 2 := by push_cast; ring
  have hp := cp0_ne_zero x
  have hz : cp0 x ^ (n + 1 + 1) = cp0 x * cp0 x ^ (n + 1) := by
    rw [zpow_add_one₀ hp, mul_comm]
  have h := cω_wronskian (norm_cp0_lt_one hx) (I * cp0 x ^ (n + 1))
  rw [e2, cA, cB, cA, cB, cQc_half, cQc_half, hz]
  rw [show -(cp0 x * (I * cp0 x ^ (n + 1))) = -I * (cp0 x * cp0 x ^ (n + 1)) by ring,
    show cp0 x * (I * cp0 x ^ (n + 1)) = I * (cp0 x * cp0 x ^ (n + 1)) by ring,
    show -(I * cp0 x ^ (n + 1)) = -I * cp0 x ^ (n + 1) by ring] at h
  linear_combination h

/-! ### The tagged statements -/

/-- Lemma P99 (i) of v118 over `ℂ`: for `|p| < 1` and every `Y`,
`ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2`; in particular `A_n·B_{n+1} + A_{n+1}·B_n = 2` for every
integer `n`, with `A_n = W(i·p₀^{n+1})`, `B_n = W(−i·p₀^{n+1})`, `W = ω₀` at the nome
`p₀ = e^{πix}`, `Im x > 0`.

Scope: over `ℂ`; `ω₀ = cω p`; `A_n = cA x ((n + 1)/2)`, `B_n = cB x ((n + 1)/2)` with
`A_c = W(i·Q^c)`, `B_c = W(−i·Q^c)`, `Q^c = e^{2πicx}` (`cQc`). The formal identity in `K⸨X⸩` is
`MockTheta.V119.lemmaP99_i`.
[formalises: v118 Lemma P99 (i)] -/
theorem lemmaP99_i {p : ℂ} (hp : ‖p‖ < 1) :
    (∀ Y : ℂ, cω p Y * cω p (-(p * Y)) + cω p (-Y) * cω p (p * Y) = 2) ∧
    ∀ {x : ℂ}, 0 < x.im → ∀ n : ℤ, cA x (((n : ℝ) + 1) / 2) * cB x (((n : ℝ) + 2) / 2) +
      cA x (((n : ℝ) + 2) / 2) * cB x (((n : ℝ) + 1) / 2) = 2 :=
  ⟨cω_wronskian hp, fun hx n ↦ cA_cB_wronskian hx n⟩

/-- Lemma P99 (iii) of v118: with `Ẽ₀ = Ẽ(i·Q̃^{1/4})`, `Õ₀ = Õ(i·Q̃^{1/4})`,
`m_n = A_n·Ẽ₀ + (−1)ⁿ·B_n·Õ₀`, and `m_n·B_{n+1} + m_{n+1}·B_n = 2·Ẽ₀`, for every integer `n`.

Scope: over `ℂ`, `Im x > 0`; `m_n = M_c` at `c = (n + 1)/2` with
`M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c)` (`cM`), `Ỹ_c = −i·e^{2πic}·Q̃^{1/4}`, `Q̃^{1/4} = e^{−πi/(2x)}`
(`crt`), and `Ẽ`, `Õ` the even and odd parts of `ω(Y; Q̃) = Σ_s Q̃^{s²/4}Yˢ/(Q̃; Q̃)_s`
(`cE`, `cO`; the series converges, `hasSum_cωq`, `norm_crt_lt_one`).
[formalises: v118 Lemma P99 (iii)] -/
theorem lemmaP99_iii {x : ℂ} (hx : 0 < x.im) (n : ℤ) :
    cM x (((n : ℝ) + 1) / 2) = cA x (((n : ℝ) + 1) / 2) * cE (crt x) (I * crt x) +
      (-1) ^ n * cB x (((n : ℝ) + 1) / 2) * cO (crt x) (I * crt x) ∧
    cM x (((n : ℝ) + 1) / 2) * cB x (((n : ℝ) + 2) / 2) +
      cM x (((n : ℝ) + 2) / 2) * cB x (((n : ℝ) + 1) / 2) = 2 * cE (crt x) (I * crt x) := by
  have hm : ∀ k : ℤ, cM x (((k : ℝ) + 1) / 2) = cA x (((k : ℝ) + 1) / 2) *
      cE (crt x) (I * crt x) + (-1) ^ k * cB x (((k : ℝ) + 1) / 2) * cO (crt x) (I * crt x) :=
    fun k ↦ by rw [cM, cYt_half, cE_sign, cO_sign]; ring
  have e2 : ((n : ℝ) + 2) / 2 = (((n + 1 : ℤ) : ℝ) + 1) / 2 := by push_cast; ring
  refine ⟨hm n, ?_⟩
  have hw := cA_cB_wronskian hx n
  rw [e2] at hw ⊢
  rw [hm, hm, neg_one_zpow_succ]
  linear_combination cE (crt x) (I * crt x) * hw

end MockTheta.V118C
