module

public import MockTheta.N18T47
public import QSeries.Analytic.RootOfUnityLower
public import QSeries.Analytic.QPochhammerExpLower
public import QSeries.AppellLerch.HalfPeriod
public import QSeries.Analytic.EulerSwap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# v67 Lemma P27: growth bounds for `s₀` and `(−R; R²)∞·𝔪(−R)`

Notation of v64, v67: `p = −R`, `ϱ = |R|`, `ε = log(1/ϱ)`,
`s₀ = −Σ_{M≥1} (−1)^M p^{M²}σ_M/(p²; p²)_M` (`MockTheta.N18.n18_s0`),
`σ_M = Σ_{n<M} (−1)ⁿp^{−n(n+1)/2}` (`MockTheta.N14.n14_sigma`), `𝔪(q) = m(1, q, −1)`
(`MockTheta.N14.n14_frakm`).

* `n60b_s0_le`: `|s₀(R)| ≤ (−2ϱ; ϱ)∞ ≤ e^{2ϱ/(1−ϱ)} ≤ e^{2/ε}` (Euler's expansion of `(−2ϱ; ϱ)∞`);
* `n60b_frakm_le`: `(p; p²)∞𝔪(p) = B·(p; p²)∞²/(4(p²; p²)∞)` with the Lambert bracket `B`,
  `|B| ≤ 5/(1 − ϱ)²`, `|(p; p²)∞|² ≤ e^{2ϱ/(1−ϱ²)} ≤ e^{1/ε}` and
  `1/|(p²; p²)∞| ≤ 1/(ϱ²; ϱ²)∞ ≤ e^{π²/(12ε)}` (`QSeries.Analytic.norm_qPochhammerInf_self_ge`
  with `m = 1`);
* `n60_lemmaP27`: Lemma P27.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N60

open QSeries.Analytic QSeries.AppellLerch MockTheta.N14 MockTheta.N18

/-- `M² = M + 2·C(M, 2)`. -/
lemma n60b_sq_eq (M : ℕ) : M ^ 2 = M + 2 * M.choose 2 := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

/-- `|σ_M| ≤ M·ϱ^{−C(M,2)}`. -/
lemma n60b_norm_sigma_le {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (M : ℕ) :
    ‖n14_sigma p M‖ ≤ M * (‖p‖ ^ M.choose 2)⁻¹ := by
  rw [n14_sigma]
  refine (norm_sum_le _ _).trans ?_
  have hρ := norm_pos_iff.2 hp0
  have h : ∀ n ∈ range M, ‖(-1 : ℂ) ^ n * (p ^ (n * (n + 1) / 2))⁻¹‖ ≤ (‖p‖ ^ M.choose 2)⁻¹ := by
    intro n hn
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, norm_pow]
    have hle : n * (n + 1) / 2 ≤ M.choose 2 := by
      have h1 : n * (n + 1) / 2 = (n + 1).choose 2 := by
        rw [Nat.choose_two_right, mul_comm, Nat.add_sub_cancel]
      rw [h1]
      exact Nat.choose_le_choose 2 (Finset.mem_range.1 hn)
    exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_of_le_one hρ.le hp.le hle)
  refine (sum_le_sum h).trans ?_
  simp

/-- `|(p²; p²)_M| ≥ (ϱ; ϱ)_M` (real). -/
lemma n60b_qPoch_ge {p : ℂ} (hp : ‖p‖ < 1) (M : ℕ) :
    qPochhammer ‖p‖ ‖p‖ M ≤ ‖qPochhammer (p ^ 2) (p ^ 2) M‖ := by
  rw [qPochhammer, qPochhammer, norm_prod]
  have h0 := norm_nonneg p
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ‖p‖ * ‖p‖ ^ i ≤ 1 := mul_pow_le_one' hp.le h0 hp.le i
    linarith
  · have e : ‖p‖ * ‖p‖ ^ i = ‖p‖ ^ (i + 1) := by ring
    have h2 : ‖p ^ 2 * (p ^ 2) ^ i‖ = ‖p‖ ^ (2 * (i + 1)) := by
      rw [norm_mul, norm_pow, norm_pow, norm_pow]; ring
    have h3 : ‖p‖ ^ (2 * (i + 1)) ≤ ‖p‖ ^ (i + 1) :=
      pow_le_pow_of_le_one h0 hp.le (by omega)
    rw [e]
    have := norm_sub_norm_le (1 : ℂ) (p ^ 2 * (p ^ 2) ^ i)
    rw [norm_one, h2] at this
    linarith

/-- `ϱ/(1 − ϱ) ≤ 1/ε` for `ϱ = e^{−ε}`. -/
lemma n60b_geom_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ρ / (1 - ρ) ≤ 1 / Real.log (1 / ρ) := by
  set ε := Real.log (1 / ρ) with hε
  have hεpos : 0 < ε := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨h0, h1⟩)
  have hρ : ρ = Real.exp (-ε) := by
    rw [hε, Real.log_div one_ne_zero h0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log h0]
  have he := Real.add_one_le_exp ε
  have hpos := Real.exp_pos ε
  rw [div_le_div_iff₀ (by linarith) hεpos, hρ, Real.exp_neg]
  have : (Real.exp ε)⁻¹ * Real.exp ε = 1 := inv_mul_cancel₀ hpos.ne'
  have hi : 0 < (Real.exp ε)⁻¹ := inv_pos.2 hpos
  nlinarith

/-- `2ϱ/(1 − ϱ²) ≤ 1/ε` for `ϱ = e^{−ε}` (`ε ≤ sinh ε`). -/
lemma n60b_geom2_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    2 * ρ / (1 - ρ ^ 2) ≤ 1 / Real.log (1 / ρ) := by
  set ε := Real.log (1 / ρ) with hε
  have hεpos : 0 < ε := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨h0, h1⟩)
  have hρ : ρ = Real.exp (-ε) := by
    rw [hε, Real.log_div one_ne_zero h0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log h0]
  have hs := Real.self_le_sinh_iff.2 hεpos.le
  rw [Real.sinh_eq] at hs
  have hpos := Real.exp_pos ε
  have h2 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h2 hεpos, hρ, Real.exp_neg]
  have : (Real.exp ε)⁻¹ * Real.exp ε = 1 := inv_mul_cancel₀ hpos.ne'
  have hi : 0 < (Real.exp ε)⁻¹ := inv_pos.2 hpos
  rw [Real.exp_neg] at hs
  nlinarith

/-- `|s₀(−p)| ≤ (−2ϱ; ϱ)∞ ≤ e^{2ϱ/(1−ϱ)}`. -/
lemma n60b_s0_le {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    ‖n18_s0 p‖ ≤ Real.exp (2 * ‖p‖ / (1 - ‖p‖)) := by
  set ρ := ‖p‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.2 hp0
  have hρn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0.le]
  have hE := hasSum_qPochhammerInf_euler hρ0.ne' hρn (-2 * ρ)
  have hbound : ∀ M : ℕ, ‖(-1 : ℂ) ^ M * p ^ (M ^ 2) * n14_sigma p M /
      qPochhammer (p ^ 2) (p ^ 2) M‖ ≤ eulerCoeff ρ M * (-2 * ρ) ^ M := by
    intro M
    have hq := n60b_qPoch_ge hp M
    have hq0 : 0 < qPochhammer ρ ρ M := by
      rw [qPochhammer]
      refine prod_pos fun i _ ↦ ?_
      have : ρ * ρ ^ i < 1 := by
        have := pow_le_one₀ (n := i) hρ0.le hp.le
        nlinarith
      linarith
    have hs := n60b_norm_sigma_le hp0 hp M
    have hM : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
    have e1 : eulerCoeff ρ M * (-2 * ρ) ^ M = 2 ^ M * ρ ^ M * ρ ^ M.choose 2 /
        qPochhammer ρ ρ M := by
      have e2 : eulerCoeff ρ M * (-2 * ρ) ^ M = ((-1 : ℝ) ^ M * (-1) ^ M) *
          (2 ^ M * ρ ^ M * ρ ^ M.choose 2 / qPochhammer ρ ρ M) := by
        rw [eulerCoeff, show (-2 * ρ) = (-1) * (2 * ρ) by ring, mul_pow, mul_pow]; ring
      rw [e2, ← mul_pow]; norm_num
    rw [e1, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow]
    have hc : ρ ^ (M ^ 2) = ρ ^ M * ρ ^ M.choose 2 * ρ ^ M.choose 2 := by
      rw [n60b_sq_eq M, pow_add, pow_mul, pow_two]; ring
    have hcpos : 0 < ρ ^ M.choose 2 := pow_pos hρ0 _
    calc ρ ^ (M ^ 2) * ‖n14_sigma p M‖ / ‖qPochhammer (p ^ 2) (p ^ 2) M‖
        ≤ ρ ^ (M ^ 2) * (M * (ρ ^ M.choose 2)⁻¹) / qPochhammer ρ ρ M := by
          gcongr
      _ = M * ρ ^ M * ρ ^ M.choose 2 / qPochhammer ρ ρ M := by
          rw [hc]; field_simp
      _ ≤ 2 ^ M * ρ ^ M * ρ ^ M.choose 2 / qPochhammer ρ ρ M := by gcongr
  have h1 : ‖n18_s0 p‖ ≤ qPochhammerInf (-2 * ρ) ρ := by
    rw [n18_s0, norm_neg]
    exact tsum_of_norm_bounded hE hbound
  have h2 : ‖qPochhammerInf (-2 * ρ) ρ‖ ≤ Real.exp (2 * ρ / (1 - ρ)) :=
    norm_qPochhammerInf_le_exp_of_le (by rw [norm_mul, Real.norm_of_nonneg hρ0.le]; norm_num)
      (le_of_eq (Real.norm_of_nonneg hρ0.le)) hp
  exact h1.trans ((le_abs_self _).trans (by rwa [← Real.norm_eq_abs]))

/-- `‖(Q; Q)∞‖ ≥ ‖(|Q|; |Q|)∞‖`. -/
lemma n60b_norm_qPochInf_ge {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ‖qPochhammerInf (‖Q‖ : ℂ) (‖Q‖ : ℂ)‖ ≤ ‖qPochhammerInf Q Q‖ := by
  have hQ1 : ‖(‖Q‖ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Q)]
  refine le_of_tendsto_of_tendsto (tendsto_qPochhammer_qPochhammerInf _ hQ1).norm
    (tendsto_qPochhammer_qPochhammerInf _ hQ).norm (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [qPochhammer, qPochhammer, norm_prod, norm_prod]
  refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have h0 := norm_nonneg Q
  have hx : ‖Q‖ * ‖Q‖ ^ i ≤ 1 := mul_pow_le_one' hQ.le h0 hQ.le i
  have e : (1 : ℂ) - (‖Q‖ : ℂ) * (‖Q‖ : ℂ) ^ i = ((1 - ‖Q‖ * ‖Q‖ ^ i : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have := norm_sub_norm_le (1 : ℂ) (Q * Q ^ i)
  rw [norm_one, norm_mul, norm_pow] at this
  linarith

/-- `|(p²; p²)∞| ≥ e^{−π²/(12ε)}`. -/
lemma n60b_qPochInf_sq_ge {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Real.exp (-(π ^ 2 / (12 * Real.log (1 / ‖p‖)))) ≤ ‖qPochhammerInf (p ^ 2) (p ^ 2)‖ := by
  set ρ := ‖p‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.2 hp0
  set ε := Real.log (1 / ρ) with hε
  have hεpos : 0 < ε := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ0, hp⟩)
  have hρ : ρ = Real.exp (-ε) := by
    rw [hε, Real.log_div one_ne_zero hρ0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hρ0]
  have hQ : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg p]
  have h := norm_qPochhammerInf_self_ge (m := 1) one_pos IsPrimitiveRoot.one
    (t := 2 * ε) (by linarith)
  have hQn : ‖p ^ 2‖ = Real.exp (-(2 * ε)) := by
    rw [norm_pow, ← hρdef, hρ, ← Real.exp_nat_mul]; push_cast; ring_nf
  simp only [rootGapConst, ↓reduceIte, zero_mul, add_zero, one_mul, Nat.cast_one, one_pow,
    one_mul] at h
  have e : ((Real.exp (-(2 * ε)) : ℝ) : ℂ) = ((‖p ^ 2‖ : ℝ) : ℂ) := by rw [hQn]
  rw [e] at h
  refine le_trans (le_of_eq ?_) (h.trans (n60b_norm_qPochInf_ge hQ))
  congr 2
  ring

/-- The bound for `(p; p²)∞𝔪(p)`. -/
lemma n60b_frakm_le {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    ‖qPochhammerInf p (p ^ 2) * n14_frakm p‖ ≤
      5 / (4 * (1 - ‖p‖) ^ 2) * Real.exp ((1 + π ^ 2 / 12) / Real.log (1 / ‖p‖)) := by
  set ρ := ‖p‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.2 hp0
  set ε := Real.log (1 / ρ) with hε
  have hεpos : 0 < ε := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ0, hp⟩)
  set B : ℂ := 1 + 4 * ∑' n : ℕ, p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1)) with hB
  -- the product identity
  have hE := qPochhammerInf_neg_mul_odd hp
  have hS := qPochhammerInf_split_sq p hp
  have hS' : qPochhammerInf p p = qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [hS, show p * p = p ^ 2 by ring]
  have hQ2 := qPochhammerInf_sq_ne_zero hp
  have hO : qPochhammerInf p (p ^ 2) ≠ 0 := by
    intro h; rw [h, mul_zero] at hE; exact zero_ne_one hE
  have hN : qPochhammerInf (-p) p ≠ 0 := by
    intro h; rw [h, zero_mul] at hE; exact zero_ne_one hE
  have hid : qPochhammerInf p (p ^ 2) * n14_frakm p =
      B * qPochhammerInf p (p ^ 2) ^ 2 / (4 * qPochhammerInf (p ^ 2) (p ^ 2)) := by
    rw [n14_frakm_eq hp0 hp, hS', ← hB]
    have hN' : qPochhammerInf (-p) p = (qPochhammerInf p (p ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left hE
    rw [hN']
    field_simp
  -- the bracket
  have hBle : ‖B‖ ≤ 5 / (1 - ρ) ^ 2 := by
    have h1ρ : 0 < 1 - ρ := by linarith
    have hterm : ∀ n : ℕ, ‖p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1))‖ ≤
        ρ ^ (n + 1) / (1 - ρ) := by
      intro n
      rw [norm_div, norm_pow]
      have hden : 1 - ρ ≤ ‖1 + p ^ (n + 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(p ^ (n + 1)))
        rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
        have : ρ ^ (n + 1) ≤ ρ := pow_le_of_le_one hρ0.le hp.le (by omega)
        linarith
      have hexp : n + 1 ≤ (n + 1) * (n + 2) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
      exact div_le_div₀ (pow_nonneg hρ0.le _) (pow_le_pow_of_le_one hρ0.le hp.le hexp) h1ρ hden
    have hg : HasSum (fun n : ℕ ↦ ρ ^ (n + 1) / (1 - ρ)) (ρ / (1 - ρ) / (1 - ρ)) := by
      have := (hasSum_geometric_of_lt_one hρ0.le hp).mul_left ρ
      have := this.div_const (1 - ρ)
      convert this using 1
      · ext n; rw [pow_succ]; ring
      · field_simp
    have hs := tsum_of_norm_bounded hg hterm
    calc ‖B‖ ≤ 1 + 4 * (ρ / (1 - ρ) / (1 - ρ)) := by
          rw [hB]
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
          gcongr
      _ ≤ 5 / (1 - ρ) ^ 2 := by
          rw [div_div, ← pow_two, ← sub_nonneg]
          have : 5 / (1 - ρ) ^ 2 - (1 + 4 * (ρ / (1 - ρ) ^ 2)) =
              (5 - (1 - ρ) ^ 2 - 4 * ρ) / (1 - ρ) ^ 2 := by field_simp; ring
          rw [this]
          apply div_nonneg _ (by positivity)
          nlinarith
  -- the odd product
  have hOle : ‖qPochhammerInf p (p ^ 2)‖ ^ 2 ≤ Real.exp (1 / ε) := by
    have h := norm_qPochhammerInf_le_exp_of_le (a := p) (q := p ^ 2) (α := ρ) (ρ := ρ ^ 2)
      le_rfl (by rw [norm_pow]) (by nlinarith)
    have h2 : ‖qPochhammerInf p (p ^ 2)‖ ^ 2 ≤ Real.exp (ρ / (1 - ρ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have := n60b_geom2_le hρ0 hp
    rw [← hε] at this
    push_cast
    linarith [show (2 : ℝ) * (ρ / (1 - ρ ^ 2)) = 2 * ρ / (1 - ρ ^ 2) by ring]
  -- the even product
  have hQle := n60b_qPochInf_sq_ge hp0 hp
  rw [← hρdef, ← hε] at hQle
  have hQpos : 0 < ‖qPochhammerInf (p ^ 2) (p ^ 2)‖ := norm_pos_iff.2 hQ2
  rw [hid, norm_div, norm_mul, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hexp : Real.exp ((1 + π ^ 2 / 12) / ε) =
      Real.exp (1 / ε) / Real.exp (-(π ^ 2 / (12 * ε))) := by
    rw [← Real.exp_sub]; congr 1; field_simp; ring
  rw [hexp]
  have h1ρ : 0 < 1 - ρ := by linarith
  calc ‖B‖ * ‖qPochhammerInf p (p ^ 2)‖ ^ 2 / (4 * ‖qPochhammerInf (p ^ 2) (p ^ 2)‖)
      ≤ 5 / (1 - ρ) ^ 2 * Real.exp (1 / ε) / (4 * Real.exp (-(π ^ 2 / (12 * ε)))) := by
        gcongr
    _ = _ := by field_simp

/-- **Lemma P27** of v67: for `|R| < 1`, with `ϱ = |R|`, `ε = log(1/ϱ)`:
`|s₀(R)| ≤ e^{2/ε}` and `|(−R; R²)∞·𝔪(−R)| ≤ (5/4)·(1 − ϱ)^{−2}·e^{(1+π²/12)/ε}`.

Scope: `s₀(R)` is `n18_s0 (−R)`, the series of v64 in the base `p = −R`, and
`𝔪 = n14_frakm = m(1, ·, −1)`. The hypothesis `R ≠ 0` is added (`R = e^{πiu}` is never `0`, and
`ε = ∞` at `R = 0`). Nothing of the lemma is left out.

[formalises: v67 Lemma P27] -/
theorem n60_lemmaP27 {R : ℂ} (hR0 : R ≠ 0) (hR : ‖R‖ < 1) :
    ‖n18_s0 (-R)‖ ≤ Real.exp (2 / Real.log (1 / ‖R‖)) ∧
    ‖qPochhammerInf (-R) (R ^ 2) * n14_frakm (-R)‖ ≤
      5 / 4 * (1 - ‖R‖) ^ (-2 : ℤ) * Real.exp ((1 + π ^ 2 / 12) / Real.log (1 / ‖R‖)) := by
  have hp0 : -R ≠ 0 := neg_ne_zero.2 hR0
  have hp : ‖-R‖ < 1 := by rwa [norm_neg]
  have hρ0 : 0 < ‖R‖ := norm_pos_iff.2 hR0
  constructor
  · refine (n60b_s0_le hp0 hp).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg]
    have := n60b_geom_le hρ0 hR
    linarith [show 2 * ‖R‖ / (1 - ‖R‖) = 2 * (‖R‖ / (1 - ‖R‖)) by ring,
      show 2 / Real.log (1 / ‖R‖) = 2 * (1 / Real.log (1 / ‖R‖)) by ring]
  · have h := n60b_frakm_le hp0 hp
    rw [norm_neg, neg_sq] at h
    refine h.trans (le_of_eq ?_)
    rw [zpow_neg, zpow_two]
    field_simp

end MockTheta.N60
