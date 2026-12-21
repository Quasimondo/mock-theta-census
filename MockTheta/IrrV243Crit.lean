module

public import MockTheta.IrrCriterion
public import MockTheta.IrrV243
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-!
# v243 Lemma P328 (a1): the criterion over `ℤ` and `ℤ[ω₃]`

Let `𝒪 ⊆ ℂ` be a subring whose nonzero elements have norm at least `1` (this holds for `ℤ` and for
the Eisenstein integers `ℤ[ω₃]`, whose norm `a² − ab + b²` is a positive integer). If
`p_M, q_M ∈ 𝒪` satisfy `|q_M| ≤ B^{αM² + o(M²)}` and
`B^{−βM² − o(M²)} ≤ |q_M ξ − p_M| ≤ B^{−βM² + o(M²)}`, then every real `ξ' = r₁ + r₂ ξ` with
`r₁, r₂ ∈ Frac(𝒪)`, `r₂ ≠ 0`, is irrational with `μ(ξ') ≤ 1 + α/β`.

The proof is that of v239 Lemma P321 (c) (`criterion`), with the integer `Δ_M = q p_M − p q_M`
now in `𝒪`; the passage from `ξ` to `ξ'` replaces `(p_M, q_M)` by
`(a₁ q_M + a₂ p_M, d₀ q_M)` for `r₁ = a₁/d₀`, `r₂ = a₂/d₀`.
-/

@[expose] public section

open Filter Topology Real

namespace MockTheta.V239

/-- The criterion over a subring `𝒪 ⊆ ℂ` with `‖x‖ ≥ 1` for `x ∈ 𝒪 \ {0}`, for real `ξ`, in the
form of `criterion` (a general scale `a_M → ∞` with `a_{M+1} ≤ (1 + ε)a_M`). -/
theorem crit243_criterion (O : Subring ℂ) (hO : ∀ x ∈ O, x ≠ 0 → 1 ≤ ‖x‖)
    {ξ α β : ℝ} {a : ℕ → ℝ} {P Q : ℕ → ℂ} (hPO : ∀ M, P M ∈ O) (hQO : ∀ M, Q M ∈ O)
    (ha : Tendsto a atTop atTop) (hα : 0 ≤ α) (hβ : 0 < β)
    (hrat : ∀ ε > 0, ∀ᶠ M in atTop, a (M + 1) ≤ (1 + ε) * a M)
    (hQ : ∀ ε > 0, ∀ᶠ M in atTop, ‖Q M‖ ≤ Real.exp ((α + ε) * a M))
    (hLu : ∀ ε > 0, ∀ᶠ M in atTop, ‖Q M * ξ - P M‖ ≤ Real.exp (-((β - ε) * a M)))
    (hLl : ∀ ε > 0, ∀ᶠ M in atTop, Real.exp (-((β + ε) * a M)) ≤ ‖Q M * ξ - P M‖) :
    Irrational ξ ∧ IrrExpLe ξ (1 + α / β) := by
  set L : ℕ → ℂ := fun M ↦ Q M * ξ - P M with hLdef
  have hL0 : ∀ᶠ M in atTop, L M ≠ 0 := by
    filter_upwards [hLl 1 one_pos] with M hM h0
    have : ‖L M‖ = 0 := by rw [h0, norm_zero]
    have := Real.exp_pos (-((β + 1) * a M))
    simp only [L] at *
    linarith
  -- `L_M → 0`
  have hLt : Tendsto (fun M ↦ ‖L M‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ Real.exp (-((β - β / 2) * a M))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (ha.const_mul_atTop (by linarith)))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hLu _ (by linarith)) h1
  constructor
  · -- irrationality
    rintro ⟨r, hr⟩
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hev : ∀ᶠ M in atTop, (1 : ℝ) / r.den ≤ ‖L M‖ := by
      filter_upwards [hL0] with M hM
      set Δ : ℂ := Q M * r.num - P M * r.den with hΔ
      have hΔO : Δ ∈ O := O.sub_mem (O.mul_mem (hQO M) (intCast_mem O _))
        (O.mul_mem (hPO M) (natCast_mem O _))
      have hdC : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
      have e : L M = Δ / r.den := by
        simp only [L, hΔ, ← hr]
        rw [Rat.cast_def]; push_cast; field_simp
      have hne : Δ ≠ 0 := by
        intro h0; apply hM; rw [e, h0, zero_div]
      rw [e, norm_div, Complex.norm_natCast]
      gcongr
      exact hO _ hΔO hne
    have := (hLt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / r.den by positivity))).and hev
    obtain ⟨M, h1, h2⟩ := this.exists
    linarith
  -- the exponent
  intro ε hε
  obtain ⟨η, hη, hηβ, hγ1, hγ2⟩ := exists_eta (α := α) hβ hε
  have hb : 0 < β - η := by linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((ha.eventually_gt_atTop 0).and ((hL0.and
    (hrat η hη)).and ((hQ η hη).and ((hLu η hη).and (hLl η hη)))))
  have hL00 : L M0 ≠ 0 := (hM0 M0 le_rfl).2.1.1
  have hLM0 : 0 < ‖L M0‖ := norm_pos_iff.2 hL00
  set γ := 1 + α / β + ε / 2 with hγ
  filter_upwards [eventually_two_mul_rpow (show γ < 1 + α / β + ε by linarith),
    eventually_gt_atTop (⌈1 / (2 * ‖L M0‖)⌉₊)] with q hqγ hq p
  have hq1 : (1 : ℝ) / (2 * ‖L M0‖) < q := by
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq1
  have hqL0 : 1 / 2 ≤ q * ‖L M0‖ := by
    rw [div_lt_iff₀ (by positivity)] at hq1; linarith
  -- the least `M > M0` with `q‖L_M‖ < 1/2`
  have hex : ∃ M, M0 < M ∧ q * ‖L M‖ < 1 / 2 := by
    have := hLt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * q) by positivity))
    obtain ⟨M, hM⟩ := (this.and (eventually_gt_atTop M0)).exists
    refine ⟨M, hM.2, ?_⟩
    have := hM.1
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  classical
  set M := Nat.find hex
  have hMs : M0 < M ∧ q * ‖L M‖ < 1 / 2 := Nat.find_spec hex
  have hMm : 1 / 2 ≤ q * ‖L (M - 1)‖ := by
    rcases Nat.lt_or_ge M0 (M - 1) with h | h
    · have := Nat.find_min hex (show M - 1 < M by omega)
      exact not_lt.mp fun h' ↦ this ⟨h, h'⟩
    · have : M - 1 = M0 := by omega
      rw [this]; exact hqL0
  obtain ⟨ha0, ⟨hLne, -⟩, hQb, hLub, hLlb⟩ := hM0 M hMs.1.le
  obtain ⟨-, -, -, hLu1, -⟩ := hM0 (M - 1) (by omega)
  have hrM : a M ≤ (1 + η) * a (M - 1) := by
    have := (hM0 (M - 1) (by omega)).2.1.2
    rwa [show M - 1 + 1 = M by omega] at this
  have h2q : 1 ≤ 2 * (q : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq0; simp at hq0
      · exact h0)
    linarith
  have hlog : (β - η) * a (M - 1) ≤ Real.log (2 * q) := by
    have h1 : 1 / (2 * q) ≤ ‖L (M - 1)‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 := h1.trans hLu1
    rw [← Real.exp_log (show (0 : ℝ) < 1 / (2 * q) by positivity), Real.exp_le_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_one] at h2
    linarith
  have haM : a M ≤ (1 + η) / (β - η) * Real.log (2 * q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg h2q
  have hexp : ∀ c : ℝ, 0 ≤ c →
      (2 * (q : ℝ)) ^ (-(c * (1 + η) / (β - η))) ≤ Real.exp (-(c * a M)) := by
    intro c hc
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left haM hc
    have e : Real.log (2 * q) * -(c * (1 + η) / (β - η)) =
        -(c * ((1 + η) / (β - η) * Real.log (2 * q))) := by ring
    rw [e]; linarith
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  -- `|ξ − p/q| = ‖ξ − p/q‖` in `ℂ`
  have hnorm : |ξ - p / q| = ‖(ξ : ℂ) - p / q‖ := by
    have e : (((ξ - p / q : ℝ)) : ℂ) = (ξ : ℂ) - p / q := by push_cast; rfl
    rw [← e, Complex.norm_real, Real.norm_eq_abs]
  have hfin : (2 * (q : ℝ)) ^ (-γ) ≤ |ξ - p / q| := by
    set Δ : ℂ := (q : ℂ) * P M - p * Q M with hΔ
    have hΔO : Δ ∈ O := O.sub_mem (O.mul_mem (natCast_mem O _) (hPO M))
      (O.mul_mem (intCast_mem O _) (hQO M))
    by_cases hc : Δ = 0
    · -- case 2: `p/q = p_M/q_M`
      have hQ0 : Q M ≠ 0 := by
        intro h0
        rw [hΔ, h0, mul_zero, sub_zero, mul_eq_zero] at hc
        rcases hc with hc | hc
        · exact hqC hc
        · apply hLne; simp [L, h0, hc]
      have hQr : 0 < ‖Q M‖ := norm_pos_iff.2 hQ0
      have e : (ξ : ℂ) - p / q = L M / Q M := by
        have hc' : (q : ℂ) * P M = p * Q M := by rw [← sub_eq_zero]; exact hc
        have h' : (p : ℂ) / q * Q M = P M := by
          rw [div_mul_eq_mul_div, div_eq_iff hqC]; linear_combination -hc'
        simp only [L]; rw [eq_div_iff hQ0, sub_mul, h']; ring
      rw [hnorm, e, norm_div]
      have h1 : Real.exp (-((α + β + 2 * η) * a M)) ≤ ‖L M‖ / ‖Q M‖ := by
        rw [le_div_iff₀ hQr]
        calc Real.exp (-((α + β + 2 * η) * a M)) * ‖Q M‖
            ≤ Real.exp (-((α + β + 2 * η) * a M)) * Real.exp ((α + η) * a M) := by gcongr
          _ = Real.exp (-((β + η) * a M)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ ‖L M‖ := hLlb
      refine le_trans ?_ h1
      refine le_trans ?_ (hexp _ (by linarith))
      exact Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
    · -- case 1: `Δ_M ≠ 0`
      have h1 : (1 : ℝ) ≤ ‖Δ‖ := hO _ hΔO hc
      have e : Δ = -(q * L M) + Q M * (q * ((ξ : ℂ) - p / q)) := by
        simp only [hΔ, L]; field_simp; ring
      rw [e] at h1
      have h2 : 1 ≤ q * ‖L M‖ + ‖Q M‖ * (q * |ξ - p / q|) := by
        refine h1.trans ((norm_add_le _ _).trans (le_of_eq ?_))
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hnorm]
      have h3 : 1 / 2 ≤ ‖Q M‖ * (q * |ξ - p / q|) := by linarith [hMs.2]
      have hQpos : 0 < ‖Q M‖ := by
        by_contra h0
        have : ‖Q M‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [this, zero_mul] at h3; linarith
      have h4 : 1 / (2 * q * ‖Q M‖) ≤ |ξ - p / q| := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      refine le_trans ?_ h4
      have h5 : (2 * (q : ℝ)) ^ (-((α + η) * (1 + η) / (β - η))) ≤ 1 / ‖Q M‖ := by
        refine (hexp _ (by linarith)).trans ?_
        rw [le_div_iff₀ hQpos, ← Real.exp_log hQpos]
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := Real.log_le_log hQpos hQb
        rw [Real.log_exp] at this
        linarith
      have e2 : (2 * (q : ℝ)) ^ (-γ) = (2 * q) ^ (-1 : ℝ) *
          (2 * q) ^ (-(α / β + ε / 2)) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; rw [hγ]; ring
      rw [e2, Real.rpow_neg_one, show 1 / (2 * (q : ℝ) * ‖Q M‖) =
        (2 * (q : ℝ))⁻¹ * (1 / ‖Q M‖) by field_simp]
      gcongr
      refine le_trans ?_ h5
      exact Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
  exact hqγ.trans hfin

/-- For `c > 0` and a constant `C`, eventually `C ≤ e^{c a_M}` when `a_M → ∞`. -/
lemma crit243_ev_const {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ M in atTop, C ≤ Real.exp (c * a M) :=
  (Real.tendsto_exp_atTop.comp (ha.const_mul_atTop hc)).eventually_ge_atTop C

/-- **Lemma P328 (a1)** of v243: the irrationality-exponent criterion over a subring
`𝒪 ⊆ ℂ` whose nonzero elements have norm `≥ 1`.

[formalises: v243 Lemma P328 (a1)]

The `o(M²)` terms are stated as eventual bounds for each `ε > 0`; `ξ' = r₁ + r₂ ξ` is given with
a common denominator, `r₁ = a₁/d₀`, `r₂ = a₂/d₀` (`a₁, a₂, d₀ ∈ 𝒪`, `a₂, d₀ ≠ 0`).
See `crit243_P328a1_int` and `crit243_P328a1_eis` for `𝒪 = ℤ` and `𝒪 = ℤ[ω₃]`. -/
theorem crit243_P328a1 (O : Subring ℂ) (hO : ∀ x ∈ O, x ≠ 0 → 1 ≤ ‖x‖)
    {ξ : ℂ} {B α β : ℝ} (hB : 1 < B) (hα : 0 < α) (hβ : 0 < β)
    {P Q : ℕ → ℂ} (hPO : ∀ M, P M ∈ O) (hQO : ∀ M, Q M ∈ O)
    (hQ : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M‖ ≤ B ^ ((α + ε) * (M : ℝ) ^ 2))
    (hLu : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M * ξ - P M‖ ≤ B ^ (-(β - ε) * (M : ℝ) ^ 2))
    (hLl : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, B ^ (-(β + ε) * (M : ℝ) ^ 2) ≤ ‖Q M * ξ - P M‖)
    {a₁ a₂ d₀ : ℂ} (ha₁ : a₁ ∈ O) (ha₂ : a₂ ∈ O) (hd₀ : d₀ ∈ O) (ha₂0 : a₂ ≠ 0) (hd₀0 : d₀ ≠ 0)
    {ξ' : ℝ} (hξ' : (ξ' : ℂ) = a₁ / d₀ + a₂ / d₀ * ξ) :
    Irrational ξ' ∧ IrrExpLe ξ' (1 + α / β) := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  set a : ℕ → ℝ := fun M ↦ Real.log B * (M : ℝ) ^ 2 with hadef
  have hpow : ∀ (c : ℝ) (M : ℕ), B ^ (c * (M : ℝ) ^ 2) = Real.exp (c * a M) := by
    intro c M
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; simp only [a]; ring
  have ha : Tendsto a atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop hlB
  have hrat : ∀ ε > 0, ∀ᶠ M in atTop, a (M + 1) ≤ (1 + ε) * a M := by
    intro ε hε
    filter_upwards [eventually_ge_atTop ⌈3 / ε⌉₊, eventually_ge_atTop 1] with M hM hM1
    have h3 : 3 ≤ ε * M := by
      have := (Nat.le_ceil (3 / ε)).trans (show (⌈3 / ε⌉₊ : ℝ) ≤ M by exact_mod_cast hM)
      rwa [div_le_iff₀ hε, mul_comm] at this
    have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    simp only [a]; push_cast
    have : ((M : ℝ) + 1) ^ 2 ≤ (1 + ε) * (M : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hn₂ : 1 ≤ ‖a₂‖ := hO _ ha₂ ha₂0
  have hn₀ : 1 ≤ ‖d₀‖ := hO _ hd₀ hd₀0
  have hL : ∀ M, (d₀ * Q M) * (ξ' : ℂ) - (a₁ * Q M + a₂ * P M) = a₂ * (Q M * ξ - P M) := by
    intro M; rw [hξ']; field_simp; ring
  refine crit243_criterion O hO (P := fun M ↦ a₁ * Q M + a₂ * P M) (Q := fun M ↦ d₀ * Q M)
    (fun M ↦ O.add_mem (O.mul_mem ha₁ (hQO M)) (O.mul_mem ha₂ (hPO M)))
    (fun M ↦ O.mul_mem hd₀ (hQO M)) ha hα.le hβ hrat ?_ ?_ ?_
  · intro ε hε
    filter_upwards [hQ (ε / 2) (by linarith), crit243_ev_const ha (by linarith : 0 < ε / 2) ‖d₀‖]
      with M h1 h2
    rw [hpow] at h1
    rw [norm_mul, show (α + ε) * a M = ε / 2 * a M + (α + ε / 2) * a M by ring, Real.exp_add]
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
  · intro ε hε
    filter_upwards [hLu (ε / 2) (by linarith), crit243_ev_const ha (by linarith : 0 < ε / 2) ‖a₂‖]
      with M h1 h2
    rw [hpow] at h1
    rw [hL, norm_mul, show -((β - ε) * a M) = ε / 2 * a M + -(β - ε / 2) * a M by ring,
      Real.exp_add]
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
  · intro ε hε
    filter_upwards [hLl ε hε] with M h1
    rw [hpow, show -(β + ε) * a M = -((β + ε) * a M) by ring] at h1
    rw [hL, norm_mul]
    exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) hn₂)

/-- Nonzero integers have norm `≥ 1` in `ℂ`. -/
lemma crit243_bot_norm : ∀ x ∈ (⊥ : Subring ℂ), x ≠ 0 → 1 ≤ ‖x‖ := by
  rintro x hx hx0
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hx
  rw [Complex.norm_intCast]
  have : n ≠ 0 := by rintro rfl; exact hx0 (by simp)
  exact_mod_cast Int.one_le_abs this

/-- **Lemma P328 (a1)** of v243 for `𝒪 = ℤ`: integer `p_M, q_M`, real `ξ`, and
`ξ' = r₁ + r₂ ξ` with `r₁, r₂ ∈ ℚ`, `r₂ ≠ 0`.

[formalises: v243 Lemma P328 (a1)] -/
theorem crit243_P328a1_int {ξ : ℝ} {B α β : ℝ} (hB : 1 < B) (hα : 0 < α) (hβ : 0 < β)
    {P Q : ℕ → ℤ}
    (hQ : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, |(Q M : ℝ)| ≤ B ^ ((α + ε) * (M : ℝ) ^ 2))
    (hLu : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, |Q M * ξ - P M| ≤ B ^ (-(β - ε) * (M : ℝ) ^ 2))
    (hLl : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, B ^ (-(β + ε) * (M : ℝ) ^ 2) ≤ |Q M * ξ - P M|)
    {r₁ r₂ : ℚ} (hr₂ : r₂ ≠ 0) :
    Irrational (r₁ + r₂ * ξ) ∧ IrrExpLe (r₁ + r₂ * ξ) (1 + α / β) := by
  have hn : ∀ M, ‖(Q M : ℂ) * (ξ : ℂ) - (P M : ℂ)‖ = |Q M * ξ - P M| := by
    intro M
    have e : (((Q M * ξ - P M : ℝ)) : ℂ) = (Q M : ℂ) * (ξ : ℂ) - (P M : ℂ) := by push_cast; rfl
    rw [← e, Complex.norm_real, Real.norm_eq_abs]
  have hd₁ : (r₁.den : ℂ) ≠ 0 := by exact_mod_cast r₁.pos.ne'
  have hd₂ : (r₂.den : ℂ) ≠ 0 := by exact_mod_cast r₂.pos.ne'
  have hnum : r₂.num ≠ 0 := Rat.num_ne_zero.2 hr₂
  refine crit243_P328a1 ⊥ crit243_bot_norm (ξ := (ξ : ℂ)) hB hα hβ
    (P := fun M ↦ (P M : ℂ)) (Q := fun M ↦ (Q M : ℂ))
    (fun M ↦ Subring.mem_bot.2 ⟨P M, rfl⟩) (fun M ↦ Subring.mem_bot.2 ⟨Q M, rfl⟩) ?_ ?_ ?_
    (a₁ := ((r₁.num * r₂.den : ℤ) : ℂ)) (a₂ := ((r₂.num * r₁.den : ℤ) : ℂ))
    (d₀ := ((r₁.den * r₂.den : ℤ) : ℂ))
    (Subring.mem_bot.2 ⟨_, rfl⟩) (Subring.mem_bot.2 ⟨_, rfl⟩) (Subring.mem_bot.2 ⟨_, rfl⟩)
    (by push_cast; exact mul_ne_zero (by exact_mod_cast hnum) hd₁)
    (by push_cast; exact mul_ne_zero hd₁ hd₂) ?_
  · intro ε hε; filter_upwards [hQ ε hε] with M h; simpa [Complex.norm_intCast] using h
  · intro ε hε; filter_upwards [hLu ε hε] with M h; simpa only [hn] using h
  · intro ε hε; filter_upwards [hLl ε hε] with M h; simpa only [hn] using h
  · push_cast
    rw [Rat.cast_def r₁, Rat.cast_def r₂]
    field_simp

/-! ### The Eisenstein integers -/

/-- `ω₃ = (−1 + √3 i)/2`. -/
noncomputable def crit243_ω : ℂ := ⟨-1 / 2, √3 / 2⟩

lemma crit243_ω_sq : crit243_ω ^ 2 = -1 - crit243_ω := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [crit243_ω, pow_two] <;> nlinarith

/-- The Eisenstein integers `ℤ[ω₃] = {a + bω₃ : a, b ∈ ℤ}` as a subring of `ℂ`. -/
noncomputable def crit243_Zω : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * crit243_ω}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast; linear_combination ((b : ℂ) * d) * crit243_ω_sq
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

lemma crit243_mem_Zω {z : ℂ} : z ∈ crit243_Zω ↔ ∃ a b : ℤ, z = a + b * crit243_ω := Iff.rfl

/-- `‖a + bω₃‖² = a² − ab + b²`. -/
lemma crit243_norm_sq (a b : ℤ) :
    ‖(a : ℂ) + b * crit243_ω‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [crit243_ω]
  nlinarith

/-- Nonzero Eisenstein integers have norm `≥ 1`. -/
lemma crit243_Zω_norm : ∀ x ∈ crit243_Zω, x ≠ 0 → 1 ≤ ‖x‖ := by
  rintro _ ⟨a, b, rfl⟩ hx0
  have hn : 1 ≤ a ^ 2 - a * b + b ^ 2 := by
    by_contra h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 ≤ 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have ha : a = 0 := by subst hb; nlinarith
    exact hx0 (by simp [ha, hb])
  have h := crit243_norm_sq a b
  have h1 : (1 : ℝ) ≤ ‖(a : ℂ) + b * crit243_ω‖ ^ 2 := by rw [h]; exact_mod_cast hn
  nlinarith [norm_nonneg ((a : ℂ) + b * crit243_ω)]

/-- **Lemma P328 (a1)** of v243 for `𝒪 = ℤ[ω₃]`: `p_M, q_M ∈ ℤ[ω₃]`, complex `ξ`, and real
`ξ' = r₁ + r₂ ξ` with `r₁ = a₁/d₀`, `r₂ = a₂/d₀` in `ℚ(ω₃)` (`a₁, a₂, d₀ ∈ ℤ[ω₃]`,
`a₂, d₀ ≠ 0`).

[formalises: v243 Lemma P328 (a1)] -/
theorem crit243_P328a1_eis {ξ : ℂ} {B α β : ℝ} (hB : 1 < B) (hα : 0 < α) (hβ : 0 < β)
    {P Q : ℕ → ℂ} (hPO : ∀ M, P M ∈ crit243_Zω) (hQO : ∀ M, Q M ∈ crit243_Zω)
    (hQ : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M‖ ≤ B ^ ((α + ε) * (M : ℝ) ^ 2))
    (hLu : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M * ξ - P M‖ ≤ B ^ (-(β - ε) * (M : ℝ) ^ 2))
    (hLl : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, B ^ (-(β + ε) * (M : ℝ) ^ 2) ≤ ‖Q M * ξ - P M‖)
    {a₁ a₂ d₀ : ℂ} (ha₁ : a₁ ∈ crit243_Zω) (ha₂ : a₂ ∈ crit243_Zω) (hd₀ : d₀ ∈ crit243_Zω)
    (ha₂0 : a₂ ≠ 0) (hd₀0 : d₀ ≠ 0)
    {ξ' : ℝ} (hξ' : (ξ' : ℂ) = a₁ / d₀ + a₂ / d₀ * ξ) :
    Irrational ξ' ∧ IrrExpLe ξ' (1 + α / β) :=
  crit243_P328a1 crit243_Zω crit243_Zω_norm hB hα hβ hPO hQO hQ hLu hLl ha₁ ha₂ hd₀ ha₂0 hd₀0 hξ'

/-- **v243 Lemma P328 (a)**: (a1) the criterion over `ℤ[ω₃]` (which contains the case `ℤ`,
`crit243_P328a1_int`), and (a2) the cyclotomic estimate at `|b| ≥ 2` (`lemmaP328a2`).
[formalises: v243 Lemma P328 (a)] -/
theorem lemmaP328a :
    (∀ {ξ : ℂ} {B α β : ℝ}, 1 < B → 0 < α → 0 < β → ∀ {P Q : ℕ → ℂ},
      (∀ M, P M ∈ crit243_Zω) → (∀ M, Q M ∈ crit243_Zω) →
      (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M‖ ≤ B ^ ((α + ε) * (M : ℝ) ^ 2)) →
      (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ‖Q M * ξ - P M‖ ≤ B ^ (-(β - ε) * (M : ℝ) ^ 2)) →
      (∀ ε > 0, ∀ᶠ M : ℕ in atTop, B ^ (-(β + ε) * (M : ℝ) ^ 2) ≤ ‖Q M * ξ - P M‖) →
      ∀ {a₁ a₂ d₀ : ℂ}, a₁ ∈ crit243_Zω → a₂ ∈ crit243_Zω → d₀ ∈ crit243_Zω →
      a₂ ≠ 0 → d₀ ≠ 0 → ∀ {ξ' : ℝ}, (ξ' : ℂ) = a₁ / d₀ + a₂ / d₀ * ξ →
      Irrational ξ' ∧ IrrExpLe ξ' (1 + α / β)) ∧
    (∀ {b : ℤ}, 2 ≤ |b| → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.logb (abs (b : ℝ)) (abs (((Polynomial.cyclotomic d ℤ).eval b : ℤ) : ℝ)) -
        d.totient| ≤ C) :=
  ⟨fun hB hα hβ _ _ hPO hQO hQ hLu hLl _ _ _ ha₁ ha₂ hd₀ ha₂0 hd₀0 _ hξ' ↦
    crit243_P328a1_eis hB hα hβ hPO hQO hQ hLu hLl ha₁ ha₂ hd₀ ha₂0 hd₀0 hξ',
    fun hb ↦ lemmaP328a2 hb⟩

end MockTheta.V239
