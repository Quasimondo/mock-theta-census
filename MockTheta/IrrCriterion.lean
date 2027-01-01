module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# v239, Lemma P321 (c): the irrationality-exponent criterion

`IrrExpLe ξ m` says `μ(ξ) ≤ m`: for every `ε > 0`, `|ξ − p/q| ≥ q^{−(m+ε)}` for all large `q`.
The criterion: integer pairs `(p_M, q_M)` with `|q_M| ≤ e^{(α+ε)a_M}`,
`e^{−(β+ε)a_M} ≤ |q_Mξ − p_M| ≤ e^{−(β−ε)a_M}` and `a_{M+1} ≤ (1 + ε)a_M` for large `M`
(`a_M → ∞`) give `ξ ∉ ℚ` and `μ(ξ) ≤ 1 + α/β`. The proof is that of v239: for a rational `p/q`
take the least `M` with `q|𝓛_M| < 1/2`, and compare `p/q` with `p_M/q_M`.
-/

@[expose] public section

open Filter Topology Real

namespace MockTheta.V239

/-- `μ(ξ) ≤ m`: for every `ε > 0`, `|ξ − p/q| ≥ q^{−(m+ε)}` for all large `q`. -/
def IrrExpLe (ξ m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(m + ε)) ≤ |ξ - p / q|

/-- Small parameters `η` for which the two exponents of the proof are within `ε/2`. -/
lemma exists_eta {α β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η < β / 2 ∧
    (α + η) * (1 + η) / (β - η) ≤ α / β + ε / 2 ∧
    (α + β + 2 * η) * (1 + η) / (β - η) ≤ 1 + α / β + ε / 2 := by
  have c1 : ContinuousAt (fun η : ℝ ↦ (α + η) * (1 + η) / (β - η)) 0 :=
    ((continuousAt_const.add continuousAt_id).mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by simp only [sub_zero]; exact hβ.ne')
  have c2 : ContinuousAt (fun η : ℝ ↦ (α + β + 2 * η) * (1 + η) / (β - η)) 0 :=
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
      (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by simp only [sub_zero]; exact hβ.ne')
  have e1 : (α + 0) * (1 + 0) / (β - 0) < α / β + ε / 2 := by simp; linarith
  have e2 : (α + β + 2 * 0) * (1 + 0) / (β - 0) < 1 + α / β + ε / 2 := by
    simp only [mul_zero, add_zero, sub_zero, mul_one]
    rw [add_div, div_self hβ.ne']; linarith
  have h1 := c1.eventually (gt_mem_nhds e1)
  have h2 := c2.eventually (gt_mem_nhds e2)
  have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), η < β / 2 := gt_mem_nhds (by linarith)
  have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨η, ⟨g1, g2, g3⟩, hη⟩ := (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
    h4).exists
  exact ⟨η, hη, g3, g1.le, g2.le⟩

/-- `(2q)^{−c} ≥ q^{−c'}` for `c < c'` and large `q`. -/
lemma eventually_two_mul_rpow {c c' : ℝ} (hc : c < c') :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-c') ≤ (2 * q) ^ (-c) := by
  have ht : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (c' - c)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ c), eventually_ge_atTop 1] with q hq hq1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  rw [Real.mul_rpow (by norm_num) hq0.le, show -c' = -(c' - c) + -c by ring,
    Real.rpow_add hq0, Real.rpow_neg hq0.le (c' - c), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hq) (by positivity)

/-- **Lemma P321 (c)** of v239: the irrationality-exponent criterion.

[formalises: v239 Lemma P321 (c)]

Scope: the hypotheses are stated as eventual bounds for each `ε > 0` (equivalent to the limits of
v239), with `|q_M| ≤ e^{(α+ε)a_M}` in place of `log max(1, |q_M|) ≤ (α + ε)a_M`. -/
theorem criterion {ξ α β : ℝ} {a : ℕ → ℝ} {P Q : ℕ → ℤ} (ha : Tendsto a atTop atTop)
    (hα : 0 ≤ α) (hβ : 0 < β) (hrat : ∀ ε > 0, ∀ᶠ M in atTop, a (M + 1) ≤ (1 + ε) * a M)
    (hL0 : ∀ᶠ M in atTop, (Q M : ℝ) * ξ - P M ≠ 0)
    (hQ : ∀ ε > 0, ∀ᶠ M in atTop, |(Q M : ℝ)| ≤ Real.exp ((α + ε) * a M))
    (hLu : ∀ ε > 0, ∀ᶠ M in atTop, |(Q M : ℝ) * ξ - P M| ≤ Real.exp (-((β - ε) * a M)))
    (hLl : ∀ ε > 0, ∀ᶠ M in atTop, Real.exp (-((β + ε) * a M)) ≤ |(Q M : ℝ) * ξ - P M|) :
    Irrational ξ ∧ IrrExpLe ξ (1 + α / β) := by
  set L : ℕ → ℝ := fun M ↦ (Q M : ℝ) * ξ - P M with hLdef
  -- `L_M → 0`
  have hLt : Tendsto (fun M ↦ |L M|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ Real.exp (-((β - β / 2) * a M))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (ha.const_mul_atTop (by linarith)))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (hLu _ (by linarith)) h1
  constructor
  · -- irrationality
    rintro ⟨r, hr⟩
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hev : ∀ᶠ M in atTop, (1 : ℝ) / r.den ≤ |L M| := by
      filter_upwards [hL0] with M hM
      have e : L M = ((Q M * r.num - P M * r.den : ℤ) : ℝ) / r.den := by
        simp only [L, ← hr]; push_cast
        rw [Rat.cast_def]; field_simp
      have hne : (Q M * r.num - P M * r.den : ℤ) ≠ 0 := by
        have hM' : L M ≠ 0 := hM
        intro h0; apply hM'; rw [e, h0]; simp
      rw [e, abs_div, abs_of_pos hd]
      gcongr
      exact_mod_cast Int.one_le_abs hne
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
  have hLM0 : 0 < |L M0| := abs_pos.2 hL00
  set γ := 1 + α / β + ε / 2 with hγ
  filter_upwards [eventually_two_mul_rpow (show γ < 1 + α / β + ε by linarith),
    eventually_gt_atTop (⌈1 / (2 * |L M0|)⌉₊)] with q hqγ hq p
  have hq1 : (1 : ℝ) / (2 * |L M0|) < q := by
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq1
  have hqL0 : 1 / 2 ≤ q * |L M0| := by
    rw [div_lt_iff₀ (by positivity)] at hq1; linarith
  -- the least `M > M0` with `q|L_M| < 1/2`
  have hex : ∃ M, M0 < M ∧ q * |L M| < 1 / 2 := by
    have := hLt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * q) by positivity))
    obtain ⟨M, hM⟩ := (this.and (eventually_gt_atTop M0)).exists
    refine ⟨M, hM.2, ?_⟩
    have := hM.1
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  classical
  set M := Nat.find hex
  have hMs : M0 < M ∧ q * |L M| < 1 / 2 := Nat.find_spec hex
  have hMm : 1 / 2 ≤ q * |L (M - 1)| := by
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
  -- `a_M ≤ (1+η)/(β−η)·log(2q)`
  have h2q : 1 ≤ 2 * (q : ℝ) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · rw [h0] at hq0; simp at hq0
      · exact h0)
    linarith
  have hlog : (β - η) * a (M - 1) ≤ Real.log (2 * q) := by
    have h1 : 1 / (2 * q) ≤ |L (M - 1)| := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 := h1.trans hLu1
    rw [← Real.exp_log (show (0 : ℝ) < 1 / (2 * q) by positivity), Real.exp_le_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_one] at h2
    linarith
  have haM : a M ≤ (1 + η) / (β - η) * Real.log (2 * q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg h2q
  -- `e^{−c·a_M} ≥ (2q)^{−c(1+η)/(β−η)}` for `c ≥ 0`
  have hexp : ∀ c : ℝ, 0 ≤ c →
      (2 * (q : ℝ)) ^ (-(c * (1 + η) / (β - η))) ≤ Real.exp (-(c * a M)) := by
    intro c hc
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left haM hc
    have e : Real.log (2 * q) * -(c * (1 + η) / (β - η)) =
        -(c * ((1 + η) / (β - η) * Real.log (2 * q))) := by ring
    rw [e]; linarith
  have hfin : (2 * (q : ℝ)) ^ (-γ) ≤ |ξ - p / q| := by
    by_cases hc : (q : ℤ) * P M - p * Q M = 0
    · -- case 2: `p/q = p_M/q_M`
      have hQ0 : Q M ≠ 0 := by
        intro h0
        rw [h0, mul_zero, sub_zero, mul_eq_zero] at hc
        rcases hc with hc | hc
        · exact absurd hc (by exact_mod_cast hq0.ne')
        · apply hLne; simp [h0, hc]
      have hQr : (0 : ℝ) < |(Q M : ℝ)| := abs_pos.2 (by exact_mod_cast hQ0)
      have e : ξ - p / q = L M / Q M := by
        have hc' : (q : ℝ) * P M = p * Q M := by
          have := congrArg (fun z : ℤ ↦ (z : ℝ)) hc; push_cast at this; linarith
        have hQne : (Q M : ℝ) ≠ 0 := by exact_mod_cast hQ0
        have hpq : (p : ℝ) / q = P M / Q M := by
          rw [div_eq_div_iff hq0.ne' hQne]; linarith
        simp only [L]; rw [hpq, sub_div, mul_div_cancel_left₀ _ hQne]
      rw [e, abs_div]
      have h1 : Real.exp (-((α + β + 2 * η) * a M)) ≤ |L M| / |(Q M : ℝ)| := by
        rw [le_div_iff₀ hQr]
        calc Real.exp (-((α + β + 2 * η) * a M)) * |(Q M : ℝ)|
            ≤ Real.exp (-((α + β + 2 * η) * a M)) * Real.exp ((α + η) * a M) := by gcongr
          _ = Real.exp (-((β + η) * a M)) := by rw [← Real.exp_add]; ring_nf
          _ ≤ |L M| := hLlb
      refine le_trans ?_ h1
      refine le_trans ?_ (hexp _ (by linarith))
      exact Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
    · -- case 1
      have h1 : (1 : ℝ) ≤ |(((q : ℤ) * P M - p * Q M : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      have e : (((q : ℤ) * P M - p * Q M : ℤ) : ℝ) = -(q * L M) + Q M * (q * (ξ - p / q)) := by
        simp only [L]; push_cast; field_simp; ring
      rw [e] at h1
      have h2 : 1 ≤ q * |L M| + |(Q M : ℝ)| * (q * |ξ - p / q|) := by
        refine h1.trans ((abs_add_le _ _).trans (le_of_eq ?_))
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hq0]
      have h3 : 1 / 2 ≤ |(Q M : ℝ)| * (q * |ξ - p / q|) := by linarith [hMs.2]
      have hQpos : 0 < |(Q M : ℝ)| := by
        by_contra h0
        have : |(Q M : ℝ)| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [this, zero_mul] at h3; linarith
      have h4 : 1 / (2 * q * |(Q M : ℝ)|) ≤ |ξ - p / q| := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      refine le_trans ?_ h4
      have h5 : (2 * (q : ℝ)) ^ (-((α + η) * (1 + η) / (β - η))) ≤ 1 / |(Q M : ℝ)| := by
        refine (hexp _ (by linarith)).trans ?_
        rw [le_div_iff₀ hQpos, ← Real.exp_log hQpos]
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := Real.log_le_log hQpos hQb
        rw [Real.log_exp] at this
        linarith
      have e2 : (2 * (q : ℝ)) ^ (-γ) = (2 * q) ^ (-1 : ℝ) *
          (2 * q) ^ (-(α / β + ε / 2)) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; rw [hγ]; ring
      rw [e2, Real.rpow_neg_one, show 1 / (2 * (q : ℝ) * |(Q M : ℝ)|) =
        (2 * (q : ℝ))⁻¹ * (1 / |(Q M : ℝ)|) by field_simp]
      gcongr
      refine le_trans ?_ h5
      exact Real.rpow_le_rpow_of_exponent_le h2q (by linarith)
  exact hqγ.trans hfin

end MockTheta.V239
