module

public import MockTheta.N75MT182e
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# v178 Theorem 182: the exponent `κ = 1/60`

`t·log|E| → π²/(15N²)` (`n75_m_tlogE`), and so `t·log|f| → π²/(15N²)` where `C_f(ζ) ≠ 0`;
with Theorem 182 (`n75_m_thm182`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

lemma n75_m_tlog_tendsto :
    Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

/-- `t·log|E| → π²/(15N²)`. -/
lemma n75_m_tlogE (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    Tendsto (fun t ↦ t * Real.log ‖n74_a_E M ζ t‖) (𝓝[>] 0) (𝓝 (n74_a_H M)) := by
  obtain ⟨⟨c, C, t₀, hc, ht₀, hE⟩, -⟩ := n74_a_T161 hζ hM
  have hinj : Function.Injective (fun b : ℕ ↦ 2 * M * b) := fun x y h ↦ by
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  -- the upper bound for `|E|`
  have hup : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖n74_a_E M ζ t‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t)
      := by
    intro t ht htt
    obtain ⟨-, hk⟩ := hE t ht htt
    obtain ⟨hs, hle, -⟩ := hk 0
    simp only [Nat.cast_zero] at hs hle
    have hs' : Summable (fun b : ℕ ↦ ‖n74_a_T ζ t 0 (2 * M * b)‖) := hs.comp_injective hinj
    calc ‖n74_a_E M ζ t‖ ≤ ∑' b : ℕ, ‖n74_a_T ζ t 0 (2 * M * b)‖ :=
          norm_tsum_le_tsum_norm hs'
      _ ≤ ∑' n : ℕ, ‖n74_a_T ζ t 0 n‖ :=
          hs'.tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hs
      _ ≤ _ := hle
  -- squeeze
  have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * Real.log c + t * Real.log t + n74_a_H M ≤ t * Real.log ‖n74_a_E M ζ t‖ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀)] with t ht ht2
    replace ht : 0 < t := ht
    replace ht2 : t < t₀ := ht2
    have h1 := (hE t ht (le_of_lt ht2)).1
    have hX : 0 < c * t * Real.exp (n74_a_H M / t) := by positivity
    have h2 := Real.log_le_log hX h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
    have e : t * (Real.log c + Real.log t + n74_a_H M / t) =
        t * Real.log c + t * Real.log t + n74_a_H M := by field_simp
    linarith
  have hhigh : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * Real.log ‖n74_a_E M ζ t‖ ≤ t * Real.log C - 2 * (t * Real.log t) + n74_a_H M := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀)] with t ht ht2
    replace ht : 0 < t := ht
    replace ht2 : t < t₀ := ht2
    have h1 := hup t ht (le_of_lt ht2)
    have hX : 0 < c * t * Real.exp (n74_a_H M / t) := by positivity
    have hEpos : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le hX (hE t ht (le_of_lt ht2)).1
    have hC : 0 < C := by
      have : 0 < C / t ^ 2 * Real.exp (n74_a_H M / t) := lt_of_lt_of_le hEpos h1
      have h5 : 0 < Real.exp (n74_a_H M / t) := Real.exp_pos _
      have h6 : 0 < C / t ^ 2 := pos_of_mul_pos_left this h5.le
      have := mul_pos h6 (by positivity : (0 : ℝ) < t ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 := Real.log_le_log hEpos h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity)
      (by positivity), Real.log_exp, Real.log_pow] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
    have e : t * (Real.log C - (2 : ℕ) * Real.log t + n74_a_H M / t) =
        t * Real.log C - 2 * (t * Real.log t) + n74_a_H M := by field_simp; push_cast; ring
    linarith
  have hl := n75_m_tlog_tendsto
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hA : Tendsto (fun t : ℝ ↦ t * Real.log c + t * Real.log t + n74_a_H M) (𝓝[>] 0)
      (𝓝 (n74_a_H M)) := by
    have := ((hid.mul_const (Real.log c)).add hl).add_const (n74_a_H M)
    simpa using this
  have hB : Tendsto (fun t : ℝ ↦ t * Real.log C - 2 * (t * Real.log t) + n74_a_H M) (𝓝[>] 0)
      (𝓝 (n74_a_H M)) := by
    have := ((hid.mul_const (Real.log C)).sub (hl.const_mul 2)).add_const (n74_a_H M)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hA hB hlow hhigh

/-- If `F/E → L ≠ 0` then `t·log|F| → π²/(15N²)`. -/
lemma n75_m_tlog_of_lim (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {F : ℝ → ℂ} {L : ℂ}
    (hL : L ≠ 0) (h : Tendsto (fun t ↦ F t / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t ↦ t * Real.log ‖F t‖) (𝓝[>] 0) (𝓝 (n74_a_H M)) := by
  obtain ⟨⟨c, C, t₀, hc, ht₀, hE⟩, -⟩ := n74_a_T161 hζ hM
  have hlogL : Tendsto (fun t ↦ Real.log ‖F t / n74_a_E M ζ t‖) (𝓝[>] 0)
      (𝓝 (Real.log ‖L‖)) :=
    ((Real.continuousAt_log (norm_ne_zero_iff.2 hL)).tendsto).comp h.norm
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have h1 := (hid.mul hlogL).add (n75_m_tlogE hζ hM)
  rw [zero_mul, zero_add] at h1
  have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t / n74_a_E M ζ t ≠ 0 :=
    h.eventually_ne hL
  refine h1.congr' ?_
  filter_upwards [hne, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀)] with t h0 ht
    ht2
  replace ht : 0 < t := ht
  replace ht2 : t < t₀ := ht2
  have hX : 0 < c * t * Real.exp (n74_a_H M / t) := by positivity
  have hEpos : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le hX (hE t ht (le_of_lt ht2)).1
  have hF : F t ≠ 0 := by
    intro hF; rw [hF, zero_div] at h0; exact h0 rfl
  rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hF) hEpos.ne']
  ring

/-- **Theorem 182 of v178** (limits for two factors `1/(−q)`, one quadratic coefficient odd):
for `f = Σ_{g,h≥0} σ′^g σ^h q^{g²+εg/2+bgh+(αh²+δh)/2}/((−q)_g(−q)_h)` at `q = ζe^{−t}`: if
`S < π²/15`, then `f/E → C_f(ζ) = −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}·
λ^{σ′}_{ε−2bj}(ζ)`, and where `C_f(ζ) ≠ 0`, `t·log|f| → π²/(15N²)` (`κ(ζ) = 1/60`); at
`ζ = −1`, `C_f = −2σ(−1)^{(α−δ)/2}λ^{σ′}_{ε−2b}(−1)`.

Scope: `ζ` a primitive root of unity of even order `N = 2M`; `f` is the iterated sum
`Σ_g σ′^g T_g(ε)·I_g` (`n75_m_f182`, shown to converge absolutely in `g`), `ε = 2e`,
`T_g(ε) = n74_a_T ζ t e g`, `E = n74_a_E` and `λ_{2k} = n74_a_lam` as in Theorem 161 of v168,
`λ^{σ′}` (`n75_m_lamS`) with `λ⁻_ε = φ^{1/2}λ_{ε+N}` of Lemma P172 (a); `S < π²/15` is stated as
`n75_m_Shyp α b s` with `s < π²/15`. Hypotheses that differ: `α ≥ 1` odd, `δ` odd, `σ, σ′ = ±1`
as in the notation, and the positive definite form `b² < 2α` (`ac > b²` of the census setting).
Not formalised: that `C_f(−1) ≠ 0` and the form `±2φ^k` of `f/f₀` at `−1`, and the bound
`S ≤ −π²/6` for `α = 1`, `|b| ≤ 1`.
[formalises: v178 Theorem 182 (the limit and the exponent)] -/
theorem n75_m_thm182 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α)
    (hα : Odd α) (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hb : b ^ 2 < 2 * α) {s : ℝ} (hs : s < π ^ 2 / 15) (hS : n75_m_Shyp α b s) (e : ℤ) :
    Tendsto (fun t ↦ n75_m_f182 ζ t σ' e α δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_m_Cf M ζ σ' e α δ b σ)) ∧
    (n75_m_Cf M ζ σ' e α δ b σ ≠ 0 →
      Tendsto (fun t ↦ t * Real.log ‖n75_m_f182 ζ t σ' e α δ b σ‖) (𝓝[>] 0)
        (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
    (ζ = -1 → n75_m_Cf M ζ σ' e α δ b σ =
      -2 * σ * (-1) ^ ((α - δ) / 2) * n75_m_lamS M ζ σ' (e - b)) := by
  have hlim := n75_m_thm182_lim hζ hM hα1 hα hδ hσ hσ' hb hs hS e
  refine ⟨hlim, fun h0 ↦ n75_m_tlog_of_lim hζ hM h0 hlim, fun h ↦ ?_⟩
  subst h
  have h1 : 2 * M = 2 * 1 := hζ.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))
  have hM1 : M = 1 := by omega
  subst hM1
  unfold n75_m_Cf
  have hr : Icc 1 1 = {(1 : ℕ)} := by decide
  rw [hr, sum_singleton]
  have he : n75_E0 α δ 1 = (α - δ) / 2 := by unfold n75_E0; push_cast; ring_nf
  simp only [he, qPochhammer, Nat.sub_self, range_zero, prod_empty, pow_one, Nat.cast_one,
    mul_one]
  ring

end MockTheta.N75
