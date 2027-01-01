module

public import MockTheta.Z8P300b
import Mathlib.Tactic

/-!
# v231 Lemma P300 (b) at `z = 1`, continued: the sum over `ρ` and the representation of `f_r`

`Σ_{ρ=1}^{m} Li₂(−ζ^ρY) = Li₂(−Y^m)/m` for a primitive `m`-th root `ζ`, `m` odd, `|Y| ≤ 1`;
the estimate of `Σ_ρ L(−ζ^ρYe^{−θ_ρt})` against `Li₂(−e^{−W})/(m²t) + Σ_ρ(θ_ρ/m − ½)log(1 + ζ^ρY)`
(`Y = e^{−W/m}`, `Re W ≥ 0`, `|Im W| ≤ 1`); and Lemma P300 (b) at `z = 1`:
`f_r(x) = e^{U(X)/T}·𝔞_r(X)·e^{E}`, `|E| ≤ Ct`, `|𝔞_r(X)| ≤ C`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 MockTheta.V189 QSeries.Analytic

lemma z8_hasSum_Li2 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / ((k : ℂ) + 1) ^ 2) (V210.Li2 z) := by
  refine (Summable.of_norm_bounded V210.summable_inv_sq fun k ↦ ?_).hasSum
  rw [norm_div, norm_pow, norm_pow]
  have h1 : (k : ℝ) + 1 = ‖(k : ℂ) + 1‖ := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [← h1]
  gcongr
  exact pow_le_one₀ (norm_nonneg _) hz

lemma z8_geom_root {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    ∑ ρ ∈ range m, (ζ ^ n) ^ (ρ + 1) = if m ∣ n then (m : ℂ) else 0 := by
  by_cases h : m ∣ n
  · rw [ite_eq_left h, (hζ.pow_eq_one_iff_dvd n).2 h]; simp
  · rw [ite_eq_right h]
    have h1 : ζ ^ n ≠ 1 := fun e ↦ h ((hζ.pow_eq_one_iff_dvd n).1 e)
    have h2 : (ζ ^ n) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp_rw [pow_succ]
    rw [← sum_mul, geom_sum_eq h1, h2, sub_self, zero_div, zero_mul]

/-- `Σ_{ρ=1}^{m} Li₂(−ζ^ρY) = Li₂(−Y^m)/m` (`m` odd, `ζ` primitive, `|Y| ≤ 1`). -/
theorem z8_sum_Li2 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {Y : ℂ}
    (hY : ‖Y‖ ≤ 1) : ∑ ρ ∈ range m, V210.Li2 (-ζ ^ (ρ + 1) * Y) = V210.Li2 (-Y ^ m) / m := by
  have hm := hodd.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hs : ∀ ρ ∈ range m, HasSum (fun k : ℕ ↦ (-ζ ^ (ρ + 1) * Y) ^ (k + 1) / ((k : ℂ) + 1) ^ 2)
      (V210.Li2 (-ζ ^ (ρ + 1) * Y)) := fun ρ _ ↦ z8_hasSum_Li2 (by
    rw [norm_mul, norm_neg, norm_pow, hζ1, one_pow, one_mul]; exact hY)
  have h1 := hasSum_sum hs
  set F : ℕ → ℂ := fun k ↦ (-Y) ^ (k + 1) * (if m ∣ k + 1 then (m : ℂ) else 0) /
    ((k : ℂ) + 1) ^ 2 with hF
  have h2 : (fun k : ℕ ↦ ∑ ρ ∈ range m, (-ζ ^ (ρ + 1) * Y) ^ (k + 1) / ((k : ℂ) + 1) ^ 2) = F := by
    funext k
    simp only [hF]
    rw [← z8_geom_root hζ (k + 1), ← sum_div, mul_sum]
    congr 1
    refine sum_congr rfl fun ρ _ ↦ ?_
    rw [← pow_mul, mul_comm (k + 1), pow_mul]
    ring
  rw [h2] at h1
  set g : ℕ → ℕ := fun l ↦ m * l + (m - 1) with hg
  have hginj : Function.Injective g := fun a b hab ↦ by
    simp only [hg] at hab
    have := Nat.eq_of_mul_eq_mul_left hm (by omega : m * a = m * b)
    exact this
  have hz : ∀ k, k ∉ Set.range g → F k = 0 := by
    intro k hk
    simp only [hF]
    rw [ite_eq_right, mul_zero, zero_div]
    rintro ⟨c, hc⟩
    apply hk
    refine ⟨c - 1, ?_⟩
    simp only [hg]
    rcases c with _ | c
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [mul_add, mul_one] at hc; omega
  have h3 : HasSum (F ∘ g) (V210.Li2 (-Y ^ m) / m) := by
    have := (z8_hasSum_Li2 (z := -Y ^ m) (by
      rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hY)).div_const (m : ℂ)
    convert this using 1
    funext l
    simp only [Function.comp, hF, hg]
    have e1 : m * l + (m - 1) + 1 = m * (l + 1) := by
      rw [mul_add, mul_one]; omega
    rw [e1, ite_eq_left (dvd_mul_right _ _)]
    have e2 : ((m * l + (m - 1) : ℕ) : ℂ) + 1 = (m : ℂ) * ((l : ℂ) + 1) := by
      have : ((m * l + (m - 1) + 1 : ℕ) : ℂ) = ((m * (l + 1) : ℕ) : ℂ) := by rw [e1]
      push_cast at this ⊢
      linear_combination this
    rw [e2, pow_mul, hodd.neg_pow, neg_pow (Y ^ m)]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hl : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast l.succ_ne_zero
    field_simp
  exact h1.unique ((hginj.hasSum_iff hz).1 h3)

/-- `v·e^{−s}` with `v = −pe^{−W/m}` stays in the closed disc and away from `1`. -/
lemma z8_v_props {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : ∀ p : ℂ, p ^ m = 1 → ∀ W : ℂ, 0 ≤ W.re → |W.im| ≤ 1 → δ ≤ ‖1 + p * cexp (-W / m)‖)
    {p : ℂ} (hp : p ^ m = 1) {W : ℂ} (hW : 0 ≤ W.re) (hWi : |W.im| ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ‖-p * cexp (-W / m) * cexp (-(s : ℂ))‖ ≤ 1 ∧
      δ ≤ ‖1 - -p * cexp (-W / m) * cexp (-(s : ℂ))‖ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp1 : ‖p‖ = 1 := by
    have := congrArg norm hp
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  have e : -p * cexp (-W / m) * cexp (-(s : ℂ)) = -(p * cexp (-(W + m * s) / m)) := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [neg_mul, neg_mul, mul_assoc, ← Complex.exp_add]
    congr 3; field_simp; ring
  have hre : 0 ≤ (W + m * s).re := by
    simp only [add_re, mul_re, natCast_re, ofReal_re, natCast_im, ofReal_im, mul_zero, sub_zero]
    positivity
  have him : |(W + m * s).im| ≤ 1 := by simpa using hWi
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [norm_neg, norm_mul, hp1, one_mul, Complex.norm_exp, Real.exp_le_one_iff]
    have : (-(W + m * s) / (m : ℂ)).re = -((W + m * s).re / m) := by
      rw [show (-(W + m * s) / (m : ℂ)) = (-(W + m * s)) * ((1 / (m : ℝ) : ℝ) : ℂ) by
        push_cast; ring, Complex.mul_re]
      simp; ring
    rw [this]
    have : 0 ≤ (W + m * s).re / m := by positivity
    linarith
  · rw [sub_neg_eq_add]; exact hδ p hp _ hre him

/-- The sum over `ρ` in Lemma P300 (b): with `Y = e^{−W/m}`,
`Σ_ρ L(−ζ^ρYe^{−θ_ρt}) = Li₂(−e^{−W})/(m²t) + Σ_ρ (θ_ρ/m − ½)log(1 + ζ^ρY) + O(t)`. -/
theorem z8_sum_L {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ W : ℂ, 0 ≤ W.re → |W.im| ≤ 1 → ∀ θ : ℕ → ℝ,
      (∀ ρ ∈ range m, 0 ≤ θ ρ ∧ θ ρ ≤ 2 * m) →
      ‖∑ ρ ∈ range m, z8_L m t (-ζ ^ (ρ + 1) * cexp (-W / m) * cexp (-((θ ρ : ℂ) * t))) -
          V210.Li2 (-cexp (-W)) / ((m : ℂ) ^ 2 * t) -
          ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) *
            Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m))‖ ≤ C * t := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ0, hδ⟩ := z8_delta hodd
  refine ⟨m * (4 * m / δ + m / δ + 8 * m / (3 * δ)), fun t ht W hW hWi θ hθ ↦ ?_⟩
  have hmt : (m : ℂ) * t ≠ 0 := by
    have : (m : ℝ) * t ≠ 0 := by positivity
    exact_mod_cast this
  set Y := cexp (-W / m)
  have hY : ‖Y‖ ≤ 1 := by
    have := (z8_v_props hm hδ (one_pow m) hW hWi 0 le_rfl).1
    simpa using this
  set ap : ℕ → ℂ := fun ρ ↦ V210.Li2 (-ζ ^ (ρ + 1) * Y) / ((m : ℂ) * t) +
    θ ρ / m * Complex.log (1 - -ζ ^ (ρ + 1) * Y) - Complex.log (1 - -ζ ^ (ρ + 1) * Y) / 2
    with hap
  have hsum : ∑ ρ ∈ range m, ap ρ = V210.Li2 (-cexp (-W)) / ((m : ℂ) ^ 2 * t) +
      ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) *
        Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m)) := by
    have hYm : -Y ^ m = -cexp (-W) := by
      rw [← Complex.exp_nat_mul]; congr 2
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    have h1 : ∑ ρ ∈ range m, ap ρ = (∑ ρ ∈ range m, V210.Li2 (-ζ ^ (ρ + 1) * Y)) / ((m : ℂ) * t) +
        ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) *
          Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m)) := by
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun ρ _ ↦ ?_
      simp only [hap, sub_neg_eq_add, neg_mul]
      push_cast; ring
    rw [h1, z8_sum_Li2 hodd hζ hY, hYm]
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    congr 1
    field_simp
  have heq : ∑ ρ ∈ range m, z8_L m t (-ζ ^ (ρ + 1) * cexp (-W / m) * cexp (-((θ ρ : ℂ) * t))) -
      V210.Li2 (-cexp (-W)) / ((m : ℂ) ^ 2 * t) -
      ∑ ρ ∈ range m, ((θ ρ / m - 1 / 2 : ℝ) : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * cexp (-W / m)) =
      ∑ ρ ∈ range m, (z8_L m t (-ζ ^ (ρ + 1) * Y * cexp (-((θ ρ : ℂ) * t))) - ap ρ) := by
    rw [sum_sub_distrib, hsum]; ring
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ ρ ∈ range m, ‖z8_L m t (-ζ ^ (ρ + 1) * Y * cexp (-((θ ρ : ℂ) * t))) - ap ρ‖ ≤
      (4 * m / δ + m / δ + 8 * m / (3 * δ)) * t := by
    intro ρ hρ
    have hp : (ζ ^ (ρ + 1)) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have h := z8_L_approx hm (θ := θ ρ) ht (hθ ρ hρ).1 hδ0
      (v := -ζ ^ (ρ + 1) * Y) fun s hs ↦ z8_v_props hm hδ hp hW hWi s hs
    refine h.trans ?_
    obtain ⟨h0, h2⟩ := hθ ρ hρ
    have e1 : θ ρ ^ 2 * t / (m * δ) ≤ 4 * m / δ * t := by
      rw [div_le_iff₀ (by positivity)]
      have : θ ρ ^ 2 ≤ 4 * m ^ 2 := by nlinarith
      calc θ ρ ^ 2 * t ≤ 4 * m ^ 2 * t := by gcongr
        _ = 4 * m / δ * t * (m * δ) := by field_simp
    have e2 : θ ρ * t / (2 * δ) ≤ m / δ * t := by
      rw [div_le_iff₀ (by positivity)]
      calc θ ρ * t ≤ 2 * m * t := by gcongr
        _ = m / δ * t * (2 * δ) := by field_simp
    have e3 : 8 * m * t / (3 * δ) = 8 * m / (3 * δ) * t := by ring
    linarith
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]; ring

end MockTheta.Z8
