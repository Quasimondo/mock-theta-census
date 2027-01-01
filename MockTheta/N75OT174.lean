module

public import MockTheta.N75OT173b
import Mathlib.Tactic

/-!
# v175 Theorem 174 (d1243 at `q = −1`) and Corollary 40 (ii), (iii)

At `q = −e^{−t}` Theorem 172 (c), `𝔉(2, 2) = q²(q³ − 1)(q² − 1)𝔉(4, 6) − (1 + q³)𝔉(2, 4) + 2Φ(2) +
2q³Φ(4) + 2q⁵Φ(6)`, holds for the analytic sums (`n75_o_Rel.c2` with `n75_o_rel_at`); the two
coefficients are `4t + O(t²)` and `3t + O(t²)`, and the single sums are `o(t·E₂)`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N74 MockTheta.RK MockTheta.K159

lemma n75_o_slope (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (c * t) - 1) / t) (𝓝[>] 0) (𝓝 c) := by
  have h : HasDerivAt (fun t ↦ Real.exp (c * t)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  refine h.tendsto_slope_zero_right.congr fun t ↦ ?_
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
  ring

lemma n75_o_neg_one : IsPrimitiveRoot (-1 : ℂ) (2 * 1) := by
  simpa using IsPrimitiveRoot.neg_one 0 (by norm_num)

lemma n75_o_qreal (t : ℝ) : (-1 : ℂ) * cexp (-(t : ℂ)) = ((-Real.exp (-t) : ℝ) : ℂ) := by
  rw [ofReal_neg, ofReal_exp, ofReal_neg]; ring

/-- `q²(q³ − 1)(q² − 1)/t → 4` and `(1 + q³)/t → 3` at `q = −e^{−t}`. -/
lemma n75_o_coeffs :
    Tendsto (fun t : ℝ ↦ ((-1 : ℂ) * cexp (-(t : ℂ))) ^ 2 * (((-1 : ℂ) * cexp (-(t : ℂ))) ^ 3 - 1) *
      (((-1 : ℂ) * cexp (-(t : ℂ))) ^ 2 - 1) / t) (𝓝[>] 0) (𝓝 4) ∧
    Tendsto (fun t : ℝ ↦ (1 + ((-1 : ℂ) * cexp (-(t : ℂ))) ^ 3) / t) (𝓝[>] 0) (𝓝 3) := by
  have he : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous (fun t : ℝ ↦ Real.exp (-t)) := by fun_prop
    simpa using this.tendsto 0
  have e2 : ∀ t : ℝ, Real.exp (-t) ^ 2 = Real.exp (-2 * t) := fun t ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  have e3 : ∀ t : ℝ, Real.exp (-t) ^ 3 = Real.exp (-3 * t) := fun t ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  constructor
  · have hr : Tendsto (fun t : ℝ ↦ Real.exp (-t) ^ 2 * (-Real.exp (-t) ^ 3 - 1) *
        ((Real.exp (-2 * t) - 1) / t)) (𝓝[>] 0) (𝓝 (1 ^ 2 * (-1 ^ 3 - 1) * (-2))) :=
      ((he.pow 2).mul ((he.pow 3).neg.sub_const 1)).mul (n75_o_slope (-2))
    have hc := (continuous_ofReal.tendsto _).comp hr
    norm_num at hc
    refine hc.congr fun t ↦ ?_
    simp only [Function.comp, n75_o_qreal]
    push_cast
    rw [show cexp (-(2 * (t : ℂ))) = cexp (-(t : ℂ)) ^ 2 by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    ring
  · have hr : Tendsto (fun t : ℝ ↦ -((Real.exp (-3 * t) - 1) / t)) (𝓝[>] 0) (𝓝 (-(-3))) :=
      (n75_o_slope (-3)).neg
    have hc := (continuous_ofReal.tendsto _).comp hr
    norm_num at hc
    refine hc.congr fun t ↦ ?_
    simp only [Function.comp, n75_o_qreal]
    push_cast
    rw [show cexp (-(3 * (t : ℂ))) = cexp (-(t : ℂ)) ^ 3 by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    ring

/-- The real constants: `4·2^{−5/2}(1 + r²) − 3·2^{−3/2}(1 + r²) = −r`, `r = 1 + √2`. -/
lemma n75_o_real_consts :
    (4 : ℝ) * ((√2)⁻¹ ^ 2 * (√2)⁻¹ ^ 3 * (1 + (1 + √2) ^ 2)) -
      3 * ((√2)⁻¹ * (√2)⁻¹ ^ 2 * (1 + (1 + √2) ^ 2)) = -(1 + √2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √2 ≠ 0 := by positivity
  field_simp
  linear_combination (√2 ^ 4 + √2 ^ 3 - √2 ^ 2 - 4 * √2 - 4) * hs2

/-- The limits of `𝔉(4, 6)/E₂` and `𝔉(2, 4)/E₂` at `q = −e^{−t}`: `r/2` and `r` (written as
`2^{−5/2}(1 + r²)` and `2^{−3/2}(1 + r²)`). -/
lemma n75_o_lims46 :
    Tendsto (fun t ↦ n75_o_F (-1) t 2 3 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
      (𝓝 ((((√2)⁻¹ ^ 2 * (√2)⁻¹ ^ 3 * (1 + (1 + √2) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 2 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
      (𝓝 ((((√2)⁻¹ * (√2)⁻¹ ^ 2 * (1 + (1 + √2) ^ 2) : ℝ) : ℂ))) := by
  have hx : ((n74_b_xo (2 * 1) : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := by rw [n74_b_xo_two]
  have X23 : n75_o_Xi 1 (-1) 2 3 = ((1 + (1 + √2) ^ 2 : ℝ) : ℂ) := by
    have := n75_o_Xi_nat 1 (-1) 2 3
    rw [n74_b_Xi_neg_one] at this
    norm_num at this
    rw [this]; push_cast; ring
  have X12 : n75_o_Xi 1 (-1) 1 2 = ((1 + (1 + √2) ^ 2 : ℝ) : ℂ) := by
    have := n75_o_Xi_nat 1 (-1) 1 2
    rw [n74_b_Xi_neg_one] at this
    norm_num at this
    rw [this]; push_cast; ring
  constructor
  · have h := n75_o_lim170 n75_o_neg_one one_pos 2 3
    rw [X23, hx] at h
    convert h using 2
    push_cast; norm_num
  · have h := n75_o_lim170 n75_o_neg_one one_pos 1 2
    rw [X12, hx] at h
    convert h using 2
    push_cast; norm_num

/-- `d1243/(t·E₂) → −(1 + √2)` at `q = −e^{−t}`. -/
lemma n75_o_T174a :
    Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_E2 1 (-1) t)) (𝓝[>] 0)
      (𝓝 (((-(1 + √2) : ℝ) : ℂ))) := by
  obtain ⟨hA, hB⟩ := n75_o_coeffs
  obtain ⟨h23, h12⟩ := n75_o_lims46
  obtain ⟨-, hP⟩ := n75_o_small n75_o_neg_one one_pos
  have hq : Tendsto (fun t : ℝ ↦ (-1 : ℂ) * cexp (-(t : ℂ))) (𝓝[>] 0) (𝓝 (-1)) :=
    n75_o_q_tendsto n75_o_neg_one one_pos
  have L := ((hA.mul h23).sub (hB.mul h12)).add (((hP 1 1).const_mul 2).add
    ((((hq.pow 3).const_mul 2).mul (hP 1 2)).add (((hq.pow 5).const_mul 2).mul (hP 1 3))))
  simp only [mul_zero, add_zero] at L
  rw [← n75_o_real_consts]
  push_cast at L ⊢
  obtain ⟨c₀, hc₀, hlow⟩ := (n74_b_theorem165 n75_o_neg_one one_pos 0 0).1
  refine L.congr' ?_
  filter_upwards [hlow, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with t hl ht ht1
  have ht0 : (0 : ℝ) < t := ht
  have hE : n75_o_E2 1 (-1) t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hl)
  have hc := (n75_o_rel_at n75_o_neg_one one_pos ht1.1 ht1.2).c2
  simp only [n75_o_u, Units.val_mk0] at hc
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  rw [hc]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one]
  field_simp
  ring

/-- **v175 Theorem 174.** At `q = −e^{−t}`, `t → 0⁺`: `d1243/(t·E₂) → −(1 + √2)`,
`d1243/(t·d1151) → 1/4`, `t·log|d1243| → π²/24`; and `𝔉(4, 6)/E₂ → r/2`, `𝔉(2, 4)/E₂ → r`.

Scope: `d1243 = 𝔉(2, 2) = n75_o_F (−1) t 1 1`, `d1151 = n75_o_F (−1) t 0 0`,
`E₂ = n75_o_E2 1 (−1) t` (the double sums of Theorem 170 of v174 at `ζ = −1`); the limits
`r/2 = 2^{−5/2}(1 + r²)`, `r = 2^{−3/2}(1 + r²)` are written in that form; "the exponent
`1/24`" is the limit of `t·log|d1243|`. The remark that this is Observation M47 (a) of v171
as a limit is not formalised.
[formalises: v175 Theorem 174] -/
theorem n75_o_theorem174 :
    Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_E2 1 (-1) t)) (𝓝[>] 0)
      (𝓝 (((-(1 + √2) : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    Tendsto (fun t ↦ t * Real.log ‖n75_o_F (-1) t 1 1‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 24)) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 2 3 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
      (𝓝 ((((√2)⁻¹ ^ 2 * (√2)⁻¹ ^ 3 * (1 + (1 + √2) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 2 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
      (𝓝 ((((√2)⁻¹ * (√2)⁻¹ ^ 2 * (1 + (1 + √2) ^ 2) : ℝ) : ℂ))) := by
  have ha := n75_o_T174a
  have h00 := n75_o_lim170 n75_o_neg_one one_pos 0 0
  rw [n75_o_Xi00_neg_one] at h00
  simp only [zpow_zero, one_mul] at h00
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) - √2 ≠ 0 := by
    intro h; nlinarith
  have h4 : (4 / (1 - (√2 : ℝ) : ℂ)) ≠ 0 := by
    rw [div_ne_zero_iff]; refine ⟨by norm_num, ?_⟩; exact_mod_cast hs1
  have hrat := ha.div h00 h4
  have hval : ((-(1 + √2) : ℝ) : ℂ) / (4 / (1 - (√2 : ℝ))) = 1 / 4 := by
    have hc : (1 - (√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs1
    push_cast at hc ⊢
    field_simp
    have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs2
    linear_combination this
  rw [hval] at hrat
  obtain ⟨c₀, hc₀, hlow⟩ := (n74_b_theorem165 n75_o_neg_one one_pos 0 0).1
  have hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ n75_o_E2 1 (-1) t ≠ 0 := by
    filter_upwards [hlow, self_mem_nhdsWithin] with t hl ht
    have ht0 : (0 : ℝ) < t := ht
    exact ⟨ht0, norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hl)⟩
  have hrat' : Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0)
      (𝓝 (1 / 4)) := by
    refine hrat.congr' ?_
    filter_upwards [hE] with t ⟨ht, hEt⟩
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [Pi.div_apply]
    by_cases h0 : n75_o_F (-1) t 0 0 = 0
    · simp [h0]
    · field_simp
  refine ⟨ha, hrat', ?_, n75_o_lims46⟩
  -- the exponent
  have hlog00 := n75_o_T173i n75_o_neg_one one_pos
  rw [show Real.pi ^ 2 / 6 / ((2 * 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 24 by norm_num; ring] at hlog00
  have hn : Tendsto (fun t ↦ ‖n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)‖) (𝓝[>] 0)
      (𝓝 (1 / 4)) := by simpa using hrat'.norm
  have hlogr := (Real.continuousAt_log (by norm_num : (1 / 4 : ℝ) ≠ 0)).tendsto.comp hn
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have htlog : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.rpow_one, mul_comm]
  have L := (htlog.add (ht0.mul hlogr)).add hlog00
  simp only [zero_mul, zero_add] at L
  refine L.congr' ?_
  have hne1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0) ≠ 0 :=
    hrat'.eventually_ne (by norm_num)
  filter_upwards [hne1, hE] with t h1 hte
  have ht := hte.1
  have h0 : n75_o_F (-1) t 0 0 ≠ 0 := by
    intro h; apply h1; simp [h]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : n75_o_F (-1) t 1 1 = (t : ℂ) * (n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) *
      n75_o_F (-1) t 0 0 := by field_simp
  have hr : ‖n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have hf : ‖n75_o_F (-1) t 0 0‖ ≠ 0 := norm_ne_zero_iff.2 h0
  simp only [Function.comp]
  conv_rhs => rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.log_mul (mul_ne_zero ht.ne' hr) hf, Real.log_mul ht.ne' hr]
  ring

/-! ### Corollary 40 -/

variable {M : ℕ} {ζ : ℂ}

/-- 𝔉(−2k, 2k) with `k` odd lies in `𝒮` (as functions of `t`). -/
lemma n75_o_Zodd_inS (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {k : ℤ} (hk : Odd k) :
    n75_o_inS (n75_o_uF hζ hM) (n75_o_PF ζ) (n75_o_GF ζ (-k) k) := by
  have h := (n75_o_relF hζ hM).b0 k
  have hτ : n75_o_τF ζ 0 k = 0 := funext fun t ↦ by
    simp [n75_o_τF, n75_o_tau, rk_T_zero, Int.not_even_iff_odd.2 hk]
  rwa [hτ, zero_mul, sub_zero] at h

/-- Corollary 40 (iii): for odd `k`, `|𝔉(−2k, 2k)| ≤ (C/t²)e^{π²/(15N²t)}` as `t → 0⁺`
(the exponent is at most `1/60`), so `𝔉(−2k, 2k)/E₂ → 0`. -/
lemma n75_o_C40iii (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {k : ℤ} (hk : Odd k) :
    (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖n75_o_F ζ t (-k) k‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t)) ∧
    Tendsto (fun t ↦ n75_o_F ζ t (-k) k / n75_o_E2 M ζ t) (𝓝[>] 0) (𝓝 0) := by
  have hS := n75_o_Zodd_inS hζ hM hk
  constructor
  · obtain ⟨A, hA, B, hB, C, hC, hσ⟩ := hS
    obtain ⟨a, ha⟩ := n75_o_Lq_tendsto hζ hM hA
    obtain ⟨b, hb⟩ := n75_o_Lq_tendsto hζ hM hB
    obtain ⟨c, hc⟩ := n75_o_Lq_tendsto hζ hM hC
    obtain ⟨⟨c', C₁, t₀, -, ht₀, hbd⟩, -⟩ := n74_a_T161 hζ hM
    set K : ℝ := (‖a‖ + 1) + ((‖b‖ + 1) + (‖c‖ + 1)) * |C₁| with hK
    refine ⟨K, ?_⟩
    have ea := ha.norm.eventually (eventually_lt_nhds (lt_add_one ‖a‖))
    have eb := hb.norm.eventually (eventually_lt_nhds (lt_add_one ‖b‖))
    have ec := hc.norm.eventually (eventually_lt_nhds (lt_add_one ‖c‖))
    have hall := (ea.and (eb.and ec))
    rw [n75_o_filt, Filter.eventually_comap] at hall
    have ht₀' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min t₀ 1 :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually
        (eventually_lt_nhds (lt_min ht₀ one_pos))
    filter_upwards [hall, ht₀', self_mem_nhdsWithin] with t h htl ht
    have ht0 : (0 : ℝ) < t := ht
    have htm : t < t₀ := htl.trans_le (min_le_left _ _)
    have ht1 : t < 1 := htl.trans_le (min_le_right _ _)
    obtain ⟨h1, h2, h3⟩ := h ⟨t, ht0, ht1.le⟩ rfl
    have e := congrFun hσ ⟨t, ht0, ht1.le⟩
    simp only [n75_o_GF, n75_o_PF, Pi.add_apply, Pi.mul_apply] at e
    have hP0 := ((hbd t ht0 htm.le).2 0).2.2
    have hP1 := ((hbd t ht0 htm.le).2 1).2.2
    simp only [Nat.cast_zero, Nat.cast_one] at hP0 hP1
    set X : ℝ := C₁ / t ^ 2 * Real.exp (n74_a_H M / t)
    have hX : X ≤ |C₁| / t ^ 2 * Real.exp (n74_a_H M / t) := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (Real.exp_pos _).le
    have h1le : (1 : ℝ) ≤ 1 / t ^ 2 * Real.exp (n74_a_H M / t) := by
      have : (1 : ℝ) ≤ 1 / t ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        nlinarith
      have : (1 : ℝ) ≤ Real.exp (n74_a_H M / t) := Real.one_le_exp (by
        unfold n74_a_H; positivity)
      nlinarith
    rw [e]
    calc ‖A ⟨t, ht0, ht1.le⟩ + B ⟨t, ht0, ht1.le⟩ * n74_a_Phi ζ t 0 +
          C ⟨t, ht0, ht1.le⟩ * n74_a_Phi ζ t 1‖
        ≤ (‖a‖ + 1) + (‖b‖ + 1) * X + (‖c‖ + 1) * X := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add h1.le ?_)) ?_)
          · rw [norm_mul]; exact mul_le_mul h2.le hP0 (norm_nonneg _) (by positivity)
          · rw [norm_mul]; exact mul_le_mul h3.le hP1 (norm_nonneg _) (by positivity)
      _ ≤ (‖a‖ + 1) * (1 / t ^ 2 * Real.exp (n74_a_H M / t)) +
          ((‖b‖ + 1) + (‖c‖ + 1)) * (|C₁| / t ^ 2 * Real.exp (n74_a_H M / t)) := by
          have hb0 : 0 ≤ ‖b‖ + 1 := by positivity
          have hc0 : 0 ≤ ‖c‖ + 1 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hX hb0, mul_le_mul_of_nonneg_left hX hc0,
            mul_le_mul_of_nonneg_left h1le (by positivity : (0 : ℝ) ≤ ‖a‖ + 1)]
      _ = K / t ^ 2 * Real.exp (n74_a_H M / t) := by rw [hK]; ring
  · have := n75_o_inS_small hζ hM hS
    exact n75_o_tendsto_iff.1 (by simpa [n75_o_GF] using this)

/-- **v175 Corollary 40 (ii), (iii).** (ii) For every primitive root `ζ` of even order `N = 2M`,
the zeros of Observation M50 (a) of v174 are zeros: `Ξ_{2i,2j}(ζ) = 0` for `i + j ≡ 0 mod N`
with `i` odd, and, if `4 ∣ N`, for `(i, j) ≡ (N/2, N/2 + 1)` or `(N/2 + 1, N/2)`; for the sign
twist the same with `i` replaced by `i + N/2` (Theorem 173 (v)). (iii) For odd `k`,
`|𝔉(−2k, 2k)| ≤ (C/t²)e^{π²/(15N²t)}` (exponent at most `1/60`), so `𝔉(−2k, 2k)/E₂ → 0`, while
`d1243 = 𝔉(2, 2)` has `d1243/(t·d1151) → 1/4` at `q = −1`, where `Ξ_{2,2}(−1) = Ξ_{−2,2}(−1)`.

Scope: `Ξ = n75_o_Xi`, the twist constant `n74_b_Xif M ζ (−1) 1 2 (−1) 2`, `𝔉 = n75_o_F` at
`q = ζe^{−t}`. Not formalised: part (i), which collects census statements of v171 for 23
functions (its d1243 part is Theorem 174, `n75_o_theorem174`).
[formalises: v175 Corollary 40 (ii and iii)] -/
theorem n75_o_corollary40 :
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ i j : ℤ,
      ((((2 * M : ℕ) : ℤ) ∣ i + j ∧ Odd i) ∨ (Even M ∧
        ((((2 * M : ℕ) : ℤ) ∣ i - M ∧ ((2 * M : ℕ) : ℤ) ∣ j - (M + 1)) ∨
          (((2 * M : ℕ) : ℤ) ∣ i - (M + 1) ∧ ((2 * M : ℕ) : ℤ) ∣ j - M)))) →
      n75_o_Xi M ζ i j = 0 ∧ n74_b_Xif M ζ (-1) 1 2 (-1) 2 (i - M) j = 0) ∧
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ k : ℤ, Odd k →
      (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖n75_o_F ζ t (-k) k‖ ≤ C / t ^ 2 * Real.exp (n74_a_H M / t)) ∧
      Tendsto (fun t ↦ n75_o_F ζ t (-k) k / n75_o_E2 M ζ t) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    n75_o_Xi 1 (-1) 1 1 = n75_o_Xi 1 (-1) (-1) 1 := by
  refine ⟨fun {M ζ} hζ hM i j hij ↦ ?_, fun hζ hM k hk ↦ n75_o_C40iii hζ hM hk,
    n75_o_theorem174.2.1, n75_o_Xi_period n75_o_neg_one one_pos ⟨1, by norm_num⟩ (by simp)⟩
  obtain ⟨-, hB, hC⟩ := n75_o_T173iv hζ hM
  have h0 : n75_o_Xi M ζ i j = 0 := by
    rcases hij with ⟨hd, ho⟩ | ⟨hM2, h⟩
    · exact (hB i j hd).2 ho
    · exact hC hM2 i j h
  refine ⟨h0, ?_⟩
  rw [n75_o_T173v hζ hM, sub_add_cancel, h0]

end MockTheta.N75
