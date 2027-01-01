module

public import MockTheta.N74BT169f
public import MockTheta.N74BT170g
import Mathlib.Tactic

/-!
# v174 Theorem 169: `q = 1`, a factor `1/(−q)_m` with a sign

For `F₁ = 1/(−q)_m`, `F₂ = (−q)_n`, `s₂ = +1`, `s₁ = ±1`, at `q = e^{−t}`: if `b ≥ 0`, or `b < 0`
with `(a − ½)c ≥ b²` and `|b|v_c < log 2`, then `(0, v_c)` is the only maximiser of `H_odd`,
`c₁e^{k_c(v_c)/t} ≤ ψ^{(c,e)} ≤ (C/√t)e^{k_c(v_c)/t}`, `f/ψ^{(c,e)} → 1/(1 − s₁y_c^b/2)` and
`t·log|f| → k_c(v_c) = max H_odd`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- **v174 Theorem 169.** Let `F₁ = 1/(−q)_m`, `F₂ = (−q)_n`, `s₂ = +1`, `s₁ = ±1` and
`q = e^{−t}`. Suppose `b ≥ 0`, or `b < 0` with `(a − ½)c ≥ b²` and `|b|·v_c < log 2`. Then
`(0, v_c)` is the only maximiser of `H_odd`, `c₁e^{k_c(v_c)/t} ≤ ψ^{(c,e)} ≤ (C/√t)e^{k_c(v_c)/t}`,
`f/ψ^{(c,e)} → 1/(1 − s₁y_c^b/2)` (`y_c = e^{−v_c}`), and `t·log|f| → k_c(v_c) = max H_odd`, so
`κ(1) = κ_term`.

Scope: `f = n74_b_f 1 t s₁ 1 a b c d e 1 (−1)` (integer exponent `kf_E`, with `a ≡ d`, `c ≡ e`
mod 2 so that it is the exponent of the text); added hypothesis `b² < ac` (automatic for
`b < 0`; it holds for the census classes); `v_c = n74_b_vc c` is the positive zero of
`−cV + log(1 + e^{−V})` (that is, `e^{cv_c} = 1 + e^{−v_c}`), `k_c = n74_b_kc c`,
`ψ^{(c,e)} = n74_b_psi c e t = Σ_n q^{(cn²+en)/2}(−q)_n`; the bounds for `ψ` hold for
`0 < t ≤ 1`. Not formalised: the census count (19 classes, 194 functions) and the table.
[formalises: v174 Theorem 169] -/
theorem n74_b_theorem169 {a b c d e : ℤ} {s₁ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (ha : 0 < a)
    (hc : 0 < c) (hb2 : b ^ 2 < a * c) (had : Even (a - d)) (hce : Even (c - e))
    (hh : n74_b_hyp169 a b c) :
    (0 < n74_b_vc c ∧ (c : ℝ) * n74_b_vc c = Real.log (1 + Real.exp (-n74_b_vc c)) ∧
      n74_b_H 1 a b c 1 (-1) 0 (n74_b_vc c) = n74_b_kc c (n74_b_vc c) ∧
      (∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ≠ (0, n74_b_vc c) →
        n74_b_H 1 a b c 1 (-1) U V < n74_b_kc c (n74_b_vc c)) ∧
      n74_b_Hmax 1 a b c 1 (-1) = n74_b_kc c (n74_b_vc c)) ∧
    (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      c₁ * Real.exp (n74_b_kc c (n74_b_vc c) / t) ≤ n74_b_psi c e t ∧
      n74_b_psi c e t ≤ C / √t * Real.exp (n74_b_kc c (n74_b_vc c) / t)) ∧
    Tendsto (fun t ↦ n74_b_f 1 t s₁ 1 a b c d e 1 (-1) / (n74_b_psi c e t : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / (1 - s₁ * ((Real.exp (-n74_b_vc c) ^ (b : ℤ) / 2 : ℝ) : ℂ)))) ∧
    Tendsto (fun t ↦ t * Real.log ‖n74_b_f 1 t s₁ 1 a b c d e 1 (-1)‖) (𝓝[>] 0)
      (𝓝 (n74_b_kc c (n74_b_vc c))) := by
  obtain ⟨hv0, hv⟩ := n74_b_vc_spec hc
  have hpow : Real.exp (-n74_b_vc c) ^ (b : ℤ) = Real.exp (-(b * n74_b_vc c)) := by
    rw [← Real.rpow_intCast, ← Real.exp_mul]; congr 1; ring
  have hlim := n74_b_T169_lim (d := d) (e := e) hs₁ ha hc hb2 had hce hh
  obtain ⟨c₁, C, hc₁, hC, hψ⟩ := n74_b_psi_bounds e hc
  have hHm := n74_b_Hmax1 ha hc hh
  refine ⟨⟨hv0, by rw [hv, n55c_g_one], n74_b_H1_zero a b c _,
    fun U V hU hV hne ↦ n74_b_H1_lt ha hc hh hU hV hne, hHm⟩,
    ⟨c₁, C, hc₁, hC, fun t ht ht1 ↦ ⟨(hψ t ht ht1).2.1, (hψ t ht ht1).2.2⟩⟩,
    by rw [hpow]; exact hlim, ?_⟩
  -- `t·log|f|`
  set k := n74_b_kc c (n74_b_vc c)
  set L := n74_b_L169 s₁ b c
  have hbv : -(b * n74_b_vc c) < Real.log 2 := by
    have := n74_b_bm_lt hh
    have : -((b : ℝ) * n74_b_vc c) ≤ max 0 (-(b : ℝ)) * n74_b_vc c := by
      nlinarith [le_max_right 0 (-(b : ℝ))]
    linarith
  have hL : L ≠ 0 := one_div_ne_zero (n74_b_den_ne hs₁ hbv)
  have hLp : 0 < ‖L‖ := norm_pos_iff.2 hL
  obtain ⟨CU, hCU, hup⟩ := n74_b_theorem167 one_pos IsPrimitiveRoot.one hs₁ (Or.inl rfl) d e
    ha hc hb2 (Or.inl rfl) (Or.inr rfl)
  have hev := (tendsto_order.1 hlim.norm).1 (‖L‖ / 2) (by linarith)
  have hK : ∀ t : ℝ, k / t = k / (1 * t) := fun t ↦ by rw [one_mul]
  refine n74_b_tlog (c₁ := ‖L‖ / 2 * c₁) (C₂ := CU) (K := 1) (by positivity) hCU one_pos ?_ ?_
    |>.congr' (Eventually.of_forall fun _ ↦ rfl) |> fun h ↦ by simpa using h
  · filter_upwards [hev, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t h ht ht'
    have ht0 : (0 : ℝ) < t := ht
    obtain ⟨-, hlo, -⟩ := hψ t ht0 ht'.2.le
    have hψp : 0 < n74_b_psi c e t := lt_of_lt_of_le (by positivity) hlo
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hψp.le, lt_div_iff₀ hψp] at h
    have h2 : t ^ 2 ≤ 1 := by nlinarith [ht'.2]
    rw [← hK]
    have h3 : ‖L‖ / 2 * c₁ * t ^ 2 * Real.exp (k / t) ≤ ‖L‖ / 2 * c₁ * Real.exp (k / t) := by
      have : 0 ≤ ‖L‖ / 2 * c₁ * Real.exp (k / t) := by positivity
      nlinarith
    have h4 : ‖L‖ / 2 * c₁ * Real.exp (k / t) ≤ ‖L‖ / 2 * n74_b_psi c e t := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
    linarith
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
    have := (hup t ht ht'.2.le).2
    rwa [hHm, Nat.cast_one, one_pow] at this

end MockTheta.N74
