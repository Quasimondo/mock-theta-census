module

public import MockTheta.N74BT166c
public import MockTheta.N74BT170g
import Mathlib.Tactic

/-!
# v172 Theorem 166

At `q = ζe^{−t}`, `ζ` a primitive root of unity of odd order `N`, `d` odd, `e = 2k`:
`c·e^{π²/(60N²t)} ≤ |E_C|`, `|𝔉_C(d, e)| ≤ (C/t)·e^{π²/(60N²t)}`, `𝔉_C(d, e)/E_C → Ω_{d,e}(ζ)`,
and `t·log|𝔉_C(d, e)| → π²/(60N²)` where `Ω_{d,e}(ζ) ≠ 0`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

variable {N : ℕ} {ζ : ℂ}

/-- The upper bound `|𝔉_C(d, e)| ≤ (C/t)·e^{π²/(60N²t)}` for `0 < t ≤ 1`. -/
lemma n74_b_FC_upper (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n74_b_FC ζ t d k‖ ≤ C / t * Real.exp (π ^ 2 / (60 * (N : ℝ) ^ 2) / t) := by
  have hN := hodd.pos
  obtain ⟨C, hC0, hbm⟩ := n74_b_bm_gauss hodd hζ hd
  obtain ⟨CΨ, hCΨ, -, hΨ⟩ := n74_b_Psi_cont hodd hζ k
  refine ⟨CΨ * Real.exp C * Real.exp (1 / 2) * (4 * Real.exp 1), by positivity,
    fun t ht ht1 ↦ ?_⟩
  obtain ⟨hs, hF⟩ := (n74_b_FC_blocks hodd hζ hd k ht ht1).imp_right And.left
  set K := π ^ 2 / (60 * (N : ℝ) ^ 2)
  set A := CΨ * Real.exp C * Real.exp (K / t) * Real.exp (1 / 2)
  have hle : ∀ m : ℕ, ‖n74_b_bm ζ d t m * n74_b_Psi ζ k t ((ζ * cexp (-t)) ^ m)‖ ≤
      A * Real.exp (-(t * |(m : ℝ) - n74_b_u1 N / t|)) := by
    intro m
    have hw : ‖(ζ * cexp (-t)) ^ m‖ ≤ 1 := by
      rw [norm_pow, n74_b_norm_q hN hζ]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    rw [norm_mul]
    have h1 := (hbm t ht m).2
    have h2 := n74_b_gauss_all (x := (m : ℝ)) (u := n74_b_u1 N) ht ht1
    have h3 := (hΨ t ht.le _ hw).2
    calc ‖n74_b_bm ζ d t m‖ * ‖n74_b_Psi ζ k t ((ζ * cexp (-t)) ^ m)‖
        ≤ (Real.exp C * Real.exp (K / t) * (Real.exp (1 / 2) *
            Real.exp (-(t * |(m : ℝ) - n74_b_u1 N / t|)))) * CΨ := by
          refine mul_le_mul (h1.trans ?_) h3 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A * Real.exp (-(t * |(m : ℝ) - n74_b_u1 N / t|)) := by simp only [A]; ring
  obtain ⟨hgs, hgle⟩ := n74_b_two_sided ht (n74_b_u1 N / t)
  rw [hF]
  refine (tsum_of_norm_bounded (hgs.hasSum.mul_left A) hle).trans ?_
  have h4 : 2 * Real.exp t * (1 + 1 / t) ≤ 4 * Real.exp 1 / t := by
    have he : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht1
    have h5 : 1 + 1 / t ≤ 2 / t := by
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
      have e : 2 / t = 1 / t + 1 / t := by ring
      linarith
    calc 2 * Real.exp t * (1 + 1 / t) ≤ 2 * Real.exp 1 * (2 / t) := by gcongr
      _ = 4 * Real.exp 1 / t := by ring
  calc A * ∑' n : ℕ, Real.exp (-(t * |(n : ℝ) - n74_b_u1 N / t|))
      ≤ A * (4 * Real.exp 1 / t) := mul_le_mul_of_nonneg_left (hgle.trans h4) (by positivity)
    _ = _ := by simp only [A]; ring

/-- **Theorem 166 (v172).** At `q = ζe^{−t}`, `ζ` primitive of odd order `N`, `d` odd and
`e = 2k`: `c·e^{π²/(60N²t)} ≤ |E_C|` for small `t`, `|𝔉_C(d, e)| ≤ (C/t)·e^{π²/(60N²t)}` for
`0 < t ≤ 1`, `𝔉_C(d, e)/E_C → Ω_{d,e}(ζ)` as `t → 0⁺`, and where `Ω_{d,e}(ζ) ≠ 0`,
`t·log|𝔉_C(d, e)| → π²/(60N²)`.

Scope: `𝔉_C(d, e) = n74_b_FC ζ t d k` is the double sum `n74_b_f ζ t 1 1 1 1 2 d (2k) (−1) 1`
(`a, b, c = 1, 1, 2`, signs `+, +`, factors `(−q)_m` and `1/(−q)_n`);
`E_C = Σ_b b_{Nb}` with `b_m = q^{m(m+d)/2}(−q)_m`; `Ω_{d,e}(ζ) = n74_b_Om N ζ d k` with
`x = φ^{−1/N}` and `P_e` from its series. The upper bound is proved for `0 < t ≤ 1` (the text:
`t ≤ 1/N`).
The remark that `N = 1` gives Theorem 163 of v169 is not restated.
[formalises: v172 Theorem 166] -/
theorem n74_b_theorem166 (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d)
    (k : ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * Real.exp (π ^ 2 / (60 * (N : ℝ) ^ 2) / t) ≤ ‖n74_b_EC N ζ d t‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n74_b_FC ζ t d k‖ ≤ C / t * Real.exp (π ^ 2 / (60 * (N : ℝ) ^ 2) / t)) ∧
    Tendsto (fun t ↦ n74_b_FC ζ t d k / n74_b_EC N ζ d t) (𝓝[>] 0) (𝓝 (n74_b_Om N ζ d k)) ∧
    (n74_b_Om N ζ d k ≠ 0 → Tendsto (fun t ↦ t * Real.log ‖n74_b_FC ζ t d k‖) (𝓝[>] 0)
      (𝓝 (π ^ 2 / (60 * (N : ℝ) ^ 2)))) := by
  obtain ⟨c₀, hc₀, hcore⟩ := n74_b_T166_core hodd hζ hd k
  obtain ⟨C, hC, hup⟩ := n74_b_FC_upper hodd hζ hd k
  set K := π ^ 2 / (60 * (N : ℝ) ^ 2)
  set Ω := n74_b_Om N ζ d k
  have hEC0 : ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t < τ →
      ‖n74_b_FC ζ t d k - Ω * n74_b_EC N ζ d t‖ ≤ η * ‖n74_b_EC N ζ d t‖ ∧
      0 < ‖n74_b_EC N ζ d t‖ ∧ c₀ * Real.exp (K / t) ≤ ‖n74_b_EC N ζ d t‖ := by
    intro η hη
    obtain ⟨τ, hτ, h⟩ := hcore η hη
    exact ⟨τ, hτ, fun t ht htτ ↦ ⟨(h t ht htτ).1,
      lt_of_lt_of_le (by positivity) (h t ht htτ).2, (h t ht htτ).2⟩⟩
  refine ⟨⟨c₀, hc₀, ?_⟩, ⟨C, hC, hup⟩, ?_, fun hΩ ↦ ?_⟩
  · obtain ⟨τ, hτ, h⟩ := hEC0 1 one_pos
    filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
    exact (h t ht.1 ht.2).2.2
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨τ, hτ, h⟩ := hEC0 (ε / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
    obtain ⟨h1, h2, -⟩ := h t ht.1 ht.2
    have hE : n74_b_EC N ζ d t ≠ 0 := norm_pos_iff.1 h2
    rw [dist_eq_norm, show n74_b_FC ζ t d k / n74_b_EC N ζ d t - Ω =
      (n74_b_FC ζ t d k - Ω * n74_b_EC N ζ d t) / n74_b_EC N ζ d t by field_simp, norm_div,
      div_lt_iff₀ h2]
    nlinarith
  · have hΩ0 : 0 < ‖Ω‖ := norm_pos_iff.2 hΩ
    have hK : (0 : ℝ) < 60 * (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < N := by exact_mod_cast hodd.pos
      positivity
    have e : ∀ t : ℝ, Real.exp (K / t) = Real.exp (π ^ 2 / (60 * (N : ℝ) ^ 2 * t)) := fun t ↦ by
      rw [div_div]
    obtain ⟨τ, hτ, h⟩ := hEC0 (‖Ω‖ / 2) (by positivity)
    refine n74_b_tlog (c₁ := ‖Ω‖ / 2 * c₀) (C₂ := C) (by positivity) hC hK ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hτ one_pos)] with t ht
      have ht0 := ht.1
      have htτ : t < τ := ht.2.trans_le (min_le_left _ _)
      have ht1 : t < 1 := ht.2.trans_le (min_le_right _ _)
      obtain ⟨h1, -, h3⟩ := h t ht0 htτ
      have h4 : ‖Ω‖ * ‖n74_b_EC N ζ d t‖ - ‖n74_b_FC ζ t d k - Ω * n74_b_EC N ζ d t‖ ≤
          ‖n74_b_FC ζ t d k‖ := by
        have := norm_sub_norm_le (Ω * n74_b_EC N ζ d t)
          (Ω * n74_b_EC N ζ d t - n74_b_FC ζ t d k)
        rw [sub_sub_cancel, norm_mul, norm_sub_rev] at this
        linarith
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      rw [← e]
      have hEp : 0 < Real.exp (K / t) := Real.exp_pos _
      have h5 : ‖Ω‖ / 2 * c₀ * t ^ 2 * Real.exp (K / t) ≤ ‖Ω‖ / 2 * (c₀ * Real.exp (K / t)) := by
        have := mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ ‖Ω‖ / 2 * c₀ * Real.exp (K / t))
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖Ω‖ / 2)
      nlinarith
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [← e]
      refine (hup t ht.1 ht.2.le).trans ?_
      have h4 : t ^ 4 ≤ t := by
        have : t ^ 4 = t * t ^ 3 := by ring
        rw [this]
        exact mul_le_of_le_one_right ht.1.le (pow_le_one₀ ht.1.le ht.2.le)
      have : C / t ≤ C / t ^ 4 := div_le_div_of_nonneg_left hC.le (pow_pos ht.1 4) h4
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

end MockTheta.N74
