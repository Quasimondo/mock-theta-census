module

public import MockTheta.N74BT171b
public import MockTheta.N74AC34
public import MockTheta.N74BT170g
import Mathlib.Tactic

/-!
# v174 Theorem 171: even order, the factors `(−q)_m` and `1/(−q)_n`
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

variable {M : ℕ} {ζ : ℂ} {s₁ : ℂ} {a b d : ℤ}

/-- The limit `f/E → Σ_{m<M} s₁^m ζ^{(am²+dm)/2}(−ζ; ζ)_m λ_{e+2bm}`. -/
lemma n74_b_T171_lim (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (ha : 1 ≤ a) (hb : -1 ≤ b) (hb2 : b ^ 2 < a * 2) (had : Even (a - d)) (l : ℕ) :
    Tendsto (fun t ↦ n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m))) := by
  obtain ⟨⟨c, CE, t₀, hc, ht₀, hE⟩, -, hlam, -⟩ := n74_a_T161 hζ hM
  obtain ⟨C, hC, hdec⟩ := n74_b_decomp171 hζ hM hs₁ ha hb hb2 had l
  set m₀ := 6 * (2 * M)
  set H := π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)
  have hHe : n74_a_H M = H := rfl
  -- the finite part
  have hfin : Tendsto (fun t ↦ ∑ m ∈ range m₀, n74_b_A171 ζ t s₁ a d m *
      (n74_a_Phi ζ t (l + b * m) / n74_a_E M ζ t)) (𝓝[>] 0)
      (𝓝 (∑ m ∈ range m₀, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m))) :=
    tendsto_finsetSum _ fun m _ ↦ (n74_b_A171_tendsto hζ hM s₁ a d m).mul (hlam _)
  have hsub : ∑ m ∈ range m₀, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m) =
      ∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m) := by
    refine (sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_).symm
    rw [n74_b_A171z_zero hζ hM s₁ a d (not_lt.1 (by simpa using hm)), zero_mul]
  rw [hsub] at hfin
  -- the remainder
  set R : ℝ → ℂ := fun t ↦ ∑' i : ℕ, n74_b_A171 ζ t s₁ a d (i + m₀) *
    n74_a_Phi ζ t (l + b * ((i + m₀ : ℕ) : ℤ))
  have hR : Tendsto (fun t ↦ R t / n74_a_E M ζ t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun t : ℝ ↦ C / c * t) (𝓝[>] 0) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min one_pos ht₀)] with t ht ht'
      have ht0 : (0 : ℝ) < t := ht
      have ht1 : t ≤ 1 := ht'.2.le.trans (min_le_left _ _)
      have htt : t ≤ t₀ := ht'.2.le.trans (min_le_right _ _)
      have hlo := (hE t ht0 htt).1
      rw [hHe] at hlo
      have hRb := (hdec t ht0 ht1).2.2
      have hpos : 0 < c * t * Real.exp (H / t) := by positivity
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hpos hlo)]
      calc ‖R t‖ ≤ C * t ^ 2 * Real.exp (H / t) := hRb
        _ = C / c * t * (c * t * Real.exp (H / t)) := by field_simp
        _ ≤ C / c * t * ‖n74_a_E M ζ t‖ :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    · have : Tendsto (fun t : ℝ ↦ C / c * t) (𝓝 0) (𝓝 (C / c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  have hsum := hfin.add hR
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min one_pos ht₀)] with t ht ht'
  have ht0 : (0 : ℝ) < t := ht
  have ht1 : t ≤ 1 := ht'.2.le.trans (min_le_left _ _)
  have htt : t ≤ t₀ := ht'.2.le.trans (min_le_right _ _)
  have hEne : n74_a_E M ζ t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hE t ht0 htt).1)
  obtain ⟨hg, hf, -⟩ := hdec t ht0 ht1
  rw [hf, ← hg.sum_add_tsum_nat_add m₀, add_div, sum_div]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_div_assoc]

/-- **v174 Theorem 171.** Let `F₁ = (−q)_m`, `F₂ = 1/(−q)_n`, `c = 2`, `s₂ = +1`, `s₁ = ±1`,
`a ≥ 1`, `b ≥ −1`, `e` even. Then `f = Σ_m s₁^m q^{(am²+dm)/2}(−q)_m·Φ(e + 2bm)`, and at
`q = ζe^{−t}`, `N = 2M`: `f/E → Σ_{m<M} s₁^m ζ^{(am²+dm)/2}(−ζ; ζ)_m λ_{e+2bm}(ζ)`. Where the
limit is not `0`, `t·log|f| → π²/(15N²)` (and `max H_even = π²/15`, so `κ(ζ) = 1/60 = κ_term`).
At `q = −1` the limit is `λ_e(−1)` for every `a, b, d, s₁`, so `f/f₀ → 1, −φ, 1/φ` for
`e = 0, 2, 4`.

Scope: `e = 2l`, `l ≥ 0`; `f = n74_b_f ζ t s₁ 1 a b 2 d e (−1) 1` (integer exponent, `a ≡ d`
mod 2); added hypothesis `b² < 2a` (positive-definite `Q`, as in Theorem 167); `Φ(2k)`, `E`,
`λ_{2k}`, `Λ_{2k}` are those of Theorem 161 (`n74_a_Phi`, `n74_a_E`, `n74_a_lam`, `n74_a_Lam`),
`f₀ = Φ(0)`; the decomposition is stated for `0 < t ≤ 1`, the upper bound
`|f| ≤ (C/t⁴)e^{π²/(15N²t)}` likewise. The remark that Corollary 36 of v169 is the case
`a = b = 1`, `s₁ = +1` is not a separate statement.
[formalises: v174 Theorem 171] -/
theorem n74_b_theorem171 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (ha : 1 ≤ a) (hb : -1 ≤ b) (hb2 : b ^ 2 < a * 2)
    (had : Even (a - d)) (l : ℕ) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 =
      ∑' m : ℕ, n74_b_A171 ζ t s₁ a d m * n74_a_Phi ζ t (l + b * m)) ∧
    Tendsto (fun t ↦ n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m))) ∧
    n74_b_Hmax (2 * M) a b 2 (-1) 1 = π ^ 2 / 15 ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1‖ ≤
      C / t ^ 4 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2 * t))) ∧
    (∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m) ≠ 0 →
      Tendsto (fun t ↦ t * Real.log ‖n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1‖) (𝓝[>] 0)
        (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
    (Tendsto (fun t ↦ n74_b_f (-1) t s₁ 1 a b 2 d (2 * l) (-1) 1 / n74_a_Phi (-1) t 0)
      (𝓝[>] 0) (𝓝 (n74_a_lam 1 (-1) l / n74_a_Lam 1 (-1) 0)) ∧
      n74_a_lam 1 (-1) 0 / n74_a_Lam 1 (-1) 0 = 1 ∧
      n74_a_lam 1 (-1) 1 / n74_a_Lam 1 (-1) 0 = -(Real.goldenRatio : ℂ) ∧
      n74_a_lam 1 (-1) 2 / n74_a_Lam 1 (-1) 0 = (Real.goldenRatio : ℂ)⁻¹) := by
  have hN : 0 < 2 * M := by omega
  have hev : Even (2 * M) := ⟨M, by omega⟩
  have hHm := n74_b_Hmax171 hev ha hb
  obtain ⟨C, hC, hdec⟩ := n74_b_decomp171 hζ hM hs₁ ha hb hb2 had l
  have hlim := n74_b_T171_lim hζ hM hs₁ ha hb hb2 had l
  obtain ⟨CU, hCU, hup⟩ := n74_b_theorem167 hN hζ hs₁ (Or.inl rfl) d (2 * l) (by omega)
    two_pos hb2 (Or.inr rfl) (Or.inl rfl)
  have hupb : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1‖ ≤
      CU / t ^ 4 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2 * t)) := by
    intro t ht ht1
    have := (hup t ht ht1).2
    rw [hHm] at this
    convert this using 3
    rw [div_div, mul_assoc]
  refine ⟨fun t ht ht1 ↦ (hdec t ht ht1).2.1, hlim, hHm, ⟨CU, hCU, hupb⟩, fun hL ↦ ?_, ?_⟩
  · -- `t·log|f|`
    set L := ∑ m ∈ range M, n74_b_A171z ζ s₁ a d m * n74_a_lam M ζ (l + b * m)
    have hLp : 0 < ‖L‖ := norm_pos_iff.2 hL
    obtain ⟨⟨c, CE, t₀, hc, ht₀, hE⟩, -⟩ := n74_a_T161 hζ hM
    have hev2 := (tendsto_order.1 hlim.norm).1 (‖L‖ / 2) (by linarith)
    have hK : 0 < ((2 * M : ℕ) : ℝ) ^ 2 := by positivity
    have e1 : ∀ t : ℝ, π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2 * t) =
        π ^ 2 / 15 / (((2 * M : ℕ) : ℝ) ^ 2 * t) := fun t ↦ by rw [div_div, mul_assoc]
    have e2 : π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) = π ^ 2 / 15 / ((2 * M : ℕ) : ℝ) ^ 2 := by
      rw [div_div]
    rw [e2]
    refine n74_b_tlog (c₁ := ‖L‖ / 2 * c) (C₂ := CU) (by positivity) hCU hK ?_ ?_
    · filter_upwards [hev2, self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min one_pos ht₀)]
        with t h ht ht'
      have ht0 : (0 : ℝ) < t := ht
      have ht1 : t ≤ 1 := ht'.2.le.trans (min_le_left _ _)
      have htt : t ≤ t₀ := ht'.2.le.trans (min_le_right _ _)
      have hlo := (hE t ht0 htt).1
      have hEp : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le (by positivity) hlo
      rw [norm_div, lt_div_iff₀ hEp] at h
      have h3 : Real.exp (n74_a_H M / t) = Real.exp (π ^ 2 / 15 / (((2 * M : ℕ) : ℝ) ^ 2 * t)) := by
        congr 1; simp only [n74_a_H]; field_simp
      rw [h3] at hlo
      have h4 : ‖L‖ / 2 * c * t ^ 2 * Real.exp (π ^ 2 / 15 / (((2 * M : ℕ) : ℝ) ^ 2 * t)) ≤
          ‖L‖ / 2 * (c * t * Real.exp (π ^ 2 / 15 / (((2 * M : ℕ) : ℝ) ^ 2 * t))) := by
        have : t ^ 2 ≤ t := by nlinarith
        have : 0 ≤ ‖L‖ / 2 * c * Real.exp (π ^ 2 / 15 / (((2 * M : ℕ) : ℝ) ^ 2 * t)) := by
          positivity
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ ‖L‖ / 2 by positivity)
      linarith
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
      rw [← e1]; exact hupb t ht ht'.2.le
  · -- `q = −1`
    obtain ⟨-, ⟨-, -, v0, v1, v2, -, -, -⟩, -⟩ := n74_a_C34
    refine ⟨?_, v0, v1, v2⟩
    have h1 := n74_b_T171_lim n74_a_neg_one_prim one_pos hs₁ ha hb hb2 had l
    obtain ⟨-, hLam, -, -⟩ := n74_a_T161 n74_a_neg_one_prim one_pos
    have h0 := hLam 0
    have hL0 := n74_a_Lam_neg_one_ne
    simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, add_zero] at h1
    have hA0 : n74_b_A171z (-1) s₁ a d 0 = 1 := by simp [n74_b_A171z, n74_b_Em, qPochhammer]
    rw [hA0, one_mul] at h1
    have h2 := h1.div h0 hL0
    refine h2.congr' ?_
    obtain ⟨⟨c, CE, t₀, hc, ht₀, hE⟩, -⟩ := n74_a_T161 n74_a_neg_one_prim one_pos
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₀] with t ht ht'
    have ht0 : (0 : ℝ) < t := ht
    have hEne : n74_a_E 1 (-1) t ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hE t ht0 ht'.2.le).1)
    simp only [Pi.div_apply, Nat.cast_zero]
    rw [div_div_div_cancel_right₀ hEne]

end MockTheta.N74
