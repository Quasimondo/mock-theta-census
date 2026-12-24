module

public import MockTheta.Z6P240aCheck
public import MockTheta.N71Defs
import Mathlib.Tactic

/-!
# A ball for `V = Cl₂(π/3)` (for the certified bounds on `f_i` of v212 and v218)

`V = (√3/2)·Σ_m g(m)` with `g(m) = 1/(6m+1)² + 1/(6m+2)² − 1/(6m+4)² − 1/(6m+5)²`
(`V210.Vcl_tendsto`), `g ≥ 0` and `g(m) ≤ 1/(36m²) − 1/(36(m+1)²)` (`V210.gB_le_tele`). The first
`1000` blocks are summed in integers (floor and ceiling at the scale `S = 2⁶⁴`), which gives
`V` to about `2·10⁻⁸`, and a ball `n71_b_VB ∋ V`.
-/

@[expose] public section

open Complex Finset

noncomputable section

namespace MockTheta.N71

open MockTheta.Ball MockTheta.Ball.B V210

/-- A lower bound of `S·g(m)`. -/
def n71_b_gLo (m : ℕ) : ℤ :=
  S / (6 * (m : ℤ) + 1) ^ 2 + S / (6 * (m : ℤ) + 2) ^ 2 - (S / (6 * (m : ℤ) + 4) ^ 2 + 1) -
    (S / (6 * (m : ℤ) + 5) ^ 2 + 1)

/-- An upper bound of `S·g(m)`. -/
def n71_b_gHi (m : ℕ) : ℤ :=
  S / (6 * (m : ℤ) + 1) ^ 2 + 1 + (S / (6 * (m : ℤ) + 2) ^ 2 + 1) - S / (6 * (m : ℤ) + 4) ^ 2 -
    S / (6 * (m : ℤ) + 5) ^ 2

lemma n71_b_floor_le (n : ℤ) (hn : 0 < n) :
    ((S / n : ℤ) : ℝ) ≤ (S : ℝ) / n ∧ (S : ℝ) / n ≤ ((S / n : ℤ) : ℝ) + 1 := by
  obtain ⟨h1, h2⟩ := fdiv_bounds S n hn
  exact ⟨h1, by linarith⟩

lemma n71_b_g_bounds (m : ℕ) :
    (n71_b_gLo m : ℝ) / S ≤ gB m ∧ gB m ≤ (n71_b_gHi m : ℝ) / S := by
  have hS := S_pos
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ k : ℕ, 0 < k → (((S / (6 * (m : ℤ) + k) ^ 2 : ℤ)) : ℝ) / S ≤
      1 / (6 * (m : ℝ) + k) ^ 2 ∧ 1 / (6 * (m : ℝ) + k) ^ 2 ≤
      ((((S / (6 * (m : ℤ) + k) ^ 2 : ℤ)) : ℝ) + 1) / S := by
    intro k hk
    have hk' : (0 : ℤ) < (6 * (m : ℤ) + k) ^ 2 := by positivity
    obtain ⟨h1, h2⟩ := n71_b_floor_le _ hk'
    push_cast at h1 h2 ⊢
    have hp : (0 : ℝ) < (6 * (m : ℝ) + k) ^ 2 := by positivity
    constructor
    · rw [div_le_iff₀ hS, div_mul_eq_mul_div, one_mul]; exact h1
    · rw [le_div_iff₀ hS, div_mul_eq_mul_div, one_mul]; exact h2
  obtain ⟨a1, a2⟩ := key 1 (by norm_num)
  obtain ⟨b1, b2⟩ := key 2 (by norm_num)
  obtain ⟨c1, c2⟩ := key 4 (by norm_num)
  obtain ⟨d1, d2⟩ := key 5 (by norm_num)
  push_cast at a1 a2 b1 b2 c1 c2 d1 d2
  simp only [n71_b_gLo, n71_b_gHi, gB]
  push_cast
  constructor
  · rw [show (((S / (6 * (m : ℤ) + 1) ^ 2 : ℤ) : ℝ) + ((S / (6 * (m : ℤ) + 2) ^ 2 : ℤ) : ℝ) -
        (((S / (6 * (m : ℤ) + 4) ^ 2 : ℤ) : ℝ) + 1) - (((S / (6 * (m : ℤ) + 5) ^ 2 : ℤ) : ℝ) + 1))
        / S = ((S / (6 * (m : ℤ) + 1) ^ 2 : ℤ) : ℝ) / S + ((S / (6 * (m : ℤ) + 2) ^ 2 : ℤ) : ℝ) / S
        - (((S / (6 * (m : ℤ) + 4) ^ 2 : ℤ) : ℝ) + 1) / S -
        (((S / (6 * (m : ℤ) + 5) ^ 2 : ℤ) : ℝ) + 1) / S by ring]
    linarith
  · rw [show (((S / (6 * (m : ℤ) + 1) ^ 2 : ℤ) : ℝ) + 1 + (((S / (6 * (m : ℤ) + 2) ^ 2 : ℤ) : ℝ)
        + 1) - ((S / (6 * (m : ℤ) + 4) ^ 2 : ℤ) : ℝ) - ((S / (6 * (m : ℤ) + 5) ^ 2 : ℤ) : ℝ)) / S
        = (((S / (6 * (m : ℤ) + 1) ^ 2 : ℤ) : ℝ) + 1) / S +
        (((S / (6 * (m : ℤ) + 2) ^ 2 : ℤ) : ℝ) + 1) / S -
        ((S / (6 * (m : ℤ) + 4) ^ 2 : ℤ) : ℝ) / S - ((S / (6 * (m : ℤ) + 5) ^ 2 : ℤ) : ℝ) / S
        by ring]
    linarith

lemma n71_b_sum_bounds (M : ℕ) :
    ((∑ m ∈ range M, n71_b_gLo m : ℤ) : ℝ) / S ≤ ∑ m ∈ range M, gB m ∧
      ∑ m ∈ range M, gB m ≤ ((∑ m ∈ range M, n71_b_gHi m : ℤ) : ℝ) / S := by
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun m _ ↦ (n71_b_g_bounds m).1,
    Finset.sum_le_sum fun m _ ↦ (n71_b_g_bounds m).2⟩

/-- `√3/2·Σ_{m<M} g(m) ≤ V ≤ √3/2·(Σ_{m<M} g(m) + 1/(36M²))` for `M ≥ 1`. -/
lemma n71_b_Vcl_partial {M : ℕ} (hM : 1 ≤ M) :
    √3 / 2 * ∑ m ∈ range M, gB m ≤ Vcl ∧
      Vcl ≤ √3 / 2 * (∑ m ∈ range M, gB m + 1 / (36 * (M : ℝ) ^ 2)) := by
  have hs3 : (0 : ℝ) ≤ √3 / 2 := by positivity
  constructor
  · refine ge_of_tendsto Vcl_tendsto (Filter.eventually_atTop.2 ⟨M, fun K hK ↦ ?_⟩)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 hK) fun m _ _ ↦ gB_nonneg m) hs3
  · have hq : ∀ k : ℕ, ∑ m ∈ range (M + k), gB m ≤
        ∑ m ∈ range M, gB m + 1 / (36 * (M : ℝ) ^ 2) - 1 / (36 * ((M : ℝ) + k) ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, Finset.sum_range_succ]
        have hg := gB_le_tele (m := M + k) (by omega)
        push_cast at hg ⊢
        rw [show (M : ℝ) + (k + 1) = M + k + 1 by ring]
        linarith
    refine le_of_tendsto Vcl_tendsto (Filter.eventually_atTop.2 ⟨M, fun K hK ↦ ?_⟩)
    obtain ⟨k, rfl⟩ : ∃ k, K = M + k := ⟨K - M, by omega⟩
    rw [← Finset.mul_sum]
    have h := hq k
    have : 0 ≤ 1 / (36 * ((M : ℝ) + k) ^ 2) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hs3

lemma n71_b_lo_val : (∑ m ∈ range 1000, n71_b_gLo m : ℤ) = 21618727969900373422 := by
  decide +kernel

lemma n71_b_hi_val : (∑ m ∈ range 1000, n71_b_gHi m : ℤ) = 21618727969900377422 := by
  decide +kernel

lemma n71_b_sqrt3 : (15975348984942515101 : ℝ) / S ≤ √3 / 2 ∧
    √3 / 2 ≤ (15975348984942515102 : ℝ) / S := by
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  rw [hS]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : (15975348984942515101 * 2 / 18446744073709551616 : ℝ) ≤ √3 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at this
    linarith
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : √3 ≤ (15975348984942515102 * 2 / 18446744073709551616 : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [le_div_iff₀ (by norm_num)] at this
    linarith

/-- `V·S ∈ [18722367619438908475, 18722368063198605968]`. -/
lemma n71_b_Vcl_bounds : (18722367619438908475 : ℝ) / S ≤ Vcl ∧
    Vcl ≤ (18722368063198605968 : ℝ) / S := by
  obtain ⟨h1, h2⟩ := n71_b_Vcl_partial (M := 1000) (by norm_num)
  obtain ⟨l1, l2⟩ := n71_b_sum_bounds 1000
  rw [n71_b_lo_val] at l1
  rw [n71_b_hi_val] at l2
  obtain ⟨s1, s2⟩ := n71_b_sqrt3
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  rw [hS] at l1 l2 s1 s2 ⊢
  have hP0 : (0 : ℝ) ≤ ∑ m ∈ range 1000, gB m := Finset.sum_nonneg fun m _ ↦ gB_nonneg m
  constructor
  · refine le_trans ?_ h1
    calc (18722367619438908475 : ℝ) / 18446744073709551616 ≤
          15975348984942515101 / 18446744073709551616 *
            ((21618727969900373422 : ℤ) / 18446744073709551616) := by norm_num
      _ ≤ _ := mul_le_mul s1 (by exact_mod_cast l1) (by norm_num) (by positivity)
  · refine h2.trans ?_
    push_cast
    calc √3 / 2 * (∑ m ∈ range 1000, gB m + 1 / (36 * 1000 ^ 2)) ≤
          15975348984942515102 / 18446744073709551616 *
            ((21618727969900377422 : ℤ) / 18446744073709551616 + 1 / (36 * 1000 ^ 2)) := by
          refine mul_le_mul s2 (by push_cast at l2 ⊢; linarith) (by positivity) (by positivity)
      _ ≤ _ := by norm_num

/-- A ball containing `V`. -/
def n71_b_VB : B := ⟨18722367841318757221, 0, 221879848750⟩

lemma n71_b_mem_VB : Mem ((Vcl : ℝ) : ℂ) n71_b_VB := by
  obtain ⟨h1, h2⟩ := n71_b_Vcl_bounds
  have hS := S_pos
  unfold Mem
  have e : ((Vcl : ℝ) : ℂ) - n71_b_VB.c = ((Vcl - 18722367841318757221 / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [n71_b_VB, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [n71_b_VB]
  constructor
  · have : (18722367619438908475 : ℝ) / S = 18722367841318757221 / S - 221879848746 / S := by
      ring
    have : (221879848746 : ℝ) / S ≤ 221879848750 / S := by gcongr; norm_num
    push_cast; linarith
  · have : (18722368063198605968 : ℝ) / S = 18722367841318757221 / S + 221879848747 / S := by
      ring
    have : (221879848747 : ℝ) / S ≤ 221879848750 / S := by gcongr; norm_num
    push_cast; linarith

end MockTheta.N71
