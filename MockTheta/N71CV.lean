module

public import MockTheta.N71Defs
import Mathlib.Tactic

/-!
# `V = Cl₂(π/3)` to `2·10⁻¹¹` (for Lemma P269 of v218)

`V = (√3/2)·Σ_{m≥0} g(m)` with `g(m) = (6m+1)⁻² + (6m+2)⁻² − (6m+4)⁻² − (6m+5)⁻²` (`V210.gB`,
`V210.Vcl_tendsto`). The tail `Σ_{m≥M} g(m)` lies between `L(M)` and `H(M)`, where
`H(m) = Σ_r ε_r/(6(6m + r − 3))` (the integral of `g` from `m − ½`) and
`L(m) = Σ_r ε_r(1/(6y_r) + 1/(2y_r²))`, `y_r = 6m + r` (the integral from `m` plus `g(m)/2`):
`g(m) ≤ H(m) − H(m + 1)` for `m ≥ 1` and `L(m) − L(m + 1) ≤ g(m)` (rational functions with
positive coefficients after clearing denominators). With `M = 200` and the exact rational partial
sum (evaluated by the kernel):

  `1.01494160640 ≤ V ≤ 1.01494160642`  (`n71_c_V_bounds`; `V = 1.0149416064096536…`).
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace MockTheta.N71

open V210

/-- `g(m)` with rational values. -/
def n71_c_gQ (m : ℕ) : ℚ :=
  1 / (6 * (m : ℚ) + 1) ^ 2 + 1 / (6 * (m : ℚ) + 2) ^ 2 - 1 / (6 * (m : ℚ) + 4) ^ 2 -
    1 / (6 * (m : ℚ) + 5) ^ 2

lemma n71_c_gB_eq (m : ℕ) : gB m = (n71_c_gQ m : ℝ) := by
  simp only [gB, n71_c_gQ]; push_cast; ring

/-- The upper tail function `H(m)`. -/
def n71_c_HQ (m : ℚ) : ℚ :=
  1 / (6 * (6 * m - 2)) + 1 / (6 * (6 * m - 1)) - 1 / (6 * (6 * m + 1)) - 1 / (6 * (6 * m + 2))

/-- The lower tail function `L(m)`. -/
def n71_c_LQ (m : ℚ) : ℚ :=
  (1 / (6 * (6 * m + 1)) + 1 / (2 * (6 * m + 1) ^ 2)) +
    (1 / (6 * (6 * m + 2)) + 1 / (2 * (6 * m + 2) ^ 2)) -
    (1 / (6 * (6 * m + 4)) + 1 / (2 * (6 * m + 4) ^ 2)) -
    (1 / (6 * (6 * m + 5)) + 1 / (2 * (6 * m + 5) ^ 2))

lemma n71_c_gB_le_H {m : ℕ} (hm : 1 ≤ m) :
    gB m ≤ (n71_c_HQ m : ℝ) - (n71_c_HQ ((m + 1 : ℕ) : ℚ) : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [gB, ← sub_nonneg]
  simp only [n71_c_HQ]
  push_cast
  rw [show 6 * ((j : ℝ) + 1) - 2 = 6 * j + 4 by ring,
    show 6 * ((j : ℝ) + 1) - 1 = 6 * j + 5 by ring,
    show 6 * ((j : ℝ) + 1 + 1) - 2 = 6 * j + 10 by ring,
    show 6 * ((j : ℝ) + 1 + 1) - 1 = 6 * j + 11 by ring]
  have key : 0 ≤ (11337408 * (j : ℝ) ^ 7 + 119042784 * j ^ 6 + 528606648 * j ^ 5 +
      1286087220 * j ^ 4 + 1850145138 * j ^ 3 + 1572100893 * j ^ 2 + 729520749 * j +
      142322670) / (12 * (3 * (j : ℝ) + 2) * (3 * (j : ℝ) + 4) ^ 2 * (3 * (j : ℝ) + 5) ^ 2 *
      (3 * (j : ℝ) + 7) * (6 * (j : ℝ) + 5) * (6 * (j : ℝ) + 7) ^ 2 * (6 * (j : ℝ) + 11) ^ 2 *
      (6 * (j : ℝ) + 13)) := by positivity
  convert key using 1
  field_simp
  ring

lemma n71_c_L_le_gB (m : ℕ) :
    (n71_c_LQ m : ℝ) - (n71_c_LQ ((m + 1 : ℕ) : ℚ) : ℝ) ≤ gB m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [gB, ← sub_nonneg]
  simp only [n71_c_LQ]
  push_cast
  have key : 0 ≤ (14693280768 * (m : ℝ) ^ 11 + 161626088448 * (m : ℝ) ^ 10 +
      787723107840 * (m : ℝ) ^ 9 + 2240725317120 * (m : ℝ) ^ 8 + 4123936810368 * (m : ℝ) ^ 7 +
      5142806992512 * (m : ℝ) ^ 6 + 4421315762496 * (m : ℝ) ^ 5 + 2611905756480 * (m : ℝ) ^ 4 +
      1035563561892 * (m : ℝ) ^ 3 + 261661366764 * (m : ℝ) ^ 2 + 37886183460 * (m : ℝ) +
      2393185500) / (24 * (3 * (m : ℝ) + 1) ^ 2 * (3 * (m : ℝ) + 2) ^ 2 *
      (3 * (m : ℝ) + 4) ^ 2 * (3 * (m : ℝ) + 5) ^ 2 * (6 * (m : ℝ) + 1) ^ 2 *
      (6 * (m : ℝ) + 5) ^ 2 * (6 * (m : ℝ) + 7) ^ 2 * (6 * (m : ℝ) + 11) ^ 2) := by
    positivity
  convert key using 1
  field_simp
  ring

lemma n71_c_H_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ (n71_c_HQ n : ℝ) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [n71_c_HQ]; push_cast
  have a : 1 / (6 * (6 * (n : ℝ) + 1)) ≤ 1 / (6 * (6 * (n : ℝ) - 2)) :=
    one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have b : 1 / (6 * (6 * (n : ℝ) + 2)) ≤ 1 / (6 * (6 * (n : ℝ) - 1)) :=
    one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  linarith

lemma n71_c_L_le {n : ℕ} (hn : 1 ≤ n) : (n71_c_LQ n : ℝ) ≤ 1 / n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [n71_c_LQ]; push_cast
  have a1 : 1 / (6 * (6 * (n : ℝ) + 1)) ≤ 1 / (36 * n) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have a2 : 1 / (6 * (6 * (n : ℝ) + 2)) ≤ 1 / (36 * n) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have a3 : 1 / (2 * (6 * (n : ℝ) + 1) ^ 2) ≤ 1 / (36 * n) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have a4 : 1 / (2 * (6 * (n : ℝ) + 2) ^ 2) ≤ 1 / (36 * n) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have b : 0 ≤ 1 / (6 * (6 * (n : ℝ) + 4)) + 1 / (2 * (6 * (n : ℝ) + 4) ^ 2) +
      (1 / (6 * (6 * (n : ℝ) + 5)) + 1 / (2 * (6 * (n : ℝ) + 5) ^ 2)) := by positivity
  have c : 4 * (1 / (36 * (n : ℝ))) ≤ 1 / n := by
    rw [show 4 * (1 / (36 * (n : ℝ))) = 1 / n / 9 by field_simp; ring]
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  linarith

/-- The two telescoped tails. -/
lemma n71_c_tail (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    (n71_c_LQ M : ℝ) - n71_c_LQ ((M + k : ℕ) : ℚ) ≤ ∑ m ∈ range k, gB (M + m) ∧
      ∑ m ∈ range k, gB (M + m) ≤ (n71_c_HQ M : ℝ) - n71_c_HQ ((M + k : ℕ) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h1 := n71_c_gB_le_H (m := M + k) (by omega)
    have h2 := n71_c_L_le_gB (M + k)
    rw [show M + k + 1 = M + (k + 1) by ring] at h1 h2
    constructor <;> linarith [ih.1, ih.2]

/-- `√3` to `10⁻¹⁹`. -/
lemma n71_c_sqrt3 : (17320508075688772935 / 10 ^ 19 : ℝ) ≤ √3 ∧
    √3 ≤ 17320508075688772936 / 10 ^ 19 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- The partial sum `Σ_{m<200} g(m)` and the two tails, checked in exact rational arithmetic. -/
lemma n71_c_sum_check :
    (101494160640 / 10 ^ 11 : ℚ) ≤
        17320508075688772935 / 10 ^ 19 / 2 * ((∑ m ∈ range 200, n71_c_gQ m) + n71_c_LQ 200) ∧
      17320508075688772936 / 10 ^ 19 / 2 * ((∑ m ∈ range 200, n71_c_gQ m) + n71_c_HQ 200) ≤
        (101494160642 / 10 ^ 11 : ℚ) := by
  decide +kernel

/-- **`1.01494160640 ≤ V ≤ 1.01494160642`**. -/
theorem n71_c_V_bounds : (1.01494160640 : ℝ) ≤ Vcl ∧ Vcl ≤ 1.01494160642 := by
  obtain ⟨hlo, hhi⟩ := n71_c_sum_check
  obtain ⟨s1, s2⟩ := n71_c_sqrt3
  have hS : ∑ m ∈ range 200, gB m = ∑ m ∈ range 200, (n71_c_gQ m : ℝ) :=
    sum_congr rfl fun m _ ↦ n71_c_gB_eq m
  have hlo' : (101494160640 / 10 ^ 11 : ℝ) ≤ 17320508075688772935 / 10 ^ 19 / 2 *
      (∑ m ∈ range 200, gB m + n71_c_LQ 200) := by
    have h := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast at h
    rw [hS]; linarith
  have hhi' : 17320508075688772936 / 10 ^ 19 / 2 * (∑ m ∈ range 200, gB m + n71_c_HQ 200) ≤
      (101494160642 / 10 ^ 11 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hhi
    push_cast at h
    rw [hS]; linarith
  have hpos : ∀ n, 0 ≤ ∑ m ∈ range n, gB m := fun n ↦ sum_nonneg fun m _ ↦ gB_nonneg m
  have hsplit : ∀ k, ∑ m ∈ range (200 + k), √3 / 2 * gB m =
      √3 / 2 * (∑ m ∈ range 200, gB m + ∑ m ∈ range k, gB (200 + m)) := by
    intro k; rw [← mul_sum, sum_range_add]
  have hmono : Monotone fun M : ℕ ↦ ∑ m ∈ range M, √3 / 2 * gB m := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [sum_range_succ]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ √3 / 2) (gB_nonneg n)
    linarith
  constructor
  · -- `V ≥ (√3/2)(S + L(200)) − (√3/2)/(200 + k)` for all `k ≥ 1`
    have hk : ∀ k : ℕ, (√3 / 2) * (∑ m ∈ range 200, gB m + n71_c_LQ 200) -
        √3 / 2 * (1 / ((200 + (k + 1) : ℕ) : ℝ)) ≤ Vcl := by
      intro k
      refine le_trans ?_ (hmono.ge_of_tendsto Vcl_tendsto (200 + (k + 1)))
      rw [hsplit]
      have ht := (n71_c_tail 200 (by norm_num) (k + 1)).1
      simp only [Nat.cast_ofNat] at ht
      have hL := n71_c_L_le (n := 200 + (k + 1)) (by omega)
      have : (√3 / 2) * (∑ m ∈ range 200, gB m + n71_c_LQ 200) -
          √3 / 2 * (1 / ((200 + (k + 1) : ℕ) : ℝ)) ≤
          √3 / 2 * (∑ m ∈ range 200, gB m + ((n71_c_LQ 200 : ℝ) -
            n71_c_LQ ((200 + (k + 1) : ℕ) : ℚ))) := by
        rw [mul_add, mul_add, mul_sub]
        have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ √3 / 2)
        linarith
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ (√3 / 2) * (∑ m ∈ range 200, gB m + n71_c_LQ 200) -
        √3 / 2 * (1 / ((200 + (k + 1) : ℕ) : ℝ))) atTop
        (𝓝 ((√3 / 2) * (∑ m ∈ range 200, gB m + n71_c_LQ 200) - √3 / 2 * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat (200 : ℕ))
      refine h.congr fun k ↦ ?_
      simp only [Function.comp_apply]; push_cast; ring_nf
    have hV := le_of_tendsto' hlim hk
    rw [mul_zero, sub_zero] at hV
    have hL0 : (0 : ℝ) ≤ ∑ m ∈ range 200, gB m + n71_c_LQ 200 := by
      by_contra h; have h' := not_le.1 h; nlinarith
    have : 17320508075688772935 / 10 ^ 19 / 2 * (∑ m ∈ range 200, gB m + n71_c_LQ 200) ≤
        √3 / 2 * (∑ m ∈ range 200, gB m + n71_c_LQ 200) :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    norm_num at hlo' this ⊢
    linarith
  · refine le_of_tendsto' Vcl_tendsto fun M ↦ ?_
    refine le_trans (hmono (le_max_left M 200)) ?_
    obtain ⟨k, hk⟩ : ∃ k, max M 200 = 200 + k := ⟨max M 200 - 200, by omega⟩
    rw [hk]
    change ∑ m ∈ range (200 + k), √3 / 2 * gB m ≤ _
    rw [hsplit]
    have ht := (n71_c_tail 200 (by norm_num) k).2
    simp only [Nat.cast_ofNat] at ht
    have hH := n71_c_H_nonneg (n := 200 + k) (by omega)
    have h1 : √3 / 2 * (∑ m ∈ range 200, gB m + ∑ m ∈ range k, gB (200 + m)) ≤
        √3 / 2 * (∑ m ∈ range 200, gB m + n71_c_HQ 200) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h0 : 0 ≤ ∑ m ∈ range 200, gB m + (n71_c_HQ 200 : ℝ) := by
      have := n71_c_H_nonneg (n := 200) (by norm_num)
      simp only [Nat.cast_ofNat] at this; linarith [hpos 200]
    have h2 : √3 / 2 * (∑ m ∈ range 200, gB m + n71_c_HQ 200) ≤
        17320508075688772936 / 10 ^ 19 / 2 * (∑ m ∈ range 200, gB m + n71_c_HQ 200) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    norm_num at hhi' h2 ⊢
    linarith

end MockTheta.N71
