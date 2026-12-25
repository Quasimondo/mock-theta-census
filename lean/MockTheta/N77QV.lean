module

public import MockTheta.N71CV
import Mathlib.Tactic

/-!
# `V = Cl₂(π/3)` to `3·10⁻¹⁹`

`V = (√3/2)·Σ_{m≥0} g(m)`, `g(m) = (6m+1)⁻² + (6m+2)⁻² − (6m+4)⁻² − (6m+5)⁻²` (`V210.gB`,
`V210.Vcl_tendsto`). For `f(y) = y⁻²` sampled with step `6`, the Euler–Maclaurin truncations
`A(y) = 1/(6y) + 1/(2y²) + 1/y³ − 36/(5y⁵)` and `B(y) = A(y) + 1296/(7y⁷)` satisfy
`A(y) − A(y + 6) ≤ y⁻² ≤ B(y) − B(y + 6)` for `y ≥ 1` (polynomials with positive coefficients
after clearing denominators). So the tail `Σ_{m≥200} g(m)` lies between
`A(1201) + A(1202) − B(1204) − B(1205)` and `B(1201) + B(1202) − A(1204) − A(1205)`, and with the
exact rational partial sum up to `200` (evaluated by the kernel):

  `1.0149416064096536249 ≤ V ≤ 1.0149416064096536252`  (`n77_qq_V_bounds`).
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open V210 MockTheta.N71

/-- The lower Euler–Maclaurin tail `A(y)`. -/
def n77_qq_A (y : ℝ) : ℝ := 1 / (6 * y) + 1 / (2 * y ^ 2) + 1 / y ^ 3 - 36 / (5 * y ^ 5)

/-- The upper Euler–Maclaurin tail `B(y)`. -/
def n77_qq_B (y : ℝ) : ℝ := n77_qq_A y + 1296 / (7 * y ^ 7)

/-- The rational versions. -/
def n77_qq_AQ (y : ℚ) : ℚ := 1 / (6 * y) + 1 / (2 * y ^ 2) + 1 / y ^ 3 - 36 / (5 * y ^ 5)

/-- The rational version of `B`. -/
def n77_qq_BQ (y : ℚ) : ℚ := n77_qq_AQ y + 1296 / (7 * y ^ 7)

lemma n77_qq_AQ_cast (y : ℚ) : ((n77_qq_AQ y : ℚ) : ℝ) = n77_qq_A y := by
  simp only [n77_qq_AQ, n77_qq_A]; push_cast; ring

lemma n77_qq_BQ_cast (y : ℚ) : ((n77_qq_BQ y : ℚ) : ℝ) = n77_qq_B y := by
  rw [n77_qq_BQ, n77_qq_B, Rat.cast_add, n77_qq_AQ_cast]; push_cast; ring

lemma n77_qq_A_step {y : ℝ} (hy : 1 ≤ y) : n77_qq_A y - n77_qq_A (y + 6) ≤ 1 / y ^ 2 := by
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ y = j + 1 := ⟨y - 1, by linarith, by ring⟩
  rw [← sub_nonneg]
  have key : 0 ≤ (233280 * j ^ 2 + 1866240 * j + 3312576) /
      (30 * (j + 1) ^ 5 * (j + 7) ^ 5) := by positivity
  convert key using 1
  simp only [n77_qq_A]
  field_simp
  ring

lemma n77_qq_B_step {y : ℝ} (hy : 1 ≤ y) : 1 / y ^ 2 ≤ n77_qq_B y - n77_qq_B (y + 6) := by
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ y = j + 1 := ⟨y - 1, by linarith, by ring⟩
  rw [← sub_nonneg]
  have key : 0 ≤ (105815808 * j ^ 4 + 1693052928 * j ^ 3 + 10369949184 * j ^ 2 +
      28781899776 * j + 30883099392) / (210 * (j + 1) ^ 7 * (j + 7) ^ 7) := by positivity
  convert key using 1
  simp only [n77_qq_B, n77_qq_A]
  field_simp
  ring

lemma n77_qq_A_bounds {z : ℝ} (hz : 6 ≤ z) : 0 ≤ n77_qq_A z ∧ n77_qq_A z ≤ 1 / z := by
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ z = j + 6 := ⟨z - 6, by linarith, by ring⟩
  constructor
  · have key : 0 ≤ (5 * (j + 6) ^ 4 + 15 * (j + 6) ^ 3 + 30 * (j + 6) ^ 2 - 216) /
        (30 * (j + 6) ^ 5) := by
      apply div_nonneg _ (by positivity)
      nlinarith [pow_nonneg hj 2, pow_nonneg hj 3, pow_nonneg hj 4]
    convert key using 1
    simp only [n77_qq_A]; field_simp; ring
  · rw [← sub_nonneg]
    have key : 0 ≤ (25 * (j + 6) ^ 4 - 15 * (j + 6) ^ 3 - 30 * (j + 6) ^ 2 + 216) /
        (30 * (j + 6) ^ 5) := by
      apply div_nonneg _ (by positivity)
      nlinarith [pow_nonneg hj 2, pow_nonneg hj 3, pow_nonneg hj 4]
    convert key using 1
    simp only [n77_qq_A]; field_simp; ring

lemma n77_qq_B_bounds {z : ℝ} (hz : 6 ≤ z) : 0 ≤ n77_qq_B z ∧ n77_qq_B z ≤ 1 / z := by
  obtain ⟨hA0, hA1⟩ := n77_qq_A_bounds hz
  have hz0 : 0 < z := by linarith
  have h7 : 1296 / (7 * z ^ 7) ≤ 1 / (2 * z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 6 ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz 6
    nlinarith [pow_pos hz0 6]
  have hA2 : n77_qq_A z ≤ 1 / (2 * z) := by
    obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ z = j + 6 := ⟨z - 6, by linarith, by ring⟩
    rw [← sub_nonneg]
    have key : 0 ≤ (10 * (j + 6) ^ 4 - 15 * (j + 6) ^ 3 - 30 * (j + 6) ^ 2 + 216) /
        (30 * (j + 6) ^ 5) := by
      apply div_nonneg _ (by positivity)
      nlinarith [pow_nonneg hj 2, pow_nonneg hj 3, pow_nonneg hj 4]
    convert key using 1
    simp only [n77_qq_A]; field_simp; ring
  refine ⟨by unfold n77_qq_B; positivity, ?_⟩
  unfold n77_qq_B
  have : 1 / (2 * z) + 1 / (2 * z) = 1 / z := by field_simp; ring
  linarith

/-- The telescoped tails of `y⁻²` along `y, y + 6, …`. -/
lemma n77_qq_tail (y : ℝ) (hy : 1 ≤ y) (K : ℕ) :
    n77_qq_A y - n77_qq_A (y + 6 * K) ≤ ∑ k ∈ range K, 1 / (y + 6 * k) ^ 2 ∧
      ∑ k ∈ range K, 1 / (y + 6 * k) ^ 2 ≤ n77_qq_B y - n77_qq_B (y + 6 * K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hK : 1 ≤ y + 6 * K := by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
    have h1 := n77_qq_A_step hK
    have h2 := n77_qq_B_step hK
    push_cast
    rw [show y + 6 * ((K : ℝ) + 1) = y + 6 * K + 6 by ring]
    constructor <;> linarith [ih.1, ih.2]

lemma n77_qq_gB_split (M k : ℕ) : gB (M + k) =
    1 / ((6 * M + 1 : ℝ) + 6 * k) ^ 2 + 1 / ((6 * M + 2 : ℝ) + 6 * k) ^ 2 -
      1 / ((6 * M + 4 : ℝ) + 6 * k) ^ 2 - 1 / ((6 * M + 5 : ℝ) + 6 * k) ^ 2 := by
  simp only [gB]; push_cast; ring_nf

/-- The partial sums and the two tails, checked in exact rational arithmetic. -/
lemma n77_qq_sum_check :
    (10149416064096536249 / 10 ^ 19 : ℚ) ≤
        17320508075688772935 / 10 ^ 19 / 2 * ((∑ m ∈ range 200, n71_c_gQ m) +
          (n77_qq_AQ 1201 + n77_qq_AQ 1202 - n77_qq_BQ 1204 - n77_qq_BQ 1205)) ∧
      17320508075688772936 / 10 ^ 19 / 2 * ((∑ m ∈ range 200, n71_c_gQ m) +
          (n77_qq_BQ 1201 + n77_qq_BQ 1202 - n77_qq_AQ 1204 - n77_qq_AQ 1205)) ≤
        (10149416064096536252 / 10 ^ 19 : ℚ) := by
  decide +kernel

/-- **`1.0149416064096536249 ≤ V ≤ 1.0149416064096536252`** (`V = Cl₂(π/3)`). -/
theorem n77_qq_V_bounds : (1.0149416064096536249 : ℝ) ≤ Vcl ∧
    Vcl ≤ 1.0149416064096536252 := by
  obtain ⟨hlo, hhi⟩ := n77_qq_sum_check
  obtain ⟨s1, s2⟩ := n71_c_sqrt3
  set S := ∑ m ∈ range 200, gB m
  have hS : S = ∑ m ∈ range 200, (n71_c_gQ m : ℝ) := sum_congr rfl fun m _ ↦ n71_c_gB_eq m
  set LA := n77_qq_A 1201 + n77_qq_A 1202 - n77_qq_B 1204 - n77_qq_B 1205
  set UB := n77_qq_B 1201 + n77_qq_B 1202 - n77_qq_A 1204 - n77_qq_A 1205
  have hlo' : (10149416064096536249 / 10 ^ 19 : ℝ) ≤
      17320508075688772935 / 10 ^ 19 / 2 * (S + LA) := by
    have h := (Rat.cast_le (K := ℝ)).2 hlo
    push_cast [n77_qq_AQ_cast, n77_qq_BQ_cast] at h
    rw [hS]; simpa [LA] using h
  have hhi' : 17320508075688772936 / 10 ^ 19 / 2 * (S + UB) ≤
      (10149416064096536252 / 10 ^ 19 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hhi
    push_cast [n77_qq_AQ_cast, n77_qq_BQ_cast] at h
    rw [hS]; simpa [UB] using h
  -- the tail bounds for every `K`
  have htail : ∀ K : ℕ, LA - 2 / (6 * K + 1) ≤ ∑ k ∈ range K, gB (200 + k) ∧
      ∑ k ∈ range K, gB (200 + k) ≤ UB + 2 / (6 * K + 1) := by
    intro K
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e : ∑ k ∈ range K, gB (200 + k) =
        ∑ k ∈ range K, 1 / ((1201 : ℝ) + 6 * k) ^ 2 + ∑ k ∈ range K, 1 / ((1202 : ℝ) + 6 * k) ^ 2 -
          ∑ k ∈ range K, 1 / ((1204 : ℝ) + 6 * k) ^ 2 -
          ∑ k ∈ range K, 1 / ((1205 : ℝ) + 6 * k) ^ 2 := by
      rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [n77_qq_gB_split]; norm_num
    obtain ⟨a1, b1⟩ := n77_qq_tail 1201 (by norm_num) K
    obtain ⟨a2, b2⟩ := n77_qq_tail 1202 (by norm_num) K
    obtain ⟨a4, b4⟩ := n77_qq_tail 1204 (by norm_num) K
    obtain ⟨a5, b5⟩ := n77_qq_tail 1205 (by norm_num) K
    have q1 := n77_qq_A_bounds (z := 1201 + 6 * K) (by linarith)
    have q2 := n77_qq_A_bounds (z := 1202 + 6 * K) (by linarith)
    have q4 := n77_qq_A_bounds (z := 1204 + 6 * K) (by linarith)
    have q5 := n77_qq_A_bounds (z := 1205 + 6 * K) (by linarith)
    have r1 := n77_qq_B_bounds (z := 1201 + 6 * K) (by linarith)
    have r2 := n77_qq_B_bounds (z := 1202 + 6 * K) (by linarith)
    have r4 := n77_qq_B_bounds (z := 1204 + 6 * K) (by linarith)
    have r5 := n77_qq_B_bounds (z := 1205 + 6 * K) (by linarith)
    have d : ∀ c : ℝ, 1 ≤ c → 1 / (c + 6 * K) ≤ 1 / (6 * K + 1) := fun c hc ↦
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have d1 := d 1201 (by norm_num)
    have d2 := d 1202 (by norm_num)
    have d4 := d 1204 (by norm_num)
    have d5 := d 1205 (by norm_num)
    have two : (2 : ℝ) / (6 * K + 1) = 2 * (1 / (6 * K + 1)) := by ring
    rw [e]
    constructor
    · simp only [LA]; linarith [q1.2, q2.2, r4.1, r5.1]
    · simp only [UB]; linarith [r1.1, r2.1, q4.2, q5.2]
  have hsplit : ∀ K, ∑ m ∈ range (200 + K), √3 / 2 * gB m =
      √3 / 2 * (S + ∑ k ∈ range K, gB (200 + k)) := by
    intro K; rw [← mul_sum, sum_range_add]
  have hlim : Tendsto (fun K : ℕ ↦ ∑ m ∈ range (200 + K), √3 / 2 * gB m) atTop (𝓝 Vcl) :=
    Vcl_tendsto.comp (tendsto_add_atTop_nat 200 |>.congr fun K ↦ by ring)
  have hε : Tendsto (fun K : ℕ ↦ 2 / (6 * (K : ℝ) + 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun K : ℕ ↦ 6 * (K : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa [div_eq_mul_inv] using h.inv_tendsto_atTop.const_mul 2
  have hs3 : 0 < √3 / 2 := by positivity
  constructor
  · have hb : Tendsto (fun K : ℕ ↦ √3 / 2 * (S + (LA - 2 / (6 * K + 1)))) atTop
        (𝓝 (√3 / 2 * (S + (LA - 0)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.sub hε))
    have hV := le_of_tendsto_of_tendsto' hb hlim fun K ↦ by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith [(htail K).1]) hs3.le
    rw [sub_zero] at hV
    have h0 : 0 ≤ S + LA := by
      by_contra h; have h' := not_le.1 h; nlinarith
    have : 17320508075688772935 / 10 ^ 19 / 2 * (S + LA) ≤ √3 / 2 * (S + LA) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    norm_num at hlo' this ⊢
    linarith
  · have hb : Tendsto (fun K : ℕ ↦ √3 / 2 * (S + (UB + 2 / (6 * K + 1)))) atTop
        (𝓝 (√3 / 2 * (S + (UB + 0)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.add hε))
    have hV := le_of_tendsto_of_tendsto' hlim hb fun K ↦ by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith [(htail K).2]) hs3.le
    rw [add_zero] at hV
    have hpos : 0 ≤ S := sum_nonneg fun m _ ↦ gB_nonneg m
    have hLU : LA ≤ UB := by
      simp only [LA, UB, n77_qq_B]
      have : ∀ y : ℝ, 0 < y → 0 ≤ 1296 / (7 * y ^ 7) := fun y hy ↦ by positivity
      linarith [this 1201 (by norm_num), this 1202 (by norm_num), this 1204 (by norm_num),
        this 1205 (by norm_num)]
    have h0 : 0 ≤ S + UB := by
      have : 0 ≤ S + LA := by
        by_contra h; have h' := not_le.1 h; nlinarith
      linarith
    have : √3 / 2 * (S + UB) ≤ 17320508075688772936 / 10 ^ 19 / 2 * (S + UB) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    norm_num at hhi' this ⊢
    linarith

end MockTheta.N77
