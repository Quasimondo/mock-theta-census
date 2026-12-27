module

public import MockTheta.N77AC2P407
public import MockTheta.N77AC1T330
import Mathlib.Tactic

/-!
# v287 Theorem 334: Ramanujan's seventh-order `𝓕₀`, `𝓕₁`, `𝓕₂` at `1/q`

`𝓕₀(q) = Σ q^{n²}/(q^{n+1}; q)_n`, `𝓕₁(q) = Σ_{n≥1} q^{n²}/(q^n; q)_n`,
`𝓕₂(q) = Σ q^{n²+n}/(q^{n+1}; q)_{n+1}`; `Φ_j^{(7)}(q) = Σ_{n≥1} χ_j^{(7)}(n) q^{(n² − a_j²)/168}`
with `a = 1, 5, 11` and the characters mod 84 of the notation (`χ_j = Σ_r ψ_{84}^{(a_r)}`):
`χ₁ = +1` on `13, 29, 43, 83`, `−1` on `1, 41, 55, 71`; `χ₂ = +1` on `5, 19, 23, 37`, `−1` on
`47, 61, 65, 79`; `χ₃ = +1` on `11, 17, 25, 31`, `−1` on `53, 59, 67, 73`.
For `0 < ‖q‖ < 1` the defining series converge at `1/q` to `−Φ₁(q)`, `−Φ₂(q)`, `−qΦ₃(q)`, by the
Bailey pairs of Lemma P407 in v286 Lemma P404 (2), as in the text.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Identities.PentagonalQBinomial QSeries.Analytic.BaileyRhoQ

/-- Ramanujan's seventh-order `𝓕₀(q) = Σ_{n≥0} q^{n²}/(q^{n+1}; q)_n`. -/
def n77_ac2_F70 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2) / (q ^ (n + 1); q)_n

/-- Ramanujan's seventh-order `𝓕₁(q) = Σ_{n≥1} q^{n²}/(q^n; q)_n` (with `n = m + 1`). -/
def n77_ac2_F71 (q : ℂ) : ℂ := ∑' m : ℕ, q ^ ((m + 1) ^ 2) / (q ^ (m + 1); q)_(m + 1)

/-- Ramanujan's seventh-order `𝓕₂(q) = Σ_{n≥0} q^{n²+n}/(q^{n+1}; q)_{n+1}`. -/
def n77_ac2_F72 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2 + n) / (q ^ (n + 1); q)_(n + 1)

/-- `χ₁^{(7)}` (mod 84). -/
def n77_ac2_chi71 (n : ℤ) : ℤ :=
  if n % 84 = 13 ∨ n % 84 = 29 ∨ n % 84 = 43 ∨ n % 84 = 83 then 1
  else if n % 84 = 1 ∨ n % 84 = 41 ∨ n % 84 = 55 ∨ n % 84 = 71 then -1 else 0

/-- `χ₂^{(7)}` (mod 84). -/
def n77_ac2_chi72 (n : ℤ) : ℤ :=
  if n % 84 = 5 ∨ n % 84 = 19 ∨ n % 84 = 23 ∨ n % 84 = 37 then 1
  else if n % 84 = 47 ∨ n % 84 = 61 ∨ n % 84 = 65 ∨ n % 84 = 79 then -1 else 0

/-- `χ₃^{(7)}` (mod 84). -/
def n77_ac2_chi73 (n : ℤ) : ℤ :=
  if n % 84 = 11 ∨ n % 84 = 17 ∨ n % 84 = 25 ∨ n % 84 = 31 then 1
  else if n % 84 = 53 ∨ n % 84 = 59 ∨ n % 84 = 67 ∨ n % 84 = 73 then -1 else 0

/-- The terms `χ(n) q^{(n² − a²)/168}`. -/
def n77_ac2_t7 (χ : ℤ → ℤ) (a : ℕ) (q : ℂ) (n : ℕ) : ℂ := (χ n : ℂ) * q ^ ((n ^ 2 - a ^ 2) / 168)

/-- `Φ₁^{(7)}(q) = Σ χ₁(n) q^{(n²−1)/168}`. -/
def n77_ac2_Phi71 (q : ℂ) : ℂ := ∑' n : ℕ, n77_ac2_t7 n77_ac2_chi71 1 q n

/-- `Φ₂^{(7)}(q) = Σ χ₂(n) q^{(n²−25)/168}`. -/
def n77_ac2_Phi72 (q : ℂ) : ℂ := ∑' n : ℕ, n77_ac2_t7 n77_ac2_chi72 5 q n

/-- `Φ₃^{(7)}(q) = Σ χ₃(n) q^{(n²−121)/168}`. -/
def n77_ac2_Phi73 (q : ℂ) : ℂ := ∑' n : ℕ, n77_ac2_t7 n77_ac2_chi73 11 q n

/-! ### The false theta series -/

lemma n77_ac2_summable_t7 {q : ℂ} (hq : ‖q‖ < 1) (χ : ℤ → ℤ) (hχ : ∀ n, ‖(χ n : ℂ)‖ ≤ 1)
    (a : ℕ) (ha : a ≤ 84) : Summable fun n ↦ ‖n77_ac2_t7 χ a q n‖ := by
  refine (summable_nat_add_iff 84).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [n77_ac2_t7, norm_mul, norm_pow]
  have he : m ≤ ((m + 84) ^ 2 - a ^ 2) / 168 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : a ^ 2 ≤ 84 ^ 2 := Nat.pow_le_pow_left ha 2
    have h2 : m * 168 + 84 ^ 2 ≤ (m + 84) ^ 2 := by nlinarith
    omega
  calc ‖(χ ((m + 84 : ℕ) : ℤ) : ℂ)‖ * ‖q‖ ^ (((m + 84) ^ 2 - a ^ 2) / 168)
      ≤ 1 * ‖q‖ ^ m :=
        mul_le_mul (hχ _) (pow_le_pow_of_le_one (norm_nonneg q) hq.le he) (by positivity)
          zero_le_one
    _ = ‖q‖ ^ m := one_mul _

lemma n77_ac2_chi7_norm (χ : ℤ → ℤ) (hχ : ∀ n, χ n = 1 ∨ χ n = -1 ∨ χ n = 0) (n : ℤ) :
    ‖(χ n : ℂ)‖ ≤ 1 := by
  rcases hχ n with h | h | h <;> simp [h]

lemma n77_ac2_chi71_vals (n : ℤ) :
    n77_ac2_chi71 n = 1 ∨ n77_ac2_chi71 n = -1 ∨ n77_ac2_chi71 n = 0 := by
  unfold n77_ac2_chi71; split_ifs <;> simp

lemma n77_ac2_chi72_vals (n : ℤ) :
    n77_ac2_chi72 n = 1 ∨ n77_ac2_chi72 n = -1 ∨ n77_ac2_chi72 n = 0 := by
  unfold n77_ac2_chi72; split_ifs <;> simp

lemma n77_ac2_chi73_vals (n : ℤ) :
    n77_ac2_chi73 n = 1 ∨ n77_ac2_chi73 n = -1 ∨ n77_ac2_chi73 n = 0 := by
  unfold n77_ac2_chi73; split_ifs <;> simp

lemma n77_ac2_exp7 (i n c A : ℕ) (h1 : A ≤ n ^ 2) (hc : n ^ 2 - A = 168 * c) :
    ((84 * i + n) ^ 2 - A) / 168 = 42 * i ^ 2 + n * i + c := by
  have : (84 * i + n) ^ 2 - A = 168 * (42 * i ^ 2 + n * i + c) := by
    have h2 : n ^ 2 = 168 * c + A := by omega
    have h3 : (84 * i + n) ^ 2 = 168 * (42 * i ^ 2 + n * i + c) + A := by
      rw [add_sq, h2]; ring
    omega
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

lemma n77_ac2_t7_shift (χ : ℤ → ℤ) (hχ : ∀ n : ℤ, χ (n + 84) = χ n) (a : ℕ) (q : ℂ)
    (i c : ℕ) : n77_ac2_t7 χ a q (84 * i + c) =
      (χ (c : ℤ) : ℂ) * q ^ (((84 * i + c) ^ 2 - a ^ 2) / 168) := by
  have h : ∀ i : ℕ, χ ((84 * i + c : ℕ) : ℤ) = χ c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show ((84 * (i + 1) + c : ℕ) : ℤ) = ((84 * i + c : ℕ) : ℤ) + 84 by push_cast; ring, hχ,
        ih]
  rw [n77_ac2_t7, h]

lemma n77_ac2_chi71_per (n : ℤ) : n77_ac2_chi71 (n + 84) = n77_ac2_chi71 n := by
  simp only [n77_ac2_chi71, Int.add_emod_right]

lemma n77_ac2_chi72_per (n : ℤ) : n77_ac2_chi72 (n + 84) = n77_ac2_chi72 n := by
  simp only [n77_ac2_chi72, Int.add_emod_right]

lemma n77_ac2_chi73_per (n : ℤ) : n77_ac2_chi73 (n + 84) = n77_ac2_chi73 n := by
  simp only [n77_ac2_chi73, Int.add_emod_right]

/-- A block of 84 terms of `Φ₁`, from `n = 84i + 14`. -/
lemma n77_ac2_block1 (q : ℂ) (i : ℕ) :
    ∑ c ∈ range 84, n77_ac2_t7 n77_ac2_chi71 1 q (84 * i + c + 14) =
      q ^ (42 * i ^ 2 + 29 * i + 5) - q ^ (42 * i ^ 2 + 41 * i + 10) +
      q ^ (42 * i ^ 2 + 43 * i + 11) - q ^ (42 * i ^ 2 + 55 * i + 18) -
      q ^ (42 * i ^ 2 + 71 * i + 30) + q ^ (42 * i ^ 2 + 83 * i + 41) -
      q ^ (42 * (i + 1) ^ 2 + 1 * (i + 1) + 0) + q ^ (42 * (i + 1) ^ 2 + 13 * (i + 1) + 1) := by
  have hc : ∀ c, n77_ac2_t7 n77_ac2_chi71 1 q (84 * i + c + 14) =
      (n77_ac2_chi71 ((c + 14 : ℕ) : ℤ) : ℂ) * q ^ (((84 * i + (c + 14)) ^ 2 - 1 ^ 2) / 168) := by
    intro c
    rw [show 84 * i + c + 14 = 84 * i + (c + 14) by ring,
      n77_ac2_t7_shift _ n77_ac2_chi71_per]
  simp only [hc]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [n77_ac2_chi71]
  have e85 : (84 * i + 85) = 84 * (i + 1) + 1 := by ring
  have e97 : (84 * i + 97) = 84 * (i + 1) + 13 := by ring
  rw [e85, e97, n77_ac2_exp7 i 29 5 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 41 10 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 43 11 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 55 18 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 71 30 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 83 41 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 (i + 1) 1 0 1 (by norm_num) (by norm_num),
    n77_ac2_exp7 (i + 1) 13 1 1 (by norm_num) (by norm_num)]
  ring

/-- A block of 84 terms of `Φ₂`, from `n = 84i`. -/
lemma n77_ac2_block2 (q : ℂ) (i : ℕ) :
    ∑ c ∈ range 84, n77_ac2_t7 n77_ac2_chi72 5 q (84 * i + c) =
      q ^ (42 * i ^ 2 + 5 * i + 0) + q ^ (42 * i ^ 2 + 19 * i + 2) +
      q ^ (42 * i ^ 2 + 23 * i + 3) + q ^ (42 * i ^ 2 + 37 * i + 8) -
      q ^ (42 * i ^ 2 + 47 * i + 13) - q ^ (42 * i ^ 2 + 61 * i + 22) -
      q ^ (42 * i ^ 2 + 65 * i + 25) - q ^ (42 * i ^ 2 + 79 * i + 37) := by
  simp only [n77_ac2_t7_shift _ n77_ac2_chi72_per]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [n77_ac2_chi72]
  rw [n77_ac2_exp7 i 5 0 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 19 2 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 23 3 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 37 8 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 47 13 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 61 22 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 65 25 25 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 79 37 25 (by norm_num) (by norm_num)]
  ring

/-- A block of 84 terms of `Φ₃`, from `n = 84i`. -/
lemma n77_ac2_block3 (q : ℂ) (i : ℕ) :
    ∑ c ∈ range 84, n77_ac2_t7 n77_ac2_chi73 11 q (84 * i + c) =
      q ^ (42 * i ^ 2 + 11 * i + 0) + q ^ (42 * i ^ 2 + 17 * i + 1) +
      q ^ (42 * i ^ 2 + 25 * i + 3) + q ^ (42 * i ^ 2 + 31 * i + 5) -
      q ^ (42 * i ^ 2 + 53 * i + 16) - q ^ (42 * i ^ 2 + 59 * i + 20) -
      q ^ (42 * i ^ 2 + 67 * i + 26) - q ^ (42 * i ^ 2 + 73 * i + 31) := by
  simp only [n77_ac2_t7_shift _ n77_ac2_chi73_per]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [n77_ac2_chi73]
  rw [n77_ac2_exp7 i 11 0 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 17 1 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 25 3 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 31 5 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 53 16 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 59 20 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 67 26 121 (by norm_num) (by norm_num),
    n77_ac2_exp7 i 73 31 121 (by norm_num) (by norm_num)]
  ring

/-! ### The `α` of the three Bailey pairs -/

/-- `α` of the pair for `𝓕₀` (relative to `1`). -/
def n77_ac2_alF0 (q : ℂ) : ℕ → ℂ :=
  n77_ac2_al q (fun k ↦ 6 * k ^ 2 - 2 * k) (fun k ↦ 6 * k ^ 2 + 2 * k)

/-- `α` of the pair for `𝓕₁` (relative to `q`). -/
def n77_ac2_alF1 (q : ℂ) : ℕ → ℂ :=
  n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + k) (fun k ↦ 6 * k ^ 2 + 5 * k + 1)

/-- `α` of the pair for `𝓕₂` (relative to `q`). -/
def n77_ac2_alF2 (q : ℂ) : ℕ → ℂ :=
  n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + 4 * k) (fun k ↦ 6 * k ^ 2 + 4 * k)

lemma n77_ac2_norm_at_le {q : ℂ} (hq : ‖q‖ ≤ 1) (e0 e1 : ℤ → ℤ) (t : ℤ) :
    ‖n77_ac2_at q e0 e1 t‖ ≤ 1 := by
  unfold n77_ac2_at
  split_ifs
  · exact n77_ac1_norm_pz_le hq _
  · rw [norm_neg]; exact n77_ac1_norm_pz_le hq _
  · simp

lemma n77_ac2_norm_al_le {q : ℂ} (hq : ‖q‖ ≤ 1) (e0 e1 : ℤ → ℤ) (r : ℕ) :
    ‖n77_ac2_al q e0 e1 r‖ ≤ 2 := by
  unfold n77_ac2_al
  split_ifs
  · linarith [n77_ac2_norm_at_le hq e0 e1 0]
  · linarith [norm_add_le (n77_ac2_at q e0 e1 r) (n77_ac2_at q e0 e1 (-(r : ℤ))),
      n77_ac2_norm_at_le hq e0 e1 r, n77_ac2_norm_at_le hq e0 e1 (-(r : ℤ))]

lemma n77_ac2_norm_alq_le {q : ℂ} (hq : ‖q‖ ≤ 1) (e0 e1 : ℤ → ℤ) (r : ℕ) :
    ‖n77_ac2_alq q e0 e1 r‖ ≤ 2 := by
  unfold n77_ac2_alq
  linarith [norm_add_le (n77_ac2_at q e0 e1 r) (n77_ac2_at q e0 e1 (-(r : ℤ) - 1)),
    n77_ac2_norm_at_le hq e0 e1 r, n77_ac2_norm_at_le hq e0 e1 (-(r : ℤ) - 1)]

section closed

variable (q : ℂ)

lemma n77_ac2_alF0_zero : n77_ac2_alF0 q 0 = 1 := by
  simp [n77_ac2_alF0, n77_ac2_al, n77_ac2_at, n77_ac1_pz]

lemma n77_ac2_alF0_one : n77_ac2_alF0 q 1 = -1 := by
  simp [n77_ac2_alF0, n77_ac2_al, n77_ac2_at, n77_ac1_pz]

lemma n77_ac2_alF0_b2 (j : ℕ) : n77_ac2_alF0 q (3 * j + 2) = -q ^ (6 * j ^ 2 + 10 * j + 4) := by
  have e1 : ((3 * j + 2 : ℕ) : ℤ) = 3 * (j : ℤ) + 2 := by push_cast; ring
  have e2 : -(3 * (j : ℤ) + 2) = 3 * (-(j : ℤ) - 1) + 1 := by ring
  simp only [n77_ac2_alF0, n77_ac2_al, show 3 * j + 2 ≠ 0 by omega, ↓reduceIte]
  rw [e1, e2, (n77_ac2_at_three q _ _ _).2.2, (n77_ac2_at_three q _ _ _).2.1,
    n77_ac1_pz_eq q (n := 6 * j ^ 2 + 10 * j + 4) (by push_cast; ring)]
  ring

lemma n77_ac2_alF0_b3 (j : ℕ) : n77_ac2_alF0 q (3 * j + 3) =
    q ^ (6 * j ^ 2 + 10 * j + 4) + q ^ (6 * j ^ 2 + 14 * j + 8) := by
  have e1 : ((3 * j + 3 : ℕ) : ℤ) = 3 * ((j : ℤ) + 1) := by push_cast; ring
  have e2 : -(3 * ((j : ℤ) + 1)) = 3 * (-(j : ℤ) - 1) := by ring
  simp only [n77_ac2_alF0, n77_ac2_al, show 3 * j + 3 ≠ 0 by omega, ↓reduceIte]
  rw [e1, e2, (n77_ac2_at_three q _ _ _).1, (n77_ac2_at_three q _ _ _).1,
    n77_ac1_pz_eq q (n := 6 * j ^ 2 + 10 * j + 4) (by push_cast; ring),
    n77_ac1_pz_eq q (n := 6 * j ^ 2 + 14 * j + 8) (by push_cast; ring)]

lemma n77_ac2_alF0_b4 (j : ℕ) : n77_ac2_alF0 q (3 * j + 4) = -q ^ (6 * j ^ 2 + 14 * j + 8) := by
  have e1 : ((3 * j + 4 : ℕ) : ℤ) = 3 * ((j : ℤ) + 1) + 1 := by push_cast; ring
  have e2 : -(3 * ((j : ℤ) + 1) + 1) = 3 * (-(j : ℤ) - 2) + 2 := by ring
  simp only [n77_ac2_alF0, n77_ac2_al, show 3 * j + 4 ≠ 0 by omega, ↓reduceIte]
  rw [e1, e2, (n77_ac2_at_three q _ _ _).2.1, (n77_ac2_at_three q _ _ _).2.2,
    n77_ac1_pz_eq q (n := 6 * j ^ 2 + 14 * j + 8) (by push_cast; ring)]
  ring

lemma n77_ac2_alF1_b0 (m : ℕ) : n77_ac2_alF1 q (3 * m) = q ^ (6 * m ^ 2 + m) := by
  have e1 : ((3 * m : ℕ) : ℤ) = 3 * (m : ℤ) := by push_cast; ring
  have e2 : -(3 * (m : ℤ)) - 1 = 3 * (-(m : ℤ) - 1) + 2 := by ring
  rw [n77_ac2_alF1, n77_ac2_alq, e1, e2, (n77_ac2_at_three q _ _ _).1,
    (n77_ac2_at_three q _ _ _).2.2, n77_ac1_pz_eq q (n := 6 * m ^ 2 + m) (by push_cast; ring)]
  ring

lemma n77_ac2_alF1_b1 (m : ℕ) : n77_ac2_alF1 q (3 * m + 1) =
    -q ^ (6 * m ^ 2 + 5 * m + 1) - q ^ (6 * m ^ 2 + 7 * m + 2) := by
  have e1 : ((3 * m + 1 : ℕ) : ℤ) = 3 * (m : ℤ) + 1 := by push_cast; ring
  have e2 : -(3 * (m : ℤ) + 1) - 1 = 3 * (-(m : ℤ) - 1) + 1 := by ring
  rw [n77_ac2_alF1, n77_ac2_alq, e1, e2, (n77_ac2_at_three q _ _ _).2.1,
    (n77_ac2_at_three q _ _ _).2.1,
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 5 * m + 1) (by push_cast; ring),
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 7 * m + 2) (by push_cast; ring)]
  ring

lemma n77_ac2_alF1_b2 (m : ℕ) : n77_ac2_alF1 q (3 * m + 2) = q ^ (6 * m ^ 2 + 11 * m + 5) := by
  have e1 : ((3 * m + 2 : ℕ) : ℤ) = 3 * (m : ℤ) + 2 := by push_cast; ring
  have e2 : -(3 * (m : ℤ) + 2) - 1 = 3 * (-(m : ℤ) - 1) := by ring
  rw [n77_ac2_alF1, n77_ac2_alq, e1, e2, (n77_ac2_at_three q _ _ _).2.2,
    (n77_ac2_at_three q _ _ _).1,
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 11 * m + 5) (by push_cast; ring)]
  ring

lemma n77_ac2_alF2_b0 (m : ℕ) : n77_ac2_alF2 q (3 * m) = q ^ (6 * m ^ 2 + 4 * m) := by
  have e1 : ((3 * m : ℕ) : ℤ) = 3 * (m : ℤ) := by push_cast; ring
  have e2 : -(3 * (m : ℤ)) - 1 = 3 * (-(m : ℤ) - 1) + 2 := by ring
  rw [n77_ac2_alF2, n77_ac2_alq, e1, e2, (n77_ac2_at_three q _ _ _).1,
    (n77_ac2_at_three q _ _ _).2.2,
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 4 * m) (by push_cast; ring)]
  ring

lemma n77_ac2_alF2_b1 (m : ℕ) : n77_ac2_alF2 q (3 * m + 1) =
    -q ^ (6 * m ^ 2 + 4 * m) - q ^ (6 * m ^ 2 + 8 * m + 2) := by
  have e1 : ((3 * m + 1 : ℕ) : ℤ) = 3 * (m : ℤ) + 1 := by push_cast; ring
  have e2 : -(3 * (m : ℤ) + 1) - 1 = 3 * (-(m : ℤ) - 1) + 1 := by ring
  rw [n77_ac2_alF2, n77_ac2_alq, e1, e2, (n77_ac2_at_three q _ _ _).2.1,
    (n77_ac2_at_three q _ _ _).2.1,
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 4 * m) (by push_cast; ring),
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 8 * m + 2) (by push_cast; ring)]
  ring

lemma n77_ac2_alF2_b2 (m : ℕ) : n77_ac2_alF2 q (3 * m + 2) = q ^ (6 * m ^ 2 + 8 * m + 2) := by
  have e1 : ((3 * m + 2 : ℕ) : ℤ) = 3 * (m : ℤ) + 2 := by push_cast; ring
  have e2 : -(3 * (m : ℤ) + 2) - 1 = 3 * (-(m : ℤ) - 1) := by ring
  rw [n77_ac2_alF2, n77_ac2_alq, e1, e2, (n77_ac2_at_three q _ _ _).2.2,
    (n77_ac2_at_three q _ _ _).1,
    n77_ac1_pz_eq q (n := 6 * m ^ 2 + 8 * m + 2) (by push_cast; ring)]
  ring

end closed

/-! ### The `r`-sums in blocks -/

/-- The terms `(−1)^r q^{r(r−1)/2}(1 − q^r)α_r` of the `𝓕₀` sum. -/
def n77_ac2_g70 (q : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * n77_ac2_alF0 q r

/-- The terms `(−1)^r q^{r(r+1)/2}α_r` of the `𝓕₁` sum. -/
def n77_ac2_g71 (q : ℂ) (r : ℕ) : ℂ := (-1) ^ r * q ^ ((r + 1).choose 2) * n77_ac2_alF1 q r

/-- The terms `(−1)^r q^{r(r+1)/2}α_r` of the `𝓕₂` sum. -/
def n77_ac2_g72 (q : ℂ) (r : ℕ) : ℂ := (-1) ^ r * q ^ ((r + 1).choose 2) * n77_ac2_alF2 q r

lemma n77_ac2_blk0 (q : ℂ) (j : ℕ) :
    ∑ c ∈ range 6, n77_ac2_g70 q (6 * j + c + 2) =
      -∑ c ∈ range 84, n77_ac2_t7 n77_ac2_chi71 1 q (84 * j + c + 14) := by
  rw [n77_ac2_block1, n77_ac1_sum6]
  simp only [n77_ac2_g70, add_assoc, show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl]
  rw [n77_ac2_alF0_b2, n77_ac2_alF0_b3, n77_ac2_alF0_b4, n77_ac2_alF0_b2, n77_ac2_alF0_b3,
    n77_ac2_alF0_b4,
    n77_ac1_choose_eq (3 * (2 * j) + 2) (18 * j ^ 2 + 9 * j + 1)
      (by rw [show 3 * (2 * j) + 2 - 1 = 6 * j + 1 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j) + 3) (18 * j ^ 2 + 15 * j + 3)
      (by rw [show 3 * (2 * j) + 3 - 1 = 6 * j + 2 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j) + 4) (18 * j ^ 2 + 21 * j + 6)
      (by rw [show 3 * (2 * j) + 4 - 1 = 6 * j + 3 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 2) (18 * j ^ 2 + 27 * j + 10)
      (by rw [show 3 * (2 * j + 1) + 2 - 1 = 6 * j + 4 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 3) (18 * j ^ 2 + 33 * j + 15)
      (by rw [show 3 * (2 * j + 1) + 3 - 1 = 6 * j + 5 by omega]; ring),
    n77_ac1_choose_eq (3 * (2 * j + 1) + 4) (18 * j ^ 2 + 39 * j + 21)
      (by rw [show 3 * (2 * j + 1) + 4 - 1 = 6 * j + 6 by omega]; ring),
    n77_ac1_negpowE, n77_ac1_negpowE, n77_ac1_negpowE, n77_ac1_negpowO, n77_ac1_negpowO,
    n77_ac1_negpowO]
  ring

lemma n77_ac2_choose_blk (j : ℕ) :
    (3 * (2 * j) + 1).choose 2 = 18 * j ^ 2 + 3 * j ∧
    (3 * (2 * j) + 1 + 1).choose 2 = 18 * j ^ 2 + 9 * j + 1 ∧
    (3 * (2 * j) + 2 + 1).choose 2 = 18 * j ^ 2 + 15 * j + 3 ∧
    (3 * (2 * j + 1) + 1).choose 2 = 18 * j ^ 2 + 21 * j + 6 ∧
    (3 * (2 * j + 1) + 1 + 1).choose 2 = 18 * j ^ 2 + 27 * j + 10 ∧
    (3 * (2 * j + 1) + 2 + 1).choose 2 = 18 * j ^ 2 + 33 * j + 15 :=
  ⟨n77_ac1_choose_eq _ _ (by rw [show 3 * (2 * j) + 1 - 1 = 6 * j by omega]; ring),
    n77_ac1_choose_eq _ _ (by rw [show 3 * (2 * j) + 1 + 1 - 1 = 6 * j + 1 by omega]; ring),
    n77_ac1_choose_eq _ _ (by rw [show 3 * (2 * j) + 2 + 1 - 1 = 6 * j + 2 by omega]; ring),
    n77_ac1_choose_eq _ _ (by rw [show 3 * (2 * j + 1) + 1 - 1 = 6 * j + 3 by omega]; ring),
    n77_ac1_choose_eq _ _ (by rw [show 3 * (2 * j + 1) + 1 + 1 - 1 = 6 * j + 4 by omega]; ring),
    n77_ac1_choose_eq _ _ (by rw [show 3 * (2 * j + 1) + 2 + 1 - 1 = 6 * j + 5 by omega]; ring)⟩

lemma n77_ac2_blk1 (q : ℂ) (j : ℕ) :
    ∑ c ∈ range 6, n77_ac2_g71 q (6 * j + c + 0) =
      ∑ c ∈ range 84, n77_ac2_t7 n77_ac2_chi72 5 q (84 * j + c) := by
  rw [n77_ac2_block2, n77_ac1_sum6]
  simp only [n77_ac2_g71, add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := n77_ac2_choose_blk j
  rw [n77_ac2_alF1_b0, n77_ac2_alF1_b1, n77_ac2_alF1_b2, n77_ac2_alF1_b0, n77_ac2_alF1_b1,
    n77_ac2_alF1_b2, c1, c2, c3, c4, c5, c6]
  have e0 : (-1 : ℂ) ^ (3 * (2 * j)) = 1 := by
    rw [show 3 * (2 * j) = 6 * j + 0 by ring, n77_ac1_negpow]; norm_num
  have e1 : (-1 : ℂ) ^ (3 * (2 * j + 1)) = -1 := by
    rw [show 3 * (2 * j + 1) = 6 * j + 3 by ring, n77_ac1_negpow]; norm_num
  simp only [n77_ac1_negpowE, n77_ac1_negpowO, e0, e1]
  ring

lemma n77_ac2_blk2 (q : ℂ) (j : ℕ) :
    ∑ c ∈ range 6, n77_ac2_g72 q (6 * j + c + 0) =
      ∑ c ∈ range 84, n77_ac2_t7 n77_ac2_chi73 11 q (84 * j + c) := by
  rw [n77_ac2_block3, n77_ac1_sum6]
  simp only [n77_ac2_g72, add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := n77_ac2_choose_blk j
  rw [n77_ac2_alF2_b0, n77_ac2_alF2_b1, n77_ac2_alF2_b2, n77_ac2_alF2_b0, n77_ac2_alF2_b1,
    n77_ac2_alF2_b2, c1, c2, c3, c4, c5, c6]
  have e0 : (-1 : ℂ) ^ (3 * (2 * j)) = 1 := by
    rw [show 3 * (2 * j) = 6 * j + 0 by ring, n77_ac1_negpow]; norm_num
  have e1 : (-1 : ℂ) ^ (3 * (2 * j + 1)) = -1 := by
    rw [show 3 * (2 * j + 1) = 6 * j + 3 by ring, n77_ac1_negpow]; norm_num
  simp only [n77_ac1_negpowE, n77_ac1_negpowO, e0, e1]
  ring

/-! ### The terms at `1/q` -/

lemma n77_ac2_F0_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    q⁻¹ ^ (n ^ 2) / (q⁻¹ ^ (n + 1); q⁻¹)_n =
      (-1) ^ n * q ^ (n.choose 2) * (q; q)_n * (q ^ n / (q; q)_(2 * n)) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have h := n77_ac1_poch_inv (a := q ^ (n + 1)) (q := q) (pow_ne_zero _ hq0) hq0 n
  have hsplit : (q; q)_(2 * n) = (q; q)_n * (q ^ (n + 1); q)_n := by
    rw [two_mul, qPochhammer_add']; congr 1; ring_nf
  have hY : (q ^ (n + 1); q)_n ≠ 0 := fun h0 ↦ hqp (2 * n) (by rw [hsplit, h0, mul_zero])
  have hX : (q ^ (n + 1)) ^ n * q ^ n.choose 2 ≠ 0 := by positivity
  have hP : (q⁻¹ ^ (n + 1); q⁻¹)_n = (-1) ^ n * (q ^ (n + 1); q)_n /
      ((q ^ (n + 1)) ^ n * q ^ n.choose 2) := by
    rw [eq_div_iff hX, inv_pow, ← mul_assoc, h]
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hq2 : (q ^ (n + 1)) ^ n = q ^ (n ^ 2) * q ^ n := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [hP, hsplit, hq2, inv_pow]
  have := hqp n
  have := pow_ne_zero (n ^ 2) hq0
  field_simp
  rw [← pow_mul, Even.neg_one_pow ⟨n, by ring⟩]

lemma n77_ac2_F1_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    q⁻¹ ^ ((n + 1) ^ 2) / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1) = (-1 / (1 - q)) *
      ((-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n *
        ((1 - q) * 1 / (q; q)_(2 * n + 1))) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have h := n77_ac1_poch_inv (a := q ^ (n + 1)) (q := q) (pow_ne_zero _ hq0) hq0 (n + 1)
  have hsplit : (q; q)_(2 * n + 1) = (q; q)_n * (q ^ (n + 1); q)_(n + 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, qPochhammer_add', ← pow_succ']
  have hY : (q ^ (n + 1); q)_(n + 1) ≠ 0 := fun h0 ↦
    hqp (2 * n + 1) (by rw [hsplit, h0, mul_zero])
  have hX : (q ^ (n + 1)) ^ (n + 1) * q ^ (n + 1).choose 2 ≠ 0 := by positivity
  have hP : (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1) = (-1) ^ (n + 1) * (q ^ (n + 1); q)_(n + 1) /
      ((q ^ (n + 1)) ^ (n + 1) * q ^ (n + 1).choose 2) := by
    rw [eq_div_iff hX, inv_pow, ← mul_assoc, h]
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hq2 : (q ^ (n + 1)) ^ (n + 1) = q ^ ((n + 1) ^ 2) := by rw [← pow_mul]; ring_nf
  have h1q : (1 : ℂ) - q ≠ 0 := fun h0 ↦ by
    have : q = 1 := by linear_combination -h0
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  rw [hP, hsplit, hq2, inv_pow, pow_succ (-1 : ℂ) n]
  have := hqp n
  have := pow_ne_zero ((n + 1) ^ 2) hq0
  field_simp
  rw [← pow_mul, Even.neg_one_pow ⟨n, by ring⟩]

lemma n77_ac2_F2_term {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    q⁻¹ ^ (n ^ 2 + n) / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1) = (-q / (1 - q)) *
      ((-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n *
        ((1 - q) * q ^ n / (q; q)_(2 * n + 1))) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have h := n77_ac1_poch_inv (a := q ^ (n + 1)) (q := q) (pow_ne_zero _ hq0) hq0 (n + 1)
  have hsplit : (q; q)_(2 * n + 1) = (q; q)_n * (q ^ (n + 1); q)_(n + 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by ring, qPochhammer_add', ← pow_succ']
  have hY : (q ^ (n + 1); q)_(n + 1) ≠ 0 := fun h0 ↦
    hqp (2 * n + 1) (by rw [hsplit, h0, mul_zero])
  have hX : (q ^ (n + 1)) ^ (n + 1) * q ^ (n + 1).choose 2 ≠ 0 := by positivity
  have hP : (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1) = (-1) ^ (n + 1) * (q ^ (n + 1); q)_(n + 1) /
      ((q ^ (n + 1)) ^ (n + 1) * q ^ (n + 1).choose 2) := by
    rw [eq_div_iff hX, inv_pow, ← mul_assoc, h]
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hq2 : (q ^ (n + 1)) ^ (n + 1) = q ^ (n ^ 2 + n) * q ^ n * q := by
    rw [← pow_mul, ← pow_add, ← pow_succ]; ring_nf
  have h1q : (1 : ℂ) - q ≠ 0 := fun h0 ↦ by
    have : q = 1 := by linear_combination -h0
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  rw [hP, hsplit, hq2, inv_pow, pow_succ (-1 : ℂ) n]
  have := hqp n
  have := pow_ne_zero (n ^ 2 + n) hq0
  field_simp
  rw [← pow_mul, Even.neg_one_pow ⟨n, by ring⟩]

/-! ### Theorem 334 -/

lemma n77_ac2_one_sub_ne {q : ℂ} (hq : ‖q‖ < 1) : (1 : ℂ) - q ≠ 0 := fun h0 ↦ by
  have : q = 1 := by linear_combination -h0
  rw [this, norm_one] at hq; exact lt_irrefl _ hq

/-- `𝓕₀(1/q) = −Φ₁^{(7)}(q)`, the defining series converging at `1/q`. -/
theorem n77_ac2_F0_inv {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (n ^ 2) / (q⁻¹ ^ (n + 1); q⁻¹)_n) (-n77_ac2_Phi71 q) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hcs := summable_choose_two hq0 hq
  have hα : Summable fun r ↦ ‖n77_ac2_alF0 q r‖ * ‖q‖ ^ r.choose 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ mul_le_mul_of_nonneg_right (n77_ac2_norm_al_le hq.le _ _ r) (by positivity))
      (hcs.mul_left 2)
  have hB := (n77_ac1_lemmaP404_two hq0 hq).1 _ _ (n77_ac2_bpC0 hqp) hα
  set g : ℕ → ℂ := n77_ac2_g70 q with hg
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (hcs.mul_left 4) fun r ↦ ?_
    have h1 : ‖(1 : ℂ) - q ^ r‖ ≤ 2 := by
      calc ‖(1 : ℂ) - q ^ r‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ r‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow]; gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ = 2 := by norm_num
    have h2 := n77_ac2_norm_al_le hq.le (fun k ↦ 6 * k ^ 2 - 2 * k) (fun k ↦ 6 * k ^ 2 + 2 * k) r
    simp only [hg, n77_ac2_g70, n77_ac2_alF0, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    calc ‖q‖ ^ r.choose 2 * ‖1 - q ^ r‖ *
          ‖n77_ac2_al q (fun k ↦ 6 * k ^ 2 - 2 * k) (fun k ↦ 6 * k ^ 2 + 2 * k) r‖
        ≤ ‖q‖ ^ r.choose 2 * 2 * 2 := by gcongr
      _ = 4 * ‖q‖ ^ r.choose 2 := by ring
  have hval : ∑' r, g r = -n77_ac2_Phi71 q := by
    have h1 := n77_ac1_hasSum_blocks ((hasSum_nat_add_iff' 2).mpr hgs.hasSum) 6
    have h2 := n77_ac1_hasSum_blocks ((hasSum_nat_add_iff' 14).mpr
      (n77_ac2_summable_t7 hq _ (n77_ac2_chi7_norm _ n77_ac2_chi71_vals) 1
        (by norm_num)).of_norm.hasSum) 84
    have h3 := h2.neg.congr_fun fun j ↦ n77_ac2_blk0 q j
    have h4 := h1.unique h3
    have e1 : ∑ i ∈ range 2, g i = 1 - q := by
      simp [hg, n77_ac2_g70, sum_range_succ, n77_ac2_alF0_zero, n77_ac2_alF0_one]
    have e2 : ∑ i ∈ range 14, n77_ac2_t7 n77_ac2_chi71 1 q i = -1 + q := by
      simp [n77_ac2_t7, sum_range_succ, n77_ac2_chi71]
    rw [e1, e2] at h4
    rw [n77_ac2_Phi71]
    linear_combination h4
  rw [show (∑' r : ℕ, (-1) ^ r * q ^ r.choose 2 * (1 - q ^ r) *
    n77_ac2_al q (fun k ↦ 6 * k ^ 2 - 2 * k) (fun k ↦ 6 * k ^ 2 + 2 * k) r) =
    -n77_ac2_Phi71 q from hval] at hB
  refine hB.congr_fun fun n ↦ ?_
  rw [n77_ac2_F0_term hq0 hq n]

/-- `𝓕₁(1/q) = −Φ₂^{(7)}(q)`, the defining series converging at `1/q`. -/
theorem n77_ac2_F1_inv {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ ((n + 1) ^ 2) / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1))
      (-n77_ac2_Phi72 q) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hcs : Summable fun r : ℕ ↦ ‖q‖ ^ (r + 1).choose 2 :=
    (summable_nat_add_iff 1).mpr (summable_choose_two hq0 hq)
  have hα : Summable fun r ↦ ‖n77_ac2_alF1 q r‖ * ‖q‖ ^ (r + 1).choose 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ mul_le_mul_of_nonneg_right (n77_ac2_norm_alq_le hq.le _ _ r) (by positivity))
      (hcs.mul_left 2)
  have hB := (n77_ac1_lemmaP404_two hq0 hq).2 _ _ (n77_ac2_bpC1 hqp) hα
  set g : ℕ → ℂ := n77_ac2_g71 q with hg
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (hcs.mul_left 2) fun r ↦ ?_
    have h2 := n77_ac2_norm_alq_le hq.le (fun k ↦ 6 * k ^ 2 + k)
      (fun k ↦ 6 * k ^ 2 + 5 * k + 1) r
    simp only [hg, n77_ac2_g71, n77_ac2_alF1, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    calc ‖q‖ ^ (r + 1).choose 2 *
          ‖n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + k) (fun k ↦ 6 * k ^ 2 + 5 * k + 1) r‖
        ≤ ‖q‖ ^ (r + 1).choose 2 * 2 := by gcongr
      _ = 2 * ‖q‖ ^ (r + 1).choose 2 := by ring
  have hval : ∑' r, g r = n77_ac2_Phi72 q := by
    have h1 := n77_ac1_hasSum_blocks hgs.hasSum 6
    have h2 := n77_ac1_hasSum_blocks
      (n77_ac2_summable_t7 hq _ (n77_ac2_chi7_norm _ n77_ac2_chi72_vals) 5
        (by norm_num)).of_norm.hasSum 84
    have h3 := h2.congr_fun fun j ↦ n77_ac2_blk1 q j
    rw [n77_ac2_Phi72]
    exact h1.unique h3
  rw [show (∑' r : ℕ, (-1) ^ r * q ^ (r + 1).choose 2 *
    n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + k) (fun k ↦ 6 * k ^ 2 + 5 * k + 1) r) =
    n77_ac2_Phi72 q from hval] at hB
  have h1q := n77_ac2_one_sub_ne hq
  have hB' := hB.mul_left (-1 / (1 - q))
  rw [show -1 / (1 - q) * ((1 - q) * n77_ac2_Phi72 q) = -n77_ac2_Phi72 q by field_simp] at hB'
  refine hB'.congr_fun fun n ↦ ?_
  rw [n77_ac2_F1_term hq0 hq n]

/-- `𝓕₂(1/q) = −qΦ₃^{(7)}(q)`, the defining series converging at `1/q`. -/
theorem n77_ac2_F2_inv {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (n ^ 2 + n) / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1))
      (-q * n77_ac2_Phi73 q) := by
  have hqp : ∀ k, (q; q)_k ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hcs : Summable fun r : ℕ ↦ ‖q‖ ^ (r + 1).choose 2 :=
    (summable_nat_add_iff 1).mpr (summable_choose_two hq0 hq)
  have hα : Summable fun r ↦ ‖n77_ac2_alF2 q r‖ * ‖q‖ ^ (r + 1).choose 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ mul_le_mul_of_nonneg_right (n77_ac2_norm_alq_le hq.le _ _ r) (by positivity))
      (hcs.mul_left 2)
  have hB := (n77_ac1_lemmaP404_two hq0 hq).2 _ _ (n77_ac2_bpC2 hqp) hα
  set g : ℕ → ℂ := n77_ac2_g72 q with hg
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (hcs.mul_left 2) fun r ↦ ?_
    have h2 := n77_ac2_norm_alq_le hq.le (fun k ↦ 6 * k ^ 2 + 4 * k)
      (fun k ↦ 6 * k ^ 2 + 4 * k) r
    simp only [hg, n77_ac2_g72, n77_ac2_alF2, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    calc ‖q‖ ^ (r + 1).choose 2 *
          ‖n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + 4 * k) (fun k ↦ 6 * k ^ 2 + 4 * k) r‖
        ≤ ‖q‖ ^ (r + 1).choose 2 * 2 := by gcongr
      _ = 2 * ‖q‖ ^ (r + 1).choose 2 := by ring
  have hval : ∑' r, g r = n77_ac2_Phi73 q := by
    have h1 := n77_ac1_hasSum_blocks hgs.hasSum 6
    have h2 := n77_ac1_hasSum_blocks
      (n77_ac2_summable_t7 hq _ (n77_ac2_chi7_norm _ n77_ac2_chi73_vals) 11
        (by norm_num)).of_norm.hasSum 84
    have h3 := h2.congr_fun fun j ↦ n77_ac2_blk2 q j
    rw [n77_ac2_Phi73]
    exact h1.unique h3
  rw [show (∑' r : ℕ, (-1) ^ r * q ^ (r + 1).choose 2 *
    n77_ac2_alq q (fun k ↦ 6 * k ^ 2 + 4 * k) (fun k ↦ 6 * k ^ 2 + 4 * k) r) =
    n77_ac2_Phi73 q from hval] at hB
  have h1q := n77_ac2_one_sub_ne hq
  have hB' := hB.mul_left (-q / (1 - q))
  rw [show -q / (1 - q) * ((1 - q) * n77_ac2_Phi73 q) = -q * n77_ac2_Phi73 q by
    field_simp] at hB'
  refine hB'.congr_fun fun n ↦ ?_
  rw [n77_ac2_F2_term hq0 hq n]

/-- **v287 Theorem 334**: for `0 < ‖q‖ < 1` the defining series of Ramanujan's seventh-order
functions converge at `1/q`, and `𝓕₀(1/q) = −Φ₁^{(7)}(q)`, `𝓕₁(1/q) = −Φ₂^{(7)}(q)`,
`𝓕₂(1/q) = −qΦ₃^{(7)}(q)`.
Scope: `q ≠ 0` (needed for `1/q`); `Φ_j^{(7)}` are the series of the notation, with the
characters written out mod 84 (`n77_ac2_chi71`, …).
[formalises: v287 Theorem 334] -/
theorem n77_ac2_theorem334 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (n ^ 2) / (q⁻¹ ^ (n + 1); q⁻¹)_n) (-n77_ac2_Phi71 q) ∧
    HasSum (fun n : ℕ ↦ q⁻¹ ^ ((n + 1) ^ 2) / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1))
      (-n77_ac2_Phi72 q) ∧
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (n ^ 2 + n) / (q⁻¹ ^ (n + 1); q⁻¹)_(n + 1))
      (-q * n77_ac2_Phi73 q) ∧
    n77_ac2_F70 q⁻¹ = -n77_ac2_Phi71 q ∧ n77_ac2_F71 q⁻¹ = -n77_ac2_Phi72 q ∧
    n77_ac2_F72 q⁻¹ = -q * n77_ac2_Phi73 q :=
  ⟨n77_ac2_F0_inv hq0 hq, n77_ac2_F1_inv hq0 hq, n77_ac2_F2_inv hq0 hq,
    (n77_ac2_F0_inv hq0 hq).tsum_eq, (n77_ac2_F1_inv hq0 hq).tsum_eq,
    (n77_ac2_F2_inv hq0 hq).tsum_eq⟩

end MockTheta.N77
