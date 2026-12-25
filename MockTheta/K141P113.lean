module

public import MockTheta.K142T137c
public import MockTheta.K142P115
import Mathlib.Tactic

/-!
# Lemma P113 of v141: orders of the coefficients and of the weights

In `K⸨X⸩` with a base `q` (`v(q) = exp(−e)`, `e > 0`, `V73.IsBase`); "order at least `c`" is
`v(x) ≤ exp(−e·c)`.

(a) With `(g, α, β)` of the table of Theorem 136 (b) (`kf_gab`): `ord(q^g·α), ord(q^g·β)` are at
least `s²/4 − s − 5`.

(b) `ord(q^{i²−i}K(i, 0)), ord(q^{i²−i}K(i, 1)) ≥ i²/3 − i` and
`ord(q^{i²}U_i), ord(q^{i²}V_i) ≥ i²/3 − 2i/3 − 1/6`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

open MockTheta.V73

variable {K : Type*} [Field K] {q : K⸨X⸩} {e : ℤ}

/-! ## Valuation bookkeeping -/

lemma kf_b1_add {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x + y) ≤ 1 := Valuation.map_add_le _ hx hy

lemma kf_b1_sub {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x - y) ≤ 1 := Valuation.map_sub_le _ hx hy

lemma kf_b1_mul {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

lemma kf_b1_neg {x : K⸨X⸩} (hx : Valued.v x ≤ 1) : Valued.v (-x) ≤ 1 := by
  rwa [Valuation.map_neg]

lemma kf_ve_mono {x : K⸨X⸩} {a b : ℤ} (hx : Valued.v x ≤ exp a) (h : a ≤ b) :
    Valued.v x ≤ exp b := hx.trans (exp_le_exp.2 h)

lemma kf_ve_sub {x y : K⸨X⸩} {a : ℤ} (hx : Valued.v x ≤ exp a) (hy : Valued.v y ≤ exp a) :
    Valued.v (x - y) ≤ exp a := Valuation.map_sub_le _ hx hy

lemma kf_ve_mul {x y : K⸨X⸩} {a b : ℤ} (hx : Valued.v x ≤ exp a) (hy : Valued.v y ≤ exp b) :
    Valued.v (x * y) ≤ exp (a + b) := by
  rw [map_mul, exp_add]; exact mul_le_mul' hx hy

lemma kf_ve_one {x : K⸨X⸩} (hx : Valued.v x ≤ 1) : Valued.v x ≤ exp 0 := by rwa [exp_zero]

lemma kf_ve_zpow (hB : IsBase q e) (z : ℤ) : Valued.v (q ^ z) ≤ exp (-(e * z)) :=
  (hB.v_zpow z).le

/-- `q^z·x` with `ord x ≥ 0` has order at least `z`, written as `v ≤ exp(−e·z)`. -/
lemma kf_ve_scale (hB : IsBase q e) (z : ℤ) {x : K⸨X⸩} (hx : Valued.v x ≤ 1) :
    Valued.v (q ^ z * x) ≤ exp (-(e * z)) := by
  simpa using kf_ve_mul (kf_ve_zpow hB z) (kf_ve_one hx)

/-! ## The recurrences have coefficients in `ℤ[q]` -/

lemma kf_seq_v (hB : IsBase q e) {x₀ y₀ x₁ y₁ : K⸨X⸩} (h₀ : Valued.v x₀ ≤ 1)
    (h₀' : Valued.v y₀ ≤ 1) (h₁ : Valued.v x₁ ≤ 1) (h₁' : Valued.v y₁ ≤ 1) (m : ℕ) :
    (Valued.v (kf_seq q x₀ y₀ x₁ y₁ m).1 ≤ 1 ∧ Valued.v (kf_seq q x₀ y₀ x₁ y₁ m).2 ≤ 1) ∧
    (Valued.v (kf_seq q x₀ y₀ x₁ y₁ (m + 1)).1 ≤ 1 ∧
      Valued.v (kf_seq q x₀ y₀ x₁ y₁ (m + 1)).2 ≤ 1) := by
  have hq : Valued.v q ≤ 1 := hB.v_lt_one.le
  have hqn : ∀ n : ℕ, Valued.v (q ^ n) ≤ 1 := hB.v_pow_le_one
  have h1 : Valued.v (1 : K⸨X⸩) ≤ 1 := (map_one _).le
  induction m with
  | zero => exact ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩⟩
  | succ m ih =>
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := ih
    refine ⟨⟨c, d⟩, ?_⟩
    simp only [kf_seq]
    constructor <;>
    repeat' (first | exact hq | exact hqn _ | exact h1 | assumption | apply kf_b1_add |
      apply kf_b1_sub | apply kf_b1_mul)

lemma kf_seqO_v (hB : IsBase q e) {x₀ y₀ x₁ y₁ : K⸨X⸩} (h₀ : Valued.v x₀ ≤ 1)
    (h₀' : Valued.v y₀ ≤ 1) (h₁ : Valued.v x₁ ≤ 1) (h₁' : Valued.v y₁ ≤ 1) (m : ℕ) :
    (Valued.v (kf_seqO q x₀ y₀ x₁ y₁ m).1 ≤ 1 ∧ Valued.v (kf_seqO q x₀ y₀ x₁ y₁ m).2 ≤ 1) ∧
    (Valued.v (kf_seqO q x₀ y₀ x₁ y₁ (m + 1)).1 ≤ 1 ∧
      Valued.v (kf_seqO q x₀ y₀ x₁ y₁ (m + 1)).2 ≤ 1) := by
  have hq : Valued.v q ≤ 1 := hB.v_lt_one.le
  have hqn : ∀ n : ℕ, Valued.v (q ^ n) ≤ 1 := hB.v_pow_le_one
  have h1 : Valued.v (1 : K⸨X⸩) ≤ 1 := (map_one _).le
  induction m with
  | zero => exact ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩⟩
  | succ m ih =>
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := ih
    refine ⟨⟨c, d⟩, ?_⟩
    simp only [kf_seqO]
    constructor <;>
    repeat' (first | exact hq | exact hqn _ | exact h1 | assumption | apply kf_b1_add |
      apply kf_b1_sub | apply kf_b1_mul)

section
variable (hB : IsBase q e)
include hB

private lemma kf_aux (x : K⸨X⸩) (hx : x = 1 ∨ x = 0 ∨ x = -1 ∨ x = -q ^ 2 ∨ x = 1 + q ∨
    x = 1 + q - q ^ 2 ∨ x = 1 + q - q ^ 4 ∨ x = -1 - q ^ 2) : Valued.v x ≤ 1 := by
  have hq : Valued.v q ≤ 1 := hB.v_lt_one.le
  have hqn : ∀ n : ℕ, Valued.v (q ^ n) ≤ 1 := hB.v_pow_le_one
  have h1 : Valued.v (1 : K⸨X⸩) ≤ 1 := (map_one _).le
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | (rw [map_zero]; exact zero_le)
    | (repeat' (first | exact hq | exact hqn _ | exact h1 | apply kf_b1_add |
        apply kf_b1_sub | apply kf_b1_neg))

lemma kf_v_abce (m : ℕ) : Valued.v (kf_a q m) ≤ 1 ∧ Valued.v (kf_b q m) ≤ 1 ∧
    Valued.v (kf_c q m) ≤ 1 ∧ Valued.v (kf_ee q m) ≤ 1 := by
  have h1 := (kf_seq_v hB (kf_aux hB 1 (by simp)) (kf_aux hB 0 (by simp))
    (kf_aux hB 1 (by simp)) (kf_aux hB (-q ^ 2) (by simp)) m).1
  have h2 := (kf_seq_v hB (kf_aux hB 0 (by simp)) (kf_aux hB 1 (by simp))
    (kf_aux hB (-1) (by simp)) (kf_aux hB (1 + q) (by simp)) m).1
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

lemma kf_v_ABce (m : ℕ) : Valued.v (kf_A q m) ≤ 1 ∧ Valued.v (kf_B q m) ≤ 1 ∧
    Valued.v (kf_co q m) ≤ 1 ∧ Valued.v (kf_eo q m) ≤ 1 := by
  have h1 := (kf_seqO_v hB (kf_aux hB 1 (by simp)) (kf_aux hB (1 + q - q ^ 2) (by simp))
    (kf_aux hB 0 (by simp)) (kf_aux hB (1 + q - q ^ 4) (by simp)) m).1
  have h2 := (kf_seqO_v hB (kf_aux hB 0 (by simp)) (kf_aux hB (-1) (by simp))
    (kf_aux hB 1 (by simp)) (kf_aux hB (-1 - q ^ 2) (by simp)) m).1
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

lemma kf_v_gh (m : ℕ) : Valued.v (kf_g q m) ≤ exp (e * (m + 2)) ∧
    Valued.v (kf_h q m) ≤ exp (e * (m + 2)) := by
  have := kf_v_abce hB m
  have h' := kf_v_abce hB (m + 1)
  constructor
  · exact kf_ve_mono (kf_ve_scale hB _ (kf_b1_sub this.2.2.1 h'.2.2.1)) (by ring_nf; rfl)
  · exact kf_ve_mono (kf_ve_scale hB _ (kf_b1_sub this.2.2.2 h'.2.2.2)) (by ring_nf; rfl)

lemma kf_v_gho (m : ℕ) : Valued.v (kf_go q m) ≤ exp (e * (m + 2)) ∧
    Valued.v (kf_ho q m) ≤ exp (e * (m + 2)) := by
  have he := hB.1
  cases m with
  | zero =>
    simp only [kf_go, kf_ho, map_one, map_zero]
    refine ⟨?_, zero_le⟩
    rw [← exp_zero]; exact exp_le_exp.2 (by push_cast; linarith)
  | succ m =>
    have := kf_v_ABce hB m
    have h' := kf_v_ABce hB (m + 1)
    constructor
    · exact kf_ve_mono (kf_ve_scale hB _ (kf_b1_sub this.2.2.1 h'.2.2.1)) (by push_cast; nlinarith)
    · exact kf_ve_mono (kf_ve_scale hB _ (kf_b1_sub this.2.2.2 h'.2.2.2)) (by push_cast; nlinarith)

lemma kf_v_qinv (x : K⸨X⸩) (hx : Valued.v x ≤ 1) : Valued.v (q⁻¹ * x) ≤ exp e := by
  rw [← zpow_neg_one]; exact kf_ve_mono (kf_ve_scale hB _ hx) (by ring_nf; rfl)

lemma kf_v_GH (n : ℕ) : Valued.v (kf_G q n) ≤ exp (e * (2 * n + 5)) ∧
    Valued.v (kf_H q n) ≤ exp (e * (2 * n + 5)) := by
  have he := hB.1
  have hg := kf_v_gh hB n
  have hg' := kf_v_gh hB (n + 1)
  have ha := kf_v_abce hB (n + 1)
  constructor
  · refine kf_ve_sub (kf_ve_mono (kf_ve_mul (kf_ve_zpow hB _) (kf_ve_sub (kf_ve_mono hg'.1
      (le_refl _)) (kf_ve_mono hg.1 (by push_cast; nlinarith)))) (by push_cast; nlinarith))
      (kf_ve_mono (kf_v_qinv hB _ ha.1) (by nlinarith))
  · refine kf_ve_sub (kf_ve_mono (kf_ve_mul (kf_ve_zpow hB _) (kf_ve_sub (kf_ve_mono hg'.2
      (le_refl _)) (kf_ve_mono hg.2 (by push_cast; nlinarith)))) (by push_cast; nlinarith))
      (kf_ve_mono (kf_v_qinv hB _ ha.2.1) (by nlinarith))

lemma kf_v_GHo (n : ℕ) : Valued.v (kf_Go q n) ≤ exp (e * (2 * n + 4)) ∧
    Valued.v (kf_Ho q n) ≤ exp (e * (2 * n + 4)) := by
  have he := hB.1
  have hg := kf_v_gho hB n
  have hg' := kf_v_gho hB (n + 1)
  have ha := kf_v_ABce hB n
  constructor
  · refine kf_ve_sub (kf_ve_mono (kf_ve_mul (kf_ve_zpow hB _) (kf_ve_sub (kf_ve_mono hg'.1
      (le_refl _)) (kf_ve_mono hg.1 (by push_cast; nlinarith)))) (by push_cast; nlinarith))
      (kf_ve_mono (kf_ve_one ha.1) (by nlinarith))
  · refine kf_ve_sub (kf_ve_mono (kf_ve_mul (kf_ve_zpow hB _) (kf_ve_sub (kf_ve_mono hg'.2
      (le_refl _)) (kf_ve_mono hg.2 (by push_cast; nlinarith)))) (by push_cast; nlinarith))
      (kf_ve_mono (kf_ve_one ha.2.1) (by nlinarith))

end

/-! ## Lemma P113 (a) -/

lemma kf_row (hB : IsBase q e) {x : K⸨X⸩} {g : ℕ} {k c : ℤ} (hx : Valued.v x ≤ exp (e * k))
    (hc : c ≤ g - k) : Valued.v (q ^ g * x) ≤ exp (-(e * c)) :=
  kf_ve_mono (kf_ve_mul (hB.v_pow g).le hx) (by nlinarith [hB.1])

lemma kf_e0 {x : K⸨X⸩} (hx : Valued.v x ≤ 1) : Valued.v x ≤ exp (e * 0) := by
  rwa [mul_zero, exp_zero]

/-- **Lemma P113 (a)** (v141): with `(g, α, β)` of the table of Theorem 136 (b) (`kf_gab`),
`ord(q^g·α)` and `ord(q^g·β)` are at least `s²/4 − s − 5`, for `ℓ = 1, …, 4` and all `s ≥ 0`.

Scope: in `K⸨X⸩` for every base `q` (`v(q) = exp(−e)`, `e > 0`), so in `ℚ((Q))`; "order at least
`c`" is `v(x) ≤ exp(−e·c)`, stated for every integer `c ≤ s²/4 − s − 5` (as `4c ≤ s² − 4s − 20`).
The sequences are those of Theorems 131 to 134, defined by their recurrences; that `a_m, …, e°_m`
lie in `ℤ[q]` is used in the form `ord ≥ 0` (`kf_v_abce`, `kf_v_ABce`).

[formalises: v141 Lemma P113 (a)] -/
theorem kf_lemmaP113a (hB : IsBase q e) (ℓ s : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (c : ℤ)
    (hc : 4 * c ≤ (s : ℤ) ^ 2 - 4 * s - 20) :
    Valued.v (q ^ (kf_gab q ℓ s).1 * (kf_gab q ℓ s).2.1) ≤ exp (-(e * c)) ∧
    Valued.v (q ^ (kf_gab q ℓ s).1 * (kf_gab q ℓ s).2.2) ≤ exp (-(e * c)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s <;> interval_cases ℓ <;>
    simp only [kf_gab, show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega] <;>
    push_cast at hc
  · exact ⟨kf_row hB (kf_e0 (kf_v_abce hB m).1) (by push_cast; nlinarith),
      kf_row hB (kf_e0 (kf_v_abce hB m).2.1) (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_v_gho hB m).1 (by push_cast; nlinarith),
      kf_row hB (kf_v_gho hB m).2 (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_v_GH hB m).1 (by push_cast; nlinarith),
      kf_row hB (kf_v_GH hB m).2 (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_v_GHo hB m).1 (by push_cast; nlinarith),
      kf_row hB (kf_v_GHo hB m).2 (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_e0 (kf_v_ABce hB m).1) (by push_cast; nlinarith),
      kf_row hB (kf_e0 (kf_v_ABce hB m).2.1) (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_v_gh hB m).1 (by push_cast; nlinarith),
      kf_row hB (kf_v_gh hB m).2 (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_v_GHo hB (m + 1)).1 (by push_cast; nlinarith),
      kf_row hB (kf_v_GHo hB (m + 1)).2 (by push_cast; nlinarith)⟩
  · exact ⟨kf_row hB (kf_v_GH hB m).1 (by push_cast; nlinarith),
      kf_row hB (kf_v_GH hB m).2 (by push_cast; nlinarith)⟩

/-! ## Lemma P113 (b) -/

lemma kf_v_gbZ (hB : IsBase q e) (n j : ℤ) : Valued.v (kf_gb q n j) ≤ 1 := by
  by_cases hn : 0 ≤ n
  · obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact kf_v_gb hB L j
  · simp only [kf_gb, hn, false_and, ↓reduceIte, map_zero]; exact zero_le

lemma kf_v_P (hB : IsBase q e) (M κ w c : ℤ) (h : ∀ a d : ℕ, c ≤ w + kf_E 0 0 κ a d) :
    Valued.v (q ^ w * kf_P q 0 0 M κ) ≤ exp (-(e * c)) := by
  unfold kf_P
  rw [Finset.mul_sum]
  refine Valuation.map_sum_le _ fun d _ ↦ ?_
  rw [Finset.mul_sum]
  refine Valuation.map_sum_le _ fun a _ ↦ ?_
  unfold kf_Pt
  rw [show q ^ w * (q ^ kf_E 0 0 κ a d * kf_gb q (d + 0) (2 * a + 0) *
      kf_gb q (M + a + 0 + 0) (2 * d + 0 + 0)) = q ^ (w + kf_E 0 0 κ a d) *
      (kf_gb q (d + 0) (2 * a + 0) * kf_gb q (M + a + 0 + 0) (2 * d + 0 + 0)) by
    rw [zpow_add₀ hB.ne_zero]; ring]
  exact kf_ve_mono (kf_ve_scale hB _ (kf_b1_mul (kf_v_gbZ hB _ _) (kf_v_gbZ hB _ _)))
    (by nlinarith [h a d, hB.1])

/-- **Lemma P113 (b)** (v141), the orders of the weights:
`ord(q^{i²−i}K(i, 0)), ord(q^{i²−i}K(i, 1)) ≥ i²/3 − i` and
`ord(q^{i²}U_i), ord(q^{i²}V_i) ≥ i²/3 − 2i/3 − 1/6` (`U_i = K°(i, 0)`, `V_i = K°(i, 1)`).

Scope: in `K⸨X⸩` for every base `q` (`v(q) = exp(−e)`, `e > 0`), so in `ℚ((Q))`; "order at least
`c`" is `v(x) ≤ exp(−e·c)`, for every integer `c` below the bound (`3c ≤ i² − 3i`, resp.
`6c ≤ 2i² − 4i − 1`). Proved directly from the double sums (each term has exponent at least the
bound); the degree bounds for `K(0, m)`, … and the reflections, through which the text argues,
are not stated.

[formalises: v141 Lemma P113 (b)] -/
theorem kf_lemmaP113b (hB : IsBase q e) (i : ℕ) (c : ℤ) :
    (3 * c ≤ (i : ℤ) ^ 2 - 3 * i →
      Valued.v (q ^ ((i : ℤ) ^ 2 - i) * kf_K q i 0) ≤ exp (-(e * c)) ∧
      Valued.v (q ^ ((i : ℤ) ^ 2 - i) * kf_K q i 1) ≤ exp (-(e * c))) ∧
    (6 * c ≤ 2 * (i : ℤ) ^ 2 - 4 * i - 1 →
      Valued.v (q ^ ((i : ℤ) ^ 2) * kf_Ko q i 0) ≤ exp (-(e * c)) ∧
      Valued.v (q ^ ((i : ℤ) ^ 2) * kf_Ko q i 1) ≤ exp (-(e * c))) := by
  refine ⟨fun hc ↦ ⟨?_, ?_⟩, fun hc ↦ ⟨?_, ?_⟩⟩ <;>
    refine kf_v_P hB _ _ _ c fun a d ↦ ?_ <;> unfold kf_E
  · nlinarith [sq_nonneg (2 * (a : ℤ) - d), sq_nonneg (3 * (d : ℤ) - 2 * i)]
  · nlinarith [sq_nonneg (2 * (a : ℤ) - d), sq_nonneg (3 * (d : ℤ) - 2 * i)]
  · nlinarith [sq_nonneg (2 * (a : ℤ) - d), sq_nonneg (3 * (d : ℤ) - 2 * i - 1)]
  · nlinarith [sq_nonneg (2 * (a : ℤ) - d), sq_nonneg (3 * (d : ℤ) - 2 * i - 1)]

end MockTheta.K4
