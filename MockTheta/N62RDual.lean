module

public import MockTheta.N21Z
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The dual series near `p = 0`

For `|p| ≤ ½`, with `W(p) = 𝒲(1; p)`, `W₃(p) = 𝒲(p²; p)` (`n21_W`) and `F_a`, `F_b`
(`n21_Fa`, `n21_Fb`):

* `n62_r_poch_le`, `n62_r_poch_ge`: `1/3 ≤ |(p; p²)_k| ≤ 2`;
* `n62_r_W_one`: `|W(p) − 1| ≤ 3|p|²`;
* `n62_r_W3`: `|W₃(p)| ≤ 3`;
* `n62_r_Fb`: `|F_b(p) − 1| ≤ 6|p|`;
* `n62_r_Fa`: `|F_a(p) − p| ≤ 6|p|²`.

These are the facts `W(p) → 1`, `p·W₃(p) → 0`, `F_b(p) → 1`, `F_a(p) = p(1 + O(p))` used in the
proof of v28 Theorem 19 (`|p| = e^{−2π²·sin ε/|t|} → 0` on the rays `arg x = ε`).
-/

@[expose] public section

open Complex Finset
open scoped QTheory
open QSeries.Analytic

noncomputable section

namespace MockTheta.N62

open MockTheta.N21

lemma n62_r_exp_two_thirds : Real.exp (2 / 3) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (2 / 3)
  have h1 := Real.exp_pos 1
  nlinarith [sq_nonneg (Real.exp (2 / 3) - 2), sq_nonneg (Real.exp (2 / 3))]

/-- `|(p; p²)_k| ≤ 2` for `|p| ≤ ½`. -/
lemma n62_r_poch_le {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) (k : ℕ) : ‖(p; p ^ 2)_k‖ ≤ 2 := by
  have hp2 : ‖p ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg p]
  refine (norm_qPochhammer_le p (by linarith) k).trans ((Real.exp_le_exp.2 ?_).trans
    n62_r_exp_two_thirds)
  rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (p ^ 2), norm_nonneg p]

/-- `Π(1 − aⱼ) ≥ 1 − Σ aⱼ` for `0 ≤ aⱼ ≤ 1`. -/
lemma n62_r_prod_ge (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (n : ℕ) :
    1 - ∑ j ∈ range n, a j ≤ ∏ j ∈ range n, (1 - a j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    have hP : 0 ≤ ∏ j ∈ range n, (1 - a j) :=
      prod_nonneg fun j _ ↦ by linarith [h1 j]
    have hP1 : ∏ j ∈ range n, (1 - a j) ≤ 1 :=
      prod_le_one₀ (fun j _ ↦ by linarith [h1 j]) fun j _ ↦ by linarith [h0 j]
    nlinarith [h0 n, h1 n]

/-- `|(p; p²)_k| ≥ 1/3` for `|p| ≤ ½`. -/
lemma n62_r_poch_ge {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) (k : ℕ) : 1 / 3 ≤ ‖(p; p ^ 2)_k‖ := by
  set r := ‖p‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg p
  rw [qPochhammer, norm_prod]
  have hle : ∀ j ∈ range k, 1 - r ^ (2 * j + 1) ≤ ‖1 - p * (p ^ 2) ^ j‖ := fun j _ ↦ by
    have := norm_sub_norm_le (1 : ℂ) (p * (p ^ 2) ^ j)
    rw [norm_one, norm_mul, norm_pow, norm_pow, ← hr] at this
    calc 1 - r ^ (2 * j + 1) = 1 - r * (r ^ 2) ^ j := by ring
      _ ≤ _ := this
  have hpos : ∀ j ∈ range k, 0 ≤ 1 - r ^ (2 * j + 1) := fun j _ ↦ by
    have : r ^ (2 * j + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
    linarith
  refine le_trans ?_ (prod_le_prod₀ hpos hle)
  refine le_trans ?_ (n62_r_prod_ge (fun j ↦ r ^ (2 * j + 1)) (fun j ↦ by positivity)
    (fun j ↦ pow_le_one₀ hr0 (by linarith)) k)
  have hsum : ∑ j ∈ range k, r ^ (2 * j + 1) ≤ 2 / 3 := by
    have hg : ∑ j ∈ range k, r ^ (2 * j + 1) = r * ∑ j ∈ range k, (r ^ 2) ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
    rw [hg]
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hgs : ∑ j ∈ range k, (r ^ 2) ^ j ≤ 1 / (1 - r ^ 2) := by
      rw [one_div, ← tsum_geometric_of_lt_one (sq_nonneg r) (by linarith)]
      exact (summable_geometric_of_lt_one (sq_nonneg r) (by linarith)).sum_le_tsum _
        (fun _ _ ↦ by positivity)
    have : 1 / (1 - r ^ 2) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    calc r * ∑ j ∈ range k, (r ^ 2) ^ j ≤ (1 / 2) * (4 / 3) := by
          refine mul_le_mul hp (hgs.trans this) (sum_nonneg fun _ _ ↦ by positivity)
            (by norm_num)
      _ = 2 / 3 := by norm_num
  linarith

/-- A geometric tail bound: if `‖f k‖ ≤ C·(1/4)^k·s` then `f` is summable with
`‖Σ f‖ ≤ (4/3)·C·s`. -/
lemma n62_r_geom {f : ℕ → ℂ} {C s : ℝ} (_hC : 0 ≤ C) (_hs : 0 ≤ s)
    (h : ∀ k, ‖f k‖ ≤ C * (1 / 4) ^ k * s) : Summable f ∧ ‖∑' k, f k‖ ≤ 4 / 3 * C * s := by
  have hg : Summable (fun k : ℕ ↦ C * (1 / 4 : ℝ) ^ k * s) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C).mul_right s
  have hf : Summable f := Summable.of_norm_bounded hg h
  refine ⟨hf, (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hg h |>.norm)).trans ?_⟩
  refine (hf.norm.tsum_le_tsum h hg).trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma n62_r_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {m n : ℕ} (hmn : m ≤ n) :
    r ^ n ≤ r ^ m := pow_le_pow_of_le_one hr0 (by linarith) hmn

/-- `|W(p) − 1| ≤ 3|p|²` for `|p| ≤ ½`. -/
lemma n62_r_W_one {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) : ‖n21_W p 1 - 1‖ ≤ 3 * ‖p‖ ^ 2 := by
  set r := ‖p‖
  have hr0 : 0 ≤ r := norm_nonneg p
  set f : ℕ → ℂ := fun k ↦ (-1) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k with hf
  have hb : ∀ k, ‖f (k + 1)‖ ≤ 2 * (1 / 4) ^ k * r ^ 2 := fun k ↦ by
    simp only [f, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 : r ^ ((k + 1) ^ 2 + (k + 1)) ≤ r ^ (2 * k + 2) :=
      n62_r_pow_le hr0 hp (by nlinarith)
    have h2 : r ^ (2 * k + 2) ≤ (1 / 4) ^ k * r ^ 2 := by
      rw [pow_add, pow_mul]; gcongr; nlinarith
    have h3 := n62_r_poch_le hp (k + 1)
    calc r ^ ((k + 1) ^ 2 + (k + 1)) * ‖(p; p ^ 2)_(k + 1)‖ ≤ ((1 / 4) ^ k * r ^ 2) * 2 :=
          mul_le_mul (h1.trans h2) h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨hs, hn⟩ := n62_r_geom (by norm_num) (sq_nonneg r) hb
  have hsum : Summable f := (summable_nat_add_iff 1).1 hs
  have e : n21_W p 1 = f 0 + ∑' k, f (k + 1) := by
    rw [n21_W]; exact hsum.tsum_eq_zero_add
  have h0 : f 0 = 1 := by simp [f, qPochhammer]
  rw [e, h0, add_sub_cancel_left]
  nlinarith [sq_nonneg r]

/-- `|W₃(p)| ≤ 3` for `|p| ≤ ½`. -/
lemma n62_r_W3 {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) : ‖n21_W p (p ^ 2)‖ ≤ 3 := by
  set r := ‖p‖
  have hr0 : 0 ≤ r := norm_nonneg p
  have hb : ∀ k, ‖(-(p ^ 2)) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k‖ ≤ 2 * (1 / 4) ^ k * 1 :=
    fun k ↦ by
    simp only [norm_mul, norm_pow, norm_neg]
    have h1 : r ^ (k ^ 2 + k) ≤ 1 := pow_le_one₀ hr0 (by linarith)
    have h2 : (r ^ 2) ^ k ≤ (1 / 4) ^ k := by gcongr; nlinarith
    have h3 := n62_r_poch_le hp k
    calc (r ^ 2) ^ k * r ^ (k ^ 2 + k) * ‖(p; p ^ 2)_k‖ ≤ (1 / 4) ^ k * 1 * 2 :=
          mul_le_mul (mul_le_mul h2 h1 (by positivity) (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  obtain ⟨-, hn⟩ := n62_r_geom (by norm_num) zero_le_one hb
  rw [n21_W]; linarith

lemma n62_r_term_div {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) (m k : ℕ) :
    ‖p ^ m / (p; p ^ 2)_k‖ ≤ 3 * ‖p‖ ^ m := by
  have h := n62_r_poch_ge hp k
  rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
  have : 0 ≤ ‖p‖ ^ m := by positivity
  nlinarith

/-- `|F_b(p) − 1| ≤ 6|p|` for `|p| ≤ ½`. -/
lemma n62_r_Fb {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) : ‖n21_Fb p - 1‖ ≤ 6 * ‖p‖ := by
  set r := ‖p‖
  have hr0 : 0 ≤ r := norm_nonneg p
  set f : ℕ → ℂ := fun k ↦ p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_(k + 1) with hf
  have hb : ∀ k, ‖f (k + 1)‖ ≤ 3 * (1 / 4) ^ k * r := fun k ↦ by
    refine (n62_r_term_div hp _ _).trans ?_
    have h1 : r ^ (2 * (k + 1) ^ 2 + (k + 1)) ≤ r ^ (2 * k + 1) :=
      n62_r_pow_le hr0 hp (by nlinarith)
    have h2 : r ^ (2 * k + 1) ≤ (1 / 4) ^ k * r := by
      rw [pow_add, pow_mul, pow_one]; gcongr; nlinarith
    nlinarith
  obtain ⟨hs, hn⟩ := n62_r_geom (by norm_num) hr0 hb
  have hsum : Summable f := (summable_nat_add_iff 1).1 hs
  have e : n21_Fb p = f 0 + ∑' k, f (k + 1) := by rw [n21_Fb]; exact hsum.tsum_eq_zero_add
  have h0 : f 0 = 1 / (1 - p) := by simp [f, qPochhammer]
  have hp1 : 1 - p ≠ 0 := fun h ↦ by
    have h1 : p = 1 := by linear_combination -h
    have : r = 1 := by simp [r, h1]
    linarith
  have h0' : ‖f 0 - 1‖ ≤ 2 * r := by
    rw [h0, show (1 : ℂ) / (1 - p) - 1 = p / (1 - p) by field_simp; ring, norm_div]
    have : 1 / 2 ≤ ‖1 - p‖ := by
      have := norm_sub_norm_le (1 : ℂ) p; rw [norm_one] at this; linarith
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [e, show f 0 + ∑' k, f (k + 1) - 1 = (f 0 - 1) + ∑' k, f (k + 1) by ring]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- `|F_a(p) − p| ≤ 6|p|²` for `|p| ≤ ½`. -/
lemma n62_r_Fa {p : ℂ} (hp : ‖p‖ ≤ 1 / 2) : ‖n21_Fa p - p‖ ≤ 6 * ‖p‖ ^ 2 := by
  set r := ‖p‖
  have hr0 : 0 ≤ r := norm_nonneg p
  set f : ℕ → ℂ := fun k ↦ p ^ (2 * k ^ 2 + 3 * k + 1) / (p; p ^ 2)_(k + 1) with hf
  have hb : ∀ k, ‖f (k + 1)‖ ≤ 3 * (1 / 4) ^ k * r ^ 2 := fun k ↦ by
    refine (n62_r_term_div hp _ _).trans ?_
    have h1 : r ^ (2 * (k + 1) ^ 2 + 3 * (k + 1) + 1) ≤ r ^ (2 * k + 2) :=
      n62_r_pow_le hr0 hp (by nlinarith)
    have h2 : r ^ (2 * k + 2) ≤ (1 / 4) ^ k * r ^ 2 := by
      rw [pow_add, pow_mul]; gcongr; nlinarith
    nlinarith
  obtain ⟨hs, hn⟩ := n62_r_geom (by norm_num) (sq_nonneg r) hb
  have hsum : Summable f := (summable_nat_add_iff 1).1 hs
  have e : n21_Fa p = f 0 + ∑' k, f (k + 1) := by rw [n21_Fa]; exact hsum.tsum_eq_zero_add
  have h0 : f 0 = p / (1 - p) := by simp [f, qPochhammer]
  have hp1 : 1 - p ≠ 0 := fun h ↦ by
    have h1 : p = 1 := by linear_combination -h
    have : r = 1 := by simp [r, h1]
    linarith
  have h0' : ‖f 0 - p‖ ≤ 2 * r ^ 2 := by
    rw [h0, show p / (1 - p) - p = p ^ 2 / (1 - p) by field_simp; ring, norm_div, norm_pow]
    have : 1 / 2 ≤ ‖1 - p‖ := by
      have := norm_sub_norm_le (1 : ℂ) p; rw [norm_one] at this; linarith
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg r]
  rw [e, show f 0 + ∑' k, f (k + 1) - p = (f 0 - p) + ∑' k, f (k + 1) by ring]
  refine (norm_add_le _ _).trans ?_
  linarith

end MockTheta.N62
