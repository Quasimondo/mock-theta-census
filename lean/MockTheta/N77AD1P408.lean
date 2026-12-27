module

public import MockTheta.N77AC2P405c
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# v288 Lemma P408: the universal series `H`, `g₂` and the overpartition-rank companion outside
the unit disc

For a base `p ∈ ℂ` (used at `p = q` inside and at `p = q⁻¹` outside the disc, `0 < |q| < 1`):

* `H(x; p) = Σ_n p^{n(n−1)/2}(−p; p)_n/((xp; p)_n(p/x; p)_n)` (`n77_ad1_H`),
* `O₂(x; p) = Σ_n (−1; p)_n p^{n(n+1)/2}/((xp; p)_n(p/x; p)_n)` (`n77_ad1_O2`),
* `g₂,₁(x; p) = Σ_n (−p; p)_n p^{n(n+1)/2}/((x; p)_{n+1}(p/x; p)_{n+1})` (`n77_ad1_g21`),
* `g₂,₂ = (1 + x)/(2x(1 − x))·O₂ − 1/(2x)`, `H⁽²⁾ = (1 + x)²/(2x)·O₂ − (1 − x)²/(2x)`,
* `P(x; q) = (−q; q)_∞/((xq; q)_∞(q/x; q)_∞)` (`n77_ad1_Pr`).

The proofs are two termwise telescoping identities valid for every base (`n77_ad1_tele1`,
`n77_ad1_tele2`); inside the disc the boundary terms tend to `0`, outside to `−x·P` and `P`.
In particular the identity `H⁽²⁾ = H` inside the disc is proved here directly (the text quotes it
from BFR Theorem 4.1), and with the telescoping identity of `v2` §1 (`n77_ad1_H_eq_in`) it gives
BFR Theorem 4.1, `g₂,₁ = g₂,₂` (`n77_ad1_g21_eq_g22`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic.RogersFineZero QSeries.Analytic

/-! ### Definitions -/

/-- The terms `p^{n(n−1)/2}(−p; p)_n/((xp; p)_n(p/x; p)_n)` of `H(x; p)`. -/
def n77_ad1_Ht (x p : ℂ) (n : ℕ) : ℂ :=
  p ^ n.choose 2 * (-p; p)_n / ((x * p; p)_n * (p / x; p)_n)

/-- The universal series `H(x; p)` of `formulas.md` §7. -/
def n77_ad1_H (x p : ℂ) : ℂ := ∑' n : ℕ, n77_ad1_Ht x p n

/-- The terms `(−1; p)_n p^{n(n+1)/2}/((xp; p)_n(p/x; p)_n)` of `O₂(x; p)`. -/
def n77_ad1_Ot (x p : ℂ) (n : ℕ) : ℂ :=
  (-1; p)_n * p ^ (n + 1).choose 2 / ((x * p; p)_n * (p / x; p)_n)

/-- The overpartition rank function `O₂(x; p)`. -/
def n77_ad1_O2 (x p : ℂ) : ℂ := ∑' n : ℕ, n77_ad1_Ot x p n

/-- The terms `(−p; p)_n p^{n(n+1)/2}/((x; p)_{n+1}(p/x; p)_{n+1})` of `g₂,₁(x; p)`. -/
def n77_ad1_gt (x p : ℂ) (n : ℕ) : ℂ :=
  (-p; p)_n * p ^ (n + 1).choose 2 / ((x; p)_(n + 1) * (p / x; p)_(n + 1))

/-- The universal mock theta function `g₂,₁(x; p) = g₂(x; p)`. -/
def n77_ad1_g21 (x p : ℂ) : ℂ := ∑' n : ℕ, n77_ad1_gt x p n

/-- `g₂,₂(x; p) = (1 + x)/(2x(1 − x))·O₂(x; p) − 1/(2x)`. -/
def n77_ad1_g22 (x p : ℂ) : ℂ := (1 + x) / (2 * x * (1 - x)) * n77_ad1_O2 x p - 1 / (2 * x)

/-- The companion `H⁽²⁾(x; p) = (1 + x)²/(2x)·O₂(x; p) − (1 − x)²/(2x)`. -/
def n77_ad1_H2 (x p : ℂ) : ℂ := (1 + x) ^ 2 / (2 * x) * n77_ad1_O2 x p - (1 - x) ^ 2 / (2 * x)

/-- The product `(−q; q)_∞/((xq; q)_∞(q/x; q)_∞)`. -/
def n77_ad1_Pr (x q : ℂ) : ℂ := (-q; q)_∞ / ((x * q; q)_∞ * (q / x; q)_∞)

/-- The terms `qⁿ(−q; q)_n/((xq; q)_n(q/x; q)_n)` of `H(x; 1/q)`. -/
def n77_ad1_Hot (x q : ℂ) (n : ℕ) : ℂ := q ^ n * (-q; q)_n / ((x * q; q)_n * (q / x; q)_n)

/-- The terms `qⁿ(−1; q)_n/((xq; q)_n(q/x; q)_n)` of `O₂(x; 1/q)`. -/
def n77_ad1_Oot (x q : ℂ) (n : ℕ) : ℂ := q ^ n * (-1; q)_n / ((x * q; q)_n * (q / x; q)_n)

/-- The terms `q^{n+1}(−q; q)_n/((x⁻¹; q)_{n+1}(xq; q)_{n+1})` of `g₂,₁(x; 1/q)`. -/
def n77_ad1_got (x q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n + 1) * (-q; q)_n / ((x⁻¹; q)_(n + 1) * (x * q; q)_(n + 1))

/-! ### Nonvanishing -/

lemma n77_ad1_mul_zpow_ne {x q : ℂ} (hx : ∀ k : ℤ, x ≠ q ^ k) (m : ℤ) :
    x * q ^ m ≠ 1 := by
  intro h
  apply hx (-m)
  rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h

lemma n77_ad1_zpow_div_ne {x q : ℂ} (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) (m : ℤ) :
    q ^ m / x ≠ 1 := by
  intro h
  rw [div_eq_one_iff_eq hx0] at h
  exact hx m h.symm

lemma n77_ad1_pow_inv (q : ℂ) (i : ℕ) : q⁻¹ ^ i = q ^ (-(i : ℤ)) := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- The four Pochhammer families in the denominators do not vanish, for `p = q` and
`p = q⁻¹`. -/
lemma n77_ad1_poch_nes {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) :
    (∀ n, (x * q; q)_n ≠ 0) ∧ (∀ n, (q / x; q)_n ≠ 0) ∧ (∀ n, (x; q)_n ≠ 0) ∧
      (∀ n, (x * q⁻¹; q⁻¹)_n ≠ 0) ∧ (∀ n, (q⁻¹ / x; q⁻¹)_n ≠ 0) ∧ (∀ n, (x; q⁻¹)_n ≠ 0) ∧
      (∀ n, (x⁻¹; q)_n ≠ 0) := by
  refine ⟨fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n, fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n,
    fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n, fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n,
    fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n, fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n,
    fun n ↦ n77_ac2_poch_ne (fun k h ↦ ?_) n⟩
  · apply n77_ad1_mul_zpow_ne hx ((k : ℤ) + 1)
    rw [zpow_add_one₀ hq0, zpow_natCast, ← h]; ring
  · apply n77_ad1_zpow_div_ne hx0 hx ((k : ℤ) + 1)
    rw [zpow_add_one₀ hq0, zpow_natCast, ← h]; ring
  · apply n77_ad1_mul_zpow_ne hx (k : ℤ)
    rw [zpow_natCast, ← h]
  · apply n77_ad1_mul_zpow_ne hx (-(k : ℤ) - 1)
    rw [← h, n77_ad1_pow_inv, zpow_sub₀ hq0, zpow_one]; field_simp
  · apply n77_ad1_zpow_div_ne hx0 hx (-(k : ℤ) - 1)
    rw [← h, n77_ad1_pow_inv, zpow_sub₀ hq0, zpow_one]; field_simp
  · apply n77_ad1_mul_zpow_ne hx (-(k : ℤ))
    rw [← h, n77_ad1_pow_inv]
  · apply n77_ad1_zpow_div_ne hx0 hx (k : ℤ)
    rw [← h, zpow_natCast]; field_simp

/-! ### Inverting the base -/

lemma n77_ad1_Ht_inv {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) (n : ℕ) :
    n77_ad1_Ht x q⁻¹ n = n77_ad1_Hot x q n := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  have e1 : -q⁻¹ = (-q)⁻¹ := by rw [inv_neg]
  have e2 : x * q⁻¹ = (q / x)⁻¹ := by rw [inv_div]; ring
  have e3 : q⁻¹ / x = (x * q)⁻¹ := by rw [mul_inv]; ring
  have hqx : q / x ≠ 0 := div_ne_zero hq0 hx0
  rw [n77_ad1_Ht, n77_ad1_Hot, e1, e2, e3, n77_ac2_poch_inv_eq (neg_ne_zero.mpr hq0) hq0,
    n77_ac2_poch_inv_eq hqx hq0, n77_ac2_poch_inv_eq (mul_ne_zero hx0 hq0) hq0]
  have := h1 n; have := h2 n
  rw [neg_pow q n, div_pow, mul_pow, inv_pow]
  rcases Nat.even_or_odd n with h | h <;> simp only [h.neg_one_pow] <;> field_simp

lemma n77_ad1_Ot_inv {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) (n : ℕ) :
    n77_ad1_Ot x q⁻¹ n = n77_ad1_Oot x q n := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  have e1 : (-1 : ℂ) = (-1)⁻¹ := by norm_num
  have e2 : x * q⁻¹ = (q / x)⁻¹ := by rw [inv_div]; ring
  have e3 : q⁻¹ / x = (x * q)⁻¹ := by rw [mul_inv]; ring
  have hqx : q / x ≠ 0 := div_ne_zero hq0 hx0
  have hc : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  rw [n77_ad1_Ot, n77_ad1_Oot, e2, e3, n77_ac2_poch_inv_eq hqx hq0,
    n77_ac2_poch_inv_eq (mul_ne_zero hx0 hq0) hq0]
  conv_lhs => rw [e1, n77_ac2_poch_inv_eq (by norm_num) hq0]
  have := h1 n; have := h2 n
  rw [hc, pow_add, div_pow, mul_pow, inv_pow, inv_pow]
  rcases Nat.even_or_odd n with h | h <;> simp only [h.neg_one_pow] <;> field_simp <;>
    rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]

lemma n77_ad1_gt_inv {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) (n : ℕ) :
    n77_ad1_gt x q⁻¹ n = n77_ad1_got x q n := by
  obtain ⟨h1, -, -, -, -, -, h7⟩ := n77_ad1_poch_nes hq0 hx0 hx
  have e1 : -q⁻¹ = (-q)⁻¹ := by rw [inv_neg]
  have e2 : x = x⁻¹⁻¹ := (inv_inv x).symm
  have e3 : q⁻¹ / x = (x * q)⁻¹ := by rw [mul_inv]; ring
  have hc : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  rw [n77_ad1_gt, n77_ad1_got, e1, e3, n77_ac2_poch_inv_eq (neg_ne_zero.mpr hq0) hq0,
    n77_ac2_poch_inv_eq (mul_ne_zero hx0 hq0) hq0]
  conv_lhs => rw [e2, n77_ac2_poch_inv_eq (inv_ne_zero hx0) hq0]
  have := h1 (n + 1); have := h7 (n + 1)
  rw [hc, neg_pow q n, mul_pow, pow_add, pow_succ, inv_pow, inv_pow, inv_pow, inv_inv]
  rcases Nat.even_or_odd n with h | h <;> simp only [h.neg_one_pow] <;> field_simp <;> ring

/-! ### The two telescoping identities (any base `p`) -/

/-- The boundary terms `pⁿ·H-term = p^{n(n+1)/2}(−p; p)_n/((xp; p)_n(p/x; p)_n)`. -/
def n77_ad1_bt (x p : ℂ) (n : ℕ) : ℂ := p ^ n * n77_ad1_Ht x p n

/-- `v2` §1, termwise: `U_n − U_{n+1} = h_n − (1 − x²)t_n` with `U_n = (1 − xpⁿ)h_n`. -/
lemma n77_ad1_tele1 {x p : ℂ} (n : ℕ) (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0)
    (hD : (x * p; p)_(n + 1) ≠ 0) (hE : (p / x; p)_(n + 1) ≠ 0) :
    (1 - x * p ^ n) * n77_ad1_Ht x p n - (1 - x * p ^ (n + 1)) * n77_ad1_Ht x p (n + 1) =
      n77_ad1_Ht x p n - (1 - x ^ 2) * n77_ad1_gt x p n := by
  have hc : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  rw [qPochhammer_succ'] at hD hE
  obtain ⟨hD0, hD1⟩ := mul_ne_zero_iff.mp hD
  obtain ⟨hE0, hE1⟩ := mul_ne_zero_iff.mp hE
  rw [n77_ad1_Ht, n77_ad1_Ht, n77_ad1_gt, show (x; p)_(n + 1) = (1 - x) * (x * p; p)_n from
    qPochhammer_succ, qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', hc, pow_add,
    pow_succ]
  generalize hA : 1 - x * p * p ^ n = A at hD1 ⊢
  generalize hB : 1 - p / x * p ^ n = B at hE1 ⊢
  field_simp
  subst hA hB
  field_simp
  ring

/-- The second telescoping identity: `b_{n+1} − b_n = (1 + x)²/(2x)·O-term_{n+1} − H-term_{n+1}`. -/
lemma n77_ad1_tele2 {x p : ℂ} (n : ℕ) (hx0 : x ≠ 0)
    (hD : (x * p; p)_(n + 1) ≠ 0) (hE : (p / x; p)_(n + 1) ≠ 0) :
    n77_ad1_bt x p (n + 1) - n77_ad1_bt x p n =
      (1 + x) ^ 2 / (2 * x) * n77_ad1_Ot x p (n + 1) - n77_ad1_Ht x p (n + 1) := by
  have hc : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  have hc2 : (n + 1 + 1).choose 2 = n.choose 2 + n + (n + 1) := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, hc]; omega
  rw [qPochhammer_succ'] at hD hE
  obtain ⟨hD0, hD1⟩ := mul_ne_zero_iff.mp hD
  obtain ⟨hE0, hE1⟩ := mul_ne_zero_iff.mp hE
  have h2 : (-1; p)_(n + 1) = 2 * (-p; p)_n := by
    rw [qPochhammer_succ]; norm_num
  rw [n77_ad1_bt, n77_ad1_bt, n77_ad1_Ht, n77_ad1_Ht, n77_ad1_Ot, h2, qPochhammer_succ',
    qPochhammer_succ', qPochhammer_succ', hc, hc2, pow_add, pow_add, pow_succ]
  generalize hA : 1 - x * p * p ^ n = A at hD1 ⊢
  generalize hB : 1 - p / x * p ^ n = B at hE1 ⊢
  field_simp
  subst hA hB
  field_simp
  ring

lemma n77_ad1_tsum_tele {f u : ℕ → ℂ} {L : ℂ} (hs : Summable f) (hf : ∀ n, f n = u n - u (n + 1))
    (hu : Tendsto u atTop (𝓝 L)) : ∑' n, f n = u 0 - L := by
  have h2 : Tendsto (fun N ↦ ∑ n ∈ range N, f n) atTop (𝓝 (u 0 - L)) := by
    have e : (fun N ↦ ∑ n ∈ range N, f n) = fun N ↦ u 0 - u N :=
      funext fun N ↦ by simp only [hf]; exact sum_range_sub' u N
    rw [e]; exact tendsto_const_nhds.sub hu
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat h2

/-! ### Bounds and convergence -/

lemma n77_ad1_inv_bdd2 {q a b : ℂ} (hq : ‖q‖ < 1) (ha : ∀ n, (a; q)_n ≠ 0)
    (hb : ∀ n, (b; q)_n ≠ 0) : ∃ C, 0 ≤ C ∧ ∀ n, ‖((a; q)_n * (b; q)_n)⁻¹‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := inv_bdd hq ha
  obtain ⟨C2, hC2⟩ := inv_bdd hq hb
  have h1 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have h2 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  refine ⟨C1 * C2, mul_nonneg h1 h2, fun n ↦ ?_⟩
  rw [mul_inv, norm_mul]
  exact mul_le_mul (hC1 n) (hC2 n) (norm_nonneg _) h1

lemma n77_ad1_summable_of {q : ℂ} (hq : ‖q‖ < 1) {f : ℕ → ℂ} {C : ℝ}
    (h : ∀ n, ‖f n‖ ≤ C * ‖q‖ ^ n) : Summable f :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left C) h

lemma n77_ad1_summable_of2 {q : ℂ} (hq : ‖q‖ < 1) {f : ℕ → ℂ} {C : ℝ}
    (h : ∀ n, ‖f n‖ ≤ C * ‖q‖ ^ n.choose 2) : Summable f := by
  have hs := (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq 1).mul_left C
  simp only [one_pow, mul_one] at hs
  exact Summable.of_norm_bounded hs h

lemma n77_ad1_pow_choose_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q‖ ^ (n + 1).choose 2 ≤ ‖q‖ ^ n.choose 2 :=
  pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.choose_le_choose 2 (Nat.le_succ n))

/-- Inside the disc all three series converge, and `U_N → 0`, `b_N → 0`. -/
lemma n77_ad1_conv_in {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    Summable (n77_ad1_Ht x q) ∧ Summable (n77_ad1_Ot x q) ∧ Summable (n77_ad1_gt x q) ∧
      Tendsto (fun n ↦ (1 - x * q ^ n) * n77_ad1_Ht x q n) atTop (𝓝 0) ∧
      Tendsto (n77_ad1_bt x q) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  obtain ⟨C, hC0, hC⟩ := n77_ad1_inv_bdd2 hq h1 h2
  obtain ⟨C', hC0', hC'⟩ := n77_ad1_inv_bdd2 hq h3 h2
  set E := Real.exp (‖-q‖ / (1 - ‖q‖))
  set E' := Real.exp (‖(-1 : ℂ)‖ / (1 - ‖q‖))
  have hE : ∀ n, ‖(-q; q)_n‖ ≤ E := fun n ↦ norm_qPochhammer_le (-q) hq n
  have hE' : ∀ n, ‖(-1; q)_n‖ ≤ E' := fun n ↦ norm_qPochhammer_le (-1) hq n
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hpc := n77_ad1_pow_choose_le hq
  have bH : ∀ n, ‖n77_ad1_Ht x q n‖ ≤ E * C * ‖q‖ ^ n.choose 2 := fun n ↦ by
    rw [n77_ad1_Ht, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc ‖q‖ ^ n.choose 2 * ‖(-q; q)_n‖ * ‖((x * q; q)_n * (q / x; q)_n)⁻¹‖
        ≤ ‖q‖ ^ n.choose 2 * E * C := by gcongr; exacts [hE n, hC n]
      _ = _ := by ring
  refine ⟨n77_ad1_summable_of2 hq bH, n77_ad1_summable_of2 hq (C := E' * C) fun n ↦ ?_,
    n77_ad1_summable_of2 hq (C := E * C') fun n ↦ ?_, ?_, ?_⟩
  · rw [n77_ad1_Ot, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc ‖(-1; q)_n‖ * ‖q‖ ^ (n + 1).choose 2 * ‖((x * q; q)_n * (q / x; q)_n)⁻¹‖
        ≤ E' * ‖q‖ ^ (n + 1).choose 2 * C := by gcongr; exacts [hE' n, hC n]
      _ ≤ E' * ‖q‖ ^ n.choose 2 * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpc n) (Real.exp_nonneg _)) hC0
      _ = _ := by ring
  · rw [n77_ad1_gt, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc ‖(-q; q)_n‖ * ‖q‖ ^ (n + 1).choose 2 * ‖((x; q)_(n + 1) * (q / x; q)_(n + 1))⁻¹‖
        ≤ E * ‖q‖ ^ (n + 1).choose 2 * C' := by gcongr; exacts [hE n, hC' (n + 1)]
      _ ≤ E * ‖q‖ ^ n.choose 2 * C' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpc n) hE0) hC0'
      _ = _ := by ring
  · have hb : Tendsto (fun n : ℕ ↦ E * C * ‖q‖ ^ n.choose 2) atTop (𝓝 0) := by
      simpa using ((n77_ad1_summable_of2 hq (C := 1) (f := fun n : ℕ ↦ (q ^ n.choose 2 : ℂ))
        fun n ↦ by simp).tendsto_atTop_zero.norm.const_mul (E * C))
    have hU : ∀ n, ‖1 - x * q ^ n‖ ≤ 1 + ‖x‖ := fun n ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hb.const_mul (1 + ‖x‖))
    rw [norm_mul]
    calc ‖1 - x * q ^ n‖ * ‖n77_ad1_Ht x q n‖ ≤ (1 + ‖x‖) * (E * C * ‖q‖ ^ n.choose 2) :=
          mul_le_mul (hU n) (bH n) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hb : Tendsto (fun n : ℕ ↦ E * C * ‖q‖ ^ n.choose 2) atTop (𝓝 0) := by
      simpa using ((n77_ad1_summable_of2 hq (C := 1) (f := fun n : ℕ ↦ (q ^ n.choose 2 : ℂ))
        fun n ↦ by simp).tendsto_atTop_zero.norm.const_mul (E * C))
    refine squeeze_zero_norm (fun n ↦ ?_) hb
    rw [n77_ad1_bt, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans (bH n)

lemma n77_ad1_Pr_ne {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) : (x * q; q)_∞ * (q / x; q)_∞ ≠ 0 := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  refine mul_ne_zero (qPochhammerInf_ne_zero _ hq fun i h ↦ h1 (i + 1) ?_)
    (qPochhammerInf_ne_zero _ hq fun i h ↦ h2 (i + 1) ?_) <;>
  rw [qPochhammer_succ', h, sub_self, mul_zero]

/-- Outside the disc all three series converge, `U_N → −x·P` and `b_N → P`. -/
lemma n77_ad1_conv_out {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    Summable (n77_ad1_Ht x q⁻¹) ∧ Summable (n77_ad1_Ot x q⁻¹) ∧ Summable (n77_ad1_gt x q⁻¹) ∧
      Tendsto (fun n ↦ (1 - x * q⁻¹ ^ n) * n77_ad1_Ht x q⁻¹ n) atTop
        (𝓝 (-x * n77_ad1_Pr x q)) ∧
      Tendsto (n77_ad1_bt x q⁻¹) atTop (𝓝 (n77_ad1_Pr x q)) := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := n77_ad1_poch_nes hq0 hx0 hx
  obtain ⟨C, hC0, hC⟩ := n77_ad1_inv_bdd2 hq h1 h2
  obtain ⟨C', hC0', hC'⟩ := n77_ad1_inv_bdd2 hq h7 h1
  set E := Real.exp (‖-q‖ / (1 - ‖q‖))
  set E' := Real.exp (‖(-1 : ℂ)‖ / (1 - ‖q‖))
  have hE : ∀ n, ‖(-q; q)_n‖ ≤ E := fun n ↦ norm_qPochhammer_le (-q) hq n
  have hE' : ∀ n, ‖(-1; q)_n‖ ≤ E' := fun n ↦ norm_qPochhammer_le (-1) hq n
  have hq1 : ‖q‖ ≤ 1 := hq.le
  have eH : n77_ad1_Ht x q⁻¹ = n77_ad1_Hot x q := funext (n77_ad1_Ht_inv hq0 hx0 hx)
  have eO : n77_ad1_Ot x q⁻¹ = n77_ad1_Oot x q := funext (n77_ad1_Ot_inv hq0 hx0 hx)
  have eg : n77_ad1_gt x q⁻¹ = n77_ad1_got x q := funext (n77_ad1_gt_inv hq0 hx0 hx)
  rw [eH, eO, eg]
  have hD : Tendsto (fun n ↦ (x * q; q)_n * (q / x; q)_n) atTop
      (𝓝 ((x * q; q)_∞ * (q / x; q)_∞)) :=
    (tendsto_qPochhammer_qPochhammerInf _ hq).mul (tendsto_qPochhammer_qPochhammerInf _ hq)
  have hN := tendsto_qPochhammer_qPochhammerInf (-q) hq
  have hPr := hN.div hD (n77_ad1_Pr_ne hq0 hq hx0 hx)
  refine ⟨n77_ad1_summable_of hq (C := E * C) fun n ↦ ?_,
    n77_ad1_summable_of hq (C := E' * C) fun n ↦ ?_,
    n77_ad1_summable_of hq (C := E * C') fun n ↦ ?_, ?_, ?_⟩
  · rw [n77_ad1_Hot, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc ‖q‖ ^ n * ‖(-q; q)_n‖ * ‖((x * q; q)_n * (q / x; q)_n)⁻¹‖ ≤ ‖q‖ ^ n * E * C := by
          gcongr; exacts [hE n, hC n]
      _ = _ := by ring
  · rw [n77_ad1_Oot, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc ‖q‖ ^ n * ‖(-1; q)_n‖ * ‖((x * q; q)_n * (q / x; q)_n)⁻¹‖ ≤ ‖q‖ ^ n * E' * C := by
          gcongr; exacts [hE' n, hC n]
      _ = _ := by ring
  · rw [n77_ad1_got, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, pow_succ]
    calc ‖q‖ ^ n * ‖q‖ * ‖(-q; q)_n‖ * ‖((x⁻¹; q)_(n + 1) * (x * q; q)_(n + 1))⁻¹‖
        ≤ ‖q‖ ^ n * 1 * E * C' := by gcongr; exacts [hE n, hC' (n + 1)]
      _ = _ := by ring
  · have hqn : Tendsto (fun n : ℕ ↦ q ^ n - x) atTop (𝓝 (0 - x)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).sub tendsto_const_nhds
    have e : ∀ n : ℕ, (1 - x * q⁻¹ ^ n) * n77_ad1_Hot x q n =
        (q ^ n - x) * ((-q; q)_n / ((x * q; q)_n * (q / x; q)_n)) := fun n ↦ by
      have : q ^ n ≠ 0 := pow_ne_zero _ hq0
      rw [n77_ad1_Hot, inv_pow]; field_simp
    simp_rw [e]
    have := hqn.mul hPr
    rwa [zero_sub, ← n77_ad1_Pr] at this
  · have e : ∀ n : ℕ, n77_ad1_bt x q⁻¹ n = (-q; q)_n / ((x * q; q)_n * (q / x; q)_n) :=
      fun n ↦ by
        have : q ^ n ≠ 0 := pow_ne_zero _ hq0
        rw [n77_ad1_bt, eH, n77_ad1_Hot, inv_pow]; field_simp
    rw [funext e]
    exact hPr

lemma n77_ad1_Ht_zero (x p : ℂ) : n77_ad1_Ht x p 0 = 1 := by simp [n77_ad1_Ht]

lemma n77_ad1_Ot_zero (x p : ℂ) : n77_ad1_Ot x p 0 = 1 := by simp [n77_ad1_Ot]

/-- The telescoping identity of `v2` §1 for a general base, with boundary limit `L`. -/
lemma n77_ad1_H_tele {x p L : ℂ} (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0)
    (hD : ∀ n, (x * p; p)_n ≠ 0) (hE : ∀ n, (p / x; p)_n ≠ 0)
    (sH : Summable (n77_ad1_Ht x p)) (sg : Summable (n77_ad1_gt x p))
    (hU : Tendsto (fun n ↦ (1 - x * p ^ n) * n77_ad1_Ht x p n) atTop (𝓝 L)) :
    n77_ad1_H x p = (1 - x ^ 2) * n77_ad1_g21 x p + (1 - x) - L := by
  have h := n77_ad1_tsum_tele (sH.sub (sg.mul_left (1 - x ^ 2)))
    (fun n ↦ (n77_ad1_tele1 n hx0 hx1 (hD _) (hE _)).symm) hU
  rw [Summable.tsum_sub sH (sg.mul_left _), tsum_mul_left, pow_zero, mul_one, n77_ad1_Ht_zero,
    mul_one] at h
  rw [n77_ad1_H, n77_ad1_g21]
  linear_combination h

/-- The second telescoping identity for a general base: `H⁽²⁾ = H + L`. -/
lemma n77_ad1_H2_tele {x p L : ℂ} (hx0 : x ≠ 0)
    (hD : ∀ n, (x * p; p)_n ≠ 0) (hE : ∀ n, (p / x; p)_n ≠ 0)
    (sH : Summable (n77_ad1_Ht x p)) (sO : Summable (n77_ad1_Ot x p))
    (hb : Tendsto (n77_ad1_bt x p) atTop (𝓝 L)) :
    n77_ad1_H2 x p = n77_ad1_H x p + L := by
  have sH1 := (summable_nat_add_iff 1).mpr sH
  have sO1 := (summable_nat_add_iff 1).mpr sO
  have h := n77_ad1_tsum_tele (u := n77_ad1_bt x p) (sH1.sub (sO1.mul_left ((1 + x) ^ 2 / (2 * x))))
    (fun n ↦ by have := n77_ad1_tele2 n hx0 (hD _) (hE _); linear_combination this) hb
  rw [Summable.tsum_sub sH1 (sO1.mul_left _), tsum_mul_left] at h
  have e1 := sH.tsum_eq_zero_add
  have e2 := sO.tsum_eq_zero_add
  rw [n77_ad1_Ht_zero] at e1
  rw [n77_ad1_Ot_zero] at e2
  have hb0 : n77_ad1_bt x p 0 = 1 := by rw [n77_ad1_bt, pow_zero, one_mul, n77_ad1_Ht_zero]
  rw [hb0] at h
  rw [n77_ad1_H2, n77_ad1_H, n77_ad1_O2, e1, e2]
  have hc : (1 + x) ^ 2 / (2 * x) - (1 - x) ^ 2 / (2 * x) = 2 := by
    field_simp; ring
  linear_combination hc - h

lemma n77_ad1_H2_g22 {x p : ℂ} (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) :
    n77_ad1_H2 x p = (1 - x ^ 2) * n77_ad1_g22 x p + 1 - x := by
  rw [n77_ad1_H2, n77_ad1_g22]
  field_simp
  ring

/-! ### Lemma P408 -/

/-- The telescoping identity of `v2` §1 inside the disc: `H(x; q) = (1 − x²)g₂(x; q) + 1 − x`
(`0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`). -/
theorem n77_ad1_H_eq_in {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    n77_ad1_H x q = (1 - x ^ 2) * n77_ad1_g21 x q + 1 - x := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  obtain ⟨sH, -, sg, hU, -⟩ := n77_ad1_conv_in hq0 hq hx0 hx
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx 0 (by rw [zpow_zero]; linear_combination -h)
  rw [n77_ad1_H_tele hx0 hx1 h1 h2 sH sg hU]; ring

/-- **v288 Lemma P408 (1)**: inside the disc `H⁽²⁾(x; q) = H(x; q)`, and
`H⁽²⁾ = (1 − x²)g₂,₂ + 1 − x`.
Scope: `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`. The text takes `H⁽²⁾ = H` from BFR Theorem 4.1; here
it is proved directly by the second telescoping identity of the proof of (2), whose boundary term
`q^{n(n+1)/2}(−q; q)_n/((xq; q)_n(q/x; q)_n)` tends to `0` inside the disc.
[formalises: v288 Lemma P408 (1)] -/
theorem n77_ad1_lemmaP408_one {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    n77_ad1_H2 x q = n77_ad1_H x q ∧ n77_ad1_H2 x q = (1 - x ^ 2) * n77_ad1_g22 x q + 1 - x := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  obtain ⟨sH, sO, -, -, hb⟩ := n77_ad1_conv_in hq0 hq hx0 hx
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx 0 (by rw [zpow_zero]; linear_combination -h)
  refine ⟨?_, n77_ad1_H2_g22 hx0 hx1⟩
  rw [n77_ad1_H2_tele hx0 h1 h2 sH sO hb, add_zero]

/-- BFR Theorem 4.1, `g₂,₁ = g₂,₂` inside the disc, as a consequence (`x ≠ −1`). -/
theorem n77_ad1_g21_eq_g22 {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (hxm : x ≠ -1) : n77_ad1_g21 x q = n77_ad1_g22 x q := by
  obtain ⟨e1, e2⟩ := n77_ad1_lemmaP408_one hq0 hq hx0 hx
  have e3 := n77_ad1_H_eq_in hq0 hq hx0 hx
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx 0 (by rw [zpow_zero]; linear_combination -h)
  have hx2 : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero hx1 fun h ↦ hxm (by linear_combination h)
  apply mul_left_cancel₀ hx2
  linear_combination e2 - e1 - e3

/-- `g₂,₂(−1; 1/q) − g₂,₁(−1; 1/q) = 1/(2(−q; q)_∞)`. -/
lemma n77_ad1_g_diff_neg_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : ∀ k : ℤ, (-1 : ℂ) ≠ q ^ k)
    (sg : Summable (n77_ad1_gt (-1) q⁻¹)) :
    n77_ad1_g22 (-1) q⁻¹ - n77_ad1_g21 (-1) q⁻¹ =
      (-q; q)_∞ / (((-1 : ℂ); q)_∞ * (q / -1; q)_∞) := by
  have hN : ∀ n, (-q; q)_n ≠ 0 := poch_tau_ne hq (by rwa [norm_neg])
  have hNi := qPochhammerInf_neg_self_ne_zero hq
  have eg : ∀ n, n77_ad1_gt (-1) q⁻¹ n =
      (2 * (-q; q)_n)⁻¹ - (2 * (-q; q)_(n + 1))⁻¹ := fun n ↦ by
    rw [n77_ad1_gt_inv hq0 (by norm_num) hx, n77_ad1_got, inv_neg, inv_one,
      show (-1 : ℂ) * q = -q by ring]
    have h2 : ((-1 : ℂ); q)_(n + 1) = 2 * (-q; q)_n := by rw [qPochhammer_succ]; norm_num
    have h3 := hN (n + 1)
    rw [qPochhammer_succ'] at h3
    obtain ⟨h30, h4⟩ := mul_ne_zero_iff.mp h3
    have h5 : 1 + q * q ^ n ≠ 0 := fun h ↦ h4 (by linear_combination h)
    rw [h2, qPochhammer_succ']
    field_simp
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by simpa using h5)]
    ring
  have hlim : Tendsto (fun n ↦ (2 * (-q; q)_n)⁻¹) atTop (𝓝 (2 * (-q; q)_∞)⁻¹) :=
    ((tendsto_qPochhammer_qPochhammerInf (-q) hq).const_mul 2).inv₀ (mul_ne_zero two_ne_zero hNi)
  have hsum := n77_ad1_tsum_tele sg eg hlim
  rw [qPochhammer_zero] at hsum
  rw [n77_ad1_g22, n77_ad1_g21, hsum, show q / -1 = -q by ring,
    qPochhammerInf_eq_one_sub_mul (-1 : ℂ) hq, show (-1 : ℂ) * q = -q by ring]
  field_simp
  ring

/-- **v288 Lemma P408 (2)**: under `q ↦ 1/q` the series of `H`, `O₂` and `g₂,₁` converge (also in
the form with the terms `qⁿ(−q; q)_n/((xq; q)_n(q/x; q)_n)`, `qⁿ(−1; q)_n/(…)` and
`q^{n+1}(−q; q)_n/((x⁻¹; q)_{n+1}(xq; q)_{n+1})`), and
`H(x; 1/q) = (1 − x²)g₂,₁(x; 1/q) + (1 − x) + x·P`, `H⁽²⁾(x; 1/q) − H(x; 1/q) = P`,
`g₂,₂(x; 1/q) − g₂,₁(x; 1/q) = (−q; q)_∞/((x; q)_∞(q/x; q)_∞)`, with
`P = (−q; q)_∞/((xq; q)_∞(q/x; q)_∞)`.
Scope: `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`, as in the text; `x = −1` is treated separately in the
last identity (the text divides by `1 + x`).
[formalises: v288 Lemma P408 (2)] -/
theorem n77_ad1_lemmaP408_two {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    HasSum (n77_ad1_Ht x q⁻¹) (n77_ad1_H x q⁻¹) ∧ HasSum (n77_ad1_Hot x q) (n77_ad1_H x q⁻¹) ∧
      HasSum (n77_ad1_Ot x q⁻¹) (n77_ad1_O2 x q⁻¹) ∧
      HasSum (n77_ad1_Oot x q) (n77_ad1_O2 x q⁻¹) ∧
      HasSum (n77_ad1_gt x q⁻¹) (n77_ad1_g21 x q⁻¹) ∧
      HasSum (n77_ad1_got x q) (n77_ad1_g21 x q⁻¹) ∧
      n77_ad1_H x q⁻¹ = (1 - x ^ 2) * n77_ad1_g21 x q⁻¹ + (1 - x) + x * n77_ad1_Pr x q ∧
      n77_ad1_H2 x q⁻¹ - n77_ad1_H x q⁻¹ = n77_ad1_Pr x q ∧
      n77_ad1_g22 x q⁻¹ - n77_ad1_g21 x q⁻¹ = (-q; q)_∞ / ((x; q)_∞ * (q / x; q)_∞) := by
  obtain ⟨-, -, -, h4, h5, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  obtain ⟨sH, sO, sg, hU, hb⟩ := n77_ad1_conv_out hq0 hq hx0 hx
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx 0 (by rw [zpow_zero]; linear_combination -h)
  have eH : n77_ad1_Ht x q⁻¹ = n77_ad1_Hot x q := funext (n77_ad1_Ht_inv hq0 hx0 hx)
  have eO : n77_ad1_Ot x q⁻¹ = n77_ad1_Oot x q := funext (n77_ad1_Ot_inv hq0 hx0 hx)
  have eg : n77_ad1_gt x q⁻¹ = n77_ad1_got x q := funext (n77_ad1_gt_inv hq0 hx0 hx)
  have t1 := n77_ad1_H_tele hx0 hx1 h4 h5 sH sg hU
  have t2 := n77_ad1_H2_tele hx0 h4 h5 sH sO hb
  have t3 := n77_ad1_H2_g22 (p := q⁻¹) hx0 hx1
  refine ⟨sH.hasSum, eH ▸ sH.hasSum, sO.hasSum, eO ▸ sO.hasSum, sg.hasSum, eg ▸ sg.hasSum,
    by rw [t1]; ring, by rw [t2]; ring, ?_⟩
  by_cases hxm : x = -1
  · subst hxm; exact n77_ad1_g_diff_neg_one hq0 hq hx sg
  have hx2 : 1 + x ≠ 0 := fun h ↦ hxm (by linear_combination h)
  have hPr := n77_ad1_Pr_ne hq0 hq hx0 hx
  rw [qPochhammerInf_eq_one_sub_mul x hq]
  have key : (1 - x ^ 2) * (n77_ad1_g22 x q⁻¹ - n77_ad1_g21 x q⁻¹) =
      (1 + x) * n77_ad1_Pr x q := by linear_combination t2 - t3 + t1
  rw [n77_ad1_Pr] at key
  rw [mul_assoc, eq_div_iff (mul_ne_zero hx1 hPr)]
  generalize (x * q; q)_∞ * (q / x; q)_∞ = D at key hPr ⊢
  apply mul_right_cancel₀ hx2
  linear_combination (norm := (field_simp; ring)) D * key

/-- **v288 Lemma P408** (both parts).
Scope: `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`; see `n77_ad1_lemmaP408_one`, `n77_ad1_lemmaP408_two`.
[formalises: v288 Lemma P408] -/
theorem n77_ad1_lemmaP408 {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    (n77_ad1_H2 x q = n77_ad1_H x q ∧ n77_ad1_H2 x q = (1 - x ^ 2) * n77_ad1_g22 x q + 1 - x) ∧
    (HasSum (n77_ad1_Ht x q⁻¹) (n77_ad1_H x q⁻¹) ∧ HasSum (n77_ad1_Hot x q) (n77_ad1_H x q⁻¹) ∧
      HasSum (n77_ad1_Ot x q⁻¹) (n77_ad1_O2 x q⁻¹) ∧
      HasSum (n77_ad1_Oot x q) (n77_ad1_O2 x q⁻¹) ∧
      HasSum (n77_ad1_gt x q⁻¹) (n77_ad1_g21 x q⁻¹) ∧
      HasSum (n77_ad1_got x q) (n77_ad1_g21 x q⁻¹) ∧
      n77_ad1_H x q⁻¹ = (1 - x ^ 2) * n77_ad1_g21 x q⁻¹ + (1 - x) + x * n77_ad1_Pr x q ∧
      n77_ad1_H2 x q⁻¹ - n77_ad1_H x q⁻¹ = n77_ad1_Pr x q ∧
      n77_ad1_g22 x q⁻¹ - n77_ad1_g21 x q⁻¹ = (-q; q)_∞ / ((x; q)_∞ * (q / x; q)_∞)) :=
  ⟨n77_ad1_lemmaP408_one hq0 hq hx0 hx, n77_ad1_lemmaP408_two hq0 hq hx0 hx⟩

end MockTheta.N77
