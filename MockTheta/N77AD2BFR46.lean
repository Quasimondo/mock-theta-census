module

public import MockTheta.N77AD1Thm335
import Mathlib.Tactic

/-!
# Bringmann–Folsom–Rhoades Theorem 4.2 `(4.6)`: `g₂(w; 1/q)` by partial theta functions

For `0 < |q| < 1`, `w ≠ 0`, `w ∉ q^ℤ`:
`g₂,₁(w; 1/q) = −w⁻²ψ₃(w; q) − w⁻¹ + S₄(w; q)` (`n77_ad2_bfr46`, the Prop `n77_ad1_BFR46`).

The proof is not BFR's (Andrews' transformation and the Rogers–Fine identity) but a functional
equation in `w`. Write `g(x) = g₂,₁(x; 1/q)`, `R(x)` for the right-hand side and `G = g − R`.

* `g(x/q) + x²g(x) = x(P(x) − 1)`, `P(x) = (−q; q)_∞/((xq; q)_∞(q/x; q)_∞)`, from the termwise
  telescoping identity `t_n(x/q) + x²t_n(x) = x(a_{n+1} − a_n)`, `a_n = (−q)_n/((xq)_n(q/x)_n)`
  (`n77_ad2_g_fe`);
* `ψ₃(qw) = −w⁻²ψ₃(w) − w⁻¹` and `ψ₄(w) − q³w³ψ₄(qw) = qw(1 − qw)` (index shifts), hence the
  same equation for `R` (`n77_ad2_R_fe`);
* so `G(w) = (−1)^N q^{N(N+1)} w^{2N} G(q^N w)` for all `N`, and `|G(q^N w)| ≤ K·A^N`
  (lower bounds for `((q^N w)⁻¹; q)_m` uniform in `m`), so `G(w) = 0`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic QSeries.Analytic.RogersFineZero

/-! ### The functional equation of `g₂,₁(x; 1/q)` -/

/-- `a_n = (−q; q)_n/((xq; q)_n(q/x; q)_n)`. -/
def n77_ad2_a (x q : ℂ) (n : ℕ) : ℂ := (-q; q)_n / ((x * q; q)_n * (q / x; q)_n)

lemma n77_ad2_notin_div {x q : ℂ} (hq0 : q ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) :
    ∀ k : ℤ, x / q ≠ q ^ k := fun k h ↦ hx (k + 1) (by
  rw [zpow_add_one₀ hq0, ← h]; field_simp)

lemma n77_ad2_notin_mul {x q : ℂ} (hq0 : q ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k) (N : ℕ) :
    ∀ k : ℤ, q ^ N * x ≠ q ^ k := fun k h ↦ hx (k - N) (by
  rw [zpow_sub₀ hq0, ← h, zpow_natCast]; field_simp)

lemma n77_ad2_got_tele {x q : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ q ^ k)
    (n : ℕ) :
    n77_ad1_got (x / q) q n + x ^ 2 * n77_ad1_got x q n =
      -x * n77_ad2_a x q n - -x * n77_ad2_a x q (n + 1) := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  have hx1 : 1 - x ≠ 0 := fun h ↦ hx 0 (by rw [zpow_zero]; linear_combination -h)
  have hx1' : x - 1 ≠ 0 := fun h ↦ hx1 (by linear_combination -h)
  have f1 : 1 - x * q * q ^ n ≠ 0 := by
    have := h1 (n + 1); rw [qPochhammer_succ'] at this; exact right_ne_zero_of_mul this
  have f2 : 1 - q / x * q ^ n ≠ 0 := by
    have := h2 (n + 1); rw [qPochhammer_succ'] at this; exact right_ne_zero_of_mul this
  have f2' : x - q * q ^ n ≠ 0 := by
    intro h; apply f2; field_simp; linear_combination h
  have f1' : 1 - q * q ^ n * x ≠ 0 := fun h ↦ f1 (by linear_combination h)
  have e1 : ((x / q)⁻¹; q)_(n + 1) = (q / x; q)_n * (1 - q / x * q ^ n) := by
    rw [inv_div, qPochhammer_succ']
  have e2 : (x / q * q; q)_(n + 1) = (1 - x) * (x * q; q)_n := by
    rw [div_mul_cancel₀ x hq0, qPochhammer_succ]
  have e3 : (x⁻¹; q)_(n + 1) = (1 - x⁻¹) * (q / x; q)_n := by
    rw [qPochhammer_succ, show x⁻¹ * q = q / x by ring]
  have e4 : (x * q; q)_(n + 1) = (x * q; q)_n * (1 - x * q * q ^ n) := qPochhammer_succ'
  have e5 : (q / x; q)_(n + 1) = (q / x; q)_n * (1 - q / x * q ^ n) := qPochhammer_succ'
  have e6 : (-q; q)_(n + 1) = (-q; q)_n * (1 - -q * q ^ n) := qPochhammer_succ'
  rw [n77_ad1_got, n77_ad1_got, n77_ad2_a, n77_ad2_a, e1, e2, e3, e4, e5, e6]
  have g1 := h1 n
  have g2 := h2 n
  generalize (x * q; q)_n = A at *
  generalize (q / x; q)_n = B at *
  generalize (-q; q)_n = C
  rw [show (1 : ℂ) - q / x * q ^ n = (x - q * q ^ n) / x by field_simp,
    show (1 : ℂ) - x⁻¹ = (x - 1) / x by field_simp]
  generalize hF : 1 - x * q * q ^ n = F at *
  generalize hE : x - q * q ^ n = E at *
  field_simp
  subst hF hE
  ring

/-- `g₂,₁(x/q; 1/q) + x²g₂,₁(x; 1/q) = x(P(x) − 1)`. -/
theorem n77_ad2_g_fe {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    n77_ad1_g21 (x / q) q⁻¹ + x ^ 2 * n77_ad1_g21 x q⁻¹ = x * (n77_ad1_Pr x q - 1) := by
  have hxq0 : x / q ≠ 0 := div_ne_zero hx0 hq0
  obtain ⟨-, -, -, -, -, s1, -⟩ := n77_ad1_lemmaP408_two hq0 hq hxq0 (n77_ad2_notin_div hq0 hx)
  obtain ⟨-, -, -, -, -, s2, -⟩ := n77_ad1_lemmaP408_two hq0 hq hx0 hx
  have hs := s1.add (s2.mul_left (x ^ 2))
  have hlim : Tendsto (fun n ↦ -x * n77_ad2_a x q n) atTop (𝓝 (-x * n77_ad1_Pr x q)) := by
    refine tendsto_const_nhds.mul ?_
    exact (tendsto_qPochhammer_qPochhammerInf _ hq).div
      ((tendsto_qPochhammer_qPochhammerInf _ hq).mul (tendsto_qPochhammer_qPochhammerInf _ hq))
      (n77_ad1_Pr_ne hq0 hq hx0 hx)
  have ht := n77_ad1_tsum_tele hs.summable (n77_ad2_got_tele hq0 hx0 hx) hlim
  rw [hs.tsum_eq] at ht
  rw [ht, n77_ad2_a]
  simp only [qPochhammer_zero]
  ring

/-! ### The functional equations of `ψ₃`, `ψ₄`, `S₄` -/

lemma n77_ad2_summable_psi3 (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (-1) ^ (n + 1) * w ^ (2 * n + 1) * q ^ (n ^ 2)) := by
  have hs := (summable_pow_choose_two_mul_pow_of_nonneg (sq_nonneg ‖q‖)
    (by nlinarith [norm_nonneg q]) (‖w‖ ^ 2 * ‖q‖)).mul_left ‖w‖
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  have e : n ^ 2 = 2 * n.choose 2 + n := by
    rw [Nat.choose_two_right]
    have : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [this]; cases n <;> simp; ring
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow, e,
    pow_add, pow_mul, mul_pow, pow_succ]
  apply le_of_eq; ring

lemma n77_ad2_psi3_shift (y : ℂ) {q : ℂ} (hy : y ≠ 0) (hq : ‖q‖ < 1) :
    n77_ad1_psi3 (q * y) q = -y⁻¹ ^ 2 * n77_ad1_psi3 y q - y⁻¹ := by
  have hs := n77_ad2_summable_psi3 y hq
  rw [n77_ad1_psi3, n77_ad1_psi3, hs.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  have e : ∀ n : ℕ, (-1) ^ (n + 1) * (q * y) ^ (2 * n + 1) * q ^ (n ^ 2) =
      -y⁻¹ ^ 2 * ((-1) ^ (n + 1 + 1) * y ^ (2 * (n + 1) + 1) * q ^ ((n + 1) ^ 2)) := by
    intro n
    rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by
      ring]
    field_simp
    ring
  rw [tsum_congr e]
  field_simp
  ring

lemma n77_ad2_pent_succ (n : ℕ) : n77_ad1_pent (n + 2) = n77_ad1_pent (n + 1) + (3 * n + 4) := by
  rw [n77_ad1_pent, n77_ad1_pent]
  have h : 3 * (n + 2) ^ 2 - (n + 2) = 3 * (n + 1) ^ 2 - (n + 1) + 2 * (3 * n + 4) := by
    have a1 : n + 2 ≤ 3 * (n + 2) ^ 2 := by nlinarith
    have a2 : n + 1 ≤ 3 * (n + 1) ^ 2 := by nlinarith
    zify [a1, a2]; ring
  rw [h, Nat.add_mul_div_left _ _ two_pos]

lemma n77_ad2_summable_psi4 (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ w ^ (3 * n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - w * q ^ (n + 1))) := by
  have hs := (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq
    (‖w‖ ^ 3 * ‖q‖)).mul_left (‖w‖ * (1 + ‖w‖))
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  have hp : n.choose 2 + n ≤ n77_ad1_pent (n + 1) := by
    rw [n77_ad1_pent, Nat.le_div_iff_mul_le two_pos, Nat.choose_two_right]
    have h2 : n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ _
    have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h4 : (n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
    zify [h4] at *
    nlinarith
  have hq1 : ‖q‖ ^ n77_ad1_pent (n + 1) ≤ ‖q‖ ^ (n.choose 2 + n) :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le hp
  have hb : ‖1 - w * q ^ (n + 1)‖ ≤ 1 + ‖w‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖w‖ ^ (3 * n + 1) * ‖q‖ ^ n77_ad1_pent (n + 1) * ‖1 - w * q ^ (n + 1)‖
      ≤ ‖w‖ ^ (3 * n + 1) * ‖q‖ ^ (n.choose 2 + n) * (1 + ‖w‖) := by gcongr
    _ = ‖w‖ * (1 + ‖w‖) * (‖q‖ ^ n.choose 2 * (‖w‖ ^ 3 * ‖q‖) ^ n) := by ring

lemma n77_ad2_psi4_fe (y : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    n77_ad1_psi4 y q - q ^ 3 * y ^ 3 * n77_ad1_psi4 (q * y) q = q * y * (1 - q * y) := by
  have hs := n77_ad2_summable_psi4 y hq
  rw [n77_ad1_psi4, n77_ad1_psi4, hs.tsum_eq_zero_add, ← tsum_mul_left]
  have e : ∀ n : ℕ, q ^ 3 * y ^ 3 * ((q * y) ^ (3 * n + 1) * q ^ n77_ad1_pent (n + 1) *
      (1 - q * y * q ^ (n + 1))) = y ^ (3 * (n + 1) + 1) * q ^ n77_ad1_pent (n + 1 + 1) *
      (1 - y * q ^ (n + 1 + 1)) := by
    intro n
    rw [n77_ad2_pent_succ]
    ring
  rw [tsum_congr e, show n77_ad1_pent (0 + 1) = 1 by decide]
  ring

lemma n77_ad2_S4_fe {y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    n77_ad1_S4 y q + q ^ 2 * y ^ 2 * n77_ad1_S4 (q * y) q = q * y * n77_ad1_Pr (q * y) q := by
  have hqy0 : q * y ≠ 0 := mul_ne_zero hq0 hy0
  have hqy := n77_ad2_notin_mul hq0 hy 1
  rw [pow_one] at hqy
  have hP := n77_ad1_Pr_ne hq0 hq hqy0 hqy
  have hyq : 1 - y * q ≠ 0 := fun h ↦ hy (-1) (by
    rw [zpow_neg_one]; exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h).symm)
  have hyq' : 1 - (q * y)⁻¹ ≠ 0 := fun h ↦ hy (-1) (by
    rw [zpow_neg_one]
    exact eq_inv_of_mul_eq_one_right (inv_eq_one.mp (sub_eq_zero.mp h).symm))
  have e1 : (y * q; q)_∞ = (1 - y * q) * (q * y * q; q)_∞ := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq]; ring_nf
  have e2 : ((q * y)⁻¹; q)_∞ = (1 - (q * y)⁻¹) * (q / (q * y); q)_∞ := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq, div_eq_inv_mul]
  have e3 : (y⁻¹; q)_∞ = (q / (q * y); q)_∞ := by
    rw [show q / (q * y) = y⁻¹ by field_simp]
  have hf := n77_ad2_psi4_fe y hq
  rw [n77_ad1_S4, n77_ad1_S4, n77_ad1_Pr, e1, e2, e3]
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hP
  generalize (q * y * q; q)_∞ = A at *
  generalize (q / (q * y); q)_∞ = B at *
  generalize n77_ad1_psi4 y q = P1 at *
  generalize n77_ad1_psi4 (q * y) q = P2 at *
  have hyq2 : q * y - 1 ≠ 0 := by
    intro h; apply hyq'; field_simp; linear_combination h
  rw [show (1 : ℂ) - (q * y)⁻¹ = (q * y - 1) / (q * y) by field_simp]
  generalize hD : 1 - y * q = D at *
  generalize hD2 : q * y - 1 = D2 at *
  field_simp
  have hD2' : D2 = -D := by rw [← hD, ← hD2]; ring
  subst hD2'
  rw [← hD]
  linear_combination (-(-q; q)_∞ * (1 - y * q)) * hf

/-! ### The difference `G = g − R` -/

/-- The right-hand side of `(4.6)`: `R(w) = −w⁻²ψ₃(w; q) − w⁻¹ + S₄(w; q)`. -/
def n77_ad2_R (w q : ℂ) : ℂ := -w⁻¹ ^ 2 * n77_ad1_psi3 w q - w⁻¹ + n77_ad1_S4 w q

/-- `G(w) = g₂,₁(w; 1/q) − R(w)`. -/
def n77_ad2_G (w q : ℂ) : ℂ := n77_ad1_g21 w q⁻¹ - n77_ad2_R w q

lemma n77_ad2_G_fe {y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    n77_ad2_G y q + q ^ 2 * y ^ 2 * n77_ad2_G (q * y) q = 0 := by
  have hqy0 : q * y ≠ 0 := mul_ne_zero hq0 hy0
  have hqy := n77_ad2_notin_mul hq0 hy 1
  rw [pow_one] at hqy
  have hg := n77_ad2_g_fe hq0 hq hqy0 hqy
  rw [show q * y / q = y by field_simp] at hg
  have h3 := n77_ad2_psi3_shift y hy0 hq
  have h4 := n77_ad2_S4_fe hq0 hq hy0 hy
  have k1 : q ^ 2 * y ^ 2 * (q * y)⁻¹ ^ 2 = 1 := by field_simp
  have k2 : q ^ 2 * y ^ 2 * (q * y)⁻¹ = q * y := by field_simp
  rw [n77_ad2_G, n77_ad2_G, n77_ad2_R, n77_ad2_R, h3]
  linear_combination hg - h4 + (-y⁻¹ ^ 2 * n77_ad1_psi3 y q - y⁻¹) * k1 + k2

lemma n77_ad2_G_iter {y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) (N : ℕ) :
    n77_ad2_G y q = (-1) ^ N * q ^ (N * (N + 1)) * y ^ (2 * N) * n77_ad2_G (q ^ N * y) q := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := n77_ad2_G_fe hq0 hq (mul_ne_zero (pow_ne_zero N hq0) hy0)
      (n77_ad2_notin_mul hq0 hy N)
    rw [show q * (q ^ N * y) = q ^ (N + 1) * y by ring] at h
    have e : n77_ad2_G (q ^ N * y) q =
        -(q ^ 2 * (q ^ N * y) ^ 2) * n77_ad2_G (q ^ (N + 1) * y) q := by
      linear_combination h
    rw [ih, e]
    ring

/-! ### Bounds -/

lemma n77_ad2_pow_self_tendsto {r : ℕ → ℝ} (h0 : ∀ N, 0 ≤ r N) (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun N ↦ r N ^ N) atTop (𝓝 0) := by
  have hev : ∀ᶠ N in atTop, r N ≤ 1 / 2 := h.eventually (ge_mem_nhds (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun N ↦ pow_nonneg (h0 N) N)
    (hev.mono fun N hN ↦ pow_le_pow_left₀ (h0 N) hN N) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma n77_ad2_norm_psi3_le {x q : ℂ} (hx : ‖x‖ ≤ 1) (hq : ‖q‖ < 1) :
    ‖n77_ad1_psi3 x q‖ ≤ (1 - ‖q‖)⁻¹ := by
  refine tsum_of_norm_bounded (hasSum_geometric_of_lt_one (norm_nonneg _) hq) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
  calc ‖x‖ ^ (2 * n + 1) * ‖q‖ ^ (n ^ 2) ≤ 1 * ‖q‖ ^ n :=
        mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
          (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow two_ne_zero n))
          (by positivity) zero_le_one
    _ = ‖q‖ ^ n := one_mul _

lemma n77_ad2_norm_psi4_le {x q : ℂ} (hx : ‖x‖ ≤ 1) (hq : ‖q‖ < 1) :
    ‖n77_ad1_psi4 x q‖ ≤ 2 * (1 - ‖q‖)⁻¹ := by
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg _) hq).mul_left 2)
    fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖1 - x * q ^ (n + 1)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    have : ‖x‖ * ‖q‖ ^ (n + 1) ≤ 1 * 1 :=
      mul_le_mul hx (pow_le_one₀ (norm_nonneg _) hq.le) (by positivity) zero_le_one
    linarith
  have h2 : ‖q‖ ^ n77_ad1_pent (n + 1) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le (n77_ad1_pent_ge n)
  have h3 : ‖x‖ ^ (3 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  calc ‖x‖ ^ (3 * n + 1) * ‖q‖ ^ n77_ad1_pent (n + 1) * ‖1 - x * q ^ (n + 1)‖
      ≤ 1 * ‖q‖ ^ n * 2 := by gcongr
    _ = 2 * ‖q‖ ^ n := by ring

/-- A lower bound for the factors `1 − (q^{j+1}y)⁻¹`. -/
lemma n77_ad2_factor_lb {y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ j : ℕ, δ ≤ ‖1 - (q ^ (j + 1) * y)⁻¹‖ := by
  obtain ⟨h1, -, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hy0 hy
  obtain ⟨C1, hC1⟩ := inv_bdd hq h1
  have hC1p : 1 ≤ C1 := by have := hC1 0; simpa using this
  set E := Real.exp (‖y * q‖ / (1 - ‖q‖)) with hE
  have hEp : 1 ≤ E := Real.one_le_exp (div_nonneg (norm_nonneg _) (by linarith))
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨min (1 / (C1 * E * ‖y‖)) 1, lt_min (by positivity) one_pos, min_le_right _ _,
    fun j ↦ (min_le_left _ _).trans ?_⟩
  have hX0 : q ^ (j + 1) * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) hy0
  have e1 : 1 - (q ^ (j + 1) * y)⁻¹ = -(1 - y * q * q ^ j) / (q ^ (j + 1) * y) := by
    field_simp; ring
  have e2 : (y * q; q)_(j + 1) = (y * q; q)_j * (1 - y * q * q ^ j) := qPochhammer_succ'
  have b1 : 1 / C1 ≤ ‖(y * q; q)_(j + 1)‖ := by
    have := hC1 (j + 1)
    rw [norm_inv] at this
    rw [div_le_iff₀ (by linarith)]
    have hp : 0 < ‖(y * q; q)_(j + 1)‖ := norm_pos_iff.mpr (h1 _)
    calc 1 = ‖(y * q; q)_(j + 1)‖⁻¹ * ‖(y * q; q)_(j + 1)‖ := by field_simp
      _ ≤ C1 * ‖(y * q; q)_(j + 1)‖ := by gcongr
      _ = _ := by ring
  have b2 : ‖(y * q; q)_j‖ ≤ E := QSeries.Analytic.BaileyAvg.norm_poch_le hq j
  have b3 : 1 / (C1 * E) ≤ ‖1 - y * q * q ^ j‖ := by
    rw [e2, norm_mul] at b1
    have hpos : 0 < ‖(y * q; q)_j‖ := norm_pos_iff.mpr (h1 _)
    rw [div_le_iff₀ (by positivity)]
    calc 1 ≤ C1 * (‖(y * q; q)_j‖ * ‖1 - y * q * q ^ j‖) := by
          rw [div_le_iff₀ (by linarith)] at b1; linarith
      _ ≤ C1 * (E * ‖1 - y * q * q ^ j‖) := by gcongr
      _ = _ := by ring
  have b4 : ‖q ^ (j + 1) * y‖ ≤ ‖y‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  rw [e1, norm_div, norm_neg]
  have hXp : 0 < ‖q ^ (j + 1) * y‖ := norm_pos_iff.mpr hX0
  rw [le_div_iff₀ hXp]
  calc 1 / (C1 * E * ‖y‖) * ‖q ^ (j + 1) * y‖ ≤ 1 / (C1 * E * ‖y‖) * ‖y‖ := by gcongr
    _ = 1 / (C1 * E) := by field_simp
    _ ≤ _ := b3

/-- `‖((q^N y)⁻¹; q)_m‖ ≥ δ^N c`, uniformly in `m`. -/
lemma n77_ad2_poch_inv_lb {y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ ∀ N m : ℕ, δ ^ N * c ≤ ‖((q ^ N * y)⁻¹; q)_m‖ := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := n77_ad2_factor_lb hq0 hq hy0 hy
  obtain ⟨-, -, -, -, -, -, h7⟩ := n77_ad1_poch_nes hq0 hy0 hy
  obtain ⟨C3, hC3⟩ := inv_bdd hq h7
  have hC3p : 1 ≤ C3 := by have := hC3 0; simpa using this
  refine ⟨δ, C3⁻¹, hδ0, hδ1, by positivity, fun N m ↦ ?_⟩
  have part1 : ∀ m, m ≤ N → δ ^ m ≤ ‖((q ^ N * y)⁻¹; q)_m‖ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hm
      have ef : (q ^ N * y)⁻¹ * q ^ m = (q ^ (j + 1) * y)⁻¹ := by
        rw [hj, show m + 1 + j = (j + 1) + m by ring, pow_add]
        field_simp
      rw [qPochhammer_succ', norm_mul, ef, pow_succ]
      exact mul_le_mul (ih (by omega)) (hδ j) hδ0.le (norm_nonneg _)
  have hc1 : C3⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC3p
  rcases le_or_gt m N with h | h
  · calc δ ^ N * C3⁻¹ ≤ δ ^ m * 1 :=
          mul_le_mul (pow_le_pow_of_le_one hδ0.le hδ1 h) hc1 (by positivity) (by positivity)
      _ = δ ^ m := mul_one _
      _ ≤ _ := part1 m h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [qPochhammer_add', norm_mul, show (q ^ N * y)⁻¹ * q ^ N = y⁻¹ by
      field_simp]
    have b : C3⁻¹ ≤ ‖(y⁻¹; q)_r‖ := by
      have := hC3 r
      rw [norm_inv] at this
      have hp : 0 < ‖(y⁻¹; q)_r‖ := norm_pos_iff.mpr (h7 _)
      rw [inv_le_comm₀ (by linarith) hp]; exact this
    exact mul_le_mul (part1 N le_rfl) b (by positivity) (norm_nonneg _)

/-- `‖(q^N yq; q)_n‖ ≥ (E C₁)⁻¹`, uniformly in `N` and `n`. -/
lemma n77_ad2_poch_lb {y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hy0 : y ≠ 0)
    (hy : ∀ k : ℤ, y ≠ q ^ k) :
    ∃ L : ℝ, 0 < L ∧ ∀ N n : ℕ, L ≤ ‖(q ^ N * y * q; q)_n‖ := by
  obtain ⟨h1, -, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hy0 hy
  obtain ⟨C1, hC1⟩ := inv_bdd hq h1
  have hC1p : 1 ≤ C1 := by have := hC1 0; simpa using this
  set E := Real.exp (‖y * q‖ / (1 - ‖q‖)) with hE
  have hEp : 1 ≤ E := Real.one_le_exp (div_nonneg (norm_nonneg _) (by linarith))
  refine ⟨(E * C1)⁻¹, by positivity, fun N n ↦ ?_⟩
  have hs : (y * q; q)_(N + n) = (y * q; q)_N * (q ^ N * y * q; q)_n := by
    rw [qPochhammer_add', show y * q * q ^ N = q ^ N * y * q by ring]
  have b1 : ‖(y * q; q)_N‖ ≤ E := QSeries.Analytic.BaileyAvg.norm_poch_le hq N
  have b2 : C1⁻¹ ≤ ‖(y * q; q)_(N + n)‖ := by
    have := hC1 (N + n)
    rw [norm_inv] at this
    have hp : 0 < ‖(y * q; q)_(N + n)‖ := norm_pos_iff.mpr (h1 _)
    rw [inv_le_comm₀ (by linarith) hp]; exact this
  rw [hs, norm_mul] at b2
  have hpos : 0 < ‖(y * q; q)_N‖ := norm_pos_iff.mpr (h1 _)
  rw [mul_inv, inv_mul_le_iff₀ (by linarith)]
  calc C1⁻¹ ≤ ‖(y * q; q)_N‖ * ‖(q ^ N * y * q; q)_n‖ := b2
    _ ≤ E * ‖(q ^ N * y * q; q)_n‖ := by gcongr

/-- `‖G(q^N w)‖ ≤ K·A^N` once `‖q^N w‖ ≤ 1`. -/
lemma n77_ad2_G_bound {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℤ, w ≠ q ^ k) :
    ∃ K A : ℝ, ∀ N : ℕ, ‖q‖ ^ N * ‖w‖ ≤ 1 → ‖n77_ad2_G (q ^ N * w) q‖ ≤ K * A ^ N := by
  obtain ⟨δ, c, hδ0, hδ1, hc0, hlb⟩ := n77_ad2_poch_inv_lb hq0 hq hw0 hw
  obtain ⟨L, hL0, hL⟩ := n77_ad2_poch_lb hq0 hq hw0 hw
  have ha0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hb0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h1a : 0 < 1 - ‖q‖ := by linarith
  set a := ‖q‖ with ha
  set b := ‖w‖ with hb
  set E' := Real.exp (‖-q‖ / (1 - a)) with hE'
  have hE'p : 0 < E' := Real.exp_pos _
  set A := (δ * a ^ 2)⁻¹ with hA
  have hδA : δ⁻¹ ≤ A := by
    rw [hA, mul_inv]
    have : 1 ≤ (a ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ ha0.le hq.le)
    nlinarith [inv_pos.mpr hδ0]
  have haA : a⁻¹ ^ 2 ≤ A := by
    rw [hA, mul_inv, inv_pow]
    have : 1 ≤ δ⁻¹ := one_le_inv₀ hδ0 |>.mpr hδ1
    nlinarith [inv_pos.mpr (pow_pos ha0 2)]
  have ha1 : a⁻¹ ≤ a⁻¹ ^ 2 := by
    have : 1 ≤ a⁻¹ := one_le_inv₀ ha0 |>.mpr hq.le
    nlinarith
  refine ⟨E' / (c * L) * (1 - a)⁻¹ + b⁻¹ ^ 2 * (1 - a)⁻¹ + b⁻¹ +
    E' / (L * c) * (2 * (1 - a)⁻¹), A, fun N hN ↦ ?_⟩
  set x := q ^ N * w with hx
  have hx0 : x ≠ 0 := mul_ne_zero (pow_ne_zero N hq0) hw0
  have hxn : ‖x‖ = a ^ N * b := by rw [hx, norm_mul, norm_pow]
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hδN : (δ ^ N)⁻¹ ≤ A ^ N := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hδA N
  have hxi : ‖x‖⁻¹ ≤ b⁻¹ * A ^ N := by
    rw [hxn, mul_inv, ← inv_pow, mul_comm]
    gcongr
    exact ha1.trans haA
  have hxi2 : ‖x‖⁻¹ ^ 2 ≤ b⁻¹ ^ 2 * A ^ N := by
    rw [hxn, mul_inv, mul_pow, ← inv_pow, ← pow_mul, mul_comm N 2, pow_mul, mul_comm]
    gcongr
  have hAN : 1 ≤ A ^ N := one_le_pow₀ (hδA.trans' (one_le_inv₀ hδ0 |>.mpr hδ1))
  -- the series `g₂,₁(x; 1/q)`
  obtain ⟨-, -, -, -, -, sg, -⟩ :=
    n77_ad1_lemmaP408_two hq0 hq hx0 (n77_ad2_notin_mul hq0 hw N)
  have bg : ‖n77_ad1_g21 x q⁻¹‖ ≤ E' / (c * L) * (1 - a)⁻¹ * A ^ N := by
    rw [← sg.tsum_eq]
    have hgeo := (hasSum_geometric_of_lt_one ha0.le hq).mul_left (E' / (δ ^ N * c * L))
    refine (tsum_of_norm_bounded hgeo fun n ↦ ?_).trans ?_
    · rw [n77_ad1_got, norm_div, norm_mul, norm_mul, norm_pow]
      have b1 : ‖(-q; q)_n‖ ≤ E' := QSeries.Analytic.BaileyAvg.norm_poch_le hq n
      have b2 := hlb N (n + 1)
      have b3 := hL N (n + 1)
      have p2 : 0 < ‖((q ^ N * w)⁻¹; q)_(n + 1)‖ := lt_of_lt_of_le (by positivity) b2
      have p3 : 0 < ‖(q ^ N * w * q; q)_(n + 1)‖ := lt_of_lt_of_le hL0 b3
      rw [div_le_iff₀ (mul_pos p2 p3)]
      calc a ^ (n + 1) * ‖(-q; q)_n‖ ≤ a ^ n * E' := by
            rw [pow_succ]
            have : a ^ n * a ≤ a ^ n := mul_le_of_le_one_right (by positivity) hq.le
            gcongr
        _ = E' / (δ ^ N * c * L) * a ^ n * (δ ^ N * c * L) := by field_simp
        _ ≤ _ := by gcongr
    · have : E' / (δ ^ N * c * L) = E' / (c * L) * (δ ^ N)⁻¹ := by field_simp
      rw [this]
      calc E' / (c * L) * (δ ^ N)⁻¹ * (1 - a)⁻¹ ≤ E' / (c * L) * A ^ N * (1 - a)⁻¹ := by
            gcongr
        _ = _ := by ring
  -- the partial theta part
  have bR : ‖-x⁻¹ ^ 2 * n77_ad1_psi3 x q - x⁻¹‖ ≤
      (b⁻¹ ^ 2 * (1 - a)⁻¹ + b⁻¹) * A ^ N := by
    have hp := n77_ad2_norm_psi3_le (hxn ▸ hN) hq
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_neg, norm_pow, norm_inv]
    calc ‖x‖⁻¹ ^ 2 * ‖n77_ad1_psi3 x q‖ + ‖x‖⁻¹
        ≤ b⁻¹ ^ 2 * A ^ N * (1 - a)⁻¹ + b⁻¹ * A ^ N := by gcongr
      _ = _ := by ring
  -- the `S₄` part
  have bS : ‖n77_ad1_S4 x q‖ ≤ E' / (L * c) * (2 * (1 - a)⁻¹) * A ^ N := by
    have l1 : ‖(-q; q)_∞‖ ≤ E' := le_of_tendsto'
      (tendsto_qPochhammer_qPochhammerInf _ hq).norm
      fun n ↦ QSeries.Analytic.BaileyAvg.norm_poch_le hq n
    have l2 : L ≤ ‖(x * q; q)_∞‖ :=
      ge_of_tendsto' (tendsto_qPochhammer_qPochhammerInf _ hq).norm fun n ↦ hL N n
    have l3 : δ ^ N * c ≤ ‖(x⁻¹; q)_∞‖ :=
      ge_of_tendsto' (tendsto_qPochhammer_qPochhammerInf _ hq).norm fun n ↦ hlb N n
    have l4 := n77_ad2_norm_psi4_le (hxn ▸ hN) hq
    rw [n77_ad1_S4, norm_mul, norm_div, norm_mul]
    calc ‖(-q; q)_∞‖ / (‖(x * q; q)_∞‖ * ‖(x⁻¹; q)_∞‖) * ‖n77_ad1_psi4 x q‖
        ≤ E' / (L * (δ ^ N * c)) * (2 * (1 - a)⁻¹) := by gcongr
      _ = E' / (L * c) * (2 * (1 - a)⁻¹) * (δ ^ N)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  rw [n77_ad2_G, n77_ad2_R]
  calc ‖n77_ad1_g21 x q⁻¹ - (-x⁻¹ ^ 2 * n77_ad1_psi3 x q - x⁻¹ + n77_ad1_S4 x q)‖
      ≤ ‖n77_ad1_g21 x q⁻¹‖ + (‖-x⁻¹ ^ 2 * n77_ad1_psi3 x q - x⁻¹‖ + ‖n77_ad1_S4 x q‖) :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
        have := add_le_add bg (add_le_add bR bS)
        linarith

/-- **Bringmann–Folsom–Rhoades, Theorem 4.2 `(4.6)`**: for `0 < |q| < 1`, `w ≠ 0`, `w ∉ q^ℤ`,
`g₂,₁(w; 1/q) = −w⁻²ψ₃(w; q) − w⁻¹ + S₄(w; q)` (the Prop `n77_ad1_BFR46 w q`), with
`ψ₃(w; q) = Σ_{n≥0} (−1)^{n+1}w^{2n+1}q^{n²}`,
`S₄(w; q) = (−q; q)_∞/((wq; q)_∞(w⁻¹; q)_∞)·Σ_{n≥1} w^{3n−2}q^{(3n²−n)/2}(1 − wqⁿ)`.
Proof: the functional equation `G(w) + q²w²G(qw) = 0` of the difference of both sides, iterated,
with `|G(q^N w)| ≤ K·A^N`. -/
theorem n77_ad2_bfr46 {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℤ, w ≠ q ^ k) : n77_ad1_BFR46 w q := by
  obtain ⟨K, A, hKA⟩ := n77_ad2_G_bound hq0 hq hw0 hw
  have ha0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hgeo : Tendsto (fun N : ℕ ↦ ‖q‖ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le hq
  have hr : Tendsto (fun N : ℕ ↦ ‖q‖ ^ (N + 1) * ‖w‖ ^ 2 * |A|) atTop (𝓝 0) := by
    have := (hgeo.const_mul ‖q‖).mul_const (‖w‖ ^ 2 * |A|)
    simp only [mul_zero, zero_mul] at this
    refine this.congr fun N ↦ ?_
    ring
  have hlim : Tendsto (fun N : ℕ ↦ |K| * (‖q‖ ^ (N + 1) * ‖w‖ ^ 2 * |A|) ^ N) atTop (𝓝 0) := by
    have := (n77_ad2_pow_self_tendsto (fun N ↦ by positivity) hr).const_mul |K|
    simpa using this
  have hev : ∀ᶠ N : ℕ in atTop, ‖q‖ ^ N * ‖w‖ ≤ 1 := by
    have := (hgeo.mul_const ‖w‖).eventually (ge_mem_nhds (show (0 : ℝ) * ‖w‖ < 1 by simp))
    exact this
  have hle : ‖n77_ad2_G w q‖ ≤ 0 := by
    refine ge_of_tendsto hlim (hev.mono fun N hN ↦ ?_)
    rw [n77_ad2_G_iter hq0 hq hw0 hw N, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, norm_pow, norm_pow]
    have hb := hKA N hN
    have hK : K * A ^ N ≤ |K| * |A| ^ N := by
      calc K * A ^ N ≤ |K * A ^ N| := le_abs_self _
        _ = |K| * |A| ^ N := by rw [abs_mul, abs_pow]
    calc ‖q‖ ^ (N * (N + 1)) * ‖w‖ ^ (2 * N) * ‖n77_ad2_G (q ^ N * w) q‖
        ≤ ‖q‖ ^ (N * (N + 1)) * ‖w‖ ^ (2 * N) * (|K| * |A| ^ N) := by gcongr; exact hb.trans hK
      _ = _ := by rw [mul_comm N, pow_mul, pow_mul]; ring
  have h0 : n77_ad2_G w q = 0 := norm_le_zero_iff.mp hle
  rw [n77_ad2_G, n77_ad2_R, sub_eq_zero] at h0
  exact h0

end MockTheta.N77
