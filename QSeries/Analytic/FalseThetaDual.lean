module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# The two forms of Rogers' false theta series over `ℂ`

For `‖q‖ < 1` and every `z ∈ ℂ`:

    Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q; q)_m = 1 − z·Σ_{j≥0} (−1)^j q^{j+1}(−zq; q)_j

(`falseTheta_eq_dual`). Both sides `F(z)`, `H(z)` satisfy `F(z) = 2 − (1 + zq)·F(zq)`; the
difference `D` satisfies `D(z) = −(1 + zq)·D(zq)`, so `D(z) = ±(−zq; q)_n·D(zq^n)`, and
`|D(w)| ≤ K|w|` near `0` gives `D = 0`. At `z = 1` the left side is Rogers' false theta
function `Ψ(q) = Σ (−1)^m q^{m(m+1)/2}/(−q; q)_m`.
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace QSeries.Analytic

/-- The terms `(−z)^m q^{m(m+1)/2}/(−q; q)_m`. -/
def falseThetaTerm (q z : ℂ) (m : ℕ) : ℂ :=
  (-z) ^ m * q ^ (m * (m + 1) / 2) / qPochhammer (-q) q m

/-- The terms `(−1)^j q^{j+1}(−zq; q)_j` of the dual series. -/
def falseThetaDualTerm (q z : ℂ) (j : ℕ) : ℂ :=
  (-1) ^ j * q ^ (j + 1) * qPochhammer (-(z * q)) q j

lemma falseTheta_tri_succ (m : ℕ) : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
  rw [show (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

lemma negPoch_succ (q : ℂ) (m : ℕ) :
    qPochhammer (-q) q (m + 1) = qPochhammer (-q) q m * (1 + q ^ (m + 1)) := by
  unfold qPochhammer
  rw [prod_range_succ]
  ring

lemma one_sub_norm_le_norm_one_add_pow {q : ℂ} (hq : ‖q‖ < 1) (i : ℕ) :
    1 - ‖q‖ ≤ ‖1 + q ^ (i + 1)‖ := by
  have h1 : ‖q ^ (i + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
  have h2 : ‖(1 : ℂ)‖ - ‖q ^ (i + 1)‖ ≤ ‖1 + q ^ (i + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-q ^ (i + 1))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_one] at h2
  linarith

lemma one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (i : ℕ) : 1 + q ^ (i + 1) ≠ 0 := by
  intro h
  have := one_sub_norm_le_norm_one_add_pow hq i
  rw [h, norm_zero] at this
  linarith

lemma negPoch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : qPochhammer (-q) q m ≠ 0 := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih => rw [negPoch_succ]; exact mul_ne_zero ih (one_add_pow_ne_zero hq m)

lemma falseThetaTerm_succ {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (m : ℕ) :
    falseThetaTerm q z (m + 1) =
      falseThetaTerm q z m * (-z * q ^ (m + 1) / (1 + q ^ (m + 1))) := by
  have h1 := negPoch_ne_zero hq m
  have h2 := one_add_pow_ne_zero hq m
  rw [falseThetaTerm, falseThetaTerm, falseTheta_tri_succ, negPoch_succ, pow_succ]
  field_simp
  ring

lemma summable_falseThetaTerm {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (falseThetaTerm q z) := by
  have hr : 0 < 1 - ‖q‖ := by linarith
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have ht : Tendsto (fun m : ℕ ↦ ‖z‖ * ‖q‖ ^ (m + 1) / (1 - ‖q‖)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (tendsto_add_atTop_nat 1)
    simpa using (this.const_mul ‖z‖).div_const (1 - ‖q‖)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
  rw [falseThetaTerm_succ hq, norm_mul, mul_comm]
  gcongr
  rw [norm_div, norm_mul, norm_neg, norm_pow]
  refine le_trans ?_ hm
  gcongr
  exact one_sub_norm_le_norm_one_add_pow hq m

lemma norm_falseThetaDualTerm_le {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (j : ℕ) :
    ‖falseThetaDualTerm q z j‖ ≤ Real.exp (‖z * q‖ / (1 - ‖q‖)) * ‖q‖ ^ (j + 1) := by
  rw [falseThetaDualTerm, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, mul_comm]
  gcongr
  simpa using norm_qPochhammer_le (-(z * q)) hq j

lemma summable_falseThetaDualTerm {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (falseThetaDualTerm q z) := by
  refine Summable.of_norm_bounded ?_ (norm_falseThetaDualTerm_le hq z)
  have h := ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).mul_left
    (Real.exp (‖z * q‖ / (1 - ‖q‖)))
  exact h.congr fun j ↦ by ring

/-- `F(z) = Σ_m (−z)^m q^{m(m+1)/2}/(−q; q)_m`. -/
def falseThetaF (q z : ℂ) : ℂ := ∑' m, falseThetaTerm q z m

/-- `G(z) = Σ_j (−1)^j q^{j+1}(−zq; q)_j`. -/
def falseThetaG (q z : ℂ) : ℂ := ∑' j, falseThetaDualTerm q z j

lemma falseThetaF_eq {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    falseThetaF q z = 2 - (1 + z * q) * falseThetaF q (z * q) := by
  have hs1 := summable_falseThetaTerm hq z
  have hs2 := summable_falseThetaTerm hq (z * q)
  have key : ∀ m, falseThetaTerm q z (m + 1) + falseThetaTerm q (z * q) (m + 1) =
      -(z * q) * falseThetaTerm q (z * q) m := by
    intro m
    have h1 := negPoch_ne_zero hq m
    have h2 := one_add_pow_ne_zero hq m
    rw [falseThetaTerm, falseThetaTerm, falseThetaTerm, falseTheta_tri_succ, negPoch_succ,
      pow_add q (m * (m + 1) / 2)]
    field_simp
    ring
  have e1 := hs1.tsum_eq_zero_add
  have e2 := hs2.tsum_eq_zero_add
  have hsum : ∑' m, (falseThetaTerm q z (m + 1) + falseThetaTerm q (z * q) (m + 1)) =
      -(z * q) * falseThetaF q (z * q) := by
    simp_rw [key]; rw [tsum_mul_left]; rfl
  rw [Summable.tsum_add ((summable_nat_add_iff 1).2 hs1) ((summable_nat_add_iff 1).2 hs2)] at hsum
  have h0 : ∀ w, falseThetaTerm q w 0 = 1 := fun w ↦ by simp [falseThetaTerm, qPochhammer]
  have A : falseThetaF q z = 1 + ∑' m, falseThetaTerm q z (m + 1) := by
    rw [falseThetaF, e1, h0]
  have B : falseThetaF q (z * q) = 1 + ∑' m, falseThetaTerm q (z * q) (m + 1) := by
    rw [falseThetaF, e2, h0]
  linear_combination A + B + hsum

lemma falseThetaG_eq {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    falseThetaG q z = q - q * (1 + z * q) * falseThetaG q (z * q) := by
  have hs1 := summable_falseThetaDualTerm hq z
  have key : ∀ j, falseThetaDualTerm q z (j + 1) =
      -(q * (1 + z * q)) * falseThetaDualTerm q (z * q) j := by
    intro j
    rw [falseThetaDualTerm, falseThetaDualTerm]
    unfold qPochhammer
    rw [prod_range_succ']
    simp only [pow_zero, mul_one, pow_succ]
    rw [show (∏ k ∈ range j, (1 - -(z * q) * (q ^ k * q))) =
      ∏ k ∈ range j, (1 - -(z * q * q) * q ^ k) from prod_congr rfl fun k _ ↦ by ring]
    ring
  unfold falseThetaG
  rw [hs1.tsum_eq_zero_add]
  simp_rw [key]
  rw [tsum_mul_left]
  simp [falseThetaDualTerm, qPochhammer]
  ring

/-- `|F(w) − 1| ≤ K|w|` and `|w·G(w)| ≤ K|w|` for `|w| ≤ R`. -/
lemma falseTheta_lip {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, ∀ w : ℂ, ‖w‖ ≤ R →
      ‖falseThetaF q w - (1 - w * falseThetaG q w)‖ ≤ K * ‖w‖ := by
  set S := ∑' m, ‖falseThetaTerm q (R : ℂ) (m + 1)‖
  have hS : Summable fun m ↦ ‖falseThetaTerm q (R : ℂ) (m + 1)‖ :=
    (summable_nat_add_iff 1).2 (summable_falseThetaTerm hq (R : ℂ)).norm
  set E := Real.exp (R / (1 - ‖q‖))
  have hgeo := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (E * ‖q‖)
  refine ⟨S / R + ∑' j : ℕ, E * ‖q‖ * ‖q‖ ^ j, fun w hw ↦ ?_⟩
  have hF : ‖falseThetaF q w - 1‖ ≤ S / R * ‖w‖ := by
    have hsw := summable_falseThetaTerm hq w
    rw [falseThetaF, hsw.tsum_eq_zero_add]
    simp only [falseThetaTerm, pow_zero, mul_one, qPochhammer, prod_range_zero, div_one,
      Nat.zero_mul, Nat.zero_div, add_sub_cancel_left]
    have hb : ∀ m, ‖falseThetaTerm q w (m + 1)‖ ≤ ‖w‖ / R * ‖falseThetaTerm q (R : ℂ) (m + 1)‖ := by
      intro m
      simp only [falseThetaTerm, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
      have hp : ‖w‖ ^ (m + 1) ≤ ‖w‖ / R * R ^ (m + 1) := by
        have e : ‖w‖ / R * R ^ (m + 1) = R ^ m * ‖w‖ := by field_simp; ring
        rw [e, pow_succ]
        gcongr
      calc ‖w‖ ^ (m + 1) * ‖q‖ ^ ((m + 1) * (m + 1 + 1) / 2) / ‖qPochhammer (-q) q (m + 1)‖
          ≤ ‖w‖ / R * R ^ (m + 1) * ‖q‖ ^ ((m + 1) * (m + 1 + 1) / 2) /
            ‖qPochhammer (-q) q (m + 1)‖ := by gcongr
        _ = _ := by ring
    have := tsum_of_norm_bounded (hS.mul_left (‖w‖ / R)).hasSum hb
    rw [tsum_mul_left] at this
    calc _ ≤ ‖w‖ / R * S := this
      _ = _ := by ring
  have hG : ‖w * falseThetaG q w‖ ≤ (∑' j : ℕ, E * ‖q‖ * ‖q‖ ^ j) * ‖w‖ := by
    rw [norm_mul, mul_comm]
    gcongr
    refine tsum_of_norm_bounded hgeo.hasSum fun j ↦ ?_
    refine (norm_falseThetaDualTerm_le hq w j).trans ?_
    rw [pow_succ, mul_comm (‖q‖ ^ j) ‖q‖, ← mul_assoc]
    gcongr
    have hr : 0 < 1 - ‖q‖ := by linarith
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hr.le)
    rw [norm_mul]
    calc ‖w‖ * ‖q‖ ≤ R * 1 := by gcongr
      _ = R := mul_one R
  calc ‖falseThetaF q w - (1 - w * falseThetaG q w)‖
      = ‖(falseThetaF q w - 1) + w * falseThetaG q w‖ := by ring_nf
    _ ≤ ‖falseThetaF q w - 1‖ + ‖w * falseThetaG q w‖ := norm_add_le _ _
    _ ≤ S / R * ‖w‖ + (∑' j : ℕ, E * ‖q‖ * ‖q‖ ^ j) * ‖w‖ := add_le_add hF hG
    _ = _ := by ring

/-- **The two forms of the false theta series**: for `‖q‖ < 1` and every `z ∈ ℂ`,
`Σ_m (−z)^m q^{m(m+1)/2}/(−q; q)_m = 1 − z·Σ_j (−1)^j q^{j+1}(−zq; q)_j`. -/
theorem falseTheta_eq_dual {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    falseThetaF q z = 1 - z * falseThetaG q z := by
  set D : ℂ → ℂ := fun w ↦ falseThetaF q w - (1 - w * falseThetaG q w) with hD
  have hstep : ∀ w, D w = -(1 + w * q) * D (w * q) := by
    intro w
    simp only [hD]
    rw [falseThetaF_eq hq w, falseThetaG_eq hq w]
    ring
  have hiter : ∀ n : ℕ, D z = (-1) ^ n * qPochhammer (-(z * q)) q n * D (z * q ^ n) := by
    intro n
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      rw [ih, hstep (z * q ^ n), show z * q ^ n * q = z * q ^ (n + 1) by ring]
      unfold qPochhammer
      rw [prod_range_succ]
      ring
  obtain ⟨K, hK⟩ := falseTheta_lip hq (‖z‖ + 1) (by positivity)
  set E := Real.exp (‖z * q‖ / (1 - ‖q‖))
  have hb : ∀ n : ℕ, ‖D z‖ ≤ E * (K * ‖z‖) * ‖q‖ ^ n := by
    intro n
    rw [hiter n, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hw : ‖z * q ^ n‖ ≤ ‖z‖ + 1 := by
      rw [norm_mul, norm_pow]
      have : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
      nlinarith [norm_nonneg z]
    have h1 := hK _ hw
    have hK0 : 0 ≤ K * ‖z * q ^ n‖ := (norm_nonneg _).trans h1
    calc ‖qPochhammer (-(z * q)) q n‖ * ‖D (z * q ^ n)‖ ≤ E * (K * ‖z * q ^ n‖) := by
          gcongr
          simpa [E] using norm_qPochhammer_le (-(z * q)) hq n
      _ = E * (K * ‖z‖) * ‖q‖ ^ n := by rw [norm_mul, norm_pow]; ring
  have ht : Tendsto (fun n : ℕ ↦ E * (K * ‖z‖) * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul
      (E * (K * ‖z‖))
  have h0 : ‖D z‖ ≤ 0 := ge_of_tendsto' ht hb
  have : D z = 0 := norm_le_zero_iff.1 h0
  simp only [hD] at this
  linear_combination this

end QSeries.Analytic
