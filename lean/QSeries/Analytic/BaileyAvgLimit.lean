module

public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.QPochhammerParam
public import RogersRamanujan.NumberTheory.QTheory.Bailey
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Bailey's lemma at `ρ₁ = q`, `ρ₂ = −q`, `a = q`, with averaged partial sums

For `0 < ‖q‖ < 1` and `α` with `Σ‖α_r‖/‖q‖^r < ∞`, let
`β_j = Σ_{r≤j} α_r/((q)_{j−r}(q²; q)_{j+r})` (a Bailey pair relative to `q`). The series
`Σ_j (−1)^j(q²; q²)_jβ_j` need not converge, but the averages of its partial sums with `2M` and
`2M + 1` terms converge to `((1 − q)/2)Σ_r (−1)^rα_r` (`BaileyAvg.tendsto_avg`). This is the
identity (2.5) of Lemma 2.1 of Bringmann–Lovejoy–Rolen, with their averaging of footnote 1.

Proof: the finite Bailey lemma (`Bailey.qBaileyLemma` with `ρ₁ = q`, `ρ₂ = −q`) gives
`Σ_{j≤N} γ_{N−j}(−1)^jc_j = (q)_N(−q)_NΣ_{r≤N}(−1)^rα_r/((q)_{N−r}(q²; q)_{N+r})` with
`γ_d = (−1; q)_d/(q)_d` and `c_j = (q²; q²)_jβ_j`; `c_j → L` geometrically; dividing by `γ_N` and
using `Σ_{d≤N}(−1)^dγ_d = (−1)^Nγ_N(1 + q^N)/2`, both sides converge (dominated convergence).
-/

@[expose] public section

open Filter Topology Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.BaileyAvg

/-! ### Norm bounds for finite products -/

lemma norm_poch_le {q a : ℂ} (hq : ‖q‖ < 1) (j : ℕ) :
    ‖(a; q)_j‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h := QSeries.Analytic.norm_qPochhammer_sub_one_le a hq j
  calc ‖(a; q)_j‖ = ‖((a; q)_j - 1) + 1‖ := by ring_nf
    _ ≤ ‖(a; q)_j - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by rw [norm_one]; linarith

/-- `c₀ = (‖q‖; ‖q‖)_∞`. -/
def c0 (q : ℂ) : ℝ := qPochhammerInf ‖q‖ ‖q‖

lemma c0_pos {q : ℂ} (hq : ‖q‖ < 1) : 0 < c0 q := QSeries.Analytic.qPochhammerInf_norm_pos hq

lemma c0_le_one {q : ℂ} (hq : ‖q‖ < 1) : c0 q ≤ 1 :=
  (QSeries.Analytic.qPochhammerInf_real_mem (norm_nonneg q) hq.le (norm_nonneg q) hq).2

lemma norm_poch_ge {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) (j : ℕ) :
    c0 q ≤ ‖(a; q)_j‖ := by
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hn : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hr : c0 q ≤ qPochhammer ‖q‖ ‖q‖ j := by
    rw [c0, QSeries.Analytic.qPochhammerInf_eq_qPochhammer_mul _ hn j]
    have hx := QSeries.Analytic.qPochhammerInf_real_mem (b := ‖q‖ * ‖q‖ ^ j) (by positivity)
      (QSeries.Analytic.mul_pow_le_one' hq.le h0 hq.le j) h0 hq
    have hp := QSeries.Analytic.qPochhammer_real_mem h0 hq.le h0 hq.le j
    nlinarith [hx.1, hx.2, hp.1, hp.2]
  refine hr.trans ?_
  rw [qPochhammer, qPochhammer, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ‖q‖ * ‖q‖ ^ i ≤ 1 := QSeries.Analytic.mul_pow_le_one' hq.le h0 hq.le i
    linarith
  · calc 1 - ‖q‖ * ‖q‖ ^ i ≤ 1 - ‖a * q ^ i‖ := by
          rw [norm_mul, norm_pow]; gcongr
      _ ≤ ‖1 - a * q ^ i‖ := by
          have := norm_sub_norm_le (1 : ℂ) (a * q ^ i); rw [norm_one] at this; linarith

lemma poch_ne {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) (j : ℕ) : (a; q)_j ≠ 0 :=
  norm_pos_iff.1 ((c0_pos hq).trans_le (norm_poch_ge hq ha j))

lemma bInv_eq {x : ℂ} (hx : x ≠ 0) : bInv x = x⁻¹ := by
  rw [(isUnit_iff_ne_zero.mpr hx).bInv_eq_inv_unit]; simp

lemma poch_sq (q : ℂ) (j : ℕ) : (q ^ 2; q ^ 2)_j = (q; q)_j * (-q; q)_j := by
  rw [qPochhammer, qPochhammer, qPochhammer, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

/-- The Bailey pair `β` relative to `q` of `α`. -/
def beta (q : ℂ) (α : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ r ∈ range (j + 1), α r / ((q; q)_(j - r) * (q * q; q)_(j + r))

/-- `γ_d = (−1; q)_d/(q)_d`. -/
def gam (q : ℂ) (d : ℕ) : ℂ := (-1; q)_d / (q; q)_d

lemma norm_sq_le {q : ℂ} (hq : ‖q‖ < 1) : ‖q * q‖ ≤ ‖q‖ := by
  rw [norm_mul]; nlinarith [norm_nonneg q]

/-- **The finite Bailey lemma** at `a = q`, `ρ₁ = q`, `ρ₂ = −q`. -/
theorem finite_identity {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ range (N + 1), gam q (N - j) * ((-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j) =
      (q; q)_N * (-q; q)_N * ∑ r ∈ range (N + 1),
        (-1) ^ r * α r / ((q; q)_(N - r) * (q * q; q)_(N + r)) := by
  have hqq : ‖q‖ ≤ ‖q‖ := le_rfl
  have hnq : ‖-q‖ ≤ ‖q‖ := by rw [norm_neg]
  have hp := poch_ne hq hqq
  have hpp := poch_ne hq (norm_sq_le hq)
  have hpn := poch_ne hq hnq
  have e1 : q * q * bInv q = q := by rw [bInv_eq hq0]; field_simp
  have e2 : q * q * bInv (-q) = -q := by rw [bInv_eq (neg_ne_zero.2 hq0)]; field_simp
  have e3 : q * q * bInv (q * -q) = -1 := by
    rw [bInv_eq (mul_ne_zero hq0 (neg_ne_zero.2 hq0))]; field_simp
  have h : Bailey.IsBaileyPair q q α (beta q α) := fun n ↦ by
    rw [beta]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [bInv_eq (hp _), bInv_eq (hpp _)]; field_simp
  have hB := Bailey.qBaileyLemma (a := q) (q := q) α (beta q α) (fun n ↦ (-1) ^ n * α n)
    (fun n ↦ ∑ j ∈ range (n + 1), (q; q)_j * (-q; q)_j * (-1; q)_(n - j) * (-1) ^ j *
      ((q; q)_n)⁻¹ * ((-q; q)_n)⁻¹ * ((q; q)_(n - j))⁻¹ * beta q α j) h q (-q)
    (isUnit_iff_ne_zero.2 hq0) (isUnit_iff_ne_zero.2 (neg_ne_zero.2 hq0))
    (isUnit_iff_ne_zero.2 hq0) (fun k ↦ isUnit_iff_ne_zero.2 (hp k))
    (fun k ↦ isUnit_iff_ne_zero.2 (hpp k))
    (fun k ↦ by rw [e1]; exact isUnit_iff_ne_zero.2 (hp k))
    (fun k ↦ by rw [e2]; exact isUnit_iff_ne_zero.2 (hpn k))
    (fun n ↦ by
      rw [e1, e2, e3, bInv_eq (hp n), bInv_eq (hpn n)]
      have := hp n
      have := hpn n
      field_simp)
    (fun n ↦ by
      rw [e1, e2, e3]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [bInv_eq (hp n), bInv_eq (hpn n), bInv_eq (hp _)])
  have hN := hB N
  simp only at hN
  have hpN := hp N
  have hpnN := hpn N
  rw [mul_sum]
  calc ∑ j ∈ range (N + 1), gam q (N - j) * ((-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j)
      = (q; q)_N * (-q; q)_N * ∑ j ∈ range (N + 1), (q; q)_j * (-q; q)_j *
          (-1; q)_(N - j) * (-1) ^ j * ((q; q)_N)⁻¹ * ((-q; q)_N)⁻¹ *
            ((q; q)_(N - j))⁻¹ * beta q α j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [gam, poch_sq]
        have := hp (N - j)
        field_simp
    _ = _ := by
        rw [hN, mul_sum]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [bInv_eq (hp _), bInv_eq (hpp _)]
        field_simp

/-! ### The alternating sums of `γ` -/

lemma gam_succ {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    gam q N * (1 + q ^ N) = gam q (N + 1) * (1 - q ^ (N + 1)) := by
  have h1 := poch_ne hq le_rfl N
  have h2 := poch_ne hq le_rfl (N + 1)
  have h3 : (1 : ℂ) - q * q ^ N ≠ 0 := by
    intro h; rw [qPochhammer_succ', h, mul_zero] at h2
    exact h2 rfl
  simp only [gam]
  rw [qPochhammer_succ', qPochhammer_succ' (a := q), show q ^ (N + 1) = q * q ^ N by ring]
  calc (-1; q)_N / (q; q)_N * (1 + q ^ N)
      = (-1; q)_N * (1 - -1 * q ^ N) * (1 - q * q ^ N) / ((q; q)_N * (1 - q * q ^ N)) := by
        rw [mul_div_mul_right _ _ h3]; ring
    _ = _ := by ring

lemma alt_gam_aux {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ∑ d ∈ range (N + 1), (-1) ^ d * gam q d = (-1) ^ N * gam q N * (1 + q ^ N) / 2 := by
  induction N with
  | zero => simp [gam, qPochhammer]
  | succ N ih =>
    rw [sum_range_succ, ih]
    have := gam_succ hq N
    linear_combination (-1) ^ N / 2 * this

/-- `Σ_{j≤N} (−1)^jγ_{N−j} = γ_N(1 + q^N)/2`. -/
lemma alt_gam {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ∑ j ∈ range (N + 1), (-1) ^ j * gam q (N - j) = gam q N * (1 + q ^ N) / 2 := by
  rw [← sum_range_reflect, ← mul_right_inj' (pow_ne_zero N (neg_ne_zero.2 one_ne_zero) :
    ((-1 : ℂ) ^ N) ≠ 0), mul_sum]
  have e : ∀ d ∈ range (N + 1),
      (-1 : ℂ) ^ N * ((-1) ^ (N + 1 - 1 - d) * gam q (N - (N + 1 - 1 - d))) =
        (-1) ^ d * gam q d := fun d hd ↦ by
    have hd' : d ≤ N := by have := mem_range.1 hd; omega
    rw [show N + 1 - 1 - d = N - d by omega, show N - (N - d) = d by omega, ← mul_assoc,
      ← pow_add, show N + (N - d) = 2 * (N - d) + d by omega, pow_add, pow_mul]
    simp
  rw [sum_congr rfl e, alt_gam_aux hq]
  ring

/-! ### Segments of products -/

lemma tendsto_poch_one {q : ℂ} {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun N ↦ (a N; q)_r) atTop (𝓝 1) := by
  have hc : Continuous fun x : ℂ ↦ (x; q)_r := by
    simp only [qPochhammer]; fun_prop
  have := (hc.tendsto 0).comp ha
  simpa [Function.comp_def, qPochhammer] using this

lemma tendsto_pow_zero {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) (s : ℕ) :
    Tendsto (fun N : ℕ ↦ c * q ^ (N - s)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_sub_atTop_nat s)
  simpa using h.const_mul c

lemma norm_neg_one_poch_ge {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : c0 q ≤ ‖(-1; q)_N‖ := by
  rcases N with _ | N
  · simp [qPochhammer, c0_le_one hq]
  · rw [qPochhammer_succ, norm_mul]
    have h := norm_poch_ge hq (a := -1 * q) (by simp) N
    have h2 : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
    rw [h2]; nlinarith [c0_pos hq]

/-! ### `c_j = (q²; q²)_jβ_j` converges geometrically -/

/-- `κ(j, r) = (q²; q²)_j/((q)_{j−r}(q²; q)_{j+r})`. -/
def kap (q : ℂ) (j r : ℕ) : ℂ := (q ^ 2; q ^ 2)_j / ((q; q)_(j - r) * (q * q; q)_(j + r))

lemma c_eq (q : ℂ) (α : ℕ → ℂ) (j : ℕ) :
    (q ^ 2; q ^ 2)_j * beta q α j = ∑ r ∈ range (j + 1), α r * kap q j r := by
  rw [beta, mul_sum]
  exact sum_congr rfl fun r _ ↦ by rw [kap]; ring

/-- The bound `B = exp(‖q²‖/(1 − ‖q²‖))/c₀²` of `κ`. -/
def Bk (q : ℂ) : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) / (c0 q * c0 q)

lemma norm_q2 {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

lemma kap_bound {q : ℂ} (hq : ‖q‖ < 1) (j r : ℕ) : ‖kap q j r‖ ≤ Bk q := by
  have h0 := c0_pos hq
  have h1 := norm_poch_ge hq (le_refl ‖q‖) (j - r)
  have h2 := norm_poch_ge hq (norm_sq_le hq) (j + r)
  have h3 := norm_poch_le (a := q ^ 2) (norm_q2 hq) j
  rw [kap, norm_div, norm_mul, Bk]
  gcongr

lemma one_sub_ne {q : ℂ} (hq : ‖q‖ < 1) {a : ℂ} (ha : ‖a‖ ≤ ‖q‖) : (1 : ℂ) - a ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at ha; linarith

lemma norm_pow_succ_le {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : ‖q * q ^ m‖ ≤ ‖q‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)

lemma kap_succ {q : ℂ} (hq : ‖q‖ < 1) (j r : ℕ) (hr : r ≤ j) :
    kap q (j + 1) r = kap q j r *
      ((1 - q ^ 2 * (q ^ 2) ^ j) / ((1 - q * q ^ (j - r)) * (1 - q * q * q ^ (j + r)))) := by
  have h1 := poch_ne hq (le_refl ‖q‖) (j - r)
  have h2 := poch_ne hq (norm_sq_le hq) (j + r)
  have h3 := one_sub_ne hq (norm_pow_succ_le hq (j - r))
  have h4 := one_sub_ne hq (a := q * q * q ^ (j + r)) (by
    rw [mul_assoc]; exact (norm_pow_succ_le hq _).trans' (by
      rw [norm_mul, norm_mul, norm_pow]
      have hy := pow_nonneg (norm_nonneg q) (j + r)
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg q) hy) (sub_nonneg.2 hq.le)]))
  rw [kap, kap, show j + 1 - r = (j - r) + 1 by omega, show j + 1 + r = (j + r) + 1 by omega,
    qPochhammer_succ', qPochhammer_succ', qPochhammer_succ']
  field_simp

lemma bracket_bound {q : ℂ} (hq : ‖q‖ < 1) (j r : ℕ) (hr : r ≤ j) :
    ‖(1 - q ^ 2 * (q ^ 2) ^ j) / ((1 - q * q ^ (j - r)) * (1 - q * q * q ^ (j + r))) - 1‖ ≤
      4 * ‖q‖ ^ (j + 1 - r) / (1 - ‖q‖) ^ 2 := by
  set t := ‖q‖ ^ (j + 1 - r)
  have hq0 := norm_nonneg q
  have ha : ‖q * q ^ (j - r)‖ = t := by
    rw [norm_mul, norm_pow, ← pow_succ', show j - r + 1 = j + 1 - r by omega]
  have hb : ‖q * q * q ^ (j + r)‖ ≤ t := by
    rw [norm_mul, norm_mul, norm_pow, ← pow_two, ← pow_add]
    exact pow_le_pow_of_le_one hq0 hq.le (by omega)
  have hx : ‖q ^ 2 * (q ^ 2) ^ j‖ ≤ t := by
    rw [norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hq0 hq.le (by omega)
  have ht1 : t ≤ ‖q‖ := by
    have := pow_le_pow_of_le_one hq0 hq.le (show 1 ≤ j + 1 - r by omega)
    simpa [t] using this
  set a := q * q ^ (j - r)
  set b := q * q * q ^ (j + r)
  set x := q ^ 2 * (q ^ 2) ^ j
  have hab : (1 - a) * (1 - b) ≠ 0 :=
    mul_ne_zero (one_sub_ne hq (ha ▸ ht1)) (one_sub_ne hq (hb.trans ht1))
  rw [div_sub_one hab, norm_div]
  have hnum : ‖1 - x - (1 - a) * (1 - b)‖ ≤ 4 * t := by
    have e : 1 - x - (1 - a) * (1 - b) = a + b - a * b - x := by ring
    rw [e]
    have hb1 : ‖b‖ ≤ 1 := hb.trans (ht1.trans hq.le)
    calc ‖a + b - a * b - x‖ ≤ ‖a‖ + ‖b‖ + ‖a‖ * ‖b‖ + ‖x‖ := by
          have := norm_sub_le (a + b - a * b) x
          have := norm_sub_le (a + b) (a * b)
          have := norm_add_le a b
          have := norm_mul a b
          linarith
      _ ≤ t + t + t * 1 + t := by gcongr; exacts [ha.le, ha.le]
      _ = 4 * t := by ring
  have hden : (1 - ‖q‖) ^ 2 ≤ ‖(1 - a) * (1 - b)‖ := by
    rw [norm_mul, pow_two]
    have e1 : 1 - ‖q‖ ≤ ‖1 - a‖ := by
      have := norm_sub_norm_le (1 : ℂ) a; rw [norm_one] at this; linarith
    have e2 : 1 - ‖q‖ ≤ ‖1 - b‖ := by
      have := norm_sub_norm_le (1 : ℂ) b; rw [norm_one] at this; linarith [hb.trans ht1]
    exact mul_le_mul e1 e2 (by linarith) (norm_nonneg _)
  have hpos : 0 < (1 - ‖q‖) ^ 2 := by
    have : 0 < 1 - ‖q‖ := by linarith
    positivity
  calc ‖1 - x - (1 - a) * (1 - b)‖ / ‖(1 - a) * (1 - b)‖ ≤ 4 * t / (1 - ‖q‖) ^ 2 :=
        div_le_div₀ (by positivity) hnum hpos hden

/-- `c_j = (q²; q²)_jβ_j`. -/
def cc (q : ℂ) (α : ℕ → ℂ) (j : ℕ) : ℂ := (q ^ 2; q ^ 2)_j * beta q α j

/-- `S = Σ ‖α_r‖/‖q‖^r`. -/
def Ssum (q : ℂ) (α : ℕ → ℂ) : ℝ := ∑' r, ‖α r‖ / ‖q‖ ^ r

/-- The geometric constant of `c_{j+1} − c_j`. -/
def Cc (q : ℂ) (α : ℕ → ℂ) : ℝ := (4 * Bk q / (1 - ‖q‖) ^ 2 + Bk q) * Ssum q α

lemma Bk_nonneg {q : ℂ} (hq : ‖q‖ < 1) : 0 ≤ Bk q := by
  have := c0_pos hq; unfold Bk; positivity

lemma cc_succ_sub {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ)
    (hα : Summable fun r ↦ ‖α r‖ / ‖q‖ ^ r) (j : ℕ) :
    ‖cc q α (j + 1) - cc q α j‖ ≤ Cc q α * ‖q‖ ^ j := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hB := Bk_nonneg hq
  have h1q : 0 < 1 - ‖q‖ := by linarith
  set A : ℕ → ℝ := fun r ↦ ‖α r‖ / ‖q‖ ^ r
  have hA : ∀ r, ‖α r‖ = A r * ‖q‖ ^ r := fun r ↦ by
    simp only [A]; field_simp
  have hA0 : ∀ r, 0 ≤ A r := fun r ↦ by positivity
  have hS1 : ∑ r ∈ range (j + 1), A r ≤ Ssum q α :=
    hα.sum_le_tsum _ (fun r _ ↦ hA0 r)
  have hS2 : A (j + 1) ≤ Ssum q α := by
    have := hα.sum_le_tsum {j + 1} (fun r _ ↦ hA0 r)
    simpa [Ssum] using this
  rw [cc, cc, c_eq, c_eq, sum_range_succ (n := j + 1)]
  have e : ∑ r ∈ range (j + 1), α r * kap q (j + 1) r + α (j + 1) * kap q (j + 1) (j + 1) -
      ∑ r ∈ range (j + 1), α r * kap q j r =
      ∑ r ∈ range (j + 1), α r * (kap q j r * ((1 - q ^ 2 * (q ^ 2) ^ j) /
        ((1 - q * q ^ (j - r)) * (1 - q * q * q ^ (j + r))) - 1)) +
        α (j + 1) * kap q (j + 1) (j + 1) := by
    rw [add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun r hr ↦ ?_
    rw [kap_succ hq j r (by have := mem_range.1 hr; omega)]
    ring
  rw [e]
  have hterm : ∀ r ∈ range (j + 1), ‖α r * (kap q j r * ((1 - q ^ 2 * (q ^ 2) ^ j) /
      ((1 - q * q ^ (j - r)) * (1 - q * q * q ^ (j + r))) - 1))‖ ≤
      A r * (4 * Bk q / (1 - ‖q‖) ^ 2) * ‖q‖ ^ (j + 1) := fun r hr ↦ by
    have hr' : r ≤ j := by have := mem_range.1 hr; omega
    rw [norm_mul, norm_mul, hA r]
    have hk := kap_bound hq j r
    have hb := bracket_bound hq j r hr'
    have hp : ‖q‖ ^ r * ‖q‖ ^ (j + 1 - r) = ‖q‖ ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    calc A r * ‖q‖ ^ r * (‖kap q j r‖ * ‖(1 - q ^ 2 * (q ^ 2) ^ j) /
          ((1 - q * q ^ (j - r)) * (1 - q * q * q ^ (j + r))) - 1‖)
        ≤ A r * ‖q‖ ^ r * (Bk q * (4 * ‖q‖ ^ (j + 1 - r) / (1 - ‖q‖) ^ 2)) := by
          gcongr
      _ = A r * (4 * Bk q / (1 - ‖q‖) ^ 2) * (‖q‖ ^ r * ‖q‖ ^ (j + 1 - r)) := by ring
      _ = _ := by rw [hp]
  calc _ ≤ ‖∑ r ∈ range (j + 1), α r * (kap q j r * ((1 - q ^ 2 * (q ^ 2) ^ j) /
        ((1 - q * q ^ (j - r)) * (1 - q * q * q ^ (j + r))) - 1))‖ +
        ‖α (j + 1) * kap q (j + 1) (j + 1)‖ := norm_add_le _ _
    _ ≤ ∑ r ∈ range (j + 1), A r * (4 * Bk q / (1 - ‖q‖) ^ 2) * ‖q‖ ^ (j + 1) +
        A (j + 1) * ‖q‖ ^ (j + 1) * Bk q := by
        gcongr
        · exact (norm_sum_le _ _).trans (sum_le_sum hterm)
        · rw [norm_mul, hA]
          exact mul_le_mul_of_nonneg_left (kap_bound hq _ _) (by positivity)
    _ = (∑ r ∈ range (j + 1), A r) * (4 * Bk q / (1 - ‖q‖) ^ 2) * ‖q‖ ^ (j + 1) +
        A (j + 1) * ‖q‖ ^ (j + 1) * Bk q := by rw [sum_mul, sum_mul]
    _ ≤ Ssum q α * (4 * Bk q / (1 - ‖q‖) ^ 2) * ‖q‖ ^ (j + 1) +
        Ssum q α * ‖q‖ ^ (j + 1) * Bk q := by gcongr
    _ = Cc q α * ‖q‖ ^ j * ‖q‖ := by rw [Cc, pow_succ]; ring
    _ ≤ Cc q α * ‖q‖ ^ j := by
        have : 0 ≤ Cc q α * ‖q‖ ^ j := by
          have : 0 ≤ Ssum q α := tsum_nonneg hA0
          unfold Cc; positivity
        nlinarith

lemma cc_limit {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ)
    (hα : Summable fun r ↦ ‖α r‖ / ‖q‖ ^ r) :
    ∃ L : ℂ, ∀ j, ‖cc q α j - L‖ ≤ Cc q α * ‖q‖ ^ j / (1 - ‖q‖) := by
  have hu : ∀ n, dist (cc q α n) (cc q α (n + 1)) ≤ Cc q α * ‖q‖ ^ n := fun n ↦ by
    rw [dist_eq_norm, norm_sub_rev]; exact cc_succ_sub hq0 hq α hα n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq hu)
  exact ⟨L, fun j ↦ by
    rw [← dist_eq_norm]; exact dist_le_of_le_geometric_of_tendsto _ _ hq hu hL j⟩

/-! ### Dominated convergence on both sides -/

/-- `E = exp(1/(1 − ‖q‖))` bounds `‖(a; q)_r‖` for `‖a‖ ≤ 1`. -/
def E1 (q : ℂ) : ℝ := Real.exp (1 / (1 - ‖q‖))

lemma norm_poch_le_E1 {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1) (j : ℕ) : ‖(a; q)_j‖ ≤ E1 q := by
  refine (norm_poch_le hq j).trans (Real.exp_le_exp.2 ?_)
  have : 0 < 1 - ‖q‖ := by linarith
  gcongr

lemma tsum_ite_le (f : ℕ → ℂ) (N : ℕ) :
    ∑' r, (if r ≤ N then f r else 0) = ∑ r ∈ range (N + 1), f r := by
  rw [tsum_eq_sum (s := range (N + 1))
    (fun r hr ↦ ite_eq_right (by simpa [Nat.lt_succ_iff] using hr))]
  exact sum_congr rfl fun r hr ↦ ite_eq_left (by simpa [Nat.lt_succ_iff] using hr)

lemma gam_ne {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) : gam q N ≠ 0 := by
  have h1 : (-1; q)_N ≠ 0 :=
    norm_pos_iff.1 ((c0_pos hq).trans_le (norm_neg_one_poch_ge hq N))
  exact div_ne_zero h1 (poch_ne hq le_rfl N)

/-- The terms of the right side divided by `γ_N`. -/
def gR (q : ℂ) (α : ℕ → ℂ) (N r : ℕ) : ℂ :=
  if r ≤ N then (-1) ^ r * α r * ((q * q ^ (N - r); q)_r * ((1 - q) / (q * q ^ N; q)_(r + 1)) *
    ((1 + q ^ N) / 2)) else 0

lemma rhs_eq {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (N : ℕ) :
    (q; q)_N * (-q; q)_N * (∑ r ∈ range (N + 1),
      (-1) ^ r * α r / ((q; q)_(N - r) * (q * q; q)_(N + r))) / gam q N = ∑' r, gR q α N r := by
  simp only [gR]
  rw [tsum_ite_le, mul_sum, sum_div]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ N := by simpa [Nat.lt_succ_iff] using hr
  have hX := poch_ne hq le_rfl N
  have hY := poch_ne hq le_rfl (N - r)
  have hW := poch_ne hq (norm_sq_le hq) (N + r)
  have hZ2 := poch_ne hq (norm_pow_succ_le hq N) (r + 1)
  have hU : (-1; q)_N ≠ 0 :=
    norm_pos_iff.1 ((c0_pos hq).trans_le (norm_neg_one_poch_ge hq N))
  have r1 : (q * q ^ (N - r); q)_r = (q; q)_N / (q; q)_(N - r) := by
    rw [eq_div_iff hY, mul_comm, ← qPochhammer_add', Nat.sub_add_cancel hr']
  have r2 : (1 - q) / (q * q ^ N; q)_(r + 1) = (q; q)_N / (q * q; q)_(N + r) := by
    rw [div_eq_div_iff hZ2 hW]
    have e1 : (q; q)_(N + (r + 1)) = (q; q)_N * (q * q ^ N; q)_(r + 1) := qPochhammer_add' _ _
    have e2 : (q; q)_(N + r + 1) = (1 - q) * (q * q; q)_(N + r) := qPochhammer_succ
    rw [show N + (r + 1) = N + r + 1 by ring, e2] at e1
    linear_combination e1
  have r3 : (1 + q ^ N) / 2 = (-q; q)_N / (-1; q)_N := by
    rw [div_eq_div_iff two_ne_zero hU]
    have e1 : (-1; q)_(N + 1) = (1 - -1) * (-1 * q; q)_N := qPochhammer_succ
    have e2 : (-1; q)_(N + 1) = (-1; q)_N * (1 - -1 * q ^ N) := qPochhammer_succ'
    rw [neg_one_mul] at e1
    linear_combination e2.symm.trans e1
  rw [r1, r2, r3, gam]
  field_simp

lemma gR_tendsto {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (r : ℕ) :
    Tendsto (fun N ↦ gR q α N r) atTop (𝓝 ((-1) ^ r * α r * ((1 - q) / 2))) := by
  have h1 := tendsto_poch_one (q := q) (tendsto_pow_zero hq q r) r
  have h2 := tendsto_poch_one (q := q) (tendsto_pow_zero hq q 0) (r + 1)
  have h3 : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simp only [Nat.sub_zero] at h2
  have h := ((h1.mul ((tendsto_const_nhds (x := 1 - q)).div h2 one_ne_zero)).mul
    (((tendsto_const_nhds (x := (1 : ℂ))).add h3).div_const 2)).const_mul ((-1) ^ r * α r)
  rw [show (-1) ^ r * α r * ((1 - q) / 2) = (-1) ^ r * α r * (1 * ((1 - q) / 1) * ((1 + 0) / 2))
    by ring]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop r] with N hN
  simp only [gR, ite_eq_left hN, Pi.div_apply]

lemma gR_bound {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (N r : ℕ) :
    ‖gR q α N r‖ ≤ ‖α r‖ * (E1 q * (2 / c0 q)) := by
  have h0 := c0_pos hq
  unfold gR
  split_ifs with hr
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_mul,
      norm_div, norm_div]
    have b1 := norm_poch_le_E1 hq ((norm_pow_succ_le hq (N - r)).trans hq.le) (a := q * q ^ (N - r))
      r
    have b2 : ‖1 - q‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) q; rw [norm_one] at this; linarith
    have b3 := norm_poch_ge hq (norm_pow_succ_le hq N) (r + 1)
    have b4 : ‖1 + q ^ N‖ / ‖(2 : ℂ)‖ ≤ 1 := by
      rw [div_le_one (by norm_num)]
      have := norm_add_le (1 : ℂ) (q ^ N)
      rw [norm_one, norm_pow] at this
      have := pow_le_one₀ (n := N) (norm_nonneg q) hq.le
      norm_num; linarith
    have hE : 0 ≤ E1 q := (Real.exp_pos _).le
    calc ‖α r‖ * (‖(q * q ^ (N - r); q)_r‖ * (‖1 - q‖ / ‖(q * q ^ N; q)_(r + 1)‖) *
          (‖1 + q ^ N‖ / ‖(2 : ℂ)‖)) ≤ ‖α r‖ * (E1 q * (2 / c0 q) * 1) := by gcongr
      _ = _ := by ring
  · simp only [norm_zero]; have := (Real.exp_pos (1 / (1 - ‖q‖))); unfold E1; positivity

/-- The terms of the left side divided by `γ_N`, after removing `(−1)^jL`. -/
def gL (q : ℂ) (ε : ℕ → ℂ) (N j : ℕ) : ℂ := if j ≤ N then gam q (N - j) / gam q N * ε j else 0

lemma gam_ratio {q : ℂ} (hq : ‖q‖ < 1) (N j : ℕ) (hj : j ≤ N) :
    gam q (N - j) / gam q N = (q * q ^ (N - j); q)_j / (-1 * q ^ (N - j); q)_j := by
  have hX := poch_ne hq le_rfl (N - j)
  have hU : (-1; q)_(N - j) ≠ 0 :=
    norm_pos_iff.1 ((c0_pos hq).trans_le (norm_neg_one_poch_ge hq _))
  have e1 : (q; q)_N = (q; q)_(N - j) * (q * q ^ (N - j); q)_j := by
    rw [← qPochhammer_add', Nat.sub_add_cancel hj]
  have e2 : (-1; q)_N = (-1; q)_(N - j) * (-1 * q ^ (N - j); q)_j := by
    rw [← qPochhammer_add', Nat.sub_add_cancel hj]
  have hg := gam_ne hq N
  simp only [gam] at hg ⊢
  rw [e1, e2] at hg ⊢
  have h1 : (-1 * q ^ (N - j); q)_j ≠ 0 := fun h ↦ hg (by rw [h]; simp)
  field_simp

lemma gam_ratio_bound {q : ℂ} (hq : ‖q‖ < 1) (N j : ℕ) :
    ‖gam q (N - j) / gam q N‖ ≤ (E1 q / c0 q) / (c0 q / E1 q) := by
  have h0 := c0_pos hq
  have hE : 0 < E1 q := Real.exp_pos _
  rw [norm_div]
  have hup : ‖gam q (N - j)‖ ≤ E1 q / c0 q := by
    rw [gam, norm_div]
    exact div_le_div₀ hE.le (norm_poch_le_E1 hq (by simp) _) h0 (norm_poch_ge hq le_rfl _)
  have hlo : c0 q / E1 q ≤ ‖gam q N‖ := by
    rw [gam, norm_div]
    exact div_le_div₀ (norm_nonneg _) (norm_neg_one_poch_ge hq N) (by
      exact norm_pos_iff.2 (poch_ne hq le_rfl N)) (norm_poch_le_E1 hq (by simpa using hq.le) N)
  exact div_le_div₀ (by positivity) hup (by positivity) hlo

lemma gL_tendsto {q : ℂ} (hq : ‖q‖ < 1) (ε : ℕ → ℂ) (j : ℕ) :
    Tendsto (fun N ↦ gL q ε N j) atTop (𝓝 (ε j)) := by
  have h1 := tendsto_poch_one (q := q) (tendsto_pow_zero hq q j) j
  have h2 := tendsto_poch_one (q := q) (tendsto_pow_zero hq (-1) j) j
  have h := (h1.div h2 one_ne_zero).mul_const (ε j)
  rw [show ε j = 1 / 1 * ε j by ring]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop j] with N hN
  simp only [gL, ite_eq_left hN, gam_ratio hq N j hN, Pi.div_apply]

lemma lhs_eq {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (L : ℂ) (N : ℕ) :
    (∑ j ∈ range (N + 1), gam q (N - j) * ((-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j)) / gam q N =
      L * ((1 + q ^ N) / 2) + ∑' j, gL q (fun j ↦ (-1) ^ j * (cc q α j - L)) N j := by
  simp only [gL]
  rw [tsum_ite_le]
  have hg := gam_ne hq N
  have e : ∀ j ∈ range (N + 1), gam q (N - j) * ((-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j) =
      L * ((-1) ^ j * gam q (N - j)) + gam q (N - j) * ((-1) ^ j * (cc q α j - L)) :=
    fun j _ ↦ by rw [cc]; ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, alt_gam hq, add_div, sum_div]
  congr 1
  · field_simp
  · exact sum_congr rfl fun j _ ↦ by ring

lemma sum_neg_one_pow_even (M : ℕ) : ∑ j ∈ range (2 * M), (-1 : ℂ) ^ j = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      pow_succ, pow_mul]
    simp

/-- **Bailey's lemma (2.5) with averaged partial sums**: for `0 < ‖q‖ < 1`,
`Σ‖α_r‖/‖q‖^r < ∞` and `β_j = Σ_{r≤j} α_r/((q)_{j−r}(q²; q)_{j+r})`, the averages of the
partial sums of `Σ_j (−1)^j(q²; q²)_jβ_j` with `2M` and `2M + 1` terms converge to
`((1 − q)/2)Σ_r (−1)^rα_r`. -/
theorem tendsto_avg {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ)
    (hα : Summable fun r ↦ ‖α r‖ / ‖q‖ ^ r) :
    Tendsto (fun M ↦ (∑ j ∈ range (2 * M), (-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j +
      ∑ j ∈ range (2 * M + 1), (-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j) / 2) atTop
      (𝓝 ((1 - q) / 2 * ∑' r, (-1) ^ r * α r)) := by
  obtain ⟨L, hL⟩ := cc_limit hq0 hq α hα
  set ε : ℕ → ℂ := fun j ↦ (-1) ^ j * (cc q α j - L) with hε
  have hε_le : ∀ j, ‖ε j‖ ≤ Cc q α / (1 - ‖q‖) * ‖q‖ ^ j := fun j ↦ by
    rw [hε, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have := hL j; rw [mul_div_right_comm] at this; exact this
  have hεs : Summable fun j ↦ ‖ε j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hε_le
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)
  have hεS : Summable ε := hεs.of_norm
  have hαs : Summable fun r ↦ ‖α r‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun r ↦ le_div_self (norm_nonneg _) (pow_pos (norm_pos_iff.2 hq0) r)
      (pow_le_one₀ (norm_nonneg q) hq.le)) hα
  -- the right side divided by `γ_N`
  have hR : Tendsto (fun N ↦ ∑' r, gR q α N r) atTop
      (𝓝 (∑' r, (-1) ^ r * α r * ((1 - q) / 2))) :=
    tendsto_tsum_of_dominated_convergence (hαs.mul_right _) (gR_tendsto hq α)
      (Eventually.of_forall fun N r ↦ gR_bound hq α N r)
  -- the left side divided by `γ_N`
  have hLt : Tendsto (fun N ↦ L * ((1 + q ^ N) / 2) + ∑' j, gL q ε N j) atTop
      (𝓝 (L * ((1 + 0) / 2) + ∑' j, ε j)) := by
    refine ((((tendsto_const_nhds).add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).div_const
      2).const_mul L).add ?_
    refine tendsto_tsum_of_dominated_convergence (hεs.mul_left ((E1 q / c0 q) / (c0 q / E1 q)))
      (gL_tendsto hq ε) (Eventually.of_forall fun N j ↦ ?_)
    unfold gL
    split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (gam_ratio_bound hq N j) (norm_nonneg _)
    · rw [norm_zero]
      have := c0_pos hq; have : 0 < E1 q := Real.exp_pos _
      positivity
  have heq : ∀ N, L * ((1 + q ^ N) / 2) + ∑' j, gL q ε N j = ∑' r, gR q α N r := fun N ↦ by
    rw [← lhs_eq hq α L N, ← rhs_eq hq α N, finite_identity hq0 hq α N]
  have hval : L * ((1 + 0) / 2) + ∑' j, ε j = ∑' r, (-1) ^ r * α r * ((1 - q) / 2) :=
    tendsto_nhds_unique (hLt.congr heq) hR
  rw [tsum_mul_right] at hval
  rw [show (1 - q) / 2 * ∑' r, (-1) ^ r * α r = L * ((1 + 0) / 2) + ∑' j, ε j by
    rw [hval]; ring]
  -- the averaged partial sums
  have hP : ∀ N, ∑ j ∈ range N, (-1) ^ j * (q ^ 2; q ^ 2)_j * beta q α j =
      L * ∑ j ∈ range N, (-1 : ℂ) ^ j + ∑ j ∈ range N, ε j := fun N ↦ by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by simp only [hε, cc]; ring
  have hT := hεS.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h2' : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hlim := ((((hT.comp h2).add (hT.comp h2')).div_const 2).const_add (L * ((1 + 0) / 2)))
  rw [show L * ((1 + 0) / 2) + (∑' j, ε j + ∑' j, ε j) / 2 = L * ((1 + 0) / 2) + ∑' j, ε j by
    ring] at hlim
  refine hlim.congr' (Eventually.of_forall fun M ↦ ?_)
  simp only [Function.comp, hP, sum_range_succ (n := 2 * M), sum_neg_one_pow_even, pow_mul]
  simp
  ring

end QSeries.Analytic.BaileyAvg
