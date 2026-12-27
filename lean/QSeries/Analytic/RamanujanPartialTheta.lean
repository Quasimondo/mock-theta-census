module

public import QSeries.Analytic.RogersFineInf
import Mathlib.Tactic

/-!
# Ramanujan's partial theta identity `Σ qⁿ/((aq)_n(bq)_n)`, analytic, for all `‖Q‖ < 1`

For `‖Q‖ < 1`, `a ≠ 0` and `a, b ∉ Q^{−ℕ_{>0}}` (all `(aQ; Q)_n, (bQ; Q)_n ≠ 0`), with
`G(β, c) = Σ_n (−c)ⁿQ^{n(n−1)/2}/(β; Q)_n` (`RogersFineInf.Gs`):

  `Σ_n Qⁿ/((aQ; Q)_n(bQ; Q)_n) = (1 − a⁻¹)·G(bQ, bQ/a)
      + Σ_n (−bQ/a)ⁿQ^{n(n−1)/2} / (a(aQ; Q)_∞(bQ; Q)_∞)`   (`hasSum_two`).

This is Ramanujan's identity from the Lost Notebook stated by Andrews (1979, Amer. Math. Monthly 86,
"An introduction to Ramanujan's lost notebook"). Proof: the one-step equation
`L(b) = 1 − a⁻¹ + 1/(a(aQ)_∞(bQ)_∞) − bQ/(a(1 − bQ))·L(bQ)` (`one_step`, a telescoping sum on
`1/((aQ)_n(bQ²)_n)`), iterated `N` times (`iterate`), with remainder `→ 0`.

At `(a, b) ↦ (a⁻¹, a)` and with the Rogers–Fine identity as `α → ∞` this gives Andrews' identity
(Lost Notebook II; Andrews 1981, "Ramanujan's lost notebook I: partial θ-functions")
(`hasSum_andrews`):

  `Σ_n Qⁿ/((aQ; Q)_n(Q/a; Q)_n) = (1 − a)Σ_n (−1)ⁿa^{3n}Q^{n(3n+1)/2}(1 − a²Q^{2n+1})
      + a/((aQ; Q)_∞(Q/a; Q)_∞)·Σ_n (−1)ⁿa^{2n}Q^{n(n+1)/2}`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.RamanujanPartialTheta

open QSeries.Analytic.RogersFineZero QSeries.Analytic.RogersFineInf

/-- The terms `Qⁿ/((aQ; Q)_n(bQ; Q)_n)`. -/
def u (Q a b : ℂ) (n : ℕ) : ℂ := Q ^ n / ((a * Q; Q)_n * (b * Q; Q)_n)

/-- `L(a, b) = Σ_n Qⁿ/((aQ; Q)_n(bQ; Q)_n)`. -/
def Ls (Q a b : ℂ) : ℂ := ∑' n : ℕ, u Q a b n

/-- The partial theta terms `(−c)ⁿQ^{n(n−1)/2}`. -/
def th (Q c : ℂ) (n : ℕ) : ℂ := (-c) ^ n * Q ^ n.choose 2

lemma inf_ne {Q x : ℂ} (hQ : ‖Q‖ < 1) (hx : ∀ n, (x; Q)_n ≠ 0) : (x; Q)_∞ ≠ 0 :=
  QSeries.Analytic.qPochhammerInf_ne_zero x hQ fun i h ↦ hx (i + 1) (by
    rw [qPochhammer_succ', h, sub_self, mul_zero])

lemma norm_u_le {Q a b : ℂ} {C1 C2 : ℝ} (hC1 : ∀ n, ‖((a * Q; Q)_n)⁻¹‖ ≤ C1)
    (hC2 : ∀ n, ‖((b * Q; Q)_n)⁻¹‖ ≤ C2) (n : ℕ) : ‖u Q a b n‖ ≤ C1 * C2 * ‖Q‖ ^ n := by
  rw [u, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_pow]
  calc ‖Q‖ ^ n * (‖((a * Q; Q)_n)⁻¹‖ * ‖((b * Q; Q)_n)⁻¹‖) ≤ ‖Q‖ ^ n * (C1 * C2) := by
        gcongr
        · exact (norm_nonneg _).trans (hC1 0)
        · exact hC1 n
        · exact hC2 n
    _ = _ := by ring

lemma summable_u {Q a b : ℂ} (hQ : ‖Q‖ < 1) (ha : ∀ n, (a * Q; Q)_n ≠ 0)
    (hb : ∀ n, (b * Q; Q)_n ≠ 0) : Summable (u Q a b) := by
  obtain ⟨C1, hC1⟩ := inv_bdd hQ ha
  obtain ⟨C2, hC2⟩ := inv_bdd hQ hb
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left (C1 * C2)) (norm_u_le hC1 hC2)

lemma summable_th {Q : ℂ} (hQ : ‖Q‖ < 1) (c : ℂ) : Summable (th Q c) := by
  refine Summable.of_norm_bounded (summable_pow_choose (norm_nonneg c) (norm_nonneg Q) hQ)
    fun n ↦ ?_
  rw [th, norm_mul, norm_pow, norm_pow, norm_neg]

/-- The one-step equation `a(1 − bQ)L(b) + bQ·L(bQ) = (a − 1)(1 − bQ) + 1/((aQ)_∞(bQ²)_∞)`. -/
lemma one_step0 {Q a b : ℂ} (hQ : ‖Q‖ < 1) (ha : ∀ n, (a * Q; Q)_n ≠ 0)
    (hb : ∀ n, (b * Q; Q)_n ≠ 0) :
    a * (1 - b * Q) * Ls Q a b + b * Q * Ls Q a (b * Q) =
      (a - 1) * (1 - b * Q) + 1 / ((a * Q; Q)_∞ * (b * Q * Q; Q)_∞) := by
  have hbQ : ∀ n, (b * Q * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hb 1 n; rwa [pow_one] at this
  have hs1 := summable_u hQ ha hb
  have hs2 := summable_u hQ ha hbQ
  set t : ℕ → ℂ := fun n ↦ a * (1 - b * Q) * u Q a b n + b * Q * u Q a (b * Q) n with ht
  have hts : HasSum t (a * (1 - b * Q) * Ls Q a b + b * Q * Ls Q a (b * Q)) :=
    (hs1.hasSum.mul_left _).add (hs2.hasSum.mul_left _)
  set V : ℕ → ℂ := fun n ↦ 1 / ((a * Q; Q)_n * (b * Q * Q; Q)_n) with hV
  have hVt : Tendsto V atTop (𝓝 (1 / ((a * Q; Q)_∞ * (b * Q * Q; Q)_∞))) :=
    tendsto_const_nhds.div ((QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf _ hQ).mul
      (QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf _ hQ))
      (mul_ne_zero (inf_ne hQ ha) (inf_ne hQ hbQ))
  have hstep : ∀ n, t (n + 1) = V (n + 1) - V n := by
    intro n
    have e1 : (a * Q; Q)_(n + 1) = (a * Q; Q)_n * (1 - a * Q * Q ^ n) := qPochhammer_succ'
    have e2 : (b * Q; Q)_(n + 1) = (1 - b * Q) * (b * Q * Q; Q)_n := qPochhammer_succ
    have e3 : (b * Q * Q; Q)_(n + 1) = (b * Q * Q; Q)_n * (1 - b * Q * Q * Q ^ n) :=
      qPochhammer_succ'
    have h1 := ha (n + 1)
    have h2 := hb (n + 1)
    have h3 := hbQ (n + 1)
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    have f1 : (1 : ℂ) - a * Q * Q ^ n ≠ 0 := right_ne_zero_of_mul h1
    have f2 : (1 : ℂ) - b * Q ≠ 0 := left_ne_zero_of_mul h2
    have f3 : (1 : ℂ) - b * Q * Q * Q ^ n ≠ 0 := right_ne_zero_of_mul h3
    have g1 := ha n
    have g3 := hbQ n
    simp only [ht, hV, u]
    rw [e1, e2, e3]
    generalize (a * Q; Q)_n = A at *
    generalize (b * Q * Q; Q)_n = B at *
    generalize hF1 : 1 - a * Q * Q ^ n = F1 at *
    generalize hF2 : 1 - b * Q = F2 at *
    generalize hF3 : 1 - b * Q * Q * Q ^ n = F3 at *
    field_simp
    subst hF1 hF2 hF3
    ring
  have hsum1 : HasSum (fun n ↦ t (n + 1)) (1 / ((a * Q; Q)_∞ * (b * Q * Q; Q)_∞) - 1) := by
    have hsumm : Summable (fun n ↦ t (n + 1)) := (summable_nat_add_iff 1).mpr hts.summable
    refine hsumm.hasSum_iff_tendsto_nat.mpr ?_
    have e : (fun N ↦ ∑ n ∈ range N, t (n + 1)) = fun N ↦ V N - V 0 := funext fun N ↦ by
      rw [funext hstep]; exact sum_range_sub V N
    rw [e, show V 0 = 1 by simp [hV]]
    exact hVt.sub tendsto_const_nhds
  have h := (hasSum_nat_add_iff' 1).mpr hts
  simp only [sum_range_one] at h
  have := h.unique hsum1
  have ht0 : t 0 = a * (1 - b * Q) + b * Q := by simp [ht, u]
  rw [ht0] at this
  linear_combination this

/-- The one-step equation solved for `L(b)`. -/
lemma one_step {Q a b : ℂ} (hQ : ‖Q‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n, (a * Q; Q)_n ≠ 0)
    (hb : ∀ n, (b * Q; Q)_n ≠ 0) :
    Ls Q a b = (1 - a⁻¹) + 1 / (a * ((a * Q; Q)_∞ * (b * Q; Q)_∞)) +
      -(b * Q / (a * (1 - b * Q))) * Ls Q a (b * Q) := by
  have h := one_step0 hQ ha hb
  have f2 : (1 : ℂ) - b * Q ≠ 0 := by have := hb 1; rwa [qPochhammer_one] at this
  have hbQ : ∀ n, (b * Q * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hb 1 n; rwa [pow_one] at this
  have hi1 := inf_ne hQ ha
  have hi2 := inf_ne hQ hbQ
  rw [QSeries.Analytic.qPochhammerInf_eq_one_sub_mul (b * Q) hQ]
  generalize (a * Q; Q)_∞ = X at *
  generalize (b * Q * Q; Q)_∞ = Y at *
  generalize Ls Q a b = L1 at *
  generalize Ls Q a (b * Q) = L2 at *
  field_simp
  field_simp at h
  linear_combination h

/-- The coefficients `(−bQ/a)ⁿQ^{n(n−1)/2}/(bQ; Q)_n` of the iteration. -/
def cf (Q a b : ℂ) (n : ℕ) : ℂ := (-(b / a * Q)) ^ n * Q ^ n.choose 2 / (b * Q; Q)_n

lemma iterate {Q a b : ℂ} (hQ : ‖Q‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n, (a * Q; Q)_n ≠ 0)
    (hb : ∀ n, (b * Q; Q)_n ≠ 0) (N : ℕ) :
    Ls Q a b = ∑ k ∈ range N, ((1 - a⁻¹) * cf Q a b k +
        th Q (b / a * Q) k / (a * ((a * Q; Q)_∞ * (b * Q; Q)_∞))) +
      cf Q a b N * Ls Q a (b * Q ^ N) := by
  induction N with
  | zero => simp [cf]
  | succ N ih =>
    have hbN : ∀ n, (b * Q ^ N * Q; Q)_n ≠ 0 := fun n ↦ by
      have := poch_shift_ne hb N n; rwa [show b * Q * Q ^ N = b * Q ^ N * Q by ring] at this
    have hst := one_step hQ ha0 ha hbN
    rw [show b * Q ^ N * Q = b * Q ^ (N + 1) by ring] at hst
    have hsplit := QSeries.Analytic.qPochhammerInf_eq_qPochhammer_mul (b * Q) hQ N
    rw [show b * Q * Q ^ N = b * Q ^ (N + 1) by ring] at hsplit
    have e1 : (b * Q; Q)_(N + 1) = (b * Q; Q)_N * (1 - b * Q ^ (N + 1)) := by
      rw [qPochhammer_succ']; ring
    have h1 := hb (N + 1)
    rw [e1] at h1
    have f1 : (1 : ℂ) - b * Q ^ (N + 1) ≠ 0 := right_ne_zero_of_mul h1
    have g1 := hb N
    have hi1 := inf_ne hQ ha
    have hi2 : (b * Q ^ (N + 1); Q)_∞ ≠ 0 := by
      have := inf_ne hQ hbN; rwa [show b * Q ^ N * Q = b * Q ^ (N + 1) by ring] at this
    have key : cf Q a b N * (1 - a⁻¹ + 1 / (a * ((a * Q; Q)_∞ * (b * Q ^ (N + 1); Q)_∞)) +
        -(b * Q ^ (N + 1) / (a * (1 - b * Q ^ (N + 1)))) * Ls Q a (b * Q ^ (N + 1))) =
        ((1 - a⁻¹) * cf Q a b N + th Q (b / a * Q) N / (a * ((a * Q; Q)_∞ * (b * Q; Q)_∞))) +
        cf Q a b (N + 1) * Ls Q a (b * Q ^ (N + 1)) := by
      rw [hsplit, cf, cf, th, e1, choose_succ]
      obtain ⟨c, rfl⟩ : ∃ c, b = c * a := ⟨b / a, by field_simp⟩
      rw [mul_div_cancel_right₀ c ha0]
      generalize (c * a * Q; Q)_N = B at *
      generalize (a * Q; Q)_∞ = X at *
      generalize (c * a * Q ^ (N + 1); Q)_∞ = Y at *
      generalize Ls Q a (c * a * Q ^ (N + 1)) = L at *
      field_simp
      ring
    rw [ih, hst, sum_range_succ]
    linear_combination key

/-- **Ramanujan's two-parameter partial theta identity** (Andrews 1979): for `‖Q‖ < 1`, `a ≠ 0`
and all `(aQ; Q)_n, (bQ; Q)_n ≠ 0`, `Σ_n Qⁿ/((aQ; Q)_n(bQ; Q)_n) = (1 − a⁻¹)·G(bQ, bQ/a)
+ Σ_n (−bQ/a)ⁿQ^{n(n−1)/2}/(a(aQ; Q)_∞(bQ; Q)_∞)`. -/
theorem hasSum_two {Q a b : ℂ} (hQ : ‖Q‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n, (a * Q; Q)_n ≠ 0)
    (hb : ∀ n, (b * Q; Q)_n ≠ 0) :
    HasSum (u Q a b) ((1 - a⁻¹) * Gs Q (b * Q) (b / a * Q) +
      (∑' n, th Q (b / a * Q) n) / (a * ((a * Q; Q)_∞ * (b * Q; Q)_∞))) := by
  set D : ℂ := a * ((a * Q; Q)_∞ * (b * Q; Q)_∞) with hD
  have hcs : Summable (cf Q a b) := summable_G_terms (c := b / a * Q) hQ hb
  have hts := summable_th hQ (b / a * Q)
  have hS : HasSum (fun k ↦ (1 - a⁻¹) * cf Q a b k + th Q (b / a * Q) k / D)
      ((1 - a⁻¹) * Gs Q (b * Q) (b / a * Q) + (∑' n, th Q (b / a * Q) n) / D) := by
    rw [show Gs Q (b * Q) (b / a * Q) = ∑' n, cf Q a b n from rfl]
    exact (hcs.hasSum.mul_left _).add (hts.hasSum.div_const _)
  -- the remainder
  obtain ⟨C1, hC1⟩ := inv_bdd hQ ha
  obtain ⟨C2, hC2⟩ := inv_bdd hQ hb
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  set E := Real.exp (‖b * Q‖ / (1 - ‖Q‖)) with hE
  have hLb : ∀ N, ‖Ls Q a (b * Q ^ N)‖ ≤ ∑' n : ℕ, C1 * (C2 * E) * ‖Q‖ ^ n := by
    intro N
    have hb2 : ∀ n, ‖((b * Q ^ N * Q; Q)_n)⁻¹‖ ≤ C2 * E := by
      intro n
      have hsplit : (b * Q; Q)_(N + n) = (b * Q; Q)_N * (b * Q * Q ^ N; Q)_n :=
        qPochhammer_add' _ _
      have hX : (b * Q ^ N * Q; Q)_n = (b * Q; Q)_(N + n) / (b * Q; Q)_N := by
        rw [show b * Q ^ N * Q = b * Q * Q ^ N by ring, hsplit]; field_simp [hb N]
      rw [hX, inv_div, norm_div, div_eq_inv_mul, ← norm_inv]
      exact mul_le_mul (hC2 _) (QSeries.Analytic.BaileyAvg.norm_poch_le hQ N) (norm_nonneg _)
        hC20
    have hg := (summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left (C1 * (C2 * E))
    exact tsum_of_norm_bounded hg.hasSum (norm_u_le hC1 hb2)
  set M := ∑' n : ℕ, C1 * (C2 * E) * ‖Q‖ ^ n with hM
  have hr : Tendsto (fun N ↦ cf Q a b N * Ls Q a (b * Q ^ N)) atTop (𝓝 0) := by
    have hc0 := hcs.tendsto_atTop_zero
    refine squeeze_zero_norm (a := fun N ↦ ‖cf Q a b N‖ * M) (fun N ↦ ?_) ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hLb N) (norm_nonneg _)
    · simpa using hc0.norm.mul_const M
  have hpart : Tendsto (fun N ↦ ∑ k ∈ range N,
      ((1 - a⁻¹) * cf Q a b k + th Q (b / a * Q) k / D)) atTop (𝓝 (Ls Q a b)) := by
    have e : (fun N ↦ ∑ k ∈ range N, ((1 - a⁻¹) * cf Q a b k + th Q (b / a * Q) k / D)) =
        fun N ↦ Ls Q a b - cf Q a b N * Ls Q a (b * Q ^ N) := funext fun N ↦ by
      rw [iterate hQ ha0 ha hb N]; ring
    rw [e]
    simpa using (tendsto_const_nhds (x := Ls Q a b)).sub hr
  have hval := tendsto_nhds_unique hpart hS.tendsto_sum_nat
  rw [← hval]
  exact (summable_u hQ ha hb).hasSum

lemma Bp_eq (a Q : ℂ) (n : ℕ) : Bp Q (a * Q) (a ^ 2 * Q) n = (a * Q) ^ n * (a * Q; Q)_n := by
  induction n with
  | zero => simp [Bp]
  | succ n ih =>
    rw [Bp, prod_range_succ, ← Bp, ih, qPochhammer_succ']
    ring

/-- **Andrews' identity** (Ramanujan's Lost Notebook; Andrews 1981): for `‖Q‖ < 1`, `a ≠ 0` and
all `(aQ; Q)_n, (Q/a; Q)_n ≠ 0`, `Σ_n Qⁿ/((aQ; Q)_n(Q/a; Q)_n)
= (1 − a)Σ_n (−1)ⁿa^{3n}Q^{n(3n+1)/2}(1 − a²Q^{2n+1})
+ a/((aQ)_∞(Q/a)_∞)·Σ_n (−1)ⁿa^{2n}Q^{n(n+1)/2}`,
with the first series convergent. -/
theorem hasSum_andrews {Q a : ℂ} (hQ : ‖Q‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n, (a * Q; Q)_n ≠ 0)
    (ha2 : ∀ n, (Q / a; Q)_n ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * a ^ (3 * n) * Q ^ (3 * n.choose 2 + 2 * n) *
        (1 - a ^ 2 * Q ^ (2 * n + 1)))
      (Gs Q (a * Q) (a ^ 2 * Q)) ∧
    HasSum (fun n : ℕ ↦ Q ^ n / ((a * Q; Q)_n * (Q / a; Q)_n))
      ((1 - a) * ∑' n : ℕ, (-1) ^ n * a ^ (3 * n) * Q ^ (3 * n.choose 2 + 2 * n) *
          (1 - a ^ 2 * Q ^ (2 * n + 1)) +
        a / ((a * Q; Q)_∞ * (Q / a; Q)_∞) *
          ∑' n : ℕ, (-1) ^ n * a ^ (2 * n) * Q ^ (n + 1).choose 2) := by
  have ha' : ∀ n, (a⁻¹ * Q; Q)_n ≠ 0 := fun n ↦ by rw [inv_mul_eq_div]; exact ha2 n
  have h2 := hasSum_two hQ (inv_ne_zero ha0) ha' ha
  have hRF := hasSum_rfInf (c := a ^ 2 * Q) hQ ha
  have hR : R Q (a * Q) (a ^ 2 * Q) = fun n : ℕ ↦ (-1) ^ n * a ^ (3 * n) *
      Q ^ (3 * n.choose 2 + 2 * n) * (1 - a ^ 2 * Q ^ (2 * n + 1)) := by
    funext n
    have hn := ha n
    rw [R, Bp_eq]
    field_simp
    rw [show (-(a ^ 2 * Q)) ^ n = (-1) ^ n * a ^ (2 * n) * Q ^ n by
      rw [neg_pow, mul_pow, pow_mul]; ring]
    rw [mul_pow, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_succ]
    ring
  rw [hR] at hRF
  refine ⟨hRF, ?_⟩
  have e1 : (fun n : ℕ ↦ Q ^ n / ((a * Q; Q)_n * (Q / a; Q)_n)) = u Q a⁻¹ a := by
    funext n; rw [u, inv_mul_eq_div, mul_comm ((a * Q; Q)_n)]
  have e2 : a / a⁻¹ * Q = a ^ 2 * Q := by field_simp
  have e3 : (fun n ↦ th Q (a ^ 2 * Q) n) =
      fun n : ℕ ↦ (-1) ^ n * a ^ (2 * n) * Q ^ (n + 1).choose 2 := by
    funext n
    rw [th, choose_succ, neg_pow, mul_pow, pow_mul, pow_add]
    ring
  rw [e1]
  rw [e2, e3, inv_inv, inv_mul_eq_div] at h2
  rw [hRF.tsum_eq]
  convert h2 using 2
  rw [inv_mul_eq_div, div_div_eq_mul_div]
  ring

end QSeries.Analytic.RamanujanPartialTheta
