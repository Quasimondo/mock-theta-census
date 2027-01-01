module

public import MockTheta.N77AC2P405b
import Mathlib.Tactic

/-!
# v286 Lemma P405 (c): `g₃,₁(w⁻¹; Q⁻¹) − g₃,₂(w⁻¹; Q⁻¹) = w/((w; Q)_∞(Q/w; Q)_∞)`

`g₃,₂(w; Q) = −1/w + 1/(w(1 − w))·Σ_n Q^{n²}/((wQ; Q)_n(Q/w; Q)_n)` (`n77_ac2_g32`). The proof is
the text's: invert the Pochhammer symbols termwise and telescope `T_n = w/((w; Q)_n(Q/w; Q)_n)`.
The consequence for `g₃,₁(w⁻¹; Q⁻¹)` is proved given the formula of Entry 9.5.1 of Ramanujan's
Lost Notebook for `g₃,₂(w⁻¹; Q⁻¹)` (an explicit hypothesis).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic.RogersFineInf QSeries.Analytic.RogersFineZero

/-- The terms `Q^{n²}/((wQ; Q)_n(Q/w; Q)_n)` of `g₃,₂(w; Q)`. -/
def n77_ac2_g32t (w Q : ℂ) (n : ℕ) : ℂ := Q ^ (n ^ 2) / ((w * Q; Q)_n * (Q / w; Q)_n)

/-- `g₃,₂(w; Q) = −1/w + 1/(w(1 − w))·Σ_n Q^{n²}/((wQ; Q)_n(Q/w; Q)_n)`. -/
def n77_ac2_g32 (w Q : ℂ) : ℂ := -1 / w + 1 / (w * (1 - w)) * ∑' n : ℕ, n77_ac2_g32t w Q n

/-- The terms `Q^{n+1}/((w; Q)_{n+1}(Q/w; Q)_{n+1})` (`g₃,₁(w⁻¹; Q⁻¹)` after inversion). -/
def n77_ac2_g31it (w Q : ℂ) (n : ℕ) : ℂ := Q ^ (n + 1) / ((w; Q)_(n + 1) * (Q / w; Q)_(n + 1))

/-- The terms `Qⁿ/((wQ; Q)_n(Q/w; Q)_n)` (`g₃,₂(w⁻¹; Q⁻¹)` after inversion). -/
def n77_ac2_g32it (w Q : ℂ) (n : ℕ) : ℂ := Q ^ n / ((w * Q; Q)_n * (Q / w; Q)_n)

lemma n77_ac2_choose_two (n : ℕ) : n.choose 2 * 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [choose_succ]; nlinarith [ih]

lemma n77_ac2_poch_inv_eq {a Q : ℂ} (ha : a ≠ 0) (hQ : Q ≠ 0) (m : ℕ) :
    (a⁻¹; Q⁻¹)_m = (-1) ^ m * (a; Q)_m / (a ^ m * Q ^ m.choose 2) := by
  have h := n77_ac1_poch_inv (a := a) (q := Q) ha hQ m
  have hX : a ^ m * Q ^ m.choose 2 ≠ 0 := by positivity
  rw [eq_div_iff hX, ← mul_assoc, h]

lemma n77_ac2_g31t_inv {w Q : ℂ} (hQ : Q ≠ 0) (hw0 : w ≠ 0) (hw : ∀ k : ℕ, w * Q ^ k ≠ 1)
    (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1) (n : ℕ) :
    n77_ac1_g31t w⁻¹ Q⁻¹ n = n77_ac2_g31it w Q n := by
  have hp1 := n77_ac2_poch_ne hw (n + 1)
  have hp2 := n77_ac2_poch_ne hw2 (n + 1)
  have hQw : Q / w ≠ 0 := div_ne_zero hQ hw0
  have hc := n77_ac2_choose_two (n + 1)
  rw [n77_ac1_g31t, n77_ac2_g31it, show Q⁻¹ / w⁻¹ = (Q / w)⁻¹ by field_simp,
    n77_ac2_poch_inv_eq hw0 hQ, n77_ac2_poch_inv_eq hQw hQ, inv_pow,
    div_pow (Q : ℂ) w (n + 1)]
  field_simp
  rw [← pow_mul, ← pow_mul, Even.neg_one_pow ⟨n + 1, by ring⟩, mul_one]
  congr 1; nlinarith [hc]

lemma n77_ac2_g32t_inv {w Q : ℂ} (hQ : Q ≠ 0) (hw0 : w ≠ 0) (hw : ∀ k : ℕ, w * Q ^ k ≠ 1)
    (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1) (n : ℕ) :
    n77_ac2_g32t w⁻¹ Q⁻¹ n = n77_ac2_g32it w Q n := by
  have hp1 : (w * Q; Q)_n ≠ 0 := by
    have := poch_shift_ne (n77_ac2_poch_ne hw) 1 n; rwa [pow_one] at this
  have hp2 := n77_ac2_poch_ne hw2 n
  have hQw : Q / w ≠ 0 := div_ne_zero hQ hw0
  have hwQ : w * Q ≠ 0 := mul_ne_zero hw0 hQ
  have hc := n77_ac2_choose_two n
  rw [n77_ac2_g32t, n77_ac2_g32it, show Q⁻¹ / w⁻¹ = (Q / w)⁻¹ by field_simp,
    show w⁻¹ * Q⁻¹ = (w * Q)⁻¹ by rw [mul_inv],
    n77_ac2_poch_inv_eq hwQ hQ, n77_ac2_poch_inv_eq hQw hQ, inv_pow, div_pow (Q : ℂ) w n,
    mul_pow]
  field_simp
  rw [← pow_mul, ← pow_mul, Even.neg_one_pow ⟨n, by ring⟩, mul_one, ← pow_add]
  congr 1; nlinarith [hc]

/-- The formula of Ramanujan's Lost Notebook Entry 9.5.1 (Bringmann–Folsom–Rhoades
Theorem 3.2 (3.2)): `g₃,₂(w⁻¹; Q⁻¹) = ψ₁(w; Q)
+ w/((w; Q)_∞(Q/w; Q)_∞)·Σ_{n≥1}(−1)ⁿw^{2n}Q^{n(n−1)/2}` (not formalised; used as a hypothesis). -/
def n77_ac2_E951 (w Q : ℂ) : Prop :=
  n77_ac2_g32 w⁻¹ Q⁻¹ = n77_ac2_psi1 w Q + w / ((w; Q)_∞ * (Q / w; Q)_∞) *
    ∑' n : ℕ, (-1) ^ (n + 1) * w ^ (2 * (n + 1)) * Q ^ (n + 1).choose 2

lemma n77_ac2_summable_inv_mul {Q a b : ℂ} (hQ : ‖Q‖ < 1) (ha : ∀ n, (a; Q)_n ≠ 0)
    (hb : ∀ n, (b; Q)_n ≠ 0) (k : ℕ) :
    Summable fun n ↦ Q ^ (n + k) / ((a; Q)_(n + k) * (b; Q)_(n + k)) := by
  obtain ⟨C1, hC1⟩ := inv_bdd hQ ha
  obtain ⟨C2, hC2⟩ := inv_bdd hQ hb
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hg := (summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left (C1 * C2 * ‖Q‖ ^ k)
  refine Summable.of_norm_bounded hg fun n ↦ ?_
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_pow, pow_add]
  calc ‖Q‖ ^ n * ‖Q‖ ^ k * (‖((a; Q)_(n + k))⁻¹‖ * ‖((b; Q)_(n + k))⁻¹‖)
      ≤ ‖Q‖ ^ n * ‖Q‖ ^ k * (C1 * C2) := by
        gcongr
        · exact hC1 _
        · exact hC2 _
    _ = _ := by ring

/-- **v286 Lemma P405 (c)**, first identity: `g₃,₁(w⁻¹; Q⁻¹) − g₃,₂(w⁻¹; Q⁻¹)
= w/((w; Q)_∞(Q/w; Q)_∞)`, with the series of `g₃,₁(w⁻¹; Q⁻¹)` convergent to
`Σ_n Q^{n+1}/((w; Q)_{n+1}(Q/w; Q)_{n+1})` and the series in `g₃,₂(w⁻¹; Q⁻¹)` convergent.
Scope: `0 < ‖Q‖ < 1`, `w ≠ 0`, `wQ^k ≠ 1` and `(Q/w)Q^k ≠ 1` for `k ≥ 0` (the text excludes all of
`Q^ℤ`); the consequence for `g₃,₁(w⁻¹; Q⁻¹)` is `n77_ac2_lemmaP405_c_given`.
[formalises: v286 Lemma P405 (c, first identity)] -/
theorem n77_ac2_lemmaP405_c_one {w Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1) :
    HasSum (n77_ac1_g31t w⁻¹ Q⁻¹) (n77_ac1_g31 w⁻¹ Q⁻¹) ∧
      HasSum (n77_ac2_g31it w Q) (n77_ac1_g31 w⁻¹ Q⁻¹) ∧
      Summable (n77_ac2_g32t w⁻¹ Q⁻¹) ∧
      n77_ac1_g31 w⁻¹ Q⁻¹ - n77_ac2_g32 w⁻¹ Q⁻¹ = w / ((w; Q)_∞ * (Q / w; Q)_∞) := by
  have hwp := n77_ac2_poch_ne hw
  have hwp2 := n77_ac2_poch_ne hw2
  have hwQ : ∀ n, (w * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hwp 1 n; rwa [pow_one] at this
  have hw1 : (1 : ℂ) - w ≠ 0 := by have := hwp 1; rwa [qPochhammer_one] at this
  have h31 : Summable (n77_ac2_g31it w Q) := by
    have := n77_ac2_summable_inv_mul hQ hwp hwp2 1
    exact this
  have h32 : Summable (n77_ac2_g32it w Q) := by
    refine (n77_ac2_summable_inv_mul hQ hwQ hwp2 0).congr fun n ↦ ?_
    simp [n77_ac2_g32it]
  have e31 : n77_ac1_g31t w⁻¹ Q⁻¹ = n77_ac2_g31it w Q :=
    funext (n77_ac2_g31t_inv hQ0 hw0 hw hw2)
  have e32 : n77_ac2_g32t w⁻¹ Q⁻¹ = n77_ac2_g32it w Q :=
    funext (n77_ac2_g32t_inv hQ0 hw0 hw hw2)
  have hg31 : n77_ac1_g31 w⁻¹ Q⁻¹ = ∑' n, n77_ac2_g31it w Q n := by
    rw [n77_ac1_g31, e31]
  -- telescoping
  set T : ℕ → ℂ := fun n ↦ w / ((w; Q)_n * (Q / w; Q)_n) with hT
  set L : ℂ := w / ((w; Q)_∞ * (Q / w; Q)_∞) with hL
  have hL1 : (w; Q)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_ne_zero w hQ hw
  have hL2 : (Q / w; Q)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_ne_zero (Q / w) hQ hw2
  have hTL : Tendsto T atTop (𝓝 L) := by
    refine tendsto_const_nhds.div ?_ (mul_ne_zero hL1 hL2)
    exact (QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf w hQ).mul
      (QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf (Q / w) hQ)
  have hdiff : ∀ n, T (n + 1) - T n =
      w ^ 2 / (1 - w) * n77_ac2_g32it w Q n + n77_ac2_g31it w Q n := by
    intro n
    have e1 : (w; Q)_(n + 1) = (w; Q)_n * (1 - w * Q ^ n) := qPochhammer_succ'
    have e2 : (w; Q)_(n + 1) = (1 - w) * (w * Q; Q)_n := qPochhammer_succ
    have e4 : (Q / w; Q)_(n + 1) = (Q / w; Q)_n * (1 - Q / w * Q ^ n) := qPochhammer_succ'
    have hn1 := hwp (n + 1)
    have hn2 := hwp2 (n + 1)
    rw [e1] at hn1
    rw [e4] at hn2
    have hf : (1 : ℂ) - w * Q ^ n ≠ 0 := right_ne_zero_of_mul hn1
    have hf2 : (1 : ℂ) - Q / w * Q ^ n ≠ 0 := right_ne_zero_of_mul hn2
    have e3 : (w * Q; Q)_n = (w; Q)_n * (1 - w * Q ^ n) / (1 - w) := by
      rw [← e1, e2]; field_simp
    have hn := hwp n
    have hn' := hwp2 n
    have hf3 : w - Q * Q ^ n ≠ 0 := by
      intro h; apply hf2; field_simp; linear_combination h
    rw [hT, n77_ac2_g32it, n77_ac2_g31it]
    simp only
    rw [e1, e3, e4]
    field_simp
    have := inv_mul_cancel₀ hf3
    linear_combination this
  have hsum := (h32.hasSum.mul_left (w ^ 2 / (1 - w))).add h31.hasSum
  rw [← funext hdiff] at hsum
  have hpart : Tendsto (fun N ↦ ∑ n ∈ range N, (T (n + 1) - T n)) atTop (𝓝 (L - w)) := by
    have : (fun N ↦ ∑ n ∈ range N, (T (n + 1) - T n)) = fun N ↦ T N - T 0 :=
      funext fun N ↦ sum_range_sub T N
    rw [this, show T 0 = w by simp [hT]]
    exact hTL.sub tendsto_const_nhds
  have hval := tendsto_nhds_unique hsum.tendsto_sum_nat hpart
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e31, hg31]; exact h31.hasSum
  · rw [hg31]; exact h31.hasSum
  · rw [e32]; exact h32
  · rw [hg31, n77_ac2_g32, e32]
    have hinv : (1 : ℂ) / (w⁻¹ * (1 - w⁻¹)) = -(w ^ 2 / (1 - w)) := by
      have : (1 : ℂ) - w⁻¹ = -(1 - w) / w := by field_simp; ring
      rw [this]
      field_simp
    have hm : (-1 : ℂ) / w⁻¹ = -w := by field_simp
    rw [hinv, hm]
    linear_combination hval

/-- **v286 Lemma P405 (c)**, given the formula of Ramanujan's Lost Notebook Entry 9.5.1
(Bringmann–Folsom–Rhoades Theorem 3.2 (3.2)) `g₃,₂(w⁻¹; Q⁻¹) = ψ₁(w; Q)
+ w/((w; Q)_∞(Q/w; Q)_∞)·Σ_{n≥1}(−1)ⁿw^{2n}Q^{n(n−1)/2}` as the hypothesis `hE`:
`g₃,₁(w⁻¹; Q⁻¹) = ψ₁(w; Q) + w/((w; Q)_∞(Q/w; Q)_∞)·Σ_{n≥0}(−1)ⁿw^{2n}Q^{n(n−1)/2}`.
Scope: as `n77_ac2_lemmaP405_c_one`; Entry 9.5.1 is not formalised (hypothesis).
[formalises: v286 Lemma P405 (c, given Entry 9.5.1)] -/
theorem n77_ac2_lemmaP405_c_given {w Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1)
    (hE : n77_ac2_E951 w Q) :
    n77_ac1_g31 w⁻¹ Q⁻¹ = n77_ac2_psi1 w Q + w / ((w; Q)_∞ * (Q / w; Q)_∞) *
      ∑' n : ℕ, (-1) ^ n * w ^ (2 * n) * Q ^ n.choose 2 := by
  have h := (n77_ac2_lemmaP405_c_one hQ0 hQ hw0 hw hw2).2.2.2
  have hs : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * w ^ (2 * n) * Q ^ n.choose 2 := by
    refine Summable.of_norm_bounded
      (summable_pow_choose (sq_nonneg ‖w‖) (norm_nonneg Q) hQ) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      pow_mul]
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, mul_zero, Nat.choose_zero_succ, mul_one]
  rw [n77_ac2_E951] at hE
  linear_combination h + hE

end MockTheta.N77
