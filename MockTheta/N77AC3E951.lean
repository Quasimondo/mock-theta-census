module

public import MockTheta.N77AC2T331
public import QSeries.Analytic.RamanujanPartialTheta
import Mathlib.Tactic

/-!
# Entry 9.5.1 of Ramanujan's Lost Notebook; v286 Lemma P405 (c) and Theorem 331 without hypotheses

The formula `n77_ac2_E951` (Bringmann–Folsom–Rhoades Theorem 3.2 (3.2)) for `g₃,₂(w⁻¹; Q⁻¹)` is
proved here (`n77_ac3_E951`): after the termwise inversion of `n77_ac2_g32t_inv` it is Andrews'
identity `Σ Qⁿ/((wQ)_n(Q/w)_n) = (1 − w)Σ(−1)ⁿw^{3n}Q^{n(3n+1)/2}(1 − w²Q^{2n+1})
+ w/((wQ)_∞(Q/w)_∞)·Σ(−1)ⁿw^{2n}Q^{n(n+1)/2}` (`QSeries.Analytic.RamanujanPartialTheta`,
from Ramanujan's two-parameter identity by a one-step `b ↦ bQ` iteration), and the first series
is `1/w·(ψ₁(w; Q)/(−w) − 1)` by an index shift. This removes the hypothesis of
`n77_ac2_lemmaP405_c_given` and `n77_ac2_theorem331_given`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic.RogersFineInf QSeries.Analytic.RogersFineZero MockTheta.N73
open QSeries.Analytic.RamanujanPartialTheta

/-- `ψ₁(w; Q)/(−w) = 1 + w·Σ_n (−1)ⁿw^{3n}Q^{n(3n+1)/2}(1 − w²Q^{2n+1})` (index shift). -/
lemma n77_ac3_psi1_shift {w Q : ℂ} (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    {G : ℂ} (hG : HasSum (fun n : ℕ ↦ (-1) ^ n * w ^ (3 * n) * Q ^ (3 * n.choose 2 + 2 * n) *
        (1 - w ^ 2 * Q ^ (2 * n + 1))) G)
    (hP : HasSum (n77_ac2_psi1t w Q) (n77_ac2_psi1 w Q / (-w))) :
    n77_ac2_psi1 w Q = -w * (1 + w * G) := by
  set e : ℕ → ℂ := fun n ↦ (-1) ^ n * w ^ (3 * n) * Q ^ (3 * n.choose 2 + n) with he
  have hes : Summable e := by
    have hQ3 : ‖Q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
    refine Summable.of_norm_bounded (summable_pow_choose (x := ‖w‖ ^ 3 * ‖Q‖)
      (by positivity) (by positivity) hQ3) fun n ↦ ?_
    rw [he]
    simp only
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      mul_pow, pow_add, ← pow_mul, ← pow_mul]
    exact le_of_eq (by ring)
  have htel : HasSum (fun n ↦ e n - e (n + 1)) (e 0) := by
    have ha := (hasSum_nat_add_iff' 1).mpr hes.hasSum
    simp only [sum_range_one] at ha
    simpa using hes.hasSum.sub ha
  have hsum := (hG.mul_left w).add htel
  have heq : (fun n ↦ w * ((-1) ^ n * w ^ (3 * n) * Q ^ (3 * n.choose 2 + 2 * n) *
      (1 - w ^ 2 * Q ^ (2 * n + 1))) + (e n - e (n + 1))) = n77_ac2_psi1t w Q := by
    funext n
    rw [he, n77_ac2_psi1t]
    simp only
    rw [choose_succ]
    ring
  rw [heq] at hsum
  have h := hP.unique hsum
  have he0 : e 0 = 1 := by simp [he]
  rw [he0] at h
  field_simp at h
  linear_combination -h

/-- **Entry 9.5.1** of Ramanujan's Lost Notebook (Andrews–Berndt Part I; Bringmann–Folsom–Rhoades
Theorem 3.2 (3.2)): for `0 < ‖Q‖ < 1`, `w ≠ 0`, `wQ^k ≠ 1` and `(Q/w)Q^k ≠ 1` (`k ≥ 0`),
`g₃,₂(w⁻¹; Q⁻¹) = ψ₁(w; Q) + w/((w; Q)_∞(Q/w; Q)_∞)·Σ_{n≥1}(−1)ⁿw^{2n}Q^{n(n−1)/2}`. -/
theorem n77_ac3_E951 {w Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1) : n77_ac2_E951 w Q := by
  have hwp := n77_ac2_poch_ne hw
  have hwp2 := n77_ac2_poch_ne hw2
  have hwQ : ∀ n, (w * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hwp 1 n; rwa [pow_one] at this
  have hw1 : (1 : ℂ) - w ≠ 0 := by have := hwp 1; rwa [qPochhammer_one] at this
  obtain ⟨hG, hA⟩ := hasSum_andrews hQ hw0 hwQ hwp2
  have hpsi := n77_ac3_psi1_shift hQ hw0 hG (n77_ac2_lemmaP405_b hQ0 hQ hw0 hw).2.2.1
  have e32 : n77_ac2_g32t w⁻¹ Q⁻¹ = n77_ac2_g32it w Q :=
    funext (n77_ac2_g32t_inv hQ0 hw0 hw hw2)
  rw [hG.tsum_eq] at hA
  have hF : ∑' n, n77_ac2_g32t w⁻¹ Q⁻¹ n = (1 - w) * Gs Q (w * Q) (w ^ 2 * Q) +
      w / ((w * Q; Q)_∞ * (Q / w; Q)_∞) *
        ∑' n : ℕ, (-1) ^ n * w ^ (2 * n) * Q ^ (n + 1).choose 2 := by
    rw [e32]; exact hA.tsum_eq
  have hth : (∑' n : ℕ, (-1) ^ (n + 1) * w ^ (2 * (n + 1)) * Q ^ (n + 1).choose 2) =
      -w ^ 2 * ∑' n : ℕ, (-1) ^ n * w ^ (2 * n) * Q ^ (n + 1).choose 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    ring
  have hinf := QSeries.Analytic.qPochhammerInf_eq_one_sub_mul w hQ
  have hX : (w * Q; Q)_∞ ≠ 0 := inf_ne hQ hwQ
  have hY : (Q / w; Q)_∞ ≠ 0 := inf_ne hQ hwp2
  rw [n77_ac2_E951, n77_ac2_g32, hF, hpsi, hth, hinf]
  generalize (w * Q; Q)_∞ = X at *
  generalize (Q / w; Q)_∞ = Y at *
  generalize Gs Q (w * Q) (w ^ 2 * Q) = G at *
  generalize (∑' n : ℕ, (-1) ^ n * w ^ (2 * n) * Q ^ (n + 1).choose 2) = T at *
  have hw1' : (1 : ℂ) - w⁻¹ ≠ 0 := by
    intro h; apply hw1; field_simp at h; linear_combination -h
  have hw1'' : (-1 : ℂ) + w ≠ 0 := by intro h; apply hw1; linear_combination -h
  have hw1''' : w - 1 ≠ 0 := by intro h; apply hw1; linear_combination -h
  field_simp
  ring

/-- **v286 Lemma P405 (c)**: `g₃,₁(w⁻¹; Q⁻¹) − g₃,₂(w⁻¹; Q⁻¹) = w/((w; Q)_∞(Q/w; Q)_∞)`, with the
series of `g₃,₁(w⁻¹; Q⁻¹)` convergent to `Σ_n Q^{n+1}/((w; Q)_{n+1}(Q/w; Q)_{n+1})` and the series
in `g₃,₂(w⁻¹; Q⁻¹)` convergent, and consequently (Entry 9.5.1 is `n77_ac3_E951`)
`g₃,₁(w⁻¹; Q⁻¹) = ψ₁(w; Q) + w/((w; Q)_∞(Q/w; Q)_∞)·Σ_{n≥0}(−1)ⁿw^{2n}Q^{n(n−1)/2}`.
Scope: `0 < ‖Q‖ < 1`, `w ≠ 0`, `wQ^k ≠ 1` and `(Q/w)Q^k ≠ 1` for `k ≥ 0` (the text excludes all of
`Q^ℤ`); sums are stated as `HasSum`.
[formalises: v286 Lemma P405 (c)] -/
theorem n77_ac3_lemmaP405_c {w Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1) :
    (HasSum (n77_ac1_g31t w⁻¹ Q⁻¹) (n77_ac1_g31 w⁻¹ Q⁻¹) ∧
      HasSum (n77_ac2_g31it w Q) (n77_ac1_g31 w⁻¹ Q⁻¹) ∧
      Summable (n77_ac2_g32t w⁻¹ Q⁻¹) ∧
      n77_ac1_g31 w⁻¹ Q⁻¹ - n77_ac2_g32 w⁻¹ Q⁻¹ = w / ((w; Q)_∞ * (Q / w; Q)_∞)) ∧
    n77_ac1_g31 w⁻¹ Q⁻¹ = n77_ac2_psi1 w Q + w / ((w; Q)_∞ * (Q / w; Q)_∞) *
      ∑' n : ℕ, (-1) ^ n * w ^ (2 * n) * Q ^ n.choose 2 :=
  ⟨n77_ac2_lemmaP405_c_one hQ0 hQ hw0 hw hw2,
    n77_ac2_lemmaP405_c_given hQ0 hQ hw0 hw hw2 (n77_ac3_E951 hQ0 hQ hw0 hw hw2)⟩

/-- **v286 Lemma P405**: for `0 < ‖Q‖ < 1`, `w ≠ 0`, `wQ^k ≠ 1` and `(Q/w)Q^k ≠ 1` (`k ≥ 0`):
(a) on `‖Q‖ < ‖w‖ < 1`, `g₃,₃(w; Q) = g₃,₁(w; Q) = g₃,₃(Q/w; Q)` (series of `g₃,₁` convergent);
(b) `g₃,₃(w⁻¹; Q⁻¹) = Σ_n (−1)^{n+1}w^{2n+1}Q^{n(n−1)/2}/(w; Q)_{n+1} = ψ₁(w; Q)`;
(c) `g₃,₁(w⁻¹; Q⁻¹) − g₃,₂(w⁻¹; Q⁻¹) = w/((w; Q)_∞(Q/w; Q)_∞)` and the formula for `g₃,₁(w⁻¹; Q⁻¹)`.
Scope: as `n77_ac1_lemmaP405_a`, `n77_ac2_lemmaP405_b`, `n77_ac3_lemmaP405_c`; the meromorphic
continuation in (a) is not formalised.
[formalises: v286 Lemma P405] -/
theorem n77_ac3_lemmaP405 {w Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) (hw2 : ∀ k : ℕ, Q / w * Q ^ k ≠ 1) :
    (‖Q‖ < ‖w‖ → ‖w‖ < 1 →
      HasSum (n77_ac1_g31t w Q) (n77_ac1_g33 w Q) ∧ n77_ac1_g33 w Q = n77_ac1_g31 w Q ∧
        n77_ac1_g31 w Q = n77_ac1_g33 (Q / w) Q) ∧
    (HasSum (n77_ac2_g33it w Q) (n77_ac2_psi1 w Q) ∧
      HasSum (n77_ac2_g33mt w Q) (n77_ac2_psi1 w Q) ∧
      HasSum (n77_ac2_psi1t w Q) (n77_ac2_psi1 w Q / (-w)) ∧
      n77_ac1_g33 w⁻¹ Q⁻¹ = n77_ac2_psi1 w Q) ∧
    ((HasSum (n77_ac1_g31t w⁻¹ Q⁻¹) (n77_ac1_g31 w⁻¹ Q⁻¹) ∧
      HasSum (n77_ac2_g31it w Q) (n77_ac1_g31 w⁻¹ Q⁻¹) ∧
      Summable (n77_ac2_g32t w⁻¹ Q⁻¹) ∧
      n77_ac1_g31 w⁻¹ Q⁻¹ - n77_ac2_g32 w⁻¹ Q⁻¹ = w / ((w; Q)_∞ * (Q / w; Q)_∞)) ∧
    n77_ac1_g31 w⁻¹ Q⁻¹ = n77_ac2_psi1 w Q + w / ((w; Q)_∞ * (Q / w; Q)_∞) *
      ∑' n : ℕ, (-1) ^ n * w ^ (2 * n) * Q ^ n.choose 2) :=
  ⟨fun h1 h2 ↦ n77_ac1_lemmaP405_a hQ0 h1 h2, n77_ac2_lemmaP405_b hQ0 hQ hw0 hw,
    n77_ac3_lemmaP405_c hQ0 hQ hw0 hw hw2⟩

lemma n77_ac3_E951_q {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_ac2_E951 q (q ^ 2) := by
  obtain ⟨h2, h2n, h3, h4⟩ := n77_ac2_q_hyp hq0 hq
  exact n77_ac3_E951 h2 h2n hq0 h3 h4

/-- **v286 Theorem 331 (1)**: for `0 < ‖q‖ < 1` the defining series of `ω` converges at `1/q`, and
`ω(1/q) = Σ_n q^{2n+2}/(q; q²)²_{n+1} = −q·W(q) + q/(q; q²)²_∞·Σ_n (−1)ⁿq^{n(n+1)}`.
Scope: `q ≠ 0`; `W = N73.n73a_W`.
[formalises: v286 Theorem 331 (1)] -/
theorem n77_ac3_theorem331_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (2 * n * (n + 1)) / ((q⁻¹; q⁻¹ ^ 2)_(n + 1)) ^ 2)
      (n73a_omega3 q⁻¹) ∧
    HasSum (fun n : ℕ ↦ q ^ (2 * n + 2) / ((q; q ^ 2)_(n + 1)) ^ 2) (n73a_omega3 q⁻¹) ∧
    n73a_omega3 q⁻¹ = -q * n73a_W q +
      q / ((q; q ^ 2)_∞) ^ 2 * ∑' n : ℕ, (-1) ^ n * q ^ (n * (n + 1)) :=
  ⟨(n77_ac2_theorem331_one_first hq0 hq).1, (n77_ac2_theorem331_one_first hq0 hq).2,
    n77_ac2_theorem331_one_given hq0 hq (n77_ac3_E951_q hq0 hq)⟩

/-- **v286 Theorem 331**: for `0 < ‖q‖ < 1`, (1) `ω(1/q) = Σ_n q^{2n+2}/(q; q²)²_{n+1}
= −q·W(q) + q/(q; q²)²_∞·Σ_n (−1)ⁿq^{n(n+1)}`, and (2) `ω⋆(q) = ω(q)`, the series of `ω⋆`
converges at `1/q`, and `ω⋆(1/q) = −q·Σ_n (−1)ⁿq^{n²+n}/(q; q²)_{n+1} = −q·W(q)`.
Scope: `q ≠ 0`; convergence at `1/q` is stated as `HasSum`.
[formalises: v286 Theorem 331] -/
theorem n77_ac3_theorem331 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (HasSum (fun n : ℕ ↦ q ^ (2 * n + 2) / ((q; q ^ 2)_(n + 1)) ^ 2) (n73a_omega3 q⁻¹) ∧
      n73a_omega3 q⁻¹ = -q * n73a_W q +
        q / ((q; q ^ 2)_∞) ^ 2 * ∑' n : ℕ, (-1) ^ n * q ^ (n * (n + 1))) ∧
    (n77_ac2_omegaS q = n73a_omega3 q ∧
      HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹; q⁻¹ ^ 2)_(n + 1)) (-q * n73a_W q) ∧
      HasSum (fun n : ℕ ↦ -q * ((-1) ^ n * q ^ (n ^ 2 + n) / (q; q ^ 2)_(n + 1)))
        (-q * n73a_W q) ∧
      n77_ac2_omegaS q⁻¹ = -q * n73a_W q) :=
  n77_ac2_theorem331_given hq0 hq (n77_ac3_E951_q hq0 hq)

end MockTheta.N77
