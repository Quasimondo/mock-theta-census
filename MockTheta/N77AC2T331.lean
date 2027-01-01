module

public import MockTheta.N77AC2P405c
public import MockTheta.N73AThm36
import Mathlib.Tactic

/-!
# v286 Theorem 331: third-order `ω` outside the unit disc

`ω(q) = Σ q^{2n(n+1)}/(q; q²)²_{n+1}` (`N73.n73a_omega3`), `ω⋆(q) = Σ qⁿ/(q; q²)_{n+1}`
(`n77_ac2_omegaS`), `W(q) = Σ_{n∈ℤ}(−1)ⁿ sgn(3n + 1) q^{n(3n+2)}` (`N73.n73a_W`, the `W` of v54
Theorem 36), equal to `Σ_{n≥0}(−1)ⁿq^{n(3n+2)}(1 + q^{2n+1})` (`n77_ac2_hasSum_W`).
The proof is the text's: Lemma P405 at `w = q`, `Q = q²`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic.RogersFineInf QSeries.Analytic.RogersFineZero MockTheta.N73

/-- `ω⋆(q) = Σ_n qⁿ/(q; q²)_{n+1}`. -/
def n77_ac2_omegaS (q : ℂ) : ℂ := ∑' n : ℕ, q ^ n / (q; q ^ 2)_(n + 1)

/-- The one-sided terms `(−1)ⁿq^{n(3n+2)}(1 + q^{2n+1})` of `W(q)`. -/
def n77_ac2_Wt (q : ℂ) (n : ℕ) : ℂ := (-1) ^ n * q ^ (n * (3 * n + 2)) * (1 + q ^ (2 * n + 1))

lemma n77_ac2_hasSum_W {q : ℂ} (hq : ‖q‖ < 1) : HasSum (n77_ac2_Wt q) (n73a_W q) := by
  set f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * (Int.sign (3 * n + 1) : ℂ) *
    q ^ (n * (3 * n + 2)).natAbs with hf
  have hgeo := summable_geometric_of_lt_one (norm_nonneg _) hq
  have e1 : ∀ n : ℕ, f n = (-1) ^ n * q ^ (n * (3 * n + 2)) := by
    intro n
    have hs : Int.sign (3 * (n : ℤ) + 1) = 1 := Int.sign_eq_one_of_pos (by omega)
    have ha : ((n : ℤ) * (3 * n + 2)).natAbs = n * (3 * n + 2) := by
      rw [show ((n : ℤ) * (3 * n + 2)) = ((n * (3 * n + 2) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
    simp only [hf, hs, ha, zpow_natCast, Int.cast_one, mul_one]
  have e2 : ∀ n : ℕ, f (-(n + 1)) = (-1) ^ n * q ^ (n * (3 * n + 2)) * q ^ (2 * n + 1) := by
    intro n
    have hs : Int.sign (3 * (-((n : ℤ) + 1)) + 1) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
    have ha : ((-((n : ℤ) + 1)) * (3 * (-((n : ℤ) + 1)) + 2)).natAbs =
        n * (3 * n + 2) + (2 * n + 1) := by
      rw [show ((-((n : ℤ) + 1)) * (3 * (-((n : ℤ) + 1)) + 2)) =
        ((n * (3 * n + 2) + (2 * n + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    simp only [hf]
    rw [hs, ha, show (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, ← inv_pow, inv_neg, inv_one, pow_add, pow_succ]
    push_cast
    ring
  have hb : ∀ n : ℕ, ‖q ^ (n * (3 * n + 2))‖ ≤ ‖q‖ ^ n := by
    intro n
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by nlinarith)
  have hs1 : Summable fun n : ℕ ↦ f n := by
    refine Summable.of_norm_bounded hgeo fun n ↦ ?_
    rw [e1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hb n
  have hs2 : Summable fun n : ℕ ↦ f (-(n + 1)) := by
    refine Summable.of_norm_bounded hgeo fun n ↦ ?_
    rw [e2, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖q ^ (n * (3 * n + 2))‖ * ‖q ^ (2 * n + 1)‖ ≤ ‖q‖ ^ n * 1 := by
          gcongr
          · exact hb n
          · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ = _ := mul_one _
  have hW := HasSum.of_nat_of_neg_add_one hs1.hasSum hs2.hasSum
  have hWeq : n73a_W q = ∑' n : ℤ, f n := rfl
  rw [hWeq, hW.tsum_eq]
  refine (hs1.hasSum.add hs2.hasSum).congr_fun fun n ↦ ?_
  rw [n77_ac2_Wt, e1, e2]
  push_cast
  ring

lemma n77_ac2_q_hyp {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ 2 ≠ 0 ∧ ‖q ^ 2‖ < 1 ∧ (∀ k : ℕ, q * (q ^ 2) ^ k ≠ 1) ∧
      (∀ k : ℕ, q ^ 2 / q * (q ^ 2) ^ k ≠ 1) := by
  have h1 : ∀ k : ℕ, q * (q ^ 2) ^ k ≠ 1 := by
    intro k h
    have : ‖q * (q ^ 2) ^ k‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hq
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le))
    rw [h, norm_one] at this; exact lt_irrefl _ this
  refine ⟨pow_ne_zero _ hq0, ?_, h1, ?_⟩
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  · intro k; rw [show q ^ 2 / q = q by field_simp]; exact h1 k

lemma n77_ac2_psi1_q {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_psi1 q (q ^ 2) = -q * n73a_W q := by
  obtain ⟨h2, h2n, h3, -⟩ := n77_ac2_q_hyp hq0 hq
  have h := (n77_ac2_lemmaP405_b h2 h2n hq0 h3).2.2.1
  have hW := n77_ac2_hasSum_W hq
  have e : n77_ac2_psi1t q (q ^ 2) = n77_ac2_Wt q := by
    funext n
    have hc := n77_ac2_choose_two n
    have h' : q ^ (3 * n) * (q ^ 2) ^ (3 * n.choose 2 + n) = q ^ (n * (3 * n + 2)) := by
      rw [← pow_mul, ← pow_add]; congr 1; nlinarith [hc]
    rw [n77_ac2_psi1t, n77_ac2_Wt, mul_assoc ((-1 : ℂ) ^ n), h', ← pow_mul, ← pow_succ']
  rw [e] at h
  have := h.unique hW
  field_simp at this
  linear_combination -this

/-- **v286 Theorem 331 (2)**: for `0 < ‖q‖ < 1`, `ω⋆(q) = ω(q)`; the defining series of `ω⋆`
converges at `1/q`, and `ω⋆(1/q) = −q·Σ_n (−1)ⁿq^{n²+n}/(q; q²)_{n+1} = −q·W(q)` (the
continued-law value `−QW(Q)` of v54 Theorem 36, `W = N73.n73a_W`).
Scope: `q ≠ 0`; convergence at `1/q` is stated as `HasSum` (over `ℂ` equivalent to absolute
convergence).
[formalises: v286 Theorem 331 (2)] -/
theorem n77_ac2_theorem331_two {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_omegaS q = n73a_omega3 q ∧
      HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹; q⁻¹ ^ 2)_(n + 1)) (-q * n73a_W q) ∧
      HasSum (fun n : ℕ ↦ -q * ((-1) ^ n * q ^ (n ^ 2 + n) / (q; q ^ 2)_(n + 1)))
        (-q * n73a_W q) ∧
      n77_ac2_omegaS q⁻¹ = -q * n73a_W q := by
  obtain ⟨h2, h2n, h3, h4⟩ := n77_ac2_q_hyp hq0 hq
  have hqq : q ^ 2 / q = q := by field_simp
  have hn2 : ‖q ^ 2‖ < ‖q‖ := by
    rw [norm_pow, sq]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hq0) hq
  obtain ⟨-, ha2, ha3⟩ := n77_ac1_lemmaP405_a h2 hn2 hq
  have hb := n77_ac2_lemmaP405_b h2 h2n hq0 h3
  rw [n77_ac2_psi1_q hq0 hq] at hb
  have hin : HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹; q⁻¹ ^ 2)_(n + 1)) (-q * n73a_W q) := by
    refine hb.1.congr_fun fun n ↦ ?_
    rw [n77_ac2_g33it, show (q ^ 2)⁻¹ / q⁻¹ = q⁻¹ by field_simp, ← inv_pow]
  refine ⟨?_, hin, ?_, ?_⟩
  · have e1 : n77_ac2_omegaS q = n77_ac1_g33 q (q ^ 2) := by
      rw [n77_ac2_omegaS, n77_ac1_g33, hqq]
    rw [e1, ha2, n77_ac1_g31, n73a_omega3]
    refine tsum_congr fun n ↦ ?_
    rw [n77_ac1_g31t, hqq, ← pow_mul, sq ((q; q ^ 2)_(n + 1))]
    congr 2; ring
  · refine hb.2.1.congr_fun fun n ↦ ?_
    have e : q ^ (2 * n + 1) * (q ^ 2) ^ n.choose 2 = q * q ^ (n ^ 2 + n) := by
      rw [← pow_mul, ← pow_add, ← pow_succ']; congr 1; nlinarith [n77_ac2_choose_two n]
    rw [n77_ac2_g33mt, mul_assoc ((-1 : ℂ) ^ (n + 1)), e, pow_succ]
    ring
  · rw [n77_ac2_omegaS]
    exact hin.tsum_eq

lemma n77_ac2_omega3_inv {q : ℂ} (hq0 : q ≠ 0) :
    n73a_omega3 q⁻¹ = n77_ac1_g31 q⁻¹ (q ^ 2)⁻¹ := by
  rw [n73a_omega3, n77_ac1_g31]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ac1_g31t, show (q ^ 2)⁻¹ / q⁻¹ = q⁻¹ by field_simp, ← inv_pow q 2, ← pow_mul,
    sq ((q⁻¹; q⁻¹ ^ 2)_(n + 1))]
  congr 2; ring

/-- **v286 Theorem 331 (1)**, first equality: for `0 < ‖q‖ < 1` the defining series of `ω`
converges at `1/q`, and `ω(1/q) = Σ_n q^{2n+2}/(q; q²)²_{n+1}`.
Scope: the second equality is `n77_ac2_theorem331_one_given` (given Entry 9.5.1).
[formalises: v286 Theorem 331 (1, first equality)] -/
theorem n77_ac2_theorem331_one_first {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (2 * n * (n + 1)) / ((q⁻¹; q⁻¹ ^ 2)_(n + 1)) ^ 2)
      (n73a_omega3 q⁻¹) ∧
      HasSum (fun n : ℕ ↦ q ^ (2 * n + 2) / ((q; q ^ 2)_(n + 1)) ^ 2) (n73a_omega3 q⁻¹) := by
  obtain ⟨h2, h2n, h3, h4⟩ := n77_ac2_q_hyp hq0 hq
  have hc := n77_ac2_lemmaP405_c_one h2 h2n hq0 h3 h4
  rw [← n77_ac2_omega3_inv hq0] at hc
  refine ⟨?_, ?_⟩
  · refine hc.1.congr_fun fun n ↦ ?_
    rw [n77_ac1_g31t, show (q ^ 2)⁻¹ / q⁻¹ = q⁻¹ by field_simp, ← inv_pow q 2, ← pow_mul,
      sq ((q⁻¹; q⁻¹ ^ 2)_(n + 1))]
    congr 2; ring
  · refine hc.2.1.congr_fun fun n ↦ ?_
    rw [n77_ac2_g31it, show q ^ 2 / q = q by field_simp, ← pow_mul,
      sq ((q; q ^ 2)_(n + 1))]
    ring_nf

/-- **v286 Theorem 331 (1)**, given Entry 9.5.1 at `w = q`, `Q = q²` (`hE`): for `0 < ‖q‖ < 1`,
`ω(1/q) = −q·W(q) + q/(q; q²)²_∞·Σ_n (−1)ⁿq^{n(n+1)}`.
Scope: Entry 9.5.1 of the Lost Notebook (Bringmann–Folsom–Rhoades (3.2)) is not formalised.
[formalises: v286 Theorem 331 (1, given Entry 9.5.1)] -/
theorem n77_ac2_theorem331_one_given {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hE : n77_ac2_E951 q (q ^ 2)) :
    n73a_omega3 q⁻¹ = -q * n73a_W q +
      q / ((q; q ^ 2)_∞) ^ 2 * ∑' n : ℕ, (-1) ^ n * q ^ (n * (n + 1)) := by
  obtain ⟨h2, h2n, h3, h4⟩ := n77_ac2_q_hyp hq0 hq
  have h := n77_ac2_lemmaP405_c_given h2 h2n hq0 h3 h4 hE
  rw [n77_ac2_omega3_inv hq0, h, n77_ac2_psi1_q hq0 hq, show q ^ 2 / q = q by field_simp,
    ← sq]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  nlinarith [n77_ac2_choose_two n]

/-- **v286 Theorem 331**, given Entry 9.5.1 at `w = q`, `Q = q²`: parts (1) and (2) together.
Scope: `0 < ‖q‖ < 1`; Entry 9.5.1 of the Lost Notebook is not formalised (hypothesis `hE`).
[formalises: v286 Theorem 331 (given Entry 9.5.1)] -/
theorem n77_ac2_theorem331_given {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hE : n77_ac2_E951 q (q ^ 2)) :
    (HasSum (fun n : ℕ ↦ q ^ (2 * n + 2) / ((q; q ^ 2)_(n + 1)) ^ 2) (n73a_omega3 q⁻¹) ∧
      n73a_omega3 q⁻¹ = -q * n73a_W q +
        q / ((q; q ^ 2)_∞) ^ 2 * ∑' n : ℕ, (-1) ^ n * q ^ (n * (n + 1))) ∧
    (n77_ac2_omegaS q = n73a_omega3 q ∧
      HasSum (fun n : ℕ ↦ q⁻¹ ^ n / (q⁻¹; q⁻¹ ^ 2)_(n + 1)) (-q * n73a_W q) ∧
      HasSum (fun n : ℕ ↦ -q * ((-1) ^ n * q ^ (n ^ 2 + n) / (q; q ^ 2)_(n + 1)))
        (-q * n73a_W q) ∧
      n77_ac2_omegaS q⁻¹ = -q * n73a_W q) :=
  ⟨⟨(n77_ac2_theorem331_one_first hq0 hq).2, n77_ac2_theorem331_one_given hq0 hq hE⟩,
    n77_ac2_theorem331_two hq0 hq⟩

end MockTheta.N77
