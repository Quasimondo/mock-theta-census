module

public import MockTheta.N77G9Abel
public import MockTheta.N77G9Wq
public import MockTheta.N77G9Alg
import Mathlib.Tactic

/-!
# Helpers for the uniform bounds of `G₁` and `G₃`

Exponential differences, convexity of `e^{tE(i)}`, bounds of periodic sequences, and the
combination `|Σ_{r<N}(π(r)h(r) + e(r))| ≤ K(19C_h) + 9C_e` (`n77_g9_sum_bound`).
-/

@[expose] public section

open Finset

noncomputable section

namespace MockTheta.N77

lemma n77_g9_exp_sub_le {t a b : ℝ} (ht : 0 ≤ t) (hab : a ≤ b) :
    Real.exp (t * b) - Real.exp (t * a) ≤ Real.exp (t * b) * (t * (b - a)) := by
  have h := Real.add_one_le_exp (-(t * (b - a)))
  have e : Real.exp (t * a) = Real.exp (t * b) * Real.exp (-(t * (b - a))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have := Real.exp_pos (t * b)
  nlinarith

/-- `e^{tb} − e^{ta} ≤ e^{tb} t C` if `b − a ≤ C`. -/
lemma n77_g9_dexp {t : ℝ} (ht : 0 ≤ t) {a b : ℕ} (hab : a ≤ b) {C : ℝ} (h : (b : ℝ) - a ≤ C) :
    Real.exp (t * b) - Real.exp (t * a) ≤ Real.exp (t * b) * (t * C) := by
  refine (n77_g9_exp_sub_le ht (by exact_mod_cast hab)).trans ?_
  have := Real.exp_pos (t * b)
  gcongr

lemma n77_g9_expconv {t : ℝ} (ht : 0 ≤ t) {E : ℕ → ℕ} (hE : ∀ i, E i ≤ E (i + 1))
    (hE2 : ∀ i, E (i + 1) + E (i + 1) ≤ E i + E (i + 2)) :
    Monotone (fun i ↦ Real.exp (t * E i)) ∧
      ∀ i, Real.exp (t * E (i + 1)) - Real.exp (t * E i) ≤
        Real.exp (t * E (i + 2)) - Real.exp (t * E (i + 1)) := by
  refine ⟨monotone_nat_of_le_succ fun i ↦ ?_, fun i ↦ ?_⟩
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hE i) ht)
  · set a := t * E i
    set b := t * E (i + 1)
    set c := t * E (i + 2)
    have hb : 2 * b ≤ a + c := by
      have : ((E (i + 1) : ℝ) + E (i + 1)) ≤ E i + E (i + 2) := by exact_mod_cast hE2 i
      simp only [a, b, c]; nlinarith
    have e1 : Real.exp (a / 2) ^ 2 = Real.exp a := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (c / 2) ^ 2 = Real.exp c := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (a / 2) * Real.exp (c / 2) = Real.exp ((a + c) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp b ≤ Real.exp ((a + c) / 2) := Real.exp_le_exp.mpr (by linarith)
    have hsq := sq_nonneg (Real.exp (a / 2) - Real.exp (c / 2))
    nlinarith

lemma n77_g9_per_mul {P : ℕ} {f : ℕ → ℝ} (hf : ∀ i, f (i + P) = f i) (x j : ℕ) :
    f (x + P * j) = f x := by
  induction j with
  | zero => simp
  | succ j ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]

/-- A nonnegative periodic sequence is bounded by its sum over a period. -/
lemma n77_g9_per_le {P : ℕ} (hP : 0 < P) {f : ℕ → ℝ} (hf : ∀ i, f (i + P) = f i)
    (h0 : ∀ i, 0 ≤ f i) (r : ℕ) : f r ≤ ∑ j ∈ range P, f j := by
  rw [← Nat.mod_add_div r P, n77_g9_per_mul hf]
  exact single_le_sum (fun j _ ↦ h0 j) (mem_range.mpr (Nat.mod_lt _ hP))

/-- Partial sums of a periodic sequence with zero sum over a period are periodic. -/
lemma n77_g9_C_per {P : ℕ} {c : ℕ → ℂ} (hc : ∀ i, c (i + P) = c i)
    (hc0 : ∑ j ∈ range P, c j = 0) (j : ℕ) :
    ∑ i ∈ range (j + P + 1), c i = ∑ i ∈ range (j + 1), c i := by
  rw [show j + P + 1 = (j + 1) + P by ring, sum_range_add, n77_g9_per_shift hc, hc0, add_zero]

/-- The combination of the outer summation by parts and the Gaussian sums. -/
lemma n77_g9_sum_bound {m : ℕ} (hm : 0 < m) {π h e : ℕ → ℂ} (hπ : ∀ i, π (i + m) = π i)
    (hπ0 : ∑ j ∈ range m, π j = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {Kπ Ch Ce : ℝ}
    (hKπ : ∑ j ∈ range m, ‖π j‖ ≤ Kπ) (hCh : 0 ≤ Ch) (hCe : 0 ≤ Ce) (hh0 : ‖h 0‖ ≤ Ch)
    (hdh : ∀ r : ℕ, ‖h (r + 1) - h r‖ ≤ Ch * (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))))
    (he : ∀ r : ℕ, ‖e r‖ ≤ Ce * (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4)))) (N : ℕ) :
    ‖∑ r ∈ range N, (π r * h r + e r)‖ ≤ Kπ * (19 * Ch) + 9 * Ce := by
  have hK0 : 0 ≤ Kπ := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans hKπ
  have hg := n77_g9_gauss ht0 N
  rw [sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (n77_g9_outer_abel hm hπ hπ0 h N).trans ?_
    have hsum : ∑ r ∈ range N, ‖h (r + 1) - h r‖ ≤ Ch * 9 := by
      calc ∑ r ∈ range N, ‖h (r + 1) - h r‖
          ≤ ∑ r ∈ range N, Ch * (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) :=
            sum_le_sum fun r _ ↦ hdh r
        _ = Ch * ∑ r ∈ range N, (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) := by
            rw [mul_sum]
        _ ≤ Ch * 9 := by gcongr; linarith
    have : ‖h 0‖ + 2 * ∑ r ∈ range N, ‖h (r + 1) - h r‖ ≤ 19 * Ch := by linarith
    exact mul_le_mul hKπ this (by positivity) hK0
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ range N, ‖e r‖
        ≤ ∑ r ∈ range N, Ce * (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) :=
          sum_le_sum fun r _ ↦ he r
      _ = Ce * ∑ r ∈ range N, (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) := by
          rw [mul_sum]
      _ ≤ Ce * 9 := by gcongr; linarith
      _ = 9 * Ce := by ring

lemma n77_g9_tsum_le {f : ℕ → ℂ} (hf : Summable f) {M : ℝ}
    (h : ∀ N, ‖∑ r ∈ range N, f r‖ ≤ M) : ‖∑' r, f r‖ ≤ M :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat.norm) h

/-- The final exponent estimate:
`e^{t(r(r+1)/2 + Kr + L)} e^{−t g} ≤ e^{(K+L+1)²+L} e^{−tr²/4}` if `r² ≤ g`. -/
lemma n77_g9_exp_final {t K L g : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (r : ℕ) (hg : (r : ℝ) ^ 2 ≤ g) :
    Real.exp (t * ((r : ℝ) * (r + 1) / 2 + K * r + L)) * Real.exp (-(t * g)) ≤
      Real.exp ((K + L + 1) ^ 2 + L) * Real.exp (-(t * r ^ 2 / 4)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : (r : ℝ) * (r + 1) / 2 + K * r + L - g ≤ -(r : ℝ) ^ 2 / 4 + ((K + L + 1) ^ 2 + L) := by
    nlinarith [sq_nonneg ((r : ℝ) / 2 - (K + 1 / 2)), sq_nonneg (K + L + 1), mul_nonneg hK hL]
  have h2 := mul_le_mul_of_nonneg_left h1 ht
  have h3 : t * ((K + L + 1) ^ 2 + L) ≤ (K + L + 1) ^ 2 + L := by
    have : 0 ≤ (K + L + 1) ^ 2 + L := by positivity
    nlinarith
  nlinarith

end MockTheta.N77
