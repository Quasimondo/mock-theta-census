module

public import QSeries.Analytic.RootPochTwoSided
import Mathlib.Tactic

/-!
# Gaussian binomials at `q = ρξ` against the real Gaussian binomials at `Q = ρ^{m²}`

Let `ξ` be a primitive `m`-th root of unity, `q = ρξ` and `Q = ρ^{m²}`. The two-sided block bound
`qPoch_root_two_sided` gives (`norm_qChoose_root_le_real`)

  `‖[A + B; A]_q‖ ≤ K·[⌊A/m⌋ + ⌊B/m⌋; ⌊A/m⌋]_Q`,

the real Gaussian binomial instead of the ordinary binomial of `norm_qChoose_root_le` (the proof is
the same, without the last step `[n; k]_Q ≤ binom(n, k)`). For real `0 ≤ Q ≤ 1` the Gaussian
binomial is monotone in both entries (`qChoose_real_mono_left`, `qChoose_real_mono_right`).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- **Bounds at `q = ρξ`, real Gaussian form**: one constant `K` for
`‖(q; q)_N‖ ≤ K·(Q; Q)_{⌊N/m⌋}` and `‖[A + B; A]_q‖ ≤ K·[⌊A/m⌋ + ⌊B/m⌋; ⌊A/m⌋]_Q`,
`Q = ρ^{m²}`, `ρ₀ ≤ ρ < 1`. -/
theorem norm_qChoose_root_le_real {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ N : ℕ, ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_N‖ ≤
        K * ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) ∧
      ∀ A B : ℕ, ‖qChoose ((ρ : ℂ) * ξ) (A + B) A‖ ≤
        K * qChoose (ρ ^ (m * m)) (A / m + B / m) (A / m) := by
  obtain ⟨c, C, ρ₀, hc, hC, hρ₀0, hρ₀1, hb⟩ := qPoch_root_two_sided hm hξ
  refine ⟨max C (C / c ^ 2), ρ₀, le_max_of_le_left hC.le, hρ₀0, hρ₀1, fun ρ hρ0 hρ1 ↦ ⟨?_, ?_⟩⟩
  · intro N
    have hP0 : 0 ≤ ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1)) :=
      prod_nonneg fun l _ ↦ by
        rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith)
          hρ1.le)
    exact (hb ρ hρ0 hρ1 N).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0)
  · intro A B
    have h0 : 0 ≤ ρ := by linarith
    set Q := ρ ^ (m * m) with hQ
    have hQ0 : 0 ≤ Q := pow_nonneg h0 _
    have hQ1 : Q < 1 := pow_lt_one₀ h0 hρ1 (by positivity)
    set P : ℕ → ℝ := fun ν ↦ ∏ l ∈ range ν, (1 - Q ^ (l + 1)) with hP
    have hPpos : ∀ ν, 0 < P ν := fun ν ↦ prod_pos fun l _ ↦ by
      rw [sub_pos]; exact pow_lt_one₀ hQ0 hQ1 (by omega)
    set q : ℂ := (ρ : ℂ) * ξ with hq
    have hid := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (Nat.le_add_right A B)
    rw [Nat.add_sub_cancel_left] at hid
    have hA := hb ρ hρ0 hρ1 A
    have hB := hb ρ hρ0 hρ1 B
    have hAB := hb ρ hρ0 hρ1 (A + B)
    have hnA : 0 < ‖(q; q)_A‖ := lt_of_lt_of_le (mul_pos hc (hPpos _)) hA.1
    have hnB : 0 < ‖(q; q)_B‖ := lt_of_lt_of_le (mul_pos hc (hPpos _)) hB.1
    have hnorm : ‖qChoose q (A + B) A‖ = ‖(q; q)_(A + B)‖ / (‖(q; q)_A‖ * ‖(q; q)_B‖) := by
      rw [← hid, norm_mul, norm_mul, mul_assoc, mul_div_assoc, div_self (by positivity), mul_one]
    have hidR := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) (Nat.le_add_right (A / m) (B / m))
    rw [Nat.add_sub_cancel_left, qPoch_self_eq_prod, qPoch_self_eq_prod, qPoch_self_eq_prod]
      at hidR
    have hs : A / m + B / m ≤ (A + B) / m := Nat.div_add_div_le_add_div
    have hPs : P ((A + B) / m) ≤ P (A / m + B / m) := prod_one_sub_pow_anti hQ0 hQ1.le hs
    obtain ⟨hqc0, _⟩ := qChoose_real_le_choose hQ0 hQ1.le (A / m + B / m) (A / m)
    rw [hnorm, div_le_iff₀ (by positivity)]
    calc ‖(q; q)_(A + B)‖ ≤ C * P ((A + B) / m) := hAB.2
      _ ≤ C * P (A / m + B / m) := mul_le_mul_of_nonneg_left hPs hC.le
      _ = C * (qChoose Q (A / m + B / m) (A / m) * P (A / m) * P (B / m)) :=
          congrArg (C * ·) hidR.symm
      _ = C / c ^ 2 * qChoose Q (A / m + B / m) (A / m) * ((c * P (A / m)) * (c * P (B / m)))
          := by field_simp
      _ ≤ max C (C / c ^ 2) * qChoose Q (A / m + B / m) (A / m) *
            (‖(q; q)_A‖ * ‖(q; q)_B‖) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hqc0)
            (mul_le_mul hA.1 hB.1 (mul_nonneg hc.le (hPpos _).le) (norm_nonneg _))
            (mul_nonneg (mul_nonneg hc.le (hPpos _).le) (mul_nonneg hc.le (hPpos _).le))
            (mul_nonneg (le_max_of_le_left hC.le) hqc0)

/-- `[n; k]_Q ≤ [n + 1; k]_Q` for real `0 ≤ Q ≤ 1`. -/
lemma qChoose_real_le_succ {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) (n k : ℕ) :
    qChoose Q n k ≤ qChoose Q (n + 1) k := by
  rcases k with _ | k
  · simp
  · rw [qChoose_succ_succ']
    have := (qChoose_real_le_choose h0 h1 n k).1
    have : 0 ≤ Q ^ (n - k) := pow_nonneg h0 _
    nlinarith

/-- `[a + c; a]_Q` is monotone in `c` for real `0 ≤ Q ≤ 1`. -/
lemma qChoose_real_mono_right {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) (a : ℕ) {c c' : ℕ}
    (h : c ≤ c') : qChoose Q (a + c) a ≤ qChoose Q (a + c') a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (by rw [Nat.succ_eq_add_one, ← add_assoc]; exact qChoose_real_le_succ h0 h1 _ _)

/-- `[a + c; a]_Q` is monotone in `a` for real `0 ≤ Q ≤ 1`. -/
lemma qChoose_real_mono_left {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) {a a' : ℕ} (c : ℕ)
    (h : a ≤ a') : qChoose Q (a + c) a ≤ qChoose Q (a' + c) a' := by
  have hs : ∀ x : ℕ, qChoose Q (x + c) x = qChoose Q (c + x) c := fun x ↦ by
    rw [add_comm x c]
    have := qChoose_symm (q := Q) (Nat.le_add_right c x)
    rwa [Nat.add_sub_cancel_left] at this
  rw [hs, hs]
  exact qChoose_real_mono_right h0 h1 c h

end QSeries.Analytic
