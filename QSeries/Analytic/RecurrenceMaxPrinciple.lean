module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A maximum principle for `f(n + 1) + f(n − 1) = (2 + c(n))f(n)`, `c ≥ 0`

A real sequence `f : ℤ → ℝ` with `f(n + 1) + f(n − 1) = (2 + c(n))·f(n)` and `c(n) ≥ 0` is
"convex where it is positive": if `f(n) > 0` and `f(n + 1) > f(n)`, the differences
`f(k + 1) − f(k)` never decrease for `k ≥ n` and `f` grows at least linearly. So a solution that
is bounded on `ℕ` and tends to `0` as `n → −∞` vanishes (`eq_zero_of_two_add_mul`): a positive
value `f(m) > 0` would force `f(n) ≥ f(m)` for all `n ≤ m`, and the same for `−f`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology

/-- If `f(n) > 0` and `f(n + 1) > f(n)`, then `f(n + k) ≥ f(n) + k·(f(n + 1) − f(n))`. -/
theorem le_of_two_add_mul_step {f c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n, f (n + 1) + f (n - 1) = (2 + c n) * f n) {n : ℤ} (hn : 0 < f n)
    (hup : f n < f (n + 1)) (k : ℕ) :
    f n + k * (f (n + 1) - f n) ≤ f (n + k) ∧ f (n + 1) - f n ≤ f (n + k + 1) - f (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hpos : 0 < f (n + k + 1) := by
      have : (0 : ℝ) ≤ k * (f (n + 1) - f n) := by positivity
      linarith
    have e := hrec (n + k + 1)
    rw [show n + k + 1 - 1 = n + k by ring] at e
    have hcf : 0 ≤ c (n + k + 1) * f (n + k + 1) := mul_nonneg (hc _) hpos.le
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by push_cast; ring]
    push_cast
    refine ⟨by nlinarith, ?_⟩
    nlinarith

/-- If `f(n) > 0` and `f` is bounded above on `[n, ∞)`, then `f(n + 1) ≤ f(n)`. -/
theorem le_of_two_add_mul_of_bdd {f c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n, f (n + 1) + f (n - 1) = (2 + c n) * f n) {B : ℝ}
    (hB : ∀ n : ℕ, f n ≤ B) {n : ℤ} (hn : 0 < f n) : f (n + 1) ≤ f n := by
  by_contra h
  push Not at h
  set δ := f (n + 1) - f n with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (|B - f n + 1| / δ + n.natAbs)
  have h1 := (le_of_two_add_mul_step hc hrec hn h k).1
  have hd : 0 ≤ |B - f n + 1| / δ := div_nonneg (abs_nonneg _) hδ0.le
  have hnk : 0 ≤ n + k := by
    have : (n.natAbs : ℝ) < k := by linarith
    have : (n.natAbs : ℤ) < k := by exact_mod_cast this
    omega
  have hz : n + (k : ℤ) = ((n + k).toNat : ℕ) := by rw [Int.toNat_of_nonneg hnk]
  have hb := hB (n + k).toNat
  rw [← hz] at hb
  have hkδ : |B - f n + 1| < (k : ℝ) * δ := by
    have : (0 : ℝ) ≤ n.natAbs := by positivity
    exact (div_lt_iff₀ hδ0).1 (by linarith)
  have := le_abs_self (B - f n + 1)
  linarith

/-- If `f(m) > 0` and `f` is bounded above on `ℕ`, then `f(n) ≥ f(m)` for all `n ≤ m`. -/
theorem ge_of_two_add_mul_of_bdd {f c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n, f (n + 1) + f (n - 1) = (2 + c n) * f n) {B : ℝ}
    (hB : ∀ n : ℕ, f n ≤ B) {m : ℤ} (hm : 0 < f m) (k : ℕ) : f m ≤ f (m - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set n := m - k with hn
    have hpos : 0 < f n := lt_of_lt_of_le hm ih
    have h1 := le_of_two_add_mul_of_bdd hc hrec hB hpos
    have e := hrec n
    have hcf : 0 ≤ c n * f n := mul_nonneg (hc _) hpos.le
    rw [show m - ((k + 1 : ℕ) : ℤ) = n - 1 by push_cast; ring]
    nlinarith

/-- **Maximum principle**: a real sequence `f : ℤ → ℝ` with
`f(n + 1) + f(n − 1) = (2 + c(n))f(n)`, `c(n) ≥ 0`, bounded on `ℕ` and tending to `0` as
`n → −∞`, vanishes identically. -/
theorem eq_zero_of_two_add_mul {f c : ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hrec : ∀ n, f (n + 1) + f (n - 1) = (2 + c n) * f n) {B : ℝ}
    (hB : ∀ n : ℕ, |f n| ≤ B) (hlim : Tendsto (fun k : ℕ ↦ f (-k)) atTop (𝓝 0)) (n : ℤ) :
    f n = 0 := by
  have key : ∀ g : ℤ → ℝ, (∀ n, g (n + 1) + g (n - 1) = (2 + c n) * g n) →
      (∀ n : ℕ, g n ≤ B) → Tendsto (fun k : ℕ ↦ g (-k)) atTop (𝓝 0) → ∀ m, g m ≤ 0 := by
    intro g hg hgB hgl m
    by_contra h
    push Not at h
    have hge : ∀ k : ℕ, g m ≤ g (m - k) := ge_of_two_add_mul_of_bdd hc hg hgB h
    have hev : ∀ᶠ k : ℕ in atTop, g (-k) < g m :=
      (tendsto_order.1 hgl).2 _ h
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    have h1 := hK (K + m.natAbs) (by omega)
    have ha : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
    have ha1 := neg_abs_le m
    have hj : 0 ≤ m + ((K + m.natAbs : ℕ) : ℤ) := by push_cast; omega
    have h2 := hge (m + ((K + m.natAbs : ℕ) : ℤ)).toNat
    have hz : m - (((m + ((K + m.natAbs : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
        -((K + m.natAbs : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hj]; ring
    rw [hz] at h2
    linarith
  have h1 := key f hrec (fun n ↦ (le_abs_self _).trans (hB n)) hlim n
  have h2 : -f n ≤ 0 := key (fun n ↦ -f n) (fun n ↦ by have := hrec n; linarith)
    (fun n ↦ (neg_le_abs _).trans (hB n)) (by simpa using hlim.neg) n
  linarith

end QSeries.Analytic
