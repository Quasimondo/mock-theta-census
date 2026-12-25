module

public import MockTheta.R163F
import Mathlib.Tactic

/-!
# v193 Lemma P200: the theta form of `Ψ`

`Ψ(q) = Σ_m (−1)^m q^{m(m+1)/2}/(−q; q)_m` (`rk_π`, which is `Φ_{1,−}(1)` of v161). The first form
is Rogers' false theta identity (`QSeries.Identities.falseTheta`); the second is the split of a
sum over `ℤ` at `n = 0`.
-/

@[expose] public section

open Filter WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-- The terms `sgn(n + 1/6)·q^{n(3n+1)/2}`, `n ∈ ℤ`. -/
noncomputable def rk_ψterm (n : ℤ) : K⸨X⸩ :=
  (if 0 ≤ n then 1 else -1) * (pp : K⸨X⸩) ^ (n * (3 * n + 1) / 2)

lemma rk_summable_pp_nat {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable fun n : ℕ ↦ (pp : K⸨X⸩) ^ e n := by
  refine LaurentSeries.summable_of_valuation_le 0 fun n ↦ ?_
  rw [← zpow_natCast, rk_v_pp_zpow, exp_le_exp]
  have := he n
  omega

lemma rk_ψterm_nat (n : ℕ) : rk_ψterm (K := K) n = (pp : K⸨X⸩) ^ (n * (3 * n + 1) / 2) := by
  have h : (0 : ℤ) ≤ n := by positivity
  simp only [rk_ψterm, h, ↓reduceIte, one_mul, ← zpow_natCast]
  congr 1

lemma rk_ψterm_neg (n : ℕ) :
    rk_ψterm (K := K) (-(n + 1 : ℕ)) = -(pp : K⸨X⸩) ^ (n * (3 * n + 1) / 2 + 2 * n + 1) := by
  have h : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
  simp only [rk_ψterm, h, ↓reduceIte, ← zpow_natCast, neg_one_mul]
  congr 2
  have h2 : (n * (3 * n + 1) / 2 + 2 * n + 1 : ℕ) = (n + 1) * (3 * n + 2) / 2 := by
    rw [show (n + 1) * (3 * n + 2) = n * (3 * n + 1) + (2 * n + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
    omega
  rw [h2, Int.natCast_div]
  push_cast
  congr 1

lemma rk_le_e (n : ℕ) : n ≤ n * (3 * n + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le two_pos]
  rcases n with _ | n
  · simp
  · exact Nat.mul_le_mul_left _ (by omega)

/-- **Lemma P200** (v193): `Ψ(q) = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1}) =
Σ_{n∈ℤ} sgn(n + 1/6)·q^{n(3n+1)/2}`.

[formalises: v193 Lemma P200]

Scope: in `K((q))`, `K` any field; `Ψ = rk_π = Σ_m (−1)^m q^{m(m+1)/2}/(−q; q)_m` (the notation of
v191); `sgn(n + 1/6)` written `if 0 ≤ n then 1 else −1`; the second form as a `HasSum` over `ℤ`.
The text takes the first form from the Rogers–Fine identity; here it is
`QSeries.Identities.falseTheta`. -/
theorem lemmaP200 :
    rk_π (K := K) = ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (3 * n + 1) / 2) * (1 - pp ^ (2 * n + 1)) ∧
    HasSum (rk_ψterm (K := K)) (rk_π (K := K)) := by
  refine ⟨rk_P158_iii, ?_⟩
  have hA := rk_summable_pp_nat (K := K) rk_le_e
  have hB := rk_summable_pp_nat (K := K) (e := fun n ↦ n * (3 * n + 1) / 2 + 2 * n + 1)
    fun n ↦ by have := rk_le_e n; omega
  rw [rk_P158_iii]
  have H := HasSum.of_nat_of_neg_add_one (f := rk_ψterm (K := K))
    (hA.hasSum.congr_fun fun n ↦ by simpa using rk_ψterm_nat (K := K) n)
    (hB.hasSum.neg.congr_fun fun n ↦ by
      have := rk_ψterm_neg (K := K) n
      push_cast at this
      simpa using this)
  convert H using 1
  rw [← sub_eq_add_neg, ← hA.tsum_sub hB]
  exact tsum_congr fun n ↦ by ring
end MockTheta.RK
