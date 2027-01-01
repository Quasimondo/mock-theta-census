module

public import MockTheta.R163
public import QSeries.Identities.FalseTheta
import Mathlib.Tactic

/-!
# v163 Lemma P158 (iii): Rogers' false theta series for `π = Φ_{1,−}(1)`

From `QSeries.Identities.falseTheta` at `q = pp`.
-/

@[expose] public section

open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

lemma rk_φ_π (n : ℕ) :
    rk_φ 1 (-1 : K) 1 n = (-1) ^ n * (pp : K⸨X⸩) ^ (n * (n + 1) / 2) / (-pp; pp)_n := by
  rw [rk_φ, map_neg, map_one]
  congr 2
  rw [← zpow_natCast]
  congr 1
  rw [Int.natCast_div]
  push_cast
  ring_nf

/-- Lemma P158 (iii): `π = Σ_{k≥0} q^{k(3k+1)/2}(1 − q^{2k+1})`. -/
lemma rk_P158_iii :
    rk_π (K := K) = ∑' k : ℕ, (pp : K⸨X⸩) ^ (k * (3 * k + 1) / 2) * (1 - pp ^ (2 * k + 1)) := by
  unfold rk_π rk_Φ
  rw [← (QSeries.Identities.falseTheta (v_pp_lt_one (K := K))).2.2]
  exact tsum_congr rk_φ_π

/-- **Lemma P158** (v163), whole: (i) `σ_r := Φ_{1,+}(2r − 1) =
(−1)^{r−1}(σ − 2Q_{r−1})/(q; q)_{r−1}` for `r ≥ 1`; (ii) `π_k := Φ_{1,−}(2k − 1)`, `k ∈ ℤ`,
satisfies `π_{k−1} = 2 − (1 + q^{k−1})·π_k`; (iii) (Rogers)
`π = Σ_{k≥0} q^{k(3k+1)/2}(1 − q^{2k+1})`.

Scope: in `K((q))`, `K` any field; `Φ_{c,s}(e) = rk_Φ c s e` (v161), `r = k + 1` in (i);
`q^{k−1}` a `zpow`. (iii) is `QSeries.Identities.falseTheta` at `q = pp`. The remark on
`σ = 1 + Σ (−1)^n q^{n+1}(q)_n` in the text is not part of the lemma and not formalised.

[formalises: v163 Lemma P158] -/
theorem lemmaP158_whole :
    (∀ k : ℕ, rk_Φ 1 1 (2 * k + 1) = (-1) ^ k * (rk_σ - 2 * rk_Q k) / rk_qq (K := K) k) ∧
    (∀ k : ℤ, rk_Φ 1 (-1) (2 * (k - 1) - 1) =
      2 - (1 + (pp : K⸨X⸩) ^ (k - 1)) * rk_Φ 1 (-1) (2 * k - 1)) ∧
    rk_π (K := K) = ∑' k : ℕ, (pp : K⸨X⸩) ^ (k * (3 * k + 1) / 2) * (1 - pp ^ (2 * k + 1)) :=
  ⟨rk_P158_i, rk_P158_ii, rk_P158_iii⟩

end MockTheta.RK
