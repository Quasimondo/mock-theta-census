module

public import MockTheta.N18T80
public import QSeries.AppellLerch.InvJTheta
import Mathlib.Tactic

/-!
# Theorem 48 (v64), parts 1 and 2, given (AL): `𝔪(q) = ½μ(q) − (q; q)∞⁵/(4(q²; q²)∞⁴)`, (I4′)

McIntosh's second-order mock theta functions over `ℂ` (`n26_t48_mu`, `n26_t48_A`, `n26_t48_B`),
and the two formulas of the literature used in v64 §5, as propositions:

* `n26_t48_AL q`: (AL), the Lambert series of `μ` (arXiv:2112.13482),
  `μ(q) = [(q; q²)∞/(q²; q²)∞]·[1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})]`
  (proved in `MockTheta.N26T48AL`);
* `n26_t48_Andrews q`: Andrews' relation `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴`
  (proved in `MockTheta.N26T48And`).

Proved here:

* `n26_t48_G`: (G), `φ(−q)² = 1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ)` (classical; from the
  partial fraction expansion of `1/j`, `QSeries.AppellLerch.hasSum_inv_jTheta`);
* `n26_t48_lambert_split`: the Lambert series of `𝔪` is `2E − φ(−q)²`, `E` the series of (AL);
* `n26_t48_part1_of_AL`: part 1, from (AL) (and Andrews' relation for the second form);
* `n26_t48_part2_of_AL`: part 2, (I4′) of v62, from part 1 at `q = −t`, `q = t²` and
  Theorem 47.

The theorems with the tags, without these hypotheses, are in `MockTheta.N26T48c`.
-/

@[expose] public section

namespace MockTheta.N26

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

variable {q t : ℂ}

/-- McIntosh's `μ(q) = Σ_{n≥0} (−1)ⁿq^{n²}(q; q²)_n/(−q²; q²)_n²` (v58). -/
noncomputable def n26_t48_mu (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ n ^ 2 * qPochhammer q (q ^ 2) n / qPochhammer (-q ^ 2) (q ^ 2) n ^ 2

/-- McIntosh's `A(q) = Σ_{n≥0} q^{(n+1)²}(−q; q²)_n/(q; q²)_{n+1}²` (v58). -/
noncomputable def n26_t48_A (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n + 1) ^ 2 * qPochhammer (-q) (q ^ 2) n / qPochhammer q (q ^ 2) (n + 1) ^ 2

/-- McIntosh's `B(q) = Σ_{n≥0} q^{n(n+1)}(−q²; q²)_n/(q; q²)_{n+1}²` (v58). -/
noncomputable def n26_t48_B (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) * qPochhammer (-q ^ 2) (q ^ 2) n /
    qPochhammer q (q ^ 2) (n + 1) ^ 2

/-- **(AL)** (v64 §5; literature, arXiv:2112.13482) at the point `q`:
`μ(q) = [(q; q²)∞/(q²; q²)∞]·[1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})]`. -/
def n26_t48_AL (q : ℂ) : Prop :=
  n26_t48_mu q = qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
    (1 + 4 * ∑' k : ℕ, q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1))))

/-- **Andrews' relation** (v64 §5; McIntosh, eq. (9)) at the point `q`:
`μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴`. -/
def n26_t48_Andrews (q : ℂ) : Prop :=
  n26_t48_mu q + 4 * n26_t48_A (-q) = qPochhammerInf q q ^ 5 / qPochhammerInf (q ^ 2) (q ^ 2) ^ 4

/-- `(n+2 choose 2) = (n+1)(n+2)/2`. -/
theorem n26_t48_choose (n : ℕ) : (n + 2).choose 2 = (n + 1) * (n + 2) / 2 := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

/-- **(G)** (v64 §5; classical): `φ(−q)² = 1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ)`, and the
series converges. -/
theorem n26_t48_G (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (-1) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1))) ∧
    n14_phi (-q) ^ 2 =
      1 + 4 * ∑' n : ℕ, (-1) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1)) := by
  have hs := hasSum_lambert_alt_nat hq0 hq
  have h := one_add_four_mul_tsum_lambert_alt hq0 hq
  simp only [n26_t48_choose] at hs h
  refine ⟨hs.summable, ?_⟩
  have hN := qPochhammerInf_neg_ne_zero_of_norm_lt hq
  have hNO := qPochhammerInf_neg_mul_odd hq
  rw [h, n18_phi_neg hq0 hq, n18_e1_eq hq, eq_div_iff (pow_ne_zero 2 hN)]
  linear_combination (qPochhammerInf q (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
    (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) + 1)) * hNO

/-- The Lambert series of `𝔪` splits: with `E = 1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})` (the terms
with even `n`),
`1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ) = 2E − [1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ)]`
(v64, proof of Theorem 48). -/
theorem n26_t48_lambert_split (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 + 4 * ∑' n : ℕ, q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)) =
      2 * (1 + 4 * ∑' k : ℕ, q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1)))) -
        (1 + 4 * ∑' n : ℕ, (-1) ^ (n + 1) * q ^ (n + 2).choose 2 / (1 + q ^ (n + 1))) := by
  have ha := (hasSum_lambert_neg_one_nat two_ne_zero hq0 hq).summable
  have hb := (hasSum_lambert_alt_nat hq0 hq).summable
  set a : ℕ → ℂ := fun n ↦ q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)) with ha_def
  have hb' : (fun n : ℕ ↦ (-1) ^ (n + 1) * q ^ (n + 2).choose 2 / (1 + q ^ (n + 1))) =
      fun n ↦ (-1) ^ (n + 1) * a n := by
    funext n; rw [ha_def, mul_div_assoc]
  rw [hb'] at hb ⊢
  have hodd : Summable fun k : ℕ ↦ a (2 * k + 1) :=
    ha.comp_injective fun x y h ↦ by
      have h' : 2 * x + 1 = 2 * y + 1 := h
      omega
  have hE : (fun k : ℕ ↦ q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1)))) =
      fun k ↦ a (2 * k + 1) := by
    funext k
    have e : (2 * k + 1 + 2).choose 2 = 2 * (k + 1) ^ 2 + (k + 1) := by
      have e1 : (2 * k + 1 + 2) * (2 * k + 1 + 2 - 1) = 2 * (2 * (k + 1) ^ 2 + (k + 1)) := by
        rw [show 2 * k + 1 + 2 - 1 = 2 * k + 2 by omega]; ring
      rw [Nat.choose_two_right, e1, Nat.mul_div_cancel_left _ two_pos]
    rw [ha_def]
    simp only [e, show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
  rw [hE]
  have e0 : (fun k : ℕ ↦ a (2 * k) + (-1) ^ (2 * k + 1) * a (2 * k)) = fun _ ↦ 0 := by
    funext k; rw [pow_succ, pow_mul]; norm_num
  have e1 : (fun k : ℕ ↦ a (2 * k + 1) + (-1) ^ (2 * k + 1 + 1) * a (2 * k + 1)) =
      fun k ↦ 2 * a (2 * k + 1) := by
    funext k; rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
  have hf := tsum_even_add_odd (f := fun n ↦ a n + (-1) ^ (n + 1) * a n)
    (by rw [e0]; exact summable_zero) (by rw [e1]; exact hodd.mul_left 2)
  rw [e0, e1, tsum_zero, zero_add, tsum_mul_left, ha.tsum_add hb] at hf
  linear_combination (-4 : ℂ) * hf

/-- Theorem 48, part 1 (v64), from (AL): `𝔪(q) = ½μ(q) − (q; q)∞⁵/(4(q²; q²)∞⁴)`; with
Andrews' relation `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴` also `𝔪(q) = ¼μ(q) − A(−q)`. The proof
of the text: (m2), the split of the Lambert series into even and odd `n`, (G) and (AL). The
form without hypotheses is `n26_theorem48_1`. -/
theorem n26_t48_part1_of_AL (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hAL : n26_t48_AL q) :
    n14_frakm q = n26_t48_mu q / 2 -
        qPochhammerInf q q ^ 5 / (4 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 4) ∧
    (n26_t48_Andrews q → n14_frakm q = n26_t48_mu q / 4 - n26_t48_A (-q)) := by
  have key : n14_frakm q = n26_t48_mu q / 2 -
      qPochhammerInf q q ^ 5 / (4 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 4) := by
    have hm := appellLerch_one_neg_one two_ne_zero hq0 hq
    have hG := one_add_four_mul_tsum_lambert_alt hq0 hq
    have hNO := qPochhammerInf_neg_mul_odd hq
    have hJ2 := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hq)
    have hO : qPochhammerInf q (q ^ 2) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hNO; exact zero_ne_one hNO
    have hN : qPochhammerInf (-q) q = (qPochhammerInf q (q ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left hNO
    unfold n26_t48_AL at hAL
    rw [n14_frakm, hm, n26_t48_lambert_split hq0 hq, hG, jTheta_neg_one hq, hAL, n18_e1_eq hq, hN]
    field_simp
    ring
  refine ⟨key, fun hA ↦ ?_⟩
  unfold n26_t48_Andrews at hA
  rw [key]
  linear_combination (1 / 4 : ℂ) * hA

/-- Theorem 48, part 2 (v64), from (AL) at `−t` and `t²`: (I4′) of v62,
`s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²; t⁴)∞⁵(t⁴; t⁴)∞/Π²`, `Π = (−t; t²)∞`. The proof of the
text: part 1 at `q = −t` and `q = t²` in Theorem 47. The form without hypotheses is
`n26_theorem48_2`. -/
theorem n26_t48_part2_of_AL (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hAL1 : n26_t48_AL (-t))
    (hAL2 : n26_t48_AL (t ^ 2)) :
    n18_s0 (-t) - n18_Delta (-t) =
      n26_t48_mu (t ^ 2) / qPochhammerInf (-t) (t ^ 2) ^ 2 -
        qPochhammerInf (-t) (t ^ 2) * n26_t48_mu (-t) / 2 -
          qPochhammerInf (t ^ 2) (t ^ 4) ^ 5 * qPochhammerInf (t ^ 4) (t ^ 4) /
            (2 * qPochhammerInf (-t) (t ^ 2) ^ 2) := by
  have hmt : ‖-t‖ < 1 := by rwa [norm_neg]
  have hQ := n18_norm_sq_lt ht
  have h47 := n18_theorem47.2 t ht0 ht
  have h1 := (n26_t48_part1_of_AL (neg_ne_zero.mpr ht0) hmt hAL1).1
  have h2 := (n26_t48_part1_of_AL (n18_sq_ne_zero ht0) hQ hAL2).1
  have e1 := n18_e1_eq hmt
  have e2 := n18_e1_eq hQ
  rw [neg_sq] at h1 e1
  rw [← pow_mul] at h2 e2
  norm_num only at h2 e2
  have hJ := qPochhammerInf_self_ne_zero hQ
  have hJ4 : qPochhammerInf (t ^ 4) (t ^ 4) ≠ 0 :=
    qPochhammerInf_self_ne_zero (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num))
  have hPi := n18_Pi_ne_zero ht
  rw [h47, h1, h2, e1, e2]
  field_simp
  ring

end MockTheta.N26
