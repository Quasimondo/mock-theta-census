module

public import MockTheta.LemmaP256
import Mathlib.Tactic

/-!
# v224: Lemma P284 (a), (c), the series `G(s; q)` at `1/q` and at `−q`

`G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m` (`Gs`), so `𝒪 = G(1; ·)`. (a) Replacing `q` by `1/q`
in each term of `𝒪` gives the terms of `G(−1; q)`:
`(q^{−2}; q^{−2})_m = (−1)^m q^{−m(m+1)}(q²; q²)_m`.
(c) `G(−1; −q) = ½(1 − i)G(i; q) + ½(1 + i)G(−i; q)` and
`𝒪(−q) = ½(1 + i)G(i; q) + ½(1 − i)G(−i; q)` for `|q| < 1`, from
`(−1)^{m(m+1)/2} = ½(1 + i)i^m + ½(1 − i)(−i)^m`.
-/

@[expose] public section

open Complex Finset

noncomputable section

namespace MockTheta.V224

open V189 V215

/-- `G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m`. -/
def Gs (s q : ℂ) : ℂ := ∑' m : ℕ, s ^ m * q ^ (m * (m + 1) / 2) * (pochQ (q ^ 2) m)⁻¹

lemma Gs_one (q : ℂ) : Gs 1 q = oeF q := by simp [Gs, oeF]

lemma summable_Gs {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ s ^ m * q ^ (m * (m + 1) / 2) * (pochQ (q ^ 2) m)⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right
    (Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖) ^ 2))) fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h0 : ‖s‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
  have h1 : ‖q‖ ^ (m * (m + 1) / 2) ≤ ‖q‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le (le_tri m)
  calc ‖s‖ ^ m * ‖q‖ ^ (m * (m + 1) / 2) * ‖(pochQ (q ^ 2) m)⁻¹‖
      ≤ 1 * ‖q‖ ^ m * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖) ^ 2) := by
        gcongr; exact norm_inv_pochQ_le hq2 m
    _ = _ := by ring

/-- `(q^{−2}; q^{−2})_m = (−1)^m·q^{−m(m+1)}·(q²; q²)_m`. -/
lemma pochQ_inv (q : ℂ) (hq : q ≠ 0) (m : ℕ) :
    pochQ (q⁻¹ ^ 2) m = (-1) ^ m * q⁻¹ ^ (m * (m + 1)) * pochQ (q ^ 2) m := by
  induction m with
  | zero => simp [pochQ]
  | succ m ih =>
    rw [pochQ_succ, pochQ_succ, ih, show (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) by ring,
      pow_add, ← pow_mul, ← pow_mul, pow_succ (-1 : ℂ)]
    have h : q⁻¹ ^ (2 * (m + 1)) * q ^ (2 * (m + 1)) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
    linear_combination -((-1) ^ m * q⁻¹ ^ (m * (m + 1)) * pochQ (q ^ 2) m) * h

/-- **Lemma P284 (a)**: for every `m` and `q ≠ 0` with `(q²; q²)_m ≠ 0`,
`(1/q)^{m(m+1)/2}/(q^{−2}; q^{−2})_m = (−1)^m·q^{m(m+1)/2}/(q²; q²)_m`. So the series obtained from
`𝒪` by replacing `q` by `1/q` in each term is `G(−1; q)`.

[formalises: v224 Lemma P284 (a)]

Scope: the identity of the terms; `G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m` is `Gs`, and its
terms for `s = −1` are the right-hand side. Part (b), `g(n) = E(n) − O(n)` by the partitions into
parts of alternating parity, is `V224.lemmaP284_b` (`Z2V224.lean`). -/
theorem lemmaP284_a {q : ℂ} (hq : q ≠ 0) (hp : pochQ (q ^ 2) m ≠ 0) :
    q⁻¹ ^ (m * (m + 1) / 2) * (pochQ (q⁻¹ ^ 2) m)⁻¹ =
      (-1) ^ m * q ^ (m * (m + 1) / 2) * (pochQ (q ^ 2) m)⁻¹ := by
  rw [pochQ_inv q hq m]
  have ht : m * (m + 1) = 2 * (m * (m + 1) / 2) :=
    (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)).symm
  generalize m * (m + 1) / 2 = T at *
  have hq' : q ^ T ≠ 0 := pow_ne_zero _ hq
  rw [ht, pow_mul', inv_pow, inv_pow]
  field_simp
  have : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination -this

/-- `(−1)^m(−1)^{m(m+1)/2} = ½(1 − i)i^m + ½(1 + i)(−i)^m`. -/
lemma neg_one_pow_mul_tri (m : ℕ) :
    (-1 : ℂ) ^ m * (-1) ^ (m * (m + 1) / 2) = (1 - I) / 2 * I ^ m + (1 + I) / 2 * (-I) ^ m := by
  rw [neg_one_pow_tri, neg_pow I m]
  have : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (1 - I) / 2 * I ^ m * this

/-- **Lemma P284 (c)**: for `|q| < 1`,
`G(−1; −q) = ½(1 − i)·G(i; q) + ½(1 + i)·G(−i; q)` and
`𝒪(−q) = ½(1 + i)·G(i; q) + ½(1 − i)·G(−i; q)`.

[formalises: v224 Lemma P284 (c)]

Scope: as functions on `|q| < 1` (the addendum: as power series in `q`); `𝒪` is `V215.oeF`,
`G(s; q)` is `Gs`. -/
theorem lemmaP284_c {q : ℂ} (hq : ‖q‖ < 1) :
    Gs (-1) (-q) = (1 - I) / 2 * Gs I q + (1 + I) / 2 * Gs (-I) q ∧
    oeF (-q) = (1 + I) / 2 * Gs I q + (1 - I) / 2 * Gs (-I) q := by
  have hI : ‖I‖ ≤ 1 := by simp
  have hI' : ‖-I‖ ≤ 1 := by simp
  have hs := ((summable_Gs hI hq).mul_left ((1 - I) / 2)).tsum_add
    ((summable_Gs hI' hq).mul_left ((1 + I) / 2))
  have hs' := ((summable_Gs hI hq).mul_left ((1 + I) / 2)).tsum_add
    ((summable_Gs hI' hq).mul_left ((1 - I) / 2))
  rw [Gs, Gs, Gs, ← tsum_mul_left, ← tsum_mul_left, ← hs, oeF, ← tsum_mul_left, ← tsum_mul_left,
    ← hs']
  have e2 : (-q) ^ 2 = q ^ 2 := neg_sq q
  constructor
  · refine tsum_congr fun m ↦ ?_
    rw [e2, neg_pow q, ← mul_assoc, neg_one_pow_mul_tri]
    ring
  · refine tsum_congr fun m ↦ ?_
    rw [e2, neg_pow q, neg_one_pow_tri]
    ring

end MockTheta.V224
