module

public import QSeries.Analytic.BaileyRhoInf
import Mathlib.Tactic

/-!
# Bailey's lemma at `ρ₁ = q`, `ρ₂ → ∞`, `a ∈ {1, q}`, with the weakest summability hypothesis

For `0 < ‖q‖ < 1` and a Bailey pair `β_n = Σ_{r≤n} α_r/((q; q)_{n−r}(aq; q)_{n+r})`:

* `a = 1`, `Σ_r ‖α_r‖‖q‖^{r(r−1)/2} < ∞` (`hasSum_one_q`):
  `Σ_n (−1)ⁿq^{n(n−1)/2}(q; q)_nβ_n = Σ_r (−1)^r q^{r(r−1)/2}(1 − q^r)α_r`;
* `a = q`, `Σ_r ‖α_r‖‖q‖^{r(r+1)/2} < ∞` (`hasSum_q_q`):
  `Σ_n (−1)ⁿq^{n(n+1)/2}(q; q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r`.

The case `a = q` is `QSeries.Analytic.BaileyRhoInf.hasSum_q` under the weaker hypothesis. Proof:
the double sum over `(r, m)`, `n = r + m`, converges absolutely since
`C(r + m, 2) ≥ C(r, 2) + C(m, 2)`; the sum over `m` is the `₁φ₁` sum (`hasSum_onePhiOne`) with
`A = q^{r+1}`, `B = q^r` (resp. `B = q^{r+1}`).
-/

@[expose] public section

open Filter Topology Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.BaileyRhoQ

open QSeries.Analytic.BaileyAvg QSeries.Analytic.BaileyRhoInf

lemma summable_choose_two {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖q‖ ^ m.choose 2 := by
  simpa using QSeries.Analytic.summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hq0) hq 1

lemma norm_fQ_le' {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (x : ℕ × ℕ) :
    ‖fQ q α x‖ ≤ bE q / (c0 q * c0 q) *
      ((‖α x.1‖ * ‖q‖ ^ (x.1 + 1).choose 2) * ‖q‖ ^ x.2.choose 2) := by
  have h0 := c0_pos hq
  have h1 := norm_poch_ge (a := q) hq le_rfl x.2
  have h2 := norm_poch_ge hq (norm_sq_le hq) (2 * x.1 + x.2)
  have h3 : ‖(q; q)_(x.1 + x.2)‖ ≤ bE q := norm_poch_le hq _
  have h4 : ‖q ^ (x.1 + x.2 + 1).choose 2‖ ≤ ‖q‖ ^ (x.1 + 1).choose 2 * ‖q‖ ^ x.2.choose 2 := by
    rw [← pow_add]
    refine norm_pow_le_of hq ?_
    rw [show x.1 + x.2 + 1 = (x.1 + 1) + x.2 by ring, choose_two_add (x.1 + 1) x.2]; omega
  rw [fQ, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, div_le_iff₀ (mul_pos (h0.trans_le h1) (h0.trans_le h2))]
  calc ‖q ^ (x.1 + x.2 + 1).choose 2‖ * ‖(q; q)_(x.1 + x.2)‖ * ‖α x.1‖
      ≤ ‖q‖ ^ (x.1 + 1).choose 2 * ‖q‖ ^ x.2.choose 2 * bE q * ‖α x.1‖ := by gcongr
    _ = bE q / (c0 q * c0 q) * ((‖α x.1‖ * ‖q‖ ^ (x.1 + 1).choose 2) * ‖q‖ ^ x.2.choose 2) *
        (c0 q * c0 q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h0.le (h0.le.trans h1))
        (mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))

/-- **Bailey's lemma at `a = q`, `ρ₁ = q`, `ρ₂ → ∞`** (`Σ‖α_r‖‖q‖^{r(r+1)/2} < ∞`):
`Σ_n (−1)ⁿq^{n(n+1)/2}(q; q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r`. -/
theorem hasSum_q_q {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ)
    (hα : Summable fun r ↦ ‖α r‖ * ‖q‖ ^ (r + 1).choose 2) :
    HasSum (fun n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * beta q α n)
      ((1 - q) * ∑' r, (-1) ^ r * q ^ ((r + 1).choose 2) * α r) := by
  have hg : Summable fun x : ℕ × ℕ ↦ (‖α x.1‖ * ‖q‖ ^ (x.1 + 1).choose 2) * ‖q‖ ^ x.2.choose 2 :=
    hα.mul_of_nonneg (summable_choose_two hq0 hq) (fun _ ↦ by positivity) fun _ ↦ by positivity
  have hf : Summable fun x ↦ ‖fQ q α x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_fQ_le' hq α) (hg.mul_left _)
  have hfib := hf.of_norm.hasSum.prod_fiberwise (hasSum_fQ_inner hq0 hq α)
  have h := hasSum_antidiag hf
  rw [← hfib.tsum_eq, tsum_mul_left] at h
  refine h.congr_fun fun n ↦ ?_
  rw [beta, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  simp only [fQ]
  rw [show r + (n - r) = n by omega, show 2 * r + (n - r) = n + r by omega]
  ring

/-- `β_n` relative to `a = 1`: `Σ_{r≤n} α_r/((q; q)_{n−r}(q; q)_{n+r})`. -/
def beta0 (q : ℂ) (α : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ r ∈ range (j + 1), α r / ((q; q)_(j - r) * (q; q)_(j + r))

/-- The double family for pairs relative to `1`. -/
def fO (q : ℂ) (α : ℕ → ℂ) (x : ℕ × ℕ) : ℂ :=
  (-1) ^ (x.1 + x.2) * q ^ ((x.1 + x.2).choose 2) * (q; q)_(x.1 + x.2) * α x.1 /
    ((q; q)_x.2 * (q; q)_(2 * x.1 + x.2))

lemma norm_fO_le {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (x : ℕ × ℕ) :
    ‖fO q α x‖ ≤ bE q / (c0 q * c0 q) *
      ((‖α x.1‖ * ‖q‖ ^ x.1.choose 2) * ‖q‖ ^ x.2.choose 2) := by
  have h0 := c0_pos hq
  have h1 := norm_poch_ge (a := q) hq le_rfl x.2
  have h2 := norm_poch_ge (a := q) hq le_rfl (2 * x.1 + x.2)
  have h3 : ‖(q; q)_(x.1 + x.2)‖ ≤ bE q := norm_poch_le hq _
  have h4 : ‖q ^ (x.1 + x.2).choose 2‖ ≤ ‖q‖ ^ x.1.choose 2 * ‖q‖ ^ x.2.choose 2 := by
    rw [← pow_add]
    refine norm_pow_le_of hq ?_
    rw [choose_two_add x.1 x.2]; omega
  rw [fO, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, div_le_iff₀ (mul_pos (h0.trans_le h1) (h0.trans_le h2))]
  calc ‖q ^ (x.1 + x.2).choose 2‖ * ‖(q; q)_(x.1 + x.2)‖ * ‖α x.1‖
      ≤ ‖q‖ ^ x.1.choose 2 * ‖q‖ ^ x.2.choose 2 * bE q * ‖α x.1‖ := by gcongr
    _ = bE q / (c0 q * c0 q) * ((‖α x.1‖ * ‖q‖ ^ x.1.choose 2) * ‖q‖ ^ x.2.choose 2) *
        (c0 q * c0 q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h0.le (h0.le.trans h1))
        (mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))

/-- The inner sum: `Σ_m fO(r, m) = (−1)^r q^{r(r−1)/2}(1 − q^r)α_r` (`₁φ₁` with `A = q^{r+1}`,
`B = q^r`). -/
lemma hasSum_fO_inner {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (r : ℕ) :
    HasSum (fun m ↦ fO q α (r, m)) ((-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * α r) := by
  set A := q ^ (r + 1) with hA
  set B := q ^ r with hB
  have hAB : ∀ i : ℕ, A * B * q ^ i ≠ 1 := fun i ↦ by
    rw [hA, hB, ← pow_add, ← pow_add]; exact pow_ne_one hq _ (by omega)
  have h := QSeries.Analytic.hasSum_onePhiOne hq0 hq hAB
  have hne := QSeries.Analytic.qPochhammerInf_ne_zero (A * B) hq hAB
  have hp1 : ∀ m, (q; q)_m ≠ 0 := fun m ↦ poch_ne hq le_rfl m
  have hsplit : ∀ m, (q; q)_(2 * r + m) = (q; q)_(2 * r) * (A * B; q)_m := fun m ↦ by
    rw [qPochhammer_add', hA, hB]; congr 1; ring_nf
  have hp3 : ∀ m, (A * B; q)_m ≠ 0 := fun m ↦ by
    have := hp1 (2 * r + m); rw [hsplit] at this; exact right_ne_zero_of_mul this
  set K := (-1) ^ r * q ^ (r.choose 2) * (q; q)_r * α r / (q; q)_(2 * r) with hK
  have hterm : ∀ m, fO q α (r, m) =
      K * ((A; q)_m * QSeries.Analytic.eulerCoeff q m * B ^ m / (A * B; q)_m) := fun m ↦ by
    simp only [fO, QSeries.Analytic.eulerCoeff]
    rw [hsplit, qPochhammer_add', choose_two_add, hK, hA, hB]
    rw [show q * q ^ r = q ^ (r + 1) by ring]
    have := hp1 m; have := hp1 (2 * r); have := hp3 m
    rw [hA, hB] at this
    field_simp
    ring
  have hval : K * (qPochhammerInf B q / qPochhammerInf (A * B) q) =
      (-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * α r := by
    have e1 := QSeries.Analytic.qPochhammerInf_eq_qPochhammer_mul B hq (r + 1)
    rw [show B * q ^ (r + 1) = A * B by rw [hA, hB]; ring] at e1
    have e2 : (q; q)_r * (B; q)_(r + 1) = (1 - q ^ r) * (q; q)_(2 * r) := by
      have e3 := qPochhammer_add' (a := q) (q := q) r r
      rw [hB, qPochhammer_succ, show 2 * r = r + r by ring, e3,
        show q ^ r * q = q * q ^ r by ring]
      ring
    have := hp1 (2 * r)
    rw [e1, mul_div_assoc, div_self hne, mul_one, hK, div_mul_eq_mul_div, div_eq_iff this]
    linear_combination ((-1) ^ r * q ^ (r.choose 2) * α r) * e2
  rw [← hval]
  exact (h.mul_left K).congr_fun hterm |>.congr_fun fun _ ↦ rfl

/-- **Bailey's lemma at `a = 1`, `ρ₁ = q`, `ρ₂ → ∞`** (`Σ‖α_r‖‖q‖^{r(r−1)/2} < ∞`):
`Σ_n (−1)ⁿq^{n(n−1)/2}(q; q)_nβ_n = Σ_r (−1)^r q^{r(r−1)/2}(1 − q^r)α_r`. -/
theorem hasSum_one_q {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ)
    (hα : Summable fun r ↦ ‖α r‖ * ‖q‖ ^ r.choose 2) :
    HasSum (fun n ↦ (-1) ^ n * q ^ (n.choose 2) * (q; q)_n * beta0 q α n)
      (∑' r, (-1) ^ r * q ^ (r.choose 2) * (1 - q ^ r) * α r) := by
  have hg : Summable fun x : ℕ × ℕ ↦ (‖α x.1‖ * ‖q‖ ^ x.1.choose 2) * ‖q‖ ^ x.2.choose 2 :=
    hα.mul_of_nonneg (summable_choose_two hq0 hq) (fun _ ↦ by positivity) fun _ ↦ by positivity
  have hf : Summable fun x ↦ ‖fO q α x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_fO_le hq α) (hg.mul_left _)
  have hfib := hf.of_norm.hasSum.prod_fiberwise (hasSum_fO_inner hq0 hq α)
  have h := hasSum_antidiag hf
  rw [← hfib.tsum_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [beta0, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  simp only [fO]
  rw [show r + (n - r) = n by omega, show 2 * r + (n - r) = n + r by omega]
  ring

/-- The pair relation `Bailey.IsBaileyPair 1 q α β` gives `β = beta0 q α` (`‖q‖ < 1`). -/
lemma beta0_of_isBaileyPair {q : ℂ} (hq : ‖q‖ < 1) {α β : ℕ → ℂ}
    (h : Bailey.IsBaileyPair 1 q α β) (n : ℕ) : β n = beta0 q α n := by
  rw [h n, beta0]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [one_mul, bInv_eq (poch_ne hq le_rfl _), bInv_eq (poch_ne hq le_rfl _)]
  field_simp

/-- The pair relation `Bailey.IsBaileyPair q q α β` gives `β = beta q α` (`‖q‖ < 1`). -/
lemma beta_of_isBaileyPair {q : ℂ} (hq : ‖q‖ < 1) {α β : ℕ → ℂ}
    (h : Bailey.IsBaileyPair q q α β) (n : ℕ) : β n = beta q α n := by
  rw [h n, beta]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [bInv_eq (poch_ne hq le_rfl _), bInv_eq (poch_ne hq (norm_sq_le hq) _)]
  field_simp

end QSeries.Analytic.BaileyRhoQ
