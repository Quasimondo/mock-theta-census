module

public import QSeries.Analytic.BaileyOneLimit
public import QSeries.Analytic.OnePhiOne
import Mathlib.Tactic

/-!
# Bailey's lemma with `ρ₁ → ∞` and `ρ₂ = aq` over `ℂ`

For `0 < ‖q‖ < 1` and `Σ‖α_r‖ < ∞`:

* pairs relative to `q`, `β_n = Σ_{r≤n} α_r/((q)_{n−r}(q²; q)_{n+r})` (`BaileyAvg.beta`):
  `Σ_n (−1)ⁿq^{n(n+1)/2}(q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r` (`hasSum_q`);
* pairs relative to `1` with `α₀ = 0`, `β_n = Σ_{r≤n} α_r/((q)_{n−r}(q)_{n+r})`
  (`BaileyOne.beta1`): `Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1}β_n =
  Σ_{r≥1} (−1)^r q^{r(r+1)/2}α_r/(1 − q^r)` (`hasSum_one`).

Proof: write the left side as a double sum over `(r, m)`, `n = r + m`, absolutely convergent; the
sum over `m` is the `₁φ₁` sum (`hasSum_onePhiOne`) with `A = q^{r+1}` and `B = q^{r+1}`, resp.
`B = q^{r+2}`.
-/

@[expose] public section

open Filter Topology Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.BaileyRhoInf

open QSeries.Analytic.BaileyAvg QSeries.Analytic.BaileyOne

lemma choose_two_add (r m : ℕ) : (r + m).choose 2 = r.choose 2 + m.choose 2 + r * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.choose_succ_succ', ih, Nat.choose_succ_succ' m 1]
    simp only [Nat.choose_one_right]
    ring

lemma le_choose_two (r m : ℕ) : m ≤ (r + m + 1).choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega

/-- The constant `E = exp(‖q‖/(1 − ‖q‖))` bounding `‖(q; q)_n‖`. -/
def bE (q : ℂ) : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))

lemma norm_pow_le_of {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ} (h : a ≤ b) : ‖q ^ b‖ ≤ ‖q‖ ^ a := by
  rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le h

lemma pow_ne_one {q : ℂ} (hq : ‖q‖ < 1) (a : ℕ) (ha : 1 ≤ a) : q ^ a ≠ 1 := fun h ↦ by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne this

lemma hasSum_antidiag {f : ℕ × ℕ → ℂ} (hf : Summable fun x ↦ ‖f x‖) :
    HasSum (fun n ↦ ∑ r ∈ range (n + 1), f (r, n - r)) (∑' x, f x) := by
  have hS := hf.of_norm.hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  convert hsig using 1
  funext n
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Finset.sum_coe_sort _ _).symm

/-! ## Pairs relative to `q` -/

/-- The double family `(r, m) ↦` the term of `α_r` in the `n = r + m` term. -/
def fQ (q : ℂ) (α : ℕ → ℂ) (x : ℕ × ℕ) : ℂ :=
  (-1) ^ (x.1 + x.2) * q ^ ((x.1 + x.2 + 1).choose 2) * (q; q)_(x.1 + x.2) * α x.1 /
    ((q; q)_x.2 * (q * q; q)_(2 * x.1 + x.2))

lemma norm_fQ_le {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (x : ℕ × ℕ) :
    ‖fQ q α x‖ ≤ bE q / (c0 q * c0 q) * (‖α x.1‖ * ‖q‖ ^ x.2) := by
  have h0 := c0_pos hq
  have h1 := norm_poch_ge (a := q) hq le_rfl x.2
  have h2 := norm_poch_ge hq (norm_sq_le hq) (2 * x.1 + x.2)
  have h3 : ‖(q; q)_(x.1 + x.2)‖ ≤ bE q := norm_poch_le hq _
  have h4 := norm_pow_le_of hq (le_choose_two x.1 x.2)
  rw [fQ, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, div_le_iff₀ (mul_pos (h0.trans_le h1) (h0.trans_le h2))]
  calc ‖q ^ (x.1 + x.2 + 1).choose 2‖ * ‖(q; q)_(x.1 + x.2)‖ * ‖α x.1‖
      ≤ ‖q‖ ^ x.2 * bE q * ‖α x.1‖ := by gcongr
    _ = bE q / (c0 q * c0 q) * (‖α x.1‖ * ‖q‖ ^ x.2) * (c0 q * c0 q) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h0.le (h0.le.trans h1))
        (mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))

lemma summable_fQ {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ → ℂ} (hα : Summable fun r ↦ ‖α r‖) :
    Summable fun x ↦ ‖fQ q α x‖ := by
  have hg : Summable fun x : ℕ × ℕ ↦ ‖α x.1‖ * ‖q‖ ^ x.2 :=
    hα.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun _ ↦ norm_nonneg _)
      fun _ ↦ by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_fQ_le hq α) (hg.mul_left _)

/-- The inner sum: `Σ_m fQ(r, m) = (1 − q)(−1)^r q^{r(r+1)/2}α_r` (`₁φ₁` with
`A = B = q^{r+1}`). -/
lemma hasSum_fQ_inner {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (r : ℕ) :
    HasSum (fun m ↦ fQ q α (r, m)) ((1 - q) * ((-1) ^ r * q ^ ((r + 1).choose 2) * α r)) := by
  set A := q ^ (r + 1) with hA
  have hAB : ∀ i : ℕ, A * A * q ^ i ≠ 1 := fun i ↦ by
    rw [hA, ← pow_add, ← pow_add]; exact pow_ne_one hq _ (by omega)
  have h := hasSum_onePhiOne hq0 hq hAB
  have hne := qPochhammerInf_ne_zero (A * A) hq hAB
  have hp1 : ∀ m, (q; q)_m ≠ 0 := fun m ↦ poch_ne hq le_rfl m
  have hp2 : ∀ m, (q * q; q)_m ≠ 0 := fun m ↦ poch_ne hq (norm_sq_le hq) m
  have hsplit : ∀ m, (q * q; q)_(2 * r + m) = (q * q; q)_(2 * r) * (A * A; q)_m := fun m ↦ by
    rw [qPochhammer_add', hA]; congr 1; ring_nf
  have hp3 : ∀ m, (A * A; q)_m ≠ 0 := fun m ↦ by
    have := hp2 (2 * r + m); rw [hsplit] at this; exact right_ne_zero_of_mul this
  set K := (-1) ^ r * q ^ ((r + 1).choose 2) * (q; q)_r * α r / (q * q; q)_(2 * r) with hK
  have hterm : ∀ m, fQ q α (r, m) =
      K * ((A; q)_m * eulerCoeff q m * A ^ m / (A * A; q)_m) := fun m ↦ by
    simp only [fQ, eulerCoeff]
    rw [hsplit, qPochhammer_add', show r + m + 1 = (r + 1) + m by ring, choose_two_add, hK, hA]
    rw [show q * q ^ r = q ^ (r + 1) by ring]
    have := hp1 m; have := hp2 (2 * r); have := hp3 m
    rw [hA] at this
    field_simp
    ring
  have hval : K * (qPochhammerInf A q / qPochhammerInf (A * A) q) =
      (1 - q) * ((-1) ^ r * q ^ ((r + 1).choose 2) * α r) := by
    have e1 := qPochhammerInf_eq_qPochhammer_mul A hq (r + 1)
    rw [show A * q ^ (r + 1) = A * A by rw [hA]] at e1
    have e2 : (q; q)_r * (A; q)_(r + 1) = (1 - q) * (q * q; q)_(2 * r) := by
      have e3 := qPochhammer_add' (a := q) (q := q) r (r + 1)
      have e4 := qPochhammer_add' (a := q) (q := q) 1 (2 * r)
      rw [show r + (r + 1) = 1 + 2 * r by ring, e4] at e3
      rw [hA, show q ^ (r + 1) = q * q ^ r by ring, ← e3]
      simp [qPochhammer]
    have := hp2 (2 * r)
    rw [e1, mul_div_assoc, div_self hne, mul_one, hK, div_mul_eq_mul_div, div_eq_iff this]
    linear_combination ((-1) ^ r * q ^ ((r + 1).choose 2) * α r) * e2
  rw [← hval]
  exact (h.mul_left K).congr_fun hterm |>.congr_fun fun _ ↦ rfl

/-- **Bailey's lemma at `a = q`, `ρ₁ → ∞`, `ρ₂ = q`**: for `0 < ‖q‖ < 1`, `Σ‖α_r‖ < ∞` and
`β_n = Σ_{r≤n} α_r/((q)_{n−r}(q²; q)_{n+r})`,
`Σ_n (−1)ⁿq^{n(n+1)/2}(q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r`. -/
theorem hasSum_q {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ)
    (hα : Summable fun r ↦ ‖α r‖) :
    HasSum (fun n ↦ (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * beta q α n)
      ((1 - q) * ∑' r, (-1) ^ r * q ^ ((r + 1).choose 2) * α r) := by
  have hf := summable_fQ hq hα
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

/-! ## Pairs relative to `1` -/

/-- The double family for pairs relative to `1` (`R = r + 1`, `n = r + m`). -/
def f1 (q : ℂ) (α : ℕ → ℂ) (x : ℕ × ℕ) : ℂ :=
  (-1) ^ (x.1 + x.2 + 1) * q ^ ((x.1 + x.2 + 2).choose 2) * (q; q)_(x.1 + x.2) * α (x.1 + 1) /
    ((q; q)_x.2 * (q; q)_(2 * x.1 + 2 + x.2))

lemma norm_f1_le {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ → ℂ) (x : ℕ × ℕ) :
    ‖f1 q α x‖ ≤ bE q / (c0 q * c0 q) * (‖α (x.1 + 1)‖ * ‖q‖ ^ x.2) := by
  have h0 := c0_pos hq
  have h1 := norm_poch_ge (a := q) hq le_rfl x.2
  have h2 := norm_poch_ge (a := q) hq le_rfl (2 * x.1 + 2 + x.2)
  have h3 : ‖(q; q)_(x.1 + x.2)‖ ≤ bE q := norm_poch_le hq _
  have h4 := norm_pow_le_of hq (le_choose_two (x.1 + 1) x.2)
  rw [show x.1 + 1 + x.2 + 1 = x.1 + x.2 + 2 by ring] at h4
  rw [f1, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, div_le_iff₀ (mul_pos (h0.trans_le h1) (h0.trans_le h2))]
  calc ‖q ^ (x.1 + x.2 + 2).choose 2‖ * ‖(q; q)_(x.1 + x.2)‖ * ‖α (x.1 + 1)‖
      ≤ ‖q‖ ^ x.2 * bE q * ‖α (x.1 + 1)‖ := by gcongr
    _ = bE q / (c0 q * c0 q) * (‖α (x.1 + 1)‖ * ‖q‖ ^ x.2) * (c0 q * c0 q) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h0.le (h0.le.trans h1))
        (mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))

lemma summable_f1 {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ → ℂ} (hα : Summable fun r ↦ ‖α r‖) :
    Summable fun x ↦ ‖f1 q α x‖ := by
  have hα1 : Summable fun r ↦ ‖α (r + 1)‖ := (summable_nat_add_iff 1).2 hα
  have hg : Summable fun x : ℕ × ℕ ↦ ‖α (x.1 + 1)‖ * ‖q‖ ^ x.2 :=
    hα1.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun _ ↦ norm_nonneg _)
      fun _ ↦ by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_f1_le hq α) (hg.mul_left _)

/-- The inner sum for pairs relative to `1` (`₁φ₁` with `A = q^{r+1}`, `B = q^{r+2}`). -/
lemma hasSum_f1_inner {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (r : ℕ) :
    HasSum (fun m ↦ f1 q α (r, m))
      ((-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * α (r + 1) / (1 - q ^ (r + 1))) := by
  set A := q ^ (r + 1) with hA
  set B := q ^ (r + 2) with hB
  have hAB : ∀ i : ℕ, A * B * q ^ i ≠ 1 := fun i ↦ by
    rw [hA, hB, ← pow_add, ← pow_add]; exact pow_ne_one hq _ (by omega)
  have h := hasSum_onePhiOne hq0 hq hAB
  have hp1 : ∀ m, (q; q)_m ≠ 0 := fun m ↦ poch_ne hq le_rfl m
  have hsplit : ∀ m, (q; q)_(2 * r + 2 + m) = (q; q)_(2 * r + 2) * (A * B; q)_m := fun m ↦ by
    rw [qPochhammer_add', hA, hB]; congr 1; ring_nf
  have hp3 : ∀ m, (A * B; q)_m ≠ 0 := fun m ↦ by
    have := hp1 (2 * r + 2 + m); rw [hsplit] at this; exact right_ne_zero_of_mul this
  have h1r : (1 : ℂ) - q ^ (r + 1) ≠ 0 := sub_ne_zero.2 (pow_ne_one hq _ (by omega)).symm
  set K := (-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * (q; q)_r * α (r + 1) / (q; q)_(2 * r + 2)
    with hK
  have hterm : ∀ m, f1 q α (r, m) =
      K * ((A; q)_m * eulerCoeff q m * B ^ m / (A * B; q)_m) := fun m ↦ by
    simp only [f1, eulerCoeff]
    rw [hsplit, qPochhammer_add', show r + m + 2 = (r + 2) + m by ring, choose_two_add, hK, hA,
      hB]
    rw [show q * q ^ r = q ^ (r + 1) by ring]
    have := hp1 m; have := hp1 (2 * r + 2); have := hp3 m
    rw [hA, hB] at this
    field_simp
    ring
  have hval : K * (qPochhammerInf B q / qPochhammerInf (A * B) q) =
      (-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * α (r + 1) / (1 - q ^ (r + 1)) := by
    have hne := qPochhammerInf_ne_zero (A * B) hq hAB
    have e1 := qPochhammerInf_eq_qPochhammer_mul B hq (r + 1)
    rw [show B * q ^ (r + 1) = A * B by rw [hA, hB]; ring] at e1
    have e2 : (q; q)_r * (1 - q ^ (r + 1)) * (B; q)_(r + 1) = (q; q)_(2 * r + 2) := by
      have e3 := qPochhammer_add' (a := q) (q := q) (r + 1) (r + 1)
      have e5 : (q; q)_(r + 1) = (q; q)_r * (1 - q ^ (r + 1)) := by
        rw [qPochhammer, qPochhammer, prod_range_succ]; ring
      rw [show r + 1 + (r + 1) = 2 * r + 2 by ring, e5,
        show q * q ^ (r + 1) = q ^ (r + 2) by ring] at e3
      rw [e3, hB]
    have := hp1 (2 * r + 2)
    rw [e1, mul_div_assoc, div_self hne, mul_one, hK, div_mul_eq_mul_div,
      div_eq_div_iff this h1r]
    linear_combination ((-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * α (r + 1)) * e2
  rw [← hval]
  exact (h.mul_left K).congr_fun hterm |>.congr_fun fun _ ↦ rfl

/-- **Bailey's lemma at `a = 1`, `ρ₁ → ∞`, `ρ₂ = q`**: for `0 < ‖q‖ < 1`, `α₀ = 0`,
`Σ‖α_r‖ < ∞` and `β_n = Σ_{r≤n} α_r/((q)_{n−r}(q)_{n+r})`,
`Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1}β_n = Σ_{r≥1} (−1)^r q^{r(r+1)/2}α_r/(1 − q^r)` (indices
shifted by one). -/
theorem hasSum_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (α : ℕ → ℂ) (hα0 : α 0 = 0)
    (hα : Summable fun r ↦ ‖α r‖) :
    HasSum (fun n ↦ (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n * beta1 q α (n + 1))
      (∑' r, (-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * α (r + 1) / (1 - q ^ (r + 1))) := by
  have hf := summable_f1 hq hα
  have hfib := hf.of_norm.hasSum.prod_fiberwise (hasSum_f1_inner hq0 hq α)
  have h := hasSum_antidiag hf
  rw [← hfib.tsum_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [beta1_succ q hα0, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  simp only [f1]
  rw [show r + (n - r) = n by omega, show 2 * r + 2 + (n - r) = n + r + 2 by omega]
  ring

end QSeries.Analytic.BaileyRhoInf
