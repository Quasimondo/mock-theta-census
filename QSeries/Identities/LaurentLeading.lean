module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

/-!
# Leading terms of formal Laurent series

For `f ∈ K⸨X⸩` (`K` a field), `n ∈ ℤ` and `α ∈ K`, `IsLead f n α` says
`f = αXⁿ + O(X^{n+1})`, i.e. `v(f − αXⁿ) ≤ exp(−(n + 1))` for the `X`-adic valuation. Then `f` has
order at least `n` and `[Xⁿ]f = α` (`IsLead.v_le`, `IsLead.coeff`); `α = 0` is allowed, so
`IsLead f n 0` is just "order at least `n + 1`".

The predicate is multiplicative (`IsLead.mul`, `IsLead.prod`, `IsLead.pow`), additive in a fixed
degree (`IsLead.add`), stable under adding terms of higher order (`IsLead.add_small`), and under
inversion for `α ≠ 0` (`IsLead.inv`). As applications, for a base `q` with `q = X^{−e} + …`,
`e ≥ 1` (for example `q = 1/Q` with `Q = X²`):

* `isLead_qChoose`: `[n; k]_q = X^{−ek(n−k)} + …` for `k ≤ n` (the top coefficient of the Gaussian
  polynomial is `1`);
* `isLead_qPochhammer`: `(q; q)_c = (−1)^c X^{−e c(c+1)/2} + …`.
-/

@[expose] public section

open WithZero Finset QTheory
open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K]

/-- `f = αXⁿ + O(X^{n+1})` in `K⸨X⸩`. -/
def IsLead (f : K⸨X⸩) (n : ℤ) (α : K) : Prop :=
  Valued.v (f - HahnSeries.single n α) ≤ exp (-(n + 1))

lemma v_le_iff_coeff {f : K⸨X⸩} {n : ℤ} : Valued.v f ≤ exp (-n) ↔ ∀ m < n, f.coeff m = 0 :=
  LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K

lemma v_single_le (n : ℤ) (α : K) :
    Valued.v (HahnSeries.single n α : K⸨X⸩) ≤ exp (-n) :=
  v_le_iff_coeff.2 fun m hm ↦ by rw [HahnSeries.coeff_single_of_ne hm.ne]

/-- A Laurent series of order at least `n` with `[Xⁿ]f ≠ 0` has valuation `exp(−n)`. -/
lemma v_eq_of_le_of_coeff {f : K⸨X⸩} {n : ℤ} (hf : Valued.v f ≤ exp (-n))
    (hc : f.coeff n ≠ 0) : Valued.v f = exp (-n) := by
  have hf0 : f ≠ 0 := by rintro rfl; exact hc rfl
  have h0 : Valued.v f ≠ 0 := by simpa using hf0
  rw [← exp_log h0] at hf ⊢
  rw [exp_le_exp] at hf
  congr 1
  by_contra hne
  have : Valued.v f ≤ exp (-(n + 1)) := by
    rw [← exp_log h0, exp_le_exp]; omega
  exact hc (v_le_iff_coeff.1 this n (by omega))

lemma v_single {n : ℤ} {α : K} (hα : α ≠ 0) :
    Valued.v (HahnSeries.single n α : K⸨X⸩) = exp (-n) :=
  v_eq_of_le_of_coeff (v_single_le n α) (by rwa [HahnSeries.coeff_single_same])

namespace IsLead

variable {f g : K⸨X⸩} {n m : ℤ} {α β : K}

lemma v_le (h : IsLead f n α) : Valued.v f ≤ exp (-n) := by
  have := Valuation.map_add_le Valued.v (h.trans (exp_le_exp.2 (by omega))) (v_single_le n α)
  rwa [sub_add_cancel] at this

lemma coeff (h : IsLead f n α) : f.coeff n = α := by
  have := v_le_iff_coeff.1 (show Valued.v (f - HahnSeries.single n α) ≤ exp (-(n + 1)) from h) n
    (by omega)
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma v_eq (h : IsLead f n α) (hα : α ≠ 0) : Valued.v f = exp (-n) :=
  v_eq_of_le_of_coeff h.v_le (by rwa [h.coeff])

lemma congr (h : IsLead f n α) (hf : f = g) (hn : n = m) (hα : α = β) : IsLead g m β := by
  subst hf hn hα; exact h

lemma mul (hf : IsLead f n α) (hg : IsLead g m β) : IsLead (f * g) (n + m) (α * β) := by
  have e : f * g - HahnSeries.single (n + m) (α * β) =
      (f - HahnSeries.single n α) * g + HahnSeries.single n α * (g - HahnSeries.single m β) := by
    rw [← HahnSeries.single_mul_single]; ring
  unfold IsLead
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc _ ≤ exp (-(n + 1)) * exp (-m) := mul_le_mul' hf hg.v_le
      _ = _ := by rw [← exp_add]; congr 1; ring
  · rw [map_mul]
    calc _ ≤ exp (-n) * exp (-(m + 1)) := mul_le_mul' (v_single_le n α) hg
      _ = _ := by rw [← exp_add]; congr 1; ring

lemma add_small (hf : IsLead f n α) (hg : Valued.v g ≤ exp (-(n + 1))) :
    IsLead (f + g) n α := by
  unfold IsLead
  rw [show f + g - HahnSeries.single n α = (f - HahnSeries.single n α) + g by ring]
  exact Valuation.map_add_le _ hf hg

lemma add (hf : IsLead f n α) (hg : IsLead g n β) : IsLead (f + g) n (α + β) := by
  unfold IsLead
  rw [show f + g - HahnSeries.single n (α + β) =
    (f - HahnSeries.single n α) + (g - HahnSeries.single n β) by
      rw [HahnSeries.single_add]; ring]
  exact Valuation.map_add_le _ hf hg

lemma neg (hf : IsLead f n α) : IsLead (-f) n (-α) := by
  unfold IsLead
  rw [show -f - HahnSeries.single n (-α) = -(f - HahnSeries.single n α) by
    rw [HahnSeries.single_neg]; ring, Valuation.map_neg]
  exact hf

lemma sub (hf : IsLead f n α) (hg : IsLead g n β) : IsLead (f - g) n (α - β) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma inv (hf : IsLead f n α) (hα : α ≠ 0) : IsLead f⁻¹ (-n) α⁻¹ := by
  have hv := hf.v_eq hα
  have hf0 : f ≠ 0 := by intro h; rw [h, map_zero] at hv; exact exp_ne_zero hv.symm
  have hs0 : (HahnSeries.single n α : K⸨X⸩) ≠ 0 := by simpa using hα
  have hsi : (HahnSeries.single n α : K⸨X⸩)⁻¹ = HahnSeries.single (-n) α⁻¹ :=
    inv_eq_of_mul_eq_one_right (by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hα]; rfl)
  unfold IsLead
  rw [← hsi, show f⁻¹ - (HahnSeries.single n α)⁻¹ =
    f⁻¹ * (HahnSeries.single n α - f) * (HahnSeries.single n α)⁻¹ by field_simp]
  rw [map_mul, map_mul, map_inv₀, map_inv₀, hv, v_single hα, ← Valuation.map_neg,
    neg_sub]
  calc (exp (-n))⁻¹ * Valued.v (f - HahnSeries.single n α) * (exp (-n))⁻¹
      ≤ (exp (-n))⁻¹ * exp (-(n + 1)) * (exp (-n))⁻¹ := by gcongr; exact hf
    _ = _ := by rw [← exp_neg, ← exp_add, ← exp_add]; congr 1; ring

lemma of_v_le (h : Valued.v f ≤ exp (-(n + 1))) : IsLead f n 0 := by
  unfold IsLead; simpa using h

lemma zero (n : ℤ) : IsLead (0 : K⸨X⸩) n 0 := of_v_le (by simp)

lemma single (n : ℤ) (α : K) : IsLead (HahnSeries.single n α : K⸨X⸩) n α := by
  unfold IsLead; simp

lemma one : IsLead (1 : K⸨X⸩) 0 1 := by
  simpa using single (K := K) 0 1

lemma pow (hf : IsLead f n α) : ∀ k : ℕ, IsLead (f ^ k) (k * n) (α ^ k)
  | 0 => by simpa using one
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (pow hf k).mul hf |>.congr rfl (by push_cast; ring) rfl

lemma prod {ι : Type*} (s : Finset ι) {f : ι → K⸨X⸩} {n : ι → ℤ} {α : ι → K}
    (h : ∀ i ∈ s, IsLead (f i) (n i) (α i)) :
    IsLead (∏ i ∈ s, f i) (∑ i ∈ s, n i) (∏ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Raising the degree: `IsLead f n α` with `α = 0` gives order at least `n + 1`. -/
lemma v_le_of_zero (h : IsLead f n 0) : Valued.v f ≤ exp (-(n + 1)) := by
  unfold IsLead at h; simpa using h

/-- A lower degree with coefficient `0`. -/
lemma mono_zero (h : IsLead f n α) {m : ℤ} (hm : m < n) : IsLead f m 0 :=
  of_v_le (h.v_le.trans (exp_le_exp.2 (by omega)))

end IsLead

/-! ## Gaussian polynomials and `(q; q)_c` at a base of negative order -/

variable {q : K⸨X⸩} {e : ℤ}

/-- `[n; k]_q = X^{−ek(n−k)} + …` for `q = X^{−e} + …`, `e ≥ 1`, `k ≤ n` (and `0` for `k > n`). -/
theorem isLead_qChoose (hq : IsLead q (-e) 1) (he : 1 ≤ e) : ∀ n k : ℕ,
    IsLead (qChoose q n k) (-e * (k * (n - k) : ℕ)) (if k ≤ n then 1 else 0)
  | _, 0 => by simpa using IsLead.one
  | 0, k + 1 => by simpa using IsLead.zero (K := K) _
  | n + 1, k + 1 => by
    rw [qChoose_succ_succ]
    rcases lt_trichotomy k n with h | rfl | h
    · -- the second term leads
      have h1 := isLead_qChoose hq he n k
      have h2 := (hq.pow (k + 1)).mul (isLead_qChoose hq he n (k + 1))
      have hv : Valued.v (qChoose q n k) ≤
          exp (-(((k + 1 : ℕ) : ℤ) * -e + -e * (((k + 1) * (n - (k + 1)) : ℕ) : ℤ) + 1)) := by
        refine h1.v_le.trans (exp_le_exp.2 ?_)
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
        simp only [show k + t + 1 - (k + 1) = t by omega,
          show k + t + 1 - k = t + 1 by omega]
        push_cast; nlinarith
      refine (h2.add_small hv).congr (add_comm _ _) ?_ ?_
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
        simp only [show k + t + 1 + 1 - (k + 1) = t + 1 by omega,
          show k + t + 1 - (k + 1) = t by omega]
        push_cast; ring
      · simp [show k + 1 ≤ n by omega]; omega
    · rw [qChoose_self, qChoose_eq_zero_of_lt (by omega), mul_zero, add_zero]
      simpa using IsLead.one
    · rw [qChoose_eq_zero_of_lt (by omega), qChoose_eq_zero_of_lt (by omega),
        mul_zero, add_zero]
      simpa [show ¬ k + 1 ≤ n + 1 by omega] using IsLead.zero (K := K) _

/-- `(q; q)_c = (−1)^c X^{−e·c(c+1)/2} + …` for `q = X^{−e} + …`, `e ≥ 1`. -/
theorem isLead_qPochhammer (hq : IsLead q (-e) 1) (he : 1 ≤ e) (c : ℕ) :
    IsLead ((q; q)_c) (-e * ((c + 1).choose 2 : ℕ)) ((-1) ^ c) := by
  induction c with
  | zero => simpa [qPochhammer] using IsLead.one
  | succ c ih =>
    rw [qPochhammer, prod_range_succ, ← qPochhammer, pow_succ]
    have h1 : IsLead (1 - q * q ^ c) (-e * (c + 1)) (-1) := by
      have hp := (hq.pow (c + 1)).neg
      have hv : Valued.v (1 : K⸨X⸩) ≤ exp (-(((c + 1 : ℕ) : ℤ) * -e + 1)) := by
        rw [map_one, ← exp_zero, exp_le_exp]; push_cast; nlinarith
      exact (hp.add_small hv).congr (by rw [pow_succ']; ring) (by push_cast; ring) (by simp)
    refine (ih.mul h1).congr rfl ?_ rfl
    have hc : ((c + 1 + 1).choose 2 : ℤ) = ((c + 1).choose 2 : ℕ) + (c + 1) := by
      rw [Nat.choose_succ_succ' (c + 1) 1, Nat.choose_one_right]; push_cast; ring
    rw [hc]; ring

end QSeries.Identities
