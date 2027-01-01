module

public import MockTheta.V111P93
public import MockTheta.N25JPairs
public import MockTheta.Theorem113
import Mathlib.Tactic

/-!
# v111 Observation M19: the false theta formulas for `φ^♭` and `ψ^♭`

In `K⸨X⸩` (`K` any field) at `q = X` (`pp`), with `φ^♭`, `ψ^♭` as in `MockTheta/V111P93.lean`
(`V111.ve_tφb`, `V111.ve_tψb`):

  `φ^♭(q) = Σ_{n≥0} (−1)^{n+1}(q^{5n²+2n} + q^{5n²+8n+3})`         (`n74_i_phib`),
  `ψ^♭(q) = Σ_{n≥1} (−1)ⁿ(q^{5n²−6n+2} + q^{5n²−4n+1})`            (`n74_i_psib`).

Proof. Let `(α^{(t)}, β^{(t)})` (`t = ±1`) be the pairs relative to `a = q` of
`MockTheta/N25JPairs.lean`, `(1 − q)α^{(t)}_r = (−1)^j q^{−j²−tj}` with `j = ι(r)`. One step of
the Bailey chain gives the pairs `(q^{r²+r}α^{(t)}_r, β′_n)` with
`β′_n = (−q; q)_n/(q; q)_{2n+1}` (`t = 1`) and `qⁿ(−q; q)_n/(q; q)_{2n+1}` (`t = −1`)
(`N25.n25_j_chain_one`, `N25.n25_j_chain_neg`). Bailey's lemma relative to `q` with `ρ₁ = q`,
`ρ₂ → ∞` (`n74_i_transfer`, from `V105.transfer` and `V105.gamma2'`) reads
`Σ_n (−1)ⁿq^{n(n+1)/2}(q; q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r`, and
`(q; q)_n(−q; q)_n(q; q²)_{n+1} = (q; q)_{2n+1}`. On the right the terms `r = 2n` and
`r = 2n + 1` are `(−1)ⁿq^{5n²+(3−t)n}` and `(−1)ⁿq^{5n²+7n+2+t(n+1)}`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

lemma n74_i_ch2 (m : ℕ) : 2 * (m + 1).choose 2 = m ^ 2 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]
    nlinarith

lemma n74_i_one_sub_ne : (1 : K⸨X⸩) - pp ≠ 0 := by
  intro h
  have := V105.v_one_sub_pp (K := K)
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma n74_i_poch_succ (m : ℕ) :
    (1 - (pp : K⸨X⸩)) / (pp; pp)_(m + 1) = 1 / (pp * pp; pp)_m := by
  rw [qPochhammer_succ]
  have := n74_i_one_sub_ne (K := K)
  have h2 : ((pp : K⸨X⸩) * pp; pp)_m ≠ 0 := Lovejoy.gen_pp.poch_qq m
  field_simp

/-- **Bailey's lemma relative to `a = q` with `ρ₁ = q`, `ρ₂ → ∞`** (in `K⸨X⸩`, `q = X`): if
`β_n = Σ_{r≤n} α_r/((q; q)_{n−r}(q²; q)_{n+r})` and `v(α_r) ≤ 1`, then
`Σ_n (−1)ⁿq^{n(n+1)/2}(q; q)_nβ_n = (1 − q)Σ_r (−1)^r q^{r(r+1)/2}α_r` (same sum `S`). -/
theorem n74_i_transfer {α β : ℕ → K⸨X⸩}
    (hβ : ∀ n, β n = ∑ r ∈ range (n + 1), α r / ((pp; pp)_(n - r) * (pp * pp; pp)_(n + r)))
    (hα : ∀ r, Valued.v (α r) ≤ 1) :
    ∃ S, HasSum (fun n ↦ (-1) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n * β n) S ∧
      HasSum (fun r ↦ (1 - pp) * (-1) ^ r * (pp : K⸨X⸩) ^ ((r + 1).choose 2) * α r) S := by
  have hz : ∀ n : ℕ, (pp : K⸨X⸩) ^ ((n.choose 2 : ℤ) + n - ((0 : ℕ) : ℤ) * n) =
      pp ^ ((n + 1).choose 2) := fun n ↦ by
    rw [← zpow_natCast]
    congr 1
    rw [Nat.choose_succ_succ' n, Nat.choose_one_right]
    push_cast
    ring
  obtain ⟨S, h1, h2⟩ := V105.transfer (α := α) (δ := V105.δ2 0)
    (u := fun s ↦ 1 / ((pp : K⸨X⸩); pp)_s) (w := fun m ↦ (1 - pp) / ((pp : K⸨X⸩); pp)_(m + 1))
    (γ := fun r ↦ (1 - pp) * ((-1) ^ r *
      (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r - ((0 : ℕ) : ℤ) * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) + 1 - ((0 : ℕ) : ℤ)); pp)_(2 * 0)))
    V105.v_inv_poch V105.v_w2 0 0 (fun n ↦ (n.choose 2 : ℤ) + n) (fun r ↦ by simpa using hα r)
    (fun n ↦ by
      have := V105.v_δ (K := K) n ((n.choose 2 : ℤ) + n - ((0 : ℕ) : ℤ) * n) (n + 0)
      simpa [V105.δ2] using this)
    (fun n ↦ by have : (0 : ℤ) ≤ n.choose 2 := by positivity
                omega)
    (fun r _ ↦ V105.gamma2' 0 r)
  refine ⟨S, h1.congr_fun fun n ↦ ?_, h2.congr_fun fun r ↦ ?_⟩
  · simp only [V105.δ2, hz, add_zero, hβ n]
    congr 1
    refine sum_congr rfl fun r hr ↦ ?_
    rw [n74_i_poch_succ]
    field_simp
  · simp only [hz, mul_zero, qPochhammer_zero, mul_one]
    ring

/-! ### The chained pairs -/

/-- The chained `α`: `q^{r²+r}α^{(t)}_r`. -/
noncomputable def n74_i_α (t : ℤ) (r : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ r * pp ^ (r ^ 2) * N25.n25_jα (pp : K⸨X⸩) t r

lemma n74_i_chain (t : ℤ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (pp : K⸨X⸩) ^ (j ^ 2 + j) * N25.n25_jβ pp t j / (pp; pp)_(n - j) =
      ∑ r ∈ range (n + 1), n74_i_α t r / ((pp; pp)_(n - r) * (pp * pp; pp)_(n + r)) := by
  have h := (Lovejoy.isBaileyPair_iff Lovejoy.gen_pp Lovejoy.gen_pp.poch_qq _ _).1
    (Lovejoy.chain Lovejoy.gen_pp Lovejoy.gen_pp.poch_qq _ _
      (N25.n25_j_pair (Lovejoy.gen_pp (K := K)) t)) n
  beta_reduce at h
  unfold n74_i_α
  rw [← h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Lovejoy.bInv_of_ne (Lovejoy.gen_pp.poch_q _), pow_add]
  ring

lemma n74_i_v_α (t : ℤ) (ht : t = 1 ∨ t = -1) (r : ℕ) : Valued.v (n74_i_α (K := K) t r) ≤ 1 := by
  have hι := N25.n25_ja_ι_sq r
  set j := N25.n25_jι r
  have hnn : 0 ≤ 3 * j ^ 2 + (2 - t) * j := by
    rcases ht with rfl | rfl <;> rcases le_or_gt 0 j with h | h <;> nlinarith
  rw [n74_i_α, N25.n25_jα, map_mul, map_mul, map_div₀, map_mul, V105.v_one_sub_pp, div_one,
    V105.v_neg_one_zpow, one_mul, v_pp_pow, v_pp_pow, V61.v_pp_zpow, ← exp_add, ← exp_add,
    ← exp_zero, exp_le_exp]
  push_cast
  linarith

/-- The terms `(1 − q)(−1)^r q^{r(r+1)/2}α_r` of the right side. -/
lemma n74_i_term (t : ℤ) (r : ℕ) :
    (1 - pp) * (-1) ^ r * (pp : K⸨X⸩) ^ ((r + 1).choose 2) * n74_i_α t r =
      (-1) ^ r * (-1) ^ N25.n25_jι r * (pp : K⸨X⸩) ^ ((((r + 1).choose 2 + r + r ^ 2 : ℕ) : ℤ) +
        (-N25.n25_jι r ^ 2 - t * N25.n25_jι r)) := by
  have := n74_i_one_sub_ne (K := K)
  rw [zpow_add₀ pp_ne_zero, zpow_natCast, pow_add, pow_add, n74_i_α, N25.n25_jα]
  field_simp

lemma n74_i_term_even (t : ℤ) (n : ℕ) :
    (1 - pp) * (-1) ^ (2 * n) * (pp : K⸨X⸩) ^ ((2 * n + 1).choose 2) * n74_i_α t (2 * n) =
      (-1) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + (3 - t) * n) := by
  rw [n74_i_term, N25.n25_ja_ι_even, pow_mul, neg_one_sq, one_pow, one_mul, zpow_natCast]
  congr 1
  have := n74_i_ch2 (2 * n)
  have h2 : (2 * n + 1).choose 2 = 2 * n ^ 2 + n := by nlinarith
  rw [h2]
  push_cast
  ring_nf

lemma n74_i_term_odd (t : ℤ) (n : ℕ) :
    (1 - pp) * (-1) ^ (2 * n + 1) * (pp : K⸨X⸩) ^ ((2 * n + 1 + 1).choose 2) *
        n74_i_α t (2 * n + 1) =
      (-1) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + 7 * n + 2 + t * (n + 1)) := by
  rw [n74_i_term, N25.n25_ja_ι_odd, Lovejoy.neg_one_zpow_reflect, zpow_natCast, pow_succ,
    pow_mul, neg_one_sq, one_pow, one_mul]
  have := n74_i_ch2 (2 * n + 1)
  have h2 : (2 * n + 1 + 1).choose 2 = 2 * n ^ 2 + 3 * n + 1 := by nlinarith
  rw [h2]
  have e : ((((2 * n ^ 2 + 3 * n + 1) + (2 * n + 1) + (2 * n + 1) ^ 2 : ℕ) : ℤ) +
      (-(-(n : ℤ) - 1) ^ 2 - t * (-(n : ℤ) - 1))) = 5 * (n : ℤ) ^ 2 + 7 * n + 2 + t * (n + 1) := by
    push_cast
    ring
  rw [e]
  ring

/-- Summability of `Σ (−1)ⁿq^{e(n)}` for exponents `e(n) ≥ n`. -/
lemma n74_i_summable_sign {e : ℕ → ℤ} (he : ∀ n : ℕ, (n : ℤ) ≤ e n) :
    Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ e n) :=
  LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
    rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, V61.v_pp_zpow, add_zero,
      exp_le_exp]
    linarith [he n]

/-- The core: for `t = ±1`, `Σ_n (−1)ⁿq^{n(n+1)/2}(q; q)_nβ′_n` and
`Σ_n (−1)ⁿ(q^{5n²+(3−t)n} + q^{5n²+7n+2+t(n+1)})` have the same sum. -/
theorem n74_i_core (t : ℤ) (ht : t = 1 ∨ t = -1) {β : ℕ → K⸨X⸩}
    (hβ : ∀ n, β n = ∑ j ∈ range (n + 1),
      (pp : K⸨X⸩) ^ (j ^ 2 + j) * N25.n25_jβ pp t j / (pp; pp)_(n - j)) :
    ∃ S, HasSum (fun n ↦ (-1) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n * β n) S ∧
      HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + (3 - t) * n) +
        (-1) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + 7 * n + 2 + t * (n + 1))) S := by
  obtain ⟨S, h1, h2⟩ := n74_i_transfer (α := n74_i_α t) (β := β)
    (fun n ↦ by rw [hβ n, n74_i_chain]) (n74_i_v_α t ht)
  refine ⟨S, h1, ?_⟩
  have g1 := n74_i_summable_sign (K := K) (e := fun n : ℕ ↦ 5 * (n : ℤ) ^ 2 + (3 - t) * n)
    (fun n ↦ by rcases ht with rfl | rfl <;> nlinarith)
  have g2 := n74_i_summable_sign (K := K)
    (e := fun n : ℕ ↦ 5 * (n : ℤ) ^ 2 + 7 * n + 2 + t * (n + 1))
    (fun n ↦ by rcases ht with rfl | rfl <;> nlinarith)
  have hf := HasSum.even_add_odd
    (f := fun r ↦ (1 - pp) * (-1) ^ r * (pp : K⸨X⸩) ^ ((r + 1).choose 2) * n74_i_α t r)
    (g1.hasSum.congr_fun fun n ↦ (n74_i_term_even t n))
    (g2.hasSum.congr_fun fun n ↦ (n74_i_term_odd t n))
  rw [h2.unique hf]
  exact g1.hasSum.add g2.hasSum

/-! ### `φ^♭` and `ψ^♭` -/

lemma n74_i_poch_odd (n : ℕ) :
    ((pp : K⸨X⸩); pp)_n * (-pp; pp)_n * (pp; pp ^ 2)_(n + 1) = (pp; pp)_(2 * n + 1) := by
  induction n with
  | zero => simp [qPochhammer_succ', qPochhammer_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring,
      qPochhammer_succ' (a := (pp : K⸨X⸩)) (q := pp) (n := 2 * n + 1 + 1),
      qPochhammer_succ' (a := (pp : K⸨X⸩)) (q := pp) (n := 2 * n + 1), ← ih,
      qPochhammer_succ' (a := (pp : K⸨X⸩)) (q := pp) (n := n),
      qPochhammer_succ' (a := -(pp : K⸨X⸩)) (q := pp) (n := n),
      qPochhammer_succ' (a := (pp : K⸨X⸩)) (q := pp ^ 2) (n := n + 1)]
    ring

lemma n74_i_ne_odd (n : ℕ) : ((pp : K⸨X⸩); pp ^ 2)_(n + 1) ≠ 0 := by
  intro h
  have := V111.ve_v_den (K := K) (a := pp) (q := pp ^ 2) v_pp.le
    (by rw [v_pp_pow, exp_le_exp]; norm_num) (n + 1)
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma n74_i_ne_neg (n : ℕ) : (-(pp : K⸨X⸩); pp)_n ≠ 0 := by
  intro h
  have := V111.ve_v_den (K := K) (a := -pp) (q := pp) (by rw [Valuation.map_neg, v_pp])
    (by rw [v_pp]) n
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma n74_i_tri (n : ℕ) : n * (n + 1) / 2 = (n + 1).choose 2 := by
  have := n74_i_ch2 n
  rw [show n * (n + 1) = 2 * (n + 1).choose 2 by nlinarith, Nat.mul_div_cancel_left _ two_pos]

/-- `φ^♭(q) = Σ_{n≥0} (−1)^{n+1}(q^{5n²+2n} + q^{5n²+8n+3})` (the series converging), at
`q = X` in `K⸨X⸩`. -/
theorem n74_i_phib :
    Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3))) ∧
    V111.ve_tφb (pp : K⸨X⸩) = ∑' n : ℕ, (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3)) := by
  obtain ⟨S, h1, h2⟩ := n74_i_core (K := K) 1 (Or.inl rfl)
    (β := fun n ↦ (-pp; pp)_n / (pp; pp)_(2 * n + 1)) (fun n ↦ by
      rw [N25.n25_j_chain_one Lovejoy.gen_pp n])
  have e2 : (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + (3 - 1) * n) +
      (-1) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + 7 * n + 2 + 1 * (n + 1))) = fun n : ℕ ↦
      -((-1 : K⸨X⸩) ^ (n + 1) *
        ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3))) := by
    funext n
    rw [show 5 * (n : ℤ) ^ 2 + (3 - 1) * n = ((5 * n ^ 2 + 2 * n : ℕ) : ℤ) by push_cast; ring,
      show 5 * (n : ℤ) ^ 2 + 7 * n + 2 + 1 * (n + 1) = ((5 * n ^ 2 + 8 * n + 3 : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast, zpow_natCast]
    ring
  rw [e2] at h2
  have e1 : (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
      ((-pp; pp)_n / (pp; pp)_(2 * n + 1))) = fun n : ℕ ↦
      -((-1) ^ (n + 1) * (pp : K⸨X⸩) ^ (n * (n + 1) / 2) / ((pp : K⸨X⸩); pp ^ 2)_(n + 1)) := by
    funext n
    have h3 := n74_i_poch_odd (K := K) n
    have h4 := n74_i_ne_odd (K := K) n
    have h5 := (Lovejoy.gen_pp (K := K)).poch_q (2 * n + 1)
    have h7 := (Lovejoy.gen_pp (K := K)).poch_q n
    have h8 := n74_i_ne_neg (K := K) n
    rw [n74_i_tri, ← h3]
    field_simp
    ring
  rw [e1] at h1
  refine ⟨h2.summable.neg.congr fun n ↦ by simp, ?_⟩
  rw [V111.ve_tφb, ← neg_neg (∑' n : ℕ, _ / _), ← tsum_neg, h1.tsum_eq, ← h2.tsum_eq, tsum_neg,
    neg_neg]

/-- `ψ^♭(q) = Σ_{n≥1} (−1)ⁿ(q^{5n²−6n+2} + q^{5n²−4n+1})`, written with `n ↦ n + 1` as
`Σ_{n≥0} (−1)^{n+1}(q^{5n²+4n+1} + q^{5n²+6n+2})` (the series converging), at `q = X`. -/
theorem n74_i_psib :
    Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2))) ∧
    V111.ve_tψb (pp : K⸨X⸩) = ∑' n : ℕ, (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2)) := by
  obtain ⟨S, h1, h2⟩ := n74_i_core (K := K) (-1) (Or.inr rfl)
    (β := fun n ↦ pp ^ n * (-pp; pp)_n / (pp; pp)_(2 * n + 1)) (fun n ↦ by
      rw [N25.n25_j_chain_neg Lovejoy.gen_pp n])
  have e2 : (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + (3 - -1) * n) +
      (-1) ^ n * (pp : K⸨X⸩) ^ (5 * (n : ℤ) ^ 2 + 7 * n + 2 + -1 * (n + 1))) = fun n : ℕ ↦
      (-1 : K⸨X⸩) ^ n * ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n) + pp ^ (5 * n ^ 2 + 6 * n + 1)) := by
    funext n
    rw [show 5 * (n : ℤ) ^ 2 + (3 - -1) * n = ((5 * n ^ 2 + 4 * n : ℕ) : ℤ) by push_cast; ring,
      show 5 * (n : ℤ) ^ 2 + 7 * n + 2 + -1 * (n + 1) = ((5 * n ^ 2 + 6 * n + 1 : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast, zpow_natCast]
    ring
  rw [e2] at h2
  have h2' := h2.mul_left (-(pp : K⸨X⸩))
  have e3 : (fun n : ℕ ↦ -(pp : K⸨X⸩) * ((-1 : K⸨X⸩) ^ n *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n) + pp ^ (5 * n ^ 2 + 6 * n + 1)))) = fun n : ℕ ↦
      (-1 : K⸨X⸩) ^ (n + 1) *
        ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2)) := by
    funext n
    ring
  rw [e3] at h2'
  have e1 : (fun n : ℕ ↦ -(pp : K⸨X⸩) * ((-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) *
      (pp; pp)_n * (pp ^ n * (-pp; pp)_n / (pp; pp)_(2 * n + 1)))) = fun n : ℕ ↦
      (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1) * (n + 2) / 2) / ((pp : K⸨X⸩); pp ^ 2)_(n + 1) := by
    funext n
    have h3 := n74_i_poch_odd (K := K) n
    have h4 := n74_i_ne_odd (K := K) n
    have h5 := (Lovejoy.gen_pp (K := K)).poch_q (2 * n + 1)
    have h7 := (Lovejoy.gen_pp (K := K)).poch_q n
    have h8 := n74_i_ne_neg (K := K) n
    have h6 : (n + 1) * (n + 2) / 2 = (n + 1).choose 2 + n + 1 := by
      have := n74_i_ch2 n
      have h7 : (n + 1) * (n + 2) = 2 * ((n + 1).choose 2 + n + 1) := by nlinarith
      omega
    rw [h6, ← h3]
    field_simp
    ring
  have h1' := h1.mul_left (-(pp : K⸨X⸩))
  rw [e1] at h1'
  exact ⟨h2'.summable, by rw [V111.ve_tψb, h1'.tsum_eq, h2'.tsum_eq]⟩

/-- Observation M19 (v111), the formulas for `φ^♭` and `ψ^♭`:
`φ^♭(q) = Σ_{n≥0} (−1)^{n+1}(q^{5n²+2n} + q^{5n²+8n+3})` and
`ψ^♭(q) = Σ_{n≥1} (−1)ⁿ(q^{5n²−6n+2} + q^{5n²−4n+1})` (the latter with `n ↦ n + 1`).

Scope: formal, in `K⸨X⸩` over any field `K` at `q = X` (the text: `|q| < 1`; the values at
`p = Q̃^{1/2}` used in Lemma P93 follow by substitution, not formalised here). Proved (the text only
verified to `q³⁰⁰`), by the Bailey chain from the pairs of `MockTheta/N25JPairs.lean` and
Bailey's lemma relative to `q` with `ρ₁ = q`, `ρ₂ → ∞`. Not formalised here: `X₁`, `χ₁`.
[formalises: v111 Observation M19 (φ^♭ and ψ^♭)] -/
theorem n74_i_obsM19_part :
    (Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3))) ∧
    V111.ve_tφb (pp : K⸨X⸩) = ∑' n : ℕ, (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 2 * n) + pp ^ (5 * n ^ 2 + 8 * n + 3))) ∧
    (Summable (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2))) ∧
    V111.ve_tψb (pp : K⸨X⸩) = ∑' n : ℕ, (-1 : K⸨X⸩) ^ (n + 1) *
      ((pp : K⸨X⸩) ^ (5 * n ^ 2 + 4 * n + 1) + pp ^ (5 * n ^ 2 + 6 * n + 2))) :=
  ⟨n74_i_phib, n74_i_psib⟩

end MockTheta.N74
