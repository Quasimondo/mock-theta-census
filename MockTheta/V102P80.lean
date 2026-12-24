module

public import MockTheta.V92T94b
import Mathlib.Tactic

/-!
# Lemma P80 of v102 for every `k ∈ ℤ`

With `s_k(a, B) = Q^{aB}/(Q)_{a+B−k−1}` (`1/(Q)ₙ = 0` for `n < 0`):
`u_k = ½·Q^{−k}·(Q)∞·[Σ_{a,B≥1} s_k(a, B) − Σ_{a,B≤0} s_k(a, B)]`, where `u_k = Ĝ(−Qᵏ)` is given
by Theorem 94 (b) of v92 (`theorem94_b`). The proof is v102's: the substitution `B = b + k`
turns the summand of Theorem 94 (b) into `Q^{−k}s_k(a, B)`, and the mirror `a ↔ B` (`s_k` is
symmetric) combines the regions of Theorem 94 (b) into the two quadrants. The sums are over
`ℤ²`, unordered and `X`-adic.
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85

variable {K : Type*} [Field K]

/-- `s_k(a, B) = Q^{aB}/(Q)_{a+B−k−1}`. -/
noncomputable def ve_sk (k : ℤ) (p : ℤ × ℤ) : K⸨X⸩ := ve_Q ^ (p.1 * p.2) * ve_ip (p.1 + p.2 - k - 1)

lemma ve_sk_swap (k : ℤ) (p : ℤ × ℤ) : ve_sk (K := K) k p.swap = ve_sk k p := by
  simp only [ve_sk, Prod.fst_swap, Prod.snd_swap, mul_comm p.2, add_comm p.2]

lemma ve_sk_zero {k : ℤ} {p : ℤ × ℤ} (h : p.1 + p.2 < k + 1) : ve_sk (K := K) k p = 0 := by
  have h' : ¬(0 ≤ p.1 + p.2 - k - 1) := by omega
  simp only [ve_sk, ve_ip, h', ↓reduceIte, mul_zero]

lemma ve_Zk_sk (k a b : ℤ) : ve_Zk (K := K) k a b = ve_Q ^ (-k) * ve_sk k (a, b + k) := by
  have hQ : (ve_Q : K⸨X⸩) ≠ 0 := pow_ne_zero _ pp_ne_zero
  simp only [ve_Zk, ve_sk]
  rw [← mul_assoc, ← zpow_add₀ hQ]
  congr 2 <;> ring

lemma ve_v_sk (k : ℤ) (p : ℤ × ℤ) :
    Valued.v (ve_sk (K := K) k p) ≤ exp (-(4 * (p.1 * p.2))) := by
  rw [ve_sk, map_mul, ve_Q_zpow, ve_v_zpow]
  refine mul_le_of_le_one_right' ?_
  simp only [ve_ip]
  split_ifs
  · rw [map_inv₀, v_qPoch, inv_one]
  · simp

/-- `s_k` restricted to a region that lies, where `s_k ≠ 0`, in the quadrant `a, B ≥ 1` or in a
box, is summable. -/
lemma ve_summable_ind (k c : ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ p : ℤ × ℤ, P p → k + 1 ≤ p.1 + p.2 →
      (1 ≤ p.1 ∧ 1 ≤ p.2) ∨ (-c ≤ p.1 ∧ p.1 ≤ c ∧ -c ≤ p.2 ∧ p.2 ≤ c)) :
    Summable fun p ↦ if P p then ve_sk (K := K) k p else 0 := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set c' := |c| + |D| + 1
  have hfin : (Set.Icc (-c') c' ×ˢ Set.Icc (-c') c').Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hp
  split_ifs with h
  · by_cases hS : k + 1 ≤ p.1 + p.2
    · refine (ve_v_sk k p).trans (exp_le_exp.mpr ?_)
      have := le_abs_self c; have := neg_abs_le c; have := le_abs_self D
      have := abs_nonneg D
      rcases hP p h hS with ⟨h1, h2⟩ | h3
      · rcases hp with (hp | hp) | (hp | hp)
        · omega
        · nlinarith
        · omega
        · nlinarith
      · omega
    · rw [ve_sk_zero (by omega)]; simp
  · simp

/-- `Σ_{a:ℕ} Σ_b F(a+1, b) = Σ_{(a,b)} F(a, b)` when `F = 0` for `a ≤ 0`. -/
lemma ve_tsum_nat_prod {F : ℤ × ℤ → K⸨X⸩} (hF : Summable F) (h0 : ∀ p : ℤ × ℤ, p.1 ≤ 0 → F p = 0) :
    ∑' a : ℕ, ∑' b : ℤ, F ((a : ℤ) + 1, b) = ∑' p, F p := by
  rw [hF.tsum_prod' fun a ↦ hF.prod_factor a]
  have hinj : Injective fun a : ℕ ↦ (a : ℤ) + 1 := fun a b h ↦ by simpa using h
  refine hinj.tsum_eq (f := fun a : ℤ ↦ ∑' b : ℤ, F (a, b)) ?_
  intro a ha
  by_contra hr
  apply ha
  have : a ≤ 0 := by
    by_contra h
    exact hr ⟨(a - 1).toNat, by simp only; omega⟩
  simp [h0 (a, _) this]

/-- The shift `(a, B) ↦ (a, B − k)`. -/
def ve_shift (k : ℤ) : ℤ × ℤ ≃ ℤ × ℤ :=
  Equiv.prodCongr (Equiv.refl ℤ) (Equiv.subRight k)

lemma ve_shift_apply (k : ℤ) (p : ℤ × ℤ) : ve_shift k p = (p.1, p.2 - k) := rfl

lemma ve_shift_symm_apply (k : ℤ) (p : ℤ × ℤ) : (ve_shift k).symm p = (p.1, p.2 + k) := rfl

/-- A weighted `Zk`-sum in the coordinates `(a, B)`. -/
lemma ve_tsum_Zk (k : ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ∑' p : ℤ × ℤ, (if P p then ve_Zk (K := K) k p.1 p.2 else 0) =
      ve_Q ^ (-k) * ∑' p : ℤ × ℤ, if P (p.1, p.2 - k) then ve_sk k p else 0 := by
  rw [← (ve_shift k).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [ve_shift_apply]
  split_ifs
  · rw [ve_Zk_sk, sub_add_cancel]
  · simp

lemma ve_summable_Zk (k c : ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ p : ℤ × ℤ, P (p.1, p.2 - k) → k + 1 ≤ p.1 + p.2 →
      (1 ≤ p.1 ∧ 1 ≤ p.2) ∨ (-c ≤ p.1 ∧ p.1 ≤ c ∧ -c ≤ p.2 ∧ p.2 ≤ c)) :
    Summable fun p : ℤ × ℤ ↦ if P p then ve_Zk (K := K) k p.1 p.2 else 0 := by
  have hs := ((ve_summable_ind (K := K) k c (fun p ↦ P (p.1, p.2 - k)) hP).mul_left
    (ve_Q ^ (-k))).comp_injective (ve_shift k).symm.injective
  refine hs.congr fun p ↦ ?_
  simp only [comp_apply, ve_shift_symm_apply, add_sub_cancel_right]
  split_ifs
  · rw [ve_Zk_sk]
  · simp

lemma ve_tsum_swap (k : ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ∑' p : ℤ × ℤ, (if P p then ve_sk (K := K) k p else 0) =
      ∑' p : ℤ × ℤ, if P p.swap then ve_sk (K := K) k p else 0 := by
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.prodComm_apply, ve_sk_swap]

/-- The quadrant `a, B ≥ 1` of `s_k` is summable. -/
lemma ve_summable_Qp (k : ℤ) :
    Summable fun p : ℤ × ℤ ↦ if 1 ≤ p.1 ∧ 1 ≤ p.2 then ve_sk (K := K) k p else 0 :=
  ve_summable_ind k 0 _ fun _ h _ ↦ Or.inl h

/-- The quadrant `a, B ≤ 0` of `s_k` is summable (it has finitely many nonzero terms). -/
lemma ve_summable_Qm (k : ℤ) :
    Summable fun p : ℤ × ℤ ↦ if p.1 ≤ 0 ∧ p.2 ≤ 0 then ve_sk (K := K) k p else 0 :=
  ve_summable_ind k (|k| + 1) _ fun _ h hS ↦ Or.inr (by
    have := le_abs_self k; have := neg_abs_le k; omega)

lemma ve_row_eq (k c : ℤ) (a : ℕ) (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ b, P ((a : ℤ) + 1, b) ↔ c ≤ b) :
    (∑' b : ℤ, if c ≤ b then ve_Zk (K := K) k ((a : ℤ) + 1) b else 0) =
      ∑' b : ℤ, (fun p : ℤ × ℤ ↦ if P p then ve_Zk (K := K) k p.1 p.2 else 0) ((a : ℤ) + 1, b) :=
  tsum_congr fun b ↦ by simp only [hP b]

/-- `u_k` for `k ≥ 0` in the coordinates `(a, B)`. -/
lemma ve_P80_nonneg (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) (n : ℕ) :
    ve_Ghat Θr (ε * pp ^ (2 * (n : ℤ))) = ve_E / 2 * ve_Q ^ (-(n : ℤ)) *
      ((∑' p : ℤ × ℤ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then ve_sk (K := K) n p else 0) -
        ∑' p : ℤ × ℤ, if p.1 ≤ 0 ∧ p.2 ≤ 0 then ve_sk (K := K) n p else 0) := by
  rw [theorem94_b_nonneg hK Θr h1 hm1 hΘ hε n]
  generalize hk : (n : ℤ) = k
  have hk0 : 0 ≤ k := by omega
  have hab := le_abs_self k
  have hab' := neg_abs_le k
  set F1 : ℤ × ℤ → K⸨X⸩ := fun p ↦ if 1 ≤ p.1 ∧ p.1 ≤ p.2 then ve_Zk k p.1 p.2 else 0
    with hF1
  set F2 : ℤ × ℤ → K⸨X⸩ :=
    fun p ↦ if 1 ≤ p.1 ∧ p.1 + 1 - 2 * k ≤ p.2 then ve_Zk k p.1 p.2 else 0 with hF2
  have s1 : Summable F1 := ve_summable_Zk k (2 * |k| + 2) _ fun p h hS ↦ by
    simp only at h; omega
  have s2 : Summable F2 := ve_summable_Zk k (2 * |k| + 2) _ fun p h hS ↦ by
    simp only at h; omega
  have e : ∀ a : ℕ, ((∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk (K := K) k ((a : ℤ) + 1) b else 0) +
      ∑' b : ℤ, if (a : ℤ) + 1 + 1 - 2 * k ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) =
      ∑' b : ℤ, (F1 + F2) ((a : ℤ) + 1, b) := by
    intro a
    rw [Pi.add_def, (s1.prod_factor _).tsum_add (s2.prod_factor _)]
    congr 1 <;> refine tsum_congr fun b ↦ ?_ <;> simp only [hF1, hF2] <;>
      split_ifs <;> first | rfl | (exfalso; omega)
  simp only [e]
  rw [ve_tsum_nat_prod (F := F1 + F2) (s1.add s2) fun p hp ↦ by
      have : ¬(1 ≤ p.1) := by omega
      simp [hF1, hF2, this]]
  rw [Pi.add_def, s1.tsum_add s2, hF1, hF2, ve_tsum_Zk, ve_tsum_Zk, ve_tsum_swap k]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have t1 : Summable fun p : ℤ × ℤ ↦
      if 1 ≤ p.2 ∧ p.2 ≤ p.1 - k then ve_sk (K := K) k p else 0 :=
    ve_summable_ind k (2 * |k| + 2) _ fun p h hS ↦ by omega
  have t2 : Summable fun p : ℤ × ℤ ↦
      if 1 ≤ p.1 ∧ p.1 + 1 - 2 * k ≤ p.2 - k then ve_sk (K := K) k p else 0 :=
    ve_summable_ind k (2 * |k| + 2) _ fun p h hS ↦ by omega
  rw [← mul_add, ← t1.tsum_add t2, ← (ve_summable_Qp (K := K) k).tsum_sub (ve_summable_Qm k),
    mul_assoc]
  refine congrArg (fun x ↦ ve_E / 2 * (ve_Q ^ (-k) * x)) (tsum_congr fun p ↦ ?_)
  by_cases hS : k + 1 ≤ p.1 + p.2
  · split_ifs <;> first | (exfalso; omega) | ring1
  · simp [ve_sk_zero (K := K) (show p.1 + p.2 < k + 1 by omega)]

/-- `u_k` for `k = −(j+1) < 0` in the coordinates `(a, B)`. -/
lemma ve_P80_neg (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) (j : ℕ) :
    ve_Ghat Θr (ε * pp ^ (2 * (-((j : ℤ) + 1)))) = ve_E / 2 * ve_Q ^ (-(-((j : ℤ) + 1))) *
      ((∑' p : ℤ × ℤ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then ve_sk (K := K) (-((j : ℤ) + 1)) p else 0) -
        ∑' p : ℤ × ℤ, if p.1 ≤ 0 ∧ p.2 ≤ 0 then ve_sk (K := K) (-((j : ℤ) + 1)) p else 0) := by
  rw [theorem94_b_neg hK Θr h1 hm1 hΘ hε j]
  generalize hk : -((j : ℤ) + 1) = k
  have hab := le_abs_self k
  have hab' := neg_abs_le k
  set F1 : ℤ × ℤ → K⸨X⸩ := fun p ↦ if 1 ≤ p.1 ∧ p.1 ≤ p.2 then ve_Zk k p.1 p.2 else 0
    with hF1
  set FW : ℤ × ℤ → K⸨X⸩ :=
    fun p ↦ if p.1 ≤ p.2 ∧ p.2 ≤ p.1 + 2 * (j : ℤ) + 2 then ve_Zk k p.1 p.2 else 0 with hFW
  have s1 : Summable F1 := ve_summable_Zk k (2 * |k| + 2) _ fun p h hS ↦ by
    simp only at h; omega
  have sW : Summable FW := ve_summable_Zk k (2 * |k| + 2) _ fun p h hS ↦ by
    simp only at h; omega
  have e1 : ∀ a : ℕ,
      (∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk (K := K) k ((a : ℤ) + 1) b else 0) =
      ∑' b : ℤ, F1 ((a : ℤ) + 1, b) := fun a ↦ tsum_congr fun b ↦ by
    simp only [hF1]; split_ifs <;> first | rfl | (exfalso; omega)
  have eW : ∀ a : ℤ,
      ∑ i ∈ range (2 * j + 3), ve_Zk (K := K) k a (a + i) = ∑' b : ℤ, FW (a, b) := by
    intro a
    have hinj : Injective fun i : ℕ ↦ a + i := fun x y h ↦ by simpa using h
    rw [← hinj.tsum_eq (f := fun b ↦ FW (a, b)), tsum_eq_sum (s := range (2 * j + 3))]
    · refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      have : a ≤ a + i ∧ a + i ≤ a + 2 * (j : ℤ) + 2 := by omega
      simp only [hFW, this, and_self, ↓reduceIte]
    · intro i hi
      rw [mem_range] at hi
      have : ¬(a ≤ a + i ∧ a + i ≤ a + 2 * (j : ℤ) + 2) := by omega
      simp only [hFW, this, ↓reduceIte]
    · intro b hb
      simp only [hFW, mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hb
      exact ⟨(b - a).toNat, by simp only; omega⟩
  simp only [e1, eW]
  rw [ve_tsum_nat_prod s1 fun p hp ↦ by
      have : ¬(1 ≤ p.1) := by omega
      simp [hF1, this],
    ← sW.tsum_prod' fun a ↦ sW.prod_factor a, hF1, hFW, ve_tsum_Zk, ve_tsum_Zk]
  have hR := ve_tsum_swap (K := K) k fun p : ℤ × ℤ ↦ 1 ≤ p.1 ∧ p.1 ≤ p.2 - k
  simp only [Prod.fst_swap, Prod.snd_swap] at hR
  have t1 : Summable fun p : ℤ × ℤ ↦
      if 1 ≤ p.1 ∧ p.1 ≤ p.2 - k then ve_sk (K := K) k p else 0 :=
    ve_summable_ind k (2 * |k| + 2) _ fun p h hS ↦ by omega
  have t1' : Summable fun p : ℤ × ℤ ↦
      if 1 ≤ p.2 ∧ p.2 ≤ p.1 - k then ve_sk (K := K) k p else 0 :=
    ve_summable_ind k (2 * |k| + 2) _ fun p h hS ↦ by omega
  have tW : Summable fun p : ℤ × ℤ ↦
      if p.1 ≤ p.2 - k ∧ p.2 - k ≤ p.1 + 2 * (j : ℤ) + 2 then ve_sk (K := K) k p else 0 :=
    ve_summable_ind k (2 * |k| + 2) _ fun p h hS ↦ by omega
  calc _ = ve_E / 2 * ve_Q ^ (-k) * ((∑' p : ℤ × ℤ,
        if 1 ≤ p.1 ∧ p.1 ≤ p.2 - k then ve_sk (K := K) k p else 0) +
      (∑' p : ℤ × ℤ, if 1 ≤ p.2 ∧ p.2 ≤ p.1 - k then ve_sk (K := K) k p else 0) -
      ∑' p : ℤ × ℤ, if p.1 ≤ p.2 - k ∧ p.2 - k ≤ p.1 + 2 * (j : ℤ) + 2 then
        ve_sk (K := K) k p else 0) := by
          have h2 := ve_two_ne hK
          rw [← hR]; field_simp; ring
    _ = _ := by
      rw [← t1.tsum_add t1', ← (t1.add t1').tsum_sub tW,
        ← (ve_summable_Qp (K := K) k).tsum_sub (ve_summable_Qm k)]
      refine congrArg (fun x ↦ ve_E / 2 * ve_Q ^ (-k) * x) (tsum_congr fun p ↦ ?_)
      by_cases hS : k + 1 ≤ p.1 + p.2
      · split_ifs <;> first | (exfalso; omega) | ring1
      · simp [ve_sk_zero (K := K) (show p.1 + p.2 < k + 1 by omega)]

/-- **Lemma P80** (v102): for every `k ∈ ℤ`, with `s_k(a, B) = Q^{aB}/(Q)_{a+B−k−1}`,
`u_k = ½·Q^{−k}·(Q)∞·[Σ_{a,B≥1} s_k(a, B) − Σ_{a,B≤0} s_k(a, B)]`; both sums converge, and the
second has only terms with `1 + k ≤ a + B ≤ 0`, so it is empty for `k ≥ 0` and finite for
`k < 0`.

Scope: in `K⸨X⸩`, `Q = X⁴`, `Q^{1/4} = X` (`pp`), `2 ≠ 0` in `K`; `u_k = Ĝ(−Qᵏ)` is `ve_Ghat` at
`ζ = ±Q^{k/2}` for the rule `Θr` of Theorem 94 (b) of v92 (the hypotheses of `theorem94_b`);
`s_k` is `ve_sk k`, `1/(Q)ₙ = 0` for `n < 0`; the sums are unordered sums over `ℤ²` in the
`X`-adic topology; the finiteness is stated for the support of the second family.
[formalises: v102 Lemma P80] -/
theorem lemmaP80_all (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) (k : ℤ) :
    ve_Ghat Θr (ε * pp ^ (2 * k)) = ve_E / 2 * ve_Q ^ (-k) *
      ((∑' p : ℤ × ℤ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then ve_sk (K := K) k p else 0) -
        ∑' p : ℤ × ℤ, if p.1 ≤ 0 ∧ p.2 ≤ 0 then ve_sk (K := K) k p else 0) ∧
    Summable (fun p : ℤ × ℤ ↦ if 1 ≤ p.1 ∧ 1 ≤ p.2 then ve_sk (K := K) k p else 0) ∧
    Summable (fun p : ℤ × ℤ ↦ if p.1 ≤ 0 ∧ p.2 ≤ 0 then ve_sk (K := K) k p else 0) ∧
    (∀ p : ℤ × ℤ, p.1 ≤ 0 → p.2 ≤ 0 → ve_sk (K := K) k p ≠ 0 →
      1 + k ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 0) ∧
    (support fun p : ℤ × ℤ ↦ if p.1 ≤ 0 ∧ p.2 ≤ 0 then ve_sk (K := K) k p else 0).Finite ∧
    (0 ≤ k → ∀ p : ℤ × ℤ, p.1 ≤ 0 → p.2 ≤ 0 → ve_sk (K := K) k p = 0) := by
  have hsupp : ∀ p : ℤ × ℤ, p.1 ≤ 0 → p.2 ≤ 0 → ve_sk (K := K) k p ≠ 0 →
      1 + k ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 0 := fun p ha hb hs ↦ by
    by_contra h
    exact hs (ve_sk_zero (by omega))
  refine ⟨?_, ve_summable_Qp k, ve_summable_Qm k, hsupp, ?_, fun hk p ha hb ↦ ?_⟩
  · obtain ⟨n, rfl⟩ | ⟨j, rfl⟩ : (∃ n : ℕ, k = n) ∨ ∃ j : ℕ, k = -((j : ℤ) + 1) := by
      rcases k with n | j
      · exact Or.inl ⟨n, rfl⟩
      · exact Or.inr ⟨j, Int.negSucc_eq j⟩
    · exact ve_P80_nonneg hK Θr h1 hm1 hΘ hε n
    · exact ve_P80_neg hK Θr h1 hm1 hΘ hε j
  · refine ((Set.finite_Icc (k + 1) 0).prod (Set.finite_Icc (k + 1) 0)).subset fun p hp ↦ ?_
    simp only [mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    have := hsupp p hp.1.1 hp.1.2 hp.2
    simp only [Set.mem_prod, Set.mem_Icc]
    omega
  · by_contra hs
    have := hsupp p ha hb hs
    omega

end MockTheta.V92
