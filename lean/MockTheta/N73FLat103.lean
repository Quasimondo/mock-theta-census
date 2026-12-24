module

public import MockTheta.N73FLatEv
public import MockTheta.N73FLatCone
public import MockTheta.N73FT104W
public import MockTheta.N73FT107
import Mathlib.Tactic

/-!
# v96 Theorem 103 as an identity of analytic functions, and Theorems 105, 107, Observation M3

With `u_k = Ĝ(−Qᵏ)` the double sums of Theorem 94 (b) of v92 as functions on `0 < |Q| < 1`
(`n73f_uA`, `MockTheta.N73FLatEv`):

* `u₀ = −P₁` and `u₋₁ = −Q·P₃` (Theorem 103 of v96, analytic form; `n73f_theorem103_an`), by
  the symmetry of the summands `Q^{ab}/(Q)_{a+b−1}` and Theorem 275 (1) of v250
  (`MockTheta.BlrRadial.theorem275_1`), with `P₁`, `P₃` the cone sums (`MockTheta.N73FLatCone`);
* the lattice recursion `u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}` (`n73f_uA_rec`);
* hence Theorem 105 of v97, Observation M3 of v85 and Theorem 107 of v98 without hypotheses.
-/

@[expose] public section

open Complex Finset Filter Topology QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.BlrRadial MockTheta.N60

/-! ### Splitting sums over `ℕ²` -/

/-- A summable symmetric family is the sum over `b ≥ a` and over `b ≥ a + 1`. -/
lemma n73f_sym_split {g : ℕ × ℕ → ℂ} (hs : ∀ m n, g (m, n) = g (n, m)) (hg : Summable g) :
    HasSum g ((∑' p : ℕ × ℕ, g (p.1, p.1 + p.2)) + ∑' p : ℕ × ℕ, g (p.1, p.1 + 1 + p.2)) := by
  set e0 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.1 + p.2)
  set e1 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1 + p.2, p.1)
  have i0 : Function.Injective e0 := fun p q h ↦ by
    simp only [e0, Prod.mk.injEq] at h; ext <;> omega
  have i1 : Function.Injective e1 := fun p q h ↦ by
    simp only [e1, Prod.mk.injEq] at h; ext <;> omega
  set g0 : ℕ × ℕ → ℂ := fun p ↦ if p.1 ≤ p.2 then g p else 0
  set g1 : ℕ × ℕ → ℂ := fun p ↦ if p.2 < p.1 then g p else 0
  have h0 : HasSum g0 (∑' p : ℕ × ℕ, g (p.1, p.1 + p.2)) := by
    rw [← i0.hasSum_iff fun p hp ↦ ?_]
    · have : g0 ∘ e0 = fun p : ℕ × ℕ ↦ g (p.1, p.1 + p.2) := by
        funext p; simp [g0, e0]
      rw [this]; exact (hg.comp_injective i0).hasSum
    · simp only [g0]
      rw [ite_eq_right]
      intro h; exact hp ⟨(p.1, p.2 - p.1), by simp only [e0]; ext <;> simp; omega⟩
  have h1 : HasSum g1 (∑' p : ℕ × ℕ, g (p.1, p.1 + 1 + p.2)) := by
    rw [← i1.hasSum_iff fun p hp ↦ ?_]
    · have : g1 ∘ e1 = fun p : ℕ × ℕ ↦ g (p.1, p.1 + 1 + p.2) := by
        funext p; simp only [Function.comp_apply, g1, e1]
        rw [ite_eq_left (by omega), hs]
      rw [this]
      have i1' : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.1 + 1 + p.2) := fun p q h ↦ by
        simp only [Prod.mk.injEq] at h; ext <;> omega
      exact (hg.comp_injective i1').hasSum
    · simp only [g1]
      rw [ite_eq_right]
      intro h; exact hp ⟨(p.2, p.1 - p.2 - 1), by simp only [e1]; ext <;> simp; omega⟩
  convert h0.add h1 using 1
  funext p
  simp only [g0, g1]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Splitting off the first column: `Σ_{(a,i)} φ = Σ_a φ(a, 0) + Σ_{(a,i)} φ(a, i + 1)`. -/
lemma n73f_col_split {φ : ℕ × ℕ → ℂ} (hφ : Summable φ) :
    ∑' p, φ p = ∑' a : ℕ, φ (a, 0) + ∑' p : ℕ × ℕ, φ (p.1, p.2 + 1) := by
  have hrow : ∀ a : ℕ, Summable fun i : ℕ ↦ φ (a, i) := fun a ↦
    hφ.comp_injective (Prod.mk_right_injective a)
  have h1 := hφ.hasSum.prod_fiberwise fun a ↦ (hrow a).hasSum
  have hc : Summable fun a : ℕ ↦ φ (a, 0) :=
    hφ.comp_injective fun a b h ↦ by simpa using h
  have hsh : Summable fun p : ℕ × ℕ ↦ φ (p.1, p.2 + 1) :=
    hφ.comp_injective fun p q h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega
  have h2 := hsh.hasSum.prod_fiberwise fun a ↦
    (hφ.comp_injective (fun i j h ↦ by simpa using h : Function.Injective
      fun i : ℕ ↦ (a, i + 1))).hasSum
  rw [← h1.tsum_eq, ← h2.tsum_eq, ← hc.tsum_add h2.summable]
  exact tsum_congr fun a ↦ (hrow a).tsum_eq_zero_add

/-! ### The summands -/

lemma n73f_norm_poch_ge {Q : ℂ} (hQ : ‖Q‖ < 1) (n : ℕ) :
    ∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1)) ≤ ‖(Q; Q)_n‖ := by
  rw [qPochhammer, norm_prod]
  refine prod_le_prod₀ (fun i _ ↦ by
    have : ‖Q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    linarith) fun i _ ↦ ?_
  rw [← pow_succ']
  calc 1 - ‖Q‖ ^ (i + 1) = ‖(1 : ℂ)‖ - ‖Q ^ (i + 1)‖ := by rw [norm_one, norm_pow]
    _ ≤ ‖1 - Q ^ (i + 1)‖ := norm_sub_norm_le _ _

lemma n73f_norm_inv_poch_le {Q : ℂ} (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖((Q; Q)_n)⁻¹‖ ≤ Real.exp (1 / (1 - ‖Q‖) ^ 2) := by
  have hpos : 0 < ∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1)) := prod_pos fun i _ ↦ by
    have : ‖Q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    linarith
  rw [norm_inv]
  refine (inv_anti₀ hpos (n73f_norm_poch_ge hQ n)).trans ?_
  rw [← prod_inv_distrib]
  exact n73f_prod_inv_le (norm_nonneg _) hQ n

/-- Summability of `Q^{e(p)}/(Q)_{N(p)}` over `ℕ²` when `e(p) ≥ p₁ + p₂`. -/
lemma n73f_summable_QN {Q : ℂ} (hQ : ‖Q‖ < 1) (e N : ℕ × ℕ → ℕ) (he : ∀ p, p.1 + p.2 ≤ e p) :
    Summable fun p : ℕ × ℕ ↦ Q ^ e p / (Q; Q)_(N p) := by
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hge := summable_geometric_of_lt_one hr0 hQ
  have hg : Summable fun p : ℕ × ℕ ↦ Real.exp (1 / (1 - r) ^ 2) * (r ^ p.1 * r ^ p.2) :=
    (hge.mul_of_nonneg hge (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine Summable.of_norm_bounded hg fun p ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_pow, ← pow_add, mul_comm]
  exact mul_le_mul (n73f_norm_inv_poch_le hQ _) (pow_le_pow_of_le_one hr0 hQ.le (he p))
    (by positivity) (by positivity)

lemma n73f_E_eq {Q : ℂ} (hQ : ‖Q‖ < 1) : qPochhammerInf Q Q = bld_pinf Q 1 := by
  rw [qPochhammerInf_eq_tprod _ hQ, bld_pinf]
  exact tprod_congr fun i ↦ by ring

lemma n73f_ipA_nat (Q : ℂ) (n : ℕ) : n73f_ipA Q n = ((Q; Q)_n)⁻¹ := by
  simp [n73f_ipA]

/-! ### `u₀ = −P₁` -/

/-- `Q^{ab}/(Q)_{a+b−1}` at `(a − 1, b − 1)`. -/
def n73f_f0 (Q : ℂ) (p : ℕ × ℕ) : ℂ := Q ^ ((p.1 + 1) * (p.2 + 1)) / (Q; Q)_(p.1 + p.2 + 1)

lemma n73f_uA_zero {Q : ℂ} (hQ : ‖Q‖ < 1) : n73f_uA Q 0 = -bld_P1an Q := by
  have hs : ∀ m n, n73f_f0 Q (m, n) = n73f_f0 Q (n, m) := fun m n ↦ by
    simp only [n73f_f0]; rw [mul_comm, add_comm m n]
  have hg : Summable (n73f_f0 Q) :=
    n73f_summable_QN hQ _ _ fun p ↦ by nlinarith
  have h := n73f_sym_split hs hg
  have e0 : n73f_RA Q 0 0 = ∑' p : ℕ × ℕ, n73f_f0 Q (p.1, p.1 + p.2) := by
    refine tsum_congr fun p ↦ ?_
    have h1 : ((p.1 : ℤ) + 1 + ((p.1 : ℤ) + 1 + 0 + p.2) - 1) =
        ((p.1 + (p.1 + p.2) + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (0 : ℤ) * ((p.1 : ℤ) + 1 - 1) + ((p.1 : ℤ) + 1) * ((p.1 : ℤ) + 1 + 0 + p.2) =
        (((p.1 + 1) * (p.1 + p.2 + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [n73f_zA, h1, h2, n73f_ipA_nat, zpow_natCast, n73f_f0, div_eq_mul_inv]
  have e1 : n73f_RA Q 0 (1 - 2 * 0) = ∑' p : ℕ × ℕ, n73f_f0 Q (p.1, p.1 + 1 + p.2) := by
    refine tsum_congr fun p ↦ ?_
    have h1 : ((p.1 : ℤ) + 1 + ((p.1 : ℤ) + 1 + (1 - 2 * 0) + p.2) - 1) =
        ((p.1 + (p.1 + 1 + p.2) + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (0 : ℤ) * ((p.1 : ℤ) + 1 - 1) +
        ((p.1 : ℤ) + 1) * ((p.1 : ℤ) + 1 + (1 - 2 * 0) + p.2) =
          (((p.1 + 1) * (p.1 + 1 + p.2 + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [n73f_zA, h1, h2, n73f_ipA_nat, zpow_natCast, n73f_f0, div_eq_mul_inv]
  have hG := ((theorem275_1 hQ (x := 1) (by simp)).2.1).2
  rw [n73f_uA, ite_eq_left le_rfl, e0, e1, ← h.tsum_eq, bld_P1an_eq hQ, hG, n73f_E_eq hQ]
  simp only [one_pow, one_mul, n73f_f0]
  ring

/-! ### `u₋₁ = −Q·P₃` -/

/-- `Q^{AB+1}/(Q)_{A+B}` at `(A − 1, B − 1)`. -/
def n73f_g1 (Q : ℂ) (p : ℕ × ℕ) : ℂ := Q ^ ((p.1 + 1) * (p.2 + 1) + 1) / (Q; Q)_(p.1 + p.2 + 2)

lemma n73f_zA_m1 (Q : ℂ) (a b : ℕ) :
    n73f_zA Q (-1) ((a : ℤ) + 1) ((a : ℤ) + 1 + b) =
      Q ^ ((a + 1) * (a + b) + 1) / (Q; Q)_(2 * a + 1 + b) := by
  have h1 : ((a : ℤ) + 1 + ((a : ℤ) + 1 + b) - 1) = ((2 * a + 1 + b : ℕ) : ℤ) := by push_cast; ring
  have h2 : (-1 : ℤ) * ((a : ℤ) + 1 - 1) + ((a : ℤ) + 1) * ((a : ℤ) + 1 + b) =
      (((a + 1) * (a + b) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [n73f_zA, h1, h2, n73f_ipA_nat, zpow_natCast, div_eq_mul_inv]

lemma n73f_uA_neg_one {Q : ℂ} (hQ : ‖Q‖ < 1) : n73f_uA Q (-1) = -(Q * bld_P3an Q) := by
  set g := n73f_g1 Q
  have hs : ∀ m n, g (m, n) = g (n, m) := fun m n ↦ by
    simp only [g, n73f_g1]; rw [mul_comm (m + 1), add_comm m n]
  have hg : Summable g := n73f_summable_QN hQ _ _ fun p ↦ by nlinarith
  set U0 := ∑' p : ℕ × ℕ, g (p.1, p.1 + p.2)
  set U1 := ∑' p : ℕ × ℕ, g (p.1, p.1 + 1 + p.2)
  set D0 := ∑' m : ℕ, g (m, m)
  set D1 := ∑' m : ℕ, g (m, m + 1)
  have hS := n73f_sym_split hs hg
  have i0 : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2) := fun p q h ↦ by
    simp only [Prod.mk.injEq] at h; ext <;> omega
  have hU0s : Summable fun p : ℕ × ℕ ↦ g (p.1, p.1 + p.2) := hg.comp_injective i0
  have hD0s : Summable fun m : ℕ ↦ g (m, m) := hg.comp_injective fun a b h ↦ by simpa using h
  have hD1s : Summable fun m : ℕ ↦ g (m, m + 1) := hg.comp_injective fun a b h ↦ by simpa using h
  -- `U₀ = D₀ + U₁`
  have hU : U0 = D0 + U1 := by
    have e : ∑' p : ℕ × ℕ, g (p.1, p.1 + (p.2 + 1)) = U1 :=
      tsum_congr fun p ↦ by congr 2; ring
    rw [show U0 = _ from n73f_col_split hU0s]
    simp only [add_zero]
    rw [e]
  -- `T = Σ_m zA(−1)(m+1)(m+1) = Q/(Q)₁ + D₁`
  set T := ∑' m : ℕ, n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + ((0 : ℕ) : ℤ))
  have hTterm : ∀ m : ℕ, n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + ((0 : ℕ) : ℤ)) =
      if m = 0 then Q / (Q; Q)_1 else g (m - 1, m) := by
    intro m
    rw [n73f_zA_m1]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, add_zero, g, n73f_g1, ite_eq_right (Nat.succ_ne_zero m)]
      congr 2 <;> ring
  have hT : HasSum (fun m : ℕ ↦ n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + ((0 : ℕ) : ℤ)))
      (Q / (Q; Q)_1 + D1) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [sum_range_one, hTterm 0, ite_eq_left rfl, add_sub_cancel_left]
    refine hD1s.hasSum.congr_fun fun m ↦ ?_
    rw [hTterm (m + 1), ite_eq_right (by omega), Nat.add_sub_cancel]
  -- `RA = T + U₀`
  have hRA : n73f_RA Q (-1) 0 = Q / (Q; Q)_1 + D1 + U0 := by
    have hRs : Summable fun p : ℕ × ℕ ↦
        n73f_zA Q (-1) ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + 0 + p.2) := by
      refine (n73f_summable_QN hQ (fun p ↦ (p.1 + 1) * (p.1 + p.2) + 1)
        (fun p ↦ 2 * p.1 + 1 + p.2) fun p ↦ by nlinarith).congr fun p ↦ ?_
      rw [add_zero, n73f_zA_m1]
    have e1 : ∑' a : ℕ, n73f_zA Q (-1) ((a : ℤ) + 1) ((a : ℤ) + 1 + 0 + ((0 : ℕ) : ℤ)) =
        ∑' m : ℕ, n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + ((0 : ℕ) : ℤ)) :=
      tsum_congr fun m ↦ by rw [add_zero]
    have e2 : ∑' p : ℕ × ℕ, n73f_zA Q (-1) ((p.1 : ℤ) + 1) ((p.1 : ℤ) + 1 + 0 +
        ((p.2 + 1 : ℕ) : ℤ)) = U0 := by
      refine tsum_congr fun p ↦ ?_
      rw [add_zero, n73f_zA_m1]
      simp only [g, n73f_g1]
      congr 2; ring
    rw [n73f_RA, n73f_col_split hRs, e1, e2, hT.tsum_eq]
  -- `WA = Q + Q/(Q)₁ + T + D₀ + D₁`
  have hWA : n73f_WA Q (-1) (1 - 2 * (-1 : ℤ)).toNat = Q + Q / (Q; Q)_1 + (Q / (Q; Q)_1 + D1) +
      D0 + D1 := by
    rw [show (1 - 2 * (-1 : ℤ)).toNat = 3 by norm_num, n73f_WA]
    set F : ℤ → ℂ := fun a ↦ ∑ i ∈ range 3, n73f_zA Q (-1) a (a + i)
    have hneg : ∀ a ∉ Set.range (fun n : ℕ ↦ (n : ℤ)), F a = 0 := by
      intro a ha
      have : a < 0 := by
        by_contra h; exact ha ⟨a.toNat, by simp only; omega⟩
      refine sum_eq_zero fun i hi ↦ ?_
      rw [mem_range] at hi
      simp only [n73f_zA, n73f_ipA, ite_eq_right (show ¬ (0 ≤ a + (a + i) - 1) by omega), mul_zero]
    have hF0 : F 0 = Q + Q / (Q; Q)_1 := by
      simp only [F, sum_range_succ, range_zero, sum_empty, n73f_zA, n73f_ipA]
      norm_num [qPochhammer]
      ring
    have hFs : ∀ m : ℕ, F ((m + 1 : ℕ) : ℤ) =
        n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + ((0 : ℕ) : ℤ)) + g (m, m) + g (m, m + 1) := by
      intro m
      simp only [F, sum_range_succ, range_zero, sum_empty, zero_add]
      push_cast
      have a1 : n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + 1) = g (m, m) := by
        rw [show ((m : ℤ) + 1 + 1) = (m : ℤ) + 1 + ((1 : ℕ) : ℤ) by push_cast; ring, n73f_zA_m1]
        simp only [g, n73f_g1]; congr 2; ring
      have a2 : n73f_zA Q (-1) ((m : ℤ) + 1) ((m : ℤ) + 1 + 2) = g (m, m + 1) := by
        rw [show ((m : ℤ) + 1 + 2) = (m : ℤ) + 1 + ((2 : ℕ) : ℤ) by push_cast; ring, n73f_zA_m1]
        simp only [g, n73f_g1]; congr 2; ring
      rw [a1, a2, add_zero]
    have hN : HasSum (fun n : ℕ ↦ F n) (Q + Q / (Q; Q)_1 + (Q / (Q; Q)_1 + D1) + D0 + D1) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, Nat.cast_zero, hF0]
      have := (hT.add hD0s.hasSum).add hD1s.hasSum
      convert this using 1
      · funext m; rw [hFs m]
      · ring
    exact ((Nat.cast_injective.hasSum_iff hneg).mp hN).tsum_eq
  have hG := ((theorem275_1 hQ (x := 1) (by simp)).2.2.1).2
  have hSg : ∑' p : ℕ × ℕ, g p = Q * ∑' p : ℕ × ℕ, 1 ^ (p.1 + 1) * Q ^ ((p.1 + 1) * (p.2 + 1)) /
      (Q; Q)_(p.1 + p.2 + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [g, n73f_g1, one_pow, one_mul, pow_succ]
    ring
  rw [n73f_uA, ite_eq_right (by norm_num), hRA, hWA, bld_P3an_eq hQ, hG, n73f_E_eq hQ]
  have key : U0 + U1 = Q * ∑' p : ℕ × ℕ, 1 ^ (p.1 + 1) * Q ^ ((p.1 + 1) * (p.2 + 1)) /
      (Q; Q)_(p.1 + p.2 + 2) := hS.tsum_eq.symm.trans hSg
  rw [hU] at key ⊢
  linear_combination (bld_pinf Q 1 / 2) * key

/-- **v96 Theorem 103**, as an identity of analytic functions: for `0 < |Q| < 1`,
`P₁(Q) = −Ĝ(−1)` and `P₃(Q) = −Q⁻¹Ĝ(−1/Q)`, where `Ĝ(−Qᵏ) = u_k` are the double sums of
Theorem 94 (b) of v92 and `P₁`, `P₃` the cone sums of v85, v93; here `Q = e(w)`, `Im w > 0`,
and the statement is `u₀ = −P₁`, `u₋₁ = −Q·P₃`.

Scope: `Q = e(w)` with `Im w > 0` (all `0 < |Q| < 1`); `u_k = n73f_uA Q k` (the double sums of
Theorem 94 (b) as `tsum`s; `Ĝ(−1) = ½(Q)∞Σ_{a,b≥1}Q^{ab}/(Q)_{a+b−1}`, `n73f_uA_zero`), `P₁`, `P₃`
as `n60f_P1`, `n60f_P3`. The proof evaluates the formal cone sums (`MockTheta.N73FLatCone`) and
uses Theorem 275 (1) of v250; the statement of v92 that `Ĝ` of v85 equals these sums is
`n73f_Ghat_eq` (formal); Observation M2 of v85 (Rogers) is not formalised here.
[formalises: v96 Theorem 103] -/
theorem n73f_theorem103_an {w : ℂ} (hw : 0 < w.im) :
    n73f_uA (cexp (2 * π * I * w)) 0 = -n60f_P1 w ∧
      n73f_uA (cexp (2 * π * I * w)) (-1) = -(cexp (2 * π * I * w) * n60f_P3 w) := by
  have hQ : ‖cexp (2 * π * I * w)‖ < 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
      zero_mul, add_zero, I_im, mul_one, sub_self, zero_sub, Left.neg_neg_iff]
    positivity
  rw [n73f_P1_G1 hw, n73f_P3_G3 hw]
  exact ⟨n73f_uA_zero hQ, n73f_uA_neg_one hQ⟩

/-! ### Theorems 105, 107 and Observation M3 without hypotheses -/

lemma n73f_lat_hyps (w₀ : ℚ) (K : ℝ) :
    (∀ k : ℤ, ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      n73f_uA (cexp (2 * π * I * w)) k = 1 - cexp (2 * π * I * w) ^ (k - 1) *
        n73f_uA (cexp (2 * π * I * w)) (k - 1) +
        cexp (2 * π * I * w) ^ (k - 2) * n73f_uA (cexp (2 * π * I * w)) (k - 2)) ∧
    ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      n73f_uA (cexp (2 * π * I * w)) 0 = -n60f_P1 w ∧
        n73f_uA (cexp (2 * π * I * w)) (-1) = -(cexp (2 * π * I * w) * n60f_P3 w) := by
  have hpos : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ), 0 < w.im :=
    eventually_nhdsWithin_of_forall fun w hw ↦ hw.2
  refine ⟨fun k ↦ hpos.mono fun w hw ↦ ?_, hpos.mono fun w hw ↦ n73f_theorem103_an hw⟩
  have hQ : ‖cexp (2 * π * I * w)‖ < 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re, mul_im,
      zero_mul, add_zero, I_im, mul_one, sub_self, zero_sub, Left.neg_neg_iff]
    positivity
  exact n73f_uA_rec (Complex.exp_ne_zero _) hQ k

/-- **v97 Theorem 105**: for every `k ∈ ℤ` and every root of unity `ζ = e(w₀)` (`w₀` rational,
`ζ` of order `m`), as `Q = e(w) → ζ` non-tangentially inside the unit disc, the lattice value
`Ĝ(−Qᵏ) = u_k(Q)` tends to `𝒢(−ζᵏ; ζ⁻¹)`, the finite sum of the member at `q = ζ⁻¹`,
`z = −q^{−k}`.

Scope: `u_k = n73f_uA Q k`, the double sums of Theorem 94 (b) of v92 (`Ĝ` of v85 on the lattice,
`n73f_Ghat_eq`); non-tangential approach as `w → w₀` in the cone `|Re w − w₀| ≤ K·Im w`,
`Im w > 0`; `𝒢(z; q)` at `q = ζ⁻¹` as the finite sum `n73fG z ζ⁻¹ m`.
[formalises: v97 Theorem 105] -/
theorem n73f_theorem105_lat (w₀ : ℚ) (K : ℝ) (k : ℤ) :
    Tendsto (fun w ↦ n73f_uA (cexp (2 * π * I * w)) k)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n73fG (-(cexp (2 * π * I * (w₀ : ℂ))) ^ k) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) :=
  n73f_theorem105_full w₀ K (fun k w ↦ n73f_uA (cexp (2 * π * I * w)) k)
    (n73f_lat_hyps w₀ K).1 (n73f_lat_hyps w₀ K).2 k

/-- **v85 Observation M3**: at every root of unity `ζ` the non-tangential (in particular the
radial) limits of `Ĝ(−Qᵏ)` are the member at `q = 1/ζ`, `z = −q^{−k}` (finite sums), for every
`k ∈ ℤ` (the text checks `k = −1, 0, 1, 2` numerically).

Scope: as `n73f_theorem105_lat`; the table of numerical values is not formalised.
[formalises: v85 Observation M3] -/
theorem n73f_obsM3_lat (w₀ : ℚ) (K : ℝ) : ∀ k : ℤ,
    Tendsto (fun w ↦ n73f_uA (cexp (2 * π * I * w)) k)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n73fG (-(cexp (2 * π * I * (w₀ : ℂ))) ^ k) (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ w₀.den)) :=
  n73f_theorem105_lat w₀ K

/-- **v98 Theorem 107**: for every `k ∈ ℤ` and every root of unity `ζ = e(w₀)` of order `m`, the
lattice value `Ĝ(−Qᵏ) = u_k(Q)` has at `Q → ζ` (non-tangentially inside the disc) the complete
asymptotic expansion given by the formal power series of `𝒢(−q^{−k}; q)` at `q = 1/Q`
(`n73f_Sk k m ζ⁻¹`, in `v = −(w − w₀)`), whose coefficients are those of the partial sums
`𝒢_N`, `N ≥ (c + 1)m`, and which satisfy the recursion of the `u_k`.

Scope: `u_k = n73f_uA Q k` as in `n73f_theorem105_lat`; the expansions are `HasSerExp` in `w − w₀`
(hence `rescale (−1)` of the series in `v`), along the cone filter of `n73f_theorem105_lat`.
[formalises: v98 Theorem 107] -/
theorem n73f_theorem107_full (w₀ : ℚ) (K : ℝ) :
    (∀ k : ℤ, HasSerExp (fun w ↦ n73f_uA (cexp (2 * π * I * w)) k)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ)) ((w₀ : ℝ) : ℂ)
      (PowerSeries.rescale (-1) (n73f_Sk k w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹))) ∧
    (∀ (k : ℤ) (c N : ℕ), (c + 1) * w₀.den ≤ N →
      PowerSeries.coeff c (n73f_Sk k w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹) =
        PowerSeries.coeff c (taylorSer fun v ↦
          n73fG (-n73f_qv (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ v ^ (-k))
            (n73f_qv (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ v) N)) ∧
    ∀ k : ℤ, n73f_Sk k w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ =
      1 - n73f_Tq (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ (-(k - 1)) *
        n73f_Sk (k - 1) w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ +
      n73f_Tq (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ (-(k - 2)) *
        n73f_Sk (k - 2) w₀.den (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ :=
  n73f_theorem107 w₀ K (fun k w ↦ n73f_uA (cexp (2 * π * I * w)) k)
    (n73f_lat_hyps w₀ K).1 (n73f_lat_hyps w₀ K).2

end MockTheta.N73
