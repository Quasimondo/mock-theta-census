module

public import QSeries.Identities.FalseTheta
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Power series in a second variable over formal Laurent series

Tools for series `Σ_N c_N T^N` with coefficients `c_N ∈ K⸨X⸩`, evaluated at `T ∈ K⸨X⸩` with
`v(T) ≤ 1`:

* `exists_valuation_le_exp`: every element has `v(y) ≤ e^m` for some `m : ℕ`;
* `eq_zero_of_valuation_le_exp_neg`: `v(x) ≤ e^{−n}` for all `n` forces `x = 0`;
* `summable_prod_of_valuation_le`: a double family with `v(f(i, j)) ≤ e^{−(i+j)+c}` is summable;
* `hasSum_regroup`: a double sum regrouped along `k = i + c·j`;
* `hasSum_cauchy_mul_pow`: the Cauchy product of `Σ a_k T^k` (with `v(a_k) ≤ e^{−k}`) and a
  decaying series;
* `eq_of_hasSum_mul_pow`: Taylor coefficients in `T` are unique when the sums agree at every `T`
  with `v(T) ≤ 1`;
* `qPochhammer_zpow_neg_mul` (any field): `(Q^{−N}; Q)_b(Q; Q)_{N−b}Q^{N(N+1)/2} =
  (−1)^b Q^{(N−b)(N−b+1)/2}(Q; Q)_N`.

Extracted from `MockTheta.V117P98` (Lemma P98 of v117) and `MockTheta.V119P100`.
-/

@[expose] public section

open Filter WithZero
open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- `v(X^k) = e^{−k}` in `K⸨X⸩`. -/
theorem valuation_X_pow (k : ℕ) :
    Valued.v ((HahnSeries.single (1 : ℤ) (1 : K) : K⸨X⸩) ^ k) = exp (-(k : ℤ)) := by
  rw [map_pow, show Valued.v (HahnSeries.single (1 : ℤ) (1 : K) : K⸨X⸩) = exp (-1) by
    simpa using LaurentSeries.valuation_single_zpow K 1, ← exp_nsmul]
  simp

theorem exists_valuation_le_exp (y : K⸨X⸩) : ∃ m : ℕ, Valued.v y ≤ exp (m : ℤ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  · have h0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hy
    refine ⟨(log (Valued.v y)).toNat, ?_⟩
    calc Valued.v y = exp (log (Valued.v y)) := (exp_log h0).symm
      _ ≤ _ := exp_le_exp.mpr (Int.self_le_toNat _)

theorem eq_zero_of_valuation_le_exp_neg {x : K⸨X⸩}
    (h : ∀ n : ℕ, Valued.v x ≤ exp (-(n : ℤ))) : x = 0 := by
  by_contra hx
  have hz : exp (log (Valued.v x)) = Valued.v x := exp_log ((Valuation.ne_zero_iff _).mpr hx)
  generalize log (Valued.v x) = z at hz
  have h1 := h (1 - z).toNat
  rw [← hz, exp_le_exp] at h1
  have := Int.self_le_toNat (1 - z)
  omega

/-- A double family with `v(f(i, j)) ≤ e^{−(i+j)+c}` is summable. -/
theorem summable_prod_of_valuation_le {f : ℕ × ℕ → K⸨X⸩} (c : ℤ)
    (h : ∀ x, Valued.v (f x) ≤ exp (-((x.1 + x.2 : ℕ) : ℤ) + c)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : (Set.Iic (D + c).toNat ×ˢ Set.Iic (D + c).toNat : Set (ℕ × ℕ)).Finite :=
    (Set.finite_Iic _).prod (Set.finite_Iic _)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hx
  refine (h x).trans (exp_le_exp.mpr ?_)
  have := Int.self_le_toNat (D + c)
  push_cast
  omega

/-- Regrouping a double sum along `k = i + c·j`. -/
theorem hasSum_regroup {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    [RegularSpace α] (c : ℕ) (hc : 0 < c) {f : ℕ × ℕ → α} {a : α} (hf : HasSum f a) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k / c + 1), f (k - c * j, j)) a := by
  set F' : ℕ × ℕ → α := fun y ↦ if c * y.2 ≤ y.1 then f (y.1 - c * y.2, y.2) else 0
    with hF'
  set ψ : ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1 + c * x.2, x.2) with hψ
  have hinj : Function.Injective ψ := fun x y h ↦ by
    simp only [hψ, Prod.mk.injEq] at h
    exact Prod.ext (by rw [h.2] at h; omega) h.2
  have hzero : ∀ y ∉ Set.range ψ, F' y = 0 := fun y hy ↦ by
    simp only [hF']
    split_ifs with h
    · exact absurd ⟨(y.1 - c * y.2, y.2), by simp only [hψ]; ext <;> simp; omega⟩ hy
    · rfl
  have hc' : F' ∘ ψ = f := funext fun x ↦ by
    simp only [Function.comp_apply, hF', hψ, show c * x.2 ≤ x.1 + c * x.2 by omega, ↓reduceIte,
      Nat.add_sub_cancel]
  have h1 : HasSum F' a := (hinj.hasSum_iff hzero).mp (hc' ▸ hf)
  refine h1.prod_fiberwise fun k ↦ ?_
  have hk : ∀ j, c * j ≤ k ↔ j < k / c + 1 := fun j ↦ by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hc, mul_comm]
  convert hasSum_sum_of_ne_finset_zero (s := Finset.range (k / c + 1)) (f := fun j ↦ F' (k, j))
    fun j hj ↦ ?_ using 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range, ← hk] at hj
    rw [hF']
    dsimp only
    simp only [hj, ↓reduceIte]
  · simp only [Finset.mem_range, ← hk] at hj
    rw [hF']
    dsimp only
    simp only [hj, ↓reduceIte]
  · infer_instance

/-- The Cauchy product of `Σ_k a_k T^k` (with `v(a_k) ≤ e^{−k}`, `v(T) ≤ 1`) and a series `Σ u_n`
with `v(u_n) ≤ e^{−n+c}`. -/
theorem hasSum_cauchy_mul_pow {a u : ℕ → K⸨X⸩} {T A B : K⸨X⸩} (hT : Valued.v T ≤ 1)
    (ha : ∀ k, Valued.v (a k) ≤ exp (-(k : ℤ))) {c : ℕ}
    (hu : ∀ n, Valued.v (u n) ≤ exp (-(n : ℤ) + (c : ℤ)))
    (hA : HasSum (fun k ↦ a k * T ^ k) A) (hB : HasSum u B) :
    HasSum (fun N ↦ ∑ b ∈ Finset.range (N + 1), a (N - b) * T ^ (N - b) * u b) (A * B) := by
  have hs : Summable fun x : ℕ × ℕ ↦ a x.1 * T ^ x.1 * u x.2 :=
    summable_prod_of_valuation_le c fun x ↦ by
      rw [map_mul, map_mul, map_pow]
      calc _ ≤ exp (-(x.1 : ℤ)) * 1 ^ x.1 * exp (-(x.2 : ℤ) + (c : ℤ)) := by
            gcongr
            · exact ha x.1
            · exact hu x.2
        _ = _ := by rw [one_pow, mul_one, ← exp_add]; push_cast; ring_nf
  have h := hasSum_regroup 1 one_pos (hA.mul hB hs)
  simpa only [Nat.div_one, one_mul] using h

/-- Taylor coefficients in `T` are unique: if `Σ a_N T^N` and `Σ b_N T^N` have the same sum at
every `T` with `v(T) ≤ 1`, then `a = b`. -/
theorem eq_of_hasSum_mul_pow {a b : ℕ → K⸨X⸩} {F : K⸨X⸩ → K⸨X⸩}
    (ha : ∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ a N * T ^ N) (F T))
    (hb : ∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ b N * T ^ N) (F T)) : a = b := by
  set g := fun N ↦ a N - b N with hg
  have h : ∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun N ↦ g N * T ^ N) 0 := fun T hT ↦ by
    have := (ha T hT).sub (hb T hT)
    rw [sub_self] at this
    exact this.congr_fun fun N ↦ by simp only [hg]; ring
  -- a uniform bound `v(g_N) ≤ e^M`
  have ht : Tendsto g atTop (nhds 0) := by
    have := (h 1 (by simp)).summable.tendsto_atTop_zero
    simpa using this
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (ht ((Valued.isOpen_integer K⸨X⸩).mem_nhds (by simp)))
  choose m hm using fun N ↦ exists_valuation_le_exp (g N)
  set M := ∑ N ∈ Finset.range L, m N with hM
  have hbd : ∀ N, Valued.v (g N) ≤ exp (M : ℤ) := fun N ↦ by
    by_cases hN : N < L
    · refine (hm N).trans (exp_le_exp.mpr ?_)
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hN)
    · have h1 : Valued.v (g N) ≤ 1 := (Valuation.mem_integer_iff _ _).mp (hL N (by omega))
      refine h1.trans ?_
      rw [← exp_zero, exp_le_exp]; positivity
  -- the first nonzero coefficient
  classical
  by_contra hne
  have hex : ∃ N, g N ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (funext fun N ↦ sub_eq_zero.mp (h0 N))
  set N0 := Nat.find hex
  have hN0 : g N0 ≠ 0 := Nat.find_spec hex
  have hlt : ∀ N < N0, g N = 0 := fun N hN ↦ by
    exact not_not.mp (Nat.find_min hex hN)
  set z := log (Valued.v (g N0))
  have hz : Valued.v (g N0) = exp z := (exp_log ((Valuation.ne_zero_iff _).mpr hN0)).symm
  set k := (M - z + 1).toNat
  have hk : (M : ℤ) - z + 1 ≤ k := Int.self_le_toNat _
  set Xk : K⸨X⸩ := (HahnSeries.single (1 : ℤ) (1 : K) : K⸨X⸩) ^ k
  have hT : Valued.v Xk ≤ 1 := by
    rw [valuation_X_pow, ← exp_zero, exp_le_exp]; omega
  have h2 := h _ hT
  rw [← hasSum_nat_add_iff' N0] at h2
  have hs0 : ∑ i ∈ Finset.range N0, g i * Xk ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hlt i (Finset.mem_range.mp hi), zero_mul]
  rw [hs0, sub_zero, ← hasSum_nat_add_iff' 1] at h2
  simp only [Finset.range_one, Finset.sum_singleton, zero_add] at h2
  have h3 := valuation_le_of_hasSum_exp h2.neg (M - k * (N0 + 1)) fun N ↦ by
    rw [Valuation.map_neg, map_mul, ← pow_mul, valuation_X_pow]
    calc _ ≤ exp (M : ℤ) * exp (-((k * (N + 1 + N0) : ℕ) : ℤ)) := by gcongr; exact hbd _
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]; push_cast
        nlinarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k), (Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  rw [zero_sub, neg_neg, map_mul, ← pow_mul, valuation_X_pow, hz, ← exp_add,
    exp_le_exp] at h3
  push_cast at h3
  nlinarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]

/-- `(Q^{−N}; Q)_b·(Q; Q)_M·Q^{N(N+1)/2} = (−1)^b Q^{M(M+1)/2}(Q; Q)_N` with `N = M + b`, for
any `Q ≠ 0` in a field. -/
theorem qPochhammer_zpow_neg_mul {F : Type*} [Field F] {Q : F} (hQ : Q ≠ 0) (b : ℕ) :
    ∀ M : ℕ, ((Q ^ (-((M + b : ℕ) : ℤ))); Q)_b * (Q; Q)_M * Q ^ ((M + b) * (M + b + 1) / 2) =
      (-1) ^ b * Q ^ (M * (M + 1) / 2) * (Q; Q)_(M + b) := by
  have htri : ∀ k : ℕ, (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := fun k ↦ by
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
  induction b with
  | zero => intro M; simp only [pow_zero, one_mul, add_zero, qPochhammer_zero]; ring
  | succ b ih =>
    intro M
    have h := ih (M + 1)
    rw [show M + 1 + b = M + (b + 1) by ring, htri M, qPochhammer_succ' (n := M)] at h
    rw [qPochhammer_succ', show M + (b + 1) = M + b + 1 by ring] at *
    have e : (Q ^ (-((M + b + 1 : ℕ) : ℤ))) * Q ^ b = (Q ^ (M + 1))⁻¹ := by
      rw [← zpow_natCast Q b, ← zpow_add₀ hQ, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
    rw [e]
    have hM : Q ^ (M + 1) ≠ 0 := pow_ne_zero _ hQ
    have e2 : (1 - (Q ^ (M + 1))⁻¹) = -(Q ^ (M + 1))⁻¹ * (1 - Q * Q ^ M) := by field_simp; ring
    rw [e2]
    have e3 : Q ^ (M * (M + 1) / 2 + (M + 1)) = Q ^ (M * (M + 1) / 2) * Q ^ (M + 1) :=
      pow_add _ _ _
    rw [e3] at h
    field_simp
    linear_combination (-1 : F) * h

end QSeries.Identities
