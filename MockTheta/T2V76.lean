module

public import MockTheta.Theorem72
public import QSeries.Identities.Theta
import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic

/-!
# v76 Theorem 73 (a, second statement, and c) and v60 Theorem 43

Base `t = Q` (a Laurent series with `v(Q) = exp(−d)`, `d > 0`, `V73.IsBase`), `q = t²`,
`Π = (−t; t²)∞`, `φ = Σ_{n∈ℤ} t^{n²}`, `ε = (1, 1, −1, −1)`, `ε′ = (1, −1, −1, 1)` (period 4).
For `I ∈ ℤ`:

* `𝔑(t^{2I+1}) = Σ_j (−1)ʲ t^{2j²+(2I+1)j}/(q;q)_j
  = (t^{−I²}/Π) Σ_m ε′_{I−m} t^{(I−m)(I−m−1)/2}/(q;q)_m`;
* `Θ^{(I)} = Σ_j (−1)ʲ t^{2j²+(2I+1)j} θ_{j+I}/(q;q)_j = (φ t^{−I²}/Π) Σ_m ε_{I−m}
  t^{(I−m)(I−m−1)/2}/(q;q)_m`, with `θ_k = Σ_{|n|≤k} t^{−n²}` (`k ≥ 0`), `θ_{−k−1} = −θ_k`.

The proof is not v76's (which compares Laurent coefficients of generating functions on an
annulus, through Lemma P45 (b), an Appell–Lerch sum as a theta quotient). Write
`c_k = t^{k²}θ_k` (or `t^{k²}` for `𝔑`), `j_n = (−1)ⁿ q^{n(n−1)/2}` and
`f_N = Σ_k c_k j_{N−k}`. Then:

1. `c_k − t^{2k−1}c_{k−1}` is constant (`2`, resp. `0`) and `c_{−k−1} = ∓t^{2k+1}c_k`; with
   `Σ_n j_n = 0` this gives `f_{N+2} = −t^{2N+1}f_N` and `f_1 = ±f_0`, so
   `f_N = f_0 ε_N t^{N(N−1)/2}` (resp. `ε′`);
2. `Σ_m j_{n−m}/(q;q)_m = (q;q)∞·[n ≤ 0](−1)ⁿq^{n(n−1)/2}/(q;q)_{−n}` (Euler), so by Fubini
   `(q;q)∞·t^{I²}Θ^{(I)} = Σ_m f_{I−m}/(q;q)_m`;
3. `f_0 = Σ_b (−1)ᵇt^{2b²+b} = ϑ` for `𝔑`; for `Θ`, `f_0 = (q;q)∞³/ϑ` from `I → ∞`
   (`t^{I²}Θ^{(I)} → 2(q;q)∞`, `Σ_N ε_N t^{N(N−1)/2} = 2ϑ`), as an equality of valuations;
4. `ϑ·Π = (q;q)∞` and `φ = (q;q)∞Π²` (Jacobi's triple product).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.T2

open V73

attribute [local instance] QSeries.Identities.nonarchimedeanRing_of_valued
  QSeries.Identities.strongNonarchimedeanRing_of_valued

variable {K : Type*} [Field K] {Q : K⸨X⸩} {d : ℤ}

/-! ## The weights -/

/-- `θ_k = Σ_{|n|≤k} Q^{−n²}` for `k ∈ ℕ`. -/
def t2v_θn (Q : K⸨X⸩) (k : ℕ) : K⸨X⸩ := ∑ n ∈ Icc (-(k : ℤ)) k, Q ^ (-(n ^ 2))

/-- `θ_k` for `k ∈ ℤ`: `θ_{−k−1} = −θ_k`. -/
def t2v_θ (Q : K⸨X⸩) (k : ℤ) : K⸨X⸩ := if 0 ≤ k then t2v_θn Q k.toNat else -t2v_θn Q (-k - 1).toNat

/-- `c_k = Q^{k²}θ_k`. -/
def t2v_c (Q : K⸨X⸩) (k : ℤ) : K⸨X⸩ := Q ^ (k ^ 2) * t2v_θ Q k

/-- `c′_k = Q^{k²}`. -/
def t2v_c' (Q : K⸨X⸩) (k : ℤ) : K⸨X⸩ := Q ^ (k ^ 2)

/-- `j_n = (−1)ⁿQ^{n(n−1)}` (`= (−1)ⁿq^{n(n−1)/2}`, `q = Q²`). -/
def t2v_j (Q : K⸨X⸩) (n : ℤ) : K⸨X⸩ := (-1) ^ n * Q ^ (n * (n - 1))

/-- `f_N = Σ_k c_k j_{N−k}`. -/
def t2v_f (Q : K⸨X⸩) (c : ℤ → K⸨X⸩) (N : ℤ) : K⸨X⸩ := ∑' k : ℤ, c k * t2v_j Q (N - k)

lemma t2v_θn_succ (k : ℕ) : t2v_θn Q (k + 1) = t2v_θn Q k + 2 * Q ^ (-(((k : ℤ) + 1) ^ 2)) := by
  have e : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
      insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
    ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
  rw [t2v_θn, e, sum_insert (by simp; omega), sum_insert (by simp), t2v_θn, neg_sq]
  ring

lemma t2v_θ_sub (k : ℤ) : t2v_θ Q k - t2v_θ Q (k - 1) = 2 * Q ^ (-(k ^ 2)) := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    simp only [t2v_θ, show ¬ (0 ≤ -((m : ℤ) + 1)) by omega,
      show ¬ (0 ≤ -((m : ℤ) + 1) - 1) by omega,
      ite_false, show -(-((m : ℤ) + 1)) - 1 = m by ring,
      show -(-((m : ℤ) + 1) - 1) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      t2v_θn_succ, neg_sq]
    ring
  · simp [t2v_θ, t2v_θn]; ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have e1 : t2v_θ Q ((m : ℤ) + 1) = t2v_θn Q (m + 1) := by
      simp only [t2v_θ, show (0 : ℤ) ≤ m + 1 by omega, ↓reduceIte]; congr 1
    have e2 : t2v_θ Q ((m : ℤ) + 1 - 1) = t2v_θn Q m := by
      simp only [t2v_θ, show (0 : ℤ) ≤ m + 1 - 1 by omega, ↓reduceIte]; congr 1; omega
    rw [e1, e2, t2v_θn_succ]; ring

lemma t2v_θ_refl (k : ℤ) : t2v_θ Q (-k - 1) = -t2v_θ Q k := by
  rcases le_or_gt 0 k with h | h
  · simp only [t2v_θ, show ¬ (0 ≤ -k - 1) by omega, h, ↓reduceIte, show -(-k - 1) - 1 = k by ring]
  · simp only [t2v_θ, show 0 ≤ -k - 1 by omega, show ¬ (0 ≤ k) by omega, ↓reduceIte, neg_neg]

variable (hB : IsBase Q d)
include hB

lemma t2v_c_sub (k : ℤ) : t2v_c Q k - Q ^ (2 * k - 1) * t2v_c Q (k - 1) = 2 := by
  have hne := hB.ne_zero
  have h := t2v_θ_sub (Q := Q) k
  simp only [t2v_c]
  rw [← mul_assoc, ← zpow_add₀ hne, show 2 * k - 1 + (k - 1) ^ 2 = k ^ 2 by ring]
  rw [← mul_sub, h, mul_left_comm, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, mul_one]

lemma t2v_c_refl (k : ℤ) : t2v_c Q (-k - 1) = -(Q ^ (2 * k + 1) * t2v_c Q k) := by
  simp only [t2v_c, t2v_θ_refl, ← mul_assoc, ← zpow_add₀ hB.ne_zero]
  rw [show 2 * k + 1 + k ^ 2 = (-k - 1) ^ 2 by ring]; ring

lemma t2v_c'_sub (k : ℤ) : t2v_c' Q k - Q ^ (2 * k - 1) * t2v_c' Q (k - 1) = 0 := by
  simp only [t2v_c', ← zpow_add₀ hB.ne_zero]
  rw [show 2 * k - 1 + (k - 1) ^ 2 = k ^ 2 by ring, sub_self]

lemma t2v_c'_refl (k : ℤ) : t2v_c' Q (-k - 1) = Q ^ (2 * k + 1) * t2v_c' Q k := by
  simp only [t2v_c', ← zpow_add₀ hB.ne_zero]
  rw [show 2 * k + 1 + k ^ 2 = (-k - 1) ^ 2 by ring]

/-! ## Summability -/

omit hB in
/-- A family whose valuations are at most `exp(−d·g)`, `g → ∞`, is summable. -/
lemma t2v_summable {ι : Type*} {f : ι → K⸨X⸩} (hd : 0 < d) (g : ι → ℤ)
    (hg : Tendsto g cofinite atTop) (hf : ∀ x, Valued.v (f x) ≤ exp (-(d * g x))) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [hg.eventually_ge_atTop (max D 0)] with x hx
  refine (hf x).trans (exp_le_exp.mpr ?_)
  have : D ≤ g x := le_trans (le_max_left _ _) hx
  have : 0 ≤ g x := le_trans (le_max_right _ _) hx
  nlinarith

omit hB in
lemma t2v_tendsto_of_ge {g : ℤ → ℤ} (C : ℤ) (h : ∀ k, |k| - C ≤ g k) :
    Tendsto g cofinite atTop := by
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · refine tendsto_atTop_mono (fun k ↦ (show -k - C ≤ |k| - C by
      linarith [neg_le_abs k]).trans (h k)) ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop
  · refine tendsto_atTop_mono (fun k ↦ (show k - C ≤ |k| - C by
      linarith [le_abs_self k]).trans (h k)) ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_id

omit hB in
lemma t2v_v_sign (n : ℤ) : Valued.v ((-1 : K⸨X⸩) ^ n) = 1 := by
  rw [map_zpow₀, Valuation.map_neg, map_one, one_zpow]

lemma t2v_v_j (n : ℤ) : Valued.v (t2v_j Q n) = exp (-(d * (n * (n - 1)))) := by
  rw [t2v_j, map_mul, t2v_v_sign, one_mul, hB.v_zpow]

omit hB in
/-- The growth condition on the weights `c`. -/
def t2v_Bd (d : ℤ) (c : ℤ → K⸨X⸩) : Prop :=
  ∀ k, Valued.v (c k) ≤ exp (-(d * max 0 (-2 * k - 1)))

lemma t2v_summable_f {c : ℤ → K⸨X⸩} (hc : t2v_Bd d c) (N : ℤ) :
    Summable fun k ↦ c k * t2v_j Q (N - k) := by
  refine t2v_summable hB.1 (fun k ↦ (N - k) * (N - k - 1))
    (t2v_tendsto_of_ge (|N| + 1) fun k ↦ ?_) fun k ↦ ?_
  · have h1 : |k| ≤ |N - k| + |N| := by
      have := abs_sub (N - k) N; rw [show N - k - N = -k by ring, abs_neg] at this; linarith
    rcases le_or_gt (N - k) 0 with h | h
    · rw [abs_of_nonpos h] at h1; nlinarith
    · rw [abs_of_pos h] at h1; nlinarith
  · rw [map_mul, t2v_v_j hB]
    calc Valued.v (c k) * exp (-(d * ((N - k) * (N - k - 1))))
        ≤ 1 * exp (-(d * ((N - k) * (N - k - 1)))) := by
          gcongr
          exact (hc k).trans (exp_le_one_iff.mpr (by nlinarith [hB.1, le_max_left 0 (-2 * k - 1)]))
      _ = _ := one_mul _

lemma t2v_summable_j : Summable fun n ↦ t2v_j Q n := by
  refine t2v_summable hB.1 (fun n ↦ n * (n - 1)) (t2v_tendsto_of_ge 1 fun k ↦ ?_)
    fun n ↦ (t2v_v_j hB n).le
  rcases le_or_gt k 0 with h | h
  · rw [abs_of_nonpos h]; nlinarith
  · rw [abs_of_pos h]; nlinarith

/-! ## The sums `f_N` -/

omit hB in
lemma t2v_j_refl (n : ℤ) : t2v_j Q (1 - n) = -t2v_j Q n := by
  simp only [t2v_j]
  rw [show (1 - n) * (1 - n - 1) = n * (n - 1) by ring]
  rcases Int.even_or_odd n with h | h
  · have h' : Odd (1 - n) := by obtain ⟨m, hm⟩ := h; exact ⟨-m, by omega⟩
    rw [h.neg_one_zpow, h'.neg_one_zpow]; ring
  · have h' : Even (1 - n) := by obtain ⟨m, hm⟩ := h; exact ⟨-m, by omega⟩
    rw [h.neg_one_zpow, h'.neg_one_zpow]; ring

lemma t2v_j_shift (M k : ℤ) :
    Q ^ (2 * k + 1) * t2v_j Q (M - 1 - k) = -(Q ^ (2 * M - 3) * t2v_j Q (M - 2 - k)) := by
  have hne := hB.ne_zero
  have e : Q ^ (2 * k + 1) * Q ^ ((M - 2 - k + 1) * (M - 2 - k + 1 - 1)) =
      Q ^ (2 * M - 3) * Q ^ ((M - 2 - k) * (M - 2 - k - 1)) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1; ring
  simp only [t2v_j]
  rw [show M - 1 - k = M - 2 - k + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0)]
  linear_combination (-(-1 : K⸨X⸩) ^ (M - 2 - k)) * e

lemma t2v_tsum_j : ∑' n, t2v_j Q n = 0 := by
  have hs := t2v_summable_j hB
  have h1 : HasSum (fun n : ℕ ↦ t2v_j Q n) (∑' n : ℕ, t2v_j Q ((n : ℤ) + 2)) := by
    have := ((hs.comp_injective Nat.cast_injective).comp_injective
      (add_left_injective 2)).hasSum
    rw [← hasSum_nat_add_iff' 2]
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] at this
    simpa [sum_range_succ, t2v_j] using this
  have h2 : HasSum (fun n : ℕ ↦ t2v_j Q (-((n : ℤ) + 1))) (-∑' n : ℕ, t2v_j Q ((n : ℤ) + 2)) := by
    have := ((hs.comp_injective Nat.cast_injective).comp_injective
      (add_left_injective 2)).hasSum.neg
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] at this
    convert this using 2 with n
    rw [← t2v_j_refl, show 1 - ((n : ℤ) + 2) = -((n : ℤ) + 1) by ring]
  simpa using (h1.of_nat_of_neg_add_one h2).tsum_eq

/-- `f_N = −Q^{2N−3} f_{N−2}` when `c_k − Q^{2k−1}c_{k−1}` is constant. -/
lemma t2v_f_rec {c : ℤ → K⸨X⸩} (hc : t2v_Bd d c) (γ : K⸨X⸩)
    (hs : ∀ k, c k - Q ^ (2 * k - 1) * c (k - 1) = γ) (N : ℤ) :
    t2v_f Q c N = -(Q ^ (2 * N - 3) * t2v_f Q c (N - 2)) := by
  have hj : Summable fun k ↦ γ * t2v_j Q (N - k) :=
    ((t2v_summable_j hB).comp_injective (Equiv.subLeft N).injective).mul_left γ
  have hγ : ∑' k, γ * t2v_j Q (N - k) = 0 := by
    rw [tsum_mul_left]
    have := (Equiv.subLeft N).tsum_eq (fun n ↦ t2v_j Q n)
    simp only [Equiv.subLeft_apply] at this
    rw [this, t2v_tsum_j hB, mul_zero]
  have h1 : t2v_f Q c N = ∑' k, Q ^ (2 * k - 1) * c (k - 1) * t2v_j Q (N - k) := by
    have := (t2v_summable_f hB hc N).tsum_sub hj
    rw [hγ, sub_zero] at this
    rw [t2v_f, ← this]
    exact tsum_congr fun k ↦ by rw [← hs k]; ring
  rw [h1, ← (Equiv.addRight 1).tsum_eq]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [t2v_f, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have := t2v_j_shift hB N k
  rw [show N - (k + 1) = N - 1 - k by ring, show N - 2 - k = N - 2 - k by ring] at *
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by ring]
  linear_combination c k * this

/-- `f_N = σ Q^{−2N−1} f_{−N−1}` when `c_{−k−1} = σ Q^{2k+1} c_k`. -/
lemma t2v_f_refl {c : ℤ → K⸨X⸩} (σ : K⸨X⸩) (hr : ∀ k, c (-k - 1) = σ * (Q ^ (2 * k + 1) * c k))
    (N : ℤ) : t2v_f Q c N = σ * Q ^ (-2 * N - 1) * t2v_f Q c (-N - 1) := by
  rw [t2v_f, ← (Equiv.subLeft (-1)).tsum_eq]
  simp only [Equiv.subLeft_apply]
  rw [t2v_f, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have h1 := t2v_j_shift hB (1 - N) k
  have h2 := t2v_j_refl (Q := Q) (-N - k)
  rw [show -1 - k = -k - 1 by ring, hr k, show N - (-k - 1) = 1 - (-N - k) by ring, h2]
  rw [show 1 - N - 1 - k = -N - k by ring, show 1 - N - 2 - k = -N - 1 - k by ring,
    show 2 * (1 - N) - 3 = -2 * N - 1 by ring] at h1
  linear_combination (-σ * c k) * h1

/-! ## The signs `ε`, `ε′` -/

/-- `ε = (1, 1, −1, −1)` (period 4). -/
def t2v_ε (N : ℤ) : K⸨X⸩ := if N % 4 = 0 ∨ N % 4 = 1 then 1 else -1

/-- `ε′ = (1, −1, −1, 1)` (period 4). -/
def t2v_ε' (N : ℤ) : K⸨X⸩ := if N % 4 = 0 ∨ N % 4 = 3 then 1 else -1

omit hB in
lemma t2v_ε_add_two (N : ℤ) : t2v_ε (K := K) (N + 2) = -t2v_ε N := by
  unfold t2v_ε; split_ifs <;> first | omega | simp

omit hB in
lemma t2v_ε'_add_two (N : ℤ) : t2v_ε' (K := K) (N + 2) = -t2v_ε' N := by
  unfold t2v_ε'; split_ifs <;> first | omega | simp

lemma t2v_rec_zero (E : ℤ → K⸨X⸩) (h : ∀ N, E (N + 2) = -(Q ^ (2 * N + 1) * E N))
    (h0 : E 0 = 0) (h1 : E 1 = 0) (N : ℤ) : E N = 0 := by
  have hne := hB.ne_zero
  have hup : ∀ n : ℕ, E n = 0 ∧ E (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = n + 2 by push_cast; ring, h, ih.1, mul_zero, neg_zero]
  have hdn : ∀ n : ℕ, E (-n) = 0 ∧ E (-n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      push_cast
      rw [show -((n : ℤ) + 1) + 1 = -n by ring]
      refine ⟨?_, ih.1⟩
      have := h (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 2 = -n + 1 by ring, ih.2, eq_comm, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (zpow_ne_zero _ hne)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · exact (hup n).1
  · exact (hdn n).1

/-- `e_N = ε_N Q^{N(N−1)/2}` for a sign sequence `ε`. -/
def t2v_e (Q : K⸨X⸩) (ε : ℤ → K⸨X⸩) (N : ℤ) : K⸨X⸩ := ε N * Q ^ V76.tri N

lemma t2v_e_add_two {ε : ℤ → K⸨X⸩} (hε : ∀ N, ε (N + 2) = -ε N) (N : ℤ) :
    t2v_e Q ε (N + 2) = -(Q ^ (2 * N + 1) * t2v_e Q ε N) := by
  have ht : V76.tri (N + 2) = V76.tri N + (2 * N + 1) := by
    rw [show N + 2 = N + 1 + 1 by ring, V76.tri_succ, V76.tri_succ]; ring
  simp only [t2v_e, hε, ht, zpow_add₀ hB.ne_zero]
  ring

/-- `f_N = f_0 e_N` once `f` has the recurrence and `f_1 = ε_1 f_0`. -/
lemma t2v_f_eq {f ε : ℤ → K⸨X⸩} (hε : ∀ N, ε (N + 2) = -ε N) (hε0 : ε 0 = 1)
    (hf : ∀ N, f (N + 2) = -(Q ^ (2 * N + 1) * f N)) (hf1 : f 1 = ε 1 * f 0) (N : ℤ) :
    f N = f 0 * t2v_e Q ε N := by
  have := t2v_rec_zero hB (fun N ↦ f N - f 0 * t2v_e Q ε N) (fun N ↦ by
    simp only [hf, t2v_e_add_two hB hε]; ring) (by simp [t2v_e, hε0, V76.tri])
    (by simp [t2v_e, hf1, V76.tri]; ring) N
  exact sub_eq_zero.mp this

/-! ## Euler's sums `Σ_m j_{n−m}/(q;q)_m` and the inversion -/

lemma t2v_hB2 : IsBase (Q ^ 2) (2 * d) :=
  ⟨by linarith [hB.1], by rw [map_pow, hB.2, ← exp_nsmul]; congr 1; simp⟩

omit hB in
lemma t2v_bInv {x : K⸨X⸩} (hx : x ≠ 0) : bInv x = x⁻¹ := by
  rw [(isUnit_iff_ne_zero.mpr hx).bInv_eq_inv_unit]; simp

omit hB in
lemma t2v_sign_sub (n m : ℤ) : (-1 : K⸨X⸩) ^ (n - m) = (-1) ^ n * (-1) ^ m := by
  rw [zpow_sub₀ (by norm_num)]
  rcases Int.even_or_odd m with h | h <;> simp [h.neg_one_zpow, div_neg]

/-- `j_{n−k} = j_n·(−a)^k q^{C(k,2)}` with `a = Q^{2−2n}`, `q = Q²`. -/
lemma t2v_j_sub (n : ℤ) (k : ℕ) : t2v_j Q (n - k) =
    t2v_j Q n * ((-Q ^ (2 - 2 * n)) ^ k * (Q ^ 2) ^ k.choose 2) := by
  have hne := hB.ne_zero
  have hc := choose_two_cast k
  rw [neg_pow, ← zpow_natCast (Q ^ (2 - 2 * n)), ← zpow_mul, ← pow_mul,
    ← zpow_natCast Q (2 * _), ← zpow_natCast (-1 : K⸨X⸩) k]
  simp only [t2v_j, t2v_sign_sub]
  have e : Q ^ ((n - k) * (n - k - 1)) =
      Q ^ (n * (n - 1)) * (Q ^ ((2 - 2 * n) * (k : ℤ)) * Q ^ (((2 * k.choose 2 : ℕ) : ℤ))) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1; push_cast; nlinarith
  rw [e]; ring

/-- `Σ_m j_{n−m}/(q;q)_m = j_n·(Q^{2−2n}; Q²)∞` (Euler). -/
lemma t2v_hasSum_S (n : ℤ) : HasSum (fun m : ℕ ↦ t2v_j Q (n - m) / (Q ^ 2; Q ^ 2)_m)
    (t2v_j Q n * (Q ^ (2 - 2 * n); Q ^ 2)_∞) := by
  have h := (hasSum_qPochhammerInf (Q ^ (2 - 2 * n)) (t2v_hB2 hB).isTopNil).mul_left (t2v_j Q n)
  convert h using 2 with m
  rw [qPochhammerInfInner, t2v_bInv ((t2v_hB2 hB).poch_ne_zero m), t2v_j_sub hB]
  ring

lemma t2v_E_pos (n : ℕ) : (Q ^ (2 - 2 * ((n : ℤ) + 1)); Q ^ 2)_∞ = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (n + 1) (t2v_hB2 hB).isTopNil,
    qPochhammer_succ']
  have : Q ^ (2 - 2 * ((n : ℤ) + 1)) * (Q ^ 2) ^ n = 1 := by
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hB.ne_zero]
    rw [show 2 - 2 * ((n : ℤ) + 1) + ((2 : ℕ) : ℤ) * (n : ℤ) = 0 by push_cast; ring, zpow_zero]
  rw [this, sub_self, mul_zero, zero_mul]

lemma t2v_E_neg (p : ℕ) : (Q ^ 2; Q ^ 2)_p * (Q ^ (2 - 2 * (-(p : ℤ))); Q ^ 2)_∞ =
    (Q ^ 2; Q ^ 2)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf p (t2v_hB2 hB).isTopNil (a := Q ^ 2)]
  congr 2
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hB.ne_zero]
  congr 1; push_cast; ring

/-- The weights `w_p = j_{−p}/(q;q)_p = (−1)^p q^{p(p+1)/2}/(q;q)_p`. -/
def t2v_w (Q : K⸨X⸩) (p : ℕ) : K⸨X⸩ := t2v_j Q (-(p : ℤ)) / (Q ^ 2; Q ^ 2)_p

/-- `a_I = Σ_j w_j c_{I+j}`. -/
def t2v_a (Q : K⸨X⸩) (c : ℤ → K⸨X⸩) (I : ℤ) : K⸨X⸩ := ∑' p : ℕ, t2v_w Q p * c (I + p)

omit hB in
lemma t2v_tendsto_box (I : ℤ) :
    Tendsto (fun x : ℕ × ℤ ↦ max 0 (-2 * x.2 - 1) + (I - x.1 - x.2) * (I - x.1 - x.2 - 1))
      cofinite atTop := by
  rw [tendsto_atTop]
  intro D
  have hfin :
      ((Set.Iic (|I| + 2 * |D| + 2).toNat) ×ˢ (Set.Icc (-|D| - 1) (|I| + |D| + 2))).Finite :=
    (Set.finite_Iic _).prod (Set.finite_Icc _ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  by_contra hlt
  push Not at hlt
  apply hx
  obtain ⟨m, k⟩ := x
  simp only at hlt
  have hD := le_abs_self D
  have hI := le_abs_self I
  have hI' := neg_abs_le I
  have h1 : 0 ≤ (I - m - k) * (I - m - k - 1) := by
    rcases le_or_gt (I - m - k) 0 with h | h <;> nlinarith
  have h2 := le_max_left 0 (-2 * k - 1)
  have h3 := le_max_right 0 (-2 * k - 1)
  have hn : |I - m - k| ≤ |D| + 1 := by
    rcases le_or_gt (I - m - k) 0 with h | h
    · rw [abs_of_nonpos h]; nlinarith
    · rw [abs_of_pos h]; nlinarith
  have hn1 := le_abs_self (I - m - k)
  have hn2 := neg_abs_le (I - m - k)
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
  refine ⟨?_, ?_, ?_⟩
  · have : (m : ℤ) ≤ |I| + 2 * |D| + 2 := by omega
    omega
  · omega
  · omega

/-- **Inversion**: `(q;q)∞·a_I = Σ_m f_{I−m}/(q;q)_m`. -/
lemma t2v_inv {c : ℤ → K⸨X⸩} (hc : t2v_Bd d c) (I : ℤ) :
    (Q ^ 2; Q ^ 2)_∞ * t2v_a Q c I = ∑' m : ℕ, t2v_f Q c (I - m) / (Q ^ 2; Q ^ 2)_m := by
  have hB2 := t2v_hB2 hB
  set F : ℕ → ℤ → K⸨X⸩ := fun m k ↦ c k * t2v_j Q (I - m - k) / (Q ^ 2; Q ^ 2)_m with hF
  have hs : Summable (uncurry F) := by
    refine t2v_summable hB.1 _ (t2v_tendsto_box I) fun x ↦ ?_
    obtain ⟨m, k⟩ := x
    simp only [uncurry, hF, map_div₀, map_mul, t2v_v_j hB, hB2.v_poch, div_one]
    calc Valued.v (c k) * exp (-(d * ((I - m - k) * (I - m - k - 1))))
        ≤ exp (-(d * max 0 (-2 * k - 1))) * exp (-(d * ((I - m - k) * (I - m - k - 1)))) := by
          gcongr; exact hc k
      _ = _ := by rw [← exp_add]; congr 1; ring
  have h1 : ∀ m : ℕ, t2v_f Q c (I - m) / (Q ^ 2; Q ^ 2)_m = ∑' k, F m k := fun m ↦ by
    rw [t2v_f, div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by simp only [hF]; ring_nf
  simp_rw [h1]
  rw [← hs.tsum_comm]
  have h2 : ∀ k : ℤ, ∑' m : ℕ, F m k =
      c k * (t2v_j Q (I - k) * (Q ^ (2 - 2 * (I - k)); Q ^ 2)_∞) := fun k ↦ by
    rw [← (t2v_hasSum_S hB (I - k)).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp only [hF, show I - m - k = I - k - m by ring]; ring
  simp_rw [h2]
  have hsupp : support (fun k ↦ c k * (t2v_j Q (I - k) * (Q ^ (2 - 2 * (I - k)); Q ^ 2)_∞)) ⊆
      Set.range (fun p : ℕ ↦ I + p) := by
    intro k hk
    by_contra hk'
    apply hk
    obtain ⟨n, hn⟩ : ∃ n : ℕ, I - k = n + 1 := ⟨(I - k - 1).toNat, by
      by_contra h; exact hk' ⟨(k - I).toNat, by simp; omega⟩⟩
    simp only [hn, t2v_E_pos hB, mul_zero]
  rw [← (show Injective (fun p : ℕ ↦ I + p) from fun a b h ↦ by simpa using h).tsum_eq hsupp,
    t2v_a, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have e := t2v_E_neg hB p
  have hp := hB2.poch_ne_zero p
  simp only [show I - (I + p) = -(p : ℤ) by ring, t2v_w]
  rw [← e]
  field_simp

/-! ## The two weight sequences -/

lemma t2v_v_θn (k : ℕ) : Valued.v (t2v_θn Q k) ≤ exp (d * k ^ 2) := by
  refine Valuation.map_sum_le _ fun n hn ↦ ?_
  rw [hB.v_zpow, exp_le_exp]
  have h := mem_Icc.1 hn
  have : n ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith
  nlinarith [hB.1]

lemma t2v_Bd_c : t2v_Bd d (t2v_c Q) := by
  have h0 : ∀ k : ℕ, Valued.v (t2v_c Q k) ≤ 1 := fun k ↦ by
    simp only [t2v_c, t2v_θ, show (0 : ℤ) ≤ k by omega, ↓reduceIte, Int.toNat_natCast, map_mul,
      hB.v_zpow]
    calc exp (-(d * (k : ℤ) ^ 2)) * Valued.v (t2v_θn Q k)
        ≤ exp (-(d * (k : ℤ) ^ 2)) * exp (d * k ^ 2) := by gcongr; exact t2v_v_θn hB k
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  intro k
  rcases le_or_gt 0 k with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
    rw [show max 0 (-2 * (m : ℤ) - 1) = 0 by omega, mul_zero, neg_zero, exp_zero]
    exact h0 m
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    rw [t2v_c_refl hB, Valuation.map_neg, map_mul, hB.v_zpow,
      show max 0 (-2 * (-(m : ℤ) - 1) - 1) = 2 * m + 1 by omega]
    calc exp (-(d * (2 * m + 1))) * Valued.v (t2v_c Q m) ≤ exp (-(d * (2 * m + 1))) * 1 := by
          gcongr; exact h0 m
      _ = _ := mul_one _

lemma t2v_Bd_c' : t2v_Bd d (t2v_c' Q) := fun k ↦ by
  rw [t2v_c', hB.v_zpow, exp_le_exp]
  have : max 0 (-2 * k - 1) ≤ k ^ 2 := max_le (by positivity) (by nlinarith [sq_nonneg (k + 1)])
  nlinarith [hB.1]

lemma t2v_rec_of {c : ℤ → K⸨X⸩} (hc : t2v_Bd d c) (γ : K⸨X⸩)
    (hs : ∀ k, c k - Q ^ (2 * k - 1) * c (k - 1) = γ) (N : ℤ) :
    t2v_f Q c (N + 2) = -(Q ^ (2 * N + 1) * t2v_f Q c N) := by
  rw [t2v_f_rec hB hc γ hs, show 2 * (N + 2) - 3 = 2 * N + 1 by ring, add_sub_cancel_right]

/-- `f_N = f_0 ε_N Q^{N(N−1)/2}` for the weights `c_k = Q^{k²}θ_k`. -/
lemma t2v_f_c (N : ℤ) : t2v_f Q (t2v_c Q) N = t2v_f Q (t2v_c Q) 0 * t2v_e Q t2v_ε N := by
  have hc := t2v_Bd_c hB
  have hne := hB.ne_zero
  refine t2v_f_eq hB (t2v_ε_add_two) (by simp [t2v_ε]) (t2v_rec_of hB hc 2 (t2v_c_sub hB)) ?_ N
  have h1 := t2v_f_rec hB hc 2 (t2v_c_sub hB) 1
  have h0 := t2v_f_refl hB (c := t2v_c Q) (-1) (fun k ↦ by rw [t2v_c_refl hB]; ring) 0
  rw [show (1 : ℤ) - 2 = -0 - 1 by ring] at h1
  simp only [show (t2v_ε 1 : K⸨X⸩) = 1 by simp [t2v_ε], one_mul]
  rw [h1, h0]
  norm_num

/-- `f′_N = f′_0 ε′_N Q^{N(N−1)/2}` for the weights `c′_k = Q^{k²}`. -/
lemma t2v_f_c' (N : ℤ) : t2v_f Q (t2v_c' Q) N = t2v_f Q (t2v_c' Q) 0 * t2v_e Q t2v_ε' N := by
  have hc := t2v_Bd_c' hB
  refine t2v_f_eq hB (t2v_ε'_add_two) (by simp [t2v_ε']) (t2v_rec_of hB hc 0 (t2v_c'_sub hB)) ?_ N
  have h1 := t2v_f_rec hB hc 0 (t2v_c'_sub hB) 1
  have h0 := t2v_f_refl hB (c := t2v_c' Q) 1 (fun k ↦ by rw [t2v_c'_refl hB]; ring) 0
  rw [show (1 : ℤ) - 2 = -0 - 1 by ring] at h1
  simp only [show (t2v_ε' 1 : K⸨X⸩) = -1 by simp [t2v_ε']]
  rw [h1, h0]
  norm_num

/-- `a_I = (f_0/(q;q)∞)·Σ_m e_{I−m}/(q;q)_m`. -/
lemma t2v_a_eq {c ε : ℤ → K⸨X⸩} (hc : t2v_Bd d c)
    (hf : ∀ N, t2v_f Q c N = t2v_f Q c 0 * t2v_e Q ε N) (I : ℤ) :
    t2v_a Q c I = t2v_f Q c 0 / (Q ^ 2; Q ^ 2)_∞ *
      ∑' m : ℕ, t2v_e Q ε (I - m) / (Q ^ 2; Q ^ 2)_m := by
  have hP : (Q ^ 2; Q ^ 2)_∞ ≠ 0 :=
    (isUnit_qPochhammerInf (t2v_hB2 hB).isTopNil (t2v_hB2 hB).isTopNil).ne_zero
  have h := t2v_inv hB hc I
  have h' : ∑' m : ℕ, t2v_f Q c (I - m) / (Q ^ 2; Q ^ 2)_m =
      t2v_f Q c 0 * ∑' m : ℕ, t2v_e Q ε (I - m) / (Q ^ 2; Q ^ 2)_m := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [hf (I - m)]; ring
  rw [h'] at h
  field_simp
  linear_combination h

/-! ## The constants: `ϑ·Π = (q;q)∞` and `φ = (q;q)∞·Π²` -/

/-- `ϑ = Σ_b (−1)ᵇ Q^{2b²+b}`. -/
def t2v_ϑ (Q : K⸨X⸩) : K⸨X⸩ := ∑' b : ℤ, (-1) ^ b * Q ^ (2 * b ^ 2 + b)

lemma t2v_hasSum_ϑ : HasSum (fun b : ℤ ↦ (-1 : K⸨X⸩) ^ b * Q ^ (2 * b ^ 2 + b))
    ((Q ^ 4; Q ^ 4)_∞ * (Q; Q ^ 2)_∞) := by
  have hne := hB.ne_zero
  have h4 : IsTopologicallyNilpotent (Q ^ 4) := by
    simpa [← pow_mul] using (t2v_hB2 (t2v_hB2 hB)).isTopNil
  have h := jacobi_triple_product_hasSum h4 (show (-Q) * (-Q ^ 3) = Q ^ 4 by ring)
  have hsplit := QSeries.Identities.qPochhammerInf_eq_mul_sq Q (t2v_hB2 hB).isTopNil
  rw [show (Q ^ 2) ^ 2 = Q ^ 4 by ring, show Q * Q ^ 2 = Q ^ 3 by ring] at hsplit
  rw [neg_neg, neg_neg, mul_assoc, ← hsplit] at h
  rw [← (Equiv.neg ℤ).hasSum_iff]
  convert h using 1
  funext n
  simp only [Function.comp_apply, Equiv.neg_apply]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hc := choose_two_cast m
    have e1 : (-1 : K⸨X⸩) ^ (-(m : ℤ)) = (-1) ^ m := by
      have := t2v_sign_sub (K := K) 0 m; simpa using this
    have e2 : Q ^ (2 * (-(m : ℤ)) ^ 2 + -(m : ℤ)) = Q ^ (m + 4 * m.choose 2) := by
      rw [← zpow_natCast]; congr 1; push_cast; linarith
    rw [abPow_nat, Int.natAbs_natCast, e1, e2, neg_pow, ← pow_mul, pow_add]; ring
  · have hc := choose_two_cast m
    have e2 : Q ^ (2 * (m : ℤ) ^ 2 + m) = Q ^ (3 * m + 4 * m.choose 2) := by
      rw [← zpow_natCast]; congr 1; push_cast; linarith
    rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, neg_neg, zpow_natCast, e2, pow_add,
      neg_pow (Q ^ 3), ← pow_mul, ← pow_mul]
    ring

lemma t2v_ϑ_eq : t2v_ϑ Q = (Q ^ 4; Q ^ 4)_∞ * (Q; Q ^ 2)_∞ := (t2v_hasSum_ϑ hB).tsum_eq

/-- `ϑ·Π = (q;q)∞`, `Π = (−Q; Q²)∞`. -/
lemma t2v_ϑ_mul : t2v_ϑ Q * (-Q; Q ^ 2)_∞ = (Q ^ 2; Q ^ 2)_∞ := by
  have h1 := QSeries.Identities.qPochhammerInf_mul_neg Q (t2v_hB2 hB).isTopNil
  have h2 := QSeries.Identities.qPochhammerInf_eq_mul_sq (Q ^ 2) (t2v_hB2 hB).isTopNil
  rw [show (Q ^ 2) ^ 2 = Q ^ 4 by ring] at h1 h2
  rw [show Q ^ 2 * Q ^ 2 = Q ^ 4 by ring] at h2
  rw [t2v_ϑ_eq hB, mul_assoc, h1, h2]; ring

/-- `φ = Σ_n Q^{n²} = (q;q)∞·Π²`. -/
lemma t2v_hasSum_φ : HasSum (fun n : ℤ ↦ Q ^ (n.natAbs ^ 2))
    ((Q ^ 2; Q ^ 2)_∞ * (-Q; Q ^ 2)_∞ ^ 2) :=
  QSeries.Identities.hasSum_thetaPhi hB.isTopNil

lemma t2v_f_c'_zero : t2v_f Q (t2v_c' Q) 0 = t2v_ϑ Q := by
  refine tsum_congr fun k ↦ ?_
  have := t2v_sign_sub (K := K) 0 k
  simp only [zero_sub, zpow_zero, one_mul] at this
  rw [t2v_c', t2v_j, zero_sub, this, ← mul_assoc, mul_comm (Q ^ (k ^ 2)), mul_assoc,
    ← zpow_add₀ hB.ne_zero]
  congr 2; ring

/-- `𝔑(t^{2I+1}) = Σ_j (−1)ʲ Q^{2j²+(2I+1)j}/(q;q)_j`. -/
def t2v_N (Q : K⸨X⸩) (I : ℤ) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) / (Q ^ 2; Q ^ 2)_j

lemma t2v_N_eq (I : ℤ) : Q ^ (I ^ 2) * t2v_N Q I = t2v_a Q (t2v_c' Q) I := by
  rw [t2v_N, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have := t2v_sign_sub (K := K) 0 j
  simp only [zero_sub, zpow_zero, one_mul, zpow_natCast] at this
  simp only [t2v_w, t2v_j, t2v_c', this]
  have e : Q ^ (I ^ 2) * Q ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) =
      Q ^ (-(j : ℤ) * (-(j : ℤ) - 1)) * Q ^ ((I + j) ^ 2) := by
    rw [← zpow_add₀ hB.ne_zero, ← zpow_add₀ hB.ne_zero]; congr 1; ring
  have hp := (t2v_hB2 hB).poch_ne_zero j
  field_simp
  linear_combination e

/-- **Theorem 73 (a)**, second statement (v76): for every `I ∈ ℤ`, with `q = t²`,
`𝔑(t^{2I+1}) = (t^{−I²}/Π)·Σ_{m≥0} ε′_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m`, `Π = (−t;t²)∞`.

Scope: Laurent series over a field `K` in a base `t = Q` with `v(Q) = exp(−d)`, `d > 0`
(`V73.IsBase`); `𝔑(t^{2I+1})` is `t2v_N`, `ε′` is `t2v_ε'`, `(I−m)(I−m−1)/2` is `V76.tri`. The
generating-function statement of (a) for complex `z ≠ 0` is `V76C.theorem73_a_gen`
(`V76T73C.lean`); the proof is not v76's (see the module docstring).

[formalises: v76 Theorem 73 (a, second statement)] -/
theorem theorem73_a (I : ℤ) :
    t2v_N Q I = Q ^ (-(I ^ 2)) / (-Q; Q ^ 2)_∞ *
      ∑' m : ℕ, t2v_ε' (I - m) * Q ^ V76.tri (I - m) / (Q ^ 2; Q ^ 2)_m := by
  have hne := hB.ne_zero
  have hP : (Q ^ 2; Q ^ 2)_∞ ≠ 0 :=
    (isUnit_qPochhammerInf (t2v_hB2 hB).isTopNil (t2v_hB2 hB).isTopNil).ne_zero
  have hM : (-Q; Q ^ 2)_∞ ≠ 0 := fun h ↦ hP (by rw [← t2v_ϑ_mul hB, h, mul_zero])
  have h := t2v_a_eq hB (t2v_Bd_c' hB) (t2v_f_c' hB) I
  rw [← t2v_N_eq hB, t2v_f_c'_zero hB] at h
  have hϑ : t2v_ϑ Q ≠ 0 := fun h ↦ hP (by rw [← t2v_ϑ_mul hB, h, zero_mul])
  have e : t2v_ϑ Q / (Q ^ 2; Q ^ 2)_∞ = ((-Q; Q ^ 2)_∞)⁻¹ := by
    rw [← t2v_ϑ_mul hB]; field_simp
  rw [e] at h
  simp only [t2v_e] at h
  have hI : Q ^ (I ^ 2) ≠ 0 := zpow_ne_zero _ hne
  calc t2v_N Q I = (Q ^ (I ^ 2))⁻¹ * (Q ^ (I ^ 2) * t2v_N Q I) := by
        rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]
    _ = _ := by rw [h, zpow_neg]; ring

/-! ## The constant for `Θ`: `f_0 = (q;q)∞³/ϑ` -/

omit hB in
lemma t2v_tri_even (M : ℤ) : V76.tri (2 * M) = 2 * M ^ 2 - M := by
  rw [V76.tri, show 2 * M * (2 * M - 1) = 2 * (2 * M ^ 2 - M) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]

omit hB in
lemma t2v_tri_odd (M : ℤ) : V76.tri (2 * M + 1) = 2 * M ^ 2 + M := by
  rw [V76.tri, show (2 * M + 1) * (2 * M + 1 - 1) = 2 * (2 * M ^ 2 + M) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]

omit hB in
lemma t2v_tri_two (N : ℤ) : 2 * V76.tri N = N * (N - 1) := by
  rcases Int.even_or_odd' N with ⟨M, rfl | rfl⟩
  · rw [t2v_tri_even]; ring
  · rw [t2v_tri_odd]; ring

omit hB in
lemma t2v_ε_even (M : ℤ) : t2v_ε (K := K) (2 * M) = (-1) ^ M ∧
    t2v_ε (K := K) (2 * M + 1) = (-1) ^ M := by
  rcases Int.even_or_odd M with h | h
  · rw [h.neg_one_zpow]
    obtain ⟨r, rfl⟩ := h
    constructor <;> (unfold t2v_ε; split_ifs <;> first | omega | rfl)
  · rw [h.neg_one_zpow]
    obtain ⟨r, rfl⟩ := h
    constructor <;> (unfold t2v_ε; split_ifs <;> first | omega | rfl)

/-- `Σ_N ε_N Q^{N(N−1)/2} = 2ϑ`. -/
lemma t2v_hasSum_e : HasSum (t2v_e Q t2v_ε) (2 * t2v_ϑ Q) := by
  have hϑ := t2v_hasSum_ϑ hB
  rw [← t2v_ϑ_eq hB] at hϑ
  have hϑ' : HasSum (fun M : ℤ ↦ (-1 : K⸨X⸩) ^ M * Q ^ (2 * M ^ 2 - M)) (t2v_ϑ Q) := by
    rw [← (Equiv.neg ℤ).hasSum_iff]
    convert hϑ using 2 with M
    simp only [Function.comp_apply, Equiv.neg_apply]
    have := t2v_sign_sub (K := K) 0 M
    simp only [zero_sub, zpow_zero, one_mul] at this
    rw [this]; congr 2; ring
  set fe : ℤ → K⸨X⸩ := fun N ↦ if Even N then t2v_e Q t2v_ε N else 0 with hfe
  set fo : ℤ → K⸨X⸩ := fun N ↦ if Even N then 0 else t2v_e Q t2v_ε N with hfo
  have h1 : HasSum fe (t2v_ϑ Q) := by
    rw [← (show Injective (fun M : ℤ ↦ 2 * M) from fun a b h ↦ by simpa using h).hasSum_iff
      (fun x hx ↦ by
        simp only [hfe]
        split_ifs with he
        · obtain ⟨r, hr⟩ := he
          exact absurd ⟨r, by simp only; omega⟩ hx
        · rfl)]
    convert hϑ' using 2 with M
    simp only [Function.comp_apply, hfe, even_two_mul, ↓reduceIte, t2v_e, (t2v_ε_even M).1,
      t2v_tri_even]
  have h2 : HasSum fo (t2v_ϑ Q) := by
    rw [← (show Injective (fun M : ℤ ↦ 2 * M + 1) from fun a b h ↦ by simpa using h).hasSum_iff
      (fun x hx ↦ by
        simp only [hfo]
        split_ifs with he
        · rfl
        · obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp he
          exact absurd ⟨r, hr.symm⟩ hx)]
    convert hϑ using 2 with M
    simp only [Function.comp_apply, hfo, Int.not_even_two_mul_add_one, ↓reduceIte, t2v_e,
      (t2v_ε_even M).2, t2v_tri_odd]
  convert h1.add h2 using 1
  · funext N; simp only [hfe, hfo]; split_ifs <;> simp
  · ring

omit hB in
/-- The ultrametric inequality for a convergent sum over any index type. -/
lemma t2v_v_le_of_hasSum {ι : Type*} {f : ι → K⸨X⸩} {s : K⸨X⸩} (hf : HasSum f s) (a : ℤ)
    (h : ∀ i, Valued.v (f i) ≤ exp a) : Valued.v s ≤ exp a := by
  have hy : Valued.v (HahnSeries.single (-a) (1 : K) : K⸨X⸩) = exp a := by
    simpa using LaurentSeries.valuation_single_zpow K (-a)
  have hC := Valued.isClosed_closedBall (Γ₀ := ℤᵐ⁰) K⸨X⸩
    (Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩))
  have hmem : ∀ t : Finset ι, ∑ i ∈ t, f i ∈
      {x : K⸨X⸩ | Valued.v.restrict x ≤
        Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩)} := by
    intro t
    rw [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy]
    exact Valuation.map_sum_le _ fun i _ ↦ h i
  have := hC.mem_of_tendsto hf (Eventually.of_forall hmem)
  rwa [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy] at this

lemma t2v_v_c_le {c : ℤ → K⸨X⸩} (hc : t2v_Bd d c) (k : ℤ) : Valued.v (c k) ≤ 1 :=
  (hc k).trans (exp_le_one_iff.mpr (by nlinarith [hB.1, le_max_left 0 (-2 * k - 1)]))

lemma t2v_v_w (p : ℕ) : Valued.v (t2v_w Q p) = exp (-(d * (p * (p + 1)))) := by
  rw [t2v_w, map_div₀, t2v_v_j hB, (t2v_hB2 hB).v_poch, div_one]; congr 2; ring

lemma t2v_hasSum_w : HasSum (t2v_w Q) ((Q ^ 2; Q ^ 2)_∞) := by
  convert t2v_hasSum_S hB 0 using 1
  · funext m; simp [t2v_w]
  · simp [t2v_j]

lemma t2v_hasSum_a {c : ℤ → K⸨X⸩} (hc : t2v_Bd d c) (I : ℤ) :
    HasSum (fun p : ℕ ↦ t2v_w Q p * c (I + p)) (t2v_a Q c I) := by
  refine (hB.summable 0 fun p ↦ ?_).hasSum
  rw [map_mul, t2v_v_w hB]
  calc exp (-(d * (p * (p + 1)))) * Valued.v (c (I + p)) ≤ exp (-(d * (p * (p + 1)))) * 1 := by
        gcongr; exact t2v_v_c_le hB hc _
    _ ≤ _ := by rw [mul_one]; exact hB.exp_le (by nlinarith)

lemma t2v_v_a_sub (I : ℕ) :
    Valued.v (t2v_a Q (t2v_c Q) I - 2 * (Q ^ 2; Q ^ 2)_∞) ≤ exp (-(d * (2 * I - 1))) := by
  have hc := t2v_Bd_c hB
  have h := (t2v_hasSum_a hB hc I).sub ((t2v_hasSum_w hB).mul_left 2)
  refine LaurentSeries.valuation_le_of_hasSum h _ fun p ↦ ?_
  have e : t2v_w Q p * t2v_c Q (I + p) - 2 * t2v_w Q p =
      t2v_w Q p * (Q ^ (2 * ((I : ℤ) + p) - 1) * t2v_c Q (I + p - 1)) := by
    rw [← t2v_c_sub hB (I + p)]; ring
  rw [e, map_mul, map_mul, t2v_v_w hB, hB.v_zpow]
  calc exp (-(d * (p * (p + 1)))) * (exp (-(d * (2 * (I + p) - 1))) *
        Valued.v (t2v_c Q (I + p - 1)))
      ≤ exp (-(d * (p * (p + 1)))) * (exp (-(d * (2 * (I + p) - 1))) * 1) := by
        gcongr; exact t2v_v_c_le hB hc _
    _ = exp (-(d * (p * (p + 1) + (2 * (I + p) - 1)))) := by
        rw [mul_one, ← exp_add]; congr 1; ring
    _ ≤ _ := hB.exp_le (by nlinarith)

lemma t2v_v_poch_sub (m : ℕ) :
    Valued.v ((Q ^ (2 * m + 2); Q ^ 2)_∞ - 1) ≤ exp (-(d * (2 * m + 2))) := by
  have hB2 := t2v_hB2 hB
  have h := hasSum_qPochhammerInf (Q ^ (2 * m + 2)) hB2.isTopNil
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, qPochhammerInfInner, qPochhammer_zero, pow_zero,
    Nat.choose_zero_succ, mul_one] at h
  rw [t2v_bInv one_ne_zero, inv_one] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun k ↦ ?_
  have ha : Valued.v (Q ^ (2 * m + 2)) = exp (-(d * (2 * m + 2))) := by
    rw [hB.v_pow]; push_cast; ring_nf
  have ha1 : Valued.v (Q ^ (2 * m + 2)) ≤ 1 := by
    rw [ha]; exact exp_le_one_iff.mpr (by nlinarith [hB.1])
  have hq : Valued.v (Q ^ 2) ≤ 1 := V73.IsBase.v_pow_le_one hB 2
  rw [t2v_bInv (hB2.poch_ne_zero _), map_mul, map_inv₀, hB2.v_poch, inv_one, one_mul, map_mul,
    map_pow, map_pow, Valuation.map_neg]
  calc Valued.v (Q ^ (2 * m + 2)) ^ (k + 1) * Valued.v (Q ^ 2) ^ (k + 1).choose 2
      ≤ Valued.v (Q ^ (2 * m + 2)) ^ (k + 1) * 1 := by gcongr; exact pow_le_one₀ zero_le hq
    _ ≤ Valued.v (Q ^ (2 * m + 2)) := by
        rw [mul_one]; exact pow_le_of_le_one zero_le ha1 (by omega)
    _ = _ := ha

omit hB in
lemma t2v_v_ε (N : ℤ) : Valued.v (t2v_ε (K := K) N) = 1 := by
  unfold t2v_ε; split_ifs <;> simp

lemma t2v_v_e (N : ℤ) : Valued.v (t2v_e Q t2v_ε N) = exp (-(d * V76.tri N)) := by
  rw [t2v_e, map_mul, t2v_v_ε, one_mul, hB.v_zpow]

lemma t2v_summable_e (I : ℤ) : Summable fun m : ℕ ↦ t2v_e Q t2v_ε (I - m) := by
  refine hB.summable I fun m ↦ ?_
  rw [t2v_v_e hB, exp_le_exp]
  have := t2v_tri_two (I - m)
  have h : (m : ℤ) - I ≤ V76.tri (I - m) := by
    rcases le_or_gt (I - m) (-1) with h | h <;> nlinarith
  nlinarith [hB.1]

lemma t2v_v_B (I : ℕ) :
    Valued.v ((Q ^ 2; Q ^ 2)_∞ * ∑' m : ℕ, t2v_e Q t2v_ε (I - m) / (Q ^ 2; Q ^ 2)_m -
      ∑' m : ℕ, t2v_e Q t2v_ε (I - m)) ≤ exp (-(d * (2 * I - 1))) := by
  have hB2 := t2v_hB2 hB
  have hs := t2v_summable_e hB I
  have hs' : Summable fun m : ℕ ↦ t2v_e Q t2v_ε (I - m) / (Q ^ 2; Q ^ 2)_m := by
    refine hB.summable I fun m ↦ ?_
    rw [map_div₀, hB2.v_poch, div_one, t2v_v_e hB, exp_le_exp]
    have := t2v_tri_two ((I : ℤ) - m)
    have h : (m : ℤ) - I ≤ V76.tri (I - m) := by
      rcases le_or_gt ((I : ℤ) - m) (-1) with h | h <;> nlinarith
    nlinarith [hB.1]
  have h := (hs'.hasSum.mul_left ((Q ^ 2; Q ^ 2)_∞)).sub hs.hasSum
  refine LaurentSeries.valuation_le_of_hasSum h _ fun m ↦ ?_
  have e := t2v_E_neg hB m
  rw [show 2 - 2 * (-(m : ℤ)) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at e
  have hp := hB2.poch_ne_zero m
  have e2 : (Q ^ 2; Q ^ 2)_∞ * (t2v_e Q t2v_ε (I - m) / (Q ^ 2; Q ^ 2)_m) -
      t2v_e Q t2v_ε (I - m) = t2v_e Q t2v_ε (I - m) * ((Q ^ (2 * m + 2); Q ^ 2)_∞ - 1) := by
    rw [← e]; field_simp
  rw [e2, map_mul, t2v_v_e hB]
  calc exp (-(d * V76.tri (I - m))) * Valued.v ((Q ^ (2 * m + 2); Q ^ 2)_∞ - 1)
      ≤ exp (-(d * V76.tri (I - m))) * exp (-(d * (2 * m + 2))) := by
        gcongr; exact t2v_v_poch_sub hB m
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have := t2v_tri_two ((I : ℤ) - m)
      have h : 2 * (I : ℤ) - 1 ≤ V76.tri (I - m) + (2 * m + 2) := by
        have : 0 ≤ ((I : ℤ) - m - 2) * ((I : ℤ) - m - 3) := by
          rcases le_or_gt ((I : ℤ) - m) 2 with h | h <;> nlinarith
        nlinarith
      nlinarith [hB.1]

lemma t2v_tail (I : ℕ) : ∃ A, HasSum (fun n : ℕ ↦ t2v_e Q t2v_ε (I + 1 + n)) A ∧
    2 * t2v_ϑ Q = A + ∑' m : ℕ, t2v_e Q t2v_ε (I - m) ∧ Valued.v A ≤ exp (-(d * (I - 1))) := by
  have h0 := (Equiv.addLeft ((I : ℤ) + 1)).hasSum_iff.mpr (t2v_hasSum_e hB)
  have hT : HasSum (fun N : ℤ ↦ t2v_e Q t2v_ε (I + 1 + N)) (2 * t2v_ϑ Q) := by
    convert h0 using 1
    funext N
    simp only [Function.comp_apply, Equiv.coe_addLeft]
  have hs : Summable fun n : ℕ ↦ t2v_e Q t2v_ε (I + 1 + n) :=
    hT.summable.comp_injective Nat.cast_injective
  refine ⟨_, hs.hasSum, ?_, ?_⟩
  · have h2 : HasSum (fun n : ℕ ↦ t2v_e Q t2v_ε (I + 1 + (-((n : ℤ) + 1))))
        (∑' m : ℕ, t2v_e Q t2v_ε (I - m)) := by
      convert (t2v_summable_e hB I).hasSum using 2 with n
      congr 1; ring
    exact (hT.unique (hs.hasSum.of_nat_of_neg_add_one h2))
  · refine LaurentSeries.valuation_le_of_hasSum hs.hasSum _ fun n ↦ ?_
    rw [t2v_v_e hB]
    have := t2v_tri_two ((I : ℤ) + 1 + n)
    have hI : (0 : ℤ) ≤ I := by positivity
    have hn : (0 : ℤ) ≤ n := by positivity
    exact hB.exp_le (by nlinarith [sq_nonneg ((I : ℤ) + n - 1), mul_nonneg hI hn])

/-- `f_0 ϑ = (q;q)∞³` for the weights `c_k = Q^{k²}θ_k`. -/
lemma t2v_f0 (h2 : (2 : K) ≠ 0) :
    t2v_f Q (t2v_c Q) 0 * t2v_ϑ Q = ((Q ^ 2; Q ^ 2)_∞) ^ 3 := by
  have hc := t2v_Bd_c hB
  have hB2 := t2v_hB2 hB
  set P := (Q ^ 2; Q ^ 2)_∞ with hPdef
  set f0 := t2v_f Q (t2v_c Q) 0 with hf0
  have hP : P ≠ 0 := (isUnit_qPochhammerInf hB2.isTopNil hB2.isTopNil).ne_zero
  have hvP : Valued.v P ≤ 1 := V73.v_P_le hB2
  have hvf : Valued.v f0 ≤ 1 := by
    rw [← exp_zero]
    refine t2v_v_le_of_hasSum (t2v_summable_f hB hc 0).hasSum 0 fun k ↦ ?_
    rw [exp_zero, map_mul, t2v_v_j hB]
    refine mul_le_one' (t2v_v_c_le hB hc k) (exp_le_one_iff.mpr ?_)
    have : 0 ≤ (0 - k) * (0 - k - 1) := by rcases le_or_gt k (-1) with h | h <;> nlinarith
    nlinarith [hB.1]
  have key : 2 * P ^ 3 - f0 * (2 * t2v_ϑ Q) = 0 := by
    refine V73.eq_zero_of_v hB 1 fun I ↦ ?_
    obtain ⟨A, -, hT, hA⟩ := t2v_tail hB I
    have ha := t2v_a_eq hB hc (t2v_f_c hB) I
    have e : 2 * P ^ 3 - f0 * (2 * t2v_ϑ Q) = P ^ 2 * -(t2v_a Q (t2v_c Q) I - 2 * P) +
        f0 * (P * ∑' m : ℕ, t2v_e Q t2v_ε (I - m) / (Q ^ 2; Q ^ 2)_m -
          ∑' m : ℕ, t2v_e Q t2v_ε (I - m)) - f0 * A := by
      have hP' : (Q ^ 2; Q ^ 2)_∞ ≠ 0 := hP
      rw [hT, ha]; field_simp; ring
    have hle : exp (-(d * (2 * (I : ℤ) - 1))) ≤ exp (-(d * (I - 1))) := by
      rw [exp_le_exp]; nlinarith [hB.1]
    have hP2 : Valued.v (P ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hvP
    rw [e]
    refine V73.v_sub_le (V73.v_add_le ?_ ?_) (V73.v_mul_le hvf hA)
    · exact V73.v_mul_le hP2 (by rw [Valuation.map_neg]; exact (t2v_v_a_sub hB I).trans hle)
    · exact V73.v_mul_le hvf ((t2v_v_B hB I).trans hle)
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [show (2 : K⸨X⸩) = algebraMap K K⸨X⸩ 2 by rw [map_ofNat]]; exact (map_ne_zero _).mpr h2
  have : 2 * (P ^ 3 - f0 * t2v_ϑ Q) = 0 := by linear_combination key
  exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2')).symm

/-! ## Theorem 73 (c) and Theorem 43 -/

/-- `Θ^{(I)} = Σ_j (−1)ʲ Q^{2j²+(2I+1)j} θ_{j+I}/(q;q)_j`. -/
def t2v_Θ (Q : K⸨X⸩) (I : ℤ) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) * t2v_θ Q (j + I) /
    (Q ^ 2; Q ^ 2)_j

/-- `φ = Σ_{n∈ℤ} Q^{n²}`. -/
def t2v_φ (Q : K⸨X⸩) : K⸨X⸩ := ∑' n : ℤ, Q ^ (n.natAbs ^ 2)

lemma t2v_Θ_eq (I : ℤ) : Q ^ (I ^ 2) * t2v_Θ Q I = t2v_a Q (t2v_c Q) I := by
  rw [t2v_Θ, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have := t2v_sign_sub (K := K) 0 j
  simp only [zero_sub, zpow_zero, one_mul, zpow_natCast] at this
  simp only [t2v_w, t2v_j, t2v_c, this, add_comm (j : ℤ) I]
  have e : Q ^ (I ^ 2) * Q ^ (2 * (j : ℤ) ^ 2 + (2 * I + 1) * j) =
      Q ^ (-(j : ℤ) * (-(j : ℤ) - 1)) * Q ^ ((I + j) ^ 2) := by
    rw [← zpow_add₀ hB.ne_zero, ← zpow_add₀ hB.ne_zero]; congr 1; ring
  have hp := (t2v_hB2 hB).poch_ne_zero j
  field_simp
  linear_combination t2v_θ Q (I + j) * e

/-- **Theorem 73 (c)** (v76): for every `I ∈ ℤ`, with `q = t²`,
`Θ^{(I)} = (φ·t^{−I²}/Π)·Σ_{m≥0} ε_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m`, where
`Θ^{(I)} = Σ_{j≥0} (−1)ʲ t^{2j²+(2I+1)j} θ_{j+I}/(t²;t²)_j`, `θ_k = Σ_{|n|≤k} t^{−n²}` (`k ≥ 0`),
`θ_{−k−1} = −θ_k`, `Π = (−t;t²)∞`, `φ = Σ_{n∈ℤ} t^{n²}`.

Scope: Laurent series over a field `K` with `2 ≠ 0` in a base `t = Q` with `v(Q) = exp(−d)`,
`d > 0` (`V73.IsBase`); `Θ^{(I)}` is `t2v_Θ`, `θ` is `t2v_θ`, `ε` is `t2v_ε`, `(I−m)(I−m−1)/2` is
`V76.tri`. The generating function (b) over `ℂ` is `V76C.theorem73_b` (`V76T73C.lean`); the
proof is not v76's (see the module docstring).

[formalises: v76 Theorem 73 (c)] -/
theorem theorem73_c (h2 : (2 : K) ≠ 0) (I : ℤ) :
    t2v_Θ Q I = t2v_φ Q * Q ^ (-(I ^ 2)) / (-Q; Q ^ 2)_∞ *
      ∑' m : ℕ, t2v_ε (I - m) * Q ^ V76.tri (I - m) / (Q ^ 2; Q ^ 2)_m := by
  have hne := hB.ne_zero
  have hP : (Q ^ 2; Q ^ 2)_∞ ≠ 0 :=
    (isUnit_qPochhammerInf (t2v_hB2 hB).isTopNil (t2v_hB2 hB).isTopNil).ne_zero
  have hM : (-Q; Q ^ 2)_∞ ≠ 0 := fun h ↦ hP (by rw [← t2v_ϑ_mul hB, h, mul_zero])
  have hϑ : t2v_ϑ Q ≠ 0 := fun h ↦ hP (by rw [← t2v_ϑ_mul hB, h, zero_mul])
  have hf0 := t2v_f0 hB h2
  have hϑM := t2v_ϑ_mul hB
  have hφ : t2v_φ Q = (Q ^ 2; Q ^ 2)_∞ * (-Q; Q ^ 2)_∞ ^ 2 := (t2v_hasSum_φ hB).tsum_eq
  have h := t2v_a_eq hB (t2v_Bd_c hB) (t2v_f_c hB) I
  rw [← t2v_Θ_eq hB] at h
  simp only [t2v_e] at h
  have hc : t2v_f Q (t2v_c Q) 0 / (Q ^ 2; Q ^ 2)_∞ = (Q ^ 2; Q ^ 2)_∞ * (-Q; Q ^ 2)_∞ := by
    rw [div_eq_iff hP]
    apply mul_right_cancel₀ hϑ
    rw [hf0]
    linear_combination -(Q ^ 2; Q ^ 2)_∞ ^ 2 * hϑM
  rw [hc] at h
  have hI : Q ^ (I ^ 2) ≠ 0 := zpow_ne_zero _ hne
  calc t2v_Θ Q I = (Q ^ (I ^ 2))⁻¹ * (Q ^ (I ^ 2) * t2v_Θ Q I) := by
        rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]
    _ = _ := by rw [h, zpow_neg, hφ]; field_simp

/-- `Θ₁ = Σ_j (−1)ʲ t^{2j²+j} θ_j/(t²;t²)_j` (v59, v60). -/
def t2v_Θ1 (Q : K⸨X⸩) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ (2 * j ^ 2 + j) * t2v_θn Q j / (Q ^ 2; Q ^ 2)_j

/-- `Θ₂ = Σ_j (−1)ʲ t^{2j²+3j+1} θ_{j+1}/(t²;t²)_j` (v59, v60). -/
def t2v_Θ2 (Q : K⸨X⸩) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ (2 * j ^ 2 + 3 * j + 1) * t2v_θn Q (j + 1) / (Q ^ 2; Q ^ 2)_j

/-- `B₁ = Σ_m ε′_m t^{m(m+1)/2}/(t²;t²)_m`. -/
def t2v_B1 (Q : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℕ, t2v_ε' (m : ℤ) * Q ^ ((m + 1).choose 2) / (Q ^ 2; Q ^ 2)_m

/-- `B₀ = Σ_m ε_m t^{m(m−1)/2}/(t²;t²)_m`. -/
def t2v_B0 (Q : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℕ, t2v_ε (m : ℤ) * Q ^ (m.choose 2) / (Q ^ 2; Q ^ 2)_m

/-- **Theorem 43** (v60), the identities (I1) of v59: `Θ₁ = φ·B₁/Π` and `Θ₂ = φ·B₀/Π`, with
`Π = (−t;t²)∞`, `φ = Σ_{n∈ℤ} t^{n²}`, `θ_k = Σ_{|n|≤k} t^{−n²}`, `ε = (1, 1, −1, −1)`,
`ε′ = (1, −1, −1, 1)`.

Scope: Laurent series over a field `K` with `2 ≠ 0` in a base `t = Q` with `v(Q) = exp(−d)`,
`d > 0` (`V73.IsBase`); the analytic statement for complex `|t| < 1` is in `N20I2*.lean`. The proof
is that of v76 (Theorem 73 (c) at `I = 0, 1`), without Theorems 20 and 37.

[formalises: v60 Theorem 43] -/
theorem theorem43 (h2 : (2 : K) ≠ 0) :
    t2v_Θ1 Q = t2v_φ Q * t2v_B1 Q / (-Q; Q ^ 2)_∞ ∧
      t2v_Θ2 Q = t2v_φ Q * t2v_B0 Q / (-Q; Q ^ 2)_∞ := by
  have hne := hB.ne_zero
  constructor
  · have h := theorem73_c hB h2 0
    have e1 : t2v_Θ1 Q = t2v_Θ Q 0 := by
      refine tsum_congr fun j ↦ ?_
      simp only [t2v_θ, add_zero, show (0 : ℤ) ≤ j by omega, ↓reduceIte, Int.toNat_natCast]
      congr 3
      rw [← zpow_natCast]; congr 1; push_cast; ring
    have e2 : t2v_B1 Q = ∑' m : ℕ, t2v_ε (0 - m) * Q ^ V76.tri (0 - m) / (Q ^ 2; Q ^ 2)_m := by
      refine tsum_congr fun m ↦ ?_
      have hε : t2v_ε (K := K) (0 - m) = t2v_ε' m := by
        unfold t2v_ε t2v_ε'; split_ifs <;> first | rfl | omega
      have ht : V76.tri (0 - m) = ((m + 1).choose 2 : ℕ) := by
        have h1 := t2v_tri_two (0 - (m : ℤ))
        have h2 := choose_two_cast (m + 1)
        push_cast at h2
        linarith
      rw [hε, ht, zpow_natCast]
    rw [e1, e2, h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zpow_zero,
      mul_one]
    ring
  · have h := theorem73_c hB h2 1
    have e1 : t2v_Θ2 Q = Q * t2v_Θ Q 1 := by
      rw [t2v_Θ, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [t2v_θ, show (0 : ℤ) ≤ j + 1 by omega, ↓reduceIte]
      rw [show ((j : ℤ) + 1).toNat = j + 1 by omega]
      have e : Q ^ (2 * j ^ 2 + 3 * j + 1) = Q * Q ^ (2 * (j : ℤ) ^ 2 + (2 * 1 + 1) * j) := by
        rw [← zpow_natCast, ← zpow_one_add₀ hne]; congr 1; push_cast; ring
      rw [e]; ring
    have e2 : t2v_B0 Q = ∑' m : ℕ, t2v_ε (1 - m) * Q ^ V76.tri (1 - m) / (Q ^ 2; Q ^ 2)_m := by
      refine tsum_congr fun m ↦ ?_
      have hε : t2v_ε (K := K) (1 - m) = t2v_ε m := by
        unfold t2v_ε; split_ifs <;> first | rfl | omega
      have ht : V76.tri (1 - m) = (m.choose 2 : ℕ) := by
        have h1 := t2v_tri_two (1 - (m : ℤ))
        have h2 := choose_two_cast m
        linarith
      rw [hε, ht, zpow_natCast]
    rw [e1, e2, h, one_pow, zpow_neg, zpow_one]
    field_simp

end MockTheta.T2
