module

public import MockTheta.N25Defs
import Mathlib.Tactic

/-!
# v247 Corollary 110 (given Theorem 269)

`docs/addendum-v247.md` §1. With `φ₁₀,even(q) = Σ_m c(φ₁₀; 2m) q^m`,
`ψ₁₀,even(q) = Σ_m c(ψ₁₀; 2m) q^m`, put `A_φ = θ₄·φ₁₀,even = Σ a_φ(m) q^m`,
`A_ψ = θ₄·ψ₁₀,even = Σ a_ψ(m) q^m` (`n25_faφ`, `n25_faψ`).

* `n25_cone10Set T`: the points `(x, y)` with `x² − 10y² = T`, `x > 0`, `|10y| < 3x`
  (`n25_fmem_cone10Set`); `n25_cone10φ m`, `n25_cone10ψ m`: the cone sums
  `Σ (−1)^y χ₁₀*(x)` over `T = 10m + 1` and `Σ (−1)^y χ̃₁₀*(x)` over `T = 10m − 1`;
* `n25_HypT269`: **v247 Theorem 269** as a named hypothesis, `a_φ(m) = n25_cone10φ m` and
  `a_ψ(m) = n25_cone10ψ m` for all `m` (proved in the text with Zwegers's indefinite theta
  functions and the valence formula);
* `n25_corollary110`: Corollary 110 from that hypothesis: the vanishing classes mod `4`, the
  evenness of `a_φ(4k + 3)`, `a_ψ(4k)` and the representations mod `8` of `c(φ₁₀; 8k + 6)` and
  `c(ψ₁₀; 8k)`.

The elementary part is proved from first principles:

* `n25_fth s w = Σ_{k∈ℤ} w(k) q^{sk²}` in `ℤ⟦X⟧`; `n25_fth_mul`:
  `θ₃(q^s)θ₄(q^s) = θ₄(q^{2s})²` (the pairs `(m, n)` of different parity cancel under
  `(m, n) ↦ (n, m)`, the others are `(a + b, a − b)`);
* `n25_fdecomp`: for every `E ∈ ℤ⟦X⟧`, `E = θ₃·(θ₄E) + 4·(θ₄E)·U + 8Z` with `U` supported on
  the even exponents (from `θ₄(q)θ₃(q)θ₃(q²)² = θ₄(q⁴)⁴ = (1 + 2S)⁴` and
  `θ₃(q²)² = 1 + 4(S₂ + S₂²)`);
* `n25_fmod8`: if `a = θ₄·E` vanishes outside the classes `r, r + 1 (mod 4)` and is even on the
  class `r`, then `E[4k + r] ≡ (θ₃ · Σ_j a(4j + r) q^j)[k] (mod 8)`.

The text extracts the classes from `θ₃(q)θ₃(q²)²` with the `4`-dissections of `θ₃(q)` and
`θ₃(q²)²` and then uses `θ₃³A ≡ θ₃A (mod 8)` for even `A`; here the same product is written as
`θ₃(q) + 4U + 8(…)` with `U` even in `q`, which gives the classes directly (the squares are
`≡ 0, 1 (mod 4)`).
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-! ## The cone sums of `ℚ(√10)` and Theorem 269 as a hypothesis -/

/-- The points `(x, y)` with `x² − 10y² = T`, `x > 0`, `|10y| < 3x` (they lie in the box
`1 ≤ x ≤ 10T`, `|y| ≤ 3T`; see `n25_fmem_cone10Set`). -/
def n25_cone10Set (T : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) (10 * T)) ×ˢ (Icc (-(3 * T)) (3 * T))).filter fun p : ℤ × ℤ ↦
    p.1 ^ 2 - 10 * p.2 ^ 2 = T ∧ |10 * p.2| < 3 * p.1

/-- The box in `n25_cone10Set` loses nothing. -/
theorem n25_fmem_cone10Set {T : ℤ} {p : ℤ × ℤ} :
    p ∈ n25_cone10Set T ↔ p.1 ^ 2 - 10 * p.2 ^ 2 = T ∧ 0 < p.1 ∧ |10 * p.2| < 3 * p.1 := by
  simp only [n25_cone10Set, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -⟩, h2, h3⟩
    exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 := abs_lt.mp h3
    have h5 : p.1 ^ 2 < 10 * T := by nlinarith
    have h6 : p.1 ≤ p.1 ^ 2 := by nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h3⟩

/-- `χ₁₀*(x)`: `1, −1` for `x ≡ 1, 9 (mod 10)` (`0` otherwise). -/
def n25_fχφ (x : ℤ) : ℤ := if x % 10 = 1 then 1 else if x % 10 = 9 then -1 else 0

/-- `χ̃₁₀*(x)`: `1, −1` for `x ≡ 7, 3 (mod 10)` (`0` otherwise). -/
def n25_fχψ (x : ℤ) : ℤ := if x % 10 = 7 then 1 else if x % 10 = 3 then -1 else 0

/-- `Σ_{x² − 10y² = 10m + 1, x > 0, |10y| < 3x} (−1)^y χ₁₀*(x)`. -/
def n25_cone10φ (m : ℕ) : ℤ :=
  ∑ p ∈ n25_cone10Set (10 * m + 1), (-1) ^ p.2.natAbs * n25_fχφ p.1

/-- `Σ_{x² − 10y² = 10m − 1, x > 0, |10y| < 3x} (−1)^y χ̃₁₀*(x)`. -/
def n25_cone10ψ (m : ℕ) : ℤ :=
  ∑ p ∈ n25_cone10Set (10 * m - 1), (-1) ^ p.2.natAbs * n25_fχψ p.1

/-- `a_φ(m)`: the coefficient of `q^m` in `θ₄(0, q)·φ₁₀,even(q)`,
`φ₁₀,even(q) = Σ_m c(φ₁₀; 2m) q^m`. -/
noncomputable def n25_faφ (m : ℕ) : ℤ := n25_conv n25_θ4c (fun k ↦ n25_cφ (2 * k)) m

/-- `a_ψ(m)`: the coefficient of `q^m` in `θ₄(0, q)·ψ₁₀,even(q)`,
`ψ₁₀,even(q) = Σ_m c(ψ₁₀; 2m) q^m`. -/
noncomputable def n25_faψ (m : ℕ) : ℤ := n25_conv n25_θ4c (fun k ↦ n25_cψ (2 * k)) m

/-- **v247 Theorem 269** as a hypothesis:
`θ₄(0, q)φ₁₀,even(q) = Σ_{x² − 10y² = 10m + 1, x > 0, |10y| < 3x} (−1)^y χ₁₀*(x) q^m` and
`θ₄(0, q)ψ₁₀,even(q) = Σ_{x² − 10y² = 10m − 1, x > 0, |10y| < 3x} (−1)^y χ̃₁₀*(x) q^m`,
coefficient by coefficient. (Proved in `docs/addendum-v247.md` §1 from v245 Lemma P332,
Zwegers's indefinite theta functions (S. Zwegers, *Mock theta functions*, thesis, Utrecht 2002,
Theorem 2.6 and Corollary 2.9), Shimura's transformation laws for theta series and the valence
formula on `Γ₀(80) ∩ {d ≡ ±1 (mod 5)}`; not formalised.) -/
def n25_HypT269 : Prop :=
  (∀ m, n25_faφ m = n25_cone10φ m) ∧ (∀ m, n25_faψ m = n25_cone10ψ m)

/-! ## The cone sums modulo `8` -/

theorem n25_fsq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- `x² − 10y² ≡ 1 − 2y² (mod 8)` for odd `x`: no points for `T ≡ 3, 5 (mod 8)`. -/
theorem n25_fcone10Set_empty {T : ℤ} (hT : T % 8 = 3 ∨ T % 8 = 5) : n25_cone10Set T = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have h1 := (n25_fmem_cone10Set.mp hp).1
  have h2 := n25_fsq_mod8 p.1
  have h3 := n25_fsq_mod8 p.2
  omega

/-- Pairing `(x, y) ↔ (x, −y)`: for `T ≡ 7 (mod 8)` there is no point with `y = 0`, and the
cone sum is even. -/
theorem n25_fcone10_even {T : ℤ} (hT : T % 8 = 7) (χ : ℤ → ℤ) :
    Even (∑ p ∈ n25_cone10Set T, (-1) ^ p.2.natAbs * χ p.1) := by
  have h0 : ∀ p ∈ n25_cone10Set T, p.2 ≠ 0 := by
    intro p hp h
    have h1 := (n25_fmem_cone10Set.mp hp).1
    have h2 := n25_fsq_mod8 p.1
    rw [h] at h1
    omega
  rw [← sum_filter_add_sum_filter_not (n25_cone10Set T) (fun p ↦ 0 < p.2)]
  have e : ∑ p ∈ (n25_cone10Set T).filter (fun p ↦ ¬ 0 < p.2), (-1 : ℤ) ^ p.2.natAbs * χ p.1 =
      ∑ p ∈ (n25_cone10Set T).filter (fun p ↦ 0 < p.2), (-1 : ℤ) ^ p.2.natAbs * χ p.1 := by
    refine sum_nbij' (fun p ↦ (p.1, -p.2)) (fun p ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      have h1 := h0 p hp.1
      have h2 := n25_fmem_cone10Set.mp hp.1
      refine ⟨n25_fmem_cone10Set.mpr ⟨?_, h2.2.1, ?_⟩, ?_⟩
      · simpa using h2.1
      · simpa using h2.2.2
      · simp only; omega
    · intro p hp
      rw [mem_filter] at hp ⊢
      have h2 := n25_fmem_cone10Set.mp hp.1
      refine ⟨n25_fmem_cone10Set.mpr ⟨?_, h2.2.1, ?_⟩, ?_⟩
      · simpa using h2.1
      · simpa using h2.2.2
      · simp only; omega
    · intro p _; simp
    · intro p _; simp
    · intro p _; simp
  rw [e]
  exact ⟨_, rfl⟩

theorem n25_fcone10φ_eq_zero {m : ℕ} (hm : m % 4 = 1 ∨ m % 4 = 2) : n25_cone10φ m = 0 := by
  rw [n25_cone10φ, n25_fcone10Set_empty (by omega), sum_empty]

theorem n25_fcone10ψ_eq_zero {m : ℕ} (hm : m % 4 = 2 ∨ m % 4 = 3) : n25_cone10ψ m = 0 := by
  rw [n25_cone10ψ, n25_fcone10Set_empty (by omega), sum_empty]

theorem n25_fcone10φ_even (k : ℕ) : Even (n25_cone10φ (4 * k + 3)) :=
  n25_fcone10_even (by push_cast; omega) _

theorem n25_fcone10ψ_even (k : ℕ) : Even (n25_cone10ψ (4 * k)) :=
  n25_fcone10_even (by push_cast; omega) _

/-! ## Theta series `Σ_{k∈ℤ} w(k) q^{sk²}` in `ℤ⟦X⟧` -/

/-- `(−1)^k` for `k ∈ ℤ`. -/
def n25_fsg (k : ℤ) : ℤ := (-1) ^ k.natAbs

theorem n25_fsg_even {k : ℤ} (h : Even k) : n25_fsg k = 1 :=
  (Int.natAbs_even.mpr h).neg_one_pow

theorem n25_fsg_odd {k : ℤ} (h : Odd k) : n25_fsg k = -1 :=
  (Int.natAbs_odd.mpr h).neg_one_pow

theorem n25_fsg_neg (k : ℤ) : n25_fsg (-k) = n25_fsg k := by simp [n25_fsg]

theorem n25_fsg_sub (a b : ℤ) : n25_fsg (a - b) = n25_fsg a * n25_fsg b := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rw [n25_fsg_even ha, n25_fsg_even hb, n25_fsg_even (ha.sub hb)]; norm_num
  · rw [n25_fsg_even ha, n25_fsg_odd hb, n25_fsg_odd (ha.sub_odd hb)]; norm_num
  · rw [n25_fsg_odd ha, n25_fsg_even hb, n25_fsg_odd (ha.sub_even hb)]; norm_num
  · rw [n25_fsg_odd ha, n25_fsg_odd hb, n25_fsg_even (ha.sub_odd hb)]; norm_num

/-- `Σ_{k∈ℤ} w(k) q^{sk²}` (for `s ≥ 1`). -/
def n25_fth (s : ℕ) (w : ℤ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ (Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = n), w k

/-- `Σ_{k≥1} w(k) q^{sk²}`. -/
def n25_fhalf (s : ℕ) (w : ℤ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ (Icc (1 : ℤ) n).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = n), w k

theorem n25_fbox {s : ℕ} (hs : 0 < s) {k M : ℤ} (h : (s : ℤ) * k ^ 2 ≤ M) :
    k ∈ Icc (-M) M := by
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have h1 : k ^ 2 ≤ M := by nlinarith [sq_nonneg k]
  have h2 := Int.le_self_sq k
  have h3 := Int.le_self_sq (-k)
  rw [neg_sq] at h3
  rw [mem_Icc]
  constructor <;> linarith

theorem n25_fcoeff_fth {s : ℕ} (hs : 0 < s) (w : ℤ → ℤ) {n N : ℕ} (hn : n ≤ N) :
    coeff n (n25_fth s w) =
      ∑ k ∈ Icc (-(N : ℤ)) N, if (s : ℤ) * k ^ 2 = n then w k else 0 := by
  have hn' : (n : ℤ) ≤ N := by exact_mod_cast hn
  rw [n25_fth, coeff_mk, ← sum_filter]
  apply sum_subset
  · intro k hk
    rw [mem_filter] at hk ⊢
    exact ⟨n25_fbox hs (hk.2.le.trans hn'), hk.2⟩
  · intro k hk hk'
    exfalso
    rw [mem_filter] at hk hk'
    exact hk' ⟨n25_fbox hs hk.2.le, hk.2⟩

/-- The coefficients of a product of two theta series: a sum over the points of a circle. -/
theorem n25_fcoeff_mul {s : ℕ} (hs : 0 < s) (w w' : ℤ → ℤ) (N : ℕ) :
    coeff N (n25_fth s w * n25_fth s w') =
      ∑ p ∈ ((Icc (-(N : ℤ)) N) ×ˢ (Icc (-(N : ℤ)) N)).filter
        (fun p : ℤ × ℤ ↦ (s : ℤ) * (p.1 ^ 2 + p.2 ^ 2) = N), w p.1 * w' p.2 := by
  rw [coeff_mul, sum_filter, sum_product]
  have h1 : ∀ p ∈ antidiagonal N, coeff p.1 (n25_fth s w) * coeff p.2 (n25_fth s w') =
      ∑ k ∈ Icc (-(N : ℤ)) N, ∑ l ∈ Icc (-(N : ℤ)) N,
        (if (s : ℤ) * k ^ 2 = p.1 then w k else 0) *
          (if (s : ℤ) * l ^ 2 = p.2 then w' l else 0) := by
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [n25_fcoeff_fth hs w (show p.1 ≤ N by omega),
      n25_fcoeff_fth hs w' (show p.2 ≤ N by omega), sum_mul_sum]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have hk : 0 ≤ (s : ℤ) * k ^ 2 := by positivity
  have hl : 0 ≤ (s : ℤ) * l ^ 2 := by positivity
  split_ifs with h
  · rw [sum_eq_single (((s : ℤ) * k ^ 2).toNat, ((s : ℤ) * l ^ 2).toNat)]
    · rw [ite_eq_left (Int.toNat_of_nonneg hk).symm, ite_eq_left (Int.toNat_of_nonneg hl).symm]
    · intro p _ hne
      by_cases h1 : (s : ℤ) * k ^ 2 = p.1
      · by_cases h2 : (s : ℤ) * l ^ 2 = p.2
        · exfalso
          apply hne
          ext
          · simp [h1]
          · simp [h2]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hmem
      exfalso
      apply hmem
      rw [mem_antidiagonal]
      zify
      rw [Int.toNat_of_nonneg hk, Int.toNat_of_nonneg hl]
      linarith
  · apply sum_eq_zero
    intro p hp
    rw [mem_antidiagonal] at hp
    by_cases h1 : (s : ℤ) * k ^ 2 = p.1
    · by_cases h2 : (s : ℤ) * l ^ 2 = p.2
      · exfalso
        apply h
        rw [mul_add, h1, h2]
        exact_mod_cast hp
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `Σ_{s(m² + n²) = N} (−1)ⁿ = Σ_{2s(a² + b²) = N} (−1)^{a+b}`: the points with `m ≢ n (mod 2)`
cancel under `(m, n) ↦ (n, m)`, the others are `(m, n) = (a + b, a − b)`. -/
theorem n25_fsum_swap {s N : ℤ} {P Q : Finset (ℤ × ℤ)}
    (hP : ∀ p, p ∈ P ↔ s * (p.1 ^ 2 + p.2 ^ 2) = N)
    (hQ : ∀ p, p ∈ Q ↔ 2 * s * (p.1 ^ 2 + p.2 ^ 2) = N) :
    ∑ p ∈ P, n25_fsg p.2 = ∑ p ∈ Q, n25_fsg p.1 * n25_fsg p.2 := by
  rw [← sum_filter_add_sum_filter_not P (fun p ↦ Even (p.1 + p.2))]
  have h0 : ∑ p ∈ P.filter (fun p ↦ ¬ Even (p.1 + p.2)), n25_fsg p.2 = 0 := by
    refine sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp
      rcases Int.even_or_odd p.1 with h1 | h1 <;> rcases Int.even_or_odd p.2 with h2 | h2
      · exact absurd (h1.add h2) hp.2
      · rw [n25_fsg_even h1, n25_fsg_odd h2]; norm_num
      · rw [n25_fsg_odd h1, n25_fsg_even h2]; norm_num
      · exact absurd (h1.add_odd h2) hp.2
    · intro p hp _ heq
      rw [mem_filter] at hp
      have h1 : p.2 = p.1 := congrArg Prod.fst heq
      apply hp.2
      rw [h1]
      exact ⟨p.1, rfl⟩
    · intro p hp
      rw [mem_filter] at hp ⊢
      rw [hP] at hp ⊢
      refine ⟨by linarith [hp.1], ?_⟩
      rw [add_comm]
      exact hp.2
    · intro p hp
      rfl
  rw [h0, add_zero]
  refine sum_nbij' (fun p ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
    (fun q ↦ (q.1 + q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, hP] at hp
    obtain ⟨c, hc⟩ := hp.2
    have ha : (p.1 + p.2) / 2 = c := by omega
    have hb : (p.1 - p.2) / 2 = c - p.2 := by omega
    have h1 : p.1 = 2 * c - p.2 := by omega
    have h2 := hp.1
    rw [h1] at h2
    rw [hQ]
    simp only [ha, hb]
    linear_combination h2
  · intro q hq
    rw [hQ] at hq
    rw [mem_filter, hP]
    refine ⟨by linear_combination hq, q.1, by ring⟩
  · intro p hp
    rw [mem_filter] at hp
    obtain ⟨c, hc⟩ := hp.2
    ext <;> simp only <;> omega
  · intro q _
    ext <;> simp only <;> omega
  · intro p hp
    rw [mem_filter] at hp
    obtain ⟨c, hc⟩ := hp.2
    have ha : (p.1 + p.2) / 2 = c := by omega
    have hb : (p.1 - p.2) / 2 = c - p.2 := by omega
    simp only [ha, hb]
    rw [n25_fsg_sub, ← mul_assoc]
    rcases Int.even_or_odd c with h | h
    · rw [n25_fsg_even h]; ring
    · rw [n25_fsg_odd h]; ring

/-- `θ₃(q^s)θ₄(q^s) = θ₄(q^{2s})²`. -/
theorem n25_fth_mul {s : ℕ} (hs : 0 < s) :
    n25_fth s (fun _ ↦ 1) * n25_fth s n25_fsg =
      n25_fth (2 * s) n25_fsg * n25_fth (2 * s) n25_fsg := by
  ext N
  rw [n25_fcoeff_mul hs, n25_fcoeff_mul (by omega)]
  simp only [one_mul]
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  apply n25_fsum_swap (s := s) (N := N)
  · intro p
    rw [mem_filter, mem_product]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨n25_fbox hs ?_, n25_fbox hs ?_⟩, h⟩⟩
    · nlinarith [sq_nonneg p.2]
    · nlinarith [sq_nonneg p.1]
  · intro p
    rw [mem_filter, mem_product]
    push_cast
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨n25_fbox hs ?_, n25_fbox hs ?_⟩, h⟩⟩
    · nlinarith [sq_nonneg p.2, sq_nonneg p.1]
    · nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- `Σ_{k∈ℤ} w(k) q^{sk²} = 1 + 2Σ_{k≥1} w(k) q^{sk²}` for even `w` with `w(0) = 1`. -/
theorem n25_fth_eq (s : ℕ) {w : ℤ → ℤ} (h0 : w 0 = 1) (hw : ∀ k, w (-k) = w k) :
    n25_fth s w = 1 + 2 * n25_fhalf s w := by
  ext n
  rw [two_mul, map_add, map_add, n25_fth, n25_fhalf, coeff_mk, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (Icc (-((0 : ℕ) : ℤ)) (0 : ℕ)).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = (0 : ℕ)) =
        {0} := by
      ext k
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩
        push_cast at h1 h2
        omega
      · rintro rfl
        simp
    rw [e]
    simp [h0]
  · have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rw [ite_eq_right (by omega), zero_add,
      ← sum_filter_add_sum_filter_not _ (fun k : ℤ ↦ 0 < k)]
    have e1 : ((Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = n)).filter
        (fun k : ℤ ↦ 0 < k) = (Icc (1 : ℤ) n).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = n) := by
      ext k
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩
        exact ⟨⟨by omega, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨by omega, h2⟩, h3⟩, by omega⟩
    have e2 : ∑ k ∈ ((Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = n)).filter
        (fun k : ℤ ↦ ¬ 0 < k), w k =
        ∑ k ∈ ((Icc (-(n : ℤ)) n).filter (fun k : ℤ ↦ (s : ℤ) * k ^ 2 = n)).filter
        (fun k : ℤ ↦ 0 < k), w k := by
      refine sum_nbij' (fun k ↦ -k) (fun k ↦ -k) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_Icc] at hk ⊢
        have h1 : k ≠ 0 := by
          rintro rfl
          have := hk.1.2
          simp at this
          omega
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [neg_sq]
        exact hk.1.2
      · intro k hk
        simp only [mem_filter, mem_Icc] at hk ⊢
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [neg_sq]
        exact hk.1.2
      · intro k _
        exact neg_neg k
      · intro k _
        exact neg_neg k
      · intro k _
        exact (hw k).symm
    rw [e2, e1]

theorem n25_fcoeff_half_odd (w : ℤ → ℤ) {n : ℕ} (hn : n % 2 = 1) :
    coeff n (n25_fhalf 2 w) = 0 := by
  rw [n25_fhalf, coeff_mk]
  apply sum_eq_zero
  intro k hk
  exfalso
  have h := (mem_filter.mp hk).2
  push_cast at h
  omega

/-- For `n ≥ 1`: `Σ_{k≥1, k² = n} w(k)` is `w(√n)` if `n` is a square and `0` otherwise. -/
theorem n25_fhalf_one (w : ℤ → ℤ) {n : ℕ} (hn : 0 < n) :
    coeff n (n25_fhalf 1 w) = if IsSquare n then w n.sqrt else 0 := by
  rw [n25_fhalf, coeff_mk]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    have hr : 0 < r := Nat.pos_of_mul_pos_left hn
    have hr' : (0 : ℤ) < r := by exact_mod_cast hr
    have e : (Icc (1 : ℤ) ((r * r : ℕ) : ℤ)).filter
        (fun k : ℤ ↦ ((1 : ℕ) : ℤ) * k ^ 2 = ((r * r : ℕ) : ℤ)) = {(r : ℤ)} := by
      ext k
      simp only [mem_filter, mem_Icc, mem_singleton]
      push_cast
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        have h3 : (k - r) * (k + r) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with h4 | h4 <;> omega
      · rintro rfl
        refine ⟨⟨by omega, by nlinarith⟩, by ring⟩
    rw [e, sum_singleton, Nat.sqrt_eq]
  · apply sum_eq_zero
    intro k hk
    exfalso
    apply h
    simp only [mem_filter, mem_Icc] at hk
    refine ⟨k.toNat, ?_⟩
    have h2 := hk.2
    push_cast at h2
    zify
    rw [Int.toNat_of_nonneg (by omega)]
    linarith

/-- `θ₃(0, q) = Σ_{k∈ℤ} q^{k²}`. -/
theorem n25_fθ3 : PowerSeries.mk n25_θ3c = n25_fth 1 (fun _ ↦ 1) := by
  rw [n25_fth_eq 1 rfl (fun _ ↦ rfl)]
  ext n
  rw [coeff_mk, two_mul, map_add, map_add, coeff_one, n25_θ3c]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n25_fhalf]
  · rw [n25_fhalf_one _ hn]
    simp only [hn.ne', ↓reduceIte]
    split_ifs <;> norm_num

/-- `θ₄(0, q) = Σ_{k∈ℤ} (−1)^k q^{k²}`. -/
theorem n25_fθ4 : PowerSeries.mk n25_θ4c = n25_fth 1 n25_fsg := by
  rw [n25_fth_eq 1 (by simp [n25_fsg]) n25_fsg_neg]
  ext n
  rw [coeff_mk, two_mul, map_add, map_add, coeff_one, n25_θ4c]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n25_fhalf]
  · rw [n25_fhalf_one _ hn]
    simp only [hn.ne', ↓reduceIte]
    split_ifs
    · simp only [n25_fsg, Int.natAbs_natCast]
      ring
    · norm_num

theorem n25_fθ3c_eq_zero {n : ℕ} (hn : n % 4 = 2 ∨ n % 4 = 3) : n25_θ3c n = 0 := by
  rw [n25_θ3c, ite_eq_right (by omega), ite_eq_right]
  rintro ⟨r, rfl⟩
  have h : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Nat.mul_mod, h] at hn

theorem n25_fθ3c_four (n : ℕ) : n25_θ3c (4 * n) = n25_θ3c n := by
  have h : IsSquare (4 * n) ↔ IsSquare n := by
    constructor
    · rintro ⟨r, hr⟩
      have h2 : r % 2 = 0 := by
        by_contra h2
        have h3 : (r * r) % 2 = 1 := by
          rw [Nat.mul_mod, show r % 2 = 1 by omega]
        omega
      obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
      exact ⟨t, by nlinarith⟩
    · rintro ⟨t, rfl⟩
      exact ⟨2 * t, by ring⟩
  simp only [n25_θ3c, h]
  by_cases h0 : n = 0
  · simp [h0]
  · rw [ite_eq_right (by omega), ite_eq_right h0]

/-! ## `θ₄(q)θ₃(q)θ₃(q²)² = θ₄(q⁴)⁴` and the classes modulo `4` -/

theorem n25_fodd_mul {f g : ℤ⟦X⟧} (hf : ∀ n, n % 2 = 1 → coeff n f = 0)
    (hg : ∀ n, n % 2 = 1 → coeff n g = 0) : ∀ n, n % 2 = 1 → coeff n (f * g) = 0 := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  intro p hp
  rw [mem_antidiagonal] at hp
  by_cases h : p.1 % 2 = 1
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- For every `E ∈ ℤ⟦X⟧`: `E = θ₃·(θ₄E) + 4(θ₄E)U + 8Z`, where `U = S₂ + S₂²`,
`S₂ = Σ_{k≥1} q^{2k²}`, has only even exponents. (From `θ₄(q)θ₃(q)θ₃(q²)² = θ₄(q⁴)⁴`,
`θ₄(q⁴) = 1 + 2S₄`, `θ₃(q²) = 1 + 2S₂`, `θ₃(q) = 1 + 2S₁`.) -/
theorem n25_fdecomp (E : ℤ⟦X⟧) : ∃ U Z : ℤ⟦X⟧, (∀ n, n % 2 = 1 → coeff n U = 0) ∧
    E = PowerSeries.mk n25_θ3c * (PowerSeries.mk n25_θ4c * E) +
      C (4 : ℤ) * (PowerSeries.mk n25_θ4c * E * U) + C (8 : ℤ) * Z := by
  have h1 := n25_fth_mul one_pos
  have h2 := n25_fth_mul (show 0 < 2 by norm_num)
  rw [← n25_fθ3, ← n25_fθ4] at h1
  norm_num at h1 h2
  have e2 := n25_fth_eq 2 (w := fun _ ↦ 1) rfl (fun _ ↦ rfl)
  have e4 := n25_fth_eq 4 (by simp [n25_fsg]) n25_fsg_neg
  have e3 : PowerSeries.mk n25_θ3c = 1 + 2 * n25_fhalf 1 (fun _ ↦ 1) := by
    rw [n25_fθ3]
    exact n25_fth_eq 1 rfl (fun _ ↦ rfl)
  have key : PowerSeries.mk n25_θ4c * PowerSeries.mk n25_θ3c * n25_fth 2 (fun _ ↦ 1) ^ 2 =
      n25_fth 4 n25_fsg ^ 4 := by
    linear_combination (n25_fth 2 (fun _ ↦ 1) ^ 2) * h1 +
      (n25_fth 2 n25_fsg * n25_fth 2 (fun _ ↦ 1) + n25_fth 4 n25_fsg ^ 2) * h2
  rw [e2, e4, e3] at key
  have hodd : ∀ n, n % 2 = 1 → coeff n (n25_fhalf 2 (fun _ ↦ 1)) = 0 :=
    fun n h ↦ n25_fcoeff_half_odd _ h
  refine ⟨n25_fhalf 2 (fun _ ↦ 1) + n25_fhalf 2 (fun _ ↦ 1) * n25_fhalf 2 (fun _ ↦ 1),
    PowerSeries.mk n25_θ4c * E * n25_fhalf 1 (fun _ ↦ 1) *
        (n25_fhalf 2 (fun _ ↦ 1) + n25_fhalf 2 (fun _ ↦ 1) * n25_fhalf 2 (fun _ ↦ 1)) -
      E * (n25_fhalf 4 n25_fsg + 3 * n25_fhalf 4 n25_fsg ^ 2 + 4 * n25_fhalf 4 n25_fsg ^ 3 +
        2 * n25_fhalf 4 n25_fsg ^ 4), ?_, ?_⟩
  · intro n hn
    rw [map_add, hodd n hn, n25_fodd_mul hodd hodd n hn, add_zero]
  · rw [e3, show (C (4 : ℤ) : ℤ⟦X⟧) = 4 from map_ofNat C 4,
      show (C (8 : ℤ) : ℤ⟦X⟧) = 8 from map_ofNat C 8]
    linear_combination (-E) * key

theorem n25_fconv_eq (a b : ℕ → ℤ) (n : ℕ) :
    n25_conv a b n = ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem n25_fcoeff_mk_mul (a b : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk a * PowerSeries.mk b) = n25_conv a b n := by
  rw [coeff_mul, n25_fconv_eq]
  simp only [coeff_mk]

/-- If `t(i)a(j) = 0` for `i + j = 4k + r` unless `i ≡ 0`, `j ≡ r (mod 4)`, then
`(t·a)[4k + r] = Σ_{i+j=k} t(4i) a(4j + r)`. -/
theorem n25_fsection (t a : ℕ → ℤ) (r k : ℕ)
    (h : ∀ i j, i + j = 4 * k + r → (i % 4 ≠ 0 ∨ j % 4 ≠ r) → t i * a j = 0) :
    n25_conv t a (4 * k + r) = n25_conv (fun i ↦ t (4 * i)) (fun j ↦ a (4 * j + r)) k := by
  rw [n25_fconv_eq, n25_fconv_eq]
  have himg : ∑ p ∈ (antidiagonal k).image (fun p : ℕ × ℕ ↦ (4 * p.1, 4 * p.2 + r)),
      t p.1 * a p.2 = ∑ p ∈ antidiagonal k, t (4 * p.1) * a (4 * p.2 + r) := by
    apply sum_image
    intro x _ y _ hxy
    rw [Prod.ext_iff] at hxy
    simp only at hxy
    ext <;> omega
  rw [← himg]
  symm
  apply sum_subset
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [mem_antidiagonal] at hq ⊢
    simp only
    omega
  · intro p hp hnp
    rw [mem_antidiagonal] at hp
    apply h p.1 p.2 hp
    by_contra hcon
    apply hnp
    rw [mem_image]
    refine ⟨(p.1 / 4, p.2 / 4), ?_, ?_⟩
    · rw [mem_antidiagonal]
      omega
    · ext <;> simp only <;> omega

/-- The classes modulo `4` of `E` from those of `θ₄·E`: if `a = θ₄·E` (`E = Σ c(n) qⁿ`) vanishes
outside the classes `r` and `r + 1 (mod 4)` and is even on the class `r`, then
`c(4k + r) ≡ (θ₃ · Σ_j a(4j + r) q^j)[k] (mod 8)`. -/
theorem n25_fmod8 (c : ℕ → ℤ) (r : ℕ)
    (hvan : ∀ i, i % 4 ≠ r → i % 4 ≠ (r + 1) % 4 → n25_conv n25_θ4c c i = 0)
    (heven : ∀ k, Even (n25_conv n25_θ4c c (4 * k + r))) (k : ℕ) :
    c (4 * k + r) ≡
      n25_conv n25_θ3c (fun j ↦ n25_conv n25_θ4c c (4 * j + r)) k [ZMOD 8] := by
  obtain ⟨U, Z, hU, hdec⟩ := n25_fdecomp (PowerSeries.mk c)
  have hA : PowerSeries.mk n25_θ4c * PowerSeries.mk c =
      PowerSeries.mk (n25_conv n25_θ4c c) := by
    ext n
    rw [n25_fcoeff_mk_mul, coeff_mk]
  rw [hA] at hdec
  have h1 := congrArg (coeff (4 * k + r)) hdec
  rw [coeff_mk, map_add, map_add, n25_fcoeff_mk_mul, coeff_C_mul, coeff_C_mul] at h1
  have h2 : (2 : ℤ) ∣ coeff (4 * k + r) (PowerSeries.mk (n25_conv n25_θ4c c) * U) := by
    rw [coeff_mul]
    apply dvd_sum
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [coeff_mk]
    by_cases hp1 : p.1 % 4 = r
    · have h3 := heven (p.1 / 4)
      rw [show 4 * (p.1 / 4) + r = p.1 by omega] at h3
      exact Dvd.dvd.mul_right h3.two_dvd _
    · by_cases hp2 : p.1 % 4 = (r + 1) % 4
      · rw [hU p.2 (by omega), mul_zero]
        exact dvd_zero _
      · rw [hvan p.1 hp1 hp2, zero_mul]
        exact dvd_zero _
  have h3 : n25_conv n25_θ3c (n25_conv n25_θ4c c) (4 * k + r) =
      n25_conv n25_θ3c (fun j ↦ n25_conv n25_θ4c c (4 * j + r)) k := by
    rw [n25_fsection _ _ r k]
    · simp only [n25_fθ3c_four]
    · intro i j hij hne
      by_cases hi : i % 4 = 0 ∨ i % 4 = 1
      · rw [hvan j (by omega) (by omega), mul_zero]
      · rw [n25_fθ3c_eq_zero (by omega), zero_mul]
  obtain ⟨e, he⟩ := h2
  rw [h3, he] at h1
  rw [Int.modEq_iff_dvd]
  exact ⟨-(e + coeff (4 * k + r) Z), by rw [h1]; ring⟩

/-! ## Corollary 110 -/

/-- **v247 Corollary 110**, given Theorem 269. With `a_φ(m)`, `a_ψ(m)` the coefficients of
`θ₄(0, q)φ₁₀,even(q)` and `θ₄(0, q)ψ₁₀,even(q)` (`n25_faφ`, `n25_faψ`):

1. `a_φ(m) = 0` for `m ≡ 1, 2 (mod 4)` and `a_ψ(m) = 0` for `m ≡ 2, 3 (mod 4)`;
2. `a_φ(4k + 3)` and `a_ψ(4k)` are even for all `k`, and for all `k`
   `c(φ₁₀; 8k + 6) ≡ (θ₃ · A_{φ,3})[k] (mod 8)`, `c(ψ₁₀; 8k) ≡ (θ₃ · A_{ψ,0})[k] (mod 8)`,
   where `A_{φ,3} = Σ_j a_φ(4j + 3) q^j`, `A_{ψ,0} = Σ_j a_ψ(4j) q^j`.

Scope: Theorem 269 enters as the hypothesis `n25_HypT269` (the two identities coefficient by
coefficient, the right-hand sides as the finite sums `n25_cone10φ`, `n25_cone10ψ`; by
`n25_fmem_cone10Set` the box of the definition contains every point of the cone); it is not
proved here. The power series of the text are encoded by their coefficient sequences in `ℤ`:
`θ₃`, `θ₄` are `n25_θ3c`, `n25_θ4c`, products are Cauchy products `n25_conv`, and a congruence
of power series modulo `8` is the congruence of all coefficients. `A_{φ,3}, A_{ψ,0} ∈ 2ℤ⟦q⟧` is
stated as `Even` for every coefficient. All clauses of the corollary are covered; the proof
replaces the `4`-dissections of the text by `n25_fdecomp`, `n25_fmod8`.

[formalises: v247 Corollary 110 (given Theorem 269)] -/
theorem n25_corollary110 (h : n25_HypT269) :
    ((∀ m, m % 4 = 1 ∨ m % 4 = 2 → n25_faφ m = 0) ∧
      (∀ m, m % 4 = 2 ∨ m % 4 = 3 → n25_faψ m = 0)) ∧
    ((∀ k, Even (n25_faφ (4 * k + 3))) ∧ (∀ k, Even (n25_faψ (4 * k))) ∧
      (∀ k, n25_cφ (8 * k + 6) ≡
        n25_conv n25_θ3c (fun j ↦ n25_faφ (4 * j + 3)) k [ZMOD 8]) ∧
      (∀ k, n25_cψ (8 * k) ≡ n25_conv n25_θ3c (fun j ↦ n25_faψ (4 * j)) k [ZMOD 8])) := by
  obtain ⟨hφ, hψ⟩ := h
  have v1 : ∀ m, m % 4 = 1 ∨ m % 4 = 2 → n25_faφ m = 0 := fun m hm ↦ by
    rw [hφ, n25_fcone10φ_eq_zero hm]
  have v2 : ∀ m, m % 4 = 2 ∨ m % 4 = 3 → n25_faψ m = 0 := fun m hm ↦ by
    rw [hψ, n25_fcone10ψ_eq_zero hm]
  have e1 : ∀ k, Even (n25_faφ (4 * k + 3)) := fun k ↦ by
    rw [hφ]
    exact n25_fcone10φ_even k
  have e2 : ∀ k, Even (n25_faψ (4 * k)) := fun k ↦ by
    rw [hψ]
    exact n25_fcone10ψ_even k
  refine ⟨⟨v1, v2⟩, e1, e2, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 := n25_fmod8 (fun k ↦ n25_cφ (2 * k)) 3
      (fun i h1 h2 ↦ v1 i (by omega)) e1 k
    rw [show 8 * k + 6 = 2 * (4 * k + 3) by ring]
    exact h1
  · have h1 := n25_fmod8 (fun k ↦ n25_cψ (2 * k)) 0
      (fun i h1 h2 ↦ v2 i (by omega)) (fun k ↦ e2 k) k
    rw [show 8 * k = 2 * (4 * k + 0) by ring]
    exact h1

end MockTheta.N25
