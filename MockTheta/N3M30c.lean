module

public import MockTheta.K151C27
import Mathlib.Tactic

/-!
# v144 Observation M30 (c): the rules of `F₁` and `F₃` for `k = 5`, truncated

The rules of `F₁(5, ℓ)` and `F₃(5, ℓ)` grouped by `(s, κ)` (`n3_F1_hasSum`, `R3_hasSum`) sum to
`−𝒩⁻_{(11,β)}` and `+𝒩⁻_{(1,β)}` (Corollary 27 of v151). The terms outside a box `s ≤ S`,
`κ ≤ K` have high order: the order of the tuple terms is Theorem 141 (a) of v145 (`expo_eq`), that
of `u_{−κ}` is at least `κ` (in `Q`), and the minimum of the resulting quadratic form over the
integer points outside the box (`n3_ineqA`–`n3_ineqD`) is certified by `linarith` with the
inequalities `(x − t)(x − t − 1) ≥ 0` for integers.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.N3

open MockTheta.V152 MockTheta.ZS MockTheta.RS MockTheta.Paths

/-- `(x − t)(x − t − 1) ≥ 0` for integers. -/
lemma n3_cons (x t : ℤ) : 0 ≤ (x - t) * (x - t - 1) := by
  rcases le_or_gt x t with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

/-- The exponent bound `A`: `b = 0`, the tail `s > 26` or `κ > 30`, at least `152`. -/
lemma n3_ineqA (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (a b c m p κ : ℤ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcm : c ≤ m) (hp : 0 ≤ p) (hκ0 : 0 ≤ κ)
    (hκ : p + κ = 2 * a + chiR ℓ 0 + (2 * b + chiR ℓ 1) + (2 * c + chiR ℓ 2) + (2 * m + chiR ℓ 3) -
      0 * 4) (hcase : 26 < p ∨ 30 < κ) :
    152 ≤ 2 * ((a ^ 2 - a + chiR ℓ 0 * a) + (b ^ 2 - b + chiR ℓ 1 * b) +
      (c ^ 2 - c + chiR ℓ 2 * c)) +
      (m ^ 2 - 2 * m) + (p - m) ^ 2 + p + 2 * chiR ℓ 3 * m + 2 * κ := by
  interval_cases ℓ <;> simp only [chiR] at hκ ⊢ <;> norm_num at hκ ⊢ <;> rcases hcase with h | h
  all_goals first
    | linarith [n3_cons m (1), n3_cons m (2), n3_cons m (3), n3_cons a (-2), n3_cons a (-1),
      n3_cons b (-2), n3_cons b (-1), n3_cons c (-2), n3_cons c (-1), n3_cons (p - m) (3),
      n3_cons (p - m) (4)]
    | linarith [n3_cons m (2), n3_cons m (3), n3_cons a (2), n3_cons a (3), n3_cons b (2),
      n3_cons b (3), n3_cons c (2), n3_cons c (3), n3_cons (p - m) (-4)]

/-- The exponent bound `B`: `b = 0`, the tail `s > 18` or `κ > 16`, at least `54`. -/
lemma n3_ineqB (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (a b c m p κ : ℤ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcm : c ≤ m) (_hp : 0 ≤ p) (hκ0 : 0 ≤ κ)
    (hκ : p + κ = 2 * a + chiR ℓ 0 + (2 * b + chiR ℓ 1) + (2 * c + chiR ℓ 2) + (2 * m + chiR ℓ 3) -
      0 * 4) (hcase : 18 < p ∨ 16 < κ) :
    54 ≤ 2 * ((a ^ 2 - a + chiR ℓ 0 * a) + (b ^ 2 - b + chiR ℓ 1 * b) +
      (c ^ 2 - c + chiR ℓ 2 * c)) +
      (m ^ 2 - 2 * m) + (p - m) ^ 2 + p + 2 * chiR ℓ 3 * m + 2 * κ := by
  interval_cases ℓ <;> simp only [chiR] at hκ ⊢ <;> norm_num at hκ ⊢ <;> rcases hcase with h | h
  all_goals first
    | linarith [n3_cons m (-1), n3_cons m (0), n3_cons m (1), n3_cons a (-2), n3_cons a (-1),
      n3_cons b (-2), n3_cons b (-1), n3_cons c (-2), n3_cons c (-1), n3_cons (p - m) (1),
      n3_cons (p - m) (2)]
    | linarith [n3_cons m (0), n3_cons m (1), n3_cons m (2), n3_cons a (0), n3_cons a (1),
      n3_cons a (2), n3_cons b (0), n3_cons b (1), n3_cons b (2), n3_cons c (0), n3_cons c (1),
      n3_cons c (2), n3_cons (p - m) (-3), n3_cons (p - m) (-2)]

/-- The exponent bound `C`: `b = 1`, the tail `s > 26` or `κ > 29`, at least `112`. -/
lemma n3_ineqC (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (a b c m p κ : ℤ) (_ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcm : c ≤ m) (_hp : 0 ≤ p) (hκ0 : 0 ≤ κ)
    (hκ : p + κ = 2 * a + chiR ℓ 0 + (2 * b + chiR ℓ 1) + (2 * c + chiR ℓ 2) + (2 * m + chiR ℓ 3) -
      1 * 4) (hcase : 26 < p ∨ 29 < κ) :
    112 ≤ 2 * ((a ^ 2 - a + chiR ℓ 0 * a) + (b ^ 2 - b + chiR ℓ 1 * b) +
      (c ^ 2 - c + chiR ℓ 2 * c)) +
      (m ^ 2 - 2 * m) + (p - m) ^ 2 + p + 2 * chiR ℓ 3 * m := by
  interval_cases ℓ <;> simp only [chiR] at hκ ⊢ <;> norm_num at hκ ⊢ <;> rcases hcase with h | h
  all_goals first
    | linarith [n3_cons m (1), n3_cons m (2), n3_cons m (3), n3_cons a (-1), n3_cons a (0),
      n3_cons b (-1), n3_cons b (0), n3_cons c (-1), n3_cons c (0), n3_cons (p - m) (1),
      n3_cons (p - m) (2)]
    | linarith [n3_cons m (2), n3_cons m (3), n3_cons m (4), n3_cons a (2), n3_cons a (3),
      n3_cons a (4), n3_cons b (2), n3_cons b (3), n3_cons b (4), n3_cons c (2), n3_cons c (3),
      n3_cons c (4), n3_cons (p - m) (-5), n3_cons (p - m) (-4)]

/-- The exponent bound `D`: `b = 1`, the tail `s > 18` or `κ > 15`, at least `32`. -/
lemma n3_ineqD (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (a b c m p κ : ℤ) (_ha : 0 ≤ a) (_hab : a ≤ b)
    (_hbc : b ≤ c) (hcm : c ≤ m) (_hp : 0 ≤ p) (hκ0 : 0 ≤ κ)
    (hκ : p + κ = 2 * a + chiR ℓ 0 + (2 * b + chiR ℓ 1) + (2 * c + chiR ℓ 2) + (2 * m + chiR ℓ 3) -
      1 * 4) (hcase : 18 < p ∨ 15 < κ) :
    32 ≤ 2 * ((a ^ 2 - a + chiR ℓ 0 * a) + (b ^ 2 - b + chiR ℓ 1 * b) +
      (c ^ 2 - c + chiR ℓ 2 * c)) +
      (m ^ 2 - 2 * m) + (p - m) ^ 2 + p + 2 * chiR ℓ 3 * m := by
  interval_cases ℓ <;> simp only [chiR] at hκ ⊢ <;> norm_num at hκ ⊢ <;> rcases hcase with h | h
  all_goals first
    | linarith [n3_cons m (-1), n3_cons m (0), n3_cons m (1), n3_cons a (-1), n3_cons a (0),
      n3_cons b (-1), n3_cons b (0), n3_cons c (-1), n3_cons c (0), n3_cons (p - m) (-1),
      n3_cons (p - m) (0)]
    | linarith [n3_cons m (1), n3_cons m (2), n3_cons a (1), n3_cons a (2), n3_cons b (1),
      n3_cons b (2), n3_cons c (1), n3_cons c (2), n3_cons (p - m) (-3), n3_cons (p - m) (-2)]

/-! ## The exponents of the tuples -/

lemma n3_expo3 (ℓ b : ℕ) (hb : b ≤ 1) (e : ℕ → ℕ) (κ : ℤ) :
    -expo ℓ b 3 e κ = 2 * (((nN e 0 : ℤ) ^ 2 - nN e 0 + chiR ℓ 0 * nN e 0) +
      ((nN e 1 : ℤ) ^ 2 - nN e 1 + chiR ℓ 1 * nN e 1) +
      ((nN e 2 : ℤ) ^ 2 - nN e 2 + chiR ℓ 2 * nN e 2)) +
      ((nN e 3 : ℤ) ^ 2 - 2 * nN e 3) + (cN ℓ b e 3 - κ - nN e 3) ^ 2 + (cN ℓ b e 3 - κ) +
      2 * chiR ℓ 3 * nN e 3 := by
  rw [expo_eq ℓ b 3 hb, neg_neg]
  simp only [sum_range_succ, sum_range_zero, zero_add]

lemma n3_cN3 (ℓ b : ℕ) (e : ℕ → ℕ) :
    cN ℓ b e 3 = 2 * (nN e 0 : ℤ) + chiR ℓ 0 + (2 * (nN e 1 : ℤ) + chiR ℓ 1) +
      (2 * (nN e 2 : ℤ) + chiR ℓ 2) + (2 * (nN e 3 : ℤ) + chiR ℓ 3) - b * 4 := by
  simp only [cN, sum_range_succ, sum_range_zero, zero_add]
  push_cast; ring

lemma n3_mono (e : ℕ → ℕ) :
    0 ≤ (nN e 0 : ℤ) ∧ (nN e 0 : ℤ) ≤ nN e 1 ∧ (nN e 1 : ℤ) ≤ nN e 2 ∧ (nN e 2 : ℤ) ≤ nN e 3 :=
  ⟨by positivity, by exact_mod_cast nN_le_nN e (by omega), by exact_mod_cast nN_le_nN e (by omega),
    by exact_mod_cast nN_le_nN e (by omega)⟩

/-! ## Valuations -/

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The ultrametric inequality for a convergent sum over any index type. -/
lemma n3_v_le_of_hasSum {ι : Type*} {f : ι → K⸨X⸩} {s : K⸨X⸩} (hf : HasSum f s) (a : ℤ)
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

lemma n3_v_le_of_tsum {ι : Type*} {f : ι → K⸨X⸩} (a : ℤ) (h : ∀ i, Valued.v (f i) ≤ exp a) :
    Valued.v (∑' i, f i) ≤ exp a := by
  by_cases hs : Summable f
  · exact n3_v_le_of_hasSum hs.hasSum a h
  · rw [tsum_eq_zero_of_not_summable hs, map_zero]; exact zero_le

/-- `v(T[c, κ]) ≤ exp a` if every tuple with `c` has `expo ≤ a` at `κ`. -/
lemma n3_v_Tgen (ℓ b K' : ℕ) (c κ a : ℤ)
    (h : ∀ d : Fin (K' + 1) → ℕ, cN ℓ b (extD d) K' = c → 0 ≤ κ → κ ≤ c →
      expo ℓ b K' (extD d) κ ≤ a) :
    Valued.v (Tgen (K := K) ℓ b K' c κ) ≤ exp a := by
  refine n3_v_le_of_tsum a fun d ↦ ?_
  have := v_coeff_hN_expo (K := K) ℓ b K' (extD d.1) κ
  rw [← polF] at this
  split_ifs at this with hk
  · exact this.trans (exp_le_exp.2 (h d.1 d.2 hk.1 (d.2 ▸ hk.2)))
  · exact this.trans zero_le

/-- Truncating a convergent sum over `ℕ × ℕ` to a finite set: the error is bounded by the terms
outside. -/
lemma n3_trunc {f : ℕ × ℕ → K⸨X⸩} {A : K⸨X⸩} (hf : HasSum f A) (B : Finset (ℕ × ℕ)) (N : ℤ)
    (h : ∀ p ∉ B, Valued.v (f p) ≤ exp (-N)) : Valued.v (∑ p ∈ B, f p - A) ≤ exp (-N) := by
  have h1 := hf.summable.sum_add_tsum_compl (s := B)
  rw [hf.tsum_eq] at h1
  rw [← h1, sub_add_cancel_left, Valuation.map_neg]
  exact n3_v_le_of_tsum _ fun p ↦ h p.1 p.2

/-! ## The rule of `F₁` summed by `(s, κ)` -/

/-- `rule(F₁(k, ℓ)) = Σ_{s, κ ≥ 0} T_ℓ[s, κ]·u_{−κ}`. -/
lemma n3_F1_hasSum (K' ℓ : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦ Tgen (K := K) ℓ 0 K' ((p.1 : ℤ) + p.2) p.2 * 𝓛 (uK p.2))
      (ruleB K' ℓ 1) := by
  set f := fun q : ℤ × ℤ ↦
    Tgen (K := K) ℓ 0 K' (q.1 + q.2) q.2 * Lam uZ (1 * LaurentPolynomial.T q.2)
  set g : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hg : Function.Injective g := fun p q h ↦ by
    simp only [g, Prod.ext_iff, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hf : ∀ x ∉ Set.range g, f x = 0 := by
    rintro ⟨σ, κ⟩ hx
    have : σ < 0 ∨ κ < 0 := by
      by_contra h
      push Not at h
      exact hx ⟨(σ.toNat, κ.toNat), by simp [g, Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2]⟩
    simp only [f]
    rw [Tgen_eq_zero _ _ _ (by omega), zero_mul]
  have hN := (hg.hasSum_iff hf).2 (ruleB_group (K := K) K' ℓ 1)
  convert hN using 1
  funext p
  simp only [f, g, Function.comp_apply]
  rw [one_mul, show (LaurentPolynomial.T (p.2 : ℤ) : LaurentPolynomial K⸨X⸩) =
    LaurentPolynomial.C 1 * LaurentPolynomial.T (p.2 : ℤ) by simp, Lam_CT, one_mul, uZ_neg]

/-- The exponent inequality for the tail of a box (`b`, the bound `N` for `−expo + w·2κ`). -/
def n3_Ineq (ℓ b w S Kc : ℕ) (N : ℤ) : Prop :=
  ∀ a b' c m p κ : ℤ, 0 ≤ a → a ≤ b' → b' ≤ c → c ≤ m → 0 ≤ p → 0 ≤ κ →
    p + κ = 2 * a + chiR ℓ 0 + (2 * b' + chiR ℓ 1) + (2 * c + chiR ℓ 2) + (2 * m + chiR ℓ 3) -
      b * 4 → (S < p ∨ Kc < κ) →
    N ≤ 2 * ((a ^ 2 - a + chiR ℓ 0 * a) + (b' ^ 2 - b' + chiR ℓ 1 * b') +
      (c ^ 2 - c + chiR ℓ 2 * c)) + (m ^ 2 - 2 * m) + (p - m) ^ 2 + p + 2 * chiR ℓ 3 * m +
      w * (2 * κ)

lemma n3_expo_le (ℓ b w S Kc : ℕ) (hb : b ≤ 1) (N : ℤ) (hI : n3_Ineq ℓ b w S Kc N)
    (d : Fin 4 → ℕ) (s κ : ℤ) (hc : cN ℓ b (extD d) 3 = s + κ) (hκ0 : 0 ≤ κ) (hs0 : 0 ≤ s)
    (hcase : S < s ∨ Kc < κ) : expo ℓ b 3 (extD d) κ ≤ -N + w * (2 * κ) := by
  have h1 := n3_expo3 ℓ b hb (extD d) κ
  have h2 := n3_cN3 ℓ b (extD d)
  obtain ⟨m0, m1, m2, m3⟩ := n3_mono (extD d)
  have := hI _ _ _ _ s κ m0 m1 m2 m3 hs0 hκ0 (by rw [← hc, h2]) hcase
  rw [hc, show s + κ - κ = s by ring] at h1
  linarith

/-- **`F₁`, truncated**: the box `s ≤ S`, `κ ≤ Kc` of `Σ T_ℓ[s, κ]·u_{−κ}` differs from
`rule(F₁(5, ℓ)) = −𝒩⁻_{(11, β)}` by `O(s^N)`. -/
lemma n3_F1_trunc (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (S Kc : ℕ) (N : ℤ)
    (hI : n3_Ineq ℓ 0 1 S Kc N) :
    Valued.v (∑ s ∈ range (S + 1), ∑ κ ∈ range (Kc + 1),
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * 𝓛 (uK κ) +
        𝓛 (NminusG 5 11 (11 - 2 * ℓ))) ≤ exp (-N) := by
  have hR : ruleB (K := K) 3 ℓ 1 = -𝓛 (NminusG 5 11 (11 - 2 * ℓ)) := by
    rw [(corollary27 (K := K) h2 3 ℓ hℓ1 (by omega)).2.1.1]; norm_num
  rw [← sum_product (range (S + 1)) (range (Kc + 1))
    (fun p : ℕ × ℕ ↦ Tgen (K := K) ℓ 0 3 ((p.1 : ℤ) + p.2) p.2 * 𝓛 (uK p.2)),
    ← sub_neg_eq_add, ← hR]
  refine n3_trunc (n3_F1_hasSum 3 ℓ) _ N fun p hp ↦ ?_
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
  rw [map_mul, ← uZ_neg]
  calc Valued.v (Tgen (K := K) ℓ 0 3 ((p.1 : ℤ) + p.2) p.2) * Valued.v (uZ (K := K) (-(p.2 : ℤ)))
      ≤ exp (-N + 1 * (2 * (p.2 : ℤ))) * exp (-(2 * (p.2 : ℤ))) :=
        mul_le_mul' (n3_v_Tgen ℓ 0 3 _ _ _ fun d hd _ _ ↦
          n3_expo_le ℓ 0 1 S Kc (by norm_num) N hI d p.1 p.2 hd (by positivity) (by positivity)
            (by omega)) (v_uZ_neg _)
    _ = exp (-N) := by rw [← exp_add]; congr 1; ring

/-- **`F₃`, truncated**: the box `s ≤ S`, `1 ≤ κ ≤ Kc` of `Σ T³_ℓ[s, κ]·u_{−κ}` differs from
`R³_{5,ℓ} = +𝒩⁻_{(1, β)}` by `O(s^N)`. -/
lemma n3_F3_trunc (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) (S Kc : ℕ) (N : ℤ)
    (hI : n3_Ineq ℓ 1 0 S Kc N) :
    Valued.v (∑ s ∈ range (S + 1), ∑ κ ∈ range (Kc + 1),
      T3 (K := K) ℓ 3 s (κ + 1) * 𝓛 (uK (κ + 1)) -
        𝓛 (NminusG 5 1 (11 - 2 * ℓ))) ≤ exp (-N) := by
  have hR : R3 (K := K) 3 ℓ = 𝓛 (NminusG 5 1 (11 - 2 * ℓ)) := by
    rw [(corollary27 (K := K) h2 3 ℓ hℓ1 (by omega)).2.1.2]; norm_num
  rw [← sum_product (range (S + 1)) (range (Kc + 1))
    (fun p : ℕ × ℕ ↦ T3 (K := K) ℓ 3 p.1 (p.2 + 1) * 𝓛 (uK (p.2 + 1))), ← hR]
  refine n3_trunc (R3_hasSum 3 ℓ) _ N fun p hp ↦ ?_
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
  have hT : T3 (K := K) ℓ 3 p.1 (p.2 + 1) =
      -((sL : K⸨X⸩) ^ 2) ^ (-((p.2 : ℤ) + 1)) * Tgen (K := K) ℓ 1 3 ((p.1 : ℤ) + p.2) p.2 := by
    rw [T3]; push_cast; ring_nf
  rw [hT, map_mul, map_mul, Valuation.map_neg, v_Q_zpow, ← uZ_neg]
  calc exp (-(2 * -((p.2 : ℤ) + 1))) * Valued.v (Tgen (K := K) ℓ 1 3 ((p.1 : ℤ) + p.2) p.2) *
        Valued.v (uZ (K := K) (-((p.2 + 1 : ℕ) : ℤ)))
      ≤ exp (-(2 * -((p.2 : ℤ) + 1))) * exp (-N + 0 * (2 * (p.2 : ℤ))) *
          exp (-(2 * ((p.2 + 1 : ℕ) : ℤ))) :=
        mul_le_mul' (mul_le_mul' le_rfl (n3_v_Tgen ℓ 1 3 _ _ _ fun d hd _ _ ↦
          n3_expo_le ℓ 1 0 S Kc le_rfl N hI d p.1 p.2 hd (by positivity) (by positivity)
            (by omega))) (v_uZ_neg _)
    _ = exp (-N) := by rw [← exp_add, ← exp_add]; congr 1; push_cast; ring

lemma n3_IneqA (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) : n3_Ineq ℓ 0 1 26 30 152 :=
  fun a b c m p κ h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
    have := n3_ineqA ℓ hℓ1 hℓ a b c m p κ h1 h2 h3 h4 h5 h6 (by push_cast at h7 ⊢; linarith) h8
    push_cast; linarith

lemma n3_IneqB (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) : n3_Ineq ℓ 0 1 18 16 54 :=
  fun a b c m p κ h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
    have := n3_ineqB ℓ hℓ1 hℓ a b c m p κ h1 h2 h3 h4 h5 h6 (by push_cast at h7 ⊢; linarith) h8
    push_cast; linarith

lemma n3_IneqC (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) : n3_Ineq ℓ 1 0 26 29 112 :=
  fun a b c m p κ h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
    have := n3_ineqC ℓ hℓ1 hℓ a b c m p κ h1 h2 h3 h4 h5 h6 (by push_cast at h7 ⊢; linarith) h8
    push_cast; linarith

lemma n3_IneqD (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 5) : n3_Ineq ℓ 1 0 18 15 32 :=
  fun a b c m p κ h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
    have := n3_ineqD ℓ hℓ1 hℓ a b c m p κ h1 h2 h3 h4 h5 h6 (by push_cast at h7 ⊢; linarith) h8
    push_cast; linarith

lemma n3_coeff_of_v {f : K⸨X⸩} {N : ℤ} (h : Valued.v f ≤ exp (-N)) :
    ∀ n : ℤ, n < N → f.coeff n = 0 :=
  (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).1 h

/-- **Observation M30 (c)** (v144), the bounds: for `k = 5` and every `1 ≤ ℓ ≤ 5`
(`β = 11 − 2ℓ`), in `K((s))`, `Q = s²`,
`Σ_{s ≤ 26, κ ≤ 30} T_ℓ[s, κ]·u_{−κ} = −𝒩⁻_{(11,β)} + O(Q⁷⁶)` and
`Σ_{s ≤ 26, 1 ≤ κ ≤ 30} T³_ℓ[s, κ]·u_{−κ} = +𝒩⁻_{(1,β)} + O(Q⁵⁶)`; with the cut `s ≤ 18`,
`κ ≤ 16` the agreement holds below `Q²⁷` and `Q¹⁶`.

Scope: `K` a field with `2 ≠ 0`; `O(Q^N)` is "the coefficients of `s^n`, `n < 2N`, vanish".
`T_ℓ[s, κ]` is `Tgen ℓ 0 3 (s + κ) κ` (the coefficient of `u_{−κ}` in the terms of the rule of
`F₁(5, ℓ)` with `j = s`, `MockTheta.RuleGroup`), `T³_ℓ[s, κ]` is `T3 ℓ 3 s κ` (Corollary 23),
`u_{−κ} = uK κ`, `𝒩⁻` is `NminusG`; the terms are those of the rule of v101 grouped by `(s, κ)`.
The bounds hold for every `ℓ` (they are attained for `ℓ = 1`). Not proved: that with the cut the
agreement *ends* at `Q²⁷` and `Q¹⁶`, that is the nonvanishing of the coefficients of `s⁵⁴`,
`s³²` of the two differences ("so the first differences come from the cut").

[formalises: v144 Observation M30 (c, the bounds)] -/
theorem n3_m30c_bounds {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ 5) :
    (∀ n : ℤ, n < 152 → (∑ s ∈ range 27, ∑ κ ∈ range 31,
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * HahnSeries.ofPowerSeries ℤ K (uK κ) +
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 11 (11 - 2 * ℓ))).coeff n = 0) ∧
    (∀ n : ℤ, n < 112 → (∑ s ∈ range 27, ∑ κ ∈ range 30,
      T3 (K := K) ℓ 3 s (κ + 1) * HahnSeries.ofPowerSeries ℤ K (uK (κ + 1)) -
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 1 (11 - 2 * ℓ))).coeff n = 0) ∧
    (∀ n : ℤ, n < 54 → (∑ s ∈ range 19, ∑ κ ∈ range 17,
      Tgen (K := K) ℓ 0 3 ((s : ℤ) + κ) κ * HahnSeries.ofPowerSeries ℤ K (uK κ) +
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 11 (11 - 2 * ℓ))).coeff n = 0) ∧
    (∀ n : ℤ, n < 32 → (∑ s ∈ range 19, ∑ κ ∈ range 16,
      T3 (K := K) ℓ 3 s (κ + 1) * HahnSeries.ofPowerSeries ℤ K (uK (κ + 1)) -
        HahnSeries.ofPowerSeries ℤ K (NminusG 5 1 (11 - 2 * ℓ))).coeff n = 0) :=
  ⟨n3_coeff_of_v (n3_F1_trunc h2 ℓ hℓ1 hℓ 26 30 152 (n3_IneqA ℓ hℓ1 hℓ)),
    n3_coeff_of_v (n3_F3_trunc h2 ℓ hℓ1 hℓ 26 29 112 (n3_IneqC ℓ hℓ1 hℓ)),
    n3_coeff_of_v (n3_F1_trunc h2 ℓ hℓ1 hℓ 18 16 54 (n3_IneqB ℓ hℓ1 hℓ)),
    n3_coeff_of_v (n3_F3_trunc h2 ℓ hℓ1 hℓ 18 15 32 (n3_IneqD ℓ hℓ1 hℓ))⟩

end MockTheta.N3
