module

public import MockTheta.T244
public import MockTheta.Theorem113
public import QSeries.Identities.QGauss
import Mathlib.Tactic

/-!
# v244 Lemma P329 (b): four Hecke–Rogers identities

In `K⸨X⸩` (`q = X`, any field `K`):

  `θ₄ψ₀ = Σ_{3|10r+1| > 5|6s+1|} sgn(10r + 1)(−1)^s q^{(5r² + r − 3s² − s)/2}`,
  `θ₄ψ₁ = Σ_{3|10r+3| > 5|6s+1|} sgn(10r + 3)(−1)^s q^{(5r² + 3r − 3s² − s)/2}`,
  `−F₃(1, 1; q) = Σ_{3|10r+1| > 5|6s+1|} (−1)^{r+s} q^{(5r² + r − 3s² − s)/2}`,
  `F₁(1, 1; q) = Σ_{3|10r+3| > 5|6s+1|} (−1)^{r+s} q^{(5r² + 3r − 3s² − s)/2}`,

from the two Bailey pairs of Lemma P329 (a) (`T2.lemmaP329_a`) and Bailey's lemma with
`ρ₂ → ∞` in the form `Σ δ_n β_n = Σ α_r γ_r` (`V105.transfer`); the `γ_r` are evaluated by the
`₁φ₁` summation (`QSeries.Identities.hasSum_qGauss_limit`) for `ρ₁ = −q, −1`, and by
`V105.gamma2`, `V105.gamma0` for `ρ₁ = q` and `ρ₁ → 1`.
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

namespace MockTheta.T4

open Theorem31 PropN V104 V105 T2

variable {K : Type*} [Field K]

/-! ## The cone sums -/

/-- The cone `3|10r + c| > 5|6s + 1|`. -/
abbrev t4_cone (c r s : ℤ) : Prop := 5 * |6 * s + 1| < 3 * |10 * r + c|

/-- `(5r² + cr)/2 − s(3s + 1)/2`. -/
def t4_e (c r s : ℤ) : ℤ := (5 * r ^ 2 + c * r) / 2 - t2_pent s

lemma t4_two_half (c r : ℤ) (hc : Odd c) : 2 * ((5 * r ^ 2 + c * r) / 2) = 5 * r ^ 2 + c * r := by
  apply Int.mul_ediv_cancel'
  obtain ⟨d, rfl⟩ := hc
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self r
  exact ⟨2 * r ^ 2 + d * r + t, by linear_combination ht⟩

lemma t4_two_e (c r s : ℤ) (hc : Odd c) : 2 * t4_e c r s = 5 * r ^ 2 + c * r - s * (3 * s + 1) := by
  rw [t4_e, mul_sub, t4_two_half c r hc, t2_pent_two]

/-- The term of the cone sum with weight `w(r)`. -/
noncomputable def t4_g (c : ℤ) (w : ℤ → K⸨X⸩) (x : ℤ × ℤ) : K⸨X⸩ :=
  if t4_cone c x.1 x.2 then w x.1 * (-1) ^ x.2 * (pp : K⸨X⸩) ^ t4_e c x.1 x.2 else 0

/-- `Σ_{3|10r+c| > 5|6s+1|} w(r)(−1)^s q^{(5r² + cr − 3s² − s)/2}`. -/
noncomputable def t4_N (c : ℤ) (w : ℤ → K⸨X⸩) : K⸨X⸩ := ∑' x : ℤ × ℤ, t4_g c w x

lemma t4_cone_bound {c r s : ℤ} (hc : c = 1 ∨ c = 3) (h : t4_cone c r s) :
    -(|r| + 1) ≤ s ∧ s ≤ |r| + 1 := by
  have h1 : |10 * r + c| ≤ 10 * |r| + 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    rcases hc with rfl | rfl <;> norm_num
  have h2 : 5 * |6 * s + 1| < 3 * (10 * |r| + 3) := by unfold t4_cone at h; linarith
  rcases abs_cases (6 * s + 1) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases abs_cases r with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> rw [h3, h4] at h2 <;> rw [h4] <;> omega

lemma t4_cone_e {c r s D : ℤ} (hc : c = 1 ∨ c = 3) (h : t4_cone c r s) (he : t4_e c r s < D) :
    r ≤ |D| + 2 ∧ -r ≤ |D| + 2 := by
  have hc' : Odd c := by rcases hc with rfl | rfl <;> decide
  have h2e := t4_two_e c r s hc'
  have hsq : (5 * (6 * s + 1)) ^ 2 < (3 * (10 * r + c)) ^ 2 := by
    rw [sq_lt_sq, abs_mul, abs_mul]; simpa using h
  have hD := le_abs_self D
  rcases hc with rfl | rfl <;> constructor <;> nlinarith

lemma t4_summable (c : ℤ) (hc : c = 1 ∨ c = 3) (w : ℤ → K⸨X⸩) (hw : ∀ r, Valued.v (w r) ≤ 1) :
    Summable (t4_g c w) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set B : ℕ := (|D| + 2).toNat
  have hfin : {x : ℤ × ℤ | t4_cone c x.1 x.2 ∧ t4_e c x.1 x.2 < D}.Finite := by
    refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ) - 1) (B + 1))).subset
      fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := hx
    have hr := t4_cone_e hc h1 h2
    have hs := t4_cone_bound hc h1
    have hB : |D| + 2 ≤ (B : ℤ) := Int.self_le_toNat _
    simp only [Set.mem_prod, Set.mem_Icc]
    rcases abs_cases x.1 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at hs <;> omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_and, not_lt] at hx
  unfold t4_g
  split_ifs with h
  · rw [map_mul, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, mul_one,
      V61.v_pp_zpow]
    calc Valued.v (w x.1) * exp (-t4_e c x.1 x.2) ≤ 1 * exp (-t4_e c x.1 x.2) := by
          gcongr; exact hw _
      _ ≤ exp (-D) := by rw [one_mul, exp_le_exp]; have := hx h; omega
  · simp

lemma t4_fiber (c : ℤ) (w : ℤ → K⸨X⸩) (r : ℤ) (I : Finset ℤ)
    (hI : ∀ s, t4_cone c r s ↔ s ∈ I) :
    HasSum (fun s ↦ t4_g c w (r, s)) (∑ s ∈ I, w r * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e c r s) := by
  convert hasSum_sum_of_ne_finset_zero (s := I) (f := fun s ↦ t4_g c w (r, s)) ?_ using 1
  · exact sum_congr rfl fun s hs ↦ by simp [t4_g, (hI s).2 hs]
  · intro s hs
    simp [t4_g, mt (hI s).1 hs]
  · infer_instance

lemma t4_fiber_summable (c : ℤ) (hc : c = 1 ∨ c = 3) (w : ℤ → K⸨X⸩) (r : ℤ) :
    Summable (fun s ↦ t4_g c w (r, s)) := by
  refine summable_of_ne_finset_zero (s := Icc (-(|r| + 1)) (|r| + 1)) fun s hs ↦ ?_
  simp only [t4_g]
  exact ite_eq_right_iff.2 fun h ↦ absurd (mem_Icc.2 (t4_cone_bound hc h)) hs

lemma t4_cone3_iff (r : ℕ) (s : ℤ) :
    (t4_cone 3 r s ↔ s ∈ Icc (-(r : ℤ)) r) ∧
      (t4_cone 3 (-((r : ℤ) + 1)) s ↔ s ∈ Icc (-(r : ℤ)) r) := by
  simp only [mem_Icc, t4_cone]
  constructor <;>
  rcases abs_cases (6 * s + 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  first
  | rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ 10 * r + 3), h1]; omega
  | rw [abs_of_neg (by omega : 10 * -((r : ℤ) + 1) + 3 < 0), h1]; omega

lemma t4_cone1_iff (r : ℕ) (s : ℤ) :
    (t4_cone 1 ((r : ℤ) + 1) s ↔ s ∈ Icc (-((r : ℤ) + 1)) r) ∧
      (t4_cone 1 (-((r : ℤ) + 1)) s ↔ s ∈ Icc (-((r : ℤ) + 1)) r) ∧ ¬ t4_cone 1 0 s := by
  simp only [mem_Icc, t4_cone]
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases abs_cases (6 * s + 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  all_goals first
  | rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ 10 * ((r : ℤ) + 1) + 1), h1]; omega
  | rw [abs_of_neg (by omega : 10 * -((r : ℤ) + 1) + 1 < 0), h1]; omega
  | rw [h1]; norm_num; omega

/-- The cone sum for `c = 3` from the sum over `r ≥ 0` (`r` and `−(r + 1)` together). -/
lemma t4_cone3_hasSum (w : ℤ → K⸨X⸩) (hw : ∀ r, Valued.v (w r) ≤ 1) {S : K⸨X⸩}
    (h : HasSum (fun r : ℕ ↦ ∑ s ∈ Icc (-(r : ℤ)) r,
      (w r * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 3 r s +
        w (-((r : ℤ) + 1)) * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 3 (-((r : ℤ) + 1)) s)) S) :
    HasSum (t4_g 3 w) S := by
  have hc : (3 : ℤ) = 1 ∨ (3 : ℤ) = 3 := Or.inr rfl
  have hs := (t4_summable 3 hc w hw).hasSum
  have hf := (hs.prod_fiberwise fun r ↦ (t4_fiber_summable 3 hc w r).hasSum).nat_add_neg_add_one
  have e : (fun n : ℕ ↦ ∑' s, t4_g 3 w ((n : ℤ), s) + ∑' s, t4_g 3 w (-((n : ℤ) + 1), s)) =
      fun r : ℕ ↦ ∑ s ∈ Icc (-(r : ℤ)) r, (w r * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 3 r s +
        w (-((r : ℤ) + 1)) * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 3 (-((r : ℤ) + 1)) s) := by
    funext n
    rw [(t4_fiber 3 w n _ fun s ↦ (t4_cone3_iff n s).1).tsum_eq,
      (t4_fiber 3 w _ _ fun s ↦ (t4_cone3_iff n s).2).tsum_eq, ← sum_add_distrib]
  rw [e] at hf
  rwa [h.unique hf]

/-- The cone sum for `c = 1` from the sum over `r ≥ 0` (`r + 1` and `−(r + 1)` together). -/
lemma t4_cone1_hasSum (w : ℤ → K⸨X⸩) (hw : ∀ r, Valued.v (w r) ≤ 1) {S : K⸨X⸩}
    (h : HasSum (fun r : ℕ ↦ ∑ s ∈ Icc (-((r : ℤ) + 1)) r,
      (w ((r : ℤ) + 1) * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 1 ((r : ℤ) + 1) s +
        w (-((r : ℤ) + 1)) * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 1 (-((r : ℤ) + 1)) s)) S) :
    HasSum (t4_g 1 w) S := by
  have hc : (1 : ℤ) = 1 ∨ (1 : ℤ) = 3 := Or.inl rfl
  have hs := (t4_summable 1 hc w hw).hasSum
  have hf := (hs.prod_fiberwise fun r ↦ (t4_fiber_summable 1 hc w r).hasSum).nat_add_neg
  have h0 : ∑' s, t4_g 1 w ((0 : ℤ), s) = 0 := by
    rw [(t4_fiber 1 w 0 ∅ fun s ↦ by simpa using (t4_cone1_iff 0 s).2.2).tsum_eq, sum_empty]
  simp only [h0, add_zero] at hf
  rw [← hasSum_nat_add_iff' 1] at hf
  simp only [range_one, sum_singleton, Nat.cast_zero, neg_zero, h0, add_zero, sub_zero] at hf
  have e : (fun n : ℕ ↦ ∑' s, t4_g 1 w (((n + 1 : ℕ) : ℤ), s) +
      ∑' s, t4_g 1 w (-((n + 1 : ℕ) : ℤ), s)) =
      fun r : ℕ ↦ ∑ s ∈ Icc (-((r : ℤ) + 1)) r,
        (w ((r : ℤ) + 1) * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 1 ((r : ℤ) + 1) s +
          w (-((r : ℤ) + 1)) * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 1 (-((r : ℤ) + 1)) s) := by
    funext n
    push_cast
    rw [(t4_fiber 1 w _ _ fun s ↦ (t4_cone1_iff n s).1).tsum_eq,
      (t4_fiber 1 w _ _ fun s ↦ (t4_cone1_iff n s).2.1).tsum_eq, ← sum_add_distrib]
  rw [e] at hf
  rwa [h.unique hf]

/-! ## Exponents -/

lemma t4_e3 (r : ℕ) (s : ℤ) :
    t4_e 3 r s = ((r + 1).choose 2 : ℕ) + (2 * r ^ 2 + r : ℕ) - t2_pent s ∧
      t4_e 3 (-((r : ℤ) + 1)) s =
        ((r + 1).choose 2 : ℕ) + (2 * r ^ 2 + r : ℕ) + (2 * r + 1 : ℕ) - t2_pent s := by
  have h1 := t4_two_half 3 r (by decide)
  have h2 := t4_two_half 3 (-((r : ℤ) + 1)) (by decide)
  have h3 := V104.two_choose (r + 1)
  simp only [t4_e]
  push_cast at h3 ⊢
  constructor <;> linarith

lemma t4_e1 (r : ℕ) (s : ℤ) :
    t4_e 1 ((r : ℤ) + 1) s = ((r + 2).choose 2 : ℕ) + (2 * (r + 1) ^ 2 : ℕ) - (r + 1 : ℕ) +
        (r + 1 : ℕ) - t2_pent s ∧
      t4_e 1 (-((r : ℤ) + 1)) s =
        ((r + 2).choose 2 : ℕ) + (2 * (r + 1) ^ 2 : ℕ) - (r + 1 : ℕ) - t2_pent s := by
  have h1 := t4_two_half 1 ((r : ℤ) + 1) (by decide)
  have h2 := t4_two_half 1 (-((r : ℤ) + 1)) (by decide)
  have h3 := V104.two_choose (r + 2)
  simp only [t4_e]
  push_cast at h3 ⊢
  constructor <;> linarith

/-! ## Valuation bounds -/

lemma t4_v_sum (E : ℤ) (A : Finset ℤ) (hA : ∀ s ∈ A, t2_pent s ≤ E) :
    Valued.v ((pp : K⸨X⸩) ^ E * ∑ s ∈ A, (-1) ^ s * (pp : K⸨X⸩) ^ (-t2_pent s)) ≤ 1 := by
  rw [mul_sum]
  refine Valuation.map_sum_le _ fun s hs ↦ ?_
  rw [map_mul, map_mul, V61.v_pp_zpow, V61.v_pp_zpow, map_zpow₀, Valuation.map_neg, map_one,
    one_zpow, one_mul, ← exp_add, ← exp_zero, exp_le_exp]
  have := hA s hs
  omega

lemma t4_v_α1 (r : ℕ) : Valued.v (t2_α1 (pp : K⸨X⸩) r) ≤ 1 := by
  have h := t4_v_sum (K := K) (2 * r ^ 2 + r : ℕ) (Icc (-(r : ℤ)) r) fun s hs ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hs
    have := t2_pent_two s
    push_cast
    nlinarith
  rw [zpow_natCast] at h
  have hq := v_one_sub_pow (K := K) (2 * r + 1)
  rw [t2_α1, mul_comm _ ((1 - _) / _), mul_assoc, map_mul, map_div₀, v_one_sub_pp, div_one]
  calc Valued.v (1 - (pp : K⸨X⸩) ^ (2 * r + 1)) * Valued.v ((pp : K⸨X⸩) ^ (2 * r ^ 2 + r) *
        ∑ s ∈ Icc (-(r : ℤ)) r, (-1) ^ s * (pp : K⸨X⸩) ^ (-t2_pent s)) ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

lemma t4_v_α0 (r : ℕ) : Valued.v (t2_α0 (pp : K⸨X⸩) r) ≤ 1 := by
  rcases r with _ | r
  · simp [t2_α0]
  have h := t4_v_sum (K := K) (2 * ((r + 1 : ℕ) : ℤ) ^ 2 - (r + 1 : ℕ))
    (Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) - 1)) fun s hs ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hs
    have := t2_pent_two s
    push_cast at h1 h2 ⊢
    nlinarith
  have hq : Valued.v ((pp : K⸨X⸩) ^ (2 * (r + 1)) - 1) ≤ 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact v_one_sub_pow _
  simp only [t2_α0, Nat.add_one_ne_zero, ↓reduceIte]
  rw [mul_comm _ (_ - 1), mul_assoc, map_mul]
  calc Valued.v ((pp : K⸨X⸩) ^ (2 * (r + 1)) - 1) * Valued.v ((pp : K⸨X⸩) ^
        (2 * ((r + 1 : ℕ) : ℤ) ^ 2 - (r + 1 : ℕ)) *
        ∑ s ∈ Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) - 1), (-1) ^ s * (pp : K⸨X⸩) ^ (-t2_pent s))
        ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-! ## The Bailey pairs in the form of `V105.transfer` -/

lemma t4_poch_qq (m : ℕ) : ((pp : K⸨X⸩) * pp; pp)_m = (pp; pp)_(m + 1) / (1 - pp) := by
  have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
  rw [qPochhammer_succ, eq_div_iff hp1]; ring

lemma t4_pair1 (n : ℕ) : ∑ r ∈ range (n + 1), t2_α1 (pp : K⸨X⸩) r * (1 / (pp; pp)_(n - r)) *
    ((1 - pp) / (pp; pp)_(n + r + 1)) = 1 := by
  have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
  have ha : ∀ k, ((pp : K⸨X⸩) * pp; pp)_k ≠ 0 := fun k ↦ by
    rw [t4_poch_qq]; exact div_ne_zero (poch_ne _) hp1
  have h := ((Lovejoy.isBaileyPair_iff Lovejoy.gen_pp ha _ _).1
    (T2.lemmaP329_a Lovejoy.gen_pp).1 n).symm
  refine Eq.trans (sum_congr rfl fun r _ ↦ ?_) h
  rw [t4_poch_qq]
  field_simp [poch_ne]

lemma t4_pair0 (n : ℕ) : ∑ r ∈ range (n + 1), t2_α0 (pp : K⸨X⸩) r * (1 / (pp; pp)_(n - r)) *
    (1 / (pp; pp)_(n + r)) = if n = 0 then 0 else 1 := by
  have ha : ∀ k, ((1 : K⸨X⸩) * pp; pp)_k ≠ 0 := fun k ↦ by rw [one_mul]; exact poch_ne k
  have h := ((Lovejoy.isBaileyPair_iff Lovejoy.gen_pp ha _ _).1
    (T2.lemmaP329_a Lovejoy.gen_pp).2 n).symm
  refine Eq.trans (sum_congr rfl fun r _ ↦ ?_) h
  rw [one_mul]
  field_simp [poch_ne]

/-! ## The series -/

/-- `F₁(1, 1; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2}(q; q)_n`. -/
noncomputable def t4_F1 : K⸨X⸩ := ∑' n : ℕ, (-1) ^ n * (pp : K⸨X⸩) ^ (n + 1).choose 2 * (pp; pp)_n

/-- `F₃(1, 1; q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}(q; q)_{n−1}` (indexed from `n − 1 = 0`). -/
noncomputable def t4_F3 : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ (n + 2).choose 2 * (pp; pp)_n

/-- `ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n`. -/
noncomputable def t4_ψ0 : K⸨X⸩ := ∑' n : ℕ, (pp : K⸨X⸩) ^ (n + 2).choose 2 * (-pp; pp)_n

/-- `ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n`. -/
noncomputable def t4_ψ1 : K⸨X⸩ := ∑' n : ℕ, (pp : K⸨X⸩) ^ (n + 1).choose 2 * (-pp; pp)_n

/-! ## Matching the `r`-sums with the cones -/

lemma t4_term3 (r : ℕ) (a b : K⸨X⸩) :
    ∑ s ∈ Icc (-(r : ℤ)) r, (a * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 3 r s +
      b * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 3 (-((r : ℤ) + 1)) s) =
    (a + b * pp ^ (2 * r + 1)) * pp ^ (r + 1).choose 2 * pp ^ (2 * r ^ 2 + r) *
      ∑ s ∈ Icc (-(r : ℤ)) r, (-1) ^ s * (pp : K⸨X⸩) ^ (-t2_pent s) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [(t4_e3 r s).1, (t4_e3 r s).2]
  simp only [sub_eq_add_neg, zpow_add₀ pp_ne_zero, zpow_natCast]
  ring

lemma t4_term1 (r : ℕ) (a b : K⸨X⸩) :
    ∑ s ∈ Icc (-((r : ℤ) + 1)) r, (a * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 1 ((r : ℤ) + 1) s +
      b * (-1) ^ s * (pp : K⸨X⸩) ^ t4_e 1 (-((r : ℤ) + 1)) s) =
    (a * pp ^ (r + 1) + b) * pp ^ (r + 2).choose 2 * pp ^ (2 * (r + 1) ^ 2) / pp ^ (r + 1) *
      ∑ s ∈ Icc (-((r : ℤ) + 1)) r, (-1) ^ s * (pp : K⸨X⸩) ^ (-t2_pent s) := by
  rw [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [(t4_e1 r s).1, (t4_e1 r s).2]
  simp only [sub_eq_add_neg, zpow_add₀ pp_ne_zero, zpow_natCast, zpow_neg]
  have := pp_ne_zero (K := K)
  field_simp

lemma t4_v_sign (z : ℤ) : Valued.v ((z.sign : ℤ) : K⸨X⸩) ≤ 1 := by
  rcases Int.sign_trichotomy z with h | h | h <;> simp [h]

/-! ## `F₁(1, 1)`: the pair `(α^{(1)}, 1)`, `a = q`, `ρ₁ = q` -/

theorem t4_F1_eq : t4_F1 (K := K) = t4_N 3 (fun r ↦ (-1) ^ r) := by
  obtain ⟨S, hβ, hα⟩ := transfer (α := t2_α1 (pp : K⸨X⸩)) (δ := δ2 0)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ (1 - pp) / (pp; pp)_(s + 1))
    v_inv_poch v_w2 0 0 (fun n ↦ (n.choose 2 : ℤ) + n - ((0 : ℕ) : ℤ) * n)
    (fun r ↦ by rw [exp_zero]; exact t4_v_α1 r) (fun n ↦ v_δ n _ _)
    (fun n ↦ by push_cast; omega) (fun r _ ↦ gamma2 0 r)
  simp only [t4_pair1, mul_one] at hβ
  have e1 : t4_F1 (K := K) = S := by
    rw [← hβ.tsum_eq, t4_F1]
    refine tsum_congr fun n ↦ ?_
    rw [δ2, t2_choose_succ, Nat.cast_zero, zero_mul, sub_zero, add_zero, ← Nat.cast_add,
      zpow_natCast]
  rw [e1, t4_N, ((t4_cone3_hasSum _ (fun r ↦ (v_neg_one_zpow r).le) ?_).tsum_eq)]
  convert hα using 1
  funext r
  rw [t4_term3, t2_α1]
  have hinf := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (q := pp) r
    isTopNil_pp
  have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
  rw [show (pp : K⸨X⸩) ^ ((r : ℤ) + 1 - ((0 : ℕ) : ℤ)) = pp * pp ^ r by
    rw [Nat.cast_zero, sub_zero, zpow_add_one₀ pp_ne_zero, zpow_natCast, mul_comm]]
  rw [hinf, t2_choose_succ, zpow_neg, zpow_add₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0), zpow_one,
    zpow_natCast, Nat.cast_zero, zero_mul, sub_zero, add_zero, ← Nat.cast_add, zpow_natCast,
    pow_add]
  have hne : ((pp : K⸨X⸩) * pp ^ r; pp)_∞ ≠ 0 := fun h ↦ pochInf_ne (by rw [hinf, h, mul_zero])
  have h2 : ((-1 : K⸨X⸩)) ^ (r * 2) = 1 := Even.neg_one_pow ⟨r, by ring⟩
  field_simp [poch_ne, pochInf_ne, hne]
  ring_nf
  simp only [h2]
  ring

/-! ## `F₃(1, 1)`: the pair `(α^{(0)}, 𝟏_{n≥1})`, `a = 1`, `ρ₁ → 1` -/

theorem t4_F3_eq : -t4_F3 (K := K) = t4_N 1 (fun r ↦ (-1) ^ r) := by
  obtain ⟨S, hβ, hα⟩ := transfer (α := t2_α0 (pp : K⸨X⸩)) (δ := δ0)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ 1 / (pp; pp)_s)
    (γ := fun r ↦ if r = 0 then 0 else (-1) ^ r * (pp : K⸨X⸩) ^ (((r.choose 2 : ℕ) : ℤ) + r) *
        (pp; pp)_(r - 1) * ((pp : K⸨X⸩) ^ ((r : ℤ) + 1); pp)_∞ / (pp; pp)_∞)
    v_inv_poch v_inv_poch 0 0 (fun n ↦ (n.choose 2 : ℤ) + n)
    (fun r ↦ by rw [exp_zero]; exact t4_v_α0 r) (fun n ↦ v_δ n _ _)
    (fun n ↦ by omega) (fun r hr ↦ by
      rcases r with _ | r
      · simp [t2_α0] at hr
      · have h := gamma0 (K := K) r
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        convert h using 2
        push_cast; ring_nf)
  simp only [t4_pair0, mul_ite, mul_zero, mul_one] at hβ hα
  rw [← hasSum_nat_add_iff' 1] at hβ hα
  simp only [range_one, sum_singleton, Nat.add_one_ne_zero, ↓reduceIte, t2_α0,
    sub_zero] at hβ hα
  have e1 : t4_F3 (K := K) = S := by
    rw [← hβ.tsum_eq, t4_F3]
    refine tsum_congr fun n ↦ ?_
    rw [δ0, Nat.add_sub_cancel, show n + 2 = n + 1 + 1 from rfl, t2_choose_succ (n + 1),
      ← Nat.cast_add, zpow_natCast]
  rw [e1, t4_N, ((t4_cone1_hasSum _ (fun r ↦ (v_neg_one_zpow r).le) ?_).tsum_eq)]
  convert hα.neg using 1
  funext r
  rw [t4_term1]
  have hinf := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (q := pp)
    (r + 1) isTopNil_pp
  have hne : ((pp : K⸨X⸩) * pp ^ (r + 1); pp)_∞ ≠ 0 :=
    fun h ↦ pochInf_ne (by rw [hinf, h, mul_zero])
  have h1 := one_sub_ne (K := K) (r + 1) (by omega)
  have h2 := one_add_ne (K := K) (r + 1) (by omega)
  rw [show (pp : K⸨X⸩) ^ (((r + 1 : ℕ) : ℤ) + 1) = pp * pp ^ (r + 1) by
    rw [zpow_add_one₀ pp_ne_zero, zpow_natCast, mul_comm], hinf, qPochhammer_succ',
    Nat.add_sub_cancel]
  rw [show Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) - 1) = Icc (-((r : ℤ) + 1)) r by
    push_cast; rw [add_sub_cancel_right]]
  rw [show (2 * ((r + 1 : ℕ) : ℤ) ^ 2 - (r + 1 : ℕ)) = ((2 * (r + 1) ^ 2 : ℕ) : ℤ) - (r + 1 : ℕ)
    by push_cast; ring, zpow_sub₀ pp_ne_zero, zpow_natCast, zpow_natCast,
    zpow_neg, zpow_add₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0), zpow_one, zpow_natCast,
    show (((r + 1).choose 2 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) = (((r + 2).choose 2 : ℕ) : ℤ) by
      rw [t2_choose_succ (r + 1)]; push_cast; ring, zpow_natCast]
  have hp := pp_ne_zero (K := K)
  rw [show (pp : K⸨X⸩) * pp ^ r = pp ^ (r + 1) by ring]
  generalize ((pp : K⸨X⸩) * pp ^ (r + 1); pp)_∞ = P at hne ⊢
  generalize ∑ x ∈ Icc (-((r : ℤ) + 1)) r, (-1) ^ x * (pp : K⸨X⸩) ^ (-t2_pent x) = T
  have h2' : ((-1 : K⸨X⸩)) ^ (r * 2) = 1 := Even.neg_one_pow ⟨r, by ring⟩
  have hpr := poch_ne (K := K) r
  field_simp
  ring_nf
  simp only [h2']
  ring

/-! ## The `γ`-identities for `ρ₁ = −q` and `ρ₁ = −1` (from the `₁φ₁` summation) -/

lemma t4_vneg (k : ℕ) : Valued.v (-(pp : K⸨X⸩) ^ (k + 1)) < 1 := by
  rw [Valuation.map_neg, V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega

lemma t4_gauss (k l : ℕ) :
    HasSum (fun i ↦ (-(pp : K⸨X⸩) ^ (k + 1); pp)_i * (-1) ^ i * pp ^ i.choose 2 *
        (-(pp : K⸨X⸩) ^ (l + 1)) ^ i / ((pp; pp)_i * ((pp : K⸨X⸩) ^ (k + l + 2); pp)_i))
      ((-(pp : K⸨X⸩) ^ (l + 1); pp)_∞ / ((pp : K⸨X⸩) ^ (k + l + 2); pp)_∞) := by
  have hAB : (-(pp : K⸨X⸩) ^ (k + 1)) * (-(pp : K⸨X⸩) ^ (l + 1)) = pp ^ (k + l + 2) := by ring
  have h := QSeries.Identities.hasSum_qGauss_limit (K := K) v_pp_lt_one (t4_vneg k).le
    (t4_vneg l).le (by rw [hAB, V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega)
  rwa [hAB] at h

/-- `γ_r` for `(α^{(1)}, 1)`, `a = q`, `ρ₁ = −q`, `δ_n = q^{n(n+1)/2}(−q; q)_n`. -/
lemma t4_gamma_ψ1 (r : ℕ) :
    HasSum (fun s ↦ (pp : K⸨X⸩) ^ (r + s + 1).choose 2 * (-pp; pp)_(r + s) *
        (1 / (pp; pp)_s) * ((1 - pp) / (pp; pp)_(2 * r + s + 1)))
      ((pp : K⸨X⸩) ^ (r + 1).choose 2 * (-pp; pp)_∞ * (1 - pp) / (pp; pp)_∞) := by
  have h := (t4_gauss (K := K) r r).mul_left
    ((pp : K⸨X⸩) ^ (r + 1).choose 2 * (-pp; pp)_r * (1 - pp) / (pp; pp)_(2 * r + 1))
  have hi1 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := -(pp : K⸨X⸩)) (q := pp)
    r isTopNil_pp
  have hi2 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (q := pp)
    (2 * r + 1) isTopNil_pp
  have hn2 : ((pp : K⸨X⸩) * pp ^ (2 * r + 1); pp)_∞ ≠ 0 :=
    fun h ↦ pochInf_ne (by rw [hi2, h, mul_zero])
  have hq : ∀ i, ((pp : K⸨X⸩) ^ (r + r + 2); pp)_i ≠ 0 := fun i h0 ↦ by
    have := QSeries.Identities.valuation_qPochhammer (K := K) (a := pp ^ (r + r + 2)) (b := pp)
      (by rw [V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega) v_pp_lt_one.le i
    rw [h0, map_zero] at this; exact zero_ne_one this
  have e1 : (pp : K⸨X⸩) * pp ^ (2 * r + 1) = pp ^ (r + r + 2) := by ring
  have e2 : -(pp : K⸨X⸩) * pp ^ r = -pp ^ (r + 1) := by ring
  rw [e1] at hi2 hn2
  rw [e2] at hi1
  convert h using 1
  · funext i
    have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
    rw [qPochhammer_add' (a := -(pp : K⸨X⸩)) r i, e2,
      show 2 * r + i + 1 = (2 * r + 1) + i by ring, qPochhammer_add' (a := (pp : K⸨X⸩)), e1,
      show r + i + 1 = (r + 1) + i by ring, QSeries.Identities.choose_two_add, pow_add,
      pow_add, neg_pow ((pp : K⸨X⸩) ^ (r + 1)), ← pow_mul]
    have hs : ((-1 : K⸨X⸩)) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    field_simp [poch_ne, hq]
    linear_combination (-((pp : K⸨X⸩) ^ (r + 1).choose 2 * pp ^ i.choose 2 * pp ^ (r * i) *
      pp ^ i * (-pp; pp)_r * (-pp ^ (r + 1); pp)_i)) * hs
  · rw [hi1, hi2]
    field_simp [poch_ne, hn2]

/-- `γ_{r+1}` for `(α^{(0)}, 𝟏_{n≥1})`, `a = 1`, `ρ₁ = −1`, with `δ_n/2 = q^{n(n+1)/2}(−q; q)_{n−1}`
in place of `δ_n = q^{n(n+1)/2}(−1; q)_n`. -/
lemma t4_gamma_ψ0 (r : ℕ) :
    HasSum (fun s ↦ (pp : K⸨X⸩) ^ (r + 1 + s + 1).choose 2 * (-pp; pp)_(r + 1 + s - 1) *
        (1 / (pp; pp)_s) * (1 / (pp; pp)_(2 * (r + 1) + s)))
      ((pp : K⸨X⸩) ^ (r + 2).choose 2 * (-pp; pp)_∞ / ((1 + pp ^ (r + 1)) * (pp; pp)_∞)) := by
  have h := (t4_gauss (K := K) r (r + 1)).mul_left
    ((pp : K⸨X⸩) ^ (r + 2).choose 2 * (-pp; pp)_r / (pp; pp)_(2 * r + 2))
  have hi1 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := -(pp : K⸨X⸩)) (q := pp)
    (r + 1) isTopNil_pp
  have hi2 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (q := pp)
    (2 * r + 2) isTopNil_pp
  have hn2 : ((pp : K⸨X⸩) * pp ^ (2 * r + 2); pp)_∞ ≠ 0 :=
    fun h ↦ pochInf_ne (by rw [hi2, h, mul_zero])
  have hq : ∀ i, ((pp : K⸨X⸩) ^ (r + (r + 1) + 2); pp)_i ≠ 0 := fun i h0 ↦ by
    have := QSeries.Identities.valuation_qPochhammer (K := K) (a := pp ^ (r + (r + 1) + 2))
      (b := pp) (by rw [V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega) v_pp_lt_one.le i
    rw [h0, map_zero] at this; exact zero_ne_one this
  have e1 : (pp : K⸨X⸩) * pp ^ (2 * r + 2) = pp ^ (r + (r + 1) + 2) := by ring
  have e2 : -(pp : K⸨X⸩) * pp ^ (r + 1) = -pp ^ (r + 1 + 1) := by ring
  have e3 : -(pp : K⸨X⸩) * pp ^ r = -pp ^ (r + 1) := by ring
  rw [e1] at hi2 hn2
  rw [e2, qPochhammer_succ', e3] at hi1
  have h2 := one_add_ne (K := K) (r + 1) (by omega)
  convert h using 1
  · funext i
    rw [show r + 1 + i - 1 = r + i by omega, qPochhammer_add' (a := -(pp : K⸨X⸩)) r i, e3,
      show 2 * (r + 1) + i = (2 * r + 2) + i by ring, qPochhammer_add' (a := (pp : K⸨X⸩)), e1,
      show r + 1 + i + 1 = (r + 2) + i by ring, QSeries.Identities.choose_two_add, pow_add,
      pow_add, neg_pow ((pp : K⸨X⸩) ^ (r + 1 + 1)), ← pow_mul]
    have hs : ((-1 : K⸨X⸩)) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    field_simp [poch_ne, hq]
    rw [sq, hs, mul_one]
  · rw [hi1, hi2]
    rw [show (1 : K⸨X⸩) - -pp ^ (r + 1) = 1 + pp ^ (r + 1) by ring]
    field_simp [poch_ne, hn2]

lemma t4_v_δψ (n m : ℕ) : Valued.v ((pp : K⸨X⸩) ^ (n + 1).choose 2 * (-pp; pp)_m) ≤
    exp (-(((n + 1).choose 2 : ℕ) : ℤ)) := by
  rw [map_mul, V104.v_pp_pow, QSeries.Identities.valuation_qPochhammer
    (by rw [Valuation.map_neg]; exact v_pp_lt_one) v_pp_lt_one.le, mul_one]

/-! ## `θ₄ψ₁`: the pair `(α^{(1)}, 1)`, `a = q`, `ρ₁ = −q` -/

theorem t4_ψ1_eq :
    theta4 * t4_ψ1 (K := K) = t4_N 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : K⸨X⸩)) := by
  obtain ⟨S, hβ, hα⟩ := transfer (α := t2_α1 (pp : K⸨X⸩))
    (δ := fun n ↦ (pp : K⸨X⸩) ^ (n + 1).choose 2 * (-pp; pp)_n)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ (1 - pp) / (pp; pp)_(s + 1))
    (γ := fun r ↦ (pp : K⸨X⸩) ^ (r + 1).choose 2 * (-pp; pp)_∞ * (1 - pp) / (pp; pp)_∞)
    v_inv_poch v_w2 0 0 (fun n ↦ (((n + 1).choose 2 : ℕ) : ℤ))
    (fun r ↦ by rw [exp_zero]; exact t4_v_α1 r) (fun n ↦ t4_v_δψ n n)
    (fun n ↦ by rw [t2_choose_succ]; push_cast; omega) (fun r _ ↦ t4_gamma_ψ1 r)
  simp only [t4_pair1, mul_one] at hβ
  have e1 : t4_ψ1 (K := K) = S := by rw [← hβ.tsum_eq, t4_ψ1]
  rw [e1, t4_N, ((t4_cone3_hasSum _ (fun r ↦ t4_v_sign _) ?_).tsum_eq)]
  convert hα.mul_left theta4 using 1
  funext r
  rw [t4_term3, t2_α1, Int.sign_eq_one_of_pos (by omega),
    Int.sign_eq_neg_one_of_neg (by omega), theta4, Mq]
  have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
  have hM : (-(pp : K⸨X⸩); pp)_∞ ≠ 0 := by simpa [Mq] using Mq_ne_zero (K := K)
  push_cast
  field_simp [pochInf_ne, hM]
  ring

/-! ## `θ₄ψ₀`: the pair `(α^{(0)}, 𝟏_{n≥1})`, `a = 1`, `ρ₁ = −1` -/

theorem t4_ψ0_eq :
    theta4 * t4_ψ0 (K := K) = t4_N 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : K⸨X⸩)) := by
  obtain ⟨S, hβ, hα⟩ := transfer (α := t2_α0 (pp : K⸨X⸩))
    (δ := fun n ↦ (pp : K⸨X⸩) ^ (n + 1).choose 2 * (-pp; pp)_(n - 1))
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ 1 / (pp; pp)_s)
    (γ := fun r ↦ if r = 0 then 0 else
      (pp : K⸨X⸩) ^ (r + 1).choose 2 * (-pp; pp)_∞ / ((1 + pp ^ r) * (pp; pp)_∞))
    v_inv_poch v_inv_poch 0 0 (fun n ↦ (((n + 1).choose 2 : ℕ) : ℤ))
    (fun r ↦ by rw [exp_zero]; exact t4_v_α0 r) (fun n ↦ t4_v_δψ n (n - 1))
    (fun n ↦ by rw [t2_choose_succ]; push_cast; omega) (fun r hr ↦ by
      rcases r with _ | r
      · simp [t2_α0] at hr
      · simp only [Nat.add_one_ne_zero, ↓reduceIte]
        exact t4_gamma_ψ0 r)
  simp only [t4_pair0, mul_ite, mul_zero, mul_one] at hβ hα
  rw [← hasSum_nat_add_iff' 1] at hβ hα
  simp only [range_one, sum_singleton, Nat.add_one_ne_zero, ↓reduceIte, t2_α0,
    sub_zero] at hβ hα
  have e1 : t4_ψ0 (K := K) = S := by
    rw [← hβ.tsum_eq, t4_ψ0]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_sub_cancel]
  rw [e1, t4_N, ((t4_cone1_hasSum _ (fun r ↦ t4_v_sign _) ?_).tsum_eq)]
  convert hα.mul_left theta4 using 1
  funext r
  rw [t4_term1, Int.sign_eq_one_of_pos (by omega), Int.sign_eq_neg_one_of_neg (by omega),
    theta4, Mq]
  rw [show Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) - 1) = Icc (-((r : ℤ) + 1)) r by
    push_cast; rw [add_sub_cancel_right]]
  rw [show (2 * ((r + 1 : ℕ) : ℤ) ^ 2 - (r + 1 : ℕ)) = ((2 * (r + 1) ^ 2 : ℕ) : ℤ) - (r + 1 : ℕ)
    by push_cast; ring, zpow_sub₀ pp_ne_zero, zpow_natCast, zpow_natCast]
  have hM : (-(pp : K⸨X⸩); pp)_∞ ≠ 0 := by simpa [Mq] using Mq_ne_zero (K := K)
  have h2 := one_add_ne (K := K) (r + 1) (by omega)
  have hp := pp_ne_zero (K := K)
  generalize ∑ x ∈ Icc (-((r : ℤ) + 1)) r, (-1) ^ x * (pp : K⸨X⸩) ^ (-t2_pent x) = T
  push_cast
  field_simp [pochInf_ne, hM]
  ring

/-- **Lemma P329 (b)** (v244): the four Hecke–Rogers identities, in `K⸨X⸩` with `q = X`:
`θ₄ψ₀ = Σ_{3|10r+1| > 5|6s+1|} sgn(10r + 1)(−1)^s q^{(5r² + r − 3s² − s)/2}`,
`θ₄ψ₁ = Σ_{3|10r+3| > 5|6s+1|} sgn(10r + 3)(−1)^s q^{(5r² + 3r − 3s² − s)/2}`,
`−F₃(1, 1; q) = Σ_{3|10r+1| > 5|6s+1|} (−1)^{r+s} q^{(5r² + r − 3s² − s)/2}`,
`F₁(1, 1; q) = Σ_{3|10r+3| > 5|6s+1|} (−1)^{r+s} q^{(5r² + 3r − 3s² − s)/2}`.

Scope: formal Laurent series over any field `K` (`q = X`; the identities in `ℤ[[q]]` are their
coefficientwise content, as all coefficients are integers); `θ₄ = (q; q)∞/(−q; q)∞`
(`PropN.theta4`, the product form of v235's notation); the cone sums are `tsum`s over `ℤ × ℤ`
(`t4_N`, summable by `t4_summable`); `(−1)^{r+s}` is written `(−1)^r(−1)^s`. The absolute
convergence for `|q| < 1` is not formalised. Proof as in v244: Bailey's lemma with `ρ₂ → ∞` for
the pairs of (a), as the interchange `Σ δ_nβ_n = Σ α_rγ_r` (`V105.transfer`); for `ρ₁ = −1` the
sequence `δ_n/2 = q^{n(n+1)/2}(−q; q)_{n−1}` is used directly, so no division by `2` occurs.

[formalises: v244 Lemma P329 (b, as formal series)] -/
theorem lemmaP329_b :
    theta4 * t4_ψ0 (K := K) = t4_N 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : K⸨X⸩)) ∧
    theta4 * t4_ψ1 (K := K) = t4_N 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : K⸨X⸩)) ∧
    -t4_F3 (K := K) = t4_N 1 (fun r ↦ (-1) ^ r) ∧
    t4_F1 (K := K) = t4_N 3 (fun r ↦ (-1) ^ r) :=
  ⟨t4_ψ0_eq, t4_ψ1_eq, t4_F3_eq, t4_F1_eq⟩

/-- **Lemma P329** (v244): (a) `(α^{(1)}, 1)` is a Bailey pair relative to `a = q` and
`(α^{(0)}, 𝟏_{n≥1})` one relative to `a = 1`; (b) the four Hecke–Rogers identities for
`θ₄ψ₀`, `θ₄ψ₁`, `−F₃(1, 1; q)`, `F₁(1, 1; q)` (`lemmaP329_b`).

Scope: (a) as `T2.lemmaP329_a` at `q = X` in `K⸨X⸩` (it holds over any field in which `q ≠ 0`
is not a root of unity); (b) as `lemmaP329_b` (formal Laurent series over any field `K`,
`θ₄ = (q; q)∞/(−q; q)∞`, cone sums as `tsum`s over `ℤ × ℤ`; the absolute convergence for
`|q| < 1` is not formalised).

[formalises: v244 Lemma P329 (a and b, without the absolute convergence)] -/
theorem lemmaP329 :
    (Bailey.IsBaileyPair pp pp (t2_α1 (pp : K⸨X⸩)) (fun _ ↦ 1) ∧
      Bailey.IsBaileyPair 1 pp (t2_α0 (pp : K⸨X⸩)) (fun n ↦ if n = 0 then 0 else 1)) ∧
    (theta4 * t4_ψ0 (K := K) = t4_N 1 (fun r ↦ (((10 * r + 1).sign : ℤ) : K⸨X⸩)) ∧
      theta4 * t4_ψ1 (K := K) = t4_N 3 (fun r ↦ (((10 * r + 3).sign : ℤ) : K⸨X⸩)) ∧
      -t4_F3 (K := K) = t4_N 1 (fun r ↦ (-1) ^ r) ∧
      t4_F1 (K := K) = t4_N 3 (fun r ↦ (-1) ^ r)) :=
  ⟨T2.lemmaP329_a Lovejoy.gen_pp, lemmaP329_b⟩

end MockTheta.T4

end
