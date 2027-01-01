module

public import MockTheta.N25DDefs
public import MockTheta.T4244
public import MockTheta.K2T155
import Mathlib.Tactic

/-!
# v235, v244: the fifth order series in `ℤ⟦X⟧` and in `ℚ⸨X⸩`

The bridge between the integer coefficient sequences of `MockTheta.N25DDefs` and the Laurent
series of `MockTheta.T4244` (v244 Lemma P329 (b)), over `K = ℚ`:

* `n25_dι : ℤ⟦X⟧ →+* ℚ⸨X⸩`, with `n25_dι X = pp`;
* `n25_d_coeff_ψ0`, `n25_d_coeff_ψ1`, `n25_d_coeff_F1`, `n25_d_coeff_F3`: the coefficients of
  `T4.t4_ψ0`, `T4.t4_ψ1`, `T4.t4_F1`, `T4.t4_F3` are `n25_dcψ0`, `n25_dcψ1`, `n25_dcF1`,
  `n25_dcF3` (and `0` at negative exponents; `n25_dext`);
* `n25_d_theta_coeff`: `[qⁿ](θ₄·G) = Σ_{|k| ≤ n} (−1)^k g(n − k²)` for a series `G` with
  coefficients `g` (`θ₄ = (q; q)∞/(−q; q)∞ = Σ_k (−1)^k q^{k²}`, `K2T155.k2_theta4`);
* `n25_d_hasSum_coeff_N`: the coefficient of `qⁿ` of a cone sum `T4.t4_N c w` with constant
  weights `w(r)` is the sum of `w(r)(−1)^s` over the points `(r, s)` of the cone with
  `(5r² + cr − 3s² − s)/2 = n`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.N25

open MockTheta.Theorem31 MockTheta.PropN MockTheta.T4 MockTheta.T2

/-! ## The embedding `ℤ⟦X⟧ → ℚ⸨X⸩` -/

/-- The embedding `ℤ⟦X⟧ → ℚ⸨X⸩`. -/
noncomputable def n25_dι : ℤ⟦X⟧ →+* ℚ⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (Int.castRingHom ℚ))

/-- A sequence `ℕ → ℤ` extended by `0` to `ℤ`. -/
def n25_dext (a : ℕ → ℤ) (d : ℤ) : ℤ := if d < 0 then 0 else a d.toNat

lemma n25_dext_neg (a : ℕ → ℤ) {d : ℤ} (hd : d < 0) : n25_dext a d = 0 := ite_eq_left hd

lemma n25_dext_natCast (a : ℕ → ℤ) (n : ℕ) : n25_dext a (n : ℤ) = a n := by
  simp [n25_dext]

lemma n25_dι_coeff (P : ℤ⟦X⟧) (d : ℤ) :
    (n25_dι P).coeff d = ((n25_dext (fun m ↦ coeff m P) d : ℤ) : ℚ) := by
  have h := PowerSeries.coeff_coe (R := ℚ) (PowerSeries.map (Int.castRingHom ℚ) P) d
  rw [n25_dι, RingHom.comp_apply, n25_dext]
  refine h.trans ?_
  split_ifs with hd
  · simp
  · rw [PowerSeries.coeff_map, show d.natAbs = d.toNat by omega]; rfl

lemma n25_dι_X : n25_dι X = (pp : ℚ⸨X⸩) := by
  rw [n25_dι, RingHom.comp_apply, PowerSeries.map_X, pp]
  exact HahnSeries.ofPowerSeries_X

lemma n25_dι_posPoch (n : ℕ) : n25_dι (n25_dposPoch n) = (-(pp : ℚ⸨X⸩); pp)_n := by
  rw [n25_dposPoch, qPochhammer, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_add, map_one, map_pow, n25_dι_X]
  ring

lemma n25_dι_negPoch (n : ℕ) : n25_dι (n25_dnegPoch n) = ((pp : ℚ⸨X⸩); pp)_n := by
  rw [n25_dnegPoch, qPochhammer, map_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_one, map_pow, n25_dι_X]
  ring

/-! ## Coefficients of the four series -/

lemma n25_d_hasSum_finset {ι : Type*} {f : ι → ℚ} (s : Finset ι) (hf : ∀ b ∉ s, f b = 0) :
    HasSum f (∑ b ∈ s, f b) := hasSum_sum_of_ne_finset_zero hf

/-- The coefficients of `Σ_n q^{e(n)}Q_n(q)` with `e(n) ≥ n`. -/
lemma n25_d_coeff_tsum (e : ℕ → ℕ) (Q : ℕ → ℤ⟦X⟧) (he : ∀ n, n ≤ e n) (d : ℤ) :
    (∑' n, n25_dι (X ^ e n * Q n)).coeff d = ((n25_dext (fun m ↦
      ∑ n ∈ range (m + 1), coeff m (X ^ e n * Q n)) d : ℤ) : ℚ) := by
  have hc : ∀ (n : ℕ) (j : ℤ), j < n → (n25_dι (X ^ e n * Q n)).coeff j = 0 := by
    intro n j hj
    rw [n25_dι_coeff, n25_dext]
    split_ifs with h
    · rfl
    · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by have := he n; omega)]; rfl
  have hs : Summable fun n ↦ n25_dι (X ^ e n * Q n) :=
    LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
      rw [add_zero, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      exact fun j hj ↦ hc n j hj
  have h := hs.hasSum.map (HahnSeries.coeff.addMonoidHom d)
    (LaurentSeries.uniformContinuous_coeff d).continuous
  refine h.unique ?_
  rw [n25_dext]
  split_ifs with hd
  · convert hasSum_zero using 2 with n
    exact hc n d (by omega)
  · push_cast
    convert n25_d_hasSum_finset (range (d.toNat + 1)) ?_ using 1
    · refine sum_congr rfl fun n _ ↦ ?_
      change _ = (n25_dι (X ^ e n * Q n)).coeff d
      rw [n25_dι_coeff, n25_dext, ite_eq_right hd]
    · intro n hn
      exact hc n d (by have := mem_range.not.1 hn; omega)

lemma n25_d_le_choose (n : ℕ) : n ≤ (n + 1).choose 2 := by
  rcases n with _ | n
  · simp
  · rw [t2_choose_succ]; omega

/-- The coefficients of `ψ₀` in `ℚ⸨X⸩`. -/
lemma n25_d_coeff_ψ0 (d : ℤ) : (t4_ψ0 (K := ℚ)).coeff d = ((n25_dext n25_dcψ0 d : ℤ) : ℚ) := by
  have h := n25_d_coeff_tsum (fun n ↦ (n + 2).choose 2) n25_dposPoch
    (fun n ↦ (Nat.le_succ n).trans (n25_d_le_choose (n + 1))) d
  have e1 : t4_ψ0 (K := ℚ) = ∑' n, n25_dι (X ^ (n + 2).choose 2 * n25_dposPoch n) := by
    rw [t4_ψ0]
    exact tsum_congr fun n ↦ by rw [map_mul, map_pow, n25_dι_X, n25_dι_posPoch]
  rw [e1, h]
  congr 2
  funext m
  rw [n25_dcψ0, n25_dpsi0, coeff_mk]

/-- The coefficients of `ψ₁` in `ℚ⸨X⸩`. -/
lemma n25_d_coeff_ψ1 (d : ℤ) : (t4_ψ1 (K := ℚ)).coeff d = ((n25_dext n25_dcψ1 d : ℤ) : ℚ) := by
  have h := n25_d_coeff_tsum (fun n ↦ (n + 1).choose 2) n25_dposPoch n25_d_le_choose d
  have e1 : t4_ψ1 (K := ℚ) = ∑' n, n25_dι (X ^ (n + 1).choose 2 * n25_dposPoch n) := by
    rw [t4_ψ1]
    exact tsum_congr fun n ↦ by rw [map_mul, map_pow, n25_dι_X, n25_dι_posPoch]
  rw [e1, h]
  congr 2
  funext m
  rw [n25_dcψ1, n25_dpsi1, coeff_mk]

/-- The coefficients of `F₁(1, 1; q)` in `ℚ⸨X⸩`. -/
lemma n25_d_coeff_F1 (d : ℤ) : (t4_F1 (K := ℚ)).coeff d = ((n25_dext n25_dcF1 d : ℤ) : ℚ) := by
  have h := n25_d_coeff_tsum (fun n ↦ (n + 1).choose 2) (fun n ↦ (-1) ^ n * n25_dnegPoch n)
    n25_d_le_choose d
  have e1 : t4_F1 (K := ℚ) =
      ∑' n, n25_dι (X ^ (n + 1).choose 2 * ((-1) ^ n * n25_dnegPoch n)) := by
    rw [t4_F1]
    refine tsum_congr fun n ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, n25_dι_X, n25_dι_negPoch]
    ring
  rw [e1, h]
  congr 2
  funext m
  rw [n25_dcF1, n25_dF1, coeff_mk]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_left_comm, mul_assoc]

/-- The coefficients of `F₃(1, 1; q)` in `ℚ⸨X⸩`. -/
lemma n25_d_coeff_F3 (d : ℤ) : (t4_F3 (K := ℚ)).coeff d = ((n25_dext n25_dcF3 d : ℤ) : ℚ) := by
  have h := n25_d_coeff_tsum (fun n ↦ (n + 2).choose 2)
    (fun n ↦ (-1) ^ (n + 1) * n25_dnegPoch n)
    (fun n ↦ (Nat.le_succ n).trans (n25_d_le_choose (n + 1))) d
  have e1 : t4_F3 (K := ℚ) =
      ∑' n, n25_dι (X ^ (n + 2).choose 2 * ((-1) ^ (n + 1) * n25_dnegPoch n)) := by
    rw [t4_F3]
    refine tsum_congr fun n ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, n25_dι_X, n25_dι_negPoch]
    ring
  rw [e1, h]
  congr 2
  funext m
  rw [n25_dcF3, n25_dF3, coeff_mk]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_left_comm, mul_assoc]

/-! ## Signs and monomials -/

lemma n25_d_neg_one_zpow (s : ℤ) :
    (-1 : ℚ⸨X⸩) ^ s = HahnSeries.C ((-1 : ℚ) ^ s.natAbs) := by
  rcases Int.even_or_odd s with h | h
  · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow, map_one]
  · rw [h.neg_one_zpow, (Int.natAbs_odd.2 h).neg_one_pow, map_neg, map_one]

lemma n25_d_coeff_C_mul_pp (a : ℚ) (e n : ℤ) (G : ℚ⸨X⸩) :
    (HahnSeries.C a * (pp : ℚ⸨X⸩) ^ e * G).coeff n = a * G.coeff (n - e) := by
  rw [pp, ← RatFunc.single_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
    mul_one]
  conv_lhs => rw [show n = n - e + e by ring]
  exact HahnSeries.coeff_single_mul_add

/-! ## Products with `θ₄` -/

/-- `[qⁿ](θ₄·G) = Σ_{|k| ≤ n} (−1)^k g(n − k²)` for `G = Σ_{d≥0} g(d)q^d`. -/
lemma n25_d_theta_coeff (G : ℚ⸨X⸩) (g : ℤ → ℤ) (hG : ∀ d, G.coeff d = ((g d : ℤ) : ℚ))
    (hg : ∀ d < 0, g d = 0) (n : ℕ) :
    (theta4 * G).coeff (n : ℤ) =
      ((∑ k ∈ Icc (-(n : ℤ)) n, (-1) ^ k.natAbs * g (n - k ^ 2) : ℤ) : ℚ) := by
  have h0 : HasSum (fun k : ℤ ↦ (-1 : ℚ⸨X⸩) ^ k * (pp : ℚ⸨X⸩) ^ (k ^ 2)) theta4 :=
    MockTheta.K2T155.k2_theta4
  have h := ((h0.mul_right G).map (HahnSeries.coeff.addMonoidHom (n : ℤ))
    (LaurentSeries.uniformContinuous_coeff (n : ℤ)).continuous)
  refine h.unique ?_
  push_cast
  convert n25_d_hasSum_finset (Icc (-(n : ℤ)) n) ?_ using 1
  · refine sum_congr rfl fun k _ ↦ ?_
    change _ = ((-1 : ℚ⸨X⸩) ^ k * (pp : ℚ⸨X⸩) ^ (k ^ 2) * G).coeff (n : ℤ)
    rw [n25_d_neg_one_zpow, n25_d_coeff_C_mul_pp, hG]
  · intro k hk
    change ((-1 : ℚ⸨X⸩) ^ k * (pp : ℚ⸨X⸩) ^ (k ^ 2) * G).coeff (n : ℤ) = 0
    rw [n25_d_neg_one_zpow, n25_d_coeff_C_mul_pp, hG, hg, Int.cast_zero, mul_zero]
    rw [mem_Icc, not_and_or] at hk
    rcases hk with hk | hk
    · nlinarith [mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -k - 1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k - 1 by omega)]

/-! ## Coefficients of the cone sums -/

/-- The coefficient of `qⁿ` of the cone sum `t4_N c w` with constant weights `w(r) = w₀(r)`. -/
lemma n25_d_hasSum_coeff_N (c : ℤ) (hc : c = 1 ∨ c = 3) (w : ℤ → ℚ⸨X⸩) (w₀ : ℤ → ℤ)
    (hw : ∀ r, w r = HahnSeries.C ((w₀ r : ℤ) : ℚ)) (hv : ∀ r, Valued.v (w r) ≤ 1) (n : ℤ) :
    HasSum (fun x : ℤ × ℤ ↦ if t4_cone c x.1 x.2 ∧ t4_e c x.1 x.2 = n then
      ((w₀ x.1 * (-1) ^ x.2.natAbs : ℤ) : ℚ) else 0) ((t4_N c w).coeff n) := by
  have h := (t4_summable c hc w hv).hasSum.map (HahnSeries.coeff.addMonoidHom n)
    (LaurentSeries.uniformContinuous_coeff n).continuous
  have h' : HasSum (fun x ↦ (t4_g c w x).coeff n) ((t4_N c w).coeff n) := h
  convert h' using 1
  funext x
  rw [t4_g]
  by_cases h1 : t4_cone c x.1 x.2
  · rw [ite_eq_left h1, hw, n25_d_neg_one_zpow, mul_assoc, ← mul_one (_ * (pp : ℚ⸨X⸩) ^ _),
      ← mul_assoc, ← mul_assoc, ← map_mul, n25_d_coeff_C_mul_pp, HahnSeries.coeff_one]
    by_cases h2 : t4_e c x.1 x.2 = n
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega)]; push_cast; ring
    · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1), HahnSeries.coeff_zero]

end MockTheta.N25
