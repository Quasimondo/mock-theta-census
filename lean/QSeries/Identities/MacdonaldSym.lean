module

public import QSeries.Identities.MacdonaldCn
import Mathlib.Tactic

/-!
# Antisymmetry of the two sides under the hyperoctahedral group

A linear automorphism `e` of `ℤⁿ` induces a continuous ring automorphism `aut e` of `MS n K`, with
`ac l (aut e F) = ac (e⁻¹ l) F`. For permutations of the variables and for `xₐ ↦ xₐ⁻¹`, both `Lc`
and `Wc` change by the sign of the signed permutation.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology LaurentSeries QTheory

namespace QSeries.Macdonald

variable {n : ℕ} {K : Type*} [CommRing K]

/-- The ring automorphism induced by an automorphism of the exponent lattice. -/
noncomputable def aut (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) : MS n K →+* MS n K :=
  PowerSeries.map (AddMonoidAlgebra.mapDomainRingEquiv K e).toRingHom

lemma ac_aut (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) (F : MS n K) (l : Fin n → ℤ) :
    ac l (aut e F) = ac (e.symm l) F := by
  ext d
  rw [coeff_ac, coeff_ac, aut, PowerSeries.coeff_map]
  simp [AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]

lemma aut_xm (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) (v : Fin n → ℤ) :
    aut e (xm v : MS n K) = xm (e v) := by
  refine ac_ext fun l ↦ ?_
  rw [ac_aut, ac_xm, ac_xm]
  simp only [AddEquiv.symm_apply_eq]

lemma aut_sc (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) (c : K⟦X⟧) : aut e (sc c : MS n K) = sc c := by
  refine ac_ext fun l ↦ ?_
  rw [ac_aut, ac_sc, ac_sc]
  simp only [AddEquiv.map_eq_zero_iff]

lemma aut_X (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) : aut e (X : MS n K) = X := PowerSeries.map_X _

lemma continuous_aut (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) : Continuous (aut e : MS n K → MS n K) :=
  PowerSeries.DiscreteTopology.continuous_map

lemma aut_thq [Nontrivial K] (e : (Fin n → ℤ) ≃+ (Fin n → ℤ)) {r : ℕ} (hr : 0 < r) (j : ℕ)
    (ε : Kˣ) (v : Fin n → ℤ) : aut e (thq r j ε v : MS n K) = thq r j ε (e v) := by
  have hq : IsTopologicallyNilpotent ((X : MS n K) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  rw [thq, thq, map_mul, map_mul, map_qPochhammerInf _ (continuous_aut e) _ hq,
    map_qPochhammerInf _ (continuous_aut e) _ hq, map_qPochhammerInf _ (continuous_aut e) _ hq,
    map_pow, aut_X]
  simp only [ta, tb, map_mul, aut_sc, aut_xm, map_neg]

lemma tc_one_sub (k : ℤ) : (tc 1 0 1 (1 - k) : K⟦X⟧) = -tc 1 0 1 k := by
  have hE : tE 1 0 (1 - k) = tE 1 0 k := by
    simp only [tE, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
    congr 1; ring
  rw [tc, tc, hE, ← neg_mul, ← map_neg]
  congr 2
  rcases Int.even_or_odd k with hk | hk
  · have h1 : Odd (1 - k) := by rcases hk with ⟨m, rfl⟩; exact ⟨-m, by ring⟩
    rw [h1.neg_one_zpow, hk.neg_one_zpow]; simp
  · have h1 : Even (1 - k) := by rcases hk with ⟨m, rfl⟩; exact ⟨-m, by ring⟩
    rw [h1.neg_one_zpow, hk.neg_one_zpow]; simp

/-- `Θ(x^{−v}) = −x^{−v} Θ(x^v)`. -/
theorem th_neg [Nontrivial K] {v : Fin n → ℤ} (hv : v ≠ 0) :
    (th (-v) : MS n K) = -(xm (-v) * th v) := by
  have hv' : -v ≠ 0 := neg_ne_zero.2 hv
  refine ac_ext fun l ↦ ?_
  rw [map_neg, ac_xm_mul, sub_neg_eq_add]
  by_cases h : ∃ k : ℤ, l = k • -v
  · obtain ⟨k, rfl⟩ := h
    rw [show k • -v + v = (1 - k) • v by rw [sub_smul, one_smul, smul_neg]; abel,
      ac_thq_smul one_pos (Nat.zero_le 1) 1 hv', ac_thq_smul one_pos (Nat.zero_le 1) 1 hv,
      tc_one_sub, neg_neg]
  · simp only [not_exists] at h
    rw [ac_thq_of_notMem one_pos (Nat.zero_le 1) 1 h, ac_thq_of_notMem one_pos (Nat.zero_le 1) 1
      (fun k hk ↦ h (1 - k) (by rw [sub_smul, one_smul, smul_neg, ← hk]; abel)), neg_zero]

lemma th_zero [Nontrivial K] : (th 0 : MS n K) = 0 := by
  have hq : IsTopologicallyNilpotent ((X : MS n K) ^ 1) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 1).2 one_ne_zero
  have ha : (ta 0 1 0 : MS n K) = 1 := by
    rw [ta, xm_zero, mul_one, pow_zero, mul_one, Units.val_one, map_one, map_one]
  rw [th, thq, ha, qPochhammerInf_eq_one_sub_mul_qPochhammerInf (a := (1 : MS n K)) hq, sub_self,
    zero_mul, mul_zero, zero_mul]

/-- Permutation of the variables, `x_i ↦ x_{σ i}`. -/
def permAE (σ : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun l := l ∘ σ.symm
  invFun l := l ∘ σ
  left_inv l := by funext k; simp
  right_inv l := by funext k; simp
  map_add' _ _ := rfl

lemma permAE_single (σ : Equiv.Perm (Fin n)) (i : Fin n) (z : ℤ) :
    permAE σ (z • Pi.single i 1) = z • Pi.single (σ i) 1 := by
  funext k
  simp only [permAE, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply, Pi.smul_apply,
    Pi.single_apply, Equiv.symm_apply_eq]

lemma permAE_single' (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAE σ (Pi.single i 1) = Pi.single (σ i) 1 := by
  simpa using permAE_single σ i 1

lemma permAE_symm_apply (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) :
    (permAE σ).symm l = l ∘ σ := rfl

variable [Nontrivial K]

lemma aut_fc_perm (σ : Equiv.Perm (Fin n)) (j : ℕ) (i : Fin n) :
    aut (permAE σ) (fc j i : MS n K) = fc j (σ i) := by
  have hr : 0 < NN n := by positivity
  rw [fc, fc, map_sub, map_mul, map_mul, aut_xm, aut_xm, aut_thq _ hr, aut_thq _ hr, map_neg,
    permAE_single, permAE_single, permAE_single]

theorem aut_Lc_perm (σ : Equiv.Perm (Fin n)) :
    aut (permAE σ) (Lc n K) = (σ.sign : ℤ) • Lc n K := by
  rw [Lc, RingHom.map_det, zsmul_eq_mul, ← Matrix.det_permute]
  congr 1
  ext i j
  simp [aut_fc_perm]

lemma aut_Af_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    aut (permAE σ) (Af i : MS n K) = Af (σ i) := by
  simp only [Af, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, permAE_single, permAE_single']

lemma aut_Bf_perm (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    aut (permAE σ) (Bf i k : MS n K) = Bf (σ i) (σ k) := by
  simp only [Bf, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, map_add, map_sub,
    permAE_single']

lemma Bf_self (i : Fin n) : (Bf i i : MS n K) = 0 := by
  rw [Bf, sub_self, th_zero, mul_zero]

lemma Bf_swap (i k : Fin n) : (Bf i k : MS n K) = -Bf k i := by
  by_cases h : i = k
  · subst h; rw [Bf_self, neg_zero]
  have hv : (Pi.single i 1 - Pi.single k 1 : Fin n → ℤ) ≠ 0 := by
    intro h'; have := congrFun h' i; simp [Pi.single_eq_of_ne h] at this
  rw [Bf, Bf, show (Pi.single k 1 - Pi.single i 1 : Fin n → ℤ) =
    -(Pi.single i 1 - Pi.single k 1) by abel, th_neg hv, add_comm (Pi.single k 1)]
  have h' : (xm (-Pi.single k 1) : MS n K) * xm (-(Pi.single i 1 - Pi.single k 1)) =
      xm (-Pi.single i 1) := by rw [← xm_add]; congr 1; abel
  linear_combination (-(th (Pi.single i 1 + Pi.single k 1) * th (Pi.single i 1 - Pi.single k 1)
    : MS n K)) * h'

theorem aut_Wc_perm (σ : Equiv.Perm (Fin n)) :
    aut (permAE σ) (Wc n K) = (σ.sign : ℤ) • Wc n K := by
  rw [Wc, map_mul, map_prod, map_prod]
  simp_rw [map_prod, aut_Af_perm, aut_Bf_perm]
  rw [Equiv.prod_comp σ (fun i ↦ (Af i : MS n K)),
    σ.prod_Ioi_comp_eq_sign_mul_prod (f := fun i k ↦ (Bf i k : MS n K)) Bf_swap, zsmul_eq_mul]
  ring

/-- Inversion of one variable, `xₐ ↦ xₐ⁻¹`. -/
def negAE (a : Fin n) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun l k := if k = a then -l k else l k
  invFun l k := if k = a then -l k else l k
  left_inv l := by funext k; by_cases h : k = a <;> simp [h]
  right_inv l := by funext k; by_cases h : k = a <;> simp [h]
  map_add' l m := by funext k; by_cases h : k = a <;> simp [h]; abel

lemma negAE_single_self (a : Fin n) (z : ℤ) :
    negAE a (z • Pi.single a 1) = -(z • Pi.single a 1) := by
  funext k; by_cases h : k = a <;> simp [negAE, h]

lemma negAE_single_ne {a i : Fin n} (h : i ≠ a) (z : ℤ) :
    negAE a (z • Pi.single i 1) = z • Pi.single i 1 := by
  funext k; by_cases hk : k = a
  · subst hk; simp [negAE, Pi.single_eq_of_ne' h]
  · simp [negAE, hk]

lemma negAE_symm (a : Fin n) (l : Fin n → ℤ) :
    (negAE a).symm l = fun k ↦ if k = a then -l k else l k := rfl

lemma aut_fc_neg_self (a : Fin n) (j : ℕ) :
    aut (negAE a) (fc j a : MS n K) = -fc j a := by
  have hr : 0 < NN n := by positivity
  rw [fc, map_sub, map_mul, map_mul, aut_xm, aut_xm, aut_thq _ hr, aut_thq _ hr, map_neg,
    negAE_single_self, negAE_single_self, negAE_single_self, neg_neg, ← neg_smul, ← neg_smul]
  rw [← neg_smul, show -((n : ℤ) + 1 - j) = (j : ℤ) - n - 1 by ring]
  simp only [neg_smul]
  rw [show -(((j : ℤ) - n - 1) • Pi.single a 1) = ((n : ℤ) + 1 - j) • (Pi.single a 1 : Fin n → ℤ)
    by rw [← neg_smul]; congr 1; ring]
  ring

lemma aut_fc_neg_ne {a i : Fin n} (h : i ≠ a) (j : ℕ) :
    aut (negAE a) (fc j i : MS n K) = fc j i := by
  have hr : 0 < NN n := by positivity
  rw [fc, map_sub, map_mul, map_mul, aut_xm, aut_xm, aut_thq _ hr, aut_thq _ hr, map_neg,
    negAE_single_ne h, negAE_single_ne h, negAE_single_ne h]

theorem aut_Lc_neg (a : Fin n) : aut (negAE a) (Lc n K) = -Lc n K := by
  rw [Lc, RingHom.map_det]
  have : (aut (negAE a)).mapMatrix (Matrix.of fun i j : Fin n ↦ (fc (j.val + 1) i : MS n K)) =
      (Matrix.of fun i j : Fin n ↦ (fc (j.val + 1) i : MS n K)).updateRow a
        ((-1 : MS n K) • (Matrix.of fun i j : Fin n ↦ (fc (j.val + 1) i : MS n K)) a) := by
    ext i j
    by_cases h : i = a
    · subst h; simp [aut_fc_neg_self]
    · simp [Matrix.updateRow_ne h, aut_fc_neg_ne h]
  rw [this, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

lemma negAE_single_self' (a : Fin n) : negAE a (Pi.single a 1) = -Pi.single a 1 := by
  simpa using negAE_single_self a 1

lemma negAE_single_ne' {a i : Fin n} (h : i ≠ a) : negAE a (Pi.single i 1) = Pi.single i 1 := by
  simpa using negAE_single_ne h 1

lemma aut_Af_neg (a i : Fin n) :
    aut (negAE a) (Af i : MS n K) = (if i = a then -1 else 1) * Af i := by
  by_cases h : i = a
  · subst h
    have hv : ((2 : ℤ) • Pi.single i 1 : Fin n → ℤ) ≠ 0 := single_ne_zero' i 2 (by norm_num)
    simp only [Af, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, negAE_single_self,
      negAE_single_self', neg_neg, ite_true]
    rw [← th, th_neg hv]
    have hx : (xm (Pi.single i 1) : MS n K) * xm (-((2 : ℤ) • Pi.single i 1)) =
        xm (-Pi.single i 1) := by rw [← xm_add]; congr 1; rw [two_smul]; abel
    linear_combination (-(th ((2 : ℤ) • Pi.single i 1)) : MS n K) * hx
  · simp only [Af, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, negAE_single_ne h,
      negAE_single_ne' h, h, ite_false, one_mul]

lemma aut_Bf_neg (a : Fin n) {i k : Fin n} (hik : i ≠ k) :
    aut (negAE a) (Bf i k : MS n K) = Bf i k := by
  by_cases hi : i = a
  · subst hi
    have hv1 : (Pi.single i 1 + Pi.single k 1 : Fin n → ℤ) ≠ 0 := by
      intro h; have := congrFun h i; simp [Pi.single_eq_of_ne hik] at this
    have hv2 : (Pi.single i 1 - Pi.single k 1 : Fin n → ℤ) ≠ 0 := by
      intro h; have := congrFun h i; simp [Pi.single_eq_of_ne hik] at this
    simp only [Bf, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, map_add, map_sub,
      negAE_single_self', negAE_single_ne' (Ne.symm hik), neg_neg]
    rw [show (-Pi.single i 1 + Pi.single k 1 : Fin n → ℤ) = -(Pi.single i 1 - Pi.single k 1) by
      abel, show (-Pi.single i 1 - Pi.single k 1 : Fin n → ℤ) = -(Pi.single i 1 + Pi.single k 1)
      by abel, ← th, ← th, th_neg hv1, th_neg hv2, ← th, ← th]
    have hx : (xm (Pi.single i 1) : MS n K) * xm (-(Pi.single i 1 - Pi.single k 1)) *
        xm (-(Pi.single i 1 + Pi.single k 1)) = xm (-Pi.single i 1) := by
      rw [← xm_add, ← xm_add]; congr 1; abel
    linear_combination (th (Pi.single i 1 + Pi.single k 1) * th (Pi.single i 1 - Pi.single k 1)
      : MS n K) * hx
  by_cases hk : k = a
  · subst hk
    simp only [Bf, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, map_add, map_sub,
      negAE_single_self', negAE_single_ne' hi]
    rw [← sub_eq_add_neg, ← sub_neg_eq_add]
    ring
  · simp only [Bf, map_mul, aut_xm, th, aut_thq _ one_pos, map_neg, map_add, map_sub,
      negAE_single_ne' hi, negAE_single_ne' hk]

theorem aut_Wc_neg (a : Fin n) : aut (negAE a) (Wc n K) = -Wc n K := by
  rw [Wc, map_mul, map_prod, map_prod]
  simp_rw [map_prod, aut_Af_neg]
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k hk ↦
    aut_Bf_neg (K := K) a (Finset.mem_Ioi.1 hk).ne, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

end QSeries.Macdonald
