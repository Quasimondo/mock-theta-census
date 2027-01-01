module

public import QSeries.Identities.MacdonaldSym
import Mathlib.Tactic

/-!
# The dimension count

Over a field `K` of characteristic zero, a series `F ∈ MS n K` that is antisymmetric under the
hyperoctahedral group (permutations of the variables, `xₐ ↦ xₐ⁻¹`) and satisfies
`F(…, p xₐ, …) = p^{−(n+1)} xₐ^{−(2n+2)} F(x)` in every variable is determined by its coefficient
of `x^ρ`, `ρ = (1, 2, …, n)` (`eq_zero_of_ac_rho`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology LaurentSeries QTheory

namespace QSeries.Macdonald

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- `l` with its `a`-th coordinate negated. -/
def negl (a : Fin n) (l : Fin n → ℤ) : Fin n → ℤ := fun k ↦ if k = a then -l k else l k

/-- `ρ = (1, 2, …, n)`. -/
def rho (n : ℕ) : Fin n → ℤ := fun i ↦ (i : ℤ) + 1

lemma pz_ne_zero (k : ℤ) : (pz k : K⸨X⸩) ≠ 0 := by
  rw [pz]; exact HahnSeries.single_ne_zero one_ne_zero

lemma eq_zero_of_eq_neg {x : K⟦X⟧} (h : x = -x) : x = 0 := by
  have : (2 : K⟦X⟧) * x = 0 := by rw [two_mul]; nth_rw 1 [h]; rw [neg_add_cancel]
  rcases mul_eq_zero.1 this with h2 | h2
  · exfalso
    have := congrArg (PowerSeries.constantCoeff) h2
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  · exact h2

section coeff

variable (F : MS n K)
  (hQ : ∀ a l, pz (l a) * ofP (ac l F) = pz (-((n : ℤ) + 1)) *
    ofP (ac (l + (NN n : ℤ) • Pi.single a 1) F))
  (hP : ∀ (σ : Equiv.Perm (Fin n)) l, ac (l ∘ σ) F = (σ.sign : ℤ) • ac l F)
  (hR : ∀ a l, ac (negl a l) F = -ac l F)

include hQ in
lemma zero_iff_shift (a : Fin n) (l : Fin n → ℤ) :
    ac l F = 0 ↔ ac (l + (NN n : ℤ) • Pi.single a 1) F = 0 := by
  have h := hQ a l
  constructor
  · intro h0
    rw [h0, map_zero, mul_zero] at h
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by rw [map_zero]; exact (mul_eq_zero.1 h.symm).resolve_left (pz_ne_zero _))
  · intro h0
    rw [h0, map_zero, mul_zero] at h
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (by rw [map_zero]; exact (mul_eq_zero.1 h).resolve_left (pz_ne_zero _))

omit [CharZero K] in
include hP in
lemma zero_iff_perm (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) :
    ac (l ∘ σ) F = 0 ↔ ac l F = 0 := by
  rw [hP]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

omit [CharZero K] in
include hR in
lemma zero_iff_negl (a : Fin n) (l : Fin n → ℤ) : ac (negl a l) F = 0 ↔ ac l F = 0 := by
  rw [hR, neg_eq_zero]

include hR in
lemma zero_of_coord_zero {a : Fin n} {l : Fin n → ℤ} (h : l a = 0) : ac l F = 0 := by
  have : negl a l = l := by funext k; by_cases hk : k = a <;> simp [negl, hk, h]
  have h2 := hR a l
  rw [this] at h2
  exact eq_zero_of_eq_neg h2

include hQ hR in
lemma zero_of_coord_top {a : Fin n} {l : Fin n → ℤ} (h : l a = n + 1) : ac l F = 0 := by
  set l' := l - (NN n : ℤ) • Pi.single a 1
  have h1 := hQ a l'
  have e1 : l' a = -((n : ℤ) + 1) := by simp [l', h, NN]; ring
  have e2 : l' + (NN n : ℤ) • Pi.single a 1 = l := by simp [l']
  rw [e1, e2] at h1
  have h3 : ac l' F = ac l F :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (mul_left_cancel₀ (pz_ne_zero _) h1)
  have e3 : negl a l' = l := by
    funext k; by_cases hk : k = a
    · subst hk; simp [negl, e1, h]
    · simp [negl, hk, l']
  have h4 := hR a l'
  rw [e3, h3] at h4
  exact eq_zero_of_eq_neg h4

include hP in
lemma zero_of_coord_eq {a b : Fin n} (hab : a ≠ b) {l : Fin n → ℤ} (h : l a = l b) :
    ac l F = 0 := by
  have e : l ∘ Equiv.swap a b = l := by
    funext k
    simp only [Function.comp_apply]
    rcases eq_or_ne k a with rfl | hka
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne k b with rfl | hkb
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
  have h2 := hP (Equiv.swap a b) l
  rw [e, Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one, neg_one_zsmul] at h2
  exact eq_zero_of_eq_neg h2

omit [CharZero K] in
include hR in
lemma zero_iff_negs (l : Fin n → ℤ) (s : Finset (Fin n)) :
    ac (fun k ↦ if k ∈ s then -l k else l k) F = 0 ↔ ac l F = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have e : (fun k ↦ if k ∈ insert a s then -l k else l k) =
        negl a (fun k ↦ if k ∈ s then -l k else l k) := by
      funext k
      by_cases hk : k = a
      · subst hk; simp [negl, ha]
      · simp [negl, hk]
    rw [e, zero_iff_negl F hR a, ih]

include hQ hP hR in
lemma zero_of_bounded (hρ : ac (rho n) F = 0) {l : Fin n → ℤ}
    (hb : ∀ a, |l a| ≤ n + 1) : ac l F = 0 := by
  classical
  by_cases h0 : ∃ a, l a = 0
  · obtain ⟨a, ha⟩ := h0; exact zero_of_coord_zero F hR ha
  simp only [not_exists] at h0
  by_cases ht : ∃ a, |l a| = n + 1
  · obtain ⟨a, ha⟩ := ht
    rcases abs_eq (by positivity) |>.1 ha with h | h
    · exact zero_of_coord_top F hQ hR h
    · rw [← zero_iff_negl F hR a]
      exact zero_of_coord_top F hQ hR (a := a) (by simp [negl, h])
  simp only [not_exists] at ht
  by_cases hd : ∃ a b, a ≠ b ∧ |l a| = |l b|
  · obtain ⟨a, b, hab, h⟩ := hd
    rcases abs_eq_abs.1 h with h | h
    · exact zero_of_coord_eq F hP hab h
    · rw [← zero_iff_negl F hR b]
      exact zero_of_coord_eq F hP hab (by simp [negl, hab, h])
  simp only [not_exists, not_and] at hd
  -- `|l|` is a bijection onto `{1, …, n}`
  have hlt : ∀ k, |l k| - 1 < n := fun k ↦ by
    have h1 := hb k
    have h2 := ht k
    omega
  let τf : Fin n → Fin n := fun k ↦ ⟨(|l k| - 1).toNat, by have := hlt k; have := k.pos; omega⟩
  have hτ : Function.Injective τf := by
    intro a b hab
    by_contra hne
    have h1 : (|l a| - 1).toNat = (|l b| - 1).toNat := congrArg Fin.val hab
    have := abs_pos.2 (h0 a); have := abs_pos.2 (h0 b)
    exact hd a b hne (by omega)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτ)
  have hm : (fun k ↦ if k ∈ univ.filter (fun k ↦ l k < 0) then -l k else l k) = rho n ∘ τ := by
    funext k
    have := abs_pos.2 (h0 k)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, rho, τ,
      Equiv.ofBijective_apply, τf]
    split_ifs with h
    · rw [abs_of_neg h] at this ⊢; omega
    · rw [abs_of_nonneg (not_lt.1 h)] at this ⊢; omega
  rw [← zero_iff_negs F hR l (univ.filter fun k ↦ l k < 0), hm, zero_iff_perm F hP]
  exact hρ

include hQ hP hR in
theorem ac_eq_zero_of_rho (hρ : ac (rho n) F = 0) (l : Fin n → ℤ) : ac l F = 0 := by
  classical
  induction h : (∑ a, (l a).natAbs) using Nat.strong_induction_on generalizing l with
  | _ m ih =>
  by_cases hb : ∀ a, |l a| ≤ n + 1
  · exact zero_of_bounded F hQ hP hR hρ hb
  simp only [not_forall, not_le] at hb
  obtain ⟨a, ha⟩ := hb
  have key : ∀ l' : Fin n → ℤ, (∀ k, k ≠ a → l' k = l k) → (l' a).natAbs < (l a).natAbs →
      ac l' F = 0 := by
    intro l' h1 h2
    refine ih _ ?_ l' rfl
    rw [← h]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨a, Finset.mem_univ _, h2⟩
    by_cases hk : k = a
    · subst hk; exact h2.le
    · rw [h1 k hk]
  rcases le_or_gt 0 (l a) with hpos | hneg
  · rw [abs_of_nonneg hpos] at ha
    set l' := l - (NN n : ℤ) • Pi.single a 1
    have e : l' + (NN n : ℤ) • Pi.single a 1 = l := by simp [l']
    rw [← e, ← zero_iff_shift F hQ a l']
    refine key l' (fun k hk ↦ by simp [l', Pi.single_eq_of_ne hk]) ?_
    simp only [l', Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, NN]
    push_cast
    omega
  · rw [abs_of_neg hneg] at ha
    rw [zero_iff_shift F hQ a l]
    refine key _ (fun k hk ↦ by simp [Pi.single_eq_of_ne hk]) ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, NN]
    push_cast
    omega

end coeff

/-- The space of `Cₙ` theta functions: quasi-periodic in every variable, antisymmetric under
the hyperoctahedral group. -/
def IsCn (F : MS n K) : Prop :=
  (∀ a, IsQP a (NN n) 0 (pz (-((n : ℤ) + 1))) F) ∧
    (∀ σ : Equiv.Perm (Fin n), aut (permAE σ) F = (σ.sign : ℤ) • F) ∧
    (∀ a, aut (negAE a) F = -F)

omit [CharZero K] in
theorem isCn_Lc : IsCn (Lc n K) :=
  ⟨isQP_Lc, aut_Lc_perm, aut_Lc_neg⟩

omit [CharZero K] in
theorem isCn_Wc : IsCn (Wc n K) :=
  ⟨isQP_Wc, aut_Wc_perm, aut_Wc_neg⟩

omit [CharZero K] in
theorem IsCn.sc_mul_sub {F G : MS n K} (hF : IsCn F) (hG : IsCn G) (u v : K⟦X⟧) :
    IsCn (sc u * F - sc v * G) := by
  refine ⟨fun a ↦ ((hF.1 a).sc_mul u).sub ((hG.1 a).sc_mul v), fun σ ↦ ?_, fun a ↦ ?_⟩
  · rw [map_sub, map_mul, map_mul, aut_sc, aut_sc, hF.2.1, hG.2.1, smul_sub, mul_smul_comm,
      mul_smul_comm]
  · rw [map_sub, map_mul, map_mul, aut_sc, aut_sc, hF.2.2, hG.2.2]; ring

theorem eq_zero_of_isCn {F : MS n K} (hF : IsCn F) (hρ : ac (rho n) F = 0) : F = 0 := by
  refine ac_ext fun l ↦ ?_
  rw [map_zero]
  refine ac_eq_zero_of_rho F (fun a l ↦ ?_) (fun σ l ↦ ?_) (fun a l ↦ ?_) hρ l
  · have := hF.1 a l
    rwa [sub_zero] at this
  · have := ac_aut (permAE σ) F l
    rw [hF.2.1, map_zsmul, permAE_symm_apply] at this
    exact this.symm
  · have := ac_aut (negAE a) F l
    rw [hF.2.2, map_neg, negAE_symm] at this
    exact this.symm

/-- **The `Cₙ` theta functions form a line**: `a_ρ(Wc) · Lc = a_ρ(Lc) · Wc`. -/
theorem sc_ac_rho_mul_Lc :
    sc (ac (rho n) (Wc n K)) * Lc n K = sc (ac (rho n) (Lc n K)) * Wc n K := by
  rw [← sub_eq_zero]
  refine eq_zero_of_isCn (isCn_Lc.sc_mul_sub isCn_Wc _ _) ?_
  rw [map_sub, ac_sc_mul, ac_sc_mul, mul_comm, sub_self]

end QSeries.Macdonald
