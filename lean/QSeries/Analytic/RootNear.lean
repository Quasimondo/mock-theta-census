module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A root of a complex polynomial near a point of small value

For a monic `p ∈ ℂ[X]` of degree `n ≥ 1` and any `c ∈ ℂ` there is a root `r` of `p` with
`|c − r|ⁿ ≤ |p(c)|` (`exists_isRoot_norm_sub_pow_le`): `p(c) = ∏(c − rᵢ)` over the roots, and
every factor is at least the smallest one. With `|p(c)| ≤ δⁿ` this places a root in the closed
disc of radius `δ` about `c` (`exists_isRoot_norm_sub_le`), which is how certified enclosures of
algebraic numbers are obtained from an approximate root.
-/

@[expose] public section

open Polynomial

namespace QSeries.Analytic

lemma pow_card_le_prod_of_nonneg (s : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ s, a ≤ x) : a ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm]
    have hb : a ≤ b := h b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul hb ih' (pow_nonneg ha _) (ha.trans hb)

/-- A monic complex polynomial `p` of positive degree `n` has a root `r` with
`|c − r|ⁿ ≤ |p(c)|`. -/
theorem exists_isRoot_norm_sub_pow_le {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree ≠ 0)
    (c : ℂ) : ∃ r : ℂ, p.IsRoot r ∧ ‖c - r‖ ^ p.natDegree ≤ ‖p.eval c‖ := by
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    rw [h, Multiset.card_zero] at hcard
    exact hd hcard.symm
  obtain ⟨r, hr, hmin⟩ := p.roots.toFinset.exists_min_image (fun a ↦ ‖c - a‖) hne
  rw [Multiset.mem_toFinset] at hr
  refine ⟨r, (mem_roots hp.ne_zero).1 hr, ?_⟩
  conv_rhs => rw [← hprod]
  rw [eval_multiset_prod, Multiset.map_map, Multiset.norm_prod, Multiset.map_map]
  have h := pow_card_le_prod_of_nonneg (p.roots.map ((norm : ℂ → ℝ) ∘
    (fun x ↦ eval c x) ∘ fun a ↦ X - C a)) (a := ‖c - r‖) (norm_nonneg _) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      simpa using hmin a (Multiset.mem_toFinset.2 ha))
  rwa [Multiset.card_map, hcard] at h

/-- If `|p(c)| ≤ δⁿ` (`p` monic of degree `n ≥ 1`, `δ ≥ 0`), `p` has a root within `δ` of `c`. -/
theorem exists_isRoot_norm_sub_le {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree ≠ 0) (c : ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖p.eval c‖ ≤ δ ^ p.natDegree) :
    ∃ r : ℂ, p.IsRoot r ∧ ‖r - c‖ ≤ δ := by
  obtain ⟨r, hr, hle⟩ := exists_isRoot_norm_sub_pow_le hp hd c
  refine ⟨r, hr, ?_⟩
  rw [norm_sub_rev]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ hd).1 (hle.trans h)

end QSeries.Analytic
