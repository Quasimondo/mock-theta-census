module

public import QSeries.AppellLerch.HeckeSum
import Mathlib.Tactic

/-!
# `f_{a,b,c}` as a sum over `ℕ × ℕ`

For `0 < ‖q‖ < 1`, `x, y ≠ 0`, `a, c ≥ 1`, `b ≥ 0` (`hasSum_heckeF_nat`):

`f_{a,b,c}(x, y, q) = Σ_{r,s≥0} (C(r, s) − C(−1 − r, −1 − s))`,

`C = heckeC a b c x y q` the uncut term: the cone `r, s ≥ 0` and the cone `r, s < 0` (with
`sg = −1`) are the images of `ℕ × ℕ` under `(r, s) ↦ (r, s)` and `(r, s) ↦ (−1 − r, −1 − s)`.
-/

@[expose] public section

namespace QSeries.AppellLerch

noncomputable section

/-- **`f_{a,b,c}` over `ℕ × ℕ`**: the two cones, `(r, s)` and `(−1 − r, −1 − s)`, `r, s ≥ 0`. -/
theorem hasSum_heckeF_nat {a b c : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) {x y q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ heckeC a b c x y q ((p.1 : ℤ), (p.2 : ℤ)) -
      heckeC a b c x y q (-1 - (p.1 : ℤ), -1 - (p.2 : ℤ))) (heckeF a b c x y q) := by
  set T := heckeTerm a b c x y q with hTdef
  have hT := hasSum_heckeF ha hb hc hq0 hq hx hy
  rw [← hTdef] at hT
  set φp : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ)) with hφp
  set φm : ℕ × ℕ → ℤ × ℤ := fun p ↦ (-1 - (p.1 : ℤ), -1 - (p.2 : ℤ)) with hφm
  have ip : Function.Injective φp := by
    intro u v h; simp only [hφp, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have im : Function.Injective φm := by
    intro u v h; simp only [hφm, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  set Up := (Set.range φp).indicator T
  set Um := (Set.range φm).indicator T
  have hsp := (hT.summable.indicator (Set.range φp)).hasSum
  have hsm := (hT.summable.indicator (Set.range φm)).hasSum
  have hp := (ip.hasSum_iff fun z hz ↦ Set.indicator_of_notMem hz T).mpr hsp
  have hm := (im.hasSum_iff fun z hz ↦ Set.indicator_of_notMem hz T).mpr hsm
  have hsplit : ∀ z, T z = Up z + Um z := by
    rintro ⟨r, s⟩
    by_cases h1 : 0 ≤ r ∧ 0 ≤ s
    · have : (r, s) ∈ Set.range φp := ⟨(r.toNat, s.toNat), by simp [hφp]; omega⟩
      have h2 : (r, s) ∉ Set.range φm := by
        rintro ⟨u, hu⟩; simp only [hφm, Prod.mk.injEq] at hu; omega
      simp [Up, Um, Set.indicator_of_mem this, Set.indicator_of_notMem h2]
    by_cases h3 : r < 0 ∧ s < 0
    · have : (r, s) ∈ Set.range φm :=
        ⟨((-1 - r).toNat, (-1 - s).toNat), by simp [hφm]; omega⟩
      have h2 : (r, s) ∉ Set.range φp := by
        rintro ⟨u, hu⟩; simp only [hφp, Prod.mk.injEq] at hu; omega
      simp [Up, Um, Set.indicator_of_mem this, Set.indicator_of_notMem h2]
    · have h2 : (r, s) ∉ Set.range φp := by
        rintro ⟨u, hu⟩; simp only [hφp, Prod.mk.injEq] at hu; omega
      have h4 : (r, s) ∉ Set.range φm := by
        rintro ⟨u, hu⟩; simp only [hφm, Prod.mk.injEq] at hu; omega
      have h0 : T (r, s) = 0 := by
        simp only [hTdef, heckeTerm, heckeCone]
        rw [ite_eq_right (by omega), zero_mul]
      simp [Up, Um, Set.indicator_of_notMem h2, Set.indicator_of_notMem h4, h0]
  have hF : heckeF a b c x y q = ∑' z, Up z + ∑' z, Um z :=
    hT.unique ((hsp.add hsm).congr_fun hsplit)
  rw [hF]
  refine (hp.add hm).congr_fun fun p ↦ ?_
  have e1 : (Up ∘ φp) p = heckeC a b c x y q ((p.1 : ℤ), (p.2 : ℤ)) := by
    simp only [Function.comp, Up, Set.indicator_of_mem (Set.mem_range_self p), hTdef,
      heckeTerm, hφp, heckeCone]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), one_mul]
  have e2 : (Um ∘ φm) p = -heckeC a b c x y q (-1 - (p.1 : ℤ), -1 - (p.2 : ℤ)) := by
    simp only [Function.comp, Um, Set.indicator_of_mem (Set.mem_range_self p), hTdef,
      heckeTerm, hφm, heckeCone]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), neg_one_mul]
  rw [e1, e2, sub_eq_add_neg]

end

end QSeries.AppellLerch
