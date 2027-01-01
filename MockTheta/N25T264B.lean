module

public import MockTheta.N25T264A
public import MockTheta.Z5C71
import Mathlib.Tactic

/-!
# v245 Theorem 264: the norm cone of `ℚ(√5)` and the representations by `s² + 5k²`

The counting steps of the proof of v245 Theorem 264 (`docs/addendum-v245.md` §2):

* `n25_b_symm`: a sum over a finite set with a sign-reversing symmetry is the sum over the fixed
  part plus twice the sum over the positive part;
* `n25_b_cone5_mod4`: `Σ_{coneSet M} (−1)^{⌊x/5⌋} ≡ [M = s²](−1)^{⌊2s/5⌋} + (#coneSet M − [M = □])
  (mod 4)` (the points `(x, ±y)` have the same sign; `y = 0` occurs iff `M = s²`, `x = 2s`), and
  `n25_b_cone5_mod2`;
* `n25_b_card_cone`: `#coneSet M = Σ_{d∣M} χ₅(d)` for `M ≡ ±1 (mod 5)`: the cone is the
  fundamental domain of Lemma P236 (ii) in the coordinates `(x, y) = (2m + a, a)`, which is in
  bijection with the ideals of `ℤ[φ]` (`MockTheta.Z5.C71.eqvD`), whose number is `rI M = rD M`;
* `n25_b_card_rep`: `#{(s, k) ∈ ℤ² : s² + 5k² = M} = 2·[M = □] + 4·#{k ≥ 1 : M − 5k² = □ > 0}`
  for `5 ∤ M` (`n25_b_Nm M` is the set of these `k²`).
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open QSeries.Arithmetic.GoldenInt MockTheta.V208 MockTheta.Z5.C71

/-! ## Sums with a symmetry -/

/-- A sum over a finite set `S` with an involution `σ` that reverses the sign of `h` and fixes
`f`: `Σ_S f = Σ_{h = 0} f + 2Σ_{h > 0} f`. -/
lemma n25_b_symm {α : Type*} (S : Finset α) (σ : α → α) (h f : α → ℤ)
    (hσ : ∀ a ∈ S, σ a ∈ S) (hσσ : ∀ a ∈ S, σ (σ a) = a) (hh : ∀ a ∈ S, h (σ a) = -h a)
    (hf : ∀ a ∈ S, f (σ a) = f a) :
    ∑ a ∈ S, f a = ∑ a ∈ S with h a = 0, f a + 2 * ∑ a ∈ S with 0 < h a, f a := by
  have h1 := sum_filter_add_sum_filter_not S (fun a ↦ h a = 0) f
  have h2 := sum_filter_add_sum_filter_not (S.filter fun a ↦ ¬ h a = 0) (fun a ↦ 0 < h a) f
  rw [filter_filter, filter_filter] at h2
  have e1 : S.filter (fun a ↦ ¬ h a = 0 ∧ 0 < h a) = S.filter (fun a ↦ 0 < h a) :=
    filter_congr fun a _ ↦ by omega
  have e2 : S.filter (fun a ↦ ¬ h a = 0 ∧ ¬ 0 < h a) = S.filter (fun a ↦ h a < 0) :=
    filter_congr fun a _ ↦ by omega
  have e3 : ∑ a ∈ S with h a < 0, f a = ∑ a ∈ S with 0 < h a, f a := by
    refine sum_nbij' σ σ ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_filter] at ha ⊢
      exact ⟨hσ a ha.1, by rw [hh a ha.1]; omega⟩
    · intro a ha
      rw [mem_filter] at ha ⊢
      exact ⟨hσ a ha.1, by rw [hh a ha.1]; omega⟩
    · intro a ha
      exact hσσ a (mem_filter.1 ha).1
    · intro a ha
      exact hσσ a (mem_filter.1 ha).1
    · intro a ha
      exact (hf a (mem_filter.1 ha).1).symm
  rw [e1, e2, e3] at h2
  linarith

/-! ## The cone sums modulo 4 -/

lemma n25_b_mem_cone {M : ℕ} {p : ℤ × ℤ} :
    p ∈ n25_coneSet M ↔ p.1 ^ 2 - 5 * p.2 ^ 2 = 4 * (M : ℤ) ∧ |5 * p.2| < p.1 := by
  rw [n25_coneSet, mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h2
  have hx : 1 ≤ p.1 := by omega
  have h3 : 25 * p.2 ^ 2 < p.1 ^ 2 := by nlinarith
  have h4 := Int.le_self_sq p.1
  have h5 := Int.le_self_sq p.2
  have h6 : -p.2 ≤ p.2 ^ 2 := by simpa using Int.le_self_sq (-p.2)
  refine ⟨⟨hx, by linarith⟩, by linarith, by linarith⟩

/-- The part `y = 0` of a sum over the cone: the point `(2s, 0)` if `M = s² > 0`. -/
lemma n25_b_cone_zero (M : ℕ) (f : ℤ × ℤ → ℤ) :
    ∑ p ∈ n25_coneSet M with p.2 = 0, f p =
      if IsSquare M ∧ 0 < M then f (2 * (M.sqrt : ℤ), 0) else 0 := by
  split_ifs with h
  · obtain ⟨⟨s, rfl⟩, hs⟩ := h
    have hs0 : 0 < s := Nat.pos_of_mul_pos_left hs
    rw [Nat.sqrt_eq]
    have e : (n25_coneSet (s * s)).filter (fun p ↦ p.2 = 0) = {(2 * (s : ℤ), 0)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, n25_b_mem_cone, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        simp only [mul_zero, abs_zero] at h2
        refine ⟨?_, rfl⟩
        push_cast at h1
        have h3 : (x - 2 * s) * (x + 2 * s) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 h3 with h | h <;> omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨by push_cast; ring, ?_⟩, rfl⟩
        simp only [mul_zero, abs_zero]
        omega
    rw [e, sum_singleton]
  · refine sum_eq_zero fun p hp ↦ ?_
    exfalso
    rw [mem_filter, n25_b_mem_cone] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    rw [h3] at h1 h2
    simp only [mul_zero, abs_zero] at h2
    have hx : (2 : ℤ) ∣ p.1 :=
      (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨M, by linear_combination h1⟩
    obtain ⟨t, ht⟩ := hx
    have h6 : (M : ℤ) = t.natAbs * t.natAbs := by
      rw [Int.natAbs_mul_self']; rw [ht] at h1; linarith
    have h7 : M = t.natAbs * t.natAbs := by exact_mod_cast h6
    refine h ⟨⟨t.natAbs, h7⟩, Nat.pos_of_ne_zero ?_⟩
    rintro rfl
    have : t.natAbs = 0 := by
      rcases Nat.mul_eq_zero.1 h7.symm with h | h <;> exact h
    omega

/-- Sums over the cone of a function that is even in `y`. -/
lemma n25_b_cone_symm (M : ℕ) (f : ℤ × ℤ → ℤ) (hf : ∀ x y, f (x, -y) = f (x, y)) :
    ∑ p ∈ n25_coneSet M, f p = (if IsSquare M ∧ 0 < M then f (2 * (M.sqrt : ℤ), 0) else 0) +
      2 * ∑ p ∈ n25_coneSet M with 0 < p.2, f p := by
  rw [← n25_b_cone_zero]
  refine n25_b_symm (n25_coneSet M) (fun p ↦ (p.1, -p.2)) (fun p ↦ p.2) f ?_ ?_ ?_ ?_
  · intro p hp
    rw [n25_b_mem_cone] at hp ⊢
    simpa [abs_neg] using hp
  · intro p _; simp
  · intro p _; rfl
  · intro p _; exact hf p.1 p.2

/-- `Σ_{coneSet M} (−1)^{⌊x/5⌋} ≡ [M = s²](−1)^{⌊2s/5⌋} + (#coneSet M − [M = □]) (mod 4)`. -/
lemma n25_b_cone5_mod4 (M : ℕ) (hM : 0 < M) :
    n25_cone5 M ≡
      n25_sqTerm M + ((n25_coneSet M).card - if IsSquare M then 1 else 0) [ZMOD 4] := by
  have h1 := n25_b_cone_symm M (fun p ↦ (-1) ^ (p.1 / 5).natAbs) (fun _ _ ↦ rfl)
  have h2 := n25_b_cone_symm M (fun _ ↦ 1) (fun _ _ ↦ rfl)
  have h3 : (2 : ℤ) ∣ ∑ p ∈ n25_coneSet M with 0 < p.2, (1 : ℤ) -
      ∑ p ∈ n25_coneSet M with 0 < p.2, (-1) ^ (p.1 / 5).natAbs := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun p _ ↦ ?_
    rcases neg_one_pow_eq_or ℤ (p.1 / 5).natAbs with h | h <;> rw [h] <;> norm_num
  simp only [hM, and_true, sum_const, nsmul_eq_mul, mul_one] at h1 h2 h3
  obtain ⟨t, ht⟩ := h3
  have e : (2 * (M.sqrt : ℤ) / 5).natAbs = 2 * M.sqrt / 5 := by omega
  rw [e, ← n25_cone5, ← n25_sqTerm] at h1
  rw [Int.modEq_iff_dvd]
  exact ⟨t, by linarith⟩

/-- `Σ_{coneSet M} (−1)^{⌊x/5⌋} ≡ [M = □, M > 0] (mod 2)`. -/
lemma n25_b_cone5_mod2 (M : ℕ) :
    (2 : ℤ) ∣ n25_cone5 M - if IsSquare M ∧ 0 < M then 1 else 0 := by
  have h1 := n25_b_cone_symm M (fun p ↦ (-1) ^ (p.1 / 5).natAbs) (fun _ _ ↦ rfl)
  rw [← n25_cone5] at h1
  rw [h1]
  split_ifs
  · rcases neg_one_pow_eq_or ℤ (2 * (M.sqrt : ℤ) / 5).natAbs with h | h <;> rw [h] <;> omega
  · omega

/-! ## The cone and the ideals of `ℤ[φ]` -/

/-- The number of points of norm `M` in the domain of Lemma P236 (ii) is the number of ideals
of norm `M`. -/
lemma n25_b_ncard_domII (M : ℕ) (hM : 0 < M) :
    {p : ℤ × ℤ | domII p ∧ nrmK p = M}.ncard = rI M := by
  rw [← Nat.card_coe_set_eq]
  have h1 : Nat.card {q : {p : ℤ × ℤ // domII p} // nrmK q.1 = M} =
      Nat.card {J : {I : Ideal ZPhi // I ≠ ⊥} // Ideal.absNorm J.1 = M} :=
    Nat.card_congr ((eqvD domII lemmaP236_ii (fun _ ↦ nrmK_ne_zero_of_domII)).subtypeEquiv
      fun q ↦ by
        rw [absNorm_eqvD]
        have := q.2.1
        omega)
  have h2 := card_norm_eq (fun I : Ideal ZPhi ↦ I ≠ ⊥) (fun I ↦ Ideal.absNorm I.1) M M
    (fun _ ↦ Iff.rfl) (fun I h h' ↦ by rw [h', Ideal.absNorm_bot] at h; omega)
  rw [← h2, ← h1]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

/-- **`#coneSet M = Σ_{d∣M} χ₅(d)`** for `M ≡ ±1 (mod 5)`. -/
lemma n25_b_card_cone (M : ℕ) (hM : M % 5 = 1 ∨ M % 5 = 4) :
    ((n25_coneSet M).card : ℤ) = rD M := by
  have hM0 : 0 < M := by omega
  have hinj : Function.Injective fun p : ℤ × ℤ ↦ (2 * p.1 + p.2, p.2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have himg : (↑(n25_coneSet M) : Set (ℤ × ℤ)) =
      (fun p : ℤ × ℤ ↦ (2 * p.1 + p.2, p.2)) '' {p : ℤ × ℤ | domII p ∧ nrmK p = M} := by
    ext ⟨x, y⟩
    simp only [mem_coe, n25_b_mem_cone, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq,
      Prod.exists, domII, nrmK]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_lt] at h2
      have hev : Even (x - y) := by
        have h : Even (x ^ 2 - 5 * y ^ 2) := ⟨2 * M, by linarith⟩
        rw [Int.even_sub, Int.even_mul, Int.even_pow' two_ne_zero,
          Int.even_pow' two_ne_zero] at h
        rw [Int.even_sub]
        have h5 : ¬ Even (5 : ℤ) := by decide
        tauto
      obtain ⟨m, hm⟩ := hev
      have hx : x = 2 * m + y := by omega
      subst hx
      have hN : m ^ 2 + m * y - y ^ 2 = M := by linarith
      exact ⟨m, y, ⟨⟨by omega, by omega, by omega, by omega⟩, hN⟩, rfl, rfl⟩
    · rintro ⟨m, a, ⟨⟨-, h1, h2, h3⟩, hN⟩, rfl, rfl⟩
      refine ⟨by linear_combination 4 * hN, ?_⟩
      rw [abs_lt]
      refine ⟨?_, h3⟩
      rcases h2.lt_or_eq with h | h
      · exact h
      · exfalso
        have hm : m = -3 * a := by omega
        subst hm
        have : (M : ℤ) = 5 * a ^ 2 := by rw [← hN]; ring
        omega
  rw [← rI_eq_rD hM0.ne', ← n25_b_ncard_domII M hM0, ← Set.ncard_image_of_injective _ hinj,
    ← himg, Set.ncard_coe_finset]

/-! ## The representations by `s² + 5k²` -/

lemma n25_b_mem_rep {M : ℕ} {p : ℤ × ℤ} :
    p ∈ n25_repNeg5 M ↔ p.1 ^ 2 + 5 * p.2 ^ 2 = (M : ℤ) := by
  rw [n25_repNeg5, mem_filter, mem_product, mem_Icc, mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h1 := Int.le_self_sq p.1
  have h2 : -p.1 ≤ p.1 ^ 2 := by simpa using Int.le_self_sq (-p.1)
  have h3 := Int.le_self_sq p.2
  have h4 : -p.2 ≤ p.2 ^ 2 := by simpa using Int.le_self_sq (-p.2)
  have h5 := sq_nonneg p.1
  have h6 := sq_nonneg p.2
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The squares `i = k² ≥ 1` with `M − 5k²` a positive square: `#n25_b_Nm M = N₋(M)`, the number
of `(s, k)` with `s, k > 0`, `s² + 5k² = M`. -/
def n25_b_Nm (M : ℕ) : Finset ℕ :=
  (range M).filter fun i ↦ i ≠ 0 ∧ IsSquare i ∧ IsSquare (M - 5 * i) ∧ 5 * i < M

lemma n25_b_natAbs_sq (k : ℤ) : ((k.natAbs * k.natAbs : ℕ) : ℤ) = k * k := by
  rw [Nat.cast_mul]
  exact Int.natAbs_mul_self' k

/-- `#{(s, k) ∈ ℤ² : s² + 5k² = M} = 2·[M = □] + 4N₋(M)` for `5 ∤ M`. -/
lemma n25_b_card_rep (M : ℕ) (hM : M % 5 ≠ 0) :
    ((n25_repNeg5 M).card : ℤ) =
      2 * (if IsSquare M then 1 else 0) + 4 * ((n25_b_Nm M).card : ℤ) := by
  have a1 := n25_b_symm (n25_repNeg5 M) (fun p ↦ (-p.1, p.2)) (fun p ↦ p.1) (fun _ ↦ 1)
    (fun p hp ↦ by rw [n25_b_mem_rep] at hp ⊢; simpa using hp) (fun p _ ↦ by simp)
    (fun p _ ↦ rfl) (fun p _ ↦ rfl)
  have z1 : (n25_repNeg5 M).filter (fun p ↦ p.1 = 0) = ∅ := by
    refine filter_eq_empty_iff.2 fun p hp h0 ↦ ?_
    rw [n25_b_mem_rep, h0] at hp
    omega
  set T := (n25_repNeg5 M).filter (fun p ↦ 0 < p.1) with hT
  have a2 := n25_b_symm T (fun p ↦ (p.1, -p.2)) (fun p ↦ p.2) (fun _ ↦ 1)
    (fun p hp ↦ by
      rw [hT, mem_filter, n25_b_mem_rep] at hp ⊢; simpa using hp) (fun p _ ↦ by simp)
    (fun p _ ↦ rfl) (fun p _ ↦ rfl)
  have z2 : (T.filter (fun p ↦ p.2 = 0)).card = if IsSquare M then 1 else 0 := by
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      rw [card_eq_one]
      refine ⟨((t : ℤ), 0), ?_⟩
      ext ⟨s, k⟩
      simp only [hT, mem_filter, n25_b_mem_rep, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        refine ⟨?_, rfl⟩
        push_cast at h1
        have h3 : (s - t) * (s + t) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 h3 with h | h <;> omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨by push_cast; ring, ?_⟩, rfl⟩
        have : t ≠ 0 := by rintro rfl; simp at hM
        simp only [Nat.cast_pos]
        omega
    · rw [card_eq_zero]
      refine filter_eq_empty_iff.2 fun p hp h0 ↦ h ⟨p.1.natAbs, ?_⟩
      rw [hT, mem_filter, n25_b_mem_rep, h0] at hp
      have := n25_b_natAbs_sq p.1
      have h1 : p.1 * p.1 = M := by rw [← hp.1]; ring
      omega
  have z3 : (T.filter (fun p ↦ 0 < p.2)).card = (n25_b_Nm M).card := by
    refine card_bij (fun p _ ↦ p.2.natAbs * p.2.natAbs) ?_ ?_ ?_
    · intro p hp
      rw [hT, mem_filter, mem_filter, n25_b_mem_rep] at hp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      have hk := n25_b_natAbs_sq p.2
      have hs := n25_b_natAbs_sq p.1
      have h1' : p.1 * p.1 + 5 * (p.2 * p.2) = M := by rw [← h1]; ring
      have hs2 := mul_pos h2 h2
      have hk2 := mul_pos h3 h3
      rw [n25_b_Nm, mem_filter, mem_range]
      refine ⟨by omega, by omega, ⟨p.2.natAbs, rfl⟩, ⟨p.1.natAbs, by omega⟩, by omega⟩
    · intro p hp q hq h
      rw [hT, mem_filter, mem_filter, n25_b_mem_rep] at hp hq
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      obtain ⟨⟨h1', h2'⟩, h3'⟩ := hq
      have hk : p.2 = q.2 := by
        have := Nat.mul_self_inj.1 h
        omega
      have hs : p.1 * p.1 = q.1 * q.1 := by
        rw [hk] at h1; linear_combination h1 - h1'
      rcases mul_self_eq_mul_self_iff.1 hs with h | h
      · exact Prod.ext h hk
      · omega
    · intro i hi
      rw [n25_b_Nm, mem_filter, mem_range] at hi
      obtain ⟨-, hi0, ⟨t, ht⟩, ⟨u, hu⟩, hlt⟩ := hi
      have hu0 : u ≠ 0 := by rintro rfl; omega
      have ht0 : t ≠ 0 := by rintro rfl; omega
      have hnat : u * u + 5 * (t * t) = M := by omega
      refine ⟨((u : ℤ), (t : ℤ)), ?_, ?_⟩
      · rw [hT, mem_filter, mem_filter, n25_b_mem_rep]
        refine ⟨⟨by rw [← hnat]; push_cast; ring, ?_⟩, ?_⟩
        · simp only [Nat.cast_pos]; omega
        · simp only [Nat.cast_pos]; omega
      · simp only [Int.natAbs_natCast]
        exact ht.symm
  simp only [sum_const, nsmul_eq_mul, mul_one] at a1 a2
  rw [z1, Finset.card_empty] at a1
  rw [z2, z3] at a2
  rw [a1, a2]
  push_cast
  ring

end MockTheta.N25
