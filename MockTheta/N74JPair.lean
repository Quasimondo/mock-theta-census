module

public import MockTheta.N74JFin
import Mathlib.Tactic

/-!
# Two cubic Bailey pairs: `β_n = qⁿ/(q; q)_{2n}` and `β_n = qⁿ/(q; q)_{2n+1}`

Over a field `F`, `q ≠ 0`. Let

  `c(3m) = q^{6m²+4m}`, `c(3m+1) = −q^{6m²+4m}`, `c(3m+2) = 0`   (`n74_j_c`),
  `d(3m) = q^{6m²+2m}`, `d(3m+1) = −q^{6m²+2m}`, `d(3m+2) = 0`   (`n74_j_d`),

`m ∈ ℤ`. Then (`n74_j_pair_q`, `n74_j_pair_one`)

  `Σ_{r≤n} (c(r) + c(−1−r)) [2n+1; n−r] = qⁿ`,
  `Σ_{r≤n} α_r [2n; n−r] = qⁿ`,   `α₀ = 1`, `α_r = d(r) + d(−r)` (`r ≥ 1`, `n74_j_al`).

Divided by `(q; q)_{2n+1}`, resp. `(q; q)_{2n}`, these say that `((c(r) + c(−1−r))/(1 − q),
qⁿ/(q; q)_{2n+1})` is a Bailey pair relative to `a = q` and `(α_r, qⁿ/(q; q)_{2n})` one relative
to `a = 1` (`n74_j_bailey_q`, `n74_j_bailey_one`). Proof: both sums are `D(2n+1, n)` and
`D(2n, n)` of `MockTheta/N74JFin.lean`, after splitting the sum over `m ∈ ℤ` into residue classes
(`n74_j_finsum_mod3`) and folding the sum over `ℤ` at `n`.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta.N74

open MockTheta.N25

variable {F : Type*} [Field F]

/-- `c(3m) = q^{6m²+4m}`, `c(3m+1) = −q^{6m²+4m}`, `c(3m+2) = 0`. -/
def n74_j_c (q : F) (s : ℤ) : F :=
  if s % 3 = 0 then q ^ (6 * (s / 3) ^ 2 + 4 * (s / 3))
  else if s % 3 = 1 then -q ^ (6 * (s / 3) ^ 2 + 4 * (s / 3)) else 0

/-- `d(3m) = q^{6m²+2m}`, `d(3m+1) = −q^{6m²+2m}`, `d(3m+2) = 0`. -/
def n74_j_d (q : F) (s : ℤ) : F :=
  if s % 3 = 0 then q ^ (6 * (s / 3) ^ 2 + 2 * (s / 3))
  else if s % 3 = 1 then -q ^ (6 * (s / 3) ^ 2 + 2 * (s / 3)) else 0

lemma n74_j_c0 (q : F) (m : ℤ) : n74_j_c q (3 * m) = q ^ (6 * m ^ 2 + 4 * m) := by
  rw [n74_j_c, if_pos (by omega), show 3 * m / 3 = m by omega]

lemma n74_j_c1 (q : F) (m : ℤ) : n74_j_c q (3 * m + 1) = -q ^ (6 * m ^ 2 + 4 * m) := by
  rw [n74_j_c, if_neg (by omega), if_pos (by omega), show (3 * m + 1) / 3 = m by omega]

lemma n74_j_c2 (q : F) (m : ℤ) : n74_j_c q (3 * m + 2) = 0 := by
  rw [n74_j_c, if_neg (by omega), if_neg (by omega)]

lemma n74_j_d0 (q : F) (m : ℤ) : n74_j_d q (3 * m) = q ^ (6 * m ^ 2 + 2 * m) := by
  rw [n74_j_d, if_pos (by omega), show 3 * m / 3 = m by omega]

lemma n74_j_d1 (q : F) (m : ℤ) : n74_j_d q (3 * m + 1) = -q ^ (6 * m ^ 2 + 2 * m) := by
  rw [n74_j_d, if_neg (by omega), if_pos (by omega), show (3 * m + 1) / 3 = m by omega]

lemma n74_j_d2 (q : F) (m : ℤ) : n74_j_d q (3 * m + 2) = 0 := by
  rw [n74_j_d, if_neg (by omega), if_neg (by omega)]

/-- Splitting a finite sum over `ℤ` into the residue classes mod `3`. -/
lemma n74_j_finsum_mod3 (f : ℤ → F) (hf : (Function.support f).Finite) :
    ∑ᶠ s, f s = ∑ᶠ m, (f (3 * m) + f (3 * m + 1) + f (3 * m + 2)) := by
  set e := (Int.divModEquiv 3).symm with he
  have he' : ∀ p : ℤ × Fin 3, e p = p.1 * 3 + (p.2 : ℤ) := fun p ↦ rfl
  rw [← finsum_comp_equiv e, finsum_curry]
  · refine finsum_congr fun m ↦ ?_
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
    have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
    have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
    have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    simp only [he', h0, h1, h2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
    rw [mul_comm m 3]
  · exact hf.preimage e.injective.injOn

/-- Folding a finite sum over `ℤ` at `0`. -/
lemma n74_j_fold0 (f : ℤ → F) (M : ℕ) (h : ∀ s, f s ≠ 0 → -(M : ℤ) ≤ s ∧ s ≤ M) :
    ∑ᶠ s, f s = f 0 + ∑ r ∈ range M, (f ((r : ℤ) + 1) + f (-((r : ℤ) + 1))) := by
  classical
  set A := (range M).map ⟨fun r : ℕ ↦ (r : ℤ) + 1, fun a b hab ↦ by simpa using hab⟩ with hA
  set B := (range M).map ⟨fun r : ℕ ↦ -((r : ℤ) + 1), fun a b hab ↦ by simpa using hab⟩ with hB
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro s h1 h2
    rw [hA, mem_map] at h1
    rw [hB, mem_map] at h2
    obtain ⟨a, -, ha⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    have ha' : (a : ℤ) + 1 = s := ha
    have hb' : -((b : ℤ) + 1) = s := hb
    omega
  have h0 : (0 : ℤ) ∉ A ∪ B := by
    intro h
    rw [mem_union, hA, hB, mem_map, mem_map] at h
    rcases h with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
    · have ha' : (a : ℤ) + 1 = 0 := ha
      omega
    · have hb' : -((b : ℤ) + 1) = 0 := hb
      omega
  have hsub : Function.support f ⊆ ↑(insert 0 (A ∪ B)) := by
    intro s hs
    obtain ⟨h1, h2⟩ := h s hs
    rw [coe_insert, Set.mem_insert_iff, coe_union, Set.mem_union, mem_coe, mem_coe, hA, hB,
      mem_map, mem_map]
    rcases lt_trichotomy s 0 with h0 | h0 | h0
    · refine Or.inr (Or.inr ⟨(-s - 1).toNat, mem_range.2 (by omega), ?_⟩)
      change -((((-s - 1).toNat : ℕ) : ℤ) + 1) = s
      omega
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨(s - 1).toNat, mem_range.2 (by omega), ?_⟩)
      change (((s - 1).toNat : ℕ) : ℤ) + 1 = s
      omega
  rw [finsum_eq_sum_of_support_subset f hsub, sum_insert h0, sum_union hd, sum_map, sum_map,
    sum_add_distrib]
  rfl

/-- `D(2n+1, n) = Σ_{s∈ℤ} c(s)[2n+1; n−s]`. -/
lemma n74_j_D_odd_eq (q : F) (n : ℕ) :
    n74_j_D q (2 * n + 1) n = ∑ᶠ s, n74_j_c q s * n25_aG q (2 * n + 1) ((n : ℤ) - s) := by
  rw [n74_j_finsum_mod3 _ ?_, n74_j_D]
  · refine finsum_congr fun m ↦ ?_
    rw [n74_j_t, n74_j_c0, n74_j_c1, n74_j_c2,
      show ((2 * n + 1 : ℕ) : ℤ) - 2 * n + 1 = 2 by push_cast; ring,
      show (n : ℤ) - 3 * m - 1 = n - (3 * m + 1) by ring]
    ring_nf
  · refine (Set.finite_Icc (-(n : ℤ) - 1) n).subset fun s hs ↦ ?_
    have := n25_aG_supp (right_ne_zero_of_mul hs)
    push_cast at this
    exact ⟨by omega, by omega⟩

/-- `D(2n, n) = Σ_{s∈ℤ} d(s)[2n; n−s]`. -/
lemma n74_j_D_even_eq (q : F) (n : ℕ) :
    n74_j_D q (2 * n) n = ∑ᶠ s, n74_j_d q s * n25_aG q (2 * n) ((n : ℤ) - s) := by
  rw [n74_j_finsum_mod3 _ ?_, n74_j_D]
  · refine finsum_congr fun m ↦ ?_
    rw [n74_j_t, n74_j_d0, n74_j_d1, n74_j_d2,
      show ((2 * n : ℕ) : ℤ) - 2 * n + 1 = 1 by push_cast; ring,
      show (n : ℤ) - 3 * m - 1 = n - (3 * m + 1) by ring]
    ring_nf
  · refine (Set.finite_Icc (-(n : ℤ)) n).subset fun s hs ↦ ?_
    have := n25_aG_supp (right_ne_zero_of_mul hs)
    push_cast at this
    exact ⟨by omega, by omega⟩

/-- The pair relative to `a = q`: `Σ_{r≤n} (c(r) + c(−1−r))[2n+1; n−r] = qⁿ`. -/
theorem n74_j_pair_q {q : F} (hq : q ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), (n74_j_c q r + n74_j_c q (-1 - r)) * qChoose q (2 * n + 1) (n - r) =
      q ^ n := by
  rw [← (n74_j_D_main hq n).2, n74_j_D_odd_eq, n25_a_fold _ (n + 1) fun s hs ↦ ?_]
  · refine sum_congr rfl fun r hr ↦ ?_
    have hr' : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    rw [show (n : ℤ) - r = ((n - r : ℕ) : ℤ) by push_cast [hr']; ring, n25_aG_nat,
      show (n : ℤ) - (-1 - r) = (n : ℤ) + 1 + r by ring, n25_aG_fold q hr']
    ring
  · have := n25_aG_supp (right_ne_zero_of_mul hs)
    push_cast at this ⊢
    omega

/-- `α₀ = 1`, `α_r = d(r) + d(−r)` for `r ≥ 1`. -/
def n74_j_al (q : F) (r : ℕ) : F := if r = 0 then 1 else n74_j_d q r + n74_j_d q (-(r : ℤ))

/-- The pair relative to `a = 1`: `Σ_{r≤n} α_r [2n; n−r] = qⁿ`. -/
theorem n74_j_pair_one {q : F} (hq : q ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), n74_j_al q r * qChoose q (2 * n) (n - r) = q ^ n := by
  rw [← (n74_j_D_main hq n).1, n74_j_D_even_eq, n74_j_fold0 _ n fun s hs ↦ ?_, sum_range_succ',
    add_comm]
  · congr 1
    · rw [n74_j_al, if_pos rfl, show (0 : ℤ) = 3 * 0 by norm_num, n74_j_d0,
        show (n : ℤ) - 3 * 0 = ((n - 0 : ℕ) : ℤ) by simp, n25_aG_nat]
      simp
    · refine sum_congr rfl fun r hr ↦ ?_
      have hr' : r + 1 ≤ n := mem_range.1 hr
      rw [n74_j_al, if_neg (by omega),
        show (n : ℤ) - (r + 1) = ((n - (r + 1) : ℕ) : ℤ) by push_cast [hr']; ring, n25_aG_nat,
        show (n : ℤ) - -((r : ℤ) + 1) = ((2 * n : ℕ) : ℤ) - ((n - (r + 1) : ℕ) : ℤ) by
          push_cast [hr']; ring, n25_aG_symm, n25_aG_nat]
      push_cast
      ring
  · have := n25_aG_supp (right_ne_zero_of_mul hs)
    push_cast at this ⊢
    omega

/-- `A·1/(q; q)_{n−r}·1/(q; q)_{n+r} = A[2n; n−r]/(q; q)_{2n}`. -/
lemma n74_j_term_one {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (A : F) {n r : ℕ} (hr : r ≤ n) :
    A * (1 / (q; q)_(n - r)) * (1 / (q; q)_(n + r)) =
      A * qChoose q (2 * n) (n - r) / (q; q)_(2 * n) := by
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (n := 2 * n) (k := n - r)
    (by omega)
  rw [show 2 * n - (n - r) = n + r by omega] at h
  have := hq (n - r)
  have := hq (n + r)
  have h2 := hq (2 * n)
  have hc : qChoose q (2 * n) (n - r) ≠ 0 := fun h0 ↦ h2 (by rw [← h, h0]; ring)
  rw [← h]
  field_simp

/-- The Bailey relation relative to `a = q`:
`Σ_{r≤n} α_r/((q; q)_{n−r}(q²; q)_{n+r}) = qⁿ/(q; q)_{2n+1}`, `(1 − q)α_r = c(r) + c(−1−r)`. -/
theorem n74_j_bailey_q {q : F} (hq0 : q ≠ 0) (hq : ∀ k, (q; q)_k ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), (n74_j_c q r + n74_j_c q (-1 - r)) / (1 - q) *
      (1 / (q; q)_(n - r)) * ((1 - q) / (q; q)_(n + r + 1)) = q ^ n / (q; q)_(2 * n + 1) := by
  rw [sum_congr rfl fun r hr ↦ n25_a_pair_term hq _ (Nat.lt_succ_iff.1 (mem_range.1 hr)),
    ← sum_div, n74_j_pair_q hq0]

/-- The Bailey relation relative to `a = 1`:
`Σ_{r≤n} α_r/((q; q)_{n−r}(q; q)_{n+r}) = qⁿ/(q; q)_{2n}`. -/
theorem n74_j_bailey_one {q : F} (hq0 : q ≠ 0) (hq : ∀ k, (q; q)_k ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), n74_j_al q r * (1 / (q; q)_(n - r)) * (1 / (q; q)_(n + r)) =
      q ^ n / (q; q)_(2 * n) := by
  rw [sum_congr rfl fun r hr ↦ n74_j_term_one hq _ (Nat.lt_succ_iff.1 (mem_range.1 hr)),
    ← sum_div, n74_j_pair_one hq0]

end MockTheta.N74
