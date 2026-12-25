module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import QSeries.LinearAlgebra.PowerSeriesBits
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Linear independence by elimination modulo a prime, and polynomial relations of series

A kernel-checkable criterion for the linear independence of integer column vectors, and its use
for the non-existence of polynomial relations of bounded degree between Laurent series with
integer coefficients.

* `indepCols cs`: fraction-free elimination on a list of columns over a domain with decidable
  equality: take the first non-zero entry `r` of the first column `c` and replace every other
  column `d` by `c[r]·d − d[r]·c`. If it succeeds (`= true`), the columns are linearly independent
  (`indepCols_spec`).
* `IndepMod p cs`: the reductions modulo `p` of integer columns are independent;
  `int_indep_of_zmod`: then the columns are independent over `ℚ` (clearing denominators, descent).
* `indep2 bs`: elimination over `𝔽₂` on columns packed into natural numbers (bit `k` = entry `k`),
  cheap in the kernel; `indepMod_two` turns it into `IndepMod 2`.
* `no_poly_relation`: if the coefficients of `F₀, …, F_{n−1} ∈ ℚ⸨X⸩` below `X^K` are given by
  integer lists `fs`, and the shifted columns `X^i·F_s` (`i ≤ D`, `relCols`) are independent
  modulo `p`, then `Σ_s P_s(X)·F_s = 0` with polynomials `P_s ∈ ℚ[X]` of degree `≤ D` forces all
  `P_s = 0`; `no_poly_relation_two` with the check by `indep2` on bit-packed columns (`relBits`).
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Finset

/-! ### Elimination over a domain -/

section Domain

variable {R : Type*} [CommRing R]

/-- One elimination step: `c[r]·d − d[r]·c`, entrywise. -/
def elimCol (r : ℕ) (c d : List R) : List R :=
  List.zipWith (fun x y ↦ c.getD r 0 * x - d.getD r 0 * y) d c

/-- Fraction-free elimination with fuel. -/
def indepColsAux [DecidableEq R] : ℕ → List (List R) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, c :: cs =>
    if c.findIdx (fun x ↦ x != 0) < c.length then
      indepColsAux n (cs.map (elimCol (c.findIdx (fun x ↦ x != 0)) c))
    else false

/-- Fraction-free elimination on a list of columns. -/
def indepCols [DecidableEq R] (cs : List (List R)) : Bool := indepColsAux cs.length cs

lemma getD_zipWith_of_length {f : R → R → R} (hf : f 0 0 = 0) {a b : List R}
    (h : a.length = b.length) (k : ℕ) :
    (List.zipWith f a b).getD k 0 = f (a.getD k 0) (b.getD k 0) := by
  rcases lt_or_ge k a.length with hk | hk
  · rw [List.getD_eq_getElem _ _ (by simp only [List.length_zipWith]; omega), List.getElem_zipWith,
      List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (h ▸ hk)]
  · rw [List.getD_eq_default _ _ (by simp [h] at hk ⊢; omega), List.getD_eq_default _ _ hk,
      List.getD_eq_default _ _ (h ▸ hk), hf]

lemma elimCol_getD {r : ℕ} {c d : List R} (h : d.length = c.length) (k : ℕ) :
    (elimCol r c d).getD k 0 = c.getD r 0 * d.getD k 0 - d.getD r 0 * c.getD k 0 :=
  getD_zipWith_of_length (by simp) h k

lemma elimCol_length {r : ℕ} {c d : List R} (h : d.length = c.length) :
    (elimCol r c d).length = c.length := by
  simp [elimCol, h]

variable [DecidableEq R] [IsDomain R]

/-- Correctness of the elimination: if `indepColsAux n cs = true` and all columns have the same
length, then `Σ_j a_j·cs_j = 0` (entrywise) forces `a_j = 0` for `j < |cs|`. -/
theorem indepColsAux_spec (n : ℕ) : ∀ (cs : List (List R)) (L : ℕ),
    (∀ d ∈ cs, d.length = L) → indepColsAux n cs = true → ∀ a : ℕ → R,
    (∀ k, ∑ j ∈ range cs.length, a j * (cs.getD j []).getD k 0 = 0) →
    ∀ j < cs.length, a j = 0 := by
  induction n with
  | zero =>
    intro cs L _ h
    cases cs with
    | nil => intro a _ j hj; simp at hj
    | cons c cs => simp [indepColsAux] at h
  | succ n ih =>
    intro cs L hL h a ha
    cases cs with
    | nil => intro j hj; simp at hj
    | cons c cs =>
      simp only [indepColsAux] at h
      split_ifs at h with hr
      set r := c.findIdx (fun x ↦ x != 0)
      have hcr : c.getD r 0 ≠ 0 := by
        have := List.findIdx_getElem (w := hr)
        rw [List.getD_eq_getElem _ _ hr]
        simpa using this
      have hcL : c.length = L := hL c (by simp)
      have hdL : ∀ d ∈ cs, d.length = c.length := fun d hd ↦ by
        rw [hL d (by simp [hd]), hcL]
      set cs' := cs.map (elimCol r c)
      have hcs' : ∀ j, cs'.getD j [] = elimCol r c (cs.getD j []) := by
        intro j
        simp only [cs', List.getD_eq_getElem?_getD, List.getElem?_map]
        cases h : cs[j]? <;> simp [elimCol]
      have hlen' : cs'.length = cs.length := by simp [cs']
      have hL' : ∀ d ∈ cs', d.length = L := by
        intro d hd
        obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
        rw [elimCol_length (hdL d0 hd0), hcL]
      have hj : ∀ j, (cs.getD j []).length = c.length ∨ cs.getD j [] = [] := by
        intro j
        rcases lt_or_ge j cs.length with hj | hj
        · left; rw [List.getD_eq_getElem _ _ hj]; exact hdL _ (List.getElem_mem hj)
        · right; exact List.getD_eq_default _ _ hj
      have hel : ∀ j k, (cs'.getD j []).getD k 0 =
          c.getD r 0 * (cs.getD j []).getD k 0 - (cs.getD j []).getD r 0 * c.getD k 0 := by
        intro j k
        rw [hcs']
        rcases hj j with h1 | h1
        · exact elimCol_getD h1 k
        · rw [h1]; simp [elimCol]
      have ha' : ∀ k, ∑ j ∈ range cs.length, a (j + 1) * (cs.getD j []).getD k 0 =
          -(a 0 * c.getD k 0) := by
        intro k
        have := ha k
        rw [List.length_cons, sum_range_succ'] at this
        simp only [List.getD_cons_succ, List.getD_cons_zero] at this
        linear_combination this
      have hrel : ∀ k, ∑ j ∈ range cs'.length, a (j + 1) * (cs'.getD j []).getD k 0 = 0 := by
        intro k
        simp only [hlen', hel, mul_sub, sum_sub_distrib]
        have e1 : ∑ j ∈ range cs.length, a (j + 1) * (c.getD r 0 * (cs.getD j []).getD k 0) =
            c.getD r 0 * ∑ j ∈ range cs.length, a (j + 1) * (cs.getD j []).getD k 0 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        have e2 : ∑ j ∈ range cs.length, a (j + 1) * ((cs.getD j []).getD r 0 * c.getD k 0) =
            c.getD k 0 * ∑ j ∈ range cs.length, a (j + 1) * (cs.getD j []).getD r 0 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        rw [e1, e2, ha' k, ha' r]
        ring
      have hih := ih cs' L hL' h (fun j ↦ a (j + 1)) hrel
      rw [hlen'] at hih
      have ha0 : a 0 = 0 := by
        have h0 := ha' r
        rw [sum_eq_zero fun j hj ↦ by rw [hih j (mem_range.1 hj), zero_mul]] at h0
        have : a 0 * c.getD r 0 = 0 := by linear_combination h0
        exact (mul_eq_zero.1 this).resolve_right hcr
      intro j hj
      rcases j with _ | j
      · exact ha0
      · exact hih j (by simpa using hj)

theorem indepCols_spec {cs : List (List R)} {L : ℕ} (hL : ∀ d ∈ cs, d.length = L)
    (h : indepCols cs = true) (a : ℕ → R)
    (ha : ∀ k, ∑ j ∈ range cs.length, a j * (cs.getD j []).getD k 0 = 0) :
    ∀ j < cs.length, a j = 0 :=
  indepColsAux_spec _ cs L hL h a ha

end Domain

/-! ### From `ZMod p` to `ℚ` -/

lemma getD_map_cast {p : ℕ} (cs : List (List ℤ)) (j k : ℕ) :
    ((cs.map (List.map (Int.cast : ℤ → ZMod p))).getD j []).getD k 0 =
      (((cs.getD j []).getD k 0 : ℤ) : ZMod p) := by
  rw [show ([] : List (ZMod p)) = List.map (Int.cast : ℤ → ZMod p) [] from rfl, List.getD_map,
    show (0 : ZMod p) = ((0 : ℤ) : ZMod p) by simp, List.getD_map]

/-- Columns `cs` whose reductions modulo `p` are linearly independent over `ZMod p`. -/
def IndepMod (p : ℕ) (cs : List (List ℤ)) : Prop :=
  ∀ a : ℕ → ZMod p, (∀ k, ∑ j ∈ range cs.length, a j * (((cs.getD j []).getD k 0 : ℤ) : ZMod p) = 0)
    → ∀ j < cs.length, a j = 0

lemma indepMod_of_indepCols {p : ℕ} [Fact p.Prime] {cs : List (List ℤ)} {L : ℕ}
    (hL : ∀ d ∈ cs, d.length = L) (h : indepCols (cs.map (List.map (Int.cast : ℤ → ZMod p))) =
      true) : IndepMod p cs := by
  have hL' : ∀ d ∈ cs.map (List.map (Int.cast : ℤ → ZMod p)), d.length = L := by
    intro d hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    simp [hL d0 hd0]
  intro a ha
  have := indepCols_spec hL' h a (fun k ↦ by simpa only [List.length_map, getD_map_cast] using ha k)
  simpa using this

/-- Integer columns independent modulo `p`: integer relations are trivial (descent). -/
theorem int_rel_zero {p : ℕ} [hp : Fact p.Prime] {cs : List (List ℤ)} (h : IndepMod p cs) :
    ∀ (S : ℕ) (w : ℕ → ℤ), ∑ j ∈ range cs.length, (w j).natAbs ≤ S →
    (∀ k, ∑ j ∈ range cs.length, w j * (cs.getD j []).getD k 0 = 0) →
    ∀ j < cs.length, w j = 0 := by
  have hp1 : 1 < p := hp.out.one_lt
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro w hS hw
    have hmod : ∀ j < cs.length, (p : ℤ) ∣ w j := by
      have := h (fun j ↦ (w j : ZMod p)) (fun k ↦ by
        have := congrArg (Int.cast : ℤ → ZMod p) (hw k)
        push_cast at this
        exact this)
      exact fun j hj ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this j hj)
    by_cases h0 : ∑ j ∈ range cs.length, (w j).natAbs = 0
    · intro j hj
      have := (sum_eq_zero_iff.1 h0) j (mem_range.2 hj)
      exact Int.natAbs_eq_zero.1 this
    · set w' : ℕ → ℤ := fun j ↦ w j / p
      have hw' : ∀ j < cs.length, w j = p * w' j := fun j hj ↦
        (Int.mul_ediv_cancel' (hmod j hj)).symm
      have hS' : ∑ j ∈ range cs.length, (w' j).natAbs * p =
          ∑ j ∈ range cs.length, (w j).natAbs := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [hw' j (mem_range.1 hj), Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      have hlt : ∑ j ∈ range cs.length, (w' j).natAbs < S := by
        rw [← sum_mul] at hS'
        have hpos : 0 < ∑ j ∈ range cs.length, (w j).natAbs := Nat.pos_of_ne_zero h0
        have : ∑ j ∈ range cs.length, (w' j).natAbs < ∑ j ∈ range cs.length, (w j).natAbs := by
          rw [← hS']
          have hw0 : 0 < ∑ j ∈ range cs.length, (w' j).natAbs := by
            rcases Nat.eq_zero_or_pos (∑ j ∈ range cs.length, (w' j).natAbs) with h1 | h1
            · rw [h1, zero_mul] at hS'; omega
            · exact h1
          nlinarith
        omega
      have hrel' : ∀ k, ∑ j ∈ range cs.length, w' j * (cs.getD j []).getD k 0 = 0 := by
        intro k
        have := hw k
        rw [sum_congr rfl fun j hj ↦ by rw [hw' j (mem_range.1 hj)]] at this
        have e : ∑ j ∈ range cs.length, (p : ℤ) * w' j * (cs.getD j []).getD k 0 =
            p * ∑ j ∈ range cs.length, w' j * (cs.getD j []).getD k 0 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        rw [e] at this
        exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hp.out.ne_zero)
      have := ih _ hlt w' le_rfl hrel'
      intro j hj
      rw [hw' j hj, this j hj, mul_zero]

/-- Integer columns independent modulo `p` are independent over `ℚ`. -/
theorem int_indep_of_zmod {p : ℕ} [Fact p.Prime] {cs : List (List ℤ)} (h : IndepMod p cs)
    (v : ℕ → ℚ)
    (hv : ∀ k, ∑ j ∈ range cs.length, v j * ((cs.getD j []).getD k 0 : ℚ) = 0) :
    ∀ j < cs.length, v j = 0 := by
  set m := cs.length
  set d : ℕ := ∏ j ∈ range m, (v j).den
  have hd : (d : ℚ) ≠ 0 := by
    simp only [d]; push_cast
    exact prod_ne_zero_iff.2 fun j _ ↦ by exact_mod_cast (v j).den_nz
  set w : ℕ → ℤ := fun j ↦ (v j).num * (d / (v j).den : ℕ)
  have hw : ∀ j < m, (w j : ℚ) = v j * d := by
    intro j hj
    have hdvd : (v j).den ∣ d := dvd_prod_of_mem _ (mem_range.2 hj)
    simp only [w]
    have hden : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).den_nz
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden, ← Rat.mul_den_eq_num]
    field_simp
  have hrel : ∀ k, ∑ j ∈ range m, w j * (cs.getD j []).getD k 0 = 0 := by
    intro k
    have : ((∑ j ∈ range m, w j * (cs.getD j []).getD k 0 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [sum_congr rfl fun j hj ↦ by rw [hw j (mem_range.1 hj)]]
      have e : ∑ j ∈ range m, v j * (d : ℚ) * ((cs.getD j []).getD k 0 : ℚ) =
          d * ∑ j ∈ range m, v j * ((cs.getD j []).getD k 0 : ℚ) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [e, hv k, mul_zero]
    exact_mod_cast this
  have := int_rel_zero h _ w le_rfl hrel
  intro j hj
  have h1 := hw j hj
  rw [this j hj, Int.cast_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hd

/-! ### Elimination over `𝔽₂` on bit-packed columns -/

/-- Elimination over `𝔽₂` on columns packed into natural numbers, with fuel: the top bit `t` of
the first column `c` is cleared from every other column by adding `c`. -/
def indep2Aux : ℕ → List ℕ → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, c :: cs =>
    if c = 0 then false else indep2Aux n (cs.map fun d ↦ if d.testBit c.log2 then d ^^^ c else d)

/-- Elimination over `𝔽₂` on bit-packed columns. -/
def indep2 (cs : List ℕ) : Bool := indep2Aux cs.length cs

lemma bitV_step (c d t k : ℕ) : bitV (if d.testBit t then d ^^^ c else d) k =
    bitV d k + bitV d t * bitV c k := by
  by_cases h : d.testBit t
  · rw [ite_eq_left h, bitV_xor, show bitV d t = 1 by simp [bitV, h], one_mul]
  · rw [ite_eq_right h, show bitV d t = 0 by simp [bitV, h], zero_mul, add_zero]

theorem indep2Aux_spec (n : ℕ) : ∀ cs : List ℕ, indep2Aux n cs = true → ∀ a : ℕ → ZMod 2,
    (∀ k, ∑ j ∈ range cs.length, a j * bitV (cs.getD j 0) k = 0) →
    ∀ j < cs.length, a j = 0 := by
  induction n with
  | zero =>
    intro cs h
    cases cs with
    | nil => intro a _ j hj; simp at hj
    | cons c cs => simp [indep2Aux] at h
  | succ n ih =>
    intro cs h a ha
    cases cs with
    | nil => intro j hj; simp at hj
    | cons c cs =>
      simp only [indep2Aux] at h
      split_ifs at h with hc0
      set t := c.log2
      have hct : bitV c t = 1 := by simp [bitV, t, Nat.testBit_log2 hc0]
      set g : ℕ → ℕ := fun d ↦ if d.testBit t then d ^^^ c else d
      have hg0 : g 0 = 0 := by simp [g]
      have hcs' : ∀ j, (cs.map g).getD j 0 = g (cs.getD j 0) := by
        intro j
        rw [← hg0, List.getD_map, hg0]
      have ha' : ∀ k, ∑ j ∈ range cs.length, a (j + 1) * bitV (cs.getD j 0) k =
          -(a 0 * bitV c k) := by
        intro k
        have := ha k
        rw [List.length_cons, sum_range_succ'] at this
        simp only [List.getD_cons_succ, List.getD_cons_zero] at this
        linear_combination this
      have hrel : ∀ k, ∑ j ∈ range (cs.map g).length, a (j + 1) * bitV ((cs.map g).getD j 0) k
          = 0 := by
        intro k
        simp only [List.length_map, hcs', g, bitV_step, mul_add, sum_add_distrib]
        have e : ∑ j ∈ range cs.length, a (j + 1) * (bitV (cs.getD j 0) t * bitV c k) =
            bitV c k * ∑ j ∈ range cs.length, a (j + 1) * bitV (cs.getD j 0) t := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        rw [e, ha' k, ha' t, hct]
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination (-(a 0 * bitV c k)) * h2
      have hih := ih _ h (fun j ↦ a (j + 1)) hrel
      rw [List.length_map] at hih
      have ha0 : a 0 = 0 := by
        have h0 := ha' t
        rw [sum_eq_zero fun j hj ↦ by rw [hih j (mem_range.1 hj), zero_mul], hct] at h0
        linear_combination h0
      intro j hj
      rcases j with _ | j
      · exact ha0
      · exact hih j (by simpa using hj)

/-- Bit-packed columns that match integer columns modulo `2`. -/
theorem indepMod_two {cs : List (List ℤ)} {bs : List ℕ} (hlen : bs.length = cs.length)
    (hbit : ∀ j k, bitV (bs.getD j 0) k = (((cs.getD j []).getD k 0 : ℤ) : ZMod 2))
    (h : indep2 bs = true) : IndepMod 2 cs := by
  intro a ha
  rw [← hlen]
  refine indep2Aux_spec _ bs h a fun k ↦ ?_
  rw [hlen]
  simpa only [hbit] using ha k

/-! ### Polynomial relations of Laurent series -/

/-- The column of `X^i·F` on the first `K` coefficients, `F` given by its coefficient list. -/
def shiftCol (K i : ℕ) (f : List ℤ) : List ℤ := (List.replicate i 0 ++ f).take K

/-- The columns `X^i·F_s`, `s < n`, `i ≤ D`, as one list (index `s·(D+1) + i`). -/
def relCols (K D : ℕ) (fs : List (List ℤ)) : List (List ℤ) :=
  (List.range (fs.length * (D + 1))).map fun j ↦ shiftCol K (j % (D + 1)) (fs.getD (j / (D + 1)) [])

lemma shiftCol_getD {K i : ℕ} {f : List ℤ} {k : ℕ} (hk : k < K) :
    (shiftCol K i f).getD k 0 = if i ≤ k then f.getD (k - i) 0 else 0 := by
  rw [shiftCol, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hk,
    List.getElem?_append,
    List.length_replicate]
  by_cases h1 : k < i
  · simp only [h1, ↓reduceIte, List.getElem?_replicate, show ¬ i ≤ k by omega]; rfl
  · simp only [h1, ↓reduceIte, show i ≤ k by omega, ← List.getD_eq_getElem?_getD]

lemma shiftCol_length {K i : ℕ} {f : List ℤ} (hf : K ≤ f.length) :
    (shiftCol K i f).length = K := by
  simp [shiftCol]; omega

lemma sum_range_mul_div_mod {M : Type*} [AddCommMonoid M] (n D : ℕ) (g : ℕ → ℕ → M) :
    ∑ j ∈ range (n * (D + 1)), g (j / (D + 1)) (j % (D + 1)) =
      ∑ s ∈ range n, ∑ i ∈ range (D + 1), g s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * (D + 1) = n * (D + 1) + (D + 1) by ring, sum_range_add, ih,
      sum_range_succ (fun s ↦ ∑ i ∈ range (D + 1), g s i)]
    have e : ∑ i ∈ range (D + 1), g ((n * (D + 1) + i) / (D + 1)) ((n * (D + 1) + i) % (D + 1))
        = ∑ i ∈ range (D + 1), g n i := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi : i < D + 1 := mem_range.1 hi
      have h1 : (n * (D + 1) + i) / (D + 1) = n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
      have h2 : (n * (D + 1) + i) % (D + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [h1, h2]
    rw [e]

open scoped LaurentSeries

/-- The coefficient of `P(X)·F` for a polynomial of degree `≤ D`. -/
lemma coeff_aeval_mul (P : Polynomial ℚ) {D : ℕ} (hP : P.natDegree ≤ D) (F : ℚ⸨X⸩) (k : ℤ) :
    (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : ℚ)) P * F).coeff k =
      ∑ i ∈ range (D + 1), P.coeff i * F.coeff (k - i) := by
  rw [Polynomial.aeval_eq_sum_range' (n := D + 1) (by omega), sum_mul,
    HahnSeries.coeff_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [HahnSeries.single_pow, one_pow, Algebra.smul_def,
    show algebraMap ℚ ℚ⸨X⸩ = HahnSeries.C from RingHom.ext_rat _ _,
    HahnSeries.C_apply, HahnSeries.single_mul_single,
    zero_add, mul_one, HahnSeries.coeff_single_mul]
  simp

/-- **No polynomial relation.** If the coefficients of `F_s` (`s < n`) at `X^k`, `0 ≤ k < K`,
are `fs[s][k]` and vanish at `k < 0`, and the shifted columns are independent modulo `p`, then
`Σ_s P_s(X)·F_s = 0` with `deg P_s ≤ D` forces all `P_s = 0`. -/
theorem no_poly_relation {p : ℕ} [Fact p.Prime] {K D : ℕ} (F : List ℚ⸨X⸩) (fs : List (List ℤ))
    (hlen : F.length = fs.length) (hfs : ∀ f ∈ fs, K ≤ f.length)
    (hneg : ∀ s < F.length, ∀ k : ℤ, k < 0 → (F.getD s 0).coeff k = 0)
    (hco : ∀ s < F.length, ∀ k < K, (F.getD s 0).coeff (k : ℤ) = ((fs.getD s []).getD k 0 : ℚ))
    (h : IndepMod p (relCols K D fs))
    (P : ℕ → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ D)
    (hrel : ∑ s ∈ range F.length,
      Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : ℚ)) (P s) * F.getD s 0 = 0) :
    ∀ s < F.length, P s = 0 := by
  have hL : ∀ d ∈ relCols K D fs, d.length = K := by
    intro d hd
    simp only [relCols, List.mem_map, List.mem_range] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    refine shiftCol_length (hfs _ ?_)
    rw [List.getD_eq_getElem _ _ (by
      have : j / (D + 1) < fs.length := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj
      exact this)]
    exact List.getElem_mem _
  have hcl : (relCols K D fs).length = fs.length * (D + 1) := by simp [relCols]
  set v : ℕ → ℚ := fun j ↦ (P (j / (D + 1))).coeff (j % (D + 1))
  have hv : ∀ k, ∑ j ∈ range (relCols K D fs).length,
      v j * (((relCols K D fs).getD j []).getD k 0 : ℚ) = 0 := by
    intro k
    rw [hcl]
    have hget : ∀ j ∈ range (fs.length * (D + 1)), ((relCols K D fs).getD j []) =
        shiftCol K (j % (D + 1)) (fs.getD (j / (D + 1)) []) := by
      intro j hj
      rw [relCols, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getElem_range]
    rw [sum_congr rfl fun j hj ↦ by rw [hget j hj]]
    rw [sum_range_mul_div_mod (M := ℚ) fs.length D (fun s i ↦ (P s).coeff i *
      ((shiftCol K i (fs.getD s [])).getD k 0 : ℚ))]
    rcases lt_or_ge k K with hk | hk
    · have := congrArg (fun G : ℚ⸨X⸩ ↦ G.coeff (k : ℤ)) hrel
      simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at this
      rw [← this, ← hlen]
      refine sum_congr rfl fun s hs ↦ ?_
      rw [coeff_aeval_mul _ (hP s)]
      refine sum_congr rfl fun i _ ↦ ?_
      have hfl : K ≤ (fs.getD s []).length := by
        refine hfs _ ?_
        rw [List.getD_eq_getElem _ _ (by rw [← hlen]; exact mem_range.1 hs)]
        exact List.getElem_mem _
      rw [shiftCol_getD hk]
      split_ifs with hik
      · rw [show (k : ℤ) - i = ((k - i : ℕ) : ℤ) by omega, hco s (mem_range.1 hs) _ (by omega)]
      · rw [hneg s (mem_range.1 hs) _ (by omega)]; simp
    · refine sum_eq_zero fun s hs ↦ sum_eq_zero fun i _ ↦ ?_
      have hfl : K ≤ (fs.getD s []).length := by
        rw [List.getD_eq_getElem _ _ (mem_range.1 hs)]; exact hfs _ (List.getElem_mem _)
      rw [List.getD_eq_default _ _ (by rw [shiftCol_length hfl]; exact hk)]
      simp
  have h0 := int_indep_of_zmod h v hv
  rw [hcl] at h0
  intro s hs
  ext i
  rw [Polynomial.coeff_zero]
  rcases le_or_gt i D with hi | hi
  · have := h0 (s * (D + 1) + i) (by rw [← hlen]; nlinarith)
    simp only [v] at this
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at this
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP s; omega)

/-- The bit-packed columns `X^i·g_s` below `X^K`. -/
def relBits (K D : ℕ) (gs : List ℕ) : List ℕ :=
  (List.range (gs.length * (D + 1))).map fun j ↦ shiftMask K (j % (D + 1)) (gs.getD (j / (D + 1)) 0)

lemma relBits_bit {K D : ℕ} {fs : List (List ℤ)} {gs : List ℕ} (hlen : gs.length = fs.length)
    (hfs : ∀ f ∈ fs, K ≤ f.length)
    (hg : ∀ s < fs.length, ∀ k < K, bitV (gs.getD s 0) k = (((fs.getD s []).getD k 0 : ℤ) : ZMod 2))
    (j k : ℕ) : bitV ((relBits K D gs).getD j 0) k =
      ((((relCols K D fs).getD j []).getD k 0 : ℤ) : ZMod 2) := by
  rcases lt_or_ge j (fs.length * (D + 1)) with hj | hj
  · have hs : j / (D + 1) < fs.length := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj
    have hfl : K ≤ (fs.getD (j / (D + 1)) []).length := by
      rw [List.getD_eq_getElem _ _ hs]; exact hfs _ (List.getElem_mem _)
    have e1 : (relBits K D gs).getD j 0 = shiftMask K (j % (D + 1)) (gs.getD (j / (D + 1)) 0) := by
      rw [relBits, List.getD_eq_getElem _ _ (by simp [hlen, hj]), List.getElem_map,
        List.getElem_range]
    have e2 : (relCols K D fs).getD j [] = shiftCol K (j % (D + 1)) (fs.getD (j / (D + 1)) []) := by
      rw [relCols, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    rw [e1, e2, bitV_shiftMask]
    rcases lt_or_ge k K with hk | hk
    · rw [shiftCol_getD hk]
      by_cases hi : j % (D + 1) ≤ k
      · rw [ite_eq_left ⟨hk, hi⟩, ite_eq_left hi, hg _ hs _ (by omega)]
      · rw [ite_eq_right (by tauto), ite_eq_right hi, Int.cast_zero]
    · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by rw [shiftCol_length hfl]; exact hk),
        Int.cast_zero]
  · have e1 : (relBits K D gs).getD j 0 = 0 :=
      List.getD_eq_default _ _ (by
        simp only [relBits, List.length_map, List.length_range, hlen]; omega)
    have e2 : (relCols K D fs).getD j [] = [] :=
      List.getD_eq_default _ _ (by simp only [relCols, List.length_map, List.length_range]; omega)
    rw [e1, e2, bitV_zero]
    simp

/-- **No polynomial relation, checked over `𝔽₂`.** As `no_poly_relation`, with the independence
of the columns modulo `2` checked on bit-packed columns `g_s` that match `fs` modulo `2`. -/
theorem no_poly_relation_two {K D : ℕ} (F : List ℚ⸨X⸩) (fs : List (List ℤ)) (gs : List ℕ)
    (hlen : F.length = fs.length) (hglen : gs.length = fs.length) (hfs : ∀ f ∈ fs, K ≤ f.length)
    (hneg : ∀ s < F.length, ∀ k : ℤ, k < 0 → (F.getD s 0).coeff k = 0)
    (hco : ∀ s < F.length, ∀ k < K, (F.getD s 0).coeff (k : ℤ) = ((fs.getD s []).getD k 0 : ℚ))
    (hg : ∀ s < fs.length, ∀ k < K, bitV (gs.getD s 0) k = (((fs.getD s []).getD k 0 : ℤ) : ZMod 2))
    (h : indep2 (relBits K D gs) = true)
    (P : ℕ → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ D)
    (hrel : ∑ s ∈ range F.length,
      Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : ℚ)) (P s) * F.getD s 0 = 0) :
    ∀ s < F.length, P s = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine no_poly_relation (p := 2) F fs hlen hfs hneg hco ?_ P hP hrel
  exact indepMod_two (by simp [relBits, relCols, hglen]) (relBits_bit hglen hfs hg) h

end QSeries.LinearAlgebra
