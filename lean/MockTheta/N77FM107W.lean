module

public import MockTheta.N76CM107a
public import MockTheta.N77FM107A
public import MockTheta.N77FM107B1
public import MockTheta.N77FM107B2
public import MockTheta.N77FM107C
import Mathlib.Tactic

/-!
# v261 Observation M107 (a), all its exact statements

The number of zeros of `P_{h,Q}` in `|x| < 1`:

* `Q = e^{2πi/h}`: `⌊h/5⌋` for odd `5 ≤ h ≤ 71` and `h = 81, 91, 101, 111`, except `h = 39, 49, 59,
  69` (`⌊h/5⌋ + 1`); `h ≤ 81` is `N76.n76_m107_a`, `h = 91, 101, 111` is new (scale `2¹²⁸`);
* `Q = e^{4πi/h}`: the list `n77_f_cB` for odd `5 ≤ h ≤ 111`; it differs from `h/10` by less
  than `1` ("about `h/10`");
* `h = 31`, `Q = e^{2πij/31}`: the list `n77_f_cC` for `j = 1, …, 30`; for the other `Q`
  (`j ≢ ±1, ±2`) the count is between `2` and `7`, and both values occur.
-/

@[expose] public section

open Polynomial Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

/-- The number of zeros of `P_{h,Q}`, `Q = e^{2πij/h}`, in `|x| < 1` (with multiplicity). -/
def n77_f_cnt (h j : ℕ) : ℕ :=
  ((n76_m107_P h (cexp (2 * Real.pi * I * j / h))).roots.filter fun z ↦ ‖z‖ < 1).card

/-- The counts for `Q = e^{4πi/h}`, `h = 5, 7, …, 111`. -/
def n77_f_cBl : List ℕ :=
  [0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6,
    6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11]

/-- The count for `Q = e^{4πi/h}`. -/
def n77_f_cB (h : ℕ) : ℕ := n77_f_cBl[(h - 5) / 2]!

/-- The counts for `h = 31`, `j = 1, …, 30`. -/
def n77_f_cC : List ℕ :=
  [6, 3, 2, 2, 7, 4, 4, 4, 4, 5, 3, 4, 3, 3, 5, 5, 3, 3, 4, 3, 5, 4, 4, 4, 4, 7, 2, 2, 3, 6]

/-- The counts for `Q = e^{4πi/h}`, odd `5 ≤ h ≤ 111`. -/
theorem n77_f_m107_cntB {h : ℕ} (hodd : Odd h) (h5 : 5 ≤ h) (hh : h ≤ 111) :
    n77_f_cnt h 2 = n77_f_cB h := by
  obtain ⟨k, rfl⟩ := hodd
  have hk2 : 2 ≤ k := by omega
  have hk55 : k ≤ 55 := by omega
  interval_cases k
  · exact (n77_f_q_of_chk (h := 5) (by decide) (by decide) n77_f_m107_b5).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 7) (by decide) (by decide) n77_f_m107_b7).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 9) (by decide) (by decide) n77_f_m107_b9).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 11) (by decide) (by decide) n77_f_m107_b11).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 13) (by decide) (by decide) n77_f_m107_b13).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 15) (by decide) (by decide) n77_f_m107_b15).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 17) (by decide) (by decide) n77_f_m107_b17).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 19) (by decide) (by decide) n77_f_m107_b19).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 21) (by decide) (by decide) n77_f_m107_b21).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 23) (by decide) (by decide) n77_f_m107_b23).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 25) (by decide) (by decide) n77_f_m107_b25).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 27) (by decide) (by decide) n77_f_m107_b27).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 29) (by decide) (by decide) n77_f_m107_b29).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 31) (by decide) (by decide) n77_f_m107_b31).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 33) (by decide) (by decide) n77_f_m107_b33).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 35) (by decide) (by decide) n77_f_m107_b35).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 37) (by decide) (by decide) n77_f_m107_b37).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 39) (by decide) (by decide) n77_f_m107_b39).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 41) (by decide) (by decide) n77_f_m107_b41).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 43) (by decide) (by decide) n77_f_m107_b43).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 45) (by decide) (by decide) n77_f_m107_b45).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 47) (by decide) (by decide) n77_f_m107_b47).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 49) (by decide) (by decide) n77_f_m107_b49).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 51) (by decide) (by decide) n77_f_m107_b51).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 53) (by decide) (by decide) n77_f_m107_b53).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 55) (by decide) (by decide) n77_f_m107_b55).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 57) (by decide) (by decide) n77_f_m107_b57).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 59) (by decide) (by decide) n77_f_m107_b59).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 61) (by decide) (by decide) n77_f_m107_b61).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 63) (by decide) (by decide) n77_f_m107_b63).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 65) (by decide) (by decide) n77_f_m107_b65).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 67) (by decide) (by decide) n77_f_m107_b67).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 69) (by decide) (by decide) n77_f_m107_b69).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 71) (by decide) (by decide) n77_f_m107_b71).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 73) (by decide) (by decide) n77_f_m107_b73).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 75) (by decide) (by decide) n77_f_m107_b75).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 77) (by decide) (by decide) n77_f_m107_b77).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 79) (by decide) (by decide) n77_f_m107_b79).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 81) (by decide) (by decide) n77_f_m107_b81).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 83) (by decide) (by decide) n77_f_m107_b83).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 85) (by decide) (by decide) n77_f_m107_b85).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 87) (by decide) (by decide) n77_f_m107_b87).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 89) (by decide) (by decide) n77_f_m107_b89).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 91) (by decide) (by decide) n77_f_m107_b91).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 93) (by decide) (by decide) n77_f_m107_b93).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 95) (by decide) (by decide) n77_f_m107_b95).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 97) (by decide) (by decide) n77_f_m107_b97).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 99) (by decide) (by decide) n77_f_m107_b99).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 101) (by decide) (by decide) n77_f_m107_b101).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 103) (by decide) (by decide) n77_f_m107_b103).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 105) (by decide) (by decide) n77_f_m107_b105).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 107) (by decide) (by decide) n77_f_m107_b107).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 109) (by decide) (by decide) n77_f_m107_b109).trans
      (by decide)
  · exact (n77_f_q_of_chk (h := 111) (by decide) (by decide) n77_f_m107_b111).trans
      (by decide)

/-- "About `h/10`": `|10·n77_f_cB h − h| < 10` for odd `5 ≤ h ≤ 111`. -/
theorem n77_f_cB_about {h : ℕ} (hodd : Odd h) (h5 : 5 ≤ h) (hh : h ≤ 111) :
    |(10 * n77_f_cB h : ℤ) - h| < 10 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk2 : 2 ≤ k := by omega
  have hk55 : k ≤ 55 := by omega
  interval_cases k <;> decide

/-- The counts for `h = 31`, `1 ≤ j ≤ 30`. -/
theorem n77_f_m107_cntC {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 30) :
    n77_f_cnt 31 j = n77_f_cC[j - 1]! := by
  interval_cases j
  · exact (n77_f_q_of_chk (j := 1) (by decide) (by decide) n77_f_m107_c1).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 2) (by decide) (by decide) n77_f_m107_c2).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 3) (by decide) (by decide) n77_f_m107_c3).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 4) (by decide) (by decide) n77_f_m107_c4).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 5) (by decide) (by decide) n77_f_m107_c5).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 6) (by decide) (by decide) n77_f_m107_c6).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 7) (by decide) (by decide) n77_f_m107_c7).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 8) (by decide) (by decide) n77_f_m107_c8).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 9) (by decide) (by decide) n77_f_m107_c9).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 10) (by decide) (by decide) n77_f_m107_c10).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 11) (by decide) (by decide) n77_f_m107_c11).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 12) (by decide) (by decide) n77_f_m107_c12).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 13) (by decide) (by decide) n77_f_m107_c13).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 14) (by decide) (by decide) n77_f_m107_c14).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 15) (by decide) (by decide) n77_f_m107_c15).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 16) (by decide) (by decide) n77_f_m107_c16).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 17) (by decide) (by decide) n77_f_m107_c17).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 18) (by decide) (by decide) n77_f_m107_c18).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 19) (by decide) (by decide) n77_f_m107_c19).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 20) (by decide) (by decide) n77_f_m107_c20).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 21) (by decide) (by decide) n77_f_m107_c21).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 22) (by decide) (by decide) n77_f_m107_c22).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 23) (by decide) (by decide) n77_f_m107_c23).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 24) (by decide) (by decide) n77_f_m107_c24).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 25) (by decide) (by decide) n77_f_m107_c25).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 26) (by decide) (by decide) n77_f_m107_c26).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 27) (by decide) (by decide) n77_f_m107_c27).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 28) (by decide) (by decide) n77_f_m107_c28).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 29) (by decide) (by decide) n77_f_m107_c29).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 30) (by decide) (by decide) n77_f_m107_c30).trans
      (by decide)

/-- The counts for `Q = e^{2πi/h}`, `h = 91, 101, 111`. -/
theorem n77_f_m107_cntA {h : ℕ} (hh : h = 91 ∨ h = 101 ∨ h = 111) : n77_f_cnt h 1 = h / 5 := by
  rcases hh with rfl | rfl | rfl
  · exact (n77_f_q_of_chk (j := 1) (by decide) (by decide) n77_f_m107_a91).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 1) (by decide) (by decide) n77_f_m107_a101).trans
      (by decide)
  · exact (n77_f_q_of_chk (j := 1) (by decide) (by decide) n77_f_m107_a111).trans
      (by decide)

/-- **Observation M107 (a)** of v261. Let `P_{h,Q}(x) = Σ_{m ≤ d} Q^{m²} x^m / (Q; Q)_m`,
`d = (h − 1)/2`, and count its zeros in `|x| < 1` with multiplicity (`n77_f_cnt h j` for
`Q = e^{2πij/h}`).
(1) For `Q = e^{2πi/h}` the count is `⌊h/5⌋` for all odd `5 ≤ h ≤ 71` and `h = 81, 91, 101, 111`,
except `h = 39, 49, 59, 69`, where it is `⌊h/5⌋ + 1`.
(2) For `Q = e^{4πi/h}` it is about `h/10`: for odd `5 ≤ h ≤ 111` it is the value `n77_f_cB h` of
the table, and `|count − h/10| < 1`.
(3) For the other `Q` it varies irregularly: at `h = 31` the counts for `j = 1, …, 30` are the
table `n77_f_cC`, and for `j ≢ ±1, ±2 (mod 31)` they lie between `2` and `7`, both attained
(`j = 3` and `j = 5`).

Scope: computer-assisted, Newton discs on certified balls (`N76.n76_m107_of_chk` at scale `2⁶⁴`
for `h ≤ 81`, `n77_f_q_of_chk` at scale `2¹²⁸` for the rest), in place of the root finder. The
text's "about `h/10`" and "varies irregularly" are made precise by the exact tables, over the
ranges `h ≤ 111` and `h = 31` where the text has data.
[formalises: v261 Observation M107 (a)] -/
theorem n77_f_m107_a :
    (∀ {h : ℕ}, Odd h → 5 ≤ h → (h ≤ 71 ∨ h = 81 ∨ h = 91 ∨ h = 101 ∨ h = 111) →
      n77_f_cnt h 1 = if h = 39 ∨ h = 49 ∨ h = 59 ∨ h = 69 then h / 5 + 1 else h / 5) ∧
    (∀ {h : ℕ}, Odd h → 5 ≤ h → h ≤ 111 →
      n77_f_cnt h 2 = n77_f_cB h ∧ |(10 * n77_f_cnt h 2 : ℤ) - h| < 10) ∧
    (∀ {j : ℕ}, 1 ≤ j → j ≤ 30 → n77_f_cnt 31 j = n77_f_cC[j - 1]! ∧
      (j ≠ 1 → j ≠ 2 → j ≠ 29 → j ≠ 30 → 2 ≤ n77_f_cnt 31 j ∧ n77_f_cnt 31 j ≤ 7)) ∧
    n77_f_cnt 31 3 = 2 ∧ n77_f_cnt 31 5 = 7 := by
  refine ⟨fun {h} hodd h5 hh ↦ ?_, fun {h} hodd h5 hh ↦ ?_, fun {j} hj1 hj ↦ ?_,
    n77_f_m107_cntC (j := 3) (by norm_num) (by norm_num),
    n77_f_m107_cntC (j := 5) (by norm_num) (by norm_num)⟩
  · rcases hh with hh | hh | hh
    · have := n76_m107_a hodd h5 (Or.inl hh)
      simpa [n77_f_cnt] using this
    · have := n76_m107_a hodd h5 (Or.inr hh)
      simpa [n77_f_cnt] using this
    · rw [n77_f_m107_cntA hh]
      rcases hh with rfl | rfl | rfl <;> decide
  · rw [n77_f_m107_cntB hodd h5 hh]
    exact ⟨rfl, n77_f_cB_about hodd h5 hh⟩
  · rw [n77_f_m107_cntC hj1 hj]
    refine ⟨rfl, ?_⟩
    interval_cases j <;> decide

end MockTheta.N77
