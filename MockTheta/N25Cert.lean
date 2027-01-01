module

public import MockTheta.N25Defs
import Mathlib.Tactic

/-!
# v245, v247: a computable model of truncated power series over `ℤ`

A model of the first coefficients of power series by lists `l : List ℤ` (the polynomial
`n25_hPS l = Σ_n l[n] qⁿ`), with a correctness lemma for each operation, for the finite coefficient
checks of v245 Theorem 265 and v247 Theorem 269 (`MockTheta.N25T265`, `MockTheta.N25T269`); the
lists are evaluated by the kernel (`decide +kernel`).

* `n25_hEqTo N F G`: `F ≡ G (mod q^N)`; compatible with products (`n25_hEqTo_mul`);
* `n25_hadd`, `n25_hmul`: sum and (full) product of lists, `n25_hPS_hadd`, `n25_hPS_hmul`;
* `n25_hgeom k f`: multiplication by `1/(1 − q^k)`, by the recurrence `g_m = f_m + g_{m−k}`
  (`n25_hgeom_spec`);
* `n25_haux N e J`: the pair (`1/(q; q²)_{J+1}`, `Σ_{j≤J} q^{e(j)}/(q; q²)_{j+1}`) modulo `q^N`
  (`n25_haux_fst`, `n25_haux_snd`);
* `n25_hphiL N J`, `n25_hpsiL N J`: the lists of the `c(φ₁₀; m)`, `c(ψ₁₀; m)`, `m < N`
  (`n25_hcφ_eq`, `n25_hcψ_eq`: for `N ≤ (J+1)(J+2)/2`, resp. `N ≤ (J+2)(J+3)/2`);
* `n25_hθ4m`, `n25_hθ3m`: `n25_θ4c`, `n25_θ3c` as list sums (no `Nat.sqrt`), `n25_hθ4m_eq`,
  `n25_hθ3m_eq`; `n25_hθ4L N`, `n25_hθ3L N`: the lists of their first `N` values;
* `n25_hsum_range`, `n25_hsum_Icc`: sums over `range n` and over an interval of `ℤ` as list sums;
* `n25_hEqTo_mk`, `n25_hEqTo_check`: a sequence against the list of its first `N` values, and the
  comparison of two series modulo `q^N` by the equality of two lists.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-! ## Lists as polynomials, congruences modulo `q^N` -/

/-- The polynomial `Σ_n l[n] qⁿ` of a coefficient list `l`. -/
def n25_hPS (l : List ℤ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ l.getD n 0

/-- `F ≡ G (mod q^N)`: the coefficients of `qⁿ`, `n < N`, agree. -/
def n25_hEqTo (N : ℕ) (F G : ℤ⟦X⟧) : Prop := ∀ n < N, coeff n F = coeff n G

theorem n25_hPS_coeff (l : List ℤ) (n : ℕ) : coeff n (n25_hPS l) = l.getD n 0 := coeff_mk _ _

theorem n25_hEqTo_refl (N : ℕ) (F : ℤ⟦X⟧) : n25_hEqTo N F F := fun _ _ ↦ rfl

theorem n25_hEqTo_mul {N : ℕ} {F F' G G' : ℤ⟦X⟧} (h : n25_hEqTo N F F')
    (h' : n25_hEqTo N G G') : n25_hEqTo N (F * G) (F' * G') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := Finset.mem_antidiagonal.mp hp
  rw [h _ (by omega), h' _ (by omega)]

theorem n25_hPS_nil : n25_hPS [] = 0 := by
  ext n
  simp [n25_hPS_coeff]

theorem n25_hPS_cons (a : ℤ) (l : List ℤ) : n25_hPS (a :: l) = C a + X * n25_hPS l := by
  ext n
  cases n with
  | zero => simp [n25_hPS_coeff]
  | succ n =>
    rw [map_add, n25_hPS_coeff, List.getD_cons_succ, coeff_succ_X_mul, n25_hPS_coeff, coeff_C,
      ite_eq_right (Nat.succ_ne_zero n), zero_add]

theorem n25_hPS_const (c : ℤ) : n25_hPS [c] = C c := by
  rw [n25_hPS_cons, n25_hPS_nil, mul_zero, add_zero]

/-- The sum of two coefficient lists. -/
def n25_hadd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: n25_hadd l l'

theorem n25_hadd_getD (l l' : List ℤ) (n : ℕ) :
    (n25_hadd l l').getD n 0 = l.getD n 0 + l'.getD n 0 := by
  induction l generalizing l' n with
  | nil => simp [n25_hadd]
  | cons a l ih =>
    cases l' with
    | nil => simp [n25_hadd]
    | cons b l' =>
      cases n with
      | zero => simp [n25_hadd]
      | succ n => rw [n25_hadd, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, ih]

theorem n25_hPS_hadd (l l' : List ℤ) : n25_hPS (n25_hadd l l') = n25_hPS l + n25_hPS l' := by
  ext n
  rw [map_add, n25_hPS_coeff, n25_hPS_coeff, n25_hPS_coeff, n25_hadd_getD]

theorem n25_hmap_getD (a : ℤ) (l : List ℤ) (n : ℕ) :
    (l.map (a * ·)).getD n 0 = a * l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    cases n with
    | zero => simp
    | succ n => simpa using ih n

theorem n25_hPS_map (a : ℤ) (l : List ℤ) : n25_hPS (l.map (a * ·)) = C a * n25_hPS l := by
  ext n
  rw [coeff_C_mul, n25_hPS_coeff, n25_hPS_coeff, n25_hmap_getD]

/-- The product of two coefficient lists (not truncated). -/
def n25_hmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, l' => n25_hadd (l'.map (a * ·)) (0 :: n25_hmul l l')

theorem n25_hPS_hmul (l l' : List ℤ) : n25_hPS (n25_hmul l l') = n25_hPS l * n25_hPS l' := by
  induction l with
  | nil => simp [n25_hmul, n25_hPS_nil]
  | cons a l ih =>
    rw [n25_hmul, n25_hPS_hadd, n25_hPS_map, n25_hPS_cons 0, n25_hPS_cons a, ih, map_zero]
    ring

theorem n25_hgetD_take (l : List ℤ) {n N : ℕ} (h : n < N) :
    (l.take N).getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem n25_hgetD_range (f : ℕ → ℤ) {n N : ℕ} (h : n < N) :
    ((List.range N).map f).getD n 0 = f n := by
  simp [List.getD_eq_getElem?_getD, h]

theorem n25_hsum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- A sum over an interval of `ℤ` with `n` points as a list sum. -/
theorem n25_hsum_Icc (a : ℤ) (n : ℕ) (f : ℤ → ℤ) :
    ∑ x ∈ Icc a (a + n - 1), f x = ((List.range n).map fun i : ℕ ↦ f (a + i)).sum := by
  rw [n25_hsum_range]
  refine Finset.sum_nbij' (fun x ↦ (x - a).toNat) (fun i ↦ a + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Icc] at hx
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro x hx
    rw [mem_Icc] at hx
    omega
  · intro i _
    simp
  · intro x hx
    rw [mem_Icc] at hx
    congr 1
    omega

/-- A sequence is congruent modulo `q^N` to the list of its first `N` values. -/
theorem n25_hEqTo_mk {N : ℕ} {a f : ℕ → ℤ} (h : ∀ n < N, a n = f n) :
    n25_hEqTo N (PowerSeries.mk a) (n25_hPS ((List.range N).map f)) := by
  intro n hn
  rw [coeff_mk, n25_hPS_coeff, n25_hgetD_range f hn, h n hn]

/-- Two series that are congruent modulo `q^N` to lists with the same first `N` entries are
congruent modulo `q^N`. -/
theorem n25_hEqTo_check {N : ℕ} {F G : ℤ⟦X⟧} {l l' : List ℤ} (hF : n25_hEqTo N F (n25_hPS l))
    (hG : n25_hEqTo N G (n25_hPS l')) (h : l.take N = l'.take N) : n25_hEqTo N F G := by
  intro n hn
  rw [hF n hn, hG n hn, n25_hPS_coeff, n25_hPS_coeff, ← n25_hgetD_take l hn, h,
    n25_hgetD_take l' hn]

/-- The Cauchy product of two sequences is the coefficient of the product of the series. -/
theorem n25_hconv_eq (a b : ℕ → ℤ) (n : ℕ) :
    n25_conv a b n = coeff n (PowerSeries.mk a * PowerSeries.mk b) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [n25_conv, coeff_mk]

/-! ## Multiplication by `1/(1 − q^k)` -/

/-- The recurrence `g_m = f_m + g_{m−k}`; `acc` is the reversed list of the `g_j` already
computed. -/
def n25_hgeomGo (k : ℕ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: f, acc =>
    (a + acc.getD (k - 1) 0) :: n25_hgeomGo k f ((a + acc.getD (k - 1) 0) :: acc)

/-- Multiplication of a coefficient list by `1/(1 − q^k)` (truncated at the length of the
list). -/
def n25_hgeom (k : ℕ) (f : List ℤ) : List ℤ := n25_hgeomGo k f []

theorem n25_hgeomGo_length (k : ℕ) (f acc : List ℤ) : (n25_hgeomGo k f acc).length = f.length := by
  induction f generalizing acc with
  | nil => simp [n25_hgeomGo]
  | cons a f ih => simp [n25_hgeomGo, ih]

theorem n25_hgeomGo_getD {k : ℕ} (hk : 1 ≤ k) (f acc : List ℤ) (j : ℕ) (hj : j < f.length) :
    (n25_hgeomGo k f acc).getD j 0 = f.getD j 0 +
      if k ≤ j then (n25_hgeomGo k f acc).getD (j - k) 0 else acc.getD (k - 1 - j) 0 := by
  induction f generalizing acc j with
  | nil => simp at hj
  | cons a f ih =>
    cases j with
    | zero =>
      have hk0 : ¬ k ≤ 0 := by omega
      simp [n25_hgeomGo, hk0]
    | succ j =>
      have hj' : j < f.length := by simpa using hj
      rw [n25_hgeomGo, List.getD_cons_succ, List.getD_cons_succ, ih _ j hj']
      congr 1
      rcases lt_trichotomy (j + 1) k with h | h | h
      · have h1 : ¬ k ≤ j := by omega
        have h2 : ¬ k ≤ j + 1 := by omega
        have h3 : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
        rw [ite_eq_right h1, ite_eq_right h2, h3, List.getD_cons_succ]
      · have h1 : ¬ k ≤ j := by omega
        have h2 : k ≤ j + 1 := by omega
        have h3 : k - 1 - j = 0 := by omega
        have h4 : j + 1 - k = 0 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, h3, h4, List.getD_cons_zero, List.getD_cons_zero]
      · have h1 : k ≤ j := by omega
        have h2 : k ≤ j + 1 := by omega
        have h3 : j + 1 - k = (j - k) + 1 := by omega
        rw [ite_eq_left h1, ite_eq_left h2, h3, List.getD_cons_succ]

theorem n25_hgeom_eq {k : ℕ} (hk : 1 ≤ k) : n25_geom k = 1 + X ^ k * n25_geom k := by
  ext n
  rw [map_add, coeff_X_pow_mul', coeff_one]
  simp only [n25_geom, coeff_mk]
  by_cases hkn : k ≤ n
  · have h1 : k ∣ n ↔ k ∣ n - k := by
      conv_lhs => rw [← Nat.sub_add_cancel hkn]
      exact Nat.dvd_add_self_right
    have h2 : n ≠ 0 := by omega
    rw [ite_eq_right h2, zero_add, ite_eq_left hkn]
    exact if_congr h1 rfl rfl
  · rw [ite_eq_right hkn, add_zero]
    by_cases h0 : n = 0
    · simp [h0]
    · have h1 : ¬ k ∣ n := fun h ↦ hkn (Nat.le_of_dvd (by omega) h)
      simp [h0, h1]

theorem n25_hgeom_coeff {k : ℕ} (hk : 1 ≤ k) (F : ℤ⟦X⟧) (m : ℕ) :
    coeff m (n25_geom k * F) =
      coeff m F + if k ≤ m then coeff (m - k) (n25_geom k * F) else 0 := by
  have h : n25_geom k * F = F + X ^ k * (n25_geom k * F) := by
    conv_lhs => rw [n25_hgeom_eq hk]
    ring
  conv_lhs => rw [h]
  rw [map_add, coeff_X_pow_mul']

/-- If `f` gives the first `N` coefficients of `F`, then `n25_hgeom k f` gives the first `N`
coefficients of `F/(1 − q^k)`. -/
theorem n25_hgeom_spec {k N : ℕ} (hk : 1 ≤ k) {F : ℤ⟦X⟧} {f : List ℤ} (hN : N ≤ f.length)
    (h : ∀ m < N, coeff m F = f.getD m 0) :
    ∀ m < N, coeff m (n25_geom k * F) = (n25_hgeom k f).getD m 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [n25_hgeom_coeff hk, n25_hgeom, n25_hgeomGo_getD hk f [] m (by omega), h m hm]
    congr 1
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm, ite_eq_left hkm, ih (m - k) (by omega) (by omega), n25_hgeom]
    · rw [ite_eq_right hkm, ite_eq_right hkm, List.getD_nil]

/-! ## The series `Σ_j q^{e(j)}/(q; q²)_{j+1}` -/

/-- The pair (`1/(q; q²)_{J+1}`, `Σ_{j≤J} q^{e(j)}/(q; q²)_{j+1}`) modulo `q^N` (the first list
has length `N`). -/
def n25_haux (N : ℕ) (e : ℕ → ℕ) : ℕ → List ℤ × List ℤ
  | 0 => (List.replicate N 1, List.replicate (e 0) 0 ++ List.replicate N 1)
  | J + 1 =>
    (n25_hgeom (2 * J + 3) (n25_haux N e J).1,
      n25_hadd (n25_haux N e J).2
        (List.replicate (e (J + 1)) 0 ++ n25_hgeom (2 * J + 3) (n25_haux N e J).1))

theorem n25_haux_length (N : ℕ) (e : ℕ → ℕ) (J : ℕ) : (n25_haux N e J).1.length = N := by
  induction J with
  | zero => simp [n25_haux]
  | succ J ih => simp [n25_haux, n25_hgeom, n25_hgeomGo_length, ih]

theorem n25_haux_fst (N : ℕ) (e : ℕ → ℕ) (J : ℕ) :
    ∀ m < N, coeff m (n25_invOdd J) = (n25_haux N e J).1.getD m 0 := by
  induction J with
  | zero =>
    intro m hm
    simp [n25_invOdd, n25_geom, n25_haux, List.getD_eq_getElem?_getD, hm]
  | succ J ih =>
    have h : n25_invOdd (J + 1) = n25_geom (2 * J + 3) * n25_invOdd J := by
      rw [n25_invOdd, Finset.prod_range_succ, mul_comm]
      rfl
    rw [h]
    exact n25_hgeom_spec (by omega) (n25_haux_length N e J).ge ih

theorem n25_hgetD_shift (s : ℕ) (d : List ℤ) (m : ℕ) :
    (List.replicate s (0 : ℤ) ++ d).getD m 0 = if s ≤ m then d.getD (m - s) 0 else 0 := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    cases m with
    | zero => simp [List.replicate_succ]
    | succ m => simpa [List.replicate_succ] using ih m

theorem n25_haux_snd (N : ℕ) (e : ℕ → ℕ) (J : ℕ) :
    ∀ m < N, ∑ j ∈ range (J + 1), coeff m ((X : ℤ⟦X⟧) ^ e j * n25_invOdd j) =
      (n25_haux N e J).2.getD m 0 := by
  have key : ∀ J, ∀ m < N, coeff m ((X : ℤ⟦X⟧) ^ e J * n25_invOdd J) =
      (List.replicate (e J) (0 : ℤ) ++ (n25_haux N e J).1).getD m 0 := by
    intro J m hm
    rw [coeff_X_pow_mul', n25_hgetD_shift]
    by_cases h : e J ≤ m
    · rw [ite_eq_left h, ite_eq_left h, n25_haux_fst N e J _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  induction J with
  | zero =>
    intro m hm
    rw [Finset.sum_range_one, key 0 m hm]
    rfl
  | succ J ih =>
    intro m hm
    rw [Finset.sum_range_succ, ih m hm, key (J + 1) m hm]
    simp only [n25_haux]
    rw [n25_hadd_getD]

/-- The finite sum over `n ≤ m` in the definition of `n25_phi10`, `n25_psi10` against the
list. -/
theorem n25_haux_spec {N J : ℕ} {e : ℕ → ℕ} (he : ∀ j, j ≤ e j) (hmono : Monotone e)
    (hJ : N ≤ e (J + 1)) {m : ℕ} (hm : m < N) :
    ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ e n * n25_invOdd n) =
      (n25_haux N e J).2.getD m 0 := by
  rw [← n25_haux_snd N e J m hm]
  have h1 : ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ e n * n25_invOdd n) =
      ∑ n ∈ range (m + J + 1), coeff m ((X : ℤ⟦X⟧) ^ e n * n25_invOdd n) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range] at hj
    have := he j
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  have h2 : ∑ n ∈ range (J + 1), coeff m ((X : ℤ⟦X⟧) ^ e n * n25_invOdd n) =
      ∑ n ∈ range (m + J + 1), coeff m ((X : ℤ⟦X⟧) ^ e n * n25_invOdd n) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range] at hj
    have := hmono (show J + 1 ≤ j by omega)
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [h1, h2]

/-! ## The coefficients of `φ₁₀`, `ψ₁₀` -/

/-- The list of the `c(φ₁₀; m)`, `m < N` (followed by further entries that are not used), from
the terms `n ≤ J`. -/
def n25_hphiL (N J : ℕ) : List ℤ := (n25_haux N (fun j ↦ j * (j + 1) / 2) J).2

/-- The list of the `c(ψ₁₀; m)`, `m < N` (followed by further entries that are not used), from
the terms `n ≤ J`. -/
def n25_hpsiL (N J : ℕ) : List ℤ := (n25_haux N (fun j ↦ (j + 1) * (j + 2) / 2) J).2

theorem n25_hcφ_eq {N J : ℕ} (hJ : N ≤ (J + 1) * (J + 2) / 2) {m : ℕ} (hm : m < N) :
    n25_cφ m = (n25_hphiL N J).getD m 0 := by
  have he : ∀ j : ℕ, (j + 1).choose 2 = j * (j + 1) / 2 := by
    intro j
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  rw [n25_hphiL, ← n25_haux_spec (e := fun j ↦ j * (j + 1) / 2) (J := J) ?_ ?_ hJ hm]
  · simp only [n25_cφ, n25_phi10, coeff_mk, he]
  · intro j
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    · exact Nat.mul_le_mul_left j (by omega)
  · intro a b hab
    exact Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))

theorem n25_hcψ_eq {N J : ℕ} (hJ : N ≤ (J + 2) * (J + 3) / 2) {m : ℕ} (hm : m < N) :
    n25_cψ m = (n25_hpsiL N J).getD m 0 := by
  have he : ∀ j : ℕ, (j + 2).choose 2 = (j + 1) * (j + 2) / 2 := by
    intro j
    rw [Nat.choose_two_right, mul_comm]
    rfl
  rw [n25_hpsiL, ← n25_haux_spec (e := fun j ↦ (j + 1) * (j + 2) / 2) (J := J) ?_ ?_ hJ hm]
  · simp only [n25_cψ, n25_psi10, coeff_mk, he]
  · intro j
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  · intro a b hab
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

/-! ## The theta coefficients as list sums -/

/-- `n25_θ4c n` as a list sum over `k ≤ n` with `k² = n`. -/
def n25_hθ4m (n : ℕ) : ℤ :=
  if n = 0 then 1
  else ((List.range (n + 1)).map fun k ↦ if k * k = n then 2 * (-1 : ℤ) ^ k else 0).sum

/-- `n25_θ3c n` as a list sum over `k ≤ n` with `k² = n`. -/
def n25_hθ3m (n : ℕ) : ℤ :=
  if n = 0 then 1 else ((List.range (n + 1)).map fun k ↦ if k * k = n then (2 : ℤ) else 0).sum

theorem n25_hθ4m_eq (n : ℕ) : n25_θ4c n = n25_hθ4m n := by
  unfold n25_θ4c n25_hθ4m
  split_ifs with h0 hsq
  · rfl
  · obtain ⟨r, rfl⟩ := hsq
    rw [n25_hsum_range, Nat.sqrt_eq, Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Nat.mul_self_inj.mp h)
    · intro hr
      exfalso
      apply hr
      rw [Finset.mem_range]
      nlinarith
  · rw [n25_hsum_range]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    intro h
    exact hsq ⟨k, h.symm⟩

theorem n25_hθ3m_eq (n : ℕ) : n25_θ3c n = n25_hθ3m n := by
  unfold n25_θ3c n25_hθ3m
  split_ifs with h0 hsq
  · rfl
  · obtain ⟨r, rfl⟩ := hsq
    rw [n25_hsum_range, Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Nat.mul_self_inj.mp h)
    · intro hr
      exfalso
      apply hr
      rw [Finset.mem_range]
      nlinarith
  · rw [n25_hsum_range]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    intro h
    exact hsq ⟨k, h.symm⟩

/-- The list of the `θ₄[n]`, `n < N`. -/
def n25_hθ4L (N : ℕ) : List ℤ := (List.range N).map n25_hθ4m

/-- The list of the `θ₃[n]`, `n < N`. -/
def n25_hθ3L (N : ℕ) : List ℤ := (List.range N).map n25_hθ3m

theorem n25_hθ4L_spec (N : ℕ) : n25_hEqTo N (PowerSeries.mk n25_θ4c) (n25_hPS (n25_hθ4L N)) :=
  n25_hEqTo_mk fun n _ ↦ n25_hθ4m_eq n

theorem n25_hθ3L_spec (N : ℕ) : n25_hEqTo N (PowerSeries.mk n25_θ3c) (n25_hPS (n25_hθ3L N)) :=
  n25_hEqTo_mk fun n _ ↦ n25_hθ3m_eq n

end MockTheta.N25
