module

public import MockTheta.Z2Rogers
public import QSeries.Ball.Series
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# v261 Observation M107 (a): zero counts of `P_{h,Q}` in `|x| < 1`, the certificate

`P_{h,Q}(x) = Σ_{m ≤ d} Q^{m²} x^m / (Q; Q)_m`, `d = (h − 1)/2`, `Q = e^{2πi/h}`. The zeros are
located without the argument principle:

* `n76_m107_newton`: if `n·|P(c)| ≤ ρ·|P′(c)|`, `P′(c) ≠ 0`, `n = deg P`, then `P` has a zero in
  `|x − c| ≤ ρ` (from `P′/P = Σ 1/(c − z)` over the zeros);
* `n76_m107_count`: `n = deg P` pairwise disjoint closed discs, each containing a zero and each
  inside or outside the unit circle, contain all zeros, one each; so the number of zeros in
  `|x| < 1` is the number of discs inside;
* `n76_m107_chk`: the Boolean check, on the ball arithmetic of `QSeries.Ball` (scale `2⁶⁴`), of
  these conditions for `(Q; Q)_d · P_{h,Q}` at given centres (approximate zeros);
* `n76_m107_of_chk`: its soundness.
-/

@[expose] public section

open Polynomial Finset Complex QSeries.Ball QSeries.Ball.CBall
open scoped QTheory

namespace MockTheta.N76

/-! ### Locating zeros -/

/-- **Newton's inclusion**: some zero of `P` lies within `ρ` of `c` if
`deg P · |P(c)| ≤ ρ |P′(c)|` and `P′(c) ≠ 0`. -/
lemma n76_m107_newton {P : Polynomial ℂ} (hP : P ≠ 0) {c : ℂ} {ρ : ℝ}
    (h : (P.natDegree : ℝ) * ‖P.eval c‖ ≤ ρ * ‖(derivative P).eval c‖)
    (hd : (derivative P).eval c ≠ 0) : ∃ z ∈ P.roots, ‖z - c‖ ≤ ρ := by
  by_contra hno
  push Not at hno
  have hd' : 0 < ‖(derivative P).eval c‖ := norm_pos_iff.2 hd
  by_cases hc : P.eval c = 0
  · have := hno c ((mem_roots hP).2 hc)
    rw [sub_self, norm_zero] at this
    rw [hc, norm_zero, mul_zero] at h
    nlinarith
  · have hsplit := IsAlgClosed.splits P
    have he := hsplit.eval_derivative_eq_eval_mul_sum hc
    have hcard : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hc' : 0 < ‖P.eval c‖ := norm_pos_iff.2 hc
    have hR0 : P.roots ≠ 0 := by
      intro h0
      have : P.natDegree = 0 := by rw [← hcard, h0, Multiset.card_zero]
      rw [eq_C_of_natDegree_eq_zero this, derivative_C, eval_zero] at hd
      exact hd rfl
    have hn1 : (1 : ℝ) ≤ P.natDegree := by
      have : P.roots.card ≠ 0 := fun e ↦ hR0 (Multiset.card_eq_zero.1 e)
      rw [hcard] at this
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hρ : 0 < ρ := by
      by_contra hρ
      push Not at hρ
      nlinarith
    have hsum : ‖(P.roots.map fun z ↦ 1 / (c - z)).sum‖ < P.natDegree * (1 / ρ) := by
      refine (norm_multiset_sum_le _).trans_lt ?_
      rw [Multiset.map_map, ← hcard]
      have := Multiset.sum_lt_sum_of_nonempty (s := P.roots) hR0
        (f := (fun x ↦ ‖x‖) ∘ fun z ↦ 1 / (c - z)) (g := fun _ ↦ 1 / ρ) fun z hz ↦ by
          simp only [Function.comp, norm_div, norm_one]
          have := hno z hz
          rw [norm_sub_rev] at this
          exact one_div_lt_one_div_of_lt hρ this
      simpa [Multiset.map_const', Multiset.sum_replicate] using this
    have h1 : ‖(derivative P).eval c‖ < ‖P.eval c‖ * (P.natDegree * (1 / ρ)) := by
      rw [he, norm_mul]
      exact mul_lt_mul_of_pos_left hsum hc'
    have h2 : ρ * ‖(derivative P).eval c‖ < P.natDegree * ‖P.eval c‖ := by
      have := mul_lt_mul_of_pos_left h1 hρ
      rw [show ρ * (‖P.eval c‖ * (P.natDegree * (1 / ρ))) = P.natDegree * ‖P.eval c‖ by
        field_simp] at this
      exact this
    linarith

/-- Counting the zeros in `|x| < 1` with disjoint discs (induction on the list of discs). -/
lemma n76_m107_count_aux {α : Type*} (c : α → ℂ) (ρ : α → ℝ) (ins : α → Bool) :
    ∀ (D : List α) (R : Multiset ℂ), R.card = D.length →
      (∀ a ∈ D, ∃ z ∈ R, ‖z - c a‖ ≤ ρ a) →
      D.Pairwise (fun a b ↦ ρ a + ρ b < ‖c a - c b‖) →
      (∀ a ∈ D, (ins a = true → ‖c a‖ + ρ a < 1) ∧ (ins a = false → 1 < ‖c a‖ - ρ a)) →
      (R.filter fun z ↦ ‖z‖ < 1).card = (D.filter ins).length
  | [], R, hR, _, _, _ => by
    rw [List.length_nil, Multiset.card_eq_zero] at hR
    simp [hR]
  | a :: D, R, hR, hroot, hpw, hio => by
    classical
    obtain ⟨z, hzR, hz⟩ := hroot a List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    have hR' : (R.erase z).card = D.length := by
      rw [Multiset.card_erase_of_mem hzR, hR]; simp
    have hroot' : ∀ b ∈ D, ∃ w ∈ R.erase z, ‖w - c b‖ ≤ ρ b := by
      intro b hb
      obtain ⟨w, hwR, hw⟩ := hroot b (List.mem_cons_of_mem a hb)
      refine ⟨w, Multiset.mem_erase_of_ne (fun e ↦ ?_) |>.2 hwR, hw⟩
      subst e
      have h1 := hpw.1 b hb
      have : ‖c a - c b‖ ≤ ρ a + ρ b := by
        calc ‖c a - c b‖ = ‖(w - c b) - (w - c a)‖ := by ring_nf
          _ ≤ ‖w - c b‖ + ‖w - c a‖ := norm_sub_le _ _
          _ ≤ ρ a + ρ b := by linarith
      linarith
    have ih := n76_m107_count_aux c ρ ins D (R.erase z) hR' hroot' hpw.2
      (fun b hb ↦ hio b (List.mem_cons_of_mem a hb))
    rw [← Multiset.cons_erase hzR, Multiset.filter_cons, List.filter_cons]
    have hρ : 0 ≤ ρ a := (norm_nonneg _).trans hz
    obtain ⟨hi1, hi2⟩ := hio a List.mem_cons_self
    cases hins : ins a
    · have h := hi2 hins
      have hz1 : ¬ ‖z‖ < 1 := by
        have := norm_sub_norm_le (c a) (c a - z)
        rw [sub_sub_cancel, norm_sub_rev] at this
        linarith
      simp only [hz1, ite_false, zero_add, Bool.false_eq_true]
      exact ih
    · have h := hi1 hins
      have hz1 : ‖z‖ < 1 := by
        have := norm_le_norm_add_norm_sub (c a) z
        rw [norm_sub_rev] at this
        linarith [norm_sub_norm_le z (c a)]
      simp only [hz1, ite_true, Multiset.card_add, ih, List.length_cons]
      simp; omega

/-- The number of zeros of `P` in `|x| < 1`, from `deg P` disjoint discs with a zero each. -/
lemma n76_m107_count {α : Type*} {P : Polynomial ℂ} (c : α → ℂ) (ρ : α → ℝ) (ins : α → Bool)
    (D : List α) (hn : P.natDegree = D.length) (hroot : ∀ a ∈ D, ∃ z ∈ P.roots, ‖z - c a‖ ≤ ρ a)
    (hpw : D.Pairwise (fun a b ↦ ρ a + ρ b < ‖c a - c b‖))
    (hio : ∀ a ∈ D, (ins a = true → ‖c a‖ + ρ a < 1) ∧ (ins a = false → 1 < ‖c a‖ - ρ a)) :
    (P.roots.filter fun z ↦ ‖z‖ < 1).card = (D.filter ins).length :=
  n76_m107_count_aux c ρ ins D P.roots (by rw [IsAlgClosed.card_roots_eq_natDegree, hn]) hroot hpw
    hio

/-! ### The polynomial `P_{h,Q}` and its cleared form -/

/-- `P_{h,Q}(x) = Σ_{m ≤ d} Q^{m²} x^m / (Q; Q)_m`, `d = (h − 1)/2` (`G_d(x; Q)` of Lemma P355). -/
noncomputable def n76_m107_P (h : ℕ) (Q : ℂ) : Polynomial ℂ :=
  ∑ m ∈ range ((h - 1) / 2 + 1), C (Q ^ (m ^ 2) / (Q; Q)_m) * X ^ m

/-- The coefficients of `(Q; Q)_d P_{h,Q}`: `Q^{m² mod h} ∏_{i < d − m} (1 − Q^{d − i})`. -/
noncomputable def n76_m107_beta (h : ℕ) (Q : ℂ) (m : ℕ) : ℂ :=
  Q ^ (m ^ 2 % h) * ∏ i ∈ range ((h - 1) / 2 - m), (1 - Q ^ ((h - 1) / 2 - i))

/-- `Σ lᵢ Xⁱ` in `Polynomial ℂ`. -/
noncomputable def n76_m107_ofL : List ℂ → Polynomial ℂ
  | [] => 0
  | a :: l => C a + X * n76_m107_ofL l

lemma n76_m107_ofL_range (f : ℕ → ℂ) : ∀ n : ℕ,
    n76_m107_ofL ((List.range n).map f) = ∑ m ∈ range n, C (f m) * X ^ m
  | 0 => by simp [n76_m107_ofL]
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, n76_m107_ofL,
      n76_m107_ofL_range (f ∘ Nat.succ) n, sum_range_succ', mul_sum]
    simp only [Function.comp, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring

/-- `(Q; Q)_d = (Q; Q)_m ∏_{i < d − m} (1 − Q^{d − i})` for `m ≤ d`. -/
lemma n76_m107_qq_split (Q : ℂ) {m d : ℕ} (hm : m ≤ d) :
    (Q; Q)_d = (Q; Q)_m * ∏ i ∈ range (d - m), (1 - Q ^ (d - i)) := by
  rw [qPochhammer_qq_add_left Q hm, qPochhammer]
  congr 1
  rw [← prod_range_reflect (fun i ↦ 1 - Q ^ (d - i))]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  rw [← pow_add]
  congr 2
  omega

/-- The cleared polynomial: `(Q; Q)_d P_{h,Q} = Σ β_m X^m` for `Q` a primitive `h`-th root. -/
lemma n76_m107_clear {h : ℕ} {Q : ℂ} (hQ : IsPrimitiveRoot Q h) (hodd : Odd h) :
    C ((Q; Q)_((h - 1) / 2)) * n76_m107_P h Q =
      n76_m107_ofL ((List.range ((h - 1) / 2 + 1)).map (n76_m107_beta h Q)) := by
  have hh := hodd.pos
  rw [n76_m107_ofL_range, n76_m107_P, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hne : (Q; Q)_m ≠ 0 := by
    rw [qPochhammer, prod_ne_zero_iff]
    intro i hi
    have hi := mem_range.1 hi
    rw [sub_ne_zero, ← pow_succ']
    intro e
    have := hQ.dvd_of_pow_eq_one _ e.symm
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [← mul_assoc, ← C_mul, n76_m107_beta, n76_m107_qq_split Q hm]
  congr 2
  have hpow : Q ^ (m ^ 2) = Q ^ (m ^ 2 % h) := by
    conv_lhs => rw [← Nat.mod_add_div (m ^ 2) h, pow_add, pow_mul, hQ.pow_eq_one, one_pow,
      mul_one]
  rw [hpow]
  field_simp

/-! ### Balls -/

/-- The ball of `2πi/h`. -/
def n76_m107_x0 (h : ℕ) : CBall := divInt (mulI (add piB piB)) h

/-- Powers of a ball. -/
def n76_m107_pw (Qb : CBall) : ℕ → CBall
  | 0 => one
  | k + 1 => mul (n76_m107_pw Qb k) Qb

/-- `∏_{i < k} (1 − Q^{d − i})` as a ball. -/
def n76_m107_tp (Qb : CBall) (d : ℕ) : ℕ → CBall
  | 0 => one
  | k + 1 => mul (n76_m107_tp Qb d k) (add one (neg (n76_m107_pw Qb (d - k))))

/-- The balls of the coefficients `β_m`. -/
def n76_m107_bl (h : ℕ) (Qb : CBall) : List CBall :=
  (List.range ((h - 1) / 2 + 1)).map fun m ↦
    mul (n76_m107_pw Qb (m ^ 2 % h)) (n76_m107_tp Qb ((h - 1) / 2) ((h - 1) / 2 - m))

/-- Horner's scheme for the value and the derivative. -/
def n76_m107_hb (x : CBall) : List CBall → CBall × CBall
  | [] => (zero, zero)
  | b :: l => (add b (mul (n76_m107_hb x l).1 x),
      add (n76_m107_hb x l).1 (mul (n76_m107_hb x l).2 x))

/-- Upper bound `U/S` for the norm on a ball. -/
def n76_m107_U (y : CBall) : ℤ := nab y.re + nab y.im + y.rad

/-- Lower bound `L/S` for the norm on a ball. -/
def n76_m107_L (y : CBall) : ℤ := max (nab y.re) (nab y.im) - y.rad

/-- The disc at the centre `p/S`: `(re, im, R)`, radius `R/S = d U/L` rounded up. -/
def n76_m107_disc (bl : List CBall) (d : ℕ) (p : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1, p.2, (d * n76_m107_U (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).1 * S) /
    n76_m107_L (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).2 + 1)

/-- Newton's condition at the centre `p/S`. -/
def n76_m107_ok1 (bl : List CBall) (d : ℕ) (p : ℤ × ℤ) : Bool :=
  decide (0 < n76_m107_L (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).2 ∧
    0 ≤ (n76_m107_disc bl d p).2.2 ∧
    d * n76_m107_U (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).1 * S ≤
      (n76_m107_disc bl d p).2.2 * n76_m107_L (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).2)

/-- The disc lies in `|x| < 1`. -/
def n76_m107_ins (a : ℤ × ℤ × ℤ) : Bool :=
  decide (a.2.2 < S ∧ a.1 ^ 2 + a.2.1 ^ 2 < (S - a.2.2) ^ 2)

/-- The disc lies in `|x| > 1`. -/
def n76_m107_out (a : ℤ × ℤ × ℤ) : Bool := decide ((S + a.2.2) ^ 2 < a.1 ^ 2 + a.2.1 ^ 2)

/-- Two discs are disjoint. -/
def n76_m107_sep (a b : ℤ × ℤ × ℤ) : Bool :=
  decide ((a.2.2 + b.2.2) ^ 2 < (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2)

/-- The discs for the centres `cs`. -/
def n76_m107_D (h : ℕ) (Qb : CBall) (cs : List (ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  cs.map (n76_m107_disc (n76_m107_bl h Qb) ((h - 1) / 2))

/-- The check for `h` with the ball `Qb` of `e^{2πi/h}`. -/
def n76_m107_chkB (h k : ℕ) (Qb : CBall) (cs : List (ℤ × ℤ)) : Bool :=
  (decide (cs.length = (h - 1) / 2)).and ((cs.all (n76_m107_ok1 (n76_m107_bl h Qb)
    ((h - 1) / 2))).and
      ((decide ((n76_m107_D h Qb cs).Pairwise fun a b ↦ n76_m107_sep a b = true)).and
      (((n76_m107_D h Qb cs).all fun a ↦ (n76_m107_ins a).or (n76_m107_out a)).and
        (decide (((n76_m107_D h Qb cs).filter n76_m107_ins).length = k)))))

/-- The check for `h`: `k` zeros of `P_{h, e^{2πi/h}}` in `|x| < 1`, from the centres `cs`. -/
def n76_m107_chk (h k : ℕ) (cs : List (ℤ × ℤ)) : Bool :=
  Option.any (fun Qb ↦ n76_m107_chkB h k Qb cs) (expB8 (n76_m107_x0 h))

lemma n76_m107_any {o : Option CBall} {f : CBall → Bool} (h : Option.any f o = true) :
    ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some x => exact ⟨x, rfl, h⟩

/-! ### Soundness -/

lemma n76_m107_mem_pw {Q : ℂ} {Qb : CBall} (hQ : Mem Q Qb) : ∀ k, Mem (Q ^ k) (n76_m107_pw Qb k)
  | 0 => by simpa [n76_m107_pw] using QSeries.Ball.mem_one
  | k + 1 => by rw [pow_succ]; exact QSeries.Ball.mem_mul (n76_m107_mem_pw hQ k) hQ

lemma n76_m107_mem_tp {Q : ℂ} {Qb : CBall} (hQ : Mem Q Qb) (d : ℕ) : ∀ k,
    Mem (∏ i ∈ range k, (1 - Q ^ (d - i))) (n76_m107_tp Qb d k)
  | 0 => by simpa [n76_m107_tp] using QSeries.Ball.mem_one
  | k + 1 => by
    rw [prod_range_succ, sub_eq_add_neg]
    exact QSeries.Ball.mem_mul (n76_m107_mem_tp hQ d k)
      (QSeries.Ball.mem_add QSeries.Ball.mem_one (QSeries.Ball.mem_neg (n76_m107_mem_pw hQ _)))

lemma n76_m107_mem_hb {x : ℂ} {xb : CBall} (hx : Mem x xb) : ∀ {zs : List ℂ} {bs : List CBall},
    List.Forall₂ Mem zs bs →
      Mem ((n76_m107_ofL zs).eval x) (n76_m107_hb xb bs).1 ∧
      Mem ((derivative (n76_m107_ofL zs)).eval x) (n76_m107_hb xb bs).2
  | [], [], _ => by simp [n76_m107_ofL, n76_m107_hb, QSeries.Ball.mem_zero]
  | z :: zs, b :: bs, h => by
    rw [List.forall₂_cons] at h
    obtain ⟨ih1, ih2⟩ := n76_m107_mem_hb hx h.2
    refine ⟨?_, ?_⟩
    · have := QSeries.Ball.mem_add h.1 (QSeries.Ball.mem_mul ih1 hx)
      simpa [n76_m107_ofL, n76_m107_hb, mul_comm] using this
    · have := QSeries.Ball.mem_add ih1 (QSeries.Ball.mem_mul ih2 hx)
      simpa [n76_m107_ofL, n76_m107_hb, derivative_mul, mul_comm] using this

lemma n76_m107_normU {w : ℂ} {y : CBall} (hw : Mem w y) : ‖w‖ ≤ (n76_m107_U y : ℝ) / S := by
  have h1 := norm_c_le y
  push_cast at h1
  have h2 := norm_le_norm_add_norm_sub' w y.c
  unfold Mem at hw
  simp only [n76_m107_U, Int.cast_add]
  rw [add_div]
  linarith

lemma n76_m107_normL {w : ℂ} {y : CBall} (hw : Mem w y) : (n76_m107_L y : ℝ) / S ≤ ‖w‖ := by
  have hS := S_pos
  have h2 := norm_sub_norm_le y.c (y.c - w)
  rw [sub_sub_cancel, norm_sub_rev] at h2
  unfold Mem at hw
  have hc : ((max (nab y.re) (nab y.im) : ℤ) : ℝ) / S ≤ ‖y.c‖ := by
    rw [div_le_iff₀ hS]
    rcases le_total (nab y.re) (nab y.im) with h | h
    · rw [max_eq_right h, nab_cast]
      have := abs_im_le_norm y.c
      simp only [c] at this
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at this
      exact this
    · rw [max_eq_left h, nab_cast]
      have := abs_re_le_norm y.c
      simp only [c] at this
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at this
      exact this
  simp only [n76_m107_L, Int.cast_sub]
  rw [sub_div]
  linarith

/-- The centre of a disc. -/
noncomputable def n76_m107_cen (a : ℤ × ℤ × ℤ) : ℂ := ⟨(a.1 : ℝ) / S, (a.2.1 : ℝ) / S⟩

lemma n76_m107_norm_cen_sq (a : ℤ × ℤ × ℤ) :
    ‖n76_m107_cen a‖ ^ 2 = ((a.1 ^ 2 + a.2.1 ^ 2 : ℤ) : ℝ) / (S : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [n76_m107_cen]
  push_cast
  ring

/-- Soundness of the data of a check. -/
lemma n76_m107_of_data {h k : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h) {Qb : CBall}
    (hQ : Mem (cexp (2 * Real.pi * I / h)) Qb) (hlen : cs.length = (h - 1) / 2)
    (hok : ∀ p ∈ cs, n76_m107_ok1 (n76_m107_bl h Qb) ((h - 1) / 2) p = true)
    (hpw : (n76_m107_D h Qb cs).Pairwise fun a b ↦ n76_m107_sep a b = true)
    (hio : ∀ a ∈ n76_m107_D h Qb cs, n76_m107_ins a = true ∨ n76_m107_out a = true)
    (hk : ((n76_m107_D h Qb cs).filter n76_m107_ins).length = k) :
    ((n76_m107_P h (cexp (2 * Real.pi * I / h))).roots.filter fun z ↦ ‖z‖ < 1).card = k := by
  have hh := hodd.pos
  have hS := S_pos
  set Q := cexp (2 * Real.pi * I / h)
  have hQp : IsPrimitiveRoot Q h := Complex.isPrimitiveRoot_exp h hh.ne'
  set d := (h - 1) / 2 with hd
  set bl := n76_m107_bl h Qb
  set D := n76_m107_D h Qb cs
  -- the cleared polynomial
  set zs := (List.range (d + 1)).map (n76_m107_beta h Q)
  set Pt := n76_m107_ofL zs
  have hclear : C ((Q; Q)_d) * n76_m107_P h Q = Pt := n76_m107_clear hQp hodd
  have hκ : (Q; Q)_d ≠ 0 := by
    rw [qPochhammer, prod_ne_zero_iff]
    intro i hi
    have hi := mem_range.1 hi
    rw [sub_ne_zero, ← pow_succ']
    intro e
    have := Nat.le_of_dvd (by omega) (hQp.dvd_of_pow_eq_one _ e.symm)
    omega
  have hroots : Pt.roots = (n76_m107_P h Q).roots := by
    rw [← hclear, roots_C_mul _ hκ]
  have hQ0 : Q ≠ 0 := hQp.ne_zero hh.ne'
  have hsum : Pt = ∑ m ∈ range (d + 1), C (n76_m107_beta h Q m) * X ^ m :=
    n76_m107_ofL_range _ _
  have hβd : n76_m107_beta h Q d ≠ 0 := by
    unfold n76_m107_beta
    rw [← hd, Nat.sub_self, range_zero, prod_empty, mul_one]
    exact pow_ne_zero _ hQ0
  have hcd : Pt.coeff d = n76_m107_beta h Q d := by
    rw [hsum, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp
  have hdeg : Pt.natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hcd ▸ hβd)
    rw [hsum]
    refine (natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hm))
  have hPt0 : Pt ≠ 0 := by
    intro e
    rw [e, coeff_zero] at hcd
    exact hβd hcd.symm
  -- the balls of the coefficients
  have hzs : List.Forall₂ Mem zs bl := by
    simp only [zs, bl, n76_m107_bl, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun m _ ↦ ?_
    exact QSeries.Ball.mem_mul (n76_m107_mem_pw hQ _) (n76_m107_mem_tp hQ _ _)
  rw [← hroots]
  have hcount := n76_m107_count (P := Pt) n76_m107_cen (fun a ↦ (a.2.2 : ℝ) / S) n76_m107_ins D
    (by simp only [hdeg, D, n76_m107_D, List.length_map, hlen]) ?_ ?_ ?_
  · rw [hcount, hk]
  · -- a zero in every disc
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have h1 := hok p hp
    simp only [n76_m107_ok1, decide_eq_true_eq] at h1
    obtain ⟨hL, hR0, hUL⟩ := h1
    have hx : Mem (n76_m107_cen (n76_m107_disc bl d p)) ⟨p.1, p.2, 0⟩ := by
      simp [Mem, n76_m107_cen, n76_m107_disc, c]
    obtain ⟨hv, hdv⟩ := n76_m107_mem_hb hx hzs
    have hU := n76_m107_normU hv
    have hLb := n76_m107_normL hdv
    refine n76_m107_newton hPt0 ?_ ?_
    · rw [hdeg]
      set U := n76_m107_U (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).1
      set L := n76_m107_L (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).2
      set R := (n76_m107_disc bl d p).2.2
      have hUL' : (d : ℝ) * U * S ≤ R * L := by exact_mod_cast hUL
      have hR0' : (0 : ℝ) ≤ R := by exact_mod_cast hR0
      calc (d : ℝ) * ‖Pt.eval _‖ ≤ d * (U / S) := by gcongr
        _ = d * U * S / S ^ 2 := by field_simp
        _ ≤ R * L / S ^ 2 := by gcongr
        _ = R / S * (L / S) := by field_simp
        _ ≤ R / S * ‖(derivative Pt).eval _‖ := by gcongr
    · intro e
      rw [e, norm_zero] at hLb
      have : (0 : ℝ) < (n76_m107_L (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).2 : ℝ) / S := by
        have : (0 : ℝ) < (n76_m107_L (n76_m107_hb ⟨p.1, p.2, 0⟩ bl).2 : ℝ) := by exact_mod_cast hL
        positivity
      linarith
  · -- disjoint discs
    refine hpw.imp fun {a b} hab ↦ ?_
    simp only [n76_m107_sep, decide_eq_true_eq] at hab
    have hsq : (((a.2.2 + b.2.2 : ℤ) : ℝ) / S) ^ 2 < ‖n76_m107_cen a - n76_m107_cen b‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      simp only [n76_m107_cen, sub_re, sub_im]
      rw [div_lt_iff₀ (by positivity)]
      have : (((a.2.2 + b.2.2) ^ 2 : ℤ) : ℝ) <
          (((a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast hab
      push_cast at this ⊢
      field_simp
      nlinarith
    have := abs_lt_of_sq_lt_sq' hsq (norm_nonneg _)
    push_cast at this
    rw [← add_div]
    linarith [this.2]
  · -- inside or outside
    intro a ha
    have hio' := hio a ha
    have hn := n76_m107_norm_cen_sq a
    refine ⟨fun hin ↦ ?_, fun hin ↦ ?_⟩
    · simp only [n76_m107_ins, decide_eq_true_eq] at hin
      obtain ⟨h1, h2⟩ := hin
      have hpos : (0 : ℝ) < S - a.2.2 := by
        have : (a.2.2 : ℝ) < S := by exact_mod_cast h1
        linarith
      have hsq : ‖n76_m107_cen a‖ ^ 2 < ((S - a.2.2 : ℝ) / S) ^ 2 := by
        rw [hn, div_pow]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        exact_mod_cast h2
      have := abs_lt_of_sq_lt_sq hsq (by positivity)
      rw [abs_of_nonneg (norm_nonneg _)] at this
      rw [sub_div, div_self hS.ne'] at this
      linarith
    · have hout : n76_m107_out a = true := by
        rcases hio' with h | h
        · rw [hin] at h; exact absurd h Bool.false_ne_true
        · exact h
      simp only [n76_m107_out, decide_eq_true_eq] at hout
      have hsq : (((S + a.2.2 : ℤ) : ℝ) / S) ^ 2 < ‖n76_m107_cen a‖ ^ 2 := by
        rw [hn, div_pow]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        exact_mod_cast hout
      have := abs_lt_of_sq_lt_sq' hsq (norm_nonneg _)
      push_cast at this
      rw [add_div, div_self hS.ne'] at this
      linarith [this.2]

/-- **Soundness**: a successful check gives the number of zeros of `P_{h,Q}`, `Q = e^{2πi/h}`,
in `|x| < 1`. -/
theorem n76_m107_of_chk {h k : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h)
    (hc : n76_m107_chk h k cs = true) :
    ((n76_m107_P h (cexp (2 * Real.pi * I / h))).roots.filter fun z ↦ ‖z‖ < 1).card = k := by
  have hh := hodd.pos
  obtain ⟨Qb, hE, hc⟩ := n76_m107_any hc
  have hQ : Mem (cexp (2 * Real.pi * I / h)) Qb := by
    have hx : Mem (I * (Real.pi + Real.pi) / ((h : ℤ) : ℂ)) (n76_m107_x0 h) :=
      QSeries.Ball.mem_divInt (QSeries.Ball.mem_mulI
        (QSeries.Ball.mem_add QSeries.Ball.mem_pi QSeries.Ball.mem_pi)) (by exact_mod_cast hh)
    have he : 2 * Real.pi * I / h = I * (Real.pi + Real.pi) / ((h : ℤ) : ℂ) := by
      push_cast
      ring
    rw [he]
    exact QSeries.Ball.mem_expB8 hx hE
  simp only [n76_m107_chkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hlen, hok, hpw, hio, hk⟩ := hc
  exact n76_m107_of_data hodd hQ hlen hok hpw (fun a ha ↦ by simpa using hio a ha) hk

end MockTheta.N76
