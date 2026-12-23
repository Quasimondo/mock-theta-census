module

public import MockTheta.Z3P335
import Mathlib.Tactic

/-!
# v246 Lemma P335 (1): the valuation of `Q_{3^a}(−1; ζ)`

For `a ≥ 2` and `L = 3^{a−1}`, in `𝔽₃[π]` (`π = X`, `q = 1 + π`) and with
`x_a = −η_a^{−1} = −q^{(3^a−1)/2}`:
`N_{3^a}(x_a; q) = −I + π^L B₁ + π^{L+1} B₂ + O(π^{L+2})`, `B₁ = (1 0; 1 2)`, `B₂ = (1 1; 0 2)`.
The base `a = 2` is an explicit computation; the step multiplies three blocks
`N_L(x q^{kL})`, `k = 1, 2, 3`, whose first-order terms cancel (`1 + 2 + 3 ≡ 0`), and uses
Cayley–Hamilton with the trace `τ ≡ −π^{2L/3}` (Lemma P334 (3), sharpened by the palindromic
`q`-binomial) and the determinant. Hence `Q_{3^a}(−1; 1 + π) = π^{L+1}w` with `w(0) = −1`, and,
over `ℂ`, `Q_{3^a}(−1; ζ) = (ζ − 1)^{L+1}w` with `w` an algebraic integer outside every prime
above `3`.
-/

@[expose] public section

open Polynomial Finset Matrix QSeries.WeightFiltration MockTheta.T3 MockTheta.Z2

noncomputable section

namespace MockTheta.Z3

/-! ## The coefficients `t_i(1 + π)` -/

section Sharp

variable {p : ℕ} [hp : Fact p.Prime]

/-- `π^{pᵃ − pᵛ} ∣ t_i(1 + π)` for `i = pᵛ i₀`, `p ∤ i₀` (the divisibility in the proof of
Lemma P334 (3)). -/
lemma z3_ti_dvd {a v i0 : ℕ} (hi0 : ¬ p ∣ i0) (hi1 : 1 ≤ p ^ v * i0)
    (hid : 2 * (p ^ v * i0) ≤ p ^ a) (hva : v ≤ a) :
    X ^ (p ^ a - p ^ v) ∣ zf_ti (p ^ a) (p ^ v * i0) (1 + X : (ZMod p)[X]) := by
  have hpp := hp.out
  obtain ⟨g, hg, hg0⟩ := zf_frob_sub (p := p) v i0
  have hm : 1 - (1 + X : (ZMod p)[X]) ^ p ^ a = -X ^ p ^ a := by
    rw [add_pow_char_pow, one_pow]; ring
  have key := zf_ti_mul (1 + X : (ZMod p)[X]) (m := p ^ a) hi1 hid
  set t := zf_ti (p ^ a) (p ^ v * i0) (1 + X : (ZMod p)[X])
  set W := (1 + X : (ZMod p)[X]) ^ ((p ^ v * i0) ^ 2 - p ^ v * i0) *
    qChoose (1 + X) (p ^ a - 1 - p ^ v * i0) (p ^ v * i0 - 1)
  have hpv : p ^ v ≤ p ^ a := Nat.pow_le_pow_right hpp.pos hva
  have hXa : (X : (ZMod p)[X]) ^ p ^ a = X ^ p ^ v * X ^ (p ^ a - p ^ v) := by
    rw [← pow_add]; congr 1; omega
  have htg : t * g = X ^ (p ^ a - p ^ v) * W := by
    have e : 1 - (1 + X : (ZMod p)[X]) ^ (p ^ v * i0) = -(X ^ p ^ v * g) := by
      rw [← hg]; ring
    rw [e, hm, hXa] at key
    refine mul_left_cancel₀ (pow_ne_zero (p ^ v) X_ne_zero) ?_
    linear_combination -key
  have hXg : ¬ X ∣ g := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, hg0, ZMod.natCast_eq_zero_iff]; exact hi0
  exact prime_X.pow_dvd_of_dvd_mul_right _ hXg ⟨W, htg⟩

end Sharp

/-! ## The palindromic `q`-binomial at `q = 1 + π` -/

lemma z3_deriv_eval_one {f : ℤ[X]} {N : ℕ} (hf : f.natDegree ≤ N) :
    f.derivative.eval 1 = ∑ j ∈ range (N + 1), f.coeff j * j := by
  rw [eval_eq_sum_range' (n := N + 1) (lt_of_le_of_lt (natDegree_derivative_le f) (by omega))]
  simp only [coeff_derivative, one_pow, mul_one]
  rw [sum_range_succ, sum_range_succ' (fun j ↦ f.coeff j * (j : ℤ)),
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  push_cast
  simp

/-- A palindromic integer polynomial of degree `≤ N` has `2 f′(1) = N f(1)`. -/
lemma z3_pal_deriv {f : ℤ[X]} {N : ℕ} (hf : f.natDegree ≤ N) (hr : reflect N f = f) :
    2 * f.derivative.eval 1 = N * f.eval 1 := by
  have hs : ∀ j ≤ N, f.coeff j = f.coeff (N - j) := fun j hj ↦ by
    conv_lhs => rw [← hr]
    rw [coeff_reflect, revAt_le hj]
  rw [z3_deriv_eval_one hf, eval_eq_sum_range' (n := N + 1) (by omega)]
  simp only [one_pow, mul_one]
  have h2 : ∑ j ∈ range (N + 1), f.coeff j * (j : ℤ) =
      ∑ j ∈ range (N + 1), f.coeff j * ((N : ℤ) - j) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.1 hj
    rw [hs (N + 1 - 1 - j) (by omega), show N - (N + 1 - 1 - j) = j by omega]
    push_cast [show j ≤ N by omega]
    ring
  rw [two_mul]
  nth_rw 2 [h2]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

lemma z3_h3R : (3 : (ZMod 3)[X]) = 0 := by
  have : ((3 : ℕ) : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
  exact_mod_cast this

/-- `[2k − 1; k − 1]_{1+π} ≡ 1 (mod π²)` in `𝔽₃[π]` for `k = 3^{c+1}`. -/
lemma z3_qbin_one (c : ℕ) :
    X ^ 2 ∣ qChoose (1 + X : (ZMod 3)[X]) (2 * 3 ^ (c + 1) - 1) (3 ^ (c + 1) - 1) - 1 := by
  set k := 3 ^ (c + 1) with hkdef
  have hk : 3 ≤ k := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (Nat.succ_le_succ (Nat.zero_le c))
    simpa [hkdef] using this
  set P := qChoose (X : ℤ[X]) (2 * k - 1) (k - 1)
  set Pm := P.map (Int.castRingHom (ZMod 3))
  have hP : qChoose (1 + X : (ZMod 3)[X]) (2 * k - 1) (k - 1) = taylor 1 Pm := by
    have h1 := map_qChoose (f := eval₂RingHom (Int.castRingHom (ZMod 3)[X]) (1 + X))
      (q := (X : ℤ[X])) (n := 2 * k - 1) (k := k - 1)
    rw [coe_eval₂RingHom, eval₂_X] at h1
    rw [← h1, taylor_apply, Polynomial.comp, eval₂_map,
      show (C.comp (Int.castRingHom (ZMod 3)) : ℤ →+* (ZMod 3)[X]) = Int.castRingHom _ from
        RingHom.ext_int _ _, map_one, add_comm]
  have hev : Pm.eval 1 = 1 := by
    rw [eval_one_map]
    have h1 := map_qChoose (f := evalRingHom (1 : ℤ)) (q := (X : ℤ[X])) (n := 2 * k - 1)
      (k := k - 1)
    rw [coe_evalRingHom, eval_X] at h1
    rw [h1, zf_qChoose_one, eq_intCast, Int.cast_natCast]
    have hl := zf_lucas 3 1 0 (c + 1)
    rw [← hkdef, one_mul, zero_mul, zero_add, Nat.choose_zero_right] at hl
    rw [show 2 * k - 1 = k + (k - 1) by omega]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 hl
  have hder : Pm.derivative.eval 1 = 0 := by
    rw [derivative_map, eval_one_map]
    have hpal := z3_pal_deriv (zf_qChoose_natDegree (2 * k - 1) (k - 1))
      (zf_qChoose_reflect (by omega))
    have hr : (k - 1) * (2 * k - 1 - (k - 1)) = 3 * ((k - 1) * 3 ^ c) := by
      rw [show 2 * k - 1 - (k - 1) = k by omega, hkdef, pow_succ]; ring
    have e := congrArg (Int.castRingHom (ZMod 3)) hpal
    rw [hr] at e
    push_cast at e
    simp only [map_mul, map_ofNat, eq_intCast, Int.cast_natCast] at e
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30, zero_mul, zero_mul] at e
    change ((P.derivative.eval 1 : ℤ) : ZMod 3) = 0
    linear_combination 2 * e - ((P.derivative.eval 1 : ℤ) : ZMod 3) * h30
  rw [hP, X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · rw [coeff_sub, taylor_coeff_zero, hev]; simp
  · rw [coeff_sub, taylor_coeff_one, hder, coeff_one]; simp

/-! ## The ideals `(π^n)` and the base case `m = 9` -/

section Val

local notation "R3" => (ZMod 3)[X]

/-- The ideal `(πⁿ)` of `𝔽₃[π]`. -/
abbrev z3_J (n : ℕ) : Ideal R3 := Ideal.span {X ^ n}

lemma z3_J_mem {n : ℕ} {f : R3} : f ∈ z3_J n ↔ X ^ n ∣ f := Ideal.mem_span_singleton

lemma z3_J_mul (m n : ℕ) : z3_J m * z3_J n = z3_J (m + n) := by
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add]

lemma z3_J_anti {m n : ℕ} (h : m ≤ n) : z3_J n ≤ z3_J m :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X h)

lemma z3_J_mul_le {m n k : ℕ} (h : k ≤ m + n) : z3_J m * z3_J n ≤ z3_J k :=
  (z3_J_mul m n).le.trans (z3_J_anti h)

lemma z3_J_mul_mem {m n k : ℕ} {f g : R3} (hf : f ∈ z3_J m) (hg : g ∈ z3_J n)
    (h : k ≤ m + n) : f * g ∈ z3_J k :=
  z3_J_mul_le h (Ideal.mul_mem_mul hf hg)

lemma z3_J_pow (n : ℕ) : (X : R3) ^ n ∈ z3_J n := Ideal.mem_span_singleton_self _

/-- `B₁ = (1 0; 1 2)`. -/
def z3_B1 : Matrix (Fin 2) (Fin 2) R3 := !![1, 0; 1, 2]

/-- `B₂ = (1 1; 0 2)`. -/
def z3_B2 : Matrix (Fin 2) (Fin 2) R3 := !![1, 1; 0, 2]

/-- `x_m = −η_m^{−1} = −(1 + π)^{(m−1)/2}`. -/
abbrev z3_x (m : ℕ) : R3 := -(1 + X) ^ ((m - 1) / 2)

/-- The statement at level `a = c + 2`, `L = 3^{a−1}`:
`N_{3^a}(x_a; 1 + π) = −I + π^L B₁ + π^{L+1} B₂ + O(π^{L+2})`. -/
def z3_S (c : ℕ) : Prop :=
  MI (z3_J (3 ^ (c + 1) + 2)) (t3_N (1 + X : R3) (z3_x (3 ^ (c + 2))) (3 ^ (c + 2)) + 1 -
    (X ^ 3 ^ (c + 1) : R3) • z3_B1 - (X ^ (3 ^ (c + 1) + 1) : R3) • z3_B2)

set_option maxHeartbeats 4000000 in
-- four `ring` normalisations of polynomials of degree about 40
/-- The base case `m = 9`, by explicit computation. -/
lemma z3_base9 : MI (z3_J 5)
    (t3_N (1 + X : R3) (-(1 + X) ^ 4) 9 + 1 - (X ^ 3 : R3) • z3_B1 - (X ^ 4 : R3) • z3_B2) := by
  intro i j
  rw [z3_J_mem]
  fin_cases i <;> fin_cases j <;> simp only [t3_N, t3_P] <;>
    simp only [add_zero, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, Fin.isValue,
      Fin.mk_one, Fin.zero_eta, Matrix.smul_empty, mul_neg, mul_one, mul_zero, Nat.reduceAdd, ne_eq,
      neg_mul, neg_neg, not_false_eq_true, one_ne_zero, pow_one, pow_zero, smul_cons, smul_eq_mul,
      smul_of, sub_zero, z3_B1, z3_B2, zero_add, zero_ne_one, Matrix.sub_apply, Matrix.add_apply,
      of_apply, one_apply_eq, one_apply_ne]
  · refine ⟨
      X ^ 31 + 37 * X ^ 30 + 666 * X ^ 29 + 7770 * X ^ 28 + 66045 * X ^ 27 + 435896 * X ^ 26 +
      2324751 * X ^ 25 + 10294945 * X ^ 24 + 38602594 * X ^ 23 + 124363135 * X ^ 22 +
      348096861 * X ^ 21 + 853912017 * X ^ 20 + 1848353832 * X ^ 19 + 3549180196 * X ^ 18 +
      6070576001 * X ^ 17 + 9277590247 * X ^ 16 + 12696924372 * X ^ 15 + 15581794655 * X ^ 14 +
      17157261500 * X ^ 13 + 16947427398 * X ^ 12 + 15001653489 * X ^ 11 +
      11877135866 * X ^ 10 + 8385336445 * X ^ 9 + 5256633018 * X ^ 8 + 2908752363 * X ^ 7 +
      1409296576 * X ^ 6 + 591200379 * X ^ 5 + 211350448 * X ^ 4 + 62880585 * X ^ 3 +
      14981751 * X ^ 2 + 2657207 * X + 289050, ?_⟩
    linear_combination (418 * X ^ 4 - 1817 * X ^ 3 - 280 * X ^ 2 - 17 * X) * z3_h3R
  · refine ⟨
      -X ^ 35 - 40 * X ^ 34 - 780 * X ^ 33 - 9880 * X ^ 32 - 91390 * X ^ 31 - 658008 * X ^ 30 -
      3838379 * X ^ 29 - 18643525 * X ^ 28 - 76904089 * X ^ 27 - 273432302 * X ^ 26 -
      847607640 * X ^ 25 - 2311471353 * X ^ 24 - 5585189430 * X ^ 23 - 12026261460 * X ^ 22 -
      23182290541 * X ^ 21 - 40150493358 * X ^ 20 - 62654784232 * X ^ 19 -
      88277203000 * X ^ 18 - 112455400891 * X ^ 17 - 129618846597 * X ^ 16 -
      135187552181 * X ^ 15 - 127495394619 * X ^ 14 - 108565462320 * X ^ 13 -
      83262462833 * X ^ 12 - 57298556234 * X ^ 11 - 35189703825 * X ^ 10 -
      19135343974 * X ^ 9 - 9104964175 * X ^ 8 - 3720368028 * X ^ 7 - 1262586170 * X ^ 6 -
      330929169 * X ^ 5 - 52421073 * X ^ 4 + 4247135 * X ^ 3 + 6537185 * X ^ 2 + 2623677 * X +
      672251, ?_⟩
    linear_combination (39541 * X ^ 4 + 4617 * X ^ 3 + 313 * X ^ 2 + 9 * X) * z3_h3R
  · refine ⟨
      X ^ 27 + 32 * X ^ 26 + 496 * X ^ 25 + 4960 * X ^ 24 + 35960 * X ^ 23 + 201375 * X ^ 22 +
      906164 * X ^ 21 + 3365477 * X ^ 20 + 10514998 * X ^ 19 + 28028000 * X ^ 18 +
      64411361 * X ^ 17 + 128632813 * X ^ 16 + 224543275 * X ^ 15 + 344037078 * X ^ 14 +
      463880176 * X ^ 13 + 551073663 * X ^ 12 + 576594749 * X ^ 11 + 530276070 * X ^ 10 +
      426870118 * X ^ 9 + 298661237 * X ^ 8 + 179530064 * X ^ 7 + 90939626 * X ^ 6 +
      37452612 * X ^ 5 + 11566138 * X ^ 4 + 1994706 * X ^ 3 - 324201 * X ^ 2 - 404551 * X -
      169470, ?_⟩
    linear_combination (-14630 * X ^ 4 - 2397 * X ^ 3 - 218 * X ^ 2 - 8 * X) * z3_h3R
  · refine ⟨
      X ^ 26 + 32 * X ^ 25 + 496 * X ^ 24 + 4960 * X ^ 23 + 35959 * X ^ 22 + 201348 * X ^ 21 +
      905814 * X ^ 20 + 3362579 * X ^ 19 + 10497800 * X ^ 18 + 27950219 * X ^ 17 +
      64133177 * X ^ 16 + 127827537 * X ^ 15 + 222629835 * X ^ 14 + 340280765 * X ^ 13 +
      457798332 * X ^ 12 + 543067176 * X ^ 11 + 568375502 * X ^ 10 + 524537822 * X ^ 9 +
      426086350 * X ^ 8 + 303673722 * X ^ 7 + 188965061 * X ^ 6 + 101944974 * X ^ 5 +
      47212825 * X ^ 4 + 18509745 * X ^ 3 + 6020859 * X ^ 2 + 1576623 * X + 316527, ?_⟩
    linear_combination (14834 * X ^ 4 + 1163 * X ^ 3 + X ^ 2 - 7 * X) * z3_h3R

lemma z3_S_zero : z3_S 0 := by
  have h := z3_base9
  simp only [z3_S, zero_add, pow_one]
  norm_num [z3_x]
  exact h


lemma z3_frob3 (c : ℕ) : (1 + X : R3) ^ 3 ^ c = 1 + X ^ 3 ^ c := by
  rw [add_pow_char_pow, one_pow]

lemma z3_dvd_pow_sub_one (Y : R3) (k : ℕ) : Y ∣ (1 + Y) ^ k - 1 := by
  have h := sub_dvd_pow_sub_pow (1 + Y) 1 k
  rwa [one_pow, add_sub_cancel_left] at h

/-- `τ₀ = tr N_L(x_L; 1 + π) − 1 = −π^{2L/3} + O(π^{2L/3+2})` for `L = 3^{c+2}`. -/
lemma z3_tau0 (c : ℕ) :
    (t3_N (1 + X : R3) (z3_x (3 ^ (c + 2))) (3 ^ (c + 2))).trace - 1 + X ^ (2 * 3 ^ (c + 1)) ∈
      z3_J (2 * 3 ^ (c + 1) + 2) := by
  set i := 3 ^ (c + 1) with hidef
  have hc1 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hi : i = 3 * 3 ^ c := by rw [hidef, pow_succ]; ring
  have hL : 3 ^ (c + 2) = 9 * 3 ^ c := by rw [pow_add]; ring
  have hodd : Odd (3 ^ (c + 2)) := Odd.pow (by decide)
  rw [z3_trace _ _ hodd]
  have hj0 : i - 1 ∈ range ((3 ^ (c + 2) - 1) / 2) := mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hj0, add_right_comm]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj ↦ ?_)
  swap
  · obtain ⟨hj1, hj⟩ := mem_erase.1 hj
    have hj := mem_range.1 hj
    obtain ⟨v, i0, hi0, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j + 1) (by omega) 3
      (by norm_num)
    have hvc : v ≤ c := by
      by_contra hv
      have hd : i ∣ j + 1 := hn ▸ (pow_dvd_pow 3 (by omega : c + 1 ≤ v)).mul_right i0
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hk1 : k ≠ 1 := by rintro rfl; omega
      have : i * 2 ≤ i * k := Nat.mul_le_mul_left _ (by omega)
      omega
    have h3v : 3 ^ v ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) hvc
    have hdv := z3_ti_dvd (p := 3) (a := c + 2) hi0 (by rw [← hn]; omega) (by rw [← hn]; omega)
      (by omega)
    rw [← hn] at hdv
    refine Ideal.mul_mem_left _ _ (z3_J_mem.2 ((pow_dvd_pow X ?_).trans hdv))
    omega
  · rw [show i - 1 + 1 = i by omega]
    set d := (3 ^ (c + 2) - 1) / 2
    have hqi : (1 + X : R3) ^ i = 1 + X ^ i := z3_frob3 _
    have hqL : (1 + X : R3) ^ 3 ^ (c + 2) = 1 + X ^ i * X ^ (2 * i) := by
      rw [z3_frob3, ← pow_add]; congr 2; omega
    -- `t_i = π^{2i} W`
    have key := zf_ti_mul (1 + X : R3) (m := 3 ^ (c + 2)) (i := i) (by omega) (by omega)
    rw [hqi, hqL, show 3 ^ (c + 2) - 1 - i = 2 * 3 ^ (c + 1) - 1 by omega] at key
    set W := (1 + X : R3) ^ (i ^ 2 - i) * qChoose (1 + X) (2 * 3 ^ (c + 1) - 1) (i - 1)
    have ht : zf_ti (3 ^ (c + 2)) i (1 + X : R3) = X ^ (2 * i) * W := by
      refine mul_right_cancel₀ (b := -X ^ i) (neg_ne_zero.2 (pow_ne_zero _ X_ne_zero)) ?_
      linear_combination key
    rw [ht]
    have hW : (1 + X : R3) ^ (i ^ 2 - i) = (1 + X ^ i) ^ (i - 1) := by
      rw [show i ^ 2 - i = i * (i - 1) by rw [sq, Nat.mul_sub_one], pow_mul, hqi]
    have hx : (z3_x (3 ^ (c + 2))) ^ i = -(1 + X ^ i) ^ d := by
      rw [z3_x, Odd.neg_pow (Odd.pow (by decide)), ← pow_mul, mul_comm, pow_mul, hqi]
    rw [hx, show W = (1 + X ^ i) ^ (i - 1) * qChoose (1 + X) (2 * 3 ^ (c + 1) - 1) (i - 1) by
      rw [← hW]]
    set A := (1 + X ^ i : R3) ^ d
    set B := (1 + X ^ i : R3) ^ (i - 1)
    set P := qChoose (1 + X : R3) (2 * 3 ^ (c + 1) - 1) (i - 1)
    have hA := z3_dvd_pow_sub_one (X ^ i : R3) d
    have hB := z3_dvd_pow_sub_one (X ^ i : R3) (i - 1)
    have hP := z3_qbin_one c
    have h2i : (X : R3) ^ 2 ∣ X ^ i := pow_dvd_pow X (by omega)
    have e : -A * (X ^ (2 * i) * (B * P)) + X ^ (2 * i) =
        X ^ (2 * i) * (-((A - 1) * (B * P)) - (B - 1) * P - (P - 1)) := by ring
    rw [e, z3_J_mem, pow_add]
    refine mul_dvd_mul_left _ (dvd_sub (dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right (h2i.trans hA) _))
      (Dvd.dvd.mul_right (h2i.trans hB) _)) hP)

/-- `det N_L(x_L; 1 + π) ≡ 1 (mod π^L)`. -/
lemma z3_det0 (c : ℕ) :
    (t3_N (1 + X : R3) (z3_x (3 ^ (c + 2))) (3 ^ (c + 2))).det - 1 ∈ z3_J (3 ^ (c + 2)) := by
  obtain ⟨d, hd⟩ : Odd (3 ^ (c + 2)) := Odd.pow (by decide)
  rw [z3_det, z3_J_mem, z3_x, neg_neg, hd, show (2 * d + 1 - 1) / 2 = d by omega,
    show (2 * d + 1) * (2 * d + 1 - 1) / 2 = (2 * d + 1) * d by
      rw [Nat.add_sub_cancel, show (2 * d + 1) * (2 * d) = 2 * ((2 * d + 1) * d) by ring,
        Nat.mul_div_cancel_left _ two_pos], ← pow_mul, ← pow_add,
    show d * (2 * d + 1) + (2 * d + 1) * d = (2 * d + 1) * (2 * d) by ring, pow_mul, ← hd,
    z3_frob3]
  exact z3_dvd_pow_sub_one _ _

/-- Three factors `E − 1 + D_k`: the product is `(E − 1)³ + D₁ + D₂ + D₃` up to terms with two
small factors. -/
lemma z3_prod3D {R : Type*} [CommRing R] {I J K : Ideal R} (hIJ : I * J ≤ K) (hJI : J * I ≤ K)
    (hJJ : J * J ≤ K) {E D1 D2 D3 : Matrix (Fin 2) (Fin 2) R} (hE : MI I E) (h1 : MI J D1)
    (h2 : MI J D2) (h3 : MI J D3) :
    MI K ((E - 1 + D3) * (E - 1 + D2) * (E - 1 + D1) - (E - 1) ^ 3 - (D1 + D2 + D3)) := by
  have e : (E - 1 + D3) * (E - 1 + D2) * (E - 1 + D1) - (E - 1) ^ 3 - (D1 + D2 + D3) =
      D3 * (E * (E - 2 + D1)) - D3 * D1 + D3 * (D2 * (E - 1 + D1)) +
      (E * D2 * (E - 1 + D1) - D2 * E - D2 * D1) + E * (E - 2) * D1 := by noncomm_ring
  rw [e]
  refine MI_add (MI_add (MI_add (MI_sub ?_ ?_) ?_) (MI_sub (MI_sub ?_ ?_) ?_)) ?_
  · exact MI_mul hJI h3 (MI_mul_right _ hE)
  · exact MI_mul hJJ h3 h1
  · exact MI_mul hJJ h3 (MI_mul_right _ h2)
  · exact MI_mul_right _ (MI_mul hIJ hE h2)
  · exact MI_mul hJI h2 hE
  · exact MI_mul hJJ h2 h1
  · exact MI_mul hIJ (MI_mul_right _ hE) h1

lemma z3_N_entry {R : Type*} [CommRing R] (q y : R) (L : ℕ) (a b : Fin 2) :
    (t3_N q y L) a b = ((t3_N (C q) X L) a b).eval y := by
  have h := t3_N_map (evalRingHom y) (C q) X L
  rw [coe_evalRingHom, eval_C, eval_X] at h
  rw [← h, Matrix.map_apply]

/-- The inductive step of the valuation clause. -/
lemma z3_step (c : ℕ) (ih : z3_S c) : z3_S (c + 1) := by
  set i := 3 ^ (c + 1) with hidef
  set Lb := 3 ^ (c + 2) with hLbdef
  have hc1 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hi : i = 3 * 3 ^ c := by rw [hidef, pow_succ]; ring
  have hLb : Lb = 3 * i := by rw [hLbdef, hidef, pow_succ 3 (c + 1)]; ring
  have hLn : 3 ^ (c + 1 + 2) = 3 * Lb := by rw [hLbdef, ← pow_succ']
  unfold z3_S
  rw [show 3 ^ (c + 1 + 1) = Lb from rfl, hLn]
  set q : R3 := 1 + X with hqdef
  set x0 := z3_x Lb with hx0
  set y : R3 := X ^ Lb with hy
  have hqL : q ^ Lb = 1 + y := z3_frob3 _
  have hxn : z3_x (3 * Lb) = x0 * q ^ Lb := by
    rw [z3_x, hx0, z3_x, hqdef, neg_mul, ← pow_add]; congr 2; omega
  set M0 := t3_N q x0 Lb with hM0
  set E := M0 + 1 with hE
  set G : ℕ → Matrix (Fin 2) (Fin 2) R3 := fun k ↦ t3_N q (x0 * q ^ (Lb * k)) Lb with hGdef
  set D : ℕ → Matrix (Fin 2) (Fin 2) R3 := fun k ↦ G k - M0 with hDdef
  have hblk : t3_N q (z3_x (3 * Lb)) (3 * Lb) = G 3 * G 2 * G 1 := by
    rw [hxn, show 3 * Lb = (Lb + Lb) + Lb by ring, t3_N_add, t3_N_add, ← mul_assoc]
    simp only [hGdef]
    rw [show x0 * q ^ Lb * q ^ (Lb + Lb) = x0 * q ^ (Lb * 3) by ring,
      show x0 * q ^ Lb * q ^ Lb = x0 * q ^ (Lb * 2) by ring, mul_one]
  have hGq : ∀ k, x0 * q ^ (Lb * k) = x0 + x0 * ((1 + y) ^ k - 1) := fun k ↦ by
    rw [pow_mul, hqL]; ring
  have hD : ∀ k, MI (z3_J Lb) (D k) := fun k a b ↦ by
    simp only [hDdef, hGdef, hM0, Matrix.sub_apply, z3_N_entry q _ Lb a b]
    rw [z3_J_mem]
    refine dvd_trans ?_ (sub_dvd_eval_sub _ _ _)
    rw [hGq, add_sub_cancel_left]
    exact Dvd.dvd.mul_left (z3_dvd_pow_sub_one y k) _
  have hSum : MI (z3_J (2 * Lb)) (D 1 + D 2 + D 3) := fun a b ↦ by
    simp only [hDdef, hGdef, hM0, Matrix.add_apply, Matrix.sub_apply, z3_N_entry q _ Lb a b, hGq]
    set f := (t3_N (C q) X Lb) a b
    obtain ⟨k1, e1⟩ := binomExpansion f x0 (x0 * ((1 + y) ^ 1 - 1))
    obtain ⟨k2, e2⟩ := binomExpansion f x0 (x0 * ((1 + y) ^ 2 - 1))
    obtain ⟨k3, e3⟩ := binomExpansion f x0 (x0 * ((1 + y) ^ 3 - 1))
    rw [e1, e2, e3, z3_J_mem, mul_comm 2 Lb, pow_mul]
    refine ⟨(f.derivative.eval x0) * x0 * (4 + y) +
      x0 ^ 2 * (k1 + k2 * (2 + y) ^ 2 + k3 * (3 + 3 * y + y ^ 2) ^ 2), ?_⟩
    rw [← hy]
    linear_combination (2 * f.derivative.eval x0 * x0 * y) * z3_h3R
  have hR : MI (z3_J (i + 2)) (E - (X ^ i : R3) • z3_B1 - (X ^ (i + 1) : R3) • z3_B2) := ih
  have hEw : MI (z3_J i) E := by
    have e : E = (E - (X ^ i : R3) • z3_B1 - (X ^ (i + 1) : R3) • z3_B2) +
        (X ^ i : R3) • z3_B1 + (X ^ (i + 1) : R3) • z3_B2 := by abel
    rw [e]
    exact MI_add (MI_add (MI_mono (z3_J_anti (by omega)) hR) (MI_smul_of_mem (z3_J_pow i) _))
      (MI_smul_of_mem (z3_J_anti (Nat.le_succ i) (z3_J_pow (i + 1))) _)
  have hGE : ∀ k, E - 1 + D k = G k := fun k ↦ by simp only [hDdef, hE]; abel
  have hprod := z3_prod3D (z3_J_mul_le (by omega : Lb + 2 ≤ i + Lb))
    (z3_J_mul_le (by omega : Lb + 2 ≤ Lb + i)) (z3_J_mul_le (by omega : Lb + 2 ≤ Lb + Lb))
    hEw (hD 1) (hD 2) (hD 3)
  rw [hGE, hGE, hGE] at hprod
  -- trace and determinant
  set τ := E.trace with hτdef
  set δ := E.det with hδdef
  have hE1 : E = M0 + (1 : R3) • 1 := by rw [hE, one_smul]
  have htr := z3_tau0 c
  have hdt := z3_det0 c
  have hτ1 : τ + X ^ (2 * i) ∈ z3_J (2 * i + 2) := by
    have e : τ + X ^ (2 * i) = (M0.trace - 1 + X ^ (2 * i)) + 3 := by
      rw [hτdef, hE1, z3_trace_add_smul_one]; ring
    rw [e, z3_h3R, add_zero]; exact htr
  have hδ1 : δ + X ^ (2 * i) ∈ z3_J (2 * i + 2) := by
    have e : δ + X ^ (2 * i) = (M0.det - 1) + (M0.trace - 1 + X ^ (2 * i)) + 3 := by
      rw [hδdef, hE1, z3_det_add_smul_one]; ring
    rw [e, z3_h3R, add_zero]
    exact Ideal.add_mem _ (z3_J_anti (by omega) hdt) htr
  have hτ : τ ∈ z3_J (2 * i) := by
    have := Ideal.sub_mem _ (z3_J_anti (Nat.le_add_right _ 2) hτ1) (z3_J_pow (2 * i))
    rwa [add_sub_cancel_right] at this
  have hδ : δ ∈ z3_J (2 * i) := by
    have := Ideal.sub_mem _ (z3_J_anti (Nat.le_add_right _ 2) hδ1) (z3_J_pow (2 * i))
    rwa [add_sub_cancel_right] at this
  have hM3 : (E - 1) ^ 3 = E ^ 3 - 1 := by
    rw [sub_pow_char_of_commute 3 (Commute.one_right _), one_pow]
  have hXL : y = X ^ (2 * i) * X ^ i := by rw [hy, ← pow_add]; congr 1; omega
  have hXL1 : (X : R3) ^ (Lb + 1) = X ^ (2 * i) * X ^ (i + 1) := by
    rw [← pow_add]; congr 1; omega
  have key : t3_N q (z3_x (3 * Lb)) (3 * Lb) + 1 - y • z3_B1 -
      (X ^ (Lb + 1) : R3) • z3_B2 =
      (G 3 * G 2 * G 1 - (E - 1) ^ 3 - (D 1 + D 2 + D 3)) + (D 1 + D 2 + D 3) +
      (τ ^ 2 - (δ + X ^ (2 * i))) • E +
      (X ^ (2 * i) : R3) • (E - (X ^ i : R3) • z3_B1 - (X ^ (i + 1) : R3) • z3_B2) -
      (τ * δ) • 1 := by
    rw [hblk, hM3, z3_cube E, ← hτdef, ← hδdef, hXL, hXL1, mul_smul, mul_smul]
    module
  rw [key]
  refine MI_sub (MI_add (MI_add (MI_add hprod (MI_mono (z3_J_anti (by omega)) hSum)) ?_) ?_) ?_
  · refine MI_smul (z3_J_mul_le (by omega : Lb + 2 ≤ (2 * i + 2) + i)) ?_ hEw
    exact Ideal.sub_mem _ (by rw [sq]; exact z3_J_mul_mem hτ hτ (by omega)) hδ1
  · exact MI_smul (z3_J_mul_le (by omega : Lb + 2 ≤ 2 * i + (i + 2))) (z3_J_pow _) hR
  · exact MI_smul_of_mem (z3_J_mul_mem hτ hδ (by omega)) _

lemma z3_S_all (c : ℕ) : z3_S c := by
  induction c with
  | zero => exact z3_S_zero
  | succ c ih => exact z3_step c ih

/-- `Q_{3^a}(−1; 1 + π) = π^{L+1} w` with `w(0) = −1` in `𝔽₃[π]` (`a = c + 2`, `L = 3^{c+1}`). -/
lemma z3_Qm1 (c : ℕ) : ∃ w : R3,
    (zf_Q (3 ^ (c + 2)) (1 + X : R3)).eval (-1) = X ^ (3 ^ (c + 1) + 1) * w ∧ w.eval 0 = -1 := by
  set i := 3 ^ (c + 1)
  set m := 3 ^ (c + 2)
  have hodd : Odd m := Odd.pow (by decide)
  set d := (m - 1) / 2
  set Q := (zf_Q m (1 + X : R3)).eval (-1)
  have h := z3_S_all c 0 1
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, z3_B1, z3_B2,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    smul_eq_mul, mul_zero, mul_one, add_zero, sub_zero] at h
  have hT := z3_T_Q hodd (1 + X : R3) (-1)
  have hx : z3_x m = (1 + X) ^ d * (-1) := by rw [z3_x]; ring
  have hN : (t3_N (1 + X : R3) (z3_x m) m) 0 1 = (1 + X) ^ d * (-1) * Q := by
    rw [hx, ← hT]; simp [t3_N, d]
  rw [hN, z3_J_mem] at h
  obtain ⟨r, hr⟩ := h
  have hXq : ¬ (X : R3) ∣ (1 + X) ^ d := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp
  have hdvd : X ^ (i + 1) ∣ (1 + X : R3) ^ d * Q :=
    ⟨-1 - X * r, by linear_combination (-1 : R3) * hr⟩
  obtain ⟨w, hw⟩ := prime_X.pow_dvd_of_dvd_mul_left _ hXq hdvd
  refine ⟨w, hw, ?_⟩
  have e : (1 + X : R3) ^ d * w = -1 - X * r := by
    refine mul_left_cancel₀ (pow_ne_zero (i + 1) (X_ne_zero (R := ZMod 3))) ?_
    rw [← mul_assoc, mul_comm (X ^ (i + 1)), mul_assoc, ← hw]
    linear_combination (-1 : R3) * hr
  have := congrArg (eval 0) e
  simpa using this

end Val

section Transfer

local notation "𝒪" => integralClosure ℤ ℂ

/-- An integer polynomial vanishing mod `p` is divisible by `p`. -/
lemma z3_dvd_of_map_eq_zero {p : ℕ} {f : ℤ[X]} (h : f.map (Int.castRingHom (ZMod p)) = 0) :
    C (p : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  have := congrArg (fun g : (ZMod p)[X] ↦ g.coeff n) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

lemma z3_prod_factor {s : Finset ℂ} {a : ℂ} {f : ℂ → ℂ}
    (h : ∀ μ ∈ s, ∃ c, IsIntegral ℤ c ∧ f μ = a * c) :
    ∃ c, IsIntegral ℤ c ∧ ∏ μ ∈ s, f μ = a ^ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, isIntegral_one, by simp⟩
  | insert b s hb ih =>
    obtain ⟨c, hc, e⟩ := ih fun μ hμ ↦ h μ (mem_insert_of_mem hμ)
    obtain ⟨c', hc', e'⟩ := h b (mem_insert_self b s)
    refine ⟨c' * c, hc'.mul hc, ?_⟩
    rw [prod_insert hb, card_insert_of_notMem hb, e, e']
    ring

/-- `(ζ − 1)^{φ(p^{k+1})} ∣ p` among algebraic integers, for `ζ` a primitive `p^{k+1}`-th root of
unity. -/
lemma z3_pi_pow_dvd {p : ℕ} [hp : Fact p.Prime] (k : ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ (p : ℂ) = (ζ - 1) ^ (p ^ k * (p - 1)) * c := by
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have h1 := cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have h2 := eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) k
  rw [h1, eval_prod] at h2
  simp only [eval_sub, eval_X, eval_C] at h2
  have hζi : IsIntegral ℤ ζ := zf_root_int hpos hζ.pow_eq_one
  obtain ⟨c, hc, e⟩ := z3_prod_factor (s := primitiveRoots (p ^ (k + 1)) ℂ) (a := ζ - 1)
    (f := fun μ ↦ 1 - μ) fun μ hμ ↦ by
      have hμ' := (mem_primitiveRoots hpos).1 hμ
      obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ'.pow_eq_one
      refine ⟨-∑ l ∈ range j, ζ ^ l, (IsIntegral.sum _ fun l _ ↦ hζi.pow l).neg, ?_⟩
      have := geom_sum_mul ζ j
      linear_combination this
  refine ⟨c, hc, ?_⟩
  rw [← h2, e, hζ.card_primitiveRoots, Nat.totient_prime_pow_succ hp.out]

lemma z3_eval_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R[X]) (x : R) :
    f (P.eval x) = (P.map f).eval (f x) := by rw [eval_map, eval₂_at_apply]

/-- An integer polynomial at an algebraic integer is an algebraic integer. -/
lemma z3_int_eval {x : ℂ} (hx : IsIntegral ℤ x) (f : ℤ[X]) :
    IsIntegral ℤ (eval₂ (Int.castRingHom ℂ) x f) := by
  have h : eval₂ (Int.castRingHom ℂ) x f = ((aeval (⟨x, hx⟩ : 𝒪) f : 𝒪) : ℂ) := by
    rw [aeval_subalgebra_coe, aeval_def, algebraMap_int_eq]
  rw [h]
  exact (aeval (⟨x, hx⟩ : 𝒪) f).2

/-- **Lemma P335 (1)**, the valuation at `u = −1` over `ℂ`: for `a ≥ 2` and `ζ` a primitive
`3^a`-th root of unity, `Q_{3^a}(−1; ζ) = (ζ − 1)^{3^{a−1}+1} w` with `w` an algebraic integer
outside every prime above `3`. -/
theorem z3_val_C {a : ℕ} (ha : 2 ≤ a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 ^ a)) :
    ∃ w : ℂ, IsIntegral ℤ w ∧ (zf_Q (3 ^ a) ζ).eval (-1) = (ζ - 1) ^ (3 ^ (a - 1) + 1) * w ∧
      ∀ 𝔓 : Ideal 𝒪, 𝔓.IsPrime → zf_inP 𝔓 3 → ¬ zf_inP 𝔓 w := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  rw [show c + 2 - 1 = c + 1 by omega]
  set L := 3 ^ (c + 1) with hLdef
  have hc1 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have hL : L = 3 * 3 ^ c := by rw [hLdef, pow_succ]; ring
  obtain ⟨wb, hwb, hwb0⟩ := z3_Qm1 c
  set Qz := (zf_Q (3 ^ (c + 2)) (1 + X : ℤ[X])).eval (-1) with hQz
  have hρ : Qz.map (Int.castRingHom (ZMod 3)) =
      (zf_Q (3 ^ (c + 2)) (1 + X : (ZMod 3)[X])).eval (-1) := by
    rw [← coe_mapRingHom, hQz, z3_eval_hom, zf_Q_map]; simp
  obtain ⟨wt, hwt⟩ := map_surjective (Int.castRingHom (ZMod 3)) (ZMod.intCast_surjective) wb
  obtain ⟨r, hr⟩ := z3_dvd_of_map_eq_zero (p := 3) (f := Qz - X ^ (L + 1) * wt) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, hwt, hρ, hwb,
      sub_self])
  have h30 : (3 : ℤ) ∣ wt.eval 0 + 1 := by
    have := congrArg (eval 0) hwt
    rw [eval_map, eval₂_at_zero, hwb0] at this
    have h : ((wt.eval 0 + 1 : ℤ) : ZMod 3) = 0 := by
      rw [← coeff_zero_eq_eval_zero]; push_cast; rw [← eq_intCast (Int.castRingHom (ZMod 3)), this]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h
  obtain ⟨t, ht⟩ := h30
  set π := ζ - 1
  have hζi : IsIntegral ℤ ζ := zf_root_int (pow_pos (by norm_num) _) hζ.pow_eq_one
  have hπi : IsIntegral ℤ π := hζi.sub isIntegral_one
  set g : ℤ[X] →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) π
  have hg : g Qz = (zf_Q (3 ^ (c + 2)) ζ).eval (-1) := by
    rw [hQz, z3_eval_hom, zf_Q_map]; simp [g, π]
  have hgi : ∀ f, IsIntegral ℤ (g f) := fun f ↦ z3_int_eval hπi f
  obtain ⟨c3, hc3, e3⟩ := z3_pi_pow_dvd (p := 3) (c + 1) hζ
  rw [show 3 ^ (c + 1) * (3 - 1) = (L + 1) + (L - 1) by omega] at e3
  set w := g wt + π ^ (L - 1) * c3 * g r
  refine ⟨w, (hgi wt).add ((hπi.pow _).mul hc3 |>.mul (hgi r)), ?_, ?_⟩
  · have hQ : Qz = X ^ (L + 1) * wt + 3 * r := by
      rw [show (3 : ℤ[X]) = C ((3 : ℕ) : ℤ) by simp, ← hr]; ring
    have e3' : (3 : ℂ) = π ^ (L + 1) * (π ^ (L - 1) * c3) := by
      rw [← mul_assoc, ← pow_add]; exact_mod_cast e3
    rw [← hg, hQ]
    simp only [map_add, map_mul, map_pow, map_ofNat, w]
    simp only [g, coe_eval₂RingHom, eval₂_X]
    linear_combination (eval₂ (Int.castRingHom ℂ) π r) * e3'
  · intro 𝔓 _ h3P hw
    have hπP : zf_inP 𝔓 π := by
      have := zf_C1 (𝔓 := 𝔓) Nat.prime_three (by exact_mod_cast h3P) (c + 2) hζ.pow_eq_one
      exact zf_inP_congr (zf_inP_neg this) (by ring)
    obtain ⟨s, hs⟩ := X_dvd_sub_C (p := wt)
    have hgs : g wt - ((wt.coeff 0 : ℤ) : ℂ) = π * g s := by
      have := congrArg g hs
      rw [map_sub, map_mul, show g (C (wt.coeff 0)) = ((wt.coeff 0 : ℤ) : ℂ) by simp [g]] at this
      simpa [g] using this
    have hL2 : π ^ (L - 1) = π * π ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
    have ht' : ((wt.coeff 0 : ℤ) : ℂ) = 3 * t - 1 := by
      rw [coeff_zero_eq_eval_zero, show wt.eval 0 = 3 * t - 1 by linarith]; push_cast; ring
    have e : (1 : ℂ) = (π * g s) + 3 * t + π * (π ^ (L - 2) * c3 * g r) - w := by
      simp only [w]
      linear_combination hgs + ht' + (c3 * g r) * hL2
    apply zf_inP_one (𝔓 := 𝔓)
    rw [e]
    refine zf_inP_sub (zf_inP_add (zf_inP_add (zf_inP_mul_right (hgi s) hπP) ?_)
      (zf_inP_mul_right (((hπi.pow _).mul hc3).mul (hgi r)) hπP)) hw
    exact zf_inP_mul_right isIntegral_algebraMap (by exact_mod_cast h3P)

/-- `Q_{3^a}(−1; ζ) ≠ 0` for `a ≥ 2`. -/
lemma z3_Qm1_ne {a : ℕ} (ha : 2 ≤ a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 ^ a)) :
    (zf_Q (3 ^ a) ζ).eval (-1) ≠ 0 := by
  obtain ⟨w, -, hw, hP⟩ := z3_val_C ha hζ
  obtain ⟨𝔓, h𝔓, h3⟩ := zf_exists_P Nat.prime_three
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hP 𝔓 h𝔓 (by exact_mod_cast h3) zf_inP_zero
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (by
    have : 3 ^ 2 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega))
  rw [hw]
  exact mul_ne_zero (pow_ne_zero _ hζ1) hw0

/-- **Lemma P335** (v246). (1) For `p = 3`, in `𝔽₃[π][s]` with `wt s = 2`, `wt π = 3`,
`J₃ = (−1 −1; 1 1)` and `a ≥ 1`:
`N_{3^a}(−1 + s; 1 + π) = −I + s(s³ + π²)^{(3^{a−1}−1)/2} J₃ + O(wt > 3^a − 1)` and
`Q_{3^a}(−1 + t; 1 + π) = t(t³ + π²)^{(3^{a−1}−1)/2} + O(wt > 3^a − 1)`; for `a ≥ 2`, with
`L = 3^{a−1}`, at `x = −η_a^{−1} = −(1 + π)^{(3^a−1)/2}` in `𝔽₃[π]`:
`N_{3^a}(−η_a^{−1}; 1 + π) = −I + π^L (1 0; 1 2) + π^{L+1} (1 1; 0 2) + O(π^{L+2})`, so
`v_π(Q_{3^a}(−1; ζ)) = L + 1 < 2L = φ(3^a)` and `Q_{3^a}(−1; ζ) ≠ 0`.
(2) For `p = 5`, in `𝔽₅[π][s]` with `wt s = 4`, `wt π = 5`, `J₅ = (3 1; 1 2)` and `a ≥ 1`:
`N_{5^a}(1 + s; 1 + π) = 3I + s²(s⁵ + π⁴)^{(5^{a−1}−1)/2} J₅ + O(wt > 2·5^a − 2)` and
`Q_{5^a}(1 + t; 1 + π) = t²(t⁵ + π⁴)^{(5^{a−1}−1)/2} + O(wt > 2·5^a − 2)`.

Scope: `𝔽_p[π][s]` is `(ZMod p)[X][X]` with `π = C X` and `s = t = X`; `O(wt > W)` is membership
in the ideal `wI p (p − 1) (W + 1)` spanned by the monomials `π^j s^i` of weight `> W`, entrywise
for matrices (`MI`); `O(π^{L+2})` in `𝔽₃[π] = (ZMod 3)[X]` is membership in `(X^{L+2})`. `N_m` is
`t3_N` and `Q_m` is `zf_Q`, with `q = 1 + π` as a polynomial. The valuation is stated over `ℂ`
for every primitive `3^a`-th root of unity `ζ`, `π = ζ − 1`: `Q_{3^a}(−1; ζ) = π^{L+1} w` with
`w` an algebraic integer lying in no prime ideal of the ring of algebraic integers above `3`
(there `v(π) = 1`, as `π^{φ(3^a)}` divides `3`; `zf_inP`). It also holds in `𝔽₃[π]`:
`Q_{3^a}(−1; 1 + π) = π^{L+1} w` with `w(0) = −1`.

[formalises: v246 Lemma P335] -/
theorem lemmaP335 :
    (∀ {a : ℕ}, 1 ≤ a →
      MI (wI 3 2 (3 ^ a)) (t3_N (C (1 + X) : (ZMod 3)[X][X]) (X - 1) (3 ^ a) -
        (-1 + (X * (X ^ 3 + C X ^ 2) ^ ((3 ^ (a - 1) - 1) / 2) : (ZMod 3)[X][X]) •
          (!![-1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod 3)[X][X]))) ∧
      (zf_Q (3 ^ a) (C (1 + X) : (ZMod 3)[X][X])).eval (X - 1) -
        X * (X ^ 3 + C X ^ 2) ^ ((3 ^ (a - 1) - 1) / 2) ∈ wI 3 2 (3 ^ a)) ∧
    (∀ {a : ℕ}, 2 ≤ a →
      MI (Ideal.span {(X : (ZMod 3)[X]) ^ (3 ^ (a - 1) + 2)})
        (t3_N (1 + X : (ZMod 3)[X]) (-(1 + X) ^ ((3 ^ a - 1) / 2)) (3 ^ a) -
          (-1 + (X ^ 3 ^ (a - 1) : (ZMod 3)[X]) • (!![1, 0; 1, 2] :
            Matrix (Fin 2) (Fin 2) (ZMod 3)[X]) + (X ^ (3 ^ (a - 1) + 1) : (ZMod 3)[X]) •
            (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)[X]))) ∧
      (∃ w : (ZMod 3)[X], (zf_Q (3 ^ a) (1 + X : (ZMod 3)[X])).eval (-1) =
        X ^ (3 ^ (a - 1) + 1) * w ∧ w.eval 0 = -1) ∧
      3 ^ (a - 1) + 1 < 2 * 3 ^ (a - 1) ∧
      ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (3 ^ a) →
        (∃ w : ℂ, IsIntegral ℤ w ∧ (zf_Q (3 ^ a) ζ).eval (-1) = (ζ - 1) ^ (3 ^ (a - 1) + 1) * w ∧
          ∀ 𝔓 : Ideal 𝒪, 𝔓.IsPrime → zf_inP 𝔓 3 → ¬ zf_inP 𝔓 w) ∧
        (zf_Q (3 ^ a) ζ).eval (-1) ≠ 0) ∧
    (∀ {a : ℕ}, 1 ≤ a →
      MI (wI 5 4 (2 * 5 ^ a - 1)) (t3_N (C (1 + X) : (ZMod 5)[X][X]) (X + 1) (5 ^ a) -
        ((3 : (ZMod 5)[X][X]) • 1 + (X ^ 2 * (X ^ 5 + C X ^ 4) ^ ((5 ^ (a - 1) - 1) / 2) :
          (ZMod 5)[X][X]) • (!![3, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 5)[X][X]))) ∧
      (zf_Q (5 ^ a) (C (1 + X) : (ZMod 5)[X][X])).eval (X + 1) -
        X ^ 2 * (X ^ 5 + C X ^ 4) ^ ((5 ^ (a - 1) - 1) / 2) ∈ wI 5 4 (2 * 5 ^ a - 1)) := by
  refine ⟨fun ha ↦ lemmaP335_1 ha, fun {a} ha ↦ ?_, fun ha ↦ lemmaP335_2 ha⟩
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  have hc : c + 2 - 1 = c + 1 := by omega
  have hc1 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨?_, ?_, ?_, fun hζ ↦ ⟨z3_val_C ha hζ, z3_Qm1_ne ha hζ⟩⟩
  · rw [hc]
    have e : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3)[X], M - (-1 + (X ^ 3 ^ (c + 1) : (ZMod 3)[X]) •
        (!![1, 0; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)[X]) +
        (X ^ (3 ^ (c + 1) + 1) : (ZMod 3)[X]) •
        (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)[X])) =
        M + 1 - (X ^ 3 ^ (c + 1) : (ZMod 3)[X]) • z3_B1 -
          (X ^ (3 ^ (c + 1) + 1) : (ZMod 3)[X]) • z3_B2 := fun M ↦ by
      simp only [z3_B1, z3_B2]; abel
    rw [e]
    exact z3_S_all c
  · rw [hc]; exact z3_Qm1 c
  · rw [hc, pow_succ]; omega

end Transfer

end MockTheta.Z3
