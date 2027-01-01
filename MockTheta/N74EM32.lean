module

public import MockTheta.N74ECert
import Mathlib.Tactic

/-!
# Observation M32 (a) of v147: kernel-checked certificate

`ĉ_r ≡ A_r(J) mod Q^{⌈r/2⌉−1+b_r(J+1)}` for `12 ≤ r ≤ 121` and `0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1`
(1331 cases), with `A_r(J) = 2Q^{⌈r/2⌉−1}(Q)∞Σ_{j≤J}(−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})`.

Method: all `y_n = Q^{⌊n/2⌋}ĉ_n`, `n ≤ 121`, are evaluated at `Q = 2^{490}` modulo `2^{490·1500}`
(`n74_e_histA`). For the 110 cases `J = ⌊(2r − 7)/10⌋ − 1` (even and odd `r` in two separate
checks, each forcing only the `y_n` of its parity) the kernel checks that `y_r − Q^{⌊r/2⌋}·P`
vanishes at `2^{490}` modulo `2^{490·L'}`, where
`P = 2Q^{⌈r/2⌉−1}·Σ_{|n|≤32}(−1)ⁿQ^{n(3n−1)/2}·S_r(J)`. The coefficient bound
`tl(y_r) ≤ 16^r < 2^{489}` (`n74_e_tl_y`) turns this into an identity of coefficients
(`n74_e_decode`), and the pentagonal number theorem replaces the partial sum by `(Q)∞`. The
smaller `J` follow from `Q^{b_r(J+1)} ∣ S_r(J′) − S_r(J)` (`n74_e_coeff_A_eq`).
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt
open scoped QTheory PowerSeries PowerSeries.DiscreteTopology

namespace MockTheta.N74

/-- `A_r(J) = 2·Q^{⌈r/2⌉−1}·(Q)∞·Σ_{j=0}^{J}(−1)ʲ·Q^{b_r(j)}·(1 − Q^{2j+1})` (v147 §1). -/
noncomputable def n74_e_A (r J : ℕ) : ℤ⟦X⟧ :=
  2 * PowerSeries.X ^ ((r + 1) / 2 - 1) * (PowerSeries.X; PowerSeries.X)_∞ *
    ((n74_e_S r J : ℤ[X]) : ℤ⟦X⟧)

/-! ### The bound `tl(y_n) ≤ 16ⁿ` for `n ≤ 121` -/

/-- The numerical inequality behind `tl(y_n) ≤ 16ⁿ`, as a computable check. -/
def n74_e_gchk : Bool := (List.range 122).all fun n ↦
  decide (4 ^ n + n74_e_rsum (fun m ↦ n.choose (m + 1) * 16 ^ (n - 2 * (m + 1))) (n / 2) ≤ 16 ^ n)

theorem n74_e_gchk_true : n74_e_gchk = true := by decide +kernel

lemma n74_e_hG : ∀ n ≤ 121, 4 ^ n + ∑ m ∈ range (n / 2), n.choose (m + 1) *
    16 ^ (n - 2 * (m + 1)) ≤ 16 ^ n := by
  intro n hn
  have h := n74_e_gchk_true
  simp only [n74_e_gchk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h n (by omega)
  rwa [n74_e_rsum_eq] at this

/-! ### The certificate -/

/-- `y_n` for `n ≤ 121` (in the order `y₁₂₁, …, y₀`) at `Q = 2^{490}` modulo `2^{490·1500}`. -/
def n74_e_histA : List ℕ :=
  (n74_e_st 490 (2 ^ (490 * 1500)) (fun _ _ ↦ 2 ^ (490 * 1500) - 1) 0 0 122).2.1

/-- One case `(r, J)` of Observation M32 (a) at `Q = 2^{490}`. -/
def n74_e_caseA (hist : List ℕ) (E : ℤ) (r J : ℕ) : Bool :=
  decide ((r + 1) / 2 - 1 + n74_e_b r (J + 1) + r / 2 ≤ 1500) &&
  ((((hist.getD (121 - r) 0 : ℕ) : ℤ) - 2 ^ (490 * (r / 2)) *
    (2 * 2 ^ (490 * ((r + 1) / 2 - 1)) * E * n74_e_Sv 490 r J)) %
      2 ^ (490 * ((r + 1) / 2 - 1 + n74_e_b r (J + 1) + r / 2)) == 0)

/-- The largest `J` of (a): `⌊(2r − 7)/10⌋ − 1`. -/
def n74_e_Jm (r : ℕ) : ℕ := (2 * r - 7) / 10 - 1

/-- The cases `(r, J_max(r))` for `r = s, s + 2, …, s + 108`; the smaller `J` follow
(`n74_e_S_sub_dvd`). -/
def n74_e_checkA (s : ℕ) : Bool := (List.range' s 55 2).all fun r ↦
  n74_e_caseA n74_e_histA (n74_e_pentv 490 32) r (n74_e_Jm r)

set_option maxRecDepth 100000 in
/-- The even `r`, `12 ≤ r ≤ 120` (only the even `y_n` are evaluated). -/
theorem n74_e_checkA_even : n74_e_checkA 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The odd `r`, `13 ≤ r ≤ 121` (only the odd `y_n` are evaluated). -/
theorem n74_e_checkA_odd : n74_e_checkA 13 = true := by decide +kernel

lemma n74_e_caseA_true (r : ℕ) (hr1 : 12 ≤ r) (hr2 : r ≤ 121) :
    n74_e_caseA n74_e_histA (n74_e_pentv 490 32) r (n74_e_Jm r) = true := by
  have he := n74_e_checkA_even
  have ho := n74_e_checkA_odd
  simp only [n74_e_checkA, List.all_eq_true, List.mem_range'] at he ho
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact he r ⟨t - 6, by omega, by omega⟩
  · exact ho r ⟨t - 6, by omega, by omega⟩

/-! ### The smaller `J` -/

lemma n74_e_b_succ_ge {r j : ℕ} (h : 10 * (j + 1) + 7 ≤ 2 * r) :
    n74_e_b r j ≤ n74_e_b r (j + 1) := by
  unfold n74_e_b
  have e1 : (j + 1) * r = j * r + r := by ring
  have e2 : 5 * (j + 1) ^ 2 + 7 * (j + 1) = 5 * j ^ 2 + 7 * j + (10 * j + 12) := by ring
  have h3 : 5 * j ^ 2 + 7 * j ≤ 2 * (j * r) := by nlinarith
  rw [e1, e2]
  generalize j * r = u at h3 ⊢
  generalize j ^ 2 = v at h3 ⊢
  omega

lemma n74_e_b_mono {r j j' : ℕ} (hj : j ≤ j') (h : 10 * j' + 7 ≤ 2 * r) :
    n74_e_b r j ≤ n74_e_b r j' := by
  induction j', hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (n74_e_b_succ_ge h)

/-- The terms `j > J` of `S_r(J')` are divisible by `Q^{b_r(J+1)}`. -/
lemma n74_e_S_sub_dvd {r J J' : ℕ} (hJ : J ≤ J') (h : 10 * J' + 7 ≤ 2 * r) :
    X ^ n74_e_b r (J + 1) ∣ n74_e_S r J' - n74_e_S r J := by
  induction J', hJ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have e : n74_e_S r (k + 1) - n74_e_S r J = (n74_e_S r k - n74_e_S r J) +
        (-1) ^ (k + 1) * X ^ n74_e_b r (k + 1) * (1 - X ^ (2 * (k + 1) + 1)) := by
      rw [n74_e_S, sum_range_succ, ← n74_e_S]; ring
    rw [e]
    refine dvd_add (ih (by omega)) ?_
    rw [mul_comm ((-1 : ℤ[X]) ^ (k + 1)), mul_assoc]
    exact (pow_dvd_pow X (n74_e_b_mono (by omega) h)).mul_right _

/-- `A_r(J')` and `A_r(J)` agree below `Q^{⌈r/2⌉−1+b_r(J+1)}`. -/
lemma n74_e_coeff_A_eq {r J J' : ℕ} (hJ : J ≤ J') (h : 10 * J' + 7 ≤ 2 * r) {i : ℕ}
    (hi : i < (r + 1) / 2 - 1 + n74_e_b r (J + 1)) :
    PowerSeries.coeff i (n74_e_A r J') = PowerSeries.coeff i (n74_e_A r J) := by
  obtain ⟨g, hg⟩ := n74_e_S_sub_dvd hJ h
  have e : n74_e_A r J' = n74_e_A r J + PowerSeries.X ^ ((r + 1) / 2 - 1 + n74_e_b r (J + 1)) *
      (2 * (PowerSeries.X; PowerSeries.X)_∞ * ((g : ℤ[X]) : ℤ⟦X⟧)) := by
    have hS : n74_e_S r J' = n74_e_S r J + X ^ n74_e_b r (J + 1) * g := by rw [← hg]; ring
    rw [n74_e_A, n74_e_A, hS, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, pow_add]
    ring
  rw [e, map_add, PowerSeries.coeff_X_pow_mul']
  split_ifs with h0
  · omega
  · rw [add_zero]

/-- The entries of `n74_e_histA` are the values `y_r(2^{490})` modulo `2^{490·1500}`. -/
lemma n74_e_histA_spec (r : ℕ) (hr : r ≤ 121) :
    ((n74_e_histA.getD (121 - r) 0 : ℕ) : ℤ) ≡ (n74_e_y n74_e_c r).eval (2 ^ 490)
      [ZMOD ((2 ^ (490 * 1500) : ℕ) : ℤ)] := by
  have key : ∀ M : ℕ, 0 < M → ∀ j < 122, (((n74_e_st 490 M (fun _ _ ↦ M - 1) 0 0 122).2.1.getD j
      0 : ℕ) : ℤ) ≡ (n74_e_y n74_e_c (122 - 1 - j)).eval (2 ^ 490) [ZMOD M] := fun M hM ↦
    (n74_e_st_spec 490 M hM (fun _ ↦ -1) 0 0 (fun _ _ ↦ M - 1) 0 0
      (by simp only [Nat.cast_zero, eval_zero]; rfl) (by simp only [Nat.cast_zero, eval_zero]; rfl)
      (fun n row _ ↦ by
        rw [Nat.cast_sub (by omega), eval_neg, eval_one, Int.ModEq]
        simp) 122).2.2.1
  have := key (2 ^ (490 * 1500)) (Nat.pos_of_ne_zero (by positivity)) (121 - r) (by omega)
  rwa [show 122 - 1 - (121 - r) = r by omega] at this

set_option exponentiation.threshold 600 in
/-- One checked case `(r, J)` gives the congruence for that `J`. -/
lemma n74_e_M32a_case (r : ℕ) (hr2 : r ≤ 121) (J : ℕ) (hJ : J ≤ (2 * r - 7) / 10 - 1)
    (hcase : n74_e_caseA n74_e_histA (n74_e_pentv 490 32) r J = true) (i : ℕ)
    (hi : i < (r + 1) / 2 - 1 + n74_e_b r (J + 1)) :
    (n74_e_dual n74_e_c r).coeff i = PowerSeries.coeff i (n74_e_A r J) := by
  simp only [n74_e_caseA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcase
  obtain ⟨hL, hmod⟩ := hcase
  set a := (r + 1) / 2 - 1
  set N := a + n74_e_b r (J + 1)
  set P : ℤ[X] := C 2 * X ^ a * n74_e_pent 32 * n74_e_S r J
  have hP : P.eval (2 ^ 490) = 2 * 2 ^ (490 * a) * n74_e_pentv 490 32 * n74_e_Sv 490 r J := by
    simp only [P, eval_mul, eval_C, eval_pow, eval_X]
    rw [n74_e_eval_pent, n74_e_eval_S, ← pow_mul]
  have hty : tl (N + r / 2) (n74_e_y n74_e_c r) ≤ 16 ^ 121 :=
    (n74_e_tl_y _ 121 (n74_e_tl_c _) n74_e_hG r hr2).trans (Nat.pow_le_pow_right (by norm_num) hr2)
  have htP : tl (N + r / 2) P ≤ 2 * (65 * (2 * 23)) := by
    have hJ23 : J + 1 ≤ 23 := by omega
    refine (tl_mul _ _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (tl_mul _ _ _)).trans ?_
    have h1 : tl (N + r / 2) (C 2 * X ^ a) ≤ 2 := by
      rw [tl_C_mul]; simpa using tl_X_pow (N + r / 2) a
    have h2 := n74_e_tl_pent (N + r / 2) 32
    have h3 := n74_e_tl_S (N + r / 2) r J
    calc tl (N + r / 2) (C 2 * X ^ a) * tl (N + r / 2) (n74_e_pent 32) *
          tl (N + r / 2) (n74_e_S r J) ≤ 2 * 65 * (2 * 23) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
      _ = 2 * (65 * (2 * 23)) := by ring
  have hb : 2 * (tl (N + r / 2) (n74_e_y n74_e_c r) + tl (N + r / 2) P) < 2 ^ 490 := by
    have : 2 * (16 ^ 121 + 2 * (65 * (2 * 23))) < 2 ^ 490 := by norm_num
    omega
  have hdec := n74_e_decode (B := 490) (L := 1500) (L' := N + r / 2) (k := r / 2) hL
    (n74_e_y n74_e_c r) P _ _ (by
      have := n74_e_histA_spec r hr2
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this) hP hb hmod
  rw [n74_e_coeff_dual n74_e_dvd_c, hdec (i + r / 2) (by omega), coeff_X_pow_mul]
  -- the polynomial `P` against the power series `A_r(J)`
  have hE : ∀ j < N, PowerSeries.coeff j (2 * PowerSeries.X ^ a *
      (PowerSeries.X; PowerSeries.X)_∞ : ℤ⟦X⟧) =
      PowerSeries.coeff j ((C 2 * X ^ a * n74_e_pent 32 : ℤ[X]) : ℤ⟦X⟧) := by
    intro j hj
    rw [show ((C 2 * X ^ a * n74_e_pent 32 : ℤ[X]) : ℤ⟦X⟧) =
      2 * PowerSeries.X ^ a * ((n74_e_pent 32 : ℤ[X]) : ℤ⟦X⟧) by
        rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
          Polynomial.coe_X, map_ofNat], mul_comm,
      mul_comm (2 * PowerSeries.X ^ a)]
    refine n74_e_coeff_mul_congr (fun k hk ↦ ?_) j hj
    rw [n74_e_coeff_euler (by omega), Polynomial.coeff_coe]
  rw [n74_e_A, n74_e_coeff_mul_congr hE i hi, ← Polynomial.coe_mul, Polynomial.coeff_coe]

/-- **Observation M32 (a)** (v147): for `12 ≤ r ≤ 121` and `0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1`,
`ĉ_r ≡ A_r(J)` modulo `Q^{⌈r/2⌉−1+b_r(J+1)}`, i.e. their coefficients below that power agree.

Scope: in `ℤ[Q]` and `ℤ[[Q]]`; `c_κ` is `n74_e_c`, `ĉ_r` its dual sequence `n74_e_dual n74_e_c r`
(the defining relation is `n74_e_dual_spec`), `A_r(J)` is `n74_e_A r J` with `(Q)∞` the infinite
product in `ℤ[[Q]]`. Proved by a kernel-checked evaluation at `Q = 2^{490}` of the 110 cases
`J = ⌊(2r − 7)/10⌋ − 1` (`n74_e_checkA_even`, `n74_e_checkA_odd`), the smaller `J` following
from `Q^{b_r(J+1)} ∣ S_r(J′) − S_r(J)`; no proof for general `r` is given.

[formalises: v147 Observation M32 (a)] -/
theorem n74_e_observationM32_a (r : ℕ) (hr1 : 12 ≤ r) (hr2 : r ≤ 121) (J : ℕ)
    (hJ : J ≤ (2 * r - 7) / 10 - 1) (i : ℕ) (hi : i < (r + 1) / 2 - 1 + n74_e_b r (J + 1)) :
    (n74_e_dual n74_e_c r).coeff i = PowerSeries.coeff i (n74_e_A r J) := by
  have hm : 10 * (n74_e_Jm r + 1) + 7 ≤ 2 * r := by unfold n74_e_Jm; omega
  have hb := n74_e_b_mono (r := r) (j := J + 1) (j' := n74_e_Jm r + 1) (by unfold n74_e_Jm; omega)
    hm
  rw [n74_e_M32a_case r hr2 (n74_e_Jm r) le_rfl (n74_e_caseA_true r hr1 hr2) i (by omega),
    n74_e_coeff_A_eq (J' := n74_e_Jm r) (by unfold n74_e_Jm; omega) (by omega) hi]

end MockTheta.N74
