module

public import MockTheta.R175T
public import QSeries.Cyclotomic.Transfer
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# v175 Observation M51 (a): the certificate modulo a prime

`T_s(k; p) = Σ_l (−1)^l p^{l²} [s choose k − 2l]_p` (`rk_Ts`) is the value at `p` of an integer
polynomial (`n75_u_TQ`). If it vanishes at a primitive `N`-th root of unity of `ℂ`, then `Φ_N`
divides it (`QSeries.Cyclotomic.aeval_eq_zero_of_cyclotomic`), so it vanishes at every primitive
`N`-th root of unity `ω` of `ZMod P`, `P` prime. A nonzero value modulo `P` thus proves
`T_s(k; p) ≠ 0`. The values modulo `P` are computed by the recurrence of Lemma P169
(`T_{s+1}(k) = T_s(k − 1) − ω^{k−1} T_s(k − 2)`, period `N` in `k`), as lists of natural numbers
(`n75_u_row`), and checked by `n75_u_check` (evaluated by the kernel for each `N`).
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.N75

open MockTheta.RK

/-! ### The computation modulo `P` -/

/-- `T_0(k)` modulo `P` at `w`. -/
def n75_u_T0 (P w k : ℕ) : ℕ :=
  if k % 2 = 0 then (if (k / 2) % 2 = 0 then w ^ ((k / 2) ^ 2) % P
    else (P - w ^ ((k / 2) ^ 2) % P) % P) else 0

/-- `[w^0, …, w^{N−1}]` modulo `P`. -/
def n75_u_pw (P N w : ℕ) : List ℕ := (List.range N).map fun i ↦ w ^ i % P

/-- One step of the recurrence `T_{s+1}(k) = T_s(k − 1) − w^{k−1} T_s(k − 2)`, indices mod `N`. -/
def n75_u_step (P N : ℕ) (pw r : List ℕ) : List ℕ :=
  List.zipWith (fun a bc ↦ (a + P - bc % P) % P) (r.rotate (N - 1))
    (List.zipWith (· * ·) (pw.rotate (N - 1)) (r.rotate (N - 2)))

/-- The row `[T_s(0), …, T_s(N − 1)]` modulo `P`. -/
def n75_u_row (P N w : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map (n75_u_T0 P w)
  | s + 1 => n75_u_step P N (n75_u_pw P N w) (n75_u_row P N w s)

/-- The cases of Theorem 173 (iv) in the coordinates `(s, k)`, `0 ≤ s, k < N`. -/
def n75_u_fam (N s k : ℕ) : Bool :=
  (s == 0 && k % 2 == 1) || (N % 4 == 0 && s == N - 1 && (k == N / 2 || k == N / 2 - 1))

/-- Every entry of the row (from index `k`) outside the cases is nonzero modulo `P`. -/
def n75_u_okFrom (P N s : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, v :: r => (n75_u_fam N s k || v % P != 0) && n75_u_okFrom P N s (k + 1) r

/-- Rows `s, …, s + n − 1`. -/
def n75_u_loop (P N : ℕ) (pw : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, s, r => n75_u_okFrom P N s 0 r && n75_u_loop P N pw n (s + 1) (n75_u_step P N pw r)

/-- The certificate for one `N`. -/
def n75_u_check (P N w : ℕ) : Bool :=
  n75_u_loop P N (n75_u_pw P N w) N 0 (n75_u_row P N w 0)

/-- `w` has order `N` modulo `P`. -/
def n75_u_primCheck (P N w : ℕ) : Bool :=
  w ^ N % P == 1 && (List.range N).all fun l ↦ l == 0 || w ^ l % P != 1

/-! ### `T_s` as an integer polynomial, and the transfer to `ZMod P` -/

/-- `T_s(k; X)` as an integer polynomial. -/
noncomputable def n75_u_TQ (s : ℕ) (k : ℤ) : ℤ[X] :=
  ∑ l ∈ Icc (min 0 k - s) (max 0 k), C ((-1 : ℤ) ^ l.natAbs) * X ^ (l.natAbs ^ 2) *
    (if 0 ≤ k - 2 * l then qChoose X s (k - 2 * l).toNat else 0)

lemma n75_u_Ts_eq_sum {F : Type*} [Field F] (p : F) (s : ℕ) (k : ℤ) :
    rk_Ts p s k = ∑ l ∈ Icc (min 0 k - s) (max 0 k), rk_Tt p s k l := by
  unfold rk_Ts
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support, rk_Tt] at hl
  rw [coe_Icc, Set.mem_Icc]
  by_contra h
  simp only [not_and_or, not_le] at h
  apply hl
  rcases h with h | h
  · rw [rk_gb_of_gt (by omega), mul_zero]
  · rw [rk_gb_of_neg (by omega), mul_zero]

lemma n75_u_neg_one_zpow {F : Type*} [Field F] (l : ℤ) : (-1 : F) ^ l = (-1) ^ l.natAbs := by
  rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
  · simp
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, inv_neg, inv_one]

lemma n75_u_aeval_TQ {F : Type*} [Field F] (p : F) (s : ℕ) (k : ℤ) :
    aeval p (n75_u_TQ s k) = rk_Ts p s k := by
  rw [n75_u_Ts_eq_sum, n75_u_TQ, map_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  unfold rk_Tt rk_gb
  have e1 : p ^ (l ^ 2) = p ^ (l.natAbs ^ 2) := by
    rw [← Int.natAbs_pow_two, ← Nat.cast_pow, zpow_natCast]
  rw [e1, n75_u_neg_one_zpow]
  split_ifs with h
  · simp only [map_mul, map_pow, aeval_X, aeval_C]
    rw [map_qChoose (aeval p), aeval_X]
    simp
  · simp

/-- **Transfer**: if `T_s(k; p) = 0` at a primitive `N`-th root of unity `p` of `ℂ`, then
`T_s(k; ω) = 0` at every primitive `N`-th root of unity `ω` of any field. -/
lemma n75_u_transfer {N : ℕ} (hN : 0 < N) {p : ℂ} (hp : IsPrimitiveRoot p N) {R : Type*}
    [Field R] {ω : R} (hω : IsPrimitiveRoot ω N) (s : ℕ) (k : ℤ) (h : rk_Ts p s k = 0) :
    rk_Ts ω s k = 0 := by
  rw [← n75_u_aeval_TQ] at h ⊢
  exact QSeries.Cyclotomic.aeval_eq_zero_of_cyclotomic hp hN h (hω.isRoot_cyclotomic hN)

/-! ### Periodicity over a field -/

lemma n75_u_T_period {F : Type*} [Field F] {ω : F} {N : ℕ} (hω : IsPrimitiveRoot ω N)
    (hN : Even N) (hN0 : 0 < N) (s : ℕ) (k : ℤ) : rk_Ts ω s (k + N) = rk_Ts ω s k := by
  obtain ⟨M, rfl⟩ := hN
  have hω' : IsPrimitiveRoot ω (2 * M) := by rwa [two_mul]
  have h := (lemmaP169.2.2.2 hω' (by omega)).1 s k
  rwa [show ((M + M : ℕ) : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring]

lemma n75_u_T_mod {F : Type*} [Field F] {ω : F} {N : ℕ} (hω : IsPrimitiveRoot ω N)
    (hN : Even N) (hN0 : 0 < N) (s : ℕ) (k : ℤ) : rk_Ts ω s k = rk_Ts ω s (k % N) := by
  have hper : Function.Periodic (rk_Ts ω s) (N : ℤ) := fun x ↦ n75_u_T_period hω hN hN0 s x
  have h := hper.sub_zsmul_eq (k / (N : ℤ)) (x := k)
  rw [Int.emod_def, show (N : ℤ) * (k / (N : ℤ)) = (k / (N : ℤ)) • (N : ℤ) by
    rw [smul_eq_mul, mul_comm], h]

/-- The index `(k + N − c) mod N` represents `k − c`. -/
lemma n75_u_T_shift {F : Type*} [Field F] {ω : F} {N : ℕ} (hω : IsPrimitiveRoot ω N)
    (hN : Even N) (hN0 : 0 < N) (s k c : ℕ) (hc : c ≤ N) :
    rk_Ts ω s (((k + (N - c)) % N : ℕ) : ℤ) = rk_Ts ω s ((k : ℤ) - c) := by
  rw [← n75_u_T_period hω hN hN0 s ((k : ℤ) - c), n75_u_T_mod hω hN hN0 s ((k : ℤ) - c + N)]
  congr 1
  push_cast [Nat.cast_sub hc]
  ring_nf

/-! ### The rows are the values of `T_s` modulo `P` -/

lemma n75_u_step_length (P N : ℕ) (pw r : List ℕ) (hpw : pw.length = N) (hr : r.length = N) :
    (n75_u_step P N pw r).length = N := by
  simp [n75_u_step, List.length_zipWith, List.length_rotate, hpw, hr]

lemma n75_u_pw_length (P N w : ℕ) : (n75_u_pw P N w).length = N := by simp [n75_u_pw]

lemma n75_u_row_length (P N w s : ℕ) : (n75_u_row P N w s).length = N := by
  induction s with
  | zero => simp [n75_u_row]
  | succ s ih => exact n75_u_step_length _ _ _ _ (n75_u_pw_length P N w) ih

lemma n75_u_cast_mod_sub {P : ℕ} (hP : 0 < P) (a b : ℕ) :
    (((a + P - b % P) % P : ℕ) : ZMod P) = (a : ZMod P) - b := by
  have hb : b % P ≤ a + P := (Nat.mod_lt _ hP).le.trans (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hb, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_self,
    add_zero]

lemma n75_u_row_zero_spec {P : ℕ} [Fact P.Prime] (N w k : ℕ) :
    ((n75_u_T0 P w k : ℕ) : ZMod P) = rk_Ts (w : ZMod P) 0 k := by
  rw [lemmaP169.1]
  unfold n75_u_T0
  by_cases hk : k % 2 = 0
  · have he : Even (k : ℤ) := by
      rw [Int.even_natCast]; exact Nat.even_iff.2 hk
    have hd : (k : ℤ) / 2 = ((k / 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [if_pos hk, if_pos he, hd, zpow_natCast, ← Nat.cast_pow, zpow_natCast]
    by_cases h2 : k / 2 % 2 = 0
    · rw [if_pos h2, ZMod.natCast_mod, Even.neg_one_pow (Nat.even_iff.2 h2)]
      push_cast; ring
    · rw [if_neg h2, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
      have hl : w ^ (k / 2) ^ 2 % P ≤ P := (Nat.mod_lt _ (Fact.out : P.Prime).pos).le
      rw [ZMod.natCast_mod, Nat.cast_sub hl, ZMod.natCast_self, ZMod.natCast_mod]
      push_cast; ring
  · have he : ¬ Even (k : ℤ) := by
      rw [Int.even_natCast, Nat.even_iff]; exact hk
    rw [if_neg hk, if_neg he, Nat.cast_zero]

lemma n75_u_pow_shift {F : Type*} [Field F] {ω : F} {N : ℕ} (hω : IsPrimitiveRoot ω N)
    (hN0 : 0 < N) (k : ℕ) : ω ^ ((k + (N - 1)) % N) = ω ^ ((k : ℤ) - 1) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have h1 : ω ^ ((k + (N - 1)) % N) = ω ^ (k + (N - 1)) := by
    conv_rhs => rw [← Nat.mod_add_div (k + (N - 1)) N, pow_add, pow_mul, hω.pow_eq_one, one_pow,
      mul_one]
  rw [h1, ← zpow_natCast, show (((k + (N - 1) : ℕ)) : ℤ) = ((k : ℤ) - 1) + N by omega,
    zpow_add₀ hω0, zpow_natCast, hω.pow_eq_one, mul_one]

/-- The rows are the values `T_s(k; ω)` modulo `P`, `ω = w`. -/
lemma n75_u_row_spec {P : ℕ} [Fact P.Prime] {N w : ℕ} (hω : IsPrimitiveRoot (w : ZMod P) N)
    (hN : Even N) (hN0 : 0 < N) (s : ℕ) :
    ∀ k (hk : k < N), (((n75_u_row P N w s)[k]'(by rw [n75_u_row_length]; exact hk) : ℕ) :
      ZMod P) = rk_Ts (w : ZMod P) s k := by
  induction s with
  | zero =>
    intro k hk
    simp only [n75_u_row, List.getElem_map, List.getElem_range]
    exact n75_u_row_zero_spec N w k
  | succ s ih =>
    intro k hk
    have hr := n75_u_row_length P N w s
    have hpw := n75_u_pw_length P N w
    simp only [n75_u_row, n75_u_step, List.getElem_zipWith, List.getElem_rotate, hr, hpw]
    have hN2 : 2 ≤ N := by obtain ⟨c, hc⟩ := hN; omega
    rw [n75_u_cast_mod_sub (Fact.out : P.Prime).pos, Nat.cast_mul,
      lemmaP169.2.1 (hω.ne_zero (by omega))]
    have i1 : (k + (N - 1)) % N < N := Nat.mod_lt _ hN0
    have i2 : (k + (N - 2)) % N < N := Nat.mod_lt _ hN0
    rw [ih _ i1, ih _ i2]
    simp only [n75_u_pw, List.getElem_map, List.getElem_range]
    rw [ZMod.natCast_mod, Nat.cast_pow, n75_u_T_shift hω hN hN0 s k 1 (by omega),
      n75_u_T_shift hω hN hN0 s k 2 hN2, n75_u_pow_shift hω hN0 k]
    push_cast
    ring_nf

/-! ### The checks -/

lemma n75_u_okFrom_spec {P N s : ℕ} : ∀ (r : List ℕ) (k0 : ℕ), n75_u_okFrom P N s k0 r = true →
    ∀ i (hi : i < r.length), n75_u_fam N s (k0 + i) = true ∨ r[i] % P ≠ 0
  | [], _, _, i, hi => absurd hi (by simp)
  | v :: r, k0, h, i, hi => by
    simp only [n75_u_okFrom, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases i with _ | i
    · simpa using h.1
    · have := n75_u_okFrom_spec r (k0 + 1) h.2 i (by simpa using hi)
      simpa [show k0 + 1 + i = k0 + (i + 1) by ring] using this

lemma n75_u_loop_spec (P N w : ℕ) : ∀ (n s0 : ℕ),
    n75_u_loop P N (n75_u_pw P N w) n s0 (n75_u_row P N w s0) = true →
    ∀ s, s0 ≤ s → s < s0 + n → n75_u_okFrom P N s 0 (n75_u_row P N w s) = true
  | 0, _, _, s, h1, h2 => absurd h2 (by omega)
  | n + 1, s0, h, s, h1, h2 => by
    simp only [n75_u_loop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact n75_u_loop_spec P N w n (s0 + 1) h.2 s (by omega) (by omega)

lemma n75_u_prim_of_check {P N w : ℕ} [Fact P.Prime] (hN0 : 0 < N)
    (h : n75_u_primCheck P N w = true) : IsPrimitiveRoot (w : ZMod P) N := by
  simp only [n75_u_primCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  have hP1 : 1 % P = 1 := Nat.mod_eq_of_lt (Fact.out : P.Prime).one_lt
  refine IsPrimitiveRoot.mk_of_lt _ hN0 ?_ fun l hl hlN ↦ ?_
  · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hP1, h.1]
  · rw [← Nat.cast_pow, ← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff', hP1]
    rcases h.2 l hlN with h' | h'
    · omega
    · exact h'

/-- The cases of Theorem 173 (iv): `s = 0` with `k` odd, and, if `4 ∣ N`, `s = N − 1` with
`k ≡ N/2` or `N/2 − 1 mod N`. -/
def n75_u_famP (N s : ℕ) (k : ℤ) : Prop :=
  (s = 0 ∧ k % 2 = 1) ∨
    (4 ∣ N ∧ s = N - 1 ∧ (k % N = ((N / 2 : ℕ) : ℤ) ∨ k % N = ((N / 2 - 1 : ℕ) : ℤ)))

/-- The cases of Theorem 173 (iv) are zeros of `T_s(k; p)`, at every primitive root of unity `p`
of even order `N` in any field. -/
lemma n75_u_famP_zero {F : Type*} [Field F] {p : F} {N : ℕ} (hp : IsPrimitiveRoot p N)
    (hN : Even N) (hN0 : 0 < N) {s : ℕ} {k : ℤ} (h : n75_u_famP N s k) : rk_Ts p s k = 0 := by
  rcases h with ⟨rfl, hk⟩ | ⟨h4, rfl, hk⟩
  · rw [lemmaP169.1, if_neg]
    rw [Int.not_even_iff]; exact hk
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : Even M := by obtain ⟨c, hc⟩ := h4; exact ⟨c, by omega⟩
    have ht := (lemmaP169.2.2.2 hp (by omega)).2.2 hM
    rw [n75_u_T_mod hp hN hN0]
    have e : (2 * M) / 2 = M := by omega
    rw [e] at hk
    rcases hk with hk | hk
    · rw [hk]; exact ht.1
    · rw [hk, show ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 by omega]; exact ht.2

/-- **The certificate**: if `P` is prime, `w` has order `N` modulo `P` and `n75_u_check P N w`,
then for every primitive `N`-th root of unity `p` of `ℂ`, `s < N` and `k`:
`T_s(k; p) = 0` exactly in the cases of Theorem 173 (iv). -/
theorem n75_u_M51_of_check (P N w : ℕ) [Fact P.Prime] (hN : Even N) (hN0 : 0 < N)
    (hprim : n75_u_primCheck P N w = true) (hc : n75_u_check P N w = true) :
    ∀ p : ℂ, IsPrimitiveRoot p N → ∀ s : ℕ, s < N → ∀ k : ℤ,
      (rk_Ts p s k = 0 ↔ n75_u_famP N s k) := by
  intro p hp s hs k
  refine ⟨fun h ↦ ?_, n75_u_famP_zero hp hN hN0⟩
  by_contra hf
  have hω := n75_u_prim_of_check hN0 hprim
  set k' := (k % N).toNat with hk'
  have hkN : (0 : ℤ) ≤ k % N := Int.emod_nonneg _ (by omega)
  have hk'e : (k' : ℤ) = k % N := Int.toNat_of_nonneg hkN
  have hk'N : k' < N := by have := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega); omega
  rw [n75_u_T_mod hp hN hN0, ← hk'e] at h
  have h0 := n75_u_transfer hN0 hp hω s k' h
  rw [← n75_u_row_spec hω hN hN0 s k' hk'N, ZMod.natCast_eq_zero_iff] at h0
  have hok := n75_u_okFrom_spec _ 0 (n75_u_loop_spec P N w N 0 hc s (by omega) (by omega)) k'
    (by rw [n75_u_row_length]; exact hk'N)
  rw [zero_add] at hok
  rcases hok with hfam | hne
  · apply hf
    have h2 : k % N % 2 = k % 2 := Int.emod_emod_of_dvd k
      (by obtain ⟨c, hc⟩ := hN; exact ⟨c, by omega⟩)
    simp only [n75_u_fam, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfam
    unfold n75_u_famP
    rcases hfam with ⟨h1, h3⟩ | ⟨⟨h1, h3⟩, h4⟩
    · left; exact ⟨h1, by omega⟩
    · right
      refine ⟨Nat.dvd_of_mod_eq_zero h1, h3, ?_⟩
      rcases h4 with h4 | h4
      · left; omega
      · right; omega
  · exact hne (Nat.mod_eq_zero_of_dvd h0)

end MockTheta.N75
