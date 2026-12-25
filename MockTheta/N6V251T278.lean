module

public import MockTheta.N6V251A
import Mathlib.Tactic

/-!
# v251 Theorem 278: both BLR families, all `k ≥ 1`, in the Habiro ring

Chains `0 ≤ n₁ ≤ ⋯ ≤ n_{k−1}` with `c_i = Σ_{r≤i}(2n_r + χ_r) − b·i ≥ 0` (valid tuples) are
summed by the recursion `n6_t278_cs`: a state is the last entry `p = n_i` and `c = c_i`
(start `p = c = 0`), and placing `n_{i+1} = p'` multiplies by a factor `fac p p' c`.

* `n6_t278_H x k ℓ b n` is `H_n(k, ℓ; b; x)` (v101 §1); `n6_t278_F1` … `n6_t278_F4` are the
  truncations `F_j^{(M)}(k, ℓ; q⁻¹)` of v251 §4.
* `n6_t278_rule q qi b k ℓ N Qt` is the rule sum `Σ_{valid, m ≤ N} q^{e₀}Π[⋯]·Qt(m, c)`, with
  `Qt(m, c)` the quotient of the inner `j`-sum numerator (`n6_t278_N1` … `n6_t278_N4`) by `(q)_c`.
* Per tuple (`c ≥ m`): the numerator is `(q)_c` times an explicit quotient, congruent to
  `Σ_{n=m}^{M−1}(q)_n q^{−n(n+1)−cn}[n−m+c; c]` (resp. the `F₃` analogue) modulo `(q)_M`.
* Summing over tuples gives Theorem 278 (1), (2).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.N6

open MockTheta.BlrRoots MockTheta.T2

variable {R : Type*} [CommRing R]

/-! ### Chains -/

/-- `χ_r = 1_{r < ℓ}`. -/
def n6_t278_chi (ℓ r : ℕ) : ℕ := if r < ℓ then 1 else 0

/-- Sum over valid chains: `n6_t278_cs fac b ℓ N g r i p c` places `r` further entries
`p ≤ n_{i+1} ≤ ⋯ ≤ n_{i+r} ≤ N` after `n_i = p` with `c_i = c`, requiring every
`c_{j+1} = c_j + 2n_{j+1} + χ_{j+1} − b ≥ 0`, multiplies the factors `fac n_j n_{j+1} c_j` and
finally `g n_{i+r} c_{i+r}`. -/
def n6_t278_cs (fac : ℕ → ℕ → ℕ → R) (b ℓ N : ℕ) (g : ℕ → ℕ → R) : ℕ → ℕ → ℕ → ℕ → R
  | 0, _, p, c => g p c
  | r + 1, i, p, c => ∑ p' ∈ Icc p N,
      if b ≤ c + 2 * p' + n6_t278_chi ℓ (i + 1) then
        fac p p' c *
          n6_t278_cs fac b ℓ N g r (i + 1) p' (c + 2 * p' + n6_t278_chi ℓ (i + 1) - b)
      else 0

section chains

variable (fac : ℕ → ℕ → ℕ → R) (b ℓ : ℕ)

lemma n6_t278_cs_sum (N : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → R) (r i p c : ℕ) :
    n6_t278_cs fac b ℓ N (fun m c ↦ ∑ x ∈ s, f x m c) r i p c =
      ∑ x ∈ s, n6_t278_cs fac b ℓ N (f x) r i p c := by
  induction r generalizing i p c with
  | zero => rfl
  | succ r ih =>
    simp only [n6_t278_cs]
    rw [sum_comm]
    refine sum_congr rfl fun p' _ ↦ ?_
    split_ifs
    · rw [ih, mul_sum]
    · simp

lemma n6_t278_cs_mul (N : ℕ) (a : R) (g : ℕ → ℕ → R) (r i p c : ℕ) :
    n6_t278_cs fac b ℓ N (fun m c ↦ a * g m c) r i p c = a * n6_t278_cs fac b ℓ N g r i p c := by
  induction r generalizing i p c with
  | zero => rfl
  | succ r ih =>
    simp only [n6_t278_cs]
    rw [mul_sum]
    refine sum_congr rfl fun p' _ ↦ ?_
    split_ifs
    · rw [ih]; ring
    · simp

lemma n6_t278_cs_add (N : ℕ) (g g' : ℕ → ℕ → R) (r i p c : ℕ) :
    n6_t278_cs fac b ℓ N (fun m c ↦ g m c + g' m c) r i p c =
      n6_t278_cs fac b ℓ N g r i p c + n6_t278_cs fac b ℓ N g' r i p c := by
  induction r generalizing i p c with
  | zero => rfl
  | succ r ih =>
    simp only [n6_t278_cs]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p' _ ↦ ?_
    split_ifs
    · rw [ih]; ring
    · simp

/-- Every valid chain ends with `m ≤ c` (`b ≤ 1`), so only these values of `g` matter. -/
lemma n6_t278_cs_congr (N : ℕ) (hb : b ≤ 1) {g g' : ℕ → ℕ → R}
    (hg : ∀ m c, m ≤ c → g m c = g' m c) (r i p c : ℕ) (hp : p ≤ c) :
    n6_t278_cs fac b ℓ N g r i p c = n6_t278_cs fac b ℓ N g' r i p c := by
  induction r generalizing i p c with
  | zero => exact hg p c hp
  | succ r ih =>
    simp only [n6_t278_cs]
    refine sum_congr rfl fun p' _ ↦ ?_
    split_ifs with h
    · rw [ih _ _ _ (by omega)]
    · rfl

lemma n6_t278_cs_vanish (N n : ℕ) {g : ℕ → ℕ → R} (hg : ∀ m c, n < m → g m c = 0)
    (r i p c : ℕ) (hp : n < p) : n6_t278_cs fac b ℓ N g r i p c = 0 := by
  induction r generalizing i p c with
  | zero => exact hg p c hp
  | succ r ih =>
    simp only [n6_t278_cs]
    refine sum_eq_zero fun p' hp' ↦ ?_
    have := (mem_Icc.1 hp').1
    split_ifs
    · rw [ih _ _ _ (by omega), mul_zero]
    · rfl

lemma n6_t278_cs_bound (N : ℕ) (g : ℕ → ℕ → R) (n : ℕ) (hnN : n ≤ N) (r i p c : ℕ)
    (hp : p ≤ n) :
    n6_t278_cs fac b ℓ N (fun m c ↦ if m ≤ n then g m c else 0) r i p c =
      n6_t278_cs fac b ℓ n g r i p c := by
  induction r generalizing i p c with
  | zero => simp [n6_t278_cs, hp]
  | succ r ih =>
    simp only [n6_t278_cs]
    rw [← sum_subset (Icc_subset_Icc_right hnN)]
    · refine sum_congr rfl fun p' hp' ↦ ?_
      split_ifs
      · rw [ih _ _ _ (mem_Icc.1 hp').2]
      · rfl
    · intro x hx hx'
      have : n < x := by
        simp only [mem_Icc, not_and, not_le] at hx hx'
        exact hx' hx.1
      split_ifs
      · rw [n6_t278_cs_vanish fac b ℓ N n
          (fun m c hm ↦ by simp only [ite_eq_right_iff]; omega) _ _ _ _ this, mul_zero]
      · rfl

/-- Exchange of the outer sum with the chain sum. -/
lemma n6_t278_cs_exch (w : ℕ → R) (B : ℕ → ℕ) (g : ℕ → ℕ → ℕ → R) (M N : ℕ)
    (hB : ∀ x < M, B x ≤ N) (r i c : ℕ) :
    ∑ x ∈ range M, w x * n6_t278_cs fac b ℓ (B x) (g x) r i 0 c =
      n6_t278_cs fac b ℓ N (fun m c ↦ ∑ x ∈ range M, w x * if m ≤ B x then g x m c else 0)
        r i 0 c := by
  rw [n6_t278_cs_sum fac b ℓ N (range M) (fun x m c ↦ w x * if m ≤ B x then g x m c else 0)]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [n6_t278_cs_mul fac b ℓ N (w x) (fun m c ↦ if m ≤ B x then g x m c else 0),
    n6_t278_cs_bound fac b ℓ N (g x) (B x) (hB x (mem_range.1 hx)) r i 0 c (Nat.zero_le _)]

lemma n6_t278_map_cs {S : Type*} [CommRing S] (φ : R →+* S) (N : ℕ) (g : ℕ → ℕ → R)
    (r i p c : ℕ) :
    φ (n6_t278_cs fac b ℓ N g r i p c) =
      n6_t278_cs (fun p p' c ↦ φ (fac p p' c)) b ℓ N (fun m c ↦ φ (g m c)) r i p c := by
  induction r generalizing i p c with
  | zero => rfl
  | succ r ih =>
    simp only [n6_t278_cs, map_sum]
    refine sum_congr rfl fun p' _ ↦ ?_
    split_ifs
    · rw [map_mul, ih]
    · exact map_zero φ

/-- Quotients congruent modulo `D` give rule sums congruent modulo `D`. -/
lemma n6_t278_cs_main (q : R) (N : ℕ) (hb : b ≤ 1) (Qt S h : ℕ → ℕ → R) (D : R)
    (hQ : ∀ m c, m ≤ c → Qt m c = S m c + D * h m c) (r i : ℕ) :
    n6_t278_cs fac b ℓ N (fun m c ↦ q ^ (m * c) * Qt m c) r i 0 0 =
      n6_t278_cs fac b ℓ N (fun m c ↦ q ^ (m * c) * S m c) r i 0 0 +
        D * n6_t278_cs fac b ℓ N (fun m c ↦ q ^ (m * c) * h m c) r i 0 0 := by
  rw [n6_t278_cs_congr fac b ℓ N hb
      (g' := fun m c ↦ q ^ (m * c) * S m c + D * (q ^ (m * c) * h m c))
      (fun m c hmc ↦ by rw [hQ m c hmc]; ring) r i 0 0 le_rfl,
    n6_t278_cs_add, n6_t278_cs_mul]

end chains

/-! ### The objects of v101 §1, v196 §4, v251 §4 -/

/-- The factor of `H_n(k, ℓ; b; x)` for placing `n_{i+1} = p'` after `n_i = p`, `c_i = c`:
`x^{p'² + (1−b)p'}[p' − p + c; p' − p]_x`. -/
def n6_t278_facH (x : R) (b p p' c : ℕ) : R :=
  x ^ (p' ^ 2 + (1 - b) * p') * qChoose x (p' - p + c) (p' - p)

/-- `H_n(k, ℓ; b; x) = Σ_{n ≥ n_{k−1} ≥ ⋯ ≥ n₁ ≥ 0, valid} Π_{i=1}^{k−1}
x^{n_i² + (1−b)n_i}[n_{i+1} − n_i + c_i; n_{i+1} − n_i]_x` (`n_k = n`). -/
def n6_t278_H (x : R) (k ℓ b n : ℕ) : R :=
  n6_t278_cs (n6_t278_facH x b) b ℓ n (fun m c ↦ qChoose x (n - m + c) (n - m)) (k - 1) 0 0 0

/-- `F₁^{(M)}(k, ℓ; q⁻¹) = Σ_{n<M} (q)_n q^{−n(n+1)} H_n(k, ℓ; 0; q⁻¹)`. -/
def n6_t278_F1 (q qi : R) (k ℓ M : ℕ) : R :=
  ∑ n ∈ range M, (q; q)_n * qi ^ (n * (n + 1)) * n6_t278_H qi k ℓ 0 n

/-- `F₃^{(M)}(k, ℓ; q⁻¹) = −Σ_{n=1}^{M} (q)_{n−1} q^{−n²} H_n(k, ℓ; 1; q⁻¹)`. -/
def n6_t278_F3 (q qi : R) (k ℓ M : ℕ) : R :=
  -∑ r ∈ range M, (q; q)_r * qi ^ ((r + 1) ^ 2) * n6_t278_H qi k ℓ 1 (r + 1)

/-- `F₂^{(M)}(k, ℓ; q⁻¹) = Σ_{n<M} (q²; q²)_n q^{−n(n+1)} H_n(k, ℓ; 0; q⁻¹)`. -/
def n6_t278_F2 (q qi : R) (k ℓ M : ℕ) : R :=
  ∑ n ∈ range M, (q ^ 2; q ^ 2)_n * qi ^ (n * (n + 1)) * n6_t278_H qi k ℓ 0 n

/-- `F₄^{(M)}(k, ℓ; q⁻¹) = −2Σ_{n=1}^{M} (q²; q²)_{n−1} q^{−n²} H_n(k, ℓ; 1; q⁻¹)`. -/
def n6_t278_F4 (q qi : R) (k ℓ M : ℕ) : R :=
  -2 * ∑ r ∈ range M, (q ^ 2; q ^ 2)_r * qi ^ ((r + 1) ^ 2) * n6_t278_H qi k ℓ 1 (r + 1)

/-- The factor of the rule weight `q^{e₀}Π_{i≤k−2}[n_{i+1} − n_i + c_i; c_i]_q` for placing
`p'` after `p` with `c`: `q^{−p'² − (1−b)p' − (p'−p)c}[p' − p + c; c]_q`. -/
def n6_t278_facR (q qi : R) (b p p' c : ℕ) : R :=
  qi ^ (p' ^ 2 + (1 - b) * p' + (p' - p) * c) * qChoose q (p' - p + c) c

/-- The rule sum `Σ_{valid, m ≤ N} q^{e₀}Π_{i≤k−2}[n_{i+1} − n_i + c_i; c_i]_q · Qt(m, c)`
(with `e₀′` for `b = 1`); `q^{e₀} = q^{mc}·Π(factors of n6_t278_facR)`. -/
def n6_t278_rule (q qi : R) (b k ℓ N : ℕ) (Qt : ℕ → ℕ → R) : R :=
  n6_t278_cs (n6_t278_facR q qi b) b ℓ N (fun m c ↦ q ^ (m * c) * Qt m c) (k - 1) 0 0 0

/-- The inner `j`-sum numerator of `2R_{k,ℓ}^{(M)}`:
`Σ_{j≤c} (−1)^j[c; j]_q q^{j(j−1)/2 + (1−m)j}·2u_{j−c}^{(M+c)}(q)`. -/
def n6_t278_N1 (q qi : R) (M m c : ℕ) : R :=
  ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
    (rk_v340 q (c - j) (M + c) 1 - t2_πv q (c - j))

/-- The inner `j`-sum numerator of `2R_{k,ℓ}^{(3),(M)}` (without the outer sign):
`Σ_{j≤c} (−1)^j[c; j]_q q^{j(j−1)/2 + (1−m)j + j − c − 1}·2u_{j−c−1}^{(M+c)}(q)`. -/
def n6_t278_N3 (q qi : R) (M m c : ℕ) : R :=
  ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
    qi ^ (m * j + c + 1) * (rk_v340 q (c + 1 - j) (M + c) 1 - t2_πv q (c + 1 - j))

/-- The inner numerator of `2 rule^{(M)}(F₂(k, ℓ))`: as `n6_t278_N1` with `2V_{j−c}^{(M+c)}`. -/
def n6_t278_N2 (q qi : R) (M m c : ℕ) : R :=
  ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
    n6_V2 q (M + c) (c - j)

/-- The inner numerator of `rule^{(M)}(F₄(k, ℓ))` (without the outer sign): as `n6_t278_N3`
with `2V_{j−c−1}^{(M+c)}`. -/
def n6_t278_N4 (q qi : R) (M m c : ℕ) : R :=
  ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
    qi ^ (m * j + c + 1) * n6_V2 q (M + c) (c + 1 - j)

/-- `Σ_{n<N} a_n q^{−n(n+1)−κn}` (`𝒢_κ^{(N)}` for `a_n = (q)_n`). -/
def n6_t278_GA (qi : R) (a : ℕ → R) (κ N : ℕ) : R :=
  ∑ n ∈ range N, a n * qi ^ (n * (n + 1) + κ * n)

/-- `Σ_{n=m}^{M−1} a_n q^{−n(n+1)−cn}[n − m + c; c]_q`. -/
def n6_t278_SA (q qi : R) (a : ℕ → R) (M m c : ℕ) : R :=
  ∑ n ∈ Ico m M, a n * qi ^ (n * (n + 1) + c * n) * qChoose q (n - m + c) c

/-- `Σ_{n=max(1,m)}^{M} a_{n−1} q^{−n²−cn}[n − m + c; c]_q`, indexed by `r = n − 1`. -/
def n6_t278_SB (q qi : R) (a : ℕ → R) (M m c : ℕ) : R :=
  ∑ r ∈ Ico (m - 1) M, a r * qi ^ ((r + 1) ^ 2 + c * (r + 1)) * qChoose q (r + 1 - m + c) c

/-! ### `q`-identities -/

/-- `(q^{a+1}; q)_c = (q)_c [a + c; c]_q`. -/
lemma n6_t278_poch_shift (q : R) (a c : ℕ) :
    (q ^ (a + 1); q)_c = (q; q)_c * qChoose q (a + c) c := by
  have hne : qPochhammer (Polynomial.X : Polynomial ℤ) Polynomial.X a ≠ 0 := fun h ↦ by
    simpa [map_qPochhammer, qPochhammer_zero_fst] using
      congr_arg (Polynomial.evalRingHom (0 : ℤ)) h
  have hpoly : (Polynomial.X ^ (a + 1); (Polynomial.X : Polynomial ℤ))_c =
      (Polynomial.X; Polynomial.X)_c * qChoose Polynomial.X (a + c) c := by
    refine mul_left_cancel₀ hne ?_
    have h1 := qPochhammer_qq_add_left (Polynomial.X : Polynomial ℤ) (show a ≤ a + c by omega)
    have h2 := qChoose_mul_qPochhammer_mul_qPochhammer (q := (Polynomial.X : Polynomial ℤ))
      (show c ≤ a + c by omega)
    rw [Nat.add_sub_cancel_left] at h1
    rw [Nat.add_sub_cancel] at h2
    rw [← h1, ← h2]
    ring
  simpa only [map_mul, map_qPochhammer, map_qChoose, map_pow, Polynomial.aeval_X]
    using congr_arg (Polynomial.aeval q) hpoly

/-- `[n; m]_{q⁻¹} q^{m(n−m)} = [n; m]_q`. -/
lemma n6_t278_qChoose_inv_aux {q qi : R} (hq : q * qi = 1) :
    ∀ n m : ℕ, m ≤ n → qChoose qi n m * q ^ (m * (n - m)) = qChoose q n m
  | _, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | n + 1, m + 1, h => by
    rw [qChoose_succ_succ, qChoose_succ_succ', add_mul]
    congr 1
    · rw [← n6_t278_qChoose_inv_aux hq n m (by omega),
        show (m + 1) * (n + 1 - (m + 1)) = (n - m) + m * (n - m) by
          rw [Nat.add_sub_add_right, add_mul, one_mul, add_comm], pow_add]
      ring
    · rcases Nat.lt_or_ge m n with hmn | hmn
      · rw [← n6_t278_qChoose_inv_aux hq n (m + 1) (by omega),
          show (m + 1) * (n + 1 - (m + 1)) = (m + 1) + (m + 1) * (n - (m + 1)) by
            rw [Nat.add_sub_add_right, show n - m = 1 + (n - (m + 1)) by omega, mul_add,
              mul_one],
          pow_add]
        have h1 : qi ^ (m + 1) * q ^ (m + 1) = 1 := by rw [← mul_pow, mul_comm, hq, one_pow]
        linear_combination (qChoose qi n (m + 1) * q ^ ((m + 1) * (n - (m + 1)))) * h1
      · rw [qChoose_eq_zero_of_lt (by omega), qChoose_eq_zero_of_lt (by omega)]
        ring

section unit

variable {q qi : R} (hq : q * qi = 1)
include hq

/-- `q^a q^{−b} = q^c q^{−d}` when `a − b = c − d`. -/
lemma n6_t278_pw {a b c d : ℕ} (h : a + d = b + c) : q ^ a * qi ^ b = q ^ c * qi ^ d := by
  calc q ^ a * qi ^ b = q ^ a * qi ^ b * (q * qi) ^ d := by rw [hq, one_pow, mul_one]
    _ = q ^ (a + d) * qi ^ (b + d) := by rw [mul_pow, pow_add, pow_add]; ring
    _ = q ^ (b + c) * qi ^ (b + d) := by rw [h]
    _ = q ^ c * qi ^ d * (q * qi) ^ b := by rw [mul_pow, pow_add, pow_add]; ring
    _ = q ^ c * qi ^ d := by rw [hq, one_pow, mul_one]

/-- The conversion of v101 §1: `[a + c; a]_{q⁻¹} = q^{−ac}[a + c; c]_q`. -/
lemma n6_t278_qChoose_qi (a c : ℕ) : qChoose qi (a + c) a = qi ^ (a * c) * qChoose q (a + c) c := by
  have h := n6_t278_qChoose_inv_aux hq (a + c) a (by omega)
  rw [Nat.add_sub_cancel_left, show qChoose q (a + c) a = qChoose q (a + c) c by
    rw [← qChoose_symm (show c ≤ a + c by omega), Nat.add_sub_cancel]] at h
  have h' : q ^ (a * c) * qi ^ (a * c) = 1 := by rw [← mul_pow, hq, one_pow]
  linear_combination qi ^ (a * c) * h - qChoose qi (a + c) a * h'

lemma n6_t278_facH_eq (b : ℕ) : n6_t278_facH qi b = n6_t278_facR q qi b := by
  funext p p' c
  rw [n6_t278_facH, n6_t278_facR, n6_t278_qChoose_qi hq, pow_add]
  ring

lemma n6_t278_H_eq (k ℓ b n : ℕ) :
    n6_t278_H qi k ℓ b n = n6_t278_cs (n6_t278_facR q qi b) b ℓ n
      (fun m c ↦ qi ^ ((n - m) * c) * qChoose q (n - m + c) c) (k - 1) 0 0 0 := by
  rw [n6_t278_H, n6_t278_facH_eq hq]
  congr 1
  funext m c
  exact n6_t278_qChoose_qi hq (n - m) c

/-- `(q^{n+1}q^{−m}; q)_c = 0` for `n < m ≤ c`. -/
lemma n6_t278_poch_zero {n m c : ℕ} (h1 : n < m) (h2 : m ≤ c) :
    (q ^ (n + 1) * qi ^ m; q)_c = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, m = n + 1 + s := ⟨m - (n + 1), by omega⟩
  rw [rk_pow_cancel hq]
  exact prod_eq_zero (i := s) (mem_range.2 (by omega))
    (by rw [← mul_pow, mul_comm qi q, hq, one_pow, sub_self])

/-- `(q^{n+1}q^{−m}; q)_c = (q)_c[n − m + c; c]_q` for `m ≤ n`. -/
lemma n6_t278_poch_pos {n m c : ℕ} (h : m ≤ n) :
    (q ^ (n + 1) * qi ^ m; q)_c = (q; q)_c * qChoose q (n - m + c) c := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  have e : q ^ (m + d + 1) * qi ^ m = q ^ (d + 1) := by
    rw [show m + d + 1 = (d + 1) + m by ring, pow_add, mul_assoc, ← mul_pow, hq, one_pow,
      mul_one]
  rw [e, n6_t278_poch_shift, Nat.add_sub_cancel_left]

/-- The `j`-sum of the first kind: for `m ≤ c`,
`Σ_j (−1)^j[c; j]q^{j(j−1)/2+(1−m)j} Σ_{n<N} a_n q^{−n(n+1)−(c−j)n} =
(q)_c Σ_{n=m}^{N−1} a_n q^{−n(n+1)−cn}[n − m + c; c]`. -/
lemma n6_t278_coreA (a : ℕ → R) (m c N : ℕ) (hm : m ≤ c) :
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
      n6_t278_GA qi a (c - j) N = (q; q)_c * n6_t278_SA q qi a N m c := by
  have step1 : ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) *
      qi ^ (m * j) * n6_t278_GA qi a (c - j) N =
      ∑ n ∈ range N, a n * qi ^ (n * (n + 1) + c * n) * (q ^ (n + 1) * qi ^ m; q)_c := by
    simp only [n6_t278_GA, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [qPochhammer_eq_sum_qChoose, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ c := by have := mem_range.1 hj; omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [Nat.add_sub_cancel_left]
    have key := n6_t278_pw hq (a := j) (b := n * (n + 1) + e * n) (c := (n + 1) * j)
      (d := n * (n + 1) + (j + e) * n) (by ring)
    rw [neg_pow (q ^ (n + 1) * qi ^ m), mul_pow, ← pow_mul, ← pow_mul]
    linear_combination ((-1) ^ j * qChoose q (j + e) j * q ^ j.choose 2 * qi ^ (m * j) * a n) *
      key
  have hsub : Ico m N ⊆ range N := fun x hx ↦ mem_range.2 (mem_Ico.1 hx).2
  rw [step1, n6_t278_SA, mul_sum, ← sum_subset hsub]
  · refine sum_congr rfl fun n hn ↦ ?_
    rw [n6_t278_poch_pos hq (mem_Ico.1 hn).1]
    ring
  · intro x hx hx'
    have h1 := mem_range.1 hx
    simp only [mem_Ico, not_and, not_lt] at hx'
    rw [n6_t278_poch_zero hq (by by_contra h; exact absurd (hx' (by omega)) (by omega)) hm,
      mul_zero]

/-- The `j`-sum of the second kind: for `m ≤ c`,
`Σ_j (−1)^j[c; j]q^{j(j−1)/2+(1−m)j+j−c−1} Σ_{r<N} a_r q^{−r(r+1)−(c+1−j)r} =
(q)_c Σ_{n=max(1,m)}^{N} a_{n−1} q^{−n²−cn}[n − m + c; c]`. -/
lemma n6_t278_coreB (a : ℕ → R) (m c N : ℕ) (hm : m ≤ c) :
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
      qi ^ (m * j + c + 1) * n6_t278_GA qi a (c + 1 - j) N =
      (q; q)_c * n6_t278_SB q qi a N m c := by
  have step1 : ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
      qi ^ (m * j + c + 1) * n6_t278_GA qi a (c + 1 - j) N =
      ∑ r ∈ range N, a r * qi ^ ((r + 1) ^ 2 + c * (r + 1)) *
        (q ^ (r + 1 + 1) * qi ^ m; q)_c := by
    simp only [n6_t278_GA, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [qPochhammer_eq_sum_qChoose, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ c := by have := mem_range.1 hj; omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [show j + e + 1 - j = e + 1 by omega]
    have key := n6_t278_pw hq (a := 2 * j) (b := j + e + 1 + (r * (r + 1) + (e + 1) * r))
      (c := (r + 1 + 1) * j) (d := (r + 1) ^ 2 + (j + e) * (r + 1)) (by ring)
    rw [neg_pow (q ^ (r + 1 + 1) * qi ^ m), mul_pow, ← pow_mul, ← pow_mul]
    linear_combination ((-1) ^ j * qChoose q (j + e) j * q ^ j.choose 2 * qi ^ (m * j) * a r) *
      key
  have hsub : Ico (m - 1) N ⊆ range N := fun x hx ↦ mem_range.2 (mem_Ico.1 hx).2
  rw [step1, n6_t278_SB, mul_sum, ← sum_subset hsub]
  · refine sum_congr rfl fun r hr ↦ ?_
    rw [n6_t278_poch_pos hq (show m ≤ r + 1 by have := (mem_Ico.1 hr).1; omega)]
    ring
  · intro x hx hx'
    have h1 := mem_range.1 hx
    simp only [mem_Ico, not_and, not_lt] at hx'
    rw [n6_t278_poch_zero hq (by by_contra h; exact absurd (hx' (by omega)) (by omega)) hm,
      mul_zero]

/-! ### Exchange: `F^{(M)}` as a sum over tuples -/

/-- `Σ_{n<M} a_n q^{−n(n+1)} H_n(k, ℓ; 0; q⁻¹) = Σ_{valid, m ≤ M−1} q^{e₀}Π⋯ Σ_{n=m}^{M−1} ⋯`. -/
lemma n6_t278_exchA (a : ℕ → R) (k ℓ M : ℕ) :
    ∑ n ∈ range M, a n * qi ^ (n * (n + 1)) * n6_t278_H qi k ℓ 0 n =
      n6_t278_cs (n6_t278_facR q qi 0) 0 ℓ (M - 1)
        (fun m c ↦ q ^ (m * c) * n6_t278_SA q qi a M m c) (k - 1) 0 0 0 := by
  simp only [n6_t278_H_eq hq]
  rw [n6_t278_cs_exch (n6_t278_facR q qi 0) 0 ℓ (fun n ↦ a n * qi ^ (n * (n + 1))) (fun n ↦ n)
    (fun n m c ↦ qi ^ ((n - m) * c) * qChoose q (n - m + c) c) M (M - 1)
    (fun x hx ↦ by omega)]
  congr 1
  funext m c
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, n6_t278_SA, mul_sum]
  have hf : (range M).filter (fun x ↦ m ≤ x) = Ico m M := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hf]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by have := (mem_Ico.1 hn).1; omega⟩
  rw [Nat.add_sub_cancel_left]
  have key := n6_t278_pw hq (a := 0) (b := (m + d) * (m + d + 1) + d * c) (c := m * c)
    (d := (m + d) * (m + d + 1) + c * (m + d)) (by ring)
  rw [pow_zero, one_mul] at key
  linear_combination (a (m + d) * qChoose q (d + c) c) * key

/-- `Σ_{r<M} a_r q^{−(r+1)²} H_{r+1}(k, ℓ; 1; q⁻¹) = Σ_{valid, m ≤ M} q^{e₀′}Π⋯ Σ_n ⋯`. -/
lemma n6_t278_exchB (a : ℕ → R) (k ℓ M : ℕ) :
    ∑ r ∈ range M, a r * qi ^ ((r + 1) ^ 2) * n6_t278_H qi k ℓ 1 (r + 1) =
      n6_t278_cs (n6_t278_facR q qi 1) 1 ℓ M
        (fun m c ↦ q ^ (m * c) * n6_t278_SB q qi a M m c) (k - 1) 0 0 0 := by
  simp only [n6_t278_H_eq hq]
  rw [n6_t278_cs_exch (n6_t278_facR q qi 1) 1 ℓ (fun r ↦ a r * qi ^ ((r + 1) ^ 2))
    (fun r ↦ r + 1) (fun r m c ↦ qi ^ ((r + 1 - m) * c) * qChoose q (r + 1 - m + c) c) M M
    (fun x hx ↦ by omega)]
  congr 1
  funext m c
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, n6_t278_SB, mul_sum]
  have hf : (range M).filter (fun x ↦ m ≤ x + 1) = Ico (m - 1) M := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hf]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨d, hd⟩ : ∃ d, r + 1 = m + d := ⟨r + 1 - m, by have := (mem_Ico.1 hr).1; omega⟩
  rw [hd, Nat.add_sub_cancel_left]
  have key := n6_t278_pw hq (a := 0) (b := (m + d) ^ 2 + d * c) (c := m * c)
    (d := (m + d) ^ 2 + c * (m + d)) (by ring)
  rw [pow_zero, one_mul] at key
  linear_combination (a r * qChoose q (d + c) c) * key

/-! ### One tuple -/

/-- The inner sum of the first kind with lattice values `vals κ = 𝒢-type + (q)_c E·A κ`. -/
lemma n6_t278_tupleA (a vals A : ℕ → R) (E : R) (M m c : ℕ) (hm : m ≤ c)
    (hv : ∀ κ, vals κ = n6_t278_GA qi a κ (M + c) + (q; q)_c * E * A κ) :
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
        vals (c - j) =
      (q; q)_c * (n6_t278_SA q qi a (M + c) m c + E * ∑ j ∈ range (c + 1), (-1) ^ j *
        qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j)) := by
  have h : ∀ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
      vals (c - j) = (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
        n6_t278_GA qi a (c - j) (M + c) + (q; q)_c * E * ((-1) ^ j * qChoose q c j *
          q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j)) := fun j _ ↦ by rw [hv]; ring
  rw [sum_congr rfl h, sum_add_distrib, n6_t278_coreA hq a m c (M + c) hm, ← mul_sum]
  ring

/-- The inner sum of the second kind with lattice values `vals κ = 𝒢-type + (q)_c E·A κ`. -/
lemma n6_t278_tupleB (a vals A : ℕ → R) (E : R) (M m c : ℕ) (hm : m ≤ c)
    (hv : ∀ κ, vals κ = n6_t278_GA qi a κ (M + c) + (q; q)_c * E * A κ) :
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
        qi ^ (m * j + c + 1) * vals (c + 1 - j) =
      (q; q)_c * (n6_t278_SB q qi a (M + c) m c + E * ∑ j ∈ range (c + 1), (-1) ^ j *
        qChoose q c j * q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) * A (c + 1 - j)) := by
  have h : ∀ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
      qi ^ (m * j + c + 1) * vals (c + 1 - j) = (-1) ^ j * qChoose q c j *
        q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) * n6_t278_GA qi a (c + 1 - j) (M + c) +
          (q; q)_c * E * ((-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
            qi ^ (m * j + c + 1) * A (c + 1 - j)) := fun j _ ↦ by rw [hv]; ring
  rw [sum_congr rfl h, sum_add_distrib, n6_t278_coreB hq a m c (M + c) hm, ← mul_sum]
  ring

omit hq in
/-- Dropping the terms `n ≥ M` of `Σ_{n=m}^{M+c−1}` modulo `D` when `D ∣ a_n` for `n ≥ M`. -/
lemma n6_t278_modA (a : ℕ → R) (D : R) (M : ℕ) (hD : ∀ n, M ≤ n → D ∣ a n) (m c : ℕ) :
    ∃ d, n6_t278_SA q qi a (M + c) m c = n6_t278_SA q qi a M m c + D * d := by
  rw [n6_t278_SA, ← sum_filter_add_sum_filter_not (Ico m (M + c)) (fun n ↦ n < M)]
  have hf : (Ico m (M + c)).filter (fun n ↦ n < M) = Ico m M := by
    ext x; simp only [mem_filter, mem_Ico]; omega
  rw [hf]
  obtain ⟨d, hd⟩ : D ∣ ∑ n ∈ (Ico m (M + c)).filter (fun n ↦ ¬ n < M),
      a n * qi ^ (n * (n + 1) + c * n) * qChoose q (n - m + c) c :=
    dvd_sum fun n hn ↦ by
      have := (mem_filter.1 hn).2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hD n (by omega)) _) _
  exact ⟨d, by rw [hd, n6_t278_SA]⟩

omit hq in
/-- Dropping the terms `r ≥ M` of `n6_t278_SB` modulo `D`. -/
lemma n6_t278_modB (a : ℕ → R) (D : R) (M : ℕ) (hD : ∀ n, M ≤ n → D ∣ a n) (m c : ℕ) :
    ∃ d, n6_t278_SB q qi a (M + c) m c = n6_t278_SB q qi a M m c + D * d := by
  rw [n6_t278_SB, ← sum_filter_add_sum_filter_not (Ico (m - 1) (M + c)) (fun n ↦ n < M)]
  have hf : (Ico (m - 1) (M + c)).filter (fun n ↦ n < M) = Ico (m - 1) M := by
    ext x; simp only [mem_filter, mem_Ico]; omega
  rw [hf]
  obtain ⟨d, hd⟩ : D ∣ ∑ n ∈ (Ico (m - 1) (M + c)).filter (fun n ↦ ¬ n < M),
      a n * qi ^ ((n + 1) ^ 2 + c * (n + 1)) * qChoose q (n + 1 - m + c) c :=
    dvd_sum fun n hn ↦ by
      have := (mem_filter.1 hn).2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hD n (by omega)) _) _
  exact ⟨d, by rw [hd, n6_t278_SB]⟩

omit hq in
/-- `(q)_{M+c} = (q)_c·((q)_M[M + c; M]_q)`. -/
lemma n6_t278_poch_split (M c : ℕ) :
    (q; q)_(M + c) = (q; q)_c * ((q; q)_M * qChoose q (M + c) M) := by
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show M ≤ M + c by omega)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h]; ring

omit hq in
/-- `(q²; q²)_{M+c} = (q)_c·((−q; q)_c (q²; q²)_M [M + c; M]_{q²})`. -/
lemma n6_t278_poch_split2 (M c : ℕ) :
    (q ^ 2; q ^ 2)_(M + c) =
      (q; q)_c * ((-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M) := by
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q ^ 2) (show M ≤ M + c by omega)
  rw [Nat.add_sub_cancel_left, n6_poch_sq q c] at h
  rw [← h]; ring

omit hq in
lemma n6_t278_FM_eq (κ N : ℕ) :
    2 * n6_FM q qi κ N = n6_t278_GA qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) κ N := by
  rw [n6_FM, n6_t278_GA, mul_sum]
  exact sum_congr rfl fun n _ ↦ by ring

/-- `F₁`: the numerator is `(q)_c` times the explicit quotient. -/
lemma n6_t278_N1_explicit (M m c : ℕ) (hm : m ≤ c) (A : ℕ → R)
    (hA : ∀ κ, rk_v340 q κ (M + c) 1 - t2_πv q κ =
      n6_GM q qi κ (M + c) + (q; q)_(M + c) * A κ) :
    n6_t278_N1 q qi M m c = (q; q)_c * (n6_t278_SA q qi (fun n ↦ (q; q)_n) (M + c) m c +
      (q; q)_M * qChoose q (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
        q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j)) :=
  n6_t278_tupleA hq (fun n ↦ (q; q)_n) (fun κ ↦ rk_v340 q κ (M + c) 1 - t2_πv q κ) A _ M m c hm
    fun κ ↦ by rw [hA κ, n6_t278_poch_split]; rfl

/-- `F₃`: the numerator is `(q)_c` times the explicit quotient. -/
lemma n6_t278_N3_explicit (M m c : ℕ) (hm : m ≤ c) (A : ℕ → R)
    (hA : ∀ κ, rk_v340 q κ (M + c) 1 - t2_πv q κ =
      n6_GM q qi κ (M + c) + (q; q)_(M + c) * A κ) :
    n6_t278_N3 q qi M m c = (q; q)_c * (n6_t278_SB q qi (fun n ↦ (q; q)_n) (M + c) m c +
      (q; q)_M * qChoose q (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
        q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) * A (c + 1 - j)) :=
  n6_t278_tupleB hq (fun n ↦ (q; q)_n) (fun κ ↦ rk_v340 q κ (M + c) 1 - t2_πv q κ) A _ M m c hm
    fun κ ↦ by rw [hA κ, n6_t278_poch_split]; rfl

/-- `F₂`: the numerator is `(q)_c` times the explicit quotient. -/
lemma n6_t278_N2_explicit (M m c : ℕ) (hm : m ≤ c) (A : ℕ → R)
    (hA : ∀ κ, n6_V2 q (M + c) κ = 2 * n6_FM q qi κ (M + c) + (q ^ 2; q ^ 2)_(M + c) * A κ) :
    n6_t278_N2 q qi M m c = (q; q)_c *
      (n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (M + c) m c +
        (-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1),
          (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j)) :=
  n6_t278_tupleA hq (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (fun κ ↦ n6_V2 q (M + c) κ) A _ M m c hm
    fun κ ↦ by rw [hA κ, n6_t278_poch_split2, n6_t278_FM_eq]

/-- `F₄`: the numerator is `(q)_c` times the explicit quotient. -/
lemma n6_t278_N4_explicit (M m c : ℕ) (hm : m ≤ c) (A : ℕ → R)
    (hA : ∀ κ, n6_V2 q (M + c) κ = 2 * n6_FM q qi κ (M + c) + (q ^ 2; q ^ 2)_(M + c) * A κ) :
    n6_t278_N4 q qi M m c = (q; q)_c *
      (n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (M + c) m c +
        (-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1),
          (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) *
            A (c + 1 - j)) :=
  n6_t278_tupleB hq (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (fun κ ↦ n6_V2 q (M + c) κ) A _ M m c hm
    fun κ ↦ by rw [hA κ, n6_t278_poch_split2, n6_t278_FM_eq]

lemma n6_t278_tuple1 (M m c : ℕ) (hm : m ≤ c) : ∃ Qt : R, (q; q)_c * Qt = n6_t278_N1 q qi M m c ∧
    ∃ d, Qt = n6_t278_SA q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * d := by
  choose A hA using fun κ ↦ (n6_theorem276_1.{_, 0} hq).1 κ (M + c)
  obtain ⟨d, hd⟩ := n6_t278_modA (q := q) (qi := qi) (fun n ↦ (q; q)_n) (q; q)_M M
    (fun n hn ↦ qPochhammer_dvd hn) m c
  refine ⟨_, (n6_t278_N1_explicit hq M m c hm A hA).symm, d + qChoose q (M + c) M *
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) *
      A (c - j), ?_⟩
  rw [hd]; ring

lemma n6_t278_tuple3 (M m c : ℕ) (hm : m ≤ c) : ∃ Qt : R, (q; q)_c * Qt = n6_t278_N3 q qi M m c ∧
    ∃ d, Qt = n6_t278_SB q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * d := by
  choose A hA using fun κ ↦ (n6_theorem276_1.{_, 0} hq).1 κ (M + c)
  obtain ⟨d, hd⟩ := n6_t278_modB (q := q) (qi := qi) (fun n ↦ (q; q)_n) (q; q)_M M
    (fun n hn ↦ qPochhammer_dvd hn) m c
  refine ⟨_, (n6_t278_N3_explicit hq M m c hm A hA).symm, d + qChoose q (M + c) M *
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) *
      qi ^ (m * j + c + 1) * A (c + 1 - j), ?_⟩
  rw [hd]; ring

lemma n6_t278_tuple2 (M m c : ℕ) (hm : m ≤ c) : ∃ Qt : R, (q; q)_c * Qt = n6_t278_N2 q qi M m c ∧
    ∃ d, Qt = n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * d := by
  choose A hA using fun κ ↦ (n6_theorem277_1 hq).1 κ (M + c)
  obtain ⟨d, hd⟩ := n6_t278_modA (q := q) (qi := qi) (fun n ↦ 2 * (q ^ 2; q ^ 2)_n)
    (q ^ 2; q ^ 2)_M M (fun n hn ↦ dvd_mul_of_dvd_right (qPochhammer_dvd hn) _) m c
  refine ⟨_, (n6_t278_N2_explicit hq M m c hm A hA).symm, d + (-q; q)_c *
    qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
      q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j), ?_⟩
  rw [hd]; ring

lemma n6_t278_tuple4 (M m c : ℕ) (hm : m ≤ c) : ∃ Qt : R, (q; q)_c * Qt = n6_t278_N4 q qi M m c ∧
    ∃ d, Qt = n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * d := by
  choose A hA using fun κ ↦ (n6_theorem277_1 hq).1 κ (M + c)
  obtain ⟨d, hd⟩ := n6_t278_modB (q := q) (qi := qi) (fun n ↦ 2 * (q ^ 2; q ^ 2)_n)
    (q ^ 2; q ^ 2)_M M (fun n hn ↦ dvd_mul_of_dvd_right (qPochhammer_dvd hn) _) m c
  refine ⟨_, (n6_t278_N4_explicit hq M m c hm A hA).symm, d + (-q; q)_c *
    qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
      q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) * A (c + 1 - j), ?_⟩
  rw [hd]; ring

/-! ### Sum over tuples -/

lemma n6_t278_cong1 (k ℓ M : ℕ) (Qt h : ℕ → ℕ → R)
    (hQ : ∀ m c, m ≤ c → Qt m c = n6_t278_SA q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * h m c) :
    n6_t278_rule q qi 0 k ℓ (M - 1) Qt =
      n6_t278_F1 q qi k ℓ M + (q; q)_M * n6_t278_rule q qi 0 k ℓ (M - 1) h := by
  rw [n6_t278_rule, n6_t278_cs_main _ 0 ℓ q (M - 1) (by norm_num) Qt _ h _ hQ, n6_t278_F1,
    n6_t278_exchA hq]
  rfl

lemma n6_t278_cong3 (k ℓ M : ℕ) (Qt h : ℕ → ℕ → R)
    (hQ : ∀ m c, m ≤ c → Qt m c = n6_t278_SB q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * h m c) :
    -n6_t278_rule q qi 1 k ℓ M Qt =
      n6_t278_F3 q qi k ℓ M + (q; q)_M * -n6_t278_rule q qi 1 k ℓ M h := by
  rw [n6_t278_rule, n6_t278_cs_main _ 1 ℓ q M le_rfl Qt _ h _ hQ, n6_t278_F3,
    n6_t278_exchB hq, n6_t278_rule]
  ring

lemma n6_t278_cong2 (k ℓ M : ℕ) (Qt h : ℕ → ℕ → R)
    (hQ : ∀ m c, m ≤ c → Qt m c =
      n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * h m c) :
    n6_t278_rule q qi 0 k ℓ (M - 1) Qt =
      2 * n6_t278_F2 q qi k ℓ M + (q ^ 2; q ^ 2)_M * n6_t278_rule q qi 0 k ℓ (M - 1) h := by
  have h2 : 2 * n6_t278_F2 q qi k ℓ M = ∑ n ∈ range M,
      2 * (q ^ 2; q ^ 2)_n * qi ^ (n * (n + 1)) * n6_t278_H qi k ℓ 0 n := by
    rw [n6_t278_F2, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [n6_t278_rule, n6_t278_cs_main _ 0 ℓ q (M - 1) (by norm_num) Qt _ h _ hQ, h2,
    n6_t278_exchA hq (fun n ↦ 2 * (q ^ 2; q ^ 2)_n)]
  rfl

lemma n6_t278_cong4 (k ℓ M : ℕ) (Qt h : ℕ → ℕ → R)
    (hQ : ∀ m c, m ≤ c → Qt m c =
      n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * h m c) :
    -n6_t278_rule q qi 1 k ℓ M Qt =
      n6_t278_F4 q qi k ℓ M + (q ^ 2; q ^ 2)_M * -n6_t278_rule q qi 1 k ℓ M h := by
  have h4 : n6_t278_F4 q qi k ℓ M = -∑ r ∈ range M,
      2 * (q ^ 2; q ^ 2)_r * qi ^ ((r + 1) ^ 2) * n6_t278_H qi k ℓ 1 (r + 1) := by
    rw [n6_t278_F4, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [n6_t278_rule, n6_t278_cs_main _ 1 ℓ q M le_rfl Qt _ h _ hQ, h4,
    n6_t278_exchB hq (fun n ↦ 2 * (q ^ 2; q ^ 2)_n), n6_t278_rule]
  ring

/-! ### Assembly -/

omit hq in
lemma n6_t278_choose (P : ℕ → ℕ → R → Prop) (h : ∀ m c, m ≤ c → ∃ x, P m c x) :
    ∃ f : ℕ → ℕ → R, ∀ m c, m ≤ c → P m c (f m c) := by
  classical
  exact ⟨fun m c ↦ if hm : m ≤ c then (h m c hm).choose else 0, fun m c hm ↦ by
    simp only [hm, ↓reduceDIte]; exact (h m c hm).choose_spec⟩

omit hq in
/-- From the per-tuple statement and the congruence of the rule sums to the two forms of the
tuple-sum statement (some quotient family; any quotient family when the `(q)_c` are regular). -/
lemma n6_t278_assemble (Nf S : ℕ → ℕ → R) (D F : R) (rl : (ℕ → ℕ → R) → R)
    (htuple : ∀ m c, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = Nf m c ∧ ∃ d, Qt = S m c + D * d)
    (hcong : ∀ Qt h : ℕ → ℕ → R, (∀ m c, m ≤ c → Qt m c = S m c + D * h m c) →
      ∃ d, rl Qt = F + D * d) :
    (∃ Qt : ℕ → ℕ → R, (∀ m c, m ≤ c → (q; q)_c * Qt m c = Nf m c) ∧
      ∃ d, rl Qt = F + D * d) ∧
    ((∀ c, IsLeftRegular (q; q)_c) → ∀ Qt : ℕ → ℕ → R,
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = Nf m c) → ∃ d, rl Qt = F + D * d) := by
  constructor
  · obtain ⟨Qt, hQt⟩ := n6_t278_choose
      (fun m c x ↦ (q; q)_c * x = Nf m c ∧ ∃ d, x = S m c + D * d) htuple
    obtain ⟨h, hh⟩ := n6_t278_choose (fun m c d ↦ Qt m c = S m c + D * d)
      fun m c hm ↦ (hQt m c hm).2
    exact ⟨Qt, fun m c hm ↦ (hQt m c hm).1, hcong Qt h hh⟩
  · intro hreg Qt hQt
    obtain ⟨h, hh⟩ := n6_t278_choose (fun m c d ↦ Qt m c = S m c + D * d) fun m c hm ↦ by
      obtain ⟨Q0, h1, d, hd⟩ := htuple m c hm
      exact ⟨d, by
        rw [← hd]
        exact hreg c (show (q; q)_c * Qt m c = (q; q)_c * Q0 by rw [hQt m c hm, h1])⟩
    exact hcong Qt h hh

omit hq in
lemma n6_t278_map_H {S : Type*} [CommRing S] (φ : R →+* S) (x : R) (k ℓ b n : ℕ) :
    φ (n6_t278_H x k ℓ b n) = n6_t278_H (φ x) k ℓ b n := by
  rw [n6_t278_H, n6_t278_map_cs, n6_t278_H]
  congr 1
  · funext p p' c
    simp only [n6_t278_facH, map_mul, map_pow, map_qChoose]
  · funext m c
    exact map_qChoose φ

omit hq in
lemma n6_t278_map_F1 {S : Type*} [CommRing S] (φ : R →+* S) (k ℓ M : ℕ) :
    φ (n6_t278_F1 q qi k ℓ M) = n6_t278_F1 (φ q) (φ qi) k ℓ M := by
  simp only [n6_t278_F1, map_sum, map_mul, map_pow, map_qPochhammer, n6_t278_map_H]

omit hq in
lemma n6_t278_map_F3 {S : Type*} [CommRing S] (φ : R →+* S) (k ℓ M : ℕ) :
    φ (n6_t278_F3 q qi k ℓ M) = n6_t278_F3 (φ q) (φ qi) k ℓ M := by
  simp only [n6_t278_F3, map_neg, map_sum, map_mul, map_pow, map_qPochhammer, n6_t278_map_H]

omit hq in
/-- `(ζ; ζ)_M = 0` at a primitive `m′`-th root of unity, `0 < m′ ≤ M`. -/
lemma n6_t278_poch_root {K : Type*} [Field K] {ζ : K} {m' M : ℕ} (h0 : 0 < m') (hle : m' ≤ M)
    (hζ : IsPrimitiveRoot ζ m') : (ζ; ζ)_M = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  obtain ⟨d, hd⟩ := qPochhammer_dvd (a := ζ) (q := ζ) hle
  rw [hd, qPochhammer_succ', ← pow_succ', hζ.pow_eq_one, sub_self, mul_zero, zero_mul]

omit hq in
/-- Specialising a congruence modulo `(q)_M` along `φ : R → K` at a root of unity. -/
lemma n6_t278_spec {K : Type*} [Field K] (φ : R →+* K) {m' M : ℕ} (h0 : 0 < m') (hle : m' ≤ M)
    (hζ : IsPrimitiveRoot (φ q) m') {X F d : R} (h : X = F + (q; q)_M * d) : φ X = φ F := by
  rw [h, map_add, map_mul, map_qPochhammer, n6_t278_poch_root h0 hle hζ, zero_mul, add_zero]

lemma n6_t278_map_qi {K : Type*} [Field K] (φ : R →+* K) : φ qi = (φ q)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, hq, map_one])

/-! ### Theorem 278 -/

/-- **Theorem 278 (1)** (v251), first BLR family `F₁`, `F₃`, all `k ≥ 1`, `1 ≤ ℓ ≤ k`, `M ≥ 1`:
the inner `j`-sum numerators are divisible by `(q)_c` (explicit quotient), each quotient is
congruent to its tuple's contribution modulo `(q)_M`, and
`2R_{k,ℓ}^{(M)} ≡ F₁^{(M)}(k, ℓ; q⁻¹)`, `2R_{k,ℓ}^{(3),(M)} ≡ F₃^{(M)}(k, ℓ; q⁻¹) (mod (q)_M)`;
at a root of unity `ζ` of order `≤ M` the rule sums equal the terminating `F₁, F₃` at `ζ⁻¹`.

[formalises: v251 Theorem 278 (1)]

Scope: in any commutative ring `R` with `q·qi = 1` (`qi = q⁻¹`; e.g. `ℤ[q, q⁻¹]`), for all
`k, ℓ, M` (the text's `k ≥ 1`, `1 ≤ ℓ ≤ k`, `M ≥ 1` are not needed; `k = 1` is the empty
tuple). Valid tuples are summed by the chain recursion `n6_t278_cs` (state `(n_i, c_i)`, every
`c_i ≥ 0` checked); `H_n(k, ℓ; b; x)` is `n6_t278_H`, `F₁^{(M)}, F₃^{(M)}` are `n6_t278_F1`,
`n6_t278_F3` (with `n = r + 1` in `F₃`), `2u_{−κ}^{(N)} = rk_v340 q κ N 1 − t2_πv q κ` (Theorem
276), the numerators are `n6_t278_N1`, `n6_t278_N3` (`q^{(1−m)j}` as `q^j·qi^{mj}`, and the
`F₃` numerator without the outer minus). Since `(q)_c` cannot be inverted in `R`, the rule sum
`n6_t278_rule q qi b k ℓ N Qt` takes a quotient family `Qt(m, c)` (`q^{e₀} = q^{mc}·q^{−(…)}`,
the outer minus of `R^{(3)}` written in front); the clauses are: the explicit quotient of each
numerator for every `m ≤ c` (every valid tuple has `m ≤ c`, `n6_t278_cs_congr`), given any
quotients `A` of Theorem 276 (1) at level `M + c`; its congruence to the tuple's contribution
`Σ_{n=m}^{M−1}(q)_n q^{−n(n+1)−cn}[n−m+c; c]` (`n6_t278_SA`, resp. `n6_t278_SB`); a quotient
family with the tuple-sum congruences (“thus `2R^{(M)} ∈ ℤ[q, q⁻¹]`”); and, when every `(q)_c`
is a non-zero-divisor (as in the domain `ℤ[q, q⁻¹]`, where the quotient is unique and this is
the text's statement), the congruences for every quotient family. The Habiro-ring statement is
read as these congruences for all `M`; the root-of-unity statement as their image under any
ring map `φ : R → K` to a field with `φ q` a primitive `m′`-th root of unity, `m′ ≤ M`, where
`(ζ; ζ)_M = 0` and `F₁^{(M)}(k, ℓ; ζ⁻¹)` is the terminating sum `F₁(k, ℓ; ζ⁻¹)`. -/
theorem n6_t278_part1 :
    (∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, rk_v340 q κ (M + c) 1 - t2_πv q κ =
        n6_GM q qi κ (M + c) + (q; q)_(M + c) * A κ) →
      n6_t278_N1 q qi M m c = (q; q)_c * (n6_t278_SA q qi (fun n ↦ (q; q)_n) (M + c) m c +
        (q; q)_M * qChoose q (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
          q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j))) ∧
    (∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, rk_v340 q κ (M + c) 1 - t2_πv q κ =
        n6_GM q qi κ (M + c) + (q; q)_(M + c) * A κ) →
      n6_t278_N3 q qi M m c = (q; q)_c * (n6_t278_SB q qi (fun n ↦ (q; q)_n) (M + c) m c +
        (q; q)_M * qChoose q (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
          q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) * A (c + 1 - j))) ∧
    (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N1 q qi M m c ∧
      ∃ d, Qt = n6_t278_SA q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * d) ∧
    (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N3 q qi M m c ∧
      ∃ d, Qt = n6_t278_SB q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * d) ∧
    (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N1 q qi M m c) ∧
      (∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt = n6_t278_F1 q qi k ℓ M + (q; q)_M * d) ∧
      ∀ {K : Type*} [Field K] (φ : R →+* K) (m' : ℕ), 0 < m' → m' ≤ M →
        IsPrimitiveRoot (φ q) m' →
          φ (n6_t278_rule q qi 0 k ℓ (M - 1) Qt) = n6_t278_F1 (φ q) (φ q)⁻¹ k ℓ M) ∧
    (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N3 q qi M m c) ∧
      (∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F3 q qi k ℓ M + (q; q)_M * d) ∧
      ∀ {K : Type*} [Field K] (φ : R →+* K) (m' : ℕ), 0 < m' → m' ≤ M →
        IsPrimitiveRoot (φ q) m' →
          φ (-n6_t278_rule q qi 1 k ℓ M Qt) = n6_t278_F3 (φ q) (φ q)⁻¹ k ℓ M) ∧
    ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N1 q qi M m c) →
        ∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt = n6_t278_F1 q qi k ℓ M + (q; q)_M * d) ∧
    ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N3 q qi M m c) →
        ∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F3 q qi k ℓ M + (q; q)_M * d) := by
  have a1 := fun k ℓ M ↦ n6_t278_assemble (q := q) (n6_t278_N1 q qi M)
    (n6_t278_SA q qi (fun n ↦ (q; q)_n) M) (q; q)_M (n6_t278_F1 q qi k ℓ M)
    (fun Qt ↦ n6_t278_rule q qi 0 k ℓ (M - 1) Qt) (fun m c hm ↦ n6_t278_tuple1 hq M m c hm)
    fun Qt h hh ↦ ⟨_, n6_t278_cong1 hq k ℓ M Qt h hh⟩
  have a3 := fun k ℓ M ↦ n6_t278_assemble (q := q) (n6_t278_N3 q qi M)
    (n6_t278_SB q qi (fun n ↦ (q; q)_n) M) (q; q)_M (n6_t278_F3 q qi k ℓ M)
    (fun Qt ↦ -n6_t278_rule q qi 1 k ℓ M Qt) (fun m c hm ↦ n6_t278_tuple3 hq M m c hm)
    fun Qt h hh ↦ ⟨_, n6_t278_cong3 hq k ℓ M Qt h hh⟩
  refine ⟨fun M m c hm A hA ↦ n6_t278_N1_explicit hq M m c hm A hA,
    fun M m c hm A hA ↦ n6_t278_N3_explicit hq M m c hm A hA,
    fun M m c hm ↦ n6_t278_tuple1 hq M m c hm, fun M m c hm ↦ n6_t278_tuple3 hq M m c hm,
    fun k ℓ M ↦ ?_, fun k ℓ M ↦ ?_, fun hreg k ℓ M ↦ (a1 k ℓ M).2 hreg,
    fun hreg k ℓ M ↦ (a3 k ℓ M).2 hreg⟩
  · obtain ⟨Qt, h1, d, hd⟩ := (a1 k ℓ M).1
    refine ⟨Qt, h1, ⟨d, hd⟩, fun {K} _ φ m' h0 hle hζ ↦ ?_⟩
    rw [n6_t278_spec φ h0 hle hζ hd, n6_t278_map_F1, n6_t278_map_qi hq]
  · obtain ⟨Qt, h1, d, hd⟩ := (a3 k ℓ M).1
    refine ⟨Qt, h1, ⟨d, hd⟩, fun {K} _ φ m' h0 hle hζ ↦ ?_⟩
    rw [n6_t278_spec φ h0 hle hζ hd, n6_t278_map_F3, n6_t278_map_qi hq]

/-- **Theorem 278 (2)** (v251), second BLR family `F₂`, `F₄`, all `k ≥ 1`, `1 ≤ ℓ ≤ k`, `M ≥ 1`:
the inner numerators (lattice values `2V_{j−c}^{(M+c)}`, `2V_{j−c−1}^{(M+c)}`) are divisible by
`(q)_c`, and `2 rule^{(M)}(F₂(k, ℓ)) ≡ 2F₂^{(M)}(k, ℓ; q⁻¹)`,
`rule^{(M)}(F₄(k, ℓ)) ≡ F₄^{(M)}(k, ℓ; q⁻¹)` modulo `(q²; q²)_M`, hence modulo `(q)_M`.

[formalises: v251 Theorem 278 (2)]

Scope: as for `n6_t278_part1` (any commutative ring with `q·qi = 1`, all `k, ℓ, M`, chains via
`n6_t278_cs`, quotient families `Qt` in the rule sums `n6_t278_rule`, the version for every
quotient family when the `(q)_c` are non-zero-divisors); `2V_{−κ}^{(N)}` is `n6_V2 q N κ`
(Theorem 277), the numerators are `n6_t278_N2`, `n6_t278_N4` (the latter without the outer
minus), the explicit quotients are given for any quotients `A` of Theorem 277 (1) at level
`M + c`, `F₂^{(M)}, F₄^{(M)}` are `n6_t278_F2`, `n6_t278_F4`; per tuple the quotient is
congruent to `2Σ_{n=m}^{M−1}(q²; q²)_n q^{−n(n+1)−cn}[n−m+c; c]` (resp. the `F₄` analogue)
modulo `(q²; q²)_M`. -/
theorem n6_t278_part2 :
    (∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, n6_V2 q (M + c) κ =
        2 * n6_FM q qi κ (M + c) + (q ^ 2; q ^ 2)_(M + c) * A κ) →
      n6_t278_N2 q qi M m c = (q; q)_c *
        (n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (M + c) m c +
          (-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1),
            (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j))) ∧
    (∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, n6_V2 q (M + c) κ =
        2 * n6_FM q qi κ (M + c) + (q ^ 2; q ^ 2)_(M + c) * A κ) →
      n6_t278_N4 q qi M m c = (q; q)_c *
        (n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (M + c) m c +
          (-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1),
            (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) *
              A (c + 1 - j))) ∧
    (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N2 q qi M m c ∧
      ∃ d, Qt = n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * d) ∧
    (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N4 q qi M m c ∧
      ∃ d, Qt = n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * d) ∧
    (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N2 q qi M m c) ∧
      (∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt =
        2 * n6_t278_F2 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) ∧
      ∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt = 2 * n6_t278_F2 q qi k ℓ M + (q; q)_M * d) ∧
    (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N4 q qi M m c) ∧
      (∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F4 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) ∧
      ∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F4 q qi k ℓ M + (q; q)_M * d) ∧
    ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N2 q qi M m c) →
        ∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt =
          2 * n6_t278_F2 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) ∧
    ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
      (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N4 q qi M m c) →
        ∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F4 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) := by
  have a2 := fun k ℓ M ↦ n6_t278_assemble (q := q) (n6_t278_N2 q qi M)
    (n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M) (q ^ 2; q ^ 2)_M
    (2 * n6_t278_F2 q qi k ℓ M) (fun Qt ↦ n6_t278_rule q qi 0 k ℓ (M - 1) Qt)
    (fun m c hm ↦ n6_t278_tuple2 hq M m c hm) fun Qt h hh ↦ ⟨_, n6_t278_cong2 hq k ℓ M Qt h hh⟩
  have a4 := fun k ℓ M ↦ n6_t278_assemble (q := q) (n6_t278_N4 q qi M)
    (n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M) (q ^ 2; q ^ 2)_M
    (n6_t278_F4 q qi k ℓ M) (fun Qt ↦ -n6_t278_rule q qi 1 k ℓ M Qt)
    (fun m c hm ↦ n6_t278_tuple4 hq M m c hm) fun Qt h hh ↦ ⟨_, n6_t278_cong4 hq k ℓ M Qt h hh⟩
  refine ⟨fun M m c hm A hA ↦ n6_t278_N2_explicit hq M m c hm A hA,
    fun M m c hm A hA ↦ n6_t278_N4_explicit hq M m c hm A hA,
    fun M m c hm ↦ n6_t278_tuple2 hq M m c hm, fun M m c hm ↦ n6_t278_tuple4 hq M m c hm,
    fun k ℓ M ↦ ?_, fun k ℓ M ↦ ?_, fun hreg k ℓ M ↦ (a2 k ℓ M).2 hreg,
    fun hreg k ℓ M ↦ (a4 k ℓ M).2 hreg⟩
  · obtain ⟨Qt, h1, d, hd⟩ := (a2 k ℓ M).1
    exact ⟨Qt, h1, ⟨d, hd⟩, (-q; q)_M * d, by rw [hd, n6_poch_sq]; ring⟩
  · obtain ⟨Qt, h1, d, hd⟩ := (a4 k ℓ M).1
    exact ⟨Qt, h1, ⟨d, hd⟩, (-q; q)_M * d, by rw [hd, n6_poch_sq]; ring⟩

/-- **Theorem 278** (v251): both BLR families, all `k ≥ 1`, `1 ≤ ℓ ≤ k`, `M ≥ 1` — the inner
`j`-sum numerators of the rules of v101 §1 and v196 §4 are divisible by `(q)_c`, the rule sums
lie in `ℤ[q, q⁻¹]`, `2R_{k,ℓ}^{(M)} ≡ F₁^{(M)}(k, ℓ; q⁻¹)`, `2R_{k,ℓ}^{(3),(M)} ≡ F₃^{(M)}`
modulo `(q)_M`, with the specialisation at roots of unity, and
`2 rule^{(M)}(F₂) ≡ 2F₂^{(M)}`, `rule^{(M)}(F₄) ≡ F₄^{(M)}` modulo `(q²; q²)_M` and `(q)_M`.
The conjunction of `n6_t278_part1` and `n6_t278_part2`.

[formalises: v251 Theorem 278]

Scope: the conjunction of the statements of `n6_t278_part1` (Theorem 278 (1)) and
`n6_t278_part2` (Theorem 278 (2)), with their scope: any commutative ring with `q·qi = 1`, all
`k, ℓ, M`; tuples via the chain recursion `n6_t278_cs`; division by `(q)_c` as an explicit
quotient and as quotient families `Qt` (for every quotient family when the `(q)_c` are
non-zero-divisors, as in `ℤ[q, q⁻¹]`); the Habiro-ring statement as the congruences for all `M`,
the root-of-unity statement as their image under ring maps to fields with `φ q` a primitive
`m′`-th root of unity, `m′ ≤ M`, where `(ζ; ζ)_M = 0`. -/
theorem n6_t278_theorem278 :
    ((∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, rk_v340 q κ (M + c) 1 - t2_πv q κ =
          n6_GM q qi κ (M + c) + (q; q)_(M + c) * A κ) →
        n6_t278_N1 q qi M m c = (q; q)_c * (n6_t278_SA q qi (fun n ↦ (q; q)_n) (M + c) m c +
          (q; q)_M * qChoose q (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
            q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j))) ∧
      (∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, rk_v340 q κ (M + c) 1 - t2_πv q κ =
          n6_GM q qi κ (M + c) + (q; q)_(M + c) * A κ) →
        n6_t278_N3 q qi M m c = (q; q)_c * (n6_t278_SB q qi (fun n ↦ (q; q)_n) (M + c) m c +
          (q; q)_M * qChoose q (M + c) M * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
            q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) * A (c + 1 - j))) ∧
      (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N1 q qi M m c ∧
        ∃ d, Qt = n6_t278_SA q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * d) ∧
      (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N3 q qi M m c ∧
        ∃ d, Qt = n6_t278_SB q qi (fun n ↦ (q; q)_n) M m c + (q; q)_M * d) ∧
      (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N1 q qi M m c) ∧
        (∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt = n6_t278_F1 q qi k ℓ M + (q; q)_M * d) ∧
        ∀ {K : Type*} [Field K] (φ : R →+* K) (m' : ℕ), 0 < m' → m' ≤ M →
          IsPrimitiveRoot (φ q) m' →
            φ (n6_t278_rule q qi 0 k ℓ (M - 1) Qt) = n6_t278_F1 (φ q) (φ q)⁻¹ k ℓ M) ∧
      (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N3 q qi M m c) ∧
        (∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F3 q qi k ℓ M + (q; q)_M * d) ∧
        ∀ {K : Type*} [Field K] (φ : R →+* K) (m' : ℕ), 0 < m' → m' ≤ M →
          IsPrimitiveRoot (φ q) m' →
            φ (-n6_t278_rule q qi 1 k ℓ M Qt) = n6_t278_F3 (φ q) (φ q)⁻¹ k ℓ M) ∧
      ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N1 q qi M m c) →
          ∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt = n6_t278_F1 q qi k ℓ M + (q; q)_M * d) ∧
      ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N3 q qi M m c) →
          ∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F3 q qi k ℓ M + (q; q)_M * d)) ∧
    ((∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, n6_V2 q (M + c) κ =
          2 * n6_FM q qi κ (M + c) + (q ^ 2; q ^ 2)_(M + c) * A κ) →
        n6_t278_N2 q qi M m c = (q; q)_c *
          (n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (M + c) m c +
            (-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1),
              (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + j) * qi ^ (m * j) * A (c - j))) ∧
      (∀ M m c : ℕ, m ≤ c → ∀ A : ℕ → R, (∀ κ, n6_V2 q (M + c) κ =
          2 * n6_FM q qi κ (M + c) + (q ^ 2; q ^ 2)_(M + c) * A κ) →
        n6_t278_N4 q qi M m c = (q; q)_c *
          (n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) (M + c) m c +
            (-q; q)_c * (q ^ 2; q ^ 2)_M * qChoose (q ^ 2) (M + c) M * ∑ j ∈ range (c + 1),
              (-1) ^ j * qChoose q c j * q ^ (j.choose 2 + 2 * j) * qi ^ (m * j + c + 1) *
                A (c + 1 - j))) ∧
      (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N2 q qi M m c ∧
        ∃ d, Qt = n6_t278_SA q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * d) ∧
      (∀ M m c : ℕ, m ≤ c → ∃ Qt : R, (q; q)_c * Qt = n6_t278_N4 q qi M m c ∧
        ∃ d, Qt = n6_t278_SB q qi (fun n ↦ 2 * (q ^ 2; q ^ 2)_n) M m c + (q ^ 2; q ^ 2)_M * d) ∧
      (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N2 q qi M m c) ∧
        (∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt =
          2 * n6_t278_F2 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) ∧
        ∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt = 2 * n6_t278_F2 q qi k ℓ M + (q; q)_M * d) ∧
      (∀ k ℓ M : ℕ, ∃ Qt : ℕ → ℕ → R,
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N4 q qi M m c) ∧
        (∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F4 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) ∧
        ∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F4 q qi k ℓ M + (q; q)_M * d) ∧
      ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N2 q qi M m c) →
          ∃ d, n6_t278_rule q qi 0 k ℓ (M - 1) Qt =
            2 * n6_t278_F2 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d) ∧
      ((∀ c, IsLeftRegular (q; q)_c) → ∀ (k ℓ M : ℕ) (Qt : ℕ → ℕ → R),
        (∀ m c, m ≤ c → (q; q)_c * Qt m c = n6_t278_N4 q qi M m c) →
          ∃ d, -n6_t278_rule q qi 1 k ℓ M Qt = n6_t278_F4 q qi k ℓ M + (q ^ 2; q ^ 2)_M * d)) :=
  ⟨n6_t278_part1 hq, n6_t278_part2 hq⟩

end unit

end MockTheta.N6
