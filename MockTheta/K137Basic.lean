module

public import Mathlib.RingTheory.LaurentSeries
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# k = 4 (v137–v142): Gaussian binomials with integer arguments and the double sums

Notation of v137 (`docs/addendum-v137.md`): `Q ∈ K`, `Q ≠ 0`, a field. `[n; k]` is the Gaussian
binomial in `Q`, zero unless `0 ≤ k ≤ n` (`kf_gb`). For integers `ε, δ, M, κ`

  `P^{(ε,δ)}_{M,κ} = Σ_{a,d≥0} Q^{E}·[d+ε; 2a+ε]·[M+a+ε+δ; 2d+ε+δ]`,
  `E = 2(a²−ad+d²) + (ε−δ)a + (ε+2δ−κ)d`  (`kf_P`),

and `L_{M,κ}` is `P^{(0,0)}_{M,κ}` with `[d+1; 2a]` in place of `[d; 2a]` (`kf_PL`),
`J_{M,κ} = P^{(0,0)}_{M,κ} − L_{M,κ}` (`kf_J`). The arrays of v137, v138 are
`K(i, m) = P_{i+m,2i}`, `J(i, m) = J_{i+m,2i}`, `K°(i, m) = P_{i+m+1,2i+1}`,
`J°(i, m) = J_{i+m+1,2i+1}`.

For the generating functions in `z` (v137 §2): `kf_e d N = Q^{2d²−d−2dN}·[N; 2d]` is the
coefficient of `zᴺ` in `1/((Qw; Q)_{2d}(1 − z))`, `w = 1/z`; `kf_psi d ∈ K⸨X⸩` is that series
(`kf_psi_mul_poch`), and `kf_psi_rec` is
`(Qw; Q)_{2d+2} = (Qw; Q)_{2d}·(1 − Q^{2d+1}w)(1 − Q^{2d+2}w)` read on the series.
-/

@[expose] public section

open Finset
open scoped LaurentSeries

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-! ## Gaussian binomials with integer arguments -/

/-- `[n; k]` for integers, zero unless `0 ≤ k ≤ n`. -/
def kf_gb (Q : K) (n k : ℤ) : K :=
  if 0 ≤ n ∧ 0 ≤ k then qChoose Q n.toNat k.toNat else 0

lemma kf_gb_nat (Q : K) (n k : ℕ) : kf_gb Q n k = qChoose Q n k := by
  simp [kf_gb]

lemma kf_gb_of_neg (Q : K) {n k : ℤ} (hk : k < 0) : kf_gb Q n k = 0 := by
  unfold kf_gb; split_ifs with h
  · omega
  · rfl

lemma kf_gb_of_neg_top (Q : K) {n k : ℤ} (hn : n < 0) : kf_gb Q n k = 0 := by
  unfold kf_gb; split_ifs with h
  · omega
  · rfl

lemma kf_gb_of_lt (Q : K) {n k : ℤ} (h : n < k) : kf_gb Q n k = 0 := by
  unfold kf_gb
  split_ifs with h'
  · exact qChoose_eq_zero_of_lt (by omega)
  · rfl

lemma kf_gb_ne_zero (Q : K) {n k : ℤ} (h : kf_gb Q n k ≠ 0) : 0 ≤ k ∧ k ≤ n := by
  refine ⟨?_, ?_⟩
  · by_contra h'; exact h (kf_gb_of_neg Q (by omega))
  · by_contra h'; exact h (kf_gb_of_lt Q (by omega))

lemma kf_gb_zero_right (Q : K) {n : ℤ} (hn : 0 ≤ n) : kf_gb Q n 0 = 1 := by
  simp [kf_gb, hn]

lemma kf_gb_self (Q : K) {n : ℤ} (hn : 0 ≤ n) : kf_gb Q n n = 1 := by
  simp [kf_gb, hn]

lemma kf_gb_zero_top (Q : K) (k : ℤ) : kf_gb Q 0 k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [kf_gb_of_neg Q h, show k ≠ 0 by omega]
  · simp [kf_gb]
  · simp [kf_gb_of_lt Q h, show k ≠ 0 by omega]

/-- Pascal's rule `[n+1; k] = [n; k−1] + Q^k·[n; k]` (`n ≥ 0`, every integer `k`). -/
lemma kf_gb_pascal (Q : K) {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    kf_gb Q (n + 1) k = kf_gb Q n (k - 1) + Q ^ k * kf_gb Q n k := by
  lift n to ℕ using hn
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [kf_gb_of_neg Q h, kf_gb_of_neg Q h, kf_gb_of_neg Q (by omega)]; ring
  · rw [kf_gb_of_neg Q (show (0 : ℤ) - 1 < 0 by norm_num),
      kf_gb_zero_right Q (show (0 : ℤ) ≤ n + 1 by omega),
      kf_gb_zero_right Q (show (0 : ℤ) ≤ n by omega)]; simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨k.toNat - 1, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, kf_gb_nat, kf_gb_nat,
      kf_gb_nat, qChoose_succ_succ, zpow_natCast]

/-- Pascal's rule `[n+1; k] = Q^{n+1−k}·[n; k−1] + [n; k]` (`n ≥ 0`, every integer `k`). -/
lemma kf_gb_pascal' (Q : K) {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    kf_gb Q (n + 1) k = Q ^ (n + 1 - k) * kf_gb Q n (k - 1) + kf_gb Q n k := by
  lift n to ℕ using hn
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [kf_gb_of_neg Q h, kf_gb_of_neg Q h, kf_gb_of_neg Q (by omega)]; ring
  · rw [kf_gb_of_neg Q (show (0 : ℤ) - 1 < 0 by norm_num),
      kf_gb_zero_right Q (show (0 : ℤ) ≤ n + 1 by omega),
      kf_gb_zero_right Q (show (0 : ℤ) ≤ n by omega)]; simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨k.toNat - 1, by omega⟩
    rcases lt_or_ge n j with hnj | hnj
    · rw [kf_gb_of_lt Q (by omega), kf_gb_of_lt Q (by omega), kf_gb_of_lt Q (by omega)]; ring
    obtain ⟨t, rfl⟩ : ∃ t, n = j + t := ⟨n - j, by omega⟩
    rw [show ((j + t : ℕ) : ℤ) + 1 = ((j + t + 1 : ℕ) : ℤ) by push_cast; ring,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
      show ((j + t + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = ((t : ℕ) : ℤ) by push_cast; ring,
      kf_gb_nat, kf_gb_nat, kf_gb_nat, zpow_natCast, qChoose_succ_succ',
      show j + t - j = t by omega]

/-- `[n; k] = [n; n − k]`. -/
lemma kf_gb_symm (Q : K) (n k : ℤ) : kf_gb Q n k = kf_gb Q n (n - k) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [kf_gb_of_neg_top Q hn, kf_gb_of_neg_top Q hn]
  rcases lt_or_ge k 0 with hk | hk
  · rw [kf_gb_of_neg Q hk, kf_gb_of_lt Q (by omega)]
  rcases lt_or_ge n k with hnk | hnk
  · rw [kf_gb_of_lt Q hnk, kf_gb_of_neg Q (by omega)]
  lift n to ℕ using hn
  lift k to ℕ using hk
  rw [show (n : ℤ) - k = ((n - k : ℕ) : ℤ) by omega, kf_gb_nat, kf_gb_nat,
    qChoose_symm (by omega)]

/-- `[n; k]` at `1/Q` is `Q^{−k(n−k)}·[n; k]`. -/
lemma kf_gb_inv (Q : K) (hQ : Q ≠ 0) (n k : ℤ) :
    kf_gb Q⁻¹ n k = Q ^ (-(k * (n - k))) * kf_gb Q n k := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [kf_gb_of_neg_top _ hn, kf_gb_of_neg_top _ hn]; ring
  lift n to ℕ using hn
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero, kf_gb_zero_top, kf_gb_zero_top]
    split_ifs with h
    · subst h; simp
    · ring
  | succ n ih =>
    rw [Nat.cast_succ, kf_gb_pascal _ (by omega), kf_gb_pascal' _ (by omega), ih, ih,
      inv_zpow', mul_add, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hQ, ← zpow_add₀ hQ]
    congr 3 <;> ring

/-! ## The coefficients of `1/((Qw; Q)_{2d}(1 − z))` -/

/-- `Q^{2d²−d−2dN}·[N; 2d]`, the coefficient of `zᴺ` in `1/((Qw; Q)_{2d}(1 − z))`. -/
def kf_e (Q : K) (d : ℕ) (N : ℤ) : K :=
  Q ^ (2 * (d : ℤ) ^ 2 - d - 2 * d * N) * kf_gb Q N (2 * d)

lemma kf_e_zero (Q : K) (N : ℤ) : kf_e Q 0 N = if 0 ≤ N then 1 else 0 := by
  unfold kf_e
  split_ifs with h
  · simp [kf_gb_zero_right Q h]
  · simp [kf_gb_of_neg_top Q (by omega : N < 0)]

lemma kf_e_eq_zero (Q : K) {d : ℕ} {N : ℤ} (h : N < 2 * d) : kf_e Q d N = 0 := by
  simp [kf_e, kf_gb_of_lt Q h]

/-- The recurrence behind `(Qw; Q)_{2d+2} = (Qw; Q)_{2d}·(1 − Q^{2d+1}w)(1 − Q^{2d+2}w)`. -/
lemma kf_e_rec (Q : K) (hQ : Q ≠ 0) (d : ℕ) (N : ℤ) :
    kf_e Q d N = kf_e Q (d + 1) N - (Q ^ (2 * d + 1) + Q ^ (2 * d + 2)) * kf_e Q (d + 1) (N + 1)
      + Q ^ (4 * d + 3) * kf_e Q (d + 1) (N + 2) := by
  rcases lt_or_ge N 0 with hN | hN
  · rw [kf_e_eq_zero Q (by omega), kf_e_eq_zero Q (by push_cast; omega),
      kf_e_eq_zero Q (by push_cast; omega), kf_e_eq_zero Q (by push_cast; omega)]; ring
  unfold kf_e
  have h1 := kf_gb_pascal' Q (n := N + 1) (by omega) (2 * ((d + 1 : ℕ) : ℤ))
  have h2 := kf_gb_pascal' Q (n := N) hN (2 * ((d + 1 : ℕ) : ℤ))
  have h3 := kf_gb_pascal' Q (n := N) hN (2 * ((d + 1 : ℕ) : ℤ) - 1)
  rw [show N + 1 + 1 = N + 2 by ring] at h1
  rw [h1, h2]
  rw [show N + 1 = N + 1 by rfl] at h3
  have h3' : kf_gb Q (N + 1) (2 * ((d + 1 : ℕ) : ℤ) - 1) - kf_gb Q N (2 * ((d + 1 : ℕ) : ℤ) - 1)
      = Q ^ (N + 1 - (2 * ((d + 1 : ℕ) : ℤ) - 1)) * kf_gb Q N (2 * (d : ℤ)) := by
    rw [h3, show 2 * ((d + 1 : ℕ) : ℤ) - 1 - 1 = 2 * (d : ℤ) by push_cast; ring]; ring
  have hk : kf_gb Q (N + 1) (2 * ((d + 1 : ℕ) : ℤ) - 1) =
      Q ^ (N + 1 - (2 * ((d + 1 : ℕ) : ℤ) - 1)) * kf_gb Q N (2 * (d : ℤ))
        + kf_gb Q N (2 * ((d + 1 : ℕ) : ℤ) - 1) := by rw [← h3']; ring
  rw [show N + 2 - 2 * ((d + 1 : ℕ) : ℤ) = N + 1 + 1 - 2 * ((d + 1 : ℕ) : ℤ) by ring, hk]
  have e : ∀ a b : ℤ, Q ^ a * Q ^ b = Q ^ (a + b) := fun a b ↦ (zpow_add₀ hQ a b).symm
  simp only [mul_add, add_mul, ← mul_assoc, e]
  simp only [← zpow_natCast, e]
  push_cast
  ring_nf

/-! ## The series `1/((Qw; Q)_{2d}(1 − z))` in `K⸨X⸩` -/

lemma kf_e_support (Q : K) (d : ℕ) : BddBelow (Function.support (kf_e Q d)) :=
  ⟨0, fun N hN ↦ by
    by_contra h
    exact hN (kf_e_eq_zero Q (by omega))⟩

/-- The Laurent series `Σ_N kf_e d N·zᴺ`, which is `1/((Qw; Q)_{2d}(1 − z))` (`kf_psi_mul_poch`). -/
noncomputable def kf_psi (Q : K) (d : ℕ) : K⸨X⸩ :=
  HahnSeries.ofSuppBddBelow (kf_e Q d) (kf_e_support Q d)

@[simp] lemma kf_psi_coeff (Q : K) (d : ℕ) (N : ℤ) : (kf_psi Q d).coeff N = kf_e Q d N := by
  simp [kf_psi]

/-- `c·wʲ` with `w = 1/z`, as a Laurent series in `z`. -/
noncomputable def kf_mon (j : ℤ) (c : K) : K⸨X⸩ := HahnSeries.single (-j) c

/-- `w = 1/z`. -/
noncomputable abbrev kf_w : K⸨X⸩ := kf_mon 1 1

/-- `z`. -/
noncomputable abbrev kf_z : K⸨X⸩ := kf_mon (-1) 1

lemma kf_mon_mul_coeff (j : ℤ) (c : K) (f : K⸨X⸩) (N : ℤ) :
    (kf_mon j c * f).coeff N = c * f.coeff (N + j) := by
  rw [kf_mon, HahnSeries.coeff_single_mul, sub_neg_eq_add]

lemma kf_mon_mul_mon (i j : ℤ) (b c : K) : kf_mon i b * kf_mon j c = kf_mon (i + j) (b * c) := by
  rw [kf_mon, kf_mon, kf_mon, HahnSeries.single_mul_single, neg_add]

lemma kf_mon_add (j : ℤ) (b c : K) : kf_mon j (b + c) = kf_mon j b + kf_mon j c := by
  simp [kf_mon]

lemma kf_mon_zero_left (c : K) : kf_mon 0 c = HahnSeries.C c := by
  simp [kf_mon, HahnSeries.C_apply]

lemma kf_one_eq : (1 : K⸨X⸩) = kf_mon 0 1 := by
  simp [kf_mon]

lemma kf_mon_eq_C_mul (j : ℤ) (c : K) : kf_mon j c = HahnSeries.C c * kf_mon j 1 := by
  rw [← kf_mon_zero_left, kf_mon_mul_mon]; simp

lemma kf_z_mul_w : (kf_z : K⸨X⸩) * kf_w = 1 := by
  rw [kf_mon_mul_mon, kf_one_eq]; simp

/-- `1/((Qw; Q)_{2d}(1 − z))` and `1/((Qw; Q)_{2d+2}(1 − z))`: the recurrence `kf_e_rec`. -/
lemma kf_psi_rec (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_psi Q d = (1 - kf_mon 1 (Q ^ (2 * d + 1))) * (1 - kf_mon 1 (Q ^ (2 * d + 2))) *
      kf_psi Q (d + 1) := by
  have h : (1 - kf_mon 1 (Q ^ (2 * d + 1))) * (1 - kf_mon 1 (Q ^ (2 * d + 2))) =
      kf_mon 0 1 - kf_mon 1 (Q ^ (2 * d + 1) + Q ^ (2 * d + 2)) + kf_mon 2 (Q ^ (4 * d + 3)) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, kf_mon_mul_mon, ← pow_add,
      show 2 * d + 1 + (2 * d + 2) = 4 * d + 3 by ring, show (1 : ℤ) + 1 = 2 by norm_num,
      kf_mon_add, kf_one_eq]
    ring
  rw [h]
  ext N
  simp only [add_mul, sub_mul, HahnSeries.coeff_add, HahnSeries.coeff_sub, kf_mon_mul_coeff,
    kf_psi_coeff, kf_e_rec Q hQ d N]
  ring_nf

/-- `(Qw; Q)_{2d} = Π_{j=1}^{2d} (1 − Qʲw)`. -/
noncomputable def kf_poch (Q : K) (d : ℕ) : K⸨X⸩ :=
  ∏ j ∈ range (2 * d), (1 - kf_mon 1 (Q ^ (j + 1)))

/-- `kf_psi d` is `1/((Qw; Q)_{2d}(1 − z))`. -/
lemma kf_psi_mul_poch (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_psi Q d * (kf_poch Q d * (1 - kf_z)) = 1 := by
  induction d with
  | zero =>
    simp only [kf_poch, mul_zero, range_zero, prod_empty, one_mul]
    ext N
    rw [mul_sub, mul_one, HahnSeries.coeff_sub, mul_comm, kf_mon_mul_coeff, kf_psi_coeff,
      kf_psi_coeff, kf_e_zero, kf_e_zero, kf_one_eq, kf_mon, HahnSeries.coeff_single]
    split_ifs <;> first | omega | simp
  | succ d ih =>
    rw [kf_psi_rec Q hQ d, kf_poch] at ih
    rw [kf_poch, show 2 * (d + 1) = 2 * d + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      show 2 * d + 1 + 1 = 2 * d + 2 by ring]
    linear_combination ih

/-! ## The double sums -/

/-- `E_{ε,δ}(a, d; κ) = 2(a² − ad + d²) + (ε − δ)a + (ε + 2δ − κ)d`. -/
def kf_E (ε δ κ : ℤ) (a d : ℕ) : ℤ :=
  2 * ((a : ℤ) ^ 2 - a * d + (d : ℤ) ^ 2) + (ε - δ) * a + (ε + 2 * δ - κ) * d

/-- The summand of `P^{(ε,δ)}_{M,κ}`. -/
def kf_Pt (Q : K) (ε δ M κ : ℤ) (d a : ℕ) : K :=
  Q ^ kf_E ε δ κ a d * kf_gb Q (d + ε) (2 * a + ε) * kf_gb Q (M + a + ε + δ) (2 * d + ε + δ)

/-- `P^{(ε,δ)}_{M,κ} = Σ_{a,d≥0} Q^E·[d+ε; 2a+ε]·[M+a+ε+δ; 2d+ε+δ]` (v137 §4). -/
def kf_P (Q : K) (ε δ M κ : ℤ) : K :=
  ∑ d ∈ range (M.toNat + 1), ∑ a ∈ range (M.toNat + 1), kf_Pt Q ε δ M κ d a

/-- The summand of `L_{M,κ}`. -/
def kf_PLt (Q : K) (M κ : ℤ) (d a : ℕ) : K :=
  Q ^ kf_E 0 0 κ a d * kf_gb Q (d + 1) (2 * a) * kf_gb Q (M + a) (2 * d)

/-- `L_{M,κ} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−κd}·[d+1; 2a]·[M+a; 2d]`. -/
def kf_PL (Q : K) (M κ : ℤ) : K :=
  ∑ d ∈ range (M.toNat + 1), ∑ a ∈ range (M.toNat + 1), kf_PLt Q M κ d a

/-- `J_{M,κ} = P_{M,κ} − L_{M,κ}`. -/
def kf_J (Q : K) (M κ : ℤ) : K := kf_P Q 0 0 M κ - kf_PL Q M κ

lemma kf_box (f : ℕ → ℕ → K) {B B' : ℕ} (h : B ≤ B')
    (hf : ∀ d a, f d a ≠ 0 → d < B ∧ a < B) :
    ∑ d ∈ range B', ∑ a ∈ range B', f d a = ∑ d ∈ range B, ∑ a ∈ range B, f d a := by
  rw [← sum_product', ← sum_product']
  symm
  apply sum_subset (product_subset_product (range_subset_range.2 h) (range_subset_range.2 h))
  intro x _ hx
  by_contra hne
  have := hf x.1 x.2 hne
  exact hx (mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2⟩)

lemma kf_Pt_ne_zero {Q : K} {ε δ M κ : ℤ} {d a : ℕ} (h : kf_Pt Q ε δ M κ d a ≠ 0) :
    2 * (a : ℤ) ≤ d ∧ 2 * (d : ℤ) ≤ M + a := by
  have h1 : kf_gb Q (d + ε) (2 * a + ε) ≠ 0 := fun h' ↦ h (by simp [kf_Pt, h'])
  have h2 : kf_gb Q (M + a + ε + δ) (2 * d + ε + δ) ≠ 0 := fun h' ↦ h (by simp [kf_Pt, h'])
  have := kf_gb_ne_zero Q h1
  have := kf_gb_ne_zero Q h2
  omega

lemma kf_PLt_ne_zero {Q : K} {M κ : ℤ} {d a : ℕ} (h : kf_PLt Q M κ d a ≠ 0) :
    2 * (a : ℤ) ≤ d + 1 ∧ 2 * (d : ℤ) ≤ M + a := by
  have h1 : kf_gb Q (d + 1) (2 * a) ≠ 0 := fun h' ↦ h (by simp [kf_PLt, h'])
  have h2 : kf_gb Q (M + a) (2 * d) ≠ 0 := fun h' ↦ h (by simp [kf_PLt, h'])
  have := kf_gb_ne_zero Q h1
  have := kf_gb_ne_zero Q h2
  omega

lemma kf_P_eq (Q : K) (ε δ M κ : ℤ) {B : ℕ} (hB : M.toNat + 1 ≤ B) :
    kf_P Q ε δ M κ = ∑ d ∈ range B, ∑ a ∈ range B, kf_Pt Q ε δ M κ d a := by
  rw [kf_P, kf_box _ hB]
  intro d a h
  have := kf_Pt_ne_zero h
  omega

lemma kf_PL_eq (Q : K) (M κ : ℤ) {B : ℕ} (hB : M.toNat + 1 ≤ B) :
    kf_PL Q M κ = ∑ d ∈ range B, ∑ a ∈ range B, kf_PLt Q M κ d a := by
  rw [kf_PL, kf_box _ hB]
  intro d a h
  have := kf_PLt_ne_zero h
  omega

end MockTheta.K4
