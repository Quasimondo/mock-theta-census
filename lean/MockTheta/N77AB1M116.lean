module

public import QSeries.Arithmetic.KronTrunc
public import MockTheta.Z2V224
public import MockTheta.N71CV
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# v285 Observation M116: the same-sign pairs of `g(n)` for `70 ≤ n < 10 000`

`g(n)` are the coefficients of `G(−1; q) = Σ_k (−1)^k q^{k(k+1)/2}/(q²; q²)_k` (`V224.zf_g`,
`Σ g(n)qⁿ = G(−1; q)` by Lemma P284 (b) of v224): `g(n) = Σ_k (−1)^k p_k((n − T_k)/2)`,
`T_k = k(k + 1)/2`, `p_k = V189.pLe k` the partitions into parts `≤ k`. The kernel computes all
`p_k(m)`, `m ≤ 5000`, `k ≤ 140`, packed in one natural number at base `B = 2^{1000}`
(`QSeries.KronTrunc`): `p_k = p_{k−1}/(1 − x^k)` is one product with `Σ_j B^{kj}` modulo
`B^{5001}`, valid as all coefficients are `≤ Π_{j≤140}(⌊5000/j⌋ + 1) < 2^{1000}/141`
(`n77_ab1_pLe_le_bd`). The digits give `g(n)`, `n ≤ 10 001`, and the list of the `n` with
`g(n)g(n + 1) > 0` is compared with `⌊s_m + Δ_g⌋`, `s_m = π²(m − 3/8)²/V`,
`Δ_g = 17√3/216 − 3/(8V)`, whose floors follow from rational bounds of `π`, `V`, `√3`.
-/

@[expose] public section

open Finset QSeries.KronTrunc MockTheta.V189 MockTheta.V224
open scoped Real

namespace MockTheta.N77

/-! ### Partitions into parts `≤ k` -/

lemma n77_ab1_pLe_succ (k m J : ℕ) (hJ : m < (k + 1) * J) :
    pLe (k + 1) m = ∑ j ∈ range J, if (k + 1) * j ≤ m then pLe k (m - (k + 1) * j) else 0 := by
  rw [pLe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ if (k + 1) ∣ i then pLe k j else 0), ← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun j _ ↦ (k + 1) * j) (fun j hj ↦ ?_) (fun a _ b _ h ↦ ?_) (fun i hi ↦ ?_)
    (fun j _ ↦ rfl)
  · simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨by omega, dvd_mul_right _ _⟩
  · exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h
  · simp only [mem_filter, mem_range] at hi
    obtain ⟨hi1, j, rfl⟩ := hi
    refine ⟨j, ?_, rfl⟩
    simp only [mem_filter, mem_range]
    refine ⟨?_, by omega⟩
    by_contra h
    have : (k + 1) * J ≤ (k + 1) * j := Nat.mul_le_mul_left _ (by omega)
    omega

/-- `Π_{j<k}(⌊m/(j + 1)⌋ + 1)`. -/
def n77_ab1_bd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m => n77_ab1_bd k m * (m / (k + 1) + 1)

lemma n77_ab1_bd_mono : ∀ k : ℕ, ∀ {m m' : ℕ}, m ≤ m' → n77_ab1_bd k m ≤ n77_ab1_bd k m'
  | 0, _, _, _ => le_rfl
  | k + 1, _, _, h => Nat.mul_le_mul (n77_ab1_bd_mono k h)
      (Nat.add_le_add_right (Nat.div_le_div_right h) 1)

lemma n77_ab1_bd_mono_k (m : ℕ) : ∀ {k k' : ℕ}, k ≤ k' → n77_ab1_bd k m ≤ n77_ab1_bd k' m := by
  intro k k' h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

lemma n77_ab1_pLe_le_bd : ∀ k m : ℕ, pLe k m ≤ n77_ab1_bd k m
  | 0, m => by simp only [pLe, n77_ab1_bd]; split_ifs <;> omega
  | k + 1, m => by
    rw [n77_ab1_pLe_succ k m (m + 1) (by nlinarith), n77_ab1_bd]
    calc ∑ j ∈ range (m + 1), (if (k + 1) * j ≤ m then pLe k (m - (k + 1) * j) else 0)
        ≤ ∑ j ∈ range (m + 1), (if (k + 1) * j ≤ m then n77_ab1_bd k m else 0) :=
          sum_le_sum fun j _ ↦ by
            split_ifs
            · exact (n77_ab1_pLe_le_bd k _).trans (n77_ab1_bd_mono k (Nat.sub_le _ _))
            · exact le_rfl
      _ = ((range (m + 1)).filter fun j ↦ (k + 1) * j ≤ m).card * n77_ab1_bd k m := by
          rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ (m / (k + 1) + 1) * n77_ab1_bd k m := by
          refine Nat.mul_le_mul_right _ ?_
          refine (card_le_card fun j hj ↦ ?_).trans (card_range _).le
          simp only [mem_filter, mem_range] at hj ⊢
          have := (Nat.le_div_iff_mul_le (show 0 < k + 1 by omega)).2
            (show j * (k + 1) ≤ m by rw [mul_comm]; exact hj.2)
          omega
      _ = _ := mul_comm _ _

/-! ### The packed computation -/

/-- The base `B = 2^{1000}`. -/
def n77_ab1_B : ℕ := 2 ^ 1000

/-- The number of `x`-digits, `x = q²`. -/
def n77_ab1_M : ℕ := 5001

/-- `S_k = Σ_{j<J} B^{kj}`, `J = ⌊(M − 1)/k⌋ + 1`, in closed form. -/
def n77_ab1_S (k : ℕ) : ℕ :=
  (2 ^ (1000 * k * ((n77_ab1_M - 1) / k + 1)) - 1) / (2 ^ (1000 * k) - 1)

/-- Reduction modulo `B^M`. -/
def n77_ab1_md (x : ℕ) : ℕ := x % 2 ^ (1000 * n77_ab1_M)

/-- `T_k/2`, `T_k = k(k + 1)/2`. -/
def n77_ab1_h (k : ℕ) : ℕ := k * (k + 1) / 2 / 2

/-- The state after the step `k`: `p_k` and the four accumulators `E_{rs}` (`r` the parity of
the term index, `s` that of `T_k`), packed. -/
def n77_ab1_st : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 0, 0, 0)
  | k + 1 =>
    let s := n77_ab1_st k
    let a := n77_ab1_md (s.1 * n77_ab1_S (k + 1))
    let sh := n77_ab1_md (a * 2 ^ (1000 * n77_ab1_h (k + 1)))
    let T := (k + 1) * (k + 2) / 2
    (a, s.2.1 + (if (k + 1) % 2 = 0 ∧ T % 2 = 0 then sh else 0),
      s.2.2.1 + (if (k + 1) % 2 = 0 ∧ T % 2 = 1 then sh else 0),
      s.2.2.2.1 + (if (k + 1) % 2 = 1 ∧ T % 2 = 0 then sh else 0),
      s.2.2.2.2 + (if (k + 1) % 2 = 1 ∧ T % 2 = 1 then sh else 0))

/-- The coefficient functions of the accumulators. -/
def n77_ab1_cf (r s k m : ℕ) : ℕ := ∑ i ∈ range (k + 1),
  if i % 2 = r ∧ i * (i + 1) / 2 % 2 = s ∧ n77_ab1_h i ≤ m then pLe i (m - n77_ab1_h i) else 0

lemma n77_ab1_bd_big : 141 * n77_ab1_bd 140 5000 < n77_ab1_B := by
  unfold n77_ab1_B; decide +kernel

lemma n77_ab1_pLe_lt {i m : ℕ} (hi : i ≤ 140) (hm : m < n77_ab1_M) : pLe i m < n77_ab1_B := by
  have h1 := (n77_ab1_pLe_le_bd i m).trans ((n77_ab1_bd_mono i (m' := 5000)
    (by unfold n77_ab1_M at hm; omega)).trans (n77_ab1_bd_mono_k 5000 hi))
  have := n77_ab1_bd_big
  omega

lemma n77_ab1_cf_lt {r s k m : ℕ} (hk : k ≤ 140) (hm : m < n77_ab1_M) :
    n77_ab1_cf r s k m < n77_ab1_B := by
  have h1 : n77_ab1_cf r s k m ≤ (k + 1) * n77_ab1_bd 140 5000 := by
    unfold n77_ab1_cf
    refine (sum_le_sum fun i hi ↦ ?_).trans (by rw [sum_const, card_range, smul_eq_mul])
    simp only [mem_range] at hi
    split_ifs
    · exact (n77_ab1_pLe_le_bd i _).trans ((n77_ab1_bd_mono i (m' := 5000)
        (by unfold n77_ab1_M at hm; omega)).trans (n77_ab1_bd_mono_k 5000 (by omega)))
    · exact Nat.zero_le _
  have h2 := n77_ab1_bd_big
  have : (k + 1) * n77_ab1_bd 140 5000 ≤ 141 * n77_ab1_bd 140 5000 :=
    Nat.mul_le_mul_right _ (by omega)
  omega

set_option exponentiation.threshold 1000 in
lemma n77_ab1_S_eq (k : ℕ) (hk : 0 < k) :
    n77_ab1_S k = ∑ j ∈ range ((n77_ab1_M - 1) / k + 1), n77_ab1_B ^ (k * j) := by
  have hB : (2 : ℕ) ^ 1 ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ≤ n77_ab1_B ^ k := by
    rw [n77_ab1_B]; exact hB.trans (Nat.le_self_pow hk.ne' _)
  rw [geom_pow h2, n77_ab1_S, n77_ab1_B]
  simp only [← pow_mul, mul_assoc]

lemma n77_ab1_md_eq (x : ℕ) : n77_ab1_md x = x % n77_ab1_B ^ n77_ab1_M := by
  rw [n77_ab1_md, n77_ab1_B, ← pow_mul]

/-- One step of the computation of `p_{k+1}`. -/
lemma n77_ab1_step_a {k : ℕ} (hk : k + 1 ≤ 140) :
    n77_ab1_md (enc n77_ab1_B n77_ab1_M (pLe k) * n77_ab1_S (k + 1)) =
      enc n77_ab1_B n77_ab1_M (pLe (k + 1)) := by
  have hJ : ∀ m < n77_ab1_M, m < (k + 1) * ((n77_ab1_M - 1) / (k + 1) + 1) := fun m hm ↦ by
    have := Nat.lt_mul_div_succ (n77_ab1_M - 1) (show 0 < k + 1 by omega)
    omega
  rw [n77_ab1_S_eq _ (Nat.succ_pos k), n77_ab1_md_eq, enc_mul_mod (pLe k) (fun j ↦ (k + 1) * j)]
  · unfold enc
    refine sum_congr rfl fun m hm ↦ ?_
    rw [n77_ab1_pLe_succ k m _ (hJ m (mem_range.1 hm))]
  · intro m hm
    rw [← n77_ab1_pLe_succ k m _ (hJ m hm)]
    exact n77_ab1_pLe_lt hk hm

/-- The shift by `x^{h}`. -/
lemma n77_ab1_step_sh {k h : ℕ} (hk : k ≤ 140) :
    n77_ab1_md (enc n77_ab1_B n77_ab1_M (pLe k) * 2 ^ (1000 * h)) =
      enc n77_ab1_B n77_ab1_M (fun m ↦ if h ≤ m then pLe k (m - h) else 0) := by
  have e : 2 ^ (1000 * h) = ∑ j ∈ range 1, n77_ab1_B ^ (fun _ ↦ h) j := by
    rw [sum_range_one, n77_ab1_B, ← pow_mul]
  rw [e, n77_ab1_md_eq, enc_mul_mod (pLe k) (fun _ ↦ h)]
  · simp only [sum_range_one]
  · intro m hm
    simp only [sum_range_one]
    split_ifs
    · exact n77_ab1_pLe_lt hk (by omega)
    · exact (Nat.zero_le _).trans_lt (by unfold n77_ab1_B; positivity)

lemma n77_ab1_acc {k r s : ℕ} (sh : ℕ)
    (hsh : sh = enc n77_ab1_B n77_ab1_M
      (fun m ↦ if n77_ab1_h (k + 1) ≤ m then pLe (k + 1) (m - n77_ab1_h (k + 1)) else 0)) :
    enc n77_ab1_B n77_ab1_M (n77_ab1_cf r s k) +
      (if (k + 1) % 2 = r ∧ (k + 1) * (k + 2) / 2 % 2 = s then sh else 0) =
      enc n77_ab1_B n77_ab1_M (n77_ab1_cf r s (k + 1)) := by
  have e : ∀ m, n77_ab1_cf r s (k + 1) m = n77_ab1_cf r s k m +
      if (k + 1) % 2 = r ∧ (k + 1) * (k + 2) / 2 % 2 = s ∧ n77_ab1_h (k + 1) ≤ m then
        pLe (k + 1) (m - n77_ab1_h (k + 1)) else 0 := fun m ↦ by
    rw [n77_ab1_cf, sum_range_succ, ← n77_ab1_cf]
  by_cases hc : (k + 1) % 2 = r ∧ (k + 1) * (k + 2) / 2 % 2 = s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), hsh, enc_add]
    congr 1; funext m
    rw [e m]
    simp only [hc, true_and]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), add_zero]
    congr 1; funext m
    rw [e m, ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hc ⟨h.1, h.2.1⟩)), add_zero]

/-- The invariant of the computation. -/
theorem n77_ab1_st_eq : ∀ k : ℕ, k ≤ 140 → n77_ab1_st k =
    (enc n77_ab1_B n77_ab1_M (pLe k), enc n77_ab1_B n77_ab1_M (n77_ab1_cf 0 0 k),
      enc n77_ab1_B n77_ab1_M (n77_ab1_cf 0 1 k), enc n77_ab1_B n77_ab1_M (n77_ab1_cf 1 0 k),
      enc n77_ab1_B n77_ab1_M (n77_ab1_cf 1 1 k))
  | 0, _ => by
    have e1 : ∀ c : ℕ → ℕ, c 0 = 1 → (∀ m, m ≠ 0 → c m = 0) → enc n77_ab1_B n77_ab1_M c = 1 :=
      fun c h0 h1 ↦ by
        rw [enc, n77_ab1_M, sum_range_succ', sum_eq_zero fun i _ ↦ by rw [h1 _ (by omega)]; simp,
          h0]; simp
    have e0 : ∀ r s, (r, s) ≠ (0, 0) → enc n77_ab1_B n77_ab1_M (n77_ab1_cf r s 0) = 0 :=
      fun r s h ↦ sum_eq_zero fun i _ ↦ by
        simp only [n77_ab1_cf, zero_add, sum_range_one]
        split_ifs with hc
        · obtain ⟨h1, h2, -⟩ := hc
          norm_num at h1 h2
          subst h1 h2
          exact absurd rfl h
        · simp
    rw [n77_ab1_st, e1 _ (by simp [pLe]) (fun m hm ↦ by simp [pLe, hm]),
      e1 _ (by simp [n77_ab1_cf, n77_ab1_h, pLe])
        (fun m hm ↦ by simp [n77_ab1_cf, pLe, hm, n77_ab1_h]),
      e0 0 1 (by simp), e0 1 0 (by simp), e0 1 1 (by simp)]
  | k + 1, hk => by
    have ih := n77_ab1_st_eq k (by omega)
    have ha := n77_ab1_step_a hk
    have hsh := n77_ab1_step_sh (k := k + 1) (h := n77_ab1_h (k + 1)) hk
    rw [n77_ab1_st]
    simp only [ih, ha]
    rw [n77_ab1_acc _ hsh, n77_ab1_acc _ hsh, n77_ab1_acc _ hsh, n77_ab1_acc _ hsh]

/-! ### From the digits to `g(n)` -/

lemma n77_ab1_g_eq {n : ℕ} (hn : n ≤ 10001) :
    zf_g n = ∑ k ∈ range 141, (-1) ^ k * (oeK k n : ℤ) := by
  have h1 : ∑ k ∈ range (n + 1), (-1) ^ k * (oeK k n : ℤ) =
      ∑ k ∈ range (n + 142), (-1) ^ k * (oeK k n : ℤ) :=
    sum_subset (range_subset_range.2 (by omega)) fun k hk hk' ↦ by
      simp only [mem_range] at hk hk'
      rw [oeK_eq_zero_of_lt (by omega)]; simp
  have h2 : ∑ k ∈ range 141, (-1) ^ k * (oeK k n : ℤ) =
      ∑ k ∈ range (n + 142), (-1) ^ k * (oeK k n : ℤ) :=
    sum_subset (range_subset_range.2 (by omega)) fun k hk hk' ↦ by
      simp only [mem_range] at hk hk'
      have : 141 * 142 / 2 ≤ k * (k + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      rw [oeK_eq_zero fun m hm ↦ by norm_num at this; omega]; simp
  rw [zf_g, h1, h2]

lemma n77_ab1_oeK (k m r : ℕ) (hr : r < 2) : oeK k (2 * m + r) =
    if k * (k + 1) / 2 % 2 = r ∧ n77_ab1_h k ≤ m then pLe k (m - n77_ab1_h k) else 0 := by
  have e1 : ∀ T, T % 2 = r ∧ T / 2 ≤ m → 2 * m + r = T + 2 * (m - T / 2) := by
    intro T h; omega
  have e2 : ∀ T j, T + 2 * j = 2 * m + r → T % 2 = r ∧ T / 2 ≤ m := by
    intro T j h; omega
  unfold n77_ab1_h
  split_ifs with hc
  · rw [e1 _ hc, oeK_eq]
  · exact oeK_eq_zero fun j hj ↦ hc (e2 _ j hj)

/-- `g(2m + r) = cf_{0r}(m) − cf_{1r}(m)`. -/
lemma n77_ab1_g_cf {m r : ℕ} (hr : r < 2) (hm : 2 * m + r ≤ 10001) :
    zf_g (2 * m + r) = (n77_ab1_cf 0 r 140 m : ℤ) - n77_ab1_cf 1 r 140 m := by
  rw [n77_ab1_g_eq hm, n77_ab1_cf, n77_ab1_cf]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [n77_ab1_oeK k m r hr]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [(Nat.even_iff.2 hk).neg_one_pow]
    simp [hk]
  · rw [(Nat.odd_iff.2 hk).neg_one_pow]
    simp [hk]
    split_ifs <;> simp

lemma n77_ab1_digit {r s m : ℕ} (hm : m < n77_ab1_M) (x : ℕ)
    (hx : x = enc n77_ab1_B n77_ab1_M (n77_ab1_cf r s 140)) :
    (digs n77_ab1_B 13 n77_ab1_M x).getD m 0 = n77_ab1_cf r s 140 m := by
  rw [digs_getD _ _ _ _ (by unfold n77_ab1_M; norm_num) (by unfold n77_ab1_M; norm_num) _ hm, hx,
    enc_digit (fun i hi ↦ n77_ab1_cf_lt le_rfl hi) hm]

lemma n77_ab1_digs_len (x : ℕ) : (digs n77_ab1_B 13 n77_ab1_M x).length = n77_ab1_M :=
  digs_length _ _ _ _ (by unfold n77_ab1_M; norm_num) (by unfold n77_ab1_M; norm_num)

/-- Interleaving `a − c` and `b − d`. -/
def n77_ab1_mix : List ℕ → List ℕ → List ℕ → List ℕ → List ℤ
  | a :: A, b :: B, c :: C, d :: D => ((a : ℤ) - c) :: ((b : ℤ) - d) :: n77_ab1_mix A B C D
  | _, _, _, _ => []

lemma n77_ab1_mix_getD : ∀ (A B C D : List ℕ) (m : ℕ), m < A.length → m < B.length →
    m < C.length → m < D.length →
    (n77_ab1_mix A B C D).getD (2 * m) 0 = (A.getD m 0 : ℤ) - C.getD m 0 ∧
      (n77_ab1_mix A B C D).getD (2 * m + 1) 0 = (B.getD m 0 : ℤ) - D.getD m 0
  | [], _, _, _, _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], _, _, _, _, h, _, _ => absurd h (by simp)
  | _ :: _, _ :: _, [], _, _, _, _, h, _ => absurd h (by simp)
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h => absurd h (by simp)
  | a :: A, b :: B, c :: C, d :: D, 0, _, _, _, _ => by simp [n77_ab1_mix]
  | a :: A, b :: B, c :: C, d :: D, m + 1, h1, h2, h3, h4 => by
    have ih := n77_ab1_mix_getD A B C D m (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (by simpa using h4)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simpa [n77_ab1_mix] using ih

/-- The list `g(0), …, g(10 001)`. -/
def n77_ab1_gl : List ℤ :=
  let r := n77_ab1_st 140
  n77_ab1_mix (digs n77_ab1_B 13 n77_ab1_M r.2.1) (digs n77_ab1_B 13 n77_ab1_M r.2.2.1)
    (digs n77_ab1_B 13 n77_ab1_M r.2.2.2.1) (digs n77_ab1_B 13 n77_ab1_M r.2.2.2.2)

theorem n77_ab1_gl_getD {n : ℕ} (hn : n ≤ 10001) : n77_ab1_gl.getD n 0 = zf_g n := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 2 ∧ n = 2 * m + r :=
    ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [n77_ab1_g_cf hr hn]
  have hm : m < n77_ab1_M := by unfold n77_ab1_M; omega
  simp only [n77_ab1_gl, n77_ab1_st_eq 140 le_rfl]
  have hmix := n77_ab1_mix_getD
    (digs n77_ab1_B 13 n77_ab1_M (enc n77_ab1_B n77_ab1_M (n77_ab1_cf 0 0 140)))
    (digs n77_ab1_B 13 n77_ab1_M (enc n77_ab1_B n77_ab1_M (n77_ab1_cf 0 1 140)))
    (digs n77_ab1_B 13 n77_ab1_M (enc n77_ab1_B n77_ab1_M (n77_ab1_cf 1 0 140)))
    (digs n77_ab1_B 13 n77_ab1_M (enc n77_ab1_B n77_ab1_M (n77_ab1_cf 1 1 140))) m
    (by rw [n77_ab1_digs_len]; exact hm) (by rw [n77_ab1_digs_len]; exact hm)
    (by rw [n77_ab1_digs_len]; exact hm) (by rw [n77_ab1_digs_len]; exact hm)
  interval_cases r
  · rw [add_zero, hmix.1, n77_ab1_digit hm _ rfl, n77_ab1_digit hm _ rfl]
  · rw [hmix.2, n77_ab1_digit hm _ rfl, n77_ab1_digit hm _ rfl]

/-- The `n ≥ i` with `l(n − i) l(n − i + 1) > 0`. -/
def n77_ab1_pr : List ℤ → ℕ → List ℕ
  | a :: b :: l, i =>
    if 0 < a * b then i :: n77_ab1_pr (b :: l) (i + 1) else n77_ab1_pr (b :: l) (i + 1)
  | _, _ => []

lemma n77_ab1_pr_mem : ∀ (l : List ℤ) (i n : ℕ), n ∈ n77_ab1_pr l i ↔
    i ≤ n ∧ n + 1 < i + l.length ∧ 0 < l.getD (n - i) 0 * l.getD (n - i + 1) 0
  | [], i, n => by simp [n77_ab1_pr]
  | [a], i, n => by simp [n77_ab1_pr]
  | a :: b :: l, i, n => by
    have ih := n77_ab1_pr_mem (b :: l) (i + 1) n
    rcases lt_trichotomy n i with h | rfl | h
    · have : n ∉ n77_ab1_pr (b :: l) (i + 1) := fun hn ↦ by rw [ih] at hn; omega
      simp only [n77_ab1_pr]
      split_ifs <;> simp [this] <;> omega
    · have : n ∉ n77_ab1_pr (b :: l) (n + 1) := fun hn ↦ by rw [ih] at hn; omega
      simp only [n77_ab1_pr]
      split_ifs with hc <;> simp [this, hc]
    · obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - i - 1, by omega⟩
      have e1 : i + 1 + j - i = j + 1 := by omega
      have e2 : i + 1 + j - (i + 1) = j := by omega
      rw [e2] at ih
      simp only [n77_ab1_pr]
      split_ifs <;> simp [ih, e1, List.length_cons] <;> omega

/-- The same-sign pairs. -/
def n77_ab1_L : List ℕ :=
  [127, 207, 307, 426, 565, 723, 900, 1097, 1313, 1549, 1804, 2079, 2373, 2687, 3020, 3373,
    3744, 4136, 4547, 4977, 5427, 5896, 6385, 6893, 7420, 7967, 8534, 9120, 9725]

/-- The kernel computation. -/
theorem n77_ab1_chk : n77_ab1_gl.length = 10002 ∧ n77_ab1_pr n77_ab1_gl 0 = n77_ab1_L ∧
    n77_ab1_gl.getD 66 0 = 3 ∧ n77_ab1_gl.getD 67 0 = 0 ∧ n77_ab1_gl.getD 68 0 = -5 := by
  decide +kernel

theorem n77_ab1_pairs {n : ℕ} (hn : n ≤ 10000) :
    0 < zf_g n * zf_g (n + 1) ↔ n ∈ n77_ab1_L := by
  obtain ⟨h1, h2, -⟩ := n77_ab1_chk
  rw [← h2, n77_ab1_pr_mem, h1, Nat.sub_zero, n77_ab1_gl_getD (by omega),
    n77_ab1_gl_getD (by omega)]
  omega

/-! ### The floors `⌊s_m + Δ_g⌋` -/

/-- `s_m = π²(m − 3/8)²/V`. -/
noncomputable def n77_ab1_s (m : ℕ) : ℝ := π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / V210.Vcl

/-- `Δ_g = 17√3/216 − 3/(8V)`. -/
noncomputable def n77_ab1_Dg : ℝ := 17 * √3 / 216 - 3 / (8 * V210.Vcl)

lemma n77_ab1_s_bounds (m : ℕ) :
    (3.14159265358979323846 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160642 ≤ n77_ab1_s m ∧
      n77_ab1_s m ≤ (3.14159265358979323847 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160640 := by
  obtain ⟨hV1, hV2⟩ := N71.n71_c_V_bounds
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hx := sq_nonneg ((m : ℝ) - 3 / 8)
  have hV0 : (0 : ℝ) < V210.Vcl := by linarith
  unfold n77_ab1_s
  constructor
  · calc (3.14159265358979323846 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160642
        ≤ π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160642 := by gcongr
      _ ≤ π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / V210.Vcl := by gcongr
  · calc π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / V210.Vcl
        ≤ π ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160640 := by gcongr
      _ ≤ (3.14159265358979323847 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160640 := by
          gcongr

lemma n77_ab1_Dg_bounds :
    (17 * 1.7320508075688772935 / 216 - 3 / (8 * 1.01494160640) : ℝ) ≤ n77_ab1_Dg ∧
      n77_ab1_Dg ≤ 17 * 1.7320508075688772936 / 216 - 3 / (8 * 1.01494160642) := by
  obtain ⟨hV1, hV2⟩ := N71.n71_c_V_bounds
  obtain ⟨h1, h2⟩ := N71.n71_c_sqrt3
  have hV0 : (0 : ℝ) < V210.Vcl := by linarith
  unfold n77_ab1_Dg
  constructor
  · have : 3 / (8 * V210.Vcl) ≤ 3 / (8 * 1.01494160640) := by gcongr
    norm_num at h1 ⊢
    linarith
  · have : 3 / (8 * 1.01494160642) ≤ 3 / (8 * V210.Vcl) := by gcongr
    norm_num at h2 ⊢
    linarith

lemma n77_ab1_fl (m : ℕ) (k : ℤ)
    (h1 : (k : ℝ) ≤ (3.14159265358979323846 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160642 +
      (17 * 1.7320508075688772935 / 216 - 3 / (8 * 1.01494160640)))
    (h2 : (3.14159265358979323847 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160640 +
      (17 * 1.7320508075688772936 / 216 - 3 / (8 * 1.01494160642)) < k + 1) :
    ⌊n77_ab1_s m + n77_ab1_Dg⌋ = k := by
  have a := n77_ab1_s_bounds m
  have b := n77_ab1_Dg_bounds
  rw [Int.floor_eq_iff]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma n77_ab1_fl0 (m : ℕ) (k : ℤ)
    (h1 : (k : ℝ) ≤ (3.14159265358979323846 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160642)
    (h2 : (3.14159265358979323847 : ℝ) ^ 2 * ((m : ℝ) - 3 / 8) ^ 2 / 1.01494160640 < k + 1) :
    ⌊n77_ab1_s m⌋ = k := by
  have a := n77_ab1_s_bounds m
  rw [Int.floor_eq_iff]
  constructor <;> linarith [a.1, a.2]

lemma n77_ab1_tab (m : ℕ) (h1 : 4 ≤ m) (h2 : m ≤ 32) :
    ⌊n77_ab1_s m + n77_ab1_Dg⌋ = (n77_ab1_L.getD (m - 4) 0 : ℤ) ∧
      (⌊n77_ab1_s m + n77_ab1_Dg⌋ ≠ ⌊n77_ab1_s m⌋ ↔ m ∈ [5, 12, 14, 16, 20, 28, 29]) := by
  interval_cases m
  · rw [n77_ab1_fl _ 127 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 127 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 207 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 208 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 307 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 307 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 426 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 426 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 565 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 565 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 723 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 723 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 900 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 900 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 1097 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 1097 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 1313 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 1314 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 1549 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 1549 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 1804 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 1805 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 2079 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 2079 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 2373 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 2374 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 2687 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 2687 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 3020 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 3020 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 3373 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 3373 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 3744 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 3745 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 4136 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 4136 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 4547 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 4547 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 4977 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 4977 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 5427 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 5427 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 5896 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 5896 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 6385 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 6385 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 6893 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 6893 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 7420 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 7421 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 7967 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 7968 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 8534 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 8534 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 9120 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 9120 (by norm_num) (by norm_num)]
    decide
  · rw [n77_ab1_fl _ 9725 (by norm_num) (by norm_num),
      n77_ab1_fl0 _ 9725 (by norm_num) (by norm_num)]
    decide

lemma n77_ab1_mem_L (n : ℕ) :
    n ∈ n77_ab1_L ↔ ∃ m, 4 ≤ m ∧ m ≤ 32 ∧ (n : ℤ) = ⌊n77_ab1_s m + n77_ab1_Dg⌋ := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hl : n77_ab1_L.length = 29 := rfl
    refine ⟨i + 4, by omega, by omega, ?_⟩
    rw [(n77_ab1_tab (i + 4) (by omega) (by omega)).1, Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ (by omega)]
  · rintro ⟨m, h1, h2, h⟩
    rw [(n77_ab1_tab m h1 h2).1] at h
    have hl : n77_ab1_L.length = 29 := rfl
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    rw [show n = n77_ab1_L[m - 4] by exact_mod_cast h]
    exact List.getElem_mem _

/-- **v285 Observation M116**, for `n ≤ 10 000`. With `g(n)` the coefficients of `G(−1; q)`
(`V224.zf_g`), `s_m = π²(m − 3/8)²/V` (`n77_ab1_s`) and `Δ_g = 17√3/216 − 3/(8V)`
(`n77_ab1_Dg`): for `n ≤ 10 000` (so in particular for `70 ≤ n < 10 000`), `g(n)g(n + 1) > 0`
holds exactly for `n = ⌊s_m + Δ_g⌋`, `4 ≤ m ≤ 32`; these are the `29` numbers of `n77_ab1_L`;
`⌊s_m + Δ_g⌋ ≠ ⌊s_m⌋` for `4 ≤ m ≤ 32` exactly when `m ∈ {5, 12, 14, 16, 20, 28, 29}`;
`⌊s_3 + Δ_g⌋ = 66` and `g(66), g(67), g(68) = 3, 0, −5`. The values `g(n)`, `n ≤ 10 001`, are
computed in the kernel (`n77_ab1_chk`, about 30 s).
[formalises: v285 Observation M116] -/
theorem n77_ab1_M116 :
    (∀ n : ℕ, n ≤ 10000 → (0 < zf_g n * zf_g (n + 1) ↔
      ∃ m, 4 ≤ m ∧ m ≤ 32 ∧ (n : ℤ) = ⌊n77_ab1_s m + n77_ab1_Dg⌋)) ∧
    (∀ n : ℕ, n ≤ 10000 → (0 < zf_g n * zf_g (n + 1) ↔ n ∈ n77_ab1_L)) ∧
    n77_ab1_L.length = 29 ∧ n77_ab1_L.Nodup ∧
    (∀ m : ℕ, 4 ≤ m → m ≤ 32 →
      (⌊n77_ab1_s m + n77_ab1_Dg⌋ ≠ ⌊n77_ab1_s m⌋ ↔ m ∈ [5, 12, 14, 16, 20, 28, 29])) ∧
    ⌊n77_ab1_s 3 + n77_ab1_Dg⌋ = 66 ∧ zf_g 66 = 3 ∧ zf_g 67 = 0 ∧ zf_g 68 = -5 := by
  obtain ⟨-, -, h66, h67, h68⟩ := n77_ab1_chk
  refine ⟨fun n hn ↦ (n77_ab1_pairs hn).trans (n77_ab1_mem_L n), fun n hn ↦ n77_ab1_pairs hn,
    rfl, by decide, fun m h1 h2 ↦ (n77_ab1_tab m h1 h2).2,
    n77_ab1_fl 3 66 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [← n77_ab1_gl_getD (by norm_num), h66]
  · rw [← n77_ab1_gl_getD (by norm_num), h67]
  · rw [← n77_ab1_gl_getD (by norm_num), h68]

end MockTheta.N77
