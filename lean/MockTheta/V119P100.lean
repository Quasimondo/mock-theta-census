module

public import MockTheta.V117P98
import Mathlib.Tactic

/-!
# v119 Lemma P100: `U`, `V` explicitly, closed forms, and the operator `L` at `T = 0`

Formal setting as in `MockTheta.V117`: `p = X` (`pp`) in `K⸨X⸩`, `q = p²`. The fundamental
solutions are indexed from `−1`: `ve_seq 0 1 k = X_{k−1}`, `ve_seq 1 0 k = Y_{k−1}`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V119

open MockTheta.Theorem31 QSeries.Identities MockTheta.V115 MockTheta.V117

variable {K : Type*} [Field K]

/-! ### Gaussian binomials in `q` -/

/-- The Gaussian binomial `[N, m]` in `q = p²` (zero for `m > N`). -/
noncomputable def ve_gb (N m : ℕ) : K⸨X⸩ :=
  if m ≤ N then ((pp : K⸨X⸩) ^ 2; pp ^ 2)_N /
    (((pp : K⸨X⸩) ^ 2; pp ^ 2)_m * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(N - m)) else 0

lemma ve_gb_zero (N : ℕ) : ve_gb (K := K) N 0 = 1 := by
  simp only [ve_gb, Nat.zero_le, ↓reduceIte, qPochhammer_zero, one_mul, Nat.sub_zero]
  exact div_self (ve_c2_ne N)

lemma ve_gb_gt {N m : ℕ} (h : N < m) : ve_gb (K := K) N m = 0 := by
  simp only [ve_gb, show ¬m ≤ N by omega, ↓reduceIte]

lemma ve_v_gb (N m : ℕ) : Valued.v (ve_gb (K := K) N m) ≤ 1 := by
  unfold ve_gb
  split_ifs
  · rw [map_div₀, map_mul, ve_v_c2, ve_v_c2, ve_v_c2, mul_one, div_one]
  · simp

/-- Pascal: `[N+1, m+1] = [N, m] + q^{m+1}[N, m+1]`. -/
lemma ve_gb_pascal (N m : ℕ) : ve_gb (K := K) (N + 1) (m + 1) =
    ve_gb N m + ((pp : K⸨X⸩) ^ 2) ^ (m + 1) * ve_gb N (m + 1) := by
  rcases lt_trichotomy (m + 1) (N + 1) with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, N = m + 1 + d := ⟨N - (m + 1), by omega⟩
    simp only [ve_gb, show m + 1 ≤ m + 1 + d + 1 by omega, show m ≤ m + 1 + d by omega,
      show m + 1 ≤ m + 1 + d by omega, ↓reduceIte,
      show m + 1 + d + 1 - (m + 1) = d + 1 by omega, show m + 1 + d - m = d + 1 by omega,
      show m + 1 + d - (m + 1) = d by omega]
    have hm := ve_c2_ne (K := K) (m + 1)
    have hd := ve_c2_ne (K := K) (d + 1)
    have hN := ve_c2_ne (K := K) (m + 1 + d)
    rw [qPochhammer_succ'] at hm hd
    rw [qPochhammer_succ' (n := m + 1 + d), qPochhammer_succ' (n := m),
      qPochhammer_succ' (n := d)]
    obtain ⟨hm1, hm2⟩ := mul_ne_zero_iff.mp hm
    obtain ⟨hd1, hd2⟩ := mul_ne_zero_iff.mp hd
    field_simp
    ring
  · obtain rfl : m = N := by omega
    rw [ve_gb_gt (by omega : m < m + 1), mul_zero, add_zero]
    simp only [ve_gb, le_refl, ↓reduceIte, Nat.sub_self, qPochhammer_zero, mul_one]
    rw [div_self (ve_c2_ne _), div_self (ve_c2_ne _)]
  · rw [ve_gb_gt (by omega), ve_gb_gt (by omega), ve_gb_gt (by omega), mul_zero, add_zero]

/-! ### (ii): closed forms of `X_n`, `Y_n` -/

/-- The exponent `T(k) + a·k` with `T(k) = k(k+1)/2`. -/
def ve_e (a k : ℕ) : ℕ := k * (k + 1) / 2 + a * k

lemma ve_e_succ (a k : ℕ) : ve_e a (k + 1) = ve_e a k + (k + 1 + a) := by
  unfold ve_e; rw [ve_tri_succ]; ring

/-- `Σ_m p^{T(n−2m)+a(n−2m)}·[n−m, m]` (the terms with `2m > n` vanish). -/
noncomputable def ve_Pa (a n : ℕ) : K⸨X⸩ :=
  ∑ m ∈ Finset.range (n + 1), (pp : K⸨X⸩) ^ ve_e a (n - 2 * m) * ve_gb (n - m) m

lemma ve_Pa_term (a n m : ℕ) (hm : m ≤ n) :
    (pp : K⸨X⸩) ^ ve_e a (n + 2 - 2 * (m + 1)) * ve_gb (n + 2 - (m + 1)) (m + 1) =
      (pp : K⸨X⸩) ^ ve_e a (n - 2 * m) * ve_gb (n - m) m + (pp : K⸨X⸩) ^ (n + 2 + a) *
        ((pp : K⸨X⸩) ^ ve_e a (n + 1 - 2 * (m + 1)) * ve_gb (n + 1 - (m + 1)) (m + 1)) := by
  rw [show n + 2 - 2 * (m + 1) = n - 2 * m by omega, show n + 2 - (m + 1) = n - m + 1 by omega,
    show n + 1 - (m + 1) = n - m by omega, ve_gb_pascal, mul_add]
  congr 1
  by_cases h : m + 1 ≤ n - m
  · obtain ⟨k, hk⟩ : ∃ k, n - 2 * m = k + 1 ∧ n + 1 - 2 * (m + 1) = k := ⟨n - 2 * m - 1, by omega,
      by omega⟩
    rw [hk.1, hk.2, ve_e_succ, ← pow_mul, show n + 2 + a = k + 1 + a + 2 * (m + 1) by omega,
      pow_add, pow_add]
    ring
  · rw [ve_gb_gt (by omega)]; ring

lemma ve_Pa_rec (a n : ℕ) :
    ve_Pa (K := K) a (n + 2) = ve_Pa a n + (pp : K⸨X⸩) ^ (n + 2 + a) * ve_Pa a (n + 1) := by
  simp only [ve_Pa]
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ' (n := n + 1)]
  rw [show n + 2 - (n + 1 + 1) = 0 by omega, ve_gb_gt (by omega : 0 < n + 1 + 1), mul_zero,
    add_zero, Finset.sum_congr rfl fun m hm ↦ ve_Pa_term a n m
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  simp only [Nat.sub_zero, mul_zero, ve_gb_zero, mul_one]
  rw [show n + 2 = n + 1 + 1 by ring, ve_e_succ]
  rw [pow_add]
  ring

lemma ve_Pa_zero (a : ℕ) : ve_Pa (K := K) a 0 = 1 := by
  simp [ve_Pa, ve_e, ve_gb_zero]

lemma ve_Pa_one (a : ℕ) : ve_Pa (K := K) a 1 = (pp : K⸨X⸩) ^ (1 + a) := by
  simp [ve_Pa, Finset.sum_range_succ, ve_e, ve_gb_zero, ve_gb_gt]

/-- `X_n = (−1)ⁿ·Σ_m p^{T(n−2m)}[n−m, m]`, in the form summed over `m ≤ n`. -/
lemma ve_X_Pa (n : ℕ) : ve_seq (K := K) 0 1 (n + 1) = (-1) ^ n * ve_Pa 0 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [ve_seq, ve_Pa_zero]
    · simp [ve_seq, ve_Pa_one]
    · rw [show n + 1 + 1 + 1 = n + 1 + 2 by ring, ve_seq_rec, ih n (by omega),
        ih (n + 1) (by omega),
        ve_Pa_rec]
      ring

/-- `Y_{n+1} = (−1)ⁿ·Σ_m p^{T(n+1−2m)−1}[n−m, m]`, in the form `p^{T(k)+k}`, `k = n − 2m`. -/
lemma ve_Y_Pa (n : ℕ) : ve_seq (K := K) 1 0 (n + 2) = (-1) ^ n * ve_Pa 1 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [ve_seq, ve_Pa_zero]
    · simp [ve_seq, ve_Pa_one]
    · rw [show n + 1 + 1 + 2 = n + 2 + 2 by ring, ve_seq_rec, ih n (by omega),
        ih (n + 1) (by omega),
        ve_Pa_rec]
      ring

lemma ve_Pa_half (a n : ℕ) : ve_Pa (K := K) a n =
    ∑ m ∈ Finset.range (n / 2 + 1), (pp : K⸨X⸩) ^ ve_e a (n - 2 * m) * ve_gb (n - m) m := by
  refine (Finset.sum_subset (fun m hm ↦ by simp only [Finset.mem_range] at hm ⊢; omega)
    fun m hm hm' ↦ ?_).symm
  simp only [Finset.mem_range] at hm hm'
  rw [ve_gb_gt (by omega), mul_zero]

lemma ve_v_Pa (a n : ℕ) : Valued.v (ve_Pa (K := K) a n) ≤ 1 :=
  Valuation.map_sum_le _ fun m _ ↦ by
    rw [map_mul, v_pp_pow]
    calc _ ≤ 1 * 1 := mul_le_mul' (by rw [← exp_zero, exp_le_exp]; omega) (ve_v_gb _ _)
      _ = 1 := one_mul 1

/-- (ii): `X_n = (−1)ⁿ·Σ_{m=0}^{⌊n/2⌋} p^{(n−2m)(n−2m+1)/2}·[n−m, m]`. -/
lemma ve_X_closed (n : ℕ) : ve_seq (K := K) 0 1 (n + 1) = (-1) ^ n *
    ∑ m ∈ Finset.range (n / 2 + 1),
      (pp : K⸨X⸩) ^ ((n - 2 * m) * (n - 2 * m + 1) / 2) * ve_gb (n - m) m := by
  rw [ve_X_Pa, ve_Pa_half]
  simp only [ve_e, zero_mul, add_zero]

/-- (ii): `Y_n = (−1)^{n−1}·Σ_{m=0}^{⌊(n−1)/2⌋} p^{(n−2m)(n−2m+1)/2−1}·[n−1−m, m]` for `n ≥ 1`. -/
lemma ve_Y_closed {n : ℕ} (hn : 1 ≤ n) : ve_seq (K := K) 1 0 (n + 1) = (-1) ^ (n - 1) *
    ∑ m ∈ Finset.range ((n - 1) / 2 + 1),
      (pp : K⸨X⸩) ^ ((n - 2 * m) * (n - 2 * m + 1) / 2 - 1) * ve_gb (n - 1 - m) m := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [ve_Y_Pa, ve_Pa_half, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_range] at hm
  rw [show j + 1 - 2 * m = j - 2 * m + 1 by omega, ve_tri_succ, ve_e]
  congr 2
  omega

/-! ### `U(T)`, `V(T)` as values -/

lemma ve_v_X (n : ℕ) : Valued.v (ve_seq (K := K) 0 1 (n + 1)) ≤ 1 := by
  rw [ve_X_Pa, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact ve_v_Pa 0 n

lemma ve_v_Y (n : ℕ) : Valued.v (ve_seq (K := K) 1 0 (n + 1)) ≤ 1 := by
  rcases n with _ | n
  · simp [ve_seq]
  · rw [ve_Y_Pa, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact ve_v_Pa 1 n

/-- The terms `(−T)ⁿpⁿ(p; q)_n·A_{n+1}` of `U`, `V` (`A = X` or `Y`, indexed from `−1`). -/
noncomputable def ve_Ut (A : ℕ → K⸨X⸩) (T : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n * A (n + 1)

/-- `U(T) = Σ_n (−T)ⁿpⁿ(p; q)_n X_n`. -/
noncomputable def ve_U (T : K⸨X⸩) : K⸨X⸩ := ∑' n, ve_Ut (ve_seq 0 1) T n

/-- `V(T) = Σ_n (−T)ⁿpⁿ(p; q)_n Y_n`. -/
noncomputable def ve_V (T : K⸨X⸩) : K⸨X⸩ := ∑' n, ve_Ut (ve_seq 1 0) T n

lemma ve_hasSum_Ut {A : ℕ → K⸨X⸩} (hA : ∀ n, Valued.v (A (n + 1)) ≤ 1) {T : K⸨X⸩}
    (hT : Valued.v T ≤ 1) : HasSum (ve_Ut A T) (∑' n, ve_Ut A T n) :=
  (LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
    rw [ve_Ut, map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, Valuation.map_neg, v_pp_pow]
    calc _ ≤ 1 ^ n * exp (-(n : ℤ)) * 1 := by gcongr; exact hA n
      _ = _ := by rw [one_pow, one_mul, mul_one, add_zero]).hasSum

lemma ve_hasSum_U {T : K⸨X⸩} (hT : Valued.v T ≤ 1) : HasSum (ve_Ut (ve_seq 0 1) T) (ve_U T) :=
  ve_hasSum_Ut ve_v_X hT

lemma ve_hasSum_V {T : K⸨X⸩} (hT : Valued.v T ≤ 1) : HasSum (ve_Ut (ve_seq 1 0) T) (ve_V T) :=
  ve_hasSum_Ut ve_v_Y hT

lemma ve_r3 (r : ℕ) : r * (r + 3) / 2 = r * (r + 1) / 2 + r := by
  rw [show r * (r + 3) = r * (r + 1) + r * 2 by ring, Nat.add_mul_div_right _ _ two_pos]

lemma ve_r5 (r : ℕ) : r * (r + 5) / 2 = r * (r + 1) / 2 + 2 * r := by
  rw [show r * (r + 5) = r * (r + 1) + (2 * r) * 2 by ring, Nat.add_mul_div_right _ _ two_pos]

lemma ve_v_dterm {T : K⸨X⸩} (hT : Valued.v T ≤ 1) (r m c : ℕ) :
    Valued.v (T ^ (r + 2 * m + c) * (pp : K⸨X⸩) ^ (r * (r + 3 + 2 * c) / 2 + 2 * m + c) *
      ((pp : K⸨X⸩); pp ^ 2)_(r + 2 * m + c) * ve_gb (r + m) m) ≤
        exp (-((r + m : ℕ) : ℤ)) := by
  rw [map_mul, map_mul, map_mul, ve_v_c, mul_one, map_pow, v_pp_pow]
  calc _ ≤ 1 ^ (r + 2 * m + c) * exp (-((r * (r + 3 + 2 * c) / 2 + 2 * m + c : ℕ) : ℤ)) * 1 := by
        gcongr
        · exact ve_v_gb _ _
    _ ≤ _ := by
      rw [one_pow, one_mul, mul_one, exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      have : r ≤ r * (r + 3 + 2 * c) / 2 := by
        rw [Nat.le_div_iff_mul_le two_pos]; nlinarith
      omega

/-- (ii): `U(T) = Σ_{r,m≥0} T^{r+2m}·p^{r(r+3)/2+2m}·(p; q)_{r+2m}·[r+m, m]`. -/
lemma ve_U_double {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    HasSum (fun x : ℕ × ℕ ↦ T ^ (x.1 + 2 * x.2) * (pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + 2 * x.2) *
      ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2) * ve_gb (x.1 + x.2) x.2) (ve_U T) := by
  have hs : Summable (fun x : ℕ × ℕ ↦ T ^ (x.1 + 2 * x.2) *
      (pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + 2 * x.2) *
        ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2) * ve_gb (x.1 + x.2) x.2) :=
    ve_summable_prod' 0 fun x ↦ by
      simpa using ve_v_dterm hT x.1 x.2 0
  have h := ve_regroup' 2 two_pos hs.hasSum
  have e := h.unique ((ve_hasSum_U hT).congr_fun fun k ↦ ?_)
  · rw [← e]; exact hs.hasSum
  rw [ve_Ut, ve_X_Pa, ve_Pa_half, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  have hk : k - 2 * j + 2 * j = k := by omega
  rw [hk, show k - 2 * j + j = k - j by omega, ve_e, ve_r3, neg_pow]
  have h2 : ((-1 : K⸨X⸩) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [show (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + (k - 2 * j) + 2 * j) =
    pp ^ k * pp ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + 0 * (k - 2 * j)) by
      rw [← pow_add]; congr 1; omega]
  linear_combination (-(T ^ k * (pp : K⸨X⸩) ^ k * ((pp : K⸨X⸩); pp ^ 2)_k *
    (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + 0 * (k - 2 * j)) * ve_gb (k - j) j)) * h2

/-- (ii): `V(T) = −Σ_{r,m≥0} T^{r+2m+1}·p^{r(r+5)/2+2m+1}·(p; q)_{r+2m+1}·[r+m, m]`. -/
lemma ve_V_double {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    HasSum (fun x : ℕ × ℕ ↦ -(T ^ (x.1 + 2 * x.2 + 1) *
      (pp : K⸨X⸩) ^ (x.1 * (x.1 + 5) / 2 + 2 * x.2 + 1) *
        ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2 + 1) * ve_gb (x.1 + x.2) x.2)) (ve_V T) := by
  have hs : Summable (fun x : ℕ × ℕ ↦ -(T ^ (x.1 + 2 * x.2 + 1) *
      (pp : K⸨X⸩) ^ (x.1 * (x.1 + 5) / 2 + 2 * x.2 + 1) *
        ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2 + 1) * ve_gb (x.1 + x.2) x.2)) :=
    ve_summable_prod' 0 fun x ↦ by
      rw [Valuation.map_neg]
      simpa using ve_v_dterm hT x.1 x.2 1
  have h := ve_regroup' 2 two_pos hs.hasSum
  have hV := ve_hasSum_V hT
  rw [← hasSum_nat_add_iff' 1] at hV
  have e0 : ve_seq (K := K) 1 0 1 = 0 := rfl
  simp only [Finset.range_one, Finset.sum_singleton, ve_Ut, zero_add, e0, mul_zero,
    sub_zero] at hV
  have e := h.unique (hV.congr_fun fun k ↦ ?_)
  · rw [← e]; exact hs.hasSum
  rw [ve_Y_Pa, ve_Pa_half, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_range] at hj
  have hk : k - 2 * j + 2 * j = k := by omega
  rw [hk, show k - 2 * j + j = k - j by omega, ve_e, ve_r5, neg_pow, pow_succ (-1 : K⸨X⸩)]
  have h2 : ((-1 : K⸨X⸩) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [show (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + 2 * (k - 2 * j) + 2 * j + 1) =
    pp ^ (k + 1) * pp ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + 1 * (k - 2 * j)) by
      rw [← pow_add]; congr 1; omega]
  linear_combination (T ^ (k + 1) * (pp : K⸨X⸩) ^ (k + 1) * ((pp : K⸨X⸩); pp ^ 2)_(k + 1) *
    (pp : K⸨X⸩) ^ ((k - 2 * j) * (k - 2 * j + 1) / 2 + 1 * (k - 2 * j)) * ve_gb (k - j) j) * h2

/-! ### The Wronskian identity of Lemma P99 (i) -/

lemma ve_eq_zero_of_v_le {x : K⸨X⸩} (h : ∀ n : ℕ, Valued.v x ≤ exp (-(n : ℤ))) : x = 0 := by
  by_contra hx
  have hz : exp (WithZero.log (Valued.v x)) = Valued.v x :=
    exp_log ((Valuation.ne_zero_iff _).mpr hx)
  generalize WithZero.log (Valued.v x) = z at hz
  have h1 := h (1 - z).toNat
  rw [← hz, exp_le_exp] at h1
  have := Int.self_le_toNat (1 - z)
  omega

lemma ve_v_ω_sub {Z : K⸨X⸩} {n : ℕ} (hZ : Valued.v Z ≤ exp (-(n : ℤ))) :
    Valued.v (ve_ω Z - 1) ≤ exp (-(n : ℤ)) := by
  have h := ve_hasSum_ω' Z
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, ve_ωt, pow_zero, mul_one, qPochhammer_zero,
    div_one, zero_mul, Nat.zero_div] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun s ↦ ?_
  rw [map_div₀, ve_v_c2, div_one, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * exp (-(n : ℤ)) ^ (s + 1) := by
        gcongr
        rw [v_pp]; exact pow_le_one₀ zero_le (by rw [← exp_zero, exp_le_exp]; omega)
    _ ≤ _ := by
      rw [one_mul, ← exp_nsmul, exp_le_exp, nsmul_eq_mul]; push_cast; nlinarith

/-- `C(Y) = ω₀(Y)ω₀(−pY) + ω₀(−Y)ω₀(pY)`. -/
noncomputable def ve_W (Y : K⸨X⸩) : K⸨X⸩ :=
  ve_ω Y * ve_ω (-(pp * Y)) + ve_ω (-Y) * ve_ω (pp * Y)

lemma ve_W_shift (Y : K⸨X⸩) : ve_W Y = ve_W (Y * pp) := by
  have h1 : ve_ω Y = ve_ω (pp * (pp * Y)) + pp * Y * ve_ω (pp * Y) := by
    rw [ve_ω_rec' Y, show Y * (pp : K⸨X⸩) ^ 2 = pp * (pp * Y) by ring,
      show Y * (pp : K⸨X⸩) = pp * Y by ring]
  have h2 : ve_ω (-Y) = ve_ω (-(pp * (pp * Y))) - pp * Y * ve_ω (-(pp * Y)) := by
    rw [ve_ω_rec' (-Y), show -Y * (pp : K⸨X⸩) ^ 2 = -(pp * (pp * Y)) by ring,
      show -Y * (pp : K⸨X⸩) = -(pp * Y) by ring]
    ring
  rw [ve_W, ve_W, h1, h2, show Y * (pp : K⸨X⸩) = pp * Y by ring]
  ring

/-- Lemma P99 (i): `ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2` for every `Y`. -/
lemma ve_wronskian (Y : K⸨X⸩) : ve_ω Y * ve_ω (-(pp * Y)) + ve_ω (-Y) * ve_ω (pp * Y) = 2 := by
  change ve_W Y = 2
  rw [← sub_eq_zero]
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  have hsh : ∀ k : ℕ, ve_W Y = ve_W (Y * pp ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, ve_W_shift, pow_succ, mul_assoc]
  refine ve_eq_zero_of_v_le fun n ↦ ?_
  rw [hsh (n + m)]
  set Z := Y * (pp : K⸨X⸩) ^ (n + m)
  have hZ : Valued.v Z ≤ exp (-(n : ℤ)) := by
    rw [map_mul, v_pp_pow]
    calc _ ≤ exp (m : ℤ) * exp (-((n + m : ℕ) : ℤ)) := by gcongr
      _ = _ := by rw [← exp_add]; push_cast; ring_nf
  have hZ' : Valued.v (pp * Z) ≤ exp (-(n : ℤ)) := by
    rw [map_mul, v_pp]
    calc _ ≤ 1 * exp (-(n : ℤ)) := by gcongr; rw [← exp_zero, exp_le_exp]; omega
      _ = _ := one_mul _
  have ha := ve_v_ω_sub hZ
  have hb := ve_v_ω_sub (Z := -(pp * Z)) (by rwa [Valuation.map_neg])
  have hc := ve_v_ω_sub (Z := -Z) (by rwa [Valuation.map_neg])
  have hd := ve_v_ω_sub hZ'
  have e : ve_W Z - 2 = (ve_ω Z - 1) + (ve_ω (-(pp * Z)) - 1) +
      (ve_ω Z - 1) * (ve_ω (-(pp * Z)) - 1) + (ve_ω (-Z) - 1) + (ve_ω (pp * Z) - 1) +
        (ve_ω (-Z) - 1) * (ve_ω (pp * Z) - 1) := by rw [ve_W]; ring
  rw [e]
  have h1 : exp (-(n : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
  have hm : ∀ x y : K⸨X⸩, Valued.v x ≤ exp (-(n : ℤ)) → Valued.v y ≤ exp (-(n : ℤ)) →
      Valued.v (x * y) ≤ exp (-(n : ℤ)) := fun x y hx hy ↦ by
    rw [map_mul]
    calc _ ≤ exp (-(n : ℤ)) * 1 := mul_le_mul' hx (hy.trans h1)
      _ = _ := mul_one _
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ ha hb) (hm _ _ ha hb)) hc) hd)
    (hm _ _ hc hd)

/-! ### (i): `U` and `V` from `F(T, p)` and `F(−T, −p)` -/

/-- Every solution of the recurrence is `A₁·X + A₀·Y` (indexed from `−1`). -/
lemma ve_split {A : ℕ → K⸨X⸩} (hA : ∀ k, A (k + 2) = A k - (pp : K⸨X⸩) ^ (k + 1) * A (k + 1))
    (k : ℕ) : A k = A 1 * ve_seq 0 1 k + A 0 * ve_seq 1 0 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [ve_seq]
    · simp [ve_seq]
    · rw [hA, ve_seq_rec, ve_seq_rec, ih k (by omega), ih (k + 1) (by omega)]
      ring

lemma ve_hasSum_split {A : ℕ → K⸨X⸩}
    (hA : ∀ k, A (k + 2) = A k - (pp : K⸨X⸩) ^ (k + 1) * A (k + 1)) {T : K⸨X⸩}
    (hT : Valued.v T ≤ 1) : HasSum (ve_Ut A T) (A 1 * ve_U T + A 0 * ve_V T) :=
  (((ve_hasSum_U hT).mul_left (A 1)).add ((ve_hasSum_V hT).mul_left (A 0))).congr_fun fun n ↦ by
    rw [ve_Ut, ve_Ut, ve_Ut, ve_split hA (n + 1)]; ring

/-- `ã`, indexed from `−1`: `ve_At k = ã_{k−1} = −(−1)^k·ω₀(−p^k)`. -/
noncomputable def ve_At (k : ℕ) : K⸨X⸩ := -(-1) ^ k * ve_ω (-(pp : K⸨X⸩) ^ k)

lemma ve_At_rec (k : ℕ) :
    ve_At (K := K) (k + 2) = ve_At k - (pp : K⸨X⸩) ^ (k + 1) * ve_At (k + 1) := by
  have h := ve_ω_rec' (K := K) (-(pp : K⸨X⸩) ^ k)
  rw [ve_At, ve_At, ve_At, show -(pp : K⸨X⸩) ^ (k + 2) = -pp ^ k * pp ^ 2 by ring,
    show -(pp : K⸨X⸩) ^ (k + 1) = -pp ^ k * pp by ring, pow_succ (-1 : K⸨X⸩) (k + 1),
    pow_succ (-1 : K⸨X⸩) k]
  linear_combination ((-1 : K⸨X⸩) ^ k) * h

lemma ve_two_ne (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) from (map_ofNat _ 2).symm]
  exact HahnSeries.C_ne_zero h2

/-- Lemma P100 (i). -/
lemma ve_P100_i {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    HasSum (fun n ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
      ((-1) ^ n * ve_ω (-(pp : K⸨X⸩) ^ (n + 1)))) (ve_F (-T) (-pp)) ∧
    (∀ k, ve_At (K := K) (k + 2) = ve_At k - (pp : K⸨X⸩) ^ (k + 1) * ve_At (k + 1)) ∧
    ve_F T pp = ve_ω pp * ve_U T + ve_ω 1 * ve_V T ∧
    ve_F (-T) (-pp) = ve_ω (-pp) * ve_U T - ve_ω (-1) * ve_V T ∧
    ve_ω pp * (-ve_ω (-1)) - ve_ω 1 * ve_ω (-pp) = (-2 : K⸨X⸩) ∧
    2 * ve_U T = ve_ω (-1) * ve_F T pp + ve_ω 1 * ve_F (-T) (-pp) ∧
    2 * ve_V T = ve_ω (-pp) * ve_F T pp - ve_ω pp * ve_F (-T) (-pp) := by
  have hT' : Valued.v (-T) ≤ 1 := by rwa [Valuation.map_neg]
  have hn : HasSum (fun n ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
      ((-1) ^ n * ve_ω (-(pp : K⸨X⸩) ^ (n + 1)))) (ve_F (-T) (-pp)) :=
    (ve_hasSum_F hT' (-pp)).congr_fun fun n ↦ by
      rw [ve_Ft, show -(pp : K⸨X⸩) * pp ^ n = -pp ^ (n + 1) by ring, neg_neg, neg_pow T]
      ring_nf
      rw [mul_comm n 2, pow_mul, neg_one_sq, one_pow, mul_one]
  have hF : ve_F T pp = ve_ω pp * ve_U T + ve_ω 1 * ve_V T := by
    refine (ve_hasSum_F hT pp).unique ((ve_hasSum_split ve_Om_rec hT).congr_fun fun n ↦ ?_)
      |>.trans ?_
    · rw [ve_Ft, ve_Ut, ve_Om, show (pp : K⸨X⸩) * pp ^ n = pp ^ (n + 1) by ring]
    · simp [ve_Om]
  have hG : ve_F (-T) (-pp) = ve_ω (-pp) * ve_U T - ve_ω (-1) * ve_V T := by
    refine hn.unique ((ve_hasSum_split ve_At_rec hT).congr_fun fun n ↦ ?_) |>.trans ?_
    · rw [ve_Ut, ve_At, pow_succ (-1 : K⸨X⸩) n]; ring
    · simp [ve_At]; ring
  have hW := ve_wronskian (K := K) 1
  simp only [mul_one] at hW
  refine ⟨hn, ve_At_rec, hF, hG, by linear_combination -hW, ?_, ?_⟩
  · rw [hF, hG]; linear_combination -(ve_U T) * hW
  · rw [hF, hG]; linear_combination -(ve_V T) * hW

/-! ### (iii): generating functions -/

/-- `X(z) = Σ_n X_n zⁿ`. -/
noncomputable def ve_Xz : PowerSeries K⸨X⸩ := PowerSeries.mk fun n ↦ ve_seq 0 1 (n + 1)

/-- `Y(z) = Σ_n Y_n zⁿ`. -/
noncomputable def ve_Yz : PowerSeries K⸨X⸩ := PowerSeries.mk fun n ↦ ve_seq 1 0 (n + 1)

lemma ve_gen_eq (A0 A1 : K⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * PowerSeries.mk (fun n ↦ ve_seq A0 A1 (n + 1)) +
      PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X *
        PowerSeries.rescale (pp : K⸨X⸩) (PowerSeries.mk fun n ↦ ve_seq A0 A1 (n + 1))) =
      if n = 0 then A1 else if n = 1 then ve_seq A0 A1 2 + pp * A1 else 0 := by
  rw [sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp [ve_seq]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, ve_seq]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
      show 2 ≤ n + 2 by omega, ↓reduceIte, show n + 2 - 2 = n by omega,
      show n + 1 + 1 ≠ 0 by omega, show n + 1 + 1 ≠ 1 by omega]
    rw [show n + 1 + 1 + 1 = n + 1 + 2 by ring, ve_seq_rec, pow_succ]
    ring

/-- (iii): `(1 − z²)X(z) + pz·X(pz) = 1`. -/
lemma ve_Xz_eq : (1 - PowerSeries.X ^ 2) * ve_Xz (K := K) +
    PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) ve_Xz = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [ve_Xz, ve_gen_eq, PowerSeries.coeff_one]
  rcases n with _ | _ | n <;> simp [ve_seq]

/-- (iii): `(1 − z²)Y(z) + pz·Y(pz) = z`. -/
lemma ve_Yz_eq : (1 - PowerSeries.X ^ 2) * ve_Yz (K := K) +
    PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) ve_Yz =
      PowerSeries.X := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [ve_Yz, ve_gen_eq, PowerSeries.coeff_X]
  rcases n with _ | _ | n <;> simp [ve_seq]

/-- (iii): `U(T)` is the constant term in `z` of `X(z)·f(−pT/z)`: the sum of
`[zⁿ]X(z)·[z^{−n}]f(−pT/z) = X_n·(p; q)_n(−pT)ⁿ`. -/
lemma ve_U_ct {T : K⸨X⸩} (hT : Valued.v T ≤ 1) : HasSum (fun n ↦ PowerSeries.coeff n ve_Xz *
    (((pp : K⸨X⸩); pp ^ 2)_n * (-(pp * T)) ^ n)) (ve_U T) :=
  (ve_hasSum_U hT).congr_fun fun n ↦ by
    rw [ve_Ut, ve_Xz, PowerSeries.coeff_mk, neg_mul_eq_mul_neg, mul_pow]; ring

/-- (iii): `V(T)` is the constant term in `z` of `Y(z)·f(−pT/z)`. -/
lemma ve_V_ct {T : K⸨X⸩} (hT : Valued.v T ≤ 1) : HasSum (fun n ↦ PowerSeries.coeff n ve_Yz *
    (((pp : K⸨X⸩); pp ^ 2)_n * (-(pp * T)) ^ n)) (ve_V T) :=
  (ve_hasSum_V hT).congr_fun fun n ↦ by
    rw [ve_Ut, ve_Yz, PowerSeries.coeff_mk, neg_mul_eq_mul_neg, mul_pow]; ring

/-! ### (iv): the operator `L` at `T = 0` -/

open Polynomial in
/-- The coefficients `a_k(T)` of `L = Σ_{k=0}^{4} a_k(T)σ^k`. -/
noncomputable def ve_a : ℕ → K⸨X⸩[X]
  | 0 => 1 + C (-(pp : K⸨X⸩) ^ 2) * X ^ 2
  | 1 => C (-(pp : K⸨X⸩) ^ 2) * X ^ 1
  | 2 => C ((pp : K⸨X⸩) ^ 3 * (1 + pp ^ 2)) * X ^ 2
  | 3 => C ((pp : K⸨X⸩) ^ 3) * X ^ 1
  | 4 => C (-(pp : K⸨X⸩) ^ 6) * X ^ 2
  | _ => 0

/-- `L = Σ_k a_k(T)·σ^k` with `σg(T) = g(pT)`. -/
lemma ve_L_eq (g : PowerSeries K⸨X⸩) :
    ve_L g = ∑ k ∈ Finset.range 5, (ve_a (K := K) k : PowerSeries K⸨X⸩) *
      PowerSeries.rescale ((pp : K⸨X⸩) ^ k) g := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ve_a,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, pow_zero, pow_one, PowerSeries.rescale_one,
    RingHom.id_apply, ve_L]
  simp only [map_neg, map_add, map_mul, map_pow]
  ring

lemma ve_mono {c : K⸨X⸩} (hc : c ≠ 0) (n : ℕ) :
    (Polynomial.C c * Polynomial.X ^ n).natTrailingDegree = n ∧
      (Polynomial.C c * Polynomial.X ^ n).trailingCoeff = c := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_monomial hc, Polynomial.coeff_monomial]
  simp

lemma ve_one_add_pp2 : (1 : K⸨X⸩) + pp ^ 2 ≠ 0 := by
  intro h
  have := Valuation.map_one_add_of_lt (Valued.v (R := K⸨X⸩)) (x := (pp : K⸨X⸩) ^ 2)
    (by rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num)
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The orders of vanishing at `T = 0` and the lowest coefficients of `a₀, …, a₄`. -/
lemma ve_a_low :
    (ve_a (K := K) 0).natTrailingDegree = 0 ∧ (ve_a (K := K) 0).trailingCoeff = 1 ∧
    (ve_a (K := K) 1).natTrailingDegree = 1 ∧ (ve_a (K := K) 1).trailingCoeff = -pp ^ 2 ∧
    (ve_a (K := K) 2).natTrailingDegree = 2 ∧
      (ve_a (K := K) 2).trailingCoeff = pp ^ 3 * (1 + pp ^ 2) ∧
    (ve_a (K := K) 3).natTrailingDegree = 1 ∧ (ve_a (K := K) 3).trailingCoeff = pp ^ 3 ∧
    (ve_a (K := K) 4).natTrailingDegree = 2 ∧ (ve_a (K := K) 4).trailingCoeff = -pp ^ 6 := by
  have hp := pp_ne_zero (K := K)
  have h0 : (ve_a (K := K) 0).coeff 0 = 1 := by simp [ve_a]
  have h0' : (ve_a (K := K) 0).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0]; exact one_ne_zero))
  refine ⟨h0', by rw [Polynomial.trailingCoeff, h0', h0], ?_⟩
  simp only [ve_a]
  refine ⟨(ve_mono (neg_ne_zero.mpr (pow_ne_zero 2 hp)) 1).1,
    (ve_mono (neg_ne_zero.mpr (pow_ne_zero 2 hp)) 1).2,
    (ve_mono (mul_ne_zero (pow_ne_zero 3 hp) ve_one_add_pp2) 2).1,
    (ve_mono (mul_ne_zero (pow_ne_zero 3 hp) ve_one_add_pp2) 2).2,
    (ve_mono (pow_ne_zero 3 hp) 1).1, (ve_mono (pow_ne_zero 3 hp) 1).2,
    (ve_mono (neg_ne_zero.mpr (pow_ne_zero 6 hp)) 2).1,
    (ve_mono (neg_ne_zero.mpr (pow_ne_zero 6 hp)) 2).2⟩

/-- The lower Newton polygon of `(k, ord_{T=0} a_k)`: every point lies on or above the line
`3·o = k` through `k = 0, 3` and on or above the line `o = k − 2` through `k = 3, 4`. -/
lemma ve_newton (k : ℕ) (hk : k ≤ 4) :
    k ≤ 3 * (ve_a (K := K) k).natTrailingDegree ∧ k ≤ (ve_a (K := K) k).natTrailingDegree + 2 := by
  obtain ⟨h0, -, h1, -, h2, -, h3, -, h4, -⟩ := ve_a_low (K := K)
  interval_cases k <;> simp_all

/-! ### The tagged statements -/

/-- Lemma P99 (i) of v118: `ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2` for every `Y`.

Scope: formal, in `K⸨X⸩` with `p = X`, every `Y ∈ K⸨X⸩` (for `|p| < 1`, every `Y`); the proof is
the one of the text (`C(Y) = C(pY)` and `C(pⁿY) → C(0) = 2`). Not included: the clause
"in particular `A_n·B_{n+1} + A_{n+1}·B_n = 2`", which concerns the nome `p₀` and `Y = i·p₀^{n+1}`.
[formalises: v118 Lemma P99 (i, the identity for every Y)] -/
theorem lemmaP99_i (Y : K⸨X⸩) :
    ve_ω Y * ve_ω (-(pp * Y)) + ve_ω (-Y) * ve_ω (pp * Y) = 2 :=
  ve_wronskian Y

/-- Lemma P100 (i): `F(−T, −p) = Σ_n (−T)ⁿpⁿ(p; q)_n·ã_n` with `ã_n = (−1)ⁿω₀(−p^{n+1})`, a
solution of the recurrence of the `a_n`; `F(T, p) = ω₀(p)·U + ω₀(1)·V`,
`F(−T, −p) = ω₀(−p)·U − ω₀(−1)·V`, the determinant of this system is `−2`, and
`U = ½·[ω₀(−1)F(T, p) + ω₀(1)F(−T, −p)]`, `V = ½·[ω₀(−p)F(T, p) − ω₀(p)F(−T, −p)]`.

Scope: formal, in `K⸨X⸩` with `p = X`, at every `T` with `v(T) ≤ 1`, `char K ≠ 2`; `U`, `V` are
`ve_U`, `ve_V` (the sums `Σ (−T)ⁿpⁿ(p; q)_n X_n`, `… Y_n`); `ve_At k = ã_{k−1}` (indexed from
`−1`, so the recurrence is `ã_{n+2} = ã_n − p^{n+2}ã_{n+1}` for `n ≥ −1`).
[formalises: v119 Lemma P100 (i)] -/
theorem lemmaP100_i (h2 : (2 : K) ≠ 0) {T : K⸨X⸩} (hT : Valued.v T ≤ 1) :
    HasSum (fun n ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
      ((-1) ^ n * ve_ω (-(pp : K⸨X⸩) ^ (n + 1)))) (ve_F (-T) (-pp)) ∧
    (∀ k, ve_At (K := K) (k + 2) = ve_At k - (pp : K⸨X⸩) ^ (k + 1) * ve_At (k + 1)) ∧
    ve_F T pp = ve_ω pp * ve_U T + ve_ω 1 * ve_V T ∧
    ve_F (-T) (-pp) = ve_ω (-pp) * ve_U T - ve_ω (-1) * ve_V T ∧
    ve_ω pp * (-ve_ω (-1)) - ve_ω 1 * ve_ω (-pp) = (-2 : K⸨X⸩) ∧
    ve_U T = 2⁻¹ * (ve_ω (-1) * ve_F T pp + ve_ω 1 * ve_F (-T) (-pp)) ∧
    ve_V T = 2⁻¹ * (ve_ω (-pp) * ve_F T pp - ve_ω pp * ve_F (-T) (-pp)) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := ve_P100_i hT
  have h := ve_two_ne h2
  refine ⟨a, b, c, d, e, ?_, ?_⟩
  · rw [← f]; field_simp
  · rw [← g]; field_simp

/-- Lemma P100 (ii): `X_n = (−1)ⁿ·Σ_{m=0}^{⌊n/2⌋} p^{(n−2m)(n−2m+1)/2}·[n−m, m]` for `n ≥ 0`,
`Y_n = (−1)^{n−1}·Σ_{m=0}^{⌊(n−1)/2⌋} p^{(n−2m)(n−2m+1)/2−1}·[n−1−m, m]` for `n ≥ 1`, and the
double sums for `U(T)` and `V(T)`.

Scope: formal, in `K⸨X⸩` with `p = X`; `[N, m]` is the Gaussian binomial in `q = p²` (`ve_gb`);
`ve_seq 0 1 (n + 1) = X_n`, `ve_seq 1 0 (n + 1) = Y_n`; the double sums at every `T` with
`v(T) ≤ 1`.
[formalises: v119 Lemma P100 (ii)] -/
theorem lemmaP100_ii :
    (∀ n : ℕ, ve_seq (K := K) 0 1 (n + 1) = (-1) ^ n * ∑ m ∈ Finset.range (n / 2 + 1),
      (pp : K⸨X⸩) ^ ((n - 2 * m) * (n - 2 * m + 1) / 2) * ve_gb (n - m) m) ∧
    (∀ n : ℕ, 1 ≤ n → ve_seq (K := K) 1 0 (n + 1) = (-1) ^ (n - 1) *
      ∑ m ∈ Finset.range ((n - 1) / 2 + 1),
        (pp : K⸨X⸩) ^ ((n - 2 * m) * (n - 2 * m + 1) / 2 - 1) * ve_gb (n - 1 - m) m) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x : ℕ × ℕ ↦ T ^ (x.1 + 2 * x.2) *
      (pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + 2 * x.2) * ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2) *
        ve_gb (x.1 + x.2) x.2) (ve_U T)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x : ℕ × ℕ ↦ -(T ^ (x.1 + 2 * x.2 + 1) *
      (pp : K⸨X⸩) ^ (x.1 * (x.1 + 5) / 2 + 2 * x.2 + 1) *
        ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2 + 1) * ve_gb (x.1 + x.2) x.2)) (ve_V T)) :=
  ⟨ve_X_closed, fun _ hn ↦ ve_Y_closed hn, fun _ hT ↦ ve_U_double hT, fun _ hT ↦ ve_V_double hT⟩

/-- Lemma P100 (iii): `X(z) = Σ X_n zⁿ`, `Y(z) = Σ Y_n zⁿ` satisfy `(1 − z²)X(z) + pz·X(pz) = 1`
and `(1 − z²)Y(z) + pz·Y(pz) = z`, and `U(T)`, `V(T)` are the constant terms in `z` of
`X(z)·f(−pT/z)`, `Y(z)·f(−pT/z)`.

Scope: formal, in `K⸨X⸩` with `p = X`; `X(z)`, `Y(z)` as power series in `z` over `K⸨X⸩`; the
constant term of `X(z)·f(−pT/z)` is the sum `Σ_n [zⁿ]X(z)·[z^{−n}]f(−pT/z)` with
`f(−pT/z) = Σ_n (p; q)_n(−pT)ⁿz^{−n}`, at every `T` with `v(T) ≤ 1` (in place of the annulus
`|pT| < |z| < 1`).
[formalises: v119 Lemma P100 (iii)] -/
theorem lemmaP100_iii :
    (1 - PowerSeries.X ^ 2) * ve_Xz (K := K) +
      PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) ve_Xz = 1 ∧
    (1 - PowerSeries.X ^ 2) * ve_Yz (K := K) +
      PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) ve_Yz =
        PowerSeries.X ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun n ↦ PowerSeries.coeff n ve_Xz *
      (((pp : K⸨X⸩); pp ^ 2)_n * (-(pp * T)) ^ n)) (ve_U T)) ∧
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun n ↦ PowerSeries.coeff n ve_Yz *
      (((pp : K⸨X⸩); pp ^ 2)_n * (-(pp * T)) ^ n)) (ve_V T)) :=
  ⟨ve_Xz_eq, ve_Yz_eq, fun _ hT ↦ ve_U_ct hT, fun _ hT ↦ ve_V_ct hT⟩

/-- Lemma P100 (iv): `L = Σ_{k=0}^{4} a_k(T)σ^k` with `a₀ = 1 − p²T²`, `a₁ = −p²T`,
`a₂ = p³(1 + p²)T²`, `a₃ = p³T`, `a₄ = −p⁶T²`; the orders of vanishing at `T = 0` are
`0, 1, 2, 1, 2`; the lower Newton polygon has the edge of slope `1/3` from `k = 0` to `k = 3` and
the edge of slope `1` from `k = 3` to `k = 4`; and the characteristic equations: the lowest
terms of `a₀`, `a₃` with `σ³h/h = λ³p^{−1}T^{−1}` give `1 + p²λ³`, those of `a₃`, `a₄` with
`σ^k h/h = μ^k p^{−k(k−1)/2}T^{−k}` give `μ³ − μ⁴`.

Scope: formal, in `K⸨X⸩` with `p = X`; `a_k ∈ K⸨X⸩[T]`, `σ` = `PowerSeries.rescale p` on
`K⸨X⸩⟦T⟧` (`ve_L` is the operator of Lemma P98 (ii)); the Newton polygon as the inequalities
`k ≤ 3·o_k`, `k ≤ o_k + 2` for `k ≤ 4`. Not included: the asymptotic ansatz `σh/h ∼ λT^{−1/3}`,
`σh/h ∼ μ/T` itself; the characteristic equations are the algebraic identities it leads to.
[formalises: v119 Lemma P100 (iv, coefficients, Newton polygon and characteristic equations)] -/
theorem lemmaP100_iv :
    (∀ g : PowerSeries K⸨X⸩, ve_L g = ∑ k ∈ Finset.range 5,
      (ve_a (K := K) k : PowerSeries K⸨X⸩) * PowerSeries.rescale ((pp : K⸨X⸩) ^ k) g) ∧
    ((ve_a (K := K) 0).natTrailingDegree = 0 ∧ (ve_a (K := K) 0).trailingCoeff = 1 ∧
      (ve_a (K := K) 1).natTrailingDegree = 1 ∧ (ve_a (K := K) 1).trailingCoeff = -pp ^ 2 ∧
      (ve_a (K := K) 2).natTrailingDegree = 2 ∧
        (ve_a (K := K) 2).trailingCoeff = pp ^ 3 * (1 + pp ^ 2) ∧
      (ve_a (K := K) 3).natTrailingDegree = 1 ∧ (ve_a (K := K) 3).trailingCoeff = pp ^ 3 ∧
      (ve_a (K := K) 4).natTrailingDegree = 2 ∧ (ve_a (K := K) 4).trailingCoeff = -pp ^ 6) ∧
    (∀ k ≤ 4, k ≤ 3 * (ve_a (K := K) k).natTrailingDegree ∧
      k ≤ (ve_a (K := K) k).natTrailingDegree + 2) ∧
    (∀ l : K⸨X⸩, (ve_a (K := K) 0).trailingCoeff +
      (ve_a (K := K) 3).trailingCoeff * (l ^ 3 * (pp : K⸨X⸩)⁻¹) = 1 + pp ^ 2 * l ^ 3) ∧
    (∀ μ : K⸨X⸩, (ve_a (K := K) 3).trailingCoeff * (μ ^ 3 * ((pp : K⸨X⸩) ^ 3)⁻¹) +
      (ve_a (K := K) 4).trailingCoeff * (μ ^ 4 * ((pp : K⸨X⸩) ^ 6)⁻¹) = μ ^ 3 - μ ^ 4) := by
  obtain ⟨h0, t0, h1, t1, h2, t2, h3, t3, h4, t4⟩ := ve_a_low (K := K)
  have hp := pp_ne_zero (K := K)
  refine ⟨ve_L_eq, ⟨h0, t0, h1, t1, h2, t2, h3, t3, h4, t4⟩, fun k hk ↦ ve_newton k hk,
    fun l ↦ ?_, fun μ ↦ ?_⟩
  · rw [t0, t3]; field_simp
  · rw [t3, t4]; field_simp; ring

/-- Lemma P100: parts (i)–(iv) (see `lemmaP100_i` … `lemmaP100_iv`).

Scope: as in the parts; formal, in `K⸨X⸩` with `p = X`, `char K ≠ 2`. Not included: the
asymptotic ansatz behind the characteristic equations of (iv).
[formalises: v119 Lemma P100 (formal content)] -/
theorem lemmaP100 (h2 : (2 : K) ≠ 0) :
    (∀ T : K⸨X⸩, Valued.v T ≤ 1 →
      HasSum (fun n ↦ (-T) ^ n * (pp : K⸨X⸩) ^ n * ((pp : K⸨X⸩); pp ^ 2)_n *
        ((-1) ^ n * ve_ω (-(pp : K⸨X⸩) ^ (n + 1)))) (ve_F (-T) (-pp)) ∧
      (∀ k, ve_At (K := K) (k + 2) = ve_At k - (pp : K⸨X⸩) ^ (k + 1) * ve_At (k + 1)) ∧
      ve_F T pp = ve_ω pp * ve_U T + ve_ω 1 * ve_V T ∧
      ve_F (-T) (-pp) = ve_ω (-pp) * ve_U T - ve_ω (-1) * ve_V T ∧
      ve_ω pp * (-ve_ω (-1)) - ve_ω 1 * ve_ω (-pp) = (-2 : K⸨X⸩) ∧
      ve_U T = 2⁻¹ * (ve_ω (-1) * ve_F T pp + ve_ω 1 * ve_F (-T) (-pp)) ∧
      ve_V T = 2⁻¹ * (ve_ω (-pp) * ve_F T pp - ve_ω pp * ve_F (-T) (-pp))) ∧
    ((∀ n : ℕ, ve_seq (K := K) 0 1 (n + 1) = (-1) ^ n * ∑ m ∈ Finset.range (n / 2 + 1),
        (pp : K⸨X⸩) ^ ((n - 2 * m) * (n - 2 * m + 1) / 2) * ve_gb (n - m) m) ∧
      (∀ n : ℕ, 1 ≤ n → ve_seq (K := K) 1 0 (n + 1) = (-1) ^ (n - 1) *
        ∑ m ∈ Finset.range ((n - 1) / 2 + 1),
          (pp : K⸨X⸩) ^ ((n - 2 * m) * (n - 2 * m + 1) / 2 - 1) * ve_gb (n - 1 - m) m) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x : ℕ × ℕ ↦ T ^ (x.1 + 2 * x.2) *
        (pp : K⸨X⸩) ^ (x.1 * (x.1 + 3) / 2 + 2 * x.2) * ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2) *
          ve_gb (x.1 + x.2) x.2) (ve_U T)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun x : ℕ × ℕ ↦ -(T ^ (x.1 + 2 * x.2 + 1) *
        (pp : K⸨X⸩) ^ (x.1 * (x.1 + 5) / 2 + 2 * x.2 + 1) *
          ((pp : K⸨X⸩); pp ^ 2)_(x.1 + 2 * x.2 + 1) * ve_gb (x.1 + x.2) x.2)) (ve_V T))) ∧
    ((1 - PowerSeries.X ^ 2) * ve_Xz (K := K) +
        PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) ve_Xz = 1 ∧
      (1 - PowerSeries.X ^ 2) * ve_Yz (K := K) +
        PowerSeries.C (pp : K⸨X⸩) * PowerSeries.X * PowerSeries.rescale (pp : K⸨X⸩) ve_Yz =
          PowerSeries.X ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun n ↦ PowerSeries.coeff n ve_Xz *
        (((pp : K⸨X⸩); pp ^ 2)_n * (-(pp * T)) ^ n)) (ve_U T)) ∧
      (∀ T : K⸨X⸩, Valued.v T ≤ 1 → HasSum (fun n ↦ PowerSeries.coeff n ve_Yz *
        (((pp : K⸨X⸩); pp ^ 2)_n * (-(pp * T)) ^ n)) (ve_V T))) ∧
    ((∀ g : PowerSeries K⸨X⸩, ve_L g = ∑ k ∈ Finset.range 5,
        (ve_a (K := K) k : PowerSeries K⸨X⸩) * PowerSeries.rescale ((pp : K⸨X⸩) ^ k) g) ∧
      ((ve_a (K := K) 0).natTrailingDegree = 0 ∧ (ve_a (K := K) 0).trailingCoeff = 1 ∧
        (ve_a (K := K) 1).natTrailingDegree = 1 ∧ (ve_a (K := K) 1).trailingCoeff = -pp ^ 2 ∧
        (ve_a (K := K) 2).natTrailingDegree = 2 ∧
          (ve_a (K := K) 2).trailingCoeff = pp ^ 3 * (1 + pp ^ 2) ∧
        (ve_a (K := K) 3).natTrailingDegree = 1 ∧ (ve_a (K := K) 3).trailingCoeff = pp ^ 3 ∧
        (ve_a (K := K) 4).natTrailingDegree = 2 ∧ (ve_a (K := K) 4).trailingCoeff = -pp ^ 6) ∧
      (∀ k ≤ 4, k ≤ 3 * (ve_a (K := K) k).natTrailingDegree ∧
        k ≤ (ve_a (K := K) k).natTrailingDegree + 2) ∧
      (∀ l : K⸨X⸩, (ve_a (K := K) 0).trailingCoeff +
        (ve_a (K := K) 3).trailingCoeff * (l ^ 3 * (pp : K⸨X⸩)⁻¹) = 1 + pp ^ 2 * l ^ 3) ∧
      (∀ μ : K⸨X⸩, (ve_a (K := K) 3).trailingCoeff * (μ ^ 3 * ((pp : K⸨X⸩) ^ 3)⁻¹) +
        (ve_a (K := K) 4).trailingCoeff * (μ ^ 4 * ((pp : K⸨X⸩) ^ 6)⁻¹) = μ ^ 3 - μ ^ 4)) :=
  ⟨fun _ hT ↦ lemmaP100_i h2 hT, lemmaP100_ii, lemmaP100_iii, lemmaP100_iv⟩

end MockTheta.V119
