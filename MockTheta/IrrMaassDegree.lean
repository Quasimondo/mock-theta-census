module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v239 Lemma P322 (a): the degree bound for `p_m`, `B_{M,M}` and `A_{M,M}` at `a = −qˢ`

With `Q = q²`, `a = −qˢ = Qb` (`b = −q^{s−2}`), `ê_j = e_j/(a; Q)_{2M−j}` (`eP`):

* **valuation.** `S̃_m(r) = Σ_{j ≤ m} ê_j Q^{C(r+1,2) + r(m−j)} (Q; Q)_{m−j}` is divisible by
  `Q^{C(m+1,2)}` for `m ≤ M`, `r ≤ 2M − m`: at `r = 0` it is the `a = 0` numerator `p_m`
  (expand `ê_j` by Rothe's identity: `p_m = Σ_k [M; k] Q^{k(M+1)} f(M−k, m−k)` with
  `f(n, i) = Σ_l (−1)^l [n; l] Q^{C(l,2)} (Q; Q)_{i−l}` divisible by `Q^{C(i+1,2)}`), and in `r`
  by `S̃_m(r+1) = Q^r S̃_m(r) − S̃_{m+1}(r) + Q^{C(r+1,2)} ê_{m+1}` (with `S̃_{M+1}(r) = 0` for
  `r < M`, homogeneous Rothe). By Rothe's identity on `(aQ^{m−j}; Q)_{2M−m}`,
  `p_m = Σ_r (−1)^r [2M−m; r] b^r S̃_m(r)`, so `q^{m(m+1)} ∣ p_m`;
* **mirror.** Each summand `T_j` of `p_m` satisfies `q^Λ T_j(1/q) = (−1)^m q^{(s−2)m} T_j(q)`,
  `Λ = 4M² + 2(s−1)M`; hence `reflect Λ p_m = (−q^{s−2})^m p_m` and
  `deg p_m ≤ Λ − (s−2)m − m(m+1) = 4M² + 2(s−1)M − m(m+s−1)`;
* the bounds `deg B_{M,M}, deg A_{M,M} ≤ D_s(M)` for `s ∈ {3, 4}`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

section ring

variable {R : Type*} [CommRing R]

/-- `S̃_m(r) = Σ_{j ≤ m} ê_j x^{C(r+1,2) + r(m−j)} (x; x)_{m−j}`. -/
def deg_St (x : R) (M m r : ℕ) : R :=
  ∑ j ∈ range (m + 1), eP x M j * x ^ ((r + 1).choose 2 + r * (m - j)) * qc x (m - j)

lemma deg_qc_zero' (x : R) : qc x 0 = 1 := by simp [qc, poch]

lemma deg_St_succ (x : R) (M m r : ℕ) :
    deg_St x M m (r + 1) = x ^ r * deg_St x M m r - deg_St x M (m + 1) r +
      x ^ ((r + 1).choose 2) * eP x M (m + 1) := by
  have h : ∀ j ∈ range (m + 1), eP x M j * x ^ ((r + 1).choose 2 + r * (m + 1 - j)) *
      qc x (m + 1 - j) = x ^ r * (eP x M j * x ^ ((r + 1).choose 2 + r * (m - j)) *
        qc x (m - j)) - eP x M j * x ^ ((r + 1 + 1).choose 2 + (r + 1) * (m - j)) *
        qc x (m - j) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show m + 1 - j = (m - j) + 1 by omega, qc_succ, choose_two_succ (r + 1)]
    ring
  have hS : deg_St x M (m + 1) r = x ^ r * deg_St x M m r - deg_St x M m (r + 1) +
      x ^ ((r + 1).choose 2) * eP x M (m + 1) := by
    unfold deg_St
    rw [sum_range_succ _ (m + 1), sum_congr rfl h, sum_sub_distrib, ← mul_sum, Nat.sub_self,
      deg_qc_zero']
    simp
    ring
  rw [hS]; ring

/-- Homogeneous Rothe identity. -/
theorem deg_hrothe (x w : R) : ∀ (n : ℕ) (y : R), ∏ i ∈ range n, (w - x ^ i * y) =
    ∑ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qbin x n k * y ^ k * w ^ (n - k)
  | 0, y => by simp
  | n + 1, y => by
    rw [prod_range_succ', pow_zero, one_mul]
    have h : ∀ i, w - x ^ (i + 1) * y = w - x ^ i * (x * y) := fun i ↦ by ring
    simp_rw [h]; rw [deg_hrothe x w n (x * y)]
    set u : ℕ → R := fun k ↦ (-1) ^ k * x ^ ((k + 1).choose 2) * qbin x n k * y ^ k *
      w ^ (n + 1 - k) with hu
    set v : ℕ → R := fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qbin x n k *
      y ^ (k + 1) * w ^ (n - k) with hv
    have hL : ∀ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qbin x n k * (x * y) ^ k *
        w ^ (n - k) * (w - y) = u k + v k := by
      intro k hk
      have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [u, v]
      rw [choose_two_succ, show n + 1 - k = (n - k) + 1 by omega, pow_add, mul_pow]; ring
    have hR : ∀ k, (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qbin x (n + 1) (k + 1) *
        y ^ (k + 1) * w ^ (n + 1 - (k + 1)) = v k + u (k + 1) := by
      intro k; simp only [u, v]
      rw [qbin_succ_succ, choose_two_succ (k + 1), pow_add x _ (k + 1),
        show n + 1 - (k + 1) = n - k by omega]
      ring
    rw [sum_mul, sum_congr rfl hL]
    rw [sum_range_succ' _ (n + 1)]; simp_rw [hR]
    rw [sum_add_distrib, sum_add_distrib, sum_range_succ' u, sum_range_succ (fun k ↦ u (k + 1)) n]
    have hu0 : u (n + 1) = 0 := by
      simp only [u]; rw [qbin_eq_zero_of_lt x (by omega : n < n + 1)]; ring
    rw [hu0]; simp [u]; ring

/-- `S̃_{M+1}(r) = 0` for `r < M`. -/
lemma deg_St_top (x : R) {M r : ℕ} (hr : r < M) : deg_St x M (M + 1) r = 0 := by
  unfold deg_St
  have h0 : eP x M (M + 1) = 0 := by
    simp [eP, qbin_eq_zero_of_lt x (by omega : M < M + 1)]
  rw [sum_range_succ, h0, zero_mul, zero_mul, add_zero]
  have h : ∀ j ∈ range (M + 1), eP x M j * x ^ ((r + 1).choose 2 + r * (M + 1 - j)) *
      qc x (M + 1 - j) = qc x (M + 1) * x ^ ((r + 1).choose 2 + r) *
        ((-1) ^ j * x ^ (j.choose 2) * qbin x M j * 1 ^ j * (x ^ r) ^ (M - j)) := by
    intro j hj
    have hj' : j ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have e := eP_mul_qc x hj' 0
    rw [add_zero] at e
    rw [show r * (M + 1 - j) = r + r * (M - j) by
      rw [show M + 1 - j = (M - j) + 1 by omega]; ring]
    calc _ = (eP x M j * qc x (M + 1 - j)) * x ^ ((r + 1).choose 2 + r + r * (M - j)) := by
          ring
      _ = _ := by rw [e]; simp [poch]; ring
  rw [sum_congr rfl h, ← mul_sum, ← deg_hrothe x (x ^ r) M 1]
  rw [prod_eq_zero (mem_range.2 hr) (by ring), mul_zero]

/-! ### The base case `r = 0`: `Q^{C(m+1,2)} ∣ p_m` at `a = 0` -/

lemma deg_qc_X_ne_zero (n : ℕ) : qc (X : ℤ[X]) n ≠ 0 := by
  unfold qc poch
  refine prod_ne_zero_iff.2 fun i _ h ↦ ?_
  have := congrArg (eval 2) h
  simp only [eval_sub, eval_one, eval_pow, eval_X, eval_zero] at this
  have h2 : (2 : ℤ) ≤ 2 ^ (1 + i) := le_self_pow₀ (by norm_num) (by omega)
  omega

/-- `[M; k] [M−k; j−k] = [M; j] [j; k]`. -/
lemma deg_qbin_mul_qbin (x : R) {M k j : ℕ} (hk : k ≤ j) (hj : j ≤ M) :
    qbin x M k * qbin x (M - k) (j - k) = qbin x M j * qbin x j k := by
  have hZ : qbin (X : ℤ[X]) M k * qbin X (M - k) (j - k) = qbin X M j * qbin X j k := by
    have hne : qc (X : ℤ[X]) k * qc X (j - k) * qc X (M - j) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (deg_qc_X_ne_zero _) (deg_qc_X_ne_zero _)) (deg_qc_X_ne_zero _)
    refine mul_right_cancel₀ hne ?_
    have h1 := qbin_mul_qc (X : ℤ[X]) (M - k) (j - k) (by omega)
    have h2 := qbin_mul_qc (X : ℤ[X]) M k (by omega)
    have h3 := qbin_mul_qc (X : ℤ[X]) j k hk
    have h4 := qbin_mul_qc (X : ℤ[X]) M j hj
    rw [show M - k - (j - k) = M - j by omega] at h1
    calc qbin (X : ℤ[X]) M k * qbin X (M - k) (j - k) * (qc X k * qc X (j - k) * qc X (M - j))
        = qbin X M k * qc X k * (qbin X (M - k) (j - k) * qc X (j - k) * qc X (M - j)) := by
          ring
      _ = qc X M := by rw [h1, h2]
      _ = qbin X M j * (qbin X j k * qc X k * qc X (j - k)) * qc X (M - j) := by rw [h3, h4]
      _ = _ := by ring
  have := congrArg (eval₂RingHom (Int.castRingHom R) x) hZ
  simp only [map_mul, map_qbin, coe_eval₂RingHom, eval₂_X] at this
  exact this

/-- Rothe for `ê_j`: `ê_j = [M; j] Σ_{k ≤ j} (−1)^{j−k} [j; k] x^{k(M+1) + C(j−k,2)}`. -/
lemma deg_eP_expand (x : R) {M j : ℕ} (hj : j ≤ M) :
    eP x M j = qbin x M j * ∑ k ∈ range (j + 1),
      (-1) ^ (j - k) * qbin x j k * x ^ (k * (M + 1) + (j - k).choose 2) := by
  have hp : poch x (M + 2 - j) j = ∏ i ∈ range j, (1 - x ^ i * x ^ (M + 2 - j)) := by
    simp only [poch, pow_add, mul_comm]
  rw [eP, hp, rothe, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨t, rfl⟩ : ∃ t, j = k + t := ⟨j - k, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, M = k + t + u := ⟨M - (k + t), by omega⟩
  rw [show k + t - k = t by omega, show k + t + u + 2 - (k + t) = u + 2 by omega]
  have he : (k + t).choose 2 + k.choose 2 + (u + 2) * k =
      k * (k + t + u + 1) + t.choose 2 := by
    have := choose_two_add k t; have := choose_two_mul_two k; nlinarith
  have hs : ((-1 : R) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [← he]
  linear_combination (qbin x (k + t + u) (k + t) * qbin x (k + t) k * (-1) ^ t *
    x ^ ((k + t).choose 2 + k.choose 2 + (u + 2) * k)) * hs

/-- `f(n, i) = Σ_{l ≤ i} (−1)^l [n; l] x^{C(l,2)} (x; x)_{i−l}`. -/
def deg_fP (x : R) (n i : ℕ) : R :=
  ∑ l ∈ range (i + 1), (-1) ^ l * qbin x n l * x ^ (l.choose 2) * qc x (i - l)

lemma deg_fP_rec (x : R) (n i : ℕ) :
    deg_fP x (n + 1) (i + 1) + x ^ (i + 1) * deg_fP x n i =
      (-1) ^ (i + 1) * x ^ ((i + 2).choose 2) * qbin x n (i + 1) := by
  set g : ℕ → R := fun l ↦ (-1) ^ l * qbin x n l * x ^ ((l + 1).choose 2) * qc x (i + 1 - l)
  have hA : deg_fP x (n + 1) (i + 1) = g 0 + ∑ l ∈ range (i + 1), ((-1) ^ (l + 1) * qbin x n l *
      x ^ ((l + 1).choose 2) * qc x (i - l) + g (l + 1)) := by
    unfold deg_fP
    rw [sum_range_succ']
    simp only [g]
    rw [add_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun l hl ↦ ?_
      have hl' := Nat.lt_succ_iff.1 (mem_range.1 hl)
      rw [qbin_succ_succ, show i + 1 - (l + 1) = i - l by omega, choose_two_succ (l + 1)]
      ring
  have hB : x ^ (i + 1) * deg_fP x n i = ∑ l ∈ range (i + 1), ((-1) ^ l * qbin x n l *
      x ^ ((l + 1).choose 2) * qc x (i - l) - g l) := by
    unfold deg_fP
    rw [mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hl' := Nat.lt_succ_iff.1 (mem_range.1 hl)
    simp only [g]
    rw [show i + 1 - l = (i - l) + 1 by omega, qc_succ, choose_two_succ l]
    rw [show x ^ (i + 1) = x ^ l * x ^ (i - l + 1) by rw [← pow_add]; congr 1; omega]
    ring
  rw [hA, hB, add_assoc, ← sum_add_distrib]
  have : ∀ l ∈ range (i + 1), (-1) ^ (l + 1) * qbin x n l * x ^ ((l + 1).choose 2) *
      qc x (i - l) + g (l + 1) + ((-1) ^ l * qbin x n l * x ^ ((l + 1).choose 2) *
      qc x (i - l) - g l) = g (l + 1) - g l := fun l _ ↦ by ring
  rw [sum_congr rfl this, sum_range_sub g]
  simp only [g]
  rw [Nat.sub_self, deg_qc_zero']
  ring

lemma deg_fP_dvd (x : R) : ∀ i n, i ≤ n → x ^ ((i + 1).choose 2) ∣ deg_fP x n i
  | 0, n, _ => by simp
  | i + 1, n + 1, h => by
    have ih := deg_fP_dvd x i n (by omega)
    have e : deg_fP x (n + 1) (i + 1) = (-1) ^ (i + 1) * x ^ ((i + 2).choose 2) * qbin x n (i + 1) -
        x ^ (i + 1) * deg_fP x n i := by rw [← deg_fP_rec]; ring
    rw [e]
    refine dvd_sub ((dvd_mul_left _ _).mul_right _) ?_
    rw [show (i + 1 + 1).choose 2 = (i + 1) + (i + 1).choose 2 by rw [choose_two_succ]; ring,
      pow_add]
    exact mul_dvd_mul_left _ ih
  | i + 1, 0, h => by omega

/-- `p_m = Σ_{k ≤ m} [M; k] x^{k(M+1)} f(M−k, m−k)` at `a = 0`. -/
lemma deg_pP_eq (x : R) {M m : ℕ} (hm : m ≤ M) :
    pP x M m = ∑ k ∈ range (m + 1), qbin x M k * x ^ (k * (M + 1)) * deg_fP x (M - k) (m - k) := by
  unfold pP
  rw [sum_congr rfl fun j hj ↦ by
    rw [deg_eP_expand x (show j ≤ M by have := mem_range.1 hj; omega), mul_assoc, sum_mul,
      mul_sum]]
  rw [sum_comm' (t' := range (m + 1)) (s' := fun k ↦ Ico k (m + 1)) (fun j k ↦ by
    simp only [mem_range, mem_Ico]; omega)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [sum_Ico_eq_sum_range, deg_fP, mul_sum, show m + 1 - k = m - k + 1 by omega]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' := Nat.lt_succ_iff.1 (mem_range.1 hl)
  have e := deg_qbin_mul_qbin x (show k ≤ k + l by omega) (show k + l ≤ M by omega)
  rw [show k + l - k = l by omega] at e ⊢
  rw [show m - (k + l) = m - k - l by omega, pow_add]
  calc qbin x M (k + l) * ((-1) ^ l * qbin x (k + l) k * (x ^ (k * (M + 1)) * x ^ l.choose 2) *
        qc x (m - k - l))
      = (qbin x M (k + l) * qbin x (k + l) k) * (-1) ^ l * x ^ (k * (M + 1)) *
          x ^ l.choose 2 * qc x (m - k - l) := by ring
    _ = _ := by rw [← e]; ring

/-- `x^{C(m+1,2)} ∣ p_m` at `a = 0`, `m ≤ M`. -/
lemma deg_pP_dvd (x : R) {M m : ℕ} (hm : m ≤ M) : x ^ ((m + 1).choose 2) ∣ pP x M m := by
  rw [deg_pP_eq x hm]
  refine dvd_sum fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hf := deg_fP_dvd x (m - k) (M - k) (by omega)
  have h1 : x ^ ((m + 1).choose 2) ∣ x ^ (k * (M + 1)) * x ^ ((m - k + 1).choose 2) := by
    rw [← pow_add]
    refine pow_dvd_pow x ?_
    obtain ⟨t, rfl⟩ : ∃ t, m = k + t := ⟨m - k, by omega⟩
    rw [show k + t - k = t by omega, show k + t + 1 = k + (t + 1) by omega, choose_two_add]
    nlinarith [choose_two_mul_two k, Nat.mul_le_mul_left k hm]
  refine (h1.trans (mul_dvd_mul_left _ hf)).trans ?_
  rw [mul_assoc]; exact dvd_mul_left _ _

/-- `S̃_m(r)` is divisible by `x^{C(m+1,2)}` for `m ≤ M`, `r ≤ 2M − m`. -/
theorem deg_St_dvd (x : R) (M : ℕ) : ∀ r m, m ≤ M → r ≤ 2 * M - m →
    x ^ ((m + 1).choose 2) ∣ deg_St x M m r
  | 0, m, hm, _ => by
    have : deg_St x M m 0 = pP x M m := by simp [deg_St, pP]
    rw [this]; exact deg_pP_dvd x hm
  | r + 1, m, hm, hr => by
    rw [deg_St_succ]
    refine dvd_add (dvd_sub (dvd_mul_of_dvd_right (deg_St_dvd x M r m hm (by omega)) _) ?_) ?_
    · rcases Nat.lt_or_ge m M with h | h
      · exact (pow_dvd_pow x (Nat.choose_le_choose 2 (by omega))).trans
          (deg_St_dvd x M r (m + 1) (by omega) (by omega))
      · rw [show m = M by omega, deg_St_top x (by omega)]; exact dvd_zero _
    · refine dvd_mul_of_dvd_right ⟨(-1) ^ (m + 1) * qbin x M (m + 1) *
        poch x (M + 2 - (m + 1)) (m + 1), ?_⟩ _
      unfold eP; ring

/-- `p_m = Σ_{r ≤ 2M−m} (−1)^r [2M−m; r] b^r S̃_m(r)` at `a = xb` (Rothe on `(aQ^{m−j}; Q)`). -/
lemma deg_pA_eq (x b : R) (M m : ℕ) : pA x (x * b) M m =
    ∑ r ∈ range (2 * M - m + 1), (-1) ^ r * qbin x (2 * M - m) r * b ^ r * deg_St x M m r := by
  unfold pA deg_St
  have ha : ∀ j, apoch (x * b) x (m - j) (2 * M - m) =
      ∏ i ∈ range (2 * M - m), (1 - x ^ i * (b * x ^ (m - j + 1))) := fun j ↦ by
    unfold apoch
    refine prod_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [ha, rothe, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  refine sum_congr rfl fun j _ ↦ ?_
  rw [choose_two_succ r, mul_pow, ← pow_mul]
  ring

lemma deg_two_mul_choose (m : ℕ) : 2 * (m + 1).choose 2 = m * (m + 1) := by
  have := choose_two_mul_two (m + 1); nlinarith

/-- **Valuation**: `q^{m(m+1)} ∣ p_m` at `Q = q²`, `a = −qˢ` (`s ≥ 2`, `m ≤ M`). -/
theorem deg_pA_dvd {s M m : ℕ} (hs : 2 ≤ s) (hm : m ≤ M) :
    (X : ℤ[X]) ^ (m * (m + 1)) ∣ pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  rw [show -((X : ℤ[X]) ^ (s' + 2)) = X ^ 2 * (-(X ^ s')) by ring, deg_pA_eq ((X : ℤ[X]) ^ 2)]
  refine dvd_sum fun r hr ↦ dvd_mul_of_dvd_right ?_ _
  rw [← deg_two_mul_choose m, pow_mul]
  exact deg_St_dvd _ M r m hm (by have := mem_range.1 hr; omega)

end ring

/-! ### The mirror symmetry -/

section field

variable {F : Type*} [Field F]

lemma deg_poch_inv (y : F) (hy : y ≠ 0) (s : ℕ) : ∀ n,
    poch y⁻¹ s n = (-1) ^ n * y⁻¹ ^ (s * n + n.choose 2) * poch y s n
  | 0 => by simp [poch]
  | n + 1 => by
    have hk : y⁻¹ ^ (s + n) * y ^ (s + n) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hy)]
    have e : ∀ z : F, poch z s (n + 1) = poch z s n * (1 - z ^ (s + n)) := fun z ↦ by
      simp [poch, prod_range_succ]
    rw [e, e, deg_poch_inv y hy s n, choose_two_succ]
    linear_combination (-(-1) ^ n * y⁻¹ ^ (s * n + n.choose 2) * poch y s n) * hk

lemma deg_qbin_inv (y : F) (hy : y ≠ 0) (hq : ∀ i, qc y i ≠ 0) (n k : ℕ) :
    qbin y⁻¹ n k = y⁻¹ ^ (k * (n - k)) * qbin y n k := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [qbin_eq_zero_of_lt _ h, qbin_eq_zero_of_lt _ h, mul_zero]
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  have h1 := qbin_mul_qc y⁻¹ (k + t) k h
  have h2 := qbin_mul_qc y (k + t) k h
  rw [show k + t - k = t by omega] at h1 h2 ⊢
  simp only [qc] at h1 h2 hq
  rw [deg_poch_inv y hy, deg_poch_inv y hy, deg_poch_inv y hy, choose_two_add] at h1
  have hne : (-1) ^ (k + t) * y⁻¹ ^ (1 * k + k.choose 2 + (1 * t + t.choose 2)) *
      poch y 1 k * poch y 1 t ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (hq k)) (hq t)
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (inv_ne_zero hy)
  have key : (qbin y⁻¹ (k + t) k - y⁻¹ ^ (k * t) * qbin y (k + t) k) * ((-1) ^ (k + t) *
      y⁻¹ ^ (1 * k + k.choose 2 + (1 * t + t.choose 2)) * poch y 1 k * poch y 1 t) = 0 := by
    linear_combination h1 - (-1) ^ (k + t) *
      y⁻¹ ^ (1 * (k + t) + (k.choose 2 + k * t + t.choose 2)) * h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hne)

lemma deg_apoch_inv (a Q : F) (ha : a ≠ 0) (hQ : Q ≠ 0) (k : ℕ) : ∀ n,
    apoch a⁻¹ Q⁻¹ k n = (-a⁻¹) ^ n * Q⁻¹ ^ (k * n + n.choose 2) * apoch a Q k n
  | 0 => by simp [apoch]
  | n + 1 => by
    have hk : (a⁻¹ * Q⁻¹ ^ (k + n)) * (a * Q ^ (k + n)) = 1 := by
      rw [inv_pow, mul_mul_mul_comm, inv_mul_cancel₀ ha, inv_mul_cancel₀ (pow_ne_zero _ hQ),
        one_mul]
    have e : ∀ b z : F, apoch b z k (n + 1) = apoch b z k n * (1 - b * z ^ (k + n)) :=
      fun b z ↦ by simp [apoch, prod_range_succ]
    rw [e, e, deg_apoch_inv a Q ha hQ k n, choose_two_succ]
    linear_combination (-(-a⁻¹) ^ n * Q⁻¹ ^ (k * n + n.choose 2) * apoch a Q k n) * hk

/-- The termwise mirror: `x^Λ T_j(1/x) = (−1)^m x^{(s−2)m} T_j(x)`, `Λ = 4M² + 2(s−1)M`. -/
lemma deg_term_mirror (x : F) (hx : x ≠ 0) (hq : ∀ i, qc (x ^ 2) i ≠ 0) {s M m j : ℕ}
    (hs : 2 ≤ s) (hj : j ≤ m) (hm : m ≤ M) :
    eP (x⁻¹ ^ 2) M j * qc (x⁻¹ ^ 2) (m - j) * apoch (-(x⁻¹ ^ s)) (x⁻¹ ^ 2) (m - j) (2 * M - m) *
      x ^ (4 * M ^ 2 + 2 * (s - 1) * M) = (-1) ^ m * x ^ ((s - 2) * m) *
      (eP (x ^ 2) M j * qc (x ^ 2) (m - j) * apoch (-(x ^ s)) (x ^ 2) (m - j) (2 * M - m)) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, M = j + t + u := ⟨M - (j + t), by omega⟩
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero _ hx
  have hxs : -(x ^ (s' + 2)) ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ hx)
  rw [show j + t - j = t by omega, show 2 * (j + t + u) - (j + t) = j + t + 2 * u by omega,
    show s' + 2 - 2 = s' by omega, show s' + 2 - 1 = s' + 1 by omega]
  rw [show x⁻¹ ^ 2 = (x ^ 2)⁻¹ by rw [inv_pow],
    show -(x⁻¹ ^ (s' + 2)) = (-(x ^ (s' + 2)))⁻¹ by rw [inv_pow, neg_inv]]
  unfold eP qc
  rw [deg_qbin_inv _ hx2 hq, deg_poch_inv _ hx2, deg_poch_inv _ hx2,
    deg_apoch_inv _ _ hxs hx2, neg_inv, neg_neg, ← inv_pow, ← inv_pow,
    show j + t + u + 2 - j = t + u + 2 by omega, show j + t + u - j = t + u by omega]
  set P1 := 2 * j.choose 2 + 2 * (j * (t + u)) + 2 * ((t + u + 2) * j + j.choose 2) +
    2 * (1 * t + t.choose 2) + (s' + 2) * (j + t + 2 * u) +
    2 * (t * (j + t + 2 * u) + (j + t + 2 * u).choose 2) with hP1
  have hΛ : 4 * (j + t + u) ^ 2 + 2 * (s' + 1) * (j + t + u) =
      P1 + (s' * (j + t) + 2 * j.choose 2) := by
    have := choose_two_mul_two j; have := choose_two_mul_two t
    have := choose_two_mul_two (j + t + 2 * u)
    rw [hP1]; nlinarith
  have hP : (x⁻¹ * x) ^ P1 = 1 := by rw [inv_mul_cancel₀ hx, one_pow]
  rw [hΛ]
  linear_combination ((-1) ^ (j + t) * x ^ (s' * (j + t)) * ((-1) ^ j * (x ^ 2) ^ j.choose 2 *
    qbin (x ^ 2) (j + t + u) j * poch (x ^ 2) (t + u + 2) j * poch (x ^ 2) 1 t *
    apoch (-x ^ (s' + 2)) (x ^ 2) t (j + t + 2 * u))) * hP

end field

/-! ### The degree of `p_m` -/

lemma deg_sum_lin (s k : ℕ) : ∀ n, ∑ i ∈ range n, (s + 2 * (k + i)) =
    n * (s + 2 * k) + 2 * n.choose 2
  | 0 => by simp
  | n + 1 => by rw [sum_range_succ, deg_sum_lin s k n, choose_two_succ]; ring

lemma deg_natDegree_apochX (s k n : ℕ) :
    (apoch (-((X : ℤ[X]) ^ s)) (X ^ 2) k n).natDegree ≤ n * (s + 2 * k) + 2 * n.choose 2 := by
  unfold apoch
  refine (natDegree_prod_le _ _).trans ?_
  rw [← deg_sum_lin]
  refine sum_le_sum fun i _ ↦ ?_
  rw [show (1 : ℤ[X]) - -X ^ s * (X ^ 2) ^ (k + i) = 1 + X ^ (s + 2 * (k + i)) by ring]
  exact (natDegree_add_le _ _).trans (by simp)

lemma deg_natDegree_qc2 (n : ℕ) : (qc ((X : ℤ[X]) ^ 2) n).natDegree ≤ 2 * (n + 1).choose 2 := by
  rw [← ex2_X, ← map_qc, natDegree_ex2]
  have := natDegree_qc_le n
  omega

lemma deg_natDegree_pA_le_Λ {s M m : ℕ} (hs : 2 ≤ s) (hm : m ≤ M) :
    (pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m).natDegree ≤ 4 * M ^ 2 + 2 * (s - 1) * M := by
  unfold pA
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ((add_le_add natDegree_mul_le le_rfl).trans ?_)
  have h1 := natDegree_eP2_le (show j ≤ M by omega)
  have h2 := deg_natDegree_qc2 (m - j)
  have h3 := deg_natDegree_apochX s (m - j) (2 * M - m)
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, M = j + t + u := ⟨M - (j + t), by omega⟩
  rw [show j + t - j = t by omega, show 2 * (j + t + u) - (j + t) = j + t + 2 * u by omega] at *
  rw [show 2 * (j + t + u) + 1 - j = j + 2 * t + 2 * u + 1 by omega] at h1
  rw [show s' + 2 - 1 = s' + 1 by omega]
  have := choose_two_mul_two (t + 1); have := choose_two_mul_two (j + t + 2 * u)
  have := Nat.le_mul_self j
  nlinarith

lemma deg_reflect_pA {s M m : ℕ} (hs : 2 ≤ s) (hm : m ≤ M) :
    reflect (4 * M ^ 2 + 2 * (s - 1) * M) (pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m) =
      C ((-1) ^ m) * X ^ ((s - 2) * m) * pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m := by
  set P := pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m
  set Λ := 4 * M ^ 2 + 2 * (s - 1) * M
  have hP : P.natDegree ≤ Λ := deg_natDegree_pA_le_Λ hs hm
  have hev : ∀ y : ℝ, eval₂ (Int.castRingHom ℝ) y P = pA (y ^ 2) (-(y ^ s)) M m := by
    intro y
    have := map_pA (eval₂RingHom (Int.castRingHom ℝ) y) (X ^ 2) (-(X ^ s)) M m
    simpa using this
  rw [← sub_eq_zero]
  refine Polynomial.map_injective (Int.castRingHom ℝ) (RingHom.injective_int _) ?_
  rw [Polynomial.map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (fun t ht ↦ ?_) (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num))
  have ht0 : t ≠ 0 := ht.1.ne'
  have hq : ∀ i, qc (t ^ 2) i ≠ 0 := fun i ↦
    (qc_pos (sq_nonneg t) (by nlinarith [ht.1, ht.2]) i).ne'
  have : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht0)
  have hr := eval₂_reflect_mul_pow (Int.castRingHom ℝ) t⁻¹ Λ P hP
  rw [invOf_eq_inv, inv_inv, hev] at hr
  have hr' : eval₂ (Int.castRingHom ℝ) t (reflect Λ P) =
      pA (t⁻¹ ^ 2) (-(t⁻¹ ^ s)) M m * t ^ Λ := by
    rw [← hr, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
  have hmir : pA (t⁻¹ ^ 2) (-(t⁻¹ ^ s)) M m * t ^ Λ =
      (-1) ^ m * t ^ ((s - 2) * m) * pA (t ^ 2) (-(t ^ s)) M m := by
    unfold pA
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    exact deg_term_mirror t ht0 hq hs (Nat.lt_succ_iff.1 (mem_range.1 hj)) hm
  simp only [Set.mem_ofPred_eq, IsRoot, eval_map]
  rw [← coe_eval₂RingHom, map_sub, map_mul, map_mul]
  simp only [coe_eval₂RingHom]
  rw [hr', hev, hmir, eval₂_C]
  simp

/-- **Lemma P322 (a)** of v239: at `Q = q²`, `a = −qˢ`, `deg p_m ≤ 4M² + 2(s−1)M − m(m+s−1)`.

[formalises: v239 Lemma P322 (a)]

Scope: the proof differs from v239's (palindromic `S_{M,m}(r)` and a downward induction): it
combines the `q`-adic bound `q^{m(m+1)} ∣ p_m` (`deg_pA_dvd`) with the mirror symmetry
`q^Λ p_m(1/q) = (−q^{s−2})^m p_m(q)`, `Λ = 4M² + 2(s−1)M`. -/
theorem natDegree_pA_le {s M m : ℕ} (hs : 3 ≤ s) (hm : m ≤ M) :
    (pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m).natDegree ≤
      4 * M ^ 2 + 2 * (s - 1) * M - m * (m + s - 1) := by
  set P := pA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M m
  set Λ := 4 * M ^ 2 + 2 * (s - 1) * M
  have hP : P.natDegree ≤ Λ := deg_natDegree_pA_le_Λ (by omega) hm
  have hR := deg_reflect_pA (s := s) (by omega) hm
  have hdvd : X ^ ((s - 2) * m + m * (m + 1)) ∣ reflect Λ P := by
    rw [hR, pow_add, mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (deg_pA_dvd (by omega) hm)) _
  have hsum : m * (m + s - 1) = (s - 2) * m + m * (m + 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
    rw [show s' + 2 - 2 = s' by omega, show m + (s' + 2) - 1 = m + 1 + s' by omega]; ring
  have hle : (s - 2) * m + m * (m + 1) ≤ Λ := by
    have h1 : m * (m + 1) ≤ M * (M + 1) := Nat.mul_le_mul hm (by omega)
    have h2 : (s - 2) * m ≤ (s - 2) * M := Nat.mul_le_mul_left _ hm
    have h3 : (s - 2) * M ≤ 2 * (s - 1) * M := Nat.mul_le_mul_right _ (by omega)
    simp only [Λ]; nlinarith
  rw [hsum, natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rcases Nat.lt_or_ge Λ N with h | h
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h)
  · have := X_pow_dvd_iff.1 hdvd (Λ - N) (by omega)
    rwa [coeff_reflect, revAt_le (by omega), show Λ - (Λ - N) = N by omega] at this

/-! ### `B_{M,M}` and `A_{M,M}` -/

lemma deg_z (M : ℕ) : (X : ℤ[X]) * (X ^ 2) ^ M = X ^ (2 * M + 1) := by ring

lemma deg_natDegree_QA {s M : ℕ} (h3 : 3 ≤ s) (h4 : s ≤ 4) :
    (QA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M (X * (X ^ 2) ^ M)).natDegree ≤
      5 * M ^ 2 + (s + 2) * M := by
  rw [deg_z]
  unfold QA eA
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  refine (add_le_add natDegree_mul_le le_rfl).trans ?_
  have h1 := natDegree_eP2_le hj'
  have h2 := deg_natDegree_apochX s 0 (2 * M - j)
  obtain ⟨u, rfl⟩ : ∃ u, M = j + u := ⟨M - j, by omega⟩
  rw [show 2 * (j + u) + 1 - j = j + 2 * u + 1 by omega] at h1
  rw [show 2 * (j + u) - j = j + 2 * u by omega] at h2 ⊢
  have := choose_two_mul_two (j + 2 * u)
  interval_cases s <;> nlinarith

lemma deg_natDegree_PA {s M : ℕ} (h3 : 3 ≤ s) (h4 : s ≤ 4) :
    (PA ((X : ℤ[X]) ^ 2) (-(X ^ s)) M (X * (X ^ 2) ^ M)).natDegree ≤
      5 * M ^ 2 + s * M + (s - 3) := by
  rw [deg_z]
  unfold PA
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have h1 := natDegree_pA_le h3 hm'
  obtain ⟨u, rfl⟩ : ∃ u, M = m + u := ⟨M - m, by omega⟩
  interval_cases s
  · norm_num at h1 ⊢
    have e : m * (m + 2) ≤ 4 * (m + u) ^ 2 + 4 * (m + u) := by nlinarith
    have := (Nat.le_sub_iff_add_le e).1 h1
    have := Nat.le_mul_self u
    nlinarith
  · norm_num at h1 ⊢
    have e : m * (m + 3) ≤ 4 * (m + u) ^ 2 + 6 * (m + u) := by nlinarith
    have := (Nat.le_sub_iff_add_le e).1 h1
    rcases u with _ | u
    · nlinarith
    · nlinarith

lemma deg_natDegree_WA {s : ℕ} (h4 : s ≤ 4) : ∀ k,
    (WA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) k).natDegree ≤ k ^ 2 + 2 * k
  | 0 => by simp [WA]
  | k + 1 => by
    rw [WA]
    refine natDegree_mul_le.trans ?_
    have h1 : (-((X : ℤ[X]) ^ (s - 2)) - X * (X ^ 2) ^ (k + 1)).natDegree ≤ 2 * k + 3 := by
      rw [deg_z]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_neg, natDegree_X_pow]; omega
      · rw [natDegree_X_pow]; omega
    have := deg_natDegree_WA h4 k
    nlinarith

lemma deg_natDegree_VA {s : ℕ} : ∀ k,
    (VA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) k).natDegree ≤ k ^ 2
  | 0 => by simp [VA]
  | k + 1 => by
    rw [VA]
    refine natDegree_mul_le.trans ?_
    have h1 : (1 - (X : ℤ[X]) * (X ^ 2) ^ k).natDegree ≤ 2 * k + 1 := by
      rw [deg_z]; exact (natDegree_sub_le _ _).trans (by simp)
    have := deg_natDegree_VA (s := s) k
    nlinarith

lemma deg_natDegree_UA {s : ℕ} (h3 : 3 ≤ s) (h4 : s ≤ 4) : ∀ k,
    (UA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) k).natDegree ≤ k ^ 2 + (s - 3)
  | 0 => by simp [UA]
  | k + 1 => by
    rw [UA]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (-(1 - -(X : ℤ[X]) ^ (s - 2))).natDegree ≤ s - 2 := by
        rw [natDegree_neg, show (1 : ℤ[X]) - -X ^ (s - 2) = 1 + X ^ (s - 2) by ring]
        exact (natDegree_add_le _ _).trans (by simp)
      have := deg_natDegree_WA h4 k
      have : s - 2 = (s - 3) + 1 := by omega
      nlinarith
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 - (X : ℤ[X]) * (X ^ 2) ^ k).natDegree ≤ 2 * k + 1 := by
        rw [deg_z]; exact (natDegree_sub_le _ _).trans (by simp)
      have := deg_natDegree_UA h3 h4 k
      nlinarith

lemma deg_ab {s : ℕ} (hs : 2 ≤ s) : (X : ℤ[X]) ^ 2 * -(X ^ (s - 2)) = -(X ^ s) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  rw [show s' + 2 - 2 = s' by omega]; ring

/-- `deg B_{M,M} ≤ D_s(M)` (v239 Lemma P322 (a)). -/
theorem natDegree_BA_le {s M : ℕ} (hs : s = 3 ∨ s = 4) :
    (BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M).natDegree ≤ Ds s M := by
  have h3 : 3 ≤ s := by omega
  have h4 : s ≤ 4 := by omega
  unfold BA
  rw [deg_ab (by omega)]
  refine natDegree_mul_le.trans ?_
  have := deg_natDegree_QA (M := M) h3 h4
  have := deg_natDegree_VA (s := s) M
  have : (s + 2) * M = s * M + 2 * M := by ring
  unfold Ds; omega

/-- `deg A_{M,M} ≤ D_s(M)` (v239 Lemma P322 (a)). -/
theorem natDegree_AA_le {s M : ℕ} (hs : s = 3 ∨ s = 4) :
    (AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M).natDegree ≤ Ds s M := by
  have h3 : 3 ≤ s := by omega
  have h4 : s ≤ 4 := by omega
  unfold AA
  rw [deg_ab (by omega)]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := deg_natDegree_WA h4 M
    have := deg_natDegree_PA (M := M) h3 h4
    have : (s + 2) * M = s * M + 2 * M := by ring
    unfold Ds; omega
  · refine natDegree_mul_le.trans ?_
    have := deg_natDegree_QA (M := M) h3 h4
    have := deg_natDegree_UA h3 h4 M
    have : (s + 2) * M = s * M + 2 * M := by ring
    unfold Ds; omega

end MockTheta.V239
