module

public import MockTheta.Theorem218
public import MockTheta.N19Hecke
public import MockTheta.N77AC2T334
public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# Hecke-type double sums for Ramanujan's seventh-order `𝓕₀`, `𝓕₁`, `𝓕₂`

G. E. Andrews, *The fifth and seventh order mock theta functions*, Trans. AMS 293 (1986);
D. Hickerson, *On the seventh order mock theta functions*, Invent. Math. 94 (1988). With
`sg(r, s) = 1` for `r, s ≥ 0`, `−1` for `r, s < 0` and `0` otherwise, for `q ∈ ℂ`, `0 < |q| < 1`
(`n77_ai3_hk`):

* `n77_ai3_hecke_F0`: `(q; q)_∞ 𝓕₀(q) = Σ_{(r,s)∈ℤ²} sg(r,s)(−1)^{r+s}q^{(3r²+8rs+3s²+r+s)/2}`;
* `n77_ai3_hecke_F1`:
  `(q; q)_∞ 𝓕₁(q) = Σ_{(r,s)∈ℤ²} sg(r,s)(−1)^{r+s}q^{(3r²+8rs+3s²+5r+5s)/2 + 1}`;
* `n77_ai3_hecke_F2`: `(q; q)_∞ 𝓕₂(q) = Σ_{(r,s)∈ℤ²} sg(r,s)(−1)^{r+s}q^{(3r²+8rs+3s²+3r+3s)/2}`;

all three double series absolutely convergent (`n77_ai3_summable_hk`).

Proof: the Bailey pairs of v207 Lemma P232 and v208 Lemma P234 (`V207.lemmaP232`,
`V208.lemmaP234`) with `α` in terms of the polynomials `U_n`; `U_{k+1} = (−1)^k x^{k(k+1)/2}T_k`
with `T_k = Σ_{r≤k} x^{r(k−r)}` (`n77_ai3_U`, from v207 Lemma P231 (C)); the weak Bailey lemma
(`N19.n19_hk_weak_bailey`); and the double sum summed along the antidiagonals `r + s = N`, whose
row sums are `(−1)^N q^{…}T_N` (`N ≥ 0`) and `−(−1)^N q^{…}q^{|N|−1}T_{|N|−2}` (`N < 0`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.V207 MockTheta.V208 MockTheta.N19 QSeries.Analytic

/-! ### The polynomials `T_k` and `U_k` -/

section Ring

variable {R : Type*} [CommRing R] (x : R)

/-- `T_n = Σ_{r≤n} x^{r(n−r)}`. -/
def n77_ai3_T (n : ℕ) : R := ∑ r ∈ range (n + 1), x ^ (r * (n - r))

lemma n77_ai3_T_zero : n77_ai3_T x 0 = 1 := by simp [n77_ai3_T]

lemma n77_ai3_T_one : n77_ai3_T x 1 = 2 := by
  simp [n77_ai3_T, sum_range_succ]; norm_num

/-- `Σ_{t<n+1} x^{(t+1)(n+1−t)} = x^{n+1}T_n`. -/
lemma n77_ai3_S_eq (n : ℕ) :
    ∑ t ∈ range (n + 1), x ^ ((t + 1) * (n + 1 - t)) = x ^ (n + 1) * n77_ai3_T x n := by
  rw [n77_ai3_T, mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 ht))
  rw [← pow_add, show t + k + 1 - t = k + 1 by omega, show t + k - t = k by omega]
  congr 1; ring

lemma n77_ai3_T_rec (n : ℕ) : n77_ai3_T x (n + 2) = 2 + x ^ (n + 1) * n77_ai3_T x n := by
  rw [n77_ai3_T, sum_range_succ, sum_range_succ', ← n77_ai3_S_eq]
  have e : ∀ t ∈ range (n + 1), x ^ ((t + 1) * (n + 2 - (t + 1))) =
      x ^ ((t + 1) * (n + 1 - t)) := fun t _ ↦ by
    rw [show n + 2 - (t + 1) = n + 1 - t by omega]
  rw [sum_congr rfl e]
  simp only [Nat.sub_self, mul_zero, pow_zero, zero_mul]
  ring

lemma n77_ai3_choose3 (k : ℕ) : (k + 3).choose 2 = (k + 1).choose 2 + 2 * k + 3 := by
  simp [Nat.choose_succ_succ']; ring

/-- `U_{k+1} = (−1)^k x^{k(k+1)/2}T_k` (from v207 Lemma P231 (C)). -/
lemma n77_ai3_U (k : ℕ) : U x (k + 1) = (-1) ^ k * x ^ (k + 1).choose 2 * n77_ai3_T x k := by
  suffices h : ∀ k, U x (k + 1) = (-1) ^ k * x ^ (k + 1).choose 2 * n77_ai3_T x k ∧
      U x (k + 2) = (-1) ^ (k + 1) * x ^ (k + 2).choose 2 * n77_ai3_T x (k + 1) from (h k).1
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [U_one, n77_ai3_T_zero], ?_⟩
    have c := lemmaP231_C x 0
    simp only [U_zero, mul_zero, sub_zero] at c
    rw [c, n77_ai3_T_one]
    simp
    ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have c := lemmaP231_C x (k + 1)
    rw [show k + 1 + 2 = k + 3 by ring, ih.1, n77_ai3_choose3] at c
    rw [show k + 1 + 2 = k + 3 by ring, n77_ai3_choose3, n77_ai3_T_rec]
    rw [sub_eq_iff_eq_add] at c
    rw [c]
    ring

end Ring

/-! ### The double sum -/

/-- `sg(r, s) = 1` for `r, s ≥ 0`, `−1` for `r, s < 0`, `0` otherwise. -/
def n77_ai3_sg (x : ℤ × ℤ) : ℤ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then 1 else if x.1 < 0 ∧ x.2 < 0 then -1 else 0

/-- The exponent `(3r² + 8rs + 3s² + a(r + s))/2 + c`. -/
def n77_ai3_ex (a c : ℤ) (x : ℤ × ℤ) : ℤ :=
  (3 * x.1 ^ 2 + 8 * x.1 * x.2 + 3 * x.2 ^ 2 + a * (x.1 + x.2)) / 2 + c

/-- The term `sg(r, s)(−1)^{r+s}q^{(3r² + 8rs + 3s² + a(r + s))/2 + c}`. -/
def n77_ai3_hk (a c : ℤ) (q : ℂ) (x : ℤ × ℤ) : ℂ :=
  (n77_ai3_sg x : ℂ) * (-1) ^ (x.1 + x.2) * q ^ n77_ai3_ex a c x

variable {q : ℂ}

/-- The exponent on the row `r + s = N`: `ex = e + rs` when `2e = 3N² + aN + 2c`. -/
lemma n77_ai3_ex_row (a c e N r : ℤ) (he : 2 * e = 3 * N ^ 2 + a * N + 2 * c) :
    n77_ai3_ex a c (r, N - r) = e + r * (N - r) := by
  rw [n77_ai3_ex]
  have : 3 * r ^ 2 + 8 * r * (N - r) + 3 * (N - r) ^ 2 + a * (r + (N - r)) =
      2 * (e - c + r * (N - r)) := by linear_combination -he
  rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]; ring

/-- The row `r + s = n ≥ 0`. -/
lemma n77_ai3_row_pos (hq0 : q ≠ 0) (a c e : ℤ) (n : ℕ)
    (he : 2 * e = 3 * (n : ℤ) ^ 2 + a * n + 2 * c) :
    HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (r, n - r)) ((-1) ^ n * q ^ e * n77_ai3_T q n) := by
  let s : Finset ℤ := (range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have h : HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (r, n - r))
      (∑ b ∈ s, n77_ai3_hk a c q (b, n - b)) := hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  · convert h using 1
    rw [sum_map, n77_ai3_T, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr' := Nat.lt_succ_iff.1 (mem_range.1 hr)
    simp only [Function.Embedding.coeFn_mk, n77_ai3_hk, n77_ai3_sg]
    have h1 : (0 : ℤ) ≤ (r : ℤ) ∧ (0 : ℤ) ≤ (n : ℤ) - r := ⟨by omega, by omega⟩
    simp only [h1, and_self, ↓reduceIte]
    rw [n77_ai3_ex_row a c e n r he, zpow_add₀ hq0,
      show (r : ℤ) + (n - r) = n by ring, show (r : ℤ) * (n - r) = ((r * (n - r) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hr']; ring, zpow_natCast, zpow_natCast]
    push_cast
    ring
  · simp only [n77_ai3_hk, n77_ai3_sg]
    have : ¬ (0 ≤ r ∧ 0 ≤ (n : ℤ) - r) := by
      rintro ⟨h0, h1⟩
      exact hr (mem_map.2 ⟨r.toNat, mem_range.2 (by omega), by simp; omega⟩)
    have h2 : ¬ (r < 0 ∧ (n : ℤ) - r < 0) := by omega
    split_ifs
    simp

/-- `t ↦ −(t + 1)`. -/
def n77_ai3_negEmb : ℕ ↪ ℤ := ⟨fun t ↦ -((t : ℤ) + 1), fun a b h ↦ by simpa using h⟩

lemma n77_ai3_negEmb_apply (t : ℕ) : n77_ai3_negEmb t = -((t : ℤ) + 1) := rfl

/-- The row `r + s = −(n + 1)`. -/
lemma n77_ai3_row_neg (hq0 : q ≠ 0) (a c e : ℤ) (n : ℕ)
    (he : 2 * e = 3 * ((n : ℤ) + 1) ^ 2 - a * (n + 1) + 2 * c) :
    HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (r, -((n : ℤ) + 1) - r))
      (-(-1) ^ (n + 1) * q ^ e * ∑ t ∈ range n, q ^ ((t + 1) * (n - t))) := by
  let s : Finset ℤ := (range n).map n77_ai3_negEmb
  have he' : 2 * e = 3 * (-((n : ℤ) + 1)) ^ 2 + a * (-((n : ℤ) + 1)) + 2 * c := by
    linear_combination he
  have h : HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (r, -((n : ℤ) + 1) - r))
      (∑ b ∈ s, n77_ai3_hk a c q (b, -((n : ℤ) + 1) - b)) :=
    hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  · convert h using 1
    rw [sum_map, mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht' := mem_range.1 ht
    simp only [n77_ai3_negEmb_apply, n77_ai3_hk, n77_ai3_sg]
    have h1 : ¬ ((0 : ℤ) ≤ -((t : ℤ) + 1) ∧ (0 : ℤ) ≤ -((n : ℤ) + 1) - -((t : ℤ) + 1)) := by
      omega
    have h2 : -((t : ℤ) + 1) < 0 ∧ -((n : ℤ) + 1) - -((t : ℤ) + 1) < 0 := ⟨by omega, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [n77_ai3_ex_row a c e _ _ he', zpow_add₀ hq0,
      show -((t : ℤ) + 1) + (-((n : ℤ) + 1) - -((t : ℤ) + 1)) = -((n : ℤ) + 1) by ring,
      show -((t : ℤ) + 1) * (-((n : ℤ) + 1) - -((t : ℤ) + 1)) = (((t + 1) * (n - t) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub ht'.le]; ring, zpow_natCast]
    have hm : ((-1 : ℂ) ^ (-((n : ℤ) + 1))) = (-1) ^ (n + 1) := by
      rw [← inv_zpow', inv_neg, inv_one,
        show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [hm]
    push_cast
    ring
  · simp only [n77_ai3_hk, n77_ai3_sg]
    have : ¬ (r < 0 ∧ -((n : ℤ) + 1) - r < 0) := by
      rintro ⟨h0, h1⟩
      exact hr (mem_map.2 ⟨(-r - 1).toNat, mem_range.2 (by omega), by
        rw [n77_ai3_negEmb_apply]; omega⟩)
    have h2 : ¬ (0 ≤ r ∧ 0 ≤ -((n : ℤ) + 1) - r) := by omega
    split_ifs
    simp

/-! ### Absolute convergence -/

lemma n77_ai3_ex_ge (a c : ℤ) (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (x : ℤ × ℤ)
    (hx : n77_ai3_sg x ≠ 0) : |x.1| + |x.2| + c ≤ n77_ai3_ex a c x := by
  obtain ⟨r, s⟩ := x
  simp only [n77_ai3_ex]
  suffices h : 2 * (|r| + |s|) ≤ 3 * r ^ 2 + 8 * r * s + 3 * s ^ 2 + a * (r + s) by
    have := (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).2
      (show (|r| + |s|) * 2 ≤ 3 * r ^ 2 + 8 * r * s + 3 * s ^ 2 + a * (r + s) by linarith)
    linarith
  simp only [n77_ai3_sg] at hx
  by_cases h0 : 0 ≤ r ∧ 0 ≤ s
  · rw [abs_of_nonneg h0.1, abs_of_nonneg h0.2]
    nlinarith [Int.le_self_sq r, Int.le_self_sq s, mul_nonneg h0.1 h0.2]
  · have h1 : r < 0 ∧ s < 0 := by
      by_contra h1; simp [h0, h1] at hx
    rw [abs_of_neg h1.1, abs_of_neg h1.2]
    have hrs : 1 ≤ r * s := by nlinarith
    rcases (show r = -1 ∨ r ≤ -2 by omega) with hr | hr <;>
      rcases (show s = -1 ∨ s ≤ -2 by omega) with hs | hs <;> nlinarith

lemma n77_ai3_norm_hk_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a c : ℤ) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hc : 0 ≤ c) (x : ℤ × ℤ) :
    ‖n77_ai3_hk a c q x‖ ≤ ‖q‖ ^ x.1.natAbs * ‖q‖ ^ x.2.natAbs := by
  by_cases hx : n77_ai3_sg x = 0
  · simp only [n77_ai3_hk, hx, Int.cast_zero, zero_mul, norm_zero]; positivity
  have hs : ‖(n77_ai3_sg x : ℂ)‖ = 1 := by
    simp only [n77_ai3_sg] at hx ⊢; split_ifs at hx ⊢ <;> simp_all
  rw [n77_ai3_hk, norm_mul, norm_mul, hs, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, one_mul, ← pow_add, ← zpow_natCast]
  refine zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 hq0) hq.le ?_
  have := n77_ai3_ex_ge a c ha1 ha5 x hx
  push_cast
  linarith

lemma n77_ai3_summable_natAbs {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable fun n : ℤ ↦ ρ ^ n.natAbs := by
  have g := summable_geometric_of_lt_one h0 h1
  exact Summable.of_nat_of_neg (by simpa using g) (by simpa using g)

/-- The double series converges absolutely. -/
theorem n77_ai3_summable_hk (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a c : ℤ) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hc : 0 ≤ c) : Summable fun x ↦ ‖n77_ai3_hk a c q x‖ := by
  have g := n77_ai3_summable_natAbs (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (n77_ai3_norm_hk_le hq0 hq a c ha1 ha5 hc)
    (g.mul_of_nonneg g (fun _ ↦ by positivity) (fun _ ↦ by positivity))

/-! ### Summation along the antidiagonals -/

/-- `(N, r) ↦ (r, N − r)`. -/
def n77_ai3_diag : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv p := by ext <;> simp
  right_inv x := by ext <;> simp

/-- The double sum is `Σ_n (P_n + Q_n)` with the row sums `P_n` (`r + s = n`) and `Q_n`
(`r + s = −(n + 1)`), both absolutely convergent. -/
theorem n77_ai3_rows (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a c : ℤ) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hc : 0 ≤ c) (P Q : ℕ → ℂ)
    (hP : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (r, n - r)) (P n))
    (hQ : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (r, -((n : ℤ) + 1) - r)) (Q n)) :
    Summable (fun n ↦ ‖P n‖) ∧ Summable (fun n ↦ ‖Q n‖) ∧
      HasSum (fun n ↦ P n + Q n) (∑' x, n77_ai3_hk a c q x) := by
  have hs := n77_ai3_summable_hk hq0 hq a c ha1 ha5 hc
  let g : ℤ → ℂ := fun N ↦ match N with
    | Int.ofNat n => P n
    | Int.negSucc n => Q n
  have hg : ∀ N : ℤ, HasSum (fun r : ℤ ↦ n77_ai3_hk a c q (n77_ai3_diag (N, r))) (g N) := by
    intro N
    rcases N with n | n
    · exact hP n
    · have := hQ n
      simp only [Int.negSucc_eq] at this ⊢
      exact this
  have hsd : Summable fun p ↦ ‖n77_ai3_hk a c q (n77_ai3_diag p)‖ :=
    (n77_ai3_diag.summable_iff (f := fun x ↦ ‖n77_ai3_hk a c q x‖)).2 hs
  have hG : HasSum g (∑' x, n77_ai3_hk a c q x) := by
    have h1 : HasSum (fun p ↦ n77_ai3_hk a c q (n77_ai3_diag p)) (∑' x, n77_ai3_hk a c q x) :=
      (n77_ai3_diag.hasSum_iff (f := n77_ai3_hk a c q)).2 hs.of_norm.hasSum
    exact h1.prod_fiberwise hg
  have hnorm : ∀ N, ‖g N‖ ≤ ∑' r, ‖n77_ai3_hk a c q (n77_ai3_diag (N, r))‖ := fun N ↦ by
    rw [← (hg N).tsum_eq]
    exact norm_tsum_le_tsum_norm (hsd.prod_factor N)
  have hgn : Summable fun N ↦ ‖g N‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm hsd.prod
  refine ⟨?_, ?_, ?_⟩
  · exact (hgn.comp_injective Nat.cast_injective).congr fun n ↦ rfl
  · refine (hgn.comp_injective (i := fun n : ℕ ↦ -((n : ℤ) + 1))
      (fun a b h ↦ by simpa using h)).congr fun n ↦ ?_
    simp only [Function.comp, ← Int.negSucc_eq]
    rfl
  · refine hG.nat_add_neg_add_one.congr_fun fun n ↦ ?_
    simp only [← Int.negSucc_eq]
    rfl

/-! ### The three identities -/

lemma n77_ai3_two_choose (n : ℕ) : 2 * ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; linear_combination ih

lemma n77_ai3_tc (n : ℕ) : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 + n := by
  have := n77_ai3_two_choose (n + 1); push_cast at this; linear_combination this

lemma n77_ai3_bInv {z : ℂ} (hz : z ≠ 0) : bInv z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (IsUnit.mk0 z hz).mul_bInv_cancel

lemma n77_ai3_units (hq : ‖q‖ < 1) (k : ℕ) : IsUnit (q; q)_k :=
  IsUnit.mk0 _ (n19_hk_poch_ne hq.le hq k)

lemma n77_ai3_beta_bound (hq : ‖q‖ < 1) (j k : ℕ) :
    ‖1 / (q ^ (j + 1); q)_k‖ ≤ 1 / qPochhammerInf ‖q‖ ‖q‖ := by
  rw [norm_div, norm_one]
  refine one_div_le_one_div_of_le (qPochhammerInf_norm_pos hq) (n19_hk_poch_lower hq ?_ k)
  rw [norm_pow]
  exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)

lemma n77_ai3_poch_split (hq : ‖q‖ < 1) (j k : ℕ) :
    (q; q)_j * bInv (q; q)_(j + k) = 1 / (q ^ (j + 1); q)_k := by
  have h1 := n19_hk_poch_ne hq.le hq j
  have h2 : (q ^ (j + 1); q)_k ≠ 0 := n19_hk_poch_ne hq.le (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)) k
  rw [qPochhammer_add', n77_ai3_bInv (mul_ne_zero h1 (by rwa [← pow_succ'])), ← pow_succ']
  field_simp

lemma n77_ai3_choose2 (k : ℕ) : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

/-- From the row sums to the sum `Σ_n t_n` when `t_0 = P_0`, `t_{m+1} = P_{m+1} + Q_m`. -/
lemma n77_ai3_shift0 {P Q t : ℕ → ℂ} {S : ℂ} (sP : Summable fun n ↦ ‖P n‖)
    (sQ : Summable fun n ↦ ‖Q n‖) (h : HasSum (fun n ↦ P n + Q n) S) (h0 : t 0 = P 0)
    (h1 : ∀ m, t (m + 1) = P (m + 1) + Q m) :
    Summable (fun n ↦ ‖t n‖) ∧ HasSum t S := by
  have hA := sP.of_norm.hasSum
  have hB := sQ.of_norm.hasSum
  have hS : S = ∑' n, P n + ∑' n, Q n := h.unique (hA.add hB)
  have hA1 := (hasSum_nat_add_iff' 1).2 hA
  simp only [range_one, sum_singleton] at hA1
  refine ⟨(summable_nat_add_iff 1).1 ?_, (hasSum_nat_add_iff' 1).1 ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).2 sP).add sQ)
    rw [h1]; exact norm_add_le _ _
  · simp only [range_one, sum_singleton, h0, hS]
    convert hA1.add hB using 1
    · funext m; exact h1 m
    · ring

/-- From the row sums to the sum `Σ_n t_n` when `t_0 = 0`, `Q_0 = 0`, `t_{m+1} = P_m + Q_{m+1}`. -/
lemma n77_ai3_shift1 {P Q t : ℕ → ℂ} {S : ℂ} (sP : Summable fun n ↦ ‖P n‖)
    (sQ : Summable fun n ↦ ‖Q n‖) (h : HasSum (fun n ↦ P n + Q n) S) (h0 : t 0 = 0)
    (hQ0 : Q 0 = 0) (h1 : ∀ m, t (m + 1) = P m + Q (m + 1)) :
    Summable (fun n ↦ ‖t n‖) ∧ HasSum t S := by
  have hA := sP.of_norm.hasSum
  have hB := sQ.of_norm.hasSum
  have hS : S = ∑' n, P n + ∑' n, Q n := h.unique (hA.add hB)
  have hB1 := (hasSum_nat_add_iff' 1).2 hB
  simp only [range_one, sum_singleton, hQ0, sub_zero] at hB1
  refine ⟨(summable_nat_add_iff 1).1 ?_, (hasSum_nat_add_iff' 1).1 ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (sP.add ((summable_nat_add_iff 1).2 sQ))
    rw [h1]; exact norm_add_le _ _
  · simp only [range_one, sum_singleton, h0, sub_zero, hS]
    convert hA.add hB1 using 1
    funext m; exact h1 m

/-- **Hecke-type identity for `𝓕₂`**:
`(q; q)_∞ 𝓕₂(q) = Σ_{(r,s)∈ℤ²} sg(r,s)(−1)^{r+s}q^{(3r²+8rs+3s²+3r+3s)/2}`. -/
theorem n77_ai3_hecke_F2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (n77_ai3_hk 3 0 q) ((q; q)_∞ * n77_ac2_F72 q) := by
  set P : ℕ → ℂ := fun n ↦ (-1) ^ n * q ^ (((n ^ 2 + n + (n + 1).choose 2 : ℕ) : ℤ)) *
    n77_ai3_T q n with hPd
  set Q : ℕ → ℂ := fun n ↦ -(-1) ^ (n + 1) * q ^ (((n ^ 2 + n + (n + 1).choose 2 : ℕ) : ℤ)) *
    ∑ t ∈ range n, q ^ ((t + 1) * (n - t)) with hQd
  have hP : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk 3 0 q (r, n - r)) (P n) := fun n ↦
    n77_ai3_row_pos hq0 3 0 _ n (by push_cast; linear_combination n77_ai3_tc n)
  have hQ : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk 3 0 q (r, -((n : ℤ) + 1) - r)) (Q n) :=
    fun n ↦ n77_ai3_row_neg hq0 3 0 _ n (by push_cast; linear_combination n77_ai3_tc n)
  obtain ⟨sP, sQ, hPQ⟩ := n77_ai3_rows hq0 hq 3 0 (by norm_num) (by norm_num) le_rfl P Q hP hQ
  have hq1 : (1 : ℂ) - q ≠ 0 := by
    intro h; have : q = 1 := by linear_combination -h
    rw [this, norm_one] at hq; exact lt_irrefl _ hq
  set t : ℕ → ℂ := fun n ↦ q ^ n * q ^ n ^ 2 * αF2 q n with ht
  have key : ∀ n, (1 - q) * t n = P n + Q n := by
    intro n
    simp only [ht, hPd, hQd, αF2, n77_ai3_bInv hq1, zpow_natCast]
    rcases n with _ | k
    · simp [U_zero, U_one, n77_ai3_T_zero]
      field_simp
    · rw [n77_ai3_U q (k + 1), n77_ai3_U q k, show k + 1 + 1 = k + 2 by ring, n77_ai3_choose2,
        n77_ai3_S_eq]
      field_simp
      ring
  have htn : ∀ n, t n = (1 - q)⁻¹ * (P n + Q n) := fun n ↦ by
    rw [← key]; field_simp
  have hts : HasSum t ((1 - q)⁻¹ * ∑' x, n77_ai3_hk 3 0 q x) :=
    (hPQ.mul_left (1 - q)⁻¹).congr_fun htn
  have hα : Summable fun r ↦ ‖q ^ r * q ^ r ^ 2 * αF2 q r‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((sP.add sQ).mul_left ‖(1 - q)⁻¹‖)
    rw [show q ^ n * q ^ n ^ 2 * αF2 q n = t n from rfl, htn, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  have hβeq : ∀ j, βF2 q j = 1 / (q ^ (j + 1); q)_(j + 1) := fun j ↦ by
    rw [βF2, show 2 * j + 1 = j + (j + 1) by ring, n77_ai3_poch_split hq]
  have hβ : Summable fun j ↦ ‖q ^ j * q ^ j ^ 2 * βF2 q j‖ :=
    n19_hk_summable_beta hq hq.le (C := 1 / qPochhammerInf ‖q‖ ‖q‖) fun j ↦ by
      rw [hβeq]; exact n77_ai3_beta_bound hq j (j + 1)
  have hw := n19_hk_weak_bailey hq hq.le _ _ (lemmaP234_ii (n77_ai3_units hq)) hα hβ
  have hF : n77_ac2_F72 q = ∑' j, q ^ j * q ^ j ^ 2 * βF2 q j := by
    rw [n77_ac2_F72]; refine tsum_congr fun j ↦ ?_
    rw [hβeq]; ring
  have hS := (n77_ai3_summable_hk hq0 hq 3 0 (by norm_num) (by norm_num) le_rfl).of_norm
  convert hS.hasSum using 1
  rw [qPochhammerInf_eq_one_sub_mul q hq, hF, mul_assoc, hw, hts.tsum_eq]
  field_simp

/-- **Hecke-type identity for `𝓕₀`**:
`(q; q)_∞ 𝓕₀(q) = Σ_{(r,s)∈ℤ²} sg(r,s)(−1)^{r+s}q^{(3r²+8rs+3s²+r+s)/2}`. -/
theorem n77_ai3_hecke_F0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (n77_ai3_hk 1 0 q) ((q; q)_∞ * n77_ac2_F70 q) := by
  set P : ℕ → ℂ := fun n ↦ (-1) ^ n * q ^ (((n ^ 2 + (n + 1).choose 2 : ℕ) : ℤ)) *
    n77_ai3_T q n with hPd
  set Q : ℕ → ℂ := fun n ↦ -(-1) ^ (n + 1) * q ^ ((((n + 1) ^ 2 + n + n.choose 2 : ℕ) : ℤ)) *
    ∑ t ∈ range n, q ^ ((t + 1) * (n - t)) with hQd
  have hP : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk 1 0 q (r, n - r)) (P n) := fun n ↦
    n77_ai3_row_pos hq0 1 0 _ n (by push_cast; linear_combination n77_ai3_tc n)
  have hQ : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk 1 0 q (r, -((n : ℤ) + 1) - r)) (Q n) :=
    fun n ↦ n77_ai3_row_neg hq0 1 0 _ n (by push_cast; linear_combination n77_ai3_two_choose n)
  obtain ⟨sP, sQ, hPQ⟩ := n77_ai3_rows hq0 hq 1 0 (by norm_num) (by norm_num) le_rfl P Q hP hQ
  set t : ℕ → ℂ := fun n ↦ 1 ^ n * q ^ n ^ 2 * αP q n with ht
  have h0 : t 0 = P 0 := by simp [ht, hPd, αP, n77_ai3_T_zero]
  have h1 : ∀ m, t (m + 1) = P (m + 1) + Q m := by
    intro m
    simp only [ht, hPd, hQd, αP, zpow_natCast, one_pow, one_mul, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rcases m with _ | k
    · simp [U_zero, n77_ai3_T_one]; ring
    · rw [show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega, n77_ai3_U q k,
        show k + 1 + 1 = k + 2 by ring, n77_ai3_T_rec, n77_ai3_S_eq,
        show k + 2 + 1 = k + 3 by ring, n77_ai3_choose3]
      ring
  obtain ⟨hα, hts⟩ := n77_ai3_shift0 sP sQ hPQ h0 h1
  have hβeq : ∀ j, βP q j = 1 / (q ^ (j + 1); q)_j := fun j ↦ by
    rw [βP, two_mul, n77_ai3_poch_split hq]
  have hβ : Summable fun j ↦ ‖(1 : ℂ) ^ j * q ^ j ^ 2 * βP q j‖ :=
    n19_hk_summable_beta hq (by simp) (C := 1 / qPochhammerInf ‖q‖ ‖q‖) fun j ↦ by
      rw [hβeq]; exact n77_ai3_beta_bound hq j j
  have hw := n19_hk_weak_bailey hq (by simp) _ _ (lemmaP232 (n77_ai3_units hq)) hα hβ
  have hF : n77_ac2_F70 q = ∑' j, (1 : ℂ) ^ j * q ^ j ^ 2 * βP q j := by
    rw [n77_ac2_F70]; refine tsum_congr fun j ↦ ?_
    rw [hβeq]; ring
  have hS := (n77_ai3_summable_hk hq0 hq 1 0 (by norm_num) (by norm_num) le_rfl).of_norm
  convert hS.hasSum using 1
  rw [hF, show (q; q)_∞ = (1 * q; q)_∞ by rw [one_mul], hw, hts.tsum_eq]

/-- **Hecke-type identity for `𝓕₁`**:
`(q; q)_∞ 𝓕₁(q) = Σ_{(r,s)∈ℤ²} sg(r,s)(−1)^{r+s}q^{(3r²+8rs+3s²+5r+5s)/2 + 1}`. -/
theorem n77_ai3_hecke_F1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (n77_ai3_hk 5 1 q) ((q; q)_∞ * n77_ac2_F71 q) := by
  set P : ℕ → ℂ := fun n ↦ (-1) ^ n * q ^ ((((n + 1) ^ 2 + (n + 1).choose 2 : ℕ) : ℤ)) *
    n77_ai3_T q n with hPd
  set Q : ℕ → ℂ := fun n ↦ -(-1) ^ (n + 1) * q ^ (((n ^ 2 + (n + 1).choose 2 : ℕ) : ℤ)) *
    ∑ t ∈ range n, q ^ ((t + 1) * (n - t)) with hQd
  have hP : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk 5 1 q (r, n - r)) (P n) := fun n ↦
    n77_ai3_row_pos hq0 5 1 _ n (by push_cast; linear_combination n77_ai3_tc n)
  have hQ : ∀ n : ℕ, HasSum (fun r : ℤ ↦ n77_ai3_hk 5 1 q (r, -((n : ℤ) + 1) - r)) (Q n) :=
    fun n ↦ n77_ai3_row_neg hq0 5 1 _ n (by push_cast; linear_combination n77_ai3_tc n)
  obtain ⟨sP, sQ, hPQ⟩ := n77_ai3_rows hq0 hq 5 1 (by norm_num) (by norm_num) zero_le_one P Q
    hP hQ
  set t : ℕ → ℂ := fun n ↦ 1 ^ n * q ^ n ^ 2 * αF1 q n with ht
  have h0 : t 0 = 0 := by simp [ht, αF1]
  have hQ0 : Q 0 = 0 := by simp [hQd]
  have h1 : ∀ m, t (m + 1) = P m + Q (m + 1) := by
    intro m
    simp only [ht, hPd, hQd, αF1, zpow_natCast, one_pow, one_mul]
    rw [n77_ai3_U q m, n77_ai3_S_eq, show m + 1 + 1 = m + 2 by ring, n77_ai3_choose2]
    ring
  obtain ⟨hα, hts⟩ := n77_ai3_shift1 sP sQ hPQ h0 hQ0 h1
  have hβeq : ∀ j, βF1 q (j + 1) = 1 / (q ^ (j + 1); q)_(j + 1) := fun j ↦ by
    rw [βF1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [show 2 * (j + 1) - 1 = j + (j + 1) by omega, n77_ai3_poch_split hq]
  have hβ : Summable fun j ↦ ‖(1 : ℂ) ^ j * q ^ j ^ 2 * βF1 q j‖ :=
    n19_hk_summable_beta hq (by simp) (C := 1 / qPochhammerInf ‖q‖ ‖q‖) fun j ↦ by
      rcases j with _ | j
      · simp only [βF1, ↓reduceIte, norm_zero]
        exact (one_div_pos.2 (qPochhammerInf_norm_pos hq)).le
      · rw [hβeq]; exact n77_ai3_beta_bound hq j (j + 1)
  have hw := n19_hk_weak_bailey hq (by simp) _ _ (lemmaP234_i (n77_ai3_units hq)) hα hβ
  have hF : n77_ac2_F71 q = ∑' j, (1 : ℂ) ^ j * q ^ j ^ 2 * βF1 q j := by
    rw [n77_ac2_F71, (hβ.of_norm).tsum_eq_zero_add]
    simp only [βF1, ↓reduceIte, mul_zero, zero_add]
    refine tsum_congr fun j ↦ ?_
    rw [← βF1, hβeq]; ring
  have hS := (n77_ai3_summable_hk hq0 hq 5 1 (by norm_num) (by norm_num) zero_le_one).of_norm
  convert hS.hasSum using 1
  rw [hF, show (q; q)_∞ = (1 * q; q)_∞ by rw [one_mul], hw, hts.tsum_eq]

end MockTheta.N77
