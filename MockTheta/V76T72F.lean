module

public import MockTheta.V76T72U
public import MockTheta.T2V76
import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic

/-!
# Theorem 72 (d) of v76 and Proposition U of v73 in `K⸨X⸩`

For a base `Q` (`v(Q) = exp(−d)`, `d > 0`) of `K⸨X⸩`, `2 ≠ 0` in `K`, and every `i ∈ ℤ`:
`Υ_i = (Q²;Q²)∞·Q^{−i(i−1)/2}·Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{i−1+2k}` (`theorem72_d_formal`); at
`i = 0, 1` this is Proposition U of v73 (`propositionU_formal`).

The proof is not v76's (which compares Laurent coefficients of a generating function, over `ℂ`
in `V76T72e.lean`); it follows `T2V76.lean` (v76 Theorem 73 (c)). With `c_k = Q^{k(k+1)/2}β_k`
and `j_n = (−1)ⁿQ^{n(n−1)/2}`:

1. `c_k − Q^k c_{k−1} = 1` and `c_{−k−1} = 1 − c_k`; with `Σ_n j_n = 0` the sums
   `f_N = Σ_k c_k j_{N−k}` satisfy `f_N = −Q^{N−1}f_{N−2}` and `f_N = f_{−N}`, so `f_1 = 0` and
   `f_{2M} = (−1)^M Q^{M²} f_0`, `f_{2M+1} = 0`;
2. `Σ_m j_{n−m}/(Q;Q)_m = j_n·(Q^{1−n};Q)∞` (Euler), so by Fubini
   `(Q;Q)∞·Q^{I(I+1)/2}Υ_{I+1} = Σ_m f_{I−m}/(Q;Q)_m`;
3. `f_0·Σ_k (−1)ᵏQ^{k²} = (Q;Q)∞³` from `I → ∞` (`Q^{I(I−1)/2}Υ_I → (Q;Q)∞`), as an equality of
   valuations, and `Σ_k (−1)ᵏQ^{k²} = (Q;Q)∞²/(Q²;Q²)∞` (Jacobi's triple product).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.V76

open Theorem31 PropN V73 QSeries.Identities T2

attribute [local instance] QSeries.Identities.nonarchimedeanRing_of_valued
  QSeries.Identities.strongNonarchimedeanRing_of_valued

variable {K : Type*} [Field K] {Q : K⸨X⸩} {d : ℤ}

/-! ## The weights and the theta coefficients -/

/-- `c_k = Q^{k(k+1)/2}β_k`. -/
def ve_c (Q : K⸨X⸩) (k : ℤ) : K⸨X⸩ := Q ^ zTri k * betaZ Q k

/-- `j_n = (−1)ⁿQ^{n(n−1)/2}`. -/
def ve_j (Q : K⸨X⸩) (n : ℤ) : K⸨X⸩ := (-1) ^ n * Q ^ zChoose2 n

/-- `f_N = Σ_k c_k j_{N−k}`. -/
def ve_f (Q : K⸨X⸩) (N : ℤ) : K⸨X⸩ := ∑' k : ℤ, ve_c Q k * ve_j Q (N - k)

lemma ve_betaZ_refl (k : ℤ) : betaZ Q (-k - 1) = -betaZ Q (k - 1) := by
  rcases le_or_gt 0 k with h | h
  · rcases eq_or_lt_of_le h with rfl | h'
    · simp [betaZ, wS]
    · simp only [betaZ, show ¬ ((-1 : ℤ) ≤ -k - 1) by omega, show (-1 : ℤ) ≤ k - 1 by omega,
        ↓reduceIte, show (-(-k - 1) - 1).toNat = (k - 1 + 1).toNat by omega]
  · simp only [betaZ, show (-1 : ℤ) ≤ -k - 1 by omega, show ¬ ((-1 : ℤ) ≤ k - 1) by omega,
      ↓reduceIte, neg_neg, show (-k - 1 + 1).toNat = (-(k - 1) - 1).toNat by omega]

lemma zTri_eq_zChoose2_add (n : ℤ) : zTri n = zChoose2 n + n := by
  have h1 := zTri_mul_two n; have h2 := zChoose2_mul_two n; linarith

lemma zChoose2_succ (n : ℤ) : zChoose2 (n + 1) = zChoose2 n + n := by
  have h1 := zChoose2_mul_two (n + 1); have h2 := zChoose2_mul_two n; linarith

lemma zChoose2_one_sub (n : ℤ) : zChoose2 (1 - n) = zChoose2 n := by
  have h1 := zChoose2_mul_two (1 - n); have h2 := zChoose2_mul_two n; linarith

section

variable (hB : IsBase Q d)
include hB

lemma ve_c_sub (k : ℤ) : ve_c Q k - Q ^ k * ve_c Q (k - 1) = 1 := by
  have hne := hB.ne_zero
  have h := betaZ_sub Q k
  simp only [ve_c]
  have e : Q ^ k * Q ^ zTri (k - 1) = Q ^ zTri k := by
    rw [← zpow_add₀ hne]; congr 1
    have h1 := zTri_mul_two k; have h2 := zTri_mul_two (k - 1); linarith
  rw [← mul_assoc, e, ← mul_sub, h, ← zpow_add₀ hne, add_neg_cancel, zpow_zero]

lemma ve_c_refl (k : ℤ) : ve_c Q (-k - 1) = 1 - ve_c Q k := by
  have h := ve_c_sub hB k
  simp only [ve_c] at h ⊢
  rw [zTri_neg_sub_one, ve_betaZ_refl]
  have e : Q ^ k * Q ^ zTri (k - 1) = Q ^ zTri k := by
    rw [← zpow_add₀ hB.ne_zero]; congr 1
    have h1 := zTri_mul_two k; have h2 := zTri_mul_two (k - 1); linarith
  linear_combination h + (betaZ Q (k - 1)) * e

lemma ve_v_c_le_one (k : ℤ) : Valued.v (ve_c Q k) ≤ 1 := by
  rw [ve_c, map_mul, hB.v_zpow]
  calc exp (-(d * zTri k)) * Valued.v (betaZ Q k) ≤ exp (-(d * zTri k)) * exp (d * zTri k) := by
        gcongr; exact v_betaZ hB k
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

lemma ve_v_c (k : ℤ) : Valued.v (ve_c Q k) ≤ exp (-(d * max 0 (-k - 1))) := by
  rcases le_or_gt (-1) k with h | h
  · rw [show max 0 (-k - 1) = 0 by omega, mul_zero, neg_zero, exp_zero]
    exact ve_v_c_le_one hB k
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = -m - 1 := ⟨-k - 1, by ring⟩
    have e : ve_c Q (-m - 1) = -(Q ^ m * ve_c Q (m - 1)) := by
      rw [ve_c_refl hB]; linear_combination -(ve_c_sub hB m)
    rw [e, Valuation.map_neg, map_mul, hB.v_zpow, show max 0 (-(-m - 1) - 1) = m by omega]
    calc exp (-(d * m)) * Valued.v (ve_c Q (m - 1)) ≤ exp (-(d * m)) * 1 := by
          gcongr; exact ve_v_c_le_one hB _
      _ = _ := mul_one _

/-! ## The sums `f_N` -/

lemma ve_v_j (n : ℤ) : Valued.v (ve_j Q n) = exp (-(d * zChoose2 n)) := by
  rw [ve_j, map_mul, t2v_v_sign, one_mul, hB.v_zpow]

omit hB in
lemma ve_zChoose2_ge (k : ℤ) : |k| - 1 ≤ zChoose2 k := by
  have h := zChoose2_mul_two k
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk]; nlinarith [sq_nonneg (k - 1), sq_nonneg (k - 2)]
  · rw [abs_of_neg hk]; nlinarith

lemma ve_summable_j : Summable fun n ↦ ve_j Q n :=
  t2v_summable hB.1 zChoose2 (t2v_tendsto_of_ge 1 ve_zChoose2_ge) fun n ↦ (ve_v_j hB n).le

omit hB in
lemma ve_j_refl (n : ℤ) : ve_j Q (1 - n) = -ve_j Q n := by
  simp only [ve_j, zChoose2_one_sub]
  rw [t2v_sign_sub]; simp

lemma ve_tsum_j : ∑' n, ve_j Q n = 0 := by
  have hs := ve_summable_j hB
  have h1 : HasSum (fun n : ℕ ↦ ve_j Q n) (∑' n : ℕ, ve_j Q ((n : ℤ) + 2)) := by
    have := ((hs.comp_injective Nat.cast_injective).comp_injective
      (add_left_injective 2)).hasSum
    rw [← hasSum_nat_add_iff' 2]
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] at this
    have e0 : ve_j Q 0 = 1 := by simp [ve_j, zChoose2]
    have e1 : ve_j Q 1 = -1 := by simp [ve_j, zChoose2]
    simpa [sum_range_succ, e0, e1] using this
  have h2 : HasSum (fun n : ℕ ↦ ve_j Q (-((n : ℤ) + 1))) (-∑' n : ℕ, ve_j Q ((n : ℤ) + 2)) := by
    have := ((hs.comp_injective Nat.cast_injective).comp_injective
      (add_left_injective 2)).hasSum.neg
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] at this
    convert this using 2 with n
    rw [← ve_j_refl, show 1 - ((n : ℤ) + 2) = -((n : ℤ) + 1) by ring]
  simpa using (h1.of_nat_of_neg_add_one h2).tsum_eq

lemma ve_summable_f (N : ℤ) : Summable fun k ↦ ve_c Q k * ve_j Q (N - k) := by
  refine t2v_summable hB.1 (fun k ↦ zChoose2 (N - k))
    (t2v_tendsto_of_ge (|N| + 1) fun k ↦ ?_) fun k ↦ ?_
  · have h1 := ve_zChoose2_ge (N - k)
    have h2 : |k| ≤ |N - k| + |N| := by
      have := abs_sub (N - k) N; rw [show N - k - N = -k by ring, abs_neg] at this; linarith
    linarith
  · rw [map_mul, ve_v_j hB]
    calc Valued.v (ve_c Q k) * exp (-(d * zChoose2 (N - k)))
        ≤ 1 * exp (-(d * zChoose2 (N - k))) := by gcongr; exact ve_v_c_le_one hB k
      _ = _ := one_mul _

lemma ve_j_shift (N k : ℤ) :
    Q ^ (k + 1) * ve_j Q (N - 1 - k) = -(Q ^ (N - 1) * ve_j Q (N - 2 - k)) := by
  have hne := hB.ne_zero
  have e : Q ^ (k + 1) * Q ^ zChoose2 (N - 2 - k + 1) = Q ^ (N - 1) * Q ^ zChoose2 (N - 2 - k) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne, zChoose2_succ]; congr 1; ring
  simp only [ve_j]
  rw [show N - 1 - k = N - 2 - k + 1 by ring, zpow_add_one₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0)]
  linear_combination (-(-1 : K⸨X⸩) ^ (N - 2 - k)) * e

/-- `f_N = −Q^{N−1}f_{N−2}`. -/
lemma ve_f_rec (N : ℤ) : ve_f Q N = -(Q ^ (N - 1) * ve_f Q (N - 2)) := by
  have hj : Summable fun k ↦ (1 : K⸨X⸩) * ve_j Q (N - k) :=
    ((ve_summable_j hB).comp_injective (Equiv.subLeft N).injective).mul_left 1
  have hγ : ∑' k, (1 : K⸨X⸩) * ve_j Q (N - k) = 0 := by
    rw [tsum_mul_left]
    have := (Equiv.subLeft N).tsum_eq (fun n ↦ ve_j Q n)
    simp only [Equiv.subLeft_apply] at this
    rw [this, ve_tsum_j hB, mul_zero]
  have h1 : ve_f Q N = ∑' k, Q ^ k * ve_c Q (k - 1) * ve_j Q (N - k) := by
    have := (ve_summable_f hB N).tsum_sub hj
    rw [hγ, sub_zero] at this
    rw [ve_f, ← this]
    exact tsum_congr fun k ↦ by rw [← ve_c_sub hB k]; ring
  rw [h1, ← (Equiv.addRight 1).tsum_eq]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [ve_f, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have := ve_j_shift hB N k
  rw [show N - (k + 1) = N - 1 - k by ring]
  linear_combination ve_c Q k * this

/-- `f_{−N} = f_N`. -/
lemma ve_f_refl (N : ℤ) : ve_f Q (-N) = ve_f Q N := by
  have hs := ve_summable_f hB N
  have hj : Summable fun k ↦ ve_j Q (N - k) :=
    (ve_summable_j hB).comp_injective (Equiv.subLeft N).injective
  have hJ : ∑' k, ve_j Q (N - k) = 0 := by
    have := (Equiv.subLeft N).tsum_eq (fun n ↦ ve_j Q n)
    simp only [Equiv.subLeft_apply] at this
    rw [this, ve_tsum_j hB]
  rw [ve_f, ← (Equiv.subLeft (-1)).tsum_eq]
  simp only [Equiv.subLeft_apply]
  have e : ∀ k, ve_c Q (-1 - k) * ve_j Q (-N - (-1 - k)) =
      ve_c Q k * ve_j Q (N - k) - ve_j Q (N - k) := fun k ↦ by
    rw [show -1 - k = -k - 1 by ring, ve_c_refl hB, show -N - (-k - 1) = 1 - (N - k) by ring,
      ve_j_refl]
    ring
  simp_rw [e]
  rw [hs.tsum_sub hj, hJ, sub_zero, ve_f]

/-! ## `f_N = f_0 e_N` -/

omit hB in
/-- `e_{2M} = (−1)^M Q^{M²}`, `e_{2M+1} = 0`. -/
def ve_e (Q : K⸨X⸩) (N : ℤ) : K⸨X⸩ := if Even N then (-1) ^ (N / 2) * Q ^ ((N / 2) ^ 2) else 0

omit hB in
lemma ve_e_two_mul (M : ℤ) : ve_e Q (2 * M) = (-1) ^ M * Q ^ (M ^ 2) := by
  simp only [ve_e, even_two_mul, ↓reduceIte, Int.mul_ediv_cancel_left _ two_ne_zero]

omit hB in
lemma ve_e_odd (M : ℤ) : ve_e Q (2 * M + 1) = 0 := by
  simp [ve_e]

lemma ve_e_rec (N : ℤ) : ve_e Q N = -(Q ^ (N - 1) * ve_e Q (N - 2)) := by
  obtain ⟨M, rfl | rfl⟩ := Int.even_or_odd' N
  · rw [show 2 * M - 2 = 2 * (M - 1) by ring, ve_e_two_mul, ve_e_two_mul,
      zpow_sub_one₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0)]
    have e : Q ^ (M ^ 2) = Q ^ (2 * M - 1) * Q ^ ((M - 1) ^ 2) := by
      rw [← zpow_add₀ hB.ne_zero]; congr 1; ring
    rw [e]; ring
  · rw [show 2 * M + 1 - 2 = 2 * (M - 1) + 1 by ring, ve_e_odd, ve_e_odd]; simp

lemma ve_rec_zero (E : ℤ → K⸨X⸩) (h : ∀ N, E N = -(Q ^ (N - 1) * E (N - 2)))
    (h0 : E 0 = 0) (h1 : E 1 = 0) (N : ℤ) : E N = 0 := by
  have hne := hB.ne_zero
  have hup : ∀ n : ℕ, E n = 0 ∧ E (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = n + 2 by push_cast; ring, h,
        show (n : ℤ) + 2 - 2 = n by ring,
        ih.1, mul_zero, neg_zero]
  have hdn : ∀ n : ℕ, E (-n) = 0 ∧ E (-n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      push_cast
      rw [show -((n : ℤ) + 1) + 1 = -n by ring]
      refine ⟨?_, ih.1⟩
      have := h (-n + 1)
      rw [show -(n : ℤ) + 1 - 2 = -((n : ℤ) + 1) by ring, ih.2, eq_comm, neg_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (zpow_ne_zero _ hne)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · exact (hup n).1
  · exact (hdn n).1

lemma ve_f_one (h2 : (2 : K) ≠ 0) : ve_f Q 1 = 0 := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [show (2 : K⸨X⸩) = algebraMap K K⸨X⸩ 2 by rw [map_ofNat]]; exact (map_ne_zero _).mpr h2
  have h := ve_f_rec hB 1
  rw [show (1 : ℤ) - 2 = -1 by ring, ve_f_refl hB, sub_self, zpow_zero, one_mul] at h
  have : 2 * ve_f Q 1 = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2'

lemma ve_f_eq (h2 : (2 : K) ≠ 0) (N : ℤ) : ve_f Q N = ve_f Q 0 * ve_e Q N := by
  have := ve_rec_zero hB (fun N ↦ ve_f Q N - ve_f Q 0 * ve_e Q N) (fun N ↦ by
    rw [ve_f_rec hB N, ve_e_rec hB N]; ring)
    (by rw [show (0 : ℤ) = 2 * 0 by ring, ve_e_two_mul]; simp)
    (by rw [ve_f_one hB h2, show (1 : ℤ) = 2 * 0 + 1 by ring, ve_e_odd]; simp) N
  exact sub_eq_zero.mp this

/-! ## Euler's sums and the inversion -/

/-- `j_{n−k} = j_n·(−Q^{1−n})^k Q^{C(k,2)}`. -/
lemma ve_j_sub (n : ℤ) (k : ℕ) : ve_j Q (n - k) =
    ve_j Q n * ((-Q ^ (1 - n)) ^ k * Q ^ k.choose 2) := by
  have hne := hB.ne_zero
  have hc := choose_two_cast k
  rw [neg_pow, ← zpow_natCast (Q ^ (1 - n)), ← zpow_mul, ← zpow_natCast Q (k.choose 2),
    ← zpow_natCast (-1 : K⸨X⸩) k]
  simp only [ve_j, t2v_sign_sub]
  have e : Q ^ zChoose2 (n - k) =
      Q ^ zChoose2 n * (Q ^ ((1 - n) * (k : ℤ)) * Q ^ (((k.choose 2 : ℕ) : ℤ))) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1
    have h1 := zChoose2_mul_two (n - k); have h2 := zChoose2_mul_two n
    nlinarith
  rw [e]; ring

/-- `Σ_m j_{n−m}/(Q;Q)_m = j_n·(Q^{1−n};Q)∞` (Euler). -/
lemma ve_hasSum_S (n : ℤ) : HasSum (fun m : ℕ ↦ ve_j Q (n - m) / (Q; Q)_m)
    (ve_j Q n * (Q ^ (1 - n); Q)_∞) := by
  have h := (hasSum_qPochhammerInf (Q ^ (1 - n)) hB.isTopNil).mul_left (ve_j Q n)
  convert h using 2 with m
  rw [qPochhammerInfInner, t2v_bInv (hB.poch_ne_zero m), ve_j_sub hB]
  ring

lemma ve_E_pos (n : ℕ) : (Q ^ (1 - ((n : ℤ) + 1)); Q)_∞ = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (n + 1) hB.isTopNil, qPochhammer_succ']
  have : Q ^ (1 - ((n : ℤ) + 1)) * Q ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hB.ne_zero, show 1 - ((n : ℤ) + 1) + n = 0 by ring, zpow_zero]
  rw [this, sub_self, mul_zero, zero_mul]

lemma ve_E_neg (p : ℕ) : (Q; Q)_p * (Q ^ (1 - (-(p : ℤ))); Q)_∞ = (Q; Q)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf p hB.isTopNil (a := Q)]
  congr 2
  rw [← zpow_natCast, ← zpow_one_add₀ hB.ne_zero]; congr 1; ring

omit hB in
/-- `w_p = j_{−p}/(Q;Q)_p = (−1)^p Q^{p(p+1)/2}/(Q;Q)_p`. -/
def ve_w (Q : K⸨X⸩) (p : ℕ) : K⸨X⸩ := ve_j Q (-(p : ℤ)) / (Q; Q)_p

omit hB in
/-- `a_I = Σ_p w_p c_{I+p}`. -/
def ve_a (Q : K⸨X⸩) (I : ℤ) : K⸨X⸩ := ∑' p : ℕ, ve_w Q p * ve_c Q (I + p)

omit hB in
lemma ve_tendsto_box (I : ℤ) :
    Tendsto (fun x : ℕ × ℤ ↦ max 0 (-x.2 - 1) + zChoose2 (I - x.1 - x.2)) cofinite atTop := by
  rw [tendsto_atTop]
  intro D
  have hfin :
      ((Set.Iic (|I| + 2 * |D| + 3).toNat) ×ˢ (Set.Icc (-|D| - 1) (|I| + |D| + 2))).Finite :=
    (Set.finite_Iic _).prod (Set.finite_Icc _ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  by_contra hlt
  push Not at hlt
  apply hx
  obtain ⟨m, k⟩ := x
  simp only at hlt
  have hD := le_abs_self D
  have hI := le_abs_self I
  have hI' := neg_abs_le I
  have h0 := ve_zChoose2_ge (I - m - k)
  have h1 : 0 ≤ zChoose2 (I - m - k) := by
    have := zChoose2_mul_two (I - m - k)
    rcases le_or_gt (I - m - k) 0 with h | h <;> nlinarith
  have h2 := le_max_left 0 (-k - 1)
  have h3 := le_max_right 0 (-k - 1)
  have hn : |I - m - k| ≤ |D| + 1 := by linarith
  have hn1 := le_abs_self (I - m - k)
  have hn2 := neg_abs_le (I - m - k)
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
  refine ⟨?_, ?_, ?_⟩
  · have : (m : ℤ) ≤ |I| + 2 * |D| + 3 := by omega
    omega
  · omega
  · omega

/-- **Inversion**: `(Q;Q)∞·a_I = Σ_m f_{I−m}/(Q;Q)_m`. -/
lemma ve_inv (I : ℤ) :
    (Q; Q)_∞ * ve_a Q I = ∑' m : ℕ, ve_f Q (I - m) / (Q; Q)_m := by
  set F : ℕ → ℤ → K⸨X⸩ := fun m k ↦ ve_c Q k * ve_j Q (I - m - k) / (Q; Q)_m with hF
  have hs : Summable (uncurry F) := by
    refine t2v_summable hB.1 _ (ve_tendsto_box I) fun x ↦ ?_
    obtain ⟨m, k⟩ := x
    simp only [uncurry, hF, map_div₀, map_mul, ve_v_j hB, hB.v_poch, div_one]
    calc Valued.v (ve_c Q k) * exp (-(d * zChoose2 (I - m - k)))
        ≤ exp (-(d * max 0 (-k - 1))) * exp (-(d * zChoose2 (I - m - k))) := by
          gcongr; exact ve_v_c hB k
      _ = _ := by rw [← exp_add]; congr 1; ring
  have h1 : ∀ m : ℕ, ve_f Q (I - m) / (Q; Q)_m = ∑' k, F m k := fun m ↦ by
    rw [ve_f, div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by simp only [hF]; ring_nf
  simp_rw [h1]
  rw [← hs.tsum_comm]
  have h2 : ∀ k : ℤ, ∑' m : ℕ, F m k =
      ve_c Q k * (ve_j Q (I - k) * (Q ^ (1 - (I - k)); Q)_∞) := fun k ↦ by
    rw [← (ve_hasSum_S hB (I - k)).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp only [hF, show I - m - k = I - k - m by ring]; ring
  simp_rw [h2]
  have hsupp : support (fun k ↦ ve_c Q k * (ve_j Q (I - k) * (Q ^ (1 - (I - k)); Q)_∞)) ⊆
      Set.range (fun p : ℕ ↦ I + p) := by
    intro k hk
    by_contra hk'
    apply hk
    obtain ⟨n, hn⟩ : ∃ n : ℕ, I - k = n + 1 := ⟨(I - k - 1).toNat, by
      by_contra h; exact hk' ⟨(k - I).toNat, by simp; omega⟩⟩
    simp only [hn, ve_E_pos hB, mul_zero]
  rw [← (show Injective (fun p : ℕ ↦ I + p) from fun a b h ↦ by simpa using h).tsum_eq hsupp,
    ve_a, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have e := ve_E_neg hB p
  have hp := hB.poch_ne_zero p
  simp only [show I - (I + p) = -(p : ℤ) by ring, ve_w]
  rw [← e]
  field_simp

/-! ## `a_I` in closed form, up to the constant `f_0` -/

/-- `a_I = (f_0/(Q;Q)∞)·Σ_m e_{I−m}/(Q;Q)_m`. -/
lemma ve_a_eq (h2 : (2 : K) ≠ 0) (I : ℤ) :
    ve_a Q I = ve_f Q 0 / (Q; Q)_∞ * ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m := by
  have hP : (Q; Q)_∞ ≠ 0 := (isUnit_qPochhammerInf hB.isTopNil hB.isTopNil).ne_zero
  have h := ve_inv hB I
  have h' : ∑' m : ℕ, ve_f Q (I - m) / (Q; Q)_m =
      ve_f Q 0 * ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [ve_f_eq hB h2 (I - m)]; ring
  rw [h'] at h
  field_simp
  linear_combination h

/-! ## The constant `f_0` -/

/-- `ϑ = Σ_k (−1)ᵏQ^{k²}`. -/
lemma ve_hasSum_th : HasSum (fun k : ℤ ↦ (-1 : K⸨X⸩) ^ k * Q ^ (k ^ 2))
    ((Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞) := by
  have hne := hB.ne_zero
  have h := hasSum_jacobiJ (pow_ne_zero 2 hne) (t2v_hB2 hB).isTopNil hne
  rw [show Q ^ 2 / Q = Q by field_simp] at h
  refine h.congr_fun fun k ↦ ?_
  rw [← zpow_natCast Q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hne]
  congr 2
  have := zChoose2_mul_two k; push_cast; linarith

lemma ve_hasSum_e : HasSum (ve_e Q) ((Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞) := by
  rw [← (show Injective (fun M : ℤ ↦ 2 * M) from fun a b h ↦ by simpa using h).hasSum_iff
    (fun x hx ↦ by
      simp only [ve_e]
      split_ifs with he
      · obtain ⟨r, hr⟩ := he
        exact absurd ⟨r, by simp only; omega⟩ hx
      · rfl)]
  exact (ve_hasSum_th hB).congr_fun fun M ↦ by simp only [Function.comp_apply, ve_e_two_mul]

omit hB in
lemma ve_e_bound (N : ℤ) : ∃ h : ℤ, (N = 2 * h ∨ N = 2 * h + 1) ∧
    (ve_e Q N = 0 ∨ ve_e Q N = (-1) ^ h * Q ^ (h ^ 2)) := by
  obtain ⟨h, rfl | rfl⟩ := Int.even_or_odd' N
  · exact ⟨h, Or.inl rfl, Or.inr (ve_e_two_mul h)⟩
  · exact ⟨h, Or.inr rfl, Or.inl (ve_e_odd h)⟩

lemma ve_v_e (N : ℤ) (a : ℤ) (ha : ∀ h : ℤ, (N = 2 * h ∨ N = 2 * h + 1) → a ≤ h ^ 2) :
    Valued.v (ve_e Q N) ≤ exp (-(d * a)) := by
  obtain ⟨h, hN, he | he⟩ := ve_e_bound (Q := Q) N
  · rw [he, map_zero]; exact zero_le
  · rw [he, map_mul, t2v_v_sign, one_mul, hB.v_zpow, exp_le_exp]
    have := ha h hN; nlinarith [hB.1]

lemma ve_v_e_lin (N : ℤ) : Valued.v (ve_e Q N) ≤ exp (-(d * (|N| - 2))) :=
  ve_v_e hB N _ fun h hN ↦ by
    rcases hN with rfl | rfl <;>
    rcases le_or_gt 0 h with hh | hh
    · rw [abs_of_nonneg (by omega)]; nlinarith [sq_nonneg (h - 1)]
    · rw [abs_of_neg (by omega)]; nlinarith [sq_nonneg (h + 1)]
    · rw [abs_of_nonneg (by omega)]; nlinarith [sq_nonneg (h - 1)]
    · rw [abs_of_neg (by omega)]; nlinarith [sq_nonneg (h + 1)]

lemma ve_summable_e (I : ℤ) : Summable fun m : ℕ ↦ ve_e Q (I - m) := by
  refine hB.summable (|I| + 2) fun m ↦ (ve_v_e_lin hB _).trans (hB.exp_le ?_)
  have := le_abs_self I; have := neg_abs_le (I - m); omega

lemma ve_summable_e' (I : ℤ) : Summable fun m : ℕ ↦ ve_e Q (I - m) / (Q; Q)_m := by
  refine hB.summable (|I| + 2) fun m ↦ ?_
  rw [map_div₀, hB.v_poch, div_one]
  refine (ve_v_e_lin hB _).trans (hB.exp_le ?_)
  have := le_abs_self I; have := neg_abs_le (I - m); omega

lemma ve_v_poch_sub (m : ℕ) : Valued.v ((Q ^ (m + 1); Q)_∞ - 1) ≤ exp (-(d * (m + 1))) := by
  have h := hasSum_qPochhammerInf (Q ^ (m + 1)) hB.isTopNil
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, qPochhammerInfInner, qPochhammer_zero, pow_zero,
    Nat.choose_zero_succ, mul_one] at h
  rw [t2v_bInv one_ne_zero, inv_one] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun k ↦ ?_
  have ha : Valued.v (Q ^ (m + 1)) = exp (-(d * (m + 1))) := by
    rw [hB.v_pow]; push_cast; ring_nf
  have ha1 : Valued.v (Q ^ (m + 1)) ≤ 1 := by
    rw [ha]; exact exp_le_one_iff.mpr (by nlinarith [hB.1])
  have hq : Valued.v Q ≤ 1 := hB.v_lt_one.le
  rw [t2v_bInv (hB.poch_ne_zero _), map_mul, map_inv₀, hB.v_poch, inv_one, one_mul, map_mul,
    map_pow, map_pow, Valuation.map_neg]
  calc Valued.v (Q ^ (m + 1)) ^ (k + 1) * Valued.v Q ^ (k + 1).choose 2
      ≤ Valued.v (Q ^ (m + 1)) ^ (k + 1) * 1 := by gcongr; exact pow_le_one₀ zero_le hq
    _ ≤ Valued.v (Q ^ (m + 1)) := by
        rw [mul_one]; exact pow_le_of_le_one zero_le ha1 (by omega)
    _ = _ := ha

lemma ve_v_B (I : ℕ) :
    Valued.v ((Q; Q)_∞ * ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m - ∑' m : ℕ, ve_e Q (I - m)) ≤
      exp (-(d * (I - 1))) := by
  have h := ((ve_summable_e' hB I).hasSum.mul_left ((Q; Q)_∞)).sub (ve_summable_e hB I).hasSum
  refine LaurentSeries.valuation_le_of_hasSum h _ fun m ↦ ?_
  have e := ve_E_neg hB m
  rw [show 1 - (-(m : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at e
  have hp := hB.poch_ne_zero m
  have e2 : (Q; Q)_∞ * (ve_e Q (I - m) / (Q; Q)_m) - ve_e Q (I - m) =
      ve_e Q (I - m) * ((Q ^ (m + 1); Q)_∞ - 1) := by
    rw [← e]; field_simp
  rw [e2, map_mul]
  have hv := ve_v_e hB ((I : ℤ) - m) ((I : ℤ) - m - 2) fun h hN ↦ by
    rcases hN with hN | hN <;> nlinarith [sq_nonneg (h - 1)]
  calc Valued.v (ve_e Q (I - m)) * Valued.v ((Q ^ (m + 1); Q)_∞ - 1)
      ≤ exp (-(d * ((I : ℤ) - m - 2))) * exp (-(d * (m + 1))) := by
        gcongr; exact ve_v_poch_sub hB m
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma ve_tail (I : ℕ) : ∃ A, (Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ =
    A + ∑' m : ℕ, ve_e Q (I - m) ∧ Valued.v A ≤ exp (-(d * (I - 1))) := by
  have h0 := (Equiv.addLeft ((I : ℤ) + 1)).hasSum_iff.mpr (ve_hasSum_e hB)
  have hT : HasSum (fun N : ℤ ↦ ve_e Q (I + 1 + N))
      ((Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞) := h0
  have hs : Summable fun n : ℕ ↦ ve_e Q (I + 1 + n) :=
    hT.summable.comp_injective Nat.cast_injective
  refine ⟨∑' n : ℕ, ve_e Q (I + 1 + n), ?_, ?_⟩
  · have h2 : HasSum (fun n : ℕ ↦ ve_e Q (I + 1 + (-((n : ℤ) + 1))))
        (∑' m : ℕ, ve_e Q (I - m)) := by
      convert (ve_summable_e hB I).hasSum using 2 with n
      congr 1; ring
    exact hT.unique (hs.hasSum.of_nat_of_neg_add_one h2)
  · refine LaurentSeries.valuation_le_of_hasSum hs.hasSum _ fun n ↦ ?_
    refine (ve_v_e_lin hB _).trans (hB.exp_le ?_)
    rw [abs_of_nonneg (by positivity)]; omega

lemma ve_hasSum_w : HasSum (ve_w Q) ((Q; Q)_∞) := by
  convert ve_hasSum_S hB 0 using 1
  · funext m; simp [ve_w]
  · simp [ve_j, zChoose2]

lemma ve_v_w (p : ℕ) : Valued.v (ve_w Q p) ≤ exp (-(d * p)) := by
  rw [ve_w, map_div₀, ve_v_j hB, hB.v_poch, div_one, exp_le_exp]
  have h1 := zChoose2_mul_two (-(p : ℤ))
  have : (p : ℤ) ≤ zChoose2 (-(p : ℤ)) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [Nat.cast_zero, neg_zero] at h1 ⊢; linarith
    · have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
  exact neg_le_neg (mul_le_mul_of_nonneg_left this hB.1.le)

lemma ve_hasSum_a (I : ℤ) : HasSum (fun p : ℕ ↦ ve_w Q p * ve_c Q (I + p)) (ve_a Q I) := by
  refine (hB.summable 0 fun p ↦ ?_).hasSum
  rw [map_mul, sub_zero]
  calc Valued.v (ve_w Q p) * Valued.v (ve_c Q (I + p)) ≤ exp (-(d * p)) * 1 := by
        gcongr
        · exact ve_v_w hB p
        · exact ve_v_c_le_one hB _
    _ = _ := mul_one _

lemma ve_v_a_sub (I : ℕ) : Valued.v (ve_a Q I - (Q; Q)_∞) ≤ exp (-(d * (I - 1))) := by
  have h := (ve_hasSum_a hB I).sub (ve_hasSum_w hB)
  refine LaurentSeries.valuation_le_of_hasSum h _ fun p ↦ ?_
  have e : ve_w Q p * ve_c Q (I + p) - ve_w Q p =
      ve_w Q p * (Q ^ ((I : ℤ) + p) * ve_c Q (I + p - 1)) := by
    linear_combination ve_w Q p * ve_c_sub hB (I + p)
  rw [e, map_mul, map_mul, hB.v_zpow]
  calc Valued.v (ve_w Q p) * (exp (-(d * ((I : ℤ) + p))) * Valued.v (ve_c Q (I + p - 1)))
      ≤ exp (-(d * p)) * (exp (-(d * ((I : ℤ) + p))) * 1) := by
        gcongr
        · exact ve_v_w hB p
        · exact ve_v_c_le_one hB _
    _ = exp (-(d * (I + 2 * p))) := by rw [mul_one, ← exp_add]; congr 1; ring
    _ ≤ _ := hB.exp_le (by omega)

/-- `f_0·ϑ = (Q;Q)∞³`. -/
lemma ve_f0 (h2 : (2 : K) ≠ 0) :
    ve_f Q 0 * ((Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞) = ((Q; Q)_∞) ^ 3 := by
  set P := (Q; Q)_∞ with hPdef
  set f0 := ve_f Q 0 with hf0
  have hP : P ≠ 0 := (isUnit_qPochhammerInf hB.isTopNil hB.isTopNil).ne_zero
  have hvP : Valued.v P ≤ 1 := V73.v_P_le hB
  have hvf : Valued.v f0 ≤ 1 := by
    rw [← exp_zero]
    refine t2v_v_le_of_hasSum (ve_summable_f hB 0).hasSum 0 fun k ↦ ?_
    rw [exp_zero, map_mul, ve_v_j hB]
    refine mul_le_one' (ve_v_c_le_one hB k) (exp_le_one_iff.mpr ?_)
    have h := zChoose2_mul_two (0 - k)
    have : 0 ≤ zChoose2 (0 - k) := by rcases le_or_gt (0 - k) 0 with h' | h' <;> nlinarith
    nlinarith [hB.1]
  have key : P ^ 3 - f0 * ((Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞) = 0 := by
    refine V73.eq_zero_of_v hB 1 fun I ↦ ?_
    obtain ⟨A, hT, hA⟩ := ve_tail hB I
    have ha := ve_a_eq hB h2 I
    have e : P ^ 3 - f0 * ((Q ^ 2; Q ^ 2)_∞ * (Q; Q ^ 2)_∞ * (Q; Q ^ 2)_∞) =
        P ^ 2 * -(ve_a Q I - P) + f0 * (P * ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m -
          ∑' m : ℕ, ve_e Q (I - m)) - f0 * A := by
      have ha' : P * ve_a Q I = f0 * ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m := by
        rw [ha, ← hPdef, ← hf0]; field_simp
      linear_combination (-f0) * hT + P * ha'
    have hP2 : Valued.v (P ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hvP
    rw [e]
    refine V73.v_sub_le (V73.v_add_le ?_ ?_) (V73.v_mul_le hvf hA)
    · exact V73.v_mul_le hP2 (by rw [Valuation.map_neg]; exact ve_v_a_sub hB I)
    · exact V73.v_mul_le hvf (ve_v_B hB I)
  exact (sub_eq_zero.mp key).symm

lemma ve_f0_eq (h2 : (2 : K) ≠ 0) : ve_f Q 0 = (Q; Q)_∞ * (Q ^ 2; Q ^ 2)_∞ := by
  have hB2 := t2v_hB2 hB
  have h1 : (Q; Q ^ 2)_∞ ≠ 0 := (isUnit_qPochhammerInf hB.isTopNil hB2.isTopNil).ne_zero
  have h3 : (Q ^ 2; Q ^ 2)_∞ ≠ 0 := (isUnit_qPochhammerInf hB2.isTopNil hB2.isTopNil).ne_zero
  have hs : (Q; Q)_∞ = (Q; Q ^ 2)_∞ * (Q ^ 2; Q ^ 2)_∞ := by
    rw [qPochhammerInf_eq_mul_sq Q hB.isTopNil, ← sq]
  have h := ve_f0 hB h2
  rw [hs] at h ⊢
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h3 h1) h1)
  linear_combination h

/-! ## The closed form -/

lemma ve_Ups (i : ℤ) : Q ^ tri i * UpsZ Q i = ve_a Q (i - 1) := by
  have hne := hB.ne_zero
  refine (((hasSum_UpsZ hB i).mul_left (Q ^ tri i)).unique ?_)
  refine (ve_hasSum_a hB (i - 1)).congr_fun fun j ↦ ?_
  have e : Q ^ tri i * Q ^ ((j : ℤ) ^ 2 + i * j) =
      Q ^ zChoose2 (-(j : ℤ)) * Q ^ zTri (i - 1 + j) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1
    have h1 := zChoose2_mul_two (-(j : ℤ)); have h2 := zTri_mul_two (i - 1 + j)
    have h3 := zChoose2_mul_two i
    change zChoose2 i + _ = _
    linarith
  have hs : (-1 : K⸨X⸩) ^ (-(j : ℤ)) = (-1) ^ j := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  simp only [ve_w, ve_c, ve_j, hs]
  rw [show (j : ℤ) + i - 1 = i - 1 + j by ring]
  linear_combination ((-1 : K⸨X⸩) ^ j * betaZ Q (i - 1 + j) / (Q; Q)_j) * e

omit hB in
lemma ve_e_ne (N : ℤ) (h : ve_e Q N ≠ 0) : Even N := by
  by_contra he
  simp [ve_e, he] at h

omit hB in
lemma ve_neg_one_zpow_neg (k : ℤ) : (-1 : K⸨X⸩) ^ (-k) = (-1) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

omit hB in
lemma ve_sum_e (I : ℤ) : ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m =
    ∑' k : ℤ, (-1) ^ k * Q ^ (k ^ 2) * invPoch Q (I + 2 * k) := by
  set F : ℤ → K⸨X⸩ := fun n ↦ ve_e Q (I - n) * invPoch Q n with hF
  have h1 : ∑' m : ℕ, ve_e Q (I - m) / (Q; Q)_m = ∑' n : ℤ, F n := by
    rw [← (Nat.cast_injective (R := ℤ)).tsum_eq fun n hn ↦ ?_]
    · refine tsum_congr fun m ↦ ?_
      simp only [hF, invPoch, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, div_eq_mul_inv]
    · by_contra hr
      apply hn
      have : ¬ 0 ≤ n := fun h ↦ hr ⟨n.toNat, by omega⟩
      simp only [hF, invPoch, this, ↓reduceIte, mul_zero]
  have hinj : Injective fun k : ℤ ↦ I + 2 * k := fun a b h ↦ by simp only at h; omega
  have h2 : ∑' k : ℤ, F (I + 2 * k) = ∑' n : ℤ, F n := by
    refine hinj.tsum_eq fun n hn ↦ ?_
    have hn' : ve_e Q (I - n) ≠ 0 := fun h ↦ hn (by simp only [hF, h, zero_mul])
    obtain ⟨r, hr⟩ := ve_e_ne (I - n) hn'
    exact ⟨-r, by simp only; omega⟩
  rw [h1, ← h2]
  refine tsum_congr fun k ↦ ?_
  simp only [hF, show I - (I + 2 * k) = 2 * (-k) by ring, ve_e_two_mul, ve_neg_one_zpow_neg,
    neg_sq]

/-- `Q^{i(i−1)/2}Υ_i = (Q²;Q²)∞·Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{i−1+2k}`. -/
lemma ve_closed (h2 : (2 : K) ≠ 0) (i : ℤ) : Q ^ tri i * UpsZ Q i =
    (Q ^ 2; Q ^ 2)_∞ * ∑' k : ℤ, (-1) ^ k * Q ^ (k ^ 2) * invPoch Q (i - 1 + 2 * k) := by
  have hP : (Q; Q)_∞ ≠ 0 := (isUnit_qPochhammerInf hB.isTopNil hB.isTopNil).ne_zero
  rw [ve_Ups hB, ve_a_eq hB h2, ve_f0_eq hB h2, ve_sum_e]
  field_simp

end

/-- **Theorem 72 (d)** (v76) in `K⸨X⸩`: for all `i ∈ ℤ`,
`Υ_i = (Q²;Q²)∞·Q^{−i(i−1)/2}·Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{i−1+2k}`.

Scope: Laurent series over a field `K` with `2 ≠ 0` (`X`-adic topology) in a base `Q` with
`v(Q) = exp(−d)`, `d > 0` (`IsBase`; `q = Q`), so in particular as an identity of power series
in `Q` over `ℚ`; `Υ_i` is `UpsZ Q i` (`β_n` on `ℤ`, `V76T72U.lean`); `1/(Q;Q)_n` for `n < 0` is
`0` (`invPoch`); `i(i−1)/2` is `tri i`; the sum over `k ∈ ℤ` as `tsum`. The proof is not v76's
(see the module docstring); over `ℂ` it is `V76C.theorem72_d`.

[formalises: v76 Theorem 72 (d)] -/
theorem theorem72_d_formal (hB : IsBase Q d) (h2 : (2 : K) ≠ 0) (i : ℤ) :
    UpsZ Q i = (Q ^ 2; Q ^ 2)_∞ * Q ^ (-tri i) *
      ∑' k : ℤ, (-1) ^ k * Q ^ (k ^ 2) * invPoch Q (i - 1 + 2 * k) := by
  have h := ve_closed hB h2 i
  have hne : Q ^ tri i ≠ 0 := zpow_ne_zero _ hB.ne_zero
  rw [zpow_neg, mul_comm ((Q ^ 2; Q ^ 2)_∞), mul_assoc, ← h]
  field_simp

lemma ve_invPoch_nat (n : ℕ) :
    invPoch Q n = ((Q; Q)_n)⁻¹ := by
  simp [invPoch]

/-- **Proposition U** (v73), as Theorem 72 (d) at `i = 0, 1` (v76, Corollary to Theorem 72):
`Υ₀ = −(Q²;Q²)∞·Σ_k (−1)ᵏQ^{(k+1)²}/(Q;Q)_{2k+1}` and `Υ₁ = (Q²;Q²)∞·Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{2k}`.

Scope: Laurent series over a field `K` with `2 ≠ 0` (`X`-adic topology) in a base `Q` with
`v(Q) = exp(−d)`, `d > 0` (`IsBase`), so in particular as identities of power series in `Q` over
`ℚ`; `Υ_i` is v73's `UpsV Q i`; `Q^{1/4}h_o` and `h′_e` written as the series
`Σ_k (−1)ᵏQ^{(k+1)²}/(Q;Q)_{2k+1}` and `Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{2k}` (v76, Corollary to
Theorem 72); over `ℂ` it is `V76C.propositionU`.

[formalises: v73 Proposition U] -/
theorem propositionU_formal (hB : IsBase Q d) (h2 : (2 : K) ≠ 0) :
    UpsV Q 0 = -((Q ^ 2; Q ^ 2)_∞ *
      ∑' k : ℕ, (-1) ^ k * Q ^ ((k + 1) ^ 2) / (Q; Q)_(2 * k + 1)) ∧
    UpsV Q 1 = (Q ^ 2; Q ^ 2)_∞ * ∑' k : ℕ, (-1) ^ k * Q ^ (k ^ 2) / (Q; Q)_(2 * k) := by
  constructor
  · rw [← UpsZ_nat, theorem72_d_formal hB h2, Nat.cast_zero, show tri 0 = 0 by decide, neg_zero,
      zpow_zero, mul_one, ← mul_neg, ← tsum_neg]
    congr 1
    have hinj : Injective fun k : ℕ ↦ (k : ℤ) + 1 := fun a b h ↦ by simpa using h
    rw [← hinj.tsum_eq fun k hk ↦ ?_]
    · refine tsum_congr fun k ↦ ?_
      rw [show (0 : ℤ) - 1 + 2 * ((k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
        ve_invPoch_nat, zpow_add_one₀ (by norm_num), show ((k : ℤ) + 1) ^ 2 = ((k + 1) ^ 2 : ℕ) by
          push_cast; ring, zpow_natCast, zpow_natCast]
      ring
    · by_contra hr
      apply hk
      have : ¬ 0 ≤ (0 : ℤ) - 1 + 2 * k := fun h ↦ hr ⟨(k - 1).toNat, by simp only; omega⟩
      simp only [invPoch, this, ↓reduceIte, mul_zero]
  · rw [← UpsZ_nat, theorem72_d_formal hB h2, Nat.cast_one, show tri 1 = 0 by decide, neg_zero,
      zpow_zero, mul_one]
    congr 1
    rw [← Nat.cast_injective.tsum_eq fun k hk ↦ ?_]
    · refine tsum_congr fun k ↦ ?_
      rw [show (1 : ℤ) - 1 + 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, ve_invPoch_nat,
        show (k : ℤ) ^ 2 = ((k ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
      ring
    · by_contra hr
      apply hk
      have : ¬ 0 ≤ (1 : ℤ) - 1 + 2 * k := fun h ↦ hr ⟨k.toNat, by omega⟩
      simp only [invPoch, this, ↓reduceIte, mul_zero]

end MockTheta.V76
