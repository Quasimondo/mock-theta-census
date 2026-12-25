module

public import MockTheta.N74AP159
import Mathlib.Tactic

/-!
# v168 Theorem 160: the expansion of both classes at a root of even order

`ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `ν(J) = ⌊(J + M)/N⌋`.
Class B is `n74_a_T160B` (`N74AT160B`). Class A: `𝔉_A(2k₀ − 1, e) = Σ_n T_n(e)·π_{k₀−n}` with
`π_k = G(−q^k)`; for `n ≥ k₀`, `π_{k₀−n} = L(q^{1−k₀+n})` (Lemma P159 (ii), `n74_a_P159ii`), so
after the `k₀` first terms the difference to the first `J` terms of Theorem 157 is
`Σ_{n≥k₀} T_n(e)·ω_n` with `|ω_n| ≤ 2Σ_{j>J}|(−q)_{j−1}|e^{−jt} ≤ (4C₀/t)|(−q)_J|`.

* `n74_a_FA`, `n74_a_Phige`: `𝔉_A(2k₀ − 1, 2k)`, `Φ^{≥K}(2k)`;
* `n74_a_T160A`: class A;
* `n74_a_T160`: the theorem.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.RK

/-- `𝔉_A(2k₀ − 1, 2k) = Σ_n T_n(2k)·π_{k₀−n}` with `π_s = G(−q^s)`, at `q = ζe^{−t}`. -/
def n74_a_FA (ζ : ℂ) (t : ℝ) (k₀ k : ℤ) : ℂ :=
  ∑' n : ℕ, n74_a_T ζ t k n * n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ (k₀ - n))

/-- `Φ^{≥K}(2k) = Σ_{n≥K} T_n(2k)`. -/
def n74_a_Phige (ζ : ℂ) (t : ℝ) (K : ℕ) (k : ℤ) : ℂ := ∑' n : ℕ, n74_a_T ζ t k (n + K)

section ClassA

variable {M : ℕ} {ζ : ℂ}

/-- The term identity of class A for `n ≥ k₀`, `m = n − k₀`. -/
lemma n74_a_FA_term (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (k₀ k : ℤ) (J n m : ℕ) (hm : (m : ℤ) = n - k₀) :
    n74_a_T ζ t k n * n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ (k₀ - n)) -
      2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
        (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_T ζ t (k + (j + 1 : ℕ)) n =
      n74_a_T ζ t k n * (2 * ∑' j : ℕ, (-1) ^ (j + J) *
        qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (j + J) *
          ((ζ * cexp (-t)) ^ (m + 1)) ^ (j + J + 1)) := by
  set q := ζ * cexp (-t)
  have hq0 : q ≠ 0 := n74_a_q_ne hζ hM t
  have hq1 : ‖q‖ < 1 := by
    rw [n74_a_norm_q hζ hM]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hz : q ^ (k₀ - n) = (q ^ m)⁻¹ := by
    rw [show k₀ - n = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
  have hy : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by omega)
  rw [hz, n74_a_P159ii hq1 hq0 m, n74_a_L,
    ← (n74_a_summable_L hq1 hy).sum_add_tsum_nat_add J]
  have key : ∀ j : ℕ, n74_a_T ζ t k n * (q ^ (m + 1)) ^ (j + 1) =
      q ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_T ζ t (k + (j + 1 : ℕ)) n := by
    intro j
    unfold n74_a_T
    have e : q ^ ((n : ℤ) ^ 2 + k * n) * (q ^ (m + 1)) ^ (j + 1) =
        q ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * q ^ ((n : ℤ) ^ 2 + (k + (j + 1 : ℕ)) * n) := by
      rw [← pow_mul, ← zpow_natCast q ((m + 1) * (j + 1)), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1; push_cast; rw [hm]; ring
    calc q ^ ((n : ℤ) ^ 2 + k * n) / qPochhammer (-q) q n * (q ^ (m + 1)) ^ (j + 1)
        = q ^ ((n : ℤ) ^ 2 + k * n) * (q ^ (m + 1)) ^ (j + 1) / qPochhammer (-q) q n := by ring
      _ = _ := by rw [e]; ring
  have hsum : n74_a_T ζ t k n * (2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-q) q j *
      (q ^ (m + 1)) ^ (j + 1)) = 2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-q) q j *
        q ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_T ζ t (k + (j + 1 : ℕ)) n := by
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    linear_combination ((-1) ^ j * qPochhammer (-q) q j) * key j
  rw [mul_add, mul_add, hsum]
  ring

/-- The bound of `ω`: `|2Σ_{j≥0}(−1)^{j+J}(−q)_{j+J}y^{j+J+1}| ≤ (4C₀/t)|(−q)_J|` for
`y = q^{m+1}`, `0 < Nt ≤ 1`. -/
lemma n74_a_omega_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (hNt : ((2 * M : ℕ) : ℝ) * t ≤ 1) (J m : ℕ) :
    ‖2 * ∑' j : ℕ, (-1) ^ (j + J) * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (j + J) *
        ((ζ * cexp (-t)) ^ (m + 1)) ^ (j + J + 1)‖ ≤
      4 * n69_c_C0 (2 * M) / t * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) J‖ := by
  set q := ζ * cexp (-t)
  set P := ‖qPochhammer (-q) q J‖
  set C₀ := n69_c_C0 (2 * M)
  have hρ0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  have hN1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * M by omega)
  have ht1 : t ≤ 1 := by nlinarith
  have hC₀ : 0 ≤ C₀ := n69_c_C0_nonneg _
  have hbd : ∀ j : ℕ, ‖(-1) ^ (j + J) * qPochhammer (-q) q (j + J) *
      (q ^ (m + 1)) ^ (j + J + 1)‖ ≤ C₀ * P * Real.exp (-t) ^ j := by
    intro j
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← pow_mul,
      n74_a_norm_q_pow hζ hM]
    have h1 := n69_c_negPoch_le_C0 hζ hM ht (by exact_mod_cast hNt) (show J ≤ j + J by omega)
    have h2 : Real.exp (-(((m + 1) * (j + J + 1) : ℕ) : ℝ) * t) ≤ Real.exp (-t) ^ j := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (j : ℝ) ≤ (((m + 1) * (j + J + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ (m + 1) * (j + J + 1) by nlinarith)
      nlinarith
    refine mul_le_mul h1 ?_ (Real.exp_pos _).le (by positivity)
    simpa [neg_mul] using h2
  have hs : Summable (fun j : ℕ ↦ (-1) ^ (j + J) * qPochhammer (-q) q (j + J) *
      (q ^ (m + 1)) ^ (j + J + 1)) := Summable.of_norm_bounded (hgeo.mul_left _) hbd
  have h1t := n55d_one_sub_exp_ge ht ht1
  rw [norm_mul, Complex.norm_two]
  calc 2 * ‖∑' j : ℕ, (-1) ^ (j + J) * qPochhammer (-q) q (j + J) * (q ^ (m + 1)) ^ (j + J + 1)‖
      ≤ 2 * ∑' j : ℕ, C₀ * P * Real.exp (-t) ^ j := by
        gcongr
        exact (norm_tsum_le_tsum_norm hs.norm).trans
          (hs.norm.tsum_le_tsum hbd (hgeo.mul_left _))
    _ = 2 * (C₀ * P) * (1 - Real.exp (-t))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]; ring
    _ ≤ 2 * (C₀ * P) * (t / 2)⁻¹ := by
        gcongr
    _ = 4 * C₀ / t * P := by field_simp; ring

/-- The class A identity: the remainder is `Σ_n T_{n+K}(2k)·ω_{n+K−k₀}`. -/
lemma n74_a_FA_eq (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (k₀ k : ℤ) (J : ℕ) :
    Summable (fun n : ℕ ↦ n74_a_T ζ t k (n + k₀.toNat) * (2 * ∑' j : ℕ, (-1) ^ (j + J) *
        qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (j + J) *
          ((ζ * cexp (-t)) ^ ((n + k₀.toNat - k₀).toNat + 1)) ^ (j + J + 1))) →
    n74_a_FA ζ t k₀ k - ∑ n ∈ range k₀.toNat,
        n74_a_T ζ t k n * n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ (k₀ - n)) -
      2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
        (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) *
          n74_a_Phige ζ t k₀.toNat (k + (j + 1 : ℕ)) =
      ∑' n : ℕ, n74_a_T ζ t k (n + k₀.toNat) * (2 * ∑' j : ℕ, (-1) ^ (j + J) *
        qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (j + J) *
          ((ζ * cexp (-t)) ^ ((n + k₀.toNat - k₀).toNat + 1)) ^ (j + J + 1)) := by
  intro hsω
  set K := k₀.toNat
  set q := ζ * cexp (-t)
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  have hs := fun j ↦ n74_a_summable_T hC hζ hM ht ht1 j
  have hsK := fun j ↦ (summable_nat_add_iff K).2 (hs j)
  have hm : ∀ n : ℕ, (((n + K - k₀).toNat : ℕ) : ℤ) = ((n + K : ℕ) : ℤ) - k₀ := by
    intro n; push_cast; have : k₀ ≤ K := Int.self_le_toNat k₀; omega
  have hterm := fun n : ℕ ↦ n74_a_FA_term hζ hM ht k₀ k J (n + K) _ (hm n)
  -- summability of the shifted series of `𝔉_A`
  have hsP : Summable (fun n : ℕ ↦ 2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-q) q j *
      q ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_T ζ t (k + (j + 1 : ℕ)) (n + K)) :=
    (summable_sum fun j _ ↦ (hsK _).mul_left _).mul_left _
  have hsA : Summable (fun n : ℕ ↦ n74_a_T ζ t k (n + K) * n55d_G q (-q ^ (k₀ - (n + K : ℕ)))) := by
    refine (hsω.add hsP).congr fun n ↦ ?_
    rw [← hterm n]; ring
  have hsA' : Summable (fun n : ℕ ↦ n74_a_T ζ t k n * n55d_G q (-q ^ (k₀ - n))) :=
    (summable_nat_add_iff K).1 (by simpa using hsA)
  rw [n74_a_FA, ← hsA'.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hPsum : 2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-q) q j *
      q ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_Phige ζ t K (k + (j + 1 : ℕ)) =
      ∑' n : ℕ, 2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-q) q j *
        q ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) * n74_a_T ζ t (k + (j + 1 : ℕ)) (n + K) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦ (hsK _).mul_left _)]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [n74_a_Phige, tsum_mul_left]
  rw [hPsum, ← hsA.tsum_sub hsP]
  exact tsum_congr hterm

/-- **v168 Theorem 160, class A.** For odd `d = 2k₀ − 1`, even `e = 2k ≥ 0` and `J ≥ 0`, at
`q = ζe^{−t}`: `|𝔉_A(d, e) − Σ_{0≤n<k₀}T_n(e)π_{k₀−n} −
2Σ_{j=1}^{J}(−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}Φ^{≥k₀}(e + 2j)| ≤ C·t^{ν(J)−3}·e^{π²/(15N²t)}`. -/
theorem n74_a_T160A (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k₀ : ℤ) (k J : ℕ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FA ζ t k₀ k - ∑ n ∈ range k₀.toNat,
          n74_a_T ζ t k n * n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ (k₀ - n)) -
        2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) *
            n74_a_Phige ζ t k₀.toNat (k + (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 3 * Real.exp (n74_a_H M / t) := by
  obtain ⟨⟨c, Cs, t₁, hc, ht₁, h161⟩, -⟩ := n74_a_T161 hζ hM
  obtain ⟨-, ⟨hb1, -⟩, -⟩ := n69_c_lemmaP162 hζ hM
  set C₀ := n69_c_C0 (2 * M)
  have hN1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * M by omega)
  refine ⟨4 * C₀ * 2 ^ J * (J : ℝ) ^ ((J + M) / (2 * M)) * Cs,
    min t₁ (1 / ((2 * M : ℕ) : ℝ)), lt_min ht₁ (by positivity), fun t ht htt ↦ ?_⟩
  have ht1' : t ≤ t₁ := htt.trans (min_le_left _ _)
  have hNt : ((2 * M : ℕ) : ℝ) * t ≤ 1 := by
    have := htt.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at this
  have ht1 : t ≤ 1 := by nlinarith
  obtain ⟨-, hk⟩ := h161 t ht ht1'
  obtain ⟨hsT, hsumT, -⟩ := hk k
  set q := ζ * cexp (-t)
  set P := ‖qPochhammer (-q) q J‖
  set ω : ℕ → ℂ := fun n ↦ 2 * ∑' j : ℕ, (-1) ^ (j + J) * qPochhammer (-q) q (j + J) *
    (q ^ ((n + k₀.toNat - k₀).toNat + 1)) ^ (j + J + 1)
  have hω : ∀ n, ‖ω n‖ ≤ 4 * C₀ / t * P := fun n ↦ n74_a_omega_le hζ hM ht hNt J _
  have hsTK : Summable (fun n : ℕ ↦ ‖n74_a_T ζ t k (n + k₀.toNat)‖) :=
    (summable_nat_add_iff k₀.toNat).2 (by exact_mod_cast hsT)
  have hbd : ∀ n, ‖n74_a_T ζ t k (n + k₀.toNat) * ω n‖ ≤
      ‖n74_a_T ζ t k (n + k₀.toNat)‖ * (4 * C₀ / t * P) := fun n ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hω n) (norm_nonneg _)
  have hsω : Summable (fun n : ℕ ↦ n74_a_T ζ t k (n + k₀.toNat) * ω n) :=
    Summable.of_norm_bounded (hsTK.mul_right _) hbd
  rw [n74_a_FA_eq hζ hM ht ht1 k₀ k J hsω]
  have hshift : ∑' n : ℕ, ‖n74_a_T ζ t k (n + k₀.toNat)‖ ≤ ∑' n : ℕ, ‖n74_a_T ζ t k n‖ := by
    rw [← (show Summable (fun n : ℕ ↦ ‖n74_a_T ζ t k n‖) by exact_mod_cast hsT).sum_add_tsum_nat_add
      k₀.toNat]
    have : 0 ≤ ∑ i ∈ range k₀.toNat, ‖n74_a_T ζ t k i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hP := hb1 t ht J
  have hPJ : P ≤ 2 ^ J * (J : ℝ) ^ ((J + M) / (2 * M)) * t ^ ((J + M) / (2 * M)) := by
    rw [mul_assoc, ← mul_pow]; exact hP
  have hC₀ : 0 ≤ C₀ := n69_c_C0_nonneg _
  have hsum' : ∑' n : ℕ, ‖n74_a_T ζ t k n‖ ≤ Cs / t ^ 2 * Real.exp (n74_a_H M / t) := by
    exact_mod_cast hsumT
  calc ‖∑' n : ℕ, n74_a_T ζ t k (n + k₀.toNat) * ω n‖
      ≤ ∑' n : ℕ, ‖n74_a_T ζ t k (n + k₀.toNat)‖ * (4 * C₀ / t * P) :=
        (norm_tsum_le_tsum_norm hsω.norm).trans (hsω.norm.tsum_le_tsum hbd (hsTK.mul_right _))
    _ = (∑' n : ℕ, ‖n74_a_T ζ t k (n + k₀.toNat)‖) * (4 * C₀ / t * P) := tsum_mul_right
    _ ≤ (Cs / t ^ 2 * Real.exp (n74_a_H M / t)) *
          (4 * C₀ / t * (2 ^ J * (J : ℝ) ^ ((J + M) / (2 * M)) * t ^ ((J + M) / (2 * M)))) := by
        refine mul_le_mul (hshift.trans hsum') ?_
          (mul_nonneg (div_nonneg (by linarith) ht.le) (norm_nonneg _))
          ((tsum_nonneg fun _ ↦ norm_nonneg _).trans (hshift.trans hsum'))
        exact mul_le_mul_of_nonneg_left hPJ (div_nonneg (by linarith) ht.le)
    _ = _ := by field_simp

/-- **v168 Theorem 160.** `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`,
`ν(J) = ⌊(J + M)/N⌋` (the number of `1 ≤ i ≤ J` with `i ≡ M mod N`). For even `e = 2k ≥ 0` and
`J ≥ 0` there are `C, t₀ > 0` with, for `0 < t ≤ t₀`:
(B) for `r ≥ 1`: `|𝔉_B(2r − 1, e) + 2Σ_{j=1}^{J}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)| ≤
C·t^{ν(J)−2}e^{π²/(15N²t)}`;
(A) for every integer `k₀`: `|𝔉_A(2k₀ − 1, e) − Σ_{0≤n<k₀}T_n(e)π_{k₀−n} −
2Σ_{j=1}^{J}(−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}Φ^{≥k₀}(e + 2j)| ≤ C·t^{ν(J)−3}e^{π²/(15N²t)}`.

Scope: `𝔉_B(2r − 1, 2k) = n74_a_FB ζ t r k = Σ_n T_n(2k)σ_{r+n}` and
`𝔉_A(2k₀ − 1, 2k) = n74_a_FA ζ t k₀ k = Σ_n T_n(2k)π_{k₀−n}` (the double sums summed over `m`
first, as in the text's notation), `Φ = n74_a_Phi`, `Φ^{≥K} = n74_a_Phige` with `K = max(k₀, 0)`,
`G = n55d_G`, `t^{ν−2}` written `t^ν/t²`; the index `j` of the text is `j + 1` here. The text's
remark that `(−q)_{j−1} = O(t^{ν(j−1)})` is Lemma P162 (b) (`n69_c_lemmaP162`).
[formalises: v168 Theorem 160] -/
theorem n74_a_T160 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k J : ℕ) :
    (∀ r : ℕ, 1 ≤ r → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB ζ t r k + 2 * ∑ j ∈ range J,
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_Phi ζ t (k - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 2 * Real.exp (n74_a_H M / t)) ∧
    (∀ k₀ : ℤ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FA ζ t k₀ k - ∑ n ∈ range k₀.toNat,
          n74_a_T ζ t k n * n55d_G (ζ * cexp (-t)) (-(ζ * cexp (-t)) ^ (k₀ - n)) -
        2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) *
            n74_a_Phige ζ t k₀.toNat (k + (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 3 * Real.exp (n74_a_H M / t)) :=
  ⟨fun r hr ↦ n74_a_T160B hζ hM r hr k J, fun k₀ ↦ n74_a_T160A hζ hM k₀ k J⟩

end ClassA

end MockTheta.N74
