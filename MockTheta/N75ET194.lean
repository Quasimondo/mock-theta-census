module

public import MockTheta.N75ET190
import Mathlib.Tactic

/-!
# v187 Theorem 194: the radial limit of `f_e` at the roots of even order

At a primitive root `ζ` of even order `N = 2M`, with `P(i) = (−ζ; ζ)_i` and `e = 2k + 1`, the
finite double sum of Theorem 184 of v179 for the four functions `f_e` (v184 notation: the
exponent `Q♭(j, j′) = −jj′ + j′² − (e−1)j′/2`, the sign `(−1)^j`, the factor `4`) is
`φ = −4·Σ_{i<M} (−1)^i P(i)·Σ_{n=1}^{i} c_n(−e) + Δ_e` with
`Δ_e = 4(−1)^{M+(e−1)/2} P(M−1) Σ_{i<M} P(i)`. The proof: `K(z) = Σ_{i<M} (−z)^i P(i)` satisfies
`(1 + z)K(z) = 1 − zζK(zζ)`, so `K(ζ^{−k})P(k) = (−1)^k ζ^k R_k`, `R_k = Σ_{k≤i<M} (−1)^i P(i)`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.N75

open MockTheta.N55

/-- `K_L(z) = Σ_{i<L} (−z)^i (−ζ; ζ)_i`. -/
def n75_e_K (ζ : ℂ) (L : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range L, (-z) ^ i * qPochhammer (-ζ) ζ i

lemma n75_e_poch_succ (ζ : ℂ) (i : ℕ) :
    qPochhammer (-ζ) ζ (i + 1) = qPochhammer (-ζ) ζ i * (1 + ζ ^ (i + 1)) := by
  unfold qPochhammer; rw [prod_range_succ]; ring

/-- `(1 + z)K_L(z) = 1 − zζK_L(zζ) − (−z)^L(1 + ζ^L)(−ζ; ζ)_{L−1}` for `L ≥ 1`. -/
lemma n75_e_K_rec (ζ z : ℂ) (L : ℕ) :
    (1 + z) * n75_e_K ζ (L + 1) z = 1 - z * ζ * n75_e_K ζ (L + 1) (z * ζ) -
      (-z) ^ (L + 1) * (1 + ζ ^ (L + 1)) * qPochhammer (-ζ) ζ L := by
  induction L with
  | zero => simp [n75_e_K, qPochhammer]; ring
  | succ L ih =>
    have e1 : n75_e_K ζ (L + 1 + 1) z = n75_e_K ζ (L + 1) z + (-z) ^ (L + 1) *
        qPochhammer (-ζ) ζ (L + 1) := by unfold n75_e_K; rw [sum_range_succ]
    have e2 : n75_e_K ζ (L + 1 + 1) (z * ζ) = n75_e_K ζ (L + 1) (z * ζ) +
        (-(z * ζ)) ^ (L + 1) * qPochhammer (-ζ) ζ (L + 1) := by
      unfold n75_e_K; rw [sum_range_succ]
    rw [e1, e2, n75_e_poch_succ ζ L]
    linear_combination ih

/-- The tails `R_k = Σ_{k≤i<M} (−1)^i (−ζ; ζ)_i`. -/
def n75_e_R (ζ : ℂ) (M k : ℕ) : ℂ := ∑ i ∈ Ico k M, (-1) ^ i * qPochhammer (-ζ) ζ i

/-- `K(ζ^{−k})·(−ζ; ζ)_k = (−1)^k ζ^k R_k` for `k ≤ M`. -/
lemma n75_e_K_inv {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {k : ℕ}
    (hk : k ≤ M) : n75_e_K ζ M (ζ⁻¹ ^ k) * qPochhammer (-ζ) ζ k =
      (-1) ^ k * ζ ^ k * n75_e_R ζ M k := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζM := n55d_zeta_M hζ hM
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by omega⟩
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, n75_e_K, n75_e_R, qPochhammer, range_zero, prod_empty,
      mul_one, Nat.Ico_zero_eq_range]
  | succ k ih =>
    have ih' := ih (by omega)
    have hrec := n75_e_K_rec ζ (ζ⁻¹ ^ (k + 1)) L
    rw [hζM] at hrec
    have hu : ζ⁻¹ ^ (k + 1) * ζ = ζ⁻¹ ^ k := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hζ0, mul_one]
    rw [hu] at hrec
    have hR : n75_e_R ζ (L + 1) k = (-1) ^ k * qPochhammer (-ζ) ζ k +
        n75_e_R ζ (L + 1) (k + 1) := by
      unfold n75_e_R; rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have hP := n75_e_poch_succ ζ k
    have hz : ζ⁻¹ ^ k * ζ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    have hz1 : ζ⁻¹ ^ (k + 1) * ζ ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    -- `(1 + u^{k+1})P(k) = u^{k+1}P(k+1)`
    have key : ζ⁻¹ ^ (k + 1) * (qPochhammer (-ζ) ζ (k + 1) *
        n75_e_K ζ (L + 1) (ζ⁻¹ ^ (k + 1))) = (-1) ^ (k + 1) * n75_e_R ζ (L + 1) (k + 1) := by
      have h1 : ζ⁻¹ ^ (k + 1) * qPochhammer (-ζ) ζ (k + 1) =
          (1 + ζ⁻¹ ^ (k + 1)) * qPochhammer (-ζ) ζ k := by
        rw [hP]; linear_combination qPochhammer (-ζ) ζ k * hz1
      calc ζ⁻¹ ^ (k + 1) * (qPochhammer (-ζ) ζ (k + 1) * n75_e_K ζ (L + 1) (ζ⁻¹ ^ (k + 1)))
          = qPochhammer (-ζ) ζ k * ((1 + ζ⁻¹ ^ (k + 1)) * n75_e_K ζ (L + 1) (ζ⁻¹ ^ (k + 1))) := by
            rw [← mul_assoc, h1]; ring
        _ = qPochhammer (-ζ) ζ k - ζ⁻¹ ^ k * (n75_e_K ζ (L + 1) (ζ⁻¹ ^ k) *
            qPochhammer (-ζ) ζ k) := by rw [hrec]; ring
        _ = _ := by
            have hm : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
            rw [ih', hR]
            linear_combination (-((-1) ^ k * n75_e_R ζ (L + 1) (k + 1)) -
              qPochhammer (-ζ) ζ k * ((-1) ^ k) ^ 2) * hz - qPochhammer (-ζ) ζ k * hm
    calc n75_e_K ζ (L + 1) (ζ⁻¹ ^ (k + 1)) * qPochhammer (-ζ) ζ (k + 1)
        = ζ ^ (k + 1) * (ζ⁻¹ ^ (k + 1) * (qPochhammer (-ζ) ζ (k + 1) *
          n75_e_K ζ (L + 1) (ζ⁻¹ ^ (k + 1)))) := by
          linear_combination (-(qPochhammer (-ζ) ζ (k + 1) *
            n75_e_K ζ (L + 1) (ζ⁻¹ ^ (k + 1)))) * hz1
      _ = _ := by rw [key]; ring

/-- `c_n(−e) = (−1)^n ζ^{n² − kn}/(1 + ζ^n)` for `e = 2k + 1`. -/
def n75_e_c (ζ : ℂ) (k : ℤ) (n : ℕ) : ℂ := (-1) ^ n * ζ ^ ((n : ℤ) ^ 2 - k * n) / (1 + ζ ^ n)

/-- `φ = 4·Σ_{j,j′=1}^{M} (−1)^j ζ^{−jj′ + j′² − kj′}(−ζ; ζ)_{j−1}(−ζ; ζ)_{j′−1}`
(`e = 2k + 1`), the finite double sum of Theorem 184 for `f_e`. -/
def n75_e_phi (ζ : ℂ) (M : ℕ) (k : ℤ) : ℂ :=
  4 * ∑ p ∈ Icc 1 M ×ˢ Icc 1 M, (-1) ^ p.1 *
    ζ ^ (-((p.1 : ℤ) * p.2) + (p.2 : ℤ) ^ 2 - k * p.2) *
    qPochhammer (-ζ) ζ (p.1 - 1) * qPochhammer (-ζ) ζ (p.2 - 1)

/-- `Δ_e = 4(−1)^{M+k}(−ζ; ζ)_{M−1}·Σ_{i<M} (−ζ; ζ)_i` (`e = 2k + 1`). -/
def n75_e_Delta (ζ : ℂ) (M : ℕ) (k : ℤ) : ℂ :=
  4 * (-1) ^ ((M : ℤ) + k) * qPochhammer (-ζ) ζ (M - 1) * ∑ i ∈ range M, qPochhammer (-ζ) ζ i

lemma n75_e_inner (M : ℕ) (ζ : ℂ) (j : ℕ) :
    ∑ i ∈ Icc 1 M, (-1) ^ i * ζ ^ (-((i : ℤ) * j)) * qPochhammer (-ζ) ζ (i - 1) =
      -(ζ⁻¹ ^ j * n75_e_K ζ M (ζ⁻¹ ^ j)) := by
  rw [n75_sum_Icc_one]
  unfold n75_e_K
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_cancel]
  have e : ζ ^ (-(((i + 1 : ℕ) : ℤ) * j)) = (ζ⁻¹ ^ j) ^ (i + 1) := by
    rw [zpow_neg, ← pow_mul, inv_pow,
      show ((i + 1 : ℕ) : ℤ) * (j : ℤ) = ((j * (i + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [e]
  ring

/-- The core identity of Theorem 194: `φ = −4·Σ_{i<M} (−1)^i P(i)·Σ_{n=1}^{i} c_n(−e) + Δ_e` and
`Δ_{−e} = −Δ_e`. -/
theorem n75_e_thm194_core {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℤ) :
    n75_e_phi ζ M k = -4 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i *
      ∑ n ∈ Icc 1 i, n75_e_c ζ k n + n75_e_Delta ζ M k ∧
    n75_e_Delta ζ M (-k - 1) = -n75_e_Delta ζ M k := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζM := n55d_zeta_M hζ hM
  have hne : ∀ n : ℕ, 1 ≤ n → n < M → 1 + ζ ^ n ≠ 0 := by
    intro n hn1 hn h
    have h2 : ζ ^ (2 * n) = 1 := by
      rw [mul_comm, pow_mul, show ζ ^ n = -1 by linear_combination h]; norm_num
    have := Nat.le_of_dvd (by omega) ((hζ.pow_eq_one_iff_dvd _).1 h2)
    omega
  constructor
  swap
  · unfold n75_e_Delta
    have : ((-1 : ℂ)) ^ ((M : ℤ) + (-k - 1)) = -(-1) ^ ((M : ℤ) + k) := by
      rw [show (M : ℤ) + (-k - 1) = ((M : ℤ) + k) + (-2 * k - 1) by ring,
        zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_mul]
      norm_num
    rw [this]; ring
  -- `φ` as a sum over `j′` of `4ζ^{j′²−kj′}P(j′−1)·I(j′)`
  have hphi : n75_e_phi ζ M k = 4 * ∑ j ∈ Icc 1 M, ζ ^ ((j : ℤ) ^ 2 - k * j) *
      qPochhammer (-ζ) ζ (j - 1) * -(ζ⁻¹ ^ j * n75_e_K ζ M (ζ⁻¹ ^ j)) := by
    unfold n75_e_phi
    congr 1
    rw [sum_product_right]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← n75_e_inner M ζ j, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show -((i : ℤ) * j) + (j : ℤ) ^ 2 - k * j = ((j : ℤ) ^ 2 - k * j) + -((i : ℤ) * j) by
      ring, zpow_add₀ hζ0]
    ring
  rw [hphi]
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by omega⟩
  rw [sum_Icc_succ_top (by omega)]
  -- the term `j′ = M`
  have hlast : ζ ^ (((L + 1 : ℕ) : ℤ) ^ 2 - k * (L + 1 : ℕ)) * qPochhammer (-ζ) ζ (L + 1 - 1) *
      -(ζ⁻¹ ^ (L + 1) * n75_e_K ζ (L + 1) (ζ⁻¹ ^ (L + 1))) =
      (-1) ^ (((L + 1 : ℕ) : ℤ) + k) * qPochhammer (-ζ) ζ (L + 1 - 1) *
        ∑ i ∈ range (L + 1), qPochhammer (-ζ) ζ i := by
    have hu : ζ⁻¹ ^ (L + 1) = -1 := by rw [inv_pow, hζM]; norm_num
    have hz : ζ ^ (((L + 1 : ℕ) : ℤ) ^ 2 - k * (L + 1 : ℕ)) = (-1) ^ (((L + 1 : ℕ) : ℤ) + k) := by
      rw [show ((L + 1 : ℕ) : ℤ) ^ 2 - k * (L + 1 : ℕ) = ((L + 1 : ℕ) : ℤ) * ((L + 1 : ℕ) - k) by
        ring, zpow_mul, zpow_natCast, hζM,
        show ((L + 1 : ℕ) : ℤ) - k = (((L + 1 : ℕ) : ℤ) + k) + (-2 * k) by ring,
        zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hu, hz]
    unfold n75_e_K
    simp only [neg_neg, one_pow, one_mul]
    ring
  -- the terms `j′ < M`
  have hmid : ∀ j ∈ Icc 1 L, ζ ^ ((j : ℤ) ^ 2 - k * j) * qPochhammer (-ζ) ζ (j - 1) *
      -(ζ⁻¹ ^ j * n75_e_K ζ (L + 1) (ζ⁻¹ ^ j)) = -(n75_e_c ζ k j * n75_e_R ζ (L + 1) j) := by
    intro j hj
    have hj' := mem_Icc.1 hj
    have h1 := hne j hj'.1 (by omega)
    refine mul_right_cancel₀ h1 ?_
    have hK := n75_e_K_inv hζ hM (k := j) (by omega)
    have hP : qPochhammer (-ζ) ζ j = qPochhammer (-ζ) ζ (j - 1) * (1 + ζ ^ j) := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, n75_e_poch_succ]
    have hz : ζ⁻¹ ^ j * ζ ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
    have hc : n75_e_c ζ k j * (1 + ζ ^ j) = (-1) ^ j * ζ ^ ((j : ℤ) ^ 2 - k * j) := by
      unfold n75_e_c; field_simp
    calc ζ ^ ((j : ℤ) ^ 2 - k * j) * qPochhammer (-ζ) ζ (j - 1) *
          -(ζ⁻¹ ^ j * n75_e_K ζ (L + 1) (ζ⁻¹ ^ j)) * (1 + ζ ^ j)
        = -(ζ ^ ((j : ℤ) ^ 2 - k * j) * ζ⁻¹ ^ j *
          (n75_e_K ζ (L + 1) (ζ⁻¹ ^ j) * qPochhammer (-ζ) ζ j)) := by rw [hP]; ring
      _ = _ := by rw [hK]; linear_combination (-(ζ ^ ((j : ℤ) ^ 2 - k * j) * (-1) ^ j *
            n75_e_R ζ (L + 1) j)) * hz + n75_e_R ζ (L + 1) j * hc
  rw [sum_congr rfl hmid, hlast]
  -- exchange the sums
  have hswap : ∑ j ∈ Icc 1 L, n75_e_c ζ k j * n75_e_R ζ (L + 1) j =
      ∑ i ∈ range (L + 1), (-1) ^ i * qPochhammer (-ζ) ζ i * ∑ n ∈ Icc 1 i, n75_e_c ζ k n := by
    unfold n75_e_R
    simp_rw [mul_sum]
    rw [sum_comm' (t' := range (L + 1)) (s' := fun i ↦ Icc 1 i)]
    · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun n _ ↦ by ring
    · intro j i
      simp only [mem_Icc, mem_Ico, mem_range]
      omega
  rw [sum_neg_distrib, hswap]
  unfold n75_e_Delta
  push_cast
  ring

/-! ### The single sum at negative indices (Lemma P183 (a) of v187 at even order) -/

/-- `c_n(e) = (−1)^n ζ^{n² + (e+1)n/2}/(1 + ζ^n)` for an integer `n`, `e = 2k + 1`. -/
def n75_e_cz (ζ : ℂ) (k n : ℤ) : ℂ := (-1) ^ n * ζ ^ (n ^ 2 + (k + 1) * n) / (1 + ζ ^ n)

/-- `a_{−1−i} = −2(−1)^i(−ζ; ζ)_i` from the recurrence `a_m(1 + ζ^m) = −a_{m−1}ζ^m`, `m ≤ 0`. -/
lemma n75_e_a_neg {ζ : ℂ} (hζ0 : ζ ≠ 0) {a : ℤ → ℂ} (ha0 : a 0 = 1)
    (ha : ∀ m : ℤ, m ≤ 0 → a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) (i : ℕ) :
    a (-1 - i) = -2 * (-1) ^ i * qPochhammer (-ζ) ζ i := by
  induction i with
  | zero =>
    have h := ha 0 le_rfl
    simp only [zpow_zero, ha0, zero_sub, mul_one] at h
    simp only [CharP.cast_eq_zero, sub_zero, pow_zero, mul_one, qPochhammer, range_zero,
      prod_empty]
    linear_combination h
  | succ i ih =>
    have h := ha (-1 - i) (by omega)
    have e1 : (-1 - ((i + 1 : ℕ) : ℤ)) = (-1 - (i : ℤ)) - 1 := by push_cast; ring
    have hz : ζ ^ (-1 - (i : ℤ)) * ζ ^ (i + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hζ0]; push_cast; ring_nf; exact zpow_zero ζ
    rw [e1, n75_e_poch_succ, pow_succ]
    rw [ih] at h
    have h' := congrArg (· * ζ ^ (i + 1)) h
    linear_combination h' + (2 * (-1) ^ i * qPochhammer (-ζ) ζ i - a (-1 - ↑i - 1)) * hz

/-- `c_{−n}(e) = c_n(−e)` for `n ≥ 1` with `1 + ζ^n ≠ 0`. -/
lemma n75_e_cz_neg {ζ : ℂ} (hζ0 : ζ ≠ 0) (k : ℤ) {n : ℕ} (hn : 1 + ζ ^ n ≠ 0) :
    n75_e_cz ζ k (-(n : ℤ)) = n75_e_c ζ k n := by
  unfold n75_e_cz n75_e_c
  have hzn : ζ ^ (-(n : ℤ)) * ζ ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
  have hd : 1 + ζ ^ (-(n : ℤ)) ≠ 0 := by
    intro h
    apply hn
    linear_combination ζ ^ n * h - hzn
  have hs : ((-1 : ℂ)) ^ (-(n : ℤ)) = (-1) ^ n := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have hA : ζ ^ ((n : ℤ) ^ 2 - k * n) = ζ ^ ((-(n : ℤ)) ^ 2 + (k + 1) * -(n : ℤ)) * ζ ^ n := by
    rw [← zpow_natCast, ← zpow_add₀ hζ0]; congr 1; ring
  rw [hs, div_eq_div_iff hd hn, hA]
  linear_combination -((-1) ^ n * ζ ^ ((-(n : ℤ)) ^ 2 + (k + 1) * -(n : ℤ))) * hzn

/-- `V_e^{(−1−i)} = −2Σ_{n=1}^{i} c_n(−e) = 1 − V_{−e}^{(i)}` for `i < M`, from the recurrence
`V^{(m)} − V^{(m−1)} = 2c_m(e)`, `−M < m ≤ 0`. -/
lemma n75_e_V_neg {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℤ)
    {V : ℤ → ℂ} (hV0 : V 0 = 1)
    (hV : ∀ m : ℤ, -(M : ℤ) < m → m ≤ 0 → V m - V (m - 1) = 2 * n75_e_cz ζ k m) {i : ℕ}
    (hi : i < M) : V (-1 - i) = -2 * ∑ n ∈ Icc 1 i, n75_e_c ζ k n := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  induction i with
  | zero =>
    have h := hV 0 (by omega) le_rfl
    simp only [n75_e_cz, zpow_zero, hV0] at h
    simp only [CharP.cast_eq_zero, sub_zero, Icc_self, Finset.Icc_eq_empty_of_lt one_pos,
      sum_empty, mul_zero]
    norm_num at h
    linear_combination h
  | succ i ih =>
    have ih' := ih (by omega)
    have h := hV (-1 - i) (by omega) (by omega)
    have hn : 1 + ζ ^ (i + 1) ≠ 0 := by
      intro h0
      have h2 : ζ ^ (2 * (i + 1)) = 1 := by
        rw [mul_comm, pow_mul, show ζ ^ (i + 1) = -1 by linear_combination h0]; norm_num
      have := Nat.le_of_dvd (by omega) ((hζ.pow_eq_one_iff_dvd _).1 h2)
      omega
    have e1 : (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : (-1 - ((i + 1 : ℕ) : ℤ)) = (-1 - (i : ℤ)) - 1 := by push_cast; ring
    rw [e1, n75_e_cz_neg hζ0 k hn, ← e1, ih'] at h
    rw [e2, sum_Icc_succ_top (by omega)]
    linear_combination -h

/-- **v187 Theorem 194, the form with the single sum**: with `a_m`, `V_e^{(m)}` continued below
`0` by their recurrences, `φ = −Σ_{−M≤m<0} a_m V_e^{(m)} + Δ_e`. -/
theorem n75_thm194_single {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℤ)
    {a V : ℤ → ℂ} (ha0 : a 0 = 1)
    (ha : ∀ m : ℤ, m ≤ 0 → a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) (hV0 : V 0 = 1)
    (hV : ∀ m : ℤ, -(M : ℤ) < m → m ≤ 0 → V m - V (m - 1) = 2 * n75_e_cz ζ k m) :
    n75_e_phi ζ M k = -∑ i ∈ range M, a (-1 - i) * V (-1 - i) + n75_e_Delta ζ M k := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  rw [(n75_e_thm194_core hζ hM k).1, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [n75_e_a_neg hζ0 ha0 ha i, n75_e_V_neg hζ hM k hV0 hV (mem_range.1 hi)]
  ring

/-- **v187 Theorem 194** (the roots of even order), at a primitive root of unity `ζ` of even order
`N = 2M`, `e = 2k + 1`, `P(i) = (−ζ; ζ)_i`, `Δ_e = 4(−1)^{M+(e−1)/2} P(M−1) Σ_{i<M} P(i)`:
(1) `φ = −Σ_{−M≤m<0} a_m V_e^{(m)} + Δ_e`, where `a_m`, `V_e^{(m)}` are continued below `0` by
their recurrences `a_m(1 + ζ^m) = −a_{m−1}ζ^m`, `V^{(m)} − V^{(m−1)} = 2c_m(e)`;
(2) the sum is `−2·Σ_{i<M} (−1)^i P(i)(V_{−e}^{(i)} − 1)
= −4·Σ_{i<M} (−1)^i P(i) Σ_{n=1}^{i} c_n(−e)`;
(3) `Δ_{−e} = −Δ_e`.

Scope: `φ(ζ)` is the finite double sum of Theorem 184 of v179 in the notation of v184
(`n75_e_phi`: exponent `Q♭(j, j′) = −jj′ + j′² − (e−1)j′/2`, sign `(−1)^j`, factor `4`); that it
is the radial limit of `f_e` is Theorem 184, which is not formalised for these functions here.
Hypotheses that differ: `a`, `V` are any functions satisfying the recurrences on the indices
used. Nothing else is left out.
[formalises: v187 Theorem 194 (given Theorem 184)] -/
theorem n75_thm194 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (k : ℤ) :
    (∀ a V : ℤ → ℂ, a 0 = 1 → (∀ m : ℤ, m ≤ 0 → a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) →
      V 0 = 1 → (∀ m : ℤ, -(M : ℤ) < m → m ≤ 0 → V m - V (m - 1) = 2 * n75_e_cz ζ k m) →
      n75_e_phi ζ M k = -∑ i ∈ range M, a (-1 - i) * V (-1 - i) + n75_e_Delta ζ M k) ∧
    n75_e_phi ζ M k = -4 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i *
      ∑ n ∈ Icc 1 i, n75_e_c ζ k n + n75_e_Delta ζ M k ∧
    n75_e_Delta ζ M (-k - 1) = -n75_e_Delta ζ M k :=
  ⟨fun _ _ ha0 ha hV0 hV ↦ n75_thm194_single hζ hM k ha0 ha hV0 hV,
    n75_e_thm194_core hζ hM k⟩

end MockTheta.N75
