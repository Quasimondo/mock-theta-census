module

public import MockTheta.N76BP300
public import MockTheta.N9P314
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# v284 Lemma P399 (a): exact bilateral interpolation

* `n77_aa1_T z q n = zⁿq^{n(n+1)/2}(−q; q)_n` for `n ∈ ℤ`, `(−q; q)_n = (−q; q)_∞/(−q^{n+1}; q)_∞`;
* `n77_aa1_f_int`: `f_r(j) = n77_aa1_T z q (jm + r)` for every `j ∈ ℤ`;
* `n77_aa1_T_negSucc`: `T(−1 − k) = z^{−1−k}q^{k²+k}/(2(−q; q)_k)`;
* `n77_aa1_hasSum_T`: `Σ_{n∈ℤ} T(n) = F(z; q) + (1/(2z))f₁(z; q)` for `|z| = 1`, `|q| < 1`;
* `n77_aa1_P399a`: the statement of the text.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.Z2 MockTheta.N76
  MockTheta.N9 QSeries.Analytic

/-- The bilateral term `zⁿq^{n(n+1)/2}(−q; q)_n`, `(−q; q)_n = (−q; q)_∞/(−q^{n+1}; q)_∞`. -/
def n77_aa1_T (z q : ℂ) (n : ℤ) : ℂ :=
  z ^ n * q ^ (n * (n + 1) / 2) * ((-q; q)_∞ / (-q ^ (n + 1); q)_∞)

/-- `1 + q^N ≠ 0` for `0 < |q| < 1`, `N ∈ ℤ`. -/
lemma n77_aa1_one_add_zpow_ne {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℤ) : 1 + q ^ N ≠ 0 := by
  intro h
  have h1 : ‖q ^ N‖ = 1 := by rw [show q ^ N = -1 by linear_combination h]; simp
  rw [norm_zpow] at h1
  have hp : 0 < ‖q‖ := norm_pos_iff.2 hq0
  obtain ⟨M, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · rw [zpow_natCast] at h1
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; norm_num at h
    · have : ‖q‖ ^ M < 1 := pow_lt_one₀ (norm_nonneg _) hq hM.ne'
      linarith
  · rw [zpow_neg, zpow_natCast] at h1
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; norm_num at h
    · have : ‖q‖ ^ M < 1 := pow_lt_one₀ (norm_nonneg _) hq hM.ne'
      have hpos : 0 < ‖q‖ ^ M := pow_pos hp M
      rw [inv_eq_one] at h1
      linarith

/-- `(−q^N; q)_∞ ≠ 0`. -/
lemma n77_aa1_poch_ne {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℤ) : (-q ^ N; q)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero _ hq fun i h ↦ by
    have : 1 + q ^ (N + i) = 0 := by
      rw [zpow_add₀ hq0, zpow_natCast]; linear_combination -h
    exact n77_aa1_one_add_zpow_ne hq0 hq _ this

/-- `(−q^N; q)_∞ = Π_{i<k}(1 + q^{N+i})·(−q^{N+k}; q)_∞`. -/
lemma n77_aa1_poch_shift {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℤ) (k : ℕ) :
    (-q ^ N; q)_∞ = (∏ i ∈ range k, (1 + q ^ (N + i))) * (-q ^ (N + k); q)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul _ hq k, qPochhammer]
  congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [zpow_add₀ hq0, zpow_natCast]; ring
  · congr 1; rw [zpow_add₀ hq0, zpow_natCast]; ring

/-- `T(n) = zⁿq^{n(n+1)/2}(−q; q)_n` with the finite `(−q; q)_n` for `n ∈ ℕ`. -/
theorem n77_aa1_T_nat {z q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    n77_aa1_T z q n = z ^ n * q ^ (n * (n + 1) / 2) * pochN q n := by
  have h := n77_aa1_poch_shift hq0 hq 1 n
  rw [zpow_one] at h
  rw [n77_aa1_T, h]
  have hne := n77_aa1_poch_ne hq0 hq (1 + n)
  rw [show ((n : ℤ) + 1) = 1 + n by ring, mul_div_assoc, div_self hne, mul_one, zpow_natCast]
  have he : ((n : ℤ) * (1 + n) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    rw [show ((n : ℤ) * (1 + n)) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring, Int.natCast_div]
    rfl
  rw [he, zpow_natCast, pochN]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [zpow_add₀ hq0, zpow_one, zpow_natCast]; ring

/-- `Π_{l≤k}(1 + q^{−l}) = 2q^{−k(k+1)/2}(−q; q)_k`. -/
lemma n77_aa1_prod_neg {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) :
    ∏ l ∈ range (k + 1), (1 + q ^ (-(l : ℤ))) = 2 * (q ^ (k * (k + 1) / 2))⁻¹ * (-q; q)_k := by
  induction k with
  | zero => simp [qPochhammer]; norm_num
  | succ k ih =>
    rw [prod_range_succ, ih]
    rw [show (-q; q)_(k + 1) = (-q; q)_k * (1 - -q * q ^ k) by
      simp only [qPochhammer, prod_range_succ]]
    rw [n9_tri_succ, pow_add, zpow_neg, zpow_natCast]
    field_simp
    ring

/-- `T(−1 − k) = z^{−1−k}q^{k²+k}/(2(−q; q)_k)`. -/
theorem n77_aa1_T_negSucc {z q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℕ) :
    n77_aa1_T z q (-((k + 1 : ℕ) : ℤ)) = z⁻¹ ^ (k + 1) * q ^ (k ^ 2 + k) / (2 * (-q; q)_k) := by
  have h := n77_aa1_poch_shift hq0 hq (-(k : ℤ)) (k + 1)
  rw [show -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 by push_cast; ring, zpow_one] at h
  have hne := n77_aa1_poch_ne hq0 hq 1
  rw [zpow_one] at hne
  have hR : ∏ i ∈ range (k + 1), (1 + q ^ (-(k : ℤ) + i)) =
      ∏ l ∈ range (k + 1), (1 + q ^ (-(l : ℤ))) := by
    rw [← prod_range_reflect (fun l : ℕ ↦ 1 + q ^ (-(l : ℤ))) (k + 1)]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    have e : k + 1 - 1 - i = k - i := by omega
    simp only [e]
    rw [Nat.cast_sub (by omega : i ≤ k)]
    ring_nf
  rw [hR, n77_aa1_prod_neg hq0] at h
  have hq2 : (q; q)_k = (q; q)_k := rfl
  have hpk : (-q; q)_k ≠ 0 := by
    rw [qPochhammer, prod_ne_zero_iff]
    intro i _
    have := n77_aa1_one_add_zpow_ne hq0 hq (i + 1)
    rw [zpow_add₀ hq0, zpow_natCast, zpow_one] at this
    intro h'; apply this; linear_combination h'
  rw [n77_aa1_T, show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring, h]
  have he : (-((k + 1 : ℕ) : ℤ) * -(k : ℤ) / 2) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
    rw [show (-((k + 1 : ℕ) : ℤ) * -(k : ℤ)) = ((k * (k + 1) : ℕ) : ℤ) by push_cast; ring,
      Int.natCast_div]
    rfl
  have hk2 : k ^ 2 + k = k * (k + 1) / 2 + k * (k + 1) / 2 := by
    have := Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self k); nlinarith
  rw [he, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, hk2, pow_add]
  have hq' : q ^ (k * (k + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
  field_simp
  ring

/-- The recursion of `T` in steps of `m`:
`T(n + m) = T(n)·z^m q^{mn + m(m+1)/2}Π_{i<m}(1 + q^{n+1+i})`. -/
theorem n77_aa1_T_add {z q : ℂ} (hz : z ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) (n : ℤ) :
    n77_aa1_T z q (n + m) = n77_aa1_T z q n * (z ^ m * q ^ ((m : ℤ) * n + m * (m + 1) / 2) *
      ∏ i ∈ range m, (1 + q ^ (n + 1 + i))) := by
  have h := n77_aa1_poch_shift hq0 hq (n + 1) m
  have hne1 := n77_aa1_poch_ne hq0 hq (n + 1)
  have hne2 := n77_aa1_poch_ne hq0 hq (n + 1 + m)
  have hexp : (n + m) * (n + m + 1) / 2 = n * (n + 1) / 2 + ((m : ℤ) * n + m * (m + 1) / 2) := by
    obtain ⟨a, ha⟩ := Int.even_mul_succ_self n
    obtain ⟨b, hb⟩ := Int.even_mul_succ_self (m : ℤ)
    have e : (n + m) * (n + m + 1) = n * (n + 1) + 2 * ((m : ℤ) * n) + m * (m + 1) := by ring
    rw [e, ha, hb]
    omega
  rw [n77_aa1_T, n77_aa1_T, hexp, zpow_add₀ hz, zpow_add₀ hq0, zpow_natCast,
    show n + m + 1 = n + 1 + m by ring, h]
  have hP : ∏ i ∈ range m, (1 + q ^ (n + 1 + i)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ n77_aa1_one_add_zpow_ne hq0 hq _
  field_simp

/-- `1 − u_ρ(j) = 1 + q^{jm + θ_ρ}` at integers `j`, `θ_ρ = ρ + mε_ρ`. -/
lemma n77_aa1_one_sub_u_int {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) (t : ℝ) (r ρ : ℕ)
    (j : ℤ) : 1 - z8_u m ζ t r ρ (j : ℂ) =
      1 + (ζ * cexp (-(t : ℂ))) ^ (j * m + ρ + m * (if ρ ≤ r then 1 else 0 : ℕ) : ℤ) := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hζ; exact zero_ne_one hζ
  set e : ℕ := if ρ ≤ r then 1 else 0 with he
  have hN : (j * m + ρ + m * e : ℤ) = ρ + m * (j + e) := by ring
  rw [mul_zpow, hN, zpow_add₀ hζ0, zpow_mul, zpow_natCast, zpow_natCast, hζ, one_zpow, mul_one,
    ← Complex.exp_int_mul]
  have hz : cexp (-((z8_th m r ρ : ℂ) * t)) * cexp (-((m : ℂ) * t * (j : ℂ))) =
      cexp (((ρ + m * (j + e) : ℤ) : ℂ) * -(t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    rw [z8_th, z8_eps, he]
    split_ifs <;> push_cast <;> ring
  rw [z8_u]
  linear_combination ζ ^ ρ * hz

/-- The block product: `Π_{ρ=1}^{m}(1 − u_ρ(j)) = Π_{i<m}(1 + q^{n+1+i})`, `n = jm + r`. -/
theorem n77_aa1_prod_u_int {m : ℕ} {ζ : ℂ} (hζ : ζ ^ m = 1) (t : ℝ) {r : ℕ} (hr : r < m)
    (j : ℤ) : ∏ ρ ∈ range m, (1 - z8_u m ζ t r (ρ + 1) (j : ℂ)) =
      ∏ i ∈ range m, (1 + (ζ * cexp (-(t : ℂ))) ^ (j * m + r + 1 + i)) := by
  set q := ζ * cexp (-(t : ℂ))
  have hm : m = r + (m - r) := by omega
  have hm' : m = (m - r) + r := by omega
  have sp1 : ∀ g : ℕ → ℂ, ∏ i ∈ range m, g i =
      (∏ i ∈ range r, g i) * ∏ i ∈ range (m - r), g (r + i) := fun g ↦ by
    rw [← prod_range_add, ← hm]
  have sp2 : ∀ g : ℕ → ℂ, ∏ i ∈ range m, g i =
      (∏ i ∈ range (m - r), g i) * ∏ i ∈ range r, g (m - r + i) := fun g ↦ by
    rw [← prod_range_add, ← hm']
  rw [sp1, sp2, mul_comm]
  simp only [n77_aa1_one_sub_u_int (show 0 < m by omega) hζ]
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [ite_eq_right (by omega)]
    congr 2; push_cast; ring
  · refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [ite_eq_left (by omega)]
    congr 2; push_cast [Nat.cast_sub hr.le]; ring

/-- The recursion of `f_r` in steps of `1`:
`f_r(x + 1) = f_r(x)·e^{2πiα}e^{−tm(2(mx + r) + m + 1)/2}Π_ρ(1 − u_ρ(x))` when `u_ρ(x) ≠ 1`. -/
theorem n77_aa1_f_succ {m : ℕ} (hm : 0 < m) {ζ : ℂ} {t : ℝ} (ht : 0 < t) (z : ℂ) (α : ℝ)
    (r : ℕ) (x : ℂ) (hu : ∀ ρ ∈ range m, 1 - z8_u m ζ t r (ρ + 1) x ≠ 0) :
    n76_f m ζ t z α r (x + 1) = n76_f m ζ t z α r x * (cexp (2 * π * I * α) *
      cexp (-((t : ℂ) * (m * (2 * (m * x + r) + m + 1))) / 2) *
      ∏ ρ ∈ range m, (1 - z8_u m ζ t r (ρ + 1) x)) := by
  have hQ := z8_norm_Q hm ht
  have hstep : ∀ ρ, z8_u m ζ t r (ρ + 1) (x + 1) = z8_u m ζ t r (ρ + 1) x * z8_Q m t := by
    intro ρ; simp only [z8_u, z8_Q]
    rw [show -((m : ℂ) * t * (x + 1)) = -((m : ℂ) * t * x) + -((m : ℂ) * t) by ring,
      Complex.exp_add]
    ring
  have hfac : ∀ ρ ∈ range m, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) /
      qPochhammerInf (z8_u m ζ t r (ρ + 1) (x + 1)) (z8_Q m t) =
      qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) /
        qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t) *
          (1 - z8_u m ζ t r (ρ + 1) x) := by
    intro ρ hρ
    rw [qPochhammerInf_eq_one_sub_mul (z8_u m ζ t r (ρ + 1) x) hQ, ← hstep]
    have := hu ρ hρ
    rcases eq_or_ne (qPochhammerInf (z8_u m ζ t r (ρ + 1) (x + 1)) (z8_Q m t)) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold n76_f z8_f
  rw [prod_congr rfl hfac, prod_mul_distrib]
  have e1 : cexp (2 * π * I * α * (x + 1)) = cexp (2 * π * I * α * x) * cexp (2 * π * I * α) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-((t : ℂ) * ((m * (x + 1) + r) * (m * (x + 1) + r + 1))) / 2) =
      cexp (-((t : ℂ) * ((m * x + r) * (m * x + r + 1))) / 2) *
        cexp (-((t : ℂ) * (m * (2 * (m * x + r) + m + 1))) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e1, e2]
  ring

/-- **Exact bilateral interpolation**: `f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n`, `n = jm + r`, for every
`j ∈ ℤ`. -/
theorem n77_aa1_f_int {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z ≠ 0) {α : ℝ} (hzm : z ^ m = cexp (2 * π * I * α)) {r : ℕ} (hr : r < m)
    (j : ℤ) : n76_f m ζ t z α r j = n77_aa1_T z (ζ * cexp (-(t : ℂ))) (j * m + r) := by
  have hm := hodd.pos
  set q := ζ * cexp (-(t : ℂ)) with hqd
  have hζ1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  have hq0 : q ≠ 0 := by
    rw [hqd]; refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hq : ‖q‖ < 1 := by
    rw [hqd, norm_mul, hζ1, one_mul, Complex.norm_exp, Real.exp_lt_one_iff]; simp [ht]
  -- the case `j ≥ 0`
  have hnat : ∀ k : ℕ, n76_f m ζ t z α r (k : ℤ) = n77_aa1_T z q ((k : ℤ) * m + r) := by
    intro k
    have h1 := n76_P300a_nat hodd hζ ht hzm hr k
    have e : ((k : ℤ) * m + r) = ((k * m + r : ℕ) : ℤ) := by push_cast; ring
    rw [e, n77_aa1_T_nat hq0 hq]
    simpa using h1
  -- the downward step
  have hstep : ∀ x : ℤ, n76_f m ζ t z α r ((x + 1 : ℤ) : ℂ) = n77_aa1_T z q ((x + 1) * m + r) →
      n76_f m ζ t z α r (x : ℂ) = n77_aa1_T z q (x * m + r) := by
    intro x hx
    have hu : ∀ ρ ∈ range m, 1 - z8_u m ζ t r (ρ + 1) (x : ℂ) ≠ 0 := fun ρ _ ↦ by
      rw [n77_aa1_one_sub_u_int hm hζ]; exact n77_aa1_one_add_zpow_ne hq0 hq _
    have hf := n77_aa1_f_succ hm ht z α r (x : ℂ) hu
    have hT := n77_aa1_T_add hz hq0 hq m (x * m + r)
    rw [show ((x + 1 : ℤ) : ℂ) = (x : ℂ) + 1 by push_cast; ring] at hx
    rw [show (x + 1) * m + r = x * m + r + m by ring] at hx
    rw [hx, hT] at hf
    -- the two ratios agree
    have hR : cexp (2 * π * I * α) * cexp (-((t : ℂ) * (m * (2 * (m * (x : ℂ) + r) + m + 1))) / 2) *
        ∏ ρ ∈ range m, (1 - z8_u m ζ t r (ρ + 1) (x : ℂ)) =
        z ^ m * q ^ ((m : ℤ) * (x * m + r) + m * (m + 1) / 2) *
          ∏ i ∈ range m, (1 + q ^ (x * m + r + 1 + i)) := by
      rw [n77_aa1_prod_u_int hζ t hr x, ← hzm]
      congr 2
      obtain ⟨c, hc⟩ := hodd
      have hmm : ((m : ℤ) * (m + 1) / 2) = m * (c + 1) := by
        rw [hc]; push_cast
        rw [show ((2 * (c : ℤ) + 1) * (2 * c + 1 + 1)) = 2 * ((2 * c + 1) * (c + 1)) by ring]
        omega
      have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
      rw [hmm, hqd, mul_zpow, show (m : ℤ) * (x * m + r) + m * (c + 1) =
        (m : ℤ) * (x * m + r + (c + 1)) by ring, zpow_mul, zpow_natCast, hζ, one_zpow, one_mul,
        ← Complex.exp_int_mul]
      congr 1
      rw [hc]; push_cast; ring
    have hne : z ^ m * q ^ ((m : ℤ) * (x * m + r) + m * (m + 1) / 2) *
        ∏ i ∈ range m, (1 + q ^ (x * m + r + 1 + i)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz) (zpow_ne_zero _ hq0))
        (prod_ne_zero_iff.2 fun i _ ↦ n77_aa1_one_add_zpow_ne hq0 hq _)
    rw [hR] at hf
    exact (mul_right_cancel₀ hne hf).symm
  -- downward induction
  have hneg : ∀ k : ℕ, n76_f m ζ t z α r ((-(k : ℤ) : ℤ) : ℂ) =
      n77_aa1_T z q (-(k : ℤ) * m + r) := by
    intro k
    induction k with
    | zero => simpa using hnat 0
    | succ k ih =>
      refine hstep _ ?_
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring]
      exact ih
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · exact hnat k
  · exact hneg k

/-- `(j, r) ↦ jm + r` is a bijection `ℤ × Fin m → ℤ` for `m > 0`. -/
lemma n77_aa1_blocks_bij {m : ℕ} (hm : 0 < m) :
    Function.Bijective fun p : ℤ × Fin m ↦ p.1 * m + (p.2 : ℕ) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hmod : ∀ (j : ℤ) (r : Fin m), (j * m + (r : ℕ)) % (m : ℤ) = (r : ℕ) := fun j r ↦ by
    rw [add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)
  refine ⟨fun ⟨j, r⟩ ⟨j', r'⟩ h ↦ ?_, fun n ↦ ?_⟩
  · simp only at h
    have hr : (r : ℕ) = (r' : ℕ) := by
      have := congrArg (· % (m : ℤ)) h
      simp only [hmod] at this
      exact_mod_cast this
    have hr' : r = r' := Fin.ext hr
    subst hr'
    have : j * m = j' * m := by linarith
    have hj := mul_right_cancel₀ hm'.ne' this
    rw [hj]
  · refine ⟨(n / m, ⟨(n % m).toNat, ?_⟩), ?_⟩
    · have h1 := Int.emod_lt_of_pos n hm'
      have h2 := Int.emod_nonneg n hm'.ne'
      omega
    · simp only
      have h2 := Int.emod_nonneg n hm'.ne'
      rw [Int.toNat_of_nonneg h2, mul_comm]
      exact Int.mul_ediv_add_emod n m

/-- Summation in blocks of `m` over `ℤ`. -/
theorem n77_aa1_hasSum_blocks {m : ℕ} (hm : 0 < m) {T : ℤ → ℂ} {S : ℂ} (h : HasSum T S) :
    HasSum (fun j : ℤ ↦ ∑ r ∈ range m, T (j * m + r)) S := by
  set e := Equiv.ofBijective _ (n77_aa1_blocks_bij hm)
  have h1 := e.hasSum_iff.mpr h
  refine h1.prod_fiberwise fun j ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ T (j * m + r))]
  exact hasSum_fintype _

/-- `|(−q; q)_k| ≥ (|q|; |q|)_∞`. -/
lemma n77_aa1_norm_poch_ge {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖(-q; q)_k‖ := by
  refine (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq k).trans ?_
  rw [qPochhammer, qPochhammer, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ‖q‖ * ‖q‖ ^ i < 1 := by
      have := pow_le_one₀ (n := i) (norm_nonneg q) hq.le
      nlinarith [norm_nonneg q, pow_nonneg (norm_nonneg q) i]
    linarith
  · calc 1 - ‖q‖ * ‖q‖ ^ i = ‖(1 : ℂ)‖ - ‖-q * q ^ i‖ := by
          rw [norm_one, norm_mul, norm_neg, norm_pow]
      _ ≤ ‖(1 : ℂ) - -q * q ^ i‖ := norm_sub_norm_le _ _

/-- `Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(−q; q)_n = F(z; q) + (1/(2z))f₁(z; q)` for `|z| = 1`, `0 < |q| < 1`. -/
theorem n77_aa1_hasSum_T {z q : ℂ} (hz : ‖z‖ = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (n77_aa1_T z q) (Fz z q + 1 / (2 * z) * n9_f1z z q) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; exact zero_ne_one hz
  -- the part `n ≥ 0`
  have hs0 := z8_summable_terms hq
  have hs : Summable fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n := by
    refine Summable.of_norm_bounded (summable_norm_iff.2 hs0) fun n ↦ ?_
    rw [mul_assoc, norm_mul, norm_pow, hz, one_pow, one_mul]
  have h1 : HasSum (fun n : ℕ ↦ n77_aa1_T z q n) (Fz z q) := by
    rw [Fz]
    refine (hs.hasSum).congr_fun fun n ↦ ?_
    rw [n77_aa1_T_nat hq0 hq]
  -- the part `n < 0`
  have hc := qPochhammerInf_norm_pos hq
  have hs1 : Summable fun k : ℕ ↦ z⁻¹ ^ k * q ^ (k ^ 2 + k) / (-q; q)_k := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (qPochhammerInf ‖q‖ ‖q‖)⁻¹)
      fun k ↦ ?_
    have hk := n77_aa1_norm_poch_ge hq k
    rw [norm_div, norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul, norm_pow,
      div_le_iff₀ (hc.trans_le hk)]
    have : ‖q‖ ^ (k ^ 2 + k) ≤ ‖q‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖q‖ ^ (k ^ 2 + k) ≤ ‖q‖ ^ k := this
      _ = (qPochhammerInf ‖q‖ ‖q‖)⁻¹ * ‖q‖ ^ k * qPochhammerInf ‖q‖ ‖q‖ := by
          field_simp
      _ ≤ _ := by gcongr
  have h2 : HasSum (fun k : ℕ ↦ n77_aa1_T z q (-((k + 1 : ℕ) : ℤ))) (1 / (2 * z) * n9_f1z z q) := by
    rw [n9_f1z]
    refine (hs1.hasSum.mul_left (1 / (2 * z))).congr_fun fun k ↦ ?_
    rw [n77_aa1_T_negSucc hq0 hq, pow_succ]
    field_simp
  have h2' : HasSum (fun k : ℕ ↦ n77_aa1_T z q (-((k : ℤ) + 1))) (1 / (2 * z) * n9_f1z z q) := by
    refine h2.congr_fun fun k ↦ ?_; push_cast; rfl
  exact HasSum.of_nat_of_neg_add_one h1 h2'

/-- **Lemma P399 (a)** of v284 (exact bilateral interpolation). For odd `m`, `ζ^m = 1`, `t > 0`,
`q = ζe^{−t}`, `|z| = 1`, `z^m = e^{2πiα}` and `0 ≤ r < m`: `f_r` is holomorphic on the strip
`|Im x| < π/T`, and for every `j ∈ ℤ`, `n = jm + r`:
`f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n = zⁿq^{n(n+1)/2}(−q; q)_∞/(−q^{n+1}; q)_∞`; for `n = −1 − k`,
`(−q; q)_{−1−k}` gives `zⁿq^{n(n+1)/2}(−q; q)_n = z^{−1−k}q^{k²+k}/(2(−q; q)_k)`; and
`B(z; q) = F(z; q) + (1/(2z))f₁(z; q) = Σ_{j∈ℤ} Σ_{r<m} f_r(j)`.

Scope: `f_r` is `n76_f` of v231 Lemma P300, the bilateral term is `n77_aa1_T` (integer powers
`zpow`); `ζ` is any `m`-th root of unity (the text: `e^{2πih/m}`, `gcd(h, m) = 1`); the sum over
`ℤ` is a `HasSum` with the inner sum over `r` finite.
[formalises: v284 Lemma P399 (a)] -/
theorem n77_aa1_P399a {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : ‖z‖ = 1) {α : ℝ} (hzm : z ^ m = cexp (2 * π * I * α)) :
    (∀ r, r < m → AnalyticOnNhd ℂ (n76_f m ζ t z α r) (n76_strip m t) ∧
      ∀ j : ℤ, n76_f m ζ t z α r j = n77_aa1_T z (ζ * cexp (-(t : ℂ))) (j * m + r)) ∧
    (∀ k : ℕ, n77_aa1_T z (ζ * cexp (-(t : ℂ))) (-((k + 1 : ℕ) : ℤ)) =
      z⁻¹ ^ (k + 1) * (ζ * cexp (-(t : ℂ))) ^ (k ^ 2 + k) /
        (2 * (-(ζ * cexp (-(t : ℂ))); ζ * cexp (-(t : ℂ)))_k)) ∧
    HasSum (fun j : ℤ ↦ ∑ r ∈ range m, n76_f m ζ t z α r j)
      (Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))) := by
  have hm := hodd.pos
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hζ1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  have hq0 : ζ * cexp (-(t : ℂ)) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
  have hq : ‖ζ * cexp (-(t : ℂ))‖ < 1 := z8_norm_q hm hζ ht
  refine ⟨fun r hr ↦ ⟨n76_P300a_analytic hodd hζ ht z α r,
    n77_aa1_f_int hodd hζ ht hz0 hzm hr⟩, fun k ↦ n77_aa1_T_negSucc hq0 hq k, ?_⟩
  refine (n77_aa1_hasSum_blocks hm (n77_aa1_hasSum_T hz hq0 hq)).congr_fun fun j ↦ ?_
  refine sum_congr rfl fun r hr ↦ ?_
  exact n77_aa1_f_int hodd hζ ht hz0 hzm (mem_range.1 hr) j

end MockTheta.N77
