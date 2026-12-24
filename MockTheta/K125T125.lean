module

public import MockTheta.Theorem111
public import QSeries.Identities.Pade
import Mathlib.Tactic

/-!
# Theorem 125 (v125): the collapse of the triple sums for `k = 3`

In `K((r))`, `r = pp`, `Q = r²` (`kf_q`), for a sequence `u` (`u κ` standing for `u_{−κ}`) with
`v(u κ) ≤ 1`. The rule of v101 §1 for `k = 3` (Step 1 of the proof):
`R_{3,ℓ} = Σ_{0≤n₁≤m} Q^{e₀}[m − n₁ + c₁; c₁]/(Q)_c·Σ_{j=0}^{c} (−1)ʲ[c; j]·`
`Q^{j(j−1)/2+(1−m)j}u_{j−c}`,
`c₁ = 2n₁ + χ₁`, `c = 2n₁ + 2m + χ`, `e₀ = −(n₁² + n₁) − (m² + m) − (m − n₁)c₁ + mc`.
The rule for `F₃` (Step 5) is `kf_R3`. The six formulas (`ℓ = 1, 2, 3`, `F₁` and `F₃`) are
`theorem125`; `K125Even` restates them with the true even part.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K125

open MockTheta.Theorem31 MockTheta.V104 MockTheta.PropN

variable {K : Type*} [Field K]

/-- `Q = r²`. -/
noncomputable def kf_q : K⸨X⸩ := (pp : K⸨X⸩) ^ 2

lemma kf_v_q : Valued.v (kf_q : K⸨X⸩) = exp (-2) := by
  rw [kf_q, Theorem31.v_pp_pow]; rfl

lemma kf_v_q_lt : Valued.v (kf_q : K⸨X⸩) < 1 := by
  rw [kf_v_q, ← exp_zero, exp_lt_exp]; norm_num

lemma kf_v_poch (n : ℕ) : Valued.v ((kf_q : K⸨X⸩); kf_q)_n = 1 :=
  v_qPoch kf_v_q_lt kf_v_q_lt.le n

lemma kf_poch_ne (n : ℕ) : ((kf_q : K⸨X⸩); kf_q)_n ≠ 0 :=
  qPoch_ne_zero' kf_v_q_lt kf_v_q_lt.le n

lemma kf_v_qChoose (n k : ℕ) : Valued.v (qChoose (kf_q : K⸨X⸩) n k) ≤ 1 := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [qChoose_succ_succ]
      exact Valuation.map_add_le _ (ih k) (by
        rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one' kf_v_q_lt.le _) (ih _))

variable (u : ℕ → K⸨X⸩)

/-- The exponent of `r` in the term `(j, n₁, m)` of `R_{3,ℓ}`: `2e₀ + j(j−1) + 2(1−m)j`. -/
def kf_E (χ₁ χ₂ : ℕ) (j n₁ m : ℕ) : ℤ :=
  2 * (-((n₁ : ℤ) ^ 2 + n₁) - ((m : ℤ) ^ 2 + m) - ((m : ℤ) - n₁) * (2 * n₁ + χ₁) +
    (m : ℤ) * (2 * n₁ + 2 * m + χ₁ + χ₂)) + (j : ℤ) * (j - 1) + 2 * (1 - (m : ℤ)) * j

/-- The term `(j, n₁, m)` of `R_{3,ℓ}` (`χ₁ = [ℓ > 1]`, `χ₂ = [ℓ > 2]`). -/
noncomputable def kf_T (χ₁ χ₂ : ℕ) (j n₁ m : ℕ) : K⸨X⸩ :=
  qChoose (kf_q : K⸨X⸩) (m - n₁ + (2 * n₁ + χ₁)) (2 * n₁ + χ₁) /
    (kf_q; kf_q)_(2 * n₁ + 2 * m + χ₁ + χ₂) *
    ((-1) ^ j * qChoose kf_q (2 * n₁ + 2 * m + χ₁ + χ₂) j * (pp : K⸨X⸩) ^ kf_E χ₁ χ₂ j n₁ m *
      u (2 * n₁ + 2 * m + χ₁ + χ₂ - j))

/-- `R_{3,ℓ}` of v101 §1 (Step 1 of the proof of Theorem 125), `m = n₁ + d`. -/
noncomputable def kf_R (χ₁ χ₂ : ℕ) : K⸨X⸩ :=
  ∑' p : ℕ × ℕ, ∑ j ∈ range (2 * p.1 + 2 * (p.1 + p.2) + χ₁ + χ₂ + 1),
    kf_T u χ₁ χ₂ j p.1 (p.1 + p.2)

variable {u}

lemma kf_v_T (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ j n₁ m : ℕ) :
    Valued.v (kf_T u χ₁ χ₂ j n₁ m) ≤ exp (-kf_E χ₁ χ₂ j n₁ m) := by
  rw [kf_T, map_mul, map_div₀, kf_v_poch, div_one, map_mul, map_mul, map_mul, map_pow,
    Valuation.map_neg, map_one, one_pow, one_mul, V61.v_pp_zpow]
  calc _ ≤ 1 * (1 * exp (-kf_E χ₁ χ₂ j n₁ m) * 1) := by
        gcongr
        · exact kf_v_qChoose _ _
        · exact kf_v_qChoose _ _
        · exact hu _
    _ = _ := by rw [one_mul, one_mul, mul_one]

lemma kf_E_ge (χ₁ χ₂ j n₁ d : ℕ) :
    ((n₁ + d + j : ℕ) : ℤ) ≤ kf_E χ₁ χ₂ j n₁ (n₁ + d) + 6 := by
  unfold kf_E
  push_cast
  nlinarith [sq_nonneg ((n₁ : ℤ) + d - j), sq_nonneg (2 * (n₁ : ℤ) - 1),
    sq_nonneg (2 * ((n₁ : ℤ) + d) - 3), (Nat.cast_nonneg χ₁ : (0 : ℤ) ≤ χ₁),
    (Nat.cast_nonneg χ₂ : (0 : ℤ) ≤ χ₂), (Nat.cast_nonneg n₁ : (0 : ℤ) ≤ n₁),
    (Nat.cast_nonneg d : (0 : ℤ) ≤ d), mul_nonneg (Nat.cast_nonneg χ₁ : (0 : ℤ) ≤ χ₁)
      (Nat.cast_nonneg n₁ : (0 : ℤ) ≤ n₁),
    mul_nonneg (Nat.cast_nonneg χ₂ : (0 : ℤ) ≤ χ₂) (by positivity : (0 : ℤ) ≤ (n₁ : ℤ) + d)]

/-- The terms as a family over `(j, (n₁, d))`. -/
noncomputable def kf_T3 (χ₁ χ₂ : ℕ) (x : ℕ × ℕ × ℕ) : K⸨X⸩ :=
  kf_T u χ₁ χ₂ x.1 x.2.1 (x.2.1 + x.2.2)

lemma kf_summable_T3 (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ : ℕ) :
    Summable (kf_T3 (u := u) χ₁ χ₂) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℕ × ℕ | kf_E χ₁ χ₂ x.1 x.2.1 (x.2.1 + x.2.2) < D}.Finite := by
    refine ((Set.finite_Iio (D + 6).toNat).prod ((Set.finite_Iio (D + 6).toNat).prod
      (Set.finite_Iio (D + 6).toNat))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    have := kf_E_ge χ₁ χ₂ x.1 x.2.1 x.2.2
    simp only [Set.mem_prod, Set.mem_Iio]
    push_cast at this
    omega
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
  calc _ ≤ exp (-kf_E χ₁ χ₂ x.1 x.2.1 (x.2.1 + x.2.2)) := kf_v_T hu _ _ _ _ _
    _ ≤ exp (-D) := by rw [exp_le_exp]; omega

/-! ## The sum over `d` -/

/-- The part of one parity: `2·Σ_{d ≡ M} c_d = Σ_d c_d + (−1)^M·Σ_d (−1)^d c_d`. -/
lemma kf_parity (c : ℕ → K⸨X⸩) (M : ℕ) :
    2 * ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then c d else 0) =
      ∑ d ∈ range (M + 1), c d + (-1) ^ M * ∑ d ∈ range (M + 1), (-1) ^ d * c d := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd := mem_range.1 hd
  have e : (-1 : K⸨X⸩) ^ M * ((-1) ^ d * c d) = (-1) ^ (M - d) * c d := by
    rw [← mul_assoc, ← pow_add, show M + d = (M - d) + 2 * d by omega, pow_add, pow_mul]
    simp
  rw [e]
  rcases Nat.even_or_odd (M - d) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [ite_eq_left (by omega), hk, ← two_mul, pow_mul]; simp; ring
  · rw [ite_eq_right (by omega), hk, pow_add, pow_mul]; simp

/-- The finite `q`-binomial theorem: `Σ_d Q^{d(d−1)/2}[M; d]z^d = (−z; Q)_M`. -/
lemma kf_rothe (z : K⸨X⸩) (M : ℕ) :
    ∑ d ∈ range (M + 1), kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) M d * z ^ d =
      ∏ k ∈ range M, (1 + z * kf_q ^ k) := by
  have h := QSeries.Identities.rothe_homogeneous (kf_q : K⸨X⸩) 1 M (-z)
  rw [show (∏ k ∈ range M, (1 + z * kf_q ^ k)) = ∏ i ∈ range M, (1 - kf_q ^ i * -z) from
    prod_congr rfl fun _ _ ↦ by ring, h]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [one_pow, mul_one, neg_pow]
  ring_nf
  rw [mul_comm d 2, pow_mul, neg_one_sq, one_pow, mul_one]

lemma kf_prod_odd (t : ℕ) : ∏ k ∈ range t, (pp : K⸨X⸩) ^ (-(2 * (k : ℤ) + 1)) =
    pp ^ (-((t : ℤ) ^ 2)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, ih, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring

/-- `Π_{k<t}(1 + ε·r^{2k+1−2t}) = ε^t·r^{−t²}·Π_{k<t}(1 + ε·r^{2k+1})` for `ε² = 1`. -/
lemma kf_prod_refl (ε : K⸨X⸩) (hε : ε ^ 2 = 1) (t : ℕ) :
    ∏ k ∈ range t, (1 + ε * (pp : K⸨X⸩) ^ (2 * (k : ℤ) + 1 - 2 * t)) =
      ε ^ t * pp ^ (-((t : ℤ) ^ 2)) * ∏ k ∈ range t, (1 + ε * (pp : K⸨X⸩) ^ (2 * k + 1)) := by
  rw [← prod_range_reflect, ← kf_prod_odd, mul_assoc, ← prod_mul_distrib,
    show ε ^ t = ∏ _k ∈ range t, ε by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk := mem_range.1 hk
  have e1 : 2 * ((t - 1 - k : ℕ) : ℤ) + 1 - 2 * t = -(2 * (k : ℤ) + 1) := by
    push_cast [show k ≤ t - 1 by omega, show 1 ≤ t by omega]; ring
  rw [e1, zpow_neg, ← zpow_natCast, show (((2 * k + 1 : ℕ)) : ℤ) = 2 * k + 1 by push_cast; ring]
  have hp : (pp : K⸨X⸩) ^ (2 * (k : ℤ) + 1) ≠ 0 := zpow_ne_zero _ pp_ne_zero
  field_simp
  linear_combination (-(pp : K⸨X⸩) ^ (2 * (k : ℤ) + 1)) * hε

/-! ## `ℓ = 1`, even `j = 2t` -/

lemma kf_qChoose_ne (n k : ℕ) (h : k ≤ n) : qChoose (kf_q : K⸨X⸩) n k ≠ 0 := fun h0 ↦ by
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (kf_q : K⸨X⸩)) h
  rw [h0, zero_mul, zero_mul] at hP
  exact kf_poch_ne n hP.symm

/-- The term with `j = 2t`, `M = 2n₁ + d = t + i` (`ℓ = 1`). -/
lemma kf_even_term (t i n₁ d : ℕ) (h : 2 * n₁ + d = t + i) :
    kf_T u 0 0 (2 * t) n₁ (n₁ + d) = (pp : K⸨X⸩) ^ (3 * (t : ℤ) ^ 2 + (i : ℤ) ^ 2 - 2 * i) /
      ((kf_q; kf_q)_(2 * t) * (kf_q; kf_q)_(2 * i)) * u (2 * i) *
      ((pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - 2 * d * t) * qChoose kf_q (t + i) d) := by
  unfold kf_T
  have hE : kf_E 0 0 (2 * t) n₁ (n₁ + d) =
      (3 * (t : ℤ) ^ 2 + (i : ℤ) ^ 2 - 2 * i) + ((d : ℤ) ^ 2 - 2 * d * t) := by
    unfold kf_E
    have hi : (i : ℤ) = 2 * n₁ + d - t := by omega
    rw [hi]; push_cast; ring
  rw [show n₁ + d - n₁ + (2 * n₁ + 0) = t + i by omega,
    show 2 * n₁ + 2 * (n₁ + d) + 0 + 0 = 2 * t + 2 * i by omega,
    show 2 * t + 2 * i - 2 * t = 2 * i by omega, show 2 * n₁ + 0 = t + i - d by omega,
    qChoose_symm (by omega), hE, zpow_add₀ pp_ne_zero, pow_mul, neg_one_sq, one_pow, one_mul]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (kf_q : K⸨X⸩))
    (show 2 * t ≤ 2 * t + 2 * i by omega)
  rw [show 2 * t + 2 * i - 2 * t = 2 * i by omega] at hP
  rw [← hP]
  have h1 := kf_poch_ne (K := K) (2 * t)
  have h2 := kf_poch_ne (K := K) (2 * i)
  have h3 := kf_qChoose_ne (K := K) (2 * t + 2 * i) (2 * t) (by omega)
  field_simp

/-- `(−ε·r; Q)_n = Π_{k<n}(1 + ε·r^{2k+1})`. -/
noncomputable def kf_P (ε : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  ∏ k ∈ range n, (1 + ε * (pp : K⸨X⸩) ^ (2 * k + 1))

lemma kf_q_pow (n : ℕ) : (kf_q : K⸨X⸩) ^ n = pp ^ (2 * (n : ℤ)) := by
  rw [kf_q, ← pow_mul, ← zpow_natCast]; push_cast; ring_nf

lemma kf_prod_split (ε : K⸨X⸩) (hε : ε ^ 2 = 1) (t i : ℕ) :
    ∏ k ∈ range (t + i), (1 + ε * (pp : K⸨X⸩) ^ (1 - 2 * (t : ℤ)) * kf_q ^ k) =
      ε ^ t * pp ^ (-((t : ℤ) ^ 2)) * kf_P ε t * kf_P ε i := by
  rw [prod_range_add, kf_P, kf_P, ← kf_prod_refl ε hε t]
  congr 1
  · refine prod_congr rfl fun k _ ↦ ?_
    rw [kf_q_pow, mul_assoc, ← zpow_add₀ pp_ne_zero]; congr 3; ring
  · refine prod_congr rfl fun k _ ↦ ?_
    rw [kf_q_pow, mul_assoc, ← zpow_add₀ pp_ne_zero, ← zpow_natCast]; congr 3; push_cast; ring

lemma kf_even_dsum (t i : ℕ) :
    2 * ∑ d ∈ range (t + i + 1), (if (t + i - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - 2 * d * t) * qChoose kf_q (t + i) d else 0) =
      pp ^ (-((t : ℤ) ^ 2)) * (kf_P 1 t * kf_P 1 i + (-1) ^ i * (kf_P (-1) t * kf_P (-1) i)) := by
  have hc : ∀ d : ℕ, (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - 2 * d * t) * qChoose kf_q (t + i) d =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (t + i) d * (pp ^ (1 - 2 * (t : ℤ))) ^ d := by
    intro d
    rw [kf_q_pow, ← zpow_natCast, ← zpow_mul, mul_right_comm (pp ^ (2 * _ : ℤ)),
      ← zpow_add₀ pp_ne_zero]
    congr 2
    have := two_choose d
    linarith
  simp_rw [hc]
  rw [kf_parity]
  have hm : ∀ d : ℕ, (-1 : K⸨X⸩) ^ d * (kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (t + i) d *
      (pp ^ (1 - 2 * (t : ℤ))) ^ d) =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (t + i) d * (-(pp ^ (1 - 2 * (t : ℤ)))) ^ d :=
    fun d ↦ by rw [neg_pow]; ring
  simp_rw [hm]
  rw [kf_rothe, kf_rothe]
  have h1 := kf_prod_split (K := K) 1 (by norm_num) t i
  have h2 := kf_prod_split (K := K) (-1) (by norm_num) t i
  simp only [one_mul, one_pow] at h1
  simp only [neg_one_mul] at h2
  rw [h1, h2, pow_add]
  have : ((-1 : K⸨X⸩) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (pp ^ (-((t : ℤ) ^ 2)) * kf_P (-1) t * kf_P (-1) i * (-1) ^ i) * this

/-- The term `t` of `Z₁(ρ) = Σ_t ρ^{2t²}(−ρ; Q)_t/(Q)_{2t}`. -/
noncomputable def kf_Z1t (ρ : K⸨X⸩) (t : ℕ) : K⸨X⸩ :=
  ρ ^ (2 * t ^ 2) * (-ρ; kf_q)_t / (kf_q; kf_q)_(2 * t)

variable (u) in
/-- The term `i` of `𝔘(ρ) = Σ_i ρ^{i²−2i}(−ρ; Q)_i·u_{−2i}/(Q)_{2i}`. -/
noncomputable def kf_Ut (ρ : K⸨X⸩) (i : ℕ) : K⸨X⸩ :=
  ρ ^ (i ^ 2) * (-ρ; kf_q)_i * u (2 * i) / ((kf_q; kf_q)_(2 * i) * ρ ^ (2 * i))

lemma kf_poch_P (ε : K⸨X⸩) (n : ℕ) : ((-(ε * pp) : K⸨X⸩); kf_q)_n = kf_P ε n := by
  rw [qPochhammer, kf_P]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [kf_q, ← pow_mul, pow_succ]; ring

lemma kf_neg_one_sq (i : ℕ) : (-1 : K⸨X⸩) ^ (i ^ 2) = (-1) ^ i := by
  rw [neg_one_pow_eq_pow_mod_two, Nat.pow_mod, neg_one_pow_eq_pow_mod_two (n := i)]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h]

lemma kf_even_pair (t i : ℕ) :
    2 * ∑ d ∈ range (t + i + 1), (if (t + i - d) % 2 = 0 then
      kf_T u 0 0 (2 * t) ((t + i - d) / 2) ((t + i - d) / 2 + d) else 0) =
      kf_Z1t pp t * kf_Ut u pp i + kf_Z1t (-pp) t * kf_Ut u (-pp) i := by
  have e : ∀ d ∈ range (t + i + 1), (if (t + i - d) % 2 = 0 then
      kf_T u 0 0 (2 * t) ((t + i - d) / 2) ((t + i - d) / 2 + d) else 0) =
      (pp : K⸨X⸩) ^ (3 * (t : ℤ) ^ 2 + (i : ℤ) ^ 2 - 2 * i) /
        ((kf_q; kf_q)_(2 * t) * (kf_q; kf_q)_(2 * i)) * u (2 * i) *
      (if (t + i - d) % 2 = 0 then
        (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - 2 * d * t) * qChoose kf_q (t + i) d else 0) := by
    intro d hd
    have hd := mem_range.1 hd
    split_ifs with h
    · exact kf_even_term t i _ d (by omega)
    · ring
  rw [sum_congr rfl e, ← mul_sum, mul_left_comm, kf_even_dsum]
  simp only [kf_Z1t, kf_Ut]
  have hP1 : ∀ n, ((-(pp : K⸨X⸩)); kf_q)_n = kf_P 1 n := fun n ↦ by
    rw [← kf_poch_P, one_mul]
  have hP2 : ∀ n, ((-(-(pp : K⸨X⸩))); kf_q)_n = kf_P (-1) n := fun n ↦ by
    rw [← kf_poch_P, neg_one_mul]
  have h1 : (-(pp : K⸨X⸩)) ^ (2 * t ^ 2) = pp ^ (2 * t ^ 2) := Even.neg_pow ⟨t ^ 2, by ring⟩ _
  have h2 : (-(pp : K⸨X⸩)) ^ (2 * i) = pp ^ (2 * i) := Even.neg_pow ⟨i, by ring⟩ _
  have h3 : (-(pp : K⸨X⸩)) ^ (i ^ 2) = (-1) ^ i * pp ^ (i ^ 2) := by rw [neg_pow, kf_neg_one_sq]
  rw [hP1, hP1, hP2, hP2, h1, h2, h3]
  have hq1 := kf_poch_ne (K := K) (2 * t)
  have hq2 := kf_poch_ne (K := K) (2 * i)
  have hp : (pp : K⸨X⸩) ^ (2 * i) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (t : ℤ) ^ 2 + (i : ℤ) ^ 2 - 2 * i) * pp ^ (-((t : ℤ) ^ 2)) *
      pp ^ (2 * i) = pp ^ (2 * t ^ 2) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero,
      ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring
  field_simp
  linear_combination (kf_P 1 t * kf_P 1 i + (-1) ^ i * (kf_P (-1) t * kf_P (-1) i)) * u (2 * i) * hz

/-! ## `ℓ = 1`, odd `j = 2a + 1` -/

/-- The term with `j = 2a + 1`, `M = 2n₁ + d = a + 1 + i` (`ℓ = 1`). -/
lemma kf_odd_term (a i n₁ d : ℕ) (h : 2 * n₁ + d = a + 1 + i) :
    kf_T u 0 0 (2 * a + 1) n₁ (n₁ + d) =
      -((pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + 3 * a + (i : ℤ) ^ 2 - i) /
      ((kf_q; kf_q)_(2 * a + 1) * (kf_q; kf_q)_(2 * i + 1)) * u (2 * i + 1) *
      ((pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - (2 * a + 1) * d) * qChoose kf_q (a + 1 + i) d)) := by
  unfold kf_T
  have hE : kf_E 0 0 (2 * a + 1) n₁ (n₁ + d) =
      (3 * (a : ℤ) ^ 2 + 3 * a + (i : ℤ) ^ 2 - i) + ((d : ℤ) ^ 2 - (2 * a + 1) * d) := by
    unfold kf_E
    have hi : (i : ℤ) = 2 * n₁ + d - a - 1 := by omega
    rw [hi]; push_cast; ring
  rw [show n₁ + d - n₁ + (2 * n₁ + 0) = a + 1 + i by omega,
    show 2 * n₁ + 2 * (n₁ + d) + 0 + 0 = (2 * a + 1) + (2 * i + 1) by omega,
    show (2 * a + 1) + (2 * i + 1) - (2 * a + 1) = 2 * i + 1 by omega,
    show 2 * n₁ + 0 = a + 1 + i - d by omega, qChoose_symm (by omega), hE,
    zpow_add₀ pp_ne_zero, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (kf_q : K⸨X⸩))
    (show 2 * a + 1 ≤ (2 * a + 1) + (2 * i + 1) by omega)
  rw [show (2 * a + 1) + (2 * i + 1) - (2 * a + 1) = 2 * i + 1 by omega] at hP
  rw [← hP]
  have h1 := kf_poch_ne (K := K) (2 * a + 1)
  have h2 := kf_poch_ne (K := K) (2 * i + 1)
  have h3 := kf_qChoose_ne (K := K) ((2 * a + 1) + (2 * i + 1)) (2 * a + 1) (by omega)
  field_simp

lemma kf_prod_even (a : ℕ) : ∏ k ∈ range a, (pp : K⸨X⸩) ^ (-(2 * (k : ℤ) + 2)) =
    pp ^ (-((a : ℤ) ^ 2 + a)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, ih, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring

/-- `(−Q; Q)_n = Π_{k<n}(1 + r^{2k+2})`. -/
noncomputable def kf_R2 (n : ℕ) : K⸨X⸩ := ∏ k ∈ range n, (1 + (pp : K⸨X⸩) ^ (2 * k + 2))

lemma kf_prod_refl2 (a : ℕ) :
    ∏ k ∈ range a, (1 + (pp : K⸨X⸩) ^ (2 * (k : ℤ) - 2 * a)) =
      pp ^ (-((a : ℤ) ^ 2 + a)) * kf_R2 a := by
  rw [← prod_range_reflect, ← kf_prod_even, kf_R2, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk := mem_range.1 hk
  have e1 : 2 * ((a - 1 - k : ℕ) : ℤ) - 2 * a = -(2 * (k : ℤ) + 2) := by
    push_cast [show k ≤ a - 1 by omega, show 1 ≤ a by omega]; ring
  rw [e1, zpow_neg, ← zpow_natCast, show (((2 * k + 2 : ℕ)) : ℤ) = 2 * k + 2 by push_cast; ring]
  have hp : (pp : K⸨X⸩) ^ (2 * (k : ℤ) + 2) ≠ 0 := zpow_ne_zero _ pp_ne_zero
  field_simp
  ring

lemma kf_odd_dsum (a i : ℕ) :
    2 * ∑ d ∈ range (a + 1 + i + 1), (if (a + 1 + i - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - (2 * a + 1) * d) * qChoose kf_q (a + 1 + i) d else 0) =
      2 * (pp ^ (-((a : ℤ) ^ 2 + a)) * kf_R2 a * kf_R2 i) := by
  have hc : ∀ d : ℕ, (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - (2 * a + 1) * d) * qChoose kf_q (a + 1 + i) d =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (a + 1 + i) d * (pp ^ (-2 * (a : ℤ))) ^ d := by
    intro d
    rw [kf_q_pow, ← zpow_natCast, ← zpow_mul, mul_right_comm (pp ^ (2 * _ : ℤ)),
      ← zpow_add₀ pp_ne_zero]
    congr 2
    have := two_choose d
    linarith
  simp_rw [hc]
  rw [kf_parity]
  have hm : ∀ d : ℕ, (-1 : K⸨X⸩) ^ d * (kf_q ^ (d.choose 2) *
      qChoose (kf_q : K⸨X⸩) (a + 1 + i) d * (pp ^ (-2 * (a : ℤ))) ^ d) =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (a + 1 + i) d * (-(pp ^ (-2 * (a : ℤ)))) ^ d :=
    fun d ↦ by rw [neg_pow]; ring
  simp_rw [hm]
  rw [kf_rothe, kf_rothe]
  have h0 : ∏ k ∈ range (a + 1 + i), (1 + -(pp : K⸨X⸩) ^ (-2 * (a : ℤ)) * kf_q ^ k) = 0 := by
    refine prod_eq_zero (i := a) (mem_range.2 (by omega)) ?_
    rw [kf_q_pow, neg_mul, ← zpow_add₀ pp_ne_zero, show -2 * (a : ℤ) + 2 * a = 0 by ring,
      zpow_zero]; ring
  rw [h0, mul_zero, add_zero, prod_range_add, prod_range_succ, ← kf_prod_refl2, kf_R2]
  have e1 : ∀ k ∈ range a, 1 + (pp : K⸨X⸩) ^ (-2 * (a : ℤ)) * kf_q ^ k =
      1 + pp ^ (2 * (k : ℤ) - 2 * a) := fun k _ ↦ by
    rw [kf_q_pow, ← zpow_add₀ pp_ne_zero]; congr 2; ring
  have e2 : ∀ k ∈ range i, 1 + (pp : K⸨X⸩) ^ (-2 * (a : ℤ)) * kf_q ^ (a + 1 + k) =
      1 + pp ^ (2 * k + 2) := fun k _ ↦ by
    rw [kf_q_pow, ← zpow_add₀ pp_ne_zero, ← zpow_natCast]; congr 2; push_cast; ring
  rw [prod_congr rfl e1, prod_congr rfl e2, kf_q_pow, ← zpow_add₀ pp_ne_zero,
    show -2 * (a : ℤ) + 2 * a = 0 by ring, zpow_zero]
  ring

/-- The term `a` of `ζ₁ = Σ_a Q^{a²+a}(−Q; Q)_a/(Q)_{2a+1}`. -/
noncomputable def kf_ζ1t (a : ℕ) : K⸨X⸩ :=
  kf_q ^ (a ^ 2 + a) * (-kf_q; kf_q)_a / (kf_q; kf_q)_(2 * a + 1)

variable (u) in
/-- The term `i` of `𝔘° = Σ_i Q^{i(i−1)/2}(−Q; Q)_i·u_{−2i−1}/(Q)_{2i+1}`. -/
noncomputable def kf_Uot (i : ℕ) : K⸨X⸩ :=
  kf_q ^ (i.choose 2) * (-kf_q; kf_q)_i * u (2 * i + 1) / (kf_q; kf_q)_(2 * i + 1)

lemma kf_poch_R2 (n : ℕ) : ((-kf_q : K⸨X⸩); kf_q)_n = kf_R2 n := by
  rw [qPochhammer, kf_R2]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [kf_q, ← pow_mul]; ring

lemma kf_odd_pair (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + 1 + i + 1), (if (a + 1 + i - d) % 2 = 0 then
      kf_T u 0 0 (2 * a + 1) ((a + 1 + i - d) / 2) ((a + 1 + i - d) / 2 + d) else 0) =
      -(kf_ζ1t a * kf_Uot u i) := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have e : ∀ d ∈ range (a + 1 + i + 1), (if (a + 1 + i - d) % 2 = 0 then
      kf_T u 0 0 (2 * a + 1) ((a + 1 + i - d) / 2) ((a + 1 + i - d) / 2 + d) else 0) =
      -((pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + 3 * a + (i : ℤ) ^ 2 - i) /
        ((kf_q; kf_q)_(2 * a + 1) * (kf_q; kf_q)_(2 * i + 1)) * u (2 * i + 1)) *
      (if (a + 1 + i - d) % 2 = 0 then
        (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - (2 * a + 1) * d) * qChoose kf_q (a + 1 + i) d else 0) := by
    intro d hd
    have hd := mem_range.1 hd
    split_ifs with h
    · rw [kf_odd_term a i _ d (by omega)]; ring
    · ring
  rw [sum_congr rfl e, ← mul_sum]
  apply mul_left_cancel₀ h2'
  rw [mul_left_comm, kf_odd_dsum, kf_ζ1t, kf_Uot, kf_poch_R2, kf_poch_R2, kf_q_pow, kf_q_pow]
  have hq1 := kf_poch_ne (K := K) (2 * a + 1)
  have hq2 := kf_poch_ne (K := K) (2 * i + 1)
  have hz : (pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + 3 * a + (i : ℤ) ^ 2 - i) *
      pp ^ (-((a : ℤ) ^ 2 + a)) =
        pp ^ (2 * ((a ^ 2 + a : ℕ) : ℤ)) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1
    have := two_choose i
    push_cast
    linarith
  field_simp
  linear_combination (-(u (2 * i + 1) * kf_R2 a * kf_R2 i)) * hz

/-! ## Summability of the four series -/

lemma kf_v_pow_le (x : K⸨X⸩) (hx : Valued.v x = exp (-1)) (n : ℕ) :
    Valued.v (x ^ n) = exp (-(n : ℤ)) := by
  rw [map_pow, hx, ← exp_nsmul]; congr 1; simp

lemma kf_v_negpp : Valued.v (-(pp : K⸨X⸩)) = exp (-1) := by rw [Valuation.map_neg, v_pp]

lemma kf_summable_Ut (hu : ∀ κ, Valued.v (u κ) ≤ 1) (ρ : K⸨X⸩) (hρ : Valued.v ρ = exp (-1)) :
    Summable (kf_Ut u ρ) :=
  (isBase_pp (K := K)).summable 3 fun i ↦ by
    have hp : Valued.v ((-ρ; kf_q)_i) = 1 :=
      v_qPoch (by rw [Valuation.map_neg, hρ, ← exp_zero, exp_lt_exp]; norm_num) kf_v_q_lt.le i
    rw [kf_Ut, map_div₀, map_mul, map_mul, map_mul, kf_v_pow_le ρ hρ, kf_v_pow_le ρ hρ, hp,
      kf_v_poch, one_mul, mul_one]
    calc exp (-((i ^ 2 : ℕ) : ℤ)) * Valued.v (u (2 * i)) / exp (-((2 * i : ℕ) : ℤ))
        ≤ exp (-((i ^ 2 : ℕ) : ℤ)) * 1 / exp (-((2 * i : ℕ) : ℤ)) := by
          gcongr <;> first | exact hu _ | exact zero_le
      _ = exp (-((i ^ 2 : ℕ) : ℤ) - -((2 * i : ℕ) : ℤ)) := by rw [mul_one, exp_sub]
      _ ≤ _ := by
          rw [exp_le_exp]; push_cast; nlinarith [sq_nonneg ((i : ℤ) - 2)]

lemma kf_summable_Z1t (ρ : K⸨X⸩) (hρ : Valued.v ρ = exp (-1)) : Summable (kf_Z1t ρ) :=
  (isBase_pp (K := K)).summable 0 fun t ↦ by
    have hp : Valued.v ((-ρ; kf_q)_t) = 1 :=
      v_qPoch (by rw [Valuation.map_neg, hρ, ← exp_zero, exp_lt_exp]; norm_num) kf_v_q_lt.le t
    rw [kf_Z1t, map_div₀, map_mul, kf_v_pow_le ρ hρ, hp, kf_v_poch, mul_one, div_one, exp_le_exp]
    push_cast; nlinarith [sq_nonneg ((t : ℤ) - 1)]

lemma kf_summable_ζ1t : Summable (kf_ζ1t (K := K)) :=
  (isBase_pp (K := K)).summable 0 fun a ↦ by
    have hp : Valued.v ((-kf_q : K⸨X⸩); kf_q)_a = 1 :=
      v_qPoch (by rw [Valuation.map_neg]; exact kf_v_q_lt) kf_v_q_lt.le a
    rw [kf_ζ1t, map_div₀, map_mul, hp, kf_v_poch, mul_one, div_one, kf_q, ← pow_mul,
      Theorem31.v_pp_pow, exp_le_exp]
    push_cast; nlinarith [sq_nonneg ((a : ℤ) - 1)]

lemma kf_summable_Uot (hu : ∀ κ, Valued.v (u κ) ≤ 1) : Summable (kf_Uot u) :=
  (isBase_pp (K := K)).summable 2 fun i ↦ by
    have hp : Valued.v ((-kf_q : K⸨X⸩); kf_q)_i = 1 :=
      v_qPoch (by rw [Valuation.map_neg]; exact kf_v_q_lt) kf_v_q_lt.le i
    rw [kf_Uot, map_div₀, map_mul, map_mul, hp, kf_v_poch, mul_one, div_one, kf_q, ← pow_mul,
      Theorem31.v_pp_pow]
    calc exp (-((2 * i.choose 2 : ℕ) : ℤ)) * Valued.v (u (2 * i + 1))
        ≤ exp (-((2 * i.choose 2 : ℕ) : ℤ)) * 1 := by gcongr; exact hu _
      _ ≤ _ := by
          rw [mul_one, exp_le_exp]
          have := two_choose i
          push_cast at this ⊢
          nlinarith [sq_nonneg ((i : ℤ) - 2)]

/-! ## Regrouping by `M = 2n₁ + d` -/

lemma kf_regroup {f : ℕ → ℕ → K⸨X⸩} (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2)) :
    HasSum (fun M : ℕ ↦ ∑ d ∈ range (M + 1), if (M - d) % 2 = 0 then f ((M - d) / 2) d else 0)
      (∑' p : ℕ × ℕ, f p.1 p.2) := by
  classical
  set g : ℕ × ℕ → K⸨X⸩ := fun x ↦
    if x.2 ≤ x.1 ∧ (x.1 - x.2) % 2 = 0 then f ((x.1 - x.2) / 2) x.2 else 0 with hg
  have hinj : Injective (fun p : ℕ × ℕ ↦ (2 * p.1 + p.2, p.2)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hcomp : g ∘ (fun p : ℕ × ℕ ↦ (2 * p.1 + p.2, p.2)) = fun p ↦ f p.1 p.2 := by
    funext p
    simp only [hg, Function.comp_apply]
    rw [ite_eq_left (by omega)]
    congr 1; omega
  have hoff : ∀ x ∉ Set.range (fun p : ℕ × ℕ ↦ (2 * p.1 + p.2, p.2)), g x = 0 := by
    intro x hx
    simp only [hg]
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact absurd ⟨((x.1 - x.2) / 2, x.2), Prod.ext (by simp; omega) (by simp)⟩ hx
  have hgs : HasSum g (∑' p : ℕ × ℕ, f p.1 p.2) := by
    rw [← hinj.hasSum_iff hoff, hcomp]
    exact hf.hasSum
  refine hgs.prod_fiberwise fun M ↦ ?_
  convert hasSum_sum_of_ne_finset_zero (s := range (M + 1)) (f := fun d ↦ g (M, d)) ?_ using 1
  · refine sum_congr rfl fun d hd ↦ ?_
    have hd := mem_range.1 hd
    simp only [hg]
    by_cases h : (M - d) % 2 = 0
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.2]
  · intro d hd
    have hd : ¬ d < M + 1 := fun h ↦ hd (mem_range.2 h)
    simp only [hg]
    rw [ite_eq_right fun h' ↦ hd (by omega)]
  · infer_instance

lemma kf_T_zero (χ₁ χ₂ j n₁ m : ℕ) (h : 2 * n₁ + 2 * m + χ₁ + χ₂ < j) :
    kf_T u χ₁ χ₂ j n₁ m = 0 := by
  rw [kf_T, qChoose_eq_zero_of_lt h]; ring

/-! ## Theorem 125 for `F₁(3, 1)` -/

/-- `Z₁(ρ) = Σ_{t≥0} ρ^{2t²}(−ρ; Q)_t/(Q)_{2t}`. -/
noncomputable def kf_Z1 (ρ : K⸨X⸩) : K⸨X⸩ := ∑' t, kf_Z1t ρ t

variable (u) in
/-- `𝔘(ρ) = Σ_{i≥0} ρ^{i²−2i}(−ρ; Q)_i·u_{−2i}/(Q)_{2i}`. -/
noncomputable def kf_UU (ρ : K⸨X⸩) : K⸨X⸩ := ∑' i, kf_Ut u ρ i

/-- `ζ₁ = Σ_{a≥0} Q^{a²+a}(−Q; Q)_a/(Q)_{2a+1}`. -/
noncomputable def kf_ζ1 : K⸨X⸩ := ∑' a, kf_ζ1t a

variable (u) in
/-- `𝔘° = Σ_{i≥0} Q^{i(i−1)/2}(−Q; Q)_i·u_{−2i−1}/(Q)_{2i+1}`. -/
noncomputable def kf_UUo : K⸨X⸩ := ∑' i, kf_Uot u i

lemma kf_hasSum_R (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ : ℕ) :
    HasSum (kf_T3 (u := u) χ₁ χ₂) (kf_R u χ₁ χ₂) := by
  have hs := kf_summable_T3 hu χ₁ χ₂
  have h1 : HasSum (kf_T3 (u := u) χ₁ χ₂ ∘ Equiv.prodComm (ℕ × ℕ) ℕ)
      (∑' x, kf_T3 (u := u) χ₁ χ₂ x) :=
    (Equiv.hasSum_iff _).2 hs.hasSum
  have h2 : HasSum (fun p : ℕ × ℕ ↦ ∑ j ∈ range (2 * p.1 + 2 * (p.1 + p.2) + χ₁ + χ₂ + 1),
      kf_T u χ₁ χ₂ j p.1 (p.1 + p.2)) (∑' x, kf_T3 (u := u) χ₁ χ₂ x) := by
    refine h1.prod_fiberwise fun p ↦ ?_
    exact hasSum_sum_of_ne_finset_zero (f := fun j ↦ kf_T u χ₁ χ₂ j p.1 (p.1 + p.2))
      fun j hj ↦ kf_T_zero _ _ _ _ _ (by
        have hj : ¬ j < _ := fun h ↦ hj (mem_range.2 h)
        omega)
  rw [kf_R, h2.tsum_eq]
  exact hs.hasSum

lemma kf_F_even (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) (t : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦ kf_T3 (u := u) 0 0 (2 * t, p))
      ((kf_Z1t pp t * kf_UU u pp + kf_Z1t (-pp) t * kf_UU u (-pp)) / 2) := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have hs := (kf_summable_T3 hu 0 0).prod_factor (2 * t)
  have hreg := kf_regroup (f := fun n₁ d ↦ kf_T u 0 0 (2 * t) n₁ (n₁ + d)) hs
  rw [← hasSum_nat_add_iff' t] at hreg
  have h0 : ∑ M ∈ range t, ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
      kf_T u 0 0 (2 * t) ((M - d) / 2) ((M - d) / 2 + d) else 0) = 0 := by
    refine sum_eq_zero fun M hM ↦ sum_eq_zero fun d hd ↦ ?_
    have := mem_range.1 hM
    have := mem_range.1 hd
    split_ifs
    · exact kf_T_zero _ _ _ _ _ (by omega)
    · rfl
  rw [h0, sub_zero] at hreg
  have e : ∀ i : ℕ, ∑ d ∈ range (i + t + 1), (if (i + t - d) % 2 = 0 then
      kf_T u 0 0 (2 * t) ((i + t - d) / 2) ((i + t - d) / 2 + d) else 0) =
      (kf_Z1t pp t * kf_Ut u pp i + kf_Z1t (-pp) t * kf_Ut u (-pp) i) / 2 := fun i ↦ by
    rw [eq_div_iff h2', mul_comm, ← kf_even_pair, add_comm i t]
  simp_rw [e] at hreg
  have hU1 := (kf_summable_Ut hu pp v_pp).hasSum
  have hU2 := (kf_summable_Ut hu (-pp) kf_v_negpp).hasSum
  have hsum := ((hU1.mul_left (kf_Z1t pp t)).add (hU2.mul_left (kf_Z1t (-pp) t))).div_const 2
  have key := hreg.unique hsum
  convert hs.hasSum using 1
  rw [kf_UU, kf_UU, ← key]
  rfl

lemma kf_F_odd (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) (a : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦ kf_T3 (u := u) 0 0 (2 * a + 1, p)) (-(kf_ζ1t a * kf_UUo u)) := by
  have hs := (kf_summable_T3 hu 0 0).prod_factor (2 * a + 1)
  have hreg := kf_regroup (f := fun n₁ d ↦ kf_T u 0 0 (2 * a + 1) n₁ (n₁ + d)) hs
  rw [← hasSum_nat_add_iff' (a + 1)] at hreg
  have h0 : ∑ M ∈ range (a + 1), ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
      kf_T u 0 0 (2 * a + 1) ((M - d) / 2) ((M - d) / 2 + d) else 0) = 0 := by
    refine sum_eq_zero fun M hM ↦ sum_eq_zero fun d hd ↦ ?_
    have := mem_range.1 hM
    have := mem_range.1 hd
    split_ifs
    · exact kf_T_zero _ _ _ _ _ (by omega)
    · rfl
  rw [h0, sub_zero] at hreg
  have e : ∀ i : ℕ, ∑ d ∈ range (i + (a + 1) + 1), (if (i + (a + 1) - d) % 2 = 0 then
      kf_T u 0 0 (2 * a + 1) ((i + (a + 1) - d) / 2) ((i + (a + 1) - d) / 2 + d) else 0) =
      -(kf_ζ1t a * kf_Uot u i) := fun i ↦ by
    rw [← kf_odd_pair h2, show i + (a + 1) = a + 1 + i by ring]
  simp_rw [e] at hreg
  have hsum := ((kf_summable_Uot hu).hasSum.mul_left (kf_ζ1t a)).neg
  have key := hreg.unique hsum
  convert hs.hasSum using 1
  rw [kf_UUo, ← key]
  rfl

/-- **Theorem 125 (F₁, ℓ = 1)** (v125): `R_{3,1} = ⟨Z₁(r)·𝔘(r)⟩ − ζ₁·𝔘°`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; `R_{3,1}` is the double sum of the rule
of v101 §1 for `k = 3`, `ℓ = 1` (`χ₁ = χ₂ = 0`), as written in Step 1 of the proof (`kf_R u 0 0`,
outer sum over `n₁ ≤ m`, `m = n₁ + d`). The even part is written as `⟨X(r)⟩ = (X(r) + X(−r))/2`
with `X(ρ) = Z₁(ρ)𝔘(ρ)`, the series in `ρ` with `Q = ρ²` and the same `u` (`kf_Z1`, `kf_UU`); this
is the part with even powers of `r` when the `u_{−κ}` are series in `Q`. The cases `ℓ = 2, 3`
and the formula for `F₃` are `theorem125_F1_two`, `theorem125_F1_three`, `theorem125_F3_*`.

[formalises: v125 Theorem 125 (F₁, ℓ = 1)] -/
theorem theorem125_F1_one (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R u 0 0 = (kf_Z1 pp * kf_UU u pp + kf_Z1 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ1 * kf_UUo u := by
  have hs := kf_summable_T3 hu 0 0
  have hF := hs.hasSum.prod_fiberwise fun j ↦ (hs.prod_factor j).hasSum
  have hE : HasSum (fun t ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 0 0 (2 * t, p))
      ((kf_Z1 pp * kf_UU u pp + kf_Z1 (-pp) * kf_UU u (-pp)) / 2) := by
    have h := (((kf_summable_Z1t pp v_pp).hasSum.mul_right (kf_UU u pp)).add
      ((kf_summable_Z1t (-pp) kf_v_negpp).hasSum.mul_right (kf_UU u (-pp)))).div_const 2
    rw [kf_Z1, kf_Z1]
    convert h using 1
    funext t
    exact (kf_F_even h2 hu t).tsum_eq
  have hO : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 0 0 (2 * a + 1, p))
      (-(kf_ζ1 * kf_UUo u)) := by
    have h := (kf_summable_ζ1t.hasSum.mul_right (kf_UUo u)).neg
    rw [kf_ζ1]
    convert h using 1
    funext a
    exact (kf_F_odd h2 hu a).tsum_eq
  rw [(kf_hasSum_R hu 0 0).unique hs.hasSum, hF.unique (hE.even_add_odd hO), sub_eq_add_neg]

/-! ## Generic forms for all `ℓ` -/

lemma kf_parity_p (c : ℕ → K⸨X⸩) (M p : ℕ) :
    2 * ∑ d ∈ range (M + 1), (if (M + p - d) % 2 = 0 then c d else 0) =
      ∑ d ∈ range (M + 1), c d + (-1) ^ (M + p) * ∑ d ∈ range (M + 1), (-1) ^ d * c d := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd := mem_range.1 hd
  have e : (-1 : K⸨X⸩) ^ (M + p) * ((-1) ^ d * c d) = (-1) ^ (M + p - d) * c d := by
    rw [← mul_assoc, ← pow_add, show M + p + d = (M + p - d) + 2 * d by omega, pow_add, pow_mul]
    simp
  rw [e]
  rcases Nat.even_or_odd (M + p - d) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [ite_eq_left (by omega), hk, ← two_mul, pow_mul]; simp; ring
  · rw [ite_eq_right (by omega), hk, pow_add, pow_mul]; simp

lemma kf_even_dsum_p (p t i : ℕ) :
    2 * ∑ d ∈ range (t + i + 1), (if (t + i + p - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - 2 * t * d) * qChoose kf_q (t + i) d else 0) =
      pp ^ (-((t : ℤ) ^ 2)) *
        (kf_P 1 t * kf_P 1 i + (-1) ^ (i + p) * (kf_P (-1) t * kf_P (-1) i)) := by
  have hc : ∀ d : ℕ, (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - 2 * t * d) * qChoose kf_q (t + i) d =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (t + i) d * (pp ^ (1 - 2 * (t : ℤ))) ^ d := by
    intro d
    rw [kf_q_pow, ← zpow_natCast, ← zpow_mul, mul_right_comm (pp ^ (2 * _ : ℤ)),
      ← zpow_add₀ pp_ne_zero]
    congr 2
    have := two_choose d
    linarith
  simp_rw [hc]
  rw [kf_parity_p]
  have hm : ∀ d : ℕ, (-1 : K⸨X⸩) ^ d * (kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (t + i) d *
      (pp ^ (1 - 2 * (t : ℤ))) ^ d) =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (t + i) d * (-(pp ^ (1 - 2 * (t : ℤ)))) ^ d :=
    fun d ↦ by rw [neg_pow]; ring
  simp_rw [hm]
  rw [kf_rothe, kf_rothe]
  have h1 := kf_prod_split (K := K) 1 (by norm_num) t i
  have h2 := kf_prod_split (K := K) (-1) (by norm_num) t i
  simp only [one_mul, one_pow] at h1
  simp only [neg_one_mul] at h2
  rw [h1, h2, pow_add, pow_add, pow_add]
  have : ((-1 : K⸨X⸩) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (pp ^ (-((t : ℤ) ^ 2)) * kf_P (-1) t * kf_P (-1) i * (-1) ^ i * (-1) ^ p) *
    this

lemma kf_odd_dsum_p (p a i : ℕ) :
    2 * ∑ d ∈ range (a + 1 + i + 1), (if (a + 1 + i + p - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - (2 * a + 1) * d) * qChoose kf_q (a + 1 + i) d else 0) =
      2 * (pp ^ (-((a : ℤ) ^ 2 + a)) * kf_R2 a * kf_R2 i) := by
  have hc : ∀ d : ℕ, (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - (2 * a + 1) * d) * qChoose kf_q (a + 1 + i) d =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (a + 1 + i) d * (pp ^ (-2 * (a : ℤ))) ^ d := by
    intro d
    rw [kf_q_pow, ← zpow_natCast, ← zpow_mul, mul_right_comm (pp ^ (2 * _ : ℤ)),
      ← zpow_add₀ pp_ne_zero]
    congr 2
    have := two_choose d
    linarith
  simp_rw [hc]
  rw [kf_parity_p]
  have hm : ∀ d : ℕ, (-1 : K⸨X⸩) ^ d * (kf_q ^ (d.choose 2) *
      qChoose (kf_q : K⸨X⸩) (a + 1 + i) d * (pp ^ (-2 * (a : ℤ))) ^ d) =
      kf_q ^ (d.choose 2) * qChoose (kf_q : K⸨X⸩) (a + 1 + i) d * (-(pp ^ (-2 * (a : ℤ)))) ^ d :=
    fun d ↦ by rw [neg_pow]; ring
  simp_rw [hm]
  rw [kf_rothe, kf_rothe]
  have h0 : ∏ k ∈ range (a + 1 + i), (1 + -(pp : K⸨X⸩) ^ (-2 * (a : ℤ)) * kf_q ^ k) = 0 := by
    refine prod_eq_zero (i := a) (mem_range.2 (by omega)) ?_
    rw [kf_q_pow, neg_mul, ← zpow_add₀ pp_ne_zero, show -2 * (a : ℤ) + 2 * a = 0 by ring,
      zpow_zero]; ring
  rw [h0, mul_zero, add_zero, prod_range_add, prod_range_succ, ← kf_prod_refl2, kf_R2]
  have e1 : ∀ k ∈ range a, 1 + (pp : K⸨X⸩) ^ (-2 * (a : ℤ)) * kf_q ^ k =
      1 + pp ^ (2 * (k : ℤ) - 2 * a) := fun k _ ↦ by
    rw [kf_q_pow, ← zpow_add₀ pp_ne_zero]; congr 2; ring
  have e2 : ∀ k ∈ range i, 1 + (pp : K⸨X⸩) ^ (-2 * (a : ℤ)) * kf_q ^ (a + 1 + k) =
      1 + pp ^ (2 * k + 2) := fun k _ ↦ by
    rw [kf_q_pow, ← zpow_add₀ pp_ne_zero, ← zpow_natCast]; congr 2; push_cast; ring
  rw [prod_congr rfl e1, prod_congr rfl e2, kf_q_pow, ← zpow_add₀ pp_ne_zero,
    show -2 * (a : ℤ) + 2 * a = 0 by ring, zpow_zero]
  ring

/-- The general term of `R_{3,ℓ}` for `j ≤ c`. -/
lemma kf_T_eq (χ₁ χ₂ j n₁ d : ℕ) (hj : j ≤ 2 * n₁ + 2 * (n₁ + d) + χ₁ + χ₂) :
    kf_T u χ₁ χ₂ j n₁ (n₁ + d) = (-1) ^ j * (pp : K⸨X⸩) ^ kf_E χ₁ χ₂ j n₁ (n₁ + d) /
      ((kf_q; kf_q)_j * (kf_q; kf_q)_(2 * n₁ + 2 * (n₁ + d) + χ₁ + χ₂ - j)) *
      u (2 * n₁ + 2 * (n₁ + d) + χ₁ + χ₂ - j) * qChoose kf_q (2 * n₁ + d + χ₁) d := by
  unfold kf_T
  rw [show n₁ + d - n₁ + (2 * n₁ + χ₁) = 2 * n₁ + d + χ₁ by omega,
    show 2 * n₁ + χ₁ = 2 * n₁ + d + χ₁ - d by omega, qChoose_symm (by omega)]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (kf_q : K⸨X⸩)) hj
  rw [← hP]
  have h1 := kf_poch_ne (K := K) j
  have h2 := kf_poch_ne (K := K) (2 * n₁ + 2 * (n₁ + d) + χ₁ + χ₂ - j)
  have h3 := kf_qChoose_ne (K := K) _ j hj
  field_simp

/-- The sum over `d` of `R_{3,ℓ}` at fixed `j` and `M = 2n₁ + d`, `N = M + χ₁`. -/
lemma kf_pair1 (χ₁ χ₂ j M : ℕ) (hχ : χ₁ ≤ 1) (hj : j ≤ 2 * M + χ₁ + χ₂) (R s' : ℤ)
    (hE : ∀ n₁ d : ℕ, 2 * n₁ + d = M → kf_E χ₁ χ₂ j n₁ (n₁ + d) = R + ((d : ℤ) ^ 2 - s' * d)) :
    ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
      kf_T u χ₁ χ₂ j ((M - d) / 2) ((M - d) / 2 + d) else 0) =
      (-1) ^ j * (pp : K⸨X⸩) ^ R / ((kf_q; kf_q)_j * (kf_q; kf_q)_(2 * M + χ₁ + χ₂ - j)) *
        u (2 * M + χ₁ + χ₂ - j) * ∑ d ∈ range (M + χ₁ + 1), (if (M + χ₁ + χ₁ - d) % 2 = 0 then
          (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - s' * d) * qChoose kf_q (M + χ₁) d else 0) := by
  have hext : ∑ d ∈ range (M + χ₁ + 1), (if (M + χ₁ + χ₁ - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - s' * d) * qChoose kf_q (M + χ₁) d else 0) =
      ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - s' * d) * qChoose kf_q (M + χ₁) d else 0) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hχ with h | h <;> subst h
    · simp
    · rw [sum_range_succ, ite_eq_right (by omega), add_zero]
      refine sum_congr rfl fun d hd ↦ ?_
      have := mem_range.1 hd
      by_cases h : (M - d) % 2 = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [hext, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd := mem_range.1 hd
  by_cases h : (M - d) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    have hm : 2 * ((M - d) / 2) + d = M := by omega
    rw [kf_T_eq _ _ _ _ _ (by omega), hE _ _ hm, zpow_add₀ pp_ne_zero,
      show 2 * ((M - d) / 2) + 2 * ((M - d) / 2 + d) + χ₁ + χ₂ = 2 * M + χ₁ + χ₂ by omega,
      show 2 * ((M - d) / 2) + d + χ₁ = M + χ₁ by omega]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- A fibre `j` of `R_{3,ℓ}`: if the sum over `d` at `M = X + i − k` is `f i`, and vanishes below,
then the fibre has the sum of `f`. -/
lemma kf_fiber (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ j X k : ℕ) (f : ℕ → K⸨X⸩) (F : K⸨X⸩)
    (hz : ∀ M, M + k < X → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
      kf_T u χ₁ χ₂ j ((M - d) / 2) ((M - d) / 2 + d) else 0) = 0)
    (hf0 : ∀ i, i + X < k → f i = 0)
    (hpair : ∀ i, k ≤ i + X → ∑ d ∈ range (i + X - k + 1), (if (i + X - k - d) % 2 = 0 then
      kf_T u χ₁ χ₂ j ((i + X - k - d) / 2) ((i + X - k - d) / 2 + d) else 0) = f i)
    (hF : HasSum f F) :
    HasSum (fun p : ℕ × ℕ ↦ kf_T3 (u := u) χ₁ χ₂ (j, p)) F := by
  have hs := (kf_summable_T3 hu χ₁ χ₂).prod_factor j
  have hreg := kf_regroup (f := fun n₁ d ↦ kf_T u χ₁ χ₂ j n₁ (n₁ + d)) hs
  rw [← hasSum_nat_add_iff' (X - k)] at hreg
  rw [sum_eq_zero (fun M hM ↦ hz M (by have := mem_range.1 hM; omega)), sub_zero] at hreg
  rw [← hasSum_nat_add_iff' (k - X), sum_eq_zero (fun i hi ↦ hf0 i (by
    have := mem_range.1 hi; omega)), sub_zero] at hF
  have e : ∀ i, f (i + (k - X)) = ∑ d ∈ range (i + (X - k) + 1), (if (i + (X - k) - d) % 2 = 0
      then kf_T u χ₁ χ₂ j ((i + (X - k) - d) / 2) ((i + (X - k) - d) / 2 + d) else 0) := by
    intro i
    rw [← hpair (i + (k - X)) (by omega), show i + (k - X) + X - k = i + (X - k) by omega]
  simp_rw [e] at hF
  have key := hreg.unique hF
  convert hs.hasSum using 1
  rw [← key]
  rfl

lemma kf_two_ne (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
  exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2

lemma kf_negpp_pow (n : ℕ) : (-(pp : K⸨X⸩)) ^ n = (-1) ^ n * pp ^ n := by rw [neg_pow]

lemma kf_poch_pp (n : ℕ) : ((-(pp : K⸨X⸩)); kf_q)_n = kf_P 1 n := by rw [← kf_poch_P, one_mul]

lemma kf_poch_npp (n : ℕ) : ((-(-(pp : K⸨X⸩))); kf_q)_n = kf_P (-1) n := by
  rw [← kf_poch_P, neg_one_mul]

lemma kf_neg_one_even (n : ℕ) : (-1 : K⸨X⸩) ^ (2 * n) = 1 := by rw [pow_mul]; simp

/-! ## `ℓ = 2` -/

/-- The term `a` (for `t = a + 1`) of `Z₂(ρ) = ρ·Σ_{t≥1} ρ^{2t²−2t}(−ρ; Q)_t/(Q)_{2t−1}`. -/
noncomputable def kf_Z2t (ρ : K⸨X⸩) (a : ℕ) : K⸨X⸩ :=
  ρ ^ (2 * a ^ 2 + 2 * a + 1) * (-ρ; kf_q)_(a + 1) / (kf_q; kf_q)_(2 * a + 1)

/-- The term `a` of `ζ₂ = Σ_{a≥0} Q^{a²}(−Q; Q)_a/(Q)_{2a}`. -/
noncomputable def kf_ζ2t (a : ℕ) : K⸨X⸩ := kf_q ^ (a ^ 2) * (-kf_q; kf_q)_a / (kf_q; kf_q)_(2 * a)

lemma kf_l2_even (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + i + 1), (if (a + i - d) % 2 = 0 then
      kf_T u 1 0 (2 * a + 1) ((a + i - d) / 2) ((a + i - d) / 2 + d) else 0) =
      -((kf_Z2t pp a * kf_Ut u pp i + kf_Z2t (-pp) a * kf_Ut u (-pp) i) / 2) := by
  rw [kf_pair1 1 0 (2 * a + 1) (a + i) le_rfl (by omega)
    (3 * ((a : ℤ) + 1) ^ 2 - 2 * (a + 1) + 1 + (i : ℤ) ^ 2 - 2 * i) (2 * ((a + 1 : ℕ) : ℤ))
    (fun n₁ d h ↦ by
      unfold kf_E
      have : (i : ℤ) = 2 * n₁ + d - a := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + i) + 1 + 0 - (2 * a + 1) = 2 * i by omega,
    show a + i + 1 = a + 1 + i by ring]
  have hd := kf_even_dsum_p (K := K) 1 (a + 1) i
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd, mul_neg, mul_div_cancel₀ _ (kf_two_ne h2)]
  simp only [kf_Z2t, kf_Ut]
  rw [kf_poch_pp, kf_poch_pp, kf_poch_npp, kf_poch_npp, kf_negpp_pow, kf_negpp_pow, kf_negpp_pow,
    kf_neg_one_sq, kf_neg_one_even, pow_succ (-1 : K⸨X⸩) (2 * a), pow_add (-1 : K⸨X⸩) i 1,
    show 2 * a ^ 2 + 2 * a = 2 * (a ^ 2 + a) by ring, pow_succ (-1 : K⸨X⸩) (2 * (a ^ 2 + a)),
    kf_neg_one_even]
  have hq1 := kf_poch_ne (K := K) (2 * a + 1)
  have hq2 := kf_poch_ne (K := K) (2 * i)
  have hp : (pp : K⸨X⸩) ^ (2 * i) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * ((a : ℤ) + 1) ^ 2 - 2 * (a + 1) + 1 + (i : ℤ) ^ 2 - 2 * i) *
      pp ^ (-(((a + 1 : ℕ) : ℤ) ^ 2)) * pp ^ (2 * i) =
      pp ^ (2 * (a ^ 2 + a) + 1) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero,
      ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring
  simp only [kf_neg_one_even, one_mul]
  field_simp
  linear_combination (-(kf_P 1 (a + 1) * kf_P 1 i - (-1) ^ i * (kf_P (-1) (a + 1) * kf_P (-1) i)) *
    u (2 * i)) * hz

lemma kf_l2_odd (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + i + 1), (if (a + i - d) % 2 = 0 then
      kf_T u 1 0 (2 * a) ((a + i - d) / 2) ((a + i - d) / 2 + d) else 0) =
      kf_ζ2t a * kf_Uot u i := by
  rw [kf_pair1 1 0 (2 * a) (a + i) le_rfl (by omega)
    (3 * (a : ℤ) ^ 2 + a + (i : ℤ) ^ 2 - i) (2 * (a : ℤ) + 1)
    (fun n₁ d h ↦ by
      unfold kf_E
      have : (i : ℤ) = 2 * n₁ + d - a := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + i) + 1 + 0 - 2 * a = 2 * i + 1 by omega,
    show a + i + 1 = a + 1 + i by ring, show a + 1 + i + 1 = a + 1 + i + 1 by ring]
  have hd := kf_odd_dsum_p (K := K) 1 a i
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd]
  simp only [kf_ζ2t, kf_Uot]
  rw [kf_poch_R2, kf_poch_R2, kf_neg_one_even, kf_q_pow, kf_q_pow]
  have hq1 := kf_poch_ne (K := K) (2 * a)
  have hq2 := kf_poch_ne (K := K) (2 * i + 1)
  have hz : (pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + a + (i : ℤ) ^ 2 - i) *
      pp ^ (-((a : ℤ) ^ 2 + a)) =
        pp ^ (2 * ((a ^ 2 : ℕ) : ℤ)) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; have := two_choose i; push_cast at this ⊢; linarith
  field_simp
  linear_combination (2 * kf_R2 a * kf_R2 i * u (2 * i + 1)) * hz

lemma kf_summable_Z2t (ρ : K⸨X⸩) (hρ : Valued.v ρ = exp (-1)) : Summable (kf_Z2t ρ) :=
  (isBase_pp (K := K)).summable 0 fun t ↦ by
    have hp : Valued.v ((-ρ; kf_q)_(t + 1)) = 1 :=
      v_qPoch (by rw [Valuation.map_neg, hρ, ← exp_zero, exp_lt_exp]; norm_num) kf_v_q_lt.le _
    rw [kf_Z2t, map_div₀, map_mul, kf_v_pow_le ρ hρ, hp, kf_v_poch, mul_one, div_one, exp_le_exp]
    push_cast; nlinarith [sq_nonneg ((t : ℤ) - 1)]

lemma kf_summable_ζ2t : Summable (kf_ζ2t (K := K)) :=
  (isBase_pp (K := K)).summable 0 fun a ↦ by
    have hp : Valued.v ((-kf_q : K⸨X⸩); kf_q)_a = 1 :=
      v_qPoch (by rw [Valuation.map_neg]; exact kf_v_q_lt) kf_v_q_lt.le a
    rw [kf_ζ2t, map_div₀, map_mul, hp, kf_v_poch, mul_one, div_one, kf_q, ← pow_mul,
      Theorem31.v_pp_pow, exp_le_exp]
    push_cast; nlinarith [sq_nonneg ((a : ℤ) - 1)]

/-- `Z₂(ρ) = ρ·Σ_{t≥1} ρ^{2t²−2t}(−ρ; Q)_t/(Q; Q)_{2t−1}`. -/
noncomputable def kf_Z2 (ρ : K⸨X⸩) : K⸨X⸩ := ∑' a, kf_Z2t ρ a

/-- `ζ₂ = Σ_{a≥0} Q^{a²}(−Q; Q)_a/(Q; Q)_{2a}`. -/
noncomputable def kf_ζ2 : K⸨X⸩ := ∑' a, kf_ζ2t (K := K) a

lemma kf_hasSum_l2 (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    HasSum (fun j ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 1 0 (j, p))
      (kf_ζ2 * kf_UUo u - (kf_Z2 pp * kf_UU u pp + kf_Z2 (-pp) * kf_UU u (-pp)) / 2) := by
  have hE : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 1 0 (2 * a, p)) (kf_ζ2 * kf_UUo u) := by
    rw [kf_ζ2]
    convert kf_summable_ζ2t.hasSum.mul_right (kf_UUo u) using 1
    funext a
    refine (kf_fiber hu 1 0 (2 * a) a 0 (fun i ↦ kf_ζ2t a * kf_Uot u i) _ (fun M hM ↦ ?_)
      (fun i hi ↦ by omega) (fun i _ ↦ ?_) ((kf_summable_Uot hu).hasSum.mul_left _)).tsum_eq
    · refine sum_eq_zero fun d hd ↦ ?_
      have := mem_range.1 hd
      split_ifs
      · exact kf_T_zero _ _ _ _ _ (by omega)
      · rfl
    · rw [show i + a - 0 = a + i by omega, kf_l2_odd h2]
  have hO : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 1 0 (2 * a + 1, p))
      (-((kf_Z2 pp * kf_UU u pp + kf_Z2 (-pp) * kf_UU u (-pp)) / 2)) := by
    have h := ((((kf_summable_Z2t pp v_pp).hasSum.mul_right (kf_UU u pp)).add
      ((kf_summable_Z2t (-pp) kf_v_negpp).hasSum.mul_right (kf_UU u (-pp)))).div_const 2).neg
    rw [kf_Z2, kf_Z2]
    convert h using 1
    funext a
    have hU1 := (kf_summable_Ut hu pp v_pp).hasSum
    have hU2 := (kf_summable_Ut hu (-pp) kf_v_negpp).hasSum
    have hsum := (((hU1.mul_left (kf_Z2t pp a)).add (hU2.mul_left (kf_Z2t (-pp) a))).div_const
      2).neg
    refine (kf_fiber hu 1 0 (2 * a + 1) a 0 _ _ (fun M hM ↦ ?_) (fun i hi ↦ by omega)
      (fun i _ ↦ ?_) hsum).tsum_eq.trans ?_
    · refine sum_eq_zero fun d hd ↦ ?_
      have := mem_range.1 hd
      split_ifs
      · exact kf_T_zero _ _ _ _ _ (by omega)
      · rfl
    · rw [show i + a - 0 = a + i by omega, kf_l2_even h2]
    · rw [kf_UU, kf_UU]
  rw [sub_eq_add_neg]
  exact hE.even_add_odd hO

/-! ## `ℓ = 3` -/

/-- The term `t` of `Z₃(ρ) = ρ·Σ_{t≥0} ρ^{2t²+2t}(−ρ; Q)_t/(Q)_{2t}`. -/
noncomputable def kf_Z3t (ρ : K⸨X⸩) (t : ℕ) : K⸨X⸩ :=
  ρ ^ (2 * t ^ 2 + 2 * t + 1) * (-ρ; kf_q)_t / (kf_q; kf_q)_(2 * t)

/-- The term `a` of `ζ₃ = Q·Σ_{a≥0} Q^{a²+2a}(−Q; Q)_a/(Q)_{2a+1}`. -/
noncomputable def kf_ζ3t (a : ℕ) : K⸨X⸩ :=
  kf_q ^ ((a + 1) ^ 2) * (-kf_q; kf_q)_a / (kf_q; kf_q)_(2 * a + 1)

lemma kf_l3_even (h2 : (2 : K) ≠ 0) (t i : ℕ) (h : 1 ≤ t + i) :
    ∑ d ∈ range (t + i - 1 + 1), (if (t + i - 1 - d) % 2 = 0 then
      kf_T u 1 1 (2 * t) ((t + i - 1 - d) / 2) ((t + i - 1 - d) / 2 + d) else 0) =
      (kf_Z3t pp t * kf_Ut u pp i + kf_Z3t (-pp) t * kf_Ut u (-pp) i) / 2 := by
  rw [kf_pair1 1 1 (2 * t) (t + i - 1) le_rfl (by omega)
    (3 * (t : ℤ) ^ 2 + 2 * t + 1 + (i : ℤ) ^ 2 - 2 * i) (2 * (t : ℤ))
    (fun n₁ d hm ↦ by
      unfold kf_E
      have : (i : ℤ) = 2 * n₁ + d - t + 1 := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (t + i - 1) + 1 + 1 - 2 * t = 2 * i by omega,
    show t + i - 1 + 1 = t + i by omega]
  have hd := kf_even_dsum_p (K := K) 1 t i
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd, mul_div_cancel₀ _ (kf_two_ne h2)]
  simp only [kf_Z3t, kf_Ut]
  rw [kf_poch_pp, kf_poch_pp, kf_poch_npp, kf_poch_npp, kf_negpp_pow, kf_negpp_pow, kf_negpp_pow,
    kf_neg_one_sq, show 2 * t ^ 2 + 2 * t + 1 = 2 * (t ^ 2 + t) + 1 by ring,
    pow_succ (-1 : K⸨X⸩) (2 * (t ^ 2 + t)), pow_add (-1 : K⸨X⸩) i 1]
  have hq1 := kf_poch_ne (K := K) (2 * t)
  have hq2 := kf_poch_ne (K := K) (2 * i)
  have hp : (pp : K⸨X⸩) ^ (2 * i) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (t : ℤ) ^ 2 + 2 * t + 1 + (i : ℤ) ^ 2 - 2 * i) *
      pp ^ (-((t : ℤ) ^ 2)) * pp ^ (2 * i) = pp ^ (2 * (t ^ 2 + t) + 1) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero,
      ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring
  simp only [kf_neg_one_even, one_mul]
  field_simp
  linear_combination ((kf_P 1 t * kf_P 1 i - (-1) ^ i * (kf_P (-1) t * kf_P (-1) i)) *
    u (2 * i)) * hz

lemma kf_l3_odd (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + i + 1), (if (a + i - d) % 2 = 0 then
      kf_T u 1 1 (2 * a + 1) ((a + i - d) / 2) ((a + i - d) / 2 + d) else 0) =
      -(kf_ζ3t a * kf_Uot u i) := by
  rw [kf_pair1 1 1 (2 * a + 1) (a + i) le_rfl (by omega)
    (3 * (a : ℤ) ^ 2 + 5 * a + (i : ℤ) ^ 2 - i + 2) (2 * (a : ℤ) + 1)
    (fun n₁ d h ↦ by
      unfold kf_E
      have : (i : ℤ) = 2 * n₁ + d - a := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + i) + 1 + 1 - (2 * a + 1) = 2 * i + 1 by omega,
    show a + i + 1 = a + 1 + i by ring]
  have hd := kf_odd_dsum_p (K := K) 1 a i
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd]
  simp only [kf_ζ3t, kf_Uot]
  rw [kf_poch_R2, kf_poch_R2, pow_succ (-1 : K⸨X⸩) (2 * a), kf_neg_one_even, kf_q_pow, kf_q_pow]
  have hq1 := kf_poch_ne (K := K) (2 * a + 1)
  have hq2 := kf_poch_ne (K := K) (2 * i + 1)
  have hz : (pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + 5 * a + (i : ℤ) ^ 2 - i + 2) *
      pp ^ (-((a : ℤ) ^ 2 + a)) =
      pp ^ (2 * (((a + 1) ^ 2 : ℕ) : ℤ)) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; have := two_choose i; push_cast at this ⊢; linarith
  field_simp
  linear_combination (-2 * kf_R2 a * kf_R2 i * u (2 * i + 1)) * hz

lemma kf_summable_Z3t (ρ : K⸨X⸩) (hρ : Valued.v ρ = exp (-1)) : Summable (kf_Z3t ρ) :=
  (isBase_pp (K := K)).summable 0 fun t ↦ by
    have hp : Valued.v ((-ρ; kf_q)_t) = 1 :=
      v_qPoch (by rw [Valuation.map_neg, hρ, ← exp_zero, exp_lt_exp]; norm_num) kf_v_q_lt.le _
    rw [kf_Z3t, map_div₀, map_mul, kf_v_pow_le ρ hρ, hp, kf_v_poch, mul_one, div_one, exp_le_exp]
    push_cast; nlinarith [sq_nonneg ((t : ℤ) - 1)]

lemma kf_summable_ζ3t : Summable (kf_ζ3t (K := K)) :=
  (isBase_pp (K := K)).summable 0 fun a ↦ by
    have hp : Valued.v ((-kf_q : K⸨X⸩); kf_q)_a = 1 :=
      v_qPoch (by rw [Valuation.map_neg]; exact kf_v_q_lt) kf_v_q_lt.le a
    rw [kf_ζ3t, map_div₀, map_mul, hp, kf_v_poch, mul_one, div_one, kf_q, ← pow_mul,
      Theorem31.v_pp_pow, exp_le_exp]
    push_cast; nlinarith [sq_nonneg ((a : ℤ) - 1)]

/-- `Z₃(ρ) = ρ·Σ_{t≥0} ρ^{2t²+2t}(−ρ; Q)_t/(Q; Q)_{2t}`. -/
noncomputable def kf_Z3 (ρ : K⸨X⸩) : K⸨X⸩ := ∑' t, kf_Z3t ρ t

/-- `ζ₃ = Q·Σ_{a≥0} Q^{a²+2a}(−Q; Q)_a/(Q; Q)_{2a+1}`. -/
noncomputable def kf_ζ3 : K⸨X⸩ := ∑' a, kf_ζ3t (K := K) a

lemma kf_hasSum_l3 (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    HasSum (fun j ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 1 1 (j, p))
      ((kf_Z3 pp * kf_UU u pp + kf_Z3 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ3 * kf_UUo u) := by
  have hE : HasSum (fun t ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 1 1 (2 * t, p))
      ((kf_Z3 pp * kf_UU u pp + kf_Z3 (-pp) * kf_UU u (-pp)) / 2) := by
    have h := (((kf_summable_Z3t pp v_pp).hasSum.mul_right (kf_UU u pp)).add
      ((kf_summable_Z3t (-pp) kf_v_negpp).hasSum.mul_right (kf_UU u (-pp)))).div_const 2
    rw [kf_Z3, kf_Z3]
    convert h using 1
    funext t
    have hU1 := (kf_summable_Ut hu pp v_pp).hasSum
    have hU2 := (kf_summable_Ut hu (-pp) kf_v_negpp).hasSum
    have hsum := ((hU1.mul_left (kf_Z3t pp t)).add (hU2.mul_left (kf_Z3t (-pp) t))).div_const 2
    refine (kf_fiber hu 1 1 (2 * t) t 1 _ _ (fun M hM ↦ ?_) (fun i hi ↦ ?_)
      (fun i hi ↦ ?_) hsum).tsum_eq.trans ?_
    · refine sum_eq_zero fun d hd ↦ ?_
      have := mem_range.1 hd
      split_ifs
      · exact kf_T_zero _ _ _ _ _ (by omega)
      · rfl
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ t = 0 := by omega
      simp [kf_Z3t, kf_Ut]
    · rw [show i + t - 1 = t + i - 1 by omega, kf_l3_even h2 t i (by omega)]
    · rw [kf_UU, kf_UU]
  have hO : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_T3 (u := u) 1 1 (2 * a + 1, p))
      (-(kf_ζ3 * kf_UUo u)) := by
    rw [kf_ζ3]
    convert (kf_summable_ζ3t.hasSum.mul_right (kf_UUo u)).neg using 1
    funext a
    refine (kf_fiber hu 1 1 (2 * a + 1) a 0 (fun i ↦ -(kf_ζ3t a * kf_Uot u i)) _
      (fun M hM ↦ ?_) (fun i hi ↦ by omega) (fun i _ ↦ ?_)
      ((kf_summable_Uot hu).hasSum.mul_left _).neg).tsum_eq
    · refine sum_eq_zero fun d hd ↦ ?_
      have := mem_range.1 hd
      split_ifs
      · exact kf_T_zero _ _ _ _ _ (by omega)
      · rfl
    · rw [show i + a - 0 = a + i by omega, kf_l3_odd h2]
  rw [sub_eq_add_neg]
  exact hE.even_add_odd hO

/-! ## The formula for `F₃`

Step 5 of the proof: `R^{(3)}_{3,ℓ} = −Σ Q^{e₀′}[m − n₁ + c₁; c₁]/(Q)_c·Σ_{j=0}^{c} (−1)ʲ[c; j]·`
`Q^{j(j−1)/2+(2−m)j−c−1}u_{j−c−1}` with `c₁ = 2n₁ + χ₁ − 1`, `c = 2n₁ + 2m + χ − 2`,
`e₀′ = −n₁² − m² − (m − n₁)c₁ + mc`. Tuples with `c₁ < 0` do not occur: we write
`n₁ = n + (1 − χ₁)`, so `c₁ = 2n + 1 − χ₁ ≥ 0`, and `m = n₁ + d`. The sum over `j` has
`c + 1 = C` terms (`kf_C`, none when `c = −1`). -/

/-- `c + 1 = 2n₁ + 2m + χ − 1` for `n₁ = n + 1 − χ₁`, `m = n₁ + d`. -/
def kf_C (χ₁ χ₂ n d : ℕ) : ℕ :=
  2 * (n + (1 - χ₁)) + 2 * (n + (1 - χ₁) + d) + χ₁ + χ₂ - 1

/-- The exponent of `r` in the term `(j, n, d)` of `R^{(3)}_{3,ℓ}`:
`2e₀′ + j(j−1) + 2(2−m)j − 2c − 2`. -/
def kf_E3 (χ₁ χ₂ j n d : ℕ) : ℤ :=
  2 * (-((n : ℤ) + 1 - χ₁) ^ 2 - ((n : ℤ) + 1 - χ₁ + d) ^ 2 - (d : ℤ) * (2 * n + 1 - χ₁) +
    ((n : ℤ) + 1 - χ₁ + d) * (2 * ((n : ℤ) + 1 - χ₁) + 2 * ((n : ℤ) + 1 - χ₁ + d) + χ₁ + χ₂ - 2)) +
    (j : ℤ) * (j - 1) + 2 * (2 - ((n : ℤ) + 1 - χ₁ + d)) * j -
    2 * (2 * ((n : ℤ) + 1 - χ₁) + 2 * ((n : ℤ) + 1 - χ₁ + d) + χ₁ + χ₂ - 2) - 2

variable (u) in
/-- The term `(j, n, d)` of `R^{(3)}_{3,ℓ}`, for `j < C`. -/
noncomputable def kf_V (χ₁ χ₂ j n d : ℕ) : K⸨X⸩ :=
  -(qChoose (kf_q : K⸨X⸩) (d + (2 * n + (1 - χ₁))) (2 * n + (1 - χ₁)) /
    (kf_q; kf_q)_(kf_C χ₁ χ₂ n d - 1) *
    ((-1) ^ j * qChoose kf_q (kf_C χ₁ χ₂ n d - 1) j * (pp : K⸨X⸩) ^ kf_E3 χ₁ χ₂ j n d *
      u (kf_C χ₁ χ₂ n d - j)))

variable (u) in
/-- `R^{(3)}_{3,ℓ}` of v101 §1 (Step 5 of the proof of Theorem 125). -/
noncomputable def kf_R3 (χ₁ χ₂ : ℕ) : K⸨X⸩ :=
  ∑' p : ℕ × ℕ, ∑ j ∈ range (kf_C χ₁ χ₂ p.1 p.2), kf_V u χ₁ χ₂ j p.1 p.2

variable (u) in
/-- The terms as a family over `(j, (n, d))`, zero for `j ≥ C`. -/
noncomputable def kf_V3 (χ₁ χ₂ : ℕ) (x : ℕ × ℕ × ℕ) : K⸨X⸩ :=
  if x.1 < kf_C χ₁ χ₂ x.2.1 x.2.2 then kf_V u χ₁ χ₂ x.1 x.2.1 x.2.2 else 0

lemma kf_E3_ge (χ₁ χ₂ j n d : ℕ) (h1 : χ₁ ≤ 1) (h2 : χ₂ ≤ 1) :
    ((n + d + j : ℕ) : ℤ) ≤ kf_E3 χ₁ χ₂ j n d + 14 := by
  unfold kf_E3
  push_cast
  interval_cases χ₁ <;> interval_cases χ₂ <;> push_cast <;>
    nlinarith [sq_nonneg ((j : ℤ) - d - n), sq_nonneg (2 * (d : ℤ) - 3),
      sq_nonneg (2 * (n : ℤ) - 3), sq_nonneg ((d : ℤ) - 2), sq_nonneg ((n : ℤ) - 2),
      sq_nonneg ((n : ℤ) + d - 2)]

lemma kf_v_V (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ j n d : ℕ) :
    Valued.v (kf_V u χ₁ χ₂ j n d) ≤ exp (-kf_E3 χ₁ χ₂ j n d) := by
  rw [kf_V, Valuation.map_neg, map_mul, map_div₀, kf_v_poch, div_one, map_mul, map_mul, map_mul,
    map_pow, Valuation.map_neg, map_one, one_pow, one_mul, V61.v_pp_zpow]
  calc _ ≤ 1 * (1 * exp (-kf_E3 χ₁ χ₂ j n d) * 1) := by
        gcongr
        · exact kf_v_qChoose _ _
        · exact kf_v_qChoose _ _
        · exact hu _
    _ = _ := by rw [one_mul, one_mul, mul_one]

lemma kf_summable_V3 (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ : ℕ) (h1 : χ₁ ≤ 1) (h2 : χ₂ ≤ 1) :
    Summable (kf_V3 u χ₁ χ₂) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℕ × ℕ | kf_E3 χ₁ χ₂ x.1 x.2.1 x.2.2 < D}.Finite := by
    refine ((Set.finite_Iio (D + 14).toNat).prod ((Set.finite_Iio (D + 14).toNat).prod
      (Set.finite_Iio (D + 14).toNat))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    have := kf_E3_ge χ₁ χ₂ x.1 x.2.1 x.2.2 h1 h2
    simp only [Set.mem_prod, Set.mem_Iio]
    push_cast at this
    omega
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
  unfold kf_V3
  split_ifs
  · calc _ ≤ exp (-kf_E3 χ₁ χ₂ x.1 x.2.1 x.2.2) := kf_v_V hu _ _ _ _ _
      _ ≤ exp (-D) := by rw [exp_le_exp]; omega
  · simp

lemma kf_hasSum_R3 (hu : ∀ κ, Valued.v (u κ) ≤ 1) (χ₁ χ₂ : ℕ) (h1 : χ₁ ≤ 1) (h2 : χ₂ ≤ 1) :
    HasSum (kf_V3 u χ₁ χ₂) (kf_R3 u χ₁ χ₂) := by
  have hs := kf_summable_V3 hu χ₁ χ₂ h1 h2
  have h1 : HasSum (kf_V3 u χ₁ χ₂ ∘ Equiv.prodComm (ℕ × ℕ) ℕ) (∑' x, kf_V3 u χ₁ χ₂ x) :=
    (Equiv.hasSum_iff _).2 hs.hasSum
  have h2 : HasSum (fun p : ℕ × ℕ ↦ ∑ j ∈ range (kf_C χ₁ χ₂ p.1 p.2), kf_V u χ₁ χ₂ j p.1 p.2)
      (∑' x, kf_V3 u χ₁ χ₂ x) := by
    refine h1.prod_fiberwise fun p ↦ ?_
    have e : ∑ j ∈ range (kf_C χ₁ χ₂ p.1 p.2), kf_V u χ₁ χ₂ j p.1 p.2 =
        ∑ j ∈ range (kf_C χ₁ χ₂ p.1 p.2), kf_V3 u χ₁ χ₂ (j, p) :=
      sum_congr rfl fun j hj ↦ by simp only [kf_V3]; rw [ite_eq_left (mem_range.1 hj)]
    rw [e]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    change kf_V3 u χ₁ χ₂ (j, p) = 0
    unfold kf_V3
    rw [ite_eq_right]
    exact fun h ↦ absurd (mem_range.2 h) hj
  rw [kf_R3, h2.tsum_eq]
  exact hs.hasSum

/-- The term of `R^{(3)}_{3,ℓ}` for `j < C`, with `N = 2n + d + 1 − χ₁`. -/
lemma kf_V_eq (χ₁ χ₂ j n d : ℕ) (hj : j < kf_C χ₁ χ₂ n d) :
    kf_V u χ₁ χ₂ j n d = -((-1) ^ j * (pp : K⸨X⸩) ^ kf_E3 χ₁ χ₂ j n d /
      ((kf_q; kf_q)_j * (kf_q; kf_q)_(kf_C χ₁ χ₂ n d - 1 - j)) *
      u (kf_C χ₁ χ₂ n d - j) * qChoose kf_q (2 * n + d + (1 - χ₁)) d) := by
  unfold kf_V
  rw [show d + (2 * n + (1 - χ₁)) = 2 * n + d + (1 - χ₁) by ring,
    show 2 * n + (1 - χ₁) = 2 * n + d + (1 - χ₁) - d by omega, qChoose_symm (by omega)]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (kf_q : K⸨X⸩))
    (show j ≤ kf_C χ₁ χ₂ n d - 1 by omega)
  rw [← hP]
  have h1 := kf_poch_ne (K := K) j
  have h2 := kf_poch_ne (K := K) (kf_C χ₁ χ₂ n d - 1 - j)
  have h3 := kf_qChoose_ne (K := K) _ j (show j ≤ kf_C χ₁ χ₂ n d - 1 by omega)
  field_simp

/-- The sum over `d` of `R^{(3)}_{3,ℓ}` at fixed `j` and `M = 2n + d`, `N = M + 1 − χ₁`. -/
lemma kf_pair3 (χ₁ χ₂ j M : ℕ) (hχ : χ₁ ≤ 1)
    (hj : j < 2 * M + 4 * (1 - χ₁) + χ₁ + χ₂ - 1) (R s' : ℤ)
    (hE : ∀ n d : ℕ, 2 * n + d = M → kf_E3 χ₁ χ₂ j n d = R + ((d : ℤ) ^ 2 - s' * d)) :
    ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then kf_V3 u χ₁ χ₂ (j, ((M - d) / 2, d)) else 0) =
      -((-1) ^ j * (pp : K⸨X⸩) ^ R / ((kf_q; kf_q)_j *
        (kf_q; kf_q)_(2 * M + 4 * (1 - χ₁) + χ₁ + χ₂ - 1 - 1 - j)) *
        u (2 * M + 4 * (1 - χ₁) + χ₁ + χ₂ - 1 - j)) *
        ∑ d ∈ range (M + (1 - χ₁) + 1), (if (M + (1 - χ₁) + (1 - χ₁) - d) % 2 = 0 then
          (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - s' * d) * qChoose kf_q (M + (1 - χ₁)) d else 0) := by
  have hext : ∑ d ∈ range (M + (1 - χ₁) + 1), (if (M + (1 - χ₁) + (1 - χ₁) - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - s' * d) * qChoose kf_q (M + (1 - χ₁)) d else 0) =
      ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
      (pp : K⸨X⸩) ^ ((d : ℤ) ^ 2 - s' * d) * qChoose kf_q (M + (1 - χ₁)) d else 0) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hχ with h | h <;> subst h
    · rw [show M + (1 - 0) + 1 = M + 1 + 1 by omega, sum_range_succ, ite_eq_right (by omega),
        add_zero]
      refine sum_congr rfl fun d hd ↦ ?_
      have := mem_range.1 hd
      by_cases h : (M - d) % 2 = 0
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    · simp
  rw [hext, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd := mem_range.1 hd
  by_cases h : (M - d) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    have hm : 2 * ((M - d) / 2) + d = M := by omega
    have hC : kf_C χ₁ χ₂ ((M - d) / 2) d = 2 * M + 4 * (1 - χ₁) + χ₁ + χ₂ - 1 := by
      unfold kf_C; omega
    simp only [kf_V3]
    rw [hC, ite_eq_left hj, kf_V_eq _ _ _ _ _ (by rw [hC]; exact hj), hE _ _ hm,
      zpow_add₀ pp_ne_zero, hC, show 2 * ((M - d) / 2) + d + (1 - χ₁) = M + (1 - χ₁) by omega,
      show 2 * M + 4 * (1 - χ₁) + χ₁ + χ₂ - 1 - 1 - j =
        2 * M + 4 * (1 - χ₁) + χ₁ + χ₂ - 1 - 1 - j from rfl]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- A fibre of a family over `(n, d)` regrouped by `M = 2n + d`: if the sum over `d` at
`M = i + X − k` is `f i`, and vanishes below, the family has the sum of `f`. -/
lemma kf_fiber_gen {g : ℕ → ℕ → K⸨X⸩} (hs : Summable fun p : ℕ × ℕ ↦ g p.1 p.2) (X k : ℕ)
    (f : ℕ → K⸨X⸩) (F : K⸨X⸩)
    (hz : ∀ M, M + k < X → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then g ((M - d) / 2) d
      else 0) = 0)
    (hf0 : ∀ i, i + X < k → f i = 0)
    (hpair : ∀ i, k ≤ i + X → ∑ d ∈ range (i + X - k + 1), (if (i + X - k - d) % 2 = 0 then
      g ((i + X - k - d) / 2) d else 0) = f i)
    (hF : HasSum f F) :
    HasSum (fun p : ℕ × ℕ ↦ g p.1 p.2) F := by
  have hreg := kf_regroup hs
  rw [← hasSum_nat_add_iff' (X - k)] at hreg
  rw [sum_eq_zero (fun M hM ↦ hz M (by have := mem_range.1 hM; omega)), sub_zero] at hreg
  rw [← hasSum_nat_add_iff' (k - X), sum_eq_zero (fun i hi ↦ hf0 i (by
    have := mem_range.1 hi; omega)), sub_zero] at hF
  have e : ∀ i, f (i + (k - X)) = ∑ d ∈ range (i + (X - k) + 1), (if (i + (X - k) - d) % 2 = 0
      then g ((i + (X - k) - d) / 2) d else 0) := by
    intro i
    rw [← hpair (i + (k - X)) (by omega), show i + (k - X) + X - k = i + (X - k) by omega]
  simp_rw [e] at hF
  rw [← hreg.unique hF]
  exact hs.hasSum

variable (u) in
/-- The term `i` of `𝔙(ρ) = Σ_{i≥0} ρ^{i²−4i}(−ρ; Q)_i·u_{−2i−1}/(Q)_{2i}`. -/
noncomputable def kf_Vt (ρ : K⸨X⸩) (i : ℕ) : K⸨X⸩ :=
  ρ ^ (i ^ 2) * (-ρ; kf_q)_i * u (2 * i + 1) / ((kf_q; kf_q)_(2 * i) * ρ ^ (4 * i))

variable (u) in
/-- The term `i` (for `i + 1`) of `𝔙° = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}·u_{−2i}/(Q)_{2i−1}`. -/
noncomputable def kf_Vot (i : ℕ) : K⸨X⸩ :=
  kf_q ^ (i.choose 2) * (-kf_q; kf_q)_i * u (2 * i + 2) /
    ((kf_q; kf_q)_(2 * i + 1) * kf_q ^ (i + 2))

lemma kf_F3_l1_even (h2 : (2 : K) ≠ 0) (t i : ℕ) (h : 1 ≤ t + i) :
    ∑ d ∈ range (t + i - 1 + 1), (if (t + i - 1 - d) % 2 = 0 then
      kf_V3 u 0 0 (2 * t, ((t + i - 1 - d) / 2, d)) else 0) =
      -((kf_Z1t pp t * kf_Vt u pp i / pp ^ 3 +
        kf_Z1t (-pp) t * kf_Vt u (-pp) i / (-pp) ^ 3) / 2) := by
  rw [kf_pair3 0 0 (2 * t) (t + i - 1) zero_le_one (by omega)
    (3 * (t : ℤ) ^ 2 + (i : ℤ) ^ 2 - 4 * i - 3) (2 * (t : ℤ))
    (fun n d hm ↦ by
      unfold kf_E3
      have : (i : ℤ) = 2 * n + d - t + 1 := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (t + i - 1) + 4 * (1 - 0) + 0 + 0 - 1 - 1 - 2 * t = 2 * i by omega,
    show 2 * (t + i - 1) + 4 * (1 - 0) + 0 + 0 - 1 - 2 * t = 2 * i + 1 by omega,
    show t + i - 1 + (1 - 0) = t + i by omega, show (1 - 0 : ℕ) = 1 from rfl]
  have hd := kf_even_dsum_p (K := K) 1 t i
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd, mul_neg, mul_div_cancel₀ _ (kf_two_ne h2)]
  simp only [kf_Z1t, kf_Vt]
  rw [show (-(pp : K⸨X⸩)) ^ 3 = -(pp ^ 3) by ring, div_neg]
  rw [kf_poch_pp, kf_poch_pp, kf_poch_npp, kf_poch_npp, kf_negpp_pow, kf_negpp_pow, kf_negpp_pow,
    kf_neg_one_sq, show 4 * i = 2 * (2 * i) by ring, pow_add (-1 : K⸨X⸩) i 1]
  have hq1 := kf_poch_ne (K := K) (2 * t)
  have hq2 := kf_poch_ne (K := K) (2 * i)
  have hp : (pp : K⸨X⸩) ^ (2 * (2 * i)) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have hp3 : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (t : ℤ) ^ 2 + (i : ℤ) ^ 2 - 4 * i - 3) *
      pp ^ (-((t : ℤ) ^ 2)) * (pp ^ 3 * pp ^ (2 * (2 * i))) = pp ^ (2 * t ^ 2) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero,
      ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring
  simp only [kf_neg_one_even, one_mul]
  field_simp
  linear_combination (-(kf_P 1 t * kf_P 1 i - (-1) ^ i * (kf_P (-1) t * kf_P (-1) i)) *
    u (2 * i + 1)) * hz

lemma kf_F3_l1_odd (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + i + 1), (if (a + i - d) % 2 = 0 then
      kf_V3 u 0 0 (2 * a + 1, ((a + i - d) / 2, d)) else 0) = kf_ζ1t a * kf_Vot u i := by
  rw [kf_pair3 0 0 (2 * a + 1) (a + i) zero_le_one (by omega)
    (3 * (a : ℤ) ^ 2 + 3 * a + (i : ℤ) ^ 2 - 3 * i - 4) (2 * (a : ℤ) + 1)
    (fun n d hm ↦ by
      unfold kf_E3
      have : (i : ℤ) = 2 * n + d - a := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + i) + 4 * (1 - 0) + 0 + 0 - 1 - 1 - (2 * a + 1) = 2 * i + 1 by omega,
    show 2 * (a + i) + 4 * (1 - 0) + 0 + 0 - 1 - (2 * a + 1) = 2 * i + 2 by omega,
    show a + i + (1 - 0) = a + 1 + i by omega, show (1 - 0 : ℕ) = 1 from rfl]
  have hd := kf_odd_dsum_p (K := K) 1 a i
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd]
  simp only [kf_ζ1t, kf_Vot]
  rw [kf_poch_R2, kf_poch_R2, pow_succ (-1 : K⸨X⸩) (2 * a), kf_neg_one_even, kf_q_pow, kf_q_pow,
    kf_q_pow]
  have hq1 := kf_poch_ne (K := K) (2 * a + 1)
  have hq2 := kf_poch_ne (K := K) (2 * i + 1)
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + 3 * a + (i : ℤ) ^ 2 - 3 * i - 4) *
      pp ^ (-((a : ℤ) ^ 2 + a)) * pp ^ (2 * ((i + 2 : ℕ) : ℤ)) =
      pp ^ (2 * ((a ^ 2 + a : ℕ) : ℤ)) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; have := two_choose i; push_cast at this ⊢; linarith
  field_simp
  linear_combination (2 * kf_R2 a * kf_R2 i * u (2 * i + 2)) * hz

lemma kf_F3_l2_even (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + 1 + i + 1), (if (a + 1 + i - d) % 2 = 0 then
      kf_V3 u 1 0 (2 * a + 1, ((a + 1 + i - d) / 2, d)) else 0) =
      (kf_Z2t pp a * kf_Vt u pp i / pp ^ 3 + kf_Z2t (-pp) a * kf_Vt u (-pp) i / (-pp) ^ 3) / 2 := by
  rw [kf_pair3 1 0 (2 * a + 1) (a + 1 + i) le_rfl (by omega)
    (3 * ((a : ℤ) + 1) ^ 2 - 2 * (a + 1) - 2 + (i : ℤ) ^ 2 - 4 * i) (2 * ((a + 1 : ℕ) : ℤ))
    (fun n d hm ↦ by
      unfold kf_E3
      have : (i : ℤ) = 2 * n + d - a - 1 := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + 1 + i) + 4 * (1 - 1) + 1 + 0 - 1 - 1 - (2 * a + 1) = 2 * i by omega,
    show 2 * (a + 1 + i) + 4 * (1 - 1) + 1 + 0 - 1 - (2 * a + 1) = 2 * i + 1 by omega,
    show (1 - 1 : ℕ) = 0 from rfl, add_zero, add_zero]
  have hd := kf_even_dsum_p (K := K) 0 (a + 1) i
  simp only [add_zero] at hd
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd, mul_div_cancel₀ _ (kf_two_ne h2)]
  simp only [kf_Z2t, kf_Vt]
  rw [show (-(pp : K⸨X⸩)) ^ 3 = -(pp ^ 3) by ring, div_neg]
  rw [kf_poch_pp, kf_poch_pp, kf_poch_npp, kf_poch_npp, kf_negpp_pow, kf_negpp_pow, kf_negpp_pow,
    kf_neg_one_sq, show 4 * i = 2 * (2 * i) by ring, pow_succ (-1 : K⸨X⸩) (2 * a),
    show 2 * a ^ 2 + 2 * a + 1 = 2 * (a ^ 2 + a) + 1 by ring,
    pow_succ (-1 : K⸨X⸩) (2 * (a ^ 2 + a))]
  have hq1 := kf_poch_ne (K := K) (2 * a + 1)
  have hq2 := kf_poch_ne (K := K) (2 * i)
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * ((a : ℤ) + 1) ^ 2 - 2 * (a + 1) - 2 + (i : ℤ) ^ 2 - 4 * i) *
      pp ^ (-(((a + 1 : ℕ) : ℤ) ^ 2)) * (pp ^ 3 * pp ^ (2 * (2 * i))) =
      pp ^ (2 * (a ^ 2 + a) + 1) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero,
      ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring
  simp only [kf_neg_one_even, one_mul]
  field_simp
  linear_combination ((kf_P 1 (a + 1) * kf_P 1 i + (-1) ^ i * (kf_P (-1) (a + 1) * kf_P (-1) i)) *
    u (2 * i + 1)) * hz

lemma kf_F3_l2_odd (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + 1 + i + 1), (if (a + 1 + i - d) % 2 = 0 then
      kf_V3 u 1 0 (2 * a, ((a + 1 + i - d) / 2, d)) else 0) = -(kf_ζ2t a * kf_Vot u i) := by
  rw [kf_pair3 1 0 (2 * a) (a + 1 + i) le_rfl (by omega)
    (3 * (a : ℤ) ^ 2 + a + (i : ℤ) ^ 2 - 3 * i - 4) (2 * (a : ℤ) + 1)
    (fun n d hm ↦ by
      unfold kf_E3
      have : (i : ℤ) = 2 * n + d - a - 1 := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + 1 + i) + 4 * (1 - 1) + 1 + 0 - 1 - 1 - 2 * a = 2 * i + 1 by omega,
    show 2 * (a + 1 + i) + 4 * (1 - 1) + 1 + 0 - 1 - 2 * a = 2 * i + 2 by omega,
    show (1 - 1 : ℕ) = 0 from rfl, add_zero, add_zero]
  have hd := kf_odd_dsum_p (K := K) 0 a i
  simp only [add_zero] at hd
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd]
  simp only [kf_ζ2t, kf_Vot]
  rw [kf_poch_R2, kf_poch_R2, kf_neg_one_even, kf_q_pow, kf_q_pow, kf_q_pow]
  have hq1 := kf_poch_ne (K := K) (2 * a)
  have hq2 := kf_poch_ne (K := K) (2 * i + 1)
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + a + (i : ℤ) ^ 2 - 3 * i - 4) *
      pp ^ (-((a : ℤ) ^ 2 + a)) * pp ^ (2 * ((i + 2 : ℕ) : ℤ)) =
      pp ^ (2 * ((a ^ 2 : ℕ) : ℤ)) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; have := two_choose i; push_cast at this ⊢; linarith
  field_simp
  linear_combination (-2 * kf_R2 a * kf_R2 i * u (2 * i + 2)) * hz

lemma kf_F3_l3_even (h2 : (2 : K) ≠ 0) (t i : ℕ) :
    ∑ d ∈ range (t + i + 1), (if (t + i - d) % 2 = 0 then
      kf_V3 u 1 1 (2 * t, ((t + i - d) / 2, d)) else 0) =
      -((kf_Z3t pp t * kf_Vt u pp i / pp ^ 3 +
        kf_Z3t (-pp) t * kf_Vt u (-pp) i / (-pp) ^ 3) / 2) := by
  rw [kf_pair3 1 1 (2 * t) (t + i) le_rfl (by omega)
    (3 * (t : ℤ) ^ 2 + 2 * t - 2 + (i : ℤ) ^ 2 - 4 * i) (2 * (t : ℤ))
    (fun n d hm ↦ by
      unfold kf_E3
      have : (i : ℤ) = 2 * n + d - t := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (t + i) + 4 * (1 - 1) + 1 + 1 - 1 - 1 - 2 * t = 2 * i by omega,
    show 2 * (t + i) + 4 * (1 - 1) + 1 + 1 - 1 - 2 * t = 2 * i + 1 by omega,
    show (1 - 1 : ℕ) = 0 from rfl, add_zero, add_zero]
  have hd := kf_even_dsum_p (K := K) 0 t i
  simp only [add_zero] at hd
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd, mul_neg, mul_div_cancel₀ _ (kf_two_ne h2)]
  simp only [kf_Z3t, kf_Vt]
  rw [show (-(pp : K⸨X⸩)) ^ 3 = -(pp ^ 3) by ring, div_neg]
  rw [kf_poch_pp, kf_poch_pp, kf_poch_npp, kf_poch_npp, kf_negpp_pow, kf_negpp_pow, kf_negpp_pow,
    kf_neg_one_sq, show 4 * i = 2 * (2 * i) by ring,
    show 2 * t ^ 2 + 2 * t + 1 = 2 * (t ^ 2 + t) + 1 by ring,
    pow_succ (-1 : K⸨X⸩) (2 * (t ^ 2 + t))]
  have hq1 := kf_poch_ne (K := K) (2 * t)
  have hq2 := kf_poch_ne (K := K) (2 * i)
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (t : ℤ) ^ 2 + 2 * t - 2 + (i : ℤ) ^ 2 - 4 * i) *
      pp ^ (-((t : ℤ) ^ 2)) * (pp ^ 3 * pp ^ (2 * (2 * i))) =
      pp ^ (2 * (t ^ 2 + t) + 1) * pp ^ (i ^ 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero,
      ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; push_cast; ring
  simp only [kf_neg_one_even, one_mul]
  field_simp
  linear_combination (-(kf_P 1 t * kf_P 1 i + (-1) ^ i * (kf_P (-1) t * kf_P (-1) i)) *
    u (2 * i + 1)) * hz

lemma kf_F3_l3_odd (h2 : (2 : K) ≠ 0) (a i : ℕ) :
    ∑ d ∈ range (a + 1 + i + 1), (if (a + 1 + i - d) % 2 = 0 then
      kf_V3 u 1 1 (2 * a + 1, ((a + 1 + i - d) / 2, d)) else 0) = kf_ζ3t a * kf_Vot u i := by
  rw [kf_pair3 1 1 (2 * a + 1) (a + 1 + i) le_rfl (by omega)
    (3 * (a : ℤ) ^ 2 + 5 * a + (i : ℤ) ^ 2 - 3 * i - 2) (2 * (a : ℤ) + 1)
    (fun n d hm ↦ by
      unfold kf_E3
      have : (i : ℤ) = 2 * n + d - a - 1 := by omega
      rw [this]; push_cast; ring)]
  rw [show 2 * (a + 1 + i) + 4 * (1 - 1) + 1 + 1 - 1 - 1 - (2 * a + 1) = 2 * i + 1 by omega,
    show 2 * (a + 1 + i) + 4 * (1 - 1) + 1 + 1 - 1 - (2 * a + 1) = 2 * i + 2 by omega,
    show (1 - 1 : ℕ) = 0 from rfl, add_zero, add_zero]
  have hd := kf_odd_dsum_p (K := K) 0 a i
  simp only [add_zero] at hd
  apply mul_left_cancel₀ (kf_two_ne h2)
  rw [mul_left_comm, hd]
  simp only [kf_ζ3t, kf_Vot]
  rw [kf_poch_R2, kf_poch_R2, pow_succ (-1 : K⸨X⸩) (2 * a), kf_neg_one_even, kf_q_pow, kf_q_pow,
    kf_q_pow]
  have hq1 := kf_poch_ne (K := K) (2 * a + 1)
  have hq2 := kf_poch_ne (K := K) (2 * i + 1)
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have hz : (pp : K⸨X⸩) ^ (3 * (a : ℤ) ^ 2 + 5 * a + (i : ℤ) ^ 2 - 3 * i - 2) *
      pp ^ (-((a : ℤ) ^ 2 + a)) * pp ^ (2 * ((i + 2 : ℕ) : ℤ)) =
      pp ^ (2 * (((a + 1) ^ 2 : ℕ) : ℤ)) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
    congr 1; have := two_choose i; push_cast at this ⊢; linarith
  field_simp
  linear_combination (2 * kf_R2 a * kf_R2 i * u (2 * i + 2)) * hz

lemma kf_summable_Vt (hu : ∀ κ, Valued.v (u κ) ≤ 1) (ρ : K⸨X⸩) (hρ : Valued.v ρ = exp (-1)) :
    Summable (kf_Vt u ρ) :=
  (isBase_pp (K := K)).summable 7 fun i ↦ by
    have hp : Valued.v ((-ρ; kf_q)_i) = 1 :=
      v_qPoch (by rw [Valuation.map_neg, hρ, ← exp_zero, exp_lt_exp]; norm_num) kf_v_q_lt.le i
    rw [kf_Vt, map_div₀, map_mul, map_mul, map_mul, kf_v_pow_le ρ hρ, kf_v_pow_le ρ hρ, hp,
      kf_v_poch, one_mul, mul_one]
    calc exp (-((i ^ 2 : ℕ) : ℤ)) * Valued.v (u (2 * i + 1)) / exp (-((4 * i : ℕ) : ℤ))
        ≤ exp (-((i ^ 2 : ℕ) : ℤ)) * 1 / exp (-((4 * i : ℕ) : ℤ)) := by
          gcongr <;> first | exact hu _ | exact zero_le
      _ = exp (-((i ^ 2 : ℕ) : ℤ) - -((4 * i : ℕ) : ℤ)) := by rw [mul_one, exp_sub]
      _ ≤ _ := by
          rw [exp_le_exp]; push_cast; nlinarith [sq_nonneg (2 * (i : ℤ) - 5)]

lemma kf_summable_Vot (hu : ∀ κ, Valued.v (u κ) ≤ 1) : Summable (kf_Vot u) :=
  (isBase_pp (K := K)).summable 8 fun i ↦ by
    have hp : Valued.v ((-kf_q : K⸨X⸩); kf_q)_i = 1 :=
      v_qPoch (by rw [Valuation.map_neg]; exact kf_v_q_lt) kf_v_q_lt.le i
    rw [kf_Vot, map_div₀, map_mul, map_mul, map_mul, hp, kf_v_poch, mul_one, one_mul, kf_q,
      ← pow_mul, ← pow_mul, Theorem31.v_pp_pow, Theorem31.v_pp_pow]
    calc exp (-((2 * i.choose 2 : ℕ) : ℤ)) * Valued.v (u (2 * i + 2)) /
          exp (-((2 * (i + 2) : ℕ) : ℤ))
        ≤ exp (-((2 * i.choose 2 : ℕ) : ℤ)) * 1 / exp (-((2 * (i + 2) : ℕ) : ℤ)) := by
          gcongr <;> first | exact hu _ | exact zero_le
      _ = exp (-((2 * i.choose 2 : ℕ) : ℤ) - -((2 * (i + 2) : ℕ) : ℤ)) := by
          rw [mul_one, exp_sub]
      _ ≤ _ := by
          rw [exp_le_exp]
          have := two_choose i
          push_cast at this ⊢
          nlinarith [sq_nonneg ((i : ℤ) - 2)]

variable (u) in
/-- `𝔙(ρ) = Σ_{i≥0} ρ^{i²−4i}(−ρ; Q)_i·u_{−2i−1}/(Q)_{2i}`. -/
noncomputable def kf_VV (ρ : K⸨X⸩) : K⸨X⸩ := ∑' i, kf_Vt u ρ i

variable (u) in
/-- `𝔙° = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}·u_{−2i}/(Q)_{2i−1}`. -/
noncomputable def kf_VVo : K⸨X⸩ := ∑' i, kf_Vot u i

lemma kf_V3_zero (χ₁ χ₂ j n d : ℕ) (h : kf_C χ₁ χ₂ n d ≤ j) : kf_V3 u χ₁ χ₂ (j, (n, d)) = 0 := by
  unfold kf_V3
  rw [ite_eq_right]
  intro h'
  exact absurd h' (by simpa using h)

lemma kf_V3_lower (χ₁ χ₂ j M : ℕ) (h : ∀ d ≤ M, (M - d) % 2 = 0 →
    kf_C χ₁ χ₂ ((M - d) / 2) d ≤ j) :
    ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then kf_V3 u χ₁ χ₂ (j, ((M - d) / 2, d))
      else 0) = 0 := by
  refine sum_eq_zero fun d hd ↦ ?_
  have := mem_range.1 hd
  split_ifs with h'
  · exact kf_V3_zero _ _ _ _ _ (h d (by omega) h')
  · rfl

/-- The `r⁻³`-weighted even part of a fibre: the sum over `i` of `Z(±r)·𝔙(±r)`. -/
lemma kf_hasSum_ZV (hu : ∀ κ, Valued.v (u κ) ≤ 1) (z₁ z₂ : K⸨X⸩) :
    HasSum (fun i ↦ (z₁ * kf_Vt u pp i / pp ^ 3 + z₂ * kf_Vt u (-pp) i / (-pp) ^ 3) / 2)
      ((z₁ * kf_VV u pp / pp ^ 3 + z₂ * kf_VV u (-pp) / (-pp) ^ 3) / 2) :=
  ((((kf_summable_Vt hu pp v_pp).hasSum.mul_left z₁).div_const _).add
    (((kf_summable_Vt hu (-pp) kf_v_negpp).hasSum.mul_left z₂).div_const _)).div_const 2

lemma kf_hasSum_ZV2 {Z : ℕ → K⸨X⸩ → K⸨X⸩} (hZ1 : Summable fun t ↦ Z t pp)
    (hZ2 : Summable fun t ↦ Z t (-pp)) (A B : K⸨X⸩) :
    HasSum (fun t ↦ (Z t pp * A / pp ^ 3 + Z t (-pp) * B / (-pp) ^ 3) / 2)
      (((∑' t, Z t pp) * A / pp ^ 3 + (∑' t, Z t (-pp)) * B / (-pp) ^ 3) / 2) :=
  (((hZ1.hasSum.mul_right A).div_const _).add ((hZ2.hasSum.mul_right B).div_const _)).div_const 2

lemma kf_hasSum_F3_l1 (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    HasSum (kf_V3 u 0 0) (-((kf_Z1 pp * kf_VV u pp / pp ^ 3 +
      kf_Z1 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2) + kf_ζ1 * kf_VVo u) := by
  have hs := kf_summable_V3 hu 0 0 zero_le_one zero_le_one
  have hF := hs.hasSum.prod_fiberwise fun j ↦ (hs.prod_factor j).hasSum
  have hE : HasSum (fun t ↦ ∑' p : ℕ × ℕ, kf_V3 u 0 0 (2 * t, p))
      (-((kf_Z1 pp * kf_VV u pp / pp ^ 3 + kf_Z1 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2)) := by
    have h := (kf_hasSum_ZV2 (Z := fun t ρ ↦ kf_Z1t ρ t) (kf_summable_Z1t pp v_pp)
      (kf_summable_Z1t (-pp) kf_v_negpp) (kf_VV u pp) (kf_VV u (-pp))).neg
    rw [kf_Z1, kf_Z1]
    convert h using 1
    funext t
    have hst : Summable fun p : ℕ × ℕ ↦ kf_V3 u 0 0 (2 * t, (p.1, p.2)) := hs.prod_factor (2 * t)
    have hz : ∀ M, M + 1 < t → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
        kf_V3 u 0 0 (2 * t, ((M - d) / 2, d)) else 0) = 0 := fun M hM ↦
      kf_V3_lower 0 0 (2 * t) M fun d hd _ ↦ by unfold kf_C; omega
    have hZV := (kf_hasSum_ZV hu (kf_Z1t pp t) (kf_Z1t (-pp) t)).neg
    refine (kf_fiber_gen (g := fun n d ↦ kf_V3 u 0 0 (2 * t, (n, d))) hst t 1 _ _ hz
      (fun i hi ↦ ?_) (fun i hi ↦ ?_) hZV).tsum_eq
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ t = 0 := by omega
      simp only [kf_Z1t, kf_Vt]
      rw [show (-(pp : K⸨X⸩)) ^ 3 = -(pp ^ 3) by ring]
      simp only [pow_zero, mul_zero, zero_add, mul_one, div_one, qPochhammer_zero, div_neg]
      norm_num
    · rw [show i + t - 1 = t + i - 1 by omega, kf_F3_l1_even h2 t i (by omega)]
  have hO : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_V3 u 0 0 (2 * a + 1, p)) (kf_ζ1 * kf_VVo u) := by
    rw [kf_ζ1]
    convert kf_summable_ζ1t.hasSum.mul_right (kf_VVo u) using 1
    funext a
    have hst : Summable fun p : ℕ × ℕ ↦ kf_V3 u 0 0 (2 * a + 1, (p.1, p.2)) :=
      hs.prod_factor (2 * a + 1)
    have hz : ∀ M, M + 0 < a → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
        kf_V3 u 0 0 (2 * a + 1, ((M - d) / 2, d)) else 0) = 0 := fun M hM ↦
      kf_V3_lower 0 0 (2 * a + 1) M fun d hd _ ↦ by unfold kf_C; omega
    refine (kf_fiber_gen (g := fun n d ↦ kf_V3 u 0 0 (2 * a + 1, (n, d))) hst a 0
      (fun i ↦ kf_ζ1t a * kf_Vot u i) _ hz (fun i hi ↦ by omega)
      (fun i _ ↦ ?_) ((kf_summable_Vot hu).hasSum.mul_left _)).tsum_eq
    rw [show i + a - 0 = a + i by omega, kf_F3_l1_odd h2]
  exact hF.unique (hE.even_add_odd hO) ▸ hs.hasSum

lemma kf_hasSum_F3_l2 (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    HasSum (kf_V3 u 1 0) (-(kf_ζ2 * kf_VVo u) + (kf_Z2 pp * kf_VV u pp / pp ^ 3 +
      kf_Z2 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2) := by
  have hs := kf_summable_V3 hu 1 0 le_rfl zero_le_one
  have hF := hs.hasSum.prod_fiberwise fun j ↦ (hs.prod_factor j).hasSum
  have hE : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_V3 u 1 0 (2 * a, p)) (-(kf_ζ2 * kf_VVo u)) := by
    rw [kf_ζ2]
    convert (kf_summable_ζ2t.hasSum.mul_right (kf_VVo u)).neg using 1
    funext a
    have hst : Summable fun p : ℕ × ℕ ↦ kf_V3 u 1 0 (2 * a, (p.1, p.2)) := hs.prod_factor (2 * a)
    have hz : ∀ M, M + 0 < a + 1 → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
        kf_V3 u 1 0 (2 * a, ((M - d) / 2, d)) else 0) = 0 := fun M hM ↦
      kf_V3_lower 1 0 (2 * a) M fun d hd _ ↦ by unfold kf_C; omega
    refine (kf_fiber_gen (g := fun n d ↦ kf_V3 u 1 0 (2 * a, (n, d))) hst (a + 1) 0
      (fun i ↦ -(kf_ζ2t a * kf_Vot u i)) _ hz (fun i hi ↦ by omega)
      (fun i _ ↦ ?_) ((kf_summable_Vot hu).hasSum.mul_left _).neg).tsum_eq
    rw [show i + (a + 1) - 0 = a + 1 + i by omega, kf_F3_l2_odd h2]
  have hO : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_V3 u 1 0 (2 * a + 1, p))
      ((kf_Z2 pp * kf_VV u pp / pp ^ 3 + kf_Z2 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2) := by
    have h := kf_hasSum_ZV2 (Z := fun t ρ ↦ kf_Z2t ρ t) (kf_summable_Z2t pp v_pp)
      (kf_summable_Z2t (-pp) kf_v_negpp) (kf_VV u pp) (kf_VV u (-pp))
    rw [kf_Z2, kf_Z2]
    convert h using 1
    funext a
    have hst : Summable fun p : ℕ × ℕ ↦ kf_V3 u 1 0 (2 * a + 1, (p.1, p.2)) :=
      hs.prod_factor (2 * a + 1)
    have hz : ∀ M, M + 0 < a + 1 → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
        kf_V3 u 1 0 (2 * a + 1, ((M - d) / 2, d)) else 0) = 0 := fun M hM ↦
      kf_V3_lower 1 0 (2 * a + 1) M fun d hd _ ↦ by unfold kf_C; omega
    have hZV := kf_hasSum_ZV hu (kf_Z2t pp a) (kf_Z2t (-pp) a)
    refine (kf_fiber_gen (g := fun n d ↦ kf_V3 u 1 0 (2 * a + 1, (n, d))) hst (a + 1) 0 _ _ hz
      (fun i hi ↦ by omega) (fun i hi ↦ ?_) hZV).tsum_eq
    rw [show i + (a + 1) - 0 = a + 1 + i by omega, kf_F3_l2_even h2]
  exact hF.unique (hE.even_add_odd hO) ▸ hs.hasSum

lemma kf_hasSum_F3_l3 (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    HasSum (kf_V3 u 1 1) (-((kf_Z3 pp * kf_VV u pp / pp ^ 3 +
      kf_Z3 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2) + kf_ζ3 * kf_VVo u) := by
  have hs := kf_summable_V3 hu 1 1 le_rfl le_rfl
  have hF := hs.hasSum.prod_fiberwise fun j ↦ (hs.prod_factor j).hasSum
  have hE : HasSum (fun t ↦ ∑' p : ℕ × ℕ, kf_V3 u 1 1 (2 * t, p))
      (-((kf_Z3 pp * kf_VV u pp / pp ^ 3 + kf_Z3 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2)) := by
    have h := (kf_hasSum_ZV2 (Z := fun t ρ ↦ kf_Z3t ρ t) (kf_summable_Z3t pp v_pp)
      (kf_summable_Z3t (-pp) kf_v_negpp) (kf_VV u pp) (kf_VV u (-pp))).neg
    rw [kf_Z3, kf_Z3]
    convert h using 1
    funext t
    have hst : Summable fun p : ℕ × ℕ ↦ kf_V3 u 1 1 (2 * t, (p.1, p.2)) := hs.prod_factor (2 * t)
    have hz : ∀ M, M + 0 < t → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
        kf_V3 u 1 1 (2 * t, ((M - d) / 2, d)) else 0) = 0 := fun M hM ↦
      kf_V3_lower 1 1 (2 * t) M fun d hd _ ↦ by unfold kf_C; omega
    have hZV := (kf_hasSum_ZV hu (kf_Z3t pp t) (kf_Z3t (-pp) t)).neg
    refine (kf_fiber_gen (g := fun n d ↦ kf_V3 u 1 1 (2 * t, (n, d))) hst t 0 _ _ hz
      (fun i hi ↦ by omega) (fun i hi ↦ ?_) hZV).tsum_eq
    rw [show i + t - 0 = t + i by omega, kf_F3_l3_even h2]
  have hO : HasSum (fun a ↦ ∑' p : ℕ × ℕ, kf_V3 u 1 1 (2 * a + 1, p)) (kf_ζ3 * kf_VVo u) := by
    rw [kf_ζ3]
    convert kf_summable_ζ3t.hasSum.mul_right (kf_VVo u) using 1
    funext a
    have hst : Summable fun p : ℕ × ℕ ↦ kf_V3 u 1 1 (2 * a + 1, (p.1, p.2)) :=
      hs.prod_factor (2 * a + 1)
    have hz : ∀ M, M + 0 < a + 1 → ∑ d ∈ range (M + 1), (if (M - d) % 2 = 0 then
        kf_V3 u 1 1 (2 * a + 1, ((M - d) / 2, d)) else 0) = 0 := fun M hM ↦
      kf_V3_lower 1 1 (2 * a + 1) M fun d hd _ ↦ by unfold kf_C; omega
    refine (kf_fiber_gen (g := fun n d ↦ kf_V3 u 1 1 (2 * a + 1, (n, d))) hst (a + 1) 0
      (fun i ↦ kf_ζ3t a * kf_Vot u i) _ hz (fun i hi ↦ by omega)
      (fun i _ ↦ ?_) ((kf_summable_Vot hu).hasSum.mul_left _)).tsum_eq
    rw [show i + (a + 1) - 0 = a + 1 + i by omega, kf_F3_l3_odd h2]
  exact hF.unique (hE.even_add_odd hO) ▸ hs.hasSum

/-! ## Theorem 125: the remaining cases and the whole -/

/-- **Theorem 125 (F₁, ℓ = 2)** (v125): `R_{3,2} = −(⟨Z₂(r)·𝔘(r)⟩ − ζ₂·𝔘°)`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; the even part is written as
`⟨X(r)⟩ = (X(r) + X(−r))/2` with the same `u` on both sides, as in `theorem125_F1_one`.
`R_{3,2}` is the double sum of the rule of v101 §1 for `k = 3`, `ℓ = 2`
(`χ₁ = 1`, `χ₂ = 0`, `χ = 1`), Step 1 of the proof (`kf_R u 1 0`).

[formalises: v125 Theorem 125 (F₁, ℓ = 2)] -/
theorem theorem125_F1_two (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R u 1 0 =
      -((kf_Z2 pp * kf_UU u pp + kf_Z2 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ2 * kf_UUo u) := by
  have hs := kf_summable_T3 hu 1 0
  have hF := hs.hasSum.prod_fiberwise fun j ↦ (hs.prod_factor j).hasSum
  rw [(kf_hasSum_R hu 1 0).unique hs.hasSum, hF.unique (kf_hasSum_l2 h2 hu)]
  ring

/-- **Theorem 125 (F₁, ℓ = 3)** (v125): `R_{3,3} = ⟨Z₃(r)·𝔘(r)⟩ − ζ₃·𝔘°`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; the even part is written as
`⟨X(r)⟩ = (X(r) + X(−r))/2` with the same `u` on both sides, as in `theorem125_F1_one`.
`R_{3,3}` is the double sum of the rule of v101 §1 for `k = 3`, `ℓ = 3`
(`χ₁ = χ₂ = 1`, `χ = 2`), Step 1 of the proof (`kf_R u 1 1`).

[formalises: v125 Theorem 125 (F₁, ℓ = 3)] -/
theorem theorem125_F1_three (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R u 1 1 = (kf_Z3 pp * kf_UU u pp + kf_Z3 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ3 * kf_UUo u := by
  have hs := kf_summable_T3 hu 1 1
  have hF := hs.hasSum.prod_fiberwise fun j ↦ (hs.prod_factor j).hasSum
  rw [(kf_hasSum_R hu 1 1).unique hs.hasSum, hF.unique (kf_hasSum_l3 h2 hu)]

/-- **Theorem 125 (F₃, ℓ = 1)** (v125): `R^{(3)}_{3,1} = −(⟨r⁻³·Z₁(r)·𝔙(r)⟩ − ζ₁·𝔙°)`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; the even part is written as
`⟨X(r)⟩ = (X(r) + X(−r))/2` with the same `u` on both sides, as in `theorem125_F1_one`.
`R^{(3)}_{3,1}` is the double sum of the rule for `F₃` of v101 §1 for `k = 3`,
`ℓ = 1`, as written in Step 5 of the proof (`kf_R3 u 0 0`: `n₁ = n + 1`, since the tuples with
`c₁ = 2n₁ − 1 < 0` do not occur, `m = n₁ + d`, `j ≤ c`); `𝔙`, `𝔙°` are `kf_VV`, `kf_VVo`
(`kf_Vot u i` is the term `i + 1` of `𝔙°`), and `⟨r⁻³X(r)⟩ = (X(r)/r³ + X(−r)/(−r)³)/2`.

[formalises: v125 Theorem 125 (F₃, ℓ = 1)] -/
theorem theorem125_F3_one (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R3 u 0 0 = -((kf_Z1 pp * kf_VV u pp / pp ^ 3 + kf_Z1 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2 -
      kf_ζ1 * kf_VVo u) := by
  rw [(kf_hasSum_R3 hu 0 0 zero_le_one zero_le_one).unique (kf_hasSum_F3_l1 h2 hu)]
  ring

/-- **Theorem 125 (F₃, ℓ = 2)** (v125): `R^{(3)}_{3,2} = ⟨r⁻³·Z₂(r)·𝔙(r)⟩ − ζ₂·𝔙°`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; the even part is written as
`⟨X(r)⟩ = (X(r) + X(−r))/2` with the same `u` on both sides, as in `theorem125_F1_one`.
`R^{(3)}_{3,2}` is the double sum of the rule for `F₃` of v101 §1 for `k = 3`,
`ℓ = 2`, Step 5 of the proof (`kf_R3 u 1 0`: `n₁ = n`, `m = n₁ + d`, `j ≤ c`, no terms when
`c = −1`); `𝔙`, `𝔙°`, `⟨r⁻³·⟩` as in `theorem125_F3_one`.

[formalises: v125 Theorem 125 (F₃, ℓ = 2)] -/
theorem theorem125_F3_two (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R3 u 1 0 = (kf_Z2 pp * kf_VV u pp / pp ^ 3 + kf_Z2 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2 -
      kf_ζ2 * kf_VVo u := by
  rw [(kf_hasSum_R3 hu 1 0 le_rfl zero_le_one).unique (kf_hasSum_F3_l2 h2 hu)]
  ring

/-- **Theorem 125 (F₃, ℓ = 3)** (v125): `R^{(3)}_{3,3} = −(⟨r⁻³·Z₃(r)·𝔙(r)⟩ − ζ₃·𝔙°)`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; the even part is written as
`⟨X(r)⟩ = (X(r) + X(−r))/2` with the same `u` on both sides, as in `theorem125_F1_one`.
`R^{(3)}_{3,3}` is the double sum of the rule for `F₃` of v101 §1 for `k = 3`,
`ℓ = 3`, Step 5 of the proof (`kf_R3 u 1 1`: `n₁ = n`, `m = n₁ + d`, `j ≤ c`); `𝔙`, `𝔙°`,
`⟨r⁻³·⟩` as in `theorem125_F3_one`.

[formalises: v125 Theorem 125 (F₃, ℓ = 3)] -/
theorem theorem125_F3_three (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R3 u 1 1 = -((kf_Z3 pp * kf_VV u pp / pp ^ 3 + kf_Z3 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2 -
      kf_ζ3 * kf_VVo u) := by
  rw [(kf_hasSum_R3 hu 1 1 le_rfl le_rfl).unique (kf_hasSum_F3_l3 h2 hu)]
  ring

/-- **Theorem 125** (v125): for `ℓ = 1, 2, 3`, `rule(F₁(3, ℓ)) = (−1)^χ(⟨Z_ℓ𝔘⟩ − ζ_ℓ𝔘°)` and
`rule(F₃(3, ℓ)) = (−1)^{χ+1}(⟨r⁻³Z_ℓ𝔙⟩ − ζ_ℓ𝔙°)`, `χ = ℓ − 1`.

Scope: in `K((r))`, `r = pp`, `Q = r²`, `K` a field with `2 ≠ 0`, for any sequence `u`
(`u κ` for the lattice value `u_{−κ}`) with `v(u κ) ≤ 1`; the even part is written as
`⟨X(r)⟩ = (X(r) + X(−r))/2` with the same `u` on both sides, as in `theorem125_F1_one`.
All six formulas, as the conjunction of `theorem125_F1_one`, `theorem125_F1_two`,
`theorem125_F1_three`, `theorem125_F3_one`, `theorem125_F3_two`, `theorem125_F3_three`; see
their scope lines (the double sums `kf_R`, `kf_R3` of Steps 1 and 5, in `K((r))`, `2 ≠ 0`,
`v(u κ) ≤ 1`, `⟨X(r)⟩ = (X(r) + X(−r))/2`). The statement with the coefficients `h_κ`, `h′_κ` is
the same identity before the sum over `κ` (Step 6), here the order of summation is part of
the proof.

[formalises: v125 Theorem 125] -/
theorem theorem125 (h2 : (2 : K) ≠ 0) (hu : ∀ κ, Valued.v (u κ) ≤ 1) :
    kf_R u 0 0 = (kf_Z1 pp * kf_UU u pp + kf_Z1 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ1 * kf_UUo u ∧
    kf_R u 1 0 =
      -((kf_Z2 pp * kf_UU u pp + kf_Z2 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ2 * kf_UUo u) ∧
    kf_R u 1 1 = (kf_Z3 pp * kf_UU u pp + kf_Z3 (-pp) * kf_UU u (-pp)) / 2 - kf_ζ3 * kf_UUo u ∧
    kf_R3 u 0 0 = -((kf_Z1 pp * kf_VV u pp / pp ^ 3 + kf_Z1 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2 -
      kf_ζ1 * kf_VVo u) ∧
    kf_R3 u 1 0 = (kf_Z2 pp * kf_VV u pp / pp ^ 3 + kf_Z2 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2 -
      kf_ζ2 * kf_VVo u ∧
    kf_R3 u 1 1 = -((kf_Z3 pp * kf_VV u pp / pp ^ 3 + kf_Z3 (-pp) * kf_VV u (-pp) / (-pp) ^ 3) / 2 -
      kf_ζ3 * kf_VVo u) :=
  ⟨theorem125_F1_one h2 hu, theorem125_F1_two h2 hu, theorem125_F1_three h2 hu,
    theorem125_F3_one h2 hu, theorem125_F3_two h2 hu, theorem125_F3_three h2 hu⟩

end MockTheta.K125
