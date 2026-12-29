module

public import QSeries.Analytic.SqSeriesCasoratian
import Mathlib.Tactic

/-!
# The Casoratian of the Rogers–Ramanujan sum and an alternating cone sum

For `‖t‖ < 1` in a complete normed field put `Q = t²` and

* `N(u) = Σ_{j≥0} Q^{j²}uʲ/(Q; Q)_j` (`rrSq t u`, the Rogers–Ramanujan sum with a Jacobi
  variable: `N(1) = G(Q)`, `N(Q) = H(Q)`);
* `s(u) = Σ_{j>m≥0} (−1)^{j+m}uᵐt^{j²+2jm−m²+j−m−1}/(Q; Q)_j` (`coneSum t u`), i.e.
  `Σ (−1)^{j+m}uᵐQ^{e(j,m)}/(Q; Q)_j` with the half-integral exponents
  `e(j, m) = (j² + 2jm − m² + j − m − 1)/2` read as powers of `t = Q^{1/2}`.

Then for every `u` (`rrSq_coneSum_casoratian`)

  `N(u)·N(uQ) + t·[N(u)·s(uQ) + u·N(uQ)·s(u)] = (Q; Q)_∞`.

The proof is elementary: with `c_j = (−1)ʲt^{j²}/(Q; Q)_j` and the polynomials
`p_j(u) = Σ_{m<j} (−u)ᵐt^{2jm+j−m²−m−1}` one has `s(u) = Σ c_j p_j(u)`, and `p_j` satisfies the two
recursions `p_{j+1}(u) = (−u)ʲt^{j²+2j} + t·p_j(uQ)` and `p_{j+1}(u) = −t^{2j+1}u·p_j(u) + tʲ`. A
summation by parts gives the inhomogeneous companion of the Rogers–Ramanujan recursion
`t·s(uQ²) + (1 − Qu)·N(uQ²) = N(uQ) + t·s(uQ) + tu·s(u)` (`coneSum_shift`, for `t ≠ 0`); with
`N(u) = N(uQ) + uQ·N(uQ²)` (`rrSq_shift`) the left side `W(u)` of the Casoratian satisfies
`W(uQ) = W(u)`, and `W(u) = W(uQⁿ) → W(0) = 1 + t·s(0) = (Q; Q)_∞` (Euler).

Source: addendum v293 of the mock theta census, Theorem 343 (there proved through Mordell
integrals; the recursion for `s` is the content of its Lemma P419 (c)). At `u = 1` this is
`Q^{1/2}H·s(1) + G·H + Q^{1/2}G·s(Q) = (Q; Q)_∞` (Lemma P418 of v292).
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Metric

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- `N(u) = Σ_j t^{2j²}uʲ/(t²; t²)_j`. -/
noncomputable def rrSq (t u : 𝕜) : 𝕜 :=
  ∑' j : ℕ, t ^ (2 * j ^ 2) * u ^ j / qPochhammer (t ^ 2) (t ^ 2) j

/-- `s(u) = Σ_{j>m≥0} (−1)^{j+m}uᵐt^{j²+2jm+j−m²−m−1}/(t²; t²)_j`. -/
noncomputable def coneSum (t u : 𝕜) : 𝕜 :=
  ∑' j : ℕ, ∑ m ∈ range j,
    (-1) ^ (j + m) * u ^ m * t ^ (j ^ 2 + 2 * j * m + j - m ^ 2 - m - 1) /
      qPochhammer (t ^ 2) (t ^ 2) j

/-- `p_j(u) = Σ_{m<j} (−u)ᵐt^{2jm+j−m²−m−1}`. -/
def conePoly (t u : 𝕜) (j : ℕ) : 𝕜 :=
  ∑ m ∈ range j, (-u) ^ m * t ^ (2 * j * m + j - m ^ 2 - m - 1)

/-- `c_j = (−1)ʲt^{j²}/(t²; t²)_j`. -/
noncomputable def coneCoef (t : 𝕜) (j : ℕ) : 𝕜 :=
  (-1) ^ j * t ^ (j ^ 2) / qPochhammer (t ^ 2) (t ^ 2) j

omit [CompleteSpace 𝕜] in
lemma coneExp_le {j m : ℕ} (hm : m < j) : m ^ 2 + m + 1 ≤ 2 * j * m + j := by nlinarith

omit [CompleteSpace 𝕜] in
/-- The `j`-th term of `s(u)` is `c_j·p_j(u)`. -/
lemma coneSum_term_eq (t u : 𝕜) (j : ℕ) :
    ∑ m ∈ range j, (-1) ^ (j + m) * u ^ m * t ^ (j ^ 2 + 2 * j * m + j - m ^ 2 - m - 1) /
      qPochhammer (t ^ 2) (t ^ 2) j = coneCoef t j * conePoly t u j := by
  rw [coneCoef, conePoly, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have h := coneExp_le (mem_range.1 hm)
  have e : j ^ 2 + 2 * j * m + j - m ^ 2 - m - 1 = j ^ 2 + (2 * j * m + j - m ^ 2 - m - 1) := by
    omega
  rw [e, pow_add, neg_pow, pow_add]
  ring

omit [CompleteSpace 𝕜] in
/-- `p_{j+1}(u) = (−u)ʲt^{j²+2j} + t·p_j(t²u)`. -/
lemma conePoly_succ_left (t u : 𝕜) (j : ℕ) :
    conePoly t u (j + 1) = (-u) ^ j * t ^ (j ^ 2 + 2 * j) + t * conePoly t (t ^ 2 * u) j := by
  rw [conePoly, sum_range_succ, conePoly, mul_sum, add_comm]
  congr 1
  · congr 2
    simp only [Nat.sub_sub]
    apply Nat.sub_eq_of_eq_add
    ring
  · refine sum_congr rfl fun m hm ↦ ?_
    have h := coneExp_le (mem_range.1 hm)
    have h1 : 2 * (j + 1) * m = 2 * j * m + 2 * m := by ring
    have e : 2 * (j + 1) * m + (j + 1) - m ^ 2 - m - 1 =
        1 + 2 * m + (2 * j * m + j - m ^ 2 - m - 1) := by omega
    rw [e, pow_add, pow_add, show (-(t ^ 2 * u)) = t ^ 2 * (-u) by ring, mul_pow, ← pow_mul]
    ring

omit [CompleteSpace 𝕜] in
/-- `p_{j+1}(u) = −t^{2j+1}u·p_j(u) + tʲ`. -/
lemma conePoly_succ_right (t u : 𝕜) (j : ℕ) :
    conePoly t u (j + 1) = -(t ^ (2 * j + 1) * u) * conePoly t u j + t ^ j := by
  rw [conePoly, sum_range_succ', conePoly, mul_sum]
  simp only [pow_zero, one_mul, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have h := coneExp_le (mem_range.1 hm)
  have h1 : 2 * (j + 1) * (m + 1) = 2 * j * m + 2 * j + 2 * m + 2 := by ring
  have h2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have e : 2 * (j + 1) * (m + 1) + (j + 1) - (m + 1) ^ 2 - (m + 1) - 1 =
      (2 * j + 1) + (2 * j * m + j - m ^ 2 - m - 1) := by omega
  rw [e, pow_add, pow_succ]
  ring

omit [CompleteSpace 𝕜] in
lemma cone_one_sub_ne_zero {t : 𝕜} (ht : ‖t‖ < 1) (j : ℕ) : 1 - t ^ 2 * (t ^ 2) ^ j ≠ 0 := by
  intro h
  have h' : t ^ 2 * (t ^ 2) ^ j = 1 := by linear_combination -h
  have h2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)
  have : ‖t ^ 2 * (t ^ 2) ^ j‖ < 1 := by
    rw [norm_mul, norm_pow (t ^ 2)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h2.le)).trans_lt h2
  rw [h', norm_one] at this; exact lt_irrefl _ this

omit [CompleteSpace 𝕜] in
lemma cone_norm_sq_lt {t : 𝕜} (ht : ‖t‖ < 1) : ‖t ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg t) ht (by norm_num)

omit [CompleteSpace 𝕜] in
/-- `c_{j+1}(1 − t^{2j+2}) = −c_j t^{2j+1}`. -/
lemma coneCoef_succ {t : 𝕜} (ht : ‖t‖ < 1) (j : ℕ) :
    coneCoef t (j + 1) * (1 - t ^ 2 * (t ^ 2) ^ j) = -(coneCoef t j * t ^ (2 * j + 1)) := by
  have hP := qPochhammer_self_ne_zero (cone_norm_sq_lt ht) j
  have hne := cone_one_sub_ne_zero ht j
  rw [coneCoef, coneCoef, qPochhammer, prod_range_succ, ← qPochhammer]
  field_simp
  ring

omit [CompleteSpace 𝕜] in
/-- `‖c_j‖ ≤ (‖t‖²)^{C(j,2)}/(‖t²‖; ‖t²‖)_∞`. -/
lemma norm_coneCoef_le {t : 𝕜} (ht : ‖t‖ < 1) (j : ℕ) :
    ‖coneCoef t j‖ ≤ (‖t‖ ^ 2) ^ j.choose 2 / qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖ := by
  have h2 := cone_norm_sq_lt ht
  have h1 := qPochhammerInf_norm_pos h2
  have h3 := qPochhammerInf_norm_le_norm_qPochhammer h2 j
  rw [coneCoef, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have e : ‖t‖ ^ (j ^ 2) = (‖t‖ ^ 2) ^ j.choose 2 * ‖t‖ ^ j := by
    rw [← pow_mul, ← pow_add, ← sq_eq_two_choose_add]
  rw [e]
  have h4 : ‖t‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg t) ht.le
  calc (‖t‖ ^ 2) ^ j.choose 2 * ‖t‖ ^ j / ‖qPochhammer (t ^ 2) (t ^ 2) j‖
      ≤ (‖t‖ ^ 2) ^ j.choose 2 * 1 / qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖ := by gcongr
    _ = _ := by rw [mul_one]

omit [CompleteSpace 𝕜] in
/-- `‖p_j(u)‖ ≤ (2R)ʲ` for `‖u‖ ≤ R`, `1 ≤ R`. -/
lemma norm_conePoly_le {t u : 𝕜} (ht : ‖t‖ < 1) {R : ℝ} (hR : 1 ≤ R) (hu : ‖u‖ ≤ R) (j : ℕ) :
    ‖conePoly t u j‖ ≤ (2 * R) ^ j := by
  rw [conePoly]
  calc ‖∑ m ∈ range j, (-u) ^ m * t ^ (2 * j * m + j - m ^ 2 - m - 1)‖
      ≤ ∑ m ∈ range j, ‖(-u) ^ m * t ^ (2 * j * m + j - m ^ 2 - m - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ range j, R ^ j := sum_le_sum fun m hm ↦ by
        rw [norm_mul, norm_pow, norm_pow, norm_neg]
        have a1 : ‖t‖ ^ (2 * j * m + j - m ^ 2 - m - 1) ≤ 1 := pow_le_one₀ (norm_nonneg t) ht.le
        have a2 : ‖u‖ ^ m ≤ R ^ m := pow_le_pow_left₀ (norm_nonneg u) hu m
        have a3 : R ^ m ≤ R ^ j := pow_le_pow_right₀ hR (mem_range.1 hm).le
        calc ‖u‖ ^ m * ‖t‖ ^ (2 * j * m + j - m ^ 2 - m - 1) ≤ R ^ m * 1 := by
              gcongr
          _ ≤ R ^ j := by rw [mul_one]; exact a3
    _ = j * R ^ j := by simp
    _ ≤ 2 ^ j * R ^ j := by
        have hj : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self).le
        exact mul_le_mul_of_nonneg_right hj (pow_nonneg (by linarith) _)
    _ = (2 * R) ^ j := by rw [mul_pow]

/-- The majorant `(‖t‖²)^{C(j,2)}(2R)ʲ/(‖t²‖; ‖t²‖)_∞`. -/
noncomputable def coneMaj (t : 𝕜) (R : ℝ) (j : ℕ) : ℝ :=
  (‖t‖ ^ 2) ^ j.choose 2 * (2 * R) ^ j / qPochhammerInf ‖t ^ 2‖ ‖t ^ 2‖

omit [CompleteSpace 𝕜] in
lemma summable_coneMaj {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (R : ℝ) :
    Summable (coneMaj t R) :=
  (summable_pow_choose_two_mul_pow (by positivity) (by
    rw [sq]; exact (mul_le_of_le_one_right (norm_nonneg t) ht.le).trans_lt ht) _).div_const _

omit [CompleteSpace 𝕜] in
lemma norm_coneCoef_mul_le {t : 𝕜} (ht : ‖t‖ < 1) {R : ℝ} {v : 𝕜}
    (hv : ‖v‖ ≤ (2 * R) ^ j) : ‖coneCoef t j * v‖ ≤ coneMaj t R j := by
  rw [norm_mul, coneMaj, mul_div_right_comm]
  exact mul_le_mul (norm_coneCoef_le ht j) hv (norm_nonneg _)
    (div_nonneg (by positivity) (qPochhammerInf_norm_pos (cone_norm_sq_lt ht)).le)

omit [CompleteSpace 𝕜] in
/-- The terms of `N(u)` are `c_j·(−u)ʲt^{j²}`. -/
lemma rrSq_term_eq (t u : 𝕜) (j : ℕ) :
    t ^ (2 * j ^ 2) * u ^ j / qPochhammer (t ^ 2) (t ^ 2) j =
      coneCoef t j * ((-u) ^ j * t ^ (j ^ 2)) := by
  rw [coneCoef, neg_pow]
  have e : t ^ (2 * j ^ 2) = t ^ (j ^ 2) * t ^ (j ^ 2) := by rw [← pow_add]; ring_nf
  rw [e]
  have : ((-1 : 𝕜) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(t ^ (j ^ 2) * t ^ (j ^ 2) * u ^ j / qPochhammer (t ^ 2) (t ^ 2) j)) * this

omit [CompleteSpace 𝕜] in
lemma norm_rrSq_term_le {t u : 𝕜} (ht : ‖t‖ < 1) {R : ℝ} (hR : 1 ≤ R) (hu : ‖u‖ ≤ R)
    (j : ℕ) : ‖t ^ (2 * j ^ 2) * u ^ j / qPochhammer (t ^ 2) (t ^ 2) j‖ ≤ coneMaj t R j := by
  rw [rrSq_term_eq]
  refine norm_coneCoef_mul_le ht ?_
  rw [norm_mul, norm_pow, norm_neg, norm_pow]
  have a1 : ‖t‖ ^ (j ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg t) ht.le
  have a2 : ‖u‖ ^ j ≤ R ^ j := pow_le_pow_left₀ (norm_nonneg u) hu j
  have a3 : R ^ j ≤ (2 * R) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
  calc ‖u‖ ^ j * ‖t‖ ^ (j ^ 2) ≤ R ^ j * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact a3

lemma summable_rrSq {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    Summable fun j : ℕ ↦ t ^ (2 * j ^ 2) * u ^ j / qPochhammer (t ^ 2) (t ^ 2) j :=
  Summable.of_norm_bounded (summable_coneMaj ht0 ht (max 1 ‖u‖))
    (norm_rrSq_term_le ht (le_max_left _ _) (le_max_right _ _))

lemma summable_conePoly {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    Summable fun j : ℕ ↦ coneCoef t j * conePoly t u j :=
  Summable.of_norm_bounded (summable_coneMaj ht0 ht (max 1 ‖u‖))
    fun j ↦ norm_coneCoef_mul_le ht
      (norm_conePoly_le ht (le_max_left _ _) (le_max_right _ _) j)

omit [CompleteSpace 𝕜] in
lemma coneSum_eq (t u : 𝕜) : coneSum t u = ∑' j, coneCoef t j * conePoly t u j :=
  tsum_congr fun j ↦ coneSum_term_eq t u j

lemma hasSum_coneSum {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    HasSum (fun j ↦ coneCoef t j * conePoly t u j) (coneSum t u) := by
  rw [coneSum_eq]; exact (summable_conePoly ht0 ht u).hasSum

lemma hasSum_rrSq {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    HasSum (fun j : ℕ ↦ t ^ (2 * j ^ 2) * u ^ j / qPochhammer (t ^ 2) (t ^ 2) j) (rrSq t u) :=
  (summable_rrSq ht0 ht u).hasSum

/-- **The Rogers–Ramanujan recursion** `N(u) = N(t²u) + t²u·N(t⁴u)`. -/
theorem rrSq_shift {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    rrSq t u = rrSq t (t ^ 2 * u) + t ^ 2 * u * rrSq t (t ^ 2 * (t ^ 2 * u)) := by
  have hs1 := summable_rrSq ht0 ht u
  have hs2 := summable_rrSq ht0 ht (t ^ 2 * u)
  have hd := hs1.sub hs2
  have e : rrSq t u - rrSq t (t ^ 2 * u) = t ^ 2 * u * rrSq t (t ^ 2 * (t ^ 2 * u)) := by
    rw [rrSq, rrSq, rrSq, ← hs1.tsum_sub hs2, hd.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, mul_one, sub_self, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hP := qPochhammer_self_ne_zero (cone_norm_sq_lt ht) k
    have hne := cone_one_sub_ne_zero ht k
    rw [qPochhammer, prod_range_succ, ← qPochhammer]
    have e1 : 2 * (k + 1) ^ 2 = 2 * k ^ 2 + 4 * k + 2 := by ring
    rw [e1]
    field_simp
    ring
  linear_combination e

/-- `Σ_j c_j·p_{j+1}(u) = N(t²u) + t·s(t²u)`. -/
lemma hasSum_conePoly_one {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    HasSum (fun j ↦ coneCoef t j * conePoly t u (j + 1))
      (rrSq t (t ^ 2 * u) + t * coneSum t (t ^ 2 * u)) := by
  have h := (hasSum_rrSq ht0 ht (t ^ 2 * u)).add
    ((hasSum_coneSum ht0 ht (t ^ 2 * u)).mul_left t)
  convert h using 1
  funext j
  rw [conePoly_succ_left, rrSq_term_eq, mul_add, neg_pow, neg_pow (t ^ 2 * u), mul_pow,
    ← pow_mul]
  rw [pow_add]
  ring

omit [CompleteSpace 𝕜] in
lemma conePoly_aux (t u : 𝕜) (j : ℕ) :
    (-u) ^ (j + 1) * t ^ ((j + 1) ^ 2 + 2 * (j + 1)) =
      -(t ^ 3 * u) * ((-(t ^ 2 * (t ^ 2 * u))) ^ j * t ^ (j ^ 2)) := by
  have e : (j + 1) ^ 2 + 2 * (j + 1) = 3 + 4 * j + j ^ 2 := by ring
  rw [e, pow_add, pow_add, show (-(t ^ 2 * (t ^ 2 * u))) = t ^ 4 * (-u) by ring, mul_pow,
    ← pow_mul, pow_succ]
  ring

/-- **The inhomogeneous companion** (for `t ≠ 0`):
`t·s(t⁴u) + (1 − t²u)·N(t⁴u) = N(t²u) + t·s(t²u) + tu·s(u)`. -/
theorem coneSum_shift {t : 𝕜} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (u : 𝕜) :
    t * coneSum t (t ^ 2 * (t ^ 2 * u)) + (1 - t ^ 2 * u) * rrSq t (t ^ 2 * (t ^ 2 * u)) =
      rrSq t (t ^ 2 * u) + t * coneSum t (t ^ 2 * u) + t * u * coneSum t u := by
  set S1 := rrSq t (t ^ 2 * u) + t * coneSum t (t ^ 2 * u)
  have hX := hasSum_coneSum ht0 ht u
  have hY := hasSum_conePoly_one ht0 ht u
  have hY2 := hasSum_conePoly_one ht0 ht (t ^ 2 * u)
  -- the sum of `c_j p_{j+2}(u)`, by the left recursion
  have hZ : HasSum (fun j ↦ coneCoef t j * conePoly t u (j + 2))
      (t * (rrSq t (t ^ 2 * (t ^ 2 * u)) + t * coneSum t (t ^ 2 * (t ^ 2 * u))) -
        t ^ 3 * u * rrSq t (t ^ 2 * (t ^ 2 * u))) := by
    have h := (hY2.mul_left t).sub ((hasSum_rrSq ht0 ht (t ^ 2 * (t ^ 2 * u))).mul_left (t ^ 3 * u))
    convert h using 1
    funext j
    rw [show j + 2 = (j + 1) + 1 from rfl, conePoly_succ_left, mul_add, rrSq_term_eq,
      conePoly_aux]
    ring
  -- the pointwise summation by parts
  have hpt : ∀ j, coneCoef t j * conePoly t u (j + 2) =
      t ^ 2 * u * (coneCoef t (j + 1) * conePoly t u (j + 1)) +
        t * (coneCoef t (j + 1) * conePoly t u (j + 1 + 1)) +
        t * (coneCoef t j * t ^ j - coneCoef t (j + 1) * t ^ (j + 1)) := by
    intro j
    have hC := coneCoef_succ ht j
    have hP := conePoly_succ_right t u (j + 1)
    rw [show j + 2 = j + 1 + 1 from rfl, hP]
    linear_combination (-(t ^ 2 * u * conePoly t u (j + 1))) * hC
  have he : Summable fun j ↦ coneCoef t j * t ^ j :=
    Summable.of_norm_bounded (summable_coneMaj ht0 ht 1) fun j ↦
      norm_coneCoef_mul_le ht (by
        rw [norm_pow]
        calc ‖t‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg t) ht.le
          _ ≤ (2 * 1) ^ j := one_le_pow₀ (by norm_num))
  have hX1 := (summable_nat_add_iff 1).2 hX.summable
  have hY1 := (summable_nat_add_iff 1).2 hY.summable
  have he1 := (summable_nat_add_iff 1).2 he
  have hsum : ∑' j, coneCoef t j * conePoly t u (j + 2) = t ^ 2 * u * coneSum t u + t * S1 := by
    rw [tsum_congr hpt, ((hX1.mul_left _).add (hY1.mul_left _)).tsum_add
      ((he.sub he1).mul_left _), (hX1.mul_left _).tsum_add (hY1.mul_left _), tsum_mul_left,
      tsum_mul_left, tsum_mul_left, he.tsum_sub he1]
    have a1 := hX.summable.tsum_eq_zero_add
    have a2 := hY.summable.tsum_eq_zero_add
    have a3 := he.tsum_eq_zero_add
    rw [hX.tsum_eq] at a1
    rw [hY.tsum_eq] at a2
    have x0 : coneCoef t 0 * conePoly t u 0 = 0 := by simp [conePoly]
    have y0 : coneCoef t 0 * conePoly t u (0 + 1) = 1 := by simp [conePoly, coneCoef, qPochhammer]
    have e0 : coneCoef t 0 * t ^ 0 = 1 := by simp [coneCoef, qPochhammer]
    rw [x0] at a1; rw [y0] at a2; rw [e0] at a3
    linear_combination (-(t ^ 2 * u)) * a1 - t * a2 + t * a3
  have hsum2 := hZ.tsum_eq
  rw [hsum] at hsum2
  have key : t * (t * coneSum t (t ^ 2 * (t ^ 2 * u)) +
      (1 - t ^ 2 * u) * rrSq t (t ^ 2 * (t ^ 2 * u))) =
      t * (rrSq t (t ^ 2 * u) + t * coneSum t (t ^ 2 * u) + t * u * coneSum t u) := by
    linear_combination -hsum2
  exact mul_left_cancel₀ ht0 key

omit [CompleteSpace 𝕜] in
lemma rrSq_zero_right (t : 𝕜) : rrSq t 0 = 1 := by
  rw [rrSq, tsum_eq_single 0 fun m hm ↦ by simp [zero_pow hm]]
  simp [qPochhammer]

omit [CompleteSpace 𝕜] in
lemma rrSq_zero_left (u : 𝕜) : rrSq 0 u = 1 := by
  rw [rrSq, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
  simp [qPochhammer]

omit [CompleteSpace 𝕜] in
/-- `t·s(0) = Σ_{j≥1} (−1)ʲt^{j²+j}/(t²; t²)_j`: the terms. -/
lemma coneSum_zero_term (t : 𝕜) (k : ℕ) :
    t * ∑ m ∈ range (k + 1), (-1) ^ (k + 1 + m) * (0 : 𝕜) ^ m *
      t ^ ((k + 1) ^ 2 + 2 * (k + 1) * m + (k + 1) - m ^ 2 - m - 1) /
        qPochhammer (t ^ 2) (t ^ 2) (k + 1) = eulerCoeff (t ^ 2) (k + 1) * (t ^ 2) ^ (k + 1) := by
  rw [sum_range_succ']
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, zero_div, sum_const_zero, pow_zero, mul_one, add_zero, zero_add,
    tsub_zero]
  rw [eulerCoeff]
  have h := sq_eq_two_choose_add (k + 1)
  have e2 : t * t ^ ((k + 1) ^ 2 + (k + 1) - 1) =
      (t ^ 2) ^ ((k + 1).choose 2) * (t ^ 2) ^ (k + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
  linear_combination ((-1) ^ (k + 1) / qPochhammer (t ^ 2) (t ^ 2) (k + 1)) * e2

/-- **Theorem (Casoratian).** For `‖t‖ < 1`, `Q = t²` and every `u`:
`N(u)·N(Qu) + t·[N(u)·s(Qu) + u·N(Qu)·s(u)] = (Q; Q)_∞`. -/
theorem rrSq_coneSum_casoratian {t : 𝕜} (ht : ‖t‖ < 1) (u : 𝕜) :
    rrSq t u * rrSq t (t ^ 2 * u) +
        t * (rrSq t u * coneSum t (t ^ 2 * u) + u * rrSq t (t ^ 2 * u) * coneSum t u) =
      qPochhammerInf (t ^ 2) (t ^ 2) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · have h := (hasSum_qPochhammerInf_euler' (q := (0 : 𝕜)) (by simp) 0).tsum_eq
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])] at h
    simp only [eulerCoeff, pow_zero, qPochhammer, range_zero, prod_empty,
      div_one, mul_one] at h
    simp [rrSq_zero_left, ← h]
  set W : 𝕜 → 𝕜 := fun u ↦ rrSq t u * rrSq t (t ^ 2 * u) +
    t * (rrSq t u * coneSum t (t ^ 2 * u) + u * rrSq t (t ^ 2 * u) * coneSum t u) with hW
  have hstep : ∀ u, W (t ^ 2 * u) = W u := fun u ↦ by
    have s1 := rrSq_shift ht0 ht u
    have s2 := coneSum_shift ht0 ht u
    simp only [hW]
    linear_combination (-rrSq t (t ^ 2 * u) - t * coneSum t (t ^ 2 * u)) * s1 +
      rrSq t (t ^ 2 * u) * s2
  have hiter : ∀ n : ℕ, W ((t ^ 2) ^ n * u) = W u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_comm _ (t ^ 2), mul_assoc, hstep, ih]
  -- continuity at `0`
  have hN : ContinuousOn (rrSq t) (closedBall 0 1) :=
    continuousOn_tsum (fun j ↦ (continuous_const.mul (continuous_pow j)).continuousOn.div_const _)
      (summable_coneMaj ht0 ht 1) fun j y hy ↦
        norm_rrSq_term_le ht le_rfl (by simpa using hy) j
  have hS : ContinuousOn (coneSum t) (closedBall 0 1) :=
    continuousOn_tsum (fun j ↦ continuous_finsetSum _ (fun m _ ↦
        ((continuous_const.mul (continuous_pow m)).mul continuous_const).div_const _)
          |>.continuousOn)
      (summable_coneMaj ht0 ht 1) fun j y hy ↦ by
        rw [coneSum_term_eq]
        exact norm_coneCoef_mul_le ht
          (norm_conePoly_le ht le_rfl (by simpa using hy) j)
  have hN0 : ContinuousAt (rrSq t) 0 := hN.continuousAt (closedBall_mem_nhds 0 one_pos)
  have hS0 : ContinuousAt (coneSum t) 0 := hS.continuousAt (closedBall_mem_nhds 0 one_pos)
  have hc : ∀ (f : 𝕜 → 𝕜), ContinuousAt f 0 → ∀ c : 𝕜, ContinuousAt (fun y ↦ f (c * y)) 0 :=
    fun f hf c ↦ ContinuousAt.comp_of_eq hf (continuous_const.mul continuous_id).continuousAt
      (by simp)
  have hVc : ContinuousAt W 0 := by
    have hW' : W = fun y ↦ rrSq t (1 * y) * rrSq t (t ^ 2 * y) +
        t * (rrSq t (1 * y) * coneSum t (t ^ 2 * y) +
          y * rrSq t (t ^ 2 * y) * coneSum t (1 * y)) := by
      simp only [hW, one_mul]
    rw [hW']
    exact ((hc _ hN0 1).mul (hc _ hN0 _)).add (continuousAt_const.mul
      (((hc _ hN0 1).mul (hc _ hS0 _)).add ((continuousAt_id.mul (hc _ hN0 _)).mul (hc _ hS0 1))))
  have hlim0 : Tendsto (fun n : ℕ ↦ (t ^ 2) ^ n * u) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (cone_norm_sq_lt ht)).mul_const u
  have hlim := hVc.tendsto.comp hlim0
  simp only [Function.comp_def, hiter] at hlim
  have hWu : W u = W 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  -- `W(0) = 1 + t·s(0) = (t²; t²)_∞`
  have hS0s : Summable fun j : ℕ ↦ ∑ m ∈ range j, (-1) ^ (j + m) * (0 : 𝕜) ^ m *
      t ^ (j ^ 2 + 2 * j * m + j - m ^ 2 - m - 1) / qPochhammer (t ^ 2) (t ^ 2) j := by
    simpa only [coneSum_term_eq] using summable_conePoly ht0 ht (0 : 𝕜)
  have hE := (hasSum_qPochhammerInf_euler' (cone_norm_sq_lt ht) (t ^ 2)).tsum_eq
  rw [(hasSum_qPochhammerInf_euler' (cone_norm_sq_lt ht) (t ^ 2)).summable.tsum_eq_zero_add] at hE
  have hW0 : W 0 = 1 + t * coneSum t 0 := by
    simp only [hW, mul_zero, rrSq_zero_right, zero_mul, add_zero, one_mul]
  have hs0 : t * coneSum t 0 = ∑' k : ℕ, eulerCoeff (t ^ 2) (k + 1) * (t ^ 2) ^ (k + 1) := by
    rw [coneSum, hS0s.tsum_eq_zero_add]
    simp only [range_zero, sum_empty, zero_add]
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ coneSum_zero_term t k
  have h0 : eulerCoeff (t ^ 2) 0 * (t ^ 2) ^ 0 = 1 := by simp [eulerCoeff, qPochhammer]
  rw [h0] at hE
  change W u = _
  rw [hWu, hW0, hs0, ← hE]

end QSeries.Analytic
