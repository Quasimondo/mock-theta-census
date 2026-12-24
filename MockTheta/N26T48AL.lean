module

public import MockTheta.N26T48
public import QSeries.Analytic.OnePhiOne
public import QSeries.Identities.QBinomialPF
public import QSeries.AppellLerch.ThetaQuotient
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# (AL) of v64: the Lambert series of McIntosh's `μ`

For `q ∈ ℂ`, `0 < |q| < 1`, `Q = q²`:

`μ(q) = Σ_{n≥0} (−1)ⁿq^{n²}(q; Q)_n/(−Q; Q)_n²
      = [(q; Q)∞/(Q; Q)∞]·[1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})]`

(`n26_t48_hasSum_mu`, `n26_t48_AL_holds`): the series of `μ` converges and (AL) holds. So (AL)
is not a hypothesis of Theorem 48 in Lean.

Proof (Bailey's lemma for `ρ₁ = q`, `ρ₂ → ∞`, base `Q`, `a = 1`, written out): by the Bailey
pair `1/(−Q; Q)_n² = Σ_{r≤n} α_r/((Q)_{n−r}(Q)_{n+r})`, `α₀ = 1`,
`α_r = 4(−1)ʳQ^{r(r+1)/2}/(1 + Qʳ)` (`QSeries.Identities.bailey_pair_neg_one`), the term `n` of
`μ` is the sum over `r + m = n` of the double family
`f(r, m) = α_r·u_{r+m}/((Q)_m(Q)_{m+2r})`, `u_n = (−1)ⁿq^{n²}(q; Q)_n` (`n26_t48_f`); summed over
`m` first, the `₁φ₁` sum (`QSeries.Analytic.hasSum_onePhiOne` with `A = B = qQʳ`) gives
`α_r·(−1)ʳq^{r²}·(q; Q)∞/(Q; Q)∞` (`n26_t48_hasSum_row`).
-/

@[expose] public section

namespace MockTheta.N26

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

variable {q : ℂ}

/-- `α₀ = 1`, `α_r = 4(−1)ʳQ^{r(r+1)/2}/(1 + Qʳ)` for `r ≥ 1`. -/
noncomputable def n26_t48_alpha (Q : ℂ) : ℕ → ℂ
  | 0 => 1
  | r + 1 => 4 * (-1) ^ (r + 1) * Q ^ (r + 2).choose 2 / (1 + Q ^ (r + 1))

/-- `u_n = (−1)ⁿq^{n²}(q; q²)_n`. -/
noncomputable def n26_t48_u (q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * q ^ n ^ 2 * qPochhammer q (q ^ 2) n

/-- The double family `f(r, m) = α_r·u_{r+m}/((Q)_m(Q)_{m+2r})`, `Q = q²`. -/
noncomputable def n26_t48_f (q : ℂ) (x : ℕ × ℕ) : ℂ :=
  n26_t48_alpha (q ^ 2) x.1 * n26_t48_u q (x.1 + x.2) /
    (qPochhammer (q ^ 2) (q ^ 2) x.2 * qPochhammer (q ^ 2) (q ^ 2) (x.2 + 2 * x.1))

/-- The Bailey pair: `Σ_{r≤n} α_r/((Q)_{n−r}(Q)_{n+r}) = 1/(−Q; Q)_n²`. -/
theorem n26_t48_bailey (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    ∑ r ∈ range (n + 1), n26_t48_alpha (q ^ 2) r /
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r)) =
      1 / qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 := by
  have hQ := n18_norm_sq_lt hq
  have h := bailey_pair_neg_one (q := q ^ 2) (pow_ne_zero 2 hq0) (qPochhammer_self_ne_zero hQ)
    (fun k ↦ by
      rcases k with _ | k
      · norm_num
      · exact one_add_pow_ne_zero hQ k) n
  rw [sum_range_succ', ← h, add_comm]
  simp only [n26_t48_alpha, Nat.sub_zero, add_zero]
  congr 1
  · ring
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [div_div]
    congr 1
    ring

/-- `‖α_r‖ ≤ 4/(1 − ‖Q‖)`. -/
theorem n26_t48_norm_alpha_le {Q : ℂ} (hQ : ‖Q‖ < 1) (r : ℕ) :
    ‖n26_t48_alpha Q r‖ ≤ 4 / (1 - ‖Q‖) := by
  have h1 : 0 < 1 - ‖Q‖ := by linarith
  rcases r with _ | r
  · rw [n26_t48_alpha, norm_one, le_div_iff₀ h1]
    linarith [norm_nonneg Q]
  · have h2 := le_norm_one_add_pow hQ r
    have h3 : ‖Q‖ ^ (r + 2).choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
    rw [n26_t48_alpha, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one,
      one_pow, mul_one, Complex.norm_ofNat]
    exact div_le_div₀ (by norm_num) (by linarith) h1 h2

/-- The double family is absolutely summable. -/
theorem n26_t48_summable_norm_f (hq : ‖q‖ < 1) : Summable fun x ↦ ‖n26_t48_f q x‖ := by
  have hQ := n18_norm_sq_lt hq
  have hc := qPochhammerInf_norm_pos hQ
  have h1 : 0 < 1 - ‖q ^ 2‖ := by linarith
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have s1 := hg.mul_left (4 / (1 - ‖q ^ 2‖))
  have s2 := hg.mul_left (Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) /
    (qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ * qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (s1.mul_of_nonneg s2 (fun _ ↦ by positivity) fun _ ↦ by positivity)
  obtain ⟨r, m⟩ := x
  have ha := n26_t48_norm_alpha_le hQ r
  have hu : ‖n26_t48_u q (r + m)‖ ≤ ‖q‖ ^ r * ‖q‖ ^ m * Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) := by
    rw [n26_t48_u, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← pow_add]
    refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_)
      (norm_qPochhammer_le q hQ _) (norm_nonneg _) (by positivity)
    nlinarith [Nat.zero_le (r + m)]
  have hd1 := qPochhammerInf_norm_le_norm_qPochhammer hQ m
  have hd2 := qPochhammerInf_norm_le_norm_qPochhammer hQ (m + 2 * r)
  simp only [n26_t48_f, norm_div, norm_mul]
  calc ‖n26_t48_alpha (q ^ 2) r‖ * ‖n26_t48_u q (r + m)‖ /
        (‖qPochhammer (q ^ 2) (q ^ 2) m‖ * ‖qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r)‖)
      ≤ 4 / (1 - ‖q ^ 2‖) * (‖q‖ ^ r * ‖q‖ ^ m * Real.exp (‖q‖ / (1 - ‖q ^ 2‖))) /
        (qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ * qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖) := by
        gcongr
    _ = _ := by ring

/-- The sum of the double family over `r + m = n` is the term `n` of `μ`. -/
theorem n26_t48_sum_f_antidiag (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    ∑ x ∈ antidiagonal n, n26_t48_f q x =
      (-1) ^ n * q ^ n ^ 2 * qPochhammer q (q ^ 2) n / qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have key : ∀ k ∈ range n.succ, n26_t48_f q (k, n - k) =
      n26_t48_alpha (q ^ 2) k /
        (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer (q ^ 2) (q ^ 2) (n + k)) *
        n26_t48_u q n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [n26_t48_f]
    rw [Nat.add_sub_cancel' hkn, show n - k + 2 * k = n + k by omega]
    ring
  rw [sum_congr rfl key, ← sum_mul, n26_t48_bailey hq0 hq, n26_t48_u]
  ring

/-- The sum of the double family over `m`: by the `₁φ₁` sum,
`Σ_m u_{r+m}/((Q)_m(Q)_{m+2r}) = (−1)ʳq^{r²}·(q; Q)∞/(Q; Q)∞`. -/
theorem n26_t48_hasSum_row (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    HasSum (fun m : ℕ ↦ n26_t48_u q (r + m) /
        (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r)))
      ((-1) ^ r * q ^ r ^ 2 * (qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2))) := by
  have hQ := n18_norm_sq_lt hq
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hP := qPochhammer_self_ne_zero hQ
  have hJ := qPochhammerInf_self_ne_zero hQ
  have haa : q * (q ^ 2) ^ r * (q * (q ^ 2) ^ r) = q ^ 2 * (q ^ 2) ^ (2 * r) := by ring
  have hAB : ∀ i : ℕ, q * (q ^ 2) ^ r * (q * (q ^ 2) ^ r) * (q ^ 2) ^ i ≠ 1 := fun i h ↦ by
    have h1 : ‖q‖ ^ (2 + 4 * r + 2 * i) = 1 := by
      rw [← norm_pow, show q ^ (2 + 4 * r + 2 * i) =
        q * (q ^ 2) ^ r * (q * (q ^ 2) ^ r) * (q ^ 2) ^ i by ring, h, norm_one]
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne h1
  have h := hasSum_onePhiOne hQ0 hQ hAB
  have e1 := qPochhammerInf_eq_qPochhammer_mul q hQ r
  have e2 := qPochhammerInf_eq_qPochhammer_mul (q ^ 2) hQ (2 * r)
  have hr2 := hP (2 * r)
  have hI2 : qPochhammerInf (q ^ 2 * (q ^ 2) ^ (2 * r)) (q ^ 2) ≠ 0 := fun h0 ↦
    hJ (by rw [e2, h0, mul_zero])
  rw [haa] at h
  convert h.mul_left ((-1) ^ r * q ^ r ^ 2 * qPochhammer q (q ^ 2) r /
    qPochhammer (q ^ 2) (q ^ 2) (2 * r)) using 1
  · funext m
    have hm := hP m
    have e3 := qPochhammer_add' (a := q ^ 2) (q := q ^ 2) (2 * r) m
    have hrm : qPochhammer (q ^ 2 * (q ^ 2) ^ (2 * r)) (q ^ 2) m ≠ 0 := fun h0 ↦
      hP (2 * r + m) (by rw [e3, h0, mul_zero])
    have ex : q ^ (r + m) ^ 2 = q ^ r ^ 2 * ((q ^ 2) ^ m.choose 2 * (q * (q ^ 2) ^ r) ^ m) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      nlinarith [add_two_mul_choose_two m]
    rw [n26_t48_u, qPochhammer_add' (a := q) (q := q ^ 2) r m, show m + 2 * r = 2 * r + m by ring,
      e3, eulerCoeff, ex, pow_add (-1 : ℂ)]
    field_simp
  · rw [e1, e2]
    field_simp

/-- **The series of `μ` converges, with the sum of (AL)**:
`Σ_{n≥0} (−1)ⁿq^{n²}(q; q²)_n/(−q²; q²)_n² =
[(q; q²)∞/(q²; q²)∞]·[1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})]`, and the Lambert series converges. -/
theorem n26_t48_hasSum_mu (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1)))) ∧
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ n ^ 2 * qPochhammer q (q ^ 2) n /
        qPochhammer (-q ^ 2) (q ^ 2) n ^ 2)
      (qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
        (1 + 4 * ∑' k : ℕ, q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1))))) := by
  have hQ := n18_norm_sq_lt hq
  have hJ := qPochhammerInf_self_ne_zero hQ
  have hO : qPochhammerInf q (q ^ 2) ≠ 0 := fun h ↦ by
    have hNO := qPochhammerInf_neg_mul_odd hq
    rw [h, mul_zero] at hNO; exact zero_ne_one hNO
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) :=
    ⟨_, rfl⟩
  have hK0 : K ≠ 0 := by rw [hK]; exact div_ne_zero hO hJ
  rw [← hK]
  have hS := (n26_t48_summable_norm_f hq).of_norm.hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have hμ : HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ n ^ 2 * qPochhammer q (q ^ 2) n /
      qPochhammer (-q ^ 2) (q ^ 2) n ^ 2) (∑' x, n26_t48_f q x) := by
    convert hsig using 1
    funext n
    rw [← n26_t48_sum_f_antidiag hq0 hq n]
    exact (Finset.sum_coe_sort _ _).symm
  have hr : HasSum (fun r : ℕ ↦ n26_t48_alpha (q ^ 2) r * ((-1) ^ r * q ^ r ^ 2 * K))
      (∑' x, n26_t48_f q x) := by
    rw [hK]
    exact hS.prod_fiberwise fun r ↦
      ((n26_t48_hasSum_row hq0 hq r).mul_left (n26_t48_alpha (q ^ 2) r)).congr_fun fun m ↦ by
        simp only [n26_t48_f]; rw [mul_div_assoc]
  have hr1 : HasSum (fun k : ℕ ↦ n26_t48_alpha (q ^ 2) (k + 1) *
      ((-1) ^ (k + 1) * q ^ (k + 1) ^ 2 * K)) ((∑' x, n26_t48_f q x) - K) := by
    convert (hasSum_nat_add_iff' 1).mpr hr using 2
    simp [n26_t48_alpha]
  have ht : HasSum (fun k : ℕ ↦ q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1))))
      (((∑' x, n26_t48_f q x) - K) / (4 * K)) := by
    convert hr1.div_const (4 * K) using 1
    funext k
    have h1 : ((-1 : ℂ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    have ex : q ^ (2 * (k + 1) ^ 2 + (k + 1)) = (q ^ 2) ^ (k + 2).choose 2 * q ^ (k + 1) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      nlinarith [two_mul_choose_succ_two (k + 1)]
    have hd := one_add_pow_ne_zero hQ k
    simp only [n26_t48_alpha]
    rw [ex, pow_mul q 2 (k + 1)]
    generalize (-1 : ℂ) ^ (k + 1) = s at h1
    generalize (q ^ 2) ^ (k + 2).choose 2 = X
    generalize q ^ (k + 1) ^ 2 = Y
    generalize (q ^ 2) ^ (k + 1) = D at hd
    field_simp
    linear_combination (-(X * Y)) * h1
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq]
  convert hμ using 1
  field_simp
  ring

/-- **(AL)** of v64 §5 holds for every `q ∈ ℂ` with `0 < |q| < 1`. -/
theorem n26_t48_AL_holds (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n26_t48_AL q :=
  (n26_t48_hasSum_mu hq0 hq).2.tsum_eq

end MockTheta.N26
