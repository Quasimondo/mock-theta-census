module

public import MockTheta.N26T48AL
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Andrews' relation `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴`, and the Lambert series of `A`, `B`

For `q ∈ ℂ`, `0 < |q| < 1`, `Q = q²`, McIntosh's series converge and

* `A(q) = [(−q; Q)∞/(Q; Q)∞]·Σ_{r≥0} (−1)ʳq^{2r²+3r+1}/(1 − q^{2r+1})` (`n26_t48_hasSum_A`),
* `B(q) = [(−Q; Q)∞/(Q; Q)∞]·Σ_{r≥0} (−1)ʳq^{2r(r+1)}(1 + q^{2r+1})/(1 − q^{2r+1})`
  (`n26_t48_hasSum_B`),
* `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴` (`n26_t48_Andrews_holds`): Andrews' relation, so it is not
  a hypothesis of Theorem 48 in Lean.

Proof: as for (AL) in `MockTheta.N26T48AL`, with the Bailey pair
`1/(q; Q)_{n+1}² = Σ_{r≤n} a_r/((Q)_{n−r}(Q)_{n+r+1})`,
`a_r = (−1)ʳQ^{r(r+1)/2}(1 + q^{2r+1})/(1 − q^{2r+1})` (`QSeries.Identities.bailey_pair_odd`), and
the `₁φ₁` sum (`n26_t48_transfer`, `n26_t48_row`). Then (AL), the Lambert series of `A(−q)` and
(G) give Andrews' relation: the terms with even and with odd `n` of
`φ(−q)² = 1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ)` are the two Lambert series.
-/

@[expose] public section

namespace MockTheta.N26

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

variable {q : ℂ}

/-- `1 − q^{2k+1} ≠ 0`. -/
theorem n26_t48_one_sub_odd_ne (hq : ‖q‖ < 1) (k : ℕ) : 1 - q ^ (2 * k + 1) ≠ 0 := fun h ↦ by
  have h1 : q ^ (2 * k + 1) = 1 := by linear_combination -h
  have h2 : ‖q‖ ^ (2 * k + 1) = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne h2

/-- `a_r = (−1)ʳQ^{r(r+1)/2}(1 + q^{2r+1})/(1 − q^{2r+1})`, `Q = q²`. -/
noncomputable def n26_t48_a (q : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ r * (q ^ 2) ^ (r + 1).choose 2 * (1 + q ^ (2 * r + 1)) / (1 - q ^ (2 * r + 1))

/-- `‖a_r‖ ≤ 2/(1 − ‖q‖)`. -/
theorem n26_t48_norm_a_le (hq : ‖q‖ < 1) (r : ℕ) : ‖n26_t48_a q r‖ ≤ 2 / (1 - ‖q‖) := by
  have h1 : 0 < 1 - ‖q‖ := by linarith
  have hp : ‖q‖ ^ (2 * r + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * r + 1)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (q ^ (2 * r + 1))
    rw [norm_one, norm_pow] at h
    linarith
  have h3 : ‖1 + q ^ (2 * r + 1)‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) (q ^ (2 * r + 1))
    rw [norm_one, norm_pow] at h
    linarith
  have h4 : ‖(q ^ 2) ^ (r + 1).choose 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (n18_norm_sq_lt hq).le
  rw [n26_t48_a, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact div_le_div₀ (by norm_num)
    ((mul_le_mul h4 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)) h1 h2

/-- The double family `g(r, m) = a_r·u_{r+m}/((Q)_m(Q)_{m+2r+1})`, `Q = q²`. -/
noncomputable def n26_t48_g (q : ℂ) (u : ℕ → ℂ) (x : ℕ × ℕ) : ℂ :=
  n26_t48_a q x.1 * u (x.1 + x.2) /
    (qPochhammer (q ^ 2) (q ^ 2) x.2 * qPochhammer (q ^ 2) (q ^ 2) (x.2 + 2 * x.1 + 1))

/-- The Bailey pair: `Σ_{r≤n} a_r/((Q)_{n−r}(Q)_{n+r+1}) = 1/(q; Q)_{n+1}²`. -/
theorem n26_t48_bailey_odd (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    ∑ r ∈ range (n + 1), n26_t48_a q r /
        (qPochhammer (q ^ 2) (q ^ 2) (n - r) * qPochhammer (q ^ 2) (q ^ 2) (n + r + 1)) =
      1 / qPochhammer q (q ^ 2) (n + 1) ^ 2 := by
  have hQ := n18_norm_sq_lt hq
  rw [← bailey_pair_odd hq0 (qPochhammer_self_ne_zero hQ) (n26_t48_one_sub_odd_ne hq) n]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [n26_t48_a, div_div]
  congr 1
  ring

/-- The double family is absolutely summable if `‖u_n‖ ≤ C‖q‖ⁿ`. -/
theorem n26_t48_summable_norm_g (hq : ‖q‖ < 1) {u : ℕ → ℂ} {C : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C * ‖q‖ ^ n) : Summable fun x ↦ ‖n26_t48_g q u x‖ := by
  have hQ := n18_norm_sq_lt hq
  have hc := qPochhammerInf_norm_pos hQ
  have h1 : 0 < 1 - ‖q‖ := by linarith
  have hC : 0 ≤ C := by
    have := hu 0
    rw [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have s1 := hg.mul_left (2 / (1 - ‖q‖))
  have s2 := hg.mul_left
    (C / (qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ * qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (s1.mul_of_nonneg s2 (fun _ ↦ by positivity) fun _ ↦ by positivity)
  obtain ⟨r, m⟩ := x
  have ha := n26_t48_norm_a_le hq r
  have hu' : ‖u (r + m)‖ ≤ C * (‖q‖ ^ r * ‖q‖ ^ m) := by rw [← pow_add]; exact hu _
  have hd1 := qPochhammerInf_norm_le_norm_qPochhammer hQ m
  have hd2 := qPochhammerInf_norm_le_norm_qPochhammer hQ (m + 2 * r + 1)
  simp only [n26_t48_g, norm_div, norm_mul]
  calc ‖n26_t48_a q r‖ * ‖u (r + m)‖ /
        (‖qPochhammer (q ^ 2) (q ^ 2) m‖ * ‖qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r + 1)‖)
      ≤ 2 / (1 - ‖q‖) * (C * (‖q‖ ^ r * ‖q‖ ^ m)) /
        (qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖ * qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖) := by
        gcongr
    _ = _ := by ring

/-- The sum of the double family over `r + m = n` is `u_n/(q; Q)_{n+1}²`. -/
theorem n26_t48_sum_g_antidiag (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (u : ℕ → ℂ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, n26_t48_g q u x = u n / qPochhammer q (q ^ 2) (n + 1) ^ 2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have key : ∀ k ∈ range n.succ, n26_t48_g q u (k, n - k) =
      n26_t48_a q k /
        (qPochhammer (q ^ 2) (q ^ 2) (n - k) * qPochhammer (q ^ 2) (q ^ 2) (n + k + 1)) *
        u n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [n26_t48_g]
    rw [Nat.add_sub_cancel' hkn, show n - k + 2 * k + 1 = n + k + 1 by omega]
    ring
  rw [sum_congr rfl key, ← sum_mul, n26_t48_bailey_odd hq0 hq]
  ring

/-- **Bailey's lemma for the pair `n26_t48_bailey_odd`**: if `‖u_n‖ ≤ C‖q‖ⁿ` and
`Σ_m u_{r+m}/((Q)_m(Q)_{m+2r+1}) = R_r`, then `Σ_n u_n/(q; Q)_{n+1}² = Σ_r a_r·R_r`, and both
series converge. -/
theorem n26_t48_transfer (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : ℕ → ℂ} {C : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C * ‖q‖ ^ n) {R : ℕ → ℂ}
    (hR : ∀ r, HasSum (fun m : ℕ ↦ u (r + m) /
      (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r + 1))) (R r)) :
    HasSum (fun n : ℕ ↦ u n / qPochhammer q (q ^ 2) (n + 1) ^ 2)
        (∑' r, n26_t48_a q r * R r) ∧
      Summable fun r : ℕ ↦ n26_t48_a q r * R r := by
  have hS := (n26_t48_summable_norm_g hq hu).of_norm.hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have hμ : HasSum (fun n : ℕ ↦ u n / qPochhammer q (q ^ 2) (n + 1) ^ 2)
      (∑' x, n26_t48_g q u x) := by
    convert hsig using 1
    funext n
    rw [← n26_t48_sum_g_antidiag hq0 hq u n]
    exact (Finset.sum_coe_sort _ _).symm
  have hr : HasSum (fun r : ℕ ↦ n26_t48_a q r * R r) (∑' x, n26_t48_g q u x) :=
    hS.prod_fiberwise fun r ↦
      ((hR r).mul_left (n26_t48_a q r)).congr_fun fun m ↦ by
        simp only [n26_t48_g]; rw [mul_div_assoc]
  rw [hr.tsum_eq]
  exact ⟨hμ, hr.summable⟩

/-- The `₁φ₁` sum in the form used for the rows: if `ab = Q^{2r+2}`, then
`Σ_m (a; Q)_m(−1)ᵐQ^{m(m−1)/2}bᵐ/((Q)_m(Q)_{m+2r+1}) = (b; Q)∞/(Q; Q)∞`. -/
theorem n26_t48_row (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) {a b : ℂ}
    (hab : a * b = q ^ 2 * (q ^ 2) ^ (2 * r + 1)) :
    HasSum (fun m : ℕ ↦ qPochhammer a (q ^ 2) m * eulerCoeff (q ^ 2) m * b ^ m /
        qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r + 1))
      (qPochhammerInf b (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hQ := n18_norm_sq_lt hq
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hP := qPochhammer_self_ne_zero hQ
  have hJ := qPochhammerInf_self_ne_zero hQ
  have hAB : ∀ i : ℕ, a * b * (q ^ 2) ^ i ≠ 1 := fun i h ↦ by
    have h1 : ‖q‖ ^ (4 * r + 4 + 2 * i) = 1 := by
      rw [← norm_pow, show q ^ (4 * r + 4 + 2 * i) =
        q ^ 2 * (q ^ 2) ^ (2 * r + 1) * (q ^ 2) ^ i by ring, ← hab, h, norm_one]
    exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne h1
  have h := hasSum_onePhiOne hQ0 hQ hAB
  have e2 := qPochhammerInf_eq_qPochhammer_mul (q ^ 2) hQ (2 * r + 1)
  have hr2 := hP (2 * r + 1)
  have hI2 : qPochhammerInf (q ^ 2 * (q ^ 2) ^ (2 * r + 1)) (q ^ 2) ≠ 0 := fun h0 ↦
    hJ (by rw [e2, h0, mul_zero])
  rw [hab] at h
  convert h.div_const (qPochhammer (q ^ 2) (q ^ 2) (2 * r + 1)) using 1
  · funext m
    rw [show m + 2 * r + 1 = 2 * r + 1 + m by ring,
      qPochhammer_add' (a := q ^ 2) (q := q ^ 2) (2 * r + 1) m, div_div,
      mul_comm (qPochhammer (q ^ 2) (q ^ 2) (2 * r + 1))]
  · rw [e2]
    field_simp

/-- **The Lambert series of `A`**: the series of `A(q)` converges, with sum
`[(−q; q²)∞/(q²; q²)∞]·Σ_{r≥0} (−1)ʳq^{2r²+3r+1}/(1 − q^{2r+1})`, and the Lambert series
converges. -/
theorem n26_t48_hasSum_A (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun r : ℕ ↦ (-1) ^ r * q ^ (2 * r ^ 2 + 3 * r + 1) / (1 - q ^ (2 * r + 1))) ∧
    HasSum (fun n : ℕ ↦ q ^ (n + 1) ^ 2 * qPochhammer (-q) (q ^ 2) n /
        qPochhammer q (q ^ 2) (n + 1) ^ 2)
      (qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' r : ℕ, (-1) ^ r * q ^ (2 * r ^ 2 + 3 * r + 1) / (1 - q ^ (2 * r + 1))) := by
  have hQ := n18_norm_sq_lt hq
  have hP := qPochhammer_self_ne_zero hQ
  have hJ := qPochhammerInf_self_ne_zero hQ
  have hNO := qPochhammerInf_neg_mul_odd (q := -q) (by rwa [norm_neg])
  rw [neg_neg, neg_sq] at hNO
  have hK : qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    div_ne_zero (fun h ↦ by rw [h, mul_zero] at hNO; exact zero_ne_one hNO) hJ
  have hu : ∀ n : ℕ, ‖q ^ (n + 1) ^ 2 * qPochhammer (-q) (q ^ 2) n‖ ≤
      Real.exp (‖-q‖ / (1 - ‖q ^ 2‖)) * ‖q‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (norm_qPochhammer_le (-q) hQ n)
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by positivity)
      (Real.exp_pos _).le
  have hR : ∀ r : ℕ, HasSum (fun m : ℕ ↦
      q ^ (r + m + 1) ^ 2 * qPochhammer (-q) (q ^ 2) (r + m) /
        (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r + 1)))
      (q ^ (r + 1) ^ 2 * qPochhammer (-q) (q ^ 2) r *
        (qPochhammerInf (-q * (q ^ 2) ^ (r + 1)) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2))) := by
    intro r
    convert (n26_t48_row hq0 hq r (a := -q * (q ^ 2) ^ r) (b := -q * (q ^ 2) ^ (r + 1))
      (by ring)).mul_left (q ^ (r + 1) ^ 2 * qPochhammer (-q) (q ^ 2) r) using 1
    funext m
    have hm := hP m
    have hd := hP (m + 2 * r + 1)
    have hN : (r + m + 1) ^ 2 = (r + 1) ^ 2 + (2 * m.choose 2 + (2 * r + 3) * m) := by
      nlinarith [add_two_mul_choose_two m]
    have hB : (-1 : ℂ) ^ m * (-q * (q ^ 2) ^ (r + 1)) ^ m = q ^ ((2 * r + 3) * m) := by
      rw [← mul_pow, pow_mul]; congr 1; ring
    rw [qPochhammer_add' (a := -q) (q := q ^ 2) r m, eulerCoeff, hN,
      pow_add q ((r + 1) ^ 2), pow_add q (2 * m.choose 2), ← hB, pow_mul q 2 (m.choose 2)]
    field_simp
  obtain ⟨h1, h2⟩ := n26_t48_transfer hq0 hq hu hR
  have hfun : (fun r : ℕ ↦ n26_t48_a q r * (q ^ (r + 1) ^ 2 * qPochhammer (-q) (q ^ 2) r *
      (qPochhammerInf (-q * (q ^ 2) ^ (r + 1)) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)))) =
      fun r ↦ qPochhammerInf (-q) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
        ((-1) ^ r * q ^ (2 * r ^ 2 + 3 * r + 1) / (1 - q ^ (2 * r + 1))) := by
    funext r
    have e1 := qPochhammerInf_eq_qPochhammer_mul (-q) hQ (r + 1)
    have e2 : qPochhammer (-q) (q ^ 2) (r + 1) =
        qPochhammer (-q) (q ^ 2) r * (1 + q ^ (2 * r + 1)) := by
      rw [qPochhammer_succ']; congr 1; ring
    have hm := n26_t48_one_sub_odd_ne hq r
    have ex : (q ^ 2) ^ (r + 1).choose 2 * q ^ (r + 1) ^ 2 = q ^ (2 * r ^ 2 + 3 * r + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; nlinarith [two_mul_choose_succ_two r]
    rw [n26_t48_a, e1, e2, ← ex]
    field_simp
  rw [hfun] at h1 h2
  rw [tsum_mul_left] at h1
  exact ⟨(summable_mul_left_iff hK).mp h2, h1⟩

/-- **The Lambert series of `B`**: the series of `B(q)` converges, with sum
`[(−q²; q²)∞/(q²; q²)∞]·Σ_{r≥0} (−1)ʳq^{2r(r+1)}(1 + q^{2r+1})/(1 − q^{2r+1})`, and the Lambert
series converges. -/
theorem n26_t48_hasSum_B (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun r : ℕ ↦ (-1) ^ r * q ^ (2 * r * (r + 1)) * (1 + q ^ (2 * r + 1)) /
      (1 - q ^ (2 * r + 1))) ∧
    HasSum (fun n : ℕ ↦ q ^ (n * (n + 1)) * qPochhammer (-q ^ 2) (q ^ 2) n /
        qPochhammer q (q ^ 2) (n + 1) ^ 2)
      (qPochhammerInf (-q ^ 2) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' r : ℕ, (-1) ^ r * q ^ (2 * r * (r + 1)) * (1 + q ^ (2 * r + 1)) /
          (1 - q ^ (2 * r + 1))) := by
  have hQ := n18_norm_sq_lt hq
  have hP := qPochhammer_self_ne_zero hQ
  have hJ := qPochhammerInf_self_ne_zero hQ
  have hNO := qPochhammerInf_neg_mul_odd hQ
  have hK : qPochhammerInf (-q ^ 2) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    div_ne_zero (fun h ↦ by rw [h, zero_mul] at hNO; exact zero_ne_one hNO) hJ
  have hu : ∀ n : ℕ, ‖q ^ (n * (n + 1)) * qPochhammer (-q ^ 2) (q ^ 2) n‖ ≤
      Real.exp (‖-q ^ 2‖ / (1 - ‖q ^ 2‖)) * ‖q‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (norm_qPochhammer_le (-q ^ 2) hQ n)
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)) (by positivity)
      (Real.exp_pos _).le
  have hR : ∀ r : ℕ, HasSum (fun m : ℕ ↦
      q ^ ((r + m) * (r + m + 1)) * qPochhammer (-q ^ 2) (q ^ 2) (r + m) /
        (qPochhammer (q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) (m + 2 * r + 1)))
      (q ^ (r * (r + 1)) * qPochhammer (-q ^ 2) (q ^ 2) r *
        (qPochhammerInf (-q ^ 2 * (q ^ 2) ^ r) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2))) := by
    intro r
    convert (n26_t48_row hq0 hq r (a := -q ^ 2 * (q ^ 2) ^ r) (b := -q ^ 2 * (q ^ 2) ^ r)
      (by ring)).mul_left (q ^ (r * (r + 1)) * qPochhammer (-q ^ 2) (q ^ 2) r) using 1
    funext m
    have hm := hP m
    have hd := hP (m + 2 * r + 1)
    have hN : (r + m) * (r + m + 1) = r * (r + 1) + (2 * m.choose 2 + (2 * r + 2) * m) := by
      nlinarith [add_two_mul_choose_two m]
    have hB : (-1 : ℂ) ^ m * (-q ^ 2 * (q ^ 2) ^ r) ^ m = q ^ ((2 * r + 2) * m) := by
      rw [← mul_pow, pow_mul]; congr 1; ring
    rw [qPochhammer_add' (a := -q ^ 2) (q := q ^ 2) r m, eulerCoeff, hN,
      pow_add q (r * (r + 1)), pow_add q (2 * m.choose 2), ← hB, pow_mul q 2 (m.choose 2)]
    field_simp
  obtain ⟨h1, h2⟩ := n26_t48_transfer hq0 hq hu hR
  have hfun : (fun r : ℕ ↦ n26_t48_a q r * (q ^ (r * (r + 1)) * qPochhammer (-q ^ 2) (q ^ 2) r *
      (qPochhammerInf (-q ^ 2 * (q ^ 2) ^ r) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2)))) =
      fun r ↦ qPochhammerInf (-q ^ 2) (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
        ((-1) ^ r * q ^ (2 * r * (r + 1)) * (1 + q ^ (2 * r + 1)) / (1 - q ^ (2 * r + 1))) := by
    funext r
    have e1 := qPochhammerInf_eq_qPochhammer_mul (-q ^ 2) hQ r
    have hm := n26_t48_one_sub_odd_ne hq r
    have ex : (q ^ 2) ^ (r + 1).choose 2 * q ^ (r * (r + 1)) = q ^ (2 * r * (r + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; nlinarith [two_mul_choose_succ_two r]
    rw [n26_t48_a, e1, ← ex]
    field_simp
  rw [hfun] at h1 h2
  rw [tsum_mul_left] at h1
  exact ⟨(summable_mul_left_iff hK).mp h2, h1⟩

/-- `A(−q) = −[(q; q²)∞/(q²; q²)∞]·Σ_{r≥0} q^{2r²+3r+1}/(1 + q^{2r+1})`. -/
theorem n26_t48_A_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n26_t48_A (-q) = -(qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2) *
      ∑' r : ℕ, q ^ (2 * r ^ 2 + 3 * r + 1) / (1 + q ^ (2 * r + 1))) := by
  have h := (n26_t48_hasSum_A (neg_ne_zero.mpr hq0) (by rwa [norm_neg])).2.tsum_eq
  simp only [neg_neg, neg_sq] at h
  have hterm : ∀ r : ℕ, (-1 : ℂ) ^ r * (-q) ^ (2 * r ^ 2 + 3 * r + 1) /
      (1 - (-q) ^ (2 * r + 1)) = -(q ^ (2 * r ^ 2 + 3 * r + 1) / (1 + q ^ (2 * r + 1))) := by
    intro r
    have h1 : (-1 : ℂ) ^ r * (-1) ^ (2 * r ^ 2 + 3 * r + 1) = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨r ^ 2 + 2 * r, by ring⟩
    rw [Odd.neg_pow (n := 2 * r + 1) ⟨r, rfl⟩ q, neg_pow q (2 * r ^ 2 + 3 * r + 1), sub_neg_eq_add,
      ← mul_assoc, h1]
    ring
  simp only [hterm] at h
  rw [tsum_neg, mul_neg] at h
  rw [← h, n26_t48_A]
  simp only [neg_neg, neg_sq]

/-- The terms with even and with odd `n` of the Lambert series of `φ(−q)²` (G):
`1 + 4Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}/(1 + qⁿ) =
[1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})] − 4Σ_{r≥0} q^{2r²+3r+1}/(1 + q^{2r+1})`. -/
theorem n26_t48_G_split (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 + 4 * ∑' n : ℕ, (-1) ^ (n + 1) * q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)) =
      (1 + 4 * ∑' k : ℕ, q ^ (2 * (k + 1) ^ 2 + (k + 1)) / (1 + q ^ (2 * (k + 1)))) -
        4 * ∑' r : ℕ, q ^ (2 * r ^ 2 + 3 * r + 1) / (1 + q ^ (2 * r + 1)) := by
  have ha := (hasSum_lambert_neg_one_nat two_ne_zero hq0 hq).summable
  have LS := n26_t48_lambert_split hq0 hq
  have he : Summable fun k : ℕ ↦ q ^ (2 * k + 2).choose 2 / (1 + q ^ (2 * k + 1)) :=
    ha.comp_injective (i := fun k ↦ 2 * k) fun x y h ↦ by
      have h' : 2 * x = 2 * y := h
      omega
  have ho : Summable fun k : ℕ ↦ q ^ (2 * k + 1 + 2).choose 2 / (1 + q ^ (2 * k + 1 + 1)) :=
    ha.comp_injective (i := fun k ↦ 2 * k + 1) fun x y h ↦ by
      have h' : 2 * x + 1 = 2 * y + 1 := h
      omega
  have hs := tsum_even_add_odd (f := fun n : ℕ ↦ q ^ (n + 2).choose 2 / (1 + q ^ (n + 1))) he ho
  have ee : ∀ k : ℕ, (2 * (k + 1)).choose 2 = 2 * k ^ 2 + 3 * k + 1 := fun k ↦ by
    have h : 2 * (2 * k + 1 + 1).choose 2 = (2 * k + 1) * (2 * k + 1 + 1) :=
      two_mul_choose_succ_two (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h
    nlinarith
  have eo : ∀ k : ℕ, (2 * k + 1 + 2).choose 2 = 2 * (k + 1) ^ 2 + (k + 1) := fun k ↦ by
    have h : 2 * (2 * k + 1 + 2).choose 2 = (2 * k + 2) * (2 * k + 1 + 2) :=
      two_mul_choose_succ_two (2 * k + 2)
    nlinarith
  simp only [eo, show ∀ k : ℕ, 2 * k + 1 + 1 = 2 * (k + 1) from fun k ↦ by ring] at hs
  simp only [ee] at hs
  linear_combination LS + 4 * hs

/-- **Andrews' relation** (v64 §5; McIntosh, eq. (9)) holds for every `q ∈ ℂ` with
`0 < |q| < 1`: `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴`. -/
theorem n26_t48_Andrews_holds (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n26_t48_Andrews q := by
  have hAL := n26_t48_AL_holds hq0 hq
  have hA := n26_t48_A_neg hq0 hq
  have hsp := n26_t48_G_split hq0 hq
  have hNO := qPochhammerInf_neg_mul_odd hq
  have hJ2 := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hq)
  have hO : qPochhammerInf q (q ^ 2) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hNO; exact zero_ne_one hNO
  have hN : qPochhammerInf (-q) q = (qPochhammerInf q (q ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left hNO
  rw [one_add_four_mul_tsum_lambert_alt hq0 hq, hN, n18_e1_eq hq] at hsp
  unfold n26_t48_Andrews
  unfold n26_t48_AL at hAL
  rw [hAL, hA, n18_e1_eq hq]
  linear_combination (norm := (field_simp; ring))
    (-(qPochhammerInf q (q ^ 2) / qPochhammerInf (q ^ 2) (q ^ 2))) * hsp

end MockTheta.N26
