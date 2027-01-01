module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import QSeries.Analytic.AltSumRate
import Mathlib.Tactic

/-!
# Gaussian sums over `ℤⁿ` near `t = 0`

Elementary bounds for theta-type series `Σ_{ν∈ℤⁿ} e^{−t·P(ν)}` whose quadratic part is uniformly
positive, as `t → 0⁺`: they grow at most like `t^{−n}`. Used to show that theta series over
cones (Hecke-type sums, indefinite theta series with positive cones) and Appell–Lerch sums grow at
most polynomially in `1/Im τ`.

* `hasSum_int_pow_natAbs`: `Σ_{m∈ℤ} r^{|m|} = (1 + r)/(1 − r)` for `0 ≤ r < 1`;
* `hasSum_pi_prod`: for `g ≥ 0` summable, `Σ_{ν : Fin n → α} ∏ᵢ g(νᵢ) = (Σ g)ⁿ`;
* `int_gauss_bound`: `Σ_{m∈ℤ} e^{−t(εm² − A|m|)} ≤ C/t` for `0 < t ≤ T` (`ε > 0`);
* `lattice_gauss_bound`: `Σ_{ν∈ℤⁿ} e^{−t·Σᵢ(ενᵢ² − A|νᵢ|)} ≤ C·t^{−n}` for `0 < t ≤ T`.
-/

@[expose] public section

open Real Finset

noncomputable section

namespace QSeries.Analytic

/-- `Σ_{m∈ℤ} r^{|m|} = (1 + r)/(1 − r)` for `0 ≤ r < 1`. -/
theorem hasSum_int_pow_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun m : ℤ ↦ r ^ m.natAbs) ((1 + r) / (1 - r)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hg2 : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r * (1 - r)⁻¹) := by
    simpa [pow_succ, mul_comm] using hg.mul_left r
  have := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ ↦ r ^ m.natAbs)
    (by simpa using hg) (by
      exact hg2.congr_fun fun n ↦ by congr 1)
  convert this using 1
  have : (1 - r) ≠ 0 := by linarith
  field_simp

/-- For `g ≥ 0` summable on `α`: `Σ_{ν : Fin n → α} ∏ᵢ g(νᵢ) = (Σ_a g a)ⁿ`. -/
theorem hasSum_pi_prod {α : Type*} {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g) :
    ∀ n : ℕ, HasSum (fun ν : Fin n → α ↦ ∏ i, g (ν i)) ((∑' a, g a) ^ n)
  | 0 => by
    simp
  | n + 1 => by
    have ih := hasSum_pi_prod hg0 hg n
    have hn : Summable fun x ↦ ‖g x‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hg
    have hm : Summable fun ν : Fin n → α ↦ ‖∏ i, g (ν i)‖ := by
      refine ih.summable.congr fun ν ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ ↦ hg0 _)]
    have hprod : HasSum (fun p : α × (Fin n → α) ↦ g p.1 * ∏ i, g (p.2 i))
        ((∑' a, g a) * ∑' ν : Fin n → α, ∏ i, g (ν i)) := by
      rw [tsum_mul_tsum_of_summable_norm hn hm]
      exact (summable_mul_of_summable_norm hn hm).hasSum
    rw [ih.tsum_eq, ← pow_succ'] at hprod
    rw [← (Fin.consEquiv fun _ ↦ α).hasSum_iff]
    refine hprod.congr_fun fun p ↦ ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- **Gaussian sums over `ℤ`.** For `ε > 0`, real `A`, `T > 0` there is `C` such that for
`0 < t ≤ T` the series `Σ_{m∈ℤ} e^{−t(εm² − A|m|)}` converges with sum at most `C/t`. -/
theorem int_gauss_bound {ε A T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      Summable (fun m : ℤ ↦ Real.exp (-(t * (ε * (m : ℝ) ^ 2 - A * |(m : ℝ)|)))) ∧
      ∑' m : ℤ, Real.exp (-(t * (ε * (m : ℝ) ^ 2 - A * |(m : ℝ)|))) ≤ C / t := by
  set K := Real.exp (T * A ^ 2 / (2 * ε))
  have hK : 0 < K := Real.exp_pos _
  refine ⟨2 * K * (T * ε + 2) / ε, by positivity, fun t ht htT ↦ ?_⟩
  set r := Real.exp (-(t * ε / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hgeo := hasSum_int_pow_natAbs hr0 hr1
  have hbound : ∀ m : ℤ, Real.exp (-(t * (ε * (m : ℝ) ^ 2 - A * |(m : ℝ)|))) ≤
      K * r ^ m.natAbs := by
    intro m
    have hm : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have hsq : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
      rw [← sq_abs]
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ |(m : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
        nlinarith
    have hr : r ^ m.natAbs = Real.exp (-(t * ε / 2) * |(m : ℝ)|) := by
      rw [← hm, ← Real.exp_nat_mul]; ring_nf
    rw [hr, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : t * A ^ 2 / (2 * ε) ≤ T * A ^ 2 / (2 * ε) := by gcongr
    have h2 : 0 ≤ (ε * |(m : ℝ)| - A) ^ 2 / (2 * ε) := by positivity
    have h3 : (ε * |(m : ℝ)| - A) ^ 2 / (2 * ε) =
        ε * |(m : ℝ)| ^ 2 / 2 - A * |(m : ℝ)| + A ^ 2 / (2 * ε) := by
      field_simp; ring
    have h4 : |(m : ℝ)| ^ 2 = (m : ℝ) ^ 2 := sq_abs _
    have h5 : t * (ε * (m : ℝ) ^ 2 / 2) ≥ t * (ε / 2 * |(m : ℝ)|) := by
      apply mul_le_mul_of_nonneg_left _ ht.le; nlinarith
    have h6 : t * A ^ 2 / (2 * ε) = t * (A ^ 2 / (2 * ε)) := by ring
    have h7 : 0 ≤ t * (ε * (m : ℝ) ^ 2 / 2 - A * |(m : ℝ)| + A ^ 2 / (2 * ε)) := by
      rw [← h4, ← h3]; exact mul_nonneg ht.le h2
    nlinarith
  have hsum : Summable (fun m : ℤ ↦ Real.exp (-(t * (ε * (m : ℝ) ^ 2 - A * |(m : ℝ)|)))) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hbound (hgeo.summable.mul_left K)
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℤ, Real.exp (-(t * (ε * (m : ℝ) ^ 2 - A * |(m : ℝ)|)))
      ≤ ∑' m : ℤ, K * r ^ m.natAbs := hsum.tsum_le_tsum hbound (hgeo.summable.mul_left K)
    _ = K * ((1 + r) / (1 - r)) := by rw [tsum_mul_left, hgeo.tsum_eq]
    _ ≤ K * (2 * (1 + 2 / (t * ε))) := by
        gcongr
        have hs : 0 < t * ε / 2 := by positivity
        have := inv_one_sub_exp_neg_le hs
        rw [div_eq_mul_inv]
        have e : 1 / (t * ε / 2) = 2 / (t * ε) := by field_simp
        rw [e] at this
        nlinarith [inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 - r)]
    _ ≤ 2 * K * (T * ε + 2) / ε / t := by
        rw [le_div_iff₀ ht]
        have : K * (2 * (1 + 2 / (t * ε))) * t = 2 * K * (t * ε + 2) / ε := by
          field_simp
        rw [this]
        gcongr

/-- **Gaussian sums over `ℤⁿ`.** For `ε > 0`, real `A`, `T > 0` there is `C` such that for
`0 < t ≤ T` the series `Σ_{ν∈ℤⁿ} e^{−t·Σᵢ(ενᵢ² − A|νᵢ|)}` converges with sum at most
`C·t^{−n}`. -/
theorem lattice_gauss_bound (n : ℕ) {ε A T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      Summable (fun ν : Fin n → ℤ ↦
        Real.exp (-(t * ∑ i, (ε * (ν i : ℝ) ^ 2 - A * |(ν i : ℝ)|)))) ∧
      ∑' ν : Fin n → ℤ, Real.exp (-(t * ∑ i, (ε * (ν i : ℝ) ^ 2 - A * |(ν i : ℝ)|))) ≤
        C * t ^ (-(n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := int_gauss_bound hε hT
  refine ⟨C ^ n, by positivity, fun t ht htT ↦ ?_⟩
  obtain ⟨hs, hle⟩ := h t ht htT
  have hp := hasSum_pi_prod (fun _ ↦ (Real.exp_pos _).le) hs n
  have he : ∀ ν : Fin n → ℤ, Real.exp (-(t * ∑ i, (ε * (ν i : ℝ) ^ 2 - A * |(ν i : ℝ)|))) =
      ∏ i, Real.exp (-(t * (ε * (ν i : ℝ) ^ 2 - A * |(ν i : ℝ)|))) := by
    intro ν
    rw [← Real.exp_sum]; congr 1
    rw [mul_sum, ← sum_neg_distrib]
  simp only [he]
  refine ⟨hp.summable, ?_⟩
  rw [hp.tsum_eq, Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) hle n

end QSeries.Analytic
