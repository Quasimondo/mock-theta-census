module

public import MockTheta.N76BT259e
public import MockTheta.Z8Lap
public import MockTheta.Z10Amp
import Mathlib.Tactic

/-!
# v241 Theorem 259 (a): the blocks of `F(q; q)`

`q = ζe^{−t}`, `F(q; q) = Σ_n qⁿq^{n(n+1)/2}(−q; q)_n`. Summed in blocks `n = jm + r`
(`0 ≤ r < m`), the block `j` is `G(j)` with
`G(x) = e^{−mtx}·Σ_{r<m} q^r f_r(x)` (`n76_p0_G`), `f_r` the functions of Lemma P300 of v231
(`z8_f`). The factor `e^{−mtx}q^r` is entire and of modulus `≤ 1` for `Re x ≥ 0`, so `G` has
the bound of `F(1; ·)` (`n76_p0_bound`), and with `X = m²tx` it is `e^{−X/m}ζ^r(1 + O(t))`, so
Laplace's method at the saddle gives the amplitude `Σ_r ζ^r e^{−X*/m}𝔞_r(X*) = y𝔤(y)A(h/m; ζ)`.
-/

@[expose] public section

open Complex Finset Metric Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z2 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- `G(x) = e^{−mtx}·Σ_{r<m} q^r f_r(x)`, `q = ζe^{−t}`. -/
def n76_p0_G (m : ℕ) (ζ : ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  cexp (-((m : ℂ) * t * x)) * ∑ r ∈ range m, (ζ * cexp (-(t : ℂ))) ^ r * z8_f m ζ t r x

lemma n76_p0_diff {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    ∀ t : ℝ, 0 < t → DifferentiableOn ℂ (n76_p0_G m ζ t) (z8_Om m) := fun t ht ↦ by
  have : n76_p0_G m ζ t = fun x ↦ cexp (-((m : ℂ) * t * x)) *
      ∑ r ∈ range m, (ζ * cexp (-(t : ℂ))) ^ r * z8_f m ζ t r x := rfl
  rw [this]
  refine DifferentiableOn.mul (by fun_prop) (DifferentiableOn.fun_sum fun r _ ↦ ?_)
  exact (z8_differentiableOn_f hm hζ ht r).const_mul _

/-- The bound of `z8_bound_F` for `G`. -/
theorem n76_p0_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ n76_p0_HB m (n76_p0_G m ζ) K t₁ := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z8_bound_f hodd hζ
  have hm := hodd.pos
  refine ⟨m * K, t₁, by positivity, ht₁, fun t ht ht1 w hw hwi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  have hX : (m : ℂ) ^ 2 * t * w = (T : ℂ) * w := by rw [hT]; push_cast; ring
  have hre : ((m : ℂ) ^ 2 * t * w).re = T * w.re := by rw [hX, re_ofReal_mul]
  have him : ((m : ℂ) ^ 2 * t * w).im = T * w.im := by rw [hX, im_ofReal_mul]
  have hXim : |((m : ℂ) ^ 2 * t * w).im| ≤ 1 := by
    rw [him, abs_mul, abs_of_pos hT0]; exact hwi
  have hXre : 0 ≤ ((m : ℂ) ^ 2 * t * w).re := by rw [hre]; positivity
  have hU := z8_re_U_bound hXim
  rw [hre, him] at hU
  have he : ‖cexp (-((m : ℂ) * t * w))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-((m : ℂ) * t * w)).re = -((m : ℝ) * t * w.re) := by
      rw [show (m : ℂ) * t * w = (((m : ℝ) * t : ℝ) : ℂ) * w by push_cast; ring, neg_re,
        re_ofReal_mul]
    rw [this]; have : 0 ≤ (m : ℝ) * t * w.re := by positivity
    linarith
  have hq := (z8_norm_q hm hζ.pow_eq_one ht).le
  rw [n76_p0_G, norm_mul]
  calc ‖cexp (-((m : ℂ) * t * w))‖ * ‖∑ r ∈ range m, (ζ * cexp (-(t : ℂ))) ^ r *
        z8_f m ζ t r w‖ ≤ 1 * ∑ r ∈ range m, ‖z8_f m ζ t r w‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)
    _ ≤ 1 * ∑ r ∈ range m, K * Real.exp ((π ^ 2 / 60 - (T * w.re - z8_Xs) ^ 2 / 2 +
          2 * (T * w.im) ^ 2) / T) := by
        gcongr with r hr
        refine (hb t ht ht1 r (mem_range.1 hr) w hXre hXim).trans ?_
        gcongr
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The terms `qⁿq^{n(n+1)/2}(−q;q)_n` are summable for `|q| < 1`. -/
lemma n76_p0_summable {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ n * q ^ (n * (n + 1) / 2) * pochN q n := by
  refine Summable.of_norm_bounded (z8_summable_terms hq).norm fun n ↦ ?_
  rw [mul_assoc, norm_mul (q ^ n), norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)

/-- Summation in blocks of `m`: `F(q; q) = Σ_{j ≥ 0} G(j)`. -/
theorem n76_p0_hasSum {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) : HasSum (fun j : ℕ ↦ n76_p0_G m ζ t j)
      (Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))) := by
  have hm := hodd.pos
  have : NeZero m := ⟨hm.ne'⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hs := n76_p0_summable (z8_norm_q hm hζ ht)
  have h1 : HasSum (fun n : ℕ ↦ q ^ n * q ^ (n * (n + 1) / 2) * pochN q n) (Fz q q) := by
    have : Fz q q = ∑' n : ℕ, q ^ n * q ^ (n * (n + 1) / 2) * pochN q n := rfl
    rw [this]; exact hs.hasSum
  replace h1 := (Nat.divModEquiv m).symm.hasSum_iff.mpr h1
  refine h1.prod_fiberwise fun j ↦ ?_
  have hqm : q ^ (j * m) = cexp (-((m : ℂ) * t * j)) := by
    rw [hq, mul_pow, pow_mul', hζ, one_pow, one_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have : n76_p0_G m ζ t j = ∑ r : Fin m,
      (fun n : ℕ ↦ q ^ n * q ^ (n * (n + 1) / 2) * pochN q n)
      ((Nat.divModEquiv m).symm (j, r)) := by
    rw [n76_p0_G, ← Fin.sum_univ_eq_sum_range (fun r ↦ q ^ r * z8_f m ζ t r j), mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [z8_f_nat hodd hζ ht r.2 j]
    change _ = q ^ (j * m + r) * q ^ ((j * m + r) * (j * m + r + 1) / 2) * pochN q (j * m + r)
    rw [pow_add, hqm]; ring
  rw [this]
  exact hasSum_fintype _

/-- The block `j = 0`. -/
lemma n76_p0_norm_G0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t) :
    ‖n76_p0_G m ζ t ((0 : ℕ) : ℂ)‖ ≤ m * 2 ^ m := by
  have hq := (z8_norm_q hodd.pos hζ ht).le
  rw [n76_p0_G, Nat.cast_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ r ∈ range m, ‖(ζ * cexp (-(t : ℂ))) ^ r * z8_f m ζ t r 0‖ ≤ 2 ^ m := fun r hr ↦ by
    have hr' := mem_range.1 hr
    have e := z8_f_nat hodd hζ ht hr' 0
    rw [Nat.cast_zero] at e
    rw [e, zero_mul, zero_add, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖ζ * cexp (-(t : ℂ))‖ ^ r * (‖ζ * cexp (-(t : ℂ))‖ ^ (r * (r + 1) / 2) *
          ‖pochN (ζ * cexp (-(t : ℂ))) r‖) ≤ 1 * (1 * 2 ^ r) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hq
          · exact pow_le_one₀ (norm_nonneg _) hq
          · exact z8_norm_pochN hq r
      _ ≤ 2 ^ m := by
          rw [one_mul, one_mul]; exact pow_le_pow_right₀ (by norm_num) hr'.le
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end MockTheta.N76
