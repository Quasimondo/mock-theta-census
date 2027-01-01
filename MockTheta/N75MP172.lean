module

public import MockTheta.N75EP173
public import MockTheta.N57CP174a
public import QSeries.Analytic.RootOfUnityDilog
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# v178 Lemma P172 (b), (c), (d): the continuation `D_r(k)`

`ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `0 ≤ r < N` and
`D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞` (`n75_m_D`), an entire function of `k`.

(b) At integers: `D_r(k) = 1/(−q)_{Nk+r}` if `Nk + r ≥ 0`, and `2q^{−j(j−1)/2}(−q)_{j−1}` if
`Nk + r = −j < 0`.

(c), (d) The bounds. In place of the monotone pieces of the text we use
`|log ‖(a; q)_∞‖ + Re Li₂(a^N)/(N²t)| ≤ (1 + C_N) log(1/(1 − ‖a‖))`
(`QSeries.Analytic.abs_log_norm_qPochhammerInf_add_li2_le`) for the tail of the numerator and for
the denominator, and `Re Li₂(e^{−U−iΘ}) − Re Li₂(e^{−U′−iΘ}) ≤ A(U′ − U)` for `0 ≤ U ≤ U′`
(`n75_m_li2_shift`), with `A(x) ≤ x(1 − log x) + x²/2`. This costs a power of `t`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

/-- `D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞`, `q = ζe^{−t}`, `N = 2M`. -/
def n75_m_D (M : ℕ) (ζ : ℂ) (t : ℝ) (r : ℕ) (k : ℂ) : ℂ :=
  qPochhammerInf (-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)))
      (ζ * cexp (-(t : ℂ))) /
    qPochhammerInf (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ)))

variable {M : ℕ} {ζ : ℂ}

/-! ### Basic facts -/

lemma n75_m_norm_q (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) :
    ‖ζ * cexp (-(t : ℂ))‖ = Real.exp (-t) := by
  rw [norm_mul, hζ.norm'_eq_one (by omega), one_mul, Complex.norm_exp]; simp

lemma n75_m_norm_q_lt (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
  rw [n75_m_norm_q hζ hM]; exact Real.exp_lt_one_iff.2 (by linarith)

lemma n75_m_q_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) :
    ζ * cexp (-(t : ℂ)) ≠ 0 :=
  mul_ne_zero (hζ.ne_zero (by omega)) (Complex.exp_ne_zero _)

lemma n75_m_q_real (t : ℝ) : ζ * cexp (-(t : ℂ)) = ζ * ((Real.exp (-t) : ℝ) : ℂ) := by
  push_cast; ring

/-- `(a; q)_∞ ≠ 0` for `‖a‖ < 1`, `‖q‖ < 1`. -/
lemma n75_m_poch_ne {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qPochhammerInf a q ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := (qPochhammerInf_eq_zero_iff a hq).1 h
  have : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖ ^ i ≤ ‖a‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ < 1 := by linarith
  rw [hi, norm_one] at this
  exact lt_irrefl _ this

lemma n75_m_den_ne (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) :
    qPochhammerInf (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) ≠ 0 :=
  n75_m_poch_ne (by rw [norm_neg]; exact n75_m_norm_q_lt hζ hM ht) (n75_m_norm_q_lt hζ hM ht)

/-- `D_r` is entire. -/
lemma n75_m_D_diff (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t) (r : ℕ) :
    Differentiable ℂ (n75_m_D M ζ t r) := by
  intro k
  unfold n75_m_D
  have h1 : Differentiable ℂ
      (fun k : ℂ ↦ -(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1))) := by fun_prop
  exact (((differentiable_qPochhammerInf (n75_m_norm_q_lt hζ hM ht)) _).comp k (h1 k)).div_const _

/-- `e^{−Ntk} = q^{Nk}` at integers `k`. -/
lemma n75_m_exp_int (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) (k : ℤ) :
    cexp (-(2 * M * t * (k : ℂ))) = (ζ * cexp (-(t : ℂ))) ^ (2 * (M : ℤ) * k) := by
  rw [mul_zpow, zpow_mul, show ((2 * (M : ℤ)) : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma n75_m_negPoch_succ (q : ℂ) (n : ℕ) :
    qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
  unfold qPochhammer; rw [prod_range_succ, pow_succ q n]; ring

/-- `(−q^{−n}; q)_{n+1} = 2q^{−n(n+1)/2}(−q)_n`. -/
lemma n75_m_poch_negpow {q : ℂ} (hq : q ≠ 0) (n : ℕ) :
    qPochhammer (-(q ^ n)⁻¹) q (n + 1) = 2 * (q ^ (n * (n + 1) / 2))⁻¹ * qPochhammer (-q) q n := by
  induction n with
  | zero => simp [qPochhammer]; norm_num
  | succ n ih =>
    have hs : qPochhammer (-(q ^ (n + 1))⁻¹) q (n + 1 + 1) =
        qPochhammer (-(q ^ n)⁻¹) q (n + 1) * (1 + (q ^ (n + 1))⁻¹) := by
      unfold qPochhammer
      rw [prod_range_succ' _ (n + 1)]
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [pow_succ q i, pow_succ q n]
        field_simp
      · simp
    have he : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ two_pos]
    rw [hs, ih, he, n75_m_negPoch_succ, pow_add]
    have h1 : q ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ hq
    have h2 : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq
    field_simp
    ring

lemma n75_m_Dq_nonneg {q : ℂ} (hq : ‖q‖ < 1) (hden : qPochhammerInf (-q) q ≠ 0) (m : ℕ) :
    qPochhammerInf (-q * q ^ m) q / qPochhammerInf (-q) q = 1 / qPochhammer (-q) q m := by
  have hne : qPochhammerInf (-q * q ^ m) q ≠ 0 :=
    n75_m_poch_ne (by
      rw [norm_mul, norm_neg, norm_pow]
      calc ‖q‖ * ‖q‖ ^ m ≤ ‖q‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ < 1 := by linarith) hq
  rw [qPochhammerInf_eq_qPochhammer_mul (-q) hq m] at hden ⊢
  have hP : qPochhammer (-q) q m ≠ 0 := left_ne_zero_of_mul hden
  rw [div_mul_eq_div_div_swap, div_self hne]

lemma n75_m_Dq_neg {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hden : qPochhammerInf (-q) q ≠ 0)
    (n : ℕ) : qPochhammerInf (-(q ^ n)⁻¹) q / qPochhammerInf (-q) q =
      2 * (q ^ ((n + 1) * n / 2))⁻¹ * qPochhammer (-q) q n := by
  have htail : -(q ^ n)⁻¹ * q ^ (n + 1) = -q := by
    have : q ^ n ≠ 0 := pow_ne_zero _ hq0
    rw [pow_succ]; field_simp
  rw [qPochhammerInf_eq_qPochhammer_mul (-(q ^ n)⁻¹) hq (n + 1), htail, mul_div_assoc,
    div_self hden, mul_one, n75_m_poch_negpow hq0 n, mul_comm (n + 1) n]

/-- **Lemma P172 (b)**, `Nk + r = m ≥ 0`: `D_r(k) = 1/(−q)_m`. -/
lemma n75_m_D_nonneg (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    {r : ℕ} {k : ℤ} {m : ℕ} (hk : 2 * (M : ℤ) * k + r = m) :
    n75_m_D M ζ t r k = 1 / qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) m := by
  have hq0 := n75_m_q_ne hζ hM t
  have harg : -(cexp (-(2 * M * t * (k : ℂ))) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)) =
      -(ζ * cexp (-(t : ℂ))) * (ζ * cexp (-(t : ℂ))) ^ m := by
    rw [n75_m_exp_int hζ, ← zpow_natCast _ (r + 1), ← zpow_add₀ hq0,
      show -(ζ * cexp (-(t : ℂ))) * (ζ * cexp (-(t : ℂ))) ^ m =
        -((ζ * cexp (-(t : ℂ))) ^ (((m + 1 : ℕ)) : ℤ)) by rw [zpow_natCast, pow_succ']; ring]
    congr 2; push_cast; linarith
  unfold n75_m_D
  rw [harg]
  exact n75_m_Dq_nonneg (n75_m_norm_q_lt hζ hM ht) (n75_m_den_ne hζ hM ht) m

/-- **Lemma P172 (b)**, `Nk + r = −j < 0`: `D_r(k) = 2q^{−j(j−1)/2}(−q)_{j−1}`. -/
lemma n75_m_D_neg (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    {r : ℕ} {k : ℤ} {j : ℕ} (hj : 0 < j) (hk : 2 * (M : ℤ) * k + r = -(j : ℤ)) :
    n75_m_D M ζ t r k = 2 * ((ζ * cexp (-(t : ℂ))) ^ (j * (j - 1) / 2))⁻¹ *
      qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1) := by
  have hq0 := n75_m_q_ne hζ hM t
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have harg : -(cexp (-(2 * M * t * (k : ℂ))) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)) =
      -((ζ * cexp (-(t : ℂ))) ^ n)⁻¹ := by
    rw [n75_m_exp_int hζ, ← zpow_natCast _ (r + 1), ← zpow_add₀ hq0, ← zpow_natCast _ n,
      ← zpow_neg]
    congr 2; push_cast at hk ⊢; linarith
  unfold n75_m_D
  rw [harg, n75_m_Dq_neg (n75_m_norm_q_lt hζ hM ht) hq0 (n75_m_den_ne hζ hM ht) n,
    Nat.add_sub_cancel]

end MockTheta.N75
