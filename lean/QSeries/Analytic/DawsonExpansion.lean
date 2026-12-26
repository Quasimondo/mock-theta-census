module

public import QSeries.Analytic.ErfcxExpansion
import Mathlib.Tactic

/-!
# The asymptotic expansion of Dawson's function

For real `x ≥ 1` and every `J`, Dawson's function `F(x) = x∫₀¹ e^{−x²(1−u²)} du` satisfies

    |F(x) − Σ_{m<J} (2m)!/(m!·2^{2m+1})·x^{−2m−1}| ≤ (J + 1)(2J)!·x^{−2J−1}

(`abs_dawson_sub_sum_le`; the coefficient is `(2m − 1)!!/2^{m+1}`).
Proof: `F(x) = ∫₀ˣ e^{r²}e^{−2xr} dr`
(substitution `r = x(1 − u)`, `dawson_eq_integral`), Taylor's bound
`0 ≤ e^y − Σ_{m<J} y^m/m! ≤ y^J e^y/J!` for `y ≥ 0` (`exp_sub_sum_le`) at `y = r²` with
`r² − 2xr ≤ −xr` on `[0, x]` (Watson's lemma), and `∫₀^∞ r^{2m}e^{−2xr} dr = (2m)!/(2x)^{2m+1}`
with the tail `∫ₓ^∞` bounded by the moment of order `2J`.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Nat

noncomputable section

namespace QSeries.Analytic

/-- **Taylor's bound for `e^y`, `y ≥ 0`**: `0 ≤ e^y − Σ_{m<J} y^m/m! ≤ y^J e^y/J!`. -/
theorem exp_sub_sum_le {y : ℝ} (hy : 0 ≤ y) (J : ℕ) :
    0 ≤ Real.exp y - ∑ m ∈ range J, y ^ m / m ! ∧
      Real.exp y - ∑ m ∈ range J, y ^ m / m ! ≤ y ^ J * Real.exp y / J ! := by
  have hs : HasSum (fun n ↦ y ^ n / (n ! : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have hsum := hs.summable
  have htail : Real.exp y - ∑ m ∈ range J, y ^ m / m ! = ∑' n, y ^ (n + J) / ((n + J) ! : ℝ) := by
    rw [← hs.tsum_eq, ← hsum.sum_add_tsum_nat_add J]; ring
  have hJ : (0 : ℝ) < J ! := by exact_mod_cast Nat.factorial_pos J
  refine ⟨by rw [htail]; exact tsum_nonneg fun n ↦ by positivity, ?_⟩
  rw [htail]
  have e : y ^ J * Real.exp y / J ! = ∑' n, y ^ J / J ! * (y ^ n / (n ! : ℝ)) := by
    rw [tsum_mul_left, hs.tsum_eq]; ring
  rw [e]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff J).2 hsum) (hsum.mul_left _)
  have hf : (n ! * J ! : ℝ) ≤ (n + J) ! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add n J)
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  calc y ^ (n + J) / ((n + J) ! : ℝ) ≤ y ^ (n + J) / (n ! * J !) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = y ^ J / J ! * (y ^ n / (n ! : ℝ)) := by rw [pow_add]; field_simp

/-- `F(x) = ∫₀ˣ e^{r²}e^{−2xr} dr` (substitution `r = x(1 − u)`). -/
theorem dawson_eq_integral {x : ℝ} (hx : 0 < x) :
    x * ∫ u in (0 : ℝ)..1, Real.exp (-(x ^ 2 * (1 - u ^ 2))) =
      ∫ r in (0 : ℝ)..x, Real.exp (r ^ 2) * Real.exp (-(2 * x * r)) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1)
    (fun r ↦ Real.exp (r ^ 2) * Real.exp (-(2 * x * r))) hx.ne' x
  simp only [mul_one, mul_zero, sub_self, sub_zero, smul_eq_mul] at h
  have e : ∀ u : ℝ, Real.exp ((x - x * u) ^ 2) * Real.exp (-(2 * x * (x - x * u))) =
      Real.exp (-(x ^ 2 * (1 - u ^ 2))) := by
    intro u; rw [← Real.exp_add]; congr 1; ring
  simp only [e] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

/-- The coefficient `(2m)!/(m!·2^{2m+1})` of Dawson's expansion. -/
def dawsonCoef (m : ℕ) : ℝ := (2 * m) ! / (m ! * 2 ^ (2 * m + 1))

lemma integrableOn_pow_exp_Ioi {b : ℝ} (hb : 0 < b) (k : ℕ) (s : Set ℝ) (hs : s ⊆ Ioi 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-b * t)) s :=
  (integrableOn_pow_mul_exp_neg_real hb k).mono_set hs

/-- **Dawson's expansion**: for real `x ≥ 1`,
`|F(x) − Σ_{m<J} (2m)!/(m!2^{2m+1})·x^{−2m−1}| ≤ (J + 1)(2J)!·x^{−2J−1}`. -/
theorem abs_dawson_sub_sum_le (J : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |x * (∫ u in (0 : ℝ)..1, Real.exp (-(x ^ 2 * (1 - u ^ 2)))) -
        ∑ m ∈ range J, dawsonCoef m / x ^ (2 * m + 1)| ≤ (J + 1) * (2 * J) ! / x ^ (2 * J + 1) := by
  have hx0 : 0 < x := by linarith
  have h2x : 0 < 2 * x := by linarith
  have hd := dawson_eq_integral hx0
  rw [intervalIntegral.integral_of_le hx0.le] at hd
  rw [hd]
  set g : ℕ → ℝ → ℝ := fun m r ↦ r ^ (2 * m) * Real.exp (-(2 * x) * r) with hg
  set I : ℕ → ℝ := fun m ↦ ∫ r in Ioc 0 x, g m r
  set T : ℕ → ℝ := fun m ↦ ∫ r in Ioi x, g m r
  have hgI : ∀ m, IntegrableOn (g m) (Ioc 0 x) := fun m ↦
    integrableOn_pow_exp_Ioi h2x _ _ Ioc_subset_Ioi_self
  have hgT : ∀ m, IntegrableOn (g m) (Ioi x) := fun m ↦
    integrableOn_pow_exp_Ioi h2x _ _ (Ioi_subset_Ioi hx0.le)
  -- `I_m + T_m = (2m)!/(2x)^{2m+1}`
  have hIT : ∀ m, I m + T m = (2 * m) ! / (2 * x) ^ (2 * m + 1) := by
    intro m
    have h := integral_pow_mul_exp_neg_real h2x (2 * m)
    rw [← Ioc_union_Ioi_eq_Ioi hx0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgI m) (hgT m)] at h
    exact h
  -- the coefficients
  have hcoef : ∀ m, dawsonCoef m / x ^ (2 * m + 1) = (I m + T m) / m ! := by
    intro m
    rw [hIT, dawsonCoef, mul_pow, pow_succ 2 (2 * m), pow_mul]
    field_simp
  -- the tails
  have hT : ∀ m < J, 0 ≤ T m ∧ T m ≤ (2 * J) ! / x ^ (2 * J + 1) := by
    intro m hm
    have hnn : ∀ r ∈ Ioi x, 0 ≤ g m r := fun r hr ↦ by
      have : 0 ≤ r := by linarith [mem_Ioi.1 hr]
      positivity
    refine ⟨setIntegral_nonneg measurableSet_Ioi hnn, ?_⟩
    have hle : ∀ r ∈ Ioi x, g m r ≤ (x ^ (2 * (J - m)))⁻¹ * g J r := by
      intro r hr
      have hr' : x ≤ r := le_of_lt (mem_Ioi.1 hr)
      have hr0 : 0 ≤ r := by linarith
      have hxp : 0 < x ^ (2 * (J - m)) := by positivity
      simp only [hg]
      rw [inv_mul_eq_div, le_div_iff₀ hxp]
      have h1 : x ^ (2 * (J - m)) ≤ r ^ (2 * (J - m)) := pow_le_pow_left₀ hx0.le hr' _
      have h2 : r ^ (2 * J) = r ^ (2 * m) * r ^ (2 * (J - m)) := by
        rw [← pow_add]; congr 1; omega
      rw [h2]
      have : 0 ≤ r ^ (2 * m) * Real.exp (-(2 * x) * r) := by positivity
      nlinarith
    calc T m ≤ ∫ r in Ioi x, (x ^ (2 * (J - m)))⁻¹ * g J r :=
          setIntegral_mono_on (hgT m) ((hgT J).const_mul _) measurableSet_Ioi hle
      _ = (x ^ (2 * (J - m)))⁻¹ * T J := by rw [integral_const_mul]
      _ ≤ 1 * ((2 * J) ! / (2 * x) ^ (2 * J + 1)) := by
          have hT0 : 0 ≤ T J := setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
            have : 0 ≤ r := by linarith [mem_Ioi.1 hr]
            positivity
          have hI0 : 0 ≤ I J := setIntegral_nonneg measurableSet_Ioc fun r hr ↦ by
            have : 0 ≤ r := (mem_Ioc.1 hr).1.le
            positivity
          refine mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ hx)) ?_ hT0 zero_le_one
          rw [← hIT]; linarith
      _ ≤ _ := by
          rw [one_mul]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact pow_le_pow_left₀ hx0.le (by linarith) _
  -- the main remainder
  set D : ℝ → ℝ := fun r ↦ Real.exp (r ^ 2) * Real.exp (-(2 * x * r)) -
    ∑ m ∈ range J, g m r / m ! with hD
  have hDb : ∀ r ∈ Ioc 0 x, 0 ≤ D r ∧ D r ≤ r ^ (2 * J) * Real.exp (-x * r) / J ! := by
    intro r hr
    have hr0 : 0 ≤ r := (mem_Ioc.1 hr).1.le
    have hrx : r ≤ x := (mem_Ioc.1 hr).2
    obtain ⟨h1, h2⟩ := exp_sub_sum_le (sq_nonneg r) J
    have e : D r = (Real.exp (r ^ 2) - ∑ m ∈ range J, (r ^ 2) ^ m / m !) *
        Real.exp (-(2 * x * r)) := by
      simp only [hD, hg, sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← pow_mul, show -(2 * x) * r = -(2 * x * r) by ring]; ring
    have hE : 0 < Real.exp (-(2 * x * r)) := Real.exp_pos _
    refine ⟨by rw [e]; positivity, ?_⟩
    rw [e]
    have hJ : (0 : ℝ) < J ! := by exact_mod_cast Nat.factorial_pos J
    have hx2 : Real.exp (r ^ 2) * Real.exp (-(2 * x * r)) ≤ Real.exp (-x * r) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc (Real.exp (r ^ 2) - ∑ m ∈ range J, (r ^ 2) ^ m / m !) * Real.exp (-(2 * x * r)) ≤
        (r ^ 2) ^ J * Real.exp (r ^ 2) / J ! * Real.exp (-(2 * x * r)) :=
          mul_le_mul_of_nonneg_right h2 hE.le
      _ = r ^ (2 * J) / J ! * (Real.exp (r ^ 2) * Real.exp (-(2 * x * r))) := by
          rw [← pow_mul]; ring
      _ ≤ r ^ (2 * J) / J ! * Real.exp (-x * r) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = _ := by ring
  have hDint : IntegrableOn D (Ioc 0 x) := by
    refine Continuous.integrableOn_Ioc ?_
    simp only [hD, hg]; fun_prop
  have hDle : |(∫ r in Ioc 0 x, D r)| ≤ (2 * J) ! / x ^ (2 * J + 1) := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun r hr ↦ (hDb r hr).1)]
    have hJ : (0 : ℝ) < J ! := by exact_mod_cast Nat.factorial_pos J
    have hb : ∀ r ∈ Ioc 0 x, D r ≤ (J ! : ℝ)⁻¹ * (r ^ (2 * J) * Real.exp (-x * r)) :=
      fun r hr ↦ by rw [inv_mul_eq_div]; exact (hDb r hr).2
    calc ∫ r in Ioc 0 x, D r ≤ ∫ r in Ioc 0 x, (J ! : ℝ)⁻¹ * (r ^ (2 * J) * Real.exp (-x * r)) :=
          setIntegral_mono_on hDint
            ((integrableOn_pow_exp_Ioi hx0 _ _ Ioc_subset_Ioi_self).const_mul _)
            measurableSet_Ioc hb
      _ ≤ ∫ r in Ioi 0, (J ! : ℝ)⁻¹ * (r ^ (2 * J) * Real.exp (-x * r)) := by
          refine setIntegral_mono_set ((integrableOn_pow_mul_exp_neg_real hx0 _).const_mul _)
            ?_ (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
          exact Filter.Eventually.of_forall fun r hr ↦ by
            have : 0 ≤ r := (mem_Ioi.1 hr).le
            positivity
      _ = (J ! : ℝ)⁻¹ * ((2 * J) ! / x ^ (2 * J + 1)) := by
          rw [integral_const_mul, integral_pow_mul_exp_neg_real hx0]
      _ ≤ 1 * ((2 * J) ! / x ^ (2 * J + 1)) := by
          refine mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ?_) (by positivity)
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero J)
      _ = _ := one_mul _
  -- assemble
  set Φ : ℝ := ∫ r in Ioc 0 x, Real.exp (r ^ 2) * Real.exp (-(2 * x * r)) with hΦ
  set ID : ℝ := ∫ r in Ioc 0 x, D r with hID
  have h1 : ID = Φ - ∑ m ∈ range J, I m / m ! := by
    simp only [hID, hΦ, hD]
    rw [integral_sub (Continuous.integrableOn_Ioc (by fun_prop))
      (integrable_finsetSum _ fun m _ ↦ (hgI m).div_const _),
      integral_finsetSum _ fun m _ ↦ (hgI m).div_const _]
    simp only [integral_div, I]
  simp only [hcoef, add_div, sum_add_distrib]
  have hre : Φ - (∑ m ∈ range J, I m / m ! + ∑ m ∈ range J, T m / m !) =
      ID - ∑ m ∈ range J, T m / m ! := by rw [h1]; ring
  rw [hre]
  have hTs : |∑ m ∈ range J, T m / m !| ≤ J * ((2 * J) ! / x ^ (2 * J + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ range J, |T m / m !| ≤ ∑ m ∈ range J, (2 * J) ! / x ^ (2 * J + 1) :=
          sum_le_sum fun m hm ↦ by
            obtain ⟨h0, h1⟩ := hT m (mem_range.1 hm)
            have hf : (1 : ℝ) ≤ m ! := by
              exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
            rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
            nlinarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ |ID| + |∑ m ∈ range J, T m / m !| := abs_sub _ _
    _ ≤ (2 * J) ! / x ^ (2 * J + 1) + J * ((2 * J) ! / x ^ (2 * J + 1)) := add_le_add hDle hTs
    _ = _ := by ring

end QSeries.Analytic
