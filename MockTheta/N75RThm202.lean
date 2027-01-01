module

public import MockTheta.N75AThm202
public import QSeries.Analytic.GaussCotPVLimit
import Mathlib.Tactic

/-!
# v193 Theorem 202: the principal-value integral of Mordell's type

For `Re τ > 0`, `q = e^{−τ}`:

    q^{1/24}Ψ(q) = (6πτ)^{−1/2}·PV∫_ℝ e^{−u²/(6τ)}·sin(u/3)/sin(u/2) du,

the principal value as the limit `ε → 0+` of the integral over `E_ε = {u : |u − 2πk| ≥ ε, k ∈ ℤ}`
(`n75_r_thm202_pv`), and also over `{u : |u − 2πk| ≥ ε, k ≠ 0}` (only the poles removed,
`n75_r_thm202_pv0`). With the Dawson series (`n75_thm202`) this is all of Theorem 202
(`n75_r_thm202`).

Proof: on `E_ε` the even integrand is the even part of `e^{−βu²+iu/6}(1 + i cot(u/2))`,
`β = 1/(6τ)`, whose principal value is `2π·Σ_n σ_n a_n` (`QSeries.Analytic`,
`tendsto_integral_gaussShift_cotK`); the `a_n` are the Gaussians of the theta form of `Ψ`.
-/

@[expose] public section

open Filter Topology Finset Complex MeasureTheory Set QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- The integrand `e^{−u²/(6τ)}·sin(u/3)/sin(u/2)`. -/
def n75_r_mordell (τ : ℂ) (u : ℝ) : ℂ :=
  cexp (-(u : ℂ) ^ 2 / (6 * τ)) * ((Real.sin (u / 3) / Real.sin (u / 2) : ℝ) : ℂ)

lemma n75_r_re_cpow_half_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have harg : |arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have him : (Complex.log z * (1 / 2)).im = arg z / 2 := by
    simp [Complex.log_im, div_eq_mul_inv]
  rw [him]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [abs_lt.1 harg, Real.pi_pos]

lemma n75_r_sin_half_ne {ε u : ℝ} (hε : 0 < ε) (hu : u ∈ cotPVSet ε) : Real.sin (u / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have := hu k
  rw [show u - 2 * π * k = 0 by linarith, abs_zero] at this
  linarith

/-- The pointwise identity: `H(u)K(u) + H(−u)K(−u) = 2e^{−βu²}sin(u/3)/sin(u/2)`. -/
lemma n75_r_even_part (β : ℂ) {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) :
    gaussShift β (1 / 6) u * cotK u + gaussShift β (1 / 6) (-u) * cotK (-u) =
      2 * (cexp (-β * (u : ℂ) ^ 2) * ((Real.sin (u / 3) / Real.sin (u / 2) : ℝ) : ℂ)) := by
  have hK : Real.cos (-u / 2) / Real.sin (-u / 2) = -(Real.cos (u / 2) / Real.sin (u / 2)) := by
    rw [show -u / 2 = -(u / 2) by ring, Real.cos_neg, Real.sin_neg, div_neg]
  have h3 : Real.sin (u / 3) = Real.sin (u / 2) * Real.cos (u / 6) -
      Real.cos (u / 2) * Real.sin (u / 6) := by
    rw [← Real.sin_sub]; congr 1; ring
  have hs : Real.sin (u / 3) / Real.sin (u / 2) =
      Real.cos (u / 6) - Real.cos (u / 2) / Real.sin (u / 2) * Real.sin (u / 6) := by
    rw [h3]; field_simp
  have e1 : gaussShift β (1 / 6) u = cexp (-β * (u : ℂ) ^ 2) *
      (Real.cos (u / 6) + Real.sin (u / 6) * I) := by
    rw [gaussShift, Complex.exp_add]
    congr 1
    rw [show I * ((1 / 6 : ℝ) : ℂ) * u = ((u / 6 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
  have e2 : gaussShift β (1 / 6) (-u) = cexp (-β * (u : ℂ) ^ 2) *
      (Real.cos (u / 6) - Real.sin (u / 6) * I) := by
    rw [gaussShift, Complex.exp_add]
    congr 1
    · push_cast; ring_nf
    · rw [show I * ((1 / 6 : ℝ) : ℂ) * ((-u : ℝ) : ℂ) = ((-(u / 6) : ℝ) : ℂ) * I by
        push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
  rw [e1, e2, cotK, cotK, hK, hs]
  simp only [ofReal_neg, ofReal_sub, ofReal_mul]
  generalize ((Real.cos (u / 2) / Real.sin (u / 2) : ℝ) : ℂ) = t
  linear_combination (2 * cexp (-β * (u : ℂ) ^ 2) * t * (Real.sin (u / 6) : ℂ)) * I_sq

lemma n75_r_beta (τ : ℂ) (u : ℝ) :
    cexp (-(1 / (6 * τ)) * (u : ℂ) ^ 2) = cexp (-(u : ℂ) ^ 2 / (6 * τ)) := by
  congr 1; ring

lemma n75_r_beta_re {τ : ℂ} (hτ : 0 < τ.re) : 0 < (1 / (6 * τ)).re := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [one_div, inv_re]
  refine div_pos (by simp; positivity) (normSq_pos.2 (mul_ne_zero (by norm_num) hτ0))

/-- The integral over `E_ε` is that of `H·K`. -/
lemma n75_r_integral_eq {τ : ℂ} (hτ : 0 < τ.re) {ε : ℝ} (hε : 0 < ε) :
    ∫ u in cotPVSet ε, n75_r_mordell τ u =
      ∫ u in cotPVSet ε, gaussShift (1 / (6 * τ)) (1 / 6) u * cotK u := by
  classical
  set β := 1 / (6 * τ)
  have hβ := n75_r_beta_re hτ
  set g : ℝ → ℂ := fun u ↦ gaussShift β (1 / 6) u * cotK u
  have hg : IntegrableOn g (cotPVSet ε) := by
    have := integrable_cotPVF hβ (1 / 6) hε
    rwa [cotPVF, integrable_indicator_iff (measurableSet_cotPVSet ε)] at this
  have hsym : ∫ u in cotPVSet ε, g (-u) = ∫ u in cotPVSet ε, g u := by
    rw [← integral_indicator (measurableSet_cotPVSet ε),
      ← integral_indicator (measurableSet_cotPVSet ε)]
    rw [← integral_neg_eq_self ((cotPVSet ε).indicator g)]
    congr 1; ext u
    rw [indicator_apply, indicator_apply, mem_cotPVSet_neg]
  have hg' : IntegrableOn (fun u ↦ g (-u)) (cotPVSet ε) := by
    have h1 : Integrable ((cotPVSet ε).indicator g) := hg.integrable_indicator
      (measurableSet_cotPVSet ε)
    have h2 := h1.comp_neg
    rw [← integrable_indicator_iff (measurableSet_cotPVSet ε)]
    refine h2.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Function.comp, indicator_apply, mem_cotPVSet_neg]
  have heq : ∫ u in cotPVSet ε, n75_r_mordell τ u =
      ∫ u in cotPVSet ε, (g u + g (-u)) / 2 := by
    refine setIntegral_congr_fun (measurableSet_cotPVSet ε) fun u hu ↦ ?_
    simp only [g, n75_r_mordell]
    rw [n75_r_even_part β (n75_r_sin_half_ne hε hu), n75_r_beta]
    ring
  rw [heq, integral_div, integral_add hg hg', hsym]
  ring

/-- The Gaussians: `2π·Σ_n σ_n a_n = (6πτ)^{1/2}·Σ_{n≥0}(e^{−α(n+1/6)²} − e^{−α(n+5/6)²})`. -/
lemma n75_r_coef_sum {τ : ℂ} (hτ : 0 < τ.re) :
    ∑' n : ℤ, gaussCoef (1 / (6 * τ)) (1 / 6) n *
        ((if n ≤ 0 then 2 * π else -(2 * π) : ℝ) : ℂ) =
      (6 * π * τ) ^ (1 / 2 : ℂ) * (cexp (-τ / 24) * n75_Psi (cexp (-τ))) := by
  set β := 1 / (6 * τ) with hβdef
  have hβ : 0 < β.re := n75_r_beta_re hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set f : ℤ → ℂ := fun n ↦ gaussCoef β (1 / 6) n * ((if n ≤ 0 then 2 * π else -(2 * π) : ℝ) : ℂ)
  have hf : Summable f := by
    refine Summable.of_norm_bounded ((summable_gaussCoef hβ (1 / 6)).mul_right (2 * π)) fun n ↦ ?_
    simp only [f, norm_mul, norm_real, Real.norm_eq_abs]
    have : |(if n ≤ 0 then 2 * π else -(2 * π) : ℝ)| = 2 * π := by
      split_ifs <;> simp [abs_of_pos Real.pi_pos]
    rw [this]
  set K : ℂ := 2 * π / (4 * π * β) ^ (1 / 2 : ℂ)
  have hcoef : ∀ x : ℂ, cexp (-(x - ((1 / 6 : ℝ) : ℂ)) ^ 2 / (4 * β)) =
      cexp (-(3 * τ / 2) * (x - 1 / 6) ^ 2) := by
    intro x; congr 1; rw [hβdef]; push_cast; field_simp; ring
  -- the sum over `ℤ` as a sum over `ℕ`
  set g : ℤ → ℂ := fun n ↦ f (n + 1)
  have hg : Summable g := hf.comp_injective (add_left_injective 1)
  have hgf : ∑' n, g n = ∑' n, f n := (Equiv.addRight (1 : ℤ)).tsum_eq f
  have hg1 : Summable (fun n : ℕ ↦ g n) := hg.comp_injective Nat.cast_injective
  have hg2 : Summable (fun n : ℕ ↦ g (-(n + 1))) :=
    hg.comp_injective (fun a b h ↦ by simpa using h)
  have hsplit := (hg1.hasSum.add hg2.hasSum)
  rw [← tsum_of_nat_of_neg_add_one hg1 hg2, hgf] at hsplit
  have hterm : ∀ n : ℕ, g n + g (-(n + 1)) = K * (cexp (-(3 * τ / 2) * ((n : ℂ) + 1 / 6) ^ 2) -
      cexp (-(3 * τ / 2) * ((n : ℂ) + 5 / 6) ^ 2)) := by
    intro n
    simp only [g, f, gaussCoef]
    simp only [show ¬ ((n : ℤ) + 1 ≤ 0) by lia, show -((n : ℤ) + 1) + 1 ≤ 0 by lia, ite_false,
      ite_true]
    rw [hcoef, hcoef]
    have e1 : (((n : ℤ) + 1 : ℤ) : ℂ) - 1 / 6 = (n : ℂ) + 5 / 6 := by push_cast; ring
    have e2 : ((-((n : ℤ) + 1) + 1 : ℤ) : ℂ) - 1 / 6 = -((n : ℂ) + 1 / 6) := by push_cast; ring
    rw [e1, e2, neg_sq]
    simp only [K]; push_cast; ring
  simp_rw [hterm] at hsplit
  have hT := (n75_theta_form hτ).mul_left K
  rw [hsplit.unique hT]
  congr 1
  -- `K = (6πτ)^{1/2}`
  have h6 : 0 < (6 * π * τ).re := by
    rw [show (6 * π * τ : ℂ) = ((6 * π : ℝ) : ℂ) * τ by push_cast; ring, re_ofReal_mul]
    positivity
  have h4 : 0 < (4 * π * β).re := by
    rw [show (4 * π * β : ℂ) = ((4 * π : ℝ) : ℂ) * β by push_cast; ring, re_ofReal_mul]
    positivity
  set a := (6 * π * τ) ^ (1 / 2 : ℂ)
  set b := (4 * π * β) ^ (1 / 2 : ℂ)
  have ha2 : a ^ 2 = 6 * π * τ := n75_sqrt_sq
  have hb2 : b ^ 2 = 4 * π * β := n75_sqrt_sq
  have hb0 : b ≠ 0 := by
    intro h; have := n75_r_re_cpow_half_pos h4; rw [show (4 * π * β) ^ (1 / 2 : ℂ) = b from rfl,
      h, zero_re] at this; exact lt_irrefl _ this
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hK2 : K ^ 2 = 6 * π * τ := by
    simp only [K]; rw [div_pow, hb2, hβdef]; field_simp; ring
  have hKre : 0 < K.re := by
    have hbre : 0 < b.re := n75_r_re_cpow_half_pos h4
    simp only [K]
    rw [div_re]
    simp only [show ((2 : ℂ) * π).re = 2 * π by simp, show ((2 : ℂ) * π).im = 0 by simp]
    have : 0 < normSq b := normSq_pos.2 hb0
    have := Real.pi_pos
    simp only [zero_mul, zero_div]
    positivity
  have hare : 0 < a.re := n75_r_re_cpow_half_pos h6
  have hprod : (K - a) * (K + a) = 0 := by linear_combination hK2 - ha2
  rcases mul_eq_zero.1 hprod with h | h
  · linear_combination h
  · exfalso; have := congrArg re h; simp at this; linarith

/-- **Theorem 202** of v193, the integral form: for `Re τ > 0`,
`q^{1/24}Ψ(q) = (6πτ)^{−1/2}·PV∫_ℝ e^{−u²/(6τ)}·sin(u/3)/sin(u/2) du`, the principal value as the
limit `ε → 0+` of the integrals over `E_ε = {u : |u − 2πk| ≥ ε for all k ∈ ℤ}`. -/
theorem n75_r_thm202_pv {τ : ℂ} (hτ : 0 < τ.re) :
    Tendsto (fun ε ↦ (6 * π * τ) ^ (-(1 / 2) : ℂ) * ∫ u in cotPVSet ε, n75_r_mordell τ u)
      (𝓝[>] 0) (𝓝 (cexp (-τ / 24) * n75_Psi (cexp (-τ)))) := by
  have h := (tendsto_integral_gaussShift_cotK (n75_r_beta_re hτ) (1 / 6)).const_mul
    ((6 * π * τ) ^ (-(1 / 2) : ℂ))
  rw [n75_r_coef_sum hτ] at h
  have h6 : (6 * π * τ) ≠ 0 := by
    intro h0; have := congrArg re h0
    rw [show (6 * π * τ : ℂ) = ((6 * π : ℝ) : ℂ) * τ by push_cast; ring, re_ofReal_mul] at this
    simp at this; have := Real.pi_pos; nlinarith
  rw [← mul_assoc, ← cpow_add _ _ h6, show -(1 / 2 : ℂ) + 1 / 2 = 0 by ring, cpow_zero,
    one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [n75_r_integral_eq hτ hε]

/-! ### Only the poles removed -/

/-- `E⁰_ε = {u : |u − 2πk| ≥ ε for all k ≠ 0}`: only the poles of `sin(u/3)/sin(u/2)` removed. -/
def n75_r_pvSet0 (ε : ℝ) : Set ℝ := {u | ∀ k : ℤ, k ≠ 0 → ε ≤ |u - 2 * π * k|}

lemma n75_r_pvSet0_eq {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π) :
    n75_r_pvSet0 ε = cotPVSet ε ∪ Ioo (-ε) ε := by
  have hπ := Real.pi_pos
  ext u
  simp only [n75_r_pvSet0, cotPVSet, mem_union, mem_setOf_eq, Set.mem_Ioo]
  constructor
  · intro h
    by_cases hu : ε ≤ |u|
    · left; intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using hu
      · exact h k hk
    · right; push Not at hu; exact abs_lt.1 hu
  · rintro (h | ⟨h1, h2⟩) k hk
    · exact h k
    · rcases lt_or_gt_of_ne hk with hk | hk
      · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by lia)
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        rw [abs_of_nonpos (by nlinarith)]; nlinarith

lemma n75_r_disjoint (ε : ℝ) : Disjoint (cotPVSet ε) (Ioo (-ε) ε) := by
  rw [Set.disjoint_left]
  intro u hu hu'
  have := hu 0
  simp only [Int.cast_zero, mul_zero, sub_zero] at this
  have := abs_lt.2 ⟨hu'.1, hu'.2⟩
  linarith

lemma n75_r_integrableOn {τ : ℂ} (hτ : 0 < τ.re) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (n75_r_mordell τ) (cotPVSet ε) := by
  classical
  set β := 1 / (6 * τ)
  have hβ := n75_r_beta_re hτ
  set g : ℝ → ℂ := fun u ↦ gaussShift β (1 / 6) u * cotK u
  have hg : IntegrableOn g (cotPVSet ε) := by
    have := integrable_cotPVF hβ (1 / 6) hε
    rwa [cotPVF, integrable_indicator_iff (measurableSet_cotPVSet ε)] at this
  have hg' : IntegrableOn (fun u ↦ g (-u)) (cotPVSet ε) := by
    have h2 := (hg.integrable_indicator (measurableSet_cotPVSet ε)).comp_neg
    rw [← integrable_indicator_iff (measurableSet_cotPVSet ε)]
    refine h2.congr (ae_of_all _ fun u ↦ ?_)
    simp only [indicator_apply, mem_cotPVSet_neg]
  refine IntegrableOn.congr_fun ((hg.add hg').div_const 2) (fun u hu ↦ ?_)
    (measurableSet_cotPVSet ε)
  show (g u + g (-u)) / 2 = n75_r_mordell τ u
  simp only [g, n75_r_mordell]
  rw [n75_r_even_part β (n75_r_sin_half_ne hε hu), n75_r_beta]
  ring

lemma n75_r_ratio_bound {u : ℝ} (hu : |u| ≤ π) :
    |Real.sin (u / 3) / Real.sin (u / 2)| ≤ 2 := by
  have hπ := Real.pi_pos
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hpos : 0 < |u| := abs_pos.2 hu0
  have hs : |u| / π ≤ |Real.sin (u / 2)| := by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hu ⊢
      have h1 := Real.mul_le_sin (x := u / 2) (by linarith) (by linarith)
      have h2 : 0 ≤ 2 / π * (u / 2) := by positivity
      have h3 : u / π = 2 / π * (u / 2) := by field_simp
      rw [abs_of_nonneg (by linarith), h3]; exact h1
    · rw [abs_of_neg h0] at hu ⊢
      have h1 := Real.mul_le_sin (x := -(u / 2)) (by linarith) (by linarith)
      rw [Real.sin_neg] at h1
      have h2 : 0 < 2 / π * -(u / 2) := by
        have : 0 < -(u / 2) := by linarith
        positivity
      have h3 : -u / π = 2 / π * -(u / 2) := by field_simp
      rw [abs_of_neg (by linarith), h3]; exact h1
  have hs3 : |Real.sin (u / 3)| ≤ |u| / 3 := by
    have := Real.abs_sin_le_abs (x := u / 3)
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
  have hd : 0 < |Real.sin (u / 2)| := lt_of_lt_of_le (div_pos hpos hπ) hs
  rw [abs_div, div_le_iff₀ hd]
  have : |u| / 3 ≤ 2 * (|u| / π) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have : |u| / π * π = |u| := by field_simp
    nlinarith [Real.pi_le_four, div_pos hpos hπ]
  linarith

lemma n75_r_norm_mordell_le {τ : ℂ} (hτ : 0 < τ.re) {u : ℝ} (hu : |u| ≤ π) :
    ‖n75_r_mordell τ u‖ ≤ 2 := by
  rw [n75_r_mordell, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-(u : ℂ) ^ 2 / (6 * τ)).re ≤ 0 := by
    rw [show -(u : ℂ) ^ 2 / (6 * τ) = ((-u ^ 2 : ℝ) : ℂ) * (1 / (6 * τ)) by push_cast; ring,
      re_ofReal_mul]
    have := n75_r_beta_re hτ
    nlinarith [sq_nonneg u]
  have h1 : Real.exp (-(u : ℂ) ^ 2 / (6 * τ)).re ≤ 1 := Real.exp_le_one_iff.2 hre
  have h2 := n75_r_ratio_bound hu
  calc Real.exp (-(u : ℂ) ^ 2 / (6 * τ)).re * |Real.sin (u / 3) / Real.sin (u / 2)|
      ≤ 1 * 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 2 := one_mul 2

lemma n75_r_measurable_mordell (τ : ℂ) : Measurable (n75_r_mordell τ) := by
  unfold n75_r_mordell; fun_prop

/-- **Theorem 202** of v193, the integral form with only the poles `2πk`, `k ≠ 0`, removed:
`q^{1/24}Ψ(q) = (6πτ)^{−1/2}·lim_{ε→0+} ∫_{E⁰_ε} e^{−u²/(6τ)}·sin(u/3)/sin(u/2) du`. -/
theorem n75_r_thm202_pv0 {τ : ℂ} (hτ : 0 < τ.re) :
    Tendsto (fun ε ↦ (6 * π * τ) ^ (-(1 / 2) : ℂ) * ∫ u in n75_r_pvSet0 ε, n75_r_mordell τ u)
      (𝓝[>] 0) (𝓝 (cexp (-τ / 24) * n75_Psi (cexp (-τ)))) := by
  have hπ := Real.pi_pos
  set c := (6 * π * τ) ^ (-(1 / 2) : ℂ)
  have hsmall : Tendsto (fun ε ↦ c * ∫ u in Ioo (-ε) ε, n75_r_mordell τ u) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℂ) = c * 0 by ring]
    refine Tendsto.const_mul c ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun ε : ℝ ↦ 4 * ε) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_const_mul (4 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlin
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π from hπ)] with ε hε
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (-ε) ε)
      (f := n75_r_mordell τ) (C := 2) measure_Ioo_lt_top (fun u hu ↦
        n75_r_norm_mordell_le hτ (abs_le.2 ⟨by linarith [hu.1, hε.2], by linarith [hu.2, hε.2]⟩))
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hε.1])] at hb
    linarith
  have h := (n75_r_thm202_pv hτ).add hsmall
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π from hπ)] with ε hε
  rw [n75_r_pvSet0_eq hε.1 hε.2.le, setIntegral_union (n75_r_disjoint ε) measurableSet_Ioo
    (n75_r_integrableOn hτ hε.1), mul_add]
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (n75_r_measurable_mordell τ).aestronglyMeasurable 2 ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun u hu ↦ n75_r_norm_mordell_le hτ (abs_le.2 ⟨?_, ?_⟩)
  · linarith [hu.1, hε.2]
  · linarith [hu.2, hε.2]

/-- **Theorem 202** of v193: for `Re τ > 0`, `q = e^{−τ}`, `α = 3τ/2`:
`q^{1/24}Ψ(q) = (4/√α)·Σ_{k≥1} sin(πk/3)·F(πk/√α)` (limit of the partial sums), and equivalently
`q^{1/24}Ψ(q) = (6πτ)^{−1/2}·PV∫_ℝ e^{−u²/(6τ)}·sin(u/3)/sin(u/2) du`.

Scope: `Ψ = n75_Psi`, principal roots, `q^{1/24} = e^{−τ/24}`, `F = n75_dawson`; the principal
value is the limit `ε → 0+` of the integrals over `{u : |u − 2πk| ≥ ε for all k ≠ 0}` (the
version removing also `(−ε, ε)` is `n75_r_thm202_pv`). Hypotheses as in the text (Lemma P200
in the form `QSeries.Analytic.falseTheta_complex`); the integral form is proved by Poisson
summation of Gaussians over the periods, not by shifting contours.
[formalises: v193 Theorem 202] -/
theorem n75_r_thm202 {τ : ℂ} (hτ : 0 < τ.re) :
    Tendsto (fun K : ℕ ↦ 4 / (3 * τ / 2) ^ (1 / 2 : ℂ) * ∑ k ∈ range K,
        ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) *
          n75_dawson (π * ((k : ℂ) + 1) / (3 * τ / 2) ^ (1 / 2 : ℂ)))
      atTop (𝓝 (cexp (-τ / 24) * n75_Psi (cexp (-τ)))) ∧
    Tendsto (fun ε ↦ (6 * π * τ) ^ (-(1 / 2) : ℂ) * ∫ u in n75_r_pvSet0 ε, n75_r_mordell τ u)
      (𝓝[>] 0) (𝓝 (cexp (-τ / 24) * n75_Psi (cexp (-τ)))) :=
  ⟨n75_thm202 hτ, n75_r_thm202_pv0 hτ⟩

end MockTheta.N75
