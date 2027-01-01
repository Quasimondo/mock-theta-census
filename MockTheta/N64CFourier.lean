module

public import MockTheta.N64ALemmaP225
import Mathlib.Tactic

/-!
# The Fourier coefficients of the `K₀`-series `U_a` of the even classes

For an even class `a = (α/(2p), β/(2p′))` with `β` odd the frequencies `Q(r)` of the `K₀`-series
`U_a(τ) = √v·Σ_r w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)` lie in `Q(a) + ℤ`. Integrating against
`e(−mu)` over `0 ≤ u ≤ 1` therefore picks out the frequency `m`:
`∫₀¹ U_a(u + iv)e(−mu) du = √v·K₀(2π|m|v)·c(m)`, `c(m) = Σ_{Q(r)=m} w(r)(−1)^{n+ν}` (`n64_fourier`).
So `U_a` determines its coefficients; if `U_a = 0` on the upper half-plane, every `c(m)` vanishes
(`n64_coeff_zero`). This is the step "a `K₀`-series determines its coefficients" of the proof of
v209 Corollary 72 (b).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

noncomputable section
namespace MockTheta.N64
open MockTheta.ZwegersS MockTheta.V209

variable {k : ℕ}

/-- `Q(a + n) − Q(a) = αn − βν + pn² − p′ν²`. -/
def n64_jj (k : ℕ) (α β : ℤ) (n : ℤ × ℤ) : ℤ :=
  α * n.1 - β * n.2 + (2 * k + 2) * n.1 ^ 2 - (2 * k + 1) * n.2 ^ 2

lemma n64_QQ_jj (α β : ℤ) (n : ℤ × ℤ) :
    QQ k (pt (ev k α β) n) = QQ k (ev k α β) + n64_jj k α β n := by
  simp only [Qf, pt, ev, n64_jj, N1_eq, N2_eq, Prod.fst_add, Prod.snd_add]
  push_cast
  field_simp
  ring

/-- The coefficient `c(m) = Σ_{Q(r)=m} w(r)(−1)^{n+ν}` of `U_a`. -/
def n64_coeff (k : ℕ) (x : ℝ × ℝ) (m : ℝ) : ℂ :=
  ∑' n : ℤ × ℤ, if QQ k (pt x n) = m then
    ((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2) else 0

lemma n64_integral_freq (a : ℂ) (j : ℤ) :
    ∫ u in (0 : ℝ)..1, a * cexp (2 * π * I * (j : ℂ) * u) = if j = 0 then a else 0 := by
  split_ifs with hj
  · subst hj; simp
  · rw [intervalIntegral.integral_const_mul]
    have hc : (2 * π * I * (j : ℂ)) ≠ 0 := by
      have : (j : ℂ) ≠ 0 := Int.cast_ne_zero.2 hj
      have := Real.pi_pos.ne'
      simp_all [I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * (j : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one, show 2 * π * I * (j : ℂ) = j * (2 * π * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]; simp

lemma K0_pos {t : ℝ} (ht : 0 < t) : 0 < K0 t := by
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-t * Real.cosh y)) (Ioi 0) := by
    refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := t / 2) (by positivity)).const_mul
      (Real.exp (-t))).integrableOn (by fun_prop : Continuous fun y : ℝ ↦
        Real.exp (-t * Real.cosh y)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [cosh_ge y]
  rw [K0, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (Real.exp_pos _).le) hint]
  have : Function.support (fun y : ℝ ↦ Real.exp (-t * Real.cosh y)) = univ :=
    Function.support_eq_univ fun y ↦ (Real.exp_pos _).ne'
  rw [this, univ_inter, Real.volume_Ioi]
  exact WithTop.top_pos

/-- **The Fourier coefficients of `U_a`.** For `β` odd, `v > 0` and a frequency `m = Q(a + n₀)`:
`∫₀¹ U_a(u + iv)·e(−mu) du = √v·K₀(2π|m|v)·c(m)`. -/
theorem n64_fourier {α β : ℤ} (hβ : Odd β) {v : ℝ} (hv : 0 < v) (n₀ : ℤ × ℤ) :
    ∫ u in (0 : ℝ)..1, Uk k (ev k α β) (u + v * I) *
        cexp (-(2 * π * I * QQ k (pt (ev k α β) n₀) * u)) =
      (√v : ℂ) * ((K0 (2 * π * |QQ k (pt (ev k α β) n₀)| * v) : ℂ) *
        n64_coeff k (ev k α β) (QQ k (pt (ev k α β) n₀))) := by
  set x := ev k α β
  set m := QQ k (pt x n₀)
  set A : ℤ × ℤ → ℂ := fun n ↦ ((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) *
    (-1 : ℂ) ^ (n.1 + n.2) * (K0 (2 * π * |QQ k (pt x n)| * v) : ℂ)
  set J : ℤ × ℤ → ℤ := fun n ↦ n64_jj k α β n - n64_jj k α β n₀
  have hJ : ∀ n, (QQ k (pt x n) : ℂ) - m = (J n : ℂ) := fun n ↦ by
    simp only [J, m, x, n64_QQ_jj]; push_cast; ring
  set f : ℤ × ℤ → C(ℝ, ℂ) := fun n ↦
    ⟨fun u ↦ A n * cexp (2 * π * I * (J n : ℂ) * u), by fun_prop⟩
  have hA : ∀ n, ‖A n‖ = (rhoA k (pt x n) + rhoP k (pt x n)) *
      K0 (2 * π * |QQ k (pt x n)| * v) := fun n ↦ by
    simp only [A]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, norm_real,
      norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (w_nonneg _),
      abs_of_nonneg (K0_nonneg _)]
  have hsum : Summable fun n ↦ ‖A n‖ := by
    simp only [hA, x]
    rw [ev_eq_od]
    exact summable_w (by positivity) hv (cls_eps _ _ (n64_not_dvd hβ))
  have hf : Summable fun n ↦
      ‖(f n).restrict (⟨uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u ↦ ?_
    simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk]
    rw [norm_mul, show (2 * π * I * (J n : ℂ) * ((u : ℝ) : ℂ)) =
      ((2 * π * J n * u : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint : ∀ u : ℝ, Uk k x (u + v * I) * cexp (-(2 * π * I * m * u)) =
      (√v : ℂ) * ∑' n, f n u := fun u ↦ by
    have hre : (u + v * I : ℂ).re = u := by simp
    have him : (u + v * I : ℂ).im = v := by simp
    rw [Uk, hre, him, mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [f, ContinuousMap.coe_mk, A]
    rw [← hJ n, mul_assoc _ (cexp _), ← Complex.exp_add]
    congr 2; ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf]
  congr 1
  simp only [f, ContinuousMap.coe_mk, n64_integral_freq]
  rw [n64_coeff, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have e : J n = 0 ↔ QQ k (pt x n) = m := by
    rw [← sub_eq_zero (a := QQ k (pt x n)), ← Complex.ofReal_inj, ofReal_sub, hJ n, ofReal_zero]
    exact_mod_cast Iff.rfl
  by_cases h : QQ k (pt x n) = m
  · rw [ite_eq_left (e.2 h), ite_eq_left h]
    simp only [A]; rw [h]; ring
  · rw [ite_eq_right (mt e.1 h), ite_eq_right h, mul_zero]

/-- If `U_a = 0` on the upper half-plane, all its coefficients `c(m)` vanish. -/
theorem n64_coeff_zero {α β : ℤ} (hβ : Odd β) (h : ∀ τ : ℂ, 0 < τ.im → Uk k (ev k α β) τ = 0)
    (n₀ : ℤ × ℤ) : n64_coeff k (ev k α β) (QQ k (pt (ev k α β) n₀)) = 0 := by
  have h1 := n64_fourier (k := k) (α := α) hβ one_pos n₀
  have h0 : ∀ u : ℝ, Uk k (ev k α β) (u + (1 : ℝ) * I) *
      cexp (-(2 * π * I * QQ k (pt (ev k α β) n₀) * u)) = 0 := fun u ↦ by
    rw [h _ (by simp), zero_mul]
  simp_rw [h0, intervalIntegral.integral_zero] at h1
  have hK : (K0 (2 * π * |QQ k (pt (ev k α β) n₀)| * 1) : ℂ) ≠ 0 := by
    have := abs_pos.2 (n64_QQ_ne (k := k) (α := α) hβ n₀)
    exact ofReal_ne_zero.2 (K0_pos (by positivity)).ne'
  have hs : (√(1 : ℝ) : ℂ) ≠ 0 := by simp
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hs)).resolve_left hK

end MockTheta.N64
