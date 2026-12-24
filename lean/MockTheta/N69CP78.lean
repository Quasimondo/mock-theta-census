module

public import MockTheta.N55DP76
public import QSeries.Analytic.TaylorCoeffZero
public import QSeries.Analytic.TaylorBall
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# v98 Lemma P78, whole: the radial asymptotic expansion of `𝒢(−qʲ; q)` at a root of unity

`ξ` a primitive `k`-th root of unity, `t_n(q) = (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ` (`n55d_t`),
`f_n(w) = t_n(ξe^{2πiw})` (`n69_c_f`), entire in `w`. Since `(q;q)ₙ` is divisible by
`(q − ξ)^{⌊n/k⌋}` and `ξe^{2πiw} − ξ` vanishes at `w = 0`, the Taylor series `T(f_n)` at `0` is
divisible by `w^{⌊n/k⌋}`; so the formal series `Σ_n T(f_n)` has finite coefficient sums
(`n69_c_ser`, coefficient `m` summed over `n < (m + 1)k`). On the radius `q = ξe^{−2πs}`
(`w = is`, `s > 0`): `𝒢 − Σ_{n<Mk} t_n = O((1 − e^{−2πs})^M)` (`n55d_lemmaP78`) and the
polynomial part differs from its Taylor polynomial of degree `< M` by `O(s^M)`
(`norm_sub_taylor_le_of_sphere`).
-/

@[expose] public section

open Finset Complex QSeries.Analytic PowerSeries

noncomputable section

namespace MockTheta.N69

open MockTheta.N55

/-- `f_n(w) = t_n(ξe^{2πiw})`. -/
def n69_c_f (j : ℕ) (ξ : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  n55d_t j (ξ * cexp (2 * Real.pi * I * w)) n

/-- The formal power series `Σ_n t_n(ξe^{2πiw})` in `w`: its coefficient of `w^m` is the sum of
the Taylor coefficients `[w^m] f_n` over `n < (m + 1)k` (the others vanish). -/
def n69_c_ser (j k : ℕ) (ξ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ ∑ n ∈ range ((m + 1) * k), taylorCoeff (n69_c_f j ξ n) m

lemma n69_c_f_factor {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j n : ℕ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ w, n69_c_f j ξ n w =
      (ξ * cexp (2 * Real.pi * I * w) - ξ) ^ (n / k) * g w := by
  obtain ⟨R, hR⟩ := n55d_dvd_qq hξ hk n
  refine ⟨fun w ↦ (-(ξ * cexp (2 * Real.pi * I * w)) ^ j) ^ n *
    (ξ * cexp (2 * Real.pi * I * w)) ^ (n * (n + 1) / 2) *
    R.eval (ξ * cexp (2 * Real.pi * I * w)), ?_, fun w ↦ ?_⟩
  · have hR' : Differentiable ℂ fun x : ℂ ↦ R.eval x := Polynomial.differentiable (R : Polynomial ℂ)
    have he : Differentiable ℂ fun w : ℂ ↦ ξ * cexp (2 * Real.pi * I * w) := by fun_prop
    exact ((he.pow j).neg.pow n |>.mul (he.pow _)).mul (hR'.comp he)
  · set q := ξ * cexp (2 * Real.pi * I * w)
    have h := congrArg (Polynomial.evalRingHom q) hR
    rw [map_qPochhammer, map_mul, map_pow, map_sub] at h
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at h
    simp only [n69_c_f, n55d_t]
    rw [h]; ring

lemma n69_c_f_differentiable {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k)
    (j n : ℕ) : Differentiable ℂ (n69_c_f j ξ n) := by
  obtain ⟨g, hg, hfg⟩ := n69_c_f_factor hξ hk j n
  have : n69_c_f j ξ n = fun w ↦ (ξ * cexp (2 * Real.pi * I * w) - ξ) ^ (n / k) * g w :=
    funext hfg
  rw [this]
  exact ((by fun_prop : Differentiable ℂ fun w : ℂ ↦ ξ * cexp (2 * Real.pi * I * w) - ξ).pow
    _).mul hg

/-- `T(f_n)` is divisible by `w^{⌊n/k⌋}`: `t_n(ξe^{2πiw})` vanishes to the order `⌊n/k⌋` at
`w = 0`. -/
theorem n69_c_X_pow_dvd {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j n : ℕ) :
    (X : PowerSeries ℂ) ^ (n / k) ∣ taylorSer (n69_c_f j ξ n) := by
  obtain ⟨g, hg, hfg⟩ := n69_c_f_factor hξ hk j n
  have hB : Differentiable ℂ fun w : ℂ ↦ ξ * cexp (2 * Real.pi * I * w) - ξ := by fun_prop
  have : n69_c_f j ξ n = fun w ↦ (ξ * cexp (2 * Real.pi * I * w) - ξ) ^ (n / k) * g w :=
    funext hfg
  have h1 := taylorSer_mul (f := fun w ↦ (ξ * cexp (2 * Real.pi * I * w) - ξ) ^ (n / k))
    (g := g) ((hB.analyticAt 0).pow _) (hg.analyticAt 0)
  have h2 := taylorSer_pow (hB.analyticAt 0) (n / k)
  beta_reduce at h1 h2
  rw [this, h1, h2]
  refine Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_taylorSer ?_) _) _
  simp

theorem n69_c_taylorCoeff_eq_zero {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k)
    (j : ℕ) {n m : ℕ} (hm : m < n / k) : taylorCoeff (n69_c_f j ξ n) m = 0 := by
  rw [← coeff_taylorSer]
  exact X_pow_dvd_iff.1 (n69_c_X_pow_dvd hξ hk j n) m hm

/-- The coefficients of `n69_c_ser` are those of the partial sums `Σ_{n<N} T(f_n)` as soon as
`N ≥ (m + 1)k`. -/
theorem n69_c_coeff_ser {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j : ℕ)
    {m N : ℕ} (hN : (m + 1) * k ≤ N) :
    coeff m (n69_c_ser j k ξ) = coeff m (∑ n ∈ range N, taylorSer (n69_c_f j ξ n)) := by
  rw [n69_c_ser, coeff_mk, map_sum]
  simp only [coeff_taylorSer]
  refine sum_subset (range_subset_range.2 hN) fun n _ hn ↦ ?_
  refine n69_c_taylorCoeff_eq_zero hξ hk j ?_
  rw [mem_range, not_lt] at hn
  exact (Nat.le_div_iff_mul_le hk).2 hn

lemma n69_c_q_radius (ξ : ℂ) (s : ℝ) :
    ξ * cexp (2 * Real.pi * I * (s * I)) = ((Real.exp (-(2 * Real.pi * s)) : ℝ) : ℂ) * ξ := by
  have : (2 : ℂ) * Real.pi * I * (s * I) = ((-(2 * Real.pi * s) : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, ← Complex.ofReal_exp, mul_comm]

/-- **v98 Lemma P78**: let `ξ` be a primitive `k`-th root of unity, `j ≥ 0`, and
`t_n(q) = (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ`. Then `t_n` vanishes at `q = ξ` to the order `⌊n/k⌋` at
least, and for every `M` the tail `Σ_{n≥Mk} |t_n(rξ)|` is `O((1 − r)^M)`. Consequently
`𝒢(−qʲ; q) = Σ_n t_n(q)` has, for `q → ξ` along the radius, the asymptotic expansion given by the
formal power series `Σ_n t_n(ξe^{2πiw})` in `w`: each `t_n(ξe^{2πiw})` has Taylor series
divisible by `w^{⌊n/k⌋}`, so the coefficient of `w^m` of the sum is the finite sum over
`n < (m + 1)k`, and for every `M`, `𝒢 − Σ_{m<M} c_m w^m = O(|w|^M)` at `q = ξe^{2πiw}`, `w = is`,
`s → 0+`.

Scope: the vanishing order as divisibility of `(X; X)_n` by `(X − ξ)^{⌊n/k⌋}` in `ℂ[X]` and of the
Taylor series `taylorSer` of `w ↦ t_n(ξe^{2πiw})` by `w^{⌊n/k⌋}`; the formal series is
`n69_c_ser` (its coefficients agree with those of every partial sum `Σ_{n<N}` with
`N ≥ (m + 1)k`). Hypotheses that differ: any `j ≥ 0` (the text: `j ∈ {0, 1}`); the tail bound
for all `0 < r < 1`; the expansion for `0 < s ≤ 1/2`. Nothing of the statement is left out.
[formalises: v98 Lemma P78] -/
theorem n69_c_lemmaP78 {k : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (hk : 0 < k) (j : ℕ) :
    (∀ n : ℕ, (Polynomial.X - Polynomial.C ξ) ^ (n / k) ∣
      qPochhammer (Polynomial.X : Polynomial ℂ) Polynomial.X n) ∧
    (∀ M : ℕ, ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      Summable (fun n : ℕ ↦ ‖n55d_t j ((ρ : ℂ) * ξ) (M * k + n)‖) ∧
      ∑' n : ℕ, ‖n55d_t j ((ρ : ℂ) * ξ) (M * k + n)‖ ≤ C * (1 - ρ) ^ M) ∧
    (∀ n : ℕ, (X : PowerSeries ℂ) ^ (n / k) ∣ taylorSer (n69_c_f j ξ n)) ∧
    (∀ m N : ℕ, (m + 1) * k ≤ N →
      coeff m (n69_c_ser j k ξ) = coeff m (∑ n ∈ range N, taylorSer (n69_c_f j ξ n))) ∧
    (∀ M : ℕ, ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      ‖∑' n : ℕ, n55d_t j (ξ * cexp (2 * Real.pi * I * (s * I))) n -
        ∑ m ∈ range M, coeff m (n69_c_ser j k ξ) * (s * I) ^ m‖ ≤ C * s ^ M) := by
  obtain ⟨hdvd, htail, hpart⟩ := n55d_lemmaP78 hξ hk j
  refine ⟨hdvd, htail, n69_c_X_pow_dvd hξ hk j, fun m N hN ↦ n69_c_coeff_ser hξ hk j hN,
    fun M ↦ ?_⟩
  obtain ⟨C, hC⟩ := hpart M
  set P : ℂ → ℂ := fun w ↦ ∑ n ∈ range (M * k), n69_c_f j ξ n w with hP
  have hPd : Differentiable ℂ P := by
    rw [hP]; exact Differentiable.fun_sum fun n _ ↦ n69_c_f_differentiable hξ hk j n
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    hPd.continuous.continuousOn
  have hcoeff : ∀ m ∈ range M, iteratedDeriv m P 0 / m.factorial =
      coeff m (n69_c_ser j k ξ) := by
    intro m hm
    have hmM : (m + 1) * k ≤ M * k := Nat.mul_le_mul_right k (mem_range.1 hm)
    rw [n69_c_coeff_ser hξ hk j hmM, ← taylorSer_sum _ fun n _ ↦
      (n69_c_f_differentiable hξ hk j n).analyticAt 0, coeff_taylorSer, taylorCoeff]
  refine ⟨max C 0 * (2 * Real.pi) ^ M + 2 * B, fun s hs hs2 ↦ ?_⟩
  have hw : ‖(s : ℂ) * I‖ = s := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hT := norm_sub_taylor_le_of_sphere one_pos hPd.differentiableOn
    (fun z hz ↦ hB z hz) M (z := (s : ℂ) * I) (by rw [hw]; linarith)
  rw [hw, div_one, sum_congr rfl fun m hm ↦ by rw [hcoeff m hm]] at hT
  set ρ := Real.exp (-(2 * Real.pi * s)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have h1ρ : 1 - ρ ≤ 2 * Real.pi * s := by linarith [Real.add_one_le_exp (-(2 * Real.pi * s))]
  have hG := hC ρ hρ0 hρ1
  have hPs : P ((s : ℂ) * I) = ∑ n ∈ range (M * k), n55d_t j ((ρ : ℂ) * ξ) n := by
    simp only [hP, n69_c_f, n69_c_q_radius]; rfl
  rw [n69_c_q_radius]
  rw [hPs] at hT
  change ‖∑' n : ℕ, n55d_t j ((ρ : ℂ) * ξ) n -
    ∑ m ∈ range M, coeff m (n69_c_ser j k ξ) * ((s : ℂ) * I) ^ m‖ ≤ _
  have hG' : ‖∑' n : ℕ, n55d_t j ((ρ : ℂ) * ξ) n -
      ∑ n ∈ range (M * k), n55d_t j ((ρ : ℂ) * ξ) n‖ ≤ max C 0 * (2 * Real.pi) ^ M * s ^ M := by
    refine hG.trans ?_
    calc C * (1 - ρ) ^ M ≤ max C 0 * (1 - ρ) ^ M :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)
      _ ≤ max C 0 * (2 * Real.pi * s) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1ρ _) (le_max_right _ _)
      _ = _ := by ring
  calc _ = ‖(∑' n : ℕ, n55d_t j ((ρ : ℂ) * ξ) n -
        ∑ n ∈ range (M * k), n55d_t j ((ρ : ℂ) * ξ) n) +
        (∑ n ∈ range (M * k), n55d_t j ((ρ : ℂ) * ξ) n -
        ∑ m ∈ range M, coeff m (n69_c_ser j k ξ) * ((s : ℂ) * I) ^ m)‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ max C 0 * (2 * Real.pi) ^ M * s ^ M + 2 * B * s ^ M :=
        (norm_add_le _ _).trans (add_le_add hG' hT)
    _ = _ := by ring

end MockTheta.N69
