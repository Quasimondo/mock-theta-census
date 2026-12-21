module

public import MockTheta.LemmaP194
import Mathlib.Tactic

/-!
# v190: Theorem 198, the arc at `q = 1` to every order

`M*(n) = (2/√5)^{1/2}Σ_{j<J} a_jB_j(A₀, n) + O(n^{−3/4−J/2}e^{π√(n/5)})` for every `J ≥ 1`.

As in Theorem 196 of v189, `M*(n)` is `(t₁/2π)∫_{−1}^{1} g₁(τ)e^{nτ}dσ`, `τ = t₁(1 + iσ)`, up to
`O(n²e^{1.391√n})` (`pieces_bound`). There Lemma P192 (b) gives
`g₁e^{nτ} = (2/√5)^{1/2}e^{A₀/τ+nτ}(Σ_{j<J} a_jτ^j + ε)`, `|ε| ≤ Ct₁^J`, and
`|e^{A₀/τ+nτ}| ≤ e^{π√(n/5)}e^{−(nt₁/2)σ²}`, so the term with `ε` is `O(t₁^{J+3/2}e^{π√(n/5)})`
by the Gaussian integral. The other terms are `B_j(A₀, n) + O(e^{1.054√n})` by Lemma P194 (c).
`1.391` and `1.054` are below `π/√5 = 1.40496`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-- Absorbing `n²e^{1.391√n}` into `n^{−p}e^{π√(n/5)}`. -/
lemma absorb' (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n →
    n ^ 2 * Real.exp (1.391 * √n) ≤ C * n ^ (-p) * Real.exp (π * √(n / 5)) := by
  obtain ⟨C, hC0, hC⟩ := rpow_le_exp_sqrt (δ := 0.0139) (by norm_num) (2 + p)
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hnp : 0 < n := by linarith
  have h := hC n hn
  have hinv : n ^ (-p) * n ^ (2 + p) = n ^ 2 := by
    rw [← Real.rpow_add hnp]; norm_num
  have hs : 1.4049 * √n ≤ π * √(n / 5) := by
    rw [exp_pi_sqrt hnp.le]; gcongr; exact pi_div_sqrt5
  calc n ^ 2 * Real.exp (1.391 * √n)
      = n ^ (-p) * n ^ (2 + p) * Real.exp (1.391 * √n) := by rw [hinv]
    _ ≤ n ^ (-p) * (C * Real.exp (0.0139 * √n)) * Real.exp (1.391 * √n) := by gcongr
    _ = C * n ^ (-p) * Real.exp (1.4049 * √n) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ C * n ^ (-p) * Real.exp (π * √(n / 5)) := by gcongr

/-- `x^{J+1}√x ≤ n^{−3/4−J/2}` for `x ≤ n^{−1/2}`. -/
lemma pow_tail_le {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (hxn : x ≤ 1 / √n) (J : ℕ) :
    x ^ (J + 1) * √x ≤ n ^ (-(3 / 4) - J / 2 : ℝ) := by
  have e1 : x ^ (J + 1) * √x = x ^ ((J : ℝ) + 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hx]; push_cast; ring_nf
  have e2 : 1 / √n = n ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn.le, one_div]
  rw [e1]
  calc x ^ ((J : ℝ) + 3 / 2) ≤ (1 / √n) ^ ((J : ℝ) + 3 / 2) :=
        Real.rpow_le_rpow hx.le hxn (by positivity)
    _ = n ^ (-(3 / 4) - J / 2 : ℝ) := by
        rw [e2, ← Real.rpow_mul hn.le]; ring_nf

lemma gauss_int {c : ℝ} (hc : 0 < c) : ∫ σ in (-1 : ℝ)..1, Real.exp (-c * σ ^ 2) ≤ √(π / c) := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_gaussian c]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hc)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

/-- `|e^{A₀/τ+nτ}| ≤ e^{π√(n/5)}e^{−(nt₁/2)σ²}` on `Re τ = t₁`, `|σ| ≤ 1`. -/
lemma norm_exp_line {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ‖cexp ((A0 : ℂ) / ((t1 n : ℂ) * (1 + σ * I)) + n * ((t1 n : ℂ) * (1 + σ * I)))‖ ≤
      Real.exp (π * √((n : ℝ) / 5)) * Real.exp (-(n * t1 n / 2) * σ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := t1 n
  have ht := t1_pos hn0
  have hsq := t1_sq hn0
  have hd : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : (1 : ℂ) + σ * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have e : (A0 : ℂ) / ((t : ℂ) * (1 + σ * I)) =
      ((A0 / (t * (1 + σ ^ 2)) : ℝ) : ℂ) * (1 - σ * I) := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hd' : ((1 + σ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    rw [div_eq_iff (mul_ne_zero ht' h1)]
    calc (A0 : ℂ) = ((A0 / (t * (1 + σ ^ 2)) : ℝ) : ℂ) * ((t * (1 + σ ^ 2) : ℝ) : ℂ) := by
          rw [← ofReal_mul, div_mul_cancel₀ _ (mul_ne_zero ht.ne' hd)]
      _ = ((A0 / (t * (1 + σ ^ 2)) : ℝ) : ℂ) * ((1 - σ * I) * ((t : ℂ) * (1 + σ * I))) := by
          congr 1; push_cast; ring_nf; rw [I_sq]; ring
      _ = _ := by ring
  have hre1 : ((1 : ℂ) - σ * I).re = 1 := by simp
  have hre2 : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = n * t := by simp
  rw [Complex.norm_exp, add_re, e, re_ofReal_mul, hre1, hre2, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hA : A0 = n * t ^ 2 := by unfold A0; linarith
  have hnt := nt1 hn0
  have h2 : π * √((n : ℝ) / 5) = 2 * (n * t) := by
    rw [exp_pi_sqrt hn0.le, hnt]
    have : √5 = √5 := rfl
    field_simp
  rw [h2, hA]
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [abs_le.1 hσ]
  have hnt0 : 0 < (n : ℝ) * t := by positivity
  have : (n : ℝ) * t ^ 2 / (t * (1 + σ ^ 2)) = n * t / (1 + σ ^ 2) := by field_simp
  rw [mul_one, this]
  have : (n : ℝ) * t / (1 + σ ^ 2) ≤ n * t * (1 - σ ^ 2 / 2) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hnt0.le (mul_nonneg (sq_nonneg σ) (sub_nonneg.2 hσ2))]
  nlinarith

/-- `(2/√5)^{1/2}`. -/
abbrev s5 : ℂ := ((√(2 / √5) : ℝ) : ℂ)

lemma line_ne {t σ : ℝ} (ht : 0 < t) : (t : ℂ) * (1 + σ * I) ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast ht.ne') fun h ↦ ?_
  have := congrArg Complex.re h; simp at this

lemma continuous_bI_line (A : ℂ) (n : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous fun σ : ℝ ↦ bI A n j ((t : ℂ) * (1 + σ * I)) :=
  (differentiableOn_Bj_integrand A n j).continuousOn.comp_continuous (by fun_prop)
    fun _ ↦ line_ne ht

/-- The central part: `t₁∫_{−1}^{1}(g₁e^{nτ} − (2/√5)^{1/2}Σ_{j<J} a_je^{A₀/τ+nτ}τ^j)dσ` is
`O(n^{−3/4−J/2}e^{π√(n/5)})`. -/
lemma central_J (J : ℕ) : ∃ K, 0 ≤ K ∧ ∀ n : ℕ, (1e60 : ℝ) ≤ n →
    ‖(t1 n : ℂ) * ((∫ σ in (-1 : ℝ)..1, fM n ((t1 n : ℂ) * (1 + σ * I))) -
      s5 * ∑ j ∈ Finset.range J, V190.aP j *
        ∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j ((t1 n : ℂ) * (1 + σ * I)))‖ ≤
      K * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by
  obtain ⟨Cb, hCb⟩ := V190.lemmaP192_b J
  set s0 : ℝ := √(2 / √5)
  have hs0 : 0 ≤ s0 := Real.sqrt_nonneg _
  refine ⟨s0 * max Cb 0 * √(40 / π), by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  obtain ⟨_, _, ht1⟩ := sizes hn
  set t := t1 n
  have ht : 0 < t := t1_pos hn0
  have hsq := t1_sq hn0
  set E := Real.exp (π * √((n : ℝ) / 5))
  set c := (n : ℝ) * t / 2
  have hc : 0 < c := by positivity
  -- the integrals of the model terms
  have hbI : ∀ j, IntervalIntegrable (fun σ : ℝ ↦ bI (A0 : ℂ) n j ((t : ℂ) * (1 + σ * I)))
      volume (-1) 1 := fun j ↦ (continuous_bI_line _ _ j ht).intervalIntegrable _ _
  have hsum : s5 * ∑ j ∈ Finset.range J, V190.aP j *
      ∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j ((t : ℂ) * (1 + σ * I)) =
      ∫ σ in (-1 : ℝ)..1, s5 * ∑ j ∈ Finset.range J, V190.aP j *
        bI (A0 : ℂ) n j ((t : ℂ) * (1 + σ * I)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j _ ↦ (hbI j).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  have hfM : IntervalIntegrable (fun σ : ℝ ↦ fM n ((t : ℂ) * (1 + σ * I))) volume (-1) 1 :=
    (continuous_fM_line n ht).intervalIntegrable _ _
  have hS : IntervalIntegrable (fun σ : ℝ ↦ s5 * ∑ j ∈ Finset.range J, V190.aP j *
      bI (A0 : ℂ) n j ((t : ℂ) * (1 + σ * I))) volume (-1) 1 :=
    (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_bI_line _ _ j ht))).intervalIntegrable _ _
  rw [hsum, ← intervalIntegral.integral_sub hfM hS, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht]
  -- the pointwise bound
  set g : ℝ → ℝ := fun σ ↦ s0 * max Cb 0 * t ^ J * E * Real.exp (-c * σ ^ 2)
  have hpt : ∀ σ ∈ Ι (-1 : ℝ) 1, ‖fM n ((t : ℂ) * (1 + σ * I)) - s5 * ∑ j ∈ Finset.range J,
      V190.aP j * bI (A0 : ℂ) n j ((t : ℂ) * (1 + σ * I))‖ ≤ g σ := fun σ hσ ↦ by
    rw [uIoc_of_le (by norm_num)] at hσ
    have hσ1 : |σ| ≤ 1 := abs_le.2 ⟨hσ.1.le, hσ.2⟩
    obtain ⟨ε, hε, hg⟩ := hCb t σ ht (by linarith) hσ1
    set τ : ℂ := (t : ℂ) * (1 + σ * I)
    have hA : cexp ((A0 : ℂ) / τ + ((n : ℝ) : ℂ) * τ) =
        cexp (π ^ 2 / (20 * τ)) * cexp (n * τ) := by
      rw [← Complex.exp_add]; congr 1; unfold A0; push_cast; ring_nf
    have hA' : cexp ((A0 : ℂ) / τ + (n : ℂ) * τ) = cexp (π ^ 2 / (20 * τ)) * cexp (n * τ) := by
      rw [← hA]; push_cast; rfl
    have hdiff : fM n τ - s5 * ∑ j ∈ Finset.range J, V190.aP j * bI (A0 : ℂ) n j τ =
        s5 * cexp ((A0 : ℂ) / τ + n * τ) * ε := by
      rw [fM, hg, hA']
      simp only [bI, hA]
      rw [show ∑ j ∈ Finset.range J, V190.aP j * (cexp (π ^ 2 / (20 * τ)) * cexp (n * τ) *
          τ ^ j) = cexp (π ^ 2 / (20 * τ)) * cexp (n * τ) *
            ∑ j ∈ Finset.range J, V190.aP j * τ ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    have he := norm_exp_line hnN hσ1
    have hε' : ‖ε‖ ≤ max Cb 0 * t ^ J :=
      hε.trans (by gcongr; exact le_max_left _ _)
    calc s0 * ‖cexp ((A0 : ℂ) / τ + n * τ)‖ * ‖ε‖
        ≤ s0 * (E * Real.exp (-c * σ ^ 2)) * (max Cb 0 * t ^ J) := by
          gcongr
      _ = g σ := by simp only [g]; ring
  have hgi : IntervalIntegrable g volume (-1) 1 := by
    simp only [g]; exact (by fun_prop : Continuous fun σ : ℝ ↦
      s0 * max Cb 0 * t ^ J * E * Real.exp (-c * σ ^ 2)).intervalIntegrable _ _
  have hI := intervalIntegral.norm_integral_le_of_norm_le (a := -1) (b := 1) (by norm_num)
    (Eventually.of_forall fun σ hσ ↦ hpt σ (by rwa [uIoc_of_le (by norm_num)])) hgi
  have hgint : ∫ σ in (-1 : ℝ)..1, g σ ≤ s0 * max Cb 0 * t ^ J * E * √(π / c) := by
    simp only [g]
    rw [intervalIntegral.integral_const_mul]
    gcongr
    exact gauss_int hc
  have hπc : √(π / c) = √(40 / π) * √t := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [c]
    have : (n : ℝ) = π ^ 2 / (20 * t ^ 2) := by field_simp; linarith
    rw [this]; field_simp; ring
  have hp := pow_tail_le ht hn0 (t1_le hn0) J
  calc t * ‖∫ σ in (-1 : ℝ)..1, (fM n ((t : ℂ) * (1 + σ * I)) - s5 * ∑ j ∈ Finset.range J,
        V190.aP j * bI (A0 : ℂ) n j ((t : ℂ) * (1 + σ * I)))‖
      ≤ t * (s0 * max Cb 0 * t ^ J * E * √(π / c)) := by gcongr; exact hI.trans hgint
    _ = s0 * max Cb 0 * √(40 / π) * (t ^ (J + 1) * √t) * E := by rw [hπc]; ring
    _ ≤ s0 * max Cb 0 * √(40 / π) * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * E := by gcongr

/-- `M*(n) = (1/2π)(X + t₁∫_{−1}^{1} g₁(τ)e^{nτ}dσ)` with `X` the pieces off the saddle. -/
lemma Mstar_central (n : ℕ) (hn : (1e60 : ℝ) ≤ n) (H : ℝ) (hH : H = lamB * t1 n) :
    Mstar Vcl n = (2 * π : ℂ)⁻¹ *
      ((t1 n : ℂ) * ((∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I))) +
          ∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I))) -
        I * ((∫ x in (tn Vcl n)..(t1 n), fM n (x + (-H) * I)) -
          ∫ x in (tn Vcl n)..(t1 n), fM n (x + H * I)) -
        (∫ y in (-H)..(-(lamB * tn Vcl n)), fM n (tn Vcl n + y * I)) -
        (∫ y in (lamB * tn Vcl n)..H, fM n (tn Vcl n + y * I)) +
        (t1 n : ℂ) * ∫ σ in (-1 : ℝ)..1, fM n ((t1 n : ℂ) * (1 + σ * I))) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  have h1 := decomp n hn H hH
  have h2 := mainM_eq hnN
  have hc : ∫ σ in (-1 : ℝ)..1, fM n ((t1 n : ℂ) * (1 + σ * I)) =
      cexp (2 / sM n) * ∫ v in (-1 : ℝ)..1, A1 v (sM n) * cexp (h1Psi v / sM n) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun σ _ ↦ fM_eq n hnN
  rw [hc]
  linear_combination h1 - h2

/-- **Theorem 198** of v190.

[formalises: v190 Theorem 198]

Scope: for every `J ≥ 1`, `M*(n) = (2/√5)^{1/2}Σ_{j<J} a_jB_j(A₀, n) + O(n^{−3/4−J/2}e^{π√(n/5)})`
for `n ≥ N`, i.e. `M*(n) − M_J(n)` of Theorem 221 (`MJn`). `M*` is the arc integral of
Theorem 195 (`V = Vcl`, `λ = √15`), `a_j` are the coefficients `aP` of Lemma P192 (b), and `B_j` is
the circle integral of Theorem 221. The constants are not explicit. As in Theorem 196, the arc is
moved to `Re τ = t₁` by the rectangle `[t_n, t₁] × [−λt₁, λt₁]` in place of the text's rays, and
Lemma P194 (c) is used in the form with the circle `|τ| = √2·t₁`. -/
theorem theorem198 (J : ℕ) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖Mstar Vcl n - MJn J n‖ ≤
      C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by
  obtain ⟨K1, hK10, hK1⟩ := pieces_bound
  obtain ⟨Kc, hKc0, hKc⟩ := central_J J
  obtain ⟨Ca, hCa0, hCa⟩ := absorb' (3 / 4 + J / 2)
  set S := ∑ j ∈ Finset.range J, ‖V190.aP j‖ * 2 ^ (j + 1)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by positivity
  set s0 : ℝ := √(2 / √5)
  have hs0 : 0 ≤ s0 := Real.sqrt_nonneg _
  refine ⟨(K1 + s0 * S) * Ca + Kc, 1e60, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have ht := t1_pos hn0
  have hG : ∀ j, (2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
      ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) =
      (2 * π : ℂ)⁻¹ * ((t1 n : ℂ) * ∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
        ((t1 n : ℂ) * (1 + σ * I))) := fun j ↦ by
    rw [intervalIntegral.integral_mul_const]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  obtain ⟨H, hH⟩ : ∃ H, H = lamB * t1 n := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (t1 n : ℂ) * ((∫ σ in (-lamB)..(-1), fM n ((t1 n : ℂ) * (1 + σ * I))) +
          ∫ σ in (1 : ℝ)..lamB, fM n ((t1 n : ℂ) * (1 + σ * I))) -
        I * ((∫ x in (tn Vcl n)..(t1 n), fM n (x + (-H) * I)) -
          ∫ x in (tn Vcl n)..(t1 n), fM n (x + H * I)) -
        (∫ y in (-H)..(-(lamB * tn Vcl n)), fM n (tn Vcl n + y * I)) -
        (∫ y in (lamB * tn Vcl n)..H, fM n (tn Vcl n + y * I)) := ⟨_, rfl⟩
  set Cc := ∫ σ in (-1 : ℝ)..1, fM n ((t1 n : ℂ) * (1 + σ * I))
  set G : ℕ → ℂ := fun j ↦ ∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j ((t1 n : ℂ) * (1 + σ * I))
  have hM : Mstar Vcl n = (2 * π : ℂ)⁻¹ * (X + (t1 n : ℂ) * Cc) := by
    rw [Mstar_central n hn H hH, hX]
  have key : Mstar Vcl n - MJn J n = (2 * π : ℂ)⁻¹ * X +
      (2 * π : ℂ)⁻¹ * ((t1 n : ℂ) * (Cc - s5 * ∑ j ∈ Finset.range J, V190.aP j * G j)) +
      s5 * ∑ j ∈ Finset.range J, V190.aP j *
        ((2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
          ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) - Bj A0 n j) := by
    simp_rw [hG]
    rw [hM, MJn]
    have e : s5 * ∑ j ∈ Finset.range J, V190.aP j * ((2 * π : ℂ)⁻¹ * ((t1 n : ℂ) * G j) -
        Bj A0 n j) = (2 * π : ℂ)⁻¹ * ((t1 n : ℂ) * (s5 * ∑ j ∈ Finset.range J, V190.aP j * G j)) -
        s5 * ∑ j ∈ Finset.range J, V190.aP j * Bj A0 n j := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]; ring
  rw [key]
  have h1 : ‖(2 * π : ℂ)⁻¹ * X‖ ≤ K1 * (n : ℝ) ^ 2 * Real.exp (1.391 * √(n : ℝ)) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le).trans ?_
    rw [hX]; exact hK1 n hn H hH
  have h2 : ‖(2 * π : ℂ)⁻¹ * ((t1 n : ℂ) * (Cc - s5 * ∑ j ∈ Finset.range J, V190.aP j * G j))‖ ≤
      Kc * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) norm_two_pi_inv_le).trans (hKc n hn)
  have h3 : ‖s5 * ∑ j ∈ Finset.range J, V190.aP j *
      ((2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
        ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) - Bj A0 n j)‖ ≤
      s0 * S * Real.exp (1.054 * √(n : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_assoc s0 S]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    refine le_trans (norm_sum_le _ _) ?_
    refine (Finset.sum_le_sum (g := fun j ↦ ‖V190.aP j‖ *
      (2 ^ (j + 1) * Real.exp (1.054 * √(n : ℝ)))) fun j _ ↦ ?_).trans_eq ?_
    · rw [norm_mul]
      gcongr
      exact lemmaP194_c j hnN
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hE : Real.exp (1.054 * √(n : ℝ)) ≤ (n : ℝ) ^ 2 * Real.exp (1.391 * √(n : ℝ)) := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.exp (1.054 * √(n : ℝ)) ≤ Real.exp (1.391 * √(n : ℝ)) := by
          gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hn2
  have hA := hCa n (by linarith)
  rw [show (-(3 / 4 + J / 2) : ℝ) = -(3 / 4) - J / 2 by ring] at hA
  have hp : 0 ≤ (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5)) := by positivity
  have hfin : (K1 + s0 * S) * ((n : ℝ) ^ 2 * Real.exp (1.391 * √(n : ℝ))) ≤
      (K1 + s0 * S) * (Ca * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5))) := by
    gcongr
  have h3' : s0 * S * Real.exp (1.054 * √(n : ℝ)) ≤
      s0 * S * ((n : ℝ) ^ 2 * Real.exp (1.391 * √(n : ℝ))) := by gcongr
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans ?_)
  nlinarith

end MockTheta.V210
