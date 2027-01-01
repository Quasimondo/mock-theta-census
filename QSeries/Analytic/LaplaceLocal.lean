module

public import QSeries.Analytic.LaplaceAllOrders
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# Laplace's method on a fixed interval to all orders, with analytic data

The classical form of Laplace's method with a complex parameter: let `f`, `a₀, …, a_{K−1}` be
holomorphic on the closed disc `|λ| ≤ δ₁`, `f(0) = f′(0) = 0`, `f″(0) = β ≠ 0`. Then there are
numbers `γ₀ = a₀(0), γ₁, …, γ_{K−1}` (depending on `f`, the `a_k` and `K` only) such that for
`0 < δ ≤ δ₁/2`, `κ > 0`, `C₀ > 0` there is `C` with: whenever `0 < |τ| ≤ 1`,
`Re(f(λ)/τ) ≥ κλ²/|τ|` for real `|λ| ≤ δ`, and `𝒜` is continuous on `[−δ, δ]` with
`|𝒜(λ) − Σ_{k<K} a_k(λ)τ^k| ≤ C₀|τ|^K` there,

    `∫_{−δ}^{δ} 𝒜(λ)e^{−f(λ)/τ} dλ = (2πτ/β)^{1/2}(Σ_{j<K} γ_jτ^j + r)`,  `|r| ≤ C|τ|^K`

(principal root) (`laplace_local_all_orders`). The coefficients are those of
`lao_laplace_all_orders` (`γ_j = lao_coeff K (−β) A B j` with the Taylor coefficients `A` of
`−f` and `B` of the `a_k` at `0`).

Proof: the integrand extended by `0` outside `[−δ, δ]`, with the exponent `V = −f` on `[−δ, δ]`
and `V(s) = −κs²τ/|τ|` outside, satisfies the hypotheses of `lao_laplace_all_orders` (Taylor
bounds from `norm_sub_taylor_le_of_sphere`); for `|τ|` above its `T₀` the claim is the trivial
bound.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The Taylor expansion of order `2M + 4` of a function with `f(0) = f′(0) = 0`, `f″(0) = β`,
split as `β/2·s² + Σ_{j<2M+1} c_{j+3}s^{j+3}`. -/
lemma laplaceLocal_taylor_split (f : ℂ → ℂ) (M : ℕ) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0)
    (z : ℂ) :
    ∑ n ∈ Finset.range (2 * (M + 1) + 2), iteratedDeriv n f 0 / n.factorial * z ^ n =
      iteratedDeriv 2 f 0 / 2 * z ^ 2 + ∑ j ∈ Finset.range (2 * (M + 1) - 1),
        iteratedDeriv (j + 3) f 0 / (j + 3).factorial * z ^ (j + 3) := by
  have h1 : 2 * (M + 1) + 2 = (2 * M + 1) + 1 + 1 + 1 := by ring
  have h2 : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  have h1' : iteratedDeriv 1 f 0 = 0 := by rw [iteratedDeriv_one, hf1]
  rw [h1, h2, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [iteratedDeriv_zero, h1', hf0, Nat.factorial]
  push_cast
  ring_nf
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Laplace's method on `[−δ, δ]` to all orders** (classical): see the module docstring. -/
theorem laplace_local_all_orders {K : ℕ} (hK : 1 ≤ K) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {f : ℂ → ℂ}
    {a : ℕ → ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall 0 δ₁))
    (ha : ∀ k < K, DifferentiableOn ℂ (a k) (Metric.closedBall 0 δ₁))
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0) {β : ℂ} (hβ : deriv (deriv f) 0 = β) (hβ0 : β ≠ 0) :
    ∃ γ : ℕ → ℂ, γ 0 = a 0 0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ / 2 → ∀ κ : ℝ, 0 < κ → ∀ C₀ : ℝ,
      0 ≤ C₀ → ∃ C : ℝ, ∀ τ : ℂ, τ ≠ 0 → ‖τ‖ ≤ 1 →
        (∀ l : ℝ, |l| ≤ δ → κ * l ^ 2 / ‖τ‖ ≤ (f l / τ).re) →
        ∀ A : ℝ → ℂ, ContinuousOn A (Icc (-δ) δ) →
        (∀ l : ℝ, |l| ≤ δ → ‖A l - ∑ k ∈ Finset.range K, a k l * τ ^ k‖ ≤ C₀ * ‖τ‖ ^ K) →
        ∃ r : ℂ, (∫ l in (-δ)..δ, A l * cexp (-f l / τ)) =
            (2 * π * τ / β) ^ (1 / 2 : ℂ) * (∑ j ∈ Finset.range K, γ j * τ ^ j + r) ∧
          ‖r‖ ≤ C * ‖τ‖ ^ K := by
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  set N := M + 1 with hN
  have hpi := Real.pi_pos
  have hβ2 : iteratedDeriv 2 f 0 = β := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero, hβ]
  -- Taylor coefficients
  set Aj : ℕ → ℂ := fun n ↦ -(iteratedDeriv n f 0 / n.factorial) with hAj
  set B : ℕ → ℕ → ℂ := fun m l ↦ iteratedDeriv l (a m) 0 / l.factorial with hB
  set γ : ℕ → ℂ := fun j ↦ lao_coeff N (-β) Aj B j with hγ
  refine ⟨γ, ?_, ?_⟩
  · simp only [hγ, lao_coeff_zero (by omega : 1 ≤ N), hB, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
  intro δ hδ hδ₁' κ hκ C₀ hC₀
  -- bounds on the circle and on the disc
  obtain ⟨Bf, hBf⟩ := (isCompact_sphere (0 : ℂ) δ₁).exists_bound_of_continuousOn
    (hf.continuousOn.mono Metric.sphere_subset_closedBall)
  have hBa : ∀ k < N, ∃ b : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) δ₁, ‖a k z‖ ≤ b := fun k hk ↦
    (isCompact_closedBall (0 : ℂ) δ₁).exists_bound_of_continuousOn (ha k hk).continuousOn
  choose! Ba hBa using hBa
  set SBa : ℝ := ∑ k ∈ Finset.range N, |Ba k| with hSBa
  have hSBa0 : 0 ≤ SBa := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set CA : ℝ := ∑ j ∈ Finset.range (2 * N - 1), ‖Aj (j + 3)‖ with hCA
  set CB : ℝ := ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range (2 * N), ‖B m l‖ with hCB
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set CT : ℝ := 2 * |Bf| / δ₁ ^ (2 * N + 2) with hCT
  set CR : ℝ := C₀ + 2 * SBa / δ₁ ^ (2 * N) with hCR
  set MA : ℝ := C₀ + SBa with hMA
  have hCT0 : 0 ≤ CT := by positivity
  have hCR0 : 0 ≤ CR := by positivity
  have hMA0 : 0 ≤ MA := by positivity
  set C : ℝ := CA + CB + CT + CR + MA with hCdef
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨T₀, hT₀, Kc, hlao⟩ := lao_laplace_all_orders (N := N) (by omega) (c := κ) (r := δ)
    (C := C) (A := ‖β‖ + 1) hκ hδ hC0 (by positivity)
  set Sγ : ℝ := ∑ j ∈ Finset.range N, ‖γ j‖ with hSγ
  set m₀ : ℝ := Real.sqrt (2 * π * T₀ / ‖β‖) with hm₀
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  have hm₀p : 0 < m₀ := Real.sqrt_pos.2 (by positivity)
  set Cbig : ℝ := (2 * δ * MA / m₀ + Sγ) / T₀ ^ N with hCbig
  refine ⟨max Kc Cbig, fun τ hτ hτ1 hdesc A hAc hAapp ↦ ?_⟩
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  -- the prefactor
  set X : ℂ := 2 * π * τ / β with hX
  have hX0 : X ≠ 0 := by
    simp only [hX]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hpi.ne')) hτ) hβ0
  set Mp : ℂ := X ^ (1 / 2 : ℂ) with hMp
  have hMpn : ‖Mp‖ = Real.sqrt (2 * π * ‖τ‖ / ‖β‖) := by
    rw [hMp, norm_cpow_of_ne_zero hX0]
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, inv_im, im_ofNat, neg_zero,
      zero_div, mul_zero, Real.exp_zero, div_one]
    rw [Real.sqrt_eq_rpow, hX, norm_div, norm_mul, norm_mul]
    simp [Real.norm_eq_abs, abs_of_pos hpi]
  have hMp0 : Mp ≠ 0 := by
    rw [hMp]; intro h; exact hX0 ((cpow_eq_zero_iff _ _).1 h).1
  have hMpp : 0 < ‖Mp‖ := norm_pos_iff.2 hMp0
  -- the integral as a whole-line integral
  set F : ℝ → ℂ := (Icc (-δ) δ).indicator (fun s ↦ A s * cexp (-f s / τ)) with hF
  have hInt : (∫ l in (-δ)..δ, A l * cexp (-f l / τ)) = ∫ s, F s := by
    rw [hF, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc]
  set I : ℂ := ∫ s, F s with hI
  -- the bound on the amplitude
  have hball : ∀ s : ℝ, |s| ≤ δ → (s : ℂ) ∈ Metric.closedBall (0 : ℂ) δ₁ := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs]; linarith
  have hAbound : ∀ s : ℝ, |s| ≤ δ → ‖A s‖ ≤ MA := fun s hs ↦ by
    have h1 := hAapp s hs
    have h2 : ‖∑ k ∈ Finset.range N, a k s * τ ^ k‖ ≤ SBa := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_pow]
      have := hBa k (Finset.mem_range.1 hk) _ (hball s hs)
      have h3 : ‖τ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ1
      calc ‖a k s‖ * ‖τ‖ ^ k ≤ |Ba k| * 1 :=
            mul_le_mul (this.trans (le_abs_self _)) h3 (by positivity) (abs_nonneg _)
        _ = |Ba k| := mul_one _
    have h4 : C₀ * ‖τ‖ ^ N ≤ C₀ := mul_le_of_le_one_right hC₀ (pow_le_one₀ (norm_nonneg _) hτ1)
    calc ‖A s‖ ≤ ‖A s - ∑ k ∈ Finset.range N, a k s * τ ^ k‖ +
          ‖∑ k ∈ Finset.range N, a k s * τ ^ k‖ := by
            have := norm_sub_norm_le (A s) (∑ k ∈ Finset.range N, a k s * τ ^ k); linarith
      _ ≤ MA := by rw [hMA]; linarith
  have hexp_le : ∀ s : ℝ, |s| ≤ δ → ‖cexp (-f s / τ)‖ ≤ 1 := fun s hs ↦ by
    rw [norm_exp, Real.exp_le_one_iff]
    have h := hdesc s hs
    have : 0 ≤ κ * s ^ 2 / ‖τ‖ := by positivity
    have e : (-f s / τ).re = -(f s / τ).re := by rw [neg_div, neg_re]
    linarith
  -- the comparison with the whole-line theorem
  by_cases hsmall : ‖τ‖ ≤ T₀
  · -- the exponent
    set V : ℝ → ℂ := fun s ↦ if |s| ≤ δ then -f s else -(κ * s ^ 2) * (τ / ‖τ‖) with hV
    have hVin : ∀ s : ℝ, |s| ≤ δ → V s = -f s := fun s hs ↦ by simp [hV, hs]
    have hτc : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast hτn.ne'
    obtain ⟨-, hmain⟩ := hlao τ hτ hsmall 0 (-β) Aj B V F (by simp)
      (fun j hj ↦ by
        have : ‖Aj (j + 3)‖ ≤ CA :=
          Finset.single_le_sum (f := fun j ↦ ‖Aj (j + 3)‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_range.2 hj)
        rw [hCdef]; linarith)
      (fun m hm l hl ↦ by
        have h1 : ‖B m l‖ ≤ ∑ l ∈ Finset.range (2 * N), ‖B m l‖ :=
          Finset.single_le_sum (f := fun l ↦ ‖B m l‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_range.2 hl)
        have h2 : ∑ l ∈ Finset.range (2 * N), ‖B m l‖ ≤ CB :=
          Finset.single_le_sum (f := fun m ↦ ∑ l ∈ Finset.range (2 * N), ‖B m l‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 hm)
        rw [hCdef]; linarith)
      (by
        refine (aestronglyMeasurable_indicator_iff measurableSet_Icc).2 ?_
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
        refine hAc.mul (ContinuousOn.cexp (ContinuousOn.div_const ?_ _))
        refine ContinuousOn.neg ?_
        refine hf.continuousOn.comp continuous_ofReal.continuousOn fun s hs ↦ hball s ?_
        exact abs_le.2 ⟨hs.1, hs.2⟩)
      (fun s hs ↦ by
        rw [hVin s hs, sub_zero]
        have hz : ‖(s : ℂ)‖ ≤ δ₁ / 2 := by rw [norm_real, Real.norm_eq_abs]; linarith
        have hT := norm_sub_taylor_le_of_sphere hδ₁ hf (fun z hz ↦ (hBf z hz).trans
          (le_abs_self _)) (2 * N + 2) hz
        rw [laplaceLocal_taylor_split f M hf0 hf1, hβ2] at hT
        have e : -f s - -β / 2 * (s : ℂ) ^ 2 - ∑ j ∈ Finset.range (2 * N - 1),
            Aj (j + 3) * (s : ℂ) ^ (j + 3) = -(f s - (β / 2 * (s : ℂ) ^ 2 +
              ∑ j ∈ Finset.range (2 * N - 1),
                iteratedDeriv (j + 3) f 0 / ((j + 3).factorial : ℂ) * (s : ℂ) ^ (j + 3))) := by
          simp only [hAj, neg_mul, Finset.sum_neg_distrib]; ring
        rw [e, norm_neg]
        refine hT.trans ?_
        rw [norm_real, Real.norm_eq_abs, div_pow]
        have hCTC : CT ≤ C := by rw [hCdef]; linarith
        calc _ ≤ 2 * |Bf| * (|s| ^ (2 * N + 2) / δ₁ ^ (2 * N + 2)) := by gcongr
          _ = CT * |s| ^ (2 * N + 2) := by rw [hCT]; ring
          _ ≤ C * |s| ^ (2 * N + 2) := by gcongr)
      (fun s ↦ by
        rw [sub_zero]
        by_cases hs : |s| ≤ δ
        · rw [hVin s hs]
          have e : -f s * ((‖τ‖ : ℂ) / τ) = ((‖τ‖ : ℝ) : ℂ) * -(f s / τ) := by
            field_simp
          rw [e, re_ofReal_mul, neg_re]
          have h := hdesc s hs
          rw [div_le_iff₀ hτn] at h
          have : κ * min (s ^ 2) |s| ≤ κ * s ^ 2 := by gcongr; exact min_le_left _ _
          nlinarith
        · simp only [hV, hs, ite_false]
          have e : -((κ : ℂ) * (s : ℂ) ^ 2) * (τ / (‖τ‖ : ℂ)) * ((‖τ‖ : ℂ) / τ) =
              ((-(κ * s ^ 2) : ℝ) : ℂ) := by
            field_simp; push_cast; ring
          rw [e, ofReal_re]
          have : κ * min (s ^ 2) |s| ≤ κ * s ^ 2 := by gcongr; exact min_le_left _ _
          linarith)
      (fun s ↦ by
        by_cases hs : |s| ≤ δ
        · have hmem : s ∈ Icc (-δ) δ := ⟨(abs_le.1 hs).1, (abs_le.1 hs).2⟩
          rw [hF, indicator_of_mem hmem, hVin s hs, norm_mul]
          have h1 : MA ≤ C * Real.exp (C * |s|) := by
            have : 1 ≤ Real.exp (C * |s|) := Real.one_le_exp (by positivity)
            have : MA ≤ C := by rw [hCdef]; linarith
            nlinarith
          exact mul_le_mul_of_nonneg_right ((hAbound s hs).trans h1) (norm_nonneg _)
        · have hmem : s ∉ Icc (-δ) δ := fun h ↦ hs (abs_le.2 ⟨h.1, h.2⟩)
          rw [hF, indicator_of_notMem hmem, norm_zero]
          positivity)
      (fun s hs ↦ by
        have hmem : s ∈ Icc (-δ) δ := ⟨(abs_le.1 hs).1, (abs_le.1 hs).2⟩
        rw [hF, indicator_of_mem hmem, hVin s hs]
        have e : A s * cexp (-f s / τ) - cexp (-f s / τ) * ∑ m ∈ Finset.range N,
            ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l * τ ^ m =
            cexp (-f s / τ) * ((A s - ∑ k ∈ Finset.range N, a k s * τ ^ k) +
              ∑ m ∈ Finset.range N, (a m s - ∑ l ∈ Finset.range (2 * N),
                B m l * (s : ℂ) ^ l) * τ ^ m) := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          ring
        rw [e, norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hpow1 : ‖τ‖ ^ N ≤ (‖τ‖ + s ^ 2) ^ N := by
          gcongr; nlinarith [sq_nonneg s]
        have hpow2 : |s| ^ (2 * N) ≤ (‖τ‖ + s ^ 2) ^ N := by
          rw [pow_mul, sq_abs]; gcongr; linarith
        have hP0 : 0 ≤ (‖τ‖ + s ^ 2) ^ N := by positivity
        have h2 : ‖∑ m ∈ Finset.range N, (a m s - ∑ l ∈ Finset.range (2 * N),
            B m l * (s : ℂ) ^ l) * τ ^ m‖ ≤ 2 * SBa / δ₁ ^ (2 * N) * (‖τ‖ + s ^ 2) ^ N := by
          refine (norm_sum_le _ _).trans ?_
          have eS : 2 * SBa / δ₁ ^ (2 * N) * (‖τ‖ + s ^ 2) ^ N = ∑ m ∈ Finset.range N,
              2 * |Ba m| / δ₁ ^ (2 * N) * (‖τ‖ + s ^ 2) ^ N := by
            rw [hSBa, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
          rw [eS]
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmN := Finset.mem_range.1 hm
          have hz : ‖(s : ℂ)‖ ≤ δ₁ / 2 := by rw [norm_real, Real.norm_eq_abs]; linarith
          have hT := norm_sub_taylor_le_of_sphere hδ₁ (ha m hmN) (fun z hz ↦
            (hBa m hmN z (Metric.sphere_subset_closedBall hz)).trans (le_abs_self _)) (2 * N) hz
          rw [norm_mul, norm_pow]
          have e2 : ∑ l ∈ Finset.range (2 * N), B m l * (s : ℂ) ^ l =
              ∑ n ∈ Finset.range (2 * N), iteratedDeriv n (a m) 0 / n.factorial * (s : ℂ) ^ n :=
            rfl
          rw [e2]
          rw [norm_real, Real.norm_eq_abs, div_pow] at hT
          have h3 : ‖τ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ1
          have h4 : 0 ≤ |Ba m| := abs_nonneg _
          calc _ ≤ 2 * |Ba m| * (|s| ^ (2 * N) / δ₁ ^ (2 * N)) * 1 :=
                mul_le_mul hT h3 (by positivity) (by positivity)
            _ = 2 * |Ba m| / δ₁ ^ (2 * N) * |s| ^ (2 * N) := by ring
            _ ≤ 2 * |Ba m| / δ₁ ^ (2 * N) * (‖τ‖ + s ^ 2) ^ N := by gcongr
            _ = _ := by ring
        calc _ ≤ ‖A s - ∑ k ∈ Finset.range N, a k s * τ ^ k‖ +
              ‖∑ m ∈ Finset.range N, (a m s - ∑ l ∈ Finset.range (2 * N),
                B m l * (s : ℂ) ^ l) * τ ^ m‖ := norm_add_le _ _
          _ ≤ C₀ * (‖τ‖ + s ^ 2) ^ N + 2 * SBa / δ₁ ^ (2 * N) * (‖τ‖ + s ^ 2) ^ N := by
              gcongr
              · exact (hAapp s hs).trans (by gcongr)
          _ = CR * (‖τ‖ + s ^ 2) ^ N := by rw [hCR]; ring
          _ ≤ C * (‖τ‖ + s ^ 2) ^ N := by gcongr; rw [hCdef]; linarith)
    simp only [neg_neg, zero_div, Complex.exp_zero, mul_one] at hmain
    refine ⟨(I - Mp * ∑ j ∈ Finset.range N, γ j * τ ^ j) / Mp, ?_, ?_⟩
    · rw [hInt]; field_simp; ring
    · rw [norm_div, div_le_iff₀ hMpp]
      refine hmain.trans ?_
      have : Kc ≤ max Kc Cbig := le_max_left _ _
      gcongr
  · push_neg at hsmall
    have hIb : ‖I‖ ≤ 2 * δ * MA := by
      rw [← hInt]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
        (C := MA) (f := fun l ↦ A l * cexp (-f l / τ)) (fun s hs ↦ by
          have hs' : |s| ≤ δ := by
            rw [uIoc_of_le (by linarith)] at hs; exact abs_le.2 ⟨hs.1.le, hs.2⟩
          rw [norm_mul]
          calc ‖A s‖ * ‖cexp (-f s / τ)‖ ≤ MA * 1 :=
                mul_le_mul (hAbound s hs') (hexp_le s hs') (norm_nonneg _) hMA0
            _ = MA := mul_one _)
      rw [abs_of_pos (by linarith : (0 : ℝ) < δ - -δ)] at this
      linarith
    have hMpge : m₀ ≤ ‖Mp‖ := by
      rw [hMpn, hm₀]; gcongr
    have hSb : ‖∑ j ∈ Finset.range N, γ j * τ ^ j‖ ≤ Sγ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hτ1)
    refine ⟨I / Mp - ∑ j ∈ Finset.range N, γ j * τ ^ j, ?_, ?_⟩
    · rw [hInt]; field_simp; ring
    · have h1 : ‖I / Mp - ∑ j ∈ Finset.range N, γ j * τ ^ j‖ ≤ 2 * δ * MA / m₀ + Sγ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ hSb)
        rw [norm_div]
        calc ‖I‖ / ‖Mp‖ ≤ 2 * δ * MA / ‖Mp‖ := by gcongr
          _ ≤ 2 * δ * MA / m₀ := by gcongr
      have h2 : 1 ≤ ‖τ‖ ^ N / T₀ ^ N := by
        rw [le_div_iff₀ (by positivity), one_mul]; gcongr
      have hSγ0 : 0 ≤ Sγ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      calc _ ≤ 2 * δ * MA / m₀ + Sγ := h1
        _ ≤ (2 * δ * MA / m₀ + Sγ) * (‖τ‖ ^ N / T₀ ^ N) := le_mul_of_one_le_right (by positivity) h2
        _ = Cbig * ‖τ‖ ^ N := by rw [hCbig]; ring
        _ ≤ max Kc Cbig * ‖τ‖ ^ N := by gcongr; exact le_max_right _ _

end QSeries.Analytic
