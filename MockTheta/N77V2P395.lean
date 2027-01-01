module

public import MockTheta.N77V2Gev
public import MockTheta.N77V1P398
public import MockTheta.N77V1P395
import Mathlib.Tactic

/-!
# v283 Lemma P395 (2): the all-orders expansions of `φ₀(−e^{−s})`, `φ₁(−e^{−s})`

* `n77_v2_Mk_xt`: at real `t > 0` the kernel integrals are `B̃₀(t)`, `B̃₁(t)` (v24 Theorem 17,
  `N21.n21_Mk_eq`, and Lemma P396 (1));
* `n77_v2_Bc_real_isBigO`: `B̃_j(t) − Σ_{m<N} 2^m b_{j,m}t^m = O(t^N)` as `t → 0⁺` (Lemma P396 (3));
* `n77_v2_expsmall`: `t^{−1/2}e^{−11π²/(60t)} = O(t^N)`;
* `n77_v2_p395_two`: **Lemma P395 (2)**, from Lemma P398 (3) at `t = s/2`;
* `n77_v2_p395`: **Lemma P395**.
-/

@[expose] public section

open Complex Set Filter Topology Asymptotics QSeries.Analytic MockTheta.N6 MockTheta.N16
  MockTheta.N21
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- At real `t > 0` the kernel integrals `M₀ = N21.n21_Mk x 1`, `M₁ = N21.n21_Mk x 0` are
`B̃₀(t)`, `B̃₁(t)`. -/
lemma n77_v2_Mk_xt {t : ℝ} (ht : 0 < t) :
    n21_Mk (n77_v1_xt t) 1 = n77_v2_Bc 0 t ∧ n21_Mk (n77_v1_xt t) 0 = n77_v2_Bc 1 t := by
  have hx := n77_v1_xt_im ht
  have hre : 0 < (t : ℂ).re := by simpa using ht
  rw [n21_Mk_eq hx, n77_v2_Bc_eq_B 0 hre, n77_v2_Bc_eq_B 1 hre]
  simp [n16_M, n77_v2_B, n77_v2_r, n77_v1_t_xt]

/-- `B̃_j(t) − Σ_{m<N} 2^m b_{j,m}t^m = O(t^N)` as real `t → 0⁺`. -/
lemma n77_v2_Bc_real_isBigO (j : Fin 2) (N : ℕ) :
    (fun t : ℝ ↦ n77_v2_Bc j t - ∑ m ∈ Finset.range N, 2 ^ m * (n77_v2_b j m : ℂ) * (t : ℂ) ^ m)
      =O[𝓝[>] 0] fun t : ℝ ↦ t ^ N := by
  have hπ := Real.pi_pos
  obtain ⟨M, -, hM⟩ := n77_v2_p396_three (θ₀ := π / 2) (by positivity) (by linarith)
  set r := π / 12 * Real.sin ((π - π / 2) / 2)
  refine IsBigO.of_bound (M * N ! * (20 / (3 * r ^ 2)) ^ N)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have h := hM j t (Or.inl (by simpa using ht))
    (by rw [arg_ofReal_of_nonneg ht.le, abs_zero]; positivity) N
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at h
  rw [Real.norm_of_nonneg (pow_nonneg ht.le N)]
  calc _ ≤ _ := h
    _ = M * N ! * (20 / (3 * r ^ 2)) ^ N * t ^ N := by
        rw [mul_assoc _ _ (t ^ N), ← mul_pow]; congr 2; ring

/-- `t^{−1/2}e^{−11π²/(60t)} = O(t^N)` as `t → 0⁺`. -/
lemma n77_v2_expsmall (N : ℕ) :
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t)))
      =O[𝓝[>] 0] fun t : ℝ ↦ t ^ N := by
  have hπ := Real.pi_pos
  set a := 11 * π ^ 2 / 60
  have ha : 0 < a := by positivity
  refine IsBigO.of_bound ((N + 1)! / a ^ (N + 1))
    (Filter.mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun t ⟨ht, ht1⟩ ↦ ?_)
  have he : Real.exp (-(11 * π ^ 2) / (60 * t)) ≤ (N + 1)! * (t / a) ^ (N + 1) := by
    rw [show -(11 * π ^ 2) / (60 * t) = -(a / t) by simp only [a]; field_simp]
    exact exp_neg_div_le_factorial_mul_pow ha ht (N + 1)
  have hr : t ^ (-(1 / 2 : ℝ)) ≤ t⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  change ‖t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t))‖ ≤
    ((N + 1)! / a ^ (N + 1)) * ‖t ^ N‖
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (pow_nonneg ht.le N)]
  calc t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t))
      ≤ t⁻¹ * ((N + 1)! * (t / a) ^ (N + 1)) :=
        mul_le_mul hr he (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [div_pow, pow_succ]; field_simp

lemma n77_v2_tendsto_half : Tendsto (fun s : ℝ ↦ s / 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_⟩
  · have := ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · change 0 < s / 2; positivity

lemma n77_v2_half_pow (N : ℕ) : (fun s : ℝ ↦ (s / 2) ^ N) =O[𝓝[>] 0] fun s : ℝ ↦ s ^ N := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ ?_)
  rw [div_pow, norm_div, norm_pow, norm_pow, Real.norm_ofNat, one_mul]
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

lemma n77_v2_sum_half (j : Fin 2) (N : ℕ) (s : ℝ) :
    ∑ m ∈ Finset.range N, 2 ^ m * (n77_v2_b j m : ℂ) * ((s / 2 : ℝ) : ℂ) ^ m =
      ∑ m ∈ Finset.range N, (n77_v2_b j m : ℂ) * (s : ℂ) ^ m := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  rw [div_pow]
  field_simp

/-- **v283 Lemma P395 (2)**: for every `N ≥ 0`, as real `s → 0⁺`,
`2e^{s/120}φ₀(−e^{−s}) = Σ_{m<N} b_{0,m}s^m + O(s^N)` and
`−2e^{49s/120}φ₁(−e^{−s}) = Σ_{m<N} b_{1,m}s^m + O(s^N)`, with
`b_{j,m} = −30^m/(m!(2m + 1))·Σ_{a=1}^{59} χ_j(a)B_{2m+1}(a/60)` (`n77_v2_b`).

Scope: `φ₀`, `φ₁` are `N6.n6_c101_phi0`, `N6.n6_c101_phi1`. Not proved by the text's 2D
Euler–Maclaurin argument, but from Lemma P398 (3) at `t = s/2`
(`2e^{t/60}φ₀(−e^{−2t})` and `−2e^{49t/60}φ₁(−e^{−2t})` are the kernel integrals up to
`O(t^{−1/2}e^{−11π²/(60t)})`), v24 Theorem 17 on `Re t > 0` (`N21.n21_Mk_eq`: the kernel integrals
are `B₀`, `B₁`) and Lemma P396 (1), (3) (the expansion of `B_j`).
[formalises: v283 Lemma P395 (2)] -/
theorem n77_v2_p395_two (N : ℕ) :
    (fun s : ℝ ↦ 2 * (cexp (s / 120) * n6_c101_phi0 (-cexp (-s))) -
        ∑ m ∈ Finset.range N, (n77_v2_b 0 m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ N) ∧
    (fun s : ℝ ↦ -2 * (cexp (49 * s / 120) * n6_c101_phi1 (-cexp (-s))) -
        ∑ m ∈ Finset.range N, (n77_v2_b 1 m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ N) := by
  have hT := n77_v2_tendsto_half
  have hE := ((n77_v2_expsmall N).comp_tendsto hT).trans (n77_v2_half_pow N)
  obtain ⟨P0, P1⟩ := n77_v1_p398_three
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_nhdsWithin_of_forall fun s hs ↦ hs
  constructor
  · have hA := (P0.comp_tendsto hT).trans hE
    have hB := ((n77_v2_Bc_real_isBigO 0 N).comp_tendsto hT).trans (n77_v2_half_pow N)
    refine (hB.sub hA).congr' (hev.mono fun s hs ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply]
    rw [(n77_v2_Mk_xt (by positivity : 0 < s / 2)).1, n77_v2_sum_half,
      show cexp (((s / 2 : ℝ) : ℂ) / 60) = cexp ((s : ℂ) / 120) by congr 1; push_cast; ring,
      show cexp (-(2 * ((s / 2 : ℝ) : ℂ))) = cexp (-(s : ℂ)) by congr 1; push_cast; ring]
    ring
  · have hA := (P1.comp_tendsto hT).trans hE
    have hB := ((n77_v2_Bc_real_isBigO 1 N).comp_tendsto hT).trans (n77_v2_half_pow N)
    refine (hB.sub hA).congr' (hev.mono fun s hs ↦ ?_) EventuallyEq.rfl
    simp only [Function.comp_apply]
    rw [(n77_v2_Mk_xt (by positivity : 0 < s / 2)).2, n77_v2_sum_half,
      show cexp (49 * ((s / 2 : ℝ) : ℂ) / 60) = cexp (49 * (s : ℂ) / 120) by
        congr 1; push_cast; ring,
      show cexp (-(2 * ((s / 2 : ℝ) : ℂ))) = cexp (-(s : ℂ)) by congr 1; push_cast; ring]
    ring

/-- **v283 Lemma P395**: (1) the corrected Andrews double sums for `ψ(q)φ₀(−q)`, `ψ(q)φ₁(−q)`
(`n77_v1_p395_one`), (2) the all-orders expansions of `2e^{s/120}φ₀(−e^{−s})` and
`−2e^{49s/120}φ₁(−e^{−s})` with the coefficients `b_{j,m}` (`n77_v2_p395_two`).

Scope: as in `n77_v1_p395_one` (`0 < |q| < 1`) and `n77_v2_p395_two` (part (2) via Lemmas
P396 and P398 and v24 Theorem 17, not via the 2D Euler–Maclaurin formula).
[formalises: v283 Lemma P395] -/
theorem n77_v2_p395 :
    (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      (∑' k : ℕ, q ^ (k * (k + 1) / 2)) * n6_c101_phi0 (-q) =
        ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1) ^ ((n : ℤ) + j) *
          q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * (1 + q ^ (6 * n + 3)) ∧
      (∑' k : ℕ, q ^ (k * (k + 1) / 2)) * n6_c101_phi1 (-q) =
        ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1) ^ ((n : ℤ) + j + 1) *
          q ^ (5 * (n : ℤ) ^ 2 + 4 * n + 1 - 3 * j ^ 2 - j) * (1 + q ^ (2 * n + 1))) ∧
    ∀ N : ℕ,
      (fun s : ℝ ↦ 2 * (cexp (s / 120) * n6_c101_phi0 (-cexp (-s))) -
        ∑ m ∈ Finset.range N, (n77_v2_b 0 m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ N) ∧
      (fun s : ℝ ↦ -2 * (cexp (49 * s / 120) * n6_c101_phi1 (-cexp (-s))) -
        ∑ m ∈ Finset.range N, (n77_v2_b 1 m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0] (fun s : ℝ ↦ s ^ N) :=
  ⟨fun _ hq0 hq ↦ n77_v1_p395_one hq0 hq, n77_v2_p395_two⟩

end MockTheta.N77
