module

public import MockTheta.N75AThm199
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v191 Theorem 199: the asymptotic expansion of `Ψ(ζe^{−t})` in powers of `t`

`S_J(t) = 1 − Σ_{j<NJ} (−1)^j q^{j+1}(−q; q)_j` at `q = ζe^{−t}` is an entire function of `t`
(`n75_f`); its Taylor coefficients are those of `cauchyPowerSeries`. With `ψ_k` the coefficient
of `t^k` of `S_{k+1}`: `S_{n+1}(t) = Σ_{k≤n} ψ_k t^k + O(t^{n+1})` (the coefficients of `S_J` up
to `t^n` do not depend on `J ≥ n + 1`, by Lemma P174 (b) of v180 and the uniqueness of finite
expansions `QSeries.Analytic.apu_coeff_eq`), and `Ψ(ζe^{−t}) = Σ_{k≤n} ψ_k t^k + O(t^{n+1})`.
-/

@[expose] public section

open Filter Topology Finset Complex Asymptotics QSeries.Analytic

noncomputable section

namespace MockTheta.N75

open MockTheta.N55

/-- `S_L` as a function of complex `u`: `u ↦ S_L(ζe^{−u})`. -/
def n75_f (ζ : ℂ) (L : ℕ) (u : ℂ) : ℂ := n75_S (ζ * cexp (-u)) L

lemma n75_f_diff (ζ : ℂ) (L : ℕ) : Differentiable ℂ (n75_f ζ L) := by
  unfold n75_f n75_S qPochhammer
  fun_prop

/-- The Taylor coefficients of `S_L` at `0`. -/
def n75_coef (ζ : ℂ) (L k : ℕ) : ℂ := (cauchyPowerSeries (n75_f ζ L) 0 1).coeff k

/-- `ψ_k`, the coefficient of `t^k` of `S_{k+1}` (`L = N(k + 1)`, `N = 2M`). -/
def n75_psi (ζ : ℂ) (M k : ℕ) : ℂ := n75_coef ζ (2 * M * (k + 1)) k

lemma n75_f_taylor (ζ : ℂ) (L n : ℕ) :
    (fun t : ℝ ↦ n75_f ζ L t - ∑ k ∈ range n, n75_coef ζ L k * (t : ℂ) ^ k) =O[𝓝[>] 0]
      fun t : ℝ ↦ t ^ n := by
  have h := ((n75_f_diff ζ L).hasFPowerSeriesOnBall 0 one_pos).hasFPowerSeriesAt
    |>.isBigO_sub_partialSum_pow n
  have h2 : (fun y : ℂ ↦ n75_f ζ L y - ∑ k ∈ range n, n75_coef ζ L k * y ^ k) =O[𝓝 0]
      fun y : ℂ ↦ ‖y‖ ^ n := by
    refine h.congr_left fun y ↦ ?_
    simp only [zero_add, FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, n75_coef]
    congr 1
    exact sum_congr rfl fun k _ ↦ mul_comm _ _
  have hc0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using continuous_ofReal.tendsto 0
  have hc := hc0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (h2.comp_tendsto hc).trans (isBigO_iff.2 ⟨1, Eventually.of_forall fun t ↦ ?_⟩)
  simp [norm_pow]

/-- Explicit constants from a `O(t^n)` at `0⁺`. -/
lemma n75_explicit {F : ℝ → ℂ} {n : ℕ} (h : F =O[𝓝[>] 0] fun t : ℝ ↦ t ^ n) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ → ‖F x‖ ≤ C * x ^ n := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hc
  refine ⟨c, u, hu, fun x hx hxu ↦ ?_⟩
  have h1 : ‖F x‖ ≤ c * ‖x ^ n‖ := hsub ⟨hx, hxu⟩
  rwa [norm_pow, Real.norm_of_nonneg hx.le] at h1

/-- Lemma P174 (b) of v180 gives `S_{L'} − S_L = O(t^{n+1})` for `L = N(n + 1) ≤ L'`. -/
lemma n75_f_diff_bound {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (n K : ℕ) :
    (fun t : ℝ ↦ n75_f ζ (2 * M * (n + 1) + K) t - n75_f ζ (2 * M * (n + 1)) t) =O[𝓝[>] 0]
      fun t : ℝ ↦ t ^ (n + 1) := by
  set L := 2 * M * (n + 1)
  set B : ℝ := ∑ i ∈ range K, 2 ^ (L + i) * ((L + i : ℕ) : ℝ) ^ ((L + i + M) / (2 * M))
  refine isBigO_iff.2 ⟨B, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have hN : 0 < 2 * M := by omega
  have hq1 : ‖ζ * cexp (-(t : ℂ))‖ ≤ 1 := by
    rw [n75_ps_norm_q hN hζ]; exact Real.exp_le_one_iff.2 (by linarith [ht.1])
  rw [Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  simp only [n75_f, n75_S, sum_range_add]
  rw [show ∀ a b : ℂ, 1 - (a + b) - (1 - a) = -b by intros; ring, norm_neg, mul_comm B,
    mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hP := n55d_negPoch_le_t hζ hM ht.1 (L + i)
  have hν : n + 1 ≤ (L + i + M) / (2 * M) := by
    rw [Nat.le_div_iff_mul_le hN]
    simp only [L]
    nlinarith
  have ht1 : t ^ ((L + i + M) / (2 * M)) ≤ t ^ (n + 1) :=
    pow_le_pow_of_le_one ht.1.le ht.2.le hν
  calc ‖ζ * cexp (-(t : ℂ))‖ ^ (L + i + 1) * ‖qPochhammer (-(ζ * cexp (-(t : ℂ))))
        (ζ * cexp (-(t : ℂ))) (L + i)‖
      ≤ 1 * (2 ^ (L + i) * ((L + i : ℕ) : ℝ) ^ ((L + i + M) / (2 * M)) *
          t ^ ((L + i + M) / (2 * M))) := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hq1
    _ ≤ t ^ (n + 1) * (2 ^ (L + i) * ((L + i : ℕ) : ℝ) ^ ((L + i + M) / (2 * M))) := by
        rw [one_mul, mul_comm]
        gcongr

/-- The coefficients of `S_{N(n+1)}` up to `t^n` are the `ψ_k`. -/
lemma n75_coef_eq {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (n k : ℕ)
    (hk : k ≤ n) : n75_coef ζ (2 * M * (n + 1)) k = n75_psi ζ M k := by
  obtain ⟨K, hK⟩ : ∃ K, 2 * M * (n + 1) = 2 * M * (k + 1) + K :=
    ⟨2 * M * (n + 1) - 2 * M * (k + 1), by
      have : 2 * M * (k + 1) ≤ 2 * M * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      omega⟩
  have hA := n75_f_taylor ζ (2 * M * (n + 1)) (k + 1)
  have hB := (n75_f_diff_bound hζ hM k K).add (n75_f_taylor ζ (2 * M * (k + 1)) (k + 1))
  rw [← hK] at hB
  obtain ⟨C, x₁, hx₁, hC⟩ := n75_explicit hA
  obtain ⟨C', x₁', hx₁', hC'⟩ := n75_explicit hB
  have := apu_coeff_eq (F := fun t : ℝ ↦ n75_f ζ (2 * M * (n + 1)) t) (L := k + 1) (L' := k + 1)
    (n := k + 1) le_rfl le_rfl one_ne_zero hx₁ hx₁'
    (fun x hx hxx ↦ by simpa using hC x hx hxx) (fun x hx hxx ↦ by
      have := hC' x hx hxx
      simp only [one_mul]
      convert this using 2
      ring) k (by omega)
  exact this

/-- The expansion of Theorem 199: for every `n`, `S_{n+1}(t) = Σ_{k≤n} ψ_k t^k + O(t^{n+1})`
and `Ψ(ζe^{−t}) = Σ_{k≤n} ψ_k t^k + O(t^{n+1})` as `t → 0+`. -/
theorem n75_thm199_expansion {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (n : ℕ) :
    (fun t : ℝ ↦ n75_S (ζ * cexp (-t)) (2 * M * (n + 1)) -
        ∑ k ∈ range (n + 1), n75_psi ζ M k * (t : ℂ) ^ k) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (n + 1)) ∧
    (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t)) - ∑ k ∈ range (n + 1), n75_psi ζ M k * (t : ℂ) ^ k)
      =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (n + 1)) := by
  have hA : (fun t : ℝ ↦ n75_S (ζ * cexp (-t)) (2 * M * (n + 1)) -
      ∑ k ∈ range (n + 1), n75_psi ζ M k * (t : ℂ) ^ k) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (n + 1)) := by
    refine (n75_f_taylor ζ (2 * M * (n + 1)) (n + 1)).congr_left fun t ↦ ?_
    simp only [n75_f]
    congr 1
    exact sum_congr rfl fun k hk ↦ by
      rw [n75_coef_eq hζ hM n k (by simpa [Nat.lt_succ_iff] using hk)]
  refine ⟨hA, ?_⟩
  -- `Ψ − S_{n+2} = O(t^{n+3/2})`
  obtain ⟨C, hC⟩ := n75_thm199_tail hζ hM (n + 2)
  have h1 : (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t)) - n75_S (ζ * cexp (-t)) (2 * M * (n + 2)))
      =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (n + 1)) := by
    refine isBigO_iff.2 ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    refine (hC t ht.1 ht.2.le).trans ?_
    rw [Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC t ht.1 ht.2.le)
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos ht.1 _)
    gcongr
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le ?_
    push_cast
    linarith
  have h2 := n75_f_diff_bound hζ hM n (2 * M)
  rw [show 2 * M * (n + 1) + 2 * M = 2 * M * (n + 2) by ring] at h2
  refine ((h1.add h2).add hA).congr_left fun t ↦ ?_
  simp only [n75_f]
  ring

/-- **Theorem 199** (v191): let `ζ` be a primitive root of unity of even order `N = 2M` and
`q = ζe^{−t}`. For every `J ≥ 1`, `Ψ(ζe^{−t}) = 1 − Σ_{j<NJ} (−1)^j q^{j+1}(−q)_j + O(t^{J−1/2})`.
Hence `lim_{t→0+} Ψ(ζe^{−t}) = 1 − Σ_{j<M} (−1)^j ζ^{j+1}P(j) = 2·Σ_{i<M} (−1)^i P(i)`,
`P(i) = (−ζ; ζ)_i`, and `Ψ(ζe^{−t})` has an asymptotic expansion in powers of `t` to every
order, whose coefficient of `t^n` is that of the finite sum `S_{n+1}` (`J = n + 1`).

Scope: `Ψ = n75_Psi = Σ_m a_m` over `ℂ`; the `O` of the first statement has an explicit `C`
(depending on `M`, `J`) for `0 < t ≤ 1` and holds for every `J ≥ 0`; the expansion is stated as
`∃ ψ, ∀ n`, `S_{n+1}(t) − Σ_{k≤n} ψ_k t^k` and `Ψ(ζe^{−t}) − Σ_{k≤n} ψ_k t^k` are
`O(t^{n+1})` as `t → 0+` (so `ψ_k` are the Taylor coefficients of `S_{n+1}` up to `t^n`).
Lemma P181 (a) of v185 is used in an analytic form proved here
(`QSeries.Analytic.falseTheta_eq_dual`), not in the formal form of `RK.lemmaP181_whole`.
[formalises: v191 Theorem 199] -/
theorem n75_thm199 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_Psi (ζ * cexp (-t)) - (1 - ∑ j ∈ range (2 * M * J),
        (-1) ^ j * (ζ * cexp (-t)) ^ (j + 1) * qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j)‖
        ≤ C * t ^ ((J : ℝ) - 1 / 2)) ∧
    Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
      (𝓝 (2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i)) ∧
    1 - ∑ j ∈ range M, (-1) ^ j * ζ ^ (j + 1) * qPochhammer (-ζ) ζ j =
      2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i ∧
    ∃ ψ : ℕ → ℂ, ∀ n : ℕ,
      (fun t : ℝ ↦ n75_S (ζ * cexp (-t)) (2 * M * (n + 1)) -
        ∑ k ∈ range (n + 1), ψ k * (t : ℂ) ^ k) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (n + 1)) ∧
      (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t)) - ∑ k ∈ range (n + 1), ψ k * (t : ℂ) ^ k)
        =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (n + 1)) :=
  ⟨fun J ↦ n75_thm199_tail hζ hM J, n75_thm199_limit hζ hM, (n75_S_zeta hζ hM).2,
    ⟨n75_psi ζ M, n75_thm199_expansion hζ hM⟩⟩

end MockTheta.N75
