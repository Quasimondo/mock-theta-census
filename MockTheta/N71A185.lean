module

public import MockTheta.LemmaP185
public import MockTheta.N71Defs
import Mathlib.Tactic

/-!
# v217 Lemma P267 (a) for Lemma P185 (b) of v189: the product `(z; Q)_∞` in the sector `𝒮_Λ`

The proof of `MockTheta/LemmaP185.lean` with the sector `𝒮_Λ = n71_Sec Λ` in the place of
`𝒮 = 𝒮_{√15}`. The sector enters only through `|y| ≤ M·Re y` and
`|y² + c| ≥ (|y|² + c)/M` for `c ≥ 0`, `M = (1 + Λ²)^{1/2}` (`n71_a_M`; `M = 4` for `Λ = √15`);
the constants `16/3` of Lemma P185 (b) become `M²/3 = (1 + Λ²)/3`. The definitions (`rr`, `aR`,
`Rrem`, `Gp`, `Fp`, …) and the lemmas that do not use the sector are those of v189.
-/

@[expose] public section

open Complex Set Filter Topology

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-- `M = (1 + Λ²)^{1/2}`: `|y| ≤ M·Re y` on `𝒮_Λ`. -/
abbrev n71_a_M (Λ : ℝ) : ℝ := √(1 + Λ ^ 2)

variable {Λ : ℝ}

lemma n71_a_M_sq : n71_a_M Λ ^ 2 = 1 + Λ ^ 2 := Real.sq_sqrt (by positivity)

lemma n71_a_one_le_M : 1 ≤ n71_a_M Λ :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Λ])

lemma n71_a_M_pos : 0 < n71_a_M Λ := lt_of_lt_of_le one_pos n71_a_one_le_M

lemma n71_a_Sec_nonneg {y : ℂ} (hy : y ∈ n71_Sec Λ) : 0 ≤ Λ := by
  by_contra h; push Not at h
  have := hy.2; have := abs_nonneg y.im; nlinarith [hy.1]

lemma n71_a_Sec_im_sq {y : ℂ} (hy : y ∈ n71_Sec Λ) : y.im ^ 2 ≤ Λ ^ 2 * y.re ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hy.2 2
  rwa [sq_abs, mul_pow] at h

lemma n71_a_Sec_smul {y : ℂ} (hy : y ∈ n71_Sec Λ) {c : ℝ} (hc : 0 < c) :
    (c : ℂ) * y ∈ n71_Sec Λ := by
  refine ⟨by simpa using mul_pos hc hy.1, ?_⟩
  simp only [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_pos hc]
  nlinarith [hy.2]

lemma n71_a_norm_le_M_re {y : ℂ} (hy : y ∈ n71_Sec Λ) : ‖y‖ ≤ n71_a_M Λ * y.re := by
  have h := n71_a_Sec_im_sq hy
  have hM := n71_a_M_pos (Λ := Λ)
  have hre := hy.1
  rw [← Real.sqrt_sq (norm_nonneg y), Complex.sq_norm, Complex.normSq_apply,
    Real.sqrt_le_left (by positivity)]
  rw [mul_pow, n71_a_M_sq]
  nlinarith

/-- `‖y² + c‖ ≥ (‖y‖² + c)/M` in the sector `𝒮_Λ`, `c ≥ 0`. -/
lemma n71_a_norm_sq_add_ge {y : ℂ} (hy : y ∈ n71_Sec Λ) {c : ℝ} (hc : 0 ≤ c) :
    (‖y‖ ^ 2 + c) / n71_a_M Λ ≤ ‖y ^ 2 + c‖ := by
  have h := n71_a_Sec_im_sq hy
  have hM := n71_a_M_pos (Λ := Λ)
  have hM2 := n71_a_M_sq (Λ := Λ)
  have e1 : (y ^ 2 + c).re = y.re ^ 2 - y.im ^ 2 + c := by simp [sq]
  have e2 : (y ^ 2 + c).im = 2 * y.re * y.im := by simp [sq]; ring
  rw [div_le_iff₀ hM]
  have hn : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖y ^ 2 + c‖ ^ 2 = (y.re ^ 2 - y.im ^ 2 + c) ^ 2 + (2 * y.re * y.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]; ring
  have h0 : 0 ≤ ‖y‖ ^ 2 + c := by positivity
  refine (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hn2, hM2, hn]
  nlinarith [mul_nonneg hc (sub_nonneg.2 h), mul_nonneg (sq_nonneg Λ)
    (sq_nonneg (y.re ^ 2 + y.im ^ 2 - c))]

lemma n71_a_norm_rr_le {y : ℂ} (hy : y ∈ n71_Sec Λ) : ‖rr y‖ ≤ n71_a_M Λ * ‖y‖ / 12 := by
  set M := n71_a_M Λ
  have hM : 0 < M := n71_a_M_pos
  have hb : ∀ n : ℕ, ‖2 * y / (y ^ 2 + (cn n : ℂ))‖ ≤ 2 * M * ‖y‖ * (1 / cn n) := by
    intro n
    have h1 := n71_a_norm_sq_add_ge hy (cn_pos n).le
    have hc := cn_pos n
    have h2 : cn n / M ≤ ‖y ^ 2 + (cn n : ℂ)‖ :=
      le_trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖y‖]) hM.le) h1
    have h3 : 0 < cn n / M := by positivity
    rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ (by linarith)]
    calc 2 * ‖y‖ = 2 * M * ‖y‖ * (1 / cn n) * (cn n / M) := by field_simp
      _ ≤ 2 * M * ‖y‖ * (1 / cn n) * ‖y ^ 2 + (cn n : ℂ)‖ := by gcongr
  have := (hasSum_rr hy.1).norm_le_of_bounded (hasSum_inv_cn.mul_left (2 * M * ‖y‖)) hb
  linarith

lemma n71_a_ym_Sec {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (m : ℕ) : ym τ m ∈ n71_Sec Λ := by
  rw [ym_eq]; exact n71_a_Sec_smul hτ (by positivity)

lemma n71_a_sq_add_ne {y : ℂ} (hy : y ∈ n71_Sec Λ) (n : ℕ) : y ^ 2 + (cn n : ℂ) ≠ 0 := by
  intro h0
  have := n71_a_norm_sq_add_ge hy (cn_pos n).le
  rw [h0, norm_zero] at this
  have := cn_pos n
  have : 0 < (‖y‖ ^ 2 + cn n) / n71_a_M Λ := div_pos (by positivity) n71_a_M_pos
  linarith

lemma n71_a_hasSum_aR {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ 4 * τ / (ym τ m ^ 2 + (cn n : ℂ))) (aR τ m) := by
  unfold aR
  have := (hasSum_rr (n71_a_ym_Sec hτ m).1).div_const ((m : ℂ) + 1)
  convert this using 1
  funext n
  have h1 : (m : ℂ) + 1 ≠ 0 := V210.succ_ne m
  have h2 := n71_a_sq_add_ne (n71_a_ym_Sec hτ m) n
  rw [div_div, ym]
  rw [ym] at h2
  field_simp
  ring

lemma n71_a_norm_aR_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (m : ℕ) :
    ‖aR τ m‖ ≤ n71_a_M Λ * ‖τ‖ / 6 := by
  rw [aR, norm_div]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [h1, div_le_iff₀ (by positivity)]
  have := n71_a_norm_rr_le (n71_a_ym_Sec hτ m)
  rw [norm_ym] at this
  linarith

lemma n71_a_norm_aR_sub_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (m : ℕ) :
    ‖aR τ m - aR τ (m + 1)‖ ≤ 4 * n71_a_M Λ ^ 2 * ‖τ‖ * ∑' n, eT τ m n := by
  set M := n71_a_M Λ
  have hM : 0 < M := n71_a_M_pos
  have hs := (n71_a_hasSum_aR hτ m).sub (n71_a_hasSum_aR hτ (m + 1))
  refine hs.norm_le_of_bounded ((summable_eT τ m).hasSum.mul_left (4 * M ^ 2 * ‖τ‖))
    fun n ↦ ?_
  have hA := n71_a_norm_sq_add_ge (n71_a_ym_Sec hτ m) (cn_pos n).le
  have hB := n71_a_norm_sq_add_ge (n71_a_ym_Sec hτ (m + 1)) (cn_pos n).le
  rw [norm_ym] at hA hB
  have hDA : Dmn τ m n / M ≤ ‖ym τ m ^ 2 + (cn n : ℂ)‖ := by
    refine le_trans (le_of_eq ?_) hA; unfold Dmn; ring
  have hDB : Dmn τ (m + 1) n / M ≤ ‖ym τ (m + 1) ^ 2 + (cn n : ℂ)‖ := by
    refine le_trans (le_of_eq ?_) hB; unfold Dmn; push_cast; ring
  have pA := Dmn_pos τ m n
  have pB := Dmn_pos τ (m + 1) n
  have nA := n71_a_sq_add_ne (n71_a_ym_Sec hτ m) n
  have nB := n71_a_sq_add_ne (n71_a_ym_Sec hτ (m + 1)) n
  have e : 4 * τ / (ym τ m ^ 2 + (cn n : ℂ)) - 4 * τ / (ym τ (m + 1) ^ 2 + (cn n : ℂ)) =
      4 * τ * (ym τ (m + 1) ^ 2 - ym τ m ^ 2) /
        ((ym τ m ^ 2 + (cn n : ℂ)) * (ym τ (m + 1) ^ 2 + (cn n : ℂ))) := by
    field_simp; ring
  have hd : ‖ym τ (m + 1) ^ 2 - ym τ m ^ 2‖ = Dmn τ (m + 1) n - Dmn τ m n := by
    have : ym τ (m + 1) ^ 2 - ym τ m ^ 2 = ((4 * (2 * (m : ℝ) + 3) : ℝ) : ℂ) * τ ^ 2 := by
      simp only [ym]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    unfold Dmn; push_cast; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, hd, Complex.norm_ofNat]
  unfold eT
  have qA := norm_pos_iff.2 nA
  have qB := norm_pos_iff.2 nB
  rw [div_le_iff₀ (mul_pos qA qB)]
  have hmono := Dmn_mono τ m n
  have he := eT_nonneg τ m n
  unfold eT at he
  have h64 : 0 ≤ 4 * M ^ 2 * ‖τ‖ * (1 / Dmn τ m n - 1 / Dmn τ (m + 1) n) := by positivity
  have hprod : Dmn τ m n / M * (Dmn τ (m + 1) n / M) ≤
      ‖ym τ m ^ 2 + (cn n : ℂ)‖ * ‖ym τ (m + 1) ^ 2 + (cn n : ℂ)‖ :=
    mul_le_mul hDA hDB (by positivity) qA.le
  have heq : 4 * ‖τ‖ * (Dmn τ (m + 1) n - Dmn τ m n) = 4 * M ^ 2 * ‖τ‖ *
      (1 / Dmn τ m n - 1 / Dmn τ (m + 1) n) * (Dmn τ m n / M * (Dmn τ (m + 1) n / M)) := by
    field_simp
  have hfin := mul_le_mul_of_nonneg_left hprod h64
  rw [heq]
  linarith

lemma n71_a_summable_aR_sub {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    Summable fun m ↦ ‖aR τ m - aR τ (m + 1)‖ := by
  refine summable_of_sum_range_le (c := 4 * n71_a_M Λ ^ 2 * ‖τ‖ / 24)
    (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  calc ∑ m ∈ Finset.range M, ‖aR τ m - aR τ (m + 1)‖
      ≤ ∑ m ∈ Finset.range M, 4 * n71_a_M Λ ^ 2 * ‖τ‖ * ∑' n, eT τ m n :=
        Finset.sum_le_sum fun m _ ↦ n71_a_norm_aR_sub_le hτ m
    _ = 4 * n71_a_M Λ ^ 2 * ‖τ‖ * ∑ m ∈ Finset.range M, ∑' n, eT τ m n := by
        rw [Finset.mul_sum]
    _ ≤ 4 * n71_a_M Λ ^ 2 * ‖τ‖ * (1 / 24) := by gcongr; exact sum_range_eT_le τ M
    _ = _ := by ring

lemma n71_a_tsum_aR_sub_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    ∑' m, ‖aR τ m - aR τ (m + 1)‖ ≤ n71_a_M Λ ^ 2 * ‖τ‖ / 6 := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  calc ∑ m ∈ Finset.range M, ‖aR τ m - aR τ (m + 1)‖
      ≤ ∑ m ∈ Finset.range M, 4 * n71_a_M Λ ^ 2 * ‖τ‖ * ∑' n, eT τ m n :=
        Finset.sum_le_sum fun m _ ↦ n71_a_norm_aR_sub_le hτ m
    _ = 4 * n71_a_M Λ ^ 2 * ‖τ‖ * ∑ m ∈ Finset.range M, ∑' n, eT τ m n := by
        rw [Finset.mul_sum]
    _ ≤ 4 * n71_a_M Λ ^ 2 * ‖τ‖ * (1 / 24) := by gcongr; exact sum_range_eT_le τ M
    _ = _ := by ring

lemma n71_a_summable_Rrem_norm {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Summable fun m ↦ ‖Zs z (m + 1) * (aR τ m - aR τ (m + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((n71_a_summable_aR_sub hτ).mul_left (2 / ‖1 - z‖))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_Zs_le hz hz1 _) (norm_nonneg _)

lemma n71_a_norm_Rrem_le {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ‖Rrem z τ‖ ≤ n71_a_M Λ ^ 2 * ‖τ‖ / (3 * ‖1 - z‖) := by
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  calc ‖Rrem z τ‖ ≤ ∑' m, ‖Zs z (m + 1) * (aR τ m - aR τ (m + 1))‖ :=
        norm_tsum_le_tsum_norm (n71_a_summable_Rrem_norm hτ hz hz1)
    _ ≤ ∑' m, 2 / ‖1 - z‖ * ‖aR τ m - aR τ (m + 1)‖ :=
        (n71_a_summable_Rrem_norm hτ hz hz1).tsum_le_tsum (fun m ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_Zs_le hz hz1 _) (norm_nonneg _))
          ((n71_a_summable_aR_sub hτ).mul_left _)
    _ = 2 / ‖1 - z‖ * ∑' m, ‖aR τ m - aR τ (m + 1)‖ := tsum_mul_left
    _ ≤ 2 / ‖1 - z‖ * (n71_a_M Λ ^ 2 * ‖τ‖ / 6) := by gcongr; exact n71_a_tsum_aR_sub_le hτ
    _ = _ := by field_simp; ring

/-- `a_m → 0`. -/
lemma n71_a_tendsto_aR {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) : Tendsto (aR τ) atTop (𝓝 0) := by
  set t := τ.re
  have ht : 0 < t := hτ.1
  have hq : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hτ0 : 0 < ‖τ‖ := norm_pos_iff.2 fun h ↦ by simp [h, t] at ht
  set K := 1 / (1 - Real.exp (-(2 * t))) + 1 / (2 * ‖τ‖) + 1 / 2 with hK
  have hb : ∀ m : ℕ, ‖aR τ m‖ ≤ K / ((m : ℝ) + 1) := by
    intro m
    have hy := n71_a_ym_Sec hτ m
    have hre : (ym τ m).re = 2 * ((m : ℝ) + 1) * t := by simp [ym, t]
    have h1 : ‖1 / (1 - cexp (-ym τ m))‖ ≤ 1 / (1 - Real.exp (-(2 * t))) := by
      have he : ‖cexp (-ym τ m)‖ ≤ Real.exp (-(2 * t)) := by
        rw [Complex.norm_exp, neg_re, hre]
        exact Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : 1 - Real.exp (-(2 * t)) ≤ ‖1 - cexp (-ym τ m)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (cexp (-ym τ m)); rw [norm_one] at this; linarith
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) h2
    have h3 : ‖1 / ym τ m‖ ≤ 1 / (2 * ‖τ‖) := by
      rw [norm_div, norm_one, norm_ym]
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h4 : ‖rr (ym τ m)‖ ≤ K := by
      unfold rr
      calc ‖1 / (1 - cexp (-ym τ m)) - 1 / ym τ m - 1 / 2‖
          ≤ ‖1 / (1 - cexp (-ym τ m))‖ + ‖1 / ym τ m‖ + ‖(1 : ℂ) / 2‖ := by
            refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
        _ ≤ K := by
            have : ‖(1 : ℂ) / 2‖ = 1 / 2 := by simp
            rw [this, hK]; linarith
    rw [aR, norm_div]
    have : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast; rfl
    rw [this]; gcongr
  refine squeeze_zero_norm hb ?_
  have := (tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun m ↦ ?_
  simp

/-- The partial sums of `Σ z^m·r(2mτ)/m` converge to `R(z, τ)` for `|z| ≤ 1`, `z ≠ 1`. -/
lemma n71_a_tendsto_Rrem {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, z ^ (m + 1) * aR τ m) atTop (𝓝 (Rrem z τ)) := by
  simp_rw [abel_sum]
  rw [← zero_add (Rrem z τ)]
  refine Tendsto.add ?_
    (Summable.of_norm (n71_a_summable_Rrem_norm hτ hz hz1)).hasSum.tendsto_sum_nat
  refine squeeze_zero_norm (a := fun N ↦ 2 / ‖1 - z‖ * ‖aR τ N‖) (fun N ↦ ?_) ?_
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_Zs_le hz hz1 N) (norm_nonneg _)
  · simpa using (n71_a_tendsto_aR hτ).norm.const_mul (2 / ‖1 - z‖)

/-- For `|z| < 1` the series converges absolutely, with sum `R(z, τ)`. -/
lemma n71_a_hasSum_Rrem {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m ↦ z ^ (m + 1) * aR τ m) (Rrem z τ) := by
  have hs : Summable fun m ↦ z ^ (m + 1) * aR τ m := by
    refine Summable.of_norm_bounded (g := fun m ↦ n71_a_M Λ * ‖τ‖ / 6 * ‖z‖ ^ (m + 1)) ?_
      fun m ↦ ?_
    · exact ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z‖).mul_left
        (n71_a_M Λ * ‖τ‖ / 6) |>.congr fun m ↦ by ring
    · rw [norm_mul, norm_pow, mul_comm]; gcongr; exact n71_a_norm_aR_le hτ m
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (n71_a_tendsto_Rrem hτ hz.le hz1)
  rw [← this]; exact hs.hasSum

/-- `|R(z, τ)| ≤ M²/3` for `|z| ≤ e^{−t/2}`. -/
lemma n71_a_norm_Rrem_le_const {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (-(τ.re / 2))) : ‖Rrem z τ‖ ≤ n71_a_M Λ ^ 2 / 3 := by
  set t := τ.re
  have ht : 0 < t := hτ.1
  set q := Real.exp (-(t / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hz1 : ‖z‖ < 1 := hz.trans_lt hq1
  have hg : HasSum (fun m : ℕ ↦ n71_a_M Λ * ‖τ‖ / 6 * q ^ (m + 1))
      (n71_a_M Λ * ‖τ‖ / 6 * (q / (1 - q))) := by
    have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    rw [← div_eq_mul_inv] at this
    exact (this.congr_fun fun m ↦ by ring).mul_left _ |>.congr_fun fun m ↦ rfl
  have hle := (n71_a_hasSum_Rrem hτ hz1).norm_le_of_bounded hg fun m ↦ by
    rw [norm_mul, norm_pow, mul_comm]
    have hzq : ‖z‖ ^ (m + 1) ≤ q ^ (m + 1) := by gcongr
    exact mul_le_mul (n71_a_norm_aR_le hτ m) hzq (by positivity)
      (by have := n71_a_M_pos (Λ := Λ); positivity)
  have hE : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hqE : q * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
  have hfrac : q / (1 - q) ≤ 2 / t := by
    rw [div_le_div_iff₀ (by linarith) ht]
    nlinarith
  have h4 := n71_a_norm_le_M_re hτ
  have hM := n71_a_M_pos (Λ := Λ)
  calc ‖Rrem z τ‖ ≤ n71_a_M Λ * ‖τ‖ / 6 * (q / (1 - q)) := hle
    _ ≤ n71_a_M Λ * (n71_a_M Λ * t) / 6 * (2 / t) := by
        gcongr
    _ = n71_a_M Λ ^ 2 / 3 := by field_simp; ring

lemma n71_a_logPoch_formula {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ < 1) :
    V210.logPoch z τ = V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; simp [h] at this
  have h1 := (V210.summable_Li2 hz).hasSum.div_const (2 * τ)
  have h2 := (V210.hasSum_log_succ hz).div_const 2
  have h3 := n71_a_hasSum_Rrem hτ hz
  have hs := (h1.add h2).add h3
  have key : HasSum (fun m : ℕ ↦ z ^ (m + 1) / (((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1))))
      (V210.Li2 z / (2 * τ) + -Complex.log (1 - z) / 2 + Rrem z τ) := by
    convert hs using 1
    · funext m
      have hm : (m : ℂ) + 1 ≠ 0 := V210.succ_ne m
      have hy := (n71_a_ym_Sec hτ m).1
      have hy0 : ym τ m ≠ 0 := fun h ↦ by rw [h] at hy; simp at hy
      have he := one_sub_exp_ne hy
      have hQ : cexp (-2 * τ) ^ (m + 1) = cexp (-ym τ m) := by
        rw [← Complex.exp_nat_mul]; congr 1; simp only [ym]; push_cast; ring
      rw [hQ, aR, rr]
      rw [ym] at hy0 he ⊢
      field_simp
      ring
    · rfl
  rw [V210.logPoch, key.tsum_eq]; ring

lemma n71_a_hasProd_Fp {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (Fp z τ) := by
  have hQ := V210.norm_q_lt hτ.1
  have hzQ : ‖z * cexp (-2 * τ)‖ < 1 := by
    rw [norm_mul]; calc ‖z‖ * ‖cexp (-2 * τ)‖ ≤ 1 * ‖cexp (-2 * τ)‖ := by gcongr
      _ < 1 := by rwa [one_mul]
  have ht := V210.hasProd_poch hzQ hτ.1
  set f : ℕ → ℂ := fun k ↦ 1 - z * cexp (-2 * τ) ^ k
  have hg : HasProd (fun k : ℕ ↦ if k = 0 then 1 - z else 1) (1 - z) := hasProd_ite_eq 0 _
  have hh : HasProd (fun k : ℕ ↦ if k = 0 then 1 else f k)
      (cexp (-V210.logPoch (z * cexp (-2 * τ)) τ)) := by
    rw [← Function.Injective.hasProd_iff Nat.succ_injective]
    · convert ht using 1
      funext k
      simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte, f, pow_succ]
      ring
    · intro x hx
      have : x = 0 := by
        by_contra h; exact hx ⟨x - 1, by simp only [Nat.succ_eq_add_one]; omega⟩
      simp [this]
  rw [Fp]
  convert hg.mul hh using 1
  funext k
  rcases k with _ | k <;> simp [f]

lemma n71_a_hasProd_lt {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (Gp z τ) := by
  rw [Gp, ← n71_a_logPoch_formula hτ hz]; exact V210.hasProd_poch hz hτ.1

lemma n71_a_continuousOn_Fp {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    ContinuousOn (fun z ↦ Fp z τ) (Metric.closedBall 0 1) := by
  have hQ : ‖cexp (-2 * τ)‖ < 1 := V210.norm_q_lt hτ.1
  have hL : ContinuousOn (fun z ↦ ∑' m, lpT (cexp (-2 * τ)) m z) (Metric.closedBall 0 1) := by
    have hc : ∀ m : ℕ, ContinuousOn (lpT (cexp (-2 * τ)) m) (Metric.closedBall 0 1) := by
      intro m
      have : Continuous fun z : ℂ ↦ (z * cexp (-2 * τ)) ^ (m + 1) := by fun_prop
      exact (this.div_const _).continuousOn
    have hu : Summable fun m : ℕ ↦ ‖cexp (-2 * τ)‖ ^ (m + 1) / (1 - ‖cexp (-2 * τ)‖) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left ‖cexp (-2 * τ)‖
        |>.div_const (1 - ‖cexp (-2 * τ)‖) |>.congr fun m ↦ by ring
    exact continuousOn_tsum hc hu fun m z hz ↦ norm_lpT_le hQ m (mem_closedBall_zero_iff.1 hz)
  have e : (fun z ↦ Fp z τ) = fun z ↦ (1 - z) * cexp (-∑' m, lpT (cexp (-2 * τ)) m z) := rfl
  rw [e]
  exact (continuousOn_const.sub continuousOn_id).mul hL.neg.cexp

lemma n71_a_continuousWithinAt_Rrem {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z₀ : ℂ} (h₀ : z₀ ∈ Dp) :
    ContinuousWithinAt (fun z ↦ Rrem z τ) Dp z₀ := by
  set ε := ‖1 - z₀‖ / 2
  have hε : 0 < ε := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h₀.2)); simp only [ε]; positivity
  set K : Set ℂ := {z | ‖z‖ ≤ 1 ∧ ε ≤ ‖1 - z‖}
  have hK : ContinuousOn (fun z ↦ Rrem z τ) K := by
    have e : (fun z ↦ Rrem z τ) = fun z ↦ ∑' m, Zs z (m + 1) * (aR τ m - aR τ (m + 1)) := rfl
    rw [e]
    refine continuousOn_tsum (u := fun m ↦ 2 / ε * ‖aR τ m - aR τ (m + 1)‖)
      (fun m ↦ ((continuous_Zs (m + 1)).mul continuous_const).continuousOn)
      ((n71_a_summable_aR_sub hτ).mul_left _) fun m z hz ↦ ?_
    have hz1 : z ≠ 1 := fun h ↦ by
      have := hz.2; rw [h, sub_self, norm_zero] at this; linarith
    rw [norm_mul]
    gcongr
    calc ‖Zs z (m + 1)‖ ≤ 2 / ‖1 - z‖ := norm_Zs_le hz.1 hz1 _
      _ ≤ 2 / ε := by gcongr; exact hz.2
  have hz₀K : z₀ ∈ K := ⟨h₀.1, by simp only [ε]; linarith [norm_nonneg (1 - z₀)]⟩
  refine (hK z₀ hz₀K).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Metric.ball z₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  rintro z ⟨hzb, hzD⟩
  refine ⟨hzD.1, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hzb
  have := norm_sub_norm_le (1 - z₀) (z - z₀)
  have e : 1 - z₀ - (z - z₀) = 1 - z := by ring
  rw [e] at this
  simp only [ε] at hzb ⊢; linarith

lemma n71_a_continuousWithinAt_Gp {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z₀ : ℂ} (h₀ : z₀ ∈ Dp) :
    ContinuousWithinAt (fun z ↦ Gp z τ) Dp z₀ := by
  have hDp : Dp ⊆ Metric.closedBall 0 1 := fun z hz ↦ mem_closedBall_zero_iff.2 hz.1
  have h1 : ContinuousWithinAt V210.Li2 Dp z₀ := (continuousOn_Li2.mono hDp) z₀ h₀
  have h2 : ContinuousWithinAt (fun z ↦ Complex.log (1 - z)) Dp z₀ :=
    ((continuousAt_const.sub continuousAt_id).clog (Dp_sub_slit h₀)).continuousWithinAt
  have h3 := n71_a_continuousWithinAt_Rrem hτ h₀
  simp only [Gp]
  exact (((h1.div_const _).sub (h2.div_const _)).add h3).neg.cexp

lemma n71_a_Fp_eq_Gp {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : z ∈ Dp) : Fp z τ = Gp z τ := by
  have heq : ∀ w : ℂ, ‖w‖ < 1 → Fp w τ = Gp w τ := fun w hw ↦
    (n71_a_hasProd_Fp hτ hw.le).unique (n71_a_hasProd_lt hτ hw)
  set p : ℝ → ℂ := fun s ↦ (s : ℂ) * z
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖p s‖ < 1 ∧ p s ∈ Dp := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have h1 : ‖p s‖ < 1 := by
      simp only [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      calc s * ‖z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz.1 hs.1.le
        _ < 1 := by linarith [hs.2]
    exact ⟨h1, h1.le, fun h ↦ by rw [h, norm_one] at h1; exact lt_irrefl _ h1⟩
  have hp : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝[Dp] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun s hs ↦ hs.2⟩
    have : Continuous p := by fun_prop
    have h := this.tendsto 1
    simp only [p, Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hF := ((n71_a_continuousOn_Fp hτ).mono (fun w (hw : w ∈ Dp) ↦ mem_closedBall_zero_iff.2 hw.1)
    z hz).tendsto.comp hp
  have hG := (n71_a_continuousWithinAt_Gp hτ hz).tendsto.comp hp
  refine tendsto_nhds_unique (hF.congr' ?_) hG
  exact hev.mono fun s hs ↦ heq _ hs.1

lemma n71_a_hasProd_Gp {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (Gp z τ) := by
  rw [← n71_a_Fp_eq_Gp hτ ⟨hz, hz1⟩]; exact n71_a_hasProd_Fp hτ hz

/-! ### Lemma P185 (b) in the sector `𝒮_Λ` -/

/-- **Lemma P185 (b)** of v189 in the sector `𝒮_Λ` (Lemma P267 (a) of v217, first half).

Scope: `τ ∈ 𝒮_Λ = n71_Sec Λ` for any real `Λ`, `Q = e^{−2τ}`; `R(z, τ)` (`Rrem`), `r` (`rr`),
`a_m` (`aR`) as in `V189.lemmaP185_b`, with the same four statements. The constants are explicit:
`|R| ≤ (1 + Λ²)/3` for `|z| ≤ e^{−t/2}` and `|R| ≤ ((1 + Λ²)/3)·|τ|/|1 − z|` for `|z| ≤ 1`,
`z ≠ 1` (`16/3` at `Λ = √15`).
[formalises: v217 Lemma P267 (a, for Lemma P185 part b)] -/
theorem n71_a_P185b {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) :
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun m ↦ z ^ (m + 1) * aR τ m) (Rrem z τ) ∧
      V210.logPoch z τ = V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      Tendsto (fun N ↦ ∑ m ∈ Finset.range N, z ^ (m + 1) * aR τ m) atTop (𝓝 (Rrem z τ)) ∧
      HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k)
        (cexp (-(V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ)))) ∧
    (∀ z : ℂ, ‖z‖ ≤ Real.exp (-(τ.re / 2)) → ‖Rrem z τ‖ ≤ (1 + Λ ^ 2) / 3) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖Rrem z τ‖ ≤ (1 + Λ ^ 2) / 3 * ‖τ‖ / ‖1 - z‖) := by
  have hM := n71_a_M_sq (Λ := Λ)
  refine ⟨fun _ hz ↦ ⟨n71_a_hasSum_Rrem hτ hz, n71_a_logPoch_formula hτ hz⟩,
    fun _ hz hz1 ↦ ⟨n71_a_tendsto_Rrem hτ hz hz1, n71_a_hasProd_Gp hτ hz hz1⟩,
    fun _ hz ↦ (n71_a_norm_Rrem_le_const hτ hz).trans_eq (by rw [hM]),
    fun z hz hz1 ↦ (n71_a_norm_Rrem_le hτ hz hz1).trans_eq (by rw [hM]; field_simp)⟩

end MockTheta.N71
