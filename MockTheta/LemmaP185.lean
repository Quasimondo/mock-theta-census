module

public import MockTheta.LemmaP238
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# v189: Lemma P185, the product `(z; Q)_∞` and its remainder in the sector

(a) `log 1/(z; Q)_∞ = Σ z^m/(m(1 − Q^m))` and the majorant `S(t, β)`. (b) For `τ` in the sector
`𝒮 = {t(1 + iσ) : |σ| ≤ √15}` and `Q = e^{−2τ}`:
`log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + R(z, τ)`, `R = Σ z^m·r(2mτ)/m`, with
`|R| ≤ 16/3` for `|z| ≤ e^{−t/2}` and `|R| ≤ (16/3)|τ|/|1 − z|` on the closed disc without `1`.

The proof avoids the analytic continuation of `r` used in the addendum: by partial fractions
`r(y) = Σ_n 2y/(y² + 4π²n²)` (v210), and in the sector `|y² + c| ≥ (|y|² + c)/4` for `c ≥ 0`;
then the variation `Σ_m |a_m − a_{m+1}|` of `a_m = r(2mτ)/m` telescopes to at most `8|τ|/3`, and
summation by parts gives `R` on `|z| ≤ 1`. The product identity on `|z| = 1` follows by
continuity along `s·z`, `s → 1⁻`.
-/

@[expose] public section

open Complex Set Filter Topology

noncomputable section

namespace MockTheta.V189

/-- The sector `𝒮 = {t(1 + iσ) : t > 0, |σ| ≤ √15}`. -/
def Sec : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ √15 * τ.re}

lemma Sec_im_sq {y : ℂ} (hy : y ∈ Sec) : y.im ^ 2 ≤ 15 * y.re ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hy.2 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at h

lemma Sec_smul {y : ℂ} (hy : y ∈ Sec) {c : ℝ} (hc : 0 < c) : (c : ℂ) * y ∈ Sec := by
  refine ⟨by simpa using mul_pos hc hy.1, ?_⟩
  simp only [re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_pos hc]
  nlinarith [hy.2]

lemma norm_le_four_re {y : ℂ} (hy : y ∈ Sec) : ‖y‖ ≤ 4 * y.re := by
  have h := Sec_im_sq hy
  rw [← Real.sqrt_sq (norm_nonneg y), Complex.sq_norm, Complex.normSq_apply]
  rw [Real.sqrt_le_left (by linarith [hy.1])]
  nlinarith

/-- `‖y² + c‖ ≥ (‖y‖² + c)/4` in the sector, `c ≥ 0`. -/
lemma norm_sq_add_ge {y : ℂ} (hy : y ∈ Sec) {c : ℝ} (hc : 0 ≤ c) :
    (‖y‖ ^ 2 + c) / 4 ≤ ‖y ^ 2 + c‖ := by
  have h := Sec_im_sq hy
  have h0 : 0 ≤ (‖y‖ ^ 2 + c) / 4 := by positivity
  have e1 : (y ^ 2 + c).re = y.re ^ 2 - y.im ^ 2 + c := by simp [sq]
  have e2 : (y ^ 2 + c).im = 2 * y.re * y.im := by simp [sq]; ring
  rw [← Real.sqrt_sq (norm_nonneg (y ^ 2 + c)), Real.le_sqrt h0 (by positivity), Complex.sq_norm,
    Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply, e1, e2]
  set a := y.re; set b := y.im
  nlinarith [mul_nonneg hc (by nlinarith : (0 : ℝ) ≤ 16 * a ^ 2 - (a * a + b * b)),
    sq_nonneg (a * a + b * b - c)]

/-- `r(y) = 1/(1 − e^{−y}) − 1/y − ½`. -/
def rr (y : ℂ) : ℂ := 1 / (1 - cexp (-y)) - 1 / y - 1 / 2

/-- `c_n = 4π²(n + 1)²`. -/
def cn (n : ℕ) : ℝ := 4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2

lemma cn_pos (n : ℕ) : 0 < cn n := by unfold cn; positivity

lemma cn_cast (n : ℕ) : (4 * (Real.pi : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2) = ((cn n : ℝ) : ℂ) := by
  simp [cn]

lemma hasSum_rr {y : ℂ} (hy : 0 < y.re) :
    HasSum (fun n : ℕ ↦ 2 * y / (y ^ 2 + (cn n : ℂ))) (rr y) := by
  have := V210.inv_one_sub_exp hy
  simp only [cn_cast] at this
  exact this

lemma hasSum_inv_cn : HasSum (fun n : ℕ ↦ 1 / cn n) (1 / 24) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have h2 := h.mul_left (1 / (4 * Real.pi ^ 2))
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  convert h2 using 1
  · funext n; simp only [cn]; field_simp
  · field_simp; ring

lemma norm_rr_le {y : ℂ} (hy : y ∈ Sec) : ‖rr y‖ ≤ ‖y‖ / 3 := by
  have hb : ∀ n : ℕ, ‖2 * y / (y ^ 2 + (cn n : ℂ))‖ ≤ 8 * ‖y‖ * (1 / cn n) := by
    intro n
    have h1 := norm_sq_add_ge hy (cn_pos n).le
    have h2 : cn n / 4 ≤ ‖y ^ 2 + (cn n : ℂ)‖ := le_trans (by nlinarith [sq_nonneg ‖y‖]) h1
    have hc := cn_pos n
    rw [norm_div, norm_mul, Complex.norm_two, div_le_iff₀ (by linarith)]
    calc 2 * ‖y‖ = 8 * ‖y‖ * (1 / cn n) * (cn n / 4) := by field_simp; ring
      _ ≤ 8 * ‖y‖ * (1 / cn n) * ‖y ^ 2 + (cn n : ℂ)‖ := by gcongr
  have := (hasSum_rr hy.1).norm_le_of_bounded (hasSum_inv_cn.mul_left (8 * ‖y‖)) hb
  linarith

/-- `y_m = 2(m + 1)τ`. -/
def ym (τ : ℂ) (m : ℕ) : ℂ := 2 * ((m : ℂ) + 1) * τ

lemma ym_eq (τ : ℂ) (m : ℕ) : ym τ m = ((2 * ((m : ℝ) + 1) : ℝ) : ℂ) * τ := by
  simp [ym]

lemma ym_Sec {τ : ℂ} (hτ : τ ∈ Sec) (m : ℕ) : ym τ m ∈ Sec := by
  rw [ym_eq]; exact Sec_smul hτ (by positivity)

lemma norm_ym (τ : ℂ) (m : ℕ) : ‖ym τ m‖ = 2 * ((m : ℝ) + 1) * ‖τ‖ := by
  rw [ym_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- `a_m = r(2(m + 1)τ)/(m + 1)`. -/
def aR (τ : ℂ) (m : ℕ) : ℂ := rr (ym τ m) / ((m : ℂ) + 1)

lemma hasSum_aR {τ : ℂ} (hτ : τ ∈ Sec) (m : ℕ) :
    HasSum (fun n : ℕ ↦ 4 * τ / (ym τ m ^ 2 + (cn n : ℂ))) (aR τ m) := by
  unfold aR
  have := (hasSum_rr (ym_Sec hτ m).1).div_const ((m : ℂ) + 1)
  convert this using 1
  funext n
  have h1 : (m : ℂ) + 1 ≠ 0 := V210.succ_ne m
  have h2 : ym τ m ^ 2 + (cn n : ℂ) ≠ 0 := by
    intro h0
    have := norm_sq_add_ge (ym_Sec hτ m) (cn_pos n).le
    rw [h0, norm_zero] at this
    have := cn_pos n; nlinarith [sq_nonneg ‖ym τ m‖]
  rw [div_div, ym]
  rw [ym] at h2
  field_simp
  ring

lemma norm_aR_le {τ : ℂ} (hτ : τ ∈ Sec) (m : ℕ) : ‖aR τ m‖ ≤ 2 * ‖τ‖ / 3 := by
  rw [aR, norm_div]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [h1, div_le_iff₀ (by positivity)]
  have := norm_rr_le (ym_Sec hτ m)
  rw [norm_ym] at this
  linarith

/-- `D_{m,n} = 4(m + 1)²|τ|² + c_n`. -/
def Dmn (τ : ℂ) (m n : ℕ) : ℝ := 4 * ((m : ℝ) + 1) ^ 2 * ‖τ‖ ^ 2 + cn n

lemma Dmn_pos (τ : ℂ) (m n : ℕ) : 0 < Dmn τ m n := by
  unfold Dmn; have := cn_pos n; positivity

lemma Dmn_mono (τ : ℂ) (m n : ℕ) : Dmn τ m n ≤ Dmn τ (m + 1) n := by
  unfold Dmn; push_cast; gcongr; linarith

/-- The telescoping terms `e_{m,n} = 1/D_{m,n} − 1/D_{m+1,n}`. -/
def eT (τ : ℂ) (m n : ℕ) : ℝ := 1 / Dmn τ m n - 1 / Dmn τ (m + 1) n

lemma eT_nonneg (τ : ℂ) (m n : ℕ) : 0 ≤ eT τ m n := by
  unfold eT
  rw [sub_nonneg]; exact one_div_le_one_div_of_le (Dmn_pos τ m n) (Dmn_mono τ m n)

lemma eT_le (τ : ℂ) (m n : ℕ) : eT τ m n ≤ 1 / cn n := by
  unfold eT
  have hD : cn n ≤ Dmn τ m n := by
    unfold Dmn
    have : 0 ≤ 4 * ((m : ℝ) + 1) ^ 2 * ‖τ‖ ^ 2 := by positivity
    linarith
  have h1 : 1 / Dmn τ m n ≤ 1 / cn n := one_div_le_one_div_of_le (cn_pos n) hD
  have h2 : 0 ≤ 1 / Dmn τ (m + 1) n := (one_div_pos.2 (Dmn_pos τ _ n)).le
  linarith

lemma summable_eT (τ : ℂ) (m : ℕ) : Summable (eT τ m) :=
  Summable.of_nonneg_of_le (eT_nonneg τ m) (eT_le τ m) hasSum_inv_cn.summable

lemma norm_aR_sub_le {τ : ℂ} (hτ : τ ∈ Sec) (m : ℕ) :
    ‖aR τ m - aR τ (m + 1)‖ ≤ 64 * ‖τ‖ * ∑' n, eT τ m n := by
  have hs := (hasSum_aR hτ m).sub (hasSum_aR hτ (m + 1))
  refine hs.norm_le_of_bounded ((summable_eT τ m).hasSum.mul_left (64 * ‖τ‖)) fun n ↦ ?_
  have hA := norm_sq_add_ge (ym_Sec hτ m) (cn_pos n).le
  have hB := norm_sq_add_ge (ym_Sec hτ (m + 1)) (cn_pos n).le
  rw [norm_ym] at hA hB
  have hDA : Dmn τ m n / 4 ≤ ‖ym τ m ^ 2 + (cn n : ℂ)‖ := by
    unfold Dmn; nlinarith
  have hDB : Dmn τ (m + 1) n / 4 ≤ ‖ym τ (m + 1) ^ 2 + (cn n : ℂ)‖ := by
    unfold Dmn; push_cast at hB ⊢; nlinarith
  have pA := Dmn_pos τ m n
  have pB := Dmn_pos τ (m + 1) n
  have nA : ym τ m ^ 2 + (cn n : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hDA; linarith
  have nB : ym τ (m + 1) ^ 2 + (cn n : ℂ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hDB; linarith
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
  have h64 : 0 ≤ 64 * ‖τ‖ * (1 / Dmn τ m n - 1 / Dmn τ (m + 1) n) := by positivity
  have hprod : Dmn τ m n / 4 * (Dmn τ (m + 1) n / 4) ≤
      ‖ym τ m ^ 2 + (cn n : ℂ)‖ * ‖ym τ (m + 1) ^ 2 + (cn n : ℂ)‖ :=
    mul_le_mul hDA hDB (by positivity) qA.le
  have heq : 4 * ‖τ‖ * (Dmn τ (m + 1) n - Dmn τ m n) = 64 * ‖τ‖ *
      (1 / Dmn τ m n - 1 / Dmn τ (m + 1) n) * (Dmn τ m n / 4 * (Dmn τ (m + 1) n / 4)) := by
    field_simp; ring
  have hfin := mul_le_mul_of_nonneg_left hprod h64
  rw [heq]
  linarith

lemma sum_range_eT_le (τ : ℂ) (M : ℕ) : ∑ m ∈ Finset.range M, ∑' n, eT τ m n ≤ 1 / 24 := by
  rw [← Summable.tsum_finsetSum fun m _ ↦ summable_eT τ m]
  have hs : Summable fun n ↦ ∑ m ∈ Finset.range M, eT τ m n :=
    summable_sum fun m _ ↦ summable_eT τ m
  refine (hs.tsum_le_tsum (fun n ↦ ?_) hasSum_inv_cn.summable).trans hasSum_inv_cn.tsum_eq.le
  simp only [eT]
  rw [Finset.sum_range_sub' (fun m ↦ 1 / Dmn τ m n)]
  have h1 : 1 / Dmn τ 0 n ≤ 1 / cn n :=
    one_div_le_one_div_of_le (cn_pos n) (by unfold Dmn; nlinarith [sq_nonneg ‖τ‖])
  have h2 : 0 ≤ 1 / Dmn τ M n := (one_div_pos.2 (Dmn_pos τ M n)).le
  linarith

lemma summable_aR_sub {τ : ℂ} (hτ : τ ∈ Sec) : Summable fun m ↦ ‖aR τ m - aR τ (m + 1)‖ := by
  refine summable_of_sum_range_le (c := 64 * ‖τ‖ / 24) (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  calc ∑ m ∈ Finset.range M, ‖aR τ m - aR τ (m + 1)‖
      ≤ ∑ m ∈ Finset.range M, 64 * ‖τ‖ * ∑' n, eT τ m n :=
        Finset.sum_le_sum fun m _ ↦ norm_aR_sub_le hτ m
    _ = 64 * ‖τ‖ * ∑ m ∈ Finset.range M, ∑' n, eT τ m n := by rw [Finset.mul_sum]
    _ ≤ 64 * ‖τ‖ * (1 / 24) := by gcongr; exact sum_range_eT_le τ M
    _ = _ := by ring

lemma tsum_aR_sub_le {τ : ℂ} (hτ : τ ∈ Sec) : ∑' m, ‖aR τ m - aR τ (m + 1)‖ ≤ 8 * ‖τ‖ / 3 := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  calc ∑ m ∈ Finset.range M, ‖aR τ m - aR τ (m + 1)‖
      ≤ ∑ m ∈ Finset.range M, 64 * ‖τ‖ * ∑' n, eT τ m n :=
        Finset.sum_le_sum fun m _ ↦ norm_aR_sub_le hτ m
    _ = 64 * ‖τ‖ * ∑ m ∈ Finset.range M, ∑' n, eT τ m n := by rw [Finset.mul_sum]
    _ ≤ 64 * ‖τ‖ * (1 / 24) := by gcongr; exact sum_range_eT_le τ M
    _ = _ := by ring

/-- `Z_k(z) = z + … + z^k`. -/
def Zs (z : ℂ) (k : ℕ) : ℂ := ∑ j ∈ Finset.range k, z ^ (j + 1)

lemma norm_Zs_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (k : ℕ) : ‖Zs z k‖ ≤ 2 / ‖1 - z‖ := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.2 h1
  have e : Zs z k = z * (1 - z ^ k) / (1 - z) := by
    rw [Zs, eq_div_iff h1]
    simp only [pow_succ', ← Finset.mul_sum]
    rw [mul_assoc, mul_comm (∑ i ∈ Finset.range k, z ^ i), mul_neg_geom_sum]
  rw [e, norm_div, div_le_div_iff_of_pos_right hp, norm_mul]
  calc ‖z‖ * ‖1 - z ^ k‖ ≤ 1 * (1 + 1) := by
        gcongr
        calc ‖1 - z ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ k‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one, norm_pow]; gcongr; exact pow_le_one₀ (norm_nonneg _) hz
    _ = 2 := by norm_num

lemma continuous_Zs (k : ℕ) : Continuous fun z ↦ Zs z k := by
  unfold Zs; fun_prop

/-- `R(z, τ)`, written by summation by parts: `−Σ_m Z_{m+1}(z)·(a_{m+1} − a_m)`. -/
def Rrem (z τ : ℂ) : ℂ := ∑' m : ℕ, Zs z (m + 1) * (aR τ m - aR τ (m + 1))

/-- Abel's summation by parts. -/
lemma abel_sum (z τ : ℂ) (N : ℕ) : ∑ m ∈ Finset.range N, z ^ (m + 1) * aR τ m =
    Zs z N * aR τ N + ∑ m ∈ Finset.range N, Zs z (m + 1) * (aR τ m - aR τ (m + 1)) := by
  induction N with
  | zero => simp [Zs]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Zs, Finset.sum_range_succ]
    ring

lemma summable_Rrem_norm {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Summable fun m ↦ ‖Zs z (m + 1) * (aR τ m - aR τ (m + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_aR_sub hτ).mul_left (2 / ‖1 - z‖))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_Zs_le hz hz1 _) (norm_nonneg _)

lemma norm_Rrem_le {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ‖Rrem z τ‖ ≤ 16 * ‖τ‖ / (3 * ‖1 - z‖) := by
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  calc ‖Rrem z τ‖ ≤ ∑' m, ‖Zs z (m + 1) * (aR τ m - aR τ (m + 1))‖ :=
        norm_tsum_le_tsum_norm (summable_Rrem_norm hτ hz hz1)
    _ ≤ ∑' m, 2 / ‖1 - z‖ * ‖aR τ m - aR τ (m + 1)‖ :=
        (summable_Rrem_norm hτ hz hz1).tsum_le_tsum (fun m ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_Zs_le hz hz1 _) (norm_nonneg _))
          ((summable_aR_sub hτ).mul_left _)
    _ = 2 / ‖1 - z‖ * ∑' m, ‖aR τ m - aR τ (m + 1)‖ := tsum_mul_left
    _ ≤ 2 / ‖1 - z‖ * (8 * ‖τ‖ / 3) := by gcongr; exact tsum_aR_sub_le hτ
    _ = _ := by field_simp; ring

/-- `a_m → 0`. -/
lemma tendsto_aR {τ : ℂ} (hτ : τ ∈ Sec) : Tendsto (aR τ) atTop (𝓝 0) := by
  set t := τ.re
  have ht : 0 < t := hτ.1
  have hq : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hτ0 : 0 < ‖τ‖ := norm_pos_iff.2 fun h ↦ by simp [h, t] at ht
  set K := 1 / (1 - Real.exp (-(2 * t))) + 1 / (2 * ‖τ‖) + 1 / 2 with hK
  have hb : ∀ m : ℕ, ‖aR τ m‖ ≤ K / ((m : ℝ) + 1) := by
    intro m
    have hy := ym_Sec hτ m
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
lemma tendsto_Rrem {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, z ^ (m + 1) * aR τ m) atTop (𝓝 (Rrem z τ)) := by
  simp_rw [abel_sum]
  rw [← zero_add (Rrem z τ)]
  refine Tendsto.add ?_ (Summable.of_norm (summable_Rrem_norm hτ hz hz1)).hasSum.tendsto_sum_nat
  refine squeeze_zero_norm (a := fun N ↦ 2 / ‖1 - z‖ * ‖aR τ N‖) (fun N ↦ ?_) ?_
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_Zs_le hz hz1 N) (norm_nonneg _)
  · simpa using (tendsto_aR hτ).norm.const_mul (2 / ‖1 - z‖)

/-- For `|z| < 1` the series converges absolutely, with sum `R(z, τ)`. -/
lemma hasSum_Rrem {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m ↦ z ^ (m + 1) * aR τ m) (Rrem z τ) := by
  have hs : Summable fun m ↦ z ^ (m + 1) * aR τ m := by
    refine Summable.of_norm_bounded (g := fun m ↦ 2 * ‖τ‖ / 3 * ‖z‖ ^ (m + 1)) ?_ fun m ↦ ?_
    · exact ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left ‖z‖).mul_left
        (2 * ‖τ‖ / 3) |>.congr fun m ↦ by ring
    · rw [norm_mul, norm_pow, mul_comm]; gcongr; exact norm_aR_le hτ m
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (tendsto_Rrem hτ hz.le hz1)
  rw [← this]; exact hs.hasSum

/-- `|R(z, τ)| ≤ 16/3` for `|z| ≤ e^{−t/2}`. -/
lemma norm_Rrem_le_const {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (-(τ.re / 2))) :
    ‖Rrem z τ‖ ≤ 16 / 3 := by
  set t := τ.re
  have ht : 0 < t := hτ.1
  set q := Real.exp (-(t / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hz1 : ‖z‖ < 1 := hz.trans_lt hq1
  have hg : HasSum (fun m : ℕ ↦ 2 * ‖τ‖ / 3 * q ^ (m + 1)) (2 * ‖τ‖ / 3 * (q / (1 - q))) := by
    have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    rw [← div_eq_mul_inv] at this
    exact (this.congr_fun fun m ↦ by ring).mul_left _ |>.congr_fun fun m ↦ rfl
  have hle := (hasSum_Rrem hτ hz1).norm_le_of_bounded hg fun m ↦ by
    rw [norm_mul, norm_pow, mul_comm]
    gcongr
    exact norm_aR_le hτ m
  have hE : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hqE : q * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
  have hfrac : q / (1 - q) ≤ 2 / t := by
    rw [div_le_div_iff₀ (by linarith) ht]
    nlinarith
  have h4 := norm_le_four_re hτ
  calc ‖Rrem z τ‖ ≤ 2 * ‖τ‖ / 3 * (q / (1 - q)) := hle
    _ ≤ 2 * (4 * t) / 3 * (2 / t) := by
        gcongr
    _ = 16 / 3 := by field_simp; ring

/-! ### The identity for `|z| < 1` -/

lemma one_sub_exp_ne {y : ℂ} (hy : 0 < y.re) : 1 - cexp (-y) ≠ 0 := by
  intro h
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, Complex.norm_exp, neg_re] at h1
  have : Real.exp (-y.re) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

lemma logPoch_formula {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ < 1) :
    V210.logPoch z τ = V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; simp [h] at this
  have h1 := (V210.summable_Li2 hz).hasSum.div_const (2 * τ)
  have h2 := (V210.hasSum_log_succ hz).div_const 2
  have h3 := hasSum_Rrem hτ hz
  have hs := (h1.add h2).add h3
  have key : HasSum (fun m : ℕ ↦ z ^ (m + 1) / (((m : ℂ) + 1) * (1 - cexp (-2 * τ) ^ (m + 1))))
      (V210.Li2 z / (2 * τ) + -Complex.log (1 - z) / 2 + Rrem z τ) := by
    convert hs using 1
    · funext m
      have hm : (m : ℂ) + 1 ≠ 0 := V210.succ_ne m
      have hy := (ym_Sec hτ m).1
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

/-! ### The product on the closed disc -/

/-- The closed disc without `1`. -/
def Dp : Set ℂ := {z | ‖z‖ ≤ 1 ∧ z ≠ 1}

/-- The right side `exp(−(Li₂(z)/(2τ) − ½log(1 − z) + R(z, τ)))`. -/
def Gp (z τ : ℂ) : ℂ := cexp (-(V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ))

/-- `(1 − z)·(zQ; Q)_∞`, `Q = e^{−2τ}`. -/
def Fp (z τ : ℂ) : ℂ := (1 - z) * cexp (-V210.logPoch (z * cexp (-2 * τ)) τ)

lemma hasProd_Fp {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ 1) :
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

lemma hasProd_lt {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (Gp z τ) := by
  rw [Gp, ← logPoch_formula hτ hz]; exact V210.hasProd_poch hz hτ.1

lemma Dp_sub_slit {z : ℂ} (hz : z ∈ Dp) : 1 - z ∈ Complex.slitPlane := by
  refine Or.inl ?_
  simp only [sub_re, one_re, sub_pos]
  rcases lt_or_eq_of_le (Complex.re_le_norm z |>.trans hz.1) with h | h
  · exact h
  · exfalso; apply hz.2
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by rw [← hn]; nlinarith [hz.1, norm_nonneg z]
    have him : z.im = 0 := by nlinarith
    exact Complex.ext h him

lemma norm_one_sub_pow_ge {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) : 1 - ‖Q‖ ≤ ‖1 - Q ^ (m + 1)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (Q ^ (m + 1))
  rw [norm_one, norm_pow] at h
  have : ‖Q‖ ^ (m + 1) ≤ ‖Q‖ := pow_le_of_le_one (norm_nonneg _) hQ.le (by omega)
  linarith

/-- The terms of `log 1/(zQ; Q)_∞`. -/
def lpT (Q : ℂ) (m : ℕ) (z : ℂ) : ℂ := (z * Q) ^ (m + 1) / (((m : ℂ) + 1) * (1 - Q ^ (m + 1)))

lemma norm_lpT_le {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖lpT Q m z‖ ≤ ‖Q‖ ^ (m + 1) / (1 - ‖Q‖) := by
  rw [lpT, norm_div, norm_pow, norm_mul, norm_mul]
  have h1 : 1 ≤ ‖(m : ℂ) + 1‖ := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  have h2 := norm_one_sub_pow_ge hQ m
  have hp : 0 < 1 - ‖Q‖ := by linarith
  have h3 : 1 - ‖Q‖ ≤ ‖(m : ℂ) + 1‖ * ‖1 - Q ^ (m + 1)‖ := by nlinarith
  have h4 : ‖z‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  rw [div_le_div_iff₀ (lt_of_lt_of_le hp h3) hp, mul_pow]
  calc ‖z‖ ^ (m + 1) * ‖Q‖ ^ (m + 1) * (1 - ‖Q‖)
      ≤ 1 * ‖Q‖ ^ (m + 1) * (‖(m : ℂ) + 1‖ * ‖1 - Q ^ (m + 1)‖) := by gcongr
    _ = _ := by ring

lemma continuousOn_Fp {τ : ℂ} (hτ : τ ∈ Sec) :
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

lemma continuousOn_Li2 : ContinuousOn V210.Li2 (Metric.closedBall 0 1) := by
  have e : V210.Li2 = fun z ↦ ∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := rfl
  rw [e]
  refine continuousOn_tsum (fun m ↦ by fun_prop) V210.summable_inv_sq fun m z hz ↦ ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_div, norm_pow, norm_pow]
  have h1 : (m : ℝ) + 1 = ‖(m : ℂ) + 1‖ := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [← h1]
  gcongr
  exact pow_le_one₀ (norm_nonneg _) hz

lemma continuousWithinAt_Rrem {τ : ℂ} (hτ : τ ∈ Sec) {z₀ : ℂ} (h₀ : z₀ ∈ Dp) :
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
      ((summable_aR_sub hτ).mul_left _) fun m z hz ↦ ?_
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

lemma continuousWithinAt_Gp {τ : ℂ} (hτ : τ ∈ Sec) {z₀ : ℂ} (h₀ : z₀ ∈ Dp) :
    ContinuousWithinAt (fun z ↦ Gp z τ) Dp z₀ := by
  have hDp : Dp ⊆ Metric.closedBall 0 1 := fun z hz ↦ mem_closedBall_zero_iff.2 hz.1
  have h1 : ContinuousWithinAt V210.Li2 Dp z₀ := (continuousOn_Li2.mono hDp) z₀ h₀
  have h2 : ContinuousWithinAt (fun z ↦ Complex.log (1 - z)) Dp z₀ :=
    ((continuousAt_const.sub continuousAt_id).clog (Dp_sub_slit h₀)).continuousWithinAt
  have h3 := continuousWithinAt_Rrem hτ h₀
  simp only [Gp]
  exact (((h1.div_const _).sub (h2.div_const _)).add h3).neg.cexp

lemma Fp_eq_Gp {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : z ∈ Dp) : Fp z τ = Gp z τ := by
  have heq : ∀ w : ℂ, ‖w‖ < 1 → Fp w τ = Gp w τ := fun w hw ↦
    (hasProd_Fp hτ hw.le).unique (hasProd_lt hτ hw)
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
  have hF := ((continuousOn_Fp hτ).mono (fun w (hw : w ∈ Dp) ↦ mem_closedBall_zero_iff.2 hw.1)
    z hz).tendsto.comp hp
  have hG := (continuousWithinAt_Gp hτ hz).tendsto.comp hp
  refine tendsto_nhds_unique (hF.congr' ?_) hG
  exact hev.mono fun s hs ↦ heq _ hs.1

lemma hasProd_Gp {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k) (Gp z τ) := by
  rw [← Fp_eq_Gp hτ ⟨hz, hz1⟩]; exact hasProd_Fp hτ hz

/-! ### Part (a) -/

/-- `S(t, β) = Σ_{m≥1} e^{−mt/2}/(m·|1 − e^{−2mt+imβ}|)`. -/
def Smaj (t β : ℝ) : ℝ := ∑' m : ℕ, Real.exp (-(((m : ℝ) + 1) * t / 2)) /
  (((m : ℝ) + 1) * ‖1 - cexp (((m : ℂ) + 1) * (-2 * t + β * I))‖)

lemma norm_inv_exp_neg (L : ℂ) : Real.log ‖(cexp (-L))⁻¹‖ = L.re := by
  rw [norm_inv, Complex.norm_exp, neg_re, Real.exp_neg, inv_inv, Real.log_exp]

/-- The terms of `log 1/(z; Q)_∞`. -/
def lqT (z Q : ℂ) (m : ℕ) : ℂ := z ^ (m + 1) / (((m : ℂ) + 1) * (1 - Q ^ (m + 1)))

lemma summable_norm_lqT {z Q : ℂ} (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable fun m ↦ ‖lqT z Q m‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (‖z‖ / (1 - ‖Q‖)))
  rw [lqT, norm_div, norm_pow, norm_mul]
  have h1 : 1 ≤ ‖(m : ℂ) + 1‖ := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  have h2 := norm_one_sub_pow_ge hQ m
  have hp : 0 < 1 - ‖Q‖ := by linarith
  have h3 : 1 - ‖Q‖ ≤ ‖(m : ℂ) + 1‖ * ‖1 - Q ^ (m + 1)‖ := by nlinarith
  rw [div_le_iff₀ (lt_of_lt_of_le hp h3), pow_succ]
  calc ‖z‖ ^ m * ‖z‖ = ‖z‖ / (1 - ‖Q‖) * ‖z‖ ^ m * (1 - ‖Q‖) := by field_simp
    _ ≤ _ := by gcongr

/-- **Lemma P185 (a)** of v189.

[formalises: v189 Lemma P185 (a)]

Scope: complex `z`, `Q` with `|z|, |Q| < 1`; the identity is stated as the product `(z; Q)_∞`
(a `HasProd`) equal to `exp(−Σ_{m≥1} z^m/(m(1 − Q^m)))`; the bound for `|z| = e^{−t/2}` and
`Q = e^{−2t+iβ}` is `log|1/(z; Q)_∞| ≤ S(t, β)` (`Smaj`). -/
theorem lemmaP185_a {z Q : ℂ} (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - z * Q ^ k) (cexp (-∑' m, lqT z Q m)) ∧
    ∀ t β : ℝ, ‖z‖ = Real.exp (-(t / 2)) → Q = cexp (-2 * t + β * I) →
      Real.log ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ ≤ Smaj t β := by
  refine ⟨V210.hasProd_q hz hQ, fun t β hzt hQt ↦ ?_⟩
  rw [norm_inv_exp_neg]
  have hs := summable_norm_lqT hz hQ
  refine (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_))
  refine tsum_congr fun m ↦ ?_
  rw [lqT, norm_div, norm_pow, norm_mul, hzt, ← Real.exp_nat_mul, hQt, ← Complex.exp_nat_mul]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  rw [h1]
  push_cast
  congr 3
  ring

/-! ### Part (b) -/

/-- **Lemma P185 (b)** of v189.

[formalises: v189 Lemma P185 (b)]

Scope: `τ ∈ 𝒮 = {t(1 + iσ) : t > 0, |σ| ≤ √15}` (`Sec`), `Q = e^{−2τ}`; `r(y) = 1/(1 − e^{−y}) −
1/y − ½` (`rr`) and `R(z, τ) = Σ_{m≥1} z^m·r(2mτ)/m`, with `a_m = r(2(m+1)τ)/(m+1)` (`aR`).
`R` is defined (`Rrem`) by summation by parts, `−Σ_m Z_{m+1}(z)(a_{m+1} − a_m)`; for `|z| < 1`
the series converges absolutely to it, and for `|z| ≤ 1`, `z ≠ 1` its partial sums converge to it
(on `|z| = 1` the convergence is not absolute). The identity
`log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + R(z, τ)` is stated for `|z| < 1` with `logPoch`
of v210, and for `|z| ≤ 1`, `z ≠ 1` as `(z; Q)_∞ = exp(−(Li₂(z)/(2τ) − ½log(1 − z) + R))`
(principal logarithm). The constants `C` are explicit: `|R| ≤ 16/3` for `|z| ≤ e^{−t/2}` and
`|R| ≤ (16/3)·|τ|/|1 − z|` for `|z| ≤ 1`, `z ≠ 1`. -/
theorem lemmaP185_b {τ : ℂ} (hτ : τ ∈ Sec) :
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun m ↦ z ^ (m + 1) * aR τ m) (Rrem z τ) ∧
      V210.logPoch z τ = V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      Tendsto (fun N ↦ ∑ m ∈ Finset.range N, z ^ (m + 1) * aR τ m) atTop (𝓝 (Rrem z τ)) ∧
      HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k)
        (cexp (-(V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + Rrem z τ)))) ∧
    (∀ z : ℂ, ‖z‖ ≤ Real.exp (-(τ.re / 2)) → ‖Rrem z τ‖ ≤ 16 / 3) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖Rrem z τ‖ ≤ 16 / 3 * ‖τ‖ / ‖1 - z‖) :=
  ⟨fun _ hz ↦ ⟨hasSum_Rrem hτ hz, logPoch_formula hτ hz⟩,
    fun _ hz hz1 ↦ ⟨tendsto_Rrem hτ hz hz1, hasProd_Gp hτ hz hz1⟩,
    fun _ hz ↦ norm_Rrem_le_const hτ hz,
    fun z hz hz1 ↦ (norm_Rrem_le hτ hz hz1).trans_eq (by field_simp)⟩

/-- **Lemma P185** of v189, whole.

[formalises: v189 Lemma P185]

Scope: the conjunction of `lemmaP185_a` (for all `|z|, |Q| < 1`) and `lemmaP185_b` (for all
`τ ∈ 𝒮`); see their scope lines. -/
theorem lemmaP185 :
    (∀ z Q : ℂ, ∀ (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1), type_of% (lemmaP185_a hz hQ)) ∧
    (∀ τ : ℂ, ∀ (hτ : τ ∈ Sec), type_of% (lemmaP185_b hτ)) :=
  ⟨fun _ _ hz hQ ↦ lemmaP185_a hz hQ, fun _ hτ ↦ lemmaP185_b hτ⟩

end MockTheta.V189
