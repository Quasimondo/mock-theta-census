module

public import QSeries.Modular.ThetaPairForm
import Mathlib.Tactic

/-!
# Unary theta series of weight 3/2 with an odd periodic coefficient

For a modulus `M ≥ 1` let `D_{M,a}(z) = Σ_{k∈ℤ} (Mk + a)·e^{πi(Mk+a)²z/M}` (`thetaResDeriv`, the
derivative theta series of the residue class `a mod M`), and for `c : ℤ → ℂ` let
`F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/M}` (`oddCharTheta`) and
`ĉ(m) = (−i/√M)·Σ_{a mod M} c(a)·e^{2πima/M}` (`oddCharHat`). We prove

* `tsum_int_residue`: a sum over `ℤ` split into the residue classes mod `M`;
* `thetaResDeriv_S`: `(−i/√M)·Σ_{b mod M} e^{2πiab/M}·D_{M,b}(−1/z) = (−iz)^{3/2}·D_{M,a}(z)`
  (from Mathlib's `jacobiTheta₂'_functional_equation`);
* `tsum_sign_thetaResDeriv`: `Σ_{n∈ℤ} σⁿ(Mn + j)e^{πi(Mn+j)²z/(2M)} = D_{2M,j} + σD_{2M,j+M}`
  for `σ = ±1`;
* `oddCharTheta_eq_sum`: `F_c = ½·Σ_{a mod M} c(a)·D_{M,a}` for odd `M`-periodic `c`;
  `oddCharTheta_lin`, `oddCharTheta_neg`: `F_c` is linear in `c`;
* `oddCharHat_periodic`, `oddCharHat_odd`, `oddCharHat_eq_sin`: `ĉ` is `M`-periodic, it is odd
  for odd `c`, and then `ĉ(m) = (1/√M)·Σ_{a mod M} c(a)·sin(2πma/M)`;
* `oddCharTheta_S`, `oddCharTheta_S_inv`: **the `S`-law** `F_ĉ(−1/z) = (−iz)^{3/2}·F_c(z)`, that
  is, `F_c(z) = (−iz)^{−3/2}·F_ĉ(−1/z)`, for odd `M`-periodic `c` and `Im z > 0` (principal
  powers);
* `oddCharTheta_norm_le`: `|F_c(w)| ≤ C·e^{−π·Im w/M}` for `Im w ≥ Y > 0` and bounded `c`;
* `sin_int_mul_pi_div_six`, `sin_int_mul_pi_div_five`: `sin(kπ/6)` and `sin(kπ/5)` for integer
  `k` as integer combinations of `√3/2, 1/2` and of `sin(π/5), sin(2π/5)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace QSeries.Modular

/-! ## Sums over `ℤ` by residue classes -/

/-- A sum over `ℤ` is the sum over the residue classes mod `M` of the sums over each class. -/
lemma tsum_int_residue {M : ℕ} (hM : 0 < M) {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ r ∈ Finset.range M, ∑' k : ℤ, f (M * k + r) := by
  have : NeZero M := ⟨hM.ne'⟩
  let e : ℤ ≃ Fin M × ℤ := (Int.divModEquiv M).trans (Equiv.prodComm _ _)
  have hfe : Summable (f ∘ e.symm) := (e.symm.summable_iff).2 hf
  have h1 : HasSum (f ∘ e.symm) (∑' n : ℤ, f n) := (e.symm.hasSum_iff).2 hf.hasSum
  have h2 := h1.prod_fiberwise fun r ↦ (hfe.prod_factor r).hasSum
  rw [h2.unique (hasSum_fintype _),
    ← Fin.sum_univ_eq_sum_range (fun r ↦ ∑' k : ℤ, f (M * k + r))]
  refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun k ↦ ?_
  change f (k * M + ((r : ℕ) : ℤ)) = _
  rw [mul_comm]

/-- A periodic function summed over a full period: `Σ_{a<M} h(−a) = Σ_{a<M} h(a)`. -/
lemma sum_range_periodic_neg {M : ℕ} {h : ℤ → ℂ} (hper : Function.Periodic h (M : ℤ)) :
    ∑ a ∈ Finset.range M, h (-(a : ℤ)) = ∑ a ∈ Finset.range M, h a := by
  have h1 : ∑ a ∈ Finset.range M, h ((a : ℤ) + 1) = ∑ a ∈ Finset.range M, h a := by
    have h2 := Finset.sum_range_succ (fun a : ℕ ↦ h a) M
    have h3 := Finset.sum_range_succ' (fun a : ℕ ↦ h a) M
    have h4 : h (M : ℤ) = h 0 := by simpa using hper 0
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h3
    rw [h3, h4] at h2
    exact add_right_cancel h2
  rw [← h1, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < M := Finset.mem_range.1 hj
  have h5 := hper (-((M - 1 - j : ℕ) : ℤ) - 1 + 1 - 1)
  rw [← hper (-((M - 1 - j : ℕ) : ℤ))]
  congr 1
  omega

/-! ## The derivative theta series of a residue class -/

/-- `D_{M,a}(z) = Σ_{k∈ℤ} (Mk + a)·e^{πi(Mk+a)²z/M}`. -/
def thetaResDeriv (M : ℕ) (a : ℤ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, ((M * k + a : ℤ) : ℂ) * cexp (π * I * ((M * k + a : ℤ) : ℂ) ^ 2 * z / M)

/-- The summand of `D_{M,a}` through the summands of `ϑ₂'(az, Mz)` and `ϑ₂(az, Mz)`. -/
lemma thetaResDeriv_term {M : ℕ} (hM : 0 < M) (a k : ℤ) (z : ℂ) :
    ((M * k + a : ℤ) : ℂ) * cexp (π * I * ((M * k + a : ℤ) : ℂ) ^ 2 * z / M) =
      cexp (π * I * a ^ 2 * z / M) * (M / (2 * π * I) * jacobiTheta₂'_term k (a * z) (M * z)
        + a * jacobiTheta₂_term k (a * z) (M * z)) := by
  have h := two_pi_I_ne_zero
  rw [thetaRes_term hM, jacobiTheta₂'_term]
  push_cast
  field_simp

/-- The series of `D_{M,a}(z)` converges for `Im z > 0`, with its value through `ϑ₂'`, `ϑ₂`. -/
lemma hasSum_thetaResDeriv {M : ℕ} (hM : 0 < M) (a : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℤ ↦ ((M * k + a : ℤ) : ℂ) *
        cexp (π * I * ((M * k + a : ℤ) : ℂ) ^ 2 * z / M))
      (cexp (π * I * a ^ 2 * z / M) * (M / (2 * π * I) * jacobiTheta₂' (a * z) (M * z)
        + a * jacobiTheta₂ (a * z) (M * z))) := by
  simp_rw [thetaResDeriv_term hM]
  have hτ := im_natCast_mul_pos' hM hz
  exact (((hasSum_jacobiTheta₂'_term _ hτ).mul_left _).add
    ((hasSum_jacobiTheta₂_term _ hτ).mul_left _)).mul_left _

/-- The series of `D_{M,a}(z)` converges to `thetaResDeriv M a z` for `Im z > 0`. -/
lemma hasSum_thetaResDeriv' {M : ℕ} (hM : 0 < M) (a : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℤ ↦ ((M * k + a : ℤ) : ℂ) *
        cexp (π * I * ((M * k + a : ℤ) : ℂ) ^ 2 * z / M)) (thetaResDeriv M a z) :=
  (hasSum_thetaResDeriv hM a hz).summable.hasSum

/-- `D_{M,a}(z) = e^{πia²z/M}·((M/2πi)·ϑ₂'(az, Mz) + a·ϑ₂(az, Mz))`. -/
lemma thetaResDeriv_eq {M : ℕ} (hM : 0 < M) (a : ℤ) {z : ℂ} (hz : 0 < z.im) :
    thetaResDeriv M a z = cexp (π * I * a ^ 2 * z / M) *
      (M / (2 * π * I) * jacobiTheta₂' (a * z) (M * z) + a * jacobiTheta₂ (a * z) (M * z)) :=
  (hasSum_thetaResDeriv hM a hz).tsum_eq

/-- `D_{M,a+M} = D_{M,a}`. -/
lemma thetaResDeriv_periodic (M : ℕ) (z : ℂ) :
    Function.Periodic (fun a : ℤ ↦ thetaResDeriv M a z) (M : ℤ) := fun a ↦ by
  simp only [thetaResDeriv]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have : (M : ℤ) * (Equiv.addRight (1 : ℤ) k) + a = M * k + (a + M) := by
    simp [Equiv.coe_addRight]; ring
  rw [this]

/-- `D_{M,−a} = −D_{M,a}`. -/
lemma thetaResDeriv_neg (M : ℕ) (a : ℤ) (z : ℂ) :
    thetaResDeriv M (-a) z = -thetaResDeriv M a z := by
  simp only [thetaResDeriv]
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have : (M : ℤ) * (Equiv.neg ℤ k) + -a = -(M * k + a) := by
    simp [Equiv.neg_apply]; ring
  rw [this]
  push_cast
  ring_nf

/-- `D_{M,M−a} = −D_{M,a}`. -/
lemma thetaResDeriv_sub (M : ℕ) (a : ℤ) (z : ℂ) :
    thetaResDeriv M (M - a) z = -thetaResDeriv M a z := by
  rw [← thetaResDeriv_neg]
  have h := thetaResDeriv_periodic M z (-a)
  simp only at h
  rw [← h]
  congr 1
  ring

/-- `D_{M,a}(z) = (−iMz)^{−1/2}·(2πiz)^{−1}·ϑ₂'(a/M, −1/(Mz))`. -/
lemma thetaResDeriv_eq_dual {M : ℕ} (hM : 0 < M) (a : ℤ) {z : ℂ} (hz : 0 < z.im) :
    thetaResDeriv M a z = 1 / (-I * (M * z)) ^ (1 / 2 : ℂ) / (2 * π * I * z) *
      jacobiTheta₂' (a / M) (-1 / (M * z)) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have h := two_pi_I_ne_zero
  have e1 : (a : ℂ) * z / (M * z) = a / M := by field_simp
  have hE : cexp (π * I * a ^ 2 * z / M) * cexp (-π * I * ((a : ℂ) * z) ^ 2 / (M * z)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  rw [thetaResDeriv_eq hM a hz, jacobiTheta₂'_functional_equation,
    jacobiTheta₂_functional_equation (a * z), e1]
  set T' := jacobiTheta₂' (a / M) (-1 / (M * z))
  set T := jacobiTheta₂ (a / M) (-1 / (M * z))
  set s := (-I * (M * z)) ^ (1 / 2 : ℂ)
  set E := cexp (-π * I * ((a : ℂ) * z) ^ 2 / (M * z))
  set E₀ := cexp (π * I * a ^ 2 * z / M)
  have key : E₀ * (M / (2 * π * I) * (1 / s * E / (M * z) * (T' - 2 * π * I * (a * z) * T))
      + a * (1 / s * E * T)) = E₀ * E * (1 / s / (2 * π * I * z) * T') := by
    field_simp
    ring
  rw [key, hE, one_mul]

/-- `ϑ₂'(a/M, w/M) = 2πi·Σ_{b mod M} e^{2πiab/M}·D_{M,b}(w)`. -/
lemma jacobiTheta₂'_eq_sum_thetaResDeriv {M : ℕ} (hM : 0 < M) (a : ℤ) {w : ℂ}
    (hw : 0 < w.im) :
    jacobiTheta₂' (a / M) (w / M) = 2 * π * I *
      ∑ b ∈ Finset.range M, cexp (2 * π * I * a * b / M) * thetaResDeriv M b w := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hτ : 0 < (w / M).im := by
    rw [show w / M = ((1 / M : ℝ) : ℂ) * w by push_cast; ring, im_ofReal_mul]
    exact mul_pos (by positivity) hw
  have hf := (hasSum_jacobiTheta₂'_term (a / M : ℂ) hτ).summable
  rw [jacobiTheta₂', tsum_int_residue hM hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [thetaResDeriv, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [jacobiTheta₂'_term, jacobiTheta₂_term, ← cexp_add_int_mul _ (-(k * a)),
    mul_left_comm (cexp _), ← Complex.exp_add]
  push_cast
  rw [mul_assoc (2 * π * I)]
  congr 2
  congr 1
  field_simp
  ring

/-- **The `S`-law of the derivative theta series of the residue classes**:
`(−i/√M)·Σ_{b mod M} e^{2πiab/M}·D_{M,b}(−1/z) = (−iz)^{3/2}·D_{M,a}(z)` for `Im z > 0`
(principal power). -/
theorem thetaResDeriv_S {M : ℕ} (hM : 0 < M) (a : ℤ) {z : ℂ} (hz : 0 < z.im) :
    -I / (√M : ℝ) * ∑ b ∈ Finset.range M,
        cexp (2 * π * I * a * b / M) * thetaResDeriv M b (-1 / z) =
      (-I * z) ^ ((3 : ℂ) / 2) * thetaResDeriv M a z := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have hw : 0 < (-1 / z).im := by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr hz0)
  have hu0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz0
  have h := two_pi_I_ne_zero
  have hs0 : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hu0 h.1
  have hsq : ((√M : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hMr).ne'
  have hsq2 : ((√M : ℝ) : ℂ) * ((√M : ℝ) : ℂ) = M := by
    rw [← ofReal_mul, Real.mul_self_sqrt hMr.le, ofReal_natCast]
  have e3 : (-I * z) ^ ((3 : ℂ) / 2) = -I * z * (-I * z) ^ (1 / 2 : ℂ) := by
    rw [show (3 : ℂ) / 2 = 1 + 1 / 2 by norm_num, cpow_add _ _ hu0, cpow_one]
  have e4 : (-I * ((M : ℂ) * z)) ^ (1 / 2 : ℂ) = ((√M : ℝ) : ℂ) * (-I * z) ^ (1 / 2 : ℂ) := by
    rw [show -I * ((M : ℂ) * z) = ((M : ℝ) : ℂ) * (-I * z) by push_cast; ring,
      cpow_half_ofReal_mul hMr]
  have e5 : (-1 : ℂ) / (M * z) = -1 / z / M := by field_simp
  have hB := jacobiTheta₂'_eq_sum_thetaResDeriv hM a hw
  rw [thetaResDeriv_eq_dual hM a hz, e3, e4, e5, hB]
  set S := ∑ b ∈ Finset.range M, cexp (2 * π * I * a * b / M) * thetaResDeriv M b (-1 / z)
  field_simp

/-! ## The theta series of an odd periodic coefficient -/

/-- `F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/M}` (summed over `n ≥ 0`; the term `n = 0` is `0`). -/
def oddCharTheta (M : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) * c n * cexp (π * I * (n : ℂ) ^ 2 * z / M)

/-- `ĉ(m) = (−i/√M)·Σ_{a mod M} c(a)·e^{2πima/M}`. -/
def oddCharHat (M : ℕ) (c : ℤ → ℂ) (m : ℤ) : ℂ :=
  -I / (√M : ℝ) * ∑ a ∈ Finset.range M, c a * cexp (2 * π * I * m * a / M)

/-- An `M`-periodic function on `ℤ` is bounded. -/
lemma periodic_norm_le {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    (n : ℤ) : ‖c n‖ ≤ ∑ a ∈ Finset.range M, ‖c a‖ := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 : c n = c ((n % M).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne'), ← hper.int_mul (n / M) (n % M)]
    congr 1
    rw [mul_comm]
    exact (Int.emod_add_mul_ediv n M).symm
  rw [h1]
  refine Finset.single_le_sum (f := fun a : ℕ ↦ ‖c a‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.2 ?_)
  have := Int.emod_lt_of_pos n hM'
  omega

/-- `|e^{πix²z/M}| = e^{−πx²·Im z/M}` for real `x`. -/
lemma norm_cexp_pi_I_sq (x : ℝ) (z : ℂ) (M : ℕ) :
    ‖cexp (π * I * (x : ℂ) ^ 2 * z / M)‖ = Real.exp (-π * x ^ 2 * z.im / M) := by
  rw [Complex.norm_exp, show π * I * (x : ℂ) ^ 2 * z / M = ((π * x ^ 2 / M : ℝ) : ℂ) * (I * z) by
    push_cast; ring, re_ofReal_mul]
  congr 1
  simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  ring

/-- The two-sided series `Σ_{n∈ℤ} n·c(n)·e^{πin²z/M}` converges absolutely for periodic `c`. -/
lemma summable_oddChar_int {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℤ ↦ (n : ℂ) * c n * cexp (π * I * (n : ℂ) ^ 2 * z / M) := by
  have hτ : 0 < (z / M).im := by
    rw [show z / M = ((1 / M : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]
    exact mul_pos (by positivity) hz
  have h0 := ((summable_jacobiTheta₂'_term_iff 0 (z / M)).2 hτ).norm.mul_left
    (∑ a ∈ Finset.range M, ‖c a‖)
  refine h0.of_norm_bounded fun n ↦ ?_
  have hc := periodic_norm_le hM hper n
  have e : jacobiTheta₂'_term n 0 (z / M) =
      2 * π * I * ((n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 * z / M)) := by
    rw [jacobiTheta₂'_term, jacobiTheta₂_term]
    rw [mul_assoc (2 * π * I)]
    congr 3
    ring
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [e, norm_mul, norm_mul, norm_mul (2 * π * I), h2, norm_mul, mul_comm ‖(n : ℂ)‖ ‖c n‖,
    mul_assoc]
  have h3 : 0 ≤ ‖(n : ℂ)‖ * ‖cexp (π * I * (n : ℂ) ^ 2 * z / M)‖ := by positivity
  have h4 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  calc ‖c n‖ * (‖(n : ℂ)‖ * ‖cexp (π * I * (n : ℂ) ^ 2 * z / M)‖)
      ≤ (∑ a ∈ Finset.range M, ‖c a‖) *
        (‖(n : ℂ)‖ * ‖cexp (π * I * (n : ℂ) ^ 2 * z / M)‖) :=
        mul_le_mul_of_nonneg_right hc h3
    _ ≤ (∑ a ∈ Finset.range M, ‖c a‖) *
        (2 * π * (‖(n : ℂ)‖ * ‖cexp (π * I * (n : ℂ) ^ 2 * z / M)‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        exact le_mul_of_one_le_left h3 h4

/-- The series of `F_c` converges absolutely for periodic `c`. -/
lemma summable_oddChar_nat {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦ (n : ℂ) * c n * cexp (π * I * (n : ℂ) ^ 2 * z / M) := by
  have h := (summable_oddChar_int hM hper hz).comp_injective Nat.cast_injective
  simpa [Function.comp_def] using h

/-- `F_c` is linear in `c`. -/
lemma oddCharTheta_lin {M : ℕ} (hM : 0 < M) {c d : ℤ → ℂ} (hc : Function.Periodic c (M : ℤ))
    (hd : Function.Periodic d (M : ℤ)) (α β : ℂ) {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta M (fun n ↦ α * c n + β * d n) z =
      α * oddCharTheta M c z + β * oddCharTheta M d z := by
  simp only [oddCharTheta]
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((summable_oddChar_nat hM hc hz).mul_left α).tsum_add
    ((summable_oddChar_nat hM hd hz).mul_left β)]
  refine tsum_congr fun n ↦ ?_
  ring

/-- `F_{−c} = −F_c`. -/
lemma oddCharTheta_neg (M : ℕ) (c : ℤ → ℂ) (z : ℂ) :
    oddCharTheta M (fun n ↦ -c n) z = -oddCharTheta M c z := by
  simp only [oddCharTheta]
  rw [← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  ring

/-- A signed derivative theta series of a residue class mod `M` in the classes mod `2M`:
`Σ_{n∈ℤ} σⁿ·(Mn + j)·e^{πi(Mn+j)²z/(2M)} = D_{2M,j}(z) + σ·D_{2M,j+M}(z)` for `σ = ±1`. -/
theorem tsum_sign_thetaResDeriv {M : ℕ} (hM : 0 < M) {σ : ℂ} (hσ : σ ^ 2 = 1) (j : ℤ) {z : ℂ}
    (hz : 0 < z.im) :
    ∑' n : ℤ, σ ^ n * ((M * n + j : ℤ) : ℂ) *
        cexp (π * I * ((M * n + j : ℤ) : ℂ) ^ 2 * z / (2 * M : ℕ)) =
      thetaResDeriv (2 * M) j z + σ * thetaResDeriv (2 * M) (j + M) z := by
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h] at hσ; norm_num at hσ
  have hσn : ‖σ‖ = 1 := by
    have h1 : ‖σ‖ ^ 2 = 1 := by rw [← norm_pow, hσ, norm_one]
    have h2 : (‖σ‖ - 1) * (‖σ‖ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith [norm_nonneg σ]
  have h2M : 0 < 2 * M := by omega
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  set f : ℤ → ℂ := fun n ↦ σ ^ n * ((M * n + j : ℤ) : ℂ) *
    cexp (π * I * ((M * n + j : ℤ) : ℂ) ^ 2 * z / (2 * M : ℕ)) with hf
  have hfs : Summable f := by
    have hG := summable_oddChar_int h2M (c := fun _ ↦ 1) (fun _ ↦ rfl) hz
    have hinj : Function.Injective fun n : ℤ ↦ (M : ℤ) * n + j := fun a b h ↦ by
      have h' : (M : ℤ) * a = M * b := by simpa using h
      exact mul_left_cancel₀ hMz h'
    refine (hG.comp_injective hinj).norm.of_norm_bounded fun n ↦ le_of_eq ?_
    simp only [hf, Function.comp_def, norm_mul, norm_zpow, hσn, one_zpow, one_mul, mul_one]
  have e2 : ∀ k : ℤ, σ ^ (2 * k) = 1 := fun k ↦ by
    rw [zpow_mul, zpow_two, ← pow_two, hσ, one_zpow]
  rw [tsum_int_residue (show 0 < 2 by norm_num) hfs, Finset.sum_range_succ,
    Finset.sum_range_one, thetaResDeriv, thetaResDeriv, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    simp only [hf, Nat.cast_zero, add_zero, Nat.cast_ofNat, e2, one_mul]
    rw [show (M : ℤ) * (2 * k) + j = ((2 * M : ℕ) : ℤ) * k + j by push_cast; ring]
  · refine tsum_congr fun k ↦ ?_
    simp only [hf, Nat.cast_one, Nat.cast_ofNat, zpow_add₀ hσ0, e2, one_mul, zpow_one]
    rw [show (M : ℤ) * (2 * k + 1) + j = ((2 * M : ℕ) : ℤ) * k + (j + M) by push_cast; ring]
    ring

/-- `F_c = ½·Σ_{a mod M} c(a)·D_{M,a}` for an odd `M`-periodic `c`. -/
theorem oddCharTheta_eq_sum {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ}
    (hper : Function.Periodic c (M : ℤ)) (hodd : ∀ n, c (-n) = -c n) {z : ℂ}
    (hz : 0 < z.im) :
    oddCharTheta M c z = 1 / 2 * ∑ a ∈ Finset.range M, c a * thetaResDeriv M a z := by
  set G : ℤ → ℂ := fun n ↦ (n : ℂ) * c n * cexp (π * I * (n : ℂ) ^ 2 * z / M) with hG
  have hGs : Summable G := summable_oddChar_int hM hper hz
  have h1 : ∑' n : ℤ, G n = ∑ a ∈ Finset.range M, c a * thetaResDeriv M a z := by
    rw [tsum_int_residue hM hGs]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [thetaResDeriv, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hc : c (M * k + a) = c a := by
      have h := hper.int_mul k a
      simp only [Int.cast_id] at h
      rw [← h]; congr 1; ring
    simp only [hG, hc]
    ring
  have h2 := hGs.hasSum.nat_add_neg
  have h3 : ∀ n : ℕ, G n + G (-n) =
      2 * ((n : ℂ) * c n * cexp (π * I * (n : ℂ) ^ 2 * z / M)) := by
    intro n
    simp only [hG, hodd, Int.cast_neg, Int.cast_natCast, neg_sq]
    ring
  have h4 : G 0 = 0 := by simp [hG]
  simp only [h3] at h2
  rw [h4, add_zero, h1] at h2
  have h5 := h2.tsum_eq
  rw [tsum_mul_left] at h5
  rw [oddCharTheta, ← h5]
  ring

/-- `ĉ` is `M`-periodic. -/
lemma oddCharHat_periodic (M : ℕ) (c : ℤ → ℂ) :
    Function.Periodic (oddCharHat M c) (M : ℤ) := by
  intro m
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [oddCharHat]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← cexp_add_int_mul (2 * π * I * m * a / M) a]
  congr 2
  push_cast
  field_simp

/-- `ĉ` is odd for an odd `M`-periodic `c`. -/
lemma oddCharHat_odd {M : ℕ} {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    (hodd : ∀ n, c (-n) = -c n) (m : ℤ) : oddCharHat M c (-m) = -oddCharHat M c m := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [oddCharHat]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hh : Function.Periodic
      (fun a : ℤ ↦ c a * cexp (2 * π * I * ((-m : ℤ) : ℂ) * (a : ℂ) / M)) (M : ℤ) := by
    intro a
    simp only [hper a]
    rw [← cexp_add_int_mul (2 * π * I * ((-m : ℤ) : ℂ) * (a : ℂ) / M) (-m)]
    congr 2
    push_cast
    field_simp
    ring
  have h1 := sum_range_periodic_neg hh
  simp only [Int.cast_natCast] at h1
  simp only [oddCharHat]
  rw [← h1, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hodd]
  push_cast
  ring_nf

/-- The sine form of `ĉ` for an odd `M`-periodic `c`:
`ĉ(m) = (1/√M)·Σ_{a mod M} c(a)·sin(2πma/M)`. -/
theorem oddCharHat_eq_sin {M : ℕ} {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    (hodd : ∀ n, c (-n) = -c n) (m : ℤ) :
    oddCharHat M c m =
      1 / (√M : ℝ) * ∑ a ∈ Finset.range M, c a * (Real.sin (2 * π * m * a / M) : ℝ) := by
  have h2 : oddCharHat M c m = (oddCharHat M c m - oddCharHat M c (-m)) / 2 := by
    rw [oddCharHat_odd hper hodd]; ring
  have h3 : ∀ a : ℕ, cexp (2 * π * I * m * a / M) - cexp (2 * π * I * ((-m : ℤ) : ℂ) * a / M) =
      2 * I * (Real.sin (2 * π * m * a / M) : ℝ) := by
    intro a
    rw [show 2 * π * I * (m : ℂ) * a / M = ((2 * π * m * a / M : ℝ) : ℂ) * I by push_cast; ring,
      show 2 * π * I * ((-m : ℤ) : ℂ) * a / M = ((-(2 * π * m * a / M) : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h2]
  simp only [oddCharHat]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, h3]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  linear_combination (-(c a * (Real.sin (2 * π * m * a / M) : ℝ)) / (√M : ℝ)) * I_sq

/-- **The `S`-law of `F_c`** (Poisson summation for `x·e^{−πtx²}` in the residue classes mod
`M`): for an odd `M`-periodic `c` and `Im z > 0`, `F_ĉ(−1/z) = (−iz)^{3/2}·F_c(z)` with the
principal power. -/
theorem oddCharTheta_S {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ} (hper : Function.Periodic c (M : ℤ))
    (hodd : ∀ n, c (-n) = -c n) {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta M (oddCharHat M c) (-1 / z) =
      (-I * z) ^ ((3 : ℂ) / 2) * oddCharTheta M c z := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have hw : 0 < (-1 / z).im := by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr hz0)
  rw [oddCharTheta_eq_sum hM (oddCharHat_periodic M c) (oddCharHat_odd hper hodd) hw,
    oddCharTheta_eq_sum hM hper hodd hz]
  calc 1 / 2 * ∑ b ∈ Finset.range M, oddCharHat M c b * thetaResDeriv M b (-1 / z)
      = 1 / 2 * ∑ b ∈ Finset.range M, ∑ a ∈ Finset.range M, c a * (-I / (√M : ℝ) *
          (cexp (2 * π * I * (a : ℤ) * b / M) * thetaResDeriv M b (-1 / z))) := by
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [oddCharHat, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show 2 * π * I * ((b : ℤ) : ℂ) * a / M = 2 * π * I * ((a : ℤ) : ℂ) * b / M by
          push_cast; ring]
        ring
    _ = 1 / 2 * ∑ a ∈ Finset.range M, c a * ((-I * z) ^ ((3 : ℂ) / 2) *
          thetaResDeriv M a z) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, thetaResDeriv_S hM a hz]
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring

/-- The `S`-law of `F_c` in the form `F_c(z) = (−iz)^{−3/2}·F_ĉ(−1/z)`. -/
theorem oddCharTheta_S_inv {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ}
    (hper : Function.Periodic c (M : ℤ)) (hodd : ∀ n, c (-n) = -c n) {z : ℂ}
    (hz : 0 < z.im) :
    oddCharTheta M c z =
      (-I * z) ^ (-(3 : ℂ) / 2) * oddCharTheta M (oddCharHat M c) (-1 / z) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have hu0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz0
  have h0 : (-I * z) ^ ((3 : ℂ) / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hu0 h.1
  rw [oddCharTheta_S hM hper hodd hz, neg_div, cpow_neg, inv_mul_cancel_left₀ h0]

/-- `F_c` is exponentially small at `i∞`: for a bounded `c` and `Y > 0` there is `C ≥ 0` with
`|F_c(w)| ≤ C·e^{−π·Im w/M}` for all `w` with `Im w ≥ Y`. -/
theorem oddCharTheta_norm_le {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ} {B : ℝ}
    (hB : ∀ n, ‖c n‖ ≤ B) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : ℂ, Y ≤ w.im → ‖oddCharTheta M c w‖ ≤ C * Real.exp (-π * w.im / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set r : ℝ := π * Y / M with hr
  have hr0 : 0 < r := by positivity
  have hs : Summable fun n : ℕ ↦ B * ((n : ℝ) * Real.exp (-r * ((n : ℝ) ^ 2 - 1))) := by
    have h0 := (Real.summable_pow_mul_exp_neg_nat_mul 1 hr0).mul_left (B * Real.exp r)
    refine h0.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    have h1 : -r * ((n : ℝ) ^ 2 - 1) ≤ r + -r * n := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
      nlinarith
    calc B * ((n : ℝ) * Real.exp (-r * ((n : ℝ) ^ 2 - 1)))
        ≤ B * ((n : ℝ) * Real.exp (r + -r * n)) := by gcongr
      _ = B * Real.exp r * ((n : ℝ) ^ 1 * Real.exp (-r * n)) := by
        rw [Real.exp_add]; ring
  refine ⟨∑' n : ℕ, B * ((n : ℝ) * Real.exp (-r * ((n : ℝ) ^ 2 - 1))),
    tsum_nonneg fun n ↦ by positivity, fun w hw ↦ ?_⟩
  refine tsum_of_norm_bounded (hs.hasSum.mul_right _) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have e := norm_cexp_pi_I_sq n w M
  rw [ofReal_natCast] at e
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
  have h3 : π * Y / M * ((n : ℝ) ^ 2 - 1) ≤ π * w.im / M * ((n : ℝ) ^ 2 - 1) := by gcongr
  have key : Real.exp (-π * (n : ℝ) ^ 2 * w.im / M) ≤
      Real.exp (-r * ((n : ℝ) ^ 2 - 1)) * Real.exp (-π * w.im / M) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : -π * (n : ℝ) ^ 2 * w.im / M =
        -(π * w.im / M * ((n : ℝ) ^ 2 - 1)) + -π * w.im / M := by ring
    rw [e1, hr]
    linarith
  rw [norm_mul, norm_mul, e, Complex.norm_natCast]
  calc (n : ℝ) * ‖c n‖ * Real.exp (-π * (n : ℝ) ^ 2 * w.im / M)
      ≤ (n : ℝ) * B * (Real.exp (-r * ((n : ℝ) ^ 2 - 1)) * Real.exp (-π * w.im / M)) := by
        gcongr
        exact hB n
    _ = _ := by ring

/-! ## Sines at the multiples of `π/6` and `π/5` -/

/-- The coefficient of `√3/2` in `sin(kπ/6)`. -/
def sinSixA (k : ℤ) : ℤ :=
  if k % 12 = 2 ∨ k % 12 = 4 then 1 else if k % 12 = 8 ∨ k % 12 = 10 then -1 else 0

/-- The coefficient of `1/2` in `sin(kπ/6)`. -/
def sinSixB (k : ℤ) : ℤ :=
  if k % 12 = 1 ∨ k % 12 = 5 then 1 else if k % 12 = 7 ∨ k % 12 = 11 then -1 else
    if k % 12 = 3 then 2 else if k % 12 = 9 then -2 else 0

/-- The coefficient of `sin(π/5)` in `sin(kπ/5)`. -/
def sinFiveA (k : ℤ) : ℤ :=
  if k % 10 = 1 ∨ k % 10 = 4 then 1 else if k % 10 = 6 ∨ k % 10 = 9 then -1 else 0

/-- The coefficient of `sin(2π/5)` in `sin(kπ/5)`. -/
def sinFiveB (k : ℤ) : ℤ :=
  if k % 10 = 2 ∨ k % 10 = 3 then 1 else if k % 10 = 7 ∨ k % 10 = 8 then -1 else 0

/-- `sinSixA` depends on `k mod 12` only. -/
lemma sinSixA_congr {k l : ℤ} (h : k % 12 = l % 12) : sinSixA k = sinSixA l := by
  rw [sinSixA, sinSixA, h]

/-- `sinSixB` depends on `k mod 12` only. -/
lemma sinSixB_congr {k l : ℤ} (h : k % 12 = l % 12) : sinSixB k = sinSixB l := by
  rw [sinSixB, sinSixB, h]

/-- `sinFiveA` depends on `k mod 10` only. -/
lemma sinFiveA_congr {k l : ℤ} (h : k % 10 = l % 10) : sinFiveA k = sinFiveA l := by
  rw [sinFiveA, sinFiveA, h]

/-- `sinFiveB` depends on `k mod 10` only. -/
lemma sinFiveB_congr {k l : ℤ} (h : k % 10 = l % 10) : sinFiveB k = sinFiveB l := by
  rw [sinFiveB, sinFiveB, h]

/-- `sin(kπ/6) = (√3/2)·A(k) + (1/2)·B(k)` for integer `k`, with the integer-valued functions
`A = sinSixA`, `B = sinSixB` of `k mod 12`. -/
theorem sin_int_mul_pi_div_six (k : ℤ) :
    Real.sin (k * π / 6) = √3 / 2 * sinSixA k + 1 / 2 * sinSixB k := by
  have h1 : (k : ℝ) * π / 6 = ((k % 12 : ℤ) : ℝ) * π / 6 + ((k / 12 : ℤ) : ℝ) * (2 * π) := by
    have := Int.emod_add_mul_ediv k 12
    have h2 : (k : ℝ) = ((k % 12 : ℤ) : ℝ) + 12 * ((k / 12 : ℤ) : ℝ) := by exact_mod_cast this.symm
    rw [h2]; ring
  rw [h1, Real.sin_add_int_mul_two_pi, sinSixA, sinSixB]
  have hr0 := Int.emod_nonneg k (show (12 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 12 by norm_num)
  generalize k % 12 = r at hr0 hr1
  have s2 : Real.sin (2 * π / 6) = √3 / 2 := by
    rw [show 2 * π / 6 = π / 3 by ring, Real.sin_pi_div_three]
  have s3 : Real.sin (3 * π / 6) = 1 := by
    rw [show 3 * π / 6 = π / 2 by ring, Real.sin_pi_div_two]
  have s4 : Real.sin (4 * π / 6) = √3 / 2 := by
    rw [show 4 * π / 6 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have s5 : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have s7 : Real.sin (7 * π / 6) = -(1 / 2) := by
    rw [show 7 * π / 6 = π / 6 + π by ring, Real.sin_add_pi, Real.sin_pi_div_six]
  have s8 : Real.sin (8 * π / 6) = -(√3 / 2) := by
    rw [show 8 * π / 6 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have s9 : Real.sin (9 * π / 6) = -1 := by
    rw [show 9 * π / 6 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have s10 : Real.sin (10 * π / 6) = -(√3 / 2) := by
    rw [show 10 * π / 6 = 2 * π - π / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have s11 : Real.sin (11 * π / 6) = -(1 / 2) := by
    rw [show 11 * π / 6 = 2 * π - π / 6 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_six]
  have s6 : Real.sin (6 * π / 6) = 0 := by
    rw [show 6 * π / 6 = π by ring, Real.sin_pi]
  have s1 : Real.sin (1 * π / 6) = 1 / 2 := by rw [one_mul, Real.sin_pi_div_six]
  interval_cases r <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- `sin(kπ/5) = sin(π/5)·A(k) + sin(2π/5)·B(k)` for integer `k`, with the integer-valued
functions `A = sinFiveA`, `B = sinFiveB` of `k mod 10`. -/
theorem sin_int_mul_pi_div_five (k : ℤ) :
    Real.sin (k * π / 5) =
      Real.sin (π / 5) * sinFiveA k + Real.sin (2 * π / 5) * sinFiveB k := by
  have h1 : (k : ℝ) * π / 5 = ((k % 10 : ℤ) : ℝ) * π / 5 + ((k / 10 : ℤ) : ℝ) * (2 * π) := by
    have := Int.emod_add_mul_ediv k 10
    have h2 : (k : ℝ) = ((k % 10 : ℤ) : ℝ) + 10 * ((k / 10 : ℤ) : ℝ) := by exact_mod_cast this.symm
    rw [h2]; ring
  rw [h1, Real.sin_add_int_mul_two_pi, sinFiveA, sinFiveB]
  have hr0 := Int.emod_nonneg k (show (10 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 10 by norm_num)
  generalize k % 10 = r at hr0 hr1
  have s1 : Real.sin (1 * π / 5) = Real.sin (π / 5) := by rw [one_mul]
  have s3 : Real.sin (3 * π / 5) = Real.sin (2 * π / 5) := by
    rw [show 3 * π / 5 = π - 2 * π / 5 by ring, Real.sin_pi_sub]
  have s4 : Real.sin (4 * π / 5) = Real.sin (π / 5) := by
    rw [show 4 * π / 5 = π - π / 5 by ring, Real.sin_pi_sub]
  have s5 : Real.sin (5 * π / 5) = 0 := by
    rw [show 5 * π / 5 = π by ring, Real.sin_pi]
  have s6 : Real.sin (6 * π / 5) = -Real.sin (π / 5) := by
    rw [show 6 * π / 5 = π / 5 + π by ring, Real.sin_add_pi]
  have s7 : Real.sin (7 * π / 5) = -Real.sin (2 * π / 5) := by
    rw [show 7 * π / 5 = 2 * π / 5 + π by ring, Real.sin_add_pi]
  have s8 : Real.sin (8 * π / 5) = -Real.sin (2 * π / 5) := by
    rw [show 8 * π / 5 = 2 * π - 2 * π / 5 by ring, Real.sin_two_pi_sub]
  have s9 : Real.sin (9 * π / 5) = -Real.sin (π / 5) := by
    rw [show 9 * π / 5 = 2 * π - π / 5 by ring, Real.sin_two_pi_sub]
  interval_cases r <;> norm_num [s1, s3, s4, s5, s6, s7, s8, s9]

end QSeries.Modular
