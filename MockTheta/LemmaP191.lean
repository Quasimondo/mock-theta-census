module

public import MockTheta.LemmaP185
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v190: Lemma P191, the product `(z; Q)_∞` to every order

For `τ ∈ 𝒮`, `Q = e^{−2τ}`, `|z| ≤ 1`, `z ≠ 1`:
`log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)! +
R_K(z, τ)` with `|R_K| ≤ C_K|τ|^{2K−1}/|1 − z|^{2K−1}`.

For `|z| < 1`, `R_K = Σ_{m≥1} zᵐf(m)` with `f(x) = r_K(2τx)/x`, and `N = 2K − 1` summations by
parts give `R_K = Σ_{i<N} ζ^{i+1}Δ^if(1) + ζ^N Σ_m zᵐΔ^Nf(m)`, `ζ = z/(1 − z)`. By the partial
fractions of `1/(1 − e^{−y})` and `ζ(2k)`, `f(x) = Σ_n w_n(x)` with
`|w_n(x)| ≤ C|τ|^{2K−1}x^{2K−2}/c_n`
(the first `K − 1` terms of each geometric series are the Bernoulli terms), and
`Δ^Nf = Σ_n Δ^Nu_n`, `u_n(x) = (1/(2πi(n + 1)))(1/(x − a_n) − 1/(x + a_n))`, `a_n = iπ(n + 1)/τ`
(the polynomial part has degree `< N`). The exact `N`-th difference of `1/(x − a)` and
`|x − a| ≥ (x + |a|)/12` for the poles give `Σ_m |Δ^Nf(m)| = O(|τ|^N)`. The unit circle follows by
radial continuity.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped fwdDiff

noncomputable section

namespace MockTheta.V190

/-! ### Summation by parts -/

/-- Polynomially bounded sequences. -/
def PB (F : ℕ → ℂ) : Prop := ∃ C : ℝ, ∃ p : ℕ, ∀ m : ℕ, ‖F m‖ ≤ C * ((m : ℝ) + 1) ^ p

lemma PB.nonneg {F : ℕ → ℂ} {C : ℝ} {p : ℕ} (h : ∀ m : ℕ, ‖F m‖ ≤ C * ((m : ℝ) + 1) ^ p) :
    0 ≤ C := by
  have := (norm_nonneg _).trans (h 0); simpa using this

lemma PB.shift {F : ℕ → ℂ} (h : PB F) : PB fun m ↦ F (m + 1) := by
  obtain ⟨C, p, hC⟩ := h
  have hC0 := PB.nonneg hC
  refine ⟨C * 2 ^ p, p, fun m ↦ (hC (m + 1)).trans ?_⟩
  push_cast
  calc C * ((m : ℝ) + 1 + 1) ^ p ≤ C * (2 * ((m : ℝ) + 1)) ^ p := by gcongr; linarith
    _ = _ := by rw [mul_pow]; ring

lemma PB.sub {F G : ℕ → ℂ} (hF : PB F) (hG : PB G) : PB fun m ↦ F m - G m := by
  obtain ⟨C1, p1, h1⟩ := hF
  obtain ⟨C2, p2, h2⟩ := hG
  have hC1 := PB.nonneg h1
  have hC2 := PB.nonneg h2
  refine ⟨C1 + C2, max p1 p2, fun m ↦ (norm_sub_le _ _).trans ?_⟩
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [m.cast_nonneg (α := ℝ)]
  have e1 : ((m : ℝ) + 1) ^ p1 ≤ ((m : ℝ) + 1) ^ max p1 p2 := pow_le_pow_right₀ hm (le_max_left _ _)
  have e2 : ((m : ℝ) + 1) ^ p2 ≤ ((m : ℝ) + 1) ^ max p1 p2 :=
    pow_le_pow_right₀ hm (le_max_right _ _)
  nlinarith [h1 m, h2 m]

lemma PB.fwdDiff {F : ℕ → ℂ} (h : PB F) : PB (Δ_[1] F) := h.shift.sub h

lemma PB.iter {F : ℕ → ℂ} (h : PB F) (i : ℕ) : PB (Δ_[1]^[i] F) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.fwdDiff

lemma PB.summable_norm {F : ℕ → ℂ} (h : PB F) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m ↦ ‖z ^ (m + 1) * F m‖ := by
  obtain ⟨C, p, hC⟩ := h
  have hs := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one p (r := ‖z‖) (by simpa using hz))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hs.mul_left C)
  rw [norm_mul, norm_pow]
  push_cast
  calc ‖z‖ ^ (m + 1) * ‖F m‖ ≤ ‖z‖ ^ (m + 1) * (C * ((m : ℝ) + 1) ^ p) := by gcongr; exact hC m
    _ = _ := by ring

lemma PB.summable {F : ℕ → ℂ} (h : PB F) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m ↦ z ^ (m + 1) * F m :=
  (h.summable_norm hz).of_norm

/-- One summation by parts: `(1 − z)Σ z^{m+1}F(m) = zF(0) + zΣ z^{m+1}ΔF(m)`. -/
lemma sbp_step {F : ℕ → ℂ} (hF : PB F) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - z) * ∑' m, z ^ (m + 1) * F m =
      z * F 0 + z * ∑' m, z ^ (m + 1) * Δ_[1] F m := by
  have h0 := (hF.summable hz).hasSum
  have h1 := (hF.shift.summable hz).hasSum
  have h2 : HasSum (fun m ↦ z ^ (m + 1 + 1) * F (m + 1)) (∑' m, z ^ (m + 1) * F m - z * F 0) := by
    have := (hasSum_nat_add_iff' 1).2 h0
    simpa using this
  have h3 : HasSum (fun m ↦ z ^ (m + 1 + 1) * F (m + 1)) (z * ∑' m, z ^ (m + 1) * F (m + 1)) := by
    convert h1.mul_left z using 1; funext m; ring
  have e := h2.unique h3
  have h4 : ∑' m, z ^ (m + 1) * Δ_[1] F m =
      ∑' m, z ^ (m + 1) * F (m + 1) - ∑' m, z ^ (m + 1) * F m := by
    rw [← (h1.sub h0).tsum_eq]
    congr 1; funext m; simp only [fwdDiff]; ring
  rw [h4]
  linear_combination e

/-- `N` summations by parts, with `ζ = z/(1 − z)`. -/
lemma sbp_iter {F : ℕ → ℂ} (hF : PB F) {z : ℂ} (hz : ‖z‖ < 1) (N : ℕ) :
    ∑' m, z ^ (m + 1) * F m = ∑ i ∈ Finset.range N, (z / (1 - z)) ^ (i + 1) * Δ_[1]^[i] F 0 +
      (z / (1 - z)) ^ N * ∑' m, z ^ (m + 1) * Δ_[1]^[N] F m := by
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hz; exact lt_irrefl _ hz
  induction N generalizing F with
  | zero => simp
  | succ N ih =>
    have hs := sbp_step hF hz
    have e1 : ∑' m, z ^ (m + 1) * F m =
        z / (1 - z) * F 0 + z / (1 - z) * ∑' m, z ^ (m + 1) * Δ_[1] F m := by
      field_simp; linear_combination hs
    rw [e1, ih hF.fwdDiff, Finset.sum_range_succ', Function.iterate_succ_apply]
    have hS : ∑ k ∈ Finset.range N, (z / (1 - z)) ^ (k + 1 + 1) * Δ_[1]^[k + 1] F 0 =
        z / (1 - z) * ∑ i ∈ Finset.range N, (z / (1 - z)) ^ (i + 1) * Δ_[1]^[i] (Δ_[1] F) 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.iterate_succ_apply]; ring
    rw [hS, Function.iterate_zero_apply]
    ring


/-! ### Finite differences of functions on `ℂ` -/

/-- `Δ^N g(x) = Σ_k (−1)^{N−k}·C(N, k)·g(x + k)`. -/
def DN (N : ℕ) (g : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), ((-1 : ℂ) ^ (N - k) * N.choose k) * g (x + k)

lemma fwdDiff_iter_eq_DN (N : ℕ) (g : ℂ → ℂ) (x : ℂ) : Δ_[1]^[N] g x = DN N g x := by
  rw [fwdDiff_iter_eq_sum_shift, DN]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul]; push_cast; simp

lemma fwdDiff_iter_nat (N : ℕ) (g : ℂ → ℂ) (m : ℕ) :
    Δ_[1]^[N] (fun m : ℕ ↦ g ((m : ℂ) + 1)) m = DN N g ((m : ℂ) + 1) := by
  rw [fwdDiff_iter_eq_sum_shift, DN]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, smul_eq_mul, mul_one]; push_cast
  congr 2; ring

lemma DN_pow_eq_zero {N j : ℕ} (h : j < N) (x : ℂ) : DN N (fun x ↦ x ^ j) x = 0 := by
  rw [← fwdDiff_iter_eq_DN, fwdDiff_iter_pow_eq_zero_of_lt h]; rfl

lemma DN_add (N : ℕ) (g h : ℂ → ℂ) (x : ℂ) :
    DN N (fun x ↦ g x + h x) x = DN N g x + DN N h x := by
  simp only [DN, mul_add, Finset.sum_add_distrib]

lemma DN_smul (N : ℕ) (c : ℂ) (g : ℂ → ℂ) (x : ℂ) : DN N (fun x ↦ c * g x) x = c * DN N g x := by
  simp only [DN, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

lemma DN_sub (N : ℕ) (g h : ℂ → ℂ) (x : ℂ) :
    DN N (fun x ↦ g x - h x) x = DN N g x - DN N h x := by
  simp only [DN, mul_sub, Finset.sum_sub_distrib]

lemma DN_sum (N : ℕ) {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (x : ℂ) :
    DN N (fun x ↦ ∑ i ∈ s, g i x) x = ∑ i ∈ s, DN N (g i) x := by
  simp only [DN, Finset.mul_sum]; exact Finset.sum_comm

lemma norm_DN_le (N : ℕ) (g : ℂ → ℂ) (x : ℂ) {B : ℝ} (hB : ∀ k ≤ N, ‖g (x + k)‖ ≤ B) :
    ‖DN N g x‖ ≤ 2 ^ N * B := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ Finset.range (N + 1), ‖((-1 : ℂ) ^ (N - k) * N.choose k) * g (x + k)‖ ≤
      N.choose k * B := fun k hk ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hB k (by simpa [Nat.lt_succ_iff] using hk)) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [← Finset.sum_mul]; norm_cast; rw [Nat.sum_range_choose]

/-! ### `Li_{−n}` as a rational function -/

/-- `Li_{−n}(z) = Σ_{i ≤ n} ζ^{i+1}·Δ^i[xⁿ](1)`, `ζ = z/(1 − z)`: a rational function with its
only pole at `z = 1`, equal to `Σ_{m≥1} mⁿzᵐ` for `|z| < 1` (`hasSum_Lneg`). -/
def Lneg (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), (z / (1 - z)) ^ (i + 1) * DN i (fun x ↦ x ^ n) 1

lemma PB_pow (n : ℕ) : PB fun m : ℕ ↦ ((m : ℂ) + 1) ^ n :=
  ⟨1, n, fun m ↦ by
    rw [norm_pow, one_mul]
    exact le_of_eq (by norm_cast)⟩

lemma hasSum_Lneg {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) * ((m : ℂ) + 1) ^ n) (Lneg n z) := by
  have h := (PB_pow n).summable hz
  convert h.hasSum using 1
  rw [sbp_iter (PB_pow n) hz (n + 1)]
  have h0 : ∀ m, Δ_[1]^[n + 1] (fun m : ℕ ↦ ((m : ℂ) + 1) ^ n) m = 0 := fun m ↦ by
    rw [fwdDiff_iter_nat (g := fun x ↦ x ^ n)]; exact DN_pow_eq_zero (by omega) _
  simp only [h0, mul_zero, tsum_zero, add_zero, Lneg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fwdDiff_iter_nat (g := fun x ↦ x ^ n)]; push_cast; rw [zero_add]

lemma continuousAt_Lneg (n : ℕ) {z : ℂ} (hz : z ≠ 1) : ContinuousAt (Lneg n) z := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hζ : ContinuousAt (fun w : ℂ ↦ w / (1 - w)) z := by
    fun_prop (disch := exact h1)
  have e : Lneg n = fun w ↦ ∑ i ∈ Finset.range (n + 1),
      (w / (1 - w)) ^ (i + 1) * DN i (fun x ↦ x ^ n) 1 := rfl
  rw [e]
  exact tendsto_finsetSum _ fun i _ ↦ (hζ.pow _).mul continuousAt_const


/-! ### Bernoulli numbers and partial fractions -/

/-- `B_{2k}/(2k)!`. -/
def bc (k : ℕ) : ℂ := (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)

/-- `Σ_n 1/c_n^k = (−1)^{k+1}B_{2k}/(2·(2k)!)`, `c_n = 4π²(n + 1)²`. -/
lemma hasSum_inv_cn_pow {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ ↦ (1 : ℂ) / (V189.cn n : ℂ) ^ k) ((-1) ^ (k + 1) * bc k / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_zeta_nat hk)
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
    Nat.succ_ne_zero, or_self, not_false_eq_true, zero_pow, div_zero, sub_zero,
    Nat.cast_add, Nat.cast_one] at h
  have h2 := h.mul_left (1 / (4 * Real.pi ^ 2) ^ (k + 1))
  have hR : HasSum (fun n : ℕ ↦ 1 / V189.cn n ^ (k + 1))
      ((-1) ^ (k + 1 + 1) * (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) / 2) := by
    convert h2 using 1
    · funext n; simp only [V189.cn]; rw [mul_pow, ← pow_mul]; field_simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring_nf
      rw [show (2 : ℝ) ^ (k * 2) = 4 ^ k by rw [pow_mul']; norm_num]
  have hC := Complex.hasSum_ofReal.2 hR
  convert hC using 1
  · funext n; push_cast; rfl
  · simp only [bc]; push_cast; ring

lemma cn_ge_one (n : ℕ) : 1 ≤ V189.cn n := by
  unfold V189.cn
  have h1 : 1 ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have h2 : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- `a_n = iπ(n + 1)/τ`. -/
def aN (τ : ℂ) (n : ℕ) : ℂ := I * π * ((n : ℂ) + 1) / τ

/-- `u_n(x) = (1/(2πi(n + 1)))(1/(x − a_n) − 1/(x + a_n))`. -/
def Un (τ : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  1 / (2 * π * I * ((n : ℂ) + 1)) * (1 / (x - aN τ n) - 1 / (x + aN τ n))

lemma Sec_ne {τ : ℂ} (hτ : τ ∈ V189.Sec) : τ ≠ 0 := fun h ↦ by
  have := hτ.1; simp [h] at this

lemma Sec_mul_real {τ : ℂ} (hτ : τ ∈ V189.Sec) {x : ℝ} (hx : 0 < x) :
    2 * τ * (x : ℂ) ∈ V189.Sec := by
  have := V189.Sec_smul hτ (c := 2 * x) (by positivity)
  convert this using 1; push_cast; ring

lemma sq_add_cn_ne {y : ℂ} (hy : y ∈ V189.Sec) (n : ℕ) : y ^ 2 + (V189.cn n : ℂ) ≠ 0 := by
  intro h0
  have := V189.norm_sq_add_ge hy (V189.cn_pos n).le
  rw [h0, norm_zero] at this
  have := V189.cn_pos n; nlinarith [sq_nonneg ‖y‖]

lemma Un_eq {τ : ℂ} (hτ : τ ∈ V189.Sec) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Un τ n x = 4 * τ / ((2 * τ * x) ^ 2 + (V189.cn n : ℂ)) := by
  have hτ0 := Sec_ne hτ
  have hc := sq_add_cn_ne (Sec_mul_real hτ hx) n
  have hn : (n : ℂ) + 1 ≠ 0 := V210.succ_ne n
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hprod : ((x : ℂ) - aN τ n) * ((x : ℂ) + aN τ n) =
      ((2 * τ * x) ^ 2 + (V189.cn n : ℂ)) / (4 * τ ^ 2) := by
    rw [← V189.cn_cast]; simp only [aN]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hne : ((x : ℂ) - aN τ n) * ((x : ℂ) + aN τ n) ≠ 0 := by
    rw [hprod]; exact div_ne_zero hc (by simp [hτ0])
  have h1 : (x : ℂ) - aN τ n ≠ 0 := left_ne_zero_of_mul hne
  have h2 : (x : ℂ) + aN τ n ≠ 0 := right_ne_zero_of_mul hne
  have e : 1 / ((x : ℂ) - aN τ n) - 1 / ((x : ℂ) + aN τ n) =
      2 * aN τ n / (((x : ℂ) - aN τ n) * ((x : ℂ) + aN τ n)) := by
    field_simp; ring
  rw [Un, e, hprod]
  simp only [aN]
  field_simp

lemma hasSum_Un {τ : ℂ} (hτ : τ ∈ V189.Sec) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ Un τ n x) (V189.rr (2 * τ * x) / x) := by
  have h := (V189.hasSum_rr (Sec_mul_real hτ hx).1).div_const (x : ℂ)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  convert h using 1
  funext n
  rw [Un_eq hτ n hx]
  field_simp
  ring

/-- `f(x) = r(2τx)/x − Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}x^{2k−2}/(2k)!`. -/
def fK (K : ℕ) (τ x : ℂ) : ℂ :=
  V189.rr (2 * τ * x) / x -
    ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * x ^ (2 * j)

/-- The tail `4τ(−1)^{K−1}(2τx)^{2K−2}/(c_n^{K−1}((2τx)² + c_n))`. -/
def wK (K : ℕ) (τ : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  4 * τ * (-1) ^ (K - 1) * (2 * τ * x) ^ (2 * (K - 1)) /
    ((V189.cn n : ℂ) ^ (K - 1) * ((2 * τ * x) ^ 2 + (V189.cn n : ℂ)))

lemma geom_tail (τ Y c : ℂ) (hc : c ≠ 0) (hY : Y + c ≠ 0) (M : ℕ) :
    4 * τ / (Y + c) = ∑ j ∈ Finset.range M, 4 * τ * (-1) ^ j * Y ^ j / c ^ (j + 1) +
      4 * τ * (-1) ^ M * Y ^ M / (c ^ M * (Y + c)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, Finset.sum_range_succ]
    field_simp
    ring

lemma hasSum_wK {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ wK K τ n x) (fK K τ x) := by
  set Y := (2 * τ * (x : ℂ)) ^ 2
  have hB : ∀ j ∈ Finset.range (K - 1), HasSum
      (fun n : ℕ ↦ 4 * τ * (-1) ^ j * Y ^ j / (V189.cn n : ℂ) ^ (j + 1))
      (bc (j + 1) * (2 * τ) ^ (2 * j + 1) * (x : ℂ) ^ (2 * j)) := fun j _ ↦ by
    have h := (hasSum_inv_cn_pow (k := j + 1) (by omega)).mul_left (4 * τ * (-1) ^ j * Y ^ j)
    have hs : (-1 : ℂ) ^ j * (-1) ^ (j + 1 + 1) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨j + 1, by ring⟩
    convert h using 1
    · funext n; ring
    · simp only [Y, ← pow_mul]
      linear_combination (-(2 * τ * (2 * τ * (x : ℂ)) ^ (2 * j) * bc (j + 1))) * hs
  have hS := hasSum_sum hB
  have hU := hasSum_Un hτ hx
  convert hU.sub hS using 1
  · funext n
    rw [Un_eq hτ n hx, geom_tail τ Y (V189.cn n : ℂ)
      (Complex.ofReal_ne_zero.2 (V189.cn_pos n).ne') (sq_add_cn_ne (Sec_mul_real hτ hx) n) (K - 1)]
    simp only [wK, Y, ← pow_mul]
    ring
  · rfl


/-! ### Bounds -/

lemma norm_wK_le {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖wK K τ n x‖ ≤ 16 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) * (1 / V189.cn n) := by
  have hy := Sec_mul_real hτ hx
  have hc := V189.cn_pos n
  have hc1 := cn_ge_one n
  have h1 := V189.norm_sq_add_ge hy hc.le
  have h2 : V189.cn n / 4 ≤ ‖(2 * τ * (x : ℂ)) ^ 2 + (V189.cn n : ℂ)‖ :=
    le_trans (by nlinarith [sq_nonneg ‖2 * τ * (x : ℂ)‖]) h1
  have hn : ‖2 * τ * (x : ℂ)‖ = 2 * ‖τ‖ * x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_two]
  rw [wK, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg,
    norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le, hn,
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hcK : V189.cn n ^ (K - 1) * (V189.cn n / 4) ≤
      V189.cn n ^ (K - 1) * ‖(2 * τ * (x : ℂ)) ^ 2 + (V189.cn n : ℂ)‖ := by gcongr
  have hpos : 0 < V189.cn n ^ (K - 1) * (V189.cn n / 4) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hcK)]
  have hK1 : 1 ≤ V189.cn n ^ (K - 1) := one_le_pow₀ hc1
  calc 4 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1))
      = 16 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) * (1 / V189.cn n) *
          (V189.cn n ^ 0 * (V189.cn n / 4)) := by field_simp; ring
    _ ≤ 16 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) * (1 / V189.cn n) *
          (V189.cn n ^ (K - 1) * (V189.cn n / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hc1 (Nat.zero_le _)) (by positivity)) (by positivity)
    _ ≤ _ := by gcongr

lemma norm_fK_le {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖fK K τ x‖ ≤ 2 / 3 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1)) := by
  have h := (hasSum_wK hτ K hx).norm_le_of_bounded
    (V189.hasSum_inv_cn.mul_left (16 * ‖τ‖ * (2 * ‖τ‖ * x) ^ (2 * (K - 1))))
    (fun n ↦ norm_wK_le hτ K n hx)
  linarith

/-- `Δ^n[1/(x − a)] = (−1)^n·n!/∏_{i ≤ n}(x + i − a)`. -/
lemma DN_inv (n : ℕ) (a x : ℂ) (h : ∀ i ∈ Finset.range (n + 1), x + i - a ≠ 0) :
    DN n (fun x ↦ 1 / (x - a)) x =
      (-1) ^ n * n.factorial / ∏ i ∈ Finset.range (n + 1), (x + i - a) := by
  rw [← fwdDiff_iter_eq_DN]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h0 : ∀ i ∈ Finset.range (n + 1), x + i - a ≠ 0 := fun i hi ↦
      h i (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
    have h1 : ∀ i ∈ Finset.range (n + 1), x + 1 + i - a ≠ 0 := fun i hi ↦ by
      have := h (i + 1) (Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
      push_cast at this; convert this using 1; ring
    rw [Function.iterate_succ_apply']
    simp only [fwdDiff]
    rw [ih (x + 1) h1, ih x h0]
    have hP0 : ∏ i ∈ Finset.range (n + 1), (x + i - a) ≠ 0 := Finset.prod_ne_zero_iff.2 h0
    have hP1 : ∏ i ∈ Finset.range (n + 1), (x + 1 + i - a) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
    have eA : ∏ i ∈ Finset.range (n + 1 + 1), (x + i - a) =
        (x - a) * ∏ i ∈ Finset.range (n + 1), (x + 1 + i - a) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    have eB : ∏ i ∈ Finset.range (n + 1 + 1), (x + i - a) =
        (∏ i ∈ Finset.range (n + 1), (x + i - a)) * (x + (n + 1 : ℕ) - a) :=
      Finset.prod_range_succ _ _
    have hxa : x - a ≠ 0 := by have := h 0 (by simp); simpa using this
    have hl : x + (n + 1 : ℕ) - a ≠ 0 := h (n + 1) (by simp)
    rw [div_sub_div _ _ hP1 hP0, div_eq_div_iff (mul_ne_zero hP1 hP0)
      (by rw [eA]; exact mul_ne_zero hxa hP1)]
    have key : (∏ i ∈ Finset.range (n + 1), (x + 1 + i - a)) * (x - a) =
        (∏ i ∈ Finset.range (n + 1), (x + i - a)) * (x + (n + 1 : ℕ) - a) := by
      rw [mul_comm, ← eA, eB]
    rw [eB]
    push_cast at key ⊢
    rw [Nat.factorial_succ]; push_cast
    linear_combination (-((-1) ^ n * (n.factorial : ℂ) * (∏ i ∈ Finset.range (n + 1),
      (x + i - a)))) * key

/-- For real `X ≥ 0` and `‖a‖ ≤ 4|Im a|`: `|X − a| ≥ (X + |a|)/12`. -/
lemma norm_sub_ge {X : ℝ} (hX : 0 ≤ X) {a : ℂ} (ha : ‖a‖ ≤ 4 * |a.im|) :
    (X + ‖a‖) / 12 ≤ ‖(X : ℂ) - a‖ := by
  have h1 : |a.im| ≤ ‖(X : ℂ) - a‖ := by
    have := Complex.abs_im_le_norm ((X : ℂ) - a)
    simpa using this
  have h2 : X - ‖a‖ ≤ ‖(X : ℂ) - a‖ := by
    have := norm_sub_norm_le (X : ℂ) a
    rwa [Complex.norm_real, Real.norm_of_nonneg hX] at this
  rcases le_or_gt X (2 * ‖a‖) with h | h
  · linarith
  · linarith

lemma aN_norm (τ : ℂ) (n : ℕ) : ‖aN τ n‖ = π * ((n : ℝ) + 1) / ‖τ‖ := by
  rw [aN, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  congr 2
  rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]; push_cast; rfl

lemma aN_im {τ : ℂ} (hτ : τ ∈ V189.Sec) (n : ℕ) : ‖aN τ n‖ ≤ 4 * |(aN τ n).im| := by
  have hτ0 := Sec_ne hτ
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have him : (aN τ n).im = π * ((n : ℝ) + 1) * τ.re / ‖τ‖ ^ 2 := by
    rw [aN, Complex.div_im]
    have : (I * (π : ℂ) * ((n : ℂ) + 1)).re = 0 := by simp
    have h2 : (I * (π : ℂ) * ((n : ℂ) + 1)).im = π * ((n : ℝ) + 1) := by simp
    rw [this, h2, Complex.normSq_eq_norm_sq]; ring
  have h4 := V189.norm_le_four_re hτ
  rw [aN_norm, him, abs_of_nonneg (by have := hτ.1; positivity)]
  rw [div_le_iff₀ ht]
  have hp : 0 < π * ((n : ℝ) + 1) := by positivity
  calc π * ((n : ℝ) + 1) = π * ((n : ℝ) + 1) * ‖τ‖ ^ 2 / ‖τ‖ ^ 2 := by field_simp
    _ ≤ π * ((n : ℝ) + 1) * (‖τ‖ * (4 * τ.re)) / ‖τ‖ ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

/-- `Σ_{m<M} 1/(m + 1 + A)^{N+1} ≤ 1/A^N` for `A > 0`, `N ≥ 1`. -/
lemma sum_inv_pow_le {A : ℝ} (hA : 0 < A) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1 + A) ^ (N + 1) ≤ 1 / A ^ N := by
  have hterm : ∀ m : ℕ, 1 / ((m : ℝ) + 1 + A) ^ (N + 1) ≤
      1 / A ^ (N - 1) * (1 / ((m : ℝ) + A) - 1 / ((m + 1 : ℕ) + A)) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    have e : 1 / ((m : ℝ) + A) - 1 / ((m : ℝ) + 1 + A) =
        1 / (((m : ℝ) + A) * ((m : ℝ) + 1 + A)) := by
      field_simp; ring
    rw [e, one_div_mul_one_div, show N + 1 = (N - 1) + 2 by omega, pow_add]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : A ^ (N - 1) ≤ ((m : ℝ) + 1 + A) ^ (N - 1) := pow_le_pow_left₀ hA.le (by linarith) _
    have h2 : ((m : ℝ) + A) * ((m : ℝ) + 1 + A) ≤ ((m : ℝ) + 1 + A) ^ 2 := by nlinarith
    calc A ^ (N - 1) * (((m : ℝ) + A) * ((m : ℝ) + 1 + A))
        ≤ ((m : ℝ) + 1 + A) ^ (N - 1) * ((m : ℝ) + 1 + A) ^ 2 := by gcongr
      _ = _ := rfl
  calc ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1 + A) ^ (N + 1)
      ≤ ∑ m ∈ Finset.range M, 1 / A ^ (N - 1) * (1 / ((m : ℝ) + A) - 1 / ((m + 1 : ℕ) + A)) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = 1 / A ^ (N - 1) * (1 / ((0 : ℕ) + A) - 1 / ((M : ℕ) + A)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m : ℕ ↦ 1 / ((m : ℝ) + A))]
    _ ≤ 1 / A ^ (N - 1) * (1 / A) := by
        gcongr
        have : 0 ≤ 1 / ((M : ℕ) + A) := by positivity
        simp only [Nat.cast_zero, zero_add]; linarith
    _ = 1 / A ^ N := by
        rw [one_div_mul_one_div, ← pow_succ, show N - 1 + 1 = N by omega]


lemma natCast_add_ne {τ : ℂ} (hτ : τ ∈ V189.Sec) (n : ℕ) (s : ℂ) (m : ℕ) (i : ℕ)
    (hs : s = 1 ∨ s = -1) :
    ((m : ℂ) + 1) + i - s * aN τ n ≠ 0 := by
  have ha : ‖s * aN τ n‖ ≤ 4 * |(s * aN τ n).im| := by
    rcases hs with rfl | rfl <;> simpa using aN_im hτ n
  have h := norm_sub_ge (X := (m : ℝ) + 1 + i) (by positivity) ha
  intro h0
  have e : (((m : ℝ) + 1 + i : ℝ) : ℂ) - s * aN τ n = ((m : ℂ) + 1) + i - s * aN τ n := by
    push_cast; ring
  rw [e, h0, norm_zero] at h
  have : 0 < ((m : ℝ) + 1 + i + ‖s * aN τ n‖) / 12 := by positivity
  linarith

/-- `|Δ^N[1/(x − sa)](m + 1)| ≤ N!·12^{N+1}/(m + 1 + |a|)^{N+1}`, `s = ±1`. -/
lemma norm_DN_inv_le {τ : ℂ} (hτ : τ ∈ V189.Sec) (n N m : ℕ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ‖DN N (fun x ↦ 1 / (x - s * aN τ n)) ((m : ℂ) + 1)‖ ≤
      N.factorial * 12 ^ (N + 1) / ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1) := by
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have ha : ‖s * aN τ n‖ ≤ 4 * |(s * aN τ n).im| := by
    rcases hs with rfl | rfl <;> simpa using aN_im hτ n
  have hna : ‖s * aN τ n‖ = π * ((n : ℝ) + 1) / ‖τ‖ := by rw [norm_mul, hs1, one_mul, aN_norm]
  rw [DN_inv N _ _ fun i _ ↦ natCast_add_ne hτ n s m i hs]
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    norm_prod]
  set A := π * ((n : ℝ) + 1) / ‖τ‖
  have hA : 0 ≤ A := by positivity
  have hlow : ∀ i ∈ Finset.range (N + 1), ((m : ℝ) + 1 + A) / 12 ≤
      ‖((m : ℂ) + 1) + (i : ℂ) - s * aN τ n‖ := fun i _ ↦ by
    have h := norm_sub_ge (X := (m : ℝ) + 1 + i) (by positivity) ha
    have e : (((m : ℝ) + 1 + i : ℝ) : ℂ) - s * aN τ n = ((m : ℂ) + 1) + i - s * aN τ n := by
      push_cast; ring
    rw [e, hna] at h
    refine le_trans ?_ h
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hprod : (((m : ℝ) + 1 + A) / 12) ^ (N + 1) ≤
      ∏ i ∈ Finset.range (N + 1), ‖((m : ℂ) + 1) + (i : ℂ) - s * aN τ n‖ := by
    calc (((m : ℝ) + 1 + A) / 12) ^ (N + 1) =
          ∏ _i ∈ Finset.range (N + 1), ((m : ℝ) + 1 + A) / 12 := by simp [div_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hlow
  have hpos : 0 < (((m : ℝ) + 1 + A) / 12) ^ (N + 1) := by positivity
  rw [div_le_div_iff₀ (lt_of_lt_of_le hpos hprod) (by positivity)]
  calc (N.factorial : ℝ) * ((m : ℝ) + 1 + A) ^ (N + 1)
      = N.factorial * 12 ^ (N + 1) * (((m : ℝ) + 1 + A) / 12) ^ (N + 1) := by
        rw [div_pow]; field_simp
    _ ≤ _ := by gcongr

lemma DN_Un {τ : ℂ} (n N : ℕ) (x : ℂ) :
    DN N (Un τ n) x = 1 / (2 * π * I * ((n : ℂ) + 1)) *
      (DN N (fun x ↦ 1 / (x - 1 * aN τ n)) x - DN N (fun x ↦ 1 / (x - (-1) * aN τ n)) x) := by
  rw [← DN_sub, ← DN_smul]
  simp only [one_mul, neg_one_mul, sub_neg_eq_add]
  rfl

lemma norm_DN_Un_le {τ : ℂ} (hτ : τ ∈ V189.Sec) (n N m : ℕ) :
    ‖DN N (Un τ n) ((m : ℂ) + 1)‖ ≤ N.factorial * 12 ^ (N + 1) / π / ((n : ℝ) + 1) /
      ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1) := by
  rw [DN_Un, norm_mul]
  have h1 := norm_DN_inv_le hτ n N m 1 (Or.inl rfl)
  have h2 := norm_DN_inv_le hτ n N m (-1) (Or.inr rfl)
  have hn : ‖1 / (2 * (π : ℂ) * I * ((n : ℂ) + 1))‖ = 1 / (2 * π * ((n : ℝ) + 1)) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; ring
  rw [hn]
  calc 1 / (2 * π * ((n : ℝ) + 1)) * ‖DN N (fun x ↦ 1 / (x - 1 * aN τ n)) ((m : ℂ) + 1) -
        DN N (fun x ↦ 1 / (x - (-1) * aN τ n)) ((m : ℂ) + 1)‖
      ≤ 1 / (2 * π * ((n : ℝ) + 1)) * (2 * (N.factorial * 12 ^ (N + 1) /
          ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1))) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        linarith
    _ = _ := by field_simp


/-! ### The remainder `R_K` -/

/-- `R_K(z, τ) = R(z, τ) − Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!`, with `R` of
Lemma P185 (`Rrem`). -/
def RK (K : ℕ) (z τ : ℂ) : ℂ :=
  V189.Rrem z τ - ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z

lemma hasSum_RK {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) * fK K τ ((m : ℂ) + 1)) (RK K z τ) := by
  have h1 := V189.hasSum_Rrem hτ hz
  have h2 := hasSum_sum fun j (_ : j ∈ Finset.range (K - 1)) ↦
    (hasSum_Lneg hz (2 * j)).mul_left (bc (j + 1) * (2 * τ) ^ (2 * j + 1))
  convert h1.sub h2 using 1
  · funext m
    simp only [fK, V189.aR, V189.ym, mul_sub, Finset.mul_sum]
    rw [show 2 * τ * ((m : ℂ) + 1) = 2 * ((m : ℂ) + 1) * τ by ring]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rfl

lemma hasSum_DN_fK {τ : ℂ} (hτ : τ ∈ V189.Sec) (K N : ℕ) (hN : 2 * K ≤ N + 1) (m : ℕ) :
    HasSum (fun n ↦ DN N (Un τ n) ((m : ℂ) + 1)) (DN N (fK K τ) ((m : ℂ) + 1)) := by
  set x : ℂ := (m : ℂ) + 1
  have e : DN N (fK K τ) x = DN N (fun x ↦ V189.rr (2 * τ * x) / x) x -
      DN N (fun x ↦ ∑ j ∈ Finset.range (K - 1),
        bc (j + 1) * (2 * τ) ^ (2 * j + 1) * x ^ (2 * j)) x := DN_sub N _ _ x
  have hP : DN N (fun x ↦ ∑ j ∈ Finset.range (K - 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * x ^ (2 * j)) x = 0 := by
    rw [DN_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [DN_smul, DN_pow_eq_zero (by have := Finset.mem_range.1 hj; omega), mul_zero]
  rw [e, hP, sub_zero]
  have hk : ∀ k ∈ Finset.range (N + 1), HasSum
      (fun n ↦ ((-1 : ℂ) ^ (N - k) * N.choose k) * Un τ n (x + k))
      (((-1 : ℂ) ^ (N - k) * N.choose k) * (V189.rr (2 * τ * (x + k)) / (x + k))) := by
    intro k _
    have hpos : (0 : ℝ) < (m : ℝ) + 1 + k := by positivity
    have h := (hasSum_Un hτ hpos).mul_left ((-1 : ℂ) ^ (N - k) * N.choose k)
    have ec : (((m : ℝ) + 1 + k : ℝ) : ℂ) = x + k := by simp only [x]; push_cast; ring
    rw [ec] at h
    exact h
  convert hasSum_sum hk using 1
  · funext n
    simp only [DN]
  · rfl

/-- Partial sums of the double series in `n`, `m`. -/
def bnm (τ : ℂ) (N n m : ℕ) : ℝ :=
  N.factorial * 12 ^ (N + 1) / π / ((n : ℝ) + 1) /
    ((m : ℝ) + 1 + π * ((n : ℝ) + 1) / ‖τ‖) ^ (N + 1)

lemma bnm_nonneg (τ : ℂ) (N n m : ℕ) : 0 ≤ bnm τ N n m := by unfold bnm; positivity

lemma inv_succ_sq (n : ℕ) : 1 / ((n : ℝ) + 1) ^ 2 = 4 * π ^ 2 * (1 / V189.cn n) := by
  unfold V189.cn; have := Real.pi_pos; field_simp

lemma bnm_le_sum {τ : ℂ} (hτ : τ ∈ V189.Sec) {N : ℕ} (hN : 1 ≤ N) (n M : ℕ) :
    ∑ m ∈ Finset.range M, bnm τ N n m ≤
      N.factorial * 12 ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N * (4 * π ^ 2 * (1 / V189.cn n)) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 (Sec_ne hτ)
  set A := π * ((n : ℝ) + 1) / ‖τ‖
  have hA : 0 < A := by positivity
  have h := sum_inv_pow_le hA hN M
  have e : ∑ m ∈ Finset.range M, bnm τ N n m = N.factorial * 12 ^ (N + 1) / π / ((n : ℝ) + 1) *
      ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1 + A) ^ (N + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp only [bnm, A]; ring
  rw [e, ← inv_succ_sq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  calc N.factorial * 12 ^ (N + 1) / π / ((n : ℝ) + 1) *
        ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1 + A) ^ (N + 1)
      ≤ N.factorial * 12 ^ (N + 1) / π / ((n : ℝ) + 1) * (1 / A ^ N) := by gcongr
    _ = N.factorial * 12 ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N * (1 / ((n : ℝ) + 1) ^ (N + 1)) := by
        simp only [A]; rw [div_pow, mul_pow]; field_simp; ring
    _ ≤ _ := by
        gcongr
        omega

lemma summable_bnm {τ : ℂ} (hτ : τ ∈ V189.Sec) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Summable fun n ↦ bnm τ N n m := by
  refine Summable.of_nonneg_of_le (fun n ↦ bnm_nonneg τ N n m) (fun n ↦ ?_)
    ((V189.hasSum_inv_cn.summable.mul_left (4 * π ^ 2)).mul_left
      (N.factorial * 12 ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N))
  have := bnm_le_sum hτ hN n (m + 1)
  rw [Finset.sum_range_succ] at this
  have h0 : 0 ≤ ∑ i ∈ Finset.range m, bnm τ N n i :=
    Finset.sum_nonneg fun i _ ↦ bnm_nonneg τ N n i
  linarith

/-- `E_N = N!·12^{N+1}·4π²/(24π^{N+1})`. -/
def EN (N : ℕ) : ℝ := N.factorial * 12 ^ (N + 1) / π ^ (N + 1) * (4 * π ^ 2 / 24)

lemma norm_tail_le {τ : ℂ} (hτ : τ ∈ V189.Sec) (K N : ℕ) (hN : 2 * K ≤ N + 1) (hN1 : 1 ≤ N)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' m : ℕ, z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖ ≤ EN N * ‖τ‖ ^ N := by
  have hF : PB fun m : ℕ ↦ fK K τ ((m : ℂ) + 1) := by
    refine ⟨2 / 3 * ‖τ‖ * (2 * ‖τ‖) ^ (2 * (K - 1)), 2 * (K - 1), fun m ↦ ?_⟩
    have h := norm_fK_le hτ K (x := (m : ℝ) + 1) (by positivity)
    push_cast at h
    refine h.trans_eq ?_
    rw [mul_pow]; ring
  have hG : PB fun m : ℕ ↦ DN N (fK K τ) ((m : ℂ) + 1) := by
    have := hF.iter N
    convert this using 1
    funext m
    rw [fwdDiff_iter_nat]
  refine (norm_tsum_le_tsum_norm (hG.summable_norm hz)).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  have hGm : ∀ m : ℕ, ‖DN N (fK K τ) ((m : ℂ) + 1)‖ ≤ ∑' n, bnm τ N n m := fun m ↦
    (hasSum_DN_fK hτ K N hN m).norm_le_of_bounded (summable_bnm hτ hN1 m).hasSum
      fun n ↦ norm_DN_Un_le hτ n N m
  have hswap : ∑ m ∈ Finset.range M, ∑' n, bnm τ N n m =
      ∑' n, ∑ m ∈ Finset.range M, bnm τ N n m :=
    (hasSum_sum fun m _ ↦ (summable_bnm hτ hN1 m).hasSum).tsum_eq.symm
  have hsum2 : Summable fun n ↦ ∑ m ∈ Finset.range M, bnm τ N n m :=
    summable_sum fun m _ ↦ summable_bnm hτ hN1 m
  calc ∑ m ∈ Finset.range M, ‖z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖
      ≤ ∑ m ∈ Finset.range M, ∑' n, bnm τ N n m := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul, norm_pow]
        calc ‖z‖ ^ (m + 1) * ‖DN N (fK K τ) ((m : ℂ) + 1)‖
            ≤ 1 * ‖DN N (fK K τ) ((m : ℂ) + 1)‖ := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hz.le
          _ ≤ _ := by rw [one_mul]; exact hGm m
    _ = ∑' n, ∑ m ∈ Finset.range M, bnm τ N n m := hswap
    _ ≤ ∑' n, N.factorial * 12 ^ (N + 1) / π ^ (N + 1) * ‖τ‖ ^ N *
          (4 * π ^ 2 * (1 / V189.cn n)) :=
        hsum2.tsum_le_tsum (fun n ↦ bnm_le_sum hτ hN1 n M)
          ((V189.hasSum_inv_cn.summable.mul_left (4 * π ^ 2)).mul_left _)
    _ = EN N * ‖τ‖ ^ N := by
        rw [tsum_mul_left, tsum_mul_left, V189.hasSum_inv_cn.tsum_eq, EN]; ring


/-- The constant of Lemma P191: `N·2^{N−1}·(2/3)(2N)^{N−1} + E_N`, `N = 2K − 1`. -/
def CP191 (K : ℕ) : ℝ :=
  (2 * K - 1 : ℕ) * 2 ^ (2 * K - 1 - 1) * (2 / 3 * (2 * (2 * K - 1 : ℕ)) ^ (2 * (K - 1))) +
    EN (2 * K - 1)

lemma norm_RK_lt {τ : ℂ} (hτ : τ ∈ V189.Sec) {K : ℕ} (hK : 1 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖RK K z τ‖ ≤ CP191 K * ‖τ‖ ^ (2 * K - 1) / ‖1 - z‖ ^ (2 * K - 1) := by
  set N := 2 * K - 1 with hNdef
  have hN : 2 * K ≤ N + 1 := by omega
  have hN1 : 1 ≤ N := by omega
  set t := ‖τ‖
  have ht : 0 < t := norm_pos_iff.2 (Sec_ne hτ)
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hz; exact lt_irrefl _ hz
  set d := ‖1 - z‖
  have hd : 0 < d := norm_pos_iff.2 hz1
  have hd2 : d ≤ 2 := by
    calc d ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  set ζ := z / (1 - z)
  have hζ : ‖ζ‖ ≤ 1 / d := by
    simp only [ζ, norm_div]; exact div_le_div_of_nonneg_right hz.le hd.le
  have hF : PB fun m : ℕ ↦ fK K τ ((m : ℂ) + 1) := by
    refine ⟨2 / 3 * t * (2 * t) ^ (2 * (K - 1)), 2 * (K - 1), fun m ↦ ?_⟩
    have h := norm_fK_le hτ K (x := (m : ℝ) + 1) (by positivity)
    push_cast at h
    refine h.trans_eq ?_
    rw [mul_pow]; ring
  have hR := (hasSum_RK hτ K hz).tsum_eq
  rw [← hR, sbp_iter hF hz N]
  simp only [fwdDiff_iter_nat]
  set B := 2 / 3 * (2 * (N : ℝ)) ^ (2 * (K - 1)) * t ^ N
  have hB : ∀ i < N, ‖DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖ ≤ 2 ^ i * B := fun i hi ↦ by
    refine norm_DN_le i _ _ fun k hk ↦ ?_
    have hpos : (0 : ℝ) < 1 + k := by positivity
    have h := norm_fK_le hτ K (x := 1 + k) hpos
    have ec : (((1 + k : ℝ)) : ℂ) = ((0 : ℕ) : ℂ) + 1 + k := by push_cast; ring
    rw [ec] at h
    refine h.trans ?_
    have hk1 : (1 : ℝ) + k ≤ N := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
      linarith
    calc 2 / 3 * t * (2 * t * (1 + k)) ^ (2 * (K - 1))
        ≤ 2 / 3 * t * (2 * t * N) ^ (2 * (K - 1)) := by gcongr
      _ = B := by
        simp only [B]
        rw [show N = 2 * (K - 1) + 1 by omega, pow_succ, mul_pow]; ring
  have hB0 : 0 ≤ B := by positivity
  have hT := norm_tail_le hτ K N hN hN1 hz
  have hpow : ∀ i < N, ‖ζ‖ ^ (i + 1) ≤ 2 ^ (N - (i + 1)) / d ^ N := fun i hi ↦ by
    calc ‖ζ‖ ^ (i + 1) ≤ (1 / d) ^ (i + 1) := by gcongr
      _ = d ^ (N - (i + 1)) / d ^ N := by
          rw [show d ^ N = d ^ (N - (i + 1)) * d ^ (i + 1) by rw [← pow_add]; congr 1; omega]
          rw [div_pow, one_pow]
          field_simp
      _ ≤ 2 ^ (N - (i + 1)) / d ^ N := by gcongr
  have hsum : ‖∑ i ∈ Finset.range N, ζ ^ (i + 1) * DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖ ≤
      N * 2 ^ (N - 1) * B / d ^ N := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.range N, ‖ζ ^ (i + 1) * DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖ ≤
        2 ^ (N - 1) * B / d ^ N := fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      rw [norm_mul, norm_pow]
      calc ‖ζ‖ ^ (i + 1) * ‖DN i (fK K τ) ((0 : ℕ) + 1 : ℂ)‖
          ≤ 2 ^ (N - (i + 1)) / d ^ N * (2 ^ i * B) := by
            gcongr
            · exact hpow i hi'
            · exact hB i hi'
        _ = 2 ^ (N - (i + 1) + i) * B / d ^ N := by rw [pow_add]; ring
        _ = 2 ^ (N - 1) * B / d ^ N := by congr 3; omega
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have htail : ‖ζ ^ N * ∑' m : ℕ, z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖ ≤
      EN N * t ^ N / d ^ N := by
    rw [norm_mul, norm_pow]
    calc ‖ζ‖ ^ N * ‖∑' m : ℕ, z ^ (m + 1) * DN N (fK K τ) ((m : ℂ) + 1)‖
        ≤ (1 / d) ^ N * (EN N * t ^ N) := by gcongr
      _ = _ := by rw [div_pow, one_pow]; ring
  refine (norm_add_le _ _).trans ((add_le_add hsum htail).trans_eq ?_)
  simp only [CP191, B, ← hNdef]
  ring


lemma continuousWithinAt_RK {τ : ℂ} (hτ : τ ∈ V189.Sec) (K : ℕ) {z₀ : ℂ} (h₀ : z₀ ∈ V189.Dp) :
    ContinuousWithinAt (fun z ↦ RK K z τ) V189.Dp z₀ := by
  have h1 := V189.continuousWithinAt_Rrem hτ h₀
  have h2a : ContinuousAt (fun z ↦ ∑ j ∈ Finset.range (K - 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z) z₀ :=
    tendsto_finsetSum _ fun j _ ↦
      (continuousAt_const.mul (continuousAt_Lneg (2 * j) h₀.2) :
        ContinuousAt (fun z ↦ bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z) z₀)
  have h2 := h2a.continuousWithinAt (s := V189.Dp)
  exact h1.sub h2

lemma norm_RK_le {τ : ℂ} (hτ : τ ∈ V189.Sec) {K : ℕ} (hK : 1 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : z ≠ 1) :
    ‖RK K z τ‖ ≤ CP191 K * ‖τ‖ ^ (2 * K - 1) / ‖1 - z‖ ^ (2 * K - 1) := by
  set p : ℝ → ℂ := fun s ↦ (s : ℂ) * z
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖p s‖ < 1 ∧ p s ∈ V189.Dp := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have h1 : ‖p s‖ < 1 := by
      simp only [p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      calc s * ‖z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz hs.1.le
        _ < 1 := by linarith [hs.2]
    exact ⟨h1, h1.le, fun h ↦ by rw [h, norm_one] at h1; exact lt_irrefl _ h1⟩
  have hpc : Continuous p := by fun_prop
  have hp : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝[V189.Dp] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun s hs ↦ hs.2⟩
    have h := hpc.tendsto 1
    simp only [p, Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hR := (continuousWithinAt_RK hτ K ⟨hz, hz1⟩).tendsto.comp hp
  have hz1' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hb : ContinuousAt (fun w : ℂ ↦ CP191 K * ‖τ‖ ^ (2 * K - 1) / ‖1 - w‖ ^ (2 * K - 1)) z := by
    have : ‖1 - z‖ ^ (2 * K - 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz1')
    fun_prop (disch := exact this)
  have hB := hb.tendsto.comp (hp.mono_right nhdsWithin_le_nhds)
  exact le_of_tendsto_of_tendsto (hR.norm) hB
    (hev.mono fun s hs ↦ norm_RK_lt hτ hK hs.1)

/-- **Lemma P191** of v190 (the product `(z; Q)_∞` to every order).

[formalises: v190 Lemma P191]

Scope: `τ ∈ 𝒮 = {t(1 + iσ) : t > 0, |σ| ≤ √15}` (`Sec`), `Q = e^{−2τ}`, `K ≥ 1`.
`R_K(z, τ)` (`RK`) is defined as `R(z, τ) − Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!`
with `R` of Lemma P185 (b) (`Rrem`), `B_{2k}/(2k)!` = `bc k` (`bernoulli`), and
`Li_{−n}(z)` = `Lneg n z`, the rational function `Σ_{i≤n} ζ^{i+1}Δ^i[xⁿ](1)`, `ζ = z/(1 − z)`,
which is `Σ_{m≥1} mⁿzᵐ` for `|z| < 1` (`hasSum_Lneg`) and continuous for `z ≠ 1`. The identity
`log 1/(z; Q)_∞ = Li₂(z)/(2τ) − ½log(1 − z) + Σ_{k=1}^{K−1} … + R_K(z, τ)` is stated for
`|z| < 1` with `logPoch` of v210, and for `|z| ≤ 1`, `z ≠ 1` as a product (`HasProd`) equal to
`exp(−(…))`. The bound `|R_K| ≤ C|τ|^{2K−1}/δ₀^{2K−1}` for `|z| ≤ 1`, `|1 − z| ≥ δ₀`, with
`C = CP191 K` depending on `K` only, is proved in the form `|R_K| ≤ C|τ|^{2K−1}/|1 − z|^{2K−1}`
and holds for every `τ ∈ 𝒮`: the restriction `|τ| ≤ 1/(4K)` of the text is not needed. The proof
does the `N = 2K − 1` summations by parts of the text for `|z| < 1` and reaches `|z| = 1` by
continuity, as the text does; the bounds for `f(m)` and for `Σ_m |Δ^N f(m)|` come from the
partial fractions `r(y) = Σ_n 2y/(y² + 4π²(n + 1)²)` and `ζ(2k)`: `Δ^N` removes the polynomial
part, and `Δ^N[1/(x − a)] = (−1)^N N!/∏_{i≤N}(x + i − a)` with the poles `a = ±iπ(n + 1)/τ`
(in place of the derivatives `ρ₁^{(N)}` in the sector). -/
theorem lemmaP191 {K : ℕ} (hK : 1 ≤ K) {τ : ℂ} (hτ : τ ∈ V189.Sec) :
    (∀ z : ℂ, ‖z‖ < 1 → V210.logPoch z τ = V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 +
      ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z +
      RK K z τ) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → HasProd (fun k : ℕ ↦ 1 - z * cexp (-2 * τ) ^ k)
      (cexp (-(V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 +
        ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z +
        RK K z τ)))) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      ‖RK K z τ‖ ≤ CP191 K * ‖τ‖ ^ (2 * K - 1) / ‖1 - z‖ ^ (2 * K - 1)) ∧
    (∀ δ₀ : ℝ, 0 < δ₀ → ∀ z : ℂ, ‖z‖ ≤ 1 → δ₀ ≤ ‖1 - z‖ →
      ‖RK K z τ‖ ≤ CP191 K * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1)) := by
  have hsplit : ∀ z : ℂ, V189.Rrem z τ =
      ∑ j ∈ Finset.range (K - 1), bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) z +
        RK K z τ := fun z ↦ by simp only [RK]; ring
  refine ⟨fun z hz ↦ ?_, fun z hz hz1 ↦ ?_, fun z hz hz1 ↦ norm_RK_le hτ hK hz hz1,
    fun δ₀ hδ z hz hδz ↦ ?_⟩
  · rw [V189.logPoch_formula hτ hz, hsplit]; ring
  · have h := V189.hasProd_Gp hτ hz hz1
    rw [V189.Gp, hsplit] at h
    convert h using 2; ring
  · have hz1 : z ≠ 1 := fun h ↦ by
      rw [h, sub_self, norm_zero] at hδz; linarith
    refine (norm_RK_le hτ hK hz hz1).trans ?_
    have hC : 0 ≤ CP191 K := by unfold CP191 EN; positivity
    gcongr

end MockTheta.V190
