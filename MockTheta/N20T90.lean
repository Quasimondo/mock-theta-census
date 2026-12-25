module

public import MockTheta.N20T79
public import MockTheta.V89P62
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic

/-!
# Theorem 90 (a) (v89): the sums of the family near `E = −1`

Notation of `MockTheta.N20T78`: a base `B`, `0 < |B| < 1`, `θ₁(x) = j(−x; B)` (`n20_theta`),
the `q`-Borel sums `f^E_μ` of `(E_{B,E})` (`n20_g B E μ`). New (v89, notation block):

* `n20_phiHat`: `φ̂_E(ξ) = −Σ_j B^{j(j+1)/2}Eʲ/((B; B)_j(1 − ξB^{j−1}))`, entire in `E`;
* `n20_K`: `K(z; μ, E) = z⁻¹Σ_n φ̂_E(μB^{−n})/θ₁(μB^{−n}z)`, so that
  `f^E_μ = K/(−E; B)∞` (`n20c_g_eq`);
* `n20_R`, `n20_K1`: `R_μ = K(z; μ, −1)/J`, `K₁(z; μ) = ∂_E K(z; μ, E)|_{E=−1}/J`,
  `J = (B; B)∞`;
* `n20_lam`: `λ(t) = t·(d/dt) log j(t)`;
* `n20_Gt`, `n20_U`: the two regularised sums `𝒢̃_μ`, `𝒰_μ`.

Results:

* `n20c_K_feq`: `K − (z/B)σK − E(z/B²)σ²K = (−E; B)∞` for every `E`;
* `n20c_differentiable_K`: `E ↦ K(z; μ, E)` is entire;
* `n20c_L_K1`: (1) of v89, `L₋₁K₁ = 1 + (z/B²)σ²R_μ`;
* `n20_theorem90_a`: `f^E_μ = R_μ/(1 + E) + (K₁ − c₁R_μ) + O(1 + E)` and `L₋₁R_μ = 0`.

`L₋₁` is `MockTheta.V89.ve_L`.
-/

@[expose] public section

namespace MockTheta.N20

open Finset Filter Topology Asymptotics QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.V89

variable {B μ : ℂ}

/-! ### Definitions -/

/-- `φ̂_E(ξ) = −Σ_{j≥0} B^{j(j+1)/2}Eʲ/((B; B)_j(1 − ξB^{j−1}))` (v89): the Borel transform of
Theorem 78 of v81 without the factor `1/(−E; B)∞`. -/
noncomputable def n20_phiHat (B E ξ : ℂ) : ℂ :=
  -∑' j : ℕ, B ^ (j + 1).choose 2 * E ^ j / (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1)))

/-- `K(z; μ, E) = z⁻¹·Σ_{n∈ℤ} φ̂_E(μB^{−n})/θ₁(μB^{−n}z)` (v89); it is `(−E; B)∞·f^E_μ(z)`. -/
noncomputable def n20_K (B E μ z : ℂ) : ℂ :=
  z⁻¹ * ∑' n : ℤ, n20_phiHat B E (μ * B ^ (-n)) / n20_theta B (μ * B ^ (-n) * z)

/-- `R_μ(z) = K(z; μ, −1)/J`, `J = (B; B)∞` (v89). -/
noncomputable def n20_R (B μ z : ℂ) : ℂ := n20_K B (-1) μ z / qPochhammerInf B B

/-- `K₁(z; μ) = ∂_E K(z; μ, E)|_{E=−1}/J` (v89). -/
noncomputable def n20_K1 (B μ z : ℂ) : ℂ :=
  deriv (fun E ↦ n20_K B E μ z) (-1) / qPochhammerInf B B

/-- `λ(t) = t·(d/dt) log j(t; B)` (v89). -/
noncomputable def n20_lam (B t : ℂ) : ℂ := t * deriv (jTheta B) t / jTheta B t

/-- `𝒢̃_μ = K₁ − (z∂_z − μ∂_μ + λ(−z))·R_μ` (v89). -/
noncomputable def n20_Gt (B μ z : ℂ) : ℂ :=
  n20_K1 B μ z - (z * deriv (n20_R B μ) z - μ * deriv (fun m ↦ n20_R B m z) μ +
    n20_lam B (-z) * n20_R B μ z)

/-- `𝒰_μ = K₁ − (z∂_z + λ(−μz) − λ(μ) + ½)·R_μ` (v89). -/
noncomputable def n20_U (B μ z : ℂ) : ℂ :=
  n20_K1 B μ z - (z * deriv (n20_R B μ) z +
    (n20_lam B (-(μ * z)) - n20_lam B μ + 1 / 2) * n20_R B μ z)

/-! ### `φ̂` and `K` -/

/-- `φ̂_E(ξ) = −T_{−EB}(ξ/B)`. -/
theorem n20c_phiHat_eq (hB0 : B ≠ 0) (E ξ : ℂ) :
    n20_phiHat B E ξ = -n20_T B (-E * B) (ξ / B) := by
  rw [n20_phiHat, n20_T]
  congr 1
  exact tsum_congr fun j ↦ n20_phi_term hB0 E ξ j

/-- `φ_s = φ̂_s/(−s; B)∞`. -/
theorem n20c_phi_eq_phiHat (B s ξ : ℂ) :
    n20_phi B s ξ = n20_phiHat B s ξ / qPochhammerInf (-s) B := by
  rw [n20_phi, n20_phiHat]
  ring

/-- `f^E_μ = K/(−E; B)∞` (in Lean for every `E`: where `(−E; B)∞ = 0` both sides are `0`). -/
theorem n20c_g_eq (B s ν z : ℂ) :
    n20_g B s ν z = n20_K B s ν z / qPochhammerInf (-s) B := by
  rw [n20_g, n20_H, n20_K, mul_div_assoc, ← tsum_div_const]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [n20c_phi_eq_phiHat, one_div, div_inv_eq_mul]
  ring

/-- The points `μBⁿ/B·Bʲ` of the spiral are not `1`. -/
theorem n20c_spiral_ne (hB0 : B ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k) (n : ℤ) (j : ℕ) :
    μ * B ^ n / B * B ^ j ≠ 1 := fun h ↦ hμ (-(n - 1 + j)) (by
  have e : μ * B ^ n / B * B ^ j = μ * B ^ (n - 1 + j) := by
    rw [zpow_add₀ hB0, zpow_sub_one₀ hB0, zpow_natCast]; ring
  rw [e] at h
  rw [zpow_neg, eq_inv_of_mul_eq_one_left h])

/-- `φ̂_E` is bounded on the spiral `μB^ℤ`, uniformly for `|E| ≤ r`. -/
theorem n20c_exists_norm_phiHat_le (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ E : ℂ, ‖E‖ ≤ r → ∀ n : ℤ, ‖n20_phiHat B E (μ * B ^ n)‖ ≤ M := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_zpow_mul hB0 hB hμ0 hμ
  refine ⟨(∑' j : ℕ, ‖eulerCoeff B j * ((r * ‖B‖ : ℝ) : ℂ) ^ j‖) / c,
    div_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) hc.le, fun E hE n ↦ ?_⟩
  have hr : 0 ≤ r := (norm_nonneg E).trans hE
  rw [n20c_phiHat_eq hB0, norm_neg]
  refine (n20_norm_T_le hB0 hB _ hc fun j ↦ ?_).trans ?_
  · have := h (n - 1 + j)
    rwa [show B ^ (n - 1 + j) * μ = μ * B ^ n / B * B ^ j by
      rw [zpow_add₀ hB0, zpow_sub_one₀ hB0, zpow_natCast]; ring] at this
  · refine div_le_div_of_nonneg_right ?_ hc.le
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_norm_eulerCoeff_mul_pow hB0 hB _)
      (summable_norm_eulerCoeff_mul_pow hB0 hB _)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_mul, norm_neg]
    gcongr

/-- `a ↦ T_a(w)` is entire. -/
theorem n20c_differentiable_T (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {w : ℂ}
    (hw : ∀ j : ℕ, w * B ^ j ≠ 1) : Differentiable ℂ fun a ↦ n20_T B a w := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_mul_pow hB hw
  intro a₀
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖a₀‖ + 1)) := Metric.isOpen_ball
  have ha₀ : a₀ ∈ Metric.ball (0 : ℂ) (‖a₀‖ + 1) := by simp
  have hd : DifferentiableOn ℂ (fun a ↦ n20_T B a w) (Metric.ball 0 (‖a₀‖ + 1)) := by
    simp only [n20_T]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun j ↦ ‖eulerCoeff B j * ((‖a₀‖ + 1 : ℝ) : ℂ) ^ j‖ / c)
      ((summable_norm_eulerCoeff_mul_pow hB0 hB _).div_const c) (fun j ↦ ?_) hU fun j a ha ↦ ?_
    · exact (((differentiable_id.pow j).const_mul _).div_const _).differentiableOn
    · have ha' : ‖a‖ ≤ ‖a₀‖ + 1 := (mem_ball_zero_iff.mp ha).le
      rw [norm_div]
      refine div_le_div₀ (norm_nonneg _) ?_ hc (h j)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      gcongr
  exact (hd a₀ ha₀).differentiableAt (hU.mem_nhds ha₀)

/-- `E ↦ φ̂_E(μBⁿ)` is entire. -/
theorem n20c_differentiable_phiHat (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    (n : ℤ) : Differentiable ℂ fun E ↦ n20_phiHat B E (μ * B ^ n) := by
  have h := n20c_differentiable_T hB0 hB (n20c_spiral_ne hB0 hμ n)
  have h2 : Differentiable ℂ fun E : ℂ ↦ -E * B := (differentiable_id.neg).mul_const B
  have h3 := (h.comp h2).neg
  have e : (fun E ↦ n20_phiHat B E (μ * B ^ n)) =
      -((fun a ↦ n20_T B a (μ * B ^ n / B)) ∘ fun E : ℂ ↦ -E * B) := by
    funext E
    rw [n20c_phiHat_eq hB0]
    rfl
  rw [e]
  exact h3

/-- The numerator `N(E, z) = Σ_n φ̂_E(μB^{−n})B^{n(n+1)/2}(μz)^{−n}` of `K`:
`K = N/(z·θ₁(μz))`. -/
noncomputable def n20c_KNum (B E μ z : ℂ) : ℂ :=
  ∑' n : ℤ, n20_phiHat B E (μ * B ^ (-n)) * (B ^ zTri n * (μ * z) ^ (-n))

/-- `K = N/(z·θ₁(μz))`. -/
theorem n20c_K_eq_div (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0) {z : ℂ}
    (hz : z ≠ 0) : n20_K B E μ z = n20c_KNum B E μ z / (z * n20_theta B (μ * z)) := by
  have hy : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  rw [n20_K, n20c_KNum, div_mul_eq_div_div_swap, ← tsum_div_const, div_eq_inv_mul]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [show μ * B ^ (-n) * z = μ * z * B ^ (-n) by ring, div_eq_mul_one_div,
    n20_inv_theta_zpow hB0 hB hy]
  ring

/-- The series of the numerator converges absolutely. -/
theorem n20c_summable_norm_KNum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ ‖n20_phiHat B E (μ * B ^ (-n)) * (B ^ zTri n * (μ * z) ^ (-n))‖ := by
  obtain ⟨M, hM0, hM⟩ := n20c_exists_norm_phiHat_le hB0 hB hμ0 hμ ‖E‖
  have hy : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  refine ((n20_summable_tri hB0 hB hy).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_right (hM E le_rfl _) (by positivity)

/-- `Σ_n φ̂_E(μB^{−n})/θ₁(μzB^{−n}) = z·K(z; μ, E)`. -/
theorem n20c_hasSum_K (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ n20_phiHat B E (μ * B ^ (-n)) / n20_theta B (μ * z * B ^ (-n)))
      (z * n20_K B E μ z) := by
  have hy : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  have h := ((n20c_summable_norm_KNum hB0 hB E hμ0 hμ hz).of_norm.hasSum).div_const
    (n20_theta B (μ * z))
  rw [n20c_K_eq_div hB0 hB E hμ0 hz, mul_div_assoc', mul_div_mul_left _ _ hz]
  refine h.congr_fun fun n ↦ ?_
  rw [div_eq_mul_one_div _ (n20_theta B (μ * z * B ^ (-n))), n20_inv_theta_zpow hB0 hB hy]
  ring

/-- `E ↦ N(E, z)` is entire. -/
theorem n20c_differentiable_KNum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun E ↦ n20c_KNum B E μ z := by
  intro E₀
  obtain ⟨M, hM0, hM⟩ := n20c_exists_norm_phiHat_le hB0 hB hμ0 hμ (‖E₀‖ + 1)
  have hy : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖E₀‖ + 1)) := Metric.isOpen_ball
  have hE₀ : E₀ ∈ Metric.ball (0 : ℂ) (‖E₀‖ + 1) := by simp
  have hd : DifferentiableOn ℂ (fun E ↦ n20c_KNum B E μ z) (Metric.ball 0 (‖E₀‖ + 1)) := by
    simp only [n20c_KNum]
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((n20_summable_tri hB0 hB hy).mul_left M) (fun n ↦ ?_) hU fun n E hE ↦ ?_
    · exact ((n20c_differentiable_phiHat hB0 hB hμ (-n)).mul_const _).differentiableOn
    · rw [norm_mul, norm_mul, norm_zpow, norm_zpow]
      exact mul_le_mul_of_nonneg_right (hM E (mem_ball_zero_iff.mp hE).le _) (by positivity)
  exact (hd E₀ hE₀).differentiableAt (hU.mem_nhds hE₀)

/-- `E ↦ K(z; μ, E)` is entire. -/
theorem n20c_differentiable_K (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun E ↦ n20_K B E μ z := by
  have h := (n20c_differentiable_KNum hB0 hB hμ0 hμ hz).div_const (z * n20_theta B (μ * z))
  have e : (fun E ↦ n20_K B E μ z) =
      fun E ↦ n20c_KNum B E μ z / (z * n20_theta B (μ * z)) :=
    funext fun E ↦ n20c_K_eq_div hB0 hB E hμ0 hz
  rw [e]
  exact h

/-! ### The equation of `K` -/

/-- `ξφ̂(Bξ) = (−E; B)∞ + φ̂(Bξ) + Eφ̂(B²ξ)` for `ξ ∉ B^{−ℕ₀}`, for every `E`. -/
theorem n20c_phiHat_feq (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) {ξ : ℂ}
    (hξ : ∀ j : ℕ, ξ * B ^ j ≠ 1) :
    ξ * n20_phiHat B E (B * ξ) =
      qPochhammerInf (-E) B + n20_phiHat B E (B * ξ) + E * n20_phiHat B E (B ^ 2 * ξ) := by
  have h := n20_T_feq hB0 hB (-E * B) hξ
  rw [show -E * B / B = -E by field_simp] at h
  rw [n20c_phiHat_eq hB0, n20c_phiHat_eq hB0, show B * ξ / B = ξ by field_simp,
    show B ^ 2 * ξ / B = ξ * B by field_simp]
  linear_combination -h

/-- The equation of the family for `K`, for every `E`:
`K − (z/B)·σK − E·(z/B²)·σ²K = (−E; B)∞` off the poles. -/
theorem n20c_K_feq (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    n20_K B E μ z - z / B * n20_K B E μ (z / B) -
      E * (z / B ^ 2) * n20_K B E μ (z / B ^ 2) = qPochhammerInf (-E) B := by
  have hμz : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  have h0 := n20c_hasSum_K hB0 hB E hμ0 hμ hz
  have h1 := n20c_hasSum_K hB0 hB E hμ0 hμ (div_ne_zero hz hB0)
  have h2 := n20c_hasSum_K hB0 hB E hμ0 hμ (div_ne_zero hz (pow_ne_zero 2 hB0))
  rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at h0 h1
  rw [← (Equiv.subRight (2 : ℤ)).hasSum_iff] at h2
  have h3 := ((h0.mul_left z⁻¹).sub h1).sub (h2.mul_left E)
  have h4 := (n20_hasSum_inv_theta hB0 hB hμz hθ).mul_left (qPochhammerInf (-E) B)
  have key : z⁻¹ * (z * n20_K B E μ z) - z / B * n20_K B E μ (z / B) -
      E * (z / B ^ 2 * n20_K B E μ (z / B ^ 2)) = qPochhammerInf (-E) B * 1 := by
    refine h3.unique (h4.congr_fun fun n ↦ ?_)
    simp only [Function.comp_apply, Equiv.subRight_apply]
    have hBn : B ^ (-n) ≠ 0 := zpow_ne_zero _ hB0
    have hx : μ * z * B ^ (-(n - 1)) ≠ 0 := mul_ne_zero hμz (zpow_ne_zero _ hB0)
    have e0 : μ * z * B ^ (-n) = μ * z * B ^ (-(n - 1)) / B := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]; field_simp
    have e1 : μ * (z / B) * B ^ (-(n - 1)) = μ * z * B ^ (-n) := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]; field_simp
    have e2 : μ * (z / B ^ 2) * B ^ (-(n - 2)) = μ * z * B ^ (-n) := by
      rw [show -(n - 2) = -n + 2 by ring, zpow_add₀ hB0]; norm_cast; field_simp
    have e3 : μ * B ^ (-(n - 1)) = B * (μ * B ^ (-n)) := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]; ring
    have e4 : μ * B ^ (-(n - 2)) = B ^ 2 * (μ * B ^ (-n)) := by
      rw [show -(n - 2) = -n + 2 by ring, zpow_add₀ hB0]; norm_cast; ring
    have hξ : ∀ j : ℕ, μ * B ^ (-n) * B ^ j ≠ 1 := fun j h ↦
      n20c_spiral_ne hB0 hμ (-n + 1) j (by
        rw [zpow_add_one₀ hB0, ← h]; field_simp)
    have hf := n20c_phiHat_feq hB0 hB E hξ
    have e5 : n20_theta B (μ * z * B ^ (-(n - 1))) =
        n20_theta B (μ * z * B ^ (-n)) / (μ * z * B ^ (-n)) := by
      rw [e0, n20_theta_div hB0 hB hx]
      have : μ * z * B ^ (-(n - 1)) / B ≠ 0 := div_ne_zero hx hB0
      field_simp
    have hθn : n20_theta B (μ * z * B ^ (-n)) ≠ 0 := by
      rw [n20_theta_zpow hB0 hB hμz]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hB0) (zpow_ne_zero _ hμz)) hθ
    rw [e1, e2, e3, e4, e5]
    generalize n20_phiHat B E (B * (μ * B ^ (-n))) = φ1 at hf ⊢
    generalize n20_phiHat B E (B ^ 2 * (μ * B ^ (-n))) = φ2 at hf ⊢
    generalize n20_theta B (μ * z * B ^ (-n)) = Θ at hθn ⊢
    generalize qPochhammerInf (-E) B = P at hf ⊢
    field_simp
    linear_combination hf
  rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one] at key
  linear_combination key

/-! ### `E = −1`: `L₋₁R_μ = 0` and (1) of v89 -/

/-- `L₋₁R_μ = 0` off the poles. -/
theorem n20c_L_R (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) : ve_L B (n20_R B μ) z = 0 := by
  have h := n20c_K_feq hB0 hB (-1) hμ0 hμ hz hθ
  rw [neg_neg, qPochhammerInf_one hB] at h
  simp only [ve_L, n20_R]
  linear_combination h / qPochhammerInf B B

/-- `d/dE (−E; B)∞ = (B; B)∞` at `E = −1`. -/
theorem n20c_hasDerivAt_Pinf (hB : ‖B‖ < 1) :
    HasDerivAt (fun E : ℂ ↦ qPochhammerInf (-E) B) (qPochhammerInf B B) (-1) := by
  have hDd : Differentiable ℂ fun E : ℂ ↦ qPochhammerInf (-E * B) B :=
    (differentiable_qPochhammerInf hB).comp (differentiable_id.neg.mul_const B)
  have h := ((hasDerivAt_id' (-1 : ℂ)).const_add 1).fun_mul (hDd (-1)).hasDerivAt
  have e : (fun E : ℂ ↦ qPochhammerInf (-E) B) =
      fun E ↦ (1 + E) * qPochhammerInf (-E * B) B := funext fun E ↦ by
    rw [qPochhammerInf_eq_one_sub_mul (-E) hB, sub_neg_eq_add]
  rw [e]
  convert h using 1
  simp

/-- (1) of v89: `L₋₁K₁ = 1 + (z/B²)·σ²R_μ` off the poles. -/
theorem n20c_L_K1 (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    ve_L B (n20_K1 B μ) z = 1 + z / B ^ 2 * n20_R B μ (z / B ^ 2) := by
  have hz1 : z / B ≠ 0 := div_ne_zero hz hB0
  have hz2 : z / B ^ 2 ≠ 0 := div_ne_zero hz (pow_ne_zero 2 hB0)
  have d0 := (n20c_differentiable_K hB0 hB hμ0 hμ hz (-1)).hasDerivAt
  have d1 := (n20c_differentiable_K hB0 hB hμ0 hμ hz1 (-1)).hasDerivAt
  have d2 := (n20c_differentiable_K hB0 hB hμ0 hμ hz2 (-1)).hasDerivAt
  have hL := (d0.fun_sub (d1.const_mul (z / B))).fun_sub
    (((hasDerivAt_id' (-1 : ℂ)).mul_const (z / B ^ 2)).fun_mul d2)
  have hR : HasDerivAt (fun E ↦ n20_K B E μ z - z / B * n20_K B E μ (z / B) -
      E * (z / B ^ 2) * n20_K B E μ (z / B ^ 2)) (qPochhammerInf B B) (-1) :=
    (n20c_hasDerivAt_Pinf hB).congr_of_eventuallyEq
      (Eventually.of_forall fun E ↦ n20c_K_feq hB0 hB E hμ0 hμ hz hθ)
  have key := hL.unique hR
  have hJ := qPochhammerInf_self_ne_zero hB
  have e : qPochhammerInf B B / qPochhammerInf B B = 1 := div_self hJ
  simp only [ve_L, n20_K1, n20_R]
  linear_combination key / qPochhammerInf B B + e

/-! ### The logarithmic derivative of `(a; B)∞` -/

/-- `d/da (a; B)∞ = −(a; B)∞·Σ_{i≥0} Bⁱ/(1 − aBⁱ)` for `a ∉ B^{−ℕ₀}`. -/
theorem n20c_hasDerivAt_qPochhammerInf (hB : ‖B‖ < 1) {a : ℂ} (ha : ∀ i : ℕ, a * B ^ i ≠ 1) :
    HasDerivAt (fun a ↦ qPochhammerInf a B)
      (-(qPochhammerInf a B * ∑' i : ℕ, B ^ i / (1 - a * B ^ i))) a := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ → ℂ, P = fun a ↦ qPochhammerInf a B := ⟨_, rfl⟩
  have hP : Differentiable ℂ P := hPdef ▸ differentiable_qPochhammerInf hB
  have hfe : ∀ y : ℂ, P y = (1 - y) * P (y * B) := fun y ↦ by
    rw [hPdef]; exact qPochhammerInf_eq_one_sub_mul y hB
  have hsplit : ∀ n : ℕ, P a = qPochhammer a B n * P (a * B ^ n) := fun n ↦ by
    rw [hPdef]; exact qPochhammerInf_eq_qPochhammer_mul a hB n
  have t2 : Tendsto (fun n ↦ qPochhammer a B n) atTop (𝓝 (P a)) := by
    rw [hPdef]; exact tendsto_qPochhammer_qPochhammerInf a hB
  have hPa : qPochhammerInf a B = P a := by rw [hPdef]
  rw [← hPdef, hPa]
  clear hPdef hPa
  have hstep : ∀ x : ℂ, deriv P x = -P (x * B) + (1 - x) * (B * deriv P (x * B)) := fun x ↦ by
    have h0 : HasDerivAt (fun y : ℂ ↦ P (y * B)) (deriv P (x * B) * (1 * B)) x := by
      have := (hP (x * B)).hasDerivAt.comp x ((hasDerivAt_id' x).mul_const B)
      simpa [Function.comp_def] using this
    have h1 := ((hasDerivAt_id' x).const_sub 1).fun_mul h0
    have h3 : HasDerivAt P _ x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hfe y)
    rw [h3.deriv]
    ring
  have hind : ∀ n : ℕ, deriv P a = -(P a * ∑ i ∈ range n, B ^ i / (1 - a * B ^ i)) +
      qPochhammer a B n * B ^ n * deriv P (a * B ^ n) := by
    intro n
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      have hne : 1 - a * B ^ n ≠ 0 := sub_ne_zero.mpr (ha n).symm
      have hQ : qPochhammer a B (n + 1) = qPochhammer a B n * (1 - a * B ^ n) := by
        rw [qPochhammer, prod_range_succ, ← qPochhammer]
      have h1 := hsplit (n + 1)
      rw [hQ] at h1
      rw [ih, hstep (a * B ^ n), sum_range_succ, hQ, show a * B ^ n * B = a * B ^ (n + 1) by ring,
        h1]
      generalize P (a * B ^ (n + 1)) = p1
      generalize deriv P (a * B ^ (n + 1)) = d1
      generalize qPochhammer a B n = Qn
      generalize ∑ i ∈ range n, B ^ i / (1 - a * B ^ i) = S
      field_simp
      ring
  have hsum : Summable fun i : ℕ ↦ B ^ i / (1 - a * B ^ i) := by
    obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_mul_pow hB ha
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg B) hB).div_const c) fun i ↦ ?_
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) hc (h i)
  have t1 := hsum.hasSum.tendsto_sum_nat
  have t3 : Tendsto (fun n : ℕ ↦ B ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hB
  have hcont : Continuous (deriv P) := (hP.contDiff (n := 1)).continuous_deriv le_rfl
  have t4 : Tendsto (fun n : ℕ ↦ deriv P (a * B ^ n)) atTop (𝓝 (deriv P (a * 0))) :=
    (hcont.tendsto _).comp (t3.const_mul a)
  have t5 := ((t1.const_mul (P a)).neg).add ((t2.mul t3).mul t4)
  have key : deriv P a = -(P a * ∑' i : ℕ, B ^ i / (1 - a * B ^ i)) +
      P a * 0 * deriv P (a * 0) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr hind) t5
  have := (hP a).hasDerivAt
  rw [key, mul_zero, zero_mul, add_zero] at this
  exact this

/-- `d/dE (−EB; B)∞ = c₁·(B; B)∞` at `E = −1`, `c₁ = Σ_{k≥1} Bᵏ/(1 − Bᵏ)`. -/
theorem n20c_hasDerivAt_D (hB : ‖B‖ < 1) :
    HasDerivAt (fun E : ℂ ↦ qPochhammerInf (-E * B) B)
      ((∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) * qPochhammerInf B B) (-1) := by
  have ha : ∀ i : ℕ, B * B ^ i ≠ 1 := fun i h ↦ by
    have hlt : ‖B * B ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hB.le)).trans_lt hB
    rw [h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have h := n20c_hasDerivAt_qPochhammerInf hB ha
  have h2 : HasDerivAt (fun E : ℂ ↦ -E * B) (-1 * B) (-1) :=
    (hasDerivAt_id' (-1 : ℂ)).neg.mul_const B
  have e : -(-1 : ℂ) * B = B := by ring
  rw [← e] at h
  have h3 := h.comp (-1) h2
  rw [e] at h3
  have h4 : HasDerivAt (fun E : ℂ ↦ qPochhammerInf (-E * B) B)
      (-(qPochhammerInf B B * ∑' i : ℕ, B ^ i / (1 - B * B ^ i)) * (-1 * B)) (-1) := h3
  convert h4 using 1
  have e2 : (∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) =
      (∑' i : ℕ, B ^ i / (1 - B * B ^ i)) * B := by
    rw [← tsum_mul_right (f := fun i : ℕ ↦ B ^ i / (1 - B * B ^ i)) (a := B)]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ']
    ring
  rw [e2]
  ring

/-! ### (a) -/

/-- A function holomorphic near `c` is `F(c) + F′(c)(E − c) + (E − c)²·h(E)` with `h` continuous
at `c`. -/
theorem n20c_taylor2 {F : ℂ → ℂ} {c : ℂ} (hF : ∀ᶠ E in 𝓝 c, DifferentiableAt ℂ F E) :
    ∃ h : ℂ → ℂ, ContinuousAt h c ∧
      ∀ E, F E = F c + deriv F c * (E - c) + (E - c) ^ 2 * h E := by
  obtain ⟨s, hs, hso, hcs⟩ := eventually_nhds_iff.mp hF
  have hsn : s ∈ 𝓝 c := hso.mem_nhds hcs
  have hd : DifferentiableOn ℂ F s := fun E hE ↦ (hs E hE).differentiableWithinAt
  have hg : DifferentiableOn ℂ (dslope F c) s := (Complex.differentiableOn_dslope hsn).mpr hd
  have hgc : DifferentiableAt ℂ (dslope F c) c := (hg c hcs).differentiableAt hsn
  refine ⟨dslope (dslope F c) c, continuousAt_dslope_same.mpr hgc, fun E ↦ ?_⟩
  have e1 : (E - c) • dslope F c E = F E - F c := sub_smul_dslope F c E
  have e2 : (E - c) • dslope (dslope F c) c E = dslope F c E - dslope F c c :=
    sub_smul_dslope (dslope F c) c E
  rw [dslope_same] at e2
  simp only [smul_eq_mul] at e1 e2
  linear_combination -e1 - (E - c) * e2

/-- **Theorem 90 (a)** (v89): for every direction `μ ∉ B^ℤ`,
`f^E_μ = R_μ/(1 + E) + (K₁ − c₁R_μ) + O(1 + E)` with `c₁ = Σ_{k≥1} Bᵏ/(1 − Bᵏ)`, and
`L₋₁R_μ = 0`.

Scope: `B, μ, z ∈ ℂ`, `0 < |B| < 1`, `μ ≠ 0`, `μ ∉ B^ℤ`; pointwise in `z`, for `z ≠ 0` off the
poles, `θ₁(μz) ≠ 0` (`n20_theta`). `f^E_μ(z)` is `n20_g B E μ z` (the `q`-Borel sum of
Theorem 78 of v81), `R_μ` and `K₁` are `n20_R`, `n20_K1` (defined through `n20_K`, `n20_phiHat`,
with `J = (B; B)∞` and the derivative in `E` as `deriv`), `c₁` is the `tsum` over `k + 1`,
`k ≥ 0`. The term `O(1 + E)` is `Asymptotics.IsBigO` along `𝓝[≠] (−1)`, as `E → −1`, `E ≠ −1`
(at `E = −1` itself `n20_g` and `R_μ/(1 + E)` are `0` in Lean); the constant is not uniform in
`z`. `L₋₁` is `MockTheta.V89.ve_L`: `L₋₁u(z) = u(z) − (z/B)u(z/B) + (z/B²)u(z/B²)`.
[formalises: v89 Theorem 90 (a)] -/
theorem n20_theorem90_a (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    (fun E : ℂ ↦ n20_g B E μ z - n20_R B μ z / (1 + E) -
        (n20_K1 B μ z - (∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) * n20_R B μ z))
      =O[𝓝[≠] (-1)] (fun E : ℂ ↦ 1 + E) ∧
    ve_L B (n20_R B μ) z = 0 := by
  refine ⟨?_, n20c_L_R hB0 hB hμ0 hμ hz hθ⟩
  have hJ := qPochhammerInf_self_ne_zero hB
  obtain ⟨D, hDdef⟩ : ∃ D : ℂ → ℂ, D = fun E : ℂ ↦ qPochhammerInf (-E * B) B := ⟨_, rfl⟩
  have hDd : Differentiable ℂ D :=
    hDdef ▸ (differentiable_qPochhammerInf hB).comp (differentiable_id.neg.mul_const B)
  have hD1 : D (-1) = qPochhammerInf B B := by rw [hDdef]; simp
  have hD' : HasDerivAt D
      ((∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) * qPochhammerInf B B) (-1) :=
    hDdef ▸ n20c_hasDerivAt_D hB
  have hKd := n20c_differentiable_K hB0 hB hμ0 hμ hz
  have hg : ∀ E : ℂ, n20_g B E μ z = n20_K B E μ z / D E / (1 + E) := fun E ↦ by
    rw [n20c_g_eq, qPochhammerInf_eq_one_sub_mul (-E) hB, sub_neg_eq_add, hDdef,
      div_mul_eq_div_div_swap]
  have hDne : ∀ᶠ E in 𝓝 (-1 : ℂ), D E ≠ 0 :=
    hDd.continuous.continuousAt.eventually_ne (by rw [hD1]; exact hJ)
  have hFd : ∀ᶠ E in 𝓝 (-1 : ℂ), DifferentiableAt ℂ (fun E ↦ n20_K B E μ z / D E) E :=
    hDne.mono fun E hE ↦ (hKd E).fun_div (hDd E) hE
  have hF1 : n20_K B (-1) μ z / D (-1) = n20_R B μ z := by rw [hD1, n20_R]
  have hF' : deriv (fun E ↦ n20_K B E μ z / D E) (-1) =
      n20_K1 B μ z - (∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) * n20_R B μ z := by
    rw [((hKd (-1)).hasDerivAt.fun_div hD' (by rw [hD1]; exact hJ)).deriv, hD1, n20_K1, n20_R]
    field_simp
  obtain ⟨h, hc, hE⟩ := n20c_taylor2 hFd
  have hb : ∀ᶠ E in 𝓝 (-1 : ℂ), ‖h E‖ ≤ ‖h (-1)‖ + 1 :=
    hc.norm.eventually (eventually_le_nhds (lt_add_one _))
  refine IsBigO.of_bound (‖h (-1)‖ + 1) ?_
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with E hE1 hE2
  have hne : 1 + E ≠ 0 := fun h0 ↦ hE2 (by
    rw [Set.mem_singleton_iff]; linear_combination h0)
  have e : n20_g B E μ z - n20_R B μ z / (1 + E) -
      (n20_K1 B μ z - (∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) * n20_R B μ z) =
      (1 + E) * h E := by
    rw [hg, hE E, hF1, hF']
    field_simp
    ring
  rw [e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hE1 (norm_nonneg _)

end MockTheta.N20
