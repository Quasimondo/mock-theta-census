module

public import MockTheta.N49Prop1
public import MockTheta.N77M9P377a
import Mathlib.Tactic

/-!
# The descent inequality of v276 Lemma P377 (3)

Notation of v15 Proposition 1 (`MockTheta.N49Prop1`): `β = arg x/2`, contour angle `δ > 0`,
`α = β − δ`, `γ = β + δ`, `θ = 2β − 90°`, `w = ∓ρe^{iα}` on the two halves, `ℓ = X + iY =
∫₀¹ log(1 + e^{−λρe^{iα}}) dλ`, and `ψ = n49_psi β δ ρ G = Re(e^{−iθ}G) − πρ·cos γ`, so the
exponent of `|H_a|` on a half with kernel constant `c` (`c = a`, `1 − a` for `H_a`, `1 + a`,
`−a` for `H̃_a`) is `ψ + πρ cos γ − 2πcρ cos γ`.

* `n77_m9_ell_bounds`: Lemma P377 (1) integrated: `−ι_−ρ/2 ≤ Y ≤ ι_+ρ/2`, `X ≤ log 2`,
  `X ≥ −M_αρ/2`, `X ≥ log 2 − K_αρ/2`, with `ι_− = τ_α` (`α ≤ 0`), `½ sin α` (`α > 0`) and
  `ι_+ = ½|sin α|` (`α ≤ 0`), `τ_α` (`α > 0`);
* `n77_m9_desc_left`, `n77_m9_desc_right`: if the linear margin `2πc cos γ − l ≥ κ` and the
  quadratic margin are nonnegative, the exponent is `≤ −κρ` (the descent inequality of the
  proof of Lemma P377 (3)), with `X sin γ ≤ l + qρ/2` (left), `−X sin γ ≤ l + qρ/2` (right);
* `n77_m9_tau_mono`, `n77_m9_M_mono`, `n77_m9_K_mono`, `n77_m9_abs_sin_mono`: `τ_α`, `M_α`, `K_α`,
  `|sin α|` increase with `|α|` (the monotonicity certification of the blocks).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N49

/-- `ι_−(α)`: `τ_α` for `α ≤ 0`, `½ sin α` for `α > 0`. -/
def n77_m9_iotaL (α : ℝ) : ℝ := if α ≤ 0 then n77_m9_tauA α else Real.sin α / 2

/-- `ι_+(α)`: `½|sin α|` for `α ≤ 0`, `τ_α` for `α > 0`. -/
def n77_m9_iotaR (α : ℝ) : ℝ := if α ≤ 0 then |Real.sin α| / 2 else n77_m9_tauA α

lemma n77_m9_line_eq (ρ α x : ℝ) :
    cexp ((x : ℂ) * n49_wL ρ α) = cexp (-(((x * ρ : ℝ) : ℂ) * cexp (α * I))) := by
  congr 1; simp only [n49_wL]; push_cast; ring

/-- **Lemma P377 (1) integrated over the segment**: bounds on `ℓ = X + iY`. -/
theorem n77_m9_ell_bounds {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) :
    -(n77_m9_iotaL α * (ρ / 2)) ≤ (n49_ellL (n49_wL ρ α)).im ∧
      (n49_ellL (n49_wL ρ α)).im ≤ n77_m9_iotaR α * (ρ / 2) ∧
      (n49_ellL (n49_wL ρ α)).re ≤ Real.log 2 ∧
      -(n77_m9_MA α * (ρ / 2)) ≤ (n49_ellL (n49_wL ρ α)).re ∧
      Real.log 2 - n77_m9_KA α * (ρ / 2) ≤ (n49_ellL (n49_wL ρ α)).re := by
  have hcα : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le α], by linarith [le_abs_self α]⟩
  have hcont := n49_continuousOn (n49_wL_cond hρ hcα)
  set f := fun x : ℝ ↦ Complex.log (1 + cexp (x * n49_wL ρ α))
  have hint : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hpt := fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦
    n77_m9_lemP377_one hα (mul_nonneg hx.1 hρ) (u := x * ρ)
  have hf : ∀ x : ℝ, f x = Complex.log (1 + cexp (-(((x * ρ : ℝ) : ℂ) * cexp (α * I)))) :=
    fun x ↦ by simp only [f, n77_m9_line_eq]
  have hre : (n49_ellL (n49_wL ρ α)).re = ∫ x in (0 : ℝ)..1, (f x).re :=
    (intervalIntegral.intervalIntegral_re hint).symm
  have him : (n49_ellL (n49_wL ρ α)).im = ∫ x in (0 : ℝ)..1, (f x).im :=
    (intervalIntegral.intervalIntegral_im hint).symm
  have hire : IntervalIntegrable (fun x ↦ (f x).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one
  have hiim : IntervalIntegrable (fun x ↦ (f x).im) volume 0 1 :=
    (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one
  have hlin : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ c * (x * ρ)) volume 0 1 :=
    fun c ↦ (by fun_prop : Continuous fun x : ℝ ↦ c * (x * ρ)).intervalIntegrable 0 1
  have hlin' : ∀ c d : ℝ, IntervalIntegrable (fun x : ℝ ↦ d - c * (x * ρ)) volume 0 1 :=
    fun c d ↦ (by fun_prop : Continuous fun x : ℝ ↦ d - c * (x * ρ)).intervalIntegrable 0 1
  have hI : ∀ c : ℝ, ∫ x in (0 : ℝ)..1, c * (x * ρ) = c * (ρ / 2) := fun c ↦ by
    have e : (fun x : ℝ ↦ c * (x * ρ)) = fun x ↦ (c * ρ) * x := by ext; ring
    rw [e, intervalIntegral.integral_const_mul, integral_id]; ring
  have hI' : ∀ c d : ℝ, ∫ x in (0 : ℝ)..1, (d - c * (x * ρ)) = d - c * (ρ / 2) := fun c d ↦ by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hlin c), hI c]; simp
  rw [hre, him]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `Im ≥ −ι_−u`
    have m := intervalIntegral.integral_mono_on zero_le_one (hlin (-n77_m9_iotaL α)) hiim
      (fun x hx ↦ by
        obtain ⟨h1, h2, -⟩ := hpt x hx
        rw [hf]; unfold n77_m9_iotaL
        split_ifs with h
        · have := (h1 h).1; linarith
        · have := (h2 (not_le.1 h).le).1; linarith)
    rw [hI] at m; linarith
  · have m := intervalIntegral.integral_mono_on zero_le_one hiim (hlin (n77_m9_iotaR α))
      (fun x hx ↦ by
        obtain ⟨h1, h2, -⟩ := hpt x hx
        rw [hf]; unfold n77_m9_iotaR
        split_ifs with h
        · have := (h1 h).2; linarith
        · have := (h2 (not_le.1 h).le).2; linarith)
    rw [hI] at m; linarith
  · have m := intervalIntegral.integral_mono_on zero_le_one hire
      (intervalIntegrable_const (c := Real.log 2))
      (fun x hx ↦ by rw [hf]; exact (hpt x hx).2.2.2)
    simpa using m
  · have m := intervalIntegral.integral_mono_on zero_le_one (hlin (-n77_m9_MA α)) hire
      (fun x hx ↦ by
        have := (hpt x hx).2.2.1
        rw [hf]; have := le_of_max_le_left this; linarith)
    rw [hI] at m; linarith
  · have m := intervalIntegral.integral_mono_on zero_le_one (hlin' (n77_m9_KA α) (Real.log 2))
      hire (fun x hx ↦ by
        have := (hpt x hx).2.2.1
        rw [hf]; exact le_of_max_le_right this)
    rw [hI'] at m; exact m

/-- `|α| < π/2` for admissible `(β, δ)`. -/
lemma n77_m9_adm_alpha {β δ : ℝ} (h : n49_adm β δ) : |β - δ| < π / 2 := by
  obtain ⟨hδ, hb⟩ := h
  rw [abs_lt]; constructor <;> linarith [le_abs_self β, neg_abs_le β]

/-- **The descent inequality, left half**: if `ι ≥ ι_−(α)`, `X sin γ ≤ l + qρ/2`,
`2πc cos γ − l ≥ κ` and `sin(γ − α) − ι cos γ − q ≥ 0`, then the exponent
`ψ + πρ cos γ − 2πcρ cos γ` is `≤ −κρ`. -/
theorem n77_m9_desc_left {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) {ι l q c κ : ℝ}
    (hι : n77_m9_iotaL (β - δ) ≤ ι)
    (hX : (n49_ellL (n49_wL ρ (β - δ))).re * Real.sin (β + δ) ≤ l + q * (ρ / 2))
    (hlin : κ ≤ 2 * π * c * Real.cos (β + δ) - l)
    (hq : 0 ≤ Real.sin (2 * δ) - ι * Real.cos (β + δ) - q) :
    n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  obtain ⟨-, hψ⟩ := n49_prop1_i_left h hρ
  obtain ⟨hY, -, -, -, -⟩ := n77_m9_ell_bounds hρ (n77_m9_adm_alpha h)
  rw [hψ]
  set Y := (n49_ellL (n49_wL ρ (β - δ))).im
  set X := (n49_ellL (n49_wL ρ (β - δ))).re
  have hcγ := (n49_cos_pos h).2
  have h1 : -Y * Real.cos (β + δ) ≤ ι * (ρ / 2) * Real.cos (β + δ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hcγ.le
  have h2 : ρ * (ρ / 2) * (Real.sin (2 * δ) - ι * Real.cos (β + δ) - q) ≥ 0 := by positivity
  have h3 : ρ * (κ - (2 * π * c * Real.cos (β + δ) - l)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hρ (by linarith)
  have h4 : ρ * (-Y * Real.cos (β + δ)) ≤ ρ * (ι * (ρ / 2) * Real.cos (β + δ)) :=
    mul_le_mul_of_nonneg_left h1 hρ
  have h5 : ρ * (X * Real.sin (β + δ)) ≤ ρ * (l + q * (ρ / 2)) := mul_le_mul_of_nonneg_left hX hρ
  nlinarith

/-- **The descent inequality, right half**: if `ι ≥ ι_+(α)`, `−X sin γ ≤ l + qρ/2`,
`2πc cos γ − l ≥ κ` and `2 sin(γ − α) − ι cos γ − q ≥ 0`, then the exponent
`ψ + πρ cos γ − 2πcρ cos γ` is `≤ −κρ`. -/
theorem n77_m9_desc_right {β δ ρ : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) {ι l q c κ : ℝ}
    (hι : n77_m9_iotaR (β - δ) ≤ ι)
    (hX : -((n49_ellL (n49_wL ρ (β - δ))).re * Real.sin (β + δ)) ≤ l + q * (ρ / 2))
    (hlin : κ ≤ 2 * π * c * Real.cos (β + δ) - l)
    (hq : 0 ≤ 2 * Real.sin (2 * δ) - ι * Real.cos (β + δ) - q) :
    n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
      2 * π * c * ρ * Real.cos (β + δ) ≤ -(κ * ρ) := by
  obtain ⟨-, hψ⟩ := n49_prop1_i_right h hρ
  obtain ⟨-, hY, -, -, -⟩ := n77_m9_ell_bounds hρ (n77_m9_adm_alpha h)
  rw [n49_ellR_eq] at hψ
  rw [hψ]
  set Y := (n49_ellL (n49_wL ρ (β - δ))).im
  set X := (n49_ellL (n49_wL ρ (β - δ))).re
  have hcγ := (n49_cos_pos h).2
  have h1 : Y * Real.cos (β + δ) ≤ ι * (ρ / 2) * Real.cos (β + δ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hcγ.le
  have h2 : ρ * (ρ / 2) * (2 * Real.sin (2 * δ) - ι * Real.cos (β + δ) - q) ≥ 0 := by positivity
  have h3 : ρ * (κ - (2 * π * c * Real.cos (β + δ) - l)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hρ (by linarith)
  have h4 : ρ * (Y * Real.cos (β + δ)) ≤ ρ * (ι * (ρ / 2) * Real.cos (β + δ)) :=
    mul_le_mul_of_nonneg_left h1 hρ
  have h5 : ρ * (-(X * Real.sin (β + δ))) ≤ ρ * (l + q * (ρ / 2)) :=
    mul_le_mul_of_nonneg_left hX hρ
  nlinarith

/-! ### The `X sin γ` cases -/

/-- Left half, `γ ≥ 0`: `X sin γ ≤ log 2·sin γ`. -/
lemma n77_m9_X_left_pos {ρ α γ : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) (hγ : 0 ≤ Real.sin γ) :
    (n49_ellL (n49_wL ρ α)).re * Real.sin γ ≤ Real.log 2 * |Real.sin γ| + 0 * (ρ / 2) := by
  obtain ⟨-, -, h, -, -⟩ := n77_m9_ell_bounds hρ hα
  rw [abs_of_nonneg hγ, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_right h hγ

/-- Left half, `γ < 0` (the bound `M`): `X sin γ ≤ m|sin γ|·ρ/2` for `m ≥ M_α`. -/
lemma n77_m9_X_left_neg {ρ α γ m : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) (hγ : Real.sin γ ≤ 0)
    (hm : n77_m9_MA α ≤ m) :
    (n49_ellL (n49_wL ρ α)).re * Real.sin γ ≤ 0 + m * |Real.sin γ| * (ρ / 2) := by
  obtain ⟨-, -, -, h, -⟩ := n77_m9_ell_bounds hρ hα
  rw [abs_of_nonpos hγ, zero_add]
  have : -(m * (ρ / 2)) ≤ (n49_ellL (n49_wL ρ α)).re := by nlinarith
  nlinarith

/-- Right half, `γ ≤ 0`: `−X sin γ ≤ log 2·|sin γ|`. -/
lemma n77_m9_X_right_neg {ρ α γ : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) (hγ : Real.sin γ ≤ 0) :
    -((n49_ellL (n49_wL ρ α)).re * Real.sin γ) ≤ Real.log 2 * |Real.sin γ| + 0 * (ρ / 2) := by
  obtain ⟨-, -, h, -, -⟩ := n77_m9_ell_bounds hρ hα
  rw [abs_of_nonpos hγ, zero_mul, add_zero]
  nlinarith

/-- Right half, `γ > 0`, Option A: `−X sin γ ≤ m|sin γ|·ρ/2` for `m ≥ M_α`. -/
lemma n77_m9_X_right_A {ρ α γ m : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) (hγ : 0 ≤ Real.sin γ)
    (hm : n77_m9_MA α ≤ m) :
    -((n49_ellL (n49_wL ρ α)).re * Real.sin γ) ≤ 0 + m * |Real.sin γ| * (ρ / 2) := by
  obtain ⟨-, -, -, h, -⟩ := n77_m9_ell_bounds hρ hα
  rw [abs_of_nonneg hγ, zero_add]
  have : -(m * (ρ / 2)) ≤ (n49_ellL (n49_wL ρ α)).re := by nlinarith
  nlinarith

/-- Right half, `γ > 0`, Option B: `−X sin γ ≤ −log 2·sin γ + k|sin γ|·ρ/2` for `k ≥ K_α`. -/
lemma n77_m9_X_right_B {ρ α γ k : ℝ} (hρ : 0 ≤ ρ) (hα : |α| < π / 2) (hγ : 0 ≤ Real.sin γ)
    (hk : n77_m9_KA α ≤ k) :
    -((n49_ellL (n49_wL ρ α)).re * Real.sin γ) ≤
      -(Real.log 2 * |Real.sin γ|) + k * |Real.sin γ| * (ρ / 2) := by
  obtain ⟨-, -, -, -, h⟩ := n77_m9_ell_bounds hρ hα
  rw [abs_of_nonneg hγ]
  have : Real.log 2 - k * (ρ / 2) ≤ (n49_ellL (n49_wL ρ α)).re := by nlinarith
  nlinarith

/-! ### Monotonicity in `|α|` -/

/-- `|sin α| ≤ sin A` for `|α| ≤ A ≤ π/2`. -/
lemma n77_m9_abs_sin_mono {α A : ℝ} (h : |α| ≤ A) (hA : A ≤ π / 2) :
    |Real.sin α| ≤ Real.sin A := by
  have hs : |Real.sin α| = Real.sin |α| := by
    rcases abs_cases α with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith))
    · rw [h1, Real.sin_neg]
      exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h2.le (by linarith))
  rw [hs]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg α]) hA h

/-- `cot A ≤ cot|α|` for `0 < |α| ≤ A < π/2`. -/
lemma n77_m9_cot_mono {α A : ℝ} (h0 : α ≠ 0) (h : |α| ≤ A) (hA : A < π / 2) :
    Real.cos A / Real.sin A ≤ n77_m9_cotA α := by
  have hα0 : 0 < |α| := abs_pos.2 h0
  have hsα : 0 < Real.sin |α| := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsA : Real.sin |α| ≤ Real.sin A :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hA.le h
  have hcA : 0 ≤ Real.cos A := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hA.le⟩
  have hc : Real.cos A ≤ Real.cos |α| :=
    Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith) h
  unfold n77_m9_cotA
  rw [div_le_div_iff₀ (lt_of_lt_of_le hsα hsA) hsα]
  nlinarith

lemma n77_m9_cotA_pos {A : ℝ} (h0 : 0 < A) (hA : A < π / 2) :
    n77_m9_cotA A = Real.cos A / Real.sin A ∧ 0 < Real.cos A / Real.sin A := by
  refine ⟨by rw [n77_m9_cotA, abs_of_pos h0], div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hA⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))⟩

/-- `τ_α ≤ τ_A` for `|α| ≤ A < π/2`, `A > 0`. -/
lemma n77_m9_tau_mono {α A : ℝ} (hA0 : 0 < A) (h : |α| ≤ A) (hA : A < π / 2) :
    n77_m9_tauA α ≤ n77_m9_tauA A := by
  obtain ⟨e, hpos⟩ := n77_m9_cotA_pos hA0 hA
  have hsA := n77_m9_abs_sin_mono (le_of_eq (abs_of_pos hA0)) hA.le
  have hs := n77_m9_abs_sin_mono h hA.le
  unfold n77_m9_tauA
  rw [e]
  by_cases h0 : α = 0
  · subst h0; simp only [Real.sin_zero, abs_zero, zero_div, zero_mul]; positivity
  have hc := n77_m9_cot_mono h0 h hA
  have h1 : Real.exp (-(π * n77_m9_cotA α)) ≤ Real.exp (-(π * (Real.cos A / Real.sin A))) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h2 : |Real.sin α| / 2 ≤ |Real.sin A| / 2 := by
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith))]; linarith
  exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)

/-- `λ_A ≤ λ_α ≤ 0`, i.e. `|λ_α| ≤ |λ_A|`, for `|α| ≤ A < π/2`, `A > 0`. -/
lemma n77_m9_lam_mono {α A : ℝ} (hA0 : 0 < A) (h : |α| ≤ A) (hA : A < π / 2) :
    n77_m9_lamA A ≤ n77_m9_lamA α ∧ n77_m9_lamA α ≤ 0 ∧ |n77_m9_lamA α| ≤ |n77_m9_lamA A| := by
  obtain ⟨e, hpos⟩ := n77_m9_cotA_pos hA0 hA
  have hpi := Real.pi_pos
  have hA1 : 0 < 1 - Real.exp (-(π / 2 * n77_m9_cotA A)) := by
    rw [e, sub_pos]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hlA : n77_m9_lamA A ≤ 0 := by
    unfold n77_m9_lamA
    exact Real.log_nonpos hA1.le (by linarith [Real.exp_pos (-(π / 2 * n77_m9_cotA A))])
  by_cases h0 : α = 0
  · subst h0
    have : n77_m9_lamA 0 = 0 := by simp [n77_m9_lamA, n77_m9_cotA]
    rw [this, abs_zero]; exact ⟨hlA, le_rfl, abs_nonneg _⟩
  have hc := n77_m9_cot_mono h0 h hA
  rw [← e] at hc
  have hcα : 0 < n77_m9_cotA α := lt_of_lt_of_le (e ▸ hpos) hc
  have hα1 : 0 < 1 - Real.exp (-(π / 2 * n77_m9_cotA α)) := by
    rw [sub_pos]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hle : 1 - Real.exp (-(π / 2 * n77_m9_cotA A)) ≤
      1 - Real.exp (-(π / 2 * n77_m9_cotA α)) := by
    have := Real.exp_le_exp.2 (show -(π / 2 * n77_m9_cotA α) ≤ -(π / 2 * n77_m9_cotA A) by
      nlinarith)
    linarith
  have hl1 : n77_m9_lamA A ≤ n77_m9_lamA α := Real.log_le_log hA1 hle
  have hl2 : n77_m9_lamA α ≤ 0 := by
    unfold n77_m9_lamA
    exact Real.log_nonpos hα1.le (by linarith [Real.exp_pos (-(π / 2 * n77_m9_cotA α))])
  refine ⟨hl1, hl2, ?_⟩
  rw [abs_of_nonpos hl2, abs_of_nonpos hlA]; linarith

/-- `M_α ≤ M_A` for `|α| ≤ A < π/2`, `A > 0`. -/
lemma n77_m9_M_mono {α A : ℝ} (hA0 : 0 < A) (h : |α| ≤ A) (hA : A < π / 2) :
    n77_m9_MA α ≤ n77_m9_MA A := by
  obtain ⟨-, -, hl⟩ := n77_m9_lam_mono hA0 h hA
  have hs := n77_m9_abs_sin_mono h hA.le
  have hsA : Real.sin A = |Real.sin A| :=
    (abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith))).symm
  unfold n77_m9_MA
  rw [← hsA]
  have hpi := Real.pi_pos
  apply div_le_div_of_nonneg_right _ hpi.le
  have := mul_le_mul hl hs (abs_nonneg _) (abs_nonneg _)
  nlinarith

/-- `K_α ≤ K_A` for `|α| ≤ A < π/2`, `A > 0`. -/
lemma n77_m9_K_mono {α A : ℝ} (hA0 : 0 < A) (h : |α| ≤ A) (hA : A < π / 2) :
    n77_m9_KA α ≤ n77_m9_KA A := by
  obtain ⟨hl1, hl2, -⟩ := n77_m9_lam_mono hA0 h hA
  obtain ⟨-, hlA, -⟩ := n77_m9_lam_mono hA0 (le_of_eq (abs_of_pos hA0)) hA
  have hs := n77_m9_abs_sin_mono h hA.le
  have hsA : Real.sin A = |Real.sin A| :=
    (abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith))).symm
  have hl2' : 0 ≤ Real.log 2 - n77_m9_lamA α := by
    have := Real.log_pos (one_lt_two (α := ℝ)); linarith
  unfold n77_m9_KA
  refine max_le_max le_rfl ?_
  rw [← hsA]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  have := mul_le_mul (show Real.log 2 - n77_m9_lamA α ≤ Real.log 2 - n77_m9_lamA A by linarith)
    hs (abs_nonneg _) (by linarith)
  nlinarith

end MockTheta.N77
