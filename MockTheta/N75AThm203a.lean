module

public import MockTheta.N75AThm202
public import QSeries.Analytic.ErfcxDawson
public import QSeries.Analytic.PeriodicGaussLimit
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# v193 Theorem 203, part 1: the split of the Dawson series

For `α` with `Re α > 0` and `x_k = π(k+1)/√α`, Dawson's function splits as
`F(x) = −i(√π/2)e^{−x²} + R(x)`, `R(x) = i(√π/2)·erfcx(ix)` (`QSeries.Analytic.dawson_eq_erfcx`),
and for `Im α ≥ 0`: `R(x_k) = √α/(2π(k+1)) + ρ_k(α)` with `‖ρ_k(α)‖ ≤ C‖α‖/(k+1)²`
(`n75_rho_bound`, from `QSeries.Analytic.norm_erfcx_sub_le`). The series of Theorem 202 is then
`(4/√α)·[(√α/(2π))·L₁ + Σ_k s_kρ_k(α) − i(√π/2)·Σ_k s_k e^{−x_k²}]` with
`L₁ = lim Σ_{k≤K} sin(πk/3)/k` (`n75_L1_exists`, `n75_psi_split`).
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- `s_k = sin(π(k+1)/3)`. -/
def n75_sk (k : ℕ) : ℂ := ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ)

/-- `x_k(α) = π(k+1)/√α`. -/
def n75_x (α : ℂ) (k : ℕ) : ℂ := π * ((k : ℂ) + 1) / α ^ (1 / 2 : ℂ)

/-- `R_k(α) = i(√π/2)·erfcx(i x_k)`. -/
def n75_Rk (α : ℂ) (k : ℕ) : ℂ := I * (((√π : ℝ) : ℂ) / 2) * erfcx (I * n75_x α k)

/-- `ρ_k(α) = R_k(α) − √α/(2π(k+1))`. -/
def n75_rho (α : ℂ) (k : ℕ) : ℂ := n75_Rk α k - α ^ (1 / 2 : ℂ) / (2 * π * ((k : ℂ) + 1))

lemma n75_norm_s_le (k : ℕ) : ‖n75_sk k‖ ≤ 1 := by
  rw [n75_sk, norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _

lemma n75_sqrt_im_nonneg {α : ℂ} (hα : 0 ≤ α.im) : 0 ≤ (α ^ (1 / 2 : ℂ)).im := by
  rcases eq_or_ne α 0 with rfl | hα0
  · simp
  rw [cpow_def_of_ne_zero hα0, exp_im]
  apply mul_nonneg (Real.exp_pos _).le
  have harg := arg_nonneg_iff.2 hα
  have harg2 := arg_le_pi α
  have : (log α * (1 / 2 : ℂ)).im = arg α / 2 := by
    simp [log_im]; ring
  rw [this]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])

lemma n75_norm_sqrt_sq (α : ℂ) : ‖α ^ (1 / 2 : ℂ)‖ ^ 2 = ‖α‖ := by
  rw [← norm_pow, n75_sqrt_sq]

lemma n75_Ix_re_nonneg {α : ℂ} (hα : 0 ≤ α.im) (k : ℕ) : 0 ≤ (I * n75_x α k).re := by
  rw [I_mul_re, n75_x, neg_nonneg]
  have h := n75_sqrt_im_nonneg hα
  set z := α ^ (1 / 2 : ℂ)
  have e : (π : ℂ) * ((k : ℂ) + 1) = ((π * ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [e, div_im, ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
  rw [neg_nonpos]
  exact div_nonneg (mul_nonneg (by positivity) h) (normSq_nonneg _)

lemma n75_norm_x {α : ℂ} (hα : α ≠ 0) (k : ℕ) :
    ‖n75_x α k‖ ^ 2 = π ^ 2 * ((k : ℝ) + 1) ^ 2 / ‖α‖ := by
  rw [n75_x, norm_div, div_pow, n75_norm_sqrt_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_pow]
  congr 2
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma n75_x_ne {α : ℂ} (k : ℕ) : n75_x α k ≠ 0 ∨ α = 0 := by
  rcases eq_or_ne α 0 with h | h
  · exact Or.inr h
  left
  rw [n75_x]
  have hs : α ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h' ↦ h h'.1
  refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) ?_) hs
  exact_mod_cast Nat.succ_ne_zero k

/-- `ρ_k(α) = O(‖α‖/(k+1)²)` uniformly for `Im α ≥ 0`. -/
lemma n75_rho_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℂ, 0 ≤ α.im → α ≠ 0 → ∀ k : ℕ,
    ‖n75_rho α k‖ ≤ C * ‖α‖ / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨C0, hC0⟩ := norm_erfcx_sub_le
  refine ⟨√π / 2 * |C0| / π ^ 2, by positivity, fun α hα hα0 k ↦ ?_⟩
  have hx0 : n75_x α k ≠ 0 := (n75_x_ne (α := α) k).resolve_right hα0
  have hw0 : I * n75_x α k ≠ 0 := mul_ne_zero I_ne_zero hx0
  have hb := hC0 (I * n75_x α k) (n75_Ix_re_nonneg hα k) hw0
  have hsα : α ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h' ↦ hα0 h'.1
  have hs := sqrt_pi_ofReal_ne
  have e : n75_rho α k = I * (((√π : ℝ) : ℂ) / 2) *
      (erfcx (I * n75_x α k) - 1 / (((√π : ℝ) : ℂ) * (I * n75_x α k))) := by
    rw [n75_rho, n75_Rk, mul_sub]
    congr 1
    rw [n75_x]
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  rw [e, norm_mul, norm_mul, norm_I, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.2 Real.pi_pos), Complex.norm_ofNat]
  have hwn : ‖I * n75_x α k‖ ^ 2 = π ^ 2 * ((k : ℝ) + 1) ^ 2 / ‖α‖ := by
    rw [norm_mul, norm_I, one_mul, n75_norm_x hα0]
  rw [hwn] at hb
  have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα0
  have hb' : C0 / (π ^ 2 * ((k : ℝ) + 1) ^ 2 / ‖α‖) ≤
      |C0| * ‖α‖ / (π ^ 2 * ((k : ℝ) + 1) ^ 2) := by
    rw [div_div_eq_mul_div]
    gcongr
    exact le_abs_self C0
  calc √π / 2 * ‖erfcx (I * n75_x α k) - 1 / (((√π : ℝ) : ℂ) * (I * n75_x α k))‖
      ≤ √π / 2 * (|C0| * ‖α‖ / (π ^ 2 * ((k : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb.trans hb') (by positivity)
    _ = _ := by field_simp

/-- `F(x_k) = −i(√π/2)e^{−π²(k+1)²/α} + R_k(α)`. -/
lemma n75_dawson_split {α : ℂ} (hα : α ≠ 0) (k : ℕ) :
    n75_dawson (n75_x α k) =
      -I * (((√π : ℝ) : ℂ) / 2) * cexp (-((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2)) + n75_Rk α k := by
  rw [n75_dawson, dawson_eq_erfcx, n75_Rk]
  congr 3
  rw [n75_x, div_pow, n75_sqrt_sq]
  ring

/-- `R_k(α) = √α/(2π(k+1)) + ρ_k(α)`, summed. -/
lemma n75_R_sum (α : ℂ) (K : ℕ) :
    ∑ k ∈ range K, n75_sk k * n75_Rk α k =
      α ^ (1 / 2 : ℂ) / (2 * π) * ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1) +
        ∑ k ∈ range K, n75_sk k * n75_rho α k := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [n75_rho]
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

lemma n75_summable_inv_sq : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using h

lemma n75_rho_summable {α : ℂ} (hα : 0 ≤ α.im) (hα0 : α ≠ 0) :
    Summable (fun k ↦ n75_sk k * n75_rho α k) := by
  obtain ⟨C, hC0, hC⟩ := n75_rho_bound
  refine Summable.of_norm_bounded (n75_summable_inv_sq.mul_left (C * ‖α‖)) fun k ↦ ?_
  rw [norm_mul]
  calc ‖n75_sk k‖ * ‖n75_rho α k‖ ≤ 1 * (C * ‖α‖ / ((k : ℝ) + 1) ^ 2) :=
        mul_le_mul (n75_norm_s_le k) (hC α hα hα0 k) (norm_nonneg _) zero_le_one
    _ = _ := by ring

lemma n75_first_summable {α : ℂ} (hα : 0 < α.re) :
    Summable (fun k : ℕ ↦ n75_sk k * cexp (-((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2))) := by
  set c := (π : ℂ) ^ 2 / α
  have hc : 0 < c.re := by
    have := n75_re_ofReal_div_pos hα (p := π ^ 2) (by positivity)
    push_cast at this; exact this
  set ε := Real.exp (-c.re)
  have hε1 : ε < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos _).le hε1)
    fun k ↦ ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (n75_norm_s_le k)).trans ?_
  rw [show -(c * ((k : ℂ) + 1) ^ 2) = -c * (((k : ℝ) + 1 : ℝ) : ℂ) ^ 2 by push_cast; ring,
    _root_.norm_cexp_neg_mul_sq, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

/-- For `Re α > 0`: `Σ_{k<K} s_k R_k(α) → (√α/4)·T + i(√π/2)·Σ_k s_k e^{−π²(k+1)²/α}` where
`T` is the sum of Theorem 202. -/
lemma n75_R_tendsto {α : ℂ} (hα : 0 < α.re) {T : ℂ}
    (hT : HasSum (fun n : ℕ ↦ cexp (-α * ((n : ℂ) + 1 / 6) ^ 2) -
      cexp (-α * ((n : ℂ) + 5 / 6) ^ 2)) T) :
    Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * n75_Rk α k) atTop
      (𝓝 (α ^ (1 / 2 : ℂ) / 4 * T + I * (((√π : ℝ) : ℂ) / 2) *
        ∑' k, n75_sk k * cexp (-((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2)))) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hsα := n75_sqrt_ne hα
  have h1 := (n75_dawson_series hα hT).const_mul (α ^ (1 / 2 : ℂ) / 4)
  have h2 := ((n75_first_summable hα).hasSum.tendsto_sum_nat).const_mul
    (I * (((√π : ℝ) : ℂ) / 2))
  refine (h1.add h2).congr fun K ↦ ?_
  rw [← mul_assoc, show α ^ (1 / 2 : ℂ) / 4 * (4 / α ^ (1 / 2 : ℂ)) = 1 by field_simp, one_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have e := n75_dawson_split hα0 k
  rw [n75_x] at e
  rw [show ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) = n75_sk k from rfl, e]
  ring

/-- `L₁ = lim_K Σ_{k<K} sin(π(k+1)/3)/(k+1)` exists. -/
lemma n75_L1_exists : ∃ L : ℂ, Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1))
    atTop (𝓝 L) := by
  have hτ : (0 : ℝ) < (1 : ℂ).re := by simp
  set α : ℂ := 3 * 1 / 2
  have hα : 0 < α.re := by simp [α]
  have hαi : 0 ≤ α.im := by simp [α]
  have hα0 : α ≠ 0 := by simp [α]
  have hsα := n75_sqrt_ne hα
  have h := n75_R_tendsto hα (n75_theta_form hτ)
  have hρ := (n75_rho_summable hαi hα0).hasSum.tendsto_sum_nat
  refine ⟨_, ((h.sub hρ).const_mul (2 * π / α ^ (1 / 2 : ℂ))).congr fun K ↦ ?_⟩
  rw [n75_R_sum, add_sub_cancel_right, ← mul_assoc]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * π / α ^ (1 / 2 : ℂ) * (α ^ (1 / 2 : ℂ) / (2 * π)) = 1 by field_simp, one_mul]

/-- **The split**: for `Re α > 0`, `Im α ≥ 0` and `T` the sum of Theorem 202,
`T = (4/√α)·[(√α/(2π))·L₁ + Σ_k s_kρ_k(α) − i(√π/2)·Σ_k s_k e^{−π²(k+1)²/α}]`. -/
lemma n75_psi_split {L : ℂ} (hL : Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1))
    atTop (𝓝 L)) {α : ℂ} (hα : 0 < α.re) (hαi : 0 ≤ α.im) {T : ℂ}
    (hT : HasSum (fun n : ℕ ↦ cexp (-α * ((n : ℂ) + 1 / 6) ^ 2) -
      cexp (-α * ((n : ℂ) + 5 / 6) ^ 2)) T) :
    T = 4 / α ^ (1 / 2 : ℂ) * (α ^ (1 / 2 : ℂ) / (2 * π) * L + ∑' k, n75_sk k * n75_rho α k -
      I * (((√π : ℝ) : ℂ) / 2) *
        ∑' k, n75_sk k * cexp (-((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2))) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hsα := n75_sqrt_ne hα
  have h1 := n75_R_tendsto hα hT
  have h2 : Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * n75_Rk α k) atTop
      (𝓝 (α ^ (1 / 2 : ℂ) / (2 * π) * L + ∑' k, n75_sk k * n75_rho α k)) := by
    simp_rw [n75_R_sum]
    exact (hL.const_mul _).add (n75_rho_summable hαi hα0).hasSum.tendsto_sum_nat
  have e := tendsto_nhds_unique h1 h2
  rw [← e]
  field_simp
  ring

end MockTheta.N75
