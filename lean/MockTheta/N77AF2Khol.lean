module

public import MockTheta.N76EP288
public import MockTheta.OddEven
import Mathlib.Tactic

/-!
# `K₊`, `K₋` are holomorphic on `Re τ > 0`

`e_j(p), o_j(p)` (`n76_e1, n76_o1, n76_e2, n76_o2`) are the even/odd parts of the dual series
`Σ_n iⁿp^{n(n+2s+1)/2}/(p²; p²)_n`, `p = e^{−π²/τ}`. On `U_r = {τ : Re(π²/τ) > r}` (`r > 0`) the
terms are holomorphic and bounded by `e^{q/(1−q)²}e^{−rn}`, `q = e^{−2r}` (`n76_norm_dt_le`), so
the sums are holomorphic there (`differentiableOn_tsum_of_summable_norm`); the sets `U_r` cover
`Re τ > 0`. With `G(±i; q)` holomorphic (`V189.differentiableAt_gc`), `K₊ = e₂G(i) + o₂G(−i)` and
`K₋ = o₁G(i) + e₁G(−i)` are holomorphic on `Re τ > 0` (`n77_af2_K_diff`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189

/-- `U_r = {τ : Re(π²/τ) > r}`. -/
def n77_af2_Ur (r : ℝ) : Set ℂ := {τ | r < ((π : ℂ) ^ 2 / τ).re}

lemma n77_af2_isOpen_Ur (r : ℝ) (hr : 0 < r) : IsOpen (n77_af2_Ur r) := by
  have e : n77_af2_Ur r = ({0}ᶜ : Set ℂ) ∩ (fun τ ↦ ((π : ℂ) ^ 2 / τ).re) ⁻¹' Ioi r := by
    ext τ; constructor
    · intro h
      refine ⟨fun h0 ↦ ?_, h⟩
      have h' : r < ((π : ℂ) ^ 2 / τ).re := h
      rw [mem_singleton_iff.1 h0, div_zero, zero_re] at h'
      linarith
    · intro h; exact h.2
  rw [e]
  exact ContinuousOn.isOpen_inter_preimage (continuous_re.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun τ hτ ↦ mem_compl_singleton_iff.1 hτ))
    isOpen_compl_singleton isOpen_Ioi

lemma n77_af2_re_pos_of_Ur {r : ℝ} (hr : 0 < r) {τ : ℂ} (h : τ ∈ n77_af2_Ur r) : 0 < τ.re := by
  have h' : r < ((π : ℂ) ^ 2 / τ).re := h
  have hτ : τ ≠ 0 := by rintro rfl; simp at h'; linarith
  rw [div_eq_mul_inv, ← ofReal_pow, re_ofReal_mul, inv_re] at h'
  have hn : 0 < normSq τ := normSq_pos.2 hτ
  have : 0 < π ^ 2 * (τ.re / normSq τ) := by linarith
  have h2 : 0 < τ.re / normSq τ := pos_of_mul_pos_right this (by positivity)
  exact (div_pos_iff_of_pos_right hn).1 h2

lemma n77_af2_ne_of_Ur {r : ℝ} (hr : 0 < r) {τ : ℂ} (h : τ ∈ n77_af2_Ur r) : τ ≠ 0 := by
  intro h0; have := n77_af2_re_pos_of_Ur hr h; rw [h0, zero_re] at this; exact lt_irrefl _ this

/-- The uniform bound of the dual terms on `U_r`. -/
lemma n77_af2_dt_le {r : ℝ} (hr : 0 < r) {τ : ℂ} (h : τ ∈ n77_af2_Ur r) (s n : ℕ) :
    ‖n76_dt s τ n‖ ≤ Real.exp (Real.exp (-(2 * r)) / (1 - Real.exp (-(2 * r))) ^ 2) *
      Real.exp (-r) ^ n := by
  have hτ := n77_af2_re_pos_of_Ur hr h
  have h' : r < ((π : ℂ) ^ 2 / τ).re := h
  refine (n76_norm_dt_le hτ s n).trans ?_
  have hq0 : Real.exp (-(2 * r)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hp := n76_norm_p2 hτ
  have hpq : ‖n76_p2 τ‖ ≤ Real.exp (-(2 * r)) := by
    rw [hp]; exact Real.exp_le_exp.2 (by linarith)
  have hp1 : ‖n76_p2 τ‖ < 1 := hpq.trans_lt hq0
  refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
  · refine Real.exp_le_exp.2 (div_le_div₀ (Real.exp_pos _).le hpq (by nlinarith) ?_)
    have := norm_nonneg (n76_p2 τ)
    nlinarith
  · exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) n

/-- The dual terms are holomorphic in `τ ≠ 0` with `‖p²‖ < 1`. -/
lemma n77_af2_dt_diff {r : ℝ} (hr : 0 < r) (s n : ℕ) :
    DifferentiableOn ℂ (fun τ ↦ n76_dt s τ n) (n77_af2_Ur r) := by
  intro τ h
  have hτ := n77_af2_re_pos_of_Ur hr h
  have h0 := n77_af2_ne_of_Ur hr h
  have hp2 : DifferentiableAt ℂ n76_p2 τ := by
    unfold n76_p2
    exact ((differentiableAt_const _).div differentiableAt_id h0).cexp
  have hpoch : DifferentiableAt ℂ (fun τ ↦ pochQ (n76_p2 τ) n) τ := by
    unfold pochQ
    exact DifferentiableAt.fun_finsetProd fun k _ ↦ (differentiableAt_const _).sub (hp2.pow _)
  have hne : pochQ (n76_p2 τ) n ≠ 0 := pochQ_ne (n76_norm_p2_lt hτ) n
  unfold n76_dt
  refine (((differentiableAt_const _).mul ?_).div hpoch hne).differentiableWithinAt
  exact (((differentiableAt_const _).div differentiableAt_id h0).neg.mul
    (differentiableAt_const _)).cexp

/-- A parity part of the dual series is holomorphic on `Re τ > 0`. -/
lemma n77_af2_par_diff (s : ℕ) (P : ℕ → Prop) [DecidablePred P] {τ : ℂ} (hτ : 0 < τ.re) :
    DifferentiableAt ℂ (fun τ ↦ ∑' n : ℕ, if P n then n76_dt s τ n else 0) τ := by
  set r := ((π : ℂ) ^ 2 / τ).re / 2
  have hr : 0 < r := by have := n76_rho_pos hτ; positivity
  have hmem : τ ∈ n77_af2_Ur r := by
    show r < ((π : ℂ) ^ 2 / τ).re
    have := n76_rho_pos hτ; simp only [r]; linarith
  have hU := n77_af2_isOpen_Ur r hr
  have hsum : Summable fun n : ℕ ↦ Real.exp (Real.exp (-(2 * r)) /
      (1 - Real.exp (-(2 * r))) ^ 2) * Real.exp (-r) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  have hd : DifferentiableOn ℂ (fun τ ↦ ∑' n : ℕ, if P n then n76_dt s τ n else 0)
      (n77_af2_Ur r) := by
    refine differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_) hU fun n τ hτ ↦ ?_
    · by_cases hn : P n
      · simp only [hn, if_true]; exact n77_af2_dt_diff hr s n
      · simp only [hn, if_false]; exact differentiableOn_const _
    · by_cases hn : P n
      · simp only [hn, if_true]; exact n77_af2_dt_le hr hτ s n
      · simp only [hn, if_false, norm_zero]; positivity
  exact hd.differentiableAt (hU.mem_nhds hmem)

/-- `K₊` and `K₋` are holomorphic on `Re τ > 0`. -/
theorem n77_af2_K_diff :
    DifferentiableOn ℂ n76_Kp {τ : ℂ | 0 < τ.re} ∧
    DifferentiableOn ℂ n76_Km {τ : ℂ | 0 < τ.re} := by
  have hI : ‖I‖ ≤ 1 := by simp
  have hmI : ‖-I‖ ≤ 1 := by simp
  have he1 : ∀ τ : ℂ, 0 < τ.re → DifferentiableAt ℂ n76_e1 τ := fun τ h ↦
    n77_af2_par_diff 0 Even h
  have he2 : ∀ τ : ℂ, 0 < τ.re → DifferentiableAt ℂ n76_e2 τ := fun τ h ↦
    n77_af2_par_diff 1 Even h
  have ho1 : ∀ τ : ℂ, 0 < τ.re → DifferentiableAt ℂ n76_o1 τ := fun τ h ↦ by
    have := n77_af2_par_diff 0 (fun n ↦ ¬ Even n) h
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    simp only [n76_o1]
    exact tsum_congr fun n ↦ by by_cases hn : Even n <;> simp [hn]
  have ho2 : ∀ τ : ℂ, 0 < τ.re → DifferentiableAt ℂ n76_o2 τ := fun τ h ↦ by
    have := n77_af2_par_diff 1 (fun n ↦ ¬ Even n) h
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    simp only [n76_o2]
    exact tsum_congr fun n ↦ by by_cases hn : Even n <;> simp [hn]
  refine ⟨fun τ h ↦ ?_, fun τ h ↦ ?_⟩
  · have h' : 0 < τ.re := h
    exact (((he2 τ h').mul (differentiableAt_gc hI h')).add
      ((ho2 τ h').mul (differentiableAt_gc hmI h'))).differentiableWithinAt
  · have h' : 0 < τ.re := h
    exact (((ho1 τ h').mul (differentiableAt_gc hI h')).add
      ((he1 τ h').mul (differentiableAt_gc hmI h'))).differentiableWithinAt

end MockTheta.N77
