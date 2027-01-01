module

public import MockTheta.N62SDefs
import Mathlib.Tactic

/-!
# v17 Proposition 2: the functional equation of `1/Φ_b` in the direction `b`

Notation of `MockTheta.N62SDefs`: `Ψ = n62_s_Psi x = N29.n29_Psi x (1/2)`, the continuation of
`1/Φ_b` (Faddeev's integral `Λ = fadInt x · (1/2)` on the strip, continued by the functional
equation in the direction `i/b`), `b = z9_b x`, `w = 2πby`.

* `n62_s_T_eq`: `T_M(w) = T_{N(w)}(w)` for every integer `M` with `|Im w − 2πM| < π(1 + Re x)`
  (`Re x < 1`): the representative of `Ψ` may be taken with any admissible `M`;
* `n62_s_Psi_shift`: **the functional equation in the direction `b`**,
  `Ψ(y − ib)·(1 + e^{2πby − πix}) = Ψ(y)` for `y`, `y − ib` not poles of `Ψ` (v16 Lemma Φ (ii)
  for the continuation; from `fadInt_exp_shift_x` where `|Im(w − πix − 2πiM)| < π`, and by
  continuity of `Ψ` on the remaining lines);
* `n62_s_Psi_shift_iter`: iterated, `Ψ(y − iNb)·Π_{j<N}(1 + e^{2πby − πix(2j + 1)}) = Ψ(y)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 QSeries.Analytic

variable {x : ℂ}

/-- The representative `T_M` of `Ψ` is independent of the admissible integer `M`. -/
theorem n62_s_T_eq {c : ℝ} (hx : 0 < x.re) (hx1 : x.re < 1) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {w : ℂ} {M : ℤ} (hM : |w.im - 2 * π * M| < π * (1 + x.re)) :
    n29_T x c w M = n29_T x c w (n29_N w) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := n29_N_spec w
  set N := n29_N w
  rw [abs_lt] at hM
  have hMN1 : ((M : ℝ) - N) * (2 * π) < 3 * π := by nlinarith
  have hMN2 : -(3 * π) < ((M : ℝ) - N) * (2 * π) := by nlinarith
  have hlt : (M : ℝ) - N < 3 / 2 := by nlinarith
  have hgt : -(3 / 2) < (M : ℝ) - N := by nlinarith
  have hcases : M = N ∨ M = N + 1 ∨ M = N - 1 := by
    have a1 : M - N < 2 := by
      have : ((M - N : ℤ) : ℝ) < 2 := by push_cast; linarith
      exact_mod_cast this
    have a2 : -2 < M - N := by
      have : (-2 : ℝ) < ((M - N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  rcases hcases with h | h | h
  · rw [h]
  · subst h
    refine n29_T_succ hx hc hc1 hcx ?_
    push_cast at hM
    rw [abs_lt]; constructor <;> nlinarith
  · have e : N = (M + 1 : ℤ) := by omega
    rw [e]
    refine (n29_T_succ hx hc hc1 hcx ?_).symm
    rw [h] at hM ⊢
    push_cast at hM ⊢
    rw [abs_lt]; constructor <;> nlinarith

lemma n62_s_w_sub (hx : 0 < x.re) (y : ℂ) :
    n29_w x (y - I * z9_b x) = n29_w x y - 2 * π * I * x := by
  have hb2 := n29_b_sq hx
  unfold n29_w
  linear_combination (-2 * π * I) * hb2

/-- The functional equation where the strip condition holds strictly. -/
lemma n62_s_Psi_shift_strict {c : ℝ} (hx : 0 < x.re) (hx1 : x.re < 1) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {y : ℂ} {M : ℤ}
    (hM : |(n29_w x y - π * I * x).im - 2 * π * M| < π) :
    n29_Psi x c (y - I * z9_b x) * (1 + cexp (n29_w x y - π * I * x)) = n29_Psi x c y := by
  have hpi := Real.pi_pos
  set w := n29_w x y
  have hw' : |(w - π * I * x - 2 * π * I * M).im| < π := by
    simpa [mul_im, sub_im] using hM
  have hs := fadInt_exp_shift_x (w := w - π * I * x - 2 * π * I * M) hx hc hc1 hcx hw'
  have e1 : w - π * I * x - 2 * π * I * M - π * I * x = (w - 2 * π * I * x) - 2 * π * I * M := by
    ring
  have e2 : w - π * I * x - 2 * π * I * M + π * I * x = w - 2 * π * I * M := by ring
  have e3 : cexp (w - π * I * x - 2 * π * I * M) = cexp (w - π * I * x) := by
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-M, by push_cast; ring⟩
  rw [e1, e2, e3] at hs
  have hre : (w - π * I * x).im = w.im - π * x.re := by simp [mul_im]
  rw [hre, abs_lt] at hM
  have hM1 : |(w - 2 * π * I * x).im - 2 * π * M| < π * (1 + x.re) := by
    rw [show (w - 2 * π * I * x).im = w.im - 2 * π * x.re by simp [mul_im], abs_lt]
    constructor <;> nlinarith
  have hM2 : |w.im - 2 * π * M| < π * (1 + x.re) := by
    rw [abs_lt]; constructor <;> nlinarith
  rw [n29_Psi, n29_Psi, n62_s_w_sub hx, ← n62_s_T_eq hx hx1 hc hc1 hcx hM1,
    ← n62_s_T_eq hx hx1 hc hc1 hcx hM2, n29_T, n29_T]
  have hP : n29_P x (w - 2 * π * I * x) M = n29_P x w M := by
    have hx0 : x ≠ 0 := n29_ne_zero_of_re hx
    have hf : ∀ j : ℤ, n29_f x (w - 2 * π * I * x) j = n29_f x w j := fun j ↦ by
      unfold n29_f
      congr 1
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by field_simp; push_cast; ring⟩
    unfold n29_P
    simp only [hf]
  rw [hP, Complex.exp_neg, Complex.exp_neg, hs]
  have h0 : cexp (fadInt x (w - 2 * π * I * M) c) ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 + cexp (w - π * I * x) ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hs; exact Complex.exp_ne_zero _ hs
  field_simp

lemma n62_s_w_path (hx : 0 < x.re) (y : ℂ) (s : ℝ) :
    n29_w x (y + s * (I / z9_b x)) = n29_w x y + 2 * π * I * s := by
  have hb := n29_b_ne hx
  unfold n29_w
  field_simp

/-- **The functional equation in the direction `b`**: `Ψ(y − ib)·(1 + e^{2πby − πix}) = Ψ(y)`
at every `y` such that neither `y` nor `y − ib` is a pole of `Ψ`. -/
theorem n62_s_Psi_shift {c : ℝ} (hx : 0 < x.re) (hx1 : x.re < 1) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {y : ℂ} (hg : n29_good x y)
    (hg' : n29_good x (y - I * z9_b x)) :
    n29_Psi x c (y - I * z9_b x) * (1 + cexp (n29_w x y - π * I * x)) = n29_Psi x c y := by
  have hpi := Real.pi_pos
  set a := (n29_w x y - π * I * x).im
  set k : ℤ := ⌊a / (2 * π) + 1 / 2⌋
  have hk1 := Int.floor_le (a / (2 * π) + 1 / 2)
  have hk2 := Int.lt_floor_add_one (a / (2 * π) + 1 / 2)
  have ea : a = 2 * π * (a / (2 * π)) := by field_simp
  have hlo : -π ≤ a - 2 * π * k := by nlinarith
  have hhi : a - 2 * π * k < π := by nlinarith
  set d : ℝ := (π - (a - 2 * π * k)) / (2 * π)
  have hd : 0 < d := by unfold d; apply div_pos <;> linarith
  -- the path `z(s) = y + s·(i/b)`
  set z : ℝ → ℂ := fun s ↦ y + s * (I / z9_b x)
  have hz : Continuous z := by fun_prop
  have hz0 : z 0 = y := by simp [z]
  set F₁ : ℂ → ℂ := fun v ↦ n29_Psi x c (v - I * z9_b x) * (1 + cexp (n29_w x v - π * I * x))
  set F₂ : ℂ → ℂ := fun v ↦ n29_Psi x c v
  have hF₁ : ContinuousAt F₁ y := by
    have h1 := (n29_continuousAt_Psi hx hc hc1 hcx hg').comp
      (f := fun v : ℂ ↦ (x, v - I * z9_b x)) (x := y) (by fun_prop)
    have h2 : ContinuousAt (fun v ↦ 1 + cexp (n29_w x v - π * I * x)) y := by
      unfold n29_w; fun_prop
    exact h1.mul h2
  have hF₂ : ContinuousAt F₂ y :=
    (n29_continuousAt_Psi hx hc hc1 hcx hg).comp (f := fun v : ℂ ↦ (x, v)) (x := y)
      (by fun_prop)
  have t1 : Tendsto (fun s ↦ F₁ (z s)) (𝓝[>] (0 : ℝ)) (𝓝 (F₁ y)) := by
    rw [← hz0]; exact (hF₁.comp_of_eq hz.continuousAt hz0).tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun s ↦ F₂ (z s)) (𝓝[>] (0 : ℝ)) (𝓝 (F₂ y)) := by
    rw [← hz0]; exact (hF₂.comp_of_eq hz.continuousAt hz0).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), F₁ (z s) = F₂ (z s) := by
    filter_upwards [Ioo_mem_nhdsGT hd] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    refine n62_s_Psi_shift_strict hx hx1 hc hc1 hcx (M := k) ?_
    have e : (n29_w x (z s) - π * I * x).im = a + 2 * π * s := by
      simp only [z, n62_s_w_path hx, a]; simp; ring
    rw [e, abs_lt]
    have : s * (2 * π) < π - (a - 2 * π * k) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hs1; linarith
    constructor <;> nlinarith
  exact tendsto_nhds_unique (t1.congr' hev) t2

/-- The functional equation iterated: `Ψ(y − iNb)·Π_{j<N}(1 + e^{2πby − πix(2j+1)}) = Ψ(y)`
when no `y − ijb`, `0 ≤ j ≤ N`, is a pole. -/
theorem n62_s_Psi_shift_iter {c : ℝ} (hx : 0 < x.re) (hx1 : x.re < 1) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {y : ℂ} (N : ℕ)
    (hg : ∀ j ≤ N, n29_good x (y - I * j * z9_b x)) :
    n29_Psi x c (y - I * N * z9_b x) *
      ∏ j ∈ Finset.range N, (1 + cexp (n29_w x y - π * I * x * (2 * j + 1))) =
        n29_Psi x c y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih fun j hj ↦ hg j (by omega)]
    have h := n62_s_Psi_shift hx hx1 hc hc1 hcx (y := y - I * N * z9_b x) (hg N (by omega))
      (by
        have := hg (N + 1) le_rfl
        rwa [show y - I * ((N + 1 : ℕ) : ℂ) * z9_b x = y - I * N * z9_b x - I * z9_b x by
          push_cast; ring] at this)
    rw [← h]
    have e1 : y - I * ((N + 1 : ℕ) : ℂ) * z9_b x = y - I * N * z9_b x - I * z9_b x := by
      push_cast; ring
    have e2 : n29_w x (y - I * N * z9_b x) - π * I * x =
        n29_w x y - π * I * x * (2 * (N : ℂ) + 1) := by
      have hb2 := n29_b_sq hx
      unfold n29_w
      linear_combination (-2 * π * I * N) * hb2
    rw [e1, e2]; ring

end MockTheta.N62
