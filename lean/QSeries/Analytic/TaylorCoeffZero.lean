module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic
public import QSeries.Analytic.BoundaryTaylor
import Mathlib.Tactic

/-!
# Taylor series at `0` as formal power series

For `f : ℂ → ℂ`, `taylorCoeff f k = f⁽ᵏ⁾(0)/k!` and `taylorSer f = Σ taylorCoeff f k·Xᵏ`.

* `taylorSer_mul`, `taylorSer_add`, `taylorSer_sub`, `taylorSer_const`, `taylorSer_pow`,
  `taylorSer_sum`, `taylorSer_id_pow`: `taylorSer` is multiplicative and additive on functions
  analytic at `0` (Leibniz's rule);
* `taylorCoeff_mul_comp`: for `Y(0) = 0` the coefficients of order `≤ m` of `W·(A ∘ Y)` are those
  of `T(W)·Σ_{k ≤ m} [vᵏ]A·T(Y)ᵏ` (formal substitution, truncated);
* `taylorCoeff_tsum`: a series of holomorphic functions on a disc with a summable bound may be
  expanded termwise.
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology PowerSeries

noncomputable section

/-- The Taylor coefficient `f⁽ᵏ⁾(0)/k!`. -/
def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k f 0 / k.factorial

/-- The Taylor series of `f` at `0`, as a formal power series. -/
def taylorSer (f : ℂ → ℂ) : PowerSeries ℂ := PowerSeries.mk (taylorCoeff f)

variable {f g : ℂ → ℂ}

lemma coeff_taylorSer (f : ℂ → ℂ) (k : ℕ) : coeff k (taylorSer f) = taylorCoeff f k :=
  coeff_mk _ _

lemma taylorSer_congr (h : f =ᶠ[𝓝 0] g) : taylorSer f = taylorSer g := by
  ext k
  simp only [coeff_taylorSer, taylorCoeff, h.iteratedDeriv_eq k]

lemma taylorSer_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSer (fun x ↦ f x * g x) = taylorSer f * taylorSer g := by
  ext k
  have h := coeff_mk_mul_taylor (fun i ↦ iteratedDeriv i f 0) (fun i ↦ iteratedDeriv i g 0) k
  rw [coeff_taylorSer, taylorCoeff]
  change iteratedDeriv k (fun x ↦ f x * g x) 0 / k.factorial =
    coeff k ((PowerSeries.mk fun i ↦ iteratedDeriv i f 0 / i.factorial) *
      PowerSeries.mk fun i ↦ iteratedDeriv i g 0 / i.factorial)
  rw [h, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]

lemma taylorSer_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSer (fun x ↦ f x + g x) = taylorSer f + taylorSer g := by
  ext k
  simp only [map_add, coeff_taylorSer, taylorCoeff]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

lemma taylorSer_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSer (fun x ↦ f x - g x) = taylorSer f - taylorSer g := by
  ext k
  simp only [map_sub, coeff_taylorSer, taylorCoeff]
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

lemma taylorSer_const (c : ℂ) : taylorSer (fun _ ↦ c) = C c := by
  ext k
  rw [coeff_taylorSer, taylorCoeff, iteratedDeriv_const, coeff_C]
  split_ifs with h <;> simp [h]

lemma taylorSer_id_pow (k : ℕ) : taylorSer (fun x ↦ x ^ k) = X ^ k := by
  ext n
  rw [coeff_taylorSer, taylorCoeff, iteratedDeriv_fun_pow_zero, coeff_X_pow]
  split_ifs with h
  · subst h; exact div_self (by exact_mod_cast n.factorial_ne_zero)
  · simp

lemma taylorSer_pow (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSer (fun x ↦ f x ^ n) = taylorSer f ^ n := by
  induction n with
  | zero => simpa using taylorSer_const 1
  | succ n ih =>
    simp_rw [pow_succ]
    rw [taylorSer_mul (f := fun x ↦ f x ^ n) (g := f) (hf.pow n) hf, ih]

lemma taylorSer_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    taylorSer (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, taylorSer (F i) := by
  ext k
  simp only [map_sum, coeff_taylorSer, taylorCoeff]
  rw [iteratedDeriv_fun_sum fun i hi ↦ (hF i hi).contDiffAt, Finset.sum_div]

lemma taylorSer_const_mul (c : ℂ) (hf : AnalyticAt ℂ f 0) :
    taylorSer (fun x ↦ c * f x) = C c * taylorSer f := by
  rw [taylorSer_mul analyticAt_const hf, taylorSer_const]

lemma X_dvd_taylorSer (hf0 : f 0 = 0) : X ∣ taylorSer f := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_taylorSer, taylorCoeff]
  simp [hf0]

/-- **Truncated substitution.** If `Y(0) = 0` and `W`, `A`, `Y` are analytic at `0`, the
coefficients of order `≤ m` of `W·(A ∘ Y)` are those of `T(W)·Σ_{k ≤ m} [vᵏ]A·T(Y)ᵏ`. -/
theorem taylorCoeff_mul_comp {W A Y : ℂ → ℂ} (hW : AnalyticAt ℂ W 0) (hA : AnalyticAt ℂ A 0)
    (hY : AnalyticAt ℂ Y 0) (hY0 : Y 0 = 0) {i m : ℕ} (him : i ≤ m) :
    taylorCoeff (fun x ↦ W x * A (Y x)) i =
      coeff i (taylorSer W *
        ∑ k ∈ Finset.range (m + 1), C (taylorCoeff A k) * taylorSer Y ^ k) := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_eventuallyEq_sum_add_pow_mul (m + 1)
  have hB' : AnalyticAt ℂ B (Y 0) := by rw [hY0]; exact hB
  have hBY : AnalyticAt ℂ (fun x ↦ B (Y x)) 0 := hB'.comp hY
  have hYc : Tendsto Y (𝓝 0) (𝓝 0) := by
    have := hY.continuousAt.tendsto; rwa [hY0] at this
  have he : (fun x ↦ W x * A (Y x)) =ᶠ[𝓝 0] fun x ↦
      W x * ∑ k ∈ Finset.range (m + 1), taylorCoeff A k * Y x ^ k +
      W x * (Y x ^ (m + 1) * B (Y x)) := by
    filter_upwards [hYc.eventually hAB] with x hx
    rw [hx]
    simp only [smul_eq_mul, taylorCoeff]
    rw [mul_add]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hP : AnalyticAt ℂ (fun x ↦ ∑ k ∈ Finset.range (m + 1), taylorCoeff A k * Y x ^ k) 0 :=
    Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (hY.pow k)
  have hYm : AnalyticAt ℂ (fun x ↦ Y x ^ (m + 1)) 0 := hY.pow _
  have h1 : AnalyticAt ℂ (fun x ↦ W x * ∑ k ∈ Finset.range (m + 1), taylorCoeff A k * Y x ^ k)
    0 := hW.mul hP
  have h2 : AnalyticAt ℂ (fun x ↦ Y x ^ (m + 1) * B (Y x)) 0 := hYm.mul hBY
  have h3 : AnalyticAt ℂ (fun x ↦ W x * (Y x ^ (m + 1) * B (Y x))) 0 := hW.mul h2
  rw [← coeff_taylorSer, taylorSer_congr he, taylorSer_add h1 h3, taylorSer_mul hW hP,
    taylorSer_mul hW h2, taylorSer_mul hYm hBY, taylorSer_pow hY,
    taylorSer_sum (F := fun k x ↦ taylorCoeff A k * Y x ^ k) _
      fun k _ ↦ analyticAt_const.mul (hY.pow k), map_add]
  have h0 : coeff i (taylorSer W * (taylorSer Y ^ (m + 1) * taylorSer fun x ↦ B (Y x))) = 0 := by
    have hd : X ^ (m + 1) ∣ taylorSer W * (taylorSer Y ^ (m + 1) * taylorSer fun x ↦ B (Y x)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_taylorSer hY0) _) _) _
    exact X_pow_dvd_iff.1 hd i (Nat.lt_succ_of_le him)
  rw [h0, add_zero]
  congr 3
  funext k
  rw [taylorSer_const_mul (f := fun x ↦ Y x ^ k) _ (hY.pow k), taylorSer_pow hY]

/-- **Termwise Taylor coefficients** of a series of holomorphic functions on `B(0, r)` with a
summable bound. -/
theorem taylorCoeff_tsum {σ : ℕ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hσ : ∀ n, DifferentiableOn ℂ (σ n) (ball 0 r)) {M : ℕ → ℝ}
    (hM : ∀ n, ∀ x ∈ ball (0 : ℂ) r, ‖σ n x‖ ≤ M n) (hs : Summable M) (k : ℕ) :
    taylorCoeff (fun x ↦ ∑' n, σ n x) k = ∑' n, taylorCoeff (σ n) k := by
  have hr4 : 0 < r / 4 := by positivity
  have hK : ∀ n : ℕ, ∀ x ∈ closedBall (0 : ℂ) (r / 4), closedBall x (r / 4) ⊆ ball 0 r := by
    intro n x hx y hy
    rw [mem_closedBall] at hx hy
    rw [mem_ball]
    linarith [dist_triangle y x 0]
  have hMK : ∀ n : ℕ, ∀ x ∈ closedBall (0 : ℂ) (r / 4), ∀ y ∈ closedBall x (r / 4),
      ‖σ n y‖ ≤ M n := fun n x hx y hy ↦ hM n y (hK n x hx hy)
  have h := iteratedDeriv_tsum_of_bound (ρ := fun _ ↦ r / 4) isOpen_ball hσ (fun _ ↦ hr4) hK hMK
    (fun j ↦ hs.div_const _) isOpen_ball ball_subset_closedBall k (mem_ball_self hr4)
  simp only [taylorCoeff]
  rw [h, tsum_div_const]

end

end QSeries.Analytic
