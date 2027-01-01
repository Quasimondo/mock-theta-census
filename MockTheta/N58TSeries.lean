module

public import MockTheta.N54FThm23
public import QSeries.Analytic.BoundaryTaylor
import Mathlib.Tactic

/-!
# v33 §4: `F(w(x); e^{2πi y(x)})` up to the real axis at `x = 0`

For `w`, `y` holomorphic near `0` with `|w(0)| < ½` and `y` mapping the closed upper half-plane
into itself up to a linear error (`Im x ≥ −ρ ⇒ Im y(x) ≥ −4ρ`), the series
`F(w(x); q) = Σ τ_n(x)`, `τ_n(x) = q^{n(n+1)/2}w(x)ⁿ(−q; q)_n`, `q = e^{2πi y(x)}`, is
holomorphic for `Im x > 0` near `0`, and each of its derivatives has a limit at `0` within the
upper half-plane, namely `Σ_n τ_n⁽ᵏ⁾(0)` (the proof of Proposition T of v33: on a disc of radius
`ρ_n ~ 1/n²` about a point of the closed upper half-plane, `|τ_n| ≤ C·(2|w|)ⁿ`; Cauchy's estimate
gives `|τ_n⁽ᵏ⁾| ≤ C_k·n^{2k}·(2|w|)ⁿ` there).

* `n58_T_tau`: the term `τ_n`;
* `n58_T_tau_bound`: `|q^{n(n+1)/2}wⁿ(−q; q)_n| ≤ (2s)ⁿ·(E^{n²})²` (`|q| ≤ E`, `1 ≤ E`, `|w| ≤ s`);
* `n58_T_F_boundary`: holomorphy for `Im x > 0` near `0`, limits of all derivatives at `0`;
* `n58_T_tau_zero`: `Σ_n τ_n(0) = 1/(1 − 2w(0))` if `y(0) = 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped QTheory Real

noncomputable section

namespace MockTheta.N58

open MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular QSeries.Analytic

/-- The `n`-th term `q^{n(n+1)/2}w(x)ⁿ(−q; q)_n`, `q = e^{2πi y(x)}`, of `F(w(x); q)`. -/
def n58_T_tau (w y : ℂ → ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  qOf (y x) ^ (n * (n + 1) / 2) * w x ^ n * (-qOf (y x); qOf (y x))_n

lemma n58_T_F_eq_tsum (w y : ℂ → ℂ) (x : ℂ) :
    n21_F (qOf (y x)) (w x) = ∑' n, n58_T_tau w y n x := rfl

lemma n58_T_tau_bound {q w : ℂ} {E s : ℝ} (hE : 1 ≤ E) (hq : ‖q‖ ≤ E) (hw : ‖w‖ ≤ s) (n : ℕ) :
    ‖q ^ (n * (n + 1) / 2) * w ^ n * (-q; q)_n‖ ≤ (2 * s) ^ n * (E ^ (n * n)) ^ 2 := by
  have h1 : ‖q ^ (n * (n + 1) / 2)‖ ≤ E ^ (n * n) := by
    rw [norm_pow]
    calc ‖q‖ ^ (n * (n + 1) / 2) ≤ E ^ (n * (n + 1) / 2) :=
          pow_le_pow_left₀ (norm_nonneg _) hq _
      _ ≤ E ^ (n * n) := pow_le_pow_right₀ hE (by
          have : n * (n + 1) ≤ 2 * (n * n) := by nlinarith
          omega)
  have h2 : ‖(-q; q)_n‖ ≤ 2 ^ n * E ^ (n * n) := by
    rw [qPochhammer]
    calc ‖∏ i ∈ Finset.range n, (1 - -q * q ^ i)‖ ≤ ∏ _i ∈ Finset.range n, (2 * E ^ n) := by
          refine (Finset.norm_prod_le _ _).trans
            (Finset.prod_le_prod₀ (h0 := fun _ _ ↦ norm_nonneg _) (h1 := fun i hi ↦ ?_))
          have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
          have e : (1 - -q * q ^ i) = 1 + q ^ (i + 1) := by ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_pow]
          have h3 : ‖q‖ ^ (i + 1) ≤ E ^ (i + 1) := pow_le_pow_left₀ (norm_nonneg _) hq _
          have h4 : E ^ (i + 1) ≤ E ^ n := pow_le_pow_right₀ hE hi'
          have h5 : 1 ≤ E ^ n := one_le_pow₀ hE
          linarith
      _ = 2 ^ n * E ^ (n * n) := by
          rw [Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul]
  have h0 : ‖w ^ n‖ ≤ s ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw n
  have hE0 : 0 ≤ E := by linarith
  have hs : 0 ≤ s := (norm_nonneg _).trans hw
  rw [norm_mul, norm_mul]
  calc ‖q ^ (n * (n + 1) / 2)‖ * ‖w ^ n‖ * ‖(-q; q)_n‖ ≤
        E ^ (n * n) * s ^ n * (2 ^ n * E ^ (n * n)) := by
          refine mul_le_mul (mul_le_mul h1 h0 (norm_nonneg _) (by positivity)) h2
            (norm_nonneg _) (by positivity)
    _ = (2 * s) ^ n * (E ^ (n * n)) ^ 2 := by ring

lemma n58_T_tau_holo {w y : ℂ → ℂ} {U : Set ℂ} (hw : DifferentiableOn ℂ w U)
    (hy : DifferentiableOn ℂ y U) (n : ℕ) : DifferentiableOn ℂ (n58_T_tau w y n) U := by
  have hq : DifferentiableOn ℂ (fun x ↦ qOf (y x)) U := by
    unfold qOf; fun_prop
  unfold n58_T_tau qPochhammer
  refine (hq.pow _ |>.mul (hw.pow _)).mul ?_
  exact DifferentiableOn.fun_finsetProd fun i _ ↦
    (differentiableOn_const _).sub ((hq.neg).mul (hq.pow _))

lemma n58_T_summable_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * k) * t ^ n := by
  have h0 : Summable fun n : ℕ ↦ ((n : ℝ)) ^ (2 * k) * t ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * k)
      (show ‖t‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos ht0]; exact ht1)
  have h : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * k) * t ^ (n + 1) :=
    (summable_nat_add_iff 1).2 h0
  refine (h.mul_left t⁻¹).congr fun n ↦ ?_
  rw [Nat.cast_add_one, pow_succ]
  field_simp

/-- **Boundary behaviour of `F(w(x); e^{2πi y(x)})` at `0`** (explicit radius). -/
theorem n58_T_F_boundary_aux {w y : ℂ → ℂ} {r t : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1)
    (hw : DifferentiableOn ℂ w (ball 0 r)) (hy : DifferentiableOn ℂ y (ball 0 r))
    (hwt : ∀ x ∈ ball (0 : ℂ) r, 2 * ‖w x‖ ≤ t)
    (hyi : ∀ x ∈ ball (0 : ℂ) r, ∀ ρ : ℝ, 0 ≤ ρ → -ρ ≤ x.im → -(4 * ρ) ≤ (y x).im) :
    DifferentiableOn ℂ (fun x ↦ n21_F (qOf (y x)) (w x)) ({x | 0 < x.im} ∩ ball 0 (r / 4)) ∧
    ∀ k, Tendsto (iteratedDeriv k (fun x ↦ n21_F (qOf (y x)) (w x)))
      (𝓝[{x | 0 < x.im} ∩ ball 0 (r / 4)] 0)
      (𝓝 (∑' n, iteratedDeriv k (n58_T_tau w y n) 0)) := by
  set K : Set ℂ := {x | 0 ≤ x.im} ∩ closedBall 0 (r / 4)
  set V : Set ℂ := {x | 0 < x.im} ∩ ball 0 (r / 4)
  set ρ : ℕ → ℝ := fun n ↦ r / 4 / ((n : ℝ) + 1) ^ 2
  set C : ℝ := Real.exp (2 * π * r) ^ 2
  set M : ℕ → ℝ := fun n ↦ t ^ n * C
  have hρ : ∀ n, 0 < ρ n := fun n ↦ by positivity
  have hρle : ∀ n, ρ n ≤ r / 4 := fun n ↦ by
    refine div_le_self (by positivity) ?_
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    nlinarith
  have hτ : ∀ n, DifferentiableOn ℂ (n58_T_tau w y n) (ball 0 r) := n58_T_tau_holo hw hy
  have hK : ∀ n, ∀ x ∈ K, closedBall x (ρ n) ⊆ ball 0 r := by
    intro n x hx z hz
    rw [mem_closedBall] at hz
    have hx' : dist x 0 ≤ r / 4 := hx.2
    rw [mem_ball]
    linarith [dist_triangle z x 0, hρle n]
  have hM : ∀ n, ∀ x ∈ K, ∀ z ∈ closedBall x (ρ n), ‖n58_T_tau w y n z‖ ≤ M n := by
    intro n x hx z hz
    have hzr := hK n x hx hz
    have hzi : -ρ n ≤ z.im := by
      have h1 : |z.im - x.im| ≤ ‖z - x‖ := by
        rw [← sub_im]; exact abs_im_le_norm _
      have h2 : ‖z - x‖ ≤ ρ n := by rw [← dist_eq_norm]; exact hz
      have h3 : (0 : ℝ) ≤ x.im := hx.1
      linarith [neg_abs_le (z.im - x.im)]
    have hyz := hyi z hzr (ρ n) (hρ n).le hzi
    set E := Real.exp (8 * π * ρ n)
    have hE : 1 ≤ E := Real.one_le_exp (by have := hρ n; positivity)
    have hq : ‖qOf (y z)‖ ≤ E := by
      rw [norm_qOf]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hb := n58_T_tau_bound hE hq (le_of_eq rfl : ‖w z‖ ≤ ‖w z‖) n
    have hEn : E ^ (n * n) ≤ Real.exp (2 * π * r) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 : ((n * n : ℕ) : ℝ) * ρ n ≤ r / 4 := by
        have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
        simp only [ρ]
        rw [mul_div_assoc', div_le_iff₀ hn]
        push_cast
        have : (0 : ℝ) ≤ r / 4 := by positivity
        nlinarith [n.cast_nonneg (α := ℝ)]
      nlinarith [Real.pi_pos]
    have hwz : 2 * ‖w z‖ ≤ t := hwt z hzr
    calc ‖n58_T_tau w y n z‖ ≤ (2 * ‖w z‖) ^ n * (E ^ (n * n)) ^ 2 := hb
      _ ≤ t ^ n * C :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hwz n)
            (pow_le_pow_left₀ (by positivity) hEn 2) (by positivity) (by positivity)
  have hs : ∀ k, Summable fun n ↦ M n / ρ n ^ k := by
    intro k
    refine ((n58_T_summable_bound ht0 ht1 k).mul_left (C * (4 / r) ^ k)).congr fun n ↦ ?_
    simp only [M, ρ]
    rw [div_pow, div_pow, div_pow, ← pow_mul]
    field_simp
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hVK : V ⊆ K := fun x hx ↦
    ⟨show 0 ≤ x.im from le_of_lt hx.1, ball_subset_closedBall hx.2⟩
  have h0K : (0 : ℂ) ∈ K := ⟨by simp, mem_closedBall_self (by positivity)⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · exact differentiableOn_tsum_of_bound hτ hρ hK hM (by simpa using hs 0) hV hVK
  · exact tendsto_iteratedDeriv_tsum_of_bound isOpen_ball hτ hρ hK hM hs hV hVK k h0K

/-- **Boundary behaviour of `F(w(x); e^{2πi y(x)})` at `0`.** If `w`, `y` are holomorphic on
`B(0, R)`, `|w(0)| < ½` and `Im x ≥ −ρ ⇒ Im y(x) ≥ −4ρ` there, then for some `ε > 0` the function
`x ↦ F(w(x); e^{2πi y(x)})` is holomorphic on `{Im x > 0} ∩ B(0, ε)` and every derivative tends,
as `x → 0` within this set, to the sum of the derivatives at `0` of the terms. -/
theorem n58_T_F_boundary {w y : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hw : DifferentiableOn ℂ w (ball 0 R)) (hy : DifferentiableOn ℂ y (ball 0 R))
    (hw0 : ‖w 0‖ < 1 / 2)
    (hyi : ∀ x ∈ ball (0 : ℂ) R, ∀ ρ : ℝ, 0 ≤ ρ → -ρ ≤ x.im → -(4 * ρ) ≤ (y x).im) :
    ∃ ε > 0, ε ≤ R ∧
      DifferentiableOn ℂ (fun x ↦ n21_F (qOf (y x)) (w x)) ({x | 0 < x.im} ∩ ball 0 ε) ∧
      ∀ k, Tendsto (iteratedDeriv k (fun x ↦ n21_F (qOf (y x)) (w x)))
        (𝓝[{x | 0 < x.im} ∩ ball 0 ε] 0) (𝓝 (∑' n, iteratedDeriv k (n58_T_tau w y n) 0)) := by
  set t : ℝ := (2 * ‖w 0‖ + 1) / 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by simp only [t]; linarith
  have hc : ContinuousAt w 0 := hw.continuousOn.continuousAt (ball_mem_nhds 0 hR)
  have hev : ∀ᶠ x in 𝓝 (0 : ℂ), ‖w x‖ < t / 2 :=
    hc.norm.eventually (gt_mem_nhds (by simp only [t]; linarith))
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 hev
  set r := min δ R
  have hr : 0 < r := lt_min hδ hR
  have hrR : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (min_le_right _ _)
  obtain ⟨h1, h2⟩ := n58_T_F_boundary_aux hr ht0 ht1 (hw.mono hrR) (hy.mono hrR)
    (fun x hx ↦ by
      have := hδb (ball_subset_ball (min_le_left _ _) hx)
      simp only [mem_ofPred_eq] at this
      linarith)
    (fun x hx ↦ hyi x (hrR hx))
  exact ⟨r / 4, by positivity, by linarith [min_le_right δ R], h1, h2⟩

lemma n58_T_qP_one (n : ℕ) : ((-1 : ℂ); 1)_n = 2 ^ n := by
  rw [qPochhammer]
  simp only [one_pow, mul_one, sub_neg_eq_add]
  rw [Finset.prod_const, Finset.card_range]
  norm_num

/-- `Σ_n τ_n(0) = 1/(1 − 2w(0))` when `y(0) = 0` and `|w(0)| < ½`. -/
lemma n58_T_tau_zero {w y : ℂ → ℂ} (hy0 : y 0 = 0) (hw0 : ‖w 0‖ < 1 / 2) :
    ∑' n, iteratedDeriv 0 (n58_T_tau w y n) 0 = (1 - 2 * w 0)⁻¹ := by
  have h : ∀ n, iteratedDeriv 0 (n58_T_tau w y n) 0 = (2 * w 0) ^ n := fun n ↦ by
    rw [iteratedDeriv_zero, n58_T_tau, hy0]
    simp only [qOf, mul_zero, Complex.exp_zero, one_pow, one_mul]
    rw [n58_T_qP_one, mul_pow, mul_comm]
  simp_rw [h]
  exact tsum_geometric_of_norm_lt_one (by rw [norm_mul]; norm_num; linarith)

end MockTheta.N58
