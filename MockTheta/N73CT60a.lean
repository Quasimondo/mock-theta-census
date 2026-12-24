module

public import MockTheta.N73CT58c
public import MockTheta.N73CShape
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Modular.RogersRamanujanWronskian
import Mathlib.Tactic

/-!
# Ramanujan's fifth-order functions are holomorphic in the unit disc

`f₀, f₁, F₀, F₁, ψ₀, ψ₁` (`N6.n6_c101_*`) are holomorphic for `|q| < 1`
(`n73c_differentiableOn_qser`: `Σ q^{e(n)}u_n(q)` with `e(n) ≥ n` and `u_n` holomorphic and
uniformly bounded on each smaller disc), with their constant terms; `φ₁(r) = r·ψ(r)`,
`ψ(0) = 1`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N6 MockTheta.N60
open scoped Real Topology QTheory

noncomputable section

namespace MockTheta.N73

/-- `Σ q^{e(n)}u_n(q)` is holomorphic on the unit disc if `e(n) ≥ n` and the `u_n` are holomorphic
and uniformly bounded on every disc `|q| < R < 1`. -/
lemma n73c_differentiableOn_qser (e : ℕ → ℕ) (he : ∀ n, n ≤ e n) (u : ℕ → ℂ → ℂ)
    (hu : ∀ n, DifferentiableOn ℂ (u n) (ball 0 1))
    (hb : ∀ R : ℝ, 0 ≤ R → R < 1 → ∃ K : ℝ, ∀ n, ∀ q : ℂ, ‖q‖ ≤ R → ‖u n q‖ ≤ K) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, q ^ (e n) * u n q) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set R := (‖z‖ + 1) / 2
  have hR0 : 0 ≤ R := by positivity
  have hR : R < 1 := by simp only [R]; linarith
  have hzR : ‖z‖ < R := by simp only [R]; linarith
  obtain ⟨K, hK⟩ := hb R hR0 hR
  have hd : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, q ^ (e n) * u n q) (ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hR0 hR).mul_right K) (fun n ↦ ?_) isOpen_ball
      fun n w hw ↦ ?_
    · exact ((differentiableOn_pow _).mul (hu n)).mono (ball_subset_ball hR.le)
    · have hw' : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hw).le
      rw [norm_mul, norm_pow]
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK n w hw')
      calc ‖w‖ ^ e n * ‖u n w‖ ≤ R ^ n * K := by
            gcongr
            · calc ‖w‖ ^ e n ≤ R ^ e n := pow_le_pow_left₀ (norm_nonneg _) hw' _
                _ ≤ R ^ n := pow_le_pow_of_le_one hR0 hR.le (he n)
            · exact hK n w hw'
        _ = _ := rfl
  exact (hd z (mem_ball_zero_iff.2 hzR)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR)))

lemma n73c_poch_lower_neg {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) {q : ℂ} (hq : ‖q‖ ≤ R) (n : ℕ) :
    qPochhammerInf R R ≤ ‖(-q; q)_n‖ := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt hR
  exact (QSeries.Analytic.qPochhammerInf_le_qPochhammer_real hR0 hR n).trans
    ((qPochhammer_real_anti (norm_nonneg q) hq hR.le n).trans
      (QSeries.Analytic.norm_qPochhammer_ge_of_norm_le hq1 (by rw [norm_neg]) n))

lemma n73c_poch_lower_sq {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) {q : ℂ} (hq : ‖q‖ ≤ R) (n : ℕ) :
    qPochhammerInf R R ≤ ‖(q; q ^ 2)_n‖ := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt hR
  refine (QSeries.Analytic.qPochhammerInf_le_qPochhammer_real hR0 hR n).trans
    ((qPochhammer_real_anti (norm_nonneg q) hq hR.le n).trans ?_)
  rw [qPochhammer, qPochhammer, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ‖q‖ * ‖q‖ ^ i ≤ 1 := mul_le_one₀ hq1.le (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) hq1.le)
    linarith
  · have h1 : ‖q * (q ^ 2) ^ i‖ ≤ ‖q‖ * ‖q‖ ^ i := by
      rw [norm_mul, norm_pow, norm_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega))
        (norm_nonneg q)
    have h2 := norm_sub_norm_le (1 : ℂ) (q * (q ^ 2) ^ i)
    rw [norm_one] at h2
    linarith

lemma n73c_PInf_pos {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) : 0 < qPochhammerInf R R :=
  qPochhammerInf_real_pos hR0 hR

lemma n73c_inv_bound {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) {x : ℂ} (hx : qPochhammerInf R R ≤ ‖x‖) :
    ‖x⁻¹‖ ≤ (qPochhammerInf R R)⁻¹ := by
  rw [norm_inv]; exact inv_anti₀ (n73c_PInf_pos hR0 hR) hx

lemma n73c_poch_neg_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : (-q; q)_n ≠ 0 := fun h ↦ by
  have := n73c_poch_lower_neg (norm_nonneg q) hq le_rfl n
  rw [h, norm_zero] at this; linarith [n73c_PInf_pos (norm_nonneg q) hq]

lemma n73c_poch_sq_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : (q; q ^ 2)_n ≠ 0 := fun h ↦ by
  have := n73c_poch_lower_sq (norm_nonneg q) hq le_rfl n
  rw [h, norm_zero] at this; linarith [n73c_PInf_pos (norm_nonneg q) hq]

lemma n73c_diff_inv_neg (n : ℕ) : DifferentiableOn ℂ (fun q : ℂ ↦ ((-q; q)_n)⁻¹) (ball 0 1) := by
  intro q hq
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.inv ?_ (n73c_poch_neg_ne (mem_ball_zero_iff.1 hq) n)
  unfold qPochhammer; fun_prop

lemma n73c_diff_inv_sq (n : ℕ) : DifferentiableOn ℂ (fun q : ℂ ↦ ((q; q ^ 2)_n)⁻¹) (ball 0 1) := by
  intro q hq
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.inv ?_ (n73c_poch_sq_ne (mem_ball_zero_iff.1 hq) n)
  unfold qPochhammer; fun_prop

lemma n73c_bound_inv_neg : ∀ R : ℝ, 0 ≤ R → R < 1 → ∃ K : ℝ, ∀ n, ∀ q : ℂ, ‖q‖ ≤ R →
    ‖((-q; q)_n)⁻¹‖ ≤ K := fun R hR0 hR ↦
  ⟨_, fun n q hq ↦ n73c_inv_bound hR0 hR (n73c_poch_lower_neg hR0 hR hq n)⟩

lemma n73c_bound_inv_sq (k : ℕ) : ∀ R : ℝ, 0 ≤ R → R < 1 → ∃ K : ℝ, ∀ n, ∀ q : ℂ, ‖q‖ ≤ R →
    ‖((q; q ^ 2)_(n + k))⁻¹‖ ≤ K := fun R hR0 hR ↦
  ⟨_, fun n q hq ↦ n73c_inv_bound hR0 hR (n73c_poch_lower_sq hR0 hR hq (n + k))⟩

lemma n73c_bound_neg : ∀ R : ℝ, 0 ≤ R → R < 1 → ∃ K : ℝ, ∀ n, ∀ q : ℂ, ‖q‖ ≤ R →
    ‖(-q; q)_n‖ ≤ K := fun R hR0 hR ↦ by
  refine ⟨Real.exp (R / (1 - R)), fun n q hq ↦ ?_⟩
  have hq1 : ‖q‖ < 1 := hq.trans_lt hR
  refine (QSeries.Analytic.norm_qPochhammer_le (-q) hq1 n).trans ?_
  rw [norm_neg]
  gcongr

lemma n73c_differentiableOn_f0 : DifferentiableOn ℂ n6_c101_f0 (ball 0 1) := by
  have := n73c_differentiableOn_qser (fun n ↦ n ^ 2) (fun n ↦ by nlinarith)
    (fun n q ↦ ((-q; q)_n)⁻¹) n73c_diff_inv_neg n73c_bound_inv_neg
  refine this.congr fun q _ ↦ ?_
  simp only [n6_c101_f0, div_eq_mul_inv]

lemma n73c_differentiableOn_f1 : DifferentiableOn ℂ n6_c101_f1 (ball 0 1) := by
  have := n73c_differentiableOn_qser (fun n ↦ n ^ 2 + n) (fun n ↦ by omega)
    (fun n q ↦ ((-q; q)_n)⁻¹) n73c_diff_inv_neg n73c_bound_inv_neg
  refine this.congr fun q _ ↦ ?_
  simp only [n6_c101_f1, div_eq_mul_inv]

lemma n73c_differentiableOn_F0 : DifferentiableOn ℂ n6_c101_F0 (ball 0 1) := by
  have := n73c_differentiableOn_qser (fun n ↦ 2 * n ^ 2) (fun n ↦ by nlinarith)
    (fun n q ↦ ((q; q ^ 2)_(n + 0))⁻¹) (fun n ↦ n73c_diff_inv_sq _) (n73c_bound_inv_sq 0)
  refine this.congr fun q _ ↦ ?_
  simp only [n6_c101_F0, div_eq_mul_inv, add_zero]

lemma n73c_differentiableOn_F1 : DifferentiableOn ℂ n6_c101_F1 (ball 0 1) := by
  have := n73c_differentiableOn_qser (fun n ↦ 2 * n ^ 2 + 2 * n) (fun n ↦ by nlinarith)
    (fun n q ↦ ((q; q ^ 2)_(n + 1))⁻¹) (fun n ↦ n73c_diff_inv_sq _) (n73c_bound_inv_sq 1)
  refine this.congr fun q _ ↦ ?_
  simp only [n6_c101_F1, div_eq_mul_inv]

lemma n73c_diff_neg (n : ℕ) : DifferentiableOn ℂ (fun q : ℂ ↦ (-q; q)_n) (ball 0 1) := by
  unfold qPochhammer; fun_prop

lemma n73c_differentiableOn_psi0 : DifferentiableOn ℂ n6_c101_psi0 (ball 0 1) := by
  have := n73c_differentiableOn_qser (fun n ↦ (n + 1) * (n + 2) / 2)
    (fun n ↦ (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith))
    (fun n q ↦ (-q; q)_n) n73c_diff_neg n73c_bound_neg
  exact this.congr fun q _ ↦ rfl

lemma n73c_differentiableOn_psi1 : DifferentiableOn ℂ n6_c101_psi1 (ball 0 1) := by
  have := n73c_differentiableOn_qser (fun n ↦ n * (n + 1) / 2)
    (fun n ↦ (Nat.le_div_iff_mul_le (by norm_num)).2 (by
      rcases n with _ | n
      · simp
      · nlinarith))
    (fun n q ↦ (-q; q)_n) n73c_diff_neg n73c_bound_neg
  exact this.congr fun q _ ↦ rfl

/-! ### Constant terms -/

lemma n73c_tsum_zero {f : ℕ → ℂ} (h : ∀ n, n ≠ 0 → f n = 0) : ∑' n, f n = f 0 :=
  tsum_eq_single 0 h

lemma n73c_f0_zero : n6_c101_f0 0 = 1 := by
  rw [n6_c101_f0, n73c_tsum_zero fun n hn ↦ by simp [hn]]; simp [qPochhammer]

lemma n73c_f1_zero : n6_c101_f1 0 = 1 := by
  rw [n6_c101_f1, n73c_tsum_zero fun n hn ↦ by simp [hn]]; simp [qPochhammer]

lemma n73c_F0_zero : n6_c101_F0 0 = 1 := by
  rw [n6_c101_F0, n73c_tsum_zero fun n hn ↦ by simp [hn]]; simp [qPochhammer]

lemma n73c_F1_zero : n6_c101_F1 0 = 1 := by
  rw [n6_c101_F1, n73c_tsum_zero fun n hn ↦ by simp [hn]]; simp [qPochhammer]

lemma n73c_psi0_zero : n6_c101_psi0 0 = 0 := by
  have h : ∀ n : ℕ, (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) = 0 := fun n ↦
    zero_pow (Nat.div_pos (by nlinarith) two_pos).ne'
  simp [n6_c101_psi0, h]

lemma n73c_psi1_zero : n6_c101_psi1 0 = 1 := by
  rw [n6_c101_psi1, n73c_tsum_zero fun n hn ↦ ?_]
  · simp [qPochhammer]
  · have : n * (n + 1) / 2 ≠ 0 := by
      rcases n with _ | n
      · exact absurd rfl hn
      · exact (Nat.div_pos (by nlinarith) (by norm_num)).ne'
    simp [this]

lemma n73c_phi0_zero : n6_c101_phi0 0 = 1 := by
  rw [n6_c101_phi0, n73c_tsum_zero fun n hn ↦ by simp [hn]]; simp [qPochhammer]

/-- `ψ(r) = Σ r^{(n+1)² − 1}(−r; r²)_n`, so that `φ₁(r) = r·ψ(r)`. -/
def n73c_phi1q (r : ℂ) : ℂ := ∑' n : ℕ, r ^ (n ^ 2 + 2 * n) * (-r; r ^ 2)_n

lemma n73c_differentiableOn_phi1q : DifferentiableOn ℂ n73c_phi1q (ball 0 1) :=
  n73c_differentiableOn_series (fun n ↦ n ^ 2 + 2 * n) fun _ ↦ by omega

lemma n73c_phi1q_zero : n73c_phi1q 0 = 1 := by
  rw [n73c_phi1q, n73c_tsum_zero fun n hn ↦ by simp [hn]]; simp [qPochhammer]

lemma n73c_phi1_eq (r : ℂ) : n6_c101_phi1 r = r * n73c_phi1q r := by
  rw [n6_c101_phi1, n73c_phi1q, ← tsum_mul_left]
  congr 1; funext n
  rw [show (n + 1) ^ 2 = (n ^ 2 + 2 * n) + 1 by ring, pow_succ]; ring

end MockTheta.N73
