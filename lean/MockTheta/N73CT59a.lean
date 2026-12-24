module

public import MockTheta.N73CShape
public import MockTheta.N73CP31
public import QSeries.Modular.RogersRamanujanWronskian
public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# v70 §1: expansions of `𝔤`, `𝔥`, `η`, `h₁`, `h̃₁`, `E₂`, `ℰ`, `ℰ̃`

Shapes with leading coefficients (`MockTheta.N73.n73c_Sh`), in `q = e^{2πiτ}` (`m = 1`) and,
for the functions of `σ`, in `p = e^{πiσ}` (`m = 2`): `𝔤 = q^{−1/60}(1 + …)`,
`D𝔤 = q^{−1/60}(−1/60 + …)`, `𝔥 = q^{11/60}(1 + …)`, `D𝔥 = q^{11/60}(11/60 + …)`,
`η = q^{1/24}(1 + …)`, `h₁ = 1 + …`, `ℰ = 1 + …`, `h̃₁ = p^{−3/8}(1 + …)`, `ℰ̃ = 1 + 24p + …`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N60
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

lemma n73c_upper_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

/-! ### The Rogers–Ramanujan functions -/

lemma n73c_Sh_rrG : n73c_Sh (-1 / 60) 1 1 rrG := by
  refine ⟨rrSer 0, differentiableOn_rrSer 0, rrSer_zero 0, fun τ _ ↦ ?_⟩
  rw [rrG_eq_rrSer, qOf]
  congr 2 <;> push_cast <;> ring_nf

lemma n73c_Sh_rrH : n73c_Sh (11 / 60) 1 1 rrH := by
  refine ⟨rrSer 1, differentiableOn_rrSer 1, rrSer_zero 1, fun τ _ ↦ ?_⟩
  rw [rrH_eq_rrSer, qOf]
  congr 2 <;> push_cast <;> ring_nf

lemma n73c_Sh_DrrG : n73c_Sh (-1 / 60) 1 (-1 / 60) (n73c_D rrG) := by
  have := n73c_Sh_rrG.deriv one_pos
  push_cast at this
  exact this.congr_c (by ring)

lemma n73c_Sh_DrrH : n73c_Sh (11 / 60) 1 (11 / 60) (n73c_D rrH) := by
  have := n73c_Sh_rrH.deriv one_pos
  push_cast at this
  exact this.congr_c (by ring)

/-- `𝔤·D𝔥 − 𝔥·D𝔤 = η⁴/5`. -/
lemma n73c_rrW {τ : ℂ} (hτ : 0 < τ.im) :
    rrG τ * n73c_D rrH τ - rrH τ * n73c_D rrG τ = ModularForm.eta τ ^ 4 / 5 := by
  have h := rr_wronskian hτ
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [n73c_D]
  rw [show rrG τ * (deriv rrH τ / (2 * π * I)) - rrH τ * (deriv rrG τ / (2 * π * I)) =
    (rrG τ * deriv rrH τ - rrH τ * deriv rrG τ) / (2 * π * I) by ring, h]
  field_simp

/-! ### `η` and `h₁` -/

lemma n73c_eta_ne {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ≠ 0 :=
  ModularForm.eta_ne_zero hτ

lemma n73c_Sh_eta : n73c_Sh (1 / 24) 1 1 ModularForm.eta := by
  refine ⟨fun x ↦ qPochhammerInf x x, differentiableOn_qPochhammerInf_self,
    qPochhammerInf_zero_zero, fun τ hτ ↦ ?_⟩
  rw [eta_eq_qPochhammerInf hτ, qOf]
  congr 2 <;> push_cast <;> ring_nf

lemma n73c_Sh_h1 : n73c_Sh 0 1 1 n73c_h1 := by
  have h2 := (n73c_Sh_eta.dbl.pow 3)
  have h6 := n73c_Sh_eta.pow 6
  have := h2.div h6 one_pos (fun τ hτ ↦ pow_ne_zero _ (n73c_eta_ne hτ)) (by norm_num)
  refine (this.congr_l (by push_cast; ring)).congr_c (by norm_num) |>.congr fun τ _ ↦ ?_
  rfl

lemma n73c_h1_ne {τ : ℂ} (hτ : 0 < τ.im) : n73c_h1 τ ≠ 0 := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  exact div_ne_zero (pow_ne_zero _ (n73c_eta_ne h2)) (pow_ne_zero _ (n73c_eta_ne hτ))

lemma n73c_h1t_ne {s : ℂ} (hs : 0 < s.im) : n73c_h1t s ≠ 0 := by
  have h2 : 0 < (s / 2).im := by simpa using half_pos hs
  exact div_ne_zero (pow_ne_zero _ (n73c_eta_ne h2)) (pow_ne_zero _ (n73c_eta_ne hs))

/-- `h̃₁ = p^{−3/8}(1 + …)`, `p = e^{πiσ}`. -/
lemma n73c_Sh_h1t : n73c_Sh (-3 / 16) 2 1 n73c_h1t := by
  have h2 := (n73c_Sh_eta.half.pow 3)
  have h6 := n73c_Sh_eta.two.pow 6
  have := h2.div h6 two_pos (fun τ hτ ↦ pow_ne_zero _ (n73c_eta_ne hτ)) (by norm_num)
  refine (this.congr_l (by push_cast; ring)).congr_c (by norm_num) |>.congr fun τ _ ↦ ?_
  rfl

/-! ### `E₂`, `ℰ`, `ℰ̃` -/

/-- `Σ_{n ≥ 0} σ₁(n + 1) xⁿ`. -/
def n73c_sig (x : ℂ) : ℂ := ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * x ^ n

lemma n73c_sig_term_le (n : ℕ) {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) :
    ‖(ArithmeticFunction.sigma 1 (n + 1) : ℂ) * x ^ n‖ ≤ ((n : ℝ) + 1) ^ 2 * r ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have h := ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)
  have h' : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h
  exact mul_le_mul h' (pow_le_pow_left₀ (norm_nonneg _) hx n) (by positivity) (by positivity)

lemma n73c_summable_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ n := by
  have h0 := summable_geometric_of_lt_one hr0 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖ < 1 by
    rw [Real.norm_of_nonneg hr0]; exact hr)
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (show ‖r‖ < 1 by
    rw [Real.norm_of_nonneg hr0]; exact hr)
  have := (h2.add (h1.mul_left 2)).add h0
  refine this.congr fun n ↦ ?_
  simp only [pow_one]; ring

lemma n73c_differentiableOn_sig : DifferentiableOn ℂ n73c_sig (ball 0 1) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  obtain ⟨r, hxr, hr1⟩ := exists_between hx
  have hr0 : 0 ≤ r := (norm_nonneg x).trans hxr.le
  have hd : DifferentiableOn ℂ n73c_sig (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm (n73c_summable_poly_geom hr0 hr1)
      (fun n ↦ (differentiableOn_const _).mul (differentiableOn_pow n)) isOpen_ball
      (fun n w hw ↦ n73c_sig_term_le n (mem_ball_zero_iff.1 hw).le)
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxr)))
    |>.differentiableWithinAt

lemma n73c_sig_zero : n73c_sig 0 = 1 := by
  rw [n73c_sig, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

/-- `E₂ − 1 = q·(−24 + …)`. -/
lemma n73c_Sh_e2_sub : n73c_Sh 1 1 (-24) (fun τ ↦ e2C τ - 1) := by
  refine ⟨fun x ↦ -24 * n73c_sig x, n73c_differentiableOn_sig.const_mul _,
    by simp [n73c_sig_zero], fun τ hτ ↦ ?_⟩
  have hE := EisensteinSeries.E2_eq_tsum_cexp (z := ⟨τ, hτ⟩)
  have hc : e2C τ = EisensteinSeries.E2 ⟨τ, hτ⟩ := by
    rw [e2C, UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  dsimp only
  have hq : cexp (2 * π * I * τ / ((1 : ℕ) : ℂ)) = cexp (2 * π * I * τ) := by simp
  have hx : cexp (2 * π * I * ((1 : ℝ) : ℂ) * τ) = cexp (2 * π * I * τ) := by simp
  rw [hc, hE, hq, hx, tsum_pnat_eq_tsum_succ (f := fun n ↦
    (ArithmeticFunction.sigma 1 n : ℂ) * cexp (2 * π * I * ((⟨τ, hτ⟩ : UpperHalfPlane) : ℂ)) ^ n)]
  set q := cexp (2 * π * I * τ)
  have e : ∀ n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q ^ (n + 1) =
      q * ((ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q ^ n) := fun n ↦ by ring
  simp_rw [e]
  rw [tsum_mul_left, n73c_sig]
  ring

lemma n73c_Sh_e2 : n73c_Sh 0 1 1 e2C := by
  have := ((n73c_Sh_e2_sub.lower one_pos).congr_l (by norm_num)).add (n73c_Sh.const 1 1)
  refine this.congr_c (by norm_num) |>.congr fun τ _ ↦ ?_
  ring

lemma n73c_Sh_calE : n73c_Sh 0 1 1 n73c_calE := by
  have := ((n73c_Sh_e2.dbl.congr_l (by norm_num)).const_mul 2).sub n73c_Sh_e2
  refine this.congr_c (by norm_num) |>.congr fun τ _ ↦ ?_
  rfl

/-- `ℰ̃ − 1 = p(24 + …)`. -/
lemma n73c_Sh_calEt_sub : n73c_Sh (1 / 2) 2 24 (fun s ↦ n73c_calEt s - 1) := by
  have h1 := (((n73c_Sh_e2_sub.two.lower two_pos).congr_l (by norm_num :
    (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2)).const_mul 2)
  have h2 := n73c_Sh_e2_sub.half
  have := h1.sub h2
  refine this.congr_c (by norm_num) |>.congr fun τ _ ↦ ?_
  simp only [n73c_calEt]; ring

lemma n73c_Sh_calEt : n73c_Sh 0 2 1 n73c_calEt := by
  have := ((n73c_Sh_calEt_sub.lower two_pos).congr_l (by norm_num)).add (n73c_Sh.const 2 1)
  refine this.congr_c (by norm_num) |>.congr fun τ _ ↦ ?_
  ring

end MockTheta.N73
