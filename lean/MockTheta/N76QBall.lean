module

public import MockTheta.N76OSetup
public import MockTheta.N76GP293
public import MockTheta.N76KP285b
public import QSeries.Analytic.RootBall
import Mathlib.Tactic

/-!
# v229 Lemma P296: balls for `e^{iψ₀}`, `v₀`, `f` and `f″`

Notation of `MockTheta.N76OSetup`: `ψ₀ = arctan(5/2)`, `ω = e^{iψ₀}`, `v₀ = 0.39ω`,
`f = n76_o_fc = iV/2 − Φ` continued as in Lemma P292 (b) of v228.

* `cos ψ₀ = (4/29)^{1/2}`, `sin ψ₀ = (25/29)^{1/2}` (`n76_q_cos_psi`, `n76_q_sin_psi`), balls of
  `ω`, `e^{−iψ₀}` and `v₀` (`n76_q_omB`, `n76_q_omcB`, `n76_q_v0B`);
* `n76_q_fcB U`: `f(u) = A₁ + u²/2 − Li₂(e^{iû})/2` on a ball `U` (any `u`: `li2eB` encloses the
  continuation `n69_f_L`), `n76_q_f2B W`: `1 − S(w)/2`, `S(w) = −e^{iw}/(1 − e^{iw})`, the second
  derivative of `f` at `u = w − π/2`;
* bounds for the real and imaginary parts and the norm read off a ball.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 QSeries.Ball QSeries.Ball.CBall

/-! ### `cos ψ₀`, `sin ψ₀` and the ball of `ω` -/

lemma n76_q_cos_psi : Real.cos n76_nl_psi = √(4 / 29) := by
  rw [n76_nl_psi, Real.cos_arctan, show (1 : ℝ) + (5 / 2) ^ 2 = (4 / 29)⁻¹ by norm_num,
    Real.sqrt_inv, one_div, inv_inv]

lemma n76_q_sin_psi : Real.sin n76_nl_psi = √(25 / 29) := by
  rw [n76_nl_psi, Real.sin_arctan, show (1 : ℝ) + (5 / 2) ^ 2 = 29 / 4 by norm_num]
  have h0 : √(29 / 4 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [div_eq_iff h0, ← Real.sqrt_mul (by norm_num), show (25 / 29 : ℝ) * (29 / 4) = (5 / 2) ^ 2 by
    norm_num, Real.sqrt_sq (by norm_num)]

lemma n76_q_om_re : n76_nl_om.re = √(4 / 29) := by
  rw [n76_nl_om, Complex.exp_ofReal_mul_I_re, n76_q_cos_psi]

lemma n76_q_om_im : n76_nl_om.im = √(25 / 29) := by
  rw [n76_nl_om, Complex.exp_ofReal_mul_I_im, n76_q_sin_psi]

/-- `|x − R/S| ≤ 1/S` for `x = √q` from two squares. -/
lemma n76_q_sqrt_near {q : ℝ} {R : ℤ} (hR : 0 ≤ R)
    (h1 : ((R : ℝ) / S) ^ 2 ≤ q) (h2 : q ≤ (((R + 1 : ℤ) : ℝ) / S) ^ 2) :
    |√q - (R : ℝ) / S| ≤ 1 / S := by
  have hS := S_pos
  have hR' : (0 : ℝ) ≤ (R : ℝ) / S := div_nonneg (by exact_mod_cast hR) hS.le
  have a1 : (R : ℝ) / S ≤ √q := Real.le_sqrt_of_sq_le h1
  have a2 : √q ≤ ((R + 1 : ℤ) : ℝ) / S :=
    Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  push_cast at a2
  rw [abs_le]; constructor
  · linarith [div_pos one_pos hS]
  · rw [add_div] at a2; linarith

/-- A ball of `ω = e^{iψ₀} = (2 + 5i)/√29`. -/
def n76_q_omB : CBall := ⟨6850948758066045016, 17127371895165112541, 2⟩

lemma n76_q_mem_om : Mem n76_nl_om n76_q_omB := by
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  have hr := n76_q_sqrt_near (q := 4 / 29) (R := 6850948758066045016) (by norm_num)
    (by rw [hS]; norm_num) (by rw [hS]; norm_num)
  have hi := n76_q_sqrt_near (q := 25 / 29) (R := 17127371895165112541)
    (by norm_num) (by rw [hS]; norm_num) (by rw [hS]; norm_num)
  unfold Mem
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, n76_q_om_re, n76_q_om_im, c, n76_q_omB]
  have e : ((2 : ℤ) : ℝ) / S = 1 / S + 1 / S := by push_cast; ring
  rw [e]
  exact add_le_add hr hi

/-- A ball of `e^{−iψ₀}`. -/
def n76_q_omcB : CBall := conjB n76_q_omB

lemma n76_q_conj_om : (starRingEnd ℂ) n76_nl_om = cexp (-((n76_nl_psi : ℂ) * I)) := by
  rw [n76_nl_om, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma n76_q_mem_omc : Mem (cexp (-((n76_nl_psi : ℂ) * I))) n76_q_omcB := by
  rw [← n76_q_conj_om]; exact mem_conj n76_q_mem_om

/-- A ball of `v₀ = 0.39ω`. -/
def n76_q_v0B : CBall := mulH (ofRat 39 100) n76_q_omB

lemma n76_q_mem_v0 : Mem n76_o_v0 n76_q_v0B := by
  have := mem_mulH (mem_ofRat 39 (q := 100) (by norm_num)) n76_q_mem_om
  rw [n76_o_v0, n76_q_v0B]; convert this using 2; push_cast; norm_num

/-- `e^{−iπ/2} = −i`, with `φ = π/2` written as a real number. -/
lemma n76_q_mem_emb : Mem (cexp (-(((π / 2 : ℝ) : ℂ) * I))) n76_gp_embB := n76_gp_mem_emb

/-! ### `f` and `f″` on a ball -/

/-- `f(u) = A₁ + u²/2 − Li₂(e^{iû})/2` (continued) on the ball `U`. -/
def n76_q_fcB (U : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (li2eB (add U n76_kk_hpB) ρ N).map fun L ↦
    add (add n71_c_A1B (divInt (mulH U U) 2)) (neg (divInt L 2))

lemma n76_q_mem_fcB {u : ℂ} {U y : CBall} (hu : Mem u U) {ρ : ℤ} {N : ℕ}
    (h : n76_q_fcB U ρ N = some y) : Mem (n76_o_fc u) y := by
  unfold n76_q_fcB at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hLm := mem_li2eB (mem_add hu n76_kk_mem_hp) hL
  rw [n76_gd_li2e_eq] at hLm
  have := mem_add (mem_add n71_c_mem_A1 (mem_divInt (mem_mulH hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLm (d := 2) (by norm_num)))
  convert this using 1
  rw [n76_o_fc, n76_gp_Phi]; ring

/-- `1 − S(w)/2` on the ball `W`. -/
def n76_q_f2B (W : CBall) : Option CBall :=
  (expA (mulI W)).bind fun z ↦ (invB (add one (neg z))).map fun q ↦
    add one (neg (divInt (neg (mulH z q)) 2))

lemma n76_q_mem_f2B {w : ℂ} {W y : CBall} (hw : Mem w W) (h : n76_q_f2B W = some y) :
    Mem (1 - n69_f_S w / 2) y := by
  unfold n76_q_f2B at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  have mz := mem_expA (mem_mulI hw) hz
  have m1 : Mem (1 - cexp (I * w)) (add one (neg z)) := by
    rw [sub_eq_add_neg]; exact mem_add mem_one (mem_neg mz)
  obtain ⟨mq, -⟩ := mem_invB m1 hq
  have := mem_add mem_one (mem_neg (mem_divInt (mem_neg (mem_mulH mz mq)) (d := 2)
    (by norm_num)))
  convert this using 1
  rw [n69_f_S]; ring

/-! ### Reading off a ball -/

lemma n76_q_im_le {v : ℂ} {x : CBall} (hv : Mem v x) : v.im ≤ ((x.im + x.rad : ℤ) : ℝ) / S :=
  (n71_c_re_im_bounds hv).2.2.2

lemma n76_q_im_ge {v : ℂ} {x : CBall} (hv : Mem v x) : ((x.im - x.rad : ℤ) : ℝ) / S ≤ v.im :=
  (n71_c_re_im_bounds hv).2.2.1

/-- `‖v‖ ≤ (normHi + rad)/S`. -/
lemma n76_q_norm_le {v : ℂ} {x : CBall} (hv : Mem v x) :
    ‖v‖ ≤ ((normHi x + x.rad : ℤ) : ℝ) / S :=
  n76_kk_bnorm_le hv (normHi_spec x).2 (normHi_spec x).1

/-- `‖v‖ ≥ (normLo − rad)/S`. -/
lemma n76_q_norm_ge {v : ℂ} {x : CBall} (hv : Mem v x) :
    ((normLo x - x.rad : ℤ) : ℝ) / S ≤ ‖v‖ := by
  have h1 := normLo_le x
  have h2 := norm_sub_norm_le x.c v
  rw [norm_sub_rev] at h2
  unfold Mem at hv
  push_cast; rw [sub_div]; linarith

end MockTheta.N76
