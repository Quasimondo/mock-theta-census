module

public import MockTheta.N77Q12BR
public import MockTheta.N77Q11V
import Mathlib.Tactic

/-!
# The remainder `∫ H̃_a·D_N` on a contour with a one-bend right half (v280 Lemma P386 (3))

* `n77_q12_icc_le`: `|∫₀^S g| ≤ A/b` for `|g(σ)| ≤ Ae^{−bσ}`;
* `n77_q12_KB`: the constant `(K_L + K_R)c_K(θ_m)` of the integrand bound on `R₁ ∪ R₂`;
* `n77_q12_rem_bent`: `|∫_{Γ_γ} H̃_a·D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}` when the left
  half of `Γ_{γ_L}` carries `|H̃_a| ≤ Ce^{−κ|s|}` and the one-bend right contour `R₁ ∪ R₂` carries
  the descent inequalities of Lemma P387 (`ψ_L` on `R₁` and on `R₂` up to `u_c`, `ψ_R` beyond).
  The proof turns the right half of `Γ_γ` to the ray `ue^{iψ}` (`n77_q11_IV_hom_D`), translates it
  to `R₂` across the swept region (`integral_ray_translate`; no zeros of `Φ_b`, no poles of the
  kernel or of `D_N` there), and bounds the integrand on `R₁` and `R₂` (Lemma P386 (3)(c)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- `|∫₀^S g| ≤ A/b` when `|g(σ)| ≤ Ae^{−bσ}` on `[0, S]`. -/
lemma n77_q12_icc_le {g : ℝ → ℂ} {A b S : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hS : 0 ≤ S)
    (hg : ∀ σ ∈ Icc (0 : ℝ) S, ‖g σ‖ ≤ A * Real.exp (-(b * σ))) :
    ‖∫ σ in (0 : ℝ)..S, g σ‖ ≤ A / b := by
  simp_rw [← neg_mul] at hg
  have hc : Continuous fun σ : ℝ ↦ A * Real.exp (-b * σ) := by fun_prop
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hS
    (Filter.Eventually.of_forall fun σ hσ ↦ hg σ ⟨hσ.1.le, hσ.2⟩)
    (hc.intervalIntegrable (μ := volume) 0 S)
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le hS]
  have hint : IntegrableOn (fun σ : ℝ ↦ A * Real.exp (-b * σ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul A
  calc ∫ σ in Ioc 0 S, A * Real.exp (-b * σ)
      ≤ ∫ σ in Ioi 0, A * Real.exp (-b * σ) :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun σ ↦ by positivity)
          (Filter.Eventually.of_forall fun σ h ↦ Ioc_subset_Ioi_self h)
    _ = A / b := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp

/-- The constant of the integrand bound on `R₁ ∪ R₂`. -/
def n77_q12_KB (rc uc θm : ℝ) : ℝ :=
  (Real.exp (1 + 42 * π * Real.exp ((rc + uc) / 2) / (1 / 2)) + 2 * Real.exp (1 + 63 * π)) *
    n77_m9_cK θm

lemma n77_q12_KB_pos {rc uc θm : ℝ} (hθ : 0 < Real.cos θm) : 0 < n77_q12_KB rc uc θm := by
  unfold n77_q12_KB; have := n77_m9_cK_pos hθ; positivity

/-- `e^{−iγ}` of the ray `Γ_{γ_R}`, `γ_R = ε − ψ`, is `e^{i(ψ − ε)}`. -/
lemma n77_q12_eg_psi (x : ℂ) (ψ : ℝ) : n62_s_eg x (arg x / 2 - ψ) = n77_q12_E (ψ - arg x) := by
  rw [n77_m9_eg_eq]; unfold n77_q12_E; congr 1; push_cast; ring

lemma n77_q12_xim {x : ℂ} (hneg : arg x ≤ 0) (_hx0 : x ≠ 0) : x.im ≤ 0 := by
  have := Complex.arg_nonneg_iff (z := x)
  by_contra h; push Not at h
  have h0 : 0 ≤ arg x := this.2 h.le
  have : arg x = 0 := le_antisymm hneg h0
  rw [Complex.arg_eq_zero_iff] at this; linarith [this.2]

/-- The hypotheses of the one-bend right contour at `x` (geometry, `K₁` of `n77_q11_PhiR`, and the
descent inequalities of Lemma P387 for the parameter `a`). -/
def n77_q12_BH (x : ℂ) (a κ γ0 ψ rc uc X0 K1 θm : ℝ) : Prop :=
  n77_q12_BRg (arg x - γ0) ψ rc uc X0 ∧ |γ0| ≤ θm ∧ |ψ - arg x| ≤ θm ∧ θm < π / 2 ∧
    Real.sin (arg x / 2 - γ0) < 0 ∧ Real.sin (ψ - arg x / 2) < 0 ∧
    Real.sin (2 * ψ - arg x) < 0 ∧ 0 < K1 ∧ π - 1 / 2 ≤ K1 * X0 ∧
    2 * (-Real.sin ψ) ≤ K1 * Real.cos ψ ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rc →
      n77_q9_psiL (arg x) a (ρ * n77_q12_E (arg x - γ0)) ≤ -(κ * ρ)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ uc → n77_q9_psiL (arg x) a (rc * n77_q12_E (arg x - γ0) +
      u * n77_q12_E ψ) ≤ -(κ * (u + rc))) ∧
    (∀ u : ℝ, uc ≤ u → n77_q9_psiR (arg x) a (rc * n77_q12_E (arg x - γ0) +
      u * n77_q12_E ψ) ≤ -(κ * (u + rc)))

/-- The smallness conditions on `x`. -/
def n77_q12_XS (x : ℂ) (X0 K1 : ℝ) : Prop :=
  x ≠ 0 ∧ ‖x‖ ≤ 1 / 4 ∧ |arg x| ≤ π / 3 ∧ arg x ≤ 0 ∧ 16 * (K1 + 1 / X0) * ‖x‖ ≤ 1

/-- `Im(we^{−iφ})` for `w = pe^{iθ₁} + qe^{iψ}`. -/
lemma n77_q12_rot_im (p q θ1 ψ φ : ℝ) :
    (((p : ℂ) * n77_q12_E θ1 + (q : ℂ) * n77_q12_E ψ) * n77_q12_E (-φ)).im =
      p * Real.sin (θ1 - φ) + q * Real.sin (ψ - φ) := by
  rw [add_mul, mul_assoc, mul_assoc, n77_q12_E_mul, n77_q12_E_mul, n77_q12_lin_im]; ring_nf

/-- **The integrand bound on `R₁ ∪ R₂`** (Lemma P386 (3)(c)): `|H̃_a(s)| ≤ K_B e^{−κ|w|/|t|}`
for `w = 2πxs = c r_c e^{iθ₁}` (`R₁`) or `w = r_c e^{iθ₁} + ue^{iψ}` (`R₂`). -/
theorem n77_q12_contour_bd {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {c u : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (hcu : u = 0 ∨ c = 1) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    ‖n77_m9_H x (a + 1) s‖ ≤
      n77_q12_KB rc uc θm * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) := by
  obtain ⟨hg, hγ, hψ, hθ, hs1, hs2, hs3, hK1, hK1a, hK1b, hD1, hD2, hD3⟩ := hB
  obtain ⟨hx0, hx4, harg, hneg, hxK⟩ := hX
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := id hg
  have hpi := Real.pi_gt_three
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg γ0).trans hγ],
    hθ⟩
  have hK := n77_m9_cK_pos hθc
  set KL := Real.exp (1 + 42 * π * Real.exp ((rc + uc) / 2) / (1 / 2))
  set KR := 2 * Real.exp (1 + 63 * π)
  have hKL : 0 ≤ KL := (Real.exp_pos _).le
  have hKR : 0 ≤ KR := by positivity
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hKB : n77_q12_KB rc uc θm = (KL + KR) * n77_m9_cK θm := rfl
  -- strip case
  have strip : u ≤ uc → -(π - 1 / 2) ≤ (2 * π * x * s).im →
      n77_q9_psiL (arg x) a (2 * π * x * s) ≤ -(κ * (c * rc + u)) →
      ‖n77_m9_H x (a + 1) s‖ ≤
        n77_q12_KB rc uc θm * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) :=
      fun huc him hdesc ↦ by
    have h := n77_q12_H_strip hg hx0 hx4 harg hneg (γ0 := γ0) rfl hγ hψ hθ hc0 hc1 hu huc hs
      him a
    refine h.trans ?_
    rw [hKB]
    have : Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖) ≤
        Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hdesc htn.le)
    calc KL * n77_m9_cK θm * Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖)
        ≤ KL * n77_m9_cK θm * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have hsθ : Real.sin (arg x - γ0) * rc ≥ -(π - 1 / 2) := by nlinarith
  rcases hcu with rfl | rfl
  · -- `R₁`
    refine strip g5 ?_ ?_
    · rw [hs, n77_q12_lin_im]; simp only [zero_mul, add_zero]
      nlinarith [mul_nonneg hc0 g4.le]
    · have e : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) := by
        rw [hs]; simp
      rw [e, add_zero]
      exact hD1 _ (mul_nonneg hc0 g4.le) (by nlinarith)
  · have hs' : 2 * π * x * s = (rc : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ := by
      rw [hs]; push_cast; ring
    rcases le_total u uc with huc | huc
    · refine strip huc ?_ ?_
      · rw [hs', n77_q12_lin_im]; nlinarith
      · rw [hs']; linarith [hD2 u hu huc]
    · -- beyond `u_c`
      have hψR := hD3 u huc
      rw [← hs'] at hψR
      clear strip hD1 hD2 hD3
      simp only [one_mul]
      have hre : X0 ≤ (2 * π * x * s).re := by
        rw [hs', n77_q12_lin_re]; linarith [mul_nonneg (sub_nonneg.2 huc) g3.le, g9]
      have hG := n77_q12_good_W hg (c := 1) (u := u) zero_le_one le_rfl hu
      rw [← hs] at hG
      have hK' : -(2 * π * x * s).im ≤ K1 * (2 * π * x * s).re := by
        rw [hs', n77_q12_lin_im, n77_q12_lin_re]
        have p1 := mul_le_mul_of_nonneg_left hK1b (sub_nonneg.2 huc)
        have p2 := mul_le_mul_of_nonneg_left g9 hK1.le
        have p3 : 0 ≤ (u - uc) * (K1 * Real.cos ψ) :=
          mul_nonneg (sub_nonneg.2 huc) (mul_nonneg hK1.le g3.le)
        linarith
      have harw : arg (2 * π * x * s) < arg x / 2 := by
        have hφ : |arg x / 2| ≤ π / 2 := by
          have := abs_le.1 harg; have := Real.pi_pos
          exact abs_le.2 ⟨by linarith only [this, (abs_le.1 harg).1],
            by linarith only [this, (abs_le.1 harg).2]⟩
        refine n77_q12_arg_lt (lt_of_lt_of_le g6 hre) hφ ?_
        rw [hs', n77_q12_rot_im, show arg x - γ0 - arg x / 2 = arg x / 2 - γ0 by ring]
        have := mul_neg_of_pos_of_neg g4 hs1
        have := mul_nonpos_of_nonneg_of_nonpos hu hs2.le
        linarith
      have hcone := n77_q12_cone_s hx0 (by positivity) hu hγ hψ hθ.le hs
      have h := n77_q12_H_right (x := x) (s := s) (X0 := X0) (K1 := K1) (θm := θm) hx0 hx4 harg
        hneg g6 hK1.le hxK hθc hcone hre hG.1 hK' harw a
      refine h.trans ?_
      rw [n77_q12_GR_eq (by linarith)]
      have : Real.exp ((n77_q9_psiR (arg x) a (2 * π * x * s)) / ‖n62_s_t x‖) ≤
          Real.exp (-(κ * (rc + u)) / ‖n62_s_t x‖) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) htn.le)
      rw [hKB]
      calc KR * n77_m9_cK θm * Real.exp ((n77_q9_psiR (arg x) a (2 * π * x * s)) / ‖n62_s_t x‖)
          ≤ KR * n77_m9_cK θm * Real.exp (-(κ * (rc + u)) / ‖n62_s_t x‖) := by gcongr
        _ ≤ _ := by gcongr; linarith

lemma n77_q12_x_slit {x : ℂ} (hX : n77_q12_XS x X0 K1) : x ∈ slitPlane ∧ 0 < x.re ∧ x.im ≤ 0 := by
  obtain ⟨hx0, -, harg, hneg, -⟩ := hX
  have hxr := n49_D_re_pos hx0 harg
  exact ⟨Or.inl hxr, hxr, n77_q12_xim hneg hx0⟩

/-- **`H̃_a·D_N` is holomorphic on the swept region.** -/
theorem n77_q12_f_diff {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdX : d ≤ X0 - c₁) {c u : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    DifferentiableAt ℂ (fun s ↦ n77_m9_H x (a + 1) s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
      s := by
  obtain ⟨hg, hγ, hψ, hθ, -⟩ := hB
  obtain ⟨hsl, hxr, hxim⟩ := n77_q12_x_slit hX
  have hx0 := hX.1
  have hpi := Real.pi_gt_three
  have hG := n77_q12_good_W hg hc0 hc1 hu
  rw [← hs] at hG
  have hgood : n29_good x (z9_b x * s) := n77_q12_good hx0 hxr hxim (by
    rcases hG.2 with h | h
    · left; linarith
    · right; linarith [hg.2.2.2.2.2.1])
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg γ0).trans hγ],
    hθ⟩
  have hcone := n77_q12_cone_s hx0 (mul_nonneg hc0 hg.2.2.2.1.le) hu hγ hψ hθ.le hs
  have hre : s.re ≠ 0 ∨ s = 0 := by
    rcases eq_or_ne s 0 with h | h
    · exact Or.inr h
    · left; have := norm_pos_iff.2 h; nlinarith
  exact (n77_q12_H_diff hsl hgood hre (a + 1)).mul (n77_q12_D_W hg hx0 hd0 hd1 hN hdX hc0 hc1 hu
    hs).2

/-- **The integrand on `R₁ ∪ R₂`**: `|H̃_a·D_N| ≤ K_B e^{−νN}e^{−(κ/2)|w|/|t|}`. -/
theorem n77_q12_f_bd {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ X0 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : 0 ≤ u) (hcu : u = 0 ∨ c = 1) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    ‖n77_m9_H x (a + 1) s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
      n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 2 * ((c * rc + u) / ‖n62_s_t x‖))) := by
  have hH := n77_q12_contour_bd hB hX hc0 hc1 hu hcu hs
  have hD := (n77_q12_D_W hB.1 hX.1 hd0 hd1 hN hdX hc0 hc1 hu hs).1
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hX.1)
  have hrc := hB.1.2.2.2.1
  have hq : 0 ≤ (c * rc + u) / ‖n62_s_t x‖ := by positivity
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_nonneg γ0).trans hB.2.1, Real.pi_pos], hB.2.2.2.1⟩
  have hKB := (n77_q12_KB_pos (rc := rc) (uc := uc) hθc).le
  rw [norm_mul]
  calc _ ≤ n77_q12_KB rc uc θm * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
          n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)) :=
        mul_le_mul hH hD (norm_nonneg _) (by positivity)
    _ ≤ _ := by
        set q := (c * rc + u) / ‖n62_s_t x‖
        have key : -(κ * (c * rc + u)) / ‖n62_s_t x‖ +
            (-((Real.log 2 - n77_m9_L d * c₁) * N) + n77_m9_L d * c₁ * q) ≤
            -((Real.log 2 - n77_m9_L d * c₁) * N) + -(κ / 2 * q) := by
          have e : -(κ * (c * rc + u)) / ‖n62_s_t x‖ = -(κ * q) := by
            simp only [q]; ring
          rw [e]; nlinarith
        rw [mul_assoc, ← Real.exp_add, mul_assoc (n77_q12_KB rc uc θm), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hKB

end MockTheta.N77
