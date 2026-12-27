module

public import MockTheta.N77Q12Pt
public import MockTheta.N77Q12Geo
public import MockTheta.N77Q9BP
public import MockTheta.N46G0
import Mathlib.Tactic

/-!
# The integrand on the one-bend right contour (v280 Lemma P386 (3)(b), (3)(c))

Notation: `t = −2πix`, `ε = arg x ∈ [−60°, 0°]`, `w = 2πxs`, `θ₁ = ε − γ₀`; the one-bend right
contour is `R₁: w = ρe^{iθ₁}` (`ρ ≤ r_c`), `R₂: w = r_c e^{iθ₁} + ue^{iψ}`; the swept region is
`W = {c r_c e^{iθ₁} + ue^{iψ}}` (`n77_q12_good_W`).

* `n77_q12_wpt`: `2πx(Ae^{i(ψ−ε)} + Be^{−iγ₀}) = |t|Be^{iθ₁} + |t|Ae^{iψ}`;
* `n77_q12_cone_s`: `Re s ≥ |s| cos θ_m` on `W`;
* `n77_q12_D_W`: `D_N` on `W` (v17 Lemma G with distance `X₀ − c₁`), holomorphy of `D_N`;
* `n77_q12_H_strip`: `|H̃_a| ≤ K c_K e^{ψ_L/|t|}` on `W ∩ {Im w ≥ −(π − ½)}`, `Re w ≤ r_c + u_c`
  (v280 Lemma P386 (3)(c), first case);
* `n77_q12_H_right`: `|H̃_a| ≤ K c_K e^{Re(ie^{−iε}G₊(w))/|t| + …}` where `n77_q11_PhiR` applies
  (second case), with `n77_q12_GR_eq` (`G₊` with `Li2c` for `Re w ≥ 0`);
* `n77_q12_far`: the exponent on the far part of `W` is `≤ sin(2ψ − ε)u² + O(u)`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N46 MockTheta.N49
  MockTheta.N62

lemma n77_q12_two_pi_x (x : ℂ) : 2 * π * x = (‖n62_s_t x‖ : ℂ) * n77_q12_E (arg x) := by
  have hx := Complex.norm_mul_exp_arg_mul_I x
  rw [n62_s_norm_t]; push_cast
  conv_lhs => rw [← hx]
  ring

/-- **The `w`-image of the swept region.** -/
lemma n77_q12_wpt (x : ℂ) (ψ γ0 A B : ℝ) :
    2 * π * x * ((A : ℂ) * n77_q12_E (ψ - arg x) + (B : ℂ) * n77_q12_E (-γ0)) =
      ((‖n62_s_t x‖ * B : ℝ) : ℂ) * n77_q12_E (arg x - γ0) +
        ((‖n62_s_t x‖ * A : ℝ) : ℂ) * n77_q12_E ψ := by
  rw [n77_q12_two_pi_x]
  have e1 := n77_q12_E_mul (arg x) (ψ - arg x)
  have e2 := n77_q12_E_mul (arg x) (-γ0)
  rw [show arg x + (ψ - arg x) = ψ by ring] at e1
  rw [show arg x + -γ0 = arg x - γ0 by ring] at e2
  rw [← e1, ← e2]; push_cast; ring

/-- **The cone bound for `s`**: if `2πxs = pe^{iθ₁} + qe^{iψ}` with `p, q ≥ 0`, `|γ₀|, |ψ − ε| ≤
θ_m ≤ π/2`, then `|s| cos θ_m ≤ Re s`. -/
lemma n77_q12_cone_s {x : ℂ} (hx0 : x ≠ 0) {γ0 ψ θm p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : |γ0| ≤ θm) (h2 : |ψ - arg x| ≤ θm) (hθ : θm ≤ π / 2) {s : ℂ}
    (hs : 2 * π * x * s = (p : ℂ) * n77_q12_E (arg x - γ0) + (q : ℂ) * n77_q12_E ψ) :
    ‖s‖ * Real.cos θm ≤ s.re := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hE : n77_q12_E (arg x) * n77_q12_E (-arg x) = 1 := by
    rw [n77_q12_E_mul, add_neg_cancel]; simp [n77_q12_E]
  have hs' : s = ((‖n62_s_t x‖)⁻¹ : ℝ) * ((p : ℂ) * n77_q12_E (-γ0) +
      (q : ℂ) * n77_q12_E (ψ - arg x)) := by
    have e1 := n77_q12_E_mul (arg x - γ0) (-arg x)
    have e2 := n77_q12_E_mul ψ (-arg x)
    rw [show arg x - γ0 + -arg x = -γ0 by ring] at e1
    rw [show ψ + -arg x = ψ - arg x by ring] at e2
    rw [← e1, ← e2]
    have : s = ((‖n62_s_t x‖)⁻¹ : ℝ) * ((2 * π * x * s) * n77_q12_E (-arg x)) := by
      have hn : (‖n62_s_t x‖ : ℂ) ≠ 0 := by exact_mod_cast htn.ne'
      rw [n77_q12_two_pi_x]; push_cast
      rw [show (‖n62_s_t x‖ : ℂ)⁻¹ * ((‖n62_s_t x‖ : ℂ) * n77_q12_E (arg x) * s *
        n77_q12_E (-arg x)) = ((‖n62_s_t x‖ : ℂ)⁻¹ * ‖n62_s_t x‖) *
          (n77_q12_E (arg x) * n77_q12_E (-arg x)) * s by ring, hE, inv_mul_cancel₀ hn]
      ring
    rw [this, hs]; ring
  have hc := n77_q12_cone hp hq (a := -γ0) (b := ψ - arg x) (by rwa [abs_neg]) h2 hθ
  rw [hs', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), re_ofReal_mul]
  have := inv_pos.2 htn
  nlinarith

/-- **`D_N` on the swept region**: bound and holomorphy. -/
theorem n77_q12_D_W {θ1 ψ rc uc X0 : ℝ} (hg : n77_q12_BRg θ1 ψ rc uc X0) {x : ℂ}
    (hx0 : x ≠ 0) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdX : d ≤ X0 - c₁) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ) :
    ‖n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
      Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
        n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)) ∧
    DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N) s := by
  have ht := n62_s_t_ne hx0
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 ht
  have hrc := hg.2.2.2.1
  have hX := hg.2.2.2.2.2.2.1
  have hc₁ : 0 ≤ c₁ := le_trans (by positivity) hN
  set w := I * n62_s_t x * s with hw
  have hw' : w = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ := by
    rw [hw, n62_s_its, hs]
  have hτ : ∀ j < N, ‖n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤ c₁ := by
    intro j hj
    rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    nlinarith
  have hseg : ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ,
      d ≤ ‖(σ : ℂ) * (w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖ := by
    intro j hj σ hσ m
    have hG := n77_q12_good_W hg (c := σ * c) (u := σ * u) (by nlinarith [hσ.1])
      (by nlinarith [hσ.1, hσ.2]) (by nlinarith [hσ.1])
    have hdist := n77_q12_dist_good hg.2.2.2.2.2.2.1 hG m
    have e : (σ : ℂ) * (w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1) =
        ((((σ * c) * rc : ℝ) : ℂ) * n77_q12_E θ1 + ((σ * u : ℝ) : ℂ) * n77_q12_E ψ -
          I * π * (2 * m + 1)) + (σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) := by
      rw [hw']; push_cast; ring
    rw [e]
    have h2 : ‖(σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))‖ ≤ c₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
      have := hτ j hj
      nlinarith [hσ.2, norm_nonneg (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))]
    have := norm_sub_norm_le (((((σ * c) * rc : ℝ) : ℂ) * n77_q12_E θ1 +
      ((σ * u : ℝ) : ℂ) * n77_q12_E ψ - I * π * (2 * m + 1)))
      (-((σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hwn : ‖w‖ ≤ c * rc + u := by
    rw [hw']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hu]
    simp
  refine ⟨(n77_q11_D_le hd0 hd1 ht hN hseg).trans (Real.exp_le_exp.2 ?_), ?_⟩
  · have hL := (n77_m9_L_pos hd0 hd1).le
    have : ‖w‖ / ‖n62_s_t x‖ ≤ (c * rc + u) / ‖n62_s_t x‖ :=
      div_le_div_of_nonneg_right hwn htn.le
    nlinarith [mul_nonneg hL hc₁]
  · have hD := n77_q11_D_diff (t := n62_s_t x) (w₀ := w) (N := N) hd0 fun j hj m ↦ by
      have := hseg j hj 1 ⟨zero_le_one, le_rfl⟩ m
      simpa using this
    exact hD.comp s (differentiableAt_id.const_mul (I * n62_s_t x))

/-- `G₊` with `Li2c` for `Re w ≥ 0`. -/
lemma n77_q12_GR_eq {w : ℂ} (hw : 0 ≤ w.re) :
    n49_GR w = -(w ^ 2) - Li2c (-cexp (-w)) - (π : ℂ) ^ 2 / 12 := by
  have h : ‖-cexp (-w)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [n49_GR, n49_Li2c_eq_Li2_disc h]

/-- **The bound in the strip** (Lemma P386 (3)(c), first case). -/
theorem n77_q12_H_strip {θ1 ψ rc uc X0 : ℝ} (hg : n77_q12_BRg θ1 ψ rc uc X0) {x : ℂ}
    (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3) (hneg : arg x ≤ 0)
    {γ0 θm : ℝ} (hθ1 : θ1 = arg x - γ0) (h1 : |γ0| ≤ θm) (h2 : |ψ - arg x| ≤ θm)
    (hθ : θm < π / 2) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (huc : u ≤ uc)
    {s : ℂ} (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ)
    (him : -(π - 1 / 2) ≤ (2 * π * x * s).im) (a : ℝ) :
    ‖n77_m9_H x (a + 1) s‖ ≤ Real.exp (1 + 42 * π * Real.exp ((rc + uc) / 2) / (1 / 2)) *
      n77_m9_cK θm * Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖) := by
  have hpi := Real.pi_gt_three
  have hrc := hg.2.2.2.1
  have hG := n77_q12_good_W hg hc0 hc1 hu
  rw [← hs] at hG
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg γ0).trans h1],
    hθ⟩
  have hcone := n77_q12_cone_s hx0 (mul_nonneg hc0 hrc.le) hu h1 h2 hθ.le (by rw [hs, hθ1])
  have hxr := n49_D_re_pos hx0 harg
  have hxim : x.im ≤ 0 := by
    have := Complex.arg_nonneg_iff (z := x)
    by_contra h; push Not at h
    have h0 : 0 ≤ arg x := this.2 h.le
    have : arg x = 0 := le_antisymm hneg h0
    rw [Complex.arg_eq_zero_iff] at this; linarith [this.2]
  have hgood := n77_q12_good hx0 hxr hxim (Or.inl (by linarith))
  have hre : (2 * π * x * s).re ≤ rc + uc := by
    rw [hs, n77_q12_lin_re]
    have := Real.cos_le_one θ1; have := Real.cos_le_one ψ
    nlinarith [mul_nonneg hc0 hrc.le]
  have hΦ := n77_q11_PhiL hx0 hx4 harg (η := 1 / 2) (by norm_num) (w := 2 * π * x * s)
    (abs_le.2 ⟨him, by linarith [hG.1]⟩) hre
  have h := n77_q12_H_pt hx0 hx4 harg hθc hcone hgood (G := n77_q11_GLc (2 * π * x * s)) hΦ a
  refine h.trans (le_of_eq ?_)
  congr 2
  unfold n77_q9_psiL n77_q11_GLc
  congr 3
  ring

/-- **The bound off the strip** where `n77_q11_PhiR` applies (Lemma P386 (3)(c), second case). -/
theorem n77_q12_H_right {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hneg : arg x ≤ 0) {X0 K1 : ℝ} (hX0 : 0 < X0) (hK1 : 0 ≤ K1)
    (hxs : 16 * (K1 + 1 / X0) * ‖x‖ ≤ 1) {θm : ℝ} (hθc : 0 < Real.cos θm) {s : ℂ}
    (hcone : ‖s‖ * Real.cos θm ≤ s.re) (hX : X0 ≤ (2 * π * x * s).re)
    (hY : (2 * π * x * s).im ≤ 0) (hK : -(2 * π * x * s).im ≤ K1 * (2 * π * x * s).re)
    (harw : arg (2 * π * x * s) < arg x / 2) (a : ℝ) :
    ‖n77_m9_H x (a + 1) s‖ ≤ 2 * Real.exp (1 + 63 * π) * n77_m9_cK θm *
      Real.exp (((I * cexp (-((arg x : ℂ) * I)) * n49_GR (2 * π * x * s)).re +
        2 * π * a * (2 * π * x * s * cexp (-((arg x : ℂ) * I))).re) / ‖n62_s_t x‖) := by
  have hxr := n49_D_re_pos hx0 harg
  have hxim : x.im ≤ 0 := by
    have := Complex.arg_nonneg_iff (z := x)
    by_contra h; push Not at h
    have h0 : 0 ≤ arg x := this.2 h.le
    have : arg x = 0 := le_antisymm hneg h0
    rw [Complex.arg_eq_zero_iff] at this; linarith [this.2]
  have hgood := n77_q12_good hx0 hxr hxim (Or.inr (by linarith))
  have hΦ := n77_q11_PhiR hx0 hx4 harg hneg hX0 hK1 hxs hX hY hK harw
  exact n77_q12_H_pt hx0 hx4 harg hθc hcone hgood hΦ a

/-- **The exponent on the far part of `W`**: for `w = w₀ + ue^{iψ}`, `|w₀| ≤ r_c`, `Re w ≥ 0`,
`Re(ie^{−iε}G₊(w)) + 2πa Re(we^{−iε})`
`≤ sin(2ψ − ε)u² + (2r_c + 2π|a|)u + r_c² + 2π|a|r_c + π²/4`. -/
theorem n77_q12_far {ε ψ a rc u : ℝ} (hu : 0 ≤ u) {w0 : ℂ} (hw0 : ‖w0‖ ≤ rc)
    (hre : 0 ≤ (w0 + u * n77_q12_E ψ).re) :
    (I * cexp (-((ε : ℂ) * I)) * n49_GR (w0 + u * n77_q12_E ψ)).re +
        2 * π * a * ((w0 + u * n77_q12_E ψ) * cexp (-((ε : ℂ) * I))).re ≤
      Real.sin (2 * ψ - ε) * u ^ 2 + (2 * rc + 2 * π * |a|) * u + rc ^ 2 + 2 * π * |a| * rc +
        π ^ 2 / 4 := by
  have hpi := Real.pi_pos
  set w := w0 + u * n77_q12_E ψ with hw
  have hrc : 0 ≤ rc := (norm_nonneg _).trans hw0
  have hE : ‖cexp (-((ε : ℂ) * I))‖ = 1 := by
    rw [show -((ε : ℂ) * I) = ((-ε : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hLi : ‖V210.Li2 (-cexp (-w))‖ ≤ π ^ 2 / 6 := by
    refine n46_norm_Li2_le ?_
    rw [norm_neg, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hwn : ‖w‖ ≤ rc + u := by
    rw [hw]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_of_nonneg hu]; linarith
  -- split `−w² = −u²e^{2iψ} − (2uw₀e^{iψ} + w₀²)`
  have hsq : -(w ^ 2) = -((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ) -
      (2 * u * w0 * n77_q12_E ψ + w0 ^ 2) := by
    rw [hw, show n77_q12_E (2 * ψ) = n77_q12_E ψ * n77_q12_E ψ by
      rw [n77_q12_E_mul]; ring_nf]
    push_cast; ring
  have hmain : (I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ))).re =
      Real.sin (2 * ψ - ε) * u ^ 2 := by
    have e : I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ)) =
        -I * ((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ - ε) := by
      rw [show n77_q12_E (2 * ψ - ε) = n77_q12_E (2 * ψ) * cexp (-((ε : ℂ) * I)) by
        unfold n77_q12_E; rw [← Complex.exp_add]; push_cast; ring_nf]
      ring
    rw [e, show -I * ((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ - ε) =
      ((u ^ 2 : ℝ) : ℂ) * (-I * n77_q12_E (2 * ψ - ε)) by ring, re_ofReal_mul]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      n77_q12_E_re, n77_q12_E_im]
    ring
  have hrest : ‖I * cexp (-((ε : ℂ) * I)) * (2 * u * w0 * n77_q12_E ψ + w0 ^ 2)‖ ≤
      2 * rc * u + rc ^ 2 := by
    rw [norm_mul, norm_mul, norm_I, hE, one_mul, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, n77_q12_E_norm, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hu]
    simp only [Complex.norm_ofNat, mul_one]
    have := pow_le_pow_left₀ (norm_nonneg _) hw0 2
    nlinarith [norm_nonneg w0]
  have e : n49_GR w = (-(w ^ 2)) - V210.Li2 (-cexp (-w)) - (π : ℂ) ^ 2 / 12 := rfl
  rw [e, hsq]
  have h1 : (I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ) -
      (2 * u * w0 * n77_q12_E ψ + w0 ^ 2) - V210.Li2 (-cexp (-w)) - (π : ℂ) ^ 2 / 12)).re =
      (I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 : ℝ) : ℂ) * n77_q12_E (2 * ψ))).re -
      (I * cexp (-((ε : ℂ) * I)) * (2 * u * w0 * n77_q12_E ψ + w0 ^ 2)).re -
      (I * cexp (-((ε : ℂ) * I)) * V210.Li2 (-cexp (-w))).re -
      (I * cexp (-((ε : ℂ) * I)) * ((π : ℂ) ^ 2 / 12)).re := by
    simp only [mul_sub, Complex.sub_re]
  rw [h1, hmain]
  have b1 := (Complex.re_le_norm (I * cexp (-((ε : ℂ) * I)) * (2 * u * w0 * n77_q12_E ψ +
    w0 ^ 2))).trans hrest
  have b1' := Complex.abs_re_le_norm (I * cexp (-((ε : ℂ) * I)) *
    (2 * u * w0 * n77_q12_E ψ + w0 ^ 2))
  have b2 := Complex.abs_re_le_norm (I * cexp (-((ε : ℂ) * I)) * V210.Li2 (-cexp (-w)))
  rw [norm_mul, norm_mul, norm_I, hE, one_mul, one_mul] at b2
  have b3 := Complex.abs_re_le_norm (I * cexp (-((ε : ℂ) * I)) * ((π : ℂ) ^ 2 / 12))
  rw [norm_mul, norm_mul, norm_I, hE, one_mul, one_mul] at b3
  have hp2 : ‖(π : ℂ) ^ 2 / 12‖ = π ^ 2 / 12 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
  rw [hp2] at b3
  have b4 := Complex.abs_re_le_norm (w * cexp (-((ε : ℂ) * I)))
  rw [norm_mul, hE, mul_one] at b4
  have b5 : 2 * π * a * (w * cexp (-((ε : ℂ) * I))).re ≤ 2 * π * |a| * (rc + u) := by
    have := abs_mul a (w * cexp (-((ε : ℂ) * I))).re
    have h6 : a * (w * cexp (-((ε : ℂ) * I))).re ≤ |a| * (rc + u) := by
      calc _ ≤ |a * (w * cexp (-((ε : ℂ) * I))).re| := le_abs_self _
        _ = |a| * |(w * cexp (-((ε : ℂ) * I))).re| := abs_mul _ _
        _ ≤ |a| * (rc + u) := mul_le_mul_of_nonneg_left (b4.trans hwn) (abs_nonneg _)
    nlinarith
  have := abs_le.1 b1'; have := abs_le.1 b2; have := abs_le.1 b3
  nlinarith

end MockTheta.N77
