module

public import MockTheta.N54YConj
public import MockTheta.N33EBase
import Mathlib.Tactic

/-!
# v35 §3: the scalar identity of Theorem 27

Notation of v34, v35 (`MockTheta.N37Defs`). For `Q = (a, c₀, x)`, `Im x > 0`, the reflected dual
point is `Q′ = ρ·S̃·Q = (−conj((a − ½)/x + ½), −conj((c₀ + ½)/x − ½), −conj(−1/x))`
(`n54_y_Qa`, `n54_y_Qc`, `n54_y_Qx`); its modulus is `1/x̄`.

* `n54_y_dk`: `δ_y/k = Φ_b(iκ/b)·(−2i·e^{−πi/4}/(√2·b))·e^{πiG}` with an explicit polynomial `G` in
  `a, c₀, x, 1/x` (`n54_y_G`);
* `n54_y_G_ref`: `πi·G(Q) + conj(πi·G(Q′)) = 2πic₀` (the identity of exponents of v35);
* `n54_y_Phi_ref`: `Φ_b(iκ/b)·conj Φ_{b′}(iκ′/b′) = 1/(1 − y/q)` (product formula);
* `n54_y_scalar`: **the scalar identity**
  `δ_y(Q)·conj δ_y(Q′)/(2·k(Q)·conj k(Q′)) = 1/(1 − q/y) = −1/r`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N33 MockTheta.N34 MockTheta.N37 QSeries.Analytic
  QSeries.Modular

/-- The modulus `−conj(−1/x) = 1/x̄` of `Q′`. -/
def n54_y_Qx (x : ℂ) : ℂ := -conj (-1 / x)

/-- The coordinate `a′ = −conj((a − ½)/x + ½)` of `Q′`. -/
def n54_y_Qa (x a : ℂ) : ℂ := -conj (n37_Sa x a)

/-- The coordinate `c₀′ = −conj((c₀ + ½)/x − ½)` of `Q′`. -/
def n54_y_Qc (x c₀ : ℂ) : ℂ := -conj (n37_Sc x c₀ - 1)

lemma n54_y_Qx_eq (x : ℂ) : n54_y_Qx x = (conj x)⁻¹ := by
  simp [n54_y_Qx, div_eq_mul_inv]

lemma n54_y_conj_Qx (x : ℂ) : conj (n54_y_Qx x) = x⁻¹ := by
  rw [n54_y_Qx_eq, map_inv₀, conj_conj]

lemma n54_y_Qx_im {x : ℂ} (hx : 0 < x.im) : 0 < (n54_y_Qx x).im := by
  rw [n54_y_Qx_eq, inv_im, conj_im, neg_neg, Complex.normSq_conj]
  exact div_pos hx (Complex.normSq_pos.2 (z9_ne_zero hx))

/-- `conj b′ = 1/b`, `b′ = √(1/x̄)`. -/
lemma n54_y_conj_b {x : ℂ} (hx : 0 < x.im) : conj (z9_b (n54_y_Qx x)) = (z9_b x)⁻¹ := by
  have hs : conj x ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp [hx.ne']))
  have harg : x.arg ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.1 h
    linarith [this.2]
  rw [n54_y_Qx_eq, n33_b_inv hs, map_inv₀]
  congr 1
  simp only [z9_b, Complex.sqrt]
  rw [conj_cpow _ _ harg, conj_conj]
  congr 2
  simp [map_ofNat]

/-- The exponent `G` of `δ_y/k` (divided by `πi`). -/
def n54_y_G (x a c₀ : ℂ) : ℂ :=
  -a + c₀ ^ 2 / x - 2 * a * c₀ / x - x / 4 - x / 12 - 1 / (12 * x) - (a - c₀) ^ 2 / (2 * x) +
    2 * c₀ / x - 1 / (2 * x) + (a - c₀) / x

/-- `δ_y/k = Φ_b(iκ/b)·(−2i·e^{−πi/4}/(√2·b))·e^{πiG}`. -/
theorem n54_y_dk {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    n37_dely x a c₀ / n37_k x a c₀ = n34_l_Phi x (n34_l_s x c₀ 0) *
      (-2 * I * cexp (-(π * I / 4)) / ((√2 : ℝ) * z9_b x)) * cexp (π * I * n54_y_G x a c₀) := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hsplit : cexp (π * I * n54_y_G x a c₀) = cexp (-(π * I * a)) *
      cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) * (cexp (2 * π * I * x / 8))⁻¹ *
      qOf (-x / 24) * qOf (-1 / x / 24) * cexp (-(π * I * (a - c₀) ^ 2 / (2 * x))) *
      cexp (2 * π * I * c₀ / x) * qOf (1 / 2 * (-1 / x) / 2) * cexp (π * I * (a - c₀) / x) := by
    rw [← Complex.exp_neg (2 * π * I * x / 8)]
    simp only [qOf, ← Complex.exp_add]
    congr 1
    unfold n54_y_G
    field_simp
    ring
  have e1 : cexp (2 * π * I * x / 8) ≠ 0 := Complex.exp_ne_zero _
  have e2 : cexp (2 * π * I * c₀ / x) ≠ 0 := Complex.exp_ne_zero _
  have e3 : qOf (1 / 2 * (-1 / x) / 2) ≠ 0 := qOf_ne_zero _
  have e4 : cexp (π * I * (a - c₀) / x) ≠ 0 := Complex.exp_ne_zero _
  rw [hsplit]
  unfold n37_dely n34_l_nu n21_c n37_k n37_wt
  field_simp

/-- **The identity of exponents**: `πi·G(Q) + conj(πi·G(Q′)) = 2πic₀`. -/
theorem n54_y_G_ref {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    π * I * n54_y_G x a c₀ +
      conj (π * I * n54_y_G (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)) = 2 * π * I * c₀ := by
  have hx0 := z9_ne_zero hx
  have ha : conj (n54_y_Qa x a) = -n37_Sa x a := by simp [n54_y_Qa]
  have hc : conj (n54_y_Qc x c₀) = -(n37_Sc x c₀ - 1) := by simp [n54_y_Qc]
  unfold n54_y_G
  simp only [map_mul, map_add, map_sub, map_neg, map_div₀, map_pow, map_one, map_ofNat, conj_I,
    conj_ofReal, n54_y_conj_Qx, ha, hc]
  unfold n37_Sa n37_Sc
  field_simp
  ring

/-- `Φ_b(iκ/b) = (y; q)_∞/(pw̃; p²)_∞` where the denominator does not vanish. -/
lemma n54_y_Phi_eq {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0) :
    n34_l_Phi x (n34_l_s x c₀ 0) =
      qPochhammerInf (n34_l_yv x c₀) (z9_Q x) /
        qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) := by
  rw [n34_l_Phi_eq hx hD, z9_Phi, n34_l_N_s hx, zpow_zero, mul_one, n34_l_D_s0 hx]

/-- **`Φ_b(iκ/b)·conj Φ_{b′}(iκ′/b′) = 1/(1 − y/q)`** (both denominators nonzero). -/
theorem n54_y_Phi_ref {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hD' : z9_D (n54_y_Qx x) (n34_l_s (n54_y_Qx x) (n54_y_Qc x c₀) 0) ≠ 0) :
    n34_l_Phi x (n34_l_s x c₀ 0) *
        conj (n34_l_Phi (n54_y_Qx x) (n34_l_s (n54_y_Qx x) (n54_y_Qc x c₀) 0)) =
      1 / (1 - n34_l_yv x c₀ / z9_Q x) ∧ 1 - n34_l_yv x c₀ / z9_Q x ≠ 0 := by
  have hx0 := z9_ne_zero hx
  have hx' := n54_y_Qx_im hx
  have hq0 : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  set x' := n54_y_Qx x
  set c' := n54_y_Qc x c₀
  have hcx : conj x' = x⁻¹ := n54_y_conj_Qx x
  have hcc : conj c' = -(n37_Sc x c₀ - 1) := by simp [c', n54_y_Qc]
  -- the conjugated nomes and arguments
  have hQ : conj (z9_Q x') = z9_Qt x := by
    rw [z9_Q, n54_y_conj_cexp, z9_Qt]; congr 1; simp [conj_ofReal, map_ofNat, hcx]; ring
  have hQt : conj (z9_Qt x') = z9_Q x := by
    rw [z9_Qt, n54_y_conj_cexp, z9_Q]; congr 1; simp [conj_ofReal, map_ofNat, hcx]
  have hy : conj (n34_l_yv x' c') = cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x) := by
    rw [n34_l_yv, map_mul, map_neg, n54_y_conj_cexp2, hQ, hcc, z9_Qt]
    simp only [neg_mul, ← Complex.exp_add]
    rw [n54_y_neg_cexp]
    refine n54_y_cexp_eq 0 ?_
    unfold n37_Sc; field_simp; push_cast; ring
  have hw : conj (cexp (-(π * I / x')) * cexp (2 * π * I * c' / x')) =
      n34_l_yv x c₀ / z9_Q x := by
    simp only [map_mul, n54_y_conj_cexp]
    simp only [map_neg, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat, hcx, hcc]
    rw [eq_div_iff hq0, n34_l_yv, z9_Q]
    simp only [neg_mul, ← Complex.exp_add]
    rw [n54_y_neg_cexp]
    refine n54_y_cexp_eq 0 ?_
    unfold n37_Sc; field_simp; push_cast; ring
  have hq1 : ‖z9_Q x'‖ < 1 := z9_norm_Q_lt_one hx'
  have hqt1 : ‖z9_Qt x'‖ < 1 := by
    have e : z9_Qt x' = z9_Q (-1 / x') := by rw [z9_Qt, z9_Q]; congr 1; ring
    rw [e]; exact z9_norm_Q_lt_one (z9_im_neg_inv hx')
  rw [n54_y_Phi_eq hx c₀ hD, n54_y_Phi_eq hx' c' hD', map_div₀, n54_y_conj_qPochInf hq1,
    n54_y_conj_qPochInf hqt1, hQ, hQt, hy, hw]
  have hD1 : qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) ≠ 0 := by
    rwa [n34_l_D_s0 hx] at hD
  have hD2 : qPochhammerInf (n34_l_yv x c₀ / z9_Q x) (z9_Q x) ≠ 0 := by
    have h := (map_ne_zero conj).2 hD'
    rwa [n34_l_D_s0 hx', n54_y_conj_qPochInf hqt1, hQt, hw] at h
  rw [qPochhammerInf_eq_one_sub_mul (n34_l_yv x c₀ / z9_Q x) (z9_norm_Q_lt_one hx),
    div_mul_cancel₀ _ hq0] at hD2 ⊢
  have h1 := left_ne_zero_of_mul hD2
  have h2 := right_ne_zero_of_mul hD2
  refine ⟨?_, h1⟩
  generalize qPochhammerInf (cexp (-(π * I / x)) * cexp (2 * π * I * c₀ / x)) (z9_Qt x) = D at hD1 ⊢
  generalize qPochhammerInf (n34_l_yv x c₀) (z9_Q x) = N at h2 ⊢
  field_simp

/-- **The scalar identity** of v35 §3:
`δ_y(Q)·conj δ_y(Q′)/(2·k(Q)·conj k(Q′)) = 1/(1 − q/y) = −1/r`, `r = q/y − 1`, where the
product formula for `Φ_b(iκ/b)` holds at `Q` and at `Q′` (nonzero denominators). -/
theorem n54_y_scalar {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hD' : z9_D (n54_y_Qx x) (n34_l_s (n54_y_Qx x) (n54_y_Qc x c₀) 0) ≠ 0) :
    n37_dely x a c₀ * conj (n37_dely (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)) /
        (2 * n37_k x a c₀ * conj (n37_k (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀))) =
      -(1 / (z9_Q x / n34_l_yv x c₀ - 1)) := by
  have hx' := n54_y_Qx_im hx
  have hb := z9_b_ne_zero hx
  have hk : ∀ X A C : ℂ, n37_k X A C ≠ 0 := fun X A C ↦ by
    unfold n37_k
    exact neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.exp_ne_zero _)) (qOf_ne_zero _)) (Complex.exp_ne_zero _)))
  have hk1 := hk x a c₀
  have hk2 := (map_ne_zero conj).2 (hk (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀))
  have e1 : n37_dely x a c₀ * conj (n37_dely (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)) /
        (2 * n37_k x a c₀ * conj (n37_k (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀))) =
      n37_dely x a c₀ / n37_k x a c₀ * conj (n37_dely (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀) /
        n37_k (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)) / 2 := by
    rw [map_div₀]; field_simp
  rw [e1, n54_y_dk hx, n54_y_dk hx']
  obtain ⟨hΦ, hr⟩ := n54_y_Phi_ref hx c₀ hD hD'
  have hG := n54_y_G_ref hx a c₀
  have hcb := n54_y_conj_b hx
  have he : cexp (π * I * n54_y_G x a c₀) *
      conj (cexp (π * I * n54_y_G (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀))) =
      -(n34_l_yv x c₀ / z9_Q x) := by
    rw [n54_y_conj_cexp, ← Complex.exp_add, hG, n34_l_yv]
    have hq0 : z9_Q x ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hpi : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  have hc4 : conj (cexp (-(π * I / 4))) = cexp (π * I / 4) := by
    rw [n54_y_conj_cexp]; congr 1; simp [conj_ofReal, map_ofNat]; ring
  have hy0 := n54_y_yv_ne x c₀
  have hq0 : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  have hCC : -2 * I * cexp (-(π * I / 4)) / ((√2 : ℝ) * z9_b x) *
      (-2 * -I * cexp (π * I / 4) / ((√2 : ℝ) * (z9_b x)⁻¹)) = 2 := by
    field_simp
    linear_combination (norm := ring_nf) (-2 * cexp (-(π * I / 4)) * cexp (π * I / 4)) * I_sq +
      2 * hpi - hs
  simp only [map_mul, map_div₀, map_neg, map_ofNat, conj_I, conj_ofReal, hcb, hc4]
  calc _ = (n34_l_Phi x (n34_l_s x c₀ 0) *
        conj (n34_l_Phi (n54_y_Qx x) (n34_l_s (n54_y_Qx x) (n54_y_Qc x c₀) 0))) *
      (cexp (π * I * n54_y_G x a c₀) *
        conj (cexp (π * I * n54_y_G (n54_y_Qx x) (n54_y_Qa x a) (n54_y_Qc x c₀)))) *
      (-2 * I * cexp (-(π * I / 4)) / ((√2 : ℝ) * z9_b x) *
        (-2 * -I * cexp (π * I / 4) / ((√2 : ℝ) * (z9_b x)⁻¹))) / 2 := by ring
    _ = _ := by
      rw [hΦ, he, hCC]
      have hr' : z9_Q x / n34_l_yv x c₀ - 1 ≠ 0 := by
        intro h
        apply hr
        have h0 : z9_Q x - n34_l_yv x c₀ = 0 := by
          rw [div_sub_one hy0, div_eq_zero_iff] at h; exact h.resolve_right hy0
        rw [one_sub_div hq0, show z9_Q x - n34_l_yv x c₀ = 0 from h0, zero_div]
      field_simp

end MockTheta.N54
