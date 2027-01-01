module

public import MockTheta.N62SDefs
public import MockTheta.N34EDef
public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# v17 Proposition 2: the residue constant `Φ_b(−ib/2) = 2·C₀`

Notation of `docs/addendum-v17.md` §1 (`MockTheta.N62SDefs`): `b = z9_b x`, `t = −2πix`,
`Ψ = 1/Φ_b = n62_s_Psi x`, `C₀ = n62_s_C0 x`, `P = n33_P x`. At `y₀ = −ib/2`:
for `Im x > 0` the product formula gives `1/Φ_b(y₀) = (q̃^{1/2}; q̃)_∞/(−1; q)_∞`, which is
`C₀^{−1}/2` by `𝔣₁(−1/x) = 𝔣₂(x)`; for `Im x < 0` the same at the modulus `1/x`
(`𝔣₂(−1/u) = 𝔣₁(u)`); on the axis `x > 0` by continuity of `1/Φ_b` (`n34_e_continuousAt_iPhi`).

* `n62_s_good_half`: `y₀ = −ib/2` is not a zero of `Φ_b`, for every `x ∈ ℂ \ (−∞, 0]`;
* `n62_s_iPhi_half`: `P·b·(1/Φ_b)(y₀) = e^{t/8}/2` on the cut plane (`n34_e_iPhi`);
* `n62_s_Psi_half`: `P·b·Ψ(−ib/2) = e^{t/8}/2` for `Re x > 0`, `Re(1/x) > ½`;
* `n62_s_P_mul_b`: `P·b = C₀·e^{t/8}` (`x ≠ 0`);
* `n62_s_Psi_half_C0`: `Ψ(−ib/2) = 1/(2C₀)`, i.e. `Φ_b(−ib/2) = 2·C₀`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-- `y₀ = −ib/2` is not a zero `−i((m + ½)/b + (n + ½)b)` of `Φ_b`. -/
lemma n62_s_good_half (hx : x ∈ slitPlane) : n29_good x (-(I * z9_b x / 2)) := by
  intro m n h
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have e : (n : ℂ) * x + (m + 1 / 2) = 0 := by
    have h2 : I * z9_b x / 2 = I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x) := by
      linear_combination -h
    have h3 := congrArg (fun z ↦ z * z9_b x * 2 / I) h2
    field_simp at h3
    linear_combination (-1 / 2 : ℂ) * h3 - (n : ℂ) * hb2
  have him := congrArg Complex.im e
  have hre := congrArg Complex.re e
  simp only [one_div, add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, inv_im,
    im_ofNat, neg_zero, normSq_ofNat, zero_div, zero_im, mul_eq_zero, Nat.cast_eq_zero, add_re,
    mul_re, sub_zero, inv_re, re_ofNat, div_self_mul_self', zero_re] at him hre
  rw [mem_slitPlane_iff] at hx
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at hre
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : x.im = 0 := by
      rcases him with h | h
      · exact absurd h hn.ne'
      · exact h
    have h2 : x.re < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rcases hx with h | h
    · linarith
    · exact h h1

lemma n62_s_qOf_t (x : ℂ) : qOf (-x / 8) = cexp (n62_s_t x / 8) := by
  rw [qOf, n62_s_t]; congr 1; ring

/-- The upper half plane: `P·b·(1/Φ_b)(−ib/2) = e^{t/8}/2` by `𝔣₁(−1/x) = 𝔣₂(x)`. -/
lemma n62_s_iPhi_half_upper (hx : 0 < x.im) :
    n33_P x * z9_b x * n34_e_iPhi x (-(I * z9_b x / 2)) = cexp (n62_s_t x / 8) / 2 := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hq : ‖qOf x‖ < 1 := norm_qOf_lt_one hx
  have haN : z9_aN x (-(I * z9_b x / 2)) = -1 := by
    rw [z9_aN, neg_mul, ← Complex.exp_add]
    rw [show π * I * x + 2 * π * z9_b x * -(I * z9_b x / 2) = π * I * (x - z9_b x ^ 2) by ring,
      hb2, sub_self, mul_zero, Complex.exp_zero]
  have haD : z9_aD x (-(I * z9_b x / 2)) = qOf (-1 / x / 2) := by
    rw [z9_aD, neg_mul, ← Complex.exp_add, qOf]
    rw [show -(π * I / x) + 2 * π * -(I * z9_b x / 2) / z9_b x = -(π * I / x) + -(π * I) by
      field_simp, Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    rw [show 2 * π * I * (-1 / x / 2) = -(π * I / x) by ring]; ring
  have hN : z9_N x (-(I * z9_b x / 2)) = 2 * qPochhammerInf (-qOf x) (qOf x) := by
    rw [z9_N, haN, show z9_Q x = qOf x from rfl, qPochhammerInf_eq_one_sub_mul _ hq]
    ring_nf
  have hD : z9_D x (-(I * z9_b x / 2)) = qPochhammerInf (qOf (-1 / x / 2)) (qOf (-1 / x)) := by
    rw [z9_D, haD, z9_Qt, qOf]; congr 2; ring
  have hW := weberF1_neg_inv hx
  have hW0 := weberF2_ne_zero hx
  unfold weberF1 weberF2 at hW
  unfold weberF2 at hW0
  have hA : qPochhammerInf (-qOf x) (qOf x) ≠ 0 := fun h ↦ hW0 (by rw [h, mul_zero])
  have hN0 : z9_N x (-(I * z9_b x / 2)) ≠ 0 := by
    rw [hN]; exact mul_ne_zero two_ne_zero hA
  rw [n34_e_iPhi_upper hx hN0, z9_Phi, inv_div, hN, hD, n33_P, ← n62_s_qOf_t]
  have e1 : qOf (-(-1 / x) / 48) = qOf (1 / (48 * x)) := by congr 1; field_simp
  have e2 : qOf (-x / 6) * qOf (x / 24) = qOf (-x / 8) := by
    rw [← qOf_add]; congr 1; ring
  rw [e1] at hW
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have hr2 := sqrt_two_sq
  have hq1 := qOf_ne_zero (1 / (48 * x))
  generalize qPochhammerInf (qOf (-1 / x / 2)) (qOf (-1 / x)) = Dp at hW ⊢
  generalize qPochhammerInf (-qOf x) (qOf x) = A at hW hA ⊢
  generalize qOf (1 / (48 * x)) = d at hW hq1 ⊢
  have hDp : Dp = ((√2 : ℝ) : ℂ) * qOf (x / 24) * A / d := by
    field_simp; linear_combination hW
  rw [hDp, ← e2]
  field_simp

/-- The lower half plane: the product at the modulus `1/x` and `𝔣₂(−1/u) = 𝔣₁(u)`. -/
lemma n62_s_iPhi_half_lower (hx : x.im < 0) :
    n33_P x * z9_b x * n34_e_iPhi x (-(I * z9_b x / 2)) = cexp (n62_s_t x / 8) / 2 := by
  have hs := n33_lower_slit hx
  have hb := n33_b_ne hs
  have hb2 := n33_b_sq hs
  have hx0 := slitPlane_ne_zero hs
  have hX : 0 < (x⁻¹).im := by
    rw [inv_im]; exact div_pos (by linarith) (normSq_pos.2 hx0)
  have hbX : z9_b x⁻¹ = (z9_b x)⁻¹ := n33_b_inv hs
  have hqX : ‖qOf x⁻¹‖ < 1 := norm_qOf_lt_one hX
  have haN : z9_aN x⁻¹ (-(I * z9_b x / 2)) = qOf (x⁻¹ / 2) := by
    rw [z9_aN, hbX, neg_mul, ← Complex.exp_add, qOf]
    rw [show π * I * x⁻¹ + 2 * π * (z9_b x)⁻¹ * -(I * z9_b x / 2) = π * I * x⁻¹ + -(π * I) by
      field_simp, Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    rw [show 2 * π * I * (x⁻¹ / 2) = π * I * x⁻¹ by ring]; ring
  have haD : z9_aD x⁻¹ (-(I * z9_b x / 2)) = -qOf (-x) := by
    rw [z9_aD, hbX, neg_mul, ← Complex.exp_add, qOf]
    congr 2
    field_simp
    linear_combination (-1 : ℂ) * hb2
  have hN : z9_N x⁻¹ (-(I * z9_b x / 2)) = qPochhammerInf (qOf (x⁻¹ / 2)) (qOf x⁻¹) := by
    rw [z9_N, haN]; rfl
  have hD : z9_D x⁻¹ (-(I * z9_b x / 2)) = qPochhammerInf (-qOf (-x)) (qOf (-x)) := by
    rw [z9_D, haD, z9_Qt, qOf]; congr 2; field_simp
  have hW := weberF2_neg_inv hX
  have hW0 := weberF1_ne_zero hX
  rw [show -1 / x⁻¹ = -x by field_simp] at hW
  unfold weberF1 weberF2 at hW
  unfold weberF1 at hW0
  have hN0 : z9_N x⁻¹ (-(I * z9_b x / 2)) ≠ 0 := by
    rw [hN]; exact right_ne_zero_of_mul hW0
  rw [n34_e_iPhi_lower hx hN0, z9_Phi, inv_div, hN, hD, n33_P, ← n62_s_qOf_t]
  have e1 : qOf (1 / (48 * x)) * qOf (-x⁻¹ / 48) = 1 := by
    rw [← qOf_add, show 1 / (48 * x) + -x⁻¹ / 48 = 0 by field_simp; ring, qOf, mul_zero,
      Complex.exp_zero]
  have e2 : qOf (-x / 6) = qOf (-x / 8) * qOf (-x / 24) := by
    rw [← qOf_add]; congr 1; ring
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have hr2 := sqrt_two_sq
  have hq1 := qOf_ne_zero (-x / 24)
  have hNe := right_ne_zero_of_mul hW0
  generalize qPochhammerInf (qOf (x⁻¹ / 2)) (qOf x⁻¹) = Np at hW hNe ⊢
  generalize qPochhammerInf (-qOf (-x)) (qOf (-x)) = Dp at hW ⊢
  generalize qOf (-x / 24) = a at hW hq1 e2 ⊢
  have hDp : Dp = qOf (-x⁻¹ / 48) * Np / (((√2 : ℝ) : ℂ) * a) := by
    rw [eq_div_iff (mul_ne_zero hr hq1)]; linear_combination hW
  rw [e2, hDp]
  have e3 : qOf (1 / (x * 48)) * qOf (-(1 / (x * 48))) = 1 := by
    rw [← qOf_add, add_neg_cancel, qOf, mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (qOf (-(x / 8)) * 2) * e3 - qOf (-(x / 8)) * hr2

lemma n62_s_continuousAt_lhs (hx : x ∈ slitPlane) :
    ContinuousAt (fun z ↦ n33_P z * z9_b z * n34_e_iPhi z (-(I * z9_b z / 2))) x := by
  have hb : ContinuousAt z9_b x := (n33_differentiableAt_b hx).continuousAt
  have hb0 := n33_b_ne hx
  have hx0 := slitPlane_ne_zero hx
  have hP : ContinuousAt n33_P x := by
    unfold n33_P
    refine ContinuousAt.div ?_ (continuousAt_const.mul hb)
      (mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne') hb0)
    unfold qOf
    fun_prop (disch := simp [hx0])
  have hF := n34_e_continuousAt_iPhi hx (n62_s_good_half hx)
  have hg : ContinuousAt (fun z : ℂ ↦ (z, -(I * z9_b z / 2))) x :=
    continuousAt_id.prodMk ((continuousAt_const.mul hb).div_const _).neg
  exact (hP.mul hb).mul (ContinuousAt.comp (g := fun p : ℂ × ℂ ↦ n34_e_iPhi p.1 p.2)
    (f := fun z : ℂ ↦ (z, -(I * z9_b z / 2))) (x := x) hF hg)

/-- **`P·b·(1/Φ_b)(−ib/2) = e^{t/8}/2`** on the whole cut plane. -/
theorem n62_s_iPhi_half (hx : x ∈ slitPlane) :
    n33_P x * z9_b x * n34_e_iPhi x (-(I * z9_b x / 2)) = cexp (n62_s_t x / 8) / 2 := by
  rcases lt_trichotomy x.im 0 with h | h | h
  · exact n62_s_iPhi_half_lower h
  · -- the axis: limit along `x + i/(n + 1)`
    set F := fun z ↦ n33_P z * z9_b z * n34_e_iPhi z (-(I * z9_b z / 2))
    set G := fun z ↦ cexp (n62_s_t z / 8) / 2
    have hG : Continuous G := by unfold G n62_s_t; fun_prop
    set s : ℕ → ℂ := fun n ↦ x + I * ((1 : ℝ) / (n + 1) : ℝ)
    have hs : Tendsto s atTop (𝓝 x) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 : Tendsto (fun n : ℕ ↦ x + I * (((1 : ℝ) / (n + 1) : ℝ) : ℂ)) atTop
          (𝓝 (x + I * ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul ((continuous_ofReal.tendsto 0).comp h0))
      rw [ofReal_zero, mul_zero, add_zero] at h3
      exact h3
    have hpos : ∀ n : ℕ, 0 < (s n).im := fun n ↦ by
      simp only [s, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, h]
      ring_nf; positivity
    have h1 : Tendsto (F ∘ s) atTop (𝓝 (F x)) := (n62_s_continuousAt_lhs hx).tendsto.comp hs
    have h2 : Tendsto (G ∘ s) atTop (𝓝 (G x)) := hG.continuousAt.tendsto.comp hs
    have e : F ∘ s = G ∘ s := funext fun n ↦ n62_s_iPhi_half_upper (hpos n)
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  · exact n62_s_iPhi_half_upper h

/-- **The residue constant of v17 Proposition 2**: `P·b·Ψ(−ib/2) = e^{t/8}/2`. -/
theorem n62_s_Psi_half (hx : 0 < x.re) (hc : (1 / 2 : ℝ) < (x⁻¹).re) :
    N33.n33_P x * z9_b x * n62_s_Psi x (-(I * z9_b x / 2)) = cexp (n62_s_t x / 8) / 2 := by
  have hs : x ∈ slitPlane := Or.inl hx
  rw [n62_s_Psi, ← n34_e_iPhi_eq_Psi hx (by norm_num) (by norm_num) hc (n62_s_good_half hs)]
  exact n62_s_iPhi_half hs

/-- `P·b = C₀·e^{t/8}`. -/
theorem n62_s_P_mul_b (hx : x ≠ 0) : n33_P x * z9_b x = n62_s_C0 x * cexp (n62_s_t x / 8) := by
  have hb : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  have e : qOf (-x / 6) * qOf (1 / (48 * x)) =
      cexp (π ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24) * cexp (n62_s_t x / 8) := by
    rw [qOf, qOf, ← Complex.exp_add, ← Complex.exp_add]; congr 1; unfold n62_s_t
    field_simp; ring_nf; rw [I_sq]; ring
  rw [n33_P, n62_s_C0, div_mul_eq_mul_div, mul_div_mul_right _ _ hb, e]
  ring

/-- **`Φ_b(−ib/2) = 2·C₀`**: `Ψ(−ib/2) = 1/(2C₀)`. -/
theorem n62_s_Psi_half_C0 (hx : 0 < x.re) (hc : (1 / 2 : ℝ) < (x⁻¹).re) :
    n62_s_Psi x (-(I * z9_b x / 2)) = 1 / (2 * n62_s_C0 x) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_re] at hx; exact lt_irrefl _ hx
  have h := n62_s_Psi_half hx hc
  rw [n62_s_P_mul_b hx0] at h
  have hC : n62_s_C0 x ≠ 0 := by
    unfold n62_s_C0
    exact div_ne_zero (Complex.exp_ne_zero _)
      (by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne')
  have he := Complex.exp_ne_zero (n62_s_t x / 8)
  rw [eq_div_iff (mul_ne_zero two_ne_zero hC)]
  apply mul_left_cancel₀ he
  linear_combination 2 * h

end MockTheta.N62
