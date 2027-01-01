module

public import MockTheta.N77PV274M
import Mathlib.Tactic

/-!
# v274 Theorem 305 (b): the radial ray and the contour rotation

For `τ = α + X` (`X = |X|e^{iθ}` in the cone `𝒞_ε`) the vertical ray `W = −\bar X + is` of v274
§3 is the ray `u = y + s` (`y = Im X`) in the variable `u = (W + X)/(2i)`, and the radial ray
`W = ρ e^{i(π−θ)}` (`ρ ≥ |X|`) is `u = y + R v_X` with `v_X = i \bar X/|X| = e^{i(π/2 − θ)}`,
`ρ = |X| + 2R`. Along it `\overline{τ − 2iu} = α + (ρ/|X|) X` (`n77_pp_rad_conj`), so the cusp
bound `n77_pp_gb` applies with `Im/|·|² = Im X/(|X| ρ) ≤ Im X/|X|²`.

* `n77_pp_rot`: rotation of `∫_0^∞ F(u₀ + s) ds` onto the ray `u₀ + ℝ₊ v` (the sector between
  them lies in `Ω_τ`; `QSeries.Analytic.ray_rotate_of_sector_bound_exp`);
* `n77_pp_ray_int_bound`: `∫_0^∞ S_A(ρ₀+2r) e^{−κ(ρ₀+2r)} dr ≤ K S_A(ρ₀) e^{−κρ₀/2}` with
  `S_A(ρ) = ρ^A + ρ^{−A}`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric QSeries.Analytic
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-! ### `S_A(ρ) = ρ^A + ρ^{−A}` -/

/-- `ρ^A + ρ^{−A}`. -/
def n77_pp_S (A ρ : ℝ) : ℝ := ρ ^ A + ρ ^ (-A)

lemma n77_pp_S_nonneg {A ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ n77_pp_S A ρ := by
  unfold n77_pp_S; positivity

lemma n77_pp_one_le_S {A ρ : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) : 1 ≤ n77_pp_S A ρ := by
  have := n77_pp_rpow_le_sum (x := 0) hρ (by simpa using hA)
  simpa [n77_pp_S] using this

lemma n77_pp_rpow_le_S {A ρ x : ℝ} (hρ : 0 < ρ) (hx : |x| ≤ A) : ρ ^ x ≤ n77_pp_S A ρ :=
  n77_pp_rpow_le_sum hρ hx

lemma n77_pp_S_mul {A B ρ : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    n77_pp_S A ρ * n77_pp_S B ρ ≤ 4 * n77_pp_S (A + B) ρ := by
  have e : n77_pp_S A ρ * n77_pp_S B ρ = ρ ^ (A + B) + ρ ^ (A - B) + ρ ^ (B - A) +
      ρ ^ (-(A + B)) := by
    simp only [n77_pp_S]
    rw [add_mul, mul_add, mul_add, ← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ,
      ← Real.rpow_add hρ]
    ring_nf
  rw [e]
  have h1 := n77_pp_rpow_le_S (A := A + B) (x := A + B) hρ (by rw [abs_of_nonneg]; linarith)
  have h2 := n77_pp_rpow_le_S (A := A + B) (x := A - B) hρ (abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 := n77_pp_rpow_le_S (A := A + B) (x := B - A) hρ (abs_le.2 ⟨by linarith, by linarith⟩)
  have h4 := n77_pp_rpow_le_S (A := A + B) (x := -(A + B)) hρ
    (by rw [abs_neg, abs_of_nonneg]; linarith)
  linarith

lemma n77_pp_S_pow {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) : n77_pp_S 1 ρ ^ m ≤ 4 ^ m * n77_pp_S m ρ := by
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, n77_pp_S, Real.rpow_zero, neg_zero]; norm_num
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have h := n77_pp_S_mul (A := m) (B := 1) hρ (by positivity) zero_le_one
    have h0 : 0 ≤ n77_pp_S 1 ρ := n77_pp_S_nonneg hρ
    push_cast
    calc n77_pp_S 1 ρ ^ m * n77_pp_S 1 ρ ≤ 4 ^ m * n77_pp_S m ρ * n77_pp_S 1 ρ := by gcongr
      _ = 4 ^ m * (n77_pp_S m ρ * n77_pp_S 1 ρ) := by ring
      _ ≤ 4 ^ m * (4 * n77_pp_S (m + 1) ρ) := by gcongr
      _ = _ := by ring

/-- `w^x ≤ λ₀^{−|x|} S_{|x|}(ρ)` for `λ₀ ρ ≤ w ≤ ρ`. -/
lemma n77_pp_pow_between {lam ρ w x : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) (h1 : lam * ρ ≤ w)
    (h2 : w ≤ ρ) : w ^ x ≤ lam ^ (-|x|) * n77_pp_S |x| ρ := by
  have hw : 0 < w := lt_of_lt_of_le (mul_pos hl hρ) h1
  have hl1 : lam ≤ 1 := by
    by_contra h; push Not at h; nlinarith
  have hS := n77_pp_rpow_le_S (A := |x|) (x := x) hρ le_rfl
  have hS0 := n77_pp_S_nonneg (A := |x|) hρ
  rcases le_total 0 x with hx | hx
  · have : w ^ x ≤ ρ ^ x := Real.rpow_le_rpow hw.le h2 hx
    have hl' : 1 ≤ lam ^ (-|x|) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by simp)
    nlinarith
  · have : w ^ x ≤ (lam * ρ) ^ x := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hx
    rw [Real.mul_rpow hl.le hρ.le, abs_of_nonpos hx, neg_neg] at *
    nlinarith [Real.rpow_pos_of_pos hl x]

/-! ### The radial ray -/

/-- The direction `v_X = i \bar X/|X|`. -/
def n77_pp_v (X : ℂ) : ℂ := I * conj X / (‖X‖ : ℂ)

lemma n77_pp_v_norm {X : ℂ} (hX : X ≠ 0) : ‖n77_pp_v X‖ = 1 := by
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hX
  rw [n77_pp_v, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']

lemma n77_pp_v_re (X : ℂ) : (n77_pp_v X).re = X.im / ‖X‖ := by
  simp [n77_pp_v, Complex.div_ofReal_re]

lemma n77_pp_rad_conj (α : ℝ) {X : ℂ} (hX : X ≠ 0) (R : ℝ) :
    conj (((α : ℂ) + X) - 2 * I * ((X.im : ℂ) + R * n77_pp_v X)) =
      (α : ℂ) + (((‖X‖ + 2 * R) / ‖X‖ : ℝ) : ℂ) * X := by
  have hn : (‖X‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hX).ne'
  simp only [n77_pp_v, map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I,
    conj_conj, map_ofNat]
  push_cast
  field_simp
  apply Complex.ext <;> simp <;> ring

lemma n77_pp_rad_re {X : ℂ} (R : ℝ) :
    ((X.im : ℂ) + R * n77_pp_v X).re = X.im + R * (X.im / ‖X‖) := by
  simp [n77_pp_v_re]

lemma n77_pp_rad_norm {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {X : ℂ} (hX : X ∈ n67_c_cone ε)
    {R : ℝ} (hR : 0 ≤ R) :
    Real.sin ε / 2 * (‖X‖ + 2 * R) ≤ ‖(X.im : ℂ) + R * n77_pp_v X‖ ∧
      ‖(X.im : ℂ) + R * n77_pp_v X‖ ≤ ‖X‖ + 2 * R := by
  obtain ⟨hn, h1, hs, hsa, him, hy, hy1, -⟩ := n67_c_cone_facts hε hε2 hX
  have hX0 : X ≠ 0 := norm_pos_iff.1 hn
  have hsa1 : Real.sin (arg X) ≤ 1 := Real.sin_le_one _
  constructor
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [n77_pp_rad_re, him]
    have e : ‖X‖ * Real.sin (arg X) / ‖X‖ = Real.sin (arg X) := by field_simp
    rw [e]
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    have hy0 : 0 ≤ X.im := le_trans (by positivity) hy
    rw [norm_mul, Complex.norm_real, Complex.norm_real, n77_pp_v_norm hX0,
      Real.norm_of_nonneg hy0, Real.norm_of_nonneg hR]
    have : X.im ≤ ‖X‖ := (le_abs_self _).trans (abs_im_le_norm X)
    linarith

/-! ### Rotation -/

/-- **Rotating the ray** `u₀ + ℝ₊` onto `u₀ + ℝ₊ v` (`Re v ≥ σ > 0`) for `F` holomorphic on
`Ω_τ` with a bound of rate `κ > 0`, when `Re u₀ ≥ Im τ > 0`. -/
lemma n77_pp_rot {τ : ℂ} (hτ : 0 < τ.im) {F : ℂ → ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hF : DifferentiableOn ℂ F (n77_pp_Om τ))
    (hb : ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
      ‖F u‖ ≤ C * (1 + ‖u‖) ^ A * Real.exp (-(κ * (2 * u.re - τ.im))))
    {u₀ v : ℂ} (hu₀ : τ.im ≤ u₀.re) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hv : σ ≤ v.re)
    (hvn : ‖v‖ = 1) :
    IntegrableOn (fun r : ℝ ↦ F (u₀ + r * v) * v) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), F (u₀ + s) = ∫ r in Ioi (0 : ℝ), F (u₀ + r * v) * v := by
  obtain ⟨C, A, hC, hA, hCb⟩ := hb τ.im hτ
  obtain ⟨K, hK, hKb⟩ := n77_pp_absorb1 hA (by positivity : 0 < κ * σ)
  have hre : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → (u₀ + a * 1 + c * v).re ≥ u₀.re + a + c * σ := by
    intro a c ha hc
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_one]
    nlinarith
  have hmem : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → u₀ + a * 1 + c * v ∈ n77_pp_Om τ := by
    intro a c ha hc
    have := hre a c ha hc
    simp only [n77_pp_Om, mem_ofPred_eq]
    nlinarith [mul_nonneg hc hσ.le]
  have hrot := ray_rotate_of_sector_bound_exp (f := F) (g := u₀) (v := 1) (w := v)
    (fun a ha c hc ↦ hF.differentiableAt ((n77_pp_Om_open τ).mem_nhds (hmem a c ha hc)))
    (C := C * (1 + ‖u₀‖) ^ A * K) (κ := κ * σ) (R₀ := 0) (by positivity)
    (fun a c ha hc _ ↦ by
      have hr := hre a c ha hc
      have hcs := mul_nonneg hc hσ.le
      have hR2 : 2 * σ * (a + c) ≤ 2 * (u₀ + a * 1 + c * v).re - τ.im := by
        nlinarith [mul_le_mul_of_nonneg_left hσ1 ha]
      have h1 := hCb (u₀ + a * 1 + c * v) (by nlinarith)
      have hn : ‖u₀ + a * 1 + c * v‖ ≤ ‖u₀‖ + (a + c) := by
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_one, hvn,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
        linarith
      have hp : (1 + ‖u₀ + a * 1 + c * v‖) ^ A ≤ (1 + ‖u₀‖) ^ A * (1 + (a + c)) ^ A := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg u₀]) hA
      have he : Real.exp (-(κ * (2 * (u₀ + a * 1 + c * v).re - τ.im))) ≤
          Real.exp (-(2 * (κ * σ) * (a + c))) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hR2 hκ.le])
      have hk := hKb (a + c) (by linarith)
      calc ‖F (u₀ + a * 1 + c * v)‖
          ≤ C * (1 + ‖u₀ + a * 1 + c * v‖) ^ A *
            Real.exp (-(κ * (2 * (u₀ + a * 1 + c * v).re - τ.im))) := h1
        _ ≤ C * ((1 + ‖u₀‖) ^ A * (1 + (a + c)) ^ A) *
            Real.exp (-(2 * (κ * σ) * (a + c))) := by gcongr
        _ = C * (1 + ‖u₀‖) ^ A *
            ((1 + (a + c)) ^ A * Real.exp (-(2 * (κ * σ) * (a + c)))) := by ring
        _ ≤ C * (1 + ‖u₀‖) ^ A * (K * Real.exp (-(κ * σ * (a + c)))) := by gcongr
        _ = _ := by ring)
  refine ⟨hrot.2.1, ?_⟩
  rw [← hrot.2.2]
  simp

/-! ### The integral along the radial ray -/

lemma n77_pp_exp_int {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-(κ * r))) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-(κ * r)) = 1 / κ := by
  refine ⟨by simpa using exp_neg_integrableOn_Ioi 0 hκ, ?_⟩
  have := integral_exp_mul_Ioi (a := -κ) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at this
  rw [show (fun r : ℝ ↦ Real.exp (-(κ * r))) = fun r ↦ Real.exp (-κ * r) by
    funext r; ring_nf]
  rw [this]; field_simp

/-- `∫_0^∞ S_A(ρ₀+2r) e^{−κ(ρ₀+2r)} dr ≤ K S_A(ρ₀) e^{−κρ₀/2}`. -/
lemma n77_pp_ray_int_bound {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ₀ M : ℝ) (f : ℝ → ℂ), 0 < ρ₀ → 0 ≤ M → IntegrableOn f (Ioi 0) →
      (∀ r : ℝ, 0 < r → ‖f r‖ ≤
        M * n77_pp_S A (ρ₀ + 2 * r) * Real.exp (-(κ * (ρ₀ + 2 * r)))) →
      ‖∫ r in Ioi (0 : ℝ), f r‖ ≤ M * K * n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀)) := by
  obtain ⟨K₃, hK₃, hK₃b⟩ := n77_pp_rpow_exp_le hA (half_pos hκ)
  refine ⟨2 * (1 / (2 * κ) + K₃ / κ), by positivity, fun ρ₀ M f hρ₀ hM hfi hb ↦ ?_⟩
  obtain ⟨i1, e1⟩ := n77_pp_exp_int (by positivity : 0 < 2 * κ)
  obtain ⟨i2, e2⟩ := n77_pp_exp_int hκ
  set g : ℝ → ℝ := fun r ↦ M * (ρ₀ ^ (-A) * Real.exp (-(κ * ρ₀)) * Real.exp (-(2 * κ * r)) +
    K₃ * Real.exp (-(κ / 2 * ρ₀)) * Real.exp (-(κ * r)))
  have hgi : IntegrableOn g (Ioi 0) :=
    ((i1.const_mul _).add (i2.const_mul _)).const_mul M
  have hle : ∀ r : ℝ, 0 < r → ‖f r‖ ≤ g r := by
    intro r hr
    have hρ : 0 < ρ₀ + 2 * r := by linarith
    refine (hb r hr).trans ?_
    simp only [g, n77_pp_S]
    have h1 : (ρ₀ + 2 * r) ^ (-A) ≤ ρ₀ ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hρ₀ (by linarith) (by linarith)
    have h2 := hK₃b (ρ₀ + 2 * r) hρ
    have e3 : Real.exp (-(κ * (ρ₀ + 2 * r))) =
        Real.exp (-(κ * ρ₀)) * Real.exp (-(2 * κ * r)) := by rw [← Real.exp_add]; ring_nf
    have e4 : Real.exp (-(κ * (ρ₀ + 2 * r))) = Real.exp (-(κ / 2 * (ρ₀ + 2 * r))) *
        (Real.exp (-(κ / 2 * ρ₀)) * Real.exp (-(κ * r))) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hA1 : (ρ₀ + 2 * r) ^ A * Real.exp (-(κ * (ρ₀ + 2 * r))) ≤
        K₃ * Real.exp (-(κ / 2 * ρ₀)) * Real.exp (-(κ * r)) := by
      rw [e4, ← mul_assoc]
      calc (ρ₀ + 2 * r) ^ A * Real.exp (-(κ / 2 * (ρ₀ + 2 * r))) *
            (Real.exp (-(κ / 2 * ρ₀)) * Real.exp (-(κ * r)))
          ≤ K₃ * (Real.exp (-(κ / 2 * ρ₀)) * Real.exp (-(κ * r))) := by gcongr
        _ = _ := by ring
    have hA2 : (ρ₀ + 2 * r) ^ (-A) * Real.exp (-(κ * (ρ₀ + 2 * r))) ≤
        ρ₀ ^ (-A) * Real.exp (-(κ * ρ₀)) * Real.exp (-(2 * κ * r)) := by
      rw [e3, ← mul_assoc]; gcongr
    calc M * ((ρ₀ + 2 * r) ^ A + (ρ₀ + 2 * r) ^ (-A)) * Real.exp (-(κ * (ρ₀ + 2 * r)))
        = M * ((ρ₀ + 2 * r) ^ A * Real.exp (-(κ * (ρ₀ + 2 * r))) +
          (ρ₀ + 2 * r) ^ (-A) * Real.exp (-(κ * (ρ₀ + 2 * r)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hA1, hA2]) hM
  have hint := norm_integral_le_of_norm_le hgi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hle))
  have hgv : ∫ r in Ioi (0 : ℝ), g r = M * (ρ₀ ^ (-A) * Real.exp (-(κ * ρ₀)) * (1 / (2 * κ)) +
      K₃ * Real.exp (-(κ / 2 * ρ₀)) * (1 / κ)) := by
    simp only [g]
    rw [integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, e1, e2]
  rw [hgv] at hint
  refine hint.trans ?_
  have hS1 := n77_pp_one_le_S (A := A) hρ₀ hA
  have hSp : ρ₀ ^ (-A) ≤ n77_pp_S A ρ₀ := by
    simp only [n77_pp_S]; linarith [Real.rpow_pos_of_pos hρ₀ A]
  have hex : Real.exp (-(κ * ρ₀)) ≤ Real.exp (-(κ / 2 * ρ₀)) := by
    gcongr; nlinarith
  have hE := Real.exp_pos (-(κ / 2 * ρ₀))
  have hE' := Real.exp_pos (-(κ * ρ₀))
  have h1 : ρ₀ ^ (-A) * Real.exp (-(κ * ρ₀)) * (1 / (2 * κ)) ≤
      (1 / (2 * κ)) * n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀)) := by
    have : ρ₀ ^ (-A) * Real.exp (-(κ * ρ₀)) ≤ n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀)) :=
      mul_le_mul hSp hex hE'.le (n77_pp_S_nonneg hρ₀)
    have h2k : 0 ≤ 1 / (2 * κ) := by positivity
    nlinarith
  have h2 : K₃ * Real.exp (-(κ / 2 * ρ₀)) * (1 / κ) ≤
      (K₃ / κ) * n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀)) := by
    have hk : 0 ≤ K₃ / κ := by positivity
    have : K₃ / κ * Real.exp (-(κ / 2 * ρ₀)) ≤ K₃ / κ * n77_pp_S A ρ₀ *
        Real.exp (-(κ / 2 * ρ₀)) := by
      have := mul_le_mul_of_nonneg_left hS1 hk
      nlinarith
    calc K₃ * Real.exp (-(κ / 2 * ρ₀)) * (1 / κ) = K₃ / κ * Real.exp (-(κ / 2 * ρ₀)) := by ring
      _ ≤ _ := this
  have hsum := add_le_add h1 h2
  have hK0 : 0 ≤ 1 / (2 * κ) + K₃ / κ := by positivity
  have hS0 := n77_pp_S_nonneg (A := A) hρ₀
  calc M * (ρ₀ ^ (-A) * Real.exp (-(κ * ρ₀)) * (1 / (2 * κ)) +
        K₃ * Real.exp (-(κ / 2 * ρ₀)) * (1 / κ))
      ≤ M * ((1 / (2 * κ) + K₃ / κ) * n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀))) := by
        gcongr; linarith
    _ ≤ M * (2 * (1 / (2 * κ) + K₃ / κ)) * n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀)) := by
        have : 0 ≤ M * ((1 / (2 * κ) + K₃ / κ) * n77_pp_S A ρ₀ * Real.exp (-(κ / 2 * ρ₀))) := by
          positivity
        nlinarith

end MockTheta.N77

end
