module

public import MockTheta.N68T271
public import MockTheta.N54YScal
public import MockTheta.N29PropE
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v248 Theorem 271 (3): the four-fold symmetry `γ_k = (−1)^k·conj(β_k)`

Notation of `N68DBil`: `t = −2πix`, `b = √x`, `c·p^{1/8} = n68_d_cp x`,
`β(t) = e^{−t/24}Σ_k c_k^{int}(e^{2πi/3}; 0)t^k` (`n68_d_beta`),
`γ(t) = e^{−7t/24}Σ_k c_k^{int}(e^{2πi/3}; 1)t^k` (`n68_d_gam`).

The text's real-axis identity `𝓑₁ = conj 𝓑₂` is proved here without `I_{1/2}`: for `Im x > 0`,
with `y = 1/x̄` (so `b_y = 1/b̄`), the double series `D(u)` of v12 Theorem C satisfies the termwise
identity `conj D_y(b_y/2) = D_x(b + 1/(2b))` (`n76_a_D_conj`, the roles of the two summation
indices exchanged), and Theorem C turns this into
`i·q^{1/4}·I_x(b + 1/(2b))/(c·p^{1/8})(x) = conj(I_{x̄}(1/(2b̄))/(c·p^{1/8})(x̄))`, where the
integral at `x̄` (below the axis) is the continuation `n29_FI` of `I`, i.e. `I` at the modulus
`1/x̄`. Both sides are continuous up to the positive real axis (v30 Proposition E,
`n29_propE`), which gives at real `x > 0` (`n76_a_real`):
`i·q^{1/4}·I(b + 1/(2b))/(c·p^{1/8}) = conj(I(1/(2b))/(c·p^{1/8}))`, the continued `𝓑₁ = conj 𝓑₂`.
The real-`x` expansions of the two sides (Theorem 271 (1) at `arg x = 0`) and the uniqueness of
asymptotic coefficients (`apu_coeff_eq`) give `conj(γ_k) = (−1)^kβ_k` (`n76_a_sym`).

* `n76_a_D_conj`, `n76_a_upper`, `n76_a_real`: the identities above;
* `n76_a_expB1`, `n76_a_expB2`: the expansions of the two sides at real `x`;
* `n76_a_sym`: `γ_k = (−1)^k conj(β_k)` for `k < N`;
* `n76_a_t271_three` (tagged): Theorem 271 (3) with the four-fold symmetry;
* `n76_a_t271` (tagged, in `N76ABeta.lean`): Theorem 271, parts (1), (2), (3).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic QSeries.Modular Polynomial
open scoped Real Nat QTheory ComplexConjugate

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N24 MockTheta.N29 MockTheta.N49
  MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N63
  MockTheta.N68 MockTheta.N33

lemma n76_a_conj_qOf (z : ℂ) : conj (qOf z) = qOf (-conj z) := by
  unfold qOf
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
  ring

lemma n76_a_conj_poch (a q : ℂ) (n : ℕ) : conj ((a; q)_n) = (conj a; conj q)_n := by
  simp only [qPochhammer, map_prod, map_sub, map_one, map_mul, map_pow]

/-- **The termwise identity**: for `Im x > 0` and `y = 1/x̄`,
`conj(D-term_y(b_y/2; k, n)) = D-term_x(b + 1/(2b); n, k)`. -/
lemma n76_a_Dterm_conj {x : ℂ} (hx : 0 < x.im) (k n : ℕ) :
    conj (n21_Dterm (conj x)⁻¹ (z9_b (conj x)⁻¹ / 2) k n) =
      n21_Dterm x (z9_b x + 1 / (2 * z9_b x)) n k := by
  have hb0 := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hcb : conj (z9_b (conj x)⁻¹) = (z9_b x)⁻¹ := by
    have := n54_y_conj_b hx
    rwa [n54_y_Qx_eq] at this
  have hcy : conj ((conj x)⁻¹) = x⁻¹ := by rw [map_inv₀, conj_conj]
  set b := z9_b x with hbdef
  unfold n21_Dterm
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, n76_a_conj_poch, n76_a_conj_qOf]
  rw [← Complex.exp_conj]
  simp only [map_mul, map_div₀, map_add, map_natCast, map_ofNat, conj_ofReal, conj_I, hcb, hcy,
    map_pow]
  have e1 : qOf (-(-1 / x⁻¹)) = qOf x := by congr 1; field_simp
  have e2 : qOf (-x⁻¹) = qOf (-1 / x) := by congr 1; ring
  rw [e1, e2]
  -- the exponentials
  have hs : ((-1 : ℂ)) ^ (k * n + n) = (-1) ^ (n * k + k) * cexp (π * I) ^ (k + n) := by
    rw [Complex.exp_pi_mul_I, ← pow_add, show n * k + k + (k + n) = (k * n + n) + 2 * k by ring,
      pow_add (-1 : ℂ) (k * n + n) (2 * k), pow_mul]
    norm_num
  rw [hs]
  have hE : cexp (π * I) ^ (k + n) * cexp (π * -I * (b⁻¹ / 2) * (k * b⁻¹ + n / b⁻¹)) *
      qOf (-(k ^ 2 * x⁻¹ / 4)) * qOf (-((n ^ 2 / 2 + n) * (-1 / x⁻¹) / 2)) =
      cexp (π * I * (b + 1 / (2 * b)) * (n * b + k / b)) * qOf (n ^ 2 * x / 4) *
        qOf ((k ^ 2 / 2 + k) * (-1 / x) / 2) := by
    unfold qOf
    rw [← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]
    congr 1
    clear_value b
    subst hb2
    push_cast
    field_simp
    ring
  rw [mul_comm ((qOf x; qOf x)_n)]
  simp only [← hbdef]
  linear_combination ((-1) ^ (n * k + k) / ((qOf (-1 / x); qOf (-1 / x))_k * (qOf x; qOf x)_n)) * hE

/-- **The double series**: `conj D_y(b_y/2) = D_x(b + 1/(2b))` for `Im x > 0`, `y = 1/x̄`. -/
theorem n76_a_D_conj {x : ℂ} (hx : 0 < x.im) :
    conj (n21_D (conj x)⁻¹ (z9_b (conj x)⁻¹ / 2)) = n21_D x (z9_b x + 1 / (2 * z9_b x)) := by
  unfold n21_D
  rw [Complex.conj_tsum]
  simp only [n76_a_Dterm_conj hx]
  exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun kn ↦ n21_Dterm x (z9_b x + 1 / (2 * z9_b x)) kn.1 kn.2)

lemma n76_a_arg_b {x : ℂ} (hx : 0 < x.re) : arg (z9_b x) < π / 4 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  rw [n54_s_arg_b hx0]
  have := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))).2
  linarith

lemma n76_a_cp_ne (x : ℂ) : n68_d_cp x ≠ 0 := n68_d_cp_ne x

lemma n76_a_c_ne (x : ℂ) : n21_c x ≠ 0 := by
  have := n68_d_cp_ne x
  unfold n68_d_cp at this
  exact left_ne_zero_of_mul this

/-- Above the axis: `i·q^{1/4}·I(b + 1/(2b))/(c·p^{1/8}) = D(b + 1/(2b))` (Theorem C). -/
lemma n76_a_up1 {x : ℂ} (hx : 0 < x.im) (hxr : 0 < x.re) :
    I * qOf (x / 4) * n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x)) / n68_d_cp x =
      n21_D x (z9_b x + 1 / (2 * z9_b x)) := by
  have hpi := Real.pi_pos
  have hb0 := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hδ : π / 4 < π / 2 - arg (z9_b x) := by have := n76_a_arg_b hxr; linarith
  rw [n50_c121_FI_pos hx, n21_thmC hx (by positivity) hδ]
  have hc := n76_a_c_ne x
  have hE : I * qOf (x / 4) * cexp (-(π * I * (z9_b x + 1 / (2 * z9_b x)) ^ 2 / 2)) =
      qOf (-1 / x / 16) := by
    have hI : I = cexp (π * I / 2) := by
      rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
        ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h1 : I * qOf (x / 4) * cexp (-(π * I * (z9_b x + 1 / (2 * z9_b x)) ^ 2 / 2)) =
        cexp (π * I / 2) * cexp (2 * π * I * (x / 4)) *
          cexp (-(π * I * (z9_b x + 1 / (2 * z9_b x)) ^ 2 / 2)) := by rw [← hI]; rfl
    rw [h1, ← Complex.exp_add, ← Complex.exp_add]
    unfold qOf
    congr 1
    generalize z9_b x = B at hb0 hb2
    subst hb2
    field_simp
    ring
  unfold n68_d_cp
  rw [← hE]
  have hq : qOf (x / 4) ≠ 0 := Complex.exp_ne_zero _
  have hq2 : cexp (-(π * I * (z9_b x + 1 / (2 * z9_b x)) ^ 2 / 2)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- Below the axis: `I_{x̄}(1/(2b̄))/(c·p^{1/8})(x̄) = D_y(b_y/2)`, `y = 1/x̄` (Theorem C at
`y`). -/
lemma n76_a_up2 {x : ℂ} (hx : 0 < x.im) (hxr : 0 < x.re) :
    n29_FI (π / 4) (conj x) (1 / (2 * z9_b (conj x))) / n68_d_cp (conj x) =
      n21_D (conj x)⁻¹ (z9_b (conj x)⁻¹ / 2) := by
  have hpi := Real.pi_pos
  have hxi : (conj x).im < 0 := by simp [hx]
  have hy : 0 < ((conj x)⁻¹).im := by
    have := n54_y_Qx_im hx; rwa [n54_y_Qx_eq] at this
  have hyr : 0 < ((conj x)⁻¹).re := by
    rw [inv_re, conj_re, Complex.normSq_conj]
    exact div_pos hxr (Complex.normSq_pos.2 (z9_ne_zero hx))
  have hs : conj x ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simpa using hxr))
  have hbinv : 1 / (2 * z9_b (conj x)) = z9_b (conj x)⁻¹ / 2 := by
    rw [n33_b_inv hs]; ring
  have hδ : π / 4 < π / 2 - arg (z9_b (conj x)⁻¹) := by have := n76_a_arg_b hyr; linarith
  have hcx : conj x ≠ 0 := by simpa using z9_ne_zero hx
  simp only [n29_FI, not_lt.2 hxi.le, hxi, ↓reduceIte]
  rw [hbinv, n21_thmC hy (by positivity) hδ]
  have hcc : n21_c (conj x)⁻¹ = n21_c (conj x) := by
    unfold n21_c
    rw [show -1 / (conj x)⁻¹ / 24 = -conj x / 24 by field_simp,
      show -(conj x)⁻¹ / 24 = -1 / conj x / 24 by ring]
    ring
  have hE : cexp (-(π * I * (z9_b (conj x)⁻¹ / 2) ^ 2 / 2)) = qOf (-1 / conj x / 16) := by
    rw [div_pow, z9_b_sq hy]
    unfold qOf
    congr 1
    field_simp
    ring
  have hc := n76_a_c_ne (conj x)
  rw [hcc, hE]
  unfold n68_d_cp
  have hq : qOf (-1 / conj x / 16) ≠ 0 := Complex.exp_ne_zero _
  exact mul_div_cancel_left₀ _ (mul_ne_zero hc hq)

/-- **The real-axis identity `𝓑₁ = conj 𝓑₂`** (the continued `𝓑_j`): at real `x > 0`,
`i·q^{1/4}·I(b + 1/(2b))/(c·p^{1/8}) = conj(I(1/(2b))/(c·p^{1/8}))`, `I = n29_FI (π/4) x`. -/
theorem n76_a_real {a : ℝ} (ha : 0 < a) :
    I * qOf ((a : ℂ) / 4) * n29_FI (π / 4) a (z9_b a + 1 / (2 * z9_b a)) / n68_d_cp a =
      conj (n29_FI (π / 4) a (1 / (2 * z9_b a)) / n68_d_cp a) := by
  have hpi := Real.pi_pos
  obtain ⟨U, hUo, hUa, hdI, -, -⟩ := n29_propE (δ := π / 4) (by positivity) (by linarith)
  have har : 0 < (a : ℂ).re := by simpa using ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb := n29_differentiableAt_b har
  have hb0 : z9_b (a : ℂ) ≠ 0 := n29_b_ne har
  have hFI : ∀ u : ℂ, ContinuousAt (fun p : ℂ × ℂ ↦ n29_FI (π / 4) p.1 p.2) ((a : ℂ), u) :=
    fun u ↦ (hdI.differentiableAt ((hUo.prod isOpen_univ).mem_nhds
      ⟨hUa a ha, mem_univ u⟩)).continuousAt
  have hcp : ContinuousAt n68_d_cp (a : ℂ) := by
    unfold n68_d_cp n21_c qOf
    fun_prop (disch := exact ha0)
  have hcpa : n68_d_cp (a : ℂ) ≠ 0 := n68_d_cp_ne _
  -- the two sides as functions of `x`
  set f : ℂ → ℂ := fun x ↦ I * qOf (x / 4) * n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x)) /
    n68_d_cp x with hf
  set F : ℂ → ℂ := fun x ↦ n29_FI (π / 4) x (1 / (2 * z9_b x)) / n68_d_cp x with hF
  have hfc : ContinuousAt f (a : ℂ) := by
    have h1 : ContinuousAt (fun x ↦ n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x))) (a : ℂ) :=
      (hFI _).comp (f := fun x ↦ (x, z9_b x + 1 / (2 * z9_b x)))
        (continuousAt_id.prodMk (hb.continuousAt.add
          (continuousAt_const.div (continuousAt_const.mul hb.continuousAt)
            (mul_ne_zero two_ne_zero hb0))))
    have h2 : ContinuousAt (fun x : ℂ ↦ I * qOf (x / 4)) (a : ℂ) := by unfold qOf; fun_prop
    exact (h2.mul h1).div hcp hcpa
  have hFc : ContinuousAt F (a : ℂ) := by
    have h1 : ContinuousAt (fun x ↦ n29_FI (π / 4) x (1 / (2 * z9_b x))) (a : ℂ) :=
      (hFI _).comp (f := fun x ↦ (x, 1 / (2 * z9_b x)))
        (continuousAt_id.prodMk (continuousAt_const.div (continuousAt_const.mul hb.continuousAt)
            (mul_ne_zero two_ne_zero hb0)))
    exact h1.div hcp hcpa
  have hgc : ContinuousAt (fun x ↦ conj (F (conj x))) (a : ℂ) :=
    Complex.continuous_conj.continuousAt.comp
      (ContinuousAt.comp_of_eq hFc Complex.continuous_conj.continuousAt (by simp))
  have key := n29_eq_of_upper (f := f) (g := fun x ↦ conj (F (conj x))) (x₀ := (a : ℂ))
    (by simp) hfc hgc (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds har]
        with x hxr hxi
      simp only [hf, hF]
      rw [n76_a_up1 hxi hxr, n76_a_up2 hxi hxr, n76_a_D_conj hxi])
  simpa [hf, hF] using key

set_option maxHeartbeats 1000000 in
-- the main term at `a = ½` and the bookkeeping of the factors (as `n68_d_B2`)
/-- **The continued `𝓑₂` on `0 ≤ arg x ≤ 60°`**: `I(1/(2b))/(c·p^{1/8}) =
(4/3)^{1/4}e^{iπ/12}e^{iCl/t}(Σ_{k<N} conj(β_k)t^k + O(|x|^N))`, `I = n29_FI (π/4) x`. -/
theorem n76_a_expB2 {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n29_FI (π / 4) x (1 / (2 * z9_b x)) / n68_d_cp x - n68_d_P 1 x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_beta N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P 1 x‖ := by
  have hpi := Real.pi_pos
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_dec ha0 ha1 n51_dh_eq n51_dh_im le_rfl zero_le_one
    (δ := π / 4) (by positivity) (by linarith) hN
  obtain ⟨D, hD0, hD⟩ := emt_exp_mul N
    (fun k ↦ n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) k)
    (l := ((-1 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
  obtain ⟨hW0, hW2⟩ := n68_d_W0_hyp
  refine ⟨3 * |C| + D * (2 * π) ^ N, min x₁ (1 / (24 * π)), lt_min hx₁ (by positivity),
    fun x hx0 harg0 harg hxx ↦ ?_⟩
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have hx24 : ‖x‖ ≤ 1 / (24 * π) := hxx.trans (min_le_right _ _)
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx24; nlinarith
  have h1 := h x hx0 (hxx.trans (min_le_left _ _)) harg0 harg
  have hu : ((0 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by
    push_cast; ring
  rw [hu] at h1
  rw [ofReal_zero] at h1
  simp only [n68_cint_zero] at h1
  have hdiv := n68_d_div (n68_d_cp_ne x) (W := cexp ((0 : ℂ) *
    Complex.log (cexp (-(2 * π * I / 3))))) (P := n68_d_P 1 x * cexp (-t / 24))
    (B := n29_FI (π / 4) x (1 / (2 * z9_b x)) / n68_d_cp x)
    (by simp) (by rw [mul_div_cancel₀ _ (n68_d_cp_ne x)]) (by
      rw [zero_mul, Complex.exp_zero, one_mul, n62_d_M6 hx0 harg0 harg, n68_d_M6 hx0 harg0 harg]
      ring) h1
  have hdiv' : ‖n29_FI (π / 4) x (1 / (2 * z9_b x)) / n68_d_cp x - n68_d_P 1 x * cexp (-t / 24) *
      ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) k * t ^ k‖ ≤
      (|C| * ‖x‖ ^ N) * ‖n68_d_P 1 x * cexp (-t / 24)‖ := by
    refine hdiv.trans ?_
    gcongr
    exact le_abs_self C
  have hT := hD t ht1
  have hl : cexp ((((-1 / 24 : ℚ) : ℂ)) * t) = cexp (-t / 24) := by congr 1; push_cast; ring
  rw [hl] at hT
  have hcoef : ∀ k, (∑ i ∈ Finset.range (k + 1), (((-1 / 24 : ℚ) : ℂ)) ^ i / (i ! : ℂ) *
      n63_g_cint N (Complex.log (cexp (-(2 * π * I / 3)))) (k - i)) =
      starRingEnd ℂ (n68_d_beta N k) := fun k ↦ by
    rw [n68_d_beta]
    have := n68_d_conj_coef (-1 / 24) (fun k W ↦ n63_g_cint N (Complex.log W) k)
      (fun k ↦ by rw [← n68_d_W0]; exact n68_e_cint_conj N k hW0 hW2) k
    simpa using this
  simp only [hcoef] at hT
  have hE : ‖cexp (-t / 24)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith)
  have hst := n68_d_step (by positivity) hdiv' hE hT
  refine hst.trans ?_
  gcongr
  rw [htn, mul_pow]
  nlinarith [pow_nonneg (norm_nonneg x) N, pow_pos (by positivity : (0 : ℝ) < 2 * π) N]

set_option maxHeartbeats 1000000 in
-- the main term at `a = ½`, the factors `−i`, `q^{−1/4}` and the bookkeeping (as `n68_d_B1`)
/-- **The continued `𝓑₁` on `0 ≤ arg x ≤ 60°`**: `i·q^{1/4}·I(b + 1/(2b))/(c·p^{1/8}) =
(4/3)^{1/4}e^{−iπ/12}e^{iCl/t}(Σ_{k<N} conj(γ_k)t^k + O(|x|^N))`, `I = n29_FI (π/4) x`. -/
theorem n76_a_expB1 {N : ℕ} (hN : 1 ≤ N) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖I * qOf (x / 4) * n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x)) / n68_d_cp x -
          n68_d_P (-1) x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_gam N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P (-1) x‖ := by
  have hpi := Real.pi_pos
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, x₁, hx₁, h⟩ := n68_s_dec ha0 ha1 n51_dh_eq n51_dh_im zero_le_one le_rfl
    (δ := π / 4) (by positivity) (by linarith) hN
  obtain ⟨D, hD0, hD⟩ := emt_exp_mul N
    (fun k ↦ n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k)
    (l := ((-7 / 24 : ℚ) : ℂ)) (by push_cast; norm_num)
  obtain ⟨hW0, hW2⟩ := n68_d_W0_hyp
  refine ⟨3 * |C| + D * (2 * π) ^ N, min x₁ (1 / (24 * π)), lt_min hx₁ (by positivity),
    fun x hx0 harg0 harg hxx ↦ ?_⟩
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  have hx24 : ‖x‖ ≤ 1 / (24 * π) := hxx.trans (min_le_right _ _)
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hx24; nlinarith
  have h1 := h x hx0 (hxx.trans (min_le_left _ _)) harg0 harg
  have hu : ((1 : ℝ) : ℂ) * z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x =
      z9_b x + 1 / (2 * z9_b x) := by
    push_cast; ring
  rw [hu] at h1
  rw [ofReal_one] at h1
  simp only [n68_cint_one, one_mul] at h1
  have hq : qOf (-x / 4) * qOf (x / 4) = 1 := by
    unfold qOf; rw [← Complex.exp_add]; ring_nf; simp
  have hκ : -I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) ≠ 0 := by
    have := n68_d_cp_ne x
    unfold n68_d_cp at this
    have hq' : qOf (-x / 4) ≠ 0 := Complex.exp_ne_zero _
    intro h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact I_ne_zero (neg_eq_zero.1 h0)
        · exact this (by rw [h0, zero_mul])
      · exact hq' h0
    · exact this (by rw [h0, mul_zero])
  have hWn : ‖cexp (Complex.log (cexp (-(2 * π * I / 3))))‖ = 1 := by
    rw [Complex.exp_log (Complex.exp_ne_zero _), Complex.norm_exp]
    simp
  have hdiv := n68_d_div hκ (W := cexp (Complex.log (cexp (-(2 * π * I / 3)))))
    (B := I * qOf (x / 4) * n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x)) / n68_d_cp x)
    (P := n68_d_P (-1) x * cexp (-(7 * t) / 24)) hWn (by
      have hcp := n68_d_cp_ne x
      unfold n68_d_cp at hcp ⊢
      rw [eq_comm, mul_div_assoc', div_eq_iff hcp]
      linear_combination (n21_c x * qOf (-1 / x / 16) *
          n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x))) * hq -
        (n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) * qOf (x / 4) *
          n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x))) * I_sq) (by
      rw [Complex.exp_log (Complex.exp_ne_zero _), n62_d_M6 hx0 harg0 harg,
        n68_d_M6 hx0 harg0 harg, n68_d_cp, n68_d_P, n68_d_P]
      simp only [qOf, ht]
      have hI : -I = cexp (-(π * I / 2)) := by
        rw [Complex.exp_neg, show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
          exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [hI]
      have hE : ∀ A B : ℂ, cexp A * cexp B = cexp (A + B) := fun A B ↦ (Complex.exp_add A B).symm
      simp only [mul_assoc, mul_left_comm (cexp _), hE]
      push_cast
      ring_nf) h1
  have hdiv' : ‖I * qOf (x / 4) * n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x)) / n68_d_cp x -
      n68_d_P (-1) x * cexp (-(7 * t) / 24) * ∑ k ∈ Finset.range N,
      n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k * t ^ k‖ ≤
      (|C| * ‖x‖ ^ N) * ‖n68_d_P (-1) x * cexp (-(7 * t) / 24)‖ := by
    refine hdiv.trans ?_
    gcongr
    exact le_abs_self C
  have hT := hD t ht1
  have hl : cexp ((((-7 / 24 : ℚ) : ℂ)) * t) = cexp (-(7 * t) / 24) := by congr 1; push_cast; ring
  rw [hl] at hT
  have hcoef : ∀ k, (∑ i ∈ Finset.range (k + 1), (((-7 / 24 : ℚ) : ℂ)) ^ i / (i ! : ℂ) *
      n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) (k - i)) =
      starRingEnd ℂ (n68_d_gam N k) := fun k ↦ by
    rw [n68_d_gam]
    have := n68_d_conj_coef (-7 / 24) (fun k W ↦ n63_g_cint1 N (Complex.log W) k)
      (fun k ↦ by rw [← n68_d_W0]; exact n68_e_cint1_conj N k hW0 hW2) k
    simpa using this
  simp only [hcoef] at hT
  have hE : ‖cexp (-(7 * t) / 24)‖ ≤ 3 := n68_d_exp_le (by
    rw [norm_div, norm_neg, norm_mul]; simp only [Complex.norm_ofNat]; linarith)
  have hst := n68_d_step (by positivity) hdiv' hE hT
  refine hst.trans ?_
  gcongr
  rw [htn, mul_pow]
  nlinarith [pow_nonneg (norm_nonneg x) N, pow_pos (by positivity : (0 : ℝ) < 2 * π) N]

lemma n76_a_P_ne (s : ℝ) (x : ℂ) : n68_d_P s x ≠ 0 := by
  unfold n68_d_P
  have : (((4 / 3 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by norm_num) _).ne'
  exact mul_ne_zero (mul_ne_zero this (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

/-- At real `x`, `conj((4/3)^{1/4}e^{iπ/12}e^{iCl/t}) = (4/3)^{1/4}e^{−iπ/12}e^{iCl/t}`. -/
lemma n76_a_conj_P (x : ℝ) : conj (n68_d_P 1 x) = n68_d_P (-1) x := by
  have hpi := Real.pi_pos
  have hr : I * (Cl2 (π / 3) : ℂ) / (-2 * π * I * x) =
      ((-(Cl2 (π / 3)) / (2 * π * x) : ℝ) : ℂ) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    push_cast
    field_simp
  have hs : conj (((1 : ℝ) : ℂ) * (π * I / 12)) = ((-1 : ℝ) : ℂ) * (π * I / 12) := by
    simp only [map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]
    push_cast
    ring
  unfold n68_d_P
  rw [hr, map_mul, map_mul, conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj, conj_ofReal, hs]

/-- **The four-fold symmetry** `conj(γ_k) = (−1)^k·β_k`, i.e. `γ_k = (−1)^k·conj(β_k)` (`k < N`). -/
theorem n76_a_sym {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k < N) :
    starRingEnd ℂ (n68_d_gam N k) = (-1) ^ k * n68_d_beta N k := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, x₁, hx₁, h₁⟩ := n76_a_expB1 hN
  obtain ⟨C₂, x₂, hx₂, h₂⟩ := n76_a_expB2 hN
  have hu : (-2 * π * I : ℂ) ≠ 0 := by simp [hpi.ne']
  have hreal : ∀ x : ℝ, 0 < x → (x : ℂ) ≠ 0 ∧ 0 ≤ arg (x : ℂ) ∧ arg (x : ℂ) ≤ π / 3 ∧
      ‖(x : ℂ)‖ = x := fun x hx ↦ by
    refine ⟨by exact_mod_cast hx.ne', by rw [Complex.arg_ofReal_of_nonneg hx.le], ?_,
      by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]⟩
    rw [Complex.arg_ofReal_of_nonneg hx.le]; positivity
  refine apu_coeff_eq (F := fun x : ℝ ↦ (I * qOf ((x : ℂ) / 4) *
      n29_FI (π / 4) x (z9_b x + 1 / (2 * z9_b x)) / n68_d_cp x) / n68_d_P (-1) x)
    (d := fun k ↦ starRingEnd ℂ (n68_d_gam N k)) (e := fun k ↦ (-1) ^ k * n68_d_beta N k)
    le_rfl le_rfl hu (C := C₁) (C' := C₂) hx₁ hx₂ ?_ ?_ k hk
  · intro x hx hxx
    obtain ⟨hx0, ha0, ha1, hn⟩ := hreal x hx
    have h := h₁ x hx0 ha0 ha1 (by rw [hn]; exact hxx)
    rw [hn] at h
    have hP := n76_a_P_ne (-1) (x : ℂ)
    rw [show ∀ A S : ℂ, A / n68_d_P (-1) x - S = (A - n68_d_P (-1) x * S) / n68_d_P (-1) x from
      fun A S ↦ by field_simp, norm_div, div_le_iff₀ (norm_pos_iff.2 hP)]
    exact h
  · intro x hx hxx
    obtain ⟨hx0, ha0, ha1, hn⟩ := hreal x hx
    have h := h₂ x hx0 ha0 ha1 (by rw [hn]; exact hxx)
    rw [hn] at h
    have hP := n76_a_P_ne (-1) (x : ℂ)
    have hPn : ‖n68_d_P (-1) (x : ℂ)‖ = ‖n68_d_P 1 (x : ℂ)‖ := by
      rw [← n76_a_conj_P, Complex.norm_conj]
    have hs : starRingEnd ℂ (∑ k ∈ Finset.range N,
        starRingEnd ℂ (n68_d_beta N k) * (-2 * π * I * (x : ℂ)) ^ k) =
        ∑ k ∈ Finset.range N, (-1) ^ k * n68_d_beta N k * (-2 * π * I * (x : ℂ)) ^ k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, conj_conj, map_pow]
      have : starRingEnd ℂ (-2 * π * I * (x : ℂ)) = -(-2 * π * I * (x : ℂ)) := by
        simp only [map_mul, map_neg, map_ofNat, conj_ofReal, conj_I]; ring
      rw [this, neg_pow]
      ring
    rw [n76_a_real hx]
    have e : starRingEnd ℂ (n29_FI (π / 4) x (1 / (2 * z9_b x)) / n68_d_cp x) /
        n68_d_P (-1) x - ∑ k ∈ Finset.range N, (-1) ^ k * n68_d_beta N k *
          (-2 * π * I * (x : ℂ)) ^ k =
        starRingEnd ℂ (n29_FI (π / 4) x (1 / (2 * z9_b x)) / n68_d_cp x -
          n68_d_P 1 x * ∑ k ∈ Finset.range N, starRingEnd ℂ (n68_d_beta N k) *
            (-2 * π * I * (x : ℂ)) ^ k) / n68_d_P (-1) x := by
      rw [map_sub, map_mul, n76_a_conj_P, hs]
      field_simp
    rw [e, norm_div, Complex.norm_conj, div_le_iff₀ (norm_pos_iff.2 hP), hPn]
    exact h

/-- `γ_k = (−1)^k·conj(β_k)` for `k < N`. -/
lemma n76_a_gam {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k < N) :
    n68_d_gam N k = (-1) ^ k * starRingEnd ℂ (n68_d_beta N k) := by
  have := congrArg (starRingEnd ℂ) (n76_a_sym hN hk)
  rw [conj_conj] at this
  rw [this, map_mul, map_pow, map_neg, map_one]

/-- `β₀ = 1` and `β₁ = 1/24 + i√3/54`. -/
lemma n76_a_beta01 {N : ℕ} (hN : 2 ≤ N) :
    n68_d_beta N 0 = 1 ∧ n68_d_beta N 1 = 1 / 24 + ((Real.sqrt 3 / 54 : ℝ) : ℂ) * I := by
  obtain ⟨hW0, hW2⟩ := n68_d_W0_hyp
  have hc0 := n63_g_cint_zero (N := N) (by omega) (Complex.log (cexp (2 * π * I / 3)))
  have hc1 := (n63_g_thm271_two hN hW0 (by rw [add_comm]; exact hW2)).1
  refine ⟨by simp [n68_d_beta, hc0], ?_⟩
  rw [n68_d_beta, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, hc0, hc1, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, pow_one, Nat.factorial_one, mul_one]
  obtain ⟨hWW, -⟩ := n51_gm_half_W
  have e : cexp (-(2 * π * I * (1 / 2 : ℝ))) = -1 := by
    rw [show -(2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = -(π * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [e] at hWW
  set W := cexp (2 * π * I / 3) with hWdef
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2W : 2 * W + 1 = ((Real.sqrt 3 : ℝ) : ℂ) * I := by
    rw [hWdef, n51_gm_half_W_eq]; push_cast; ring
  have hr0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have hnum : W * (4 * W ^ 2 + 5 * W - 1) = 2 - 3 * ((Real.sqrt 3 : ℝ) : ℂ) * I := by
    have : W * (4 * W ^ 2 + 5 * W - 1) = -6 * W - 1 := by linear_combination (4 * W + 1) * hWW
    rw [this, hWdef, n51_gm_half_W_eq]; push_cast; ring
  rw [hnum, h2W]
  push_cast
  rw [div_add_div _ _ (by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero hr0 I_ne_zero))) (by norm_num),
    div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (mul_ne_zero hr0 I_ne_zero))) (by norm_num))]
  set r := ((Real.sqrt 3 : ℝ) : ℂ)
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hr3 : r ^ 3 = 3 * r := by rw [pow_succ, h3]
  have hr4 : r ^ 4 = 9 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, h3]; norm_num
  ring_nf
  have hI4 : I ^ 4 = 1 := by rw [show I ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]; norm_num
  simp only [hI3, hr3, hr4]
  ring_nf
  rw [hI4]
  ring

/-- **v248 Theorem 271 (3)**, with the four-fold symmetry. With `t = −2πix`,
`β(t) = e^{−t/24}Σ_k c_k^{int}(e^{2πi/3}; 0)t^k` (`n68_d_beta N k`, independent of `N > k`),
`β₀ = 1`, `β₁ = 1/24 + i√3/54`, and for every `N ≥ 1`:
`𝓑₄ = (4/3)^{1/4}e^{−iπ/12}e^{−iCl/t}(Σ_{k<N} β_k t^k + O(|x|^N))`,
`𝓑₃ = (4/3)^{1/4}e^{iπ/12}e^{−iCl/t}(Σ_{k<N} (−1)^k conj(β_k) t^k + O(|x|^N))` on
`0 < arg x ≤ 11°`, and
`𝓑₂ = (4/3)^{1/4}e^{iπ/12}e^{iCl/t}(Σ_{k<N} conj(β_k)t^k + O(|x|^N))`,
`𝓑₁ = (4/3)^{1/4}e^{−iπ/12}e^{iCl/t}(Σ_{k<N} (−1)^kβ_k t^k + O(|x|^N))` on `0 < arg x ≤ 60°`.

Scope: `𝓑₁, …, 𝓑₄` are `n24_B1, …, n24_B4` of v6 §2 (theta quotients, defined for `Im x > 0`, so
the real axis of the text's sectors `0 ≤ arg x` is excluded; the continued `𝓑₁`, `𝓑₂` at real
`x` are `n76_a_expB1`, `n76_a_expB2`), `Cl = Cl₂(π/3)`, the prefactors are `n68_d_P`,
`n68_d_Pm`, `O(|x|^N)` is uniform as `x → 0` in the sectors. The symmetry is proved from the
real-axis identity `𝓑₁ = conj 𝓑₂` (`n76_a_real`), obtained from a termwise identity of the double
series of v12 Theorem C instead of the text's `I_{1/2}` route. Not formalised: the printed values
of `β₂`, `β₃`.
[formalises: v248 Theorem 271 (3 except the printed values of β₂ and β₃)] -/
theorem n76_a_t271_three {N : ℕ} (hN : 1 ≤ N) :
    n68_d_beta N 0 = 1 ∧
    (2 ≤ N → n68_d_beta N 1 = 1 / 24 + ((Real.sqrt 3 / 54 : ℝ) : ℂ) * I) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ 11 * π / 180 → ‖x‖ ≤ x₁ →
      ‖n24_B4 x - n68_d_Pm (-1) x * ∑ k ∈ Finset.range N,
          n68_d_beta N k * (-2 * π * I * x) ^ k‖ ≤ C * ‖x‖ ^ N * ‖n68_d_Pm (-1) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ 11 * π / 180 → ‖x‖ ≤ x₁ →
      ‖n24_B3 x - n68_d_Pm 1 x * ∑ k ∈ Finset.range N,
          (-1) ^ k * starRingEnd ℂ (n68_d_beta N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_Pm 1 x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n24_B2 x - n68_d_P 1 x * ∑ k ∈ Finset.range N,
          starRingEnd ℂ (n68_d_beta N k) * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P 1 x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      ‖n24_B1 x - n68_d_P (-1) x * ∑ k ∈ Finset.range N,
          (-1) ^ k * n68_d_beta N k * (-2 * π * I * x) ^ k‖ ≤
        C * ‖x‖ ^ N * ‖n68_d_P (-1) x‖) := by
  have h3 : ∀ x : ℂ, ∑ k ∈ Finset.range N, (-1) ^ k * starRingEnd ℂ (n68_d_beta N k) *
      (-2 * π * I * x) ^ k = ∑ k ∈ Finset.range N, n68_d_gam N k * (-2 * π * I * x) ^ k :=
    fun x ↦ Finset.sum_congr rfl fun k hk ↦ by rw [n76_a_gam hN (Finset.mem_range.1 hk)]
  have h1 : ∀ x : ℂ, ∑ k ∈ Finset.range N, (-1) ^ k * n68_d_beta N k * (-2 * π * I * x) ^ k =
      ∑ k ∈ Finset.range N, starRingEnd ℂ (n68_d_gam N k) * (-2 * π * I * x) ^ k :=
    fun x ↦ Finset.sum_congr rfl fun k hk ↦ by rw [n76_a_sym hN (Finset.mem_range.1 hk)]
  refine ⟨?_, fun h2 ↦ (n76_a_beta01 h2).2, n68_d_B4 hN, ?_, n68_d_B2 hN, ?_⟩
  · rw [n68_d_beta, Finset.sum_range_one]
    simp [n63_g_cint_zero hN]
  · simp only [h3]; exact n68_d_B3 hN
  · simp only [h1]; exact n68_d_B1 hN

end MockTheta.N76
