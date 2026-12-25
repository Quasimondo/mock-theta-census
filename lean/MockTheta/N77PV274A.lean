module

public import MockTheta.N77NThm19
import Mathlib.Tactic

/-!
# v274: modular growth at a rational cusp; Lemma P370 (i)

* `n77_pp_MGat α f`: modular growth at the cusp `α` (v28 §1, v274 §0): modular growth at `0`
  (`N67.n67_c_modGrowth`) of `X ↦ f(α + X)`.
* `n77_pp_cusp_rel`: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `c ≠ 0` and `τ′ = (−1/(cX) − d)/c`:
  `γτ′ = a/c + X`, `cτ′ + d = −1/(cX)`, `Im τ′ = Im(−1/X)/c²`.
* `n77_pp_mg_of_cuspGrowth`: a function continuous on the upper half-plane with at most linear
  exponential growth at every cusp (condition (2) of v274 §1) has modular growth at every rational
  cusp, with an exponent `D` independent of `ε` (the first step of the proof of Theorem 305 (a)).
* `n77_pp_HolMF`: the properties of a component `g` of a holomorphic modular form of weight `r`
  in an eigenbasis of `ρ(T^h)` used in v274: holomorphic on `ℍ`, `g(τ + h) = e^{2πiκ} g(τ)`
  (`0 ≤ κ < 1`), and `(g|_r σ)(τ)` bounded for `Im τ ≥ y_σ`, for every `σ ∈ SL₂(ℤ)`.
* `n77_pp_const_term`: `g` has a constant term `g(∞)` (the limit at `i∞`) and
  `g⁰ = g − g(∞)` decays exponentially.
* `n77_pp_lemmaP370i` (tagged): Lemma P370 (i).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real MatrixGroups ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-- **Modular growth at the cusp `α`**: modular growth at `0` of `X ↦ f(α + X)`. -/
def n77_pp_MGat (α : ℝ) (f : ℂ → ℂ) : Prop := n67_c_modGrowth fun X ↦ f (α + X)

/-! ### Cusps -/

/-- Every rational `α` is `γ∞ = a/c` for some `γ = (a b; c d) ∈ SL₂(ℤ)` with `c ≥ 1`. -/
lemma n77_pp_exists_cusp (α : ℚ) : ∃ γ : SL(2, ℤ), 0 < (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ∧
    (α : ℂ) =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) := by
  have hcop : IsCoprime α.num (α.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast α.reduced
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨⟨!![α.num, -v; (α.den : ℤ), u], ?_⟩, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination huv
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    exact_mod_cast α.pos
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [Rat.cast_def]; push_cast; rfl

/-- The point `τ′ = γ⁻¹(a/c + X) = (−1/(cX) − d)/c`. -/
def n77_pp_tp (γ : SL(2, ℤ)) (X : ℂ) : ℂ :=
  (-1 / (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * X) - ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) /
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)

lemma n77_pp_cusp_rel (γ : SL(2, ℤ)) (hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0) {X : ℂ}
    (hX : X ≠ 0) :
    n77_nn_mob γ (n77_pp_tp γ X) =
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) + X ∧
      n77_nn_j γ (n77_pp_tp γ X) = -1 / (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * X) ∧
      (n77_pp_tp γ X).im = (-1 / X).im / (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ^ 2) := by
  set a : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ)
  set b : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)
  set c : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)
  set d : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hdet : a * d - b * c = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    simp only [a, b, c, d]; exact_mod_cast this
  have hc' : c ≠ 0 := by simp only [c]; exact_mod_cast hc
  have hj : n77_nn_j γ (n77_pp_tp γ X) = -1 / (c * X) := by
    simp only [n77_nn_j, n77_pp_tp]; field_simp; ring
  refine ⟨?_, hj, ?_⟩
  · have e : n77_nn_mob γ (n77_pp_tp γ X) =
        (a * n77_pp_tp γ X + b) / n77_nn_j γ (n77_pp_tp γ X) := rfl
    rw [e, hj]
    have hb : b = (a * d - 1) / c := by field_simp; linear_combination -hdet
    have hj0 : -1 / (c * X) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero hc' hX)
    rw [div_eq_iff hj0]
    simp only [n77_pp_tp]
    rw [hb]
    field_simp
    ring
  · set cR : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
    have hcR : c = (cR : ℂ) := by simp only [c, cR]; push_cast; rfl
    have hcR0 : cR ≠ 0 := by simp only [cR]; exact_mod_cast hc
    have e : n77_pp_tp γ X = (-1 / X) * ((1 / (cR * cR) : ℝ) : ℂ) - d / c := by
      simp only [n77_pp_tp]
      change (-1 / (c * X) - d) / c = _
      have : (cR : ℂ) ≠ 0 := by exact_mod_cast hcR0
      rw [hcR]; push_cast; field_simp
    have hd : (d / c).im = 0 := by
      rw [hcR]
      simp only [d, div_im, intCast_re, intCast_im, ofReal_im, ofReal_re, mul_zero, zero_mul,
        sub_zero, zero_div]
    rw [e, sub_im, hd, sub_zero, mul_im, ofReal_im, mul_zero, zero_add, ofReal_re]
    field_simp

/-- A function continuous on `ℍ` is bounded on a closed box in `ℍ`. -/
lemma n77_pp_box_bound {F : ℂ → ℂ} (hF : ContinuousOn F {τ | 0 < τ.im}) (a b m M : ℝ)
    (hm : 0 < m) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re - a| ≤ b → m ≤ z.im → z.im ≤ M → ‖F z‖ ≤ B := by
  set K : Set (ℝ × ℝ) := Icc (a - b) (a + b) ×ˢ Icc m M
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set e : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + p.2 * I
  have he : Continuous e := by fun_prop
  have hc : ContinuousOn (fun p ↦ F (e p)) K := by
    refine hF.comp he.continuousOn fun p hp ↦ ?_
    simp only [e, mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero,
      zero_add, mul_one]
    linarith [hp.2.1]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, fun z h1 h2 h3 ↦ ?_⟩
  have hz : (z.re, z.im) ∈ K := by
    refine ⟨⟨?_, ?_⟩, h2, h3⟩ <;> [linarith [neg_abs_le (z.re - a)];
      linarith [le_abs_self (z.re - a)]]
  have := hB _ hz
  simp only [e, Complex.re_add_im] at this
  exact this.trans (le_max_left _ _)

/-- The facts on the cone used below. -/
lemma n77_pp_cone {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {X : ℂ} (hX : X ∈ n67_c_cone ε) :
    X ≠ 0 ∧ 0 < ‖X‖ ∧ ‖X‖ ≤ 1 ∧ 0 < Real.sin ε ∧ ‖X‖ * Real.sin ε ≤ X.im ∧ X.im ≤ 1 ∧
      |X.re| ≤ 1 ∧ Real.sin ε / ‖X‖ ≤ (-1 / X).im ∧
      (-1 / X).im = Real.sin (arg X) / ‖X‖ ∧ |X.re| * Real.sin ε ≤ X.im * Real.cos ε := by
  obtain ⟨hn, h1, hs, hsa, him, hy, hy1, hinv⟩ := n67_c_cone_facts hε hε2 hX
  have hX0 : X ≠ 0 := norm_pos_iff.1 hn
  refine ⟨hX0, hn, h1, hs, hy, hy1, (abs_re_le_norm X).trans h1, ?_, hinv, ?_⟩
  · rw [hinv]; exact div_le_div_of_nonneg_right hsa hn.le
  · obtain ⟨-, ha1, ha2, -⟩ := hX
    have hre : X.re = ‖X‖ * Real.cos (arg X) := (Complex.norm_mul_cos_arg X).symm
    rw [hre, him, abs_mul, abs_of_pos hn]
    have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε2⟩
    have key : |Real.cos (arg X)| * Real.sin ε ≤ Real.sin (arg X) * Real.cos ε := by
      rcases le_total 0 (Real.cos (arg X)) with h | h
      · rw [abs_of_nonneg h]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ arg X - ε)
          (by linarith [Real.pi_pos])
        rw [Real.sin_sub] at this; linarith
      · rw [abs_of_nonpos h]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ π - ε - arg X)
          (by linarith [Real.pi_pos])
        rw [Real.sin_sub, Real.sin_pi_sub, Real.cos_pi_sub] at this; linarith
    nlinarith

/-! ### Linear exponential growth at the cusps gives modular growth -/

/-- `|(cτ′ + d)^{−k}| = (c|X|)^k`, so `|F(a/c + X)| = (c|X|)^{−k}|(F|ₖγ)(τ′)|`. -/
lemma n77_pp_slash_norm (k : ℝ) (γ : SL(2, ℤ)) (hc : 0 < (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (F : ℂ → ℂ) {X : ℂ} (hX : X ≠ 0) :
    ‖F (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) + X)‖ =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * ‖X‖) ^ (-k) *
        ‖n77_nn_slash k γ F (n77_pp_tp γ X)‖ := by
  obtain ⟨hm, hj, -⟩ := n77_pp_cusp_rel γ hc.ne' hX
  have hc' : (0 : ℝ) < ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) := by exact_mod_cast hc
  have hpos : 0 < ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * ‖X‖ := mul_pos hc' (norm_pos_iff.2 hX)
  rw [n77_nn_slash, hm, hj, norm_mul, show -(k : ℂ) = ((-k : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, norm_div, norm_neg, norm_one, norm_mul]
  have : ‖(((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ)‖ =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) := by
    rw [Complex.norm_intCast, abs_of_pos (by exact_mod_cast hc)]
  rw [this, one_div, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', one_mul]

/-- **Linear exponential growth at the cusps gives modular growth at every rational cusp**
(v274, proof of Theorem 305 (a), first step). -/
theorem n77_pp_mg_of_cuspGrowth {k : ℝ} {F : ℂ → ℂ} (hF : ContinuousOn F {τ | 0 < τ.im})
    (hg : n77_nn_cuspGrowth k F) (α : ℚ) : n77_pp_MGat α F := by
  obtain ⟨γ, hc, hα⟩ := n77_pp_exists_cusp α
  obtain ⟨C, D, y₀, hC⟩ := hg γ
  set c : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
  have hc' : 0 < c := by simp only [c]; exact_mod_cast hc
  set Y := max y₀ 1
  refine ⟨max D 0 / c ^ 2, by positivity, fun ε hε hε2 ↦ ?_⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  set m := Real.sin ε / (c ^ 2 * Y)
  have hm : 0 < m := by positivity
  obtain ⟨M, hM0, hM⟩ := n77_pp_box_bound hF (α : ℝ) 1 (m * Real.sin ε) 1 (by positivity)
  refine ⟨max M (|C| * c ^ (-k)), max k 0, fun X hX ↦ ?_⟩
  obtain ⟨hX0, hn, h1, -, hy, hy1, hre, hinv, hinv', -⟩ := n77_pp_cone hε hε2 hX
  have hE1 : 1 ≤ Real.exp (max D 0 / c ^ 2 * Real.sin (arg X) / ‖X‖) := by
    apply Real.one_le_exp
    have : 0 ≤ Real.sin (arg X) / ‖X‖ := by rw [← hinv']; exact le_trans (div_pos hs hn).le hinv
    rw [mul_div_assoc]; exact mul_nonneg (by positivity) this
  have hB1 : 1 ≤ ‖X‖ ^ (-max k 0) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn h1 (by simp)
  have hα' : ((α : ℝ) : ℂ) = (α : ℂ) := by push_cast; rfl
  simp only [hα']
  obtain ⟨-, -, htp⟩ := n77_pp_cusp_rel γ hc.ne' hX0
  rcases le_or_gt Y (n77_pp_tp γ X).im with hY | hY
  · rw [hα, n77_pp_slash_norm k γ hc F hX0]
    have hpos : 0 < (n77_pp_tp γ X).im := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hY)
    have h2 := hC _ hpos (le_trans (le_max_left _ _) hY)
    have e1 : (c * ‖X‖) ^ (-k) = c ^ (-k) * ‖X‖ ^ (-k) := Real.mul_rpow hc'.le hn.le
    have e2 : ‖X‖ ^ (-k) ≤ ‖X‖ ^ (-max k 0) :=
      Real.rpow_le_rpow_of_exponent_ge hn h1 (by simp)
    have e3 : C * Real.exp (D * (n77_pp_tp γ X).im) ≤
        |C| * Real.exp (max D 0 / c ^ 2 * Real.sin (arg X) / ‖X‖) := by
      have : max D 0 / c ^ 2 * Real.sin (arg X) / ‖X‖ = max D 0 * (n77_pp_tp γ X).im := by
        rw [htp, hinv']; simp only [c]; field_simp
      rw [this]
      gcongr
      · exact le_abs_self C
      · exact le_max_left _ _
    calc (c * ‖X‖) ^ (-k) * ‖n77_nn_slash k γ F (n77_pp_tp γ X)‖
        ≤ (c ^ (-k) * ‖X‖ ^ (-max k 0)) *
            (|C| * Real.exp (max D 0 / c ^ 2 * Real.sin (arg X) / ‖X‖)) := by
          rw [e1]; gcongr; exact h2.trans e3
      _ = (|C| * c ^ (-k)) * ‖X‖ ^ (-max k 0) *
            Real.exp (max D 0 / c ^ 2 * Real.sin (arg X) / ‖X‖) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hXm : m ≤ ‖X‖ := by
      have : Real.sin ε / (c ^ 2 * ‖X‖) < Y := by
        calc Real.sin ε / (c ^ 2 * ‖X‖) = (Real.sin ε / ‖X‖) / c ^ 2 := by field_simp
          _ ≤ (-1 / X).im / c ^ 2 := by gcongr
          _ = (n77_pp_tp γ X).im := htp.symm
          _ < Y := hY
      simp only [m]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    have hb := hM ((α : ℂ) + X) (by simpa using hre)
      (by
        have : ((α : ℂ) + X).im = X.im := by
          rw [add_im, ← hα', ofReal_im, zero_add]
        rw [this]; nlinarith [hy])
      (by simpa using hy1)
    calc ‖F ((α : ℂ) + X)‖ ≤ M := hb
      _ ≤ max M (|C| * c ^ (-k)) := le_max_left _ _
      _ ≤ max M (|C| * c ^ (-k)) * ‖X‖ ^ (-max k 0) *
            Real.exp (max D 0 / c ^ 2 * Real.sin (arg X) / ‖X‖) := by
          have h0 : 0 ≤ max M (|C| * c ^ (-k)) := le_max_of_le_left hM0
          calc max M (|C| * c ^ (-k)) = max M (|C| * c ^ (-k)) * 1 * 1 := by ring
            _ ≤ _ := by gcongr

/-! ### Components of holomorphic modular forms -/

/-- The properties of a component `g` of a holomorphic modular form of weight `r` (in an
eigenbasis of `ρ(T^h)`, `ρ` unitary) used in v274: `g` is holomorphic on `ℍ`,
`g(τ + h) = e^{2πiκ} g(τ)` with `h > 0`, `0 ≤ κ < 1`, and `g` is holomorphic at every cusp:
`(g|_r σ)(τ)` is bounded for `Im τ ≥ y_σ`, for every `σ ∈ SL₂(ℤ)`. -/
def n77_pp_HolMF (g : ℂ → ℂ) (r : ℝ) : Prop :=
  DifferentiableOn ℂ g {τ | 0 < τ.im} ∧
    (∃ h κ : ℝ, 0 < h ∧ 0 ≤ κ ∧ κ < 1 ∧
      ∀ τ : ℂ, 0 < τ.im → g (τ + h) = cexp (2 * π * I * κ) * g τ) ∧
    ∀ σ : SL(2, ℤ), ∃ M y₀ : ℝ, ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im → ‖n77_nn_slash r σ g τ‖ ≤ M

lemma n77_pp_slash_one (r : ℝ) (g : ℂ → ℂ) (τ : ℂ) : n77_nn_slash r 1 g τ = g τ := by
  simp [n77_nn_slash, n77_nn_j, n77_nn_mob]

/-- `u^B e^{−cu}` is bounded on `u > 0`. -/
lemma n77_pp_rpow_exp_le {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 < u → u ^ B * Real.exp (-(c * u)) ≤ K := by
  rcases hB.eq_or_lt with rfl | hB
  · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
    rw [Real.rpow_zero, one_mul, Real.exp_le_one_iff]; nlinarith
  refine ⟨(B / c) ^ B + 1, by positivity, fun u hu ↦ ?_⟩
  have h1 : c * u / B ≤ Real.exp (c * u / B - 1) := by
    have := Real.add_one_le_exp (c * u / B - 1); linarith
  have h2 : (c * u / B) ^ B ≤ Real.exp (c * u - B) := by
    calc (c * u / B) ^ B ≤ Real.exp (c * u / B - 1) ^ B :=
          Real.rpow_le_rpow (by positivity) h1 hB.le
      _ = Real.exp (c * u - B) := by rw [← Real.exp_mul]; congr 1; field_simp
  have h3 : u ^ B = (B / c) ^ B * (c * u / B) ^ B := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  rw [h3]
  calc (B / c) ^ B * (c * u / B) ^ B * Real.exp (-(c * u))
      ≤ (B / c) ^ B * Real.exp (c * u - B) * Real.exp (-(c * u)) := by gcongr
    _ = (B / c) ^ B * Real.exp (-B) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (B / c) ^ B * 1 := by gcongr; rw [Real.exp_le_one_iff]; linarith
    _ ≤ _ := by linarith

lemma n77_pp_ev_comap {P : ℂ → Prop} (h : ∀ᶠ z in comap im atTop, P z) :
    ∃ A : ℝ, ∀ z : ℂ, A ≤ z.im → P z := by
  rcases (atTop_basis.comap im).eventually_iff.1 h with ⟨A, -, hA⟩
  exact ⟨A, fun z hz ↦ hA hz⟩

lemma n77_pp_ev_im_pos : ∀ᶠ z : ℂ in comap im atTop, 0 < z.im :=
  (atTop_basis.comap im).eventually_iff.2 ⟨1, trivial, fun _ hz ↦ lt_of_lt_of_le one_pos hz⟩

/-- The periodic extension by `0` off `ℍ`. -/
lemma n77_pp_ext_props {G : ℂ → ℂ} {h : ℝ} (hG : DifferentiableOn ℂ G {τ | 0 < τ.im})
    (hper : ∀ τ : ℂ, 0 < τ.im → G (τ + h) = G τ) :
    Function.Periodic (fun τ ↦ if 0 < τ.im then G τ else 0) h ∧
      ∀ᶠ z in comap im atTop, DifferentiableAt ℂ (fun τ ↦ if 0 < τ.im then G τ else 0) z := by
  refine ⟨fun τ ↦ ?_, ?_⟩
  · simp only [add_im, ofReal_im, add_zero]
    split_ifs with h0
    · exact hper τ h0
    · rfl
  · filter_upwards [n77_pp_ev_im_pos] with z hz
    have hopen : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const continuous_im
    refine ((hG z hz).differentiableAt (hopen.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    change 0 < w.im at hw
    simp [hw]

lemma n77_pp_tendsto_exp_neg {c : ℝ} (hc : 0 < c) (M : ℝ) :
    Tendsto (fun z : ℂ ↦ M * Real.exp (-(c * z.im))) (comap im atTop) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ ↦ z.im) (comap im atTop) atTop := tendsto_comap
  have h2 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hc))
  simpa using h2.const_mul M

instance n77_pp_neBot : (comap im atTop).NeBot := by
  refine comap_neBot fun t ht ↦ ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 ht
  exact ⟨(a : ℂ) * I, by simpa using ha a le_rfl⟩

/-- **The constant term**: `g = g(∞) + g⁰` with `g⁰` exponentially decaying at `i∞`. -/
lemma n77_pp_decay_exists {g : ℂ → ℂ} {r : ℝ} (hg : n77_pp_HolMF g r) :
    ∃ a₀ : ℂ, ∃ C c A : ℝ, 0 < c ∧
      ∀ z : ℂ, A ≤ z.im → ‖g z - a₀‖ ≤ C * Real.exp (-(c * z.im)) := by
  obtain ⟨hd, ⟨h, κ, hh, hκ0, hκ1, hper⟩, hcusp⟩ := hg
  obtain ⟨M, y₀, hM⟩ := hcusp 1
  have hbd : ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im → ‖g τ‖ ≤ M := fun τ h1 h2 ↦ by
    simpa [n77_pp_slash_one] using hM τ h1 h2
  have hev : ∀ᶠ z : ℂ in comap im atTop, y₀ ≤ z.im :=
    (atTop_basis.comap im).eventually_iff.2 ⟨y₀, trivial, fun z hz ↦ hz⟩
  rcases hκ0.eq_or_lt with rfl | hκ
  · set f : ℂ → ℂ := fun τ ↦ if 0 < τ.im then g τ else 0
    have hper' : ∀ τ : ℂ, 0 < τ.im → g (τ + h) = g τ := fun τ hτ ↦ by rw [hper τ hτ]; simp
    obtain ⟨hP, hD⟩ := n77_pp_ext_props hd hper'
    have hB : BoundedAtFilter (comap im atTop) f := by
      refine Asymptotics.IsBigO.of_bound M ?_
      filter_upwards [n77_pp_ev_im_pos, hev] with z hz hz'
      simp only [f, hz, ite_true, Pi.one_apply, norm_one, mul_one]
      exact hbd z hz hz'
    obtain ⟨C, hC⟩ := (Function.Periodic.exp_decay_sub_of_bounded_at_inf hh hP hD hB).bound
    obtain ⟨A, hA⟩ := n77_pp_ev_comap (hC.and n77_pp_ev_im_pos)
    refine ⟨Function.Periodic.cuspFunction h f 0, C, 2 * π / h, A, by positivity, fun z hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hA z hz
    simp only [h2, ite_true, Real.norm_eq_abs, Real.abs_exp] at h1
    convert h1 using 3; ring
  · set G : ℂ → ℂ := fun τ ↦ cexp (2 * π * I * ((1 - κ : ℝ) : ℂ) * τ / h) * g τ
    have hGd : DifferentiableOn ℂ G {τ | 0 < τ.im} :=
      (by fun_prop : Differentiable ℂ fun τ : ℂ ↦
        cexp (2 * π * I * ((1 - κ : ℝ) : ℂ) * τ / h)).differentiableOn.mul hd
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hGper : ∀ τ : ℂ, 0 < τ.im → G (τ + h) = G τ := by
      intro τ hτ
      simp only [G]
      rw [hper τ hτ, ← mul_assoc, ← Complex.exp_add]
      congr 1
      have : 2 * π * I * ((1 - κ : ℝ) : ℂ) * (τ + h) / h + 2 * π * I * κ =
          2 * π * I * ((1 - κ : ℝ) : ℂ) * τ / h + 2 * π * I := by
        push_cast; field_simp; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    set f : ℂ → ℂ := fun τ ↦ if 0 < τ.im then G τ else 0
    obtain ⟨hP, hD⟩ := n77_pp_ext_props hGd hGper
    have hnG : ∀ τ : ℂ, ‖G τ‖ = Real.exp (-(2 * π * (1 - κ) * τ.im / h)) * ‖g τ‖ := fun τ ↦ by
      simp only [G, norm_mul]; rw [n77_nn_norm_cexp]
    have hZ : ZeroAtFilter (comap im atTop) f := by
      refine squeeze_zero_norm' ?_ (n77_pp_tendsto_exp_neg (c := 2 * π * (1 - κ) / h)
        (by have : 0 < 1 - κ := by linarith
            positivity) M)
      filter_upwards [n77_pp_ev_im_pos, hev] with z hz hz'
      simp only [f, hz, ite_true, hnG]
      rw [mul_comm M]
      have : 2 * π * (1 - κ) / h * z.im = 2 * π * (1 - κ) * z.im / h := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hbd z hz hz') (Real.exp_pos _).le
    obtain ⟨C, hC⟩ := (Function.Periodic.exp_decay_of_zero_at_inf hh hP hD hZ).bound
    obtain ⟨A, hA⟩ := n77_pp_ev_comap (hC.and n77_pp_ev_im_pos)
    refine ⟨0, C, 2 * π * κ / h, A, by positivity, fun z hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hA z hz
    simp only [h2, ite_true, Real.norm_eq_abs, Real.abs_exp, hnG] at h1
    rw [sub_zero]
    have hE := Real.exp_pos (-(2 * π * (1 - κ) * z.im / h))
    have : ‖g z‖ ≤ C * Real.exp (-2 * π * z.im / h) / Real.exp (-(2 * π * (1 - κ) * z.im / h)) := by
      rw [le_div_iff₀ hE, mul_comm]; exact h1
    refine this.trans (le_of_eq ?_)
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

/-- The constant term is the limit at `i∞`. -/
lemma n77_pp_decay_of_tendsto {g : ℂ → ℂ} {r : ℝ} (hg : n77_pp_HolMF g r) {a₀ : ℂ}
    (ha : Tendsto g (comap im atTop) (𝓝 a₀)) :
    ∃ C c A : ℝ, 0 < c ∧ ∀ z : ℂ, A ≤ z.im → ‖g z - a₀‖ ≤ C * Real.exp (-(c * z.im)) := by
  obtain ⟨b, C, c, A, hc, hb⟩ := n77_pp_decay_exists hg
  have hb' : Tendsto g (comap im atTop) (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (n77_pp_tendsto_exp_neg hc C)
    filter_upwards [(atTop_basis.comap im).eventually_iff.2 ⟨A, trivial, fun z hz ↦ hz⟩]
      with z hz
    rw [norm_norm]; exact hb z hz
  rw [tendsto_nhds_unique ha hb']
  exact ⟨C, c, A, hc, hb⟩

/-- The constant term `g(∞)` exists. -/
lemma n77_pp_const_term {g : ℂ → ℂ} {r : ℝ} (hg : n77_pp_HolMF g r) :
    ∃ a₀ : ℂ, Tendsto g (comap im atTop) (𝓝 a₀) := by
  obtain ⟨b, C, c, A, hc, hb⟩ := n77_pp_decay_exists hg
  refine ⟨b, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (n77_pp_tendsto_exp_neg hc C)
  filter_upwards [(atTop_basis.comap im).eventually_iff.2 ⟨A, trivial, fun z hz ↦ hz⟩] with z hz
  rw [norm_norm]; exact hb z hz

lemma n77_pp_im_inv (W : ℂ) : (-1 / W).im = W.im / ‖W‖ ^ 2 := by
  rw [neg_div, neg_im, div_im, one_im, one_re, zero_mul, zero_div, zero_sub, one_mul, neg_neg,
    Complex.normSq_eq_norm_sq]

/-- **Lemma P370 (i)** (v274): let `g` be a component of a holomorphic modular form of weight
`r` (in an eigenbasis of `ρ(T^h)`), `g(∞)` its constant term, `g⁰ = g − g(∞)`, `r₊ = max(r, 0)`,
`α ∈ ℚ` and `0 < ε < π/2`. There are `C, c > 0` with
`|g⁰(w(τ, u))| ≤ C u^{−r₊} e^{−cu}` for `τ = α + X`, `X` in the cone `𝒞_ε` and `u ≥ Im X`, where
`w(τ, u) = conj(τ − 2iu)`.

Scope: `g` is `n77_pp_HolMF g r` (the properties of such a component used: holomorphic on `ℍ`,
`g(τ + h) = e^{2πiκ} g(τ)`, `(g|_r σ)(τ)` bounded for `Im τ ≥ y_σ` for every `σ ∈ SL₂(ℤ)`; the
transformation law itself is not needed); `g(∞)` is the limit `a₀` of `g` at `i∞`
(`n77_pp_const_term`: it exists); the cone is `N67.n67_c_cone ε`.

[formalises: v274 Lemma P370 (i)] -/
theorem n77_pp_lemmaP370i {g : ℂ → ℂ} {r : ℝ} (hg : n77_pp_HolMF g r) {a₀ : ℂ}
    (ha : Tendsto g (comap im atTop) (𝓝 a₀)) (α : ℚ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ X ∈ n67_c_cone ε, ∀ u : ℝ, X.im ≤ u →
      ‖g (conj (((α : ℝ) : ℂ) + X - 2 * I * u)) - a₀‖ ≤
        C * u ^ (-max r 0) * Real.exp (-(c * u)) := by
  obtain ⟨C₁, c₁, A₀, hc₁, hdec⟩ := n77_pp_decay_of_tendsto hg ha
  set A := max A₀ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  obtain ⟨γ, hγc, hα⟩ := n77_pp_exists_cusp α
  obtain ⟨M, y₁, hM⟩ := hg.2.2 γ
  set Y := max y₁ 1
  set cR : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
  have hcR : 0 < cR := by simp only [cR]; exact_mod_cast hγc
  set s := Real.sin ε
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hcos : 0 ≤ Real.cos ε := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hε2⟩).le
  set rp := max r 0
  have hrp : 0 ≤ rp := le_max_right _ _
  obtain ⟨K, hK0, hK⟩ := n77_pp_rpow_exp_le hrp (half_pos hc₁)
  set mb := s / (cR ^ 2 * Y)
  have hmb : 0 < mb := by positivity
  obtain ⟨M₂, hM₂0, hM₂⟩ := n77_pp_box_bound hg.1.continuousOn (α : ℝ) (A / s) (mb * s) A
    (by positivity)
  set K₂ := cR ^ (-r) * max 1 ((A / s) ^ (-r))
  have hK₂ : 0 ≤ K₂ := by positivity
  set L := A ^ (-rp)
  have hL : 0 < L := by positivity
  set c := c₁ / 2
  set Cf := |C₁| * K + (K₂ * |M| + (M₂ + ‖a₀‖) / L) * Real.exp (c * A) + 1
  have hCf1 : 0 ≤ (K₂ * |M| + (M₂ + ‖a₀‖) / L) * Real.exp (c * A) := by positivity
  refine ⟨Cf, c, by positivity, half_pos hc₁, fun X hX u hu ↦ ?_⟩
  obtain ⟨hX0, hn, h1, -, hy, hy1, hre, -, -, hcs⟩ := n77_pp_cone hε hε2 hX
  have hy0 : 0 < X.im := lt_of_lt_of_le (mul_pos hn hs) hy
  have hu0 : 0 < u := lt_of_lt_of_le hy0 hu
  set W : ℂ := conj X + 2 * I * u
  have hw : conj (((α : ℝ) : ℂ) + X - 2 * I * u) = ((α : ℝ) : ℂ) + W := by
    simp only [W, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have hWre : W.re = X.re := by simp [W]
  have hWim : W.im = 2 * u - X.im := by simp [W]; ring
  have hWu : u ≤ W.im := by rw [hWim]; linarith
  have hWpos : 0 < W.im := lt_of_lt_of_le hu0 hWu
  have hWs : ‖W‖ * s ≤ W.im := by
    have h2 : |X.re| * s ≤ W.im * Real.cos ε :=
      hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hcos)
    have hsq : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsc : s ^ 2 + Real.cos ε ^ 2 = 1 := Real.sin_sq_add_cos_sq ε
    have h3 : (‖W‖ * s) ^ 2 ≤ W.im ^ 2 := by
      rw [mul_pow, hsq, hWre]
      have : (|X.re| * s) ^ 2 ≤ (W.im * Real.cos ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, mul_pow, sq_abs] at this
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hWpos.le two_ne_zero).1 h3
  have hWn : W.im ≤ ‖W‖ := (le_abs_self _).trans (abs_im_le_norm W)
  have hwre : (((α : ℝ) : ℂ) + W).re = (α : ℝ) + W.re := by simp
  have hwim : (((α : ℝ) : ℂ) + W).im = W.im := by simp
  rw [hw]
  have hpow : 0 < u ^ (-rp) := Real.rpow_pos_of_pos hu0 _
  have hE0 : 0 < Real.exp (-(c * u)) := Real.exp_pos _
  rcases le_or_gt A W.im with hAW | hAW
  · -- far from the real axis: exponential decay
    have h2 := hdec _ (by rw [hwim]; exact (le_max_left _ _).trans hAW)
    rw [hwim] at h2
    have h3 : Real.exp (-(c₁ * W.im)) ≤ Real.exp (-(c₁ * u)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h4 : Real.exp (-(c₁ * u)) ≤ K * u ^ (-rp) * Real.exp (-(c * u)) := by
      have := hK u hu0
      have e1 : u ^ (-rp) * u ^ rp = 1 := by
        rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
      have e2 : Real.exp (-(c₁ * u)) = Real.exp (-(c * u)) * Real.exp (-(c * u)) := by
        rw [← Real.exp_add]; congr 1; simp only [c]; ring
      calc Real.exp (-(c₁ * u)) = u ^ (-rp) * Real.exp (-(c * u)) *
            (u ^ rp * Real.exp (-(c₁ / 2 * u))) := by
              rw [e2, show u ^ (-rp) * Real.exp (-(c * u)) * (u ^ rp * Real.exp (-(c₁ / 2 * u))) =
                (u ^ (-rp) * u ^ rp) * Real.exp (-(c * u)) * Real.exp (-(c₁ / 2 * u)) by ring, e1,
                one_mul]
        _ ≤ u ^ (-rp) * Real.exp (-(c * u)) * K := by gcongr
        _ = _ := by ring
    calc ‖g (((α : ℝ) : ℂ) + W) - a₀‖ ≤ C₁ * Real.exp (-(c₁ * W.im)) := h2
      _ ≤ |C₁| * Real.exp (-(c₁ * W.im)) := by gcongr; exact le_abs_self _
      _ ≤ |C₁| * (K * u ^ (-rp) * Real.exp (-(c * u))) := by gcongr; exact h3.trans h4
      _ ≤ Cf * u ^ (-rp) * Real.exp (-(c * u)) := by
          have : |C₁| * K ≤ Cf := by simp only [Cf]; linarith
          calc |C₁| * (K * u ^ (-rp) * Real.exp (-(c * u)))
              = (|C₁| * K) * u ^ (-rp) * Real.exp (-(c * u)) := by ring
            _ ≤ _ := by gcongr
  · -- near the real axis: the cusp `α`
    have huA : u ≤ A := (hWu.trans hAW.le)
    have hLu : L ≤ u ^ (-rp) := Real.rpow_le_rpow_of_nonpos hu0 huA (by linarith)
    have hEE : 1 ≤ Real.exp (c * A) * Real.exp (-(c * u)) := by
      have hc0 : 0 < c := half_pos hc₁
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have hWA : ‖W‖ ≤ A / s := by rw [le_div_iff₀ hs]; linarith
    have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWpos; simp at hWpos
    have hWn0 : 0 < ‖W‖ := norm_pos_iff.2 hW0
    -- the bound by `(M₂ + ‖a₀‖)/L`-type constants suffices
    suffices hb : ‖g (((α : ℝ) : ℂ) + W) - a₀‖ ≤
        (K₂ * |M| + (M₂ + ‖a₀‖) / L) * u ^ (-rp) by
      calc ‖g (((α : ℝ) : ℂ) + W) - a₀‖ ≤ (K₂ * |M| + (M₂ + ‖a₀‖) / L) * u ^ (-rp) := hb
        _ ≤ (K₂ * |M| + (M₂ + ‖a₀‖) / L) * u ^ (-rp) *
              (Real.exp (c * A) * Real.exp (-(c * u))) := le_mul_of_one_le_right
            (by positivity) hEE
        _ = (K₂ * |M| + (M₂ + ‖a₀‖) / L) * Real.exp (c * A) * u ^ (-rp) *
              Real.exp (-(c * u)) := by ring
        _ ≤ Cf * u ^ (-rp) * Real.exp (-(c * u)) := by
            have hXC : (K₂ * |M| + (M₂ + ‖a₀‖) / L) * Real.exp (c * A) ≤ Cf := by
              simp only [Cf]; nlinarith [mul_nonneg (abs_nonneg C₁) hK0.le]
            gcongr
    have ha₀ : ‖a₀‖ ≤ ‖a₀‖ / L * u ^ (-rp) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]; gcongr
    obtain ⟨-, -, htp⟩ := n77_pp_cusp_rel γ hγc.ne' hW0
    have hαc : ((α : ℝ) : ℂ) =
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) / ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) := by
      rw [← hα]; push_cast; rfl
    have htp' : (n77_pp_tp γ W).im = W.im / (cR ^ 2 * ‖W‖ ^ 2) := by
      rw [htp, n77_pp_im_inv]; simp only [cR]; field_simp
    rcases le_or_gt Y (n77_pp_tp γ W).im with hYz | hYz
    · have hpos : 0 < (n77_pp_tp γ W).im := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hYz)
      have hg1 := hM _ hpos ((le_max_left _ _).trans hYz)
      have hnorm := n77_pp_slash_norm r γ hγc g hW0
      rw [← hαc] at hnorm
      have hWr : ‖W‖ ^ (-r) ≤ max 1 ((A / s) ^ (-r)) * u ^ (-rp) := by
        rcases le_total 0 r with hr | hr
        · have : rp = r := max_eq_left hr
          rw [this]
          calc ‖W‖ ^ (-r) ≤ u ^ (-r) := Real.rpow_le_rpow_of_nonpos hu0 (hWu.trans hWn)
                (by linarith)
            _ ≤ max 1 ((A / s) ^ (-r)) * u ^ (-r) :=
                le_mul_of_one_le_left (by positivity) (le_max_left _ _)
        · have : rp = 0 := max_eq_right hr
          rw [this, neg_zero, Real.rpow_zero, mul_one]
          exact (Real.rpow_le_rpow hWn0.le hWA (by linarith)).trans (le_max_right _ _)
      calc ‖g (((α : ℝ) : ℂ) + W) - a₀‖ ≤ ‖g (((α : ℝ) : ℂ) + W)‖ + ‖a₀‖ := norm_sub_le _ _
        _ ≤ (cR * ‖W‖) ^ (-r) * |M| + ‖a₀‖ / L * u ^ (-rp) := by
            rw [hnorm]; gcongr; exact hg1.trans (le_abs_self _)
        _ = cR ^ (-r) * ‖W‖ ^ (-r) * |M| + ‖a₀‖ / L * u ^ (-rp) := by
            rw [Real.mul_rpow hcR.le hWn0.le]
        _ ≤ cR ^ (-r) * (max 1 ((A / s) ^ (-r)) * u ^ (-rp)) * |M| +
              ‖a₀‖ / L * u ^ (-rp) := by gcongr
        _ ≤ (K₂ * |M| + (M₂ + ‖a₀‖) / L) * u ^ (-rp) := by
            have : ‖a₀‖ / L ≤ (M₂ + ‖a₀‖) / L := by gcongr; linarith
            have e : cR ^ (-r) * (max 1 ((A / s) ^ (-r)) * u ^ (-rp)) * |M| +
                ‖a₀‖ / L * u ^ (-rp) = (K₂ * |M| + ‖a₀‖ / L) * u ^ (-rp) := by
              simp only [K₂]; ring
            rw [e]; gcongr
    · have hWm : mb ≤ ‖W‖ := by
        have h5 : s / (cR ^ 2 * ‖W‖) ≤ (n77_pp_tp γ W).im := by
          rw [htp', div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_right hWs (by positivity : 0 ≤ cR ^ 2 * ‖W‖)
          calc s * (cR ^ 2 * ‖W‖ ^ 2) = ‖W‖ * s * (cR ^ 2 * ‖W‖) := by ring
            _ ≤ _ := this
        have h6 : s / (cR ^ 2 * ‖W‖) < Y := lt_of_le_of_lt h5 hYz
        simp only [mb]
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at h6
        linarith
      have hb := hM₂ (((α : ℝ) : ℂ) + W)
        (by rw [hwre, add_sub_cancel_left]; exact (abs_re_le_norm W).trans hWA)
        (by rw [hwim]; exact (mul_le_mul_of_nonneg_right hWm hs.le).trans hWs)
        (by rw [hwim]; exact hAW.le)
      calc ‖g (((α : ℝ) : ℂ) + W) - a₀‖ ≤ ‖g (((α : ℝ) : ℂ) + W)‖ + ‖a₀‖ := norm_sub_le _ _
        _ ≤ M₂ + ‖a₀‖ := by gcongr
        _ ≤ (M₂ + ‖a₀‖) / L * u ^ (-rp) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hL]; gcongr
        _ ≤ (K₂ * |M| + (M₂ + ‖a₀‖) / L) * u ^ (-rp) := by
            gcongr; linarith [mul_nonneg hK₂ (abs_nonneg M)]

end MockTheta.N77

end
