module

public import MockTheta.N77AF5Pre
public import QSeries.Analytic.GevreyTail
public import QSeries.Analytic.GevreyMul
import Mathlib.Tactic

/-!
# v290 Lemma P413 (1): the uniform Gevrey-1 Laplace lemma on a descent patch (generic phase)

Setting: a good phase `E` (`n77_af2_Good`) with a critical point `x₀ ∈ (0, 2π)` at the distance
`≥ π/3` from `2πℤ` (`E′(x₀) = 0`), `𝔣(z) = E(x₀) − E(x₀ + z)` (`n77_af5_g`), a patch
`(θ, [φ₁, φ₂])` with `0 < θ < π`, `−π/2 < φ₁ ≤ φ₂ < 3π/2`, `cos(φ − θ) > 0`,
`|2θ − φ| < π/2` and `Re(e^{−iφ}𝔣(λe^{iθ})) ≥ κmin(λ², |λ|)` on `[φ₁, φ₂]`.

`n77_af5_main`: with `f(τ) = (2π)^{−1/2}τ^{−1/2}∫_{x₀+e^{iθ}ℝ}…/e^{E(x₀)/τ}` (`n77_af5_f`, the line
integral `n77_af2_LI` without `e^{τ/8}`), there are `γ̃_j`, `A, B` with
`|f(τ) − Σ_{j<K}γ̃_jτ^j| ≤ A·K!·(B|τ|)^K` for `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `φ ∈ [φ₁, φ₂]`,
`K ≥ 1`. Proof (Steps 2–5 of the text): split `∫_ℝ = ∫_{−δ}^{δ} + tail`; the tail is
`O(e^{−c/|τ|})` (`n77_af5_tail`); on `[−δ, δ]`, `𝔅_θ = Σ_{k≤K}w_kẼ_kτ^k + R` with
`|R| ≤ C(K)·K!·(c|τ|)^{K+1}` (`n77_af5_Bexp`); each `∫ a_k e^{−𝔣/τ}` is expanded by
`QSeries.Analytic.gm_main_rad` (Morse coordinate); the constant `τ^{−1/2}ω(πτ/(G₀ω²))^{1/2}` is
one number on the patch (`n77_af5_Qconst`).

`n77_af5_patch`: the same with `e^{τ/8}`, i.e. for `c₀(τ)∫…/e^{E(x₀)/τ}` itself (Cauchy product,
`QSeries.Analytic.gevrey_exp_mul`, coefficient bounds `QSeries.Analytic.gevrey_coeff_le`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.N76

/-! ### Elementary estimates -/

/-- The tail outside `[−δ, δ]` of an integrable function with a two-sided exponential bound. -/
lemma n77_af5_tail {F : ℝ → ℂ} (hF : Integrable F) {δ C a b : ℝ} (hδ : 0 ≤ δ) (hb : 0 < b)
    (hC : 0 ≤ C) (h : ∀ l : ℝ, δ ≤ |l| → ‖F l‖ ≤ C * Real.exp (-a) * Real.exp (-(b * |l|))) :
    ‖(∫ l, F l) - ∫ l in (-δ)..δ, F l‖ ≤ C * Real.exp (-a) * (2 / b) := by
  have hs : MeasurableSet (Ioc (-δ) δ) := measurableSet_Ioc
  rw [← integral_add_compl hs hF, intervalIntegral.integral_of_le (by linarith),
    add_sub_cancel_left]
  have hg : Integrable fun l : ℝ ↦ C * Real.exp (-a) * Real.exp (-(b * |l|)) :=
    (QSeries.Analytic.integrable_exp_neg_mul_abs hb).const_mul _
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc (-δ) δ)ᶜ) hg.integrableOn
    ((ae_restrict_iff' hs.compl).2 (Eventually.of_forall fun l hl ↦ by
      refine h l ?_
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hl
      rcases hl with hl | hl
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith))
  refine h1.trans ?_
  refine (setIntegral_le_integral hg (Eventually.of_forall fun l ↦ by positivity)).trans ?_
  rw [integral_const_mul, QSeries.Analytic.integral_exp_neg_mul_abs hb]

lemma n77_af5_re_div {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) (z : ℂ) :
    (z / (ρ * cexp (φ * I))).re = (cexp (-(φ * I)) * z).re / ρ := by
  rw [show z / (ρ * cexp (φ * I)) = ((1 / ρ : ℝ) : ℂ) * (cexp (-(φ * I)) * z) by
    rw [Complex.exp_neg]; push_cast; field_simp, re_ofReal_mul]
  ring

lemma n77_af5_adm {θ φ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) (h0 : -(π / 2) < φ)
    (h1 : φ < 3 * π / 2) (hc : 0 < Real.cos (φ - θ)) (h2 : |2 * θ - φ| < π / 2) :
    n77_af2_Adm φ θ := by
  refine ⟨hθ0, hθ1, abs_lt.2 ⟨?_, ?_⟩, h2⟩
  · by_contra hn
    push Not at hn
    have : Real.cos (φ - θ) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith
  · by_contra hn
    push Not at hn
    have : Real.cos (φ - θ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith)
    linarith

lemma n77_af5_min_ge {δ l : ℝ} (hδ : 0 < δ) (hl : δ ≤ |l|) :
    min δ 1 * |l| ≤ min (l ^ 2) |l| := by
  have h1 : min δ 1 ≤ δ := min_le_left _ _
  have h2 : min δ 1 ≤ 1 := min_le_right _ _
  have h3 : 0 ≤ |l| := abs_nonneg l
  refine le_min ?_ (by nlinarith)
  rw [← sq_abs]; nlinarith

lemma n77_af5_min_sq {δ l : ℝ} (hδ : 0 < δ) (hl : |l| ≤ δ) :
    l ^ 2 / max δ 1 ≤ min (l ^ 2) |l| := by
  have hm : 0 < max δ 1 := lt_max_of_lt_right one_pos
  rw [div_le_iff₀ hm]
  have h3 : 0 ≤ |l| := abs_nonneg l
  rcases le_total |l| 1 with h | h
  · rw [min_eq_left (by rw [← sq_abs]; nlinarith)]
    nlinarith [le_max_right δ 1, sq_nonneg l]
  · rw [min_eq_right (by rw [← sq_abs]; nlinarith), ← sq_abs]
    nlinarith [le_max_left δ 1]

/-- The decomposition of the near integral. -/
lemma n77_af5_near {Fn : ℝ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hFn : IntervalIntegrable Fn MeasureTheory.volume (-δ) δ) (K : ℕ) (u : ℕ → ℝ → ℂ)
    (cf : ℕ → ℂ) (R : ℝ → ℂ) (hu : ∀ k, ContinuousOn (u k) (Icc (-δ) δ))
    (heq : ∀ l, Fn l = ∑ k ∈ Finset.range (K + 1), cf k * u k l + R l) :
    ∫ l in (-δ)..δ, Fn l =
      ∑ k ∈ Finset.range (K + 1), cf k * (∫ l in (-δ)..δ, u k l) + ∫ l in (-δ)..δ, R l := by
  have hui : ∀ k, IntervalIntegrable (u k) MeasureTheory.volume (-δ) δ := fun k ↦
    (hu k).intervalIntegrable_of_Icc (by linarith)
  have hS : IntervalIntegrable (fun l ↦ ∑ k ∈ Finset.range (K + 1), cf k * u k l)
      MeasureTheory.volume (-δ) δ := by
    have := IntervalIntegrable.sum (Finset.range (K + 1)) fun k _ ↦ (hui k).const_mul (cf k)
    convert this using 1
    funext l
    simp only [Finset.sum_apply]
  have hR : IntervalIntegrable R MeasureTheory.volume (-δ) δ := by
    convert hFn.sub hS using 1
    funext l
    simp only [Pi.sub_apply, heq l]; ring
  rw [intervalIntegral.integral_congr (fun l _ ↦ heq l), intervalIntegral.integral_add hS hR,
    intervalIntegral.integral_finsetSum fun k _ ↦ (hui k).const_mul (cf k)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

lemma n77_af5_le_sqrt {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : ρ ≤ √ρ :=
  (Real.le_sqrt h0 h0).2 (by nlinarith)

lemma n77_af5_T1 {CF κ δ1 δ ρ : ℝ} (hCF : 0 ≤ CF) (hκ : 0 < κ) (hδ1 : 0 < δ1) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (K : ℕ) :
    CF * Real.exp (-(κ * δ1 * δ / 2 / ρ)) * (2 / (κ * δ1 / (2 * ρ))) ≤
      CF * (4 / (κ * δ1)) * K.factorial * (2 / (κ * δ1 * δ) * ρ) ^ K * √ρ := by
  have h1 := QSeries.Analytic.exp_neg_div_le_factorial_mul_pow
    (by positivity : 0 < κ * δ1 * δ / 2) hρ K
  have hs : ρ ≤ √ρ := n77_af5_le_sqrt hρ.le hρ1
  have e1 : 2 / (κ * δ1 / (2 * ρ)) = 4 / (κ * δ1) * ρ := by field_simp; ring
  have e2 : (ρ / (κ * δ1 * δ / 2)) ^ K = (2 / (κ * δ1 * δ) * ρ) ^ K := by
    congr 1; field_simp
  rw [e1]
  calc CF * Real.exp (-(κ * δ1 * δ / 2 / ρ)) * (4 / (κ * δ1) * ρ)
      ≤ CF * (K.factorial * (ρ / (κ * δ1 * δ / 2)) ^ K) * (4 / (κ * δ1) * ρ) := by
        gcongr
    _ ≤ CF * (K.factorial * (ρ / (κ * δ1 * δ / 2)) ^ K) * (4 / (κ * δ1) * √ρ) := by gcongr
    _ = _ := by rw [e2]; ring

lemma n77_af5_T2 {δ Mamp M cl a a₀ cr ρ : ℝ} (hδ : 0 ≤ δ) (hMamp : 0 ≤ Mamp) (hM : 0 ≤ M)
    (hcl : 0 ≤ cl) (ha₀ : 0 < a₀) (ha₀a : a₀ ≤ a) (hcr : 0 < cr) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hainv : a⁻¹ ≤ ρ / cr) (K : ℕ) :
    2 * δ * (Mamp * ((3 * M + cl + ((K + 1 : ℕ) : ℝ) * M) * Real.exp (2 * cl / a) *
        (K + 1 - 1).factorial * 2 ^ (K + 1) * a⁻¹ ^ (K + 1))) ≤
      2 * δ * Mamp * ((4 * M + cl) * Real.exp (2 * cl / a₀) * (2 / cr)) * K.factorial *
        (4 / cr * ρ) ^ K * √ρ := by
  have ha : 0 < a := ha₀.trans_le ha₀a
  rw [Nat.add_sub_cancel]
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by
    have := Nat.lt_two_pow_self (n := K)
    exact_mod_cast this
  have h1 : 3 * M + cl + ((K + 1 : ℕ) : ℝ) * M ≤ (4 * M + cl) * 2 ^ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  have h3 : Real.exp (2 * cl / a) ≤ Real.exp (2 * cl / a₀) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) ha₀ ha₀a)
  have h4 : a⁻¹ ^ (K + 1) ≤ (ρ / cr) ^ (K + 1) :=
    pow_le_pow_left₀ (inv_nonneg.2 ha.le) hainv _
  have hs : ρ ≤ √ρ := n77_af5_le_sqrt hρ.le hρ1
  have e : (ρ / cr) ^ (K + 1) * 2 ^ (K + 1) * 2 ^ K = (2 / cr) * (4 / cr * ρ) ^ K * ρ := by
    rw [mul_pow, div_pow, div_pow, show (4 : ℝ) ^ K = 2 ^ K * 2 ^ K by rw [← mul_pow]; norm_num]
    field_simp
    ring
  calc 2 * δ * (Mamp * ((3 * M + cl + ((K + 1 : ℕ) : ℝ) * M) * Real.exp (2 * cl / a) *
        K.factorial * 2 ^ (K + 1) * a⁻¹ ^ (K + 1)))
      ≤ 2 * δ * (Mamp * (((4 * M + cl) * 2 ^ K) * Real.exp (2 * cl / a₀) *
        K.factorial * 2 ^ (K + 1) * (ρ / cr) ^ (K + 1))) := by gcongr
    _ = 2 * δ * Mamp * ((4 * M + cl) * Real.exp (2 * cl / a₀)) * K.factorial *
        ((ρ / cr) ^ (K + 1) * 2 ^ (K + 1) * 2 ^ K) := by ring
    _ = 2 * δ * Mamp * ((4 * M + cl) * Real.exp (2 * cl / a₀) * (2 / cr)) * K.factorial *
        (4 / cr * ρ) ^ K * ρ := by rw [e]; ring
    _ ≤ _ := by gcongr

lemma n77_af5_T3 {Cg Ma L ρ : ℝ} (hCg : 0 ≤ Cg) (hMa : 0 ≤ Ma) (hL : 0 < L) (hρ : 0 < ρ)
    (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ‖n77_af5_wt k‖ * ρ ^ k * (Cg * Ma *
        ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ)))) ≤
      Cg * Ma / √L * K.factorial * (2 * max 1 (1 / L) * ρ) ^ K * √ρ := by
  set Λ := max 1 (1 / L)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  have hΛL : 1 / L ≤ Λ := le_max_right _ _
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hterm : ∀ k ∈ Finset.range (K + 1), ‖n77_af5_wt k‖ * ρ ^ k * (Cg * Ma *
      ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ)))) ≤
      Cg * Ma / √L * K.factorial * (Λ * ρ) ^ K * √ρ := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hw := n77_af5_wt_le hkK
    have e1 : √(L / ρ) = √L / √ρ := Real.sqrt_div' L hρ.le
    have e2 : ρ ^ k * ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ))) =
        (K - k).factorial * ((1 / L) ^ (K - k) * ρ ^ K) * (√ρ / √L) := by
      rw [e1, div_pow, one_div_pow]
      have : ρ ^ K = ρ ^ k * ρ ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hkK]
      rw [this]
      field_simp
    have h3 : (1 / L) ^ (K - k) * ρ ^ K ≤ (Λ * ρ) ^ K := by
      rw [mul_pow]
      gcongr
      calc (1 / L) ^ (K - k) ≤ Λ ^ (K - k) := pow_le_pow_left₀ (by positivity) hΛL _
        _ ≤ Λ ^ K := pow_le_pow_right₀ hΛ (Nat.sub_le K k)
    calc ‖n77_af5_wt k‖ * ρ ^ k * (Cg * Ma *
          ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ))))
        = Cg * Ma * (‖n77_af5_wt k‖ * (K - k).factorial) * ((1 / L) ^ (K - k) * ρ ^ K) *
            (√ρ / √L) := by
          rw [show ‖n77_af5_wt k‖ * ρ ^ k * (Cg * Ma *
            ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ)))) = Cg * Ma * ‖n77_af5_wt k‖ *
            (ρ ^ k * ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ)))) by ring, e2]
          ring
      _ ≤ Cg * Ma * K.factorial * (Λ * ρ) ^ K * (√ρ / √L) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
  have e : (2 * Λ * ρ) ^ K = 2 ^ K * (Λ * ρ) ^ K := by rw [← mul_pow]; ring
  rw [e]
  have h0 : 0 ≤ Cg * Ma / √L * K.factorial * (Λ * ρ) ^ K * √ρ := by positivity
  calc ((K + 1 : ℕ) : ℝ) * (Cg * Ma / √L * K.factorial * (Λ * ρ) ^ K * √ρ)
      ≤ 2 ^ K * (Cg * Ma / √L * K.factorial * (Λ * ρ) ^ K * √ρ) := by gcongr
    _ = _ := by ring

/-! ### The main estimate -/

/-- `f(τ) = (2π)^{−1/2}τ^{−1/2}·∫_{x₀+e^{iθ}ℝ}…/e^{E(x₀)/τ}`. -/
def n77_af5_f (E : ℂ → ℂ) (x₀ θ : ℝ) (τ : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (n77_af2_rt τ)⁻¹ *
    (n77_af2_LI E x₀ θ τ / cexp (E x₀ / τ))

set_option maxHeartbeats 1600000 in
/-- **Uniform Gevrey-1 bounds for `f` on a patch.** -/
theorem n77_af5_main {E : ℂ → ℂ} (hE : n77_af2_Good E) {x₀ : ℝ}
    (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|) (hx0 : 0 < x₀) (hx1 : x₀ < 2 * π)
    (hd : HasDerivAt E 0 (x₀ : ℂ)) {θ φ₁ φ₂ κ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    (h12 : φ₁ ≤ φ₂) (hr1 : -(π / 2) < φ₁) (hr2 : φ₂ < 3 * π / 2)
    (hc : ∀ φ ∈ Icc φ₁ φ₂, 0 < Real.cos (φ - θ)) (h2 : ∀ φ ∈ Icc φ₁ φ₂, |2 * θ - φ| < π / 2)
    (hκ : 0 < κ)
    (hh : ∀ φ ∈ Icc φ₁ φ₂, ∀ l : ℝ, κ * min (l ^ 2) |l| ≤
      (cexp (-(φ * I)) * n77_af5_g E x₀ (l * cexp (θ * I))).re) :
    ∃ (γ : ℕ → ℂ) (A B : ℝ), 0 ≤ A ∧ 0 < B ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → φ ∈ Icc φ₁ φ₂ →
      ∀ K : ℕ, 1 ≤ K →
        ‖n77_af5_f E x₀ θ (ρ * cexp (φ * I)) -
            ∑ j ∈ Finset.range K, γ j * (ρ * cexp (φ * I)) ^ j‖ ≤
          A * K.factorial * (B * ρ) ^ K := by
  have hpi := Real.pi_gt_three
  obtain ⟨hxl, hxu⟩ := n77_af5_x_range hx hx0 hx1
  set ω := cexp (θ * I) with hω_def
  have hω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hGd, hgG⟩ := n77_af5_gG (hE.1 (π / 2)) hxl hxu hd
  set g := n77_af5_g E x₀ with hg_def
  set G := n77_af5_G E x₀ with hG_def
  have hG0re : ∀ φ ∈ Icc φ₁ φ₂, κ ≤ (cexp (-(φ * I)) * ω ^ 2 * G 0).re := fun φ hφ ↦
    n77_af5_G0_re (hGd.continuousOn.continuousAt (ball_mem_nhds _ (by norm_num))) hgG hω
      (fun l hl0 hl1 ↦ by
        have := hh φ hφ l
        rwa [min_eq_left (by rw [abs_of_pos hl0]; nlinarith)] at this)
  have hG00 : G 0 ≠ 0 := by
    intro h0
    have := hG0re φ₁ ⟨le_rfl, h12⟩
    rw [h0, mul_zero, zero_re] at this
    linarith
  obtain ⟨δ, r, Cg, hδ, hr, hrR, hδr, hCg, hgm⟩ :=
    QSeries.Analytic.gm_main_rad (R := 1 / 2) (by norm_num) hGd hG00 hgG
  obtain ⟨M, hM0, hM⟩ := n77_af5_bound hx
  have hℓ1 : 0 < π / 3 - 1 / 2 := by linarith
  set Mamp := n48_fm (π / 3 - 1 / 2) ^ (-1 / 2 : ℝ) with hMamp
  have hMamp0 : 0 ≤ Mamp := Real.rpow_nonneg (n48_fm_pos hℓ1).le _
  set Ma := Mamp * (M + 1) with hMa
  have hMa0 : 0 ≤ Ma := by positivity
  have hex : ∀ k : ℕ, ∃ d : ℕ → ℂ, ∀ (ω τ : ℂ) (κ : ℝ), ‖ω‖ = 1 → τ ≠ 0 → 0 < κ →
      (∀ l ∈ Icc (-δ) δ, κ * l ^ 2 / ‖τ‖ ≤ (g (l * ω) / τ).re) → ∀ N : ℕ,
      ‖(∫ l in (-δ)..δ, n77_af5_a x₀ k (l * ω) * cexp (-(g (l * ω) / τ)) * ω) -
          ω * (π * τ / (G 0 * ω ^ 2)) ^ (1 / 2 : ℂ) * ∑ n ∈ Finset.range N, d n * τ ^ n‖ ≤
        Cg * Ma * (N.factorial / ((κ * δ ^ 2 / ‖τ‖) ^ N * √(κ * δ ^ 2 / ‖τ‖))) := fun k ↦
    hgm (n77_af5_a x₀ k) Ma ((n77_af5_a_diff hx hxl hxu k).mono (ball_subset_ball hrR))
      (fun z hz ↦ n77_af5_a_le hx hxl hxu hM0 hM k (by
        rw [mem_ball, dist_zero_right] at hz; linarith))
  choose d hdk using hex
  -- the ray constant
  obtain ⟨cr, hcr0, hcr⟩ : ∃ cr : ℝ, 0 < cr ∧ ∀ φ ∈ Icc φ₁ φ₂, cr ≤ Real.cos (φ - θ) := by
    obtain ⟨φm, hφm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h12)
      (by fun_prop : Continuous fun φ : ℝ ↦ Real.cos (φ - θ)).continuousOn
    exact ⟨Real.cos (φm - θ), hc φm hφm, fun φ hφ ↦ hmin hφ⟩
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  set ℓ := Real.sin θ * min x₀ (2 * π - x₀) with hℓ_def
  have hℓ : 0 < ℓ := mul_pos hsθ (lt_min hx0 (by linarith))
  set a₀ := 2 * cr with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set cl := n48_fcl ℓ with hcl
  have hcl0 : 0 ≤ cl := (n48_fP268_c hℓ).1
  set CF := n48_fm ℓ ^ (-1 / 2 : ℝ) * (1 + 2 * cl / a₀ * Real.exp (2 * cl / a₀)) with hCF
  have hCF0 : 0 ≤ CF := mul_nonneg (Real.rpow_nonneg (n48_fm_pos hℓ).le _) (by positivity)
  -- the constant factor
  set q0 := (n77_af2_rt (cexp (φ₁ * I)))⁻¹ * ω *
    (π * cexp (φ₁ * I) / (G 0 * ω ^ 2)) ^ (1 / 2 : ℂ) with hq0
  have hQ := fun ρ φ (hρ : 0 < ρ) (hφ : φ ∈ Icc φ₁ φ₂) ↦ n77_af5_Qconst hω0 h12 hr1 hr2
    (fun φ hφ ↦ hκ.trans_le (hG0re φ hφ)) hρ hφ
  set c2 := ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) with hc2
  have hc2n : ‖c2‖ ≤ 1 := by
    rw [hc2, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  set γ : ℕ → ℂ := fun j ↦ c2 * q0 * ∑ k ∈ Finset.range (j + 1), n77_af5_wt k * d k (j - k)
    with hγ
  -- constants
  set κ' := κ / max δ 1 with hκ'
  have hκ'0 : 0 < κ' := div_pos hκ (lt_max_of_lt_right one_pos)
  set δ1 := min δ 1 with hδ1
  have hδ10 : 0 < δ1 := lt_min hδ one_pos
  set L := κ' * δ ^ 2 with hL
  have hL0 : 0 < L := by positivity
  set Λ := max 1 (1 / L) with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  set c1T := CF * (4 / (κ * δ1)) with hc1T
  set B1T := 2 / (κ * δ1 * δ) with hB1T
  set c2T := 2 * δ * Mamp * ((4 * M + cl) * Real.exp (2 * cl / a₀) * (2 / cr)) with hc2T
  set B2T := 4 / cr with hB2T
  set c3T := Cg * Ma / √L with hc3T
  set B3T := 2 * Λ with hB3T
  set B := max (max B1T B2T) B3T with hB
  have hB1 : B1T ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2 : B2T ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB3 : B3T ≤ B := le_max_right _ _
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB3
  refine ⟨γ, c1T + c2T + c3T, B, by positivity, hB0, fun ρ φ hρ hρ2 hφ K hK ↦ ?_⟩
  -- the point
  set τ : ℂ := ρ * cexp (φ * I) with hτ_def
  obtain ⟨-, -, hτn⟩ := n77_af5_polar (φ := φ) hρ (by linarith [hφ.1]) (by linarith [hφ.2])
  rw [← hτ_def] at hτn
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (by rw [hτn]; exact hρ)
  have hred : ∀ z : ℂ, (z / τ).re = (cexp (-(φ * I)) * z).re / ρ := n77_af5_re_div hρ φ
  have hadm := n77_af5_adm hθ0 hθ1 (by linarith [hφ.1]) (by linarith [hφ.2]) (hc φ hφ) (h2 φ hφ)
  have hU := n77_af2_U_of_Adm hρ hadm
  rw [← hτ_def] at hU
  have ha : (ω / τ).re = Real.cos (φ - θ) / ρ := n76_re_exp_div hρ φ θ
  have hapos : 0 < (ω / τ).re := by rw [ha]; exact div_pos (hc φ hφ) hρ
  have ha₀a : a₀ ≤ (ω / τ).re := by
    rw [ha, le_div_iff₀ hρ]; nlinarith [hcr φ hφ]
  have hainv : ((ω / τ).re)⁻¹ ≤ ρ / cr := by
    rw [ha, inv_div]; exact div_le_div_of_nonneg_left hρ.le hcr0 (hcr φ hφ)
  -- lower bounds of the phase
  have hgre : ∀ l : ℝ, κ * min (l ^ 2) |l| / ρ ≤ (g (l * ω) / τ).re := fun l ↦ by
    rw [hred]; exact div_le_div_of_nonneg_right (hh φ hφ l) hρ.le
  have hgsq : ∀ l ∈ Icc (-δ) δ, κ' * l ^ 2 / ‖τ‖ ≤ (g (l * ω) / τ).re := by
    intro l hl
    refine le_trans ?_ (hgre l)
    rw [hτn]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have := n77_af5_min_sq hδ (abs_le.2 ⟨hl.1, hl.2⟩)
    rw [hκ', div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this hκ.le
  -- the integrand
  set Fl : ℝ → ℂ := fun l ↦ n77_af2_F E θ τ ((x₀ : ℂ) + l * ω) * ω with hFl
  have hFli : Integrable Fl := (n77_af2_LI_diff hE hθ0 hθ1 hx0 hx1).1 τ hU
  set Fn : ℝ → ℂ := fun l ↦ Fl l / cexp (E x₀ / τ) with hFn
  have hFni : Integrable Fn := hFli.div_const _
  have hLIn : n77_af2_LI E x₀ θ τ / cexp (E x₀ / τ) = ∫ l, Fn l := by
    rw [n77_af2_LI, ← integral_div]
  have hFn_eq : ∀ l : ℝ, Fn l = n77_af5_amp ((x₀ : ℂ) + l * ω) *
      n48_fB τ θ ((x₀ : ℂ) + l * ω) * cexp (-(g (l * ω) / τ)) * ω := by
    intro l
    simp only [hFn, hFl, n77_af2_F, n77_af5_amp, hg_def, n77_af5_g]
    rw [show -((E x₀ - E (x₀ + l * ω)) / τ) = E (x₀ + l * ω) / τ - E x₀ / τ by ring,
      Complex.exp_sub]
    field_simp
  -- pointwise bound
  have hFn_le : ∀ l : ℝ, ‖Fn l‖ ≤ CF * Real.exp (-(g (l * ω) / τ).re) := by
    intro l
    obtain ⟨-, hLl, hwl⟩ := n77_af2_line_pt hθ0 hθ1 hx0 hx1 l
    have hF := n77_af2_F_le E hℓ hwl hLl ha₀0 ha₀a
    rw [← hω_def] at hF
    rw [hFn, hFl, norm_div, norm_mul, hω, mul_one, Complex.norm_exp, div_le_iff₀ (Real.exp_pos _)]
    have e : (E ((x₀ : ℂ) + l * ω) / τ).re = -(g (l * ω) / τ).re + (E x₀ / τ).re := by
      simp only [hg_def, n77_af5_g, sub_div, sub_re]; ring
    calc _ ≤ _ := hF
      _ = CF * Real.exp (-(g (l * ω) / τ).re) * Real.exp ((E x₀ / τ).re) := by
          rw [e, Real.exp_add]; simp only [hCF, hcl]; ring
  -- the tail
  have htail : ‖(∫ l, Fn l) - ∫ l in (-δ)..δ, Fn l‖ ≤
      CF * Real.exp (-(κ * δ1 * δ / 2 / ρ)) * (2 / (κ * δ1 / (2 * ρ))) := by
    refine n77_af5_tail hFni hδ.le (by positivity) hCF0 fun l hl ↦ ?_
    refine (hFn_le l).trans ?_
    rw [mul_assoc CF]
    refine mul_le_mul_of_nonneg_left ?_ hCF0
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := hgre l
    have h2 := n77_af5_min_ge hδ hl
    have h3 : κ * (δ1 * |l|) / ρ ≤ κ * min (l ^ 2) |l| / ρ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hκ.le) hρ.le
    have h4 : κ * δ1 * δ / 2 / ρ + κ * δ1 / (2 * ρ) * |l| ≤ κ * (δ1 * |l|) / ρ := by
      have hk : 0 ≤ κ * δ1 / (2 * ρ) := by positivity
      have e1 : κ * δ1 * δ / 2 / ρ + κ * δ1 / (2 * ρ) * |l| = κ * δ1 / (2 * ρ) * (δ + |l|) := by
        ring
      have e2 : κ * (δ1 * |l|) / ρ = κ * δ1 / (2 * ρ) * (2 * |l|) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith) hk
    linarith
  -- the near part
  set W := ω * (π * τ / (G 0 * ω ^ 2)) ^ (1 / 2 : ℂ) with hW
  set u : ℕ → ℝ → ℂ := fun k l ↦ n77_af5_a x₀ k (l * ω) * cexp (-(g (l * ω) / τ)) * ω with hu
  set S : ℝ → ℂ := fun l ↦ ∑ k ∈ Finset.range (K + 1),
    n77_af5_wt k * n77_af5_Et k ((x₀ : ℂ) + l * ω) * τ ^ k with hS
  set Rm : ℝ → ℂ := fun l ↦ n77_af5_amp ((x₀ : ℂ) + l * ω) *
    (n48_fB τ θ ((x₀ : ℂ) + l * ω) - S l) * cexp (-(g (l * ω) / τ)) * ω with hRm
  have heq : ∀ l, Fn l = ∑ k ∈ Finset.range (K + 1), (n77_af5_wt k * τ ^ k) * u k l + Rm l := by
    intro l
    have e : ∑ k ∈ Finset.range (K + 1), (n77_af5_wt k * τ ^ k) * u k l =
        n77_af5_amp ((x₀ : ℂ) + l * ω) * S l * cexp (-(g (l * ω) / τ)) * ω := by
      simp only [hu, hS, n77_af5_a, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e, hFn_eq l]
    simp only [hRm]; ring
  have hseg : ∀ l ∈ Icc (-δ) δ, ((l : ℂ) * ω) ∈ ball (0 : ℂ) (1 / 2) := by
    intro l hl
    rw [mem_ball, dist_zero_right, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.2 ⟨hl.1, hl.2⟩; linarith
  have hgc : ∀ z ∈ ball (0 : ℂ) (1 / 2), ContinuousAt g z := by
    intro z hz
    have h := (hE.1 (π / 2)).differentiableAt ((n76_S_open_convex.1).mem_nhds
      (n77_af5_ball_W hxl hxu hz))
    exact (continuousAt_const.sub (h.continuousAt.comp (f := fun z ↦ (x₀ : ℂ) + z)
      (by fun_prop)))
  have hucont : ∀ k, ContinuousOn (u k) (Icc (-δ) δ) := by
    intro k l hl
    have hz := hseg l hl
    have hl' : ContinuousAt (fun l : ℝ ↦ (l : ℂ) * ω) l := by fun_prop
    have ha := ((n77_af5_a_diff hx hxl hxu k).continuousOn.continuousAt
      (isOpen_ball.mem_nhds hz)).comp (f := fun l : ℝ ↦ (l : ℂ) * ω) hl'
    have hg := (hgc _ hz).comp (f := fun l : ℝ ↦ (l : ℂ) * ω) hl'
    exact ((ha.mul ((hg.div_const τ).neg.cexp)).mul continuousAt_const).continuousWithinAt
  have hnear := n77_af5_near hδ.le hFni.intervalIntegrable K u _ Rm hucont heq
  have hgmk : ∀ k, ‖(∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n‖ ≤
      Cg * Ma * ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ))) := by
    intro k
    have := hdk k ω τ κ' hω hτ0 hκ'0 hgsq (K - k)
    rwa [hτn] at this
  -- the remainder of `𝔅`
  obtain ⟨-, hcl0'⟩ := n48_fP268_c hℓ
  have hRmb : ‖∫ l in (-δ)..δ, Rm l‖ ≤ 2 * δ * (Mamp * ((3 * M + cl + ((K + 1 : ℕ) : ℝ) * M) *
      Real.exp (2 * cl / (ω / τ).re) * (K + 1 - 1).factorial * 2 ^ (K + 1) *
        ((ω / τ).re)⁻¹ ^ (K + 1))) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ) (f := Rm)
      (C := Mamp * ((3 * M + cl + ((K + 1 : ℕ) : ℝ) * M) * Real.exp (2 * cl / (ω / τ).re) *
        (K + 1 - 1).factorial * 2 ^ (K + 1) * ((ω / τ).re)⁻¹ ^ (K + 1))) (fun l hl ↦ by
      rw [uIoc_of_le (by linarith)] at hl
      have hlI : l ∈ Icc (-δ) δ := ⟨hl.1.le, hl.2⟩
      have hz := hseg l hlI
      rw [mem_ball, dist_zero_right] at hz
      obtain ⟨-, hLl, -⟩ := n77_af2_line_pt hθ0 hθ1 hx0 hx1 l
      rw [← hω_def] at hLl
      have hwb : (x₀ : ℂ) + l * ω ∈ closedBall (x₀ : ℂ) 0.54 := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
      have hB := n77_af5_Bexp hx hM0 hM hℓ hwb hLl (K := K + 1) (by omega) hapos
      rw [Nat.add_sub_cancel, n77_af5_Bsum] at hB
      have he : ‖cexp (-(g (l * ω) / τ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos]
        refine le_trans ?_ (hgsq l hlI)
        positivity
      simp only [hRm]
      rw [norm_mul, norm_mul, norm_mul, hω, mul_one]
      calc ‖n77_af5_amp ((x₀ : ℂ) + l * ω)‖ * ‖n48_fB τ θ ((x₀ : ℂ) + l * ω) - S l‖ *
            ‖cexp (-(g (l * ω) / τ))‖
          ≤ Mamp * ‖n48_fB τ θ ((x₀ : ℂ) + l * ω) - S l‖ * 1 := by
            gcongr
            exact n77_af5_amp_le hx hxl hxu hz.le
        _ ≤ _ := by rw [mul_one]; gcongr; rw [Nat.add_sub_cancel]; exact hB)
    refine h.trans (le_of_eq ?_)
    rw [show δ - -δ = 2 * δ by ring, abs_of_pos (by linarith)]
    ring
  -- assembly
  have hfS : ∑ j ∈ Finset.range K, γ j * τ ^ j = c2 * q0 *
      ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * τ ^ k *
        ∑ n ∈ Finset.range (K - k), d k n * τ ^ n := by
    have h := n77_af5_tri (fun k n ↦ n77_af5_wt k * d k n) τ K
    simp only [hγ]
    rw [show (∑ j ∈ Finset.range K, c2 * q0 * (∑ k ∈ Finset.range (j + 1),
        n77_af5_wt k * d k (j - k)) * τ ^ j) = c2 * q0 * ∑ j ∈ Finset.range K,
        (∑ k ∈ Finset.range (j + 1), n77_af5_wt k * d k (j - k)) * τ ^ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, ← h]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
  have hq : (n77_af2_rt τ)⁻¹ * W = q0 := by
    rw [hW, ← mul_assoc]; exact hQ ρ φ hρ hφ
  set Tl := (∫ l, Fn l) - ∫ l in (-δ)..δ, Fn l with hTl
  have hdiff : n77_af5_f E x₀ θ τ - ∑ j ∈ Finset.range K, γ j * τ ^ j =
      c2 * (n77_af2_rt τ)⁻¹ * (Tl + (∫ l in (-δ)..δ, Rm l) +
        ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * τ ^ k *
          ((∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n)) := by
    have hsplit : ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * τ ^ k *
        ((∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n) =
        ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * τ ^ k * (∫ l in (-δ)..δ, u k l) -
        W * ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * τ ^ k *
          ∑ n ∈ Finset.range (K - k), d k n * τ ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfS, ← hq, n77_af5_f, ← hc2, hLIn,
      show (∫ l, Fn l) = Tl + ∫ l in (-δ)..δ, Fn l by rw [hTl]; ring, hnear, hsplit]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_inv, n77_af5_rt_norm hτ0, hτn]
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hρ1 : ρ ≤ 1 := by linarith
  have hT1 := n77_af5_T1 hCF0 hκ hδ10 hδ hρ hρ1 K
  have hT2 := n77_af5_T2 hδ.le hMamp0 hM0 hcl0 ha₀0 ha₀a hcr0 hρ hρ1 hainv K
  have hT3 := n77_af5_T3 hCg hMa0 hL0 hρ K
  have hsum : ‖Tl + (∫ l in (-δ)..δ, Rm l) + ∑ k ∈ Finset.range (K + 1), n77_af5_wt k * τ ^ k *
      ((∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n)‖ ≤
      (c1T + c2T + c3T) * K.factorial * (B * ρ) ^ K * √ρ := by
    have n1 := norm_add_le (Tl + (∫ l in (-δ)..δ, Rm l)) (∑ k ∈ Finset.range (K + 1),
      n77_af5_wt k * τ ^ k *
        ((∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n))
    have n2 := norm_add_le Tl (∫ l in (-δ)..δ, Rm l)
    have n3 := norm_sum_le (Finset.range (K + 1)) fun k ↦ n77_af5_wt k * τ ^ k *
        ((∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n)
    have h3 : ∑ k ∈ Finset.range (K + 1), ‖n77_af5_wt k * τ ^ k *
        ((∫ l in (-δ)..δ, u k l) - W * ∑ n ∈ Finset.range (K - k), d k n * τ ^ n)‖ ≤
        ∑ k ∈ Finset.range (K + 1), ‖n77_af5_wt k‖ * ρ ^ k * (Cg * Ma *
          ((K - k).factorial / ((L / ρ) ^ (K - k) * √(L / ρ)))) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, hτn]
      gcongr
      exact hgmk k
    have hpow : ∀ (c b : ℝ), 0 ≤ c → 0 ≤ b → b ≤ B →
        c * K.factorial * (b * ρ) ^ K * √ρ ≤ c * K.factorial * (B * ρ) ^ K * √ρ :=
      fun c b hc hb hbB ↦ by gcongr
    have t1 := hpow c1T B1T (by positivity) (by positivity) hB1
    have t2 := hpow c2T B2T (by positivity) (by positivity) hB2
    have t3 := hpow c3T B3T (by positivity) (by positivity) hB3
    have e : (c1T + c2T + c3T) * K.factorial * (B * ρ) ^ K * √ρ =
        c1T * K.factorial * (B * ρ) ^ K * √ρ + c2T * K.factorial * (B * ρ) ^ K * √ρ +
        c3T * K.factorial * (B * ρ) ^ K * √ρ := by ring
    rw [e]
    have hT1' : ‖Tl‖ ≤ c1T * K.factorial * (B1T * ρ) ^ K * √ρ := htail.trans hT1
    have hT2' : ‖∫ l in (-δ)..δ, Rm l‖ ≤ c2T * K.factorial * (B2T * ρ) ^ K * √ρ :=
      hRmb.trans hT2
    have hT3' := h3.trans hT3
    linarith
  calc ‖c2‖ * (√ρ)⁻¹ * _ ≤ 1 * (√ρ)⁻¹ * ((c1T + c2T + c3T) * K.factorial * (B * ρ) ^ K * √ρ) := by
        gcongr
    _ = (c1T + c2T + c3T) * K.factorial * (B * ρ) ^ K := by field_simp

end MockTheta.N77
