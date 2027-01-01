module

public import MockTheta.N77AF6P414
import Mathlib.Tactic

/-!
# v290: elementary operations on uniform Gevrey-1 bounds on sectors of the cut plane

For `n77_af3_Gev φ₁ φ₂ F c` (uniform Gevrey-1 bounds on `𝒮(φ₁, φ₂; 1/2)`):

* `n77_af7_Gev_sub`: restriction to a smaller sector;
* `n77_af7_Gev_bdd`: `F` is bounded on the sector;
* `n77_af7_Gev_add`: adding a function bounded by `C·e^{−k/|τ|}` keeps the bounds;
* `n77_af7_Gev_conj`: reflection `τ ↦ conj F(τ̄)` for sectors inside `(−π/2, π/2)`;
* norms of `e^{iV/(2τ)}`, `e^{−iV/τ}`, `p = e^{−π²/τ}` in polar coordinates `τ = ρe^{iφ}`.
-/

@[expose] public section

open Complex Set
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76

lemma n77_af7_Gev_sub {a b a' b' : ℝ} {F : ℂ → ℂ} {c : ℕ → ℂ} (h : n77_af3_Gev a b F c)
    (ha : a ≤ a') (hb : b' ≤ b) : n77_af3_Gev a' b' F c := by
  obtain ⟨C, A, hC⟩ := h
  exact ⟨C, A, fun τ hτ h1 h2 h3 J hJ ↦ hC τ hτ (ha.trans h1) (h2.trans hb) h3 J hJ⟩

lemma n77_af7_Gev_bdd {a b : ℝ} {F : ℂ → ℂ} {c : ℕ → ℂ} (h : n77_af3_Gev a b F c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ n77_af2_CP, a ≤ n77_af2_phi τ → n77_af2_phi τ ≤ b → ‖τ‖ ≤ 1 / 2 →
      ‖F τ‖ ≤ M := by
  obtain ⟨C, A, hC⟩ := h
  refine ⟨‖c 0‖ + |C| * |A|, by positivity, fun τ hτ h1 h2 h3 ↦ ?_⟩
  have h := hC τ hτ h1 h2 h3 1 le_rfl
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
    Nat.factorial_one, Nat.cast_one] at h
  have e1 : C * A * ‖τ‖ ≤ |C| * |A| := by
    calc C * A * ‖τ‖ ≤ |C * A * ‖τ‖| := le_abs_self _
      _ = |C| * |A| * ‖τ‖ := by rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ ≤ |C| * |A| * 1 := by gcongr; linarith
      _ = |C| * |A| := mul_one _
  have e2 := norm_le_norm_sub_add (F τ) (c 0)
  linarith

/-- Adding an exponentially small function keeps uniform Gevrey-1 bounds. -/
lemma n77_af7_Gev_add {a b : ℝ} {F G : ℂ → ℂ} {c : ℕ → ℂ} (h : n77_af3_Gev a b F c)
    {C k : ℝ} (hk : 0 < k)
    (hG : ∀ τ ∈ n77_af2_CP, a ≤ n77_af2_phi τ → n77_af2_phi τ ≤ b → ‖τ‖ ≤ 1 / 2 →
      ‖G τ‖ ≤ C * Real.exp (-(k / ‖τ‖))) :
    n77_af3_Gev a b (fun τ ↦ F τ + G τ) c := by
  obtain ⟨C₀, A₀, hC⟩ := h
  refine ⟨|C₀| + |C|, max |A₀| (1 / k), fun τ hτ h1 h2 h3 J hJ ↦ ?_⟩
  have hρ : 0 < ‖τ‖ := (n77_af2_CP_facts hτ).2.2.1
  have hF := hC τ hτ h1 h2 h3 J hJ
  have hGt := hG τ hτ h1 h2 h3
  have hE := QSeries.Analytic.exp_neg_div_le_factorial_mul_pow hk hρ J
  set X := (J.factorial : ℝ) * ‖τ‖ ^ J with hX
  have hX0 : 0 ≤ X := by positivity
  have hA : |A₀| ^ J ≤ max |A₀| (1 / k) ^ J := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) J
  have hk' : (1 / k) ^ J ≤ max |A₀| (1 / k) ^ J :=
    pow_le_pow_left₀ (by positivity) (le_max_right _ _) J
  have t1 : C₀ * A₀ ^ J * J.factorial * ‖τ‖ ^ J ≤ |C₀| * max |A₀| (1 / k) ^ J * X := by
    calc C₀ * A₀ ^ J * J.factorial * ‖τ‖ ^ J = C₀ * A₀ ^ J * X := by rw [hX]; ring
      _ ≤ |C₀ * A₀ ^ J| * X := by gcongr; exact le_abs_self _
      _ = |C₀| * |A₀| ^ J * X := by rw [abs_mul, abs_pow]
      _ ≤ _ := by gcongr
  have t2 : ‖G τ‖ ≤ |C| * max |A₀| (1 / k) ^ J * X := by
    have e : (‖τ‖ / k) ^ J = (1 / k) ^ J * ‖τ‖ ^ J := by rw [← mul_pow]; ring
    have hE' : Real.exp (-(k / ‖τ‖)) ≤ (1 / k) ^ J * X := by
      rw [hX]; nlinarith [hE, e]
    calc ‖G τ‖ ≤ C * Real.exp (-(k / ‖τ‖)) := hGt
      _ ≤ |C| * Real.exp (-(k / ‖τ‖)) := by gcongr; exact le_abs_self _
      _ ≤ |C| * ((1 / k) ^ J * X) := by gcongr
      _ ≤ |C| * (max |A₀| (1 / k) ^ J * X) := by gcongr
      _ = _ := by ring
  have e : F τ + G τ - ∑ j ∈ Finset.range J, c j * τ ^ j =
      (F τ - ∑ j ∈ Finset.range J, c j * τ ^ j) + G τ := by ring
  rw [e]
  calc _ ≤ ‖F τ - ∑ j ∈ Finset.range J, c j * τ ^ j‖ + ‖G τ‖ := norm_add_le _ _
    _ ≤ |C₀| * max |A₀| (1 / k) ^ J * X + |C| * max |A₀| (1 / k) ^ J * X := by linarith
    _ = _ := by rw [hX]; ring

lemma n77_af7_conj_polar {ρ φ : ℝ} :
    conj ((ρ : ℂ) * cexp (φ * I)) = (ρ : ℂ) * cexp (((-φ : ℝ) : ℂ) * I) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

/-- Reflection of uniform Gevrey-1 bounds: `τ ↦ conj F(τ̄)` on the reflected sector. -/
lemma n77_af7_Gev_conj {a b : ℝ} {F : ℂ → ℂ} {c : ℕ → ℂ} (ha : -(π / 2) < a) (hb : b < π / 2)
    (h : n77_af3_Gev a b F c) :
    n77_af3_Gev (-b) (-a) (fun τ ↦ conj (F (conj τ))) (fun j ↦ conj (c j)) := by
  obtain ⟨C, A, hC⟩ := h
  refine ⟨C, A, fun τ hτ h1 h2 h3 J hJ ↦ ?_⟩
  obtain ⟨-, -, hρ, he⟩ := n77_af2_CP_facts hτ
  set φ := n77_af2_phi τ
  have hpi := Real.pi_pos
  obtain ⟨k1, k2, k3⟩ := n77_af5_polar (φ := -φ) hρ (by linarith) (by linarith)
  have hc : conj τ = (‖τ‖ : ℂ) * cexp (((-φ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [he]
    exact n77_af7_conj_polar
  rw [← hc] at k1 k2 k3
  have hb' := hC (conj τ) k1 (by rw [k2]; linarith) (by rw [k2]; linarith) (by rw [k3]; exact h3)
    J hJ
  rw [k3] at hb'
  have e : conj (F (conj τ)) - ∑ j ∈ Finset.range J, conj (c j) * τ ^ j =
      conj (F (conj τ) - ∑ j ∈ Finset.range J, c j * (conj τ) ^ j) := by
    rw [map_sub, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow, Complex.conj_conj]
  rw [e, Complex.norm_conj]
  exact hb'

/-! ### Norms in polar coordinates -/

lemma n77_af7_re_I (φ x : ℝ) : (cexp (-(φ * I)) * (I * x)).re = x * Real.sin φ := by
  rw [show cexp (-(φ * I)) = cexp (((-φ : ℝ) : ℂ) * I) by push_cast; ring_nf]
  simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, I_re, I_im, ofReal_re,
    ofReal_im, Real.sin_neg, mul_im]
  ring

lemma n77_af7_re_R (φ x : ℝ) : (cexp (-(φ * I)) * x).re = x * Real.cos φ := by
  rw [show cexp (-(φ * I)) = cexp (((-φ : ℝ) : ℂ) * I) by push_cast; ring_nf]
  simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im,
    Real.cos_neg]
  ring

/-- `τ = ρe^{iφ}` in the cut plane: `Re τ`, `|e^{iV/(2τ)}|`, `|e^{−iV/τ}|`, `|p|`. -/
lemma n77_af7_norms {τ : ℂ} (hτ : τ ∈ n77_af2_CP) :
    τ.re = ‖τ‖ * Real.cos (n77_af2_phi τ) ∧
    ‖cexp (I * Vcl / (2 * τ))‖ = Real.exp (Vcl * Real.sin (n77_af2_phi τ) / (2 * ‖τ‖)) ∧
    ‖cexp (-(I * Vcl) / τ)‖ = Real.exp (-(Vcl * Real.sin (n77_af2_phi τ) / ‖τ‖)) ∧
    ‖n76_p τ‖ = Real.exp (-(π ^ 2 * Real.cos (n77_af2_phi τ) / ‖τ‖)) := by
  obtain ⟨-, -, hρ, he⟩ := n77_af2_CP_facts hτ
  set φ := n77_af2_phi τ
  set ρ := ‖τ‖
  have hr : ∀ z : ℂ, (z / τ).re = (cexp (-(φ * I)) * z).re / ρ := fun z ↦ by
    conv_lhs => rw [he]
    exact n77_af5_re_div hρ φ z
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [he]
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  · rw [Complex.norm_exp, show I * Vcl / (2 * τ) = (I * ((Vcl / 2 : ℝ) : ℂ)) / τ by
      push_cast; field_simp, hr, n77_af7_re_I]
    congr 1; ring
  · rw [Complex.norm_exp, show -(I * Vcl) / τ = (I * ((-Vcl : ℝ) : ℂ)) / τ by
      push_cast; ring, hr, n77_af7_re_I, neg_mul, neg_div]
  · rw [n76_iv_norm_p_eq, show (π : ℂ) ^ 2 / τ = ((π ^ 2 : ℝ) : ℂ) / τ by push_cast; ring, hr,
      n77_af7_re_R]

end MockTheta.N77
