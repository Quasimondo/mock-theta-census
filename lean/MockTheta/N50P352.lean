module

public import MockTheta.N45T289
public import QSeries.Modular.RogersRamanujanTheta
import Mathlib.Tactic

/-!
# v259 Lemma P352: the Rogers–Ramanujan functions at `4x` and `x + ½`

`g(τ) = e^{−2πiτ/60}G(e^{2πiτ})`, `h(τ) = e^{2πi·11τ/60}H(e^{2πiτ})` are
`QSeries.Modular.rrG`, `rrH`; the law (M) of v259 under `T: τ ↦ τ + 1` and `S: τ ↦ −1/τ` is
`rrG_add_one`, `rrH_add_one`, `rrG_S`, `rrH_S` (there `cos(π/10) = sin(2π/5) = s₂`,
`cos(3π/10) = sin(π/5) = s₁`). The map `γ: τ ↦ (τ − 1)/(2τ − 1)` is `S∘T⁻²∘S∘T⁻¹`, and
`n50_p352_gamma` computes its matrix `c₅·[[s₁, s₂e(−1/10)], [s₂e(1/10), −s₁]]`: with
`ε = e(1/20)`, `cos(π/10) = (ε + ε¹⁹)/2`, `cos(3π/10) = (ε³ + ε¹⁷)/2` and `c₅ = 2/√5 =
1/(2s₁s₂)`, each entry is a polynomial identity in `ε` modulo the cyclotomic polynomial
`Φ₂₀(ε) = ε⁸ − ε⁶ + ε⁴ − ε² + 1`.
-/

@[expose] public section

open Complex QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N50

/-- `ε = e(1/20)`. -/
def n50_p352_eps : ℂ := cexp (2 * π * I / 20)

lemma n50_p352_epow (k : ℕ) (n : ℤ) {a : ℂ} (ha : a = k / 20 + n) :
    cexp (2 * π * I * a) = n50_p352_eps ^ k := by
  rw [ha, n50_p352_eps, ← Complex.exp_nat_mul, mul_add, Complex.exp_add,
    show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]
  congr 1; ring

lemma n50_p352_phi20 :
    n50_p352_eps ^ 8 - n50_p352_eps ^ 6 + n50_p352_eps ^ 4 - n50_p352_eps ^ 2 + 1 = 0 := by
  have h10 : n50_p352_eps ^ 10 = -1 := by
    rw [← n50_p352_epow 10 0 (a := 1 / 2) (by push_cast; ring)]
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have h2 : n50_p352_eps ^ 2 + 1 ≠ 0 := by
    intro h
    have e : n50_p352_eps ^ 2 = cexp (((π / 5 : ℝ) : ℂ) * I) := by
      rw [← n50_p352_epow 2 0 (a := 1 / 10) (by push_cast; ring)]; congr 1; push_cast; ring
    have hre := congrArg Complex.re (eq_neg_of_add_eq_zero_left h)
    rw [e, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_five] at hre
    simp at hre
    linarith [Real.goldenRatio_pos, show (0 : ℝ) ≤ √5 from Real.sqrt_nonneg 5]
  have : (n50_p352_eps ^ 2 + 1) *
      (n50_p352_eps ^ 8 - n50_p352_eps ^ 6 + n50_p352_eps ^ 4 - n50_p352_eps ^ 2 + 1) = 0 := by
    linear_combination h10
  exact (mul_eq_zero.1 this).resolve_left h2

lemma n50_p352_cos1 :
    ((Real.cos (π / 10) : ℝ) : ℂ) = (n50_p352_eps + n50_p352_eps ^ 19) / 2 := by
  have a : cexp (((π / 10 : ℝ) : ℂ) * I) = n50_p352_eps := by
    rw [← pow_one n50_p352_eps, ← n50_p352_epow 1 0 (a := 1 / 20) (by push_cast; ring)]
    congr 1; push_cast; ring
  have b : cexp (-((π / 10 : ℝ) : ℂ) * I) = n50_p352_eps ^ 19 := by
    rw [← n50_p352_epow 19 (-1) (a := -1 / 20) (by push_cast; ring)]
    congr 1; push_cast; ring
  rw [Complex.ofReal_cos, Complex.cos, a, b]

lemma n50_p352_cos3 :
    ((Real.cos (3 * π / 10) : ℝ) : ℂ) = (n50_p352_eps ^ 3 + n50_p352_eps ^ 17) / 2 := by
  have a : cexp (((3 * π / 10 : ℝ) : ℂ) * I) = n50_p352_eps ^ 3 := by
    rw [← n50_p352_epow 3 0 (a := 3 / 20) (by push_cast; ring)]
    congr 1; push_cast; ring
  have b : cexp (-((3 * π / 10 : ℝ) : ℂ) * I) = n50_p352_eps ^ 17 := by
    rw [← n50_p352_epow 17 (-1) (a := -3 / 20) (by push_cast; ring)]
    congr 1; push_cast; ring
  rw [Complex.ofReal_cos, Complex.cos, a, b]

lemma n50_p352_cos1_sin : Real.cos (π / 10) = Real.sin (2 * π / 5) := by
  rw [show π / 10 = π / 2 - 2 * π / 5 by ring, Real.cos_pi_div_two_sub]

lemma n50_p352_cos3_sin : Real.cos (3 * π / 10) = Real.sin (π / 5) := by
  rw [show 3 * π / 10 = π / 2 - π / 5 by ring, Real.cos_pi_div_two_sub]

/-- `c₅·2·cos(π/10)·cos(3π/10) = 1`, `c₅ = 2/√5`. -/
lemma n50_p352_c :
    2 / ((√5 : ℝ) : ℂ) * (2 * ((Real.cos (π / 10) : ℝ) : ℂ) *
      ((Real.cos (3 * π / 10) : ℝ) : ℂ)) = 1 := by
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  have hm : ((Real.cos (π / 10) : ℝ) : ℂ) * ((Real.cos (3 * π / 10) : ℝ) : ℂ) =
      ((√5 : ℝ) : ℂ) / 4 := by
    rw [n50_p352_cos1_sin, n50_p352_cos3_sin, mul_comm]
    exact_mod_cast N45.n45_sin_mul
  rw [show 2 * ((Real.cos (π / 10) : ℝ) : ℂ) * ((Real.cos (3 * π / 10) : ℝ) : ℂ) =
    2 * (((Real.cos (π / 10) : ℝ) : ℂ) * ((Real.cos (3 * π / 10) : ℝ) : ℂ)) by ring, hm]
  field_simp
  ring

lemma n50_p352_im_sub {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ - 1).im := by simpa using hτ

/-- `g(τ − 1) = e(1/60)·g(τ)`, `h(τ − 1) = e(−11/60)·h(τ)`. -/
lemma n50_p352_T1 (τ : ℂ) : rrG (τ - 1) = cexp (2 * π * I * (1 / 60)) * rrG τ ∧
    rrH (τ - 1) = cexp (2 * π * I * (-11 / 60)) * rrH τ := by
  have hg := rrG_add_one (τ - 1)
  have hh := rrH_add_one (τ - 1)
  rw [sub_add_cancel] at hg hh
  constructor
  · rw [hg, ← mul_assoc, ← Complex.exp_add, show 2 * π * I * (1 / 60) + -(2 * π * I / 60) = 0 by
      ring, Complex.exp_zero, one_mul]
  · rw [hh, ← mul_assoc, ← Complex.exp_add,
      show 2 * π * I * (-11 / 60) + 2 * π * I * 11 / 60 = 0 by ring, Complex.exp_zero, one_mul]

/-- `g(τ − 2) = e(1/30)·g(τ)`, `h(τ − 2) = e(−11/30)·h(τ)`. -/
lemma n50_p352_T2 (τ : ℂ) : rrG (τ - 2) = cexp (2 * π * I * (1 / 30)) * rrG τ ∧
    rrH (τ - 2) = cexp (2 * π * I * (-11 / 30)) * rrH τ := by
  obtain ⟨g1, h1⟩ := n50_p352_T1 τ
  obtain ⟨g2, h2⟩ := n50_p352_T1 (τ - 1)
  rw [show τ - 1 - 1 = τ - 2 by ring] at g2 h2
  constructor
  · rw [g2, g1, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  · rw [h2, h1, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- The four polynomial identities behind the entries of `γ`. -/
lemma n50_p352_alg {e C1 C3 c : ℂ} (hΦ : e ^ 8 - e ^ 6 + e ^ 4 - e ^ 2 + 1 = 0)
    (h1 : C1 = (e + e ^ 19) / 2) (h3 : C3 = (e ^ 3 + e ^ 17) / 2)
    (hc : c * (2 * C1 * C3) = 1) :
    c ^ 2 * (C1 ^ 2 * e + C3 ^ 2 * e ^ 13) = c * C3 ∧
    c ^ 2 * C1 * C3 * (e ^ 17 - e ^ 9) = c * C1 * e ^ 18 ∧
    c ^ 2 * C1 * C3 * (e - e ^ 13) = c * C1 * e ^ 2 ∧
    c ^ 2 * (C3 ^ 2 * e ^ 17 + C1 ^ 2 * e ^ 9) = -(c * C3) := by
  have hP1 : C1 ^ 2 * e + C3 ^ 2 * e ^ 13 - 2 * C1 * C3 ^ 2 = 0 := by
    rw [h1, h3]
    linear_combination (-e ^ 45 / 4 - e ^ 43 / 4 + e ^ 39 / 4 + e ^ 37 / 4 + e ^ 35 / 4 +
      e ^ 33 / 4 - e ^ 31 / 4 - e ^ 29 / 2 - e ^ 27 / 2 + e ^ 23 / 4 + e ^ 21 / 4 + e ^ 19 / 2 +
      e ^ 17 / 4 - e ^ 15 / 4 - e ^ 13 / 4 - e ^ 9 / 4 - e ^ 7 / 4 + e ^ 5 / 4 + e ^ 3 / 4) * hΦ
  have hP2 : (e ^ 17 - e ^ 9) / 2 - C1 * e ^ 18 = 0 := by
    rw [h1]
    linear_combination (-e ^ 29 / 2 - e ^ 27 / 2 + e ^ 19 / 2 + e ^ 17 / 2 - e ^ 11 / 2 -
      e ^ 9 / 2) * hΦ
  have hP3 : (e - e ^ 13) / 2 - C1 * e ^ 2 = 0 := by
    rw [h1]
    linear_combination (-e ^ 13 / 2 - e ^ 11 / 2 - e ^ 5 / 2 + e / 2) * hΦ
  have hP4 : C3 ^ 2 * e ^ 17 + C1 ^ 2 * e ^ 9 + 2 * C1 * C3 ^ 2 = 0 := by
    rw [h1, h3]
    linear_combination (e ^ 45 / 4 + e ^ 43 / 2 + e ^ 41 / 4 + e ^ 39 / 4 + e ^ 37 / 4 -
      e ^ 35 / 4 - e ^ 33 / 2 + e ^ 31 / 4 + 3 * e ^ 29 / 4 + e ^ 27 / 2 + e ^ 25 / 2 +
      e ^ 23 / 2 + e ^ 21 / 4 - e ^ 19 / 4 - e ^ 17 / 4 + e ^ 13 / 4 + e ^ 11 / 4 + e ^ 9 / 4 +
      e ^ 7 / 4) * hΦ
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c ^ 2 * hP1 + c * C3 * hc
  · linear_combination c * hP2 + c * (e ^ 17 - e ^ 9) / 2 * hc
  · linear_combination c * hP3 + c * (e - e ^ 13) / 2 * hc
  · linear_combination c ^ 2 * hP4 - c * C3 * hc

/-- The matrix of `γ: τ ↦ (τ − 1)/(2τ − 1) = S∘T⁻²∘S∘T⁻¹` on `(g, h)`, in the variables
`cos(π/10)`, `cos(3π/10)`, `ε = e(1/20)`. -/
theorem n50_p352_gamma {τ : ℂ} (hτ : 0 < τ.im) :
    rrG ((τ - 1) / (2 * τ - 1)) = 2 / ((√5 : ℝ) : ℂ) *
      (((Real.cos (3 * π / 10) : ℝ) : ℂ) * rrG τ +
        ((Real.cos (π / 10) : ℝ) : ℂ) * n50_p352_eps ^ 18 * rrH τ) ∧
    rrH ((τ - 1) / (2 * τ - 1)) = 2 / ((√5 : ℝ) : ℂ) *
      (((Real.cos (π / 10) : ℝ) : ℂ) * n50_p352_eps ^ 2 * rrG τ -
        ((Real.cos (3 * π / 10) : ℝ) : ℂ) * rrH τ) := by
  set t₁ := τ - 1 with ht₁
  have h1 : 0 < t₁.im := n50_p352_im_sub hτ
  set t₂ := -1 / t₁ with ht₂
  have h2 : 0 < t₂.im := im_neg_one_div_pos h1
  set t₃ := t₂ - 2 with ht₃
  have h3 : 0 < t₃.im := by simpa [t₃] using h2
  have ht₁0 : t₁ ≠ 0 := fun h ↦ by rw [h] at h1; simp at h1
  have hd : 2 * τ - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hd' : 1 - 2 * τ ≠ 0 := fun h ↦ hd (by linear_combination -h)
  have ht3' : t₃ = (1 - 2 * τ) / (τ - 1) := by
    rw [ht₃, ht₂, ht₁]
    have : τ - 1 ≠ 0 := ht₁0
    field_simp
    ring
  have hγ : (τ - 1) / (2 * τ - 1) = -1 / t₃ := by
    rw [ht3', div_div_eq_mul_div, div_eq_div_iff hd hd']
    ring
  rw [hγ]
  obtain ⟨gS, hS⟩ := And.intro (rrG_S h3) (rrH_S h3)
  obtain ⟨g3, h3'⟩ := n50_p352_T2 t₂
  obtain ⟨g1, h1'⟩ := n50_p352_T1 τ
  have g2 := rrG_S h1
  have h2' := rrH_S h1
  rw [← ht₂] at g2 h2'
  rw [← ht₁] at g1 h1'
  have alg := n50_p352_alg n50_p352_phi20 n50_p352_cos1 n50_p352_cos3 n50_p352_c
  set c := 2 / ((√5 : ℝ) : ℂ)
  set C1 := ((Real.cos (π / 10) : ℝ) : ℂ) with hC1
  set C3 := ((Real.cos (3 * π / 10) : ℝ) : ℂ) with hC3
  set e := n50_p352_eps
  set A := cexp (2 * π * I * (1 / 30))
  set B := cexp (2 * π * I * (-11 / 30))
  set u := cexp (2 * π * I * (1 / 60))
  set v := cexp (2 * π * I * (-11 / 60))
  have hAu : A * u = e ^ 1 := by
    rw [← Complex.exp_add, ← n50_p352_epow 1 0 (a := 1 / 20) (by push_cast; ring)]
    congr 1; ring
  have hBu : B * u = e ^ 13 := by
    rw [← Complex.exp_add, ← n50_p352_epow 13 (-1) (a := -7 / 20) (by push_cast; ring)]
    congr 1; ring
  have hAv : A * v = e ^ 17 := by
    rw [← Complex.exp_add, ← n50_p352_epow 17 (-1) (a := -3 / 20) (by push_cast; ring)]
    congr 1; ring
  have hBv : B * v = e ^ 9 := by
    rw [← Complex.exp_add, ← n50_p352_epow 9 (-1) (a := -11 / 20) (by push_cast; ring)]
    congr 1; ring
  obtain ⟨I1, I2, I3, I4⟩ := alg
  rw [← ht₃] at g3 h3'
  constructor
  · rw [gS, g3, h3', g2, h2', g1, h1']
    linear_combination c ^ 2 * C1 ^ 2 * rrG τ * hAu + c ^ 2 * C1 * C3 * rrH τ * hAv +
      c ^ 2 * C3 ^ 2 * rrG τ * hBu - c ^ 2 * C1 * C3 * rrH τ * hBv + rrG τ * I1 + rrH τ * I2
  · rw [hS, g3, h3', g2, h2', g1, h1']
    linear_combination c ^ 2 * C3 * C1 * rrG τ * hAu + c ^ 2 * C3 ^ 2 * rrH τ * hAv -
      c ^ 2 * C1 * C3 * rrG τ * hBu + c ^ 2 * C1 ^ 2 * rrH τ * hBv + rrG τ * I3 + rrH τ * I4

/-- **v259 Lemma P352.** For `Im x > 0`, with `w = −1/(4x)`, `σ = 4x = −1/w`, `τ₁ = x + ½`,
`τ₂ = w + ½` (so that `τ₁ = (τ₂ − 1)/(2τ₂ − 1)`, the image of `τ₂` under
`γ = S∘T⁻²∘S∘T⁻¹`), `g, h = g(w), h(w)`, `g₂, h₂ = g(τ₂), h(τ₂)`:
`g(σ) = c₅(s₂g + s₁h)`, `h(σ) = c₅(s₁g − s₂h)`,
`g(τ₁) = c₅(s₁g₂ + s₂e(−1/10)h₂)`, `h(τ₁) = c₅(s₂e(1/10)g₂ − s₁h₂)`.

[formalises: v259 Lemma P352]

Scope: `g`, `h` are `QSeries.Modular.rrG`, `rrH`, `c₅ = 2/√5`, `s₁ = sin(π/5)`,
`s₂ = sin(2π/5)`, `e(t) = e^{2πit}`. The hypothesis (M) of the text is not needed: it is
proved in `QSeries/Modular/RogersRamanujanTheta.lean` (`rrG_add_one`, `rrH_add_one`, `rrG_S`,
`rrH_S`). The general form for every `τ₂` in the upper half-plane is `n50_p352_gamma`. -/
theorem n50_lemmaP352 {x : ℂ} (hx : 0 < x.im) :
    4 * x = -1 / (-1 / (4 * x)) ∧
    x + 1 / 2 = (-1 / (4 * x) + 1 / 2 - 1) / (2 * (-1 / (4 * x) + 1 / 2) - 1) ∧
    rrG (4 * x) = 2 / ((√5 : ℝ) : ℂ) * (((Real.sin (2 * π / 5) : ℝ) : ℂ) * rrG (-1 / (4 * x)) +
      ((Real.sin (π / 5) : ℝ) : ℂ) * rrH (-1 / (4 * x))) ∧
    rrH (4 * x) = 2 / ((√5 : ℝ) : ℂ) * (((Real.sin (π / 5) : ℝ) : ℂ) * rrG (-1 / (4 * x)) -
      ((Real.sin (2 * π / 5) : ℝ) : ℂ) * rrH (-1 / (4 * x))) ∧
    rrG (x + 1 / 2) = 2 / ((√5 : ℝ) : ℂ) *
      (((Real.sin (π / 5) : ℝ) : ℂ) * rrG (-1 / (4 * x) + 1 / 2) +
        ((Real.sin (2 * π / 5) : ℝ) : ℂ) * cexp (2 * π * I * (-1 / 10)) *
          rrH (-1 / (4 * x) + 1 / 2)) ∧
    rrH (x + 1 / 2) = 2 / ((√5 : ℝ) : ℂ) *
      (((Real.sin (2 * π / 5) : ℝ) : ℂ) * cexp (2 * π * I * (1 / 10)) *
          rrG (-1 / (4 * x) + 1 / 2) -
        ((Real.sin (π / 5) : ℝ) : ℂ) * rrH (-1 / (4 * x) + 1 / 2)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hw : 0 < (-1 / (4 * x)).im := im_neg_one_div_pos (by simpa using hx)
  have h2 : 0 < (-1 / (4 * x) + 1 / 2).im := by simpa using hw
  have hσ : 4 * x = -1 / (-1 / (4 * x)) := by field_simp
  have hτ : x + 1 / 2 = (-1 / (4 * x) + 1 / 2 - 1) / (2 * (-1 / (4 * x) + 1 / 2) - 1) := by
    have : 2 * (-1 / (4 * x) + 1 / 2) - 1 ≠ 0 := by
      rw [show 2 * (-1 / (4 * x) + 1 / 2) - 1 = -1 / (2 * x) by field_simp; ring]
      exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hx0)
    rw [eq_div_iff this]
    field_simp
    ring
  obtain ⟨gγ, hγ⟩ := n50_p352_gamma h2
  have e18 : n50_p352_eps ^ 18 = cexp (2 * π * I * (-1 / 10)) :=
    (n50_p352_epow 18 (-1) (by push_cast; ring)).symm
  have e2 : n50_p352_eps ^ 2 = cexp (2 * π * I * (1 / 10)) :=
    (n50_p352_epow 2 0 (by push_cast; ring)).symm
  rw [n50_p352_cos1_sin, n50_p352_cos3_sin, e18] at gγ
  rw [n50_p352_cos1_sin, n50_p352_cos3_sin, e2] at hγ
  refine ⟨hσ, hτ, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hσ, rrG_S hw, n50_p352_cos1_sin, n50_p352_cos3_sin]
  · conv_lhs => rw [hσ, rrH_S hw, n50_p352_cos1_sin, n50_p352_cos3_sin]
  · conv_lhs => rw [hτ, gγ]
  · conv_lhs => rw [hτ, hγ]

end MockTheta.N50
