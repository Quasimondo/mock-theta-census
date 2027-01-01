module

public import MockTheta.N77TCusp
public import QSeries.Analytic.LatticeGaussBound
import Mathlib.Tactic

/-!
# Theta series over positive cones and Appell–Lerch sums divided by modular forms

The clauses "in particular" of v115 Corollary 11 and v274 Corollary 141 exclude quotients
`Θ/f` of a Hecke-type double sum, an Appell–Lerch sum or an indefinite theta series `Θ` by a
modular form `f`, and finite sums of such quotients. The text derives this from the theorems of
the literature that place `Θ` among the (mock or higher-depth) modular forms. Here the quotients
are shown to have modular growth directly, which needs no completion:

* `n77_vv_coneTheta n`: series `Σ_{ν∈ℤⁿ} w(ν)·e(X·P(ν))` with `|w| ≤ 1`, `P` a real quadratic
  polynomial whose quadratic part is `≥ ε|ν|²` where `w(ν) ≠ 0` (theta series over cones whose
  boundary rays are positive: Hecke-type double sums, indefinite theta series of any signature
  with sign kernels; characters and shifts of the lattice are absorbed in `w` and `P`);
* `n77_vv_appellLerch`: `Σ_{n∈ℤ} w(n)·e(X(an² + bn + γ))/(1 − ζ·e(X(cn + d)))`, `a > 0`,
  `|ζ| = 1`, `|cn + d|` bounded below where it is not `0` (rational `c`, `d`);
* both grow at most like `C·(Im X)^{−B}` (`n77_vv_coneTheta_poly`, `n77_vv_appellLerch_poly`;
  `QSeries.Analytic.lattice_gauss_bound`);
* `n77_vv_slash_lower`: a weakly holomorphic modular form `f ≢ 0` satisfies
  `|(f|ₖσ)(τ)| ≥ c·e^{−M·Im τ}` for large `Im τ`, at every cusp (leading term of the expansion
  at the cusp; identity theorem), so `1/f` has modular growth at the cusps `½` and `0`
  (`n77_vv_inv_mg_half`, `n77_vv_inv_mg_zero`);
* `n77_vv_not_quot_half`, `n77_vv_not_quot_zero`: a function without modular growth at the cusp
  is not `Σᵢ Hᵢ/fᵢ` with `Hᵢ` of polynomial growth and `fᵢ ≢ 0` weakly holomorphic modular forms.
-/

@[expose] public section

open Complex Filter Topology Set Matrix
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N67 MockTheta.N74 QSeries.Analytic

/-! ### The classes -/

/-- The quadratic part `Σᵢⱼ Qᵢⱼνᵢνⱼ`. -/
def n77_vv_quad {n : ℕ} (Q : Fin n → Fin n → ℝ) (ν : Fin n → ℤ) : ℝ :=
  ∑ i, ∑ j, Q i j * ν i * ν j

/-- The quadratic polynomial `P(ν) = Σᵢⱼ Qᵢⱼνᵢνⱼ + Σᵢ Lᵢνᵢ + γ` on `ℤⁿ`. -/
def n77_vv_P {n : ℕ} (Q : Fin n → Fin n → ℝ) (L : Fin n → ℝ) (γ : ℝ) (ν : Fin n → ℤ) : ℝ :=
  n77_vv_quad Q ν + ∑ i, L i * ν i + γ

/-- **Theta series over a positive cone in `ℤⁿ`**: `Θ(X) = Σ_{ν∈ℤⁿ} w(ν)·e(X·P(ν))` on the upper
half-plane, with `|w(ν)| ≤ 1` and `Σᵢⱼ Qᵢⱼνᵢνⱼ ≥ ε·Σᵢνᵢ²` (`ε > 0`) wherever `w(ν) ≠ 0`. -/
def n77_vv_coneTheta (n : ℕ) (Θ : ℂ → ℂ) : Prop :=
  ∃ (Q : Fin n → Fin n → ℝ) (L : Fin n → ℝ) (γ ε : ℝ) (w : (Fin n → ℤ) → ℂ), 0 < ε ∧
    (∀ ν, ‖w ν‖ ≤ 1) ∧ (∀ ν, w ν ≠ 0 → ε * ∑ i, (ν i : ℝ) ^ 2 ≤ n77_vv_quad Q ν) ∧
    ∀ X : ℂ, 0 < X.im → Θ X = ∑' ν, w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)

/-- **Appell–Lerch sums**: `A(X) = Σ_{n∈ℤ} w(n)·e(X(an² + bn + γ))/(1 − ζ·e(X(cn + d)))` on the
upper half-plane, with `a > 0`, `|w(n)| ≤ 1`, `|ζ| = 1`, and `|cn + d| ≥ η > 0` unless
`cn + d = 0` (as for rational `c`, `d`). -/
def n77_vv_appellLerch (A : ℂ → ℂ) : Prop :=
  ∃ (a b γ c d η : ℝ) (ζ : ℂ) (w : ℤ → ℂ), 0 < a ∧ 0 < η ∧ ‖ζ‖ = 1 ∧ (∀ n, ‖w n‖ ≤ 1) ∧
    (∀ n : ℤ, c * n + d = 0 ∨ η ≤ |c * n + d|) ∧
    ∀ X : ℂ, 0 < X.im → A X = ∑' n : ℤ, w n * cexp (2 * π * I * X * (a * n ^ 2 + b * n + γ)) /
      (1 - ζ * cexp (2 * π * I * X * (c * n + d)))

/-- Polynomial growth in `1/Im X`: `|H(X)| ≤ C·(Im X)^{−B}` for `0 < Im X ≤ 1`. -/
def n77_vv_polyIm (H : ℂ → ℂ) : Prop :=
  ∃ C B : ℝ, 0 ≤ B ∧ ∀ X : ℂ, 0 < X.im → X.im ≤ 1 → ‖H X‖ ≤ C * X.im ^ (-B)

/-! ### Polynomial growth of the classes -/

lemma n77_vv_norm_e (X : ℂ) (r : ℝ) :
    ‖cexp (2 * π * I * X * r)‖ = Real.exp (-(2 * π * X.im * r)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- Theta series over positive cones grow at most like `(Im X)^{−n}`. -/
theorem n77_vv_coneTheta_poly {n : ℕ} {Θ : ℂ → ℂ} (h : n77_vv_coneTheta n Θ) :
    n77_vv_polyIm Θ := by
  obtain ⟨Q, L, γ, ε, w, hε, hw, hpos, hΘ⟩ := h
  have hpi := Real.pi_pos
  set Λ := ∑ i, |L i|
  obtain ⟨C, hC, hb⟩ := lattice_gauss_bound n (A := Λ) hε (by positivity : (0 : ℝ) < 2 * π)
  refine ⟨Real.exp (2 * π * |γ|) * C * (2 * π) ^ (-(n : ℝ)), n, by positivity,
    fun X hX hX1 ↦ ?_⟩
  set y := X.im
  set g : (Fin n → ℤ) → ℝ := fun ν ↦
    Real.exp (-((2 * π * y) * ∑ i, (ε * (ν i : ℝ) ^ 2 - Λ * |(ν i : ℝ)|)))
  obtain ⟨hs, hle⟩ := hb (2 * π * y) (by positivity) (by nlinarith)
  have hterm : ∀ ν, ‖w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)‖ ≤
      Real.exp (2 * π * |γ|) * g ν := by
    intro ν
    by_cases h0 : w ν = 0
    · rw [h0, zero_mul, norm_zero]; positivity
    rw [norm_mul, n77_vv_norm_e]
    have hlin : -(Λ * ∑ i, |(ν i : ℝ)|) ≤ ∑ i, L i * ν i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : |L i| ≤ Λ := Finset.single_le_sum (f := fun j ↦ |L j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h2 : -(|L i| * |(ν i : ℝ)|) ≤ L i * ν i := by
        rw [← abs_mul]; exact neg_abs_le _
      nlinarith [abs_nonneg (ν i : ℝ)]
    have hP : ∑ i, (ε * (ν i : ℝ) ^ 2 - Λ * |(ν i : ℝ)|) + γ ≤ n77_vv_P Q L γ ν := by
      have := hpos ν h0
      simp only [n77_vv_P, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hγ : -(y * |γ|) ≤ y * γ := by
      have := neg_abs_le γ; nlinarith
    have hγ1 : y * |γ| ≤ |γ| := by nlinarith [abs_nonneg γ]
    calc ‖w ν‖ * Real.exp (-(2 * π * y * n77_vv_P Q L γ ν))
        ≤ 1 * Real.exp (-(2 * π * y * n77_vv_P Q L γ ν)) := by gcongr; exact hw ν
      _ ≤ Real.exp (2 * π * |γ| + -((2 * π * y) *
            ∑ i, (ε * (ν i : ℝ) ^ 2 - Λ * |(ν i : ℝ)|))) := by
          rw [one_mul]; apply Real.exp_le_exp.2
          have : 2 * π * y * (∑ i, (ε * (ν i : ℝ) ^ 2 - Λ * |(ν i : ℝ)|) + γ) ≤
              2 * π * y * n77_vv_P Q L γ ν := by gcongr
          nlinarith
      _ = Real.exp (2 * π * |γ|) * g ν := by rw [Real.exp_add]
  have hsum : Summable fun ν ↦ ‖w ν * cexp (2 * π * I * X * n77_vv_P Q L γ ν)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs.mul_left _)
  rw [hΘ X hX]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hsum.tsum_le_tsum hterm (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hy2 : (2 * π * y) ^ (-(n : ℝ)) = (2 * π) ^ (-(n : ℝ)) * y ^ (-(n : ℝ)) :=
    Real.mul_rpow (by positivity) hX.le
  calc Real.exp (2 * π * |γ|) * ∑' ν, g ν
      ≤ Real.exp (2 * π * |γ|) * (C * (2 * π * y) ^ (-(n : ℝ))) := by gcongr
    _ = _ := by rw [hy2]; ring

/-- `|1/(1 − ζe(Xs))| ≤ |1/(1 − ζ)| + 1 + 1/(2πη·Im X)` for `|ζ| = 1`, `s = 0` or `|s| ≥ η`. -/
lemma n77_vv_denom {ζ X : ℂ} {s η : ℝ} (hζ : ‖ζ‖ = 1) (hX : 0 < X.im) (hη : 0 < η)
    (hs : s = 0 ∨ η ≤ |s|) :
    ‖(1 - ζ * cexp (2 * π * I * X * s))⁻¹‖ ≤ ‖(1 - ζ)⁻¹‖ + 1 + 1 / (2 * π * η * X.im) := by
  have hpi := Real.pi_pos
  have hK : 0 ≤ 1 / (2 * π * η * X.im) := by positivity
  rcases hs with h0 | hs
  · rw [h0]; simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; linarith
  set u := 2 * π * X.im * s
  have hz : ‖ζ * cexp (2 * π * I * X * s)‖ = Real.exp (-u) := by
    rw [norm_mul, hζ, one_mul, n77_vv_norm_e]
  have hu : 2 * π * η * X.im ≤ |u| := by
    simp only [u, abs_mul, abs_of_pos hpi, abs_of_pos hX, abs_two]
    have : 2 * π * X.im * η ≤ 2 * π * X.im * |s| := by gcongr
    linarith
  have hu0 : 0 < 2 * π * η * X.im := by positivity
  have hinv : 1 / |u| ≤ 1 / (2 * π * η * X.im) := one_div_le_one_div_of_le hu0 hu
  have htri := norm_sub_norm_le (1 : ℂ) (ζ * cexp (2 * π * I * X * s))
  have htri2 := norm_sub_norm_le (ζ * cexp (2 * π * I * X * s)) 1
  rw [norm_one, hz] at htri
  rw [norm_one, hz, norm_sub_rev] at htri2
  rw [norm_inv]
  rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; rw [h, abs_zero] at hu; linarith) with hn | hp
  · -- `u < 0`: `|1 − z| ≥ e^{|u|} − 1 ≥ |u|`
    have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp _
    have hau : |u| = -u := abs_of_neg hn
    have hpos : 0 < |u| := by linarith
    have : |u| ≤ ‖1 - ζ * cexp (2 * π * I * X * s)‖ := by linarith
    calc ‖1 - ζ * cexp (2 * π * I * X * s)‖⁻¹ ≤ |u|⁻¹ := inv_anti₀ hpos this
      _ = 1 / |u| := (one_div _).symm
      _ ≤ _ := by linarith [norm_nonneg (1 - ζ)⁻¹]
  · -- `u > 0`: `|1 − z| ≥ 1 − e^{−u}`
    have he : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hb := inv_one_sub_exp_neg_le hp
    have hau : |u| = u := abs_of_pos hp
    have : 1 - Real.exp (-u) ≤ ‖1 - ζ * cexp (2 * π * I * X * s)‖ := htri
    calc ‖1 - ζ * cexp (2 * π * I * X * s)‖⁻¹ ≤ (1 - Real.exp (-u))⁻¹ :=
          inv_anti₀ (by linarith) this
      _ ≤ 1 + 1 / u := hb
      _ ≤ _ := by rw [← hau]; linarith [norm_nonneg (1 - ζ)⁻¹]

/-- Appell–Lerch sums grow at most like `(Im X)^{−2}`. -/
theorem n77_vv_appellLerch_poly {A : ℂ → ℂ} (h : n77_vv_appellLerch A) : n77_vv_polyIm A := by
  obtain ⟨a, b, γ, c, d, η, ζ, w, ha, hη, hζ, hw, hcd, hA⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hb⟩ := int_gauss_bound (A := |b|) ha (by positivity : (0 : ℝ) < 2 * π)
  set K := ‖(1 - ζ)⁻¹‖ + 1 + 1 / (2 * π * η)
  have hK : 0 ≤ K := by positivity
  refine ⟨K * Real.exp (2 * π * |γ|) * (C / (2 * π)), 2, by norm_num, fun X hX hX1 ↦ ?_⟩
  set y := X.im
  set g : ℤ → ℝ := fun m ↦ Real.exp (-((2 * π * y) * (a * (m : ℝ) ^ 2 - |b| * |(m : ℝ)|)))
  obtain ⟨hs, hle⟩ := hb (2 * π * y) (by positivity) (by nlinarith)
  have hKy : ‖(1 - ζ)⁻¹‖ + 1 + 1 / (2 * π * η * y) ≤ K / y := by
    rw [le_div_iff₀ hX]
    have e : 1 / (2 * π * η * y) * y = 1 / (2 * π * η) := by field_simp
    have h0 : 0 ≤ ‖(1 - ζ)⁻¹‖ + 1 := by positivity
    simp only [K, add_mul, e]
    nlinarith
  have hterm : ∀ m : ℤ, ‖w m * cexp (2 * π * I * X * (a * m ^ 2 + b * m + γ)) /
      (1 - ζ * cexp (2 * π * I * X * (c * m + d)))‖ ≤
      K / y * Real.exp (2 * π * |γ|) * g m := by
    intro m
    have hden := n77_vv_denom (s := c * m + d) hζ hX hη (hcd m)
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    have h1 : ‖cexp (2 * π * I * X * (a * m ^ 2 + b * m + γ))‖ ≤
        Real.exp (2 * π * |γ|) * g m := by
      have := n77_vv_norm_e X (a * m ^ 2 + b * m + γ)
      push_cast at this
      rw [this, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hbm : -(|b| * |(m : ℝ)|) ≤ b * m := by rw [← abs_mul]; exact neg_abs_le _
      have hγ : -(y * |γ|) ≤ y * γ := by have := neg_abs_le γ; nlinarith
      have hγ1 : y * |γ| ≤ |γ| := by nlinarith [abs_nonneg γ]
      have : 2 * π * y * (a * (m : ℝ) ^ 2 - |b| * |(m : ℝ)| + γ) ≤
          2 * π * y * (a * m ^ 2 + b * m + γ) := by gcongr; linarith
      nlinarith
    have hden' := hden.trans hKy
    push_cast at hden'
    calc ‖w m‖ * ‖cexp (2 * π * I * X * (a * m ^ 2 + b * m + γ))‖ *
          ‖(1 - ζ * cexp (2 * π * I * X * (c * m + d)))⁻¹‖
        ≤ 1 * (Real.exp (2 * π * |γ|) * g m) * (K / y) := by
          gcongr
          · exact hw m
      _ = _ := by ring
  have hsum : Summable fun m : ℤ ↦ ‖w m * cexp (2 * π * I * X * (a * m ^ 2 + b * m + γ)) /
      (1 - ζ * cexp (2 * π * I * X * (c * m + d)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs.mul_left _)
  rw [hA X hX]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hsum.tsum_le_tsum hterm (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hy2 : y ^ (-(2 : ℝ)) = (y ^ 2)⁻¹ := by
    rw [Real.rpow_neg hX.le]; norm_cast
  rw [hy2]
  calc K / y * Real.exp (2 * π * |γ|) * ∑' m, g m
      ≤ K / y * Real.exp (2 * π * |γ|) * (C / (2 * π * y)) := by gcongr
    _ = _ := by field_simp

/-! ### Modular growth at a cusp: sums, products, congruence -/

/-- Points of the cone `δ ≤ arg x ≤ π − δ` have `Im x ≥ sin δ·|x|` with `sin δ > 0`. -/
lemma n77_vv_cone {x : ℂ} {δ : ℝ} (hx : x ≠ 0) (hδ : 0 < δ) (h1 : δ ≤ arg x)
    (h2 : arg x ≤ π - δ) : 0 < Real.sin δ ∧ Real.sin δ * ‖x‖ ≤ x.im := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hδ2 : δ ≤ π / 2 := by linarith
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hδ (by linarith), ?_⟩
  have hs : Real.sin δ ≤ Real.sin (arg x) := by
    rcases le_total (arg x) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub (arg x)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Complex.sin_arg, le_div_iff₀ hn] at hs
  exact hs

lemma n77_vv_im_pos {x : ℂ} {δ : ℝ} (hx : x ≠ 0) (hδ : 0 < δ) (h1 : δ ≤ arg x)
    (h2 : arg x ≤ π - δ) : 0 < x.im := by
  obtain ⟨h, h'⟩ := n77_vv_cone hx hδ h1 h2
  exact lt_of_lt_of_le (mul_pos h (norm_pos_iff.2 hx)) h'

lemma n77_vv_mg_congr {f g : ℂ → ℂ} (hf : n74_d_modGrowth f)
    (h : ∀ x : ℂ, 0 < x.im → g x = f x) : n74_d_modGrowth g := by
  obtain ⟨D, hD⟩ := hf
  refine ⟨D, fun δ hδ ↦ ?_⟩
  obtain ⟨C, B, r, hr, hb⟩ := hD δ hδ
  exact ⟨C, B, r, hr, fun x hx h1 h2 h3 ↦ by
    rw [h x (n77_vv_im_pos hx hδ h1 h2)]; exact hb x hx h1 h2 h3⟩

lemma n77_vv_mg_mul {f g : ℂ → ℂ} (hf : n74_d_modGrowth f) (hg : n74_d_modGrowth g) :
    n74_d_modGrowth fun x ↦ f x * g x := by
  obtain ⟨D₁, h₁⟩ := hf
  obtain ⟨D₂, h₂⟩ := hg
  refine ⟨D₁ + D₂, fun δ hδ ↦ ?_⟩
  obtain ⟨C₁, B₁, r₁, hr₁, hb₁⟩ := h₁ δ hδ
  obtain ⟨C₂, B₂, r₂, hr₂, hb₂⟩ := h₂ δ hδ
  refine ⟨C₁ * C₂, B₁ + B₂, min r₁ r₂, lt_min hr₁ hr₂, fun x hx ha hb hr ↦ ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e1 := hb₁ x hx ha hb (hr.trans (min_le_left _ _))
  have e2 := hb₂ x hx ha hb (hr.trans (min_le_right _ _))
  rw [norm_mul]
  refine (mul_le_mul e1 e2 (norm_nonneg _) ((norm_nonneg _).trans e1)).trans (le_of_eq ?_)
  rw [neg_add, Real.rpow_add hn, show 2 * (D₁ + D₂) * x.im / ‖x‖ ^ 2 =
    2 * D₁ * x.im / ‖x‖ ^ 2 + 2 * D₂ * x.im / ‖x‖ ^ 2 by ring, Real.exp_add]
  ring

/-- Bounds with smaller exponents are bounds with larger ones, for `|x| ≤ 1`. -/
lemma n77_vv_mg_raise {C B D B' D' : ℝ} {x : ℂ} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) (him : 0 < x.im)
    (hB : B ≤ B') (hD : D ≤ D') :
    C * ‖x‖ ^ (-B) * Real.exp (2 * D * x.im / ‖x‖ ^ 2) ≤
      max C 0 * ‖x‖ ^ (-B') * Real.exp (2 * D' * x.im / ‖x‖ ^ 2) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖x‖ ^ (-B) ≤ ‖x‖ ^ (-B') := Real.rpow_le_rpow_of_exponent_ge hn hx1 (by linarith)
  have h2 : Real.exp (2 * D * x.im / ‖x‖ ^ 2) ≤ Real.exp (2 * D' * x.im / ‖x‖ ^ 2) := by
    apply Real.exp_le_exp.2; gcongr
  have h3 : C ≤ max C 0 := le_max_left _ _
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  calc C * ‖x‖ ^ (-B) * Real.exp (2 * D * x.im / ‖x‖ ^ 2)
      ≤ max C 0 * ‖x‖ ^ (-B) * Real.exp (2 * D * x.im / ‖x‖ ^ 2) := by gcongr
    _ ≤ _ := by gcongr

lemma n77_vv_mg_add {f g : ℂ → ℂ} (hf : n74_d_modGrowth f) (hg : n74_d_modGrowth g) :
    n74_d_modGrowth fun x ↦ f x + g x := by
  obtain ⟨D₁, h₁⟩ := hf
  obtain ⟨D₂, h₂⟩ := hg
  refine ⟨max D₁ D₂, fun δ hδ ↦ ?_⟩
  obtain ⟨C₁, B₁, r₁, hr₁, hb₁⟩ := h₁ δ hδ
  obtain ⟨C₂, B₂, r₂, hr₂, hb₂⟩ := h₂ δ hδ
  refine ⟨max C₁ 0 + max C₂ 0, max B₁ B₂, min (min r₁ r₂) 1,
    lt_min (lt_min hr₁ hr₂) one_pos, fun x hx ha hb hr ↦ ?_⟩
  have him := n77_vv_im_pos hx hδ ha hb
  have hr1 : ‖x‖ ≤ 1 := hr.trans (min_le_right _ _)
  have e1 := (hb₁ x hx ha hb (hr.trans ((min_le_left _ _).trans (min_le_left _ _)))).trans
    (n77_vv_mg_raise hx hr1 him (le_max_left B₁ B₂) (le_max_left D₁ D₂))
  have e2 := (hb₂ x hx ha hb (hr.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans
    (n77_vv_mg_raise hx hr1 him (le_max_right B₁ B₂) (le_max_right D₁ D₂))
  calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma n77_vv_mg_zero : n74_d_modGrowth fun _ ↦ (0 : ℂ) :=
  ⟨0, fun _ _ ↦ ⟨0, 0, 1, one_pos, fun x _ _ _ _ ↦ by simp⟩⟩

lemma n77_vv_mg_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, n74_d_modGrowth (F i)) : n74_d_modGrowth fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using n77_vv_mg_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact n77_vv_mg_add (hF a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Polynomial growth in `1/Im X` gives modular growth of `x ↦ H((x + 1)/2)` at `0`. -/
theorem n77_vv_poly_mg_half {H : ℂ → ℂ} (hH : n77_vv_polyIm H) :
    n74_d_modGrowth fun x ↦ H ((x + 1) / 2) := by
  obtain ⟨C, B, hB, hC⟩ := hH
  refine ⟨0, fun δ hδ ↦ ⟨max C 0 * (Real.sin δ / 2) ^ (-B), B, 1, one_pos,
    fun x hx h1 h2 hr ↦ ?_⟩⟩
  obtain ⟨hs, hsx⟩ := n77_vv_cone hx hδ h1 h2
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hX : ((x + 1) / 2).im = x.im / 2 := by simp
  have him : 0 < x.im := lt_of_lt_of_le (mul_pos hs hn) hsx
  have hxi : x.im ≤ ‖x‖ := Complex.im_le_norm x
  have e := hC ((x + 1) / 2) (by rw [hX]; linarith) (by rw [hX]; linarith)
  rw [hX] at e
  have hp : (Real.sin δ / 2 * ‖x‖) ^ (-B) = (Real.sin δ / 2) ^ (-B) * ‖x‖ ^ (-B) :=
    Real.mul_rpow (by positivity) hn.le
  have hmono : (x.im / 2) ^ (-B) ≤ (Real.sin δ / 2 * ‖x‖) ^ (-B) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    apply Real.rpow_le_rpow (by positivity) (by linarith) hB
  calc ‖H ((x + 1) / 2)‖ ≤ C * (x.im / 2) ^ (-B) := e
    _ ≤ max C 0 * (x.im / 2) ^ (-B) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (Real.sin δ / 2 * ‖x‖) ^ (-B) := by gcongr
    _ = _ := by rw [hp, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one, mul_assoc]

/-- Polynomial growth in `1/Im x` gives modular growth of `H` at `0`. -/
theorem n77_vv_poly_mg_zero {H : ℂ → ℂ} (hH : n77_vv_polyIm H) : n74_d_modGrowth H := by
  obtain ⟨C, B, hB, hC⟩ := hH
  refine ⟨0, fun δ hδ ↦ ⟨max C 0 * Real.sin δ ^ (-B), B, 1, one_pos,
    fun x hx h1 h2 hr ↦ ?_⟩⟩
  obtain ⟨hs, hsx⟩ := n77_vv_cone hx hδ h1 h2
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have him : 0 < x.im := lt_of_lt_of_le (mul_pos hs hn) hsx
  have hxi : x.im ≤ ‖x‖ := Complex.im_le_norm x
  have e := hC x him (by linarith)
  have hp : (Real.sin δ * ‖x‖) ^ (-B) = Real.sin δ ^ (-B) * ‖x‖ ^ (-B) :=
    Real.mul_rpow hs.le hn.le
  have hmono : x.im ^ (-B) ≤ (Real.sin δ * ‖x‖) ^ (-B) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    apply Real.rpow_le_rpow (by positivity) hsx hB
  calc ‖H x‖ ≤ C * x.im ^ (-B) := e
    _ ≤ max C 0 * x.im ^ (-B) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (Real.sin δ * ‖x‖) ^ (-B) := by gcongr
    _ = _ := by rw [hp, mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one, mul_assoc]

end MockTheta.N77

end
