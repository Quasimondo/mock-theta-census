module

public import MockTheta.Theorem221
public import MockTheta.OddEven
public import MockTheta.LemmaP186
public import MockTheta.LemmaP189a
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# v189: Theorem 195, the parity term of `OE(n)`

With `t = t_n = (V/(4n))^{1/2}`, `λ = √15`, `V = Cl₂(π/3)`:
`OE(n) = M*(n) + (−1)ⁿW*(n) + O(e^{0.912√n})`, where `M*(n)`, `W*(n)` are the parts of Cauchy's
integral over the arcs of `|q| = e^{−t}` within the angle `λt` of `q = 1` and `q = −1`, and
`W*(n) = C₀n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + O(n^{−1/2})]`, `C₀ = (V/(6π²))^{1/4}`.

Cauchy's formula is taken over `[−λt, 2π − λt]`; the arcs at `q = ±1` are `M*` and `(−1)ⁿW*` by
the substitutions `θ = −tσ` and `θ = π − tσ`; the rest of the circle is bounded by Lemma P186 (c)
(with `V ≤ 1.01496` for the exponent `0.912`). In `W*`, `𝒪(−e^{−τ}) = ½(1 + i)g_i + ½(1 − i)g_{−i}`
and `g_{−i}(τ̄) = conj g_i(τ)` give `W* = Re[(1 + i)𝒥]`; on `σ ≤ 0` Lemma P189 (b), on `σ ≥ 0`
Lemma P189 (a) and Lemma P188 at the saddle `σ = 1` (`β = 1 − i`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### Absorbing powers -/

lemma rpow_le_exp_sqrt {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → x ^ a ≤ C * Real.exp (δ * √x) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * a)
  refine ⟨k.factorial / δ ^ k, by positivity, fun x hx ↦ ?_⟩
  have h1 : x ^ a ≤ x ^ ((k : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x ^ ((k : ℝ) / 2) = √x ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
  have h3 := Real.pow_div_factorial_le_exp (x := δ * √x) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h3
  have hδk : 0 < δ ^ k := by positivity
  calc x ^ a ≤ √x ^ k := h1.trans h2.le
    _ = (δ ^ k * √x ^ k) / δ ^ k := by field_simp
    _ ≤ (Real.exp (δ * √x) * k.factorial) / δ ^ k := by gcongr
    _ = k.factorial / δ ^ k * Real.exp (δ * √x) := by ring

/-! ### The objects of Theorem 195 -/

/-- `𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ)`. -/
def Ominus (τ : ℂ) : ℂ := (1 + I) / 2 * V189.gc I τ + (1 - I) / 2 * V189.gc (-I) τ

/-- `W*(n)`: the integral of `𝒪(−e^{−τ})e^{nτ}/(2πi)` along the segment from `t_n(1 − iλ)` to
`t_n(1 + iλ)`, the arc of `|q| = e^{−t_n}` within the angle `λt_n` of `q = −1`. -/
def Wstar (V n : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ σ in (-lamB)..lamB, Ominus ((tn V n : ℂ) * (1 + σ * I)) *
    cexp (n * ((tn V n : ℂ) * (1 + σ * I))) * ((tn V n : ℂ) * I)

/-- `C₀ = (V/(6π²))^{1/4}`. -/
def C0 : ℝ := (Vcl / (6 * π ^ 2)) ^ (1 / 4 : ℝ)

/-- The parity term of Theorem 195: `C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8)`. -/
def W0 (n : ℝ) : ℝ :=
  C0 * n ^ (-(3 / 4) : ℝ) * Real.exp (√(Vcl * n)) * Real.cos (√(Vcl * n) + 3 * π / 8)

/-- `OE(n)` are the coefficients of `𝒪(q) = Σ OE(n)qⁿ`: `g₁(τ) = 𝒪(e^{−τ})`. -/
def IsOE (OE : ℕ → ℝ) : Prop :=
  ∀ τ : ℂ, 0 < τ.re → HasSum (fun n : ℕ ↦ (OE n : ℂ) * cexp (-(n : ℂ) * τ)) (V189.gc 1 τ)

lemma isOE_OE : IsOE fun n ↦ (V189.OE n : ℝ) := fun _ hτ ↦ by
  simpa using V189.hasSum_OE_gc hτ

/-! ### `t_n` -/

lemma tn_sq {V : ℝ} (hV : 0 < V) {n : ℝ} (hn : 0 < n) : n * tn V n ^ 2 = V / 4 := by
  rw [tn, Real.sq_sqrt (by positivity)]; field_simp

lemma tn_le_inv_sqrt {V : ℝ} (hV : V ≤ 4) {n : ℝ} (hn : 0 < n) : tn V n ≤ 1 / √n := by
  rw [tn, one_div, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by positivity)]; field_simp; linarith)

/-- `√(Vn) = V/(2t_n)`. -/
lemma sqrt_Vn {V : ℝ} (hV : 0 < V) {n : ℝ} (hn : 0 < n) : √(V * n) = V / (2 * tn V n) := by
  have ht := tn_pos hV hn
  have h := tn_sq hV hn
  rw [eq_div_iff (by positivity)]
  have h1 : (√(V * n) * (2 * tn V n)) ^ 2 = V ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  have h2 : 0 ≤ √(V * n) * (2 * tn V n) := by positivity
  nlinarith [sq_nonneg (√(V * n) * (2 * tn V n) - V), sq_nonneg (√(V * n) * (2 * tn V n) + V)]

/-- `√n = √V/(2t_n)`. -/
lemma sqrt_n {V : ℝ} (hV : 0 < V) {n : ℝ} (hn : 0 < n) : √n = √V / (2 * tn V n) := by
  have h := sqrt_Vn hV hn
  rw [Real.sqrt_mul hV.le] at h
  have hs : 0 < √V := Real.sqrt_pos.2 hV
  rw [eq_div_iff (by have := tn_pos hV hn; positivity)]
  have : √V * √n * (2 * tn V n) = V := by
    rw [h]; field_simp [(tn_pos hV hn).ne']
  have hV' : V = √V * √V := (Real.mul_self_sqrt hV.le).symm
  nlinarith [mul_pos hs hs]

/-! ### The circle -/

/-- The integrand of Cauchy's formula, `𝒪(e^{−t+iθ})e^{n(t−iθ)}`. -/
def cI (t : ℝ) (n : ℕ) (θ : ℝ) : ℂ := V189.gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))

lemma continuous_cI {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (cI t n) := by
  have h : Continuous fun θ : ℝ ↦ V189.gc 1 ((t : ℂ) - θ * I) :=
    (V189.continuousOn_gc' (by simp)).comp_continuous (by fun_prop) fun θ ↦ by
      change 0 < ((t : ℂ) - θ * I).re; simpa using ht
  unfold cI; fun_prop

lemma intervalIntegrable_cI {t : ℝ} (ht : 0 < t) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (cI t n) volume a b :=
  (continuous_cI ht n).intervalIntegrable a b

/-- The arc at `q = 1` is `2πM*(n)`. -/
lemma arc_one {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 0 < n) :
    ∫ θ in (-(lamB * tn V n))..(lamB * tn V n), cI (tn V n) n θ = 2 * π * Mstar V n := by
  rw [Mstar]
  set t := tn V n
  have ht : 0 < t := tn_pos hV (by exact_mod_cast hn)
  have h := intervalIntegral.integral_comp_mul_left (a := -lamB) (b := lamB) (cI t n)
    (c := -t) (by linarith)
  have e : ∀ σ : ℝ, cI t n (-t * σ) = V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) := fun σ ↦ by
    simp only [cI]; push_cast; ring_nf
  simp only [e] at h
  rw [show -t * -lamB = lamB * t by ring, show -t * lamB = -(lamB * t) by ring,
    intervalIntegral.integral_symm (f := cI t n) (-(lamB * t)) (lamB * t)] at h
  have h' : ∫ θ in (-(lamB * t))..(lamB * t), cI t n θ = (t : ℂ) * ∫ σ in (-lamB)..lamB,
      V189.gc 1 ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [h, Complex.real_smul]; push_cast; field_simp
  rw [h']
  rw [intervalIntegral.integral_mul_const]
  simp only [Complex.ofReal_natCast]
  generalize (∫ σ in (-lamB)..lamB, V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
    cexp (n * ((t : ℂ) * (1 + σ * I)))) = X
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

lemma cexp_sub_pi_I (n : ℕ) (τ : ℂ) : cexp (n * (τ - π * I)) = (-1) ^ n * cexp (n * τ) := by
  have h : cexp (n * -(π * I)) = (-1) ^ n := by
    rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [show (n : ℂ) * (τ - π * I) = n * τ + n * (-(π * I)) by ring, Complex.exp_add, h]
  ring

/-- The arc at `q = −1` is `2π(−1)ⁿW*(n)`. -/
lemma arc_minus {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 0 < n) :
    ∫ θ in (π - lamB * tn V n)..(π + lamB * tn V n), cI (tn V n) n θ =
      2 * π * ((-1) ^ n * Wstar V n) := by
  rw [Wstar]
  set t := tn V n
  have ht : 0 < t := tn_pos hV (by exact_mod_cast hn)
  have h := intervalIntegral.integral_comp_sub_mul (a := -lamB) (b := lamB) (cI t n)
    (c := t) ht.ne' π
  have e : ∀ σ : ℝ, cI t n (π - t * σ) = (-1) ^ n * (Ominus ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I)))) := fun σ ↦ by
    have hre : 0 < ((t : ℂ) * (1 + σ * I)).re := by simpa using ht
    have e1 : (t : ℂ) - ((π - t * σ : ℝ) : ℂ) * I = (t : ℂ) * (1 + σ * I) - π * I := by
      push_cast; ring
    simp only [cI, e1, cexp_sub_pi_I, V189.gc_sub_pi_I hre, Ominus]
    ring
  simp only [e] at h
  rw [show π - t * lamB = π - lamB * t by ring, show π - t * -lamB = π + lamB * t by ring] at h
  have h' : ∫ θ in (π - lamB * t)..(π + lamB * t), cI t n θ = (t : ℂ) * ∫ σ in (-lamB)..lamB,
      (-1) ^ n * (Ominus ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))) := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [h, Complex.real_smul]; push_cast; field_simp
  rw [h', intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]
  simp only [Complex.ofReal_natCast]
  generalize (∫ σ in (-lamB)..lamB, Ominus ((t : ℂ) * (1 + σ * I)) *
    cexp (n * ((t : ℂ) * (1 + σ * I)))) = X
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

/-- The bound of Lemma P186 (c) for the integrand. -/
def Brest (t : ℝ) : ℝ :=
  2 * (√t)⁻¹ * Real.exp (π ^ 2 / (48 * t) + 20 * (√t)⁻¹ * Real.log (1 / t))

lemma norm_cI_le {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (n : ℕ) {θ : ℝ}
    (h1 : √15 * t ≤ |θ|) (h2 : |θ| ≤ π - √15 * t) :
    ‖cI t n θ‖ ≤ Brest t * Real.exp (n * t) := by
  rw [cI, norm_mul, Complex.norm_exp]
  have : (n * ((t : ℂ) - θ * I)).re = n * t := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (V189.lemmaP186_c ht ht4 h1 h2) (Real.exp_pos _).le

lemma norm_cI_le' {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (n : ℕ) {θ : ℝ}
    (h1 : √15 * t ≤ |θ - 2 * π|) (h2 : |θ - 2 * π| ≤ π - √15 * t) :
    ‖cI t n θ‖ ≤ Brest t * Real.exp (n * t) := by
  have h := norm_cI_le ht ht4 n h1 h2
  have e : V189.gc 1 ((t : ℂ) - θ * I) = V189.gc 1 ((t : ℂ) - ((θ - 2 * π : ℝ) : ℂ) * I) := by
    rw [← V189.gc_add_two_pi_I]; congr 1; push_cast; ring
  rw [cI, norm_mul, e] at *
  rw [Complex.norm_exp] at *
  simpa using h

/-- `OE(n) − M*(n) − (−1)ⁿW*(n)` is at most `B(t)e^{nt}`, `t = t_n`, `B` the bound of Lemma
P186 (c). -/
lemma rem_le {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 0 < n) (ht4 : tn V n ≤ 1 / 4)
    (htπ : 2 * √15 * tn V n ≤ π) :
    ‖(V189.OE n : ℂ) - Mstar V n - (-1) ^ n * Wstar V n‖ ≤
      Brest (tn V n) * Real.exp (n * tn V n) := by
  set t := tn V n
  have ht : 0 < t := tn_pos hV (by exact_mod_cast hn)
  have hl : lamB = √15 := rfl
  have hc := V189.OE_eq_integral ht (-(lamB * t)) n
  have hi := intervalIntegrable_cI ht n
  have hsplit : ∫ θ in (-(lamB * t))..(-(lamB * t)) + 2 * π, cI t n θ =
      (∫ θ in (-(lamB * t))..(lamB * t), cI t n θ) +
      (∫ θ in (lamB * t)..(π - lamB * t), cI t n θ) +
      (∫ θ in (π - lamB * t)..(π + lamB * t), cI t n θ) +
      (∫ θ in (π + lamB * t)..(-(lamB * t)) + 2 * π, cI t n θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  change (V189.OE n : ℂ) = _ at hc
  rw [show (∫ θ in (-(lamB * t))..(-(lamB * t)) + 2 * π,
      V189.gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))) =
      ∫ θ in (-(lamB * t))..(-(lamB * t)) + 2 * π, cI t n θ from rfl, hsplit, arc_one hV hn,
    arc_minus hV hn] at hc
  set P2 := ∫ θ in (lamB * t)..(π - lamB * t), cI t n θ
  set P4 := ∫ θ in (π + lamB * t)..(-(lamB * t)) + 2 * π, cI t n θ
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have he : (V189.OE n : ℂ) - Mstar V n - (-1) ^ n * Wstar V n = (2 * π : ℂ)⁻¹ * (P2 + P4) := by
    rw [hc]; push_cast; field_simp; ring
  have hl0 : 0 ≤ lamB * t := by rw [hl]; positivity
  have hlt : lamB * t ≤ π - lamB * t := by rw [hl]; linarith
  have hB : ∀ θ ∈ Ι (lamB * t) (π - lamB * t), ‖cI t n θ‖ ≤ Brest t * Real.exp (n * t) := by
    intro θ hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have h0 : 0 ≤ θ := by linarith [hθ.1]
    exact norm_cI_le ht ht4 n (by rw [abs_of_nonneg h0, ← hl]; linarith [hθ.1])
      (by rw [abs_of_nonneg h0, ← hl]; linarith [hθ.2])
  have hB' : ∀ θ ∈ Ι (π + lamB * t) (-(lamB * t) + 2 * π),
      ‖cI t n θ‖ ≤ Brest t * Real.exp (n * t) := by
    intro θ hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have h0 : θ - 2 * π ≤ 0 := by linarith [hθ.2]
    exact norm_cI_le' ht ht4 n (by rw [abs_of_nonpos h0, ← hl]; linarith [hθ.2])
      (by rw [abs_of_nonpos h0, ← hl]; linarith [hθ.1])
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hB
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const hB'
  rw [abs_of_nonneg (by linarith)] at h2 h4
  rw [he, norm_mul, norm_inv]
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hn2]
  have hBp : 0 ≤ Brest t * Real.exp (n * t) := by unfold Brest; positivity
  calc (2 * π)⁻¹ * ‖P2 + P4‖ ≤ (2 * π)⁻¹ * (‖P2‖ + ‖P4‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (2 * π)⁻¹ * (Brest t * Real.exp (n * t) * (π - lamB * t - lamB * t) +
        Brest t * Real.exp (n * t) * (-(lamB * t) + 2 * π - (π + lamB * t))) := by gcongr
    _ ≤ (2 * π)⁻¹ * (Brest t * Real.exp (n * t) * (2 * π)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hBp hl0]) (by positivity)
    _ = _ := by field_simp

/-! ### The exponent `0.912` -/

lemma sqrtV_ge' : 1 ≤ √Vcl := Real.one_le_sqrt.2 Vcl_ge

lemma sqrtV_le' : √Vcl ≤ 1.00746 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Vcl_le']⟩

/-- `V/4 + π²/48 ≤ 0.455975·√V`, that is `nt + π²/(48t) ≤ 0.91195·√n` at `t = t_n`. -/
lemma expo_key : Vcl / 4 + π ^ 2 / 48 ≤ 0.455975 * √Vcl := by
  have h1 := sqrtV_ge'
  have h2 := sqrtV_le'
  have hV : Vcl = √Vcl * √Vcl := (Real.mul_self_sqrt (by linarith [Vcl_ge])).symm
  have hπ : π ^ 2 ≤ 9.8697 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The lower-order factors of Lemma P186 (c): `t^{−1/2}·e^{20t^{−1/2}log(1/t)} ≤ e^{0.000025/t}`
for `t ≤ 10^{−30}`. -/
lemma lower_order {t : ℝ} (ht : 0 < t) (ht0 : t ≤ 1e-30) :
    (√t)⁻¹ * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t)) ≤ Real.exp (0.000025 / t) := by
  set r := √(√t) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 ht)
  have hr2 : r ^ 2 = √t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = t := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, Real.sq_sqrt ht.le]
  have hrs : r ≤ 1e-7 := by
    have h1 : √t ≤ 1e-15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have hlog : Real.log (1 / t) ≤ 4 / r := by
    rw [← hr4, one_div, ← inv_pow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hr0)
    push_cast
    rw [div_eq_mul_inv]
    linarith
  have hinv : (√t)⁻¹ = r ^ 2 / t := by rw [← hr2, ← hr4]; field_simp
  have h1 : (√t)⁻¹ ≤ Real.exp (r ^ 2 / t) := by
    rw [hinv]; linarith [Real.add_one_le_exp (r ^ 2 / t)]
  have h2 : 20 * (√t)⁻¹ * Real.log (1 / t) ≤ 80 * r / t := by
    have hi : 0 ≤ (√t)⁻¹ := by positivity
    calc 20 * (√t)⁻¹ * Real.log (1 / t) ≤ 20 * (√t)⁻¹ * (4 / r) := by gcongr
      _ = 80 * r / t := by rw [← hr2, ← hr4]; field_simp; norm_num
  calc (√t)⁻¹ * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t))
      ≤ Real.exp (r ^ 2 / t) * Real.exp (80 * r / t) := by gcongr
    _ = Real.exp ((r ^ 2 + 80 * r) / t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (0.000025 / t) := by
        gcongr
        nlinarith

/-- **The remainder of Theorem 195**: `|OE(n) − M*(n) − (−1)ⁿW*(n)| ≤ 2e^{0.912√n}`, `n` large. -/
lemma rem_bound : ∃ N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n‖ ≤ 2 * Real.exp (0.912 * √(n : ℝ)) := by
  refine ⟨1e60, fun n hn ↦ ?_⟩
  have hV0 : 0 < Vcl := by linarith [Vcl_ge]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn' : 0 < n := by exact_mod_cast hn0
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV0 hn0
  have hsq := tn_sq hV0 hn0
  have hsn := sqrt_n hV0 hn0
  have ht30 : t ≤ 1e-30 := by
    have h1 := tn_le_inv_sqrt (V := Vcl) (by linarith [Vcl_le']) hn0
    have h2 : (1e30 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by
      have : ((1e30 : ℝ)) ^ 2 = 1e60 := by norm_num
      linarith)
    calc t ≤ 1 / √n := h1
      _ ≤ 1 / 1e30 := one_div_le_one_div_of_le (by norm_num) h2
      _ = 1e-30 := by norm_num
  have hπ := Real.pi_gt_three
  have h15 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine (rem_le hV0 hn' (by linarith) (by nlinarith)).trans ?_
  have hlo := lower_order ht ht30
  have hk := expo_key
  have hs1 := sqrtV_ge'
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  have hexp : π ^ 2 / (48 * t) + n * t + 0.000025 / t ≤ 0.912 * √(n : ℝ) := by
    rw [hnt, hsn]
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
      (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < t ^ 2 := by positivity
    nlinarith [mul_pos this ht]
  unfold Brest
  rw [Real.exp_add]
  calc 2 * (√t)⁻¹ * (Real.exp (π ^ 2 / (48 * t)) * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t))) *
        Real.exp (n * t)
      = 2 * ((√t)⁻¹ * Real.exp (20 * (√t)⁻¹ * Real.log (1 / t))) *
          (Real.exp (π ^ 2 / (48 * t)) * Real.exp (n * t)) := by ring
    _ ≤ 2 * Real.exp (0.000025 / t) * (Real.exp (π ^ 2 / (48 * t)) * Real.exp (n * t)) := by
        gcongr
    _ = 2 * Real.exp (π ^ 2 / (48 * t) + n * t + 0.000025 / t) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (0.912 * √(n : ℝ)) := by gcongr

/-! ### `W* = Re[(1 + i)𝒥]` -/

/-- `𝒥` without the factor `t/(2π)`: `∫_{−λ}^{λ} g_i(t(1 + iσ))e^{nt(1+iσ)}dσ`. -/
def Jint (t : ℝ) (n : ℕ) : ℂ :=
  ∫ σ in (-lamB)..lamB, V189.gc I ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))

lemma continuous_gc_line {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Continuous fun σ : ℝ ↦ V189.gc c ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))) :=
  ((V189.continuousOn_gc' hc).comp_continuous (by fun_prop) fun σ ↦ by
    change 0 < ((t : ℂ) * (1 + σ * I)).re; simpa using ht).mul (by fun_prop)

lemma Wstar_eq {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 0 < n) :
    Wstar V n = ((((tn V n / (2 * π) : ℝ) : ℂ) * ((1 + I) * Jint (tn V n) n)).re : ℂ) := by
  rw [Wstar]
  set t := tn V n
  have ht : 0 < t := tn_pos hV (by exact_mod_cast hn)
  have hI : ‖I‖ ≤ 1 := by simp
  have hI' : ‖-I‖ ≤ 1 := by simp
  set G : ℝ → ℂ := fun σ ↦ V189.gc I ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))
  set H : ℝ → ℂ := fun σ ↦ V189.gc (-I) ((t : ℂ) * (1 + σ * I)) *
    cexp (n * ((t : ℂ) * (1 + σ * I)))
  have hG := (continuous_gc_line hI ht n).intervalIntegrable (μ := volume) (-lamB) lamB
  have hH := (continuous_gc_line hI' ht n).intervalIntegrable (μ := volume) (-lamB) lamB
  have hHG : ∀ σ : ℝ, H σ = starRingEnd ℂ (G (-σ)) := fun σ ↦ by
    simp only [H, G, map_mul, ← V189.gc_conj, ← Complex.exp_conj]
    congr 2
    · simp
    · simp [Complex.conj_ofReal]
    · simp [Complex.conj_ofReal]
  have hHi : ∫ σ in (-lamB)..lamB, H σ = starRingEnd ℂ (∫ σ in (-lamB)..lamB, G σ) := by
    simp_rw [hHG]
    rw [intervalIntegral.intervalIntegral_conj, intervalIntegral.integral_comp_neg, neg_neg]
  have e : ∀ σ : ℝ, Ominus ((t : ℂ) * (1 + σ * I)) * cexp (↑(n : ℝ) * ((t : ℂ) * (1 + σ * I))) *
      ((t : ℂ) * I) = ((t : ℂ) * I) * ((1 + I) / 2 * G σ + (1 - I) / 2 * H σ) := fun σ ↦ by
    simp only [Ominus, G, H, Complex.ofReal_natCast]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hG.const_mul _)
    (hH.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hHi]
  change _ = ((((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * ∫ σ in (-lamB)..lamB, G σ)).re : ℂ)
  generalize (∫ σ in (-lamB)..lamB, G σ) = X
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply, Complex.re_ofNat,
      Complex.im_ofNat]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.div_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply, Complex.re_ofNat,
      Complex.im_ofNat]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

/-! ### Laplace's method at the saddle `σ = 1` -/

/-- `Ψ(v) = h(1 + v) − h(1)`, `h(σ) = 1 + iσ + 2i/(1 + iσ)`. -/
def hPsi (v : ℂ) : ℂ := 1 + I * (1 + v) + 2 * I / (1 + I * (1 + v)) - (2 + 2 * I)

/-- The constant `(2/√3)^{1/2}`. -/
def cA : ℂ := ((√(2 / √3) : ℝ) : ℂ)

/-- `τ = t(1 + i(1 + v))` with `t = Vs/4`. -/
def τW (v : ℝ) (s : ℂ) : ℂ := ((Vcl * s.re / 4 : ℝ) : ℂ) * (1 + ((1 + v : ℝ) : ℂ) * I)

/-- The amplitude `g_i(τ)e^{−iV/(2τ)}`. -/
def AW (v : ℝ) (s : ℂ) : ℂ := V189.gc I (τW v s) * cexp (-(I * Vcl / (2 * τW v s)))

/-- The parameters `s = 4t/V`, real, `0 < s ≤ 1/6`. -/
def TW : Set ℂ := {s | s.im = 0 ∧ 0 < s.re ∧ s.re ≤ 1 / 6}

lemma one_add_I_mul_ne {v : ℂ} (hv : ‖v‖ < 1) : 1 + I * (1 + v) ≠ 0 := by
  intro h
  have him : (1 + I * (1 + v)).re = 1 - v.im := by simp; ring
  rw [h, Complex.zero_re] at him
  linarith [(abs_le.1 (Complex.abs_im_le_norm v)).2]

lemma one_add_I_ne : (1 : ℂ) + I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma hasDerivAt_hPsi {v : ℂ} (hv : 1 + I * (1 + v) ≠ 0) :
    HasDerivAt hPsi (I + 2 / (1 + I * (1 + v)) ^ 2) v := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + I * (1 + w)) I v := by
    simpa using ((hasDerivAt_id v).const_add 1).const_mul I |>.const_add 1
  have h2 := (hasDerivAt_const v (2 * I)).div h1 hv
  have h3 := ((h1.add h2).sub_const (2 + 2 * I))
  have e : I + (0 * (1 + I * (1 + v)) - 2 * I * I) / (1 + I * (1 + v)) ^ 2 =
      I + 2 / (1 + I * (1 + v)) ^ 2 := by
    rw [show (0 : ℂ) * (1 + I * (1 + v)) - 2 * I * I = 2 by ring_nf; rw [I_sq]; ring]
  rw [e] at h3
  exact h3

lemma hasDerivAt_dPsi {v : ℂ} (hv : 1 + I * (1 + v) ≠ 0) :
    HasDerivAt (fun v : ℂ ↦ I + 2 / (1 + I * (1 + v)) ^ 2)
      (-(4 * I) / (1 + I * (1 + v)) ^ 3) v := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + I * (1 + w)) I v := by
    simpa using ((hasDerivAt_id v).const_add 1).const_mul I |>.const_add 1
  have h1s : HasDerivAt (fun w : ℂ ↦ (1 + I * (1 + w)) ^ 2) (2 * (1 + I * (1 + v)) * I) v := by
    convert h1.pow 2 using 1; simp
  have h2 := ((hasDerivAt_const v (2 : ℂ)).div h1s (pow_ne_zero 2 hv)).const_add I
  convert h2 using 1
  field_simp
  ring

lemma ev_ne : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + I * (1 + v) ≠ 0 :=
  Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun v hv ↦
    one_add_I_mul_ne (by simpa using hv)

lemma analyticAt_hPsi : AnalyticAt ℂ hPsi 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    (ev_ne.mono fun _ hv ↦ (hasDerivAt_hPsi hv).differentiableAt)

lemma hPsi_zero : hPsi 0 = 0 := by
  apply Complex.ext <;> norm_num [hPsi, Complex.div_re, Complex.div_im, Complex.normSq_apply]

lemma deriv_hPsi_zero : deriv hPsi 0 = 0 := by
  rw [(hasDerivAt_hPsi (one_add_I_mul_ne (by simp))).deriv]
  apply Complex.ext <;>
    norm_num [pow_two, Complex.div_re, Complex.div_im, Complex.normSq_apply]

lemma deriv2_hPsi_zero : deriv (deriv hPsi) 0 = -(1 - I) := by
  have he : deriv hPsi =ᶠ[𝓝 0] fun v ↦ I + 2 / (1 + I * (1 + v)) ^ 2 :=
    ev_ne.mono fun v hv ↦ (hasDerivAt_hPsi hv).deriv
  rw [he.deriv_eq, (hasDerivAt_dPsi (one_add_I_mul_ne (by simp))).deriv]
  apply Complex.ext <;>
    norm_num [pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply]

lemma re_hPsi (v : ℝ) : (hPsi v).re = -(v ^ 2 / (1 + (1 + v) ^ 2)) := by
  have hd : (1 + (1 + v) ^ 2 : ℝ) ≠ 0 := by positivity
  simp [hPsi, Complex.div_re, Complex.normSq_apply]
  field_simp
  ring

lemma continuousOn_hPsi : ContinuousOn (fun v : ℝ ↦ hPsi v) (Icc (-1) 1) := by
  refine fun v _ ↦ ((hasDerivAt_hPsi ?_).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt
  intro h; have := congrArg Complex.re h; simp at this

lemma TW_ne {s : ℂ} (hs : s ∈ TW) : s ≠ 0 := fun h ↦ by
  rw [h] at hs; simp [TW] at hs

lemma TW_eq {s : ℂ} (hs : s ∈ TW) : s = (s.re : ℂ) :=
  Complex.ext (by simp) (by simp [hs.1])

lemma TW_norm {s : ℂ} (hs : s ∈ TW) : ‖s‖ = s.re := by
  rw [TW_eq hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.2.1]; simp

lemma re_hPsi_div {s : ℂ} (hs : s ∈ TW) {v : ℝ} (hv : |v| ≤ 1) :
    (hPsi v / s).re ≤ -(1 / 5) * v ^ 2 / ‖s‖ := by
  rw [TW_norm hs]
  conv_lhs => rw [TW_eq hs]
  rw [Complex.div_ofReal_re, re_hPsi]
  have hs0 := hs.2.1
  have h1 : (1 + v) ^ 2 ≤ 4 := by nlinarith [abs_le.1 hv]
  rw [div_le_div_iff_of_pos_right hs0]
  have : v ^ 2 / 5 ≤ v ^ 2 / (1 + (1 + v) ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  linarith

lemma τW_re {v : ℝ} {s : ℂ} : (τW v s).re = Vcl * s.re / 4 := by simp [τW]

lemma τW_ne {v : ℝ} {s : ℂ} (hs : s ∈ TW) : τW v s ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [τW_re, Complex.zero_re] at this
  have := hs.2.1
  have := Vcl_ge
  have : 0 < Vcl * s.re / 4 := by positivity
  linarith

lemma continuous_AW {s : ℂ} (hs : s ∈ TW) : Continuous fun v : ℝ ↦ AW v s := by
  have hre : ∀ v : ℝ, 0 < (τW v s).re := fun v ↦ by
    rw [τW_re]; have := hs.2.1; have := Vcl_ge; positivity
  have h1 : Continuous fun v : ℝ ↦ τW v s := by unfold τW; fun_prop
  have h2 : Continuous fun v : ℝ ↦ V189.gc I (τW v s) :=
    (V189.continuousOn_gc' (by simp)).comp_continuous h1 fun v ↦ hre v
  have h3 : Continuous fun v : ℝ ↦ cexp (-(I * Vcl / (2 * τW v s))) :=
    (continuous_const.div (continuous_const.mul h1) fun v ↦
      mul_ne_zero two_ne_zero (τW_ne hs)).neg.cexp
  exact h2.mul h3

/-- The amplitude is `(2/√3)^{1/2} + O(s)` (Lemma P189 (a)). -/
lemma AW_bound : ∃ K, ∀ s ∈ TW, ∀ v : ℝ, |v| ≤ 1 → ‖AW v s - cA‖ ≤ K * ‖s‖ := by
  obtain ⟨C, hC⟩ := V189.lemmaP189_a
  refine ⟨|C| * Vcl / 4, fun s hs v hv ↦ ?_⟩
  have hV1 := Vcl_ge
  have hV2 := Vcl_le'
  have hs0 := hs.2.1
  have hs6 := hs.2.2
  set t := Vcl * s.re / 4
  have ht : 0 < t := by positivity
  have ht20 : t ≤ 1 / 20 := by simp only [t]; nlinarith
  have h15 : (2 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨ε, hε, he⟩ := hC t (1 + v) ht ht20 (by linarith [abs_le.1 hv])
    (by linarith [abs_le.1 hv])
  have hτ : τW v s = (t : ℂ) * (1 + ((1 + v : ℝ) : ℂ) * I) := rfl
  have hAW : AW v s = cA + ε := by
    rw [AW, hτ, he, mul_comm, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul, cA]
  rw [hAW, add_sub_cancel_left, TW_norm hs]
  calc ‖ε‖ ≤ C * t := hε
    _ ≤ |C| * t := by gcongr; exact le_abs_self C
    _ = |C| * Vcl / 4 * s.re := by simp only [t]; ring

/-- Lemma P188 for `𝒥` near the saddle. -/
lemma laplace_W : ∃ C, ∀ s ∈ TW, ‖s‖ ≤ 1 →
    ‖(∫ v in (-1 : ℝ)..1, AW v s * cexp (hPsi v / s)) -
      (2 * π * s / (1 - I)) ^ (1 / 2 : ℂ) * cA‖ ≤ C * (‖s‖ * √‖s‖) := by
  obtain ⟨K, hK⟩ := AW_bound
  obtain ⟨C, hC⟩ := V189.laplace_bound (Ψ := hPsi) (a := fun _ ↦ cA) (A := AW) (β := 1 - I)
    (δ := 1) (κ := 1 / 5) (K := K) (T := TW) one_pos (by norm_num) continuousOn_hPsi
    continuousOn_const analyticAt_hPsi analyticAt_const hPsi_zero deriv_hPsi_zero
    deriv2_hPsi_zero (fun _ h ↦ TW_ne h) (fun _ h _ hv ↦ re_hPsi_div h hv)
    (fun _ h ↦ (continuous_AW h).continuousOn) (fun s h v hv ↦ hK s h v hv)
  exact ⟨C, fun s hs hs1 ↦ (hC s hs hs1).2⟩

/-! ### `𝒥` -/

/-- The integrand of `𝒥`. -/
def GJ (t : ℝ) (n : ℕ) (σ : ℝ) : ℂ :=
  V189.gc I ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))

/-- `s = 4t/V`. -/
def sW (t : ℝ) : ℂ := ((4 * t / Vcl : ℝ) : ℂ)

/-- The main term of `∫ g_i e^{nτ}dσ`: `e^{(2+2i)/s}(2πs/(1 − i))^{1/2}(2/√3)^{1/2}`. -/
def Mmain (t : ℝ) : ℂ := cexp ((2 + 2 * I) / sW t) * (2 * π * sW t / (1 - I)) ^ (1 / 2 : ℂ) * cA

lemma sW_mem {t : ℝ} (ht : 0 < t) (ht24 : t ≤ 1 / 24) : sW t ∈ TW := by
  have hV := Vcl_ge
  refine ⟨by simp [sW], by simp only [sW, Complex.ofReal_re]; positivity, ?_⟩
  simp only [sW, Complex.ofReal_re]
  rw [div_le_iff₀ (by linarith)]; nlinarith

lemma sW_norm {t : ℝ} (ht : 0 < t) : ‖sW t‖ = 4 * t / Vcl := by
  have hV := Vcl_ge
  rw [sW, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma exponent_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (n : ℝ) * t ^ 2 = Vcl / 4) (v : ℝ) :
    -(I * Vcl / (2 * τW v (sW t))) + hPsi v / sW t + (2 + 2 * I) / sW t =
      n * ((t : ℂ) * (1 + ((1 + v : ℝ) : ℂ) * I)) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hV0 : Vcl ≠ 0 := hV.ne'
  have hτ : τW v (sW t) = (t : ℂ) * (1 + ((1 + v : ℝ) : ℂ) * I) := by
    simp only [τW, sW, Complex.ofReal_re]; congr 1; congr 1; field_simp
  have hne : (1 : ℂ) + ((1 + v : ℝ) : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hne' : 1 + I * (1 + (v : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hV' : (Vcl : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hn' : (n : ℂ) = Vcl / (4 * t ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht'))]
    exact_mod_cast (by linarith : (n : ℝ) * (4 * t ^ 2) = Vcl)
  rw [hτ, hn', hPsi, sW]
  push_cast
  have e : (1 : ℂ) + (1 + v) * I = 1 + I * (1 + v) := by ring
  rw [e]
  field_simp
  ring

lemma GJ_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : (n : ℝ) * t ^ 2 = Vcl / 4) (v : ℝ) :
    GJ t n (1 + v) = cexp ((2 + 2 * I) / sW t) * (AW v (sW t) * cexp (hPsi v / sW t)) := by
  have hτ : τW v (sW t) = (t : ℂ) * (1 + ((1 + v : ℝ) : ℂ) * I) := by
    have hV0 : Vcl ≠ 0 := (by linarith [Vcl_ge] : (0 : ℝ) < Vcl).ne'
    simp only [τW, sW, Complex.ofReal_re]; congr 1; congr 1; field_simp
  rw [GJ, AW, ← exponent_eq ht hn v, hτ]
  rw [Complex.exp_add, Complex.exp_add]
  push_cast
  ring

lemma norm_cexp_two_s {t : ℝ} (ht : 0 < t) :
    ‖cexp ((2 + 2 * I) / sW t)‖ = Real.exp (Vcl / (2 * t)) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  rw [Complex.norm_exp, sW, Complex.div_ofReal_re]
  congr 1; simp; field_simp; norm_num

lemma re_IV_div {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    (I * Vcl / (2 * ((t : ℂ) * (1 + σ * I)))).re = Vcl * σ / (2 * t * (1 + σ ^ 2)) := by
  have h1 : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  simp [Complex.div_re, Complex.normSq_apply]
  field_simp

lemma norm_GJ (t : ℝ) (n : ℕ) (σ : ℝ) :
    ‖GJ t n σ‖ = ‖V189.gc I ((t : ℂ) * (1 + σ * I))‖ * Real.exp (n * t) := by
  rw [GJ, norm_mul, Complex.norm_exp]; congr 2; simp

/-- `𝒥` is its main term up to `O(t^{3/2}e^{V/(2t)})`. -/
lemma Jint_main : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 24 → ∀ n : ℕ, (n : ℝ) * t ^ 2 = Vcl / 4 →
    ‖Jint t n - Mmain t‖ ≤ C * (t * √t) * Real.exp (Vcl / (2 * t)) := by
  obtain ⟨Cb, hCb⟩ := V189.lemmaP189_b
  obtain ⟨Ca, hCa⟩ := V189.lemmaP189_a
  obtain ⟨CL, hCL⟩ := laplace_W
  have hV1 := Vcl_ge
  have hV2 := Vcl_le'
  have hV : (0 : ℝ) < Vcl := by linarith
  have h15 : (2 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  have h15' : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set B2 := √(2 / √3) + |Ca|
  set K1 := 4 * |Cb| * (Nat.factorial 4 * (8 / Vcl) ^ 4)
  set K2 := 4 * B2 * (Nat.factorial 4 * (20 / Vcl) ^ 4)
  set K3 := |CL| * ((4 / Vcl) * √(4 / Vcl))
  refine ⟨K1 + K2 + K3, fun t ht ht24 n hn ↦ ?_⟩
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  have hst : t ≤ 1 := by linarith
  have hsqt : t ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hl : lamB = √15 := rfl
  have hcont := continuous_gc_line (c := I) (by simp) ht n
  have hi : ∀ a b : ℝ, IntervalIntegrable (GJ t n) volume a b := fun a b ↦
    hcont.intervalIntegrable a b
  -- splitting
  have hsplit : Jint t n = (∫ σ in (-lamB)..0, GJ t n σ) + (∫ σ in (0 : ℝ)..2, GJ t n σ) +
      ∫ σ in (2 : ℝ)..lamB, GJ t n σ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    rfl
  -- the saddle
  have hsaddle : ∫ σ in (0 : ℝ)..2, GJ t n σ = cexp ((2 + 2 * I) / sW t) *
      ∫ v in (-1 : ℝ)..1, AW v (sW t) * cexp (hPsi v / sW t) := by
    have h := intervalIntegral.integral_comp_add_left (GJ t n) (a := -1) (b := 1) (1 : ℝ)
    rw [show (1 : ℝ) + -1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ GJ_eq ht hn v
  have hsm := sW_mem ht ht24
  have hs1 : ‖sW t‖ ≤ 1 := by rw [sW_norm ht]; rw [div_le_one hV]; linarith
  have hL := hCL (sW t) hsm hs1
  rw [sW_norm ht] at hL
  -- σ ≤ 0
  have hneg : ‖∫ σ in (-lamB)..0, GJ t n σ‖ ≤ K1 * (t * √t) * Real.exp (Vcl / (2 * t)) := by
    have hb : ∀ σ ∈ Ι (-lamB) 0, ‖GJ t n σ‖ ≤
        |Cb| / t ^ 2 * Real.exp (Vcl / (8 * t)) * Real.exp (n * t) := by
      intro σ hσ
      rw [uIoc_of_le (by rw [hl]; linarith)] at hσ
      rw [norm_GJ]
      gcongr
      refine (hCb t σ ht (by linarith) ?_ hσ.2).trans ?_
      · have := hσ.1; rw [hl] at this; linarith
      · gcongr; exact le_abs_self Cb
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    refine h.trans ?_
    rw [show (0 : ℝ) - -lamB = lamB by ring, abs_of_pos (a := lamB) (by rw [hl]; positivity), hnt]
    have he := exp_neg_div_le (c := Vcl / 8) (by positivity) ht 4
    have e1 : Real.exp (Vcl / (8 * t)) * Real.exp (Vcl / (4 * t)) =
        Real.exp (-(Vcl / 8 / t)) * Real.exp (Vcl / (2 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    have hl4 : lamB ≤ 4 := by rw [hl]; exact h15'
    calc |Cb| / t ^ 2 * Real.exp (Vcl / (8 * t)) * Real.exp (Vcl / (4 * t)) * lamB
        = |Cb| / t ^ 2 * lamB * (Real.exp (-(Vcl / 8 / t)) * Real.exp (Vcl / (2 * t))) := by
          rw [mul_assoc (|Cb| / t ^ 2), e1]; ring
      _ ≤ |Cb| / t ^ 2 * 4 * (Nat.factorial 4 * (t / (Vcl / 8)) ^ 4 *
          Real.exp (Vcl / (2 * t))) := by gcongr
      _ = K1 * (t * t) * Real.exp (Vcl / (2 * t)) := by
          simp only [K1]; field_simp
      _ ≤ K1 * (t * √t) * Real.exp (Vcl / (2 * t)) := by gcongr
  -- `2 ≤ σ ≤ λ`
  have hfar : ‖∫ σ in (2 : ℝ)..lamB, GJ t n σ‖ ≤ K2 * (t * √t) * Real.exp (Vcl / (2 * t)) := by
    have hb : ∀ σ ∈ Ι 2 lamB, ‖GJ t n σ‖ ≤ B2 * Real.exp (9 * Vcl / (20 * t)) := by
      intro σ hσ
      rw [uIoc_of_le (by rw [hl]; linarith)] at hσ
      have hσ1 : 2 < σ := hσ.1
      have hσ2 : σ ≤ √15 := hσ.2
      obtain ⟨ε, hε, he⟩ := hCa t σ ht (by linarith) (by linarith) hσ2
      rw [GJ, he, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, re_IV_div ht]
      have h1 : ‖((√(2 / √3) : ℝ) : ℂ) + ε‖ ≤ B2 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have : Ca * t ≤ |Ca| := by
          calc Ca * t ≤ |Ca| * t := by gcongr; exact le_abs_self Ca
            _ ≤ |Ca| * 1 := by gcongr
            _ = |Ca| := mul_one _
        simp only [B2]; linarith
      have h2 : Vcl * σ / (2 * t * (1 + σ ^ 2)) ≤ Vcl / (5 * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 5 * σ ≤ 2 * (1 + σ ^ 2) := by nlinarith
        nlinarith [mul_pos hV ht]
      have h3 : (n * ((t : ℂ) * (1 + σ * I))).re = Vcl / (4 * t) := by
        rw [← hnt]; simp
      rw [h3]
      calc Real.exp (Vcl * σ / (2 * t * (1 + σ ^ 2))) * ‖((√(2 / √3) : ℝ) : ℂ) + ε‖ *
            Real.exp (Vcl / (4 * t))
          ≤ Real.exp (Vcl / (5 * t)) * B2 * Real.exp (Vcl / (4 * t)) := by gcongr
        _ = B2 * Real.exp (9 * Vcl / (20 * t)) := by
            rw [mul_comm (Real.exp _) B2, mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    refine h.trans ?_
    have hl4 : lamB ≤ 4 := by rw [hl]; exact h15'
    have hl2 : 2 ≤ lamB := by rw [hl]; exact h15
    rw [abs_of_nonneg (by linarith)]
    have he := exp_neg_div_le (c := Vcl / 20) (by positivity) ht 4
    have e1 : Real.exp (9 * Vcl / (20 * t)) =
        Real.exp (-(Vcl / 20 / t)) * Real.exp (Vcl / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hB2 : 0 ≤ B2 := by simp only [B2]; positivity
    calc B2 * Real.exp (9 * Vcl / (20 * t)) * (lamB - 2)
        ≤ B2 * (Nat.factorial 4 * (t / (Vcl / 20)) ^ 4 * Real.exp (Vcl / (2 * t))) * 4 := by
          rw [e1]; gcongr; linarith
      _ = K2 * (t * t ^ 3) * Real.exp (Vcl / (2 * t)) := by
          simp only [K2]; field_simp
      _ ≤ K2 * (t * √t) * Real.exp (Vcl / (2 * t)) := by
          have : t ^ 3 ≤ √t := by
            calc t ^ 3 ≤ t := by nlinarith [pow_le_one₀ ht.le hst (n := 2)]
              _ ≤ √t := hsqt
          gcongr
  -- assembly
  have hmain : ‖(∫ σ in (0 : ℝ)..2, GJ t n σ) - Mmain t‖ ≤
      K3 * (t * √t) * Real.exp (Vcl / (2 * t)) := by
    rw [hsaddle, Mmain, mul_assoc (cexp _), ← mul_sub, norm_mul, norm_cexp_two_s ht]
    have hs : (4 * t / Vcl) * √(4 * t / Vcl) = (4 / Vcl) * √(4 / Vcl) * (t * √t) := by
      rw [show 4 * t / Vcl = 4 / Vcl * t by ring, Real.sqrt_mul (by positivity)]; ring
    calc Real.exp (Vcl / (2 * t)) * ‖(∫ v in (-1 : ℝ)..1, AW v (sW t) * cexp (hPsi v / sW t)) -
          (2 * π * sW t / (1 - I)) ^ (1 / 2 : ℂ) * cA‖
        ≤ Real.exp (Vcl / (2 * t)) * (CL * ((4 * t / Vcl) * √(4 * t / Vcl))) := by gcongr
      _ ≤ Real.exp (Vcl / (2 * t)) * (|CL| * ((4 * t / Vcl) * √(4 * t / Vcl))) := by
          gcongr; exact le_abs_self CL
      _ = K3 * (t * √t) * Real.exp (Vcl / (2 * t)) := by rw [hs]; simp only [K3]; ring
  rw [hsplit]
  calc ‖(∫ σ in (-lamB)..0, GJ t n σ) + (∫ σ in (0 : ℝ)..2, GJ t n σ) +
        (∫ σ in (2 : ℝ)..lamB, GJ t n σ) - Mmain t‖
      = ‖(∫ σ in (-lamB)..0, GJ t n σ) + (∫ σ in (2 : ℝ)..lamB, GJ t n σ) +
        ((∫ σ in (0 : ℝ)..2, GJ t n σ) - Mmain t)‖ := by ring_nf
    _ ≤ ‖∫ σ in (-lamB)..0, GJ t n σ‖ + ‖∫ σ in (2 : ℝ)..lamB, GJ t n σ‖ +
        ‖(∫ σ in (0 : ℝ)..2, GJ t n σ) - Mmain t‖ := norm_add₃_le
    _ ≤ K1 * (t * √t) * Real.exp (Vcl / (2 * t)) + K2 * (t * √t) * Real.exp (Vcl / (2 * t)) +
        K3 * (t * √t) * Real.exp (Vcl / (2 * t)) := by gcongr
    _ = (K1 + K2 + K3) * (t * √t) * Real.exp (Vcl / (2 * t)) := by ring

/-! ### The main term is the parity term -/

lemma sqrt_pow_four {a : ℝ} (ha : 0 ≤ a) : √a ^ 4 = a ^ 2 := by
  rw [show √a ^ 4 = (√a ^ 2) ^ 2 by ring, Real.sq_sqrt ha]

lemma cexp_pi_four_I : cexp (((π / 4 : ℝ) : ℂ) * I) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

lemma one_add_I_eq : (1 + I : ℂ) = ((√2 : ℝ) : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I) := by
  rw [cexp_pi_four_I, ← mul_assoc, ← Complex.ofReal_mul,
    show √2 * (√2 / 2) = 1 by rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num]
  simp

/-- `(x(1 + i))^{1/2} = (x√2)^{1/2}e^{iπ/8}` for `x > 0` (principal branch). -/
lemma cpow_half_one_add_I {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) * (1 + I)) ^ (1 / 2 : ℂ) = ((√(x * √2) : ℝ) : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) := by
  set u := ((x : ℂ) * (1 + I)) ^ (1 / 2 : ℂ)
  set w := ((√(x * √2) : ℝ) : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I)
  have hu2 : u ^ 2 = (x : ℂ) * (1 + I) := by
    simp only [u]
    rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hw2 : w ^ 2 = (x : ℂ) * (1 + I) := by
    simp only [w]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (((π / 8 : ℝ) : ℂ) * I) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      cexp_pi_four_I, ← mul_assoc, ← Complex.ofReal_mul,
      show x * √2 * (√2 / 2) = x by
        rw [mul_assoc, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; ring]
  have hu : 0 < u.re := V189.re_cpow_half_pos (by simpa using hx)
  have hw : 0 < w.re := by
    simp only [w, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have : 0 < Real.cos (π / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩
    have : 0 < √(x * √2) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hsum : u + w ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have h0 : (u - w) * (u + w) = 0 := by linear_combination hu2 - hw2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hsum)

/-- The amplitude of the main term. -/
def ampW (t : ℝ) : ℝ := t / (2 * π) * √2 * √(4 * π * t / Vcl * √2) * √(2 / √3)

lemma Mmain_eq {t : ℝ} (ht : 0 < t) :
    (((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * Mmain t)) =
      ((ampW t * Real.exp (Vcl / (2 * t)) : ℝ) : ℂ) *
        cexp (((Vcl / (2 * t) + 3 * π / 8 : ℝ) : ℂ) * I) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hV' : (Vcl : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1I : (1 - I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have e1 : 2 * π * sW t / (1 - I) = ((4 * π * t / Vcl : ℝ) : ℂ) * (1 + I) := by
    rw [div_eq_iff h1I, sW]; push_cast; ring_nf; rw [I_sq]; ring
  have e2 : (2 + 2 * I) / sW t = ((Vcl / (2 * t) : ℝ) : ℂ) + ((Vcl / (2 * t) : ℝ) : ℂ) * I := by
    rw [sW]; push_cast; field_simp; ring
  have e3 : cexp (((Vcl / (2 * t) + 3 * π / 8 : ℝ) : ℂ) * I) =
      cexp (((π / 4 : ℝ) : ℂ) * I) * cexp (((Vcl / (2 * t) : ℝ) : ℂ) * I) *
        cexp (((π / 8 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Mmain, e1, e2, cpow_half_one_add_I (by positivity), Complex.exp_add, e3, cA, ampW]
  conv_lhs => rw [one_add_I_eq]
  push_cast
  ring

lemma rpow_quarter_pow_four {a : ℝ} (ha : 0 ≤ a) : (a ^ (1 / 4 : ℝ)) ^ 4 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma ampW_eq {n : ℕ} (hn : 0 < n) :
    ampW (tn Vcl n) = C0 * (n : ℝ) ^ (-(3 / 4) : ℝ) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have hsq := tn_sq hV hn0
  have hA : 0 ≤ ampW t := by unfold ampW; positivity
  have hB : 0 ≤ C0 * (n : ℝ) ^ (-(3 / 4) : ℝ) := by unfold C0; positivity
  refine (pow_left_inj₀ hA hB (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have hs3 : 0 < √3 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn34 : ((n : ℝ) ^ (-(3 / 4) : ℝ)) ^ 4 = ((n : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      show (-(3 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le,
      Real.rpow_natCast]
  have hn' : (n : ℝ) = Vcl / (4 * t ^ 2) := by field_simp; linarith
  rw [mul_pow, C0, rpow_quarter_pow_four (by positivity), hn34, ampW, mul_pow, mul_pow, mul_pow,
    sqrt_pow_four (by norm_num), sqrt_pow_four (by positivity), sqrt_pow_four (by positivity), hn']
  rw [div_pow 2 √3 2, h3]
  field_simp
  rw [h2]; norm_num

/-- The parity term: `Re[(t/(2π))(1 + i)·main] = C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8)`. -/
lemma Mmain_re {n : ℕ} (hn : 0 < n) :
    ((((tn Vcl n / (2 * π) : ℝ) : ℂ) * ((1 + I) * Mmain (tn Vcl n))).re) = W0 n := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Mmain_eq (tn_pos hV hn0), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, W0,
    sqrt_Vn hV hn0, ampW_eq hn]

/-! ### Theorem 195 -/

lemma t_pow_le {n : ℕ} (hn : 0 < n) :
    tn Vcl n * (tn Vcl n * √(tn Vcl n)) ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have hsq := tn_sq hV hn0
  have hA : 0 ≤ t * (t * √t) := by positivity
  have hB : 0 ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) := by positivity
  refine (pow_le_pow_iff_left₀ hA hB (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have h4 : ((n : ℝ) ^ (-(5 / 4) : ℝ)) ^ 4 = ((n : ℝ) ^ 5)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      show (-(5 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le,
      Real.rpow_natCast]
  rw [h4, mul_pow, mul_pow, sqrt_pow_four ht.le]
  have ht2 : t ^ 2 = Vcl / (4 * n) := by field_simp; linarith
  have e : t ^ 4 * (t ^ 4 * t ^ 2) = (t ^ 2) ^ 5 := by ring
  rw [e, ht2, div_pow, inv_eq_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : Vcl ^ 5 ≤ 4 ^ 5 := pow_le_pow_left₀ hV.le (by linarith [Vcl_le']) 5
  nlinarith [pow_pos hn0 5]

/-- `W*(n) = C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8) + O(n^{−5/4}e^{√(Vn)})`. -/
lemma Wstar_W0 : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖Wstar Vcl n - (W0 n : ℂ)‖ ≤ C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by
  obtain ⟨C, hC⟩ := Jint_main
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  refine ⟨|C| * (√2 / (2 * π)), 576, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by linarith
  have hn' : 0 < n := by exact_mod_cast hn0
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have ht24 : t ≤ 1 / 24 := by
    have h1 := tn_le_inv_sqrt (V := Vcl) (by linarith [Vcl_le']) hn0
    have h2 : (24 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
    calc t ≤ 1 / √n := h1
      _ ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) h2
  have hsq : (n : ℝ) * t ^ 2 = Vcl / 4 := tn_sq hV hn0
  have hJ := hC t ht ht24 n hsq
  have hW := Wstar_eq hV hn'
  have hM := Mmain_re hn'
  rw [hW, ← hM, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re,
    ← mul_sub, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1I : ‖(1 + I : ℂ)‖ = √2 := by
    rw [one_add_I_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [h1I]
  have hsv : √(Vcl * n) = Vcl / (2 * t) := sqrt_Vn hV hn0
  rw [← hsv] at hJ
  have hp := t_pow_le hn'
  have hE := Real.exp_pos (√(Vcl * n))
  calc t / (2 * π) * (√2 * ‖Jint t n - Mmain t‖)
      ≤ t / (2 * π) * (√2 * (C * (t * √t) * Real.exp (√(Vcl * n)))) := by gcongr
    _ ≤ t / (2 * π) * (√2 * (|C| * (t * √t) * Real.exp (√(Vcl * n)))) := by
        gcongr; exact le_abs_self C
    _ = |C| * (√2 / (2 * π)) * (t * (t * √t)) * Real.exp (√(Vcl * n)) := by ring
    _ ≤ |C| * (√2 / (2 * π)) * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by gcongr

/-- **Theorem 195** of v189.

[formalises: v189 Theorem 195]

Scope: `OE(n)` is defined concretely (`V189.OE`, a sum of partition counts) and its generating
function is proved to be `𝒪(q)`, `g₁(τ) = 𝒪(e^{−τ})` (`IsOE`). With `V = Cl₂(π/3)`,
`t_n = (V/(4n))^{1/2}`, `λ = √15`, `M*(n)` (`Mstar`) and `W*(n)` (`Wstar`) the integrals over the
segments from `t_n(1 − iλ)` to `t_n(1 + iλ)` (the arcs of `|q| = e^{−t_n}` within the angle `λt_n`
of `q = 1` and `q = −1`), and `C₀ = (V/(6π²))^{1/4}`: (i) `OE(n) = M*(n) + (−1)ⁿW*(n) +
O(e^{0.912√n})`; (ii) `W*(n) = C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8) + O(n^{−5/4}e^{√(Vn)})`, the
displayed term with the error `O(n^{−1/2})` of the bracket; (iii) the statement of §0 item 1,
`OE(n) = M*(n) + (−1)ⁿC₀n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + O(n^{−1/2})]`. The `O` are stated
as `∃ C N, ∀ n ≥ N`. The exponent `0.912` needs `V ≤ 1.01496` (`Vcl_le'`, from the Clausen series
with a telescoping tail). -/
theorem theorem195 :
    IsOE (fun n ↦ (V189.OE n : ℝ)) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n‖ ≤
        C * Real.exp (0.912 * √(n : ℝ))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖Wstar Vcl n - (W0 n : ℂ)‖ ≤ C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (W0 n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))) := by
  obtain ⟨N1, h1⟩ := rem_bound
  obtain ⟨C2, N2, h2⟩ := Wstar_W0
  refine ⟨isOE_OE, ⟨2, N1, h1⟩, ⟨C2, N2, h2⟩, ?_⟩
  obtain ⟨Ca, hCa0, hCa⟩ := rpow_le_exp_sqrt (δ := 0.088) (by norm_num) (5 / 4)
  refine ⟨2 * Ca + C2, max (max N1 N2) 1, fun n hn ↦ ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hnp : (0 : ℝ) < n := by linarith
  have hsplit : (V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (W0 n : ℂ) =
      ((V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n) +
        (-1) ^ n * (Wstar Vcl n - (W0 n : ℂ)) := by ring
  have hpow : ‖((-1 : ℂ)) ^ n‖ = 1 := by simp
  have hexp : Real.exp (0.912 * √(n : ℝ)) ≤
      Ca * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by
    have ha := hCa n hn0
    have hs : √(n : ℝ) ≤ √(Vcl * n) :=
      Real.sqrt_le_sqrt (by nlinarith [Vcl_ge])
    have hinv : (n : ℝ) ^ (-(5 / 4) : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hnp]; norm_num
    have hpos : 0 < (n : ℝ) ^ (-(5 / 4) : ℝ) := by positivity
    calc Real.exp (0.912 * √(n : ℝ))
        = (n : ℝ) ^ (-(5 / 4) : ℝ) * ((n : ℝ) ^ (5 / 4 : ℝ) * Real.exp (0.912 * √(n : ℝ))) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * (Ca * Real.exp (0.088 * √(n : ℝ)) *
          Real.exp (0.912 * √(n : ℝ))) := by gcongr
      _ = Ca * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(n : ℝ)) := by
          rw [mul_assoc Ca, ← Real.exp_add]; ring_nf
      _ ≤ Ca * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by gcongr
  rw [hsplit]
  calc ‖((V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n) +
        (-1) ^ n * (Wstar Vcl n - (W0 n : ℂ))‖
      ≤ ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n‖ +
        ‖((-1 : ℂ)) ^ n‖ * ‖Wstar Vcl n - (W0 n : ℂ)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 * Real.exp (0.912 * √(n : ℝ)) +
        1 * (C2 * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))) := by
        rw [hpow]; gcongr
        · exact h1 n hn1
        · exact h2 n hn2
    _ ≤ 2 * (Ca * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))) +
        1 * (C2 * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))) := by gcongr
    _ = (2 * Ca + C2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by ring

end MockTheta.V210
