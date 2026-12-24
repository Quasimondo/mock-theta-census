module

public import MockTheta.N71FMinus
public import MockTheta.N71FSplit
public import MockTheta.N71F2Sector
public import MockTheta.N52CAC83
import Mathlib.Tactic

/-!
# Theorem 231 of v218 and Corollaries 82 (v218) and 83 (v219)

`n71_f_thm231`: with `J(n) = ⌊√n/2⌋`, `t = √(V/(16n))`,
`c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} β_j𝔅^{½}_j(A₁, n)] + F₄(n) + O(n^{−1}e^{w})`,
`w = √(Vn)/2`, given the lemmas of v218 (P271 (b) and the bound on `β_j`), P250 of v212,
P267 (b) of v217 and Corollary 81 of v217 as hypotheses (`N71FHyp.lean`).

The circle `|q| = e^{−t}` is split (`n71_f_split`) into the sector at `q = −1` of half-width
`√224·t` (`n71_f_minus`), the sectors at `q = ±i` of half-width `√15·t` (`n71_f2_sectors_i`,
which gives `F₄(n)`) and the rest (Corollary 81, exponent `π²/180 + V/16 < 0.1265`). Every
error is `t^{−k}e^{0.1265/t}`, absorbed into `t²e^{V/(8t)} = (16/V)·n^{−1}e^{w}` since
`0.1265 < V/8`.
-/

@[expose] public section

open Complex Real Set MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.N60

/-- `Ct^{−1/2}log(1/t) ≤ 0.0065/t` for small `t`. -/
lemma n71_f_lower (C : ℝ) : ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε →
    C * t ^ (-(1 / 2 : ℝ)) * Real.log (1 / t) ≤ 0.0065 / t := by
  set δ := 0.0065 / (4 * |C| + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨min (δ ^ 4) 1, by positivity, fun t ht htε ↦ ?_⟩
  have ht1 : t ≤ 1 := htε.trans (min_le_right _ _)
  set u := √(√t)
  have hu : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 ht)
  have hu2 : √t = u ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hu4 : t = u ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hu2, Real.sq_sqrt ht.le]
  have huδ : u ≤ δ := by
    have : u ^ 4 ≤ δ ^ 4 := hu4 ▸ htε.trans (min_le_left _ _)
    exact (pow_le_pow_iff_left₀ hu.le hδ.le (by norm_num)).1 this
  have hrp : t ^ (-(1 / 2 : ℝ)) = 1 / u ^ 2 := by
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, hu2, one_div]
  have hlog : Real.log (1 / t) = 4 * Real.log (1 / u) := by
    rw [hu4, ← one_div_pow, Real.log_pow]; push_cast; ring
  have hl0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hl1 : Real.log (1 / u) ≤ 1 / u := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / u by positivity); linarith
  rw [hrp]
  nth_rewrite 2 [hu4]
  calc C * (1 / u ^ 2) * Real.log (1 / t) ≤ |C| * (1 / u ^ 2) * Real.log (1 / t) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * (1 / u ^ 2) * (4 * (1 / u)) := by rw [hlog]; gcongr
    _ = 4 * |C| * u / u ^ 4 := by field_simp
    _ ≤ 0.0065 / u ^ 4 := by
        gcongr
        calc 4 * |C| * u ≤ (4 * |C| + 1) * δ := by nlinarith [abs_nonneg C]
          _ = 0.0065 := by simp only [δ]; field_simp

/-- `t^{−k}e^{0.1265/t} ≤ A·n^{−1}e^{w}`. -/
lemma n71_f_absorb231 (k : ℕ) : ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
    (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n) ≤
      A * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by
  set δ := Vcl / 8 - 0.1265
  have hδ : 0 < δ := by have := n71_f_X_lt; simp only [δ]; linarith
  have hV := n71_f_Vpos
  refine ⟨(k + 2).factorial / δ ^ (k + 2) * (Vcl / 16), fun n hn ↦ ?_⟩
  set t := n71_f_t n
  have ht := n71_f_t_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hninv : (n : ℝ)⁻¹ = 16 / Vcl * t ^ 2 := by
    have := n71_f_t_sq hn
    field_simp; linarith
  rw [n71_f_w_eq hn, hninv]
  have hx := Real.pow_div_factorial_le_exp (x := δ * (1 / t)) (by positivity) (k + 2)
  rw [div_le_iff₀ (by positivity), mul_pow] at hx
  have hE : Real.exp (δ * (1 / t)) * Real.exp (0.1265 / t) = Real.exp (Vcl / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; simp only [δ]; field_simp; ring
  have hkey : (1 / t) ^ (k + 2) ≤ (k + 2).factorial / δ ^ (k + 2) * Real.exp (δ * (1 / t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have hp : (1 / t) ^ k = (1 / t) ^ (k + 2) * t ^ 2 := by
    rw [pow_add, mul_assoc, ← mul_pow, one_div_mul_cancel ht.ne', one_pow, mul_one]
  calc (1 / t) ^ k * Real.exp (0.1265 / t)
      = (1 / t) ^ (k + 2) * t ^ 2 * Real.exp (0.1265 / t) := by rw [hp]
    _ ≤ (k + 2).factorial / δ ^ (k + 2) * Real.exp (δ * (1 / t)) * t ^ 2 *
          Real.exp (0.1265 / t) := by gcongr
    _ = (k + 2).factorial / δ ^ (k + 2) * (Vcl / 16) *
          (16 / Vcl * t ^ 2 * (Real.exp (δ * (1 / t)) * Real.exp (0.1265 / t))) := by
        field_simp
    _ = _ := by rw [hE]

/-- Extending a bound from `n ≥ N` to `n ≥ 1` by enlarging the constant. -/
lemma n71_f_extend {f g : ℕ → ℝ} (hg : ∀ n, 1 ≤ n → 0 < g n) {N : ℕ} {K : ℝ}
    (h : ∀ n, N ≤ n → f n ≤ K * g n) : ∃ K', ∀ n, 1 ≤ n → f n ≤ K' * g n := by
  refine ⟨|K| + ∑ m ∈ Finset.Ico 1 N, |f m| / g m, fun n hn ↦ ?_⟩
  have hgn := hg n hn
  have hnn : ∀ m ∈ Finset.Ico 1 N, 0 ≤ |f m| / g m := fun m hm ↦
    div_nonneg (abs_nonneg _) (hg m (Finset.mem_Ico.1 hm).1).le
  have hS : 0 ≤ ∑ m ∈ Finset.Ico 1 N, |f m| / g m := Finset.sum_nonneg hnn
  rcases lt_or_ge n N with hnN | hnN
  · have h1 : |f n| / g n ≤ ∑ m ∈ Finset.Ico 1 N, |f m| / g m :=
      Finset.single_le_sum (f := fun m ↦ |f m| / g m) hnn (Finset.mem_Ico.2 ⟨hn, hnN⟩)
    calc f n ≤ |f n| := le_abs_self _
      _ = |f n| / g n * g n := by field_simp
      _ ≤ (|K| + ∑ m ∈ Finset.Ico 1 N, |f m| / g m) * g n := by
          gcongr; linarith [abs_nonneg K]
  · calc f n ≤ K * g n := h n hnN
      _ ≤ |K| * g n := by gcongr; exact le_abs_self K
      _ ≤ _ := by gcongr; linarith

/-- The arc at `q = −1` against the cut series. -/
lemma n71_f_minus_re (n : ℕ) (t : ℝ) (Ig : ℂ) :
    ‖(2 * π : ℂ)⁻¹ * (2 * π * ((-1) ^ n * (((((t / (2 * π) : ℝ) : ℂ) *
        ((1 + I) * Ig)).re : ℝ) : ℂ))) - (n71_f_C n : ℂ)‖ ≤
      2 * ‖((t / (2 * π) : ℝ) : ℂ) * Ig - ((√π : ℝ) : ℂ) * (n60d_s : ℂ) *
        ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j‖ := by
  set S := ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j
  set Y := ((t / (2 * π) : ℝ) : ℂ) * Ig - ((√π : ℝ) : ℂ) * (n60d_s : ℂ) * S
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hre : (((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * Ig)).re -
      √π * ((1 + I) * (n60d_s : ℂ) * S).re = ((1 + I) * Y).re := by
    have : (1 + I) * Y = ((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * Ig) -
        ((√π : ℝ) : ℂ) * ((1 + I) * (n60d_s : ℂ) * S) := by simp only [Y]; ring
    rw [this, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have he : (2 * π : ℂ)⁻¹ * (2 * π * ((-1) ^ n * (((((t / (2 * π) : ℝ) : ℂ) *
        ((1 + I) * Ig)).re : ℝ) : ℂ))) - (n71_f_C n : ℂ) =
      (-1) ^ n * ((((1 + I) * Y).re : ℝ) : ℂ) := by
    rw [← hre, n71_f_C]; field_simp; push_cast; ring
  rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have h2 : ‖(1 + I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  gcongr

/-- **Theorem 231 of v218.**
Scope: `c(n) = n55_c n` are the coefficients of `θ₄·𝒪`, `C(n) = n71_f_C n` is the series of
Conjecture 2 cut after `J(n) = ⌊√n/2⌋` terms (with `𝔅^{½}_j = n60d_B`), and the error is
`K·n^{−1}e^{√(Vn)/2}` for all `n ≥ 1`. The inputs are hypotheses: Lemma P271 (b) and the
bound `|β_j| ≤ K·j!·0.385^{−j}` of v218 (`n71_f_H271`, `n71_f_H271a`), Lemma P250 of v212 with
`ρ = 0.28`, `σ₁ = 0.2`, `κ₀ ≥ 0.157` (`n71_f_H250`), Lemma P267 (b) of v217 at `Λ = √224`
(`n71_f_H267b1`, `n71_f_H267b2`) and Corollary 81 of v217 (`n71_f_H81`). At `q = ±i` the
error of the sectors uses Theorem 227 (`n48_T227`, exponent `V/16 + V/32`) instead of
Theorem 230 (b); and the completed contour of the Hankel integrals uses the horizontal ray
`Im τ = 8t` instead of arcs. All exponents of the proof are bounded by `0.1265 < V/8`.
The version with Lemma P267 (b) and Corollary 81 discharged is `n71_f_theorem231`. -/
theorem n71_f_thm231 (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (h1 : n71_f_H267b1) (h2 : n71_f_H267b2) (h81 : n71_f_H81) :
    ∃ K, ∀ n : ℕ, 1 ≤ n → |N55.n55_c n - n71_f_C n - N44.n44_F4 n| ≤
      K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by
  obtain ⟨Cm, km, Nm, hm⟩ := n71_f_minus h271 h271a h250 h1 h2
  obtain ⟨Ki, Ni, hi⟩ := n71_f2_sectors_i
  obtain ⟨t₀, ht₀, Cr, hr⟩ := n71_f_rest_bound h81
  obtain ⟨εl, hεl, hl⟩ := n71_f_lower Cr
  obtain ⟨A, hA⟩ := n71_f_absorb231 km
  obtain ⟨A0, hA0⟩ := n71_f_absorb231 0
  obtain ⟨N₀, hN₀⟩ := n71_f_eventually_t (lt_min (lt_min ht₀ hεl) (by norm_num : (0 : ℝ) < 0.004))
  have key : ∀ n, max (max Nm Ni) N₀ ≤ n → |N55.n55_c n - n71_f_C n - N44.n44_F4 n| ≤
      (A0 + |Ki| + 2 * |Cm| * A) * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by
    intro n hn
    have hnm : Nm ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hni : Ni ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    obtain ⟨hn1, htε⟩ := hN₀ n ((le_max_right _ _).trans hn)
    set t := n71_f_t n
    have ht := n71_f_t_pos hn1
    have ht0 : t ≤ t₀ := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
    have htl : t ≤ εl := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ht4 : t ≤ 0.004 := htε.trans (min_le_right _ _)
    have hwid : (√224 + √15) * t ≤ π / 2 := by
      have h1 : √224 ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h2 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have := Real.pi_gt_three
      nlinarith
    -- the rest
    have hrest : ∀ θ, θ ∈ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
        Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪
        Icc (3 * π / 2 + √15 * t) (5 * π / 2 - √15 * t) →
        ‖n60d_F t n θ‖ ≤ Real.exp (0.1265 / t) := by
      intro θ hθ
      refine (hr n t θ ht ht0 hwid hθ).trans (Real.exp_le_exp.2 ?_)
      have := hl t ht htl
      have hnt := n71_f_nt hn1
      have hE1 := n71_f_E1
      rw [hnt]
      have e : π ^ 2 / (180 * t) + Vcl / (16 * t) = (π ^ 2 / 180 + Vcl / 16) / t := by
        field_simp
      have : (π ^ 2 / 180 + Vcl / 16) / t ≤ 0.12 / t := div_le_div_of_nonneg_right hE1 ht.le
      have e2 : 0.12 / t + 0.0065 / t = 0.1265 / t := by rw [← add_div]; norm_num
      linarith
    have hsp := n71_f_split (n := n) ht hwid hrest
    rw [n71_f_arc_minus ht n √224] at hsp
    have hmin := n71_f_minus_re n t (∫ σ in (-√224)..√224, n60d_G3 t n σ)
    have hm' := hm n hnm
    have hi' := hi n hni
    set ai := ∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ
    set a3 := ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n60d_F t n θ
    set am := 2 * π * ((-1) ^ n * (((((t / (2 * π) : ℝ) : ℂ) *
        ((1 + I) * ∫ σ in (-√224)..√224, n60d_G3 t n σ)).re : ℝ) : ℂ))
    have hid : ((N55.n55_c n - n71_f_C n - N44.n44_F4 n : ℝ) : ℂ) =
        ((N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (ai + am + a3)) +
        ((2 * π : ℂ)⁻¹ * (ai + a3) - (N44.n44_F4 n : ℂ)) +
        ((2 * π : ℂ)⁻¹ * am - (n71_f_C n : ℂ)) := by push_cast; ring
    have hW := hA n hn1
    have hW0 := hA0 n hn1
    rw [pow_zero, one_mul] at hW0
    have hpos : 0 ≤ (n : ℝ)⁻¹ * Real.exp (N44.n44_wn n) := by positivity
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
    calc ‖((N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (ai + am + a3)) +
          ((2 * π : ℂ)⁻¹ * (ai + a3) - (N44.n44_F4 n : ℂ)) +
          ((2 * π : ℂ)⁻¹ * am - (n71_f_C n : ℂ))‖
        ≤ ‖(N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (ai + am + a3)‖ +
          ‖(2 * π : ℂ)⁻¹ * (ai + a3) - (N44.n44_F4 n : ℂ)‖ +
          ‖(2 * π : ℂ)⁻¹ * am - (n71_f_C n : ℂ)‖ := norm_add₃_le
      _ ≤ Real.exp (0.1265 / t) + Ki * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) +
          2 * (Cm * (1 / t) ^ km * Real.exp (0.1265 / t)) := by
          gcongr
          exact hmin.trans (by gcongr)
      _ ≤ A0 * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) +
          |Ki| * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) +
          2 * |Cm| * (A * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n))) := by
          have h1 : Ki * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) ≤
              |Ki| * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by gcongr; exact le_abs_self Ki
          have h2 : Cm * (1 / t) ^ km * Real.exp (0.1265 / t) ≤
              |Cm| * ((1 / t) ^ km * Real.exp (0.1265 / t)) := by
            rw [← mul_assoc]; gcongr; exact le_abs_self Cm
          have h3 : |Cm| * ((1 / t) ^ km * Real.exp (0.1265 / t)) ≤
              |Cm| * (A * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n))) := by gcongr
          linarith
      _ = _ := by ring
  exact n71_f_extend (fun n hn ↦ by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity) key

lemma n71_f_F4_le {n : ℕ} (hn : 1 ≤ n) :
    |N44.n44_F4 n| ≤ (N44.n44_ap + N44.n44_am) * ((√(n : ℝ))⁻¹ * Real.exp (N44.n44_wn n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hap : 0 ≤ N44.n44_ap := Real.rpow_nonneg (by positivity) _
  have ham : 0 ≤ N44.n44_am := Real.rpow_nonneg (by
    have : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith) _
  have h2 : (√(2 * n))⁻¹ ≤ (√(n : ℝ))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 hn0) (Real.sqrt_le_sqrt (by linarith))
  have hb : |N44.n44_ap * Real.cos (N44.n44_wn n + π / 4 - π * n / 2) +
      N44.n44_am * Real.cos (N44.n44_wn n + π / 4 + π * n / 2)| ≤ N44.n44_ap + N44.n44_am := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hap, abs_of_nonneg ham]
    exact add_le_add (mul_le_of_le_one_right hap (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right ham (Real.abs_cos_le_one _))
  rw [N44.n44_F4, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.sqrt_pos.2 (by positivity))]
  calc Real.exp (N44.n44_wn n) / √(2 * n) * |N44.n44_ap * Real.cos (N44.n44_wn n + π / 4 -
        π * n / 2) + N44.n44_am * Real.cos (N44.n44_wn n + π / 4 + π * n / 2)|
      ≤ Real.exp (N44.n44_wn n) * (√(n : ℝ))⁻¹ * (N44.n44_ap + N44.n44_am) := by
        rw [div_eq_mul_inv]; gcongr
    _ = _ := by ring

/-- The `O`-statement of Corollary 82 (a) of v218: `c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{w})`,
given the hypotheses of Theorem 231 (`n71_f_thm231`). The second statement of (a), the value
`(a₊ + a₋)/√2` of the `limsup`, is not formalised. -/
theorem n71_f_cor82a_O (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (h1 : n71_f_H267b1) (h2 : n71_f_H267b2) (h81 : n71_f_H81) :
    ∃ K, ∀ n : ℕ, 1 ≤ n → |N55.n55_c n - n71_f_C n| ≤
      K * ((√(n : ℝ))⁻¹ * Real.exp (N44.n44_wn n)) := by
  obtain ⟨K, hK⟩ := n71_f_thm231 h271 h271a h250 h1 h2 h81
  refine ⟨|K| + (N44.n44_ap + N44.n44_am), fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ (√(n : ℝ))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.2 hn0) ?_
    rw [Real.sqrt_le_left hn0.le]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hE := Real.exp_pos (N44.n44_wn n)
  have h1 := hK n hn
  have h2 := n71_f_F4_le hn
  have h3 : K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) ≤
      |K| * ((√(n : ℝ))⁻¹ * Real.exp (N44.n44_wn n)) := by
    gcongr
    · exact le_abs_self K
  calc |N55.n55_c n - n71_f_C n|
      = |(N55.n55_c n - n71_f_C n - N44.n44_F4 n) + N44.n44_F4 n| := by ring_nf
    _ ≤ |N55.n55_c n - n71_f_C n - N44.n44_F4 n| + |N44.n44_F4 n| := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- **Corollary 82 (b)** of v218: with `(L1)` `−2p(n) = c(n) − (−1)ⁿV₁(n)` (Ramanujan's
identity, for arbitrary sequences `p`, `V₁`),
`−2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.
Scope: given the hypotheses of Theorem 231 (`n71_f_thm231`); explicit constant for `n ≥ 1`.
See `n71_f_corollary82b` for the version with fewer hypotheses. -/
theorem n71_f_cor82b (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (h1 : n71_f_H267b1) (h2 : n71_f_H267b2) (h81 : n71_f_H81) (V1 p : ℕ → ℝ)
    (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n) :
    ∃ K, ∀ n : ℕ, 1 ≤ n →
      |-2 * p n - (n71_f_C n + N44.n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) := by
  obtain ⟨K, hK⟩ := n71_f_thm231 h271 h271a h250 h1 h2 h81
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [hL1]
  convert hK n hn using 2
  ring

/-- **Corollary 83** of v219, both parts, with Theorem 231 proved from its lemmas:
(a) `(−1)ⁿM(n) = F₄(n)` for `n ≥ 1`; (b) `−2p(n) = C_{J(n)}(n) + O(n^{−1}e^{w})`.
Scope: `n52_ca_C83_whole` with `c = n55_c`, `C = n71_f_C` and its hypothesis `hT231`
discharged by `n71_f_thm231`; `(L1)` (Ramanujan's identity) and the theorem of Folsom, Males,
Rolen and Storzer on `V₁(n)` (`hFMRS`) stay hypotheses on arbitrary sequences `p`, `V₁`, as
in the text (both literature), and so do the lemmas of Theorem 231.
See `n71_f_corollary83` for the version with fewer hypotheses. -/
theorem n71_f_cor83 (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (h1 : n71_f_H267b1) (h2 : n71_f_H267b2) (h81 : n71_f_H81) (V1 p : ℕ → ℝ)
    (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n)
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - N44.n44_M n| ≤
      K * ((√n)⁻¹ * |N44.n44_M n| + (√n)⁻¹ * Real.exp (N44.n44_wn n / 2))) :
    (∀ n, 1 ≤ n → (-1 : ℝ) ^ n * N44.n44_M n = N44.n44_F4 n) ∧
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - n71_f_C n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  N52.n52_ca_C83_whole N55.n55_c V1 p n71_f_C hL1 (n71_f_thm231 h271 h271a h250 h1 h2 h81)
    hFMRS

end MockTheta.N71
