module

public import MockTheta.N75B3Sec6
public import MockTheta.N75B3T233
import Mathlib.Tactic

/-!
# v221 Theorem 234: `−2p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3})`

Cauchy's formula on the circle `t = t₆ = √V/(6√n)`, from `π/3 − λt` to `7π/3 − λt` (`λ = √15`),
split into six pieces:

* the sector at `ζ = e^{iπ/3}` (`MockTheta/N75B3Sec6.lean`, given (L1)), and the sector at `ζ̄`,
  which gives the complex conjugate since `p` is real (`n75_b3_P_conj`);
* the arc `|θ − π| ≤ Σt` at `q = −1`: `−2P = θ₄𝒪 − v₁(−q)` by (L1), the first part gives
  `𝔄_Σ(n)`, and `|v₁(−q)| ≤ Ct^{−C}e^{0.02/t}` (Lemma P279 (a), `|σ| ≤ Σ ≤ 70`);
* the three pieces outside: `|P| ≤ exp(0.0275/t + Ct^{−1/2}log(1/t))` (Lemma P279 (b)) and
  `V/36 + 0.0275 < V/18`.

The main term of the two sectors is `2Re{ζ^{−n}·√π·(−i/√3)·d⁻₀·𝔅₀(B, n)}`, which is
`S₆(n) + O(n^{−1/2}e^{−x})` when `d⁻₀ = e^{iπ/4}3^{−1/12}` (`n75_b3_S6`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44

/-- `P(q̄) = conj P(q)` when `P` has real coefficients. -/
lemma n75_b3_P_conj {p : ℕ → ℝ} (hp : n75_b3_coeff p n75_b1_P) {q : ℂ} (hq : ‖q‖ < 1) :
    n75_b1_P (starRingEnd ℂ q) = starRingEnd ℂ (n75_b1_P q) := by
  have h1 := hp (starRingEnd ℂ q) (by rwa [Complex.norm_conj])
  have h2 := Complex.hasSum_conj'.2 (hp q hq)
  simp only [map_mul, Complex.conj_ofReal, map_pow] at h2
  exact h1.unique h2

/-! ### The main term -/

lemma n75_b3_rpow712 : (3 : ℝ) ^ (-(1 / 12 : ℝ)) / √3 = (3 : ℝ) ^ (-(7 / 12 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by norm_num)]; norm_num

/-- With `d⁻₀ = e^{iπ/4}3^{−1/12}`:
`2Re{ζ^{−n}√π(−i/√3)d⁻₀𝔅₀(B, n)} = S₆(n) + O(n^{−1/2}e^{−x})`. -/
lemma n75_b3_S6 {n : ℕ} (hn : 1 ≤ n)
    (hd : n75_b3_d6 = cexp (π / 4 * I) * (((3 : ℝ) ^ (-(1 / 12 : ℝ)) : ℝ) : ℂ)) :
    |2 * (cexp (-(n * π * I / 3)) * (((√π : ℝ) : ℂ) * (-I / √3) * n75_b3_d6 *
      n60d_B n75_b3_B6 n 0)).re - n75_b2_S6 n| ≤ (√(n : ℝ))⁻¹ * Real.exp (-n75_b2_x6 n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  rw [n60d_p199_c0 _ hn0, n75_b3_sqrtB hn0, hd]
  set x := √(Vcl * n) / 3 with hx
  have hxd : n75_b2_x6 n = x := rfl
  set r : ℝ := √π / √3 * (3 : ℝ) ^ (-(1 / 12 : ℝ)) / 2 / √(π * n) with hr
  have hr' : r = (3 : ℝ) ^ (-(7 / 12 : ℝ)) / (2 * √(n : ℝ)) := by
    rw [hr, Real.sqrt_mul hπ.le, ← n75_b3_rpow712]
    have : 0 < √π := Real.sqrt_pos.2 hπ
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    field_simp
  set φ1 : ℝ := n * π / 3 + π / 4 + x
  set φ2 : ℝ := n * π / 3 + π / 4 - x
  have hI : (-I : ℂ) = cexp (-(π / 2 * I)) := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have key : cexp (-(n * π * I / 3)) * (((√π : ℝ) : ℂ) * (-I / √3) *
      (cexp (π / 4 * I) * (((3 : ℝ) ^ (-(1 / 12 : ℝ)) : ℝ) : ℂ)) *
      (Complex.cosh ((x : ℂ) * (1 - I)) / ((√(π * n) : ℝ) : ℂ))) =
      (r : ℂ) * (cexp ((x : ℂ) + ((-φ1 : ℝ) : ℂ) * I) +
        cexp (((-x : ℝ) : ℂ) + ((-φ2 : ℝ) : ℂ) * I)) := by
    have h1 : cexp ((x : ℂ) + ((-φ1 : ℝ) : ℂ) * I) =
        cexp (-(n * π * I / 3)) * cexp (-(π / 2 * I)) * cexp (π / 4 * I) *
          cexp ((x : ℂ) * (1 - I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [φ1]; push_cast; ring
    have h2 : cexp (((-x : ℝ) : ℂ) + ((-φ2 : ℝ) : ℂ) * I) =
        cexp (-(n * π * I / 3)) * cexp (-(π / 2 * I)) * cexp (π / 4 * I) *
          cexp (-((x : ℂ) * (1 - I))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp only [φ2]; push_cast; ring
    have hc : Complex.cosh ((x : ℂ) * (1 - I)) =
        (cexp ((x : ℂ) * (1 - I)) + cexp (-((x : ℂ) * (1 - I)))) / 2 := by
      rw [← Complex.two_cosh]; ring
    rw [h1, h2, hc, hr, hI]
    have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
    have h4 : ((√(π * n) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < π * n)).ne'
    push_cast
    field_simp
  rw [key, hxd]
  have hre : ((r : ℂ) * (cexp ((x : ℂ) + ((-φ1 : ℝ) : ℂ) * I) +
      cexp (((-x : ℝ) : ℂ) + ((-φ2 : ℝ) : ℂ) * I))).re =
      r * (Real.exp x * Real.cos φ1 + Real.exp (-x) * Real.cos φ2) := by
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.exp_re, Complex.exp_re]
    simp [Real.cos_neg]
  rw [hre]
  have hS : n75_b2_S6 n = 2 * r * Real.exp x * Real.cos φ1 := by
    rw [n75_b2_S6, hr', hxd]
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    simp only [φ1]
    rw [show x + π * n / 3 + π / 4 = n * π / 3 + π / 4 + x by ring]
    field_simp
  rw [hS]
  have hr0 : 0 ≤ r := by rw [hr']; positivity
  have h37 : (3 : ℝ) ^ (-(7 / 12 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have e : 2 * (r * (Real.exp x * Real.cos φ1 + Real.exp (-x) * Real.cos φ2)) -
      2 * r * Real.exp x * Real.cos φ1 = 2 * r * Real.exp (-x) * Real.cos φ2 := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r * Real.exp (-x))]
  have hc := Real.abs_cos_le_one φ2
  have h2r : 2 * r ≤ (√(n : ℝ))⁻¹ := by
    rw [hr']
    have : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    rw [mul_div_assoc', div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ this]
    nlinarith
  calc 2 * r * Real.exp (-x) * |Real.cos φ2| ≤ 2 * r * Real.exp (-x) * 1 := by gcongr
    _ ≤ (√(n : ℝ))⁻¹ * Real.exp (-x) := by rw [mul_one]; gcongr

/-! ### The pieces of the circle -/

/-- The integrand of Cauchy's formula for `P` on `|q| = e^{−t}`. -/
def n75_b3_gP (t : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  n75_b1_P (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I))

lemma n75_b3_piece {g : ℝ → ℂ} {α β M : ℝ} (hαβ : α ≤ β) (hl : β - α ≤ 2 * π)
    (hg : ∀ θ ∈ Icc α β, ‖g θ‖ ≤ M) : ‖(2 * π : ℂ)⁻¹ * ∫ θ in α..β, g θ‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg α ⟨le_rfl, hαβ⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β) (C := M)
    (f := g) fun θ hθ ↦ by
      rw [uIoc_of_le hαβ] at hθ; exact hg θ ⟨hθ.1.le, hθ.2⟩
  rw [abs_of_nonneg (by linarith)] at h
  have hπ := Real.pi_pos
  rw [norm_mul, norm_inv, show ‖(2 * π : ℂ)‖ = 2 * π by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg hπ.le] ]
  calc (2 * π)⁻¹ * ‖∫ θ in α..β, g θ‖ ≤ (2 * π)⁻¹ * (M * (2 * π)) := by
        gcongr; exact h.trans (by gcongr)
    _ = M := by field_simp

lemma n75_b3_gP_conj {p : ℕ → ℝ} (hp : n75_b3_coeff p n75_b1_P) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (u : ℝ) : n75_b3_gP t n (2 * π - u) = starRingEnd ℂ (n75_b3_gP t n u) := by
  have hq : ‖cexp (-((t : ℂ) - u * I))‖ < 1 := by
    rw [n75_b3_norm_q]; exact Real.exp_lt_one_iff.2 (by linarith)
  have e1 : cexp (-((t : ℂ) - ((2 * π - u : ℝ) : ℂ) * I)) =
      starRingEnd ℂ (cexp (-((t : ℂ) - u * I))) := by
    rw [← Complex.exp_conj]
    have : -((t : ℂ) - ((2 * π - u : ℝ) : ℂ) * I) =
        starRingEnd ℂ (-((t : ℂ) - u * I)) + 2 * π * I := by
      simp [Complex.conj_ofReal]; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have e2 : cexp (n * ((t : ℂ) - ((2 * π - u : ℝ) : ℂ) * I)) =
      starRingEnd ℂ (cexp (n * ((t : ℂ) - u * I))) := by
    rw [← Complex.exp_conj]
    have : (n : ℂ) * ((t : ℂ) - ((2 * π - u : ℝ) : ℂ) * I) =
        starRingEnd ℂ ((n : ℂ) * ((t : ℂ) - u * I)) + -(n * (2 * π * I)) := by
      simp [Complex.conj_ofReal]; ring
    rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one,
      mul_one]
  rw [n75_b3_gP, n75_b3_gP, e1, e2, n75_b3_P_conj hp hq, map_mul]

lemma n75_b3_gP_sec (t : ℝ) (n : ℕ) (σ : ℝ) :
    -2 * n75_b3_gP t n (π / 3 - t * σ) = cexp (-(n * π * I / 3)) *
      (-2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) * cexp (n * n44_tau t σ)) := by
  have e1 : cexp (-((t : ℂ) - ((π / 3 - t * σ : ℝ) : ℂ) * I)) = n44_z6 * cexp (-n44_tau t σ) := by
    rw [n44_z6, ← Complex.exp_add, n44_tau]; congr 1; push_cast; ring
  have e2 : cexp (n * ((t : ℂ) - ((π / 3 - t * σ : ℝ) : ℂ) * I)) =
      cexp (-(n * π * I / 3)) * cexp (n * n44_tau t σ) := by
    rw [← Complex.exp_add, n44_tau]; congr 1; push_cast; ring
  rw [n75_b3_gP, e1, e2]; ring

/-! ### Theorem 234 -/

lemma n75_b3_dist (y d : ℝ) (m : ℤ) (h1 : d ≤ y - 2 * π * m) (h2 : y - 2 * π * m ≤ 2 * π - d) :
    ∀ j : ℤ, d ≤ |y - 2 * π * j| :=
  n71_f_dist (by positivity) m h1 h2

set_option maxHeartbeats 3200000 in
/-- Theorem 234 with the value of `d⁻₀` as a hypothesis (see `n75_b3_T234`). -/
theorem n75_b3_T234_of (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) (hL1 : n75_b1_L1)
    (hd : n75_b3_d6 = cexp (π / 4 * I) * (((3 : ℝ) ^ (-(1 / 12 : ℝ)) : ℝ) : ℂ)) :
    n75_b2_T234 p := by
  intro S hS20 hS70
  obtain ⟨Cs, Ns, hsec⟩ := n75_b3_sec6 hL1
  obtain ⟨C₂, h₂⟩ := n75_b1_P279a
  obtain ⟨t₃, ht₃, C₃, h₃⟩ := n75_b1_P279b
  have hV := n71_f_Vpos
  have hVg := n71_f_V_ge
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  obtain ⟨hl1, hl2⟩ := n75_b3_sqrt15
  set δ : ℝ := (Vcl / 36 - 0.0275) / 2 with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨ε, hε, hεs⟩ := n75_b3_small C₃ hδ
  obtain ⟨Ao, hAo⟩ := n75_b3_absorb6 0 (e := Vcl / 36 + 0.0275 + δ) (by simp only [δ]; linarith)
  set k₂ := ⌈|C₂|⌉₊
  obtain ⟨Aa, hAa⟩ := n75_b3_absorb6 k₂ (e := Vcl / 36 + 0.02) (by linarith)
  obtain ⟨N₀, hN₀⟩ := n75_b3_t6_small (ε := min (min ε t₃) (1 / 1000)) (by positivity)
  refine ⟨2 * Cs + 5 + 6 * Ao + 25 * |C₂| * Aa, max Ns N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_right hn)
  have hnNs : Ns ≤ n := le_of_max_le_left hn
  have ht := n75_b3_t6_pos hn1
  have hnt := n75_b1_nt6 hn1
  set t := n75_b2_t6 n with htdef
  have htε' : t ≤ ε := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht3 : t ≤ t₃ := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htk : t ≤ 1 / 1000 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set X := (n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n) with hX
  have hX0 : 0 < X := by positivity
  set l := √15 * t with hl
  have hl0 : 0 < l := by positivity
  have hlS : l ≤ S * t := by simp only [l]; nlinarith
  have hSt : S * t ≤ 70 * t := by nlinarith
  have h20 : 20 * t ≤ S * t := by nlinarith
  set g := n75_b3_gP t n with hgdef
  obtain ⟨hgc, hpn⟩ := n75_b3_cauchy hp ht (π / 3 - l) n
  have hgc' : Continuous g := hgc
  have hII := fun a b ↦ hgc'.intervalIntegrable (μ := volume) a b
  set a1 := π / 3 - l
  set a2 := π / 3 + l
  set a3 := π - S * t
  set a4 := π + S * t
  set a5 := 5 * π / 3 - l
  set a6 := 5 * π / 3 + l
  set Z1 := ∫ θ in a1..a2, g θ
  set O1 := ∫ θ in a2..a3, g θ
  set Ar := ∫ θ in a3..a4, g θ
  set O2 := ∫ θ in a4..a5, g θ
  set Z2 := ∫ θ in a5..a6, g θ
  set O3 := ∫ θ in a6..a1 + 2 * π, g θ
  have hsplit : ∫ θ in a1..a1 + 2 * π, g θ = Z1 + O1 + Ar + O2 + Z2 + O3 := by
    simp only [Z1, O1, Ar, O2, Z2, O3]
    rw [intervalIntegral.integral_add_adjacent_intervals (hII a1 a2) (hII a2 a3),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a3) (hII a3 a4),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a4) (hII a4 a5),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a5) (hII a5 a6),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a6) (hII a6 _)]
  have hpn' : ((p n : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ * ∫ θ in a1..a1 + 2 * π, g θ := by
    rw [hpn]; congr 1; push_cast; ring
  rw [hsplit] at hpn'
  -- the sector at `ζ̄` is the conjugate of the sector at `ζ`
  have hZ2 : Z2 = starRingEnd ℂ Z1 := by
    have h := intervalIntegral.integral_comp_sub_left (a := a1) (b := a2) g (2 * π)
    simp only [g, n75_b3_gP_conj hp ht n, intervalIntegral.intervalIntegral_conj] at h
    rw [show 2 * π - a2 = a5 by simp only [a2, a5]; ring,
      show 2 * π - a1 = a6 by simp only [a1, a6]; ring] at h
    exact h.symm
  -- the sector at `ζ`
  set Q : ℝ → ℂ := fun σ ↦ -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) *
    cexp (n * n44_tau t σ)
  set W := (2 * π : ℂ)⁻¹ * (-2 * Z1)
  have hW : W = cexp (-(n * π * I / 3)) * (((t / (2 * π) : ℝ) : ℂ) * ∫ σ in (-√15)..√15, Q σ) := by
    have h := intervalIntegral.integral_comp_sub_mul (a := -√15) (b := √15)
      (fun θ ↦ -2 * n75_b3_gP t n θ) ht.ne' (π / 3)
    simp only [n75_b3_gP_sec] at h
    rw [show π / 3 - t * √15 = a1 by simp only [a1, l]; ring,
      show π / 3 - t * -√15 = a2 by simp only [a2, l]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      Complex.real_smul] at h
    simp only [W, Z1, g, Q]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (-2 : ℂ) * ∫ θ in a1..a2, n75_b3_gP t n θ = t * (cexp (-(n * π * I / 3)) *
        ∫ σ in (-√15)..√15, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) *
          cexp (n * n44_tau t σ)) := by
      rw [h]; push_cast; field_simp
    rw [h2]; push_cast; field_simp
  have hPc : Continuous fun σ : ℝ ↦ n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) := by
    have hc := hgc'.comp (by fun_prop : Continuous fun σ : ℝ ↦ π / 3 - t * σ)
    have hc2 : Continuous fun σ : ℝ ↦ cexp (-(n * ((t : ℂ) - ((π / 3 - t * σ : ℝ) : ℂ) * I))) := by
      fun_prop
    refine (hc.mul hc2).congr fun σ ↦ ?_
    simp only [Function.comp, Pi.mul_apply, g, n75_b3_gP]
    have e1 : cexp (-((t : ℂ) - ((π / 3 - t * σ : ℝ) : ℂ) * I)) =
        n44_z6 * cexp (-n44_tau t σ) := by
      rw [n44_z6, ← Complex.exp_add, n44_tau]; congr 1; push_cast; ring
    rw [e1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hS := hsec n hnNs hPc
  set M0 := ((√π : ℝ) : ℂ) * (-I / √3) * n75_b3_d6 * n60d_B n75_b3_B6 n 0
  have hWM : ‖W - cexp (-(n * π * I / 3)) * M0‖ ≤ Cs * X := by
    rw [hW, ← mul_sub, norm_mul, Complex.norm_exp]
    have : (-(n * π * I / 3) : ℂ).re = 0 := by simp
    rw [this, Real.exp_zero, one_mul]
    exact hS
  have hmain := n75_b3_S6 hn1 hd
  have hcosh : (√(n : ℝ))⁻¹ * Real.exp (-n75_b2_x6 n) ≤ 5 * X := by
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hx0 : 0 ≤ n75_b2_x6 n := by rw [n75_b2_x6]; positivity
    have hxx : n75_b2_x6 n ^ 2 = Vcl * n / 9 := by
      rw [n75_b2_x6, div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have hxs : √(n : ℝ) ≤ 5 * Real.exp (2 * n75_b2_x6 n) := by
      have h1 := Real.pow_div_factorial_le_exp (2 * n75_b2_x6 n) (by positivity) 2
      norm_num [Nat.factorial] at h1
      have h2 : √(n : ℝ) ≤ n := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h3 : (n : ℝ) ≤ 5 * (2 * n75_b2_x6 n ^ 2) := by rw [hxx]; nlinarith
      nlinarith
    have hnn : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
      have := Real.mul_self_sqrt hn0.le
      calc (√(n : ℝ))⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by field_simp
        _ = _ := by rw [this]
    have he : Real.exp (2 * n75_b2_x6 n) * Real.exp (-n75_b2_x6 n) = Real.exp (n75_b2_x6 n) := by
      rw [← Real.exp_add]; ring_nf
    calc (√(n : ℝ))⁻¹ * Real.exp (-n75_b2_x6 n) =
        √(n : ℝ) * ((n : ℝ)⁻¹ * Real.exp (-n75_b2_x6 n)) := by
          rw [hnn]; ring
      _ ≤ 5 * Real.exp (2 * n75_b2_x6 n) * ((n : ℝ)⁻¹ * Real.exp (-n75_b2_x6 n)) := by gcongr
      _ = 5 * X := by rw [hX, ← he]; ring
  -- the arc at `q = −1`
  have hArc : ‖(2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n‖ ≤ 25 * |C₂| * Aa * X := by
    set Vt : ℝ → ℂ := fun θ ↦ n60d_F t n θ + 2 * g θ
    have hFc := n60d_continuous_F ht n
    have hVc : Continuous Vt := hFc.add (continuous_const.mul hgc')
    have hA : n75_b2_A S n = (2 * π : ℂ)⁻¹ * ∫ θ in a3..a4, n60d_F t n θ := rfl
    have e : (2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n = -((2 * π : ℂ)⁻¹ * ∫ θ in a3..a4, Vt θ) := by
      have hsum : ∫ θ in a3..a4, Vt θ = (∫ θ in a3..a4, n60d_F t n θ) + 2 * Ar := by
        simp only [Vt, Ar]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_add (hFc.intervalIntegrable _ _)
          (((continuous_const (y := (2 : ℂ))).mul hgc').intervalIntegrable _ _)
      rw [hA, hsum]; ring
    rw [e, norm_neg]
    refine n75_b3_piece (by simp only [a3, a4]; nlinarith) (by simp only [a3, a4]; nlinarith)
      fun θ hθ ↦ ?_
    have hq : ‖cexp (-((t : ℂ) - θ * I))‖ < 1 := by
      rw [n75_b3_norm_q]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hv : Vt θ = n75_b1_v1 (-cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I)) := by
      simp only [Vt, g, n75_b3_gP]
      rw [← n75_b3_F_eq ht n θ, hL1 _ hq]; ring
    rw [hv, norm_mul, n75_b3_norm_e, n75_b3_neg_q ht]
    have hσ : |(π - θ) / t| ≤ 70 := by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
      simp only [a3, a4] at hθ
      constructor <;> linarith [hθ.1, hθ.2]
    have hv2 := (h₂ t ((π - θ) / t) ht (by linarith) hσ).1
    have hE : Real.exp (0.02 / t) * Real.exp (n * t) = Real.exp ((Vcl / 36 + 0.02) / t) := by
      rw [← Real.exp_add, hnt]; congr 1; field_simp; ring
    have hk := n75_b3_rpowle (C := C₂) ht ht1
    have hAa' := hAa n hn1
    calc ‖n75_b1_v1 (cexp (-((t : ℂ) * (1 + ((π - θ) / t : ℝ) * I))))‖ * Real.exp (n * t)
        ≤ C₂ * t ^ (-C₂) * Real.exp (0.02 / t) * Real.exp (n * t) := by gcongr
      _ ≤ |C₂| * (1 / t) ^ k₂ * (Real.exp (0.02 / t) * Real.exp (n * t)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          calc C₂ * t ^ (-C₂) ≤ |C₂| * t ^ (-C₂) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.le _)
            _ ≤ |C₂| * (1 / t) ^ k₂ := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      _ = |C₂| * ((1 / t) ^ k₂ * Real.exp ((Vcl / 36 + 0.02) / t)) := by rw [hE]; ring
      _ ≤ |C₂| * (Aa * X) := mul_le_mul_of_nonneg_left hAa' (abs_nonneg _)
      _ ≤ 25 * |C₂| * Aa * X := by
          have hAX : 0 ≤ Aa * X := le_trans (by positivity) hAa'
          have : 0 ≤ |C₂| * (Aa * X) := mul_nonneg (abs_nonneg _) hAX
          linarith
  -- the three pieces outside
  have hout : ∀ θ : ℝ, (∀ j : ℤ, 20 * t ≤ |θ - π - 2 * π * j|) →
      (∀ j : ℤ, √15 * t ≤ |θ - π / 3 - 2 * π * j|) →
      (∀ j : ℤ, √15 * t ≤ |θ + π / 3 - 2 * π * j|) → ‖-2 * g θ‖ ≤ 2 * (Ao * X) := by
    intro θ h1 h2 h3
    have hP := h₃ t θ ht ht3 h1 h2 h3
    have e : cexp (-((t : ℂ) - θ * I)) = cexp (-t + θ * I) := by congr 1; ring
    have hs := hεs t ht htε'
    have hAo' := hAo n hn1
    rw [pow_zero, one_mul] at hAo'
    simp only [g, n75_b3_gP]
    rw [norm_mul, norm_mul, n75_b3_norm_e, e, show ‖(-2 : ℂ)‖ = 2 by simp]
    suffices hb : ‖n75_b1_P (cexp (-t + θ * I))‖ * Real.exp (n * t) ≤ Ao * X by linarith
    calc ‖n75_b1_P (cexp (-t + θ * I))‖ * Real.exp (n * t)
        ≤ Real.exp (0.0275 / t + C₃ * (√t)⁻¹ * Real.log (1 / t)) * Real.exp (n * t) := by gcongr
      _ ≤ Real.exp ((Vcl / 36 + 0.0275 + δ) / t) := by
          rw [← Real.exp_add, hnt]; refine Real.exp_le_exp.2 ?_
          have e2 : (Vcl / 36 + 0.0275 + δ) / t = 0.0275 / t + δ / t + Vcl / (36 * t) := by
            field_simp; ring
          linarith
      _ ≤ Ao * X := hAo'
  have hO1 : ‖(2 * π : ℂ)⁻¹ * (-2 * O1)‖ ≤ 2 * (Ao * X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine n75_b3_piece (by simp only [a2, a3, l]; nlinarith) (by simp only [a2, a3, l]; nlinarith)
      fun θ hθ ↦ hout θ ?_ ?_ ?_
    · exact n75_b3_dist _ _ (-1) (by push_cast; simp only [a2, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a3] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a2, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a3] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a2, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a3] at hθ; nlinarith [hθ.2])
  have hO2 : ‖(2 * π : ℂ)⁻¹ * (-2 * O2)‖ ≤ 2 * (Ao * X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine n75_b3_piece (by simp only [a4, a5, l]; nlinarith) (by simp only [a4, a5, l]; nlinarith)
      fun θ hθ ↦ hout θ ?_ ?_ ?_
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a4] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a5, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a4] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a5, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a4] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a5, l] at hθ; nlinarith [hθ.2])
  have hO3 : ‖(2 * π : ℂ)⁻¹ * (-2 * O3)‖ ≤ 2 * (Ao * X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine n75_b3_piece (by simp only [a6, a1, l]; nlinarith) (by simp only [a6, a1, l]; nlinarith)
      fun θ hθ ↦ hout θ ?_ ?_ ?_
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a6, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a1, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a6, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a1, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 1 (by push_cast; simp only [a6, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a1, l] at hθ; nlinarith [hθ.2])
  -- assembling
  have hpn2 : ((-2 * p n : ℝ) : ℂ) = (W + starRingEnd ℂ W) + (2 * π : ℂ)⁻¹ * (-2 * Ar) +
      ((2 * π : ℂ)⁻¹ * (-2 * O1) + (2 * π : ℂ)⁻¹ * (-2 * O2) + (2 * π : ℂ)⁻¹ * (-2 * O3)) := by
    have hcW : starRingEnd ℂ W = (2 * π : ℂ)⁻¹ * (-2 * Z2) := by
      simp only [W, hZ2, map_mul, map_inv₀, map_neg, map_ofNat, Complex.conj_ofReal]
    rw [hcW]; simp only [W]
    rw [show ((-2 * p n : ℝ) : ℂ) = -2 * ((p n : ℝ) : ℂ) by push_cast; ring, hpn']; ring
  have hWW : W + starRingEnd ℂ W = ((2 * W.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have hre : |2 * W.re - n75_b2_S6 n| ≤ 2 * (Cs * X) + 5 * X := by
    set m := cexp (-(n * π * I / 3)) * M0
    have e : 2 * W.re - n75_b2_S6 n = 2 * (W - m).re + (2 * m.re - n75_b2_S6 n) := by
      rw [Complex.sub_re]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hmain.trans hcosh))
    rw [abs_mul, abs_two]
    gcongr
    exact (Complex.abs_re_le_norm _).trans hWM
  rw [hpn2, hWW]
  calc ‖((2 * W.re : ℝ) : ℂ) + (2 * π : ℂ)⁻¹ * (-2 * Ar) +
        ((2 * π : ℂ)⁻¹ * (-2 * O1) + (2 * π : ℂ)⁻¹ * (-2 * O2) + (2 * π : ℂ)⁻¹ * (-2 * O3)) -
        n75_b2_A S n - (n75_b2_S6 n : ℂ)‖
      = ‖(((2 * W.re - n75_b2_S6 n : ℝ)) : ℂ) + ((2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n) +
        ((2 * π : ℂ)⁻¹ * (-2 * O1) + (2 * π : ℂ)⁻¹ * (-2 * O2) +
          (2 * π : ℂ)⁻¹ * (-2 * O3))‖ := by congr 1; push_cast; ring
    _ ≤ |2 * W.re - n75_b2_S6 n| + ‖(2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n‖ +
        (‖(2 * π : ℂ)⁻¹ * (-2 * O1)‖ + ‖(2 * π : ℂ)⁻¹ * (-2 * O2)‖ +
          ‖(2 * π : ℂ)⁻¹ * (-2 * O3)‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs])) le_rfl)) ?_)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * (Cs * X) + 5 * X) + 25 * |C₂| * Aa * X +
        (2 * (Ao * X) + 2 * (Ao * X) + 2 * (Ao * X)) := by
        gcongr
    _ = (2 * Cs + 5 + 6 * Ao + 25 * |C₂| * Aa) * X := by ring

end MockTheta.N75
