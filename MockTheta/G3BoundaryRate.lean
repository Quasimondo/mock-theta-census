module

public import MockTheta.G3BoundaryShift
public import MockTheta.G3Boundary
import Mathlib.Tactic

/-!
# v242 Lemma P327: the exponential rate

At `|s| = 1/6` the Appell–Lerch sum of `g₃` is `O(t^{−1/2} e^{−π²/(18T)})`, `T = k′²Bt`: split
`n = jk′ + r`, apply Poisson summation in `j`, and shift each Fourier integral to
`Im z = ±π/(3T)`, inside the pole-free strip.
-/

@[expose] public section

open Finset Complex Filter Topology Set MeasureTheory
open scoped Real FourierTransform

noncomputable section

namespace MockTheta.G3

/-- A unit `w` with `Re(w^m) ≤ 1/2` has `Re w ≤ cos(π/(3m))`. -/
lemma g3_re_le_cos {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : ‖w‖ = 1) (hwm : (w ^ m).re ≤ 1 / 2) :
    w.re ≤ Real.cos (π / (3 * m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hw' : w = cexp (arg w * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w, hw, ofReal_one, one_mul]
  have hre : w.re = Real.cos (arg w) := by rw [hw', exp_ofReal_mul_I_re, ← hw']
  have hrem : (w ^ m).re = Real.cos (m * arg w) := by
    have : w ^ m = cexp (((m * arg w : ℝ) : ℂ) * I) := by
      conv_lhs => rw [hw']
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [this, exp_ofReal_mul_I_re]
  rw [hre]
  by_contra hlt
  push Not at hlt
  have habs : |arg w| < π / (3 * m) := by
    by_contra hge
    push Not at hge
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (abs_arg_le_pi w) hge
    rw [Real.cos_abs] at this
    linarith
  have h1 : |m * arg w| < π / 3 := by
    rw [abs_mul, Nat.abs_cast]
    calc (m : ℝ) * |arg w| < m * (π / (3 * m)) := by gcongr
      _ = π / 3 := by field_simp
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
  rw [Real.cos_abs, Real.cos_pi_div_three, ← hrem] at this
  linarith

/-- The pole-free bound: for a unit `w` with `Re(w^m) ≤ 1/2` and `ρ ≥ 0`,
`‖1 − ρw‖ ≥ sin(π/(3m))`. -/
lemma g3_one_sub_ge_sin {m : ℕ} (hm : 0 < m) {w : ℂ} (hw : ‖w‖ = 1) (hwm : (w ^ m).re ≤ 1 / 2)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : Real.sin (π / (3 * m)) ≤ ‖1 - ρ * w‖ := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 ≤ π / (3 * m) := by positivity
  have hxπ : π / (3 * m) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hκ := g3_re_le_cos hm hw hwm
  have hκ0 : 0 ≤ Real.cos (π / (3 * m)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxπ⟩
  have hs0 : 0 ≤ Real.sin (π / (3 * m)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hsc := Real.sin_sq_add_cos_sq (π / (3 * m))
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, normSq_apply] at this
    nlinarith
  have hn2 : ‖1 - ρ * w‖ ^ 2 = (1 - ρ * w.re) ^ 2 + (ρ * w.im) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_im, one_im,
      mul_im, zero_sub]
    ring
  have key : Real.sin (π / (3 * m)) ^ 2 ≤ ‖1 - ρ * w‖ ^ 2 := by
    rw [hn2]
    rcases le_or_gt w.re 0 with h | h
    · nlinarith [sq_nonneg (ρ * w.im), mul_nonneg hρ (neg_nonneg.2 h)]
    · have : w.re ^ 2 ≤ Real.cos (π / (3 * m)) ^ 2 := by gcongr
      nlinarith [sq_nonneg (ρ - w.re)]
  nlinarith [norm_nonneg (1 - ρ * w)]

/-- `Re(−e(s)⁻¹ e^{iφ}) ≤ 1/2` for `|s| = 1/6`, `|φ| ≤ π/3`. -/
lemma g3_re_phase_le {s φ : ℝ} (hs : |s| = 1 / 6) (hφ : |φ| ≤ π / 3) :
    (-(g3_e s)⁻¹ * cexp (φ * I)).re ≤ 1 / 2 := by
  have he : -(g3_e s)⁻¹ * cexp (φ * I) = cexp (((φ - 2 * π * s + π : ℝ) : ℂ) * I) := by
    rw [g3_e, ← Complex.exp_neg, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, exp_ofReal_mul_I_re, Real.cos_add_pi]
  have h2 : |φ - 2 * π * s| ≤ 2 * π / 3 := by
    calc |φ - 2 * π * s| ≤ |φ| + |2 * π * s| := abs_sub _ _
      _ = |φ| + 2 * π * |s| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      _ ≤ 2 * π / 3 := by rw [hs]; linarith
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2
  rw [Real.cos_abs, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three] at this
  linarith

/-- The exponent of the numerator of `g3_Fr`: `2πisz − t(A(mz + r) + (B/2)(mz + r)²)`. -/
def g3_FrE (m : ℕ) (A : ℤ) (B : ℕ) (t s : ℝ) (r : ℕ) (z : ℂ) : ℂ :=
  2 * π * s * I * z - t * (A * (m * z + r) + B / 2 * (m * z + r) ^ 2)

/-- The block function `g_r(z)` of the addendum: `e(sz) e^{−t(A(mz+r) + (B/2)(mz+r)²)} /
(1 − D e^{(A + B/2 − B(mz+r))t})`, with `D = w_{0,r}`. -/
def g3_Fr (m : ℕ) (A : ℤ) (B : ℕ) (t s : ℝ) (D : ℂ) (r : ℕ) (z : ℂ) : ℂ :=
  cexp (g3_FrE m A B t s r z) / (1 - D * cexp ((A + B / 2 - B * (m * z + r)) * t))

lemma g3_FrE_re {m : ℕ} (hm : 0 < m) (A : ℤ) {B : ℕ} (hB : 0 < B) (t s : ℝ) (r : ℕ)
    (x y : ℝ) :
    (g3_FrE m A B t s r (x + y * I)).re =
      (-2 * π * s * y + A ^ 2 * t / (2 * B) + m ^ 2 * B * t * y ^ 2 / 2) +
        -(m ^ 2 * B * t / 2) * (x - -((r + A / B) / m)) ^ 2 := by
  have hBR : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [g3_FrE, sub_re, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im, sq, div_ofNat_re,
    div_ofNat_im]
  field_simp
  ring

lemma g3_Fr_num_norm {m : ℕ} (hm : 0 < m) (A : ℤ) {B : ℕ} (hB : 0 < B) (t s : ℝ) (r : ℕ)
    (x y : ℝ) :
    ‖cexp (g3_FrE m A B t s r (x + y * I))‖ =
      Real.exp (-2 * π * s * y + A ^ 2 * t / (2 * B) + m ^ 2 * B * t * y ^ 2 / 2) *
        Real.exp (-(m ^ 2 * B * t / 2) * (x - -((r + A / B) / m)) ^ 2) := by
  rw [Complex.norm_exp, g3_FrE_re hm A hB, Real.exp_add]

/-- The denominator of `g3_Fr` is at least `sin(π/(3m))` on the strip `|Im z| ≤ π/(3T)`. -/
lemma g3_Fr_den_ge {m : ℕ} (hm : 0 < m) (A : ℤ) (B : ℕ) {t s : ℝ} (hs : |s| = 1 / 6) {D : ℂ}
    (hD : ‖D‖ = 1) (hDm : D ^ m = -(g3_e s)⁻¹) (r : ℕ) {x y : ℝ}
    (hy : |m ^ 2 * B * t * y| ≤ π / 3) :
    Real.sin (π / (3 * m)) ≤
      ‖1 - D * cexp ((A + B / 2 - B * (m * (x + y * I) + r)) * t)‖ := by
  set ρ := Real.exp ((A + B / 2 - B * (m * x + r)) * t)
  set w := D * cexp (((-(B * m * t * y)) : ℝ) * I)
  have he : D * cexp ((A + B / 2 - B * (m * (x + y * I) + r)) * t) = ρ * w := by
    simp only [ρ, w, ofReal_exp]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
  have hw : ‖w‖ = 1 := by rw [norm_mul, hD, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hwm : (w ^ m).re ≤ 1 / 2 := by
    have : w ^ m = -(g3_e s)⁻¹ * cexp (((-(m ^ 2 * B * t * y)) : ℝ) * I) := by
      rw [mul_pow, hDm, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [this]
    exact g3_re_phase_le hs (by rwa [abs_neg])
  rw [he]
  exact g3_one_sub_ge_sin hm hw hwm (Real.exp_pos _).le

/-- The Gaussian bound for `g3_Fr` on the strip `|Im z| ≤ π/(3T)`. -/
lemma g3_Fr_norm_le {m : ℕ} (hm : 0 < m) (A : ℤ) {B : ℕ} (hB : 0 < B) {t s : ℝ}
    (hs : |s| = 1 / 6) {D : ℂ} (hD : ‖D‖ = 1) (hDm : D ^ m = -(g3_e s)⁻¹) (r : ℕ) {x y : ℝ}
    (hy : |m ^ 2 * B * t * y| ≤ π / 3) :
    ‖g3_Fr m A B t s D r (x + y * I)‖ ≤
      Real.exp (-2 * π * s * y + A ^ 2 * t / (2 * B) + m ^ 2 * B * t * y ^ 2 / 2) /
          Real.sin (π / (3 * m)) *
        Real.exp (-(m ^ 2 * B * t / 2) * (x - -((r + A / B) / m)) ^ 2) := by
  have hσ : 0 < Real.sin (π / (3 * m)) := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  rw [g3_Fr, norm_div, g3_Fr_num_norm hm A hB, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hσ (g3_Fr_den_ge hm A B hs hD hDm r hy)

lemma g3_Fr_differentiableAt {m : ℕ} (hm : 0 < m) (A : ℤ) (B : ℕ) {t s : ℝ} (hs : |s| = 1 / 6)
    {D : ℂ} (hD : ‖D‖ = 1) (hDm : D ^ m = -(g3_e s)⁻¹) (r : ℕ) {z : ℂ}
    (hz : |m ^ 2 * B * t * z.im| ≤ π / 3) : DifferentiableAt ℂ (g3_Fr m A B t s D r) z := by
  have hσ : 0 < Real.sin (π / (3 * m)) := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hne : 1 - D * cexp ((A + B / 2 - B * (m * z + r)) * t) ≠ 0 := by
    intro h0
    have := g3_Fr_den_ge hm A B (x := z.re) hs hD hDm r hz
    rw [re_add_im, h0, norm_zero] at this
    linarith
  unfold g3_Fr g3_FrE
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦
    cexp (2 * π * s * I * z - t * (A * (m * z + r) + B / 2 * (m * z + r) ^ 2))) z).div
    (by fun_prop) hne

lemma g3_sin_pos {m : ℕ} (hm : 0 < m) : 0 < Real.sin (π / (3 * m)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- The exponent inequality behind the rate: for `ν ∈ ℤ`, `|s| = 1/6`, `0 < T ≤ 1`,
`−2π²|ν − s|/(3T) + π²/(18T) ≤ −π²/(18T) − |ν|`. -/
lemma g3_rate_exponent {s : ℝ} (hs : |s| = 1 / 6) {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (ν : ℤ) :
    -(2 * π ^ 2 * |ν - s| / (3 * T)) + π ^ 2 / (18 * T) ≤ -(π ^ 2 / (18 * T)) - |(ν : ℝ)| := by
  have h12 : 2 + 8 * |(ν : ℝ)| ≤ 12 * |ν - s| := by
    rcases eq_or_ne ν 0 with h | h
    · subst h; simp [abs_neg, hs]; norm_num
    · have h1 : (1 : ℝ) ≤ |(ν : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      have := abs_sub_abs_le_abs_sub (ν : ℝ) s
      linarith
  have hπ : 4 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have hν0 := abs_nonneg (ν : ℝ)
  have key : 2 * π ^ 2 - 12 * π ^ 2 * |ν - s| + 18 * T * |(ν : ℝ)| ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h12 (sq_nonneg π), mul_le_mul_of_nonneg_right hT1 hν0,
      mul_le_mul_of_nonneg_right hπ hν0]
  rw [← sub_nonpos]
  have e : -(2 * π ^ 2 * |ν - s| / (3 * T)) + π ^ 2 / (18 * T) - (-(π ^ 2 / (18 * T)) - |(ν : ℝ)|)
      = (2 * π ^ 2 - 12 * π ^ 2 * |ν - s| + 18 * T * |(ν : ℝ)|) / (18 * T) := by
    field_simp; ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg key (by positivity)

/-- **The block sums at the boundary.** For `0 < T = m²Bt ≤ 1`, the series `Σ_j g_r(j)` converges
absolutely and `|Σ_j g_r(j)| ≤ (e^{A²t/(2B)} / sin(π/(3m))) √(2π/T) e^{−π²/(18T)} S`, `S` the sum of
`e^{−|ν|}` over `ν ∈ ℤ`: Poisson summation, and a shift of the `ν`-th Fourier integral to
`Im z = ±π/(3T)`. -/
lemma g3_Fr_sum_le {m : ℕ} (hm : 0 < m) (A : ℤ) {B : ℕ} (hB : 0 < B) {t s : ℝ} (ht : 0 < t)
    (hT1 : m ^ 2 * B * t ≤ 1) (hs : |s| = 1 / 6) {D : ℂ} (hD : ‖D‖ = 1)
    (hDm : D ^ m = -(g3_e s)⁻¹) (r : ℕ) :
    Summable (fun j : ℤ ↦ ‖g3_Fr m A B t s D r j‖) ∧
      ‖∑' j : ℤ, g3_Fr m A B t s D r j‖ ≤
        Real.exp (A ^ 2 * t / (2 * B)) / Real.sin (π / (3 * m)) *
            √(π / (m ^ 2 * B * t / 2)) * Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t)))) *
          ((1 - Real.exp (-1))⁻¹ + Real.exp (-1) * (1 - Real.exp (-1))⁻¹) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set T : ℝ := (m : ℝ) ^ 2 * B * t with hTdef
  have hT0 : 0 < T := by positivity
  have hσ := g3_sin_pos hm
  set σ := Real.sin (π / (3 * m))
  set E : ℝ := A ^ 2 * t / (2 * B)
  set x₀ : ℝ := -((r + A / B) / m)
  set f := g3_Fr m A B t s D r
  set ρ := Real.exp (-1)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have ha : 0 < T / 2 := by positivity
  set K₀ := Real.exp E / σ * √(π / (T / 2))
  have hyb : ∀ y : ℝ, |y| ≤ π / (3 * T) → |(m : ℝ) ^ 2 * B * t * y| ≤ π / 3 := fun y hy ↦ by
    rw [abs_mul, abs_of_pos hT0]
    calc T * |y| ≤ T * (π / (3 * T)) := by gcongr
      _ = π / 3 := by field_simp
  have hF : ∀ ν : ℤ, ‖𝓕 (fun x : ℝ ↦ f x) ν‖ ≤
      K₀ * Real.exp (-(π ^ 2 / (18 * T))) * ρ ^ ν.natAbs := by
    intro ν
    set c : ℝ := if (ν : ℝ) < s then π / (3 * T) else -(π / (3 * T)) with hcdef
    have hpos : 0 < π / (3 * T) := by positivity
    have hc : |c| = π / (3 * T) := by
      rw [hcdef]; split_ifs
      · exact abs_of_pos hpos
      · rw [abs_neg, abs_of_pos hpos]
    have hcν : 2 * π * ν * c - 2 * π * s * c = -(2 * π ^ 2 * |ν - s| / (3 * T)) := by
      rw [hcdef]; split_ifs with h
      · rw [abs_of_neg (by linarith)]; field_simp
      · rw [abs_of_nonneg (by linarith)]; field_simp; ring
    have hstrip : ∀ y ∈ uIcc 0 c, |y| ≤ π / (3 * T) := fun y hy ↦ by
      simpa [hc] using abs_sub_left_of_mem_uIcc hy
    have hd : ∀ z : ℂ, z.im ∈ uIcc 0 c → DifferentiableAt ℂ f z := fun z hz ↦
      g3_Fr_differentiableAt hm A B hs hD hDm r (hyb _ (hstrip _ hz))
    have hb : ∀ x y : ℝ, y ∈ uIcc 0 c → ‖f (x + y * I)‖ ≤
        Real.exp (2 * π * |s| * (π / (3 * T)) + E + T * (π / (3 * T)) ^ 2 / 2) / σ *
          Real.exp (-(T / 2) * (x - x₀) ^ 2) := fun x y hy ↦ by
      have hy' := hstrip y hy
      refine (g3_Fr_norm_le hm A hB hs hD hDm r (x := x) (hyb y hy')).trans ?_
      have h1 : -2 * π * s * y ≤ 2 * π * |s| * (π / (3 * T)) := by
        have : -(s * y) ≤ |s| * (π / (3 * T)) := by
          calc -(s * y) ≤ |s * y| := neg_le_abs _
            _ = |s| * |y| := abs_mul _ _
            _ ≤ |s| * (π / (3 * T)) := by gcongr
        nlinarith [Real.pi_pos]
      have h2 : y ^ 2 ≤ (π / (3 * T)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy' 2
      have h3 : T * y ^ 2 / 2 ≤ T * (π / (3 * T)) ^ 2 / 2 := by gcongr
      gcongr
    have hL : ∀ x : ℝ, ‖f (x + c * I)‖ ≤
        Real.exp (-2 * π * s * c + E + T * c ^ 2 / 2) / σ * Real.exp (-(T / 2) * (x - x₀) ^ 2) :=
      fun x ↦ g3_Fr_norm_le hm A hB hs hD hDm r (hyb c hc.le)
    refine (g3_fourier_shift_le ha hd hb hL ν).trans ?_
    have hc2 : T * c ^ 2 / 2 = π ^ 2 / (18 * T) := by
      rw [← sq_abs, hc]; field_simp; ring
    have hex := g3_rate_exponent hs hT0 hT1 ν
    have hle : 2 * π * ν * c + (-2 * π * s * c + E + T * c ^ 2 / 2) ≤
        E + (-(π ^ 2 / (18 * T)) - |(ν : ℝ)|) := by linarith
    have hpow : ρ ^ ν.natAbs = Real.exp (-|(ν : ℝ)|) := by
      rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]; ring_nf
    calc Real.exp (2 * π * ν * c) * (Real.exp (-2 * π * s * c + E + T * c ^ 2 / 2) / σ *
          √(π / (T / 2)))
        = Real.exp (2 * π * ν * c + (-2 * π * s * c + E + T * c ^ 2 / 2)) / σ *
          √(π / (T / 2)) := by rw [Real.exp_add (2 * π * ν * c)]; ring
      _ ≤ Real.exp (E + (-(π ^ 2 / (18 * T)) - |(ν : ℝ)|)) / σ * √(π / (T / 2)) := by
          gcongr
      _ = K₀ * Real.exp (-(π ^ 2 / (18 * T))) * ρ ^ ν.natAbs := by
          rw [hpow, Real.exp_add, Real.exp_sub, Real.exp_neg (|(ν : ℝ)|)]
          simp only [K₀]
          field_simp
  have hcont : ∀ x : ℝ, ContinuousAt f x := fun x ↦
    (g3_Fr_differentiableAt hm A B hs hD hDm r
      (by simp only [ofReal_im, mul_zero, abs_zero]; positivity)).continuousAt
  have hb0 : ∀ x : ℝ, ‖f x‖ ≤ Real.exp E / σ * Real.exp (-(T / 2) * (x - x₀) ^ 2) := fun x ↦ by
    have := g3_Fr_norm_le hm A hB (t := t) hs hD hDm r (x := x) (y := 0)
      (by simp only [mul_zero, abs_zero]; positivity)
    rw [ofReal_zero, zero_mul, add_zero] at this
    refine this.trans (le_of_eq ?_)
    rw [show (-2 * π * s * 0 + (A : ℝ) ^ 2 * t / (2 * B) + (m : ℝ) ^ 2 * B * t * 0 ^ 2 / 2) =
      A ^ 2 * t / (2 * B) by ring]
  have hS := (g3_hasSum_abs hρ0 hρ1).mul_left (K₀ * Real.exp (-(π ^ 2 / (18 * T))))
  obtain ⟨h1, h2⟩ := g3_poisson_le ha hcont hb0 hS.summable hF
  exact ⟨h1, h2.trans_eq hS.tsum_eq⟩

/-- The block phase: for `n = jm + r`, `(−X₀)ⁿ Q_{h,0}^{n²} = (−X₀)^r Q_{h,0}^{r²} e(s)^j` when
`X₀^m = e(s)` and `Q_{h,0}^m = −1`. -/
lemma g3_block_phase {m : ℕ} {X₀ Qh₀ : ℂ} (hX0 : X₀ ≠ 0) (hQh0 : Qh₀ ≠ 0) {s : ℝ}
    (hXs : X₀ ^ m = g3_e s) (hQhm : Qh₀ ^ m = -1) (j : ℤ) (r : ℕ) :
    (-X₀) ^ (j * m + r) * Qh₀ ^ ((j * m + r) ^ 2) =
      (-X₀) ^ (r : ℤ) * Qh₀ ^ ((r : ℤ) ^ 2) * cexp (2 * π * s * I * j) := by
  have hnX : -X₀ ≠ 0 := neg_ne_zero.2 hX0
  have h1 : (-X₀) ^ (j * m + r) = (-1 : ℂ) ^ (m * j) * g3_e s ^ j * (-X₀) ^ (r : ℤ) := by
    rw [zpow_add₀ hnX, mul_comm j, zpow_mul, zpow_natCast, neg_pow, hXs, mul_zpow, ← zpow_natCast,
      ← zpow_mul]
  have h2 : Qh₀ ^ ((j * m + r) ^ 2) =
      (-1 : ℂ) ^ (m * j ^ 2 + 2 * j * r) * Qh₀ ^ ((r : ℤ) ^ 2) := by
    rw [show (j * m + r) ^ 2 = m * (m * j ^ 2 + 2 * j * r) + (r : ℤ) ^ 2 by ring,
      zpow_add₀ hQh0, zpow_mul, zpow_natCast, hQhm]
  have h3 : (-1 : ℂ) ^ (m * j) * (-1 : ℂ) ^ (m * j ^ 2 + 2 * j * r) = 1 := by
    rw [← zpow_add₀ (by norm_num)]
    apply Even.neg_one_zpow
    rw [show (m : ℤ) * j + (m * j ^ 2 + 2 * j * r) = m * (j * (j + 1)) + 2 * (j * r) by ring]
    exact (Int.even_mul_succ_self j).mul_left _ |>.add (even_two_mul _)
  have h4 : g3_e s ^ j = cexp (2 * π * s * I * j) := by
    rw [g3_e, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [h1, h2, ← h4]
  linear_combination (g3_e s ^ j * (-X₀) ^ (r : ℤ) * Qh₀ ^ ((r : ℤ) ^ 2)) * h3

/-- The Appell–Lerch term at `n = jm + r` is `(−X₀)^r Q_{h,0}^{r²} g_r(j)`, with
`D = X₀⁻¹ Q_{h,0}⁻¹ Q₀^r`. -/
lemma g3_ALterm_block {m : ℕ} (hm : 0 < m) {Q₀ X₀ Qh₀ : ℂ} (hX0 : X₀ ≠ 0) (hQh0 : Qh₀ ≠ 0)
    (hQm : Q₀ ^ m = 1) {s : ℝ} (hXs : X₀ ^ m = g3_e s) (hQhm : Qh₀ ^ m = -1) (A : ℤ) (B : ℕ)
    (t : ℝ) (j : ℤ) (r : ℕ) :
    (-g3_Xt X₀ A t) ^ (j * m + r) * g3_Qht Qh₀ B t ^ ((j * m + r) ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ (j * m + r)) =
      (-X₀) ^ (r : ℤ) * Qh₀ ^ ((r : ℤ) ^ 2) * g3_Fr m A B t s (X₀⁻¹ * Qh₀⁻¹ * Q₀ ^ r) r j := by
  have hQ0 : Q₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hQm; exact zero_ne_one hQm
  rw [g3_ALterm_eq, g3_block_phase hX0 hQh0 hXs hQhm]
  have hQpow : Q₀ ^ (j * m + r) = Q₀ ^ r := by
    rw [zpow_add₀ hQ0, mul_comm j, zpow_mul, zpow_natCast, hQm, one_zpow, one_mul, zpow_natCast]
  have hnum : cexp (2 * π * s * I * j) * (g3_gr A B t (j * m + r) : ℂ) =
      cexp (g3_FrE m A B t s r j) := by
    rw [g3_gr, ofReal_exp, ← Complex.exp_add, g3_FrE]
    congr 1
    push_cast
    ring
  have hden : (g3_rho' A B t (j * m + r) : ℂ) = cexp ((A + B / 2 - B * (m * j + r)) * t) := by
    rw [g3_rho', ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hQpow, hden, mul_assoc ((-X₀) ^ (r : ℤ) * Qh₀ ^ ((r : ℤ) ^ 2)), hnum, mul_div_assoc, g3_Fr]

/-- **The exponential rate of the Appell–Lerch sum.** At `|s| = 1/6`, for `0 < T = m²Bt ≤ 1`,
`|Σ_n (−X)ⁿ Q_h^{n²} / (1 − X⁻¹ Q_h⁻¹ Qⁿ)| ≤ C t^{−1/2} e^{−π²/(18T)}`. -/
lemma g3_ALsum_rate {m B : ℕ} {Q₀ Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| = 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) : ∃ C, ∀ t : ℝ, 0 < t → m ^ 2 * B * t ≤ 1 →
      ‖∑' n : ℤ, (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)‖ ≤
        C * (√t)⁻¹ * Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t)))) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have hQh0 : Qh₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hQh]; norm_num)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hσ := g3_sin_pos hm
  set σ := Real.sin (π / (3 * m))
  set ρ := Real.exp (-1)
  set S := (1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹
  have hρ1 : ρ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hS : 0 ≤ S := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set D : ℕ → ℂ := fun r ↦ X₀⁻¹ * Qh₀⁻¹ * Q₀ ^ r
  have hD : ∀ r, ‖D r‖ = 1 := fun r ↦ by
    simp only [D, norm_mul, norm_inv, norm_pow, hX, hQh, hQ1, inv_one, one_pow, one_mul]
  have hDm : ∀ r, D r ^ m = -(g3_e s)⁻¹ := fun r ↦ by
    simp only [D, mul_pow, inv_pow, hXs, hQhm, inv_neg, inv_one, mul_neg, mul_one]
    rw [← pow_mul, mul_comm r m, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  set P : ℕ → ℂ := fun r ↦ (-X₀) ^ (r : ℤ) * Qh₀ ^ ((r : ℤ) ^ 2)
  have hP : ∀ r, ‖P r‖ = 1 := fun r ↦ by
    simp only [P, norm_mul, norm_zpow, norm_neg, hX, hQh, one_zpow, one_mul]
  refine ⟨m * (Real.exp (A ^ 2 / (2 * B)) / σ * √(2 * π / (m ^ 2 * B)) * S), fun t ht hT1 ↦ ?_⟩
  set F : ℤ → ℂ := fun n ↦ (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
    (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)
  set e : Fin m × ℤ ≃ ℤ := ((Int.divModEquiv m).trans (Equiv.prodComm ℤ (Fin m))).symm
  have hFe : ∀ p : Fin m × ℤ, F (e p) = P p.1 * g3_Fr m A B t s (D p.1) p.1 p.2 := fun p ↦
    g3_ALterm_block hm hX0 hQh0 hq.pow_eq_one hXs hQhm A B t p.2 p.1
  have hblk := fun r : Fin m ↦ g3_Fr_sum_le hm A hB ht hT1 hs (hD r) (hDm r) r
  set bd := Real.exp (A ^ 2 * t / (2 * B)) / σ * √(π / (m ^ 2 * B * t / 2)) *
    Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t)))) * S
  have hfib : ∀ r : Fin m, Summable fun j : ℤ ↦ F (e (r, j)) := fun r ↦ by
    simp only [hFe]
    exact ((hblk r).1.of_norm).mul_left _
  have hsum : Summable (F ∘ e) := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun r ↦ ?_, Summable.of_finite⟩)
    simp only [Function.comp_apply, hFe, norm_mul, hP, one_mul]
    exact (hblk r).1
  have heq : ∑' n : ℤ, F n = ∑ r : Fin m, P r * ∑' j : ℤ, g3_Fr m A B t s (D r) r j := by
    rw [← e.tsum_eq]
    rw [show (∑' p : Fin m × ℤ, F (e p)) = ∑' p : Fin m × ℤ, (F ∘ e) p from rfl,
      hsum.tsum_prod' hfib, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ hFe (r, j)
  have hbd : ‖∑' n : ℤ, F n‖ ≤ m * bd := by
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin m, ‖P r * ∑' j : ℤ, g3_Fr m A B t s (D r) r j‖ ≤ ∑ _r : Fin m, bd :=
          Finset.sum_le_sum fun r _ ↦ by rw [norm_mul, hP, one_mul]; exact (hblk r).2
      _ = m * bd := by simp
  refine hbd.trans ?_
  have ht1 : t ≤ 1 := by
    have : (1 : ℝ) ≤ m ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmR)
      (by exact_mod_cast hB)
    nlinarith
  have hE : Real.exp (A ^ 2 * t / (2 * B)) ≤ Real.exp (A ^ 2 / (2 * B)) := by
    gcongr
    calc (A : ℝ) ^ 2 * t ≤ A ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hsq : √(π / (m ^ 2 * B * t / 2)) = √(2 * π / (m ^ 2 * B)) * (√t)⁻¹ := by
    rw [show π / (m ^ 2 * B * t / 2) = 2 * π / (m ^ 2 * B) / t by field_simp,
      Real.sqrt_div (by positivity), div_eq_mul_inv]
  simp only [bd, hsq]
  have : 0 ≤ (√t)⁻¹ := by positivity
  calc (m : ℝ) * (Real.exp (A ^ 2 * t / (2 * B)) / σ * (√(2 * π / (m ^ 2 * B)) * (√t)⁻¹) *
        Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t)))) * S)
      ≤ m * (Real.exp (A ^ 2 / (2 * B)) / σ * (√(2 * π / (m ^ 2 * B)) * (√t)⁻¹) *
        Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t)))) * S) := by gcongr
    _ = _ := by ring

/-- The Appell–Lerch term at `|s| = 1/6` is `O(e^{−π²/(18m²Bt)})`: the theta prefactor is
`O(t^{1/2})` (`g3_prefactor_bound`) and the sum is `O(t^{−1/2} e^{−π²/(18m²Bt)})`
(`g3_ALsum_rate`). -/
theorem g3_AL_rate {m B : ℕ} {Q₀ Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| = 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)‖ ≤
        C * Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t)))) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, abs_zero] at hs; norm_num at hs
  obtain ⟨C1, hC1, t₁, ht₁, h1⟩ := g3_prefactor_bound hm hq hX hs.le hs0 hXs hQh hQhm A hB
  obtain ⟨C2, h2⟩ := g3_ALsum_rate hm hq hX hs hXs hQh hQhm A hB
  have hmB : (0 : ℝ) < m ^ 2 * B := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  refine ⟨C1 * (|C2| + 1), by positivity, min t₁ (1 / (m ^ 2 * B)), by positivity,
    fun t ht htt ↦ ?_⟩
  have a := h1 t ht (htt.trans (min_le_left _ _))
  have hT : (m : ℝ) ^ 2 * B * t ≤ 1 := by
    have := htt.trans (min_le_right _ _)
    rw [le_div_iff₀ hmB] at this
    linarith
  have b := h2 t ht hT
  rw [hs, sub_self, mul_zero, Real.exp_zero, mul_one] at a
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  set ex := Real.exp (-(π ^ 2 / (18 * (m ^ 2 * B * t))))
  have hex : 0 < ex := Real.exp_pos _
  rw [g3_AL, norm_mul]
  calc _ ≤ C1 * √t * (C2 * (√t)⁻¹ * ex) := mul_le_mul a b (norm_nonneg _) (by positivity)
    _ = C1 * C2 * ex := by field_simp
    _ ≤ C1 * (|C2| + 1) * ex := by gcongr; linarith [le_abs_self C2]

/-- **Lemma P327** (v242 §2): at `α ∈ {1/6, 5/6}`,
`AL_ε(X, Q) = O(exp(−π²/(18k′²Bt)))` as `t → 0⁺`; in particular `AL_ε(X, Q) → 0`.

Scope: `a, A, h ∈ ℤ`, `b, B, k ∈ ℕ` positive, `(a, b) = 1`, `(h, k) = 1`, `B ∤ A` if `b = 1`,
`k′ = k/(k, B)`, `ε = (−1)^{hB′−1}`, `q = e^{2πih/k} e^{−t}`; `AL_ε` is `g3_AL`. Proved as in the
addendum: the theta prefactor is `O(t^{1/2})` (Lemma P319 (a) at `‖α‖ = 1/6`), and after the
split `n = jk′ + r` each block sum is bounded by Poisson summation and a shift of the `ν`-th
Fourier integral to `Im z = ±π/(3T)`, giving `O(t^{−1/2} e^{−π²/(18T)})`, `T = k′²Bt`.

[formalises: v242 Lemma P327] -/
theorem lemmaP327 {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6) :
    (∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t)‖ ≤
        C * Real.exp (-(π ^ 2 / (18 * (g3_kp k B ^ 2 * B * t))))) ∧
    Tendsto (fun t ↦ g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B)
      (g3_Qh B h k t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hk0, hq, hX, ⟨s, -, hXs, hsα⟩, hQh2, hQhm, -⟩ :=
    g3_orig_hyps_le hb hab A hBA hk hhk (by rcases hα with h' | h' <;> rw [h'] <;> norm_num)
  have hs : |s| = 1 / 6 := by rw [hsα]; rcases hα with h' | h' <;> rw [h'] <;> norm_num
  have hQ1 : ‖g3_Q0 B h k‖ = 1 := hq.norm'_eq_one hk0.ne'
  have hQh : ‖g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))‖ = 1 := by
    have : ‖g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))‖ ^ 2 = 1 := by
      rw [← norm_pow, hQh2, hQ1]
    nlinarith [norm_nonneg (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))),
      sq_nonneg (‖g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))‖ - 1)]
  have e : ∀ t, g3_AL (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t) =
      g3_AL (g3_Xt (g3_X0 a b A h k) A t) (g3_Qt (g3_Q0 B h k) B t)
        (g3_Qht (g3_eps h k B * g3_e (h * g3_Bp k B / (2 * g3_kp k B))) B t) := fun t ↦ by
    rw [g3_X_eq, g3_q_pow_B hk, g3_Qh_eq]
  obtain ⟨C, hC, t₀, ht₀, hbd⟩ := g3_AL_rate hk0 hq hX hs hXs hQh hQhm A hB
  refine ⟨⟨C, hC, t₀, ht₀, fun t h0 h1 ↦ by rw [e]; exact hbd t h0 h1⟩, ?_⟩
  exact (lemmaP327_weak hb hab A hB hBA hk hhk hα).2

end MockTheta.G3

end
