module

public import MockTheta.N50P343
public import MockTheta.N49B
public import MockTheta.N39Phi
public import MockTheta.N46P344
import Mathlib.Tactic

/-!
# v252 Lemma P343 for `K ≤ 2`: the whole range `|Im u| ≤ 3π`, and part (2) by inversion

Notation of v16 §1 at real `x = 1/X`, `X ≥ 2` (real), `t = −2πix`, `b = √x`: `Λ(u)` is Faddeev's
integral `fadInt x u (1/2)` on the strip `|Im u| ≤ π`, and outside the strip `1/Φ_b` is the
continuation `Ψ(y) = n29_Psi x (1/2) y` at `y = u/(2πb)` (`n29_Psi`: `e^{−Λ(u − 2πiN)}·P_N(u)`,
`N` the integer nearest to `Im u/(2π)`, `P_N` the product of the factors
`1 + p^{2j+1}e^{u/x}` of the functional equation). So the text's `−Λ(u) = S + E` is read as
`Ψ(u/(2πb)) = e^{S + E}`; on the strip this is `e^{−Λ(u)}` (`N49.n49_Psi_strip`).

* `n53_p343_Psi_eq`: `Ψ(u/(2πb)) = e^{−Λ(u − 2πiN)}·P_N(u)` with `N = n29_N u`;
* `n53_p343_P_exp`: for `|N| ≤ 2` and `e^{Re u/x} ≤ r < 1`, `P_N(u) = e^L` with
  `|L| ≤ 2(1 + (1 − r)⁻¹)e^{Re u/x}` (the factors are `1 + z`, `|z| = e^{Re u/x}`);
* `n53_p343_one` (tagged): Lemma P343 (1) for `K ≤ 2` on `Re u ≤ −δ`, `|Im u| ≤ 3π` (from
  `N50.n50_p343_one` at `u − 2πiN` and the periodicity of `Li₂(−e^u)`, `Li₀(−e^u)`);
* `n53_p343_two` (tagged): Lemma P343 (2) for `K ≤ 2` on `Re w ≥ δ`, `|Im w| ≤ 3π`, from (1) at
  `u = −w` and the inversion relation `Ψ(y)Ψ(−y)·e^{πi(x + 1/x)/12}e^{πiy²} = 1`
  (`N39.n39_inversion`, with the value `Φ_b(0)² = e^{πi(x + 1/x)/12} = e^{−t/24 + π²/(6t)}`);
* `n53_p343` (tagged): both parts.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N46
  MockTheta.N49 MockTheta.N50

/-! ### The continuation `Ψ` in terms of `Λ` and the factors `P_N` -/

lemma n53_p343_Psi_eq {x : ℝ} (hx : 0 < x) (u : ℂ) :
    n29_Psi x (1 / 2) (u / (2 * π * z9_b x)) =
      cexp (-fadInt x (u - 2 * π * I * n29_N u) (1 / 2)) * n29_P x u (n29_N u) := by
  have hb := n46_b_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hw : n29_w x (u / (2 * π * z9_b x)) = u := by rw [n29_w]; field_simp
  rw [n29_Psi, hw, n29_T]

lemma n53_p343_f_norm (x : ℝ) (u : ℂ) (j : ℤ) :
    ‖n29_f x u j - 1‖ = Real.exp (u.re / x) := by
  rw [n29_f, add_sub_cancel_left, Complex.norm_exp]
  congr 1
  have hx' : (x : ℂ) = ((x : ℝ) : ℂ) := rfl
  rw [hx', Complex.div_ofReal_re]
  simp

lemma n53_p343_log_le {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) :
    ‖Complex.log (1 + z)‖ ≤ (1 + (1 - r)⁻¹) * ‖z‖ := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz hr
  have h := norm_log_one_add_le hz1
  have h1 : 0 < 1 - ‖z‖ := by linarith
  have h2 : 0 < 1 - r := by linarith
  have h3 : (1 - ‖z‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ h2 (by linarith)
  have h4 : ‖z‖ ≤ 1 := hz1.le
  have h5 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ (1 - r)⁻¹ * ‖z‖ := by
    have : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    have h6 : 0 ≤ (1 - ‖z‖)⁻¹ := inv_nonneg.2 h1.le
    calc ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := by nlinarith [norm_nonneg z]
      _ ≤ ‖z‖ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left h3 (norm_nonneg z)
      _ = _ := by ring
  linarith

/-- One factor as an exponential. -/
lemma n53_p343_f_exp {x : ℝ} {u : ℂ} {r : ℝ} (hr : r < 1)
    (hu : Real.exp (u.re / x) ≤ r) (j : ℤ) :
    cexp (Complex.log (n29_f x u j)) = n29_f x u j ∧
      ‖Complex.log (n29_f x u j)‖ ≤ (1 + (1 - r)⁻¹) * Real.exp (u.re / x) := by
  have hn := n53_p343_f_norm x u j
  have hz : ‖n29_f x u j - 1‖ ≤ r := by rw [hn]; exact hu
  have hne : n29_f x u j ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hz
    linarith
  refine ⟨Complex.exp_log hne, ?_⟩
  have h := n53_p343_log_le hr hz
  rw [show 1 + (n29_f x u j - 1) = n29_f x u j by ring, hn] at h
  exact h

/-- `P_N(u) = e^L` with `|L| ≤ 2(1 + (1 − r)⁻¹)e^{Re u/x}` for `|N| ≤ 2`. -/
lemma n53_p343_P_exp {x : ℝ} {u : ℂ} {r : ℝ} (hr : r < 1)
    (hu : Real.exp (u.re / x) ≤ r) {N : ℤ} (hN : |N| ≤ 2) :
    ∃ L : ℂ, ‖L‖ ≤ 2 * ((1 + (1 - r)⁻¹) * Real.exp (u.re / x)) ∧ n29_P x u N = cexp L := by
  set B := (1 + (1 - r)⁻¹) * Real.exp (u.re / x) with hB
  have hB0 : 0 ≤ B := by
    have : 0 < 1 - r := by linarith
    positivity
  rw [abs_le] at hN
  unfold n29_P
  split_ifs with h0
  · refine ⟨∑ j ∈ Finset.range N.toNat, Complex.log (n29_f x u j), ?_, ?_⟩
    · calc _ ≤ ∑ j ∈ Finset.range N.toNat, ‖Complex.log (n29_f x u j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range N.toNat, B :=
            Finset.sum_le_sum fun j _ ↦ (n53_p343_f_exp hr hu j).2
        _ = N.toNat * B := by simp
        _ ≤ 2 * B := by
            gcongr
            have : N.toNat ≤ 2 := by omega
            exact_mod_cast this
    · rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ ((n53_p343_f_exp hr hu j).1).symm
  · refine ⟨-∑ k ∈ Finset.range (-N).toNat, Complex.log (n29_f x u (-1 - k)), ?_, ?_⟩
    · rw [norm_neg]
      calc _ ≤ ∑ k ∈ Finset.range (-N).toNat, ‖Complex.log (n29_f x u (-1 - k))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (-N).toNat, B :=
            Finset.sum_le_sum fun k _ ↦ (n53_p343_f_exp hr hu _).2
        _ = (-N).toNat * B := by simp
        _ ≤ 2 * B := by
            gcongr
            have : (-N).toNat ≤ 2 := by omega
            exact_mod_cast this
    · rw [Complex.exp_neg, Complex.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun k _ ↦ ((n53_p343_f_exp hr hu _).1).symm

lemma n53_p343_N_le {u : ℂ} (hu : |u.im| ≤ 3 * π) : |n29_N u| ≤ 2 := by
  have hpi := Real.pi_pos
  have h := n29_N_spec u
  rw [abs_le] at hu ⊢
  have h1 : (n29_N u : ℝ) ≤ 2 := by
    by_contra hc
    rw [not_le] at hc
    have : (3 : ℝ) ≤ n29_N u := by
      have : (2 : ℤ) < n29_N u := by exact_mod_cast hc
      exact_mod_cast this
    nlinarith
  have h2 : (-2 : ℝ) ≤ n29_N u := by
    by_contra hc
    rw [not_le] at hc
    have : (n29_N u : ℝ) ≤ -3 := by
      have : n29_N u < -2 := by exact_mod_cast hc
      have : n29_N u ≤ -3 := by omega
      exact_mod_cast this
    nlinarith
  constructor <;> [exact_mod_cast h2; exact_mod_cast h1]

lemma n53_p343_im_shift (u : ℂ) : |(u - 2 * π * I * n29_N u).im| ≤ π := by
  have h := n29_N_spec u
  rw [n29_im_shift, abs_le]
  constructor <;> linarith

lemma n53_p343_exp_shift (u : ℂ) (N : ℤ) : cexp (u - 2 * π * I * N) = cexp u := by
  rw [Complex.exp_sub, show 2 * π * I * (N : ℂ) = N * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- `e^{−δX} ≤ 6/(δX)³`. -/
lemma n53_p343_exp_le {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) :
    Real.exp (-(δ * X)) ≤ 6 / δ ^ 3 * (1 / X ^ 3) := by
  have h := Real.pow_div_factorial_le_exp (δ * X) (by positivity) 3
  have hpos : 0 < (δ * X) ^ 3 := by positivity
  rw [Real.exp_neg]
  have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  rw [show 6 / δ ^ 3 * (1 / X ^ 3) = 6 / (δ * X) ^ 3 by rw [mul_pow]; field_simp]
  rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (6 / (δ * X) ^ 3)⁻¹ = (δ * X) ^ 3 / 6 := by rw [inv_div]
    _ ≤ _ := h

lemma n53_p343_norm_t {X : ℝ} (hX : 0 < X) : ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ = 2 * π / X := by
  have hpi := Real.pi_pos
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi,
    abs_of_pos (inv_pos.2 hX)]
  field_simp

/-! ### Part (1) on the whole range `|Im u| ≤ 3π` -/

/-- **v252 Lemma P343 (1) for `K ≤ 2`**, on the whole range of the text: for every `δ > 0` there
is `C_δ > 0` such that for every real `X ≥ 2`, `x = 1/X`, `t = −2πix`, `b = √x`, and every `u`
with `Re u ≤ −δ` and `|Im u| ≤ 3π`, the continuation `Ψ` of `1/Φ_b = e^{−Λ}` satisfies
`Ψ(u/(2πb)) = exp(Li₂(−e^u)/t + E₁) = exp(Li₂(−e^u)/t + (B₂(½)/2!)·t·Li₀(−e^u) + E₂)` with
`|E₁| ≤ C_δ|t|`, `|E₂| ≤ C_δ|t|³`; i.e. `−Λ(u) = Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j−1}Li_{2−2j}(−e^u)
+ E_K`, `|E_K| ≤ C_δ|t|^{2K−1}`, `K = 1, 2`.

[formalises: v252 Lemma P343 (1 for K ≤ 2)]

Scope: `Ψ = n29_Psi x (1/2)` (Faddeev's integral on the strip, continued by the functional
equation); the text's `−Λ(u) = S + E` is the statement `Ψ = e^{S + E}` (on `|Im u| < π`,
`Ψ = e^{−Λ}` with `Λ = fadInt x u (1/2)`, `N49.n49_Psi_strip`; for `|Im u| ≤ π` see also
`N50.n50_p343_one`). `X ≥ 2` is real (the text: an integer). `Li₂ = V210.Li2`,
`Li₀(z) = z/(1 − z)`, `B₂(½)/2! = −1/24` written out. Only `K = 1, 2` (the cases v252 uses);
general `K ≥ 3` (the Bernoulli expansion of `θ/sin θ` to every order) is not formalised. -/
theorem n53_p343_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℂ, u.re ≤ -δ → |u.im| ≤ 3 * π →
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ∧
        ‖E₂‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ 3 ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (u / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) + E₁) ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (u / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) +
            -(1 / 24) * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) * (-cexp u / (1 - -cexp u)) + E₂) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hCb⟩ := n50_p343_one hδ
  set r := Real.exp (-(2 * δ)) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set B := 2 * (1 + (1 - r)⁻¹) with hB
  have hB0 : 0 ≤ B := by have : 0 < 1 - r := by linarith
                         positivity
  refine ⟨C + B * (6 / δ ^ 3) * π ^ 2, by positivity, fun X hX u hre him ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < X⁻¹ := inv_pos.2 hX0
  set x : ℝ := X⁻¹ with hxdef
  set t : ℂ := -2 * π * I * ((x : ℝ) : ℂ) with ht
  have htn : ‖t‖ = 2 * π / X := n53_p343_norm_t hX0
  set N := n29_N u with hNdef
  set u' := u - 2 * π * I * N with hu'
  have hre' : u'.re ≤ -δ := by simp [u', hre]
  have him' : |u'.im| ≤ π := n53_p343_im_shift u
  obtain ⟨h1, h2⟩ := hCb X hX u' hre' him'
  have hexp : cexp u' = cexp u := n53_p343_exp_shift u N
  rw [hexp] at h1 h2
  -- the factors
  have hux : u.re / x = u.re * X := by rw [hxdef, div_inv_eq_mul]
  have hu_le : Real.exp (u.re / x) ≤ Real.exp (-(δ * X)) := by
    rw [hux]; exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hre hX0.le])
  have hur : Real.exp (u.re / x) ≤ r := by
    refine hu_le.trans (Real.exp_le_exp.2 ?_); nlinarith [mul_le_mul_of_nonneg_left hX hδ.le]
  obtain ⟨L, hL, hP⟩ := n53_p343_P_exp hr1 hur (n53_p343_N_le him)
  have hLb : ‖L‖ ≤ B * (6 / δ ^ 3) * (1 / X ^ 3) := by
    calc ‖L‖ ≤ 2 * ((1 + (1 - r)⁻¹) * Real.exp (u.re / x)) := hL
      _ = B * Real.exp (u.re / x) := by ring
      _ ≤ B * (6 / δ ^ 3 * (1 / X ^ 3)) :=
          mul_le_mul_of_nonneg_left (hu_le.trans (n53_p343_exp_le hδ hX0)) hB0
      _ = _ := by ring
  have hX3 : 1 / X ^ 3 ≤ ‖t‖ ^ 3 := by
    rw [htn, div_pow]
    gcongr
    exact one_le_pow₀ (by linarith [Real.pi_gt_three])
  have ht3 : ‖t‖ ^ 3 ≤ π ^ 2 * ‖t‖ := by
    have : ‖t‖ ≤ π := by
      rw [htn, div_le_iff₀ hX0]; nlinarith
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h1 : ‖t‖ ^ 2 ≤ π ^ 2 := by nlinarith
    calc ‖t‖ ^ 3 = ‖t‖ ^ 2 * ‖t‖ := by ring
      _ ≤ π ^ 2 * ‖t‖ := mul_le_mul_of_nonneg_right h1 h0
  have hK : 0 ≤ B * (6 / δ ^ 3) := by positivity
  have hPsi := n53_p343_Psi_eq hx0 u
  refine ⟨(-fadInt x u' (1 / 2) - V210.Li2 (-cexp u) / t) + L,
    (-fadInt x u' (1 / 2) - (V210.Li2 (-cexp u) / t + -(1 / 24) * t * (-cexp u / (1 - -cexp u))))
      + L, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ‖-fadInt x u' (1 / 2) - V210.Li2 (-cexp u) / t‖ + ‖L‖ := norm_add_le _ _
      _ ≤ C * ‖t‖ + B * (6 / δ ^ 3) * (π ^ 2 * ‖t‖) := by
          refine add_le_add h1 (hLb.trans ?_)
          exact mul_le_mul_of_nonneg_left (hX3.trans ht3) hK
      _ = _ := by ring
  · calc _ ≤ ‖-fadInt x u' (1 / 2) -
          (V210.Li2 (-cexp u) / t + -(1 / 24) * t * (-cexp u / (1 - -cexp u)))‖ + ‖L‖ :=
          norm_add_le _ _
      _ ≤ C * ‖t‖ ^ 3 + B * (6 / δ ^ 3) * (π ^ 2 * ‖t‖ ^ 3) := by
          refine add_le_add h2 (hLb.trans ?_)
          refine mul_le_mul_of_nonneg_left (hX3.trans ?_) hK
          have : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
          nlinarith [pow_nonneg (norm_nonneg t) 3]
      _ = _ := by ring
  · rw [hPsi, hP, ← Complex.exp_add]
    congr 1
    ring
  · rw [hPsi, hP, ← Complex.exp_add]
    congr 1
    ring

/-! ### Part (2): inversion -/

/-- The constant of the inversion relation: `−πi(x + 1/x)/12 − πiy² = t/24 − π²/(6t) − w²/(2t)`
at `y = w/(2πb)`, `t = −2πix`, `b² = x`. -/
lemma n53_p343_inv_const {x : ℝ} (hx : 0 < x) (w : ℂ) :
    -(π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) - π * I * (w / (2 * π * z9_b x)) ^ 2 =
      -2 * π * I * x / 24 - π ^ 2 / (6 * (-2 * π * I * x)) -
        w ^ 2 / (2 * (-2 * π * I * x)) := by
  have hb := n46_b_ne hx
  have hb2 : z9_b (x : ℂ) ^ 2 = x := n29_b_sq (by simpa using hx)
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [div_pow, mul_pow, hb2]
  field_simp
  rw [I_sq]
  ring

/-- **v252 Lemma P343 (2) for `K ≤ 2`**: for every `δ > 0` there is `C_δ > 0` such that for every
real `X ≥ 2`, `x = 1/X`, `t = −2πix`, `b = √x`, and every `w` with `Re w ≥ δ`, `|Im w| ≤ 3π`:
`Ψ(w/(2πb)) = exp(t/24 − π²/(6t) − w²/(2t) − Li₂(−e^{−w})/t − E₁)
= exp(t/24 − π²/(6t) − w²/(2t) − [Li₂(−e^{−w})/t + (B₂(½)/2!)·t·Li₀(−e^{−w})] − E₂)`,
`|E₁| ≤ C_δ|t|`, `|E₂| ≤ C_δ|t|³` (the `E_K(−w; x)` of (1)).

[formalises: v252 Lemma P343 (2 for K ≤ 2)]

Scope: as for `n53_p343_one`: `−Λ(w) = S` is read as `Ψ(w/(2πb)) = e^S`, `Ψ = n29_Psi x (1/2)`,
real `X ≥ 2`, `K = 1, 2` only. The inversion relation with the value of `Φ_b(0)²` is
`N39.n39_inversion` (`n34_e_iPhi x = n29_Psi x (1/2)` at real `0 < x ≤ 1`). -/
theorem n53_p343_two {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ w : ℂ, δ ≤ w.re → |w.im| ≤ 3 * π →
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ∧
        ‖E₂‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ 3 ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 - π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
            - w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
            V210.Li2 (-cexp (-w)) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) - E₁) ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 - π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
            - w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
            (V210.Li2 (-cexp (-w)) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) +
              -(1 / 24) * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) * (-cexp (-w) / (1 - -cexp (-w)))) -
            E₂) := by
  obtain ⟨C, hC, hCb⟩ := n53_p343_one hδ
  refine ⟨C, hC, fun X hX w hre him ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hx0 : 0 < X⁻¹ := inv_pos.2 hX0
  have hx1 : X⁻¹ ≤ 1 := by rw [inv_le_one₀ hX0]; linarith
  set x : ℝ := X⁻¹ with hxdef
  have hre' : (-w).re ≤ -δ := by simp; linarith
  have him' : |(-w).im| ≤ 3 * π := by rwa [neg_im, abs_neg]
  obtain ⟨E₁, E₂, hE₁, hE₂, h1, h2⟩ := hCb X hX (-w) hre' him'
  refine ⟨E₁, E₂, hE₁, hE₂, ?_, ?_⟩
  all_goals
    set y := w / (2 * π * z9_b (x : ℂ)) with hy
    have hyn : -w / (2 * π * z9_b (x : ℂ)) = -y := by rw [hy, neg_div]
    rw [hyn] at h1 h2
    have hb := n29_b_real hx0
    have hyre : y.re ≠ 0 := by
      rw [hy, hb]
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      rw [show (2 * (π : ℂ) * (Real.sqrt x : ℂ)) = ((2 * π * Real.sqrt x : ℝ) : ℂ) by
        push_cast; ring, Complex.div_ofReal_re]
      have : 0 < 2 * π * Real.sqrt x := by positivity
      exact (div_pos (by linarith) this).ne'
    have hg : n29_good x y := n46_good hx0 (Or.inl hyre)
    have hg' : n29_good x (-y) := n46_good hx0 (Or.inl (by simpa using hyre))
    have hslit : ((x : ℝ) : ℂ) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left; simpa using hx0
    have hinv := n39_inversion hslit hg hg'
    have hc : n29_c (x : ℂ) = 1 / 2 := by
      rw [n29_c]
      have : (((x : ℝ) : ℂ)⁻¹).re = X := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re, hxdef, inv_inv]
      rw [this, min_eq_left (by linarith)]
    have he : ∀ z, n34_e_iPhi (x : ℂ) z = n29_Psi (x : ℂ) (1 / 2) z := by
      intro z; simp [n34_e_iPhi, hc]
    rw [he, he, n39_K0] at hinv
    have hne : n29_Psi (x : ℂ) (1 / 2) (-y) * (cexp (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) *
        cexp (π * I * y ^ 2)) ≠ 0 := by
      intro h0; rw [mul_assoc, h0, mul_zero] at hinv; exact one_ne_zero hinv.symm
    have hPsi : n29_Psi (x : ℂ) (1 / 2) y = (n29_Psi (x : ℂ) (1 / 2) (-y) *
        (cexp (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) * cexp (π * I * y ^ 2)))⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hinv)
    have hc2 := n53_p343_inv_const hx0 w
  · rw [hPsi, h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    rw [← hy] at hc2
    linear_combination hc2
  · rw [hPsi, h2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    rw [← hy] at hc2
    linear_combination hc2

/-- **v252 Lemma P343 for `K ≤ 2`**, both parts: (1) `n53_p343_one` on `Re u ≤ −δ`,
`|Im u| ≤ 3π`, and (2) `n53_p343_two` on `Re w ≥ δ`, `|Im w| ≤ 3π`, with one constant `C_δ`.

[formalises: v252 Lemma P343 (K ≤ 2)]

Scope: as for `n53_p343_one`, `n53_p343_two` (`Ψ = n29_Psi x (1/2)` for `e^{−Λ}`, real `X ≥ 2`);
general `K ≥ 3` is not formalised. -/
theorem n53_p343 {δ : ℝ} (hδ : 0 < δ) :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ u : ℂ, u.re ≤ -δ → |u.im| ≤ 3 * π →
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ∧
        ‖E₂‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ 3 ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (u / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) + E₁) ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (u / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (V210.Li2 (-cexp u) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) +
            -(1 / 24) * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) * (-cexp u / (1 - -cexp u)) + E₂)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ w : ℂ, δ ≤ w.re → |w.im| ≤ 3 * π →
      ∃ E₁ E₂ : ℂ, ‖E₁‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ∧
        ‖E₂‖ ≤ C * ‖-2 * π * I * ((X⁻¹ : ℝ) : ℂ)‖ ^ 3 ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 - π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
            - w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
            V210.Li2 (-cexp (-w)) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) - E₁) ∧
        n29_Psi ((X⁻¹ : ℝ) : ℂ) (1 / 2) (w / (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))) =
          cexp (-2 * π * I * ((X⁻¹ : ℝ) : ℂ) / 24 - π ^ 2 / (6 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))
            - w ^ 2 / (2 * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ))) -
            (V210.Li2 (-cexp (-w)) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) +
              -(1 / 24) * (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) * (-cexp (-w) / (1 - -cexp (-w)))) -
            E₂)) :=
  ⟨n53_p343_one hδ, n53_p343_two hδ⟩

end MockTheta.N53
