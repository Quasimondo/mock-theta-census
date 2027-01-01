module

public import MockTheta.N27Pair
public import MockTheta.N55BPropM2
public import QSeries.Analytic.CoshRatioCos
import Mathlib.Tactic

/-!
# v66 Theorem 52 (= v57 Observation S2) and v71 Lemma P35

Notation of v57–v71 below the axis (as in `MockTheta.N27Pair`): `Im τ < 0`, `u = −τ`,
`R = e^{−πiτ} = e^{πiu}`, `P = e^{πi/τ} = e^{−πi/u}`, `R^a = e^{−πiaτ}`, `P^a = e^{πia/τ}`,
`c(u) = (−iu)^{−1/2} = (iτ)^{−1/2}`, `Π(t) = (−t; t²)∞`, `W(t) = s₀(t) + Π(t)·𝔪(−t)`
(`n18_W`; the text's `s₀(t)` is `n18_s0 (−t)`), and
`N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw` (`N55.n55b_N2`).

* `n73b_integral_h`: `∫₀^∞ cosh(πw/2)/cosh(πw) dw = 1/√2`;
* `n73b_N2_norm_le`: `|N₂(u)| ≤ 1` (Lemma P35 (i));
* `n73b_P35_ii`, `n73b_P35_iii`: Lemma P35 (ii), (iii), from Theorem 51 of v66 and Weber's
  `𝔣(−1/u) = 𝔣(u)`;
* `n73b_theorem52`: Theorem 52 of v66, which is Observation S2 of v57 (`n73b_observationS2`).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N27 MockTheta.N55 QSeries.Analytic
  QSeries.Modular

variable {τ : ℂ}

/-! ### The integral `∫₀^∞ cosh(πw/2)/cosh(πw) dw` -/

/-- `h(w) = cosh(πw/2)/cosh(πw)`. -/
def n73b_h (w : ℝ) : ℝ := Real.cosh (π * w / 2) / Real.cosh (π * w)

lemma n73b_h_eq (w : ℝ) :
    n73b_h w = (fun y : ℝ ↦ Real.cos (0 * y) * (Real.cosh y / Real.cosh (2 * y))) (π / 2 * w) := by
  simp only [zero_mul, Real.cos_zero, one_mul, n73b_h]
  congr 2 <;> ring

lemma n73b_integrableOn_h : IntegrableOn n73b_h (Ioi 0) := by
  have h := integrableOn_cos_mul_cosh_div_cosh_two 0
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have h' := (integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ ↦ Real.cos (0 * y) * (Real.cosh y / Real.cosh (2 * y))) 0 hπ).2
      (by rw [mul_zero]; exact h)
  refine h'.congr_fun (fun w _ ↦ (n73b_h_eq w).symm) measurableSet_Ioi

/-- `∫₀^∞ cosh(πw/2)/cosh(πw) dw = 1/√2`. -/
theorem n73b_integral_h : ∫ w in Ioi (0 : ℝ), n73b_h w = 1 / √2 := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have h := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ Real.cos (0 * y) * (Real.cosh y / Real.cosh (2 * y))) 0 hπ
  rw [mul_zero, integral_Ioi_cos_mul_cosh_div_cosh_two 0] at h
  simp only [mul_zero, zero_div, Real.cosh_zero, div_one, smul_eq_mul] at h
  rw [integral_congr_ae (Filter.Eventually.of_forall n73b_h_eq), h]
  have hs : (0 : ℝ) < √2 := by positivity
  field_simp

/-- **Lemma P35 (i)**: `|N₂(u)| ≤ 1` for `Im u > 0`. -/
theorem n73b_N2_norm_le {u : ℂ} (hu : 0 < u.im) : ‖n55b_N2 u‖ ≤ 1 := by
  have hb : ∀ w : ℝ, ‖cexp (π * I * u * (w : ℂ) ^ 2 / 2) * cosh (π * w / 2) / cosh (π * w)‖ ≤
      n73b_h w := by
    intro w
    have e1 : cosh ((π : ℂ) * w / 2) = ((Real.cosh (π * w / 2) : ℝ) : ℂ) := by
      push_cast; rfl
    have e2 : cosh ((π : ℂ) * w) = ((Real.cosh (π * w) : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, e2, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _), n73b_h,
      Complex.norm_exp]
    have hre : (π * I * u * (w : ℂ) ^ 2 / 2).re = -(π * u.im * w ^ 2 / 2) := by
      simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      ring
    rw [hre]
    have he : Real.exp (-(π * u.im * w ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ π * u.im * w ^ 2 / 2 := by positivity
      linarith
    have hc : 0 ≤ Real.cosh (π * w / 2) / Real.cosh (π * w) :=
      div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
    calc Real.exp (-(π * u.im * w ^ 2 / 2)) * Real.cosh (π * w / 2) / Real.cosh (π * w)
        = Real.exp (-(π * u.im * w ^ 2 / 2)) * (Real.cosh (π * w / 2) / Real.cosh (π * w)) := by
          ring
      _ ≤ 1 * (Real.cosh (π * w / 2) / Real.cosh (π * w)) := by gcongr
      _ = _ := one_mul _
  have hI := norm_integral_le_of_norm_le n73b_integrableOn_h
    (Filter.Eventually.of_forall hb)
  rw [n73b_integral_h] at hI
  rw [n55b_N2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs : (0 : ℝ) < √2 := by positivity
  calc √2 * ‖∫ w in Ioi (0 : ℝ), cexp (π * I * u * (w : ℂ) ^ 2 / 2) * cosh (π * w / 2) /
        cosh (π * w)‖ ≤ √2 * (1 / √2) := by gcongr
    _ = 1 := by field_simp

/-! ### Lemma P35 (ii), (iii) and Theorem 52 -/

lemma n73b_exp_a (τ : ℂ) (k : ℕ) (x : ℂ) (h : x = k * (π * I * τ / 24)) :
    cexp x = cexp (π * I * τ / 24) ^ k := by
  rw [h, Complex.exp_nat_mul]

lemma n73b_exp_b (k : ℕ) (x : ℂ) (h : x = k * (π * I / (24 * τ))) :
    cexp x = cexp (π * I / (24 * τ)) ^ k := by
  rw [h, Complex.exp_nat_mul]

/-- `(iτ)^{−1/2} = −i·c` for `Im τ < 0`. -/
lemma n73b_cpow_neg_half (hτ : τ.im < 0) : (I * τ) ^ (-(1 / 2) : ℂ) = -I * n27_cc τ := by
  have h := n27_g_sqrt_cc hτ
  have h0 : (I * τ) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h; exact I_ne_zero h.symm
  rw [Complex.cpow_neg]
  field_simp
  linear_combination I * h + I_sq

/-- Theorem 51 of v66 at `u = −τ`, in the variables `R`, `P`:
`R^{−1/8}𝔪(−R) + (iτ)^{−1/2}·P^{−1/8}𝔪(−P) = N₂(−τ)`. -/
lemma n73b_thm51_tau (hτ : τ.im < 0) :
    cexp (π * I * τ / 8) * n14_frakm (-n27_R τ) +
      (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I / (8 * τ))) * n14_frakm (-n27_P τ) =
        n55b_N2 (-τ) := by
  have h := n55b_theorem51 (u := -τ) (by simpa using hτ)
  have h0 := n27_g_ne_zero hτ
  rw [show -I * -τ = I * τ by ring] at h
  have e1 : cexp (-(π * I * -τ / 8)) = cexp (π * I * τ / 8) := by congr 1; ring
  have e2 : cexp (π * I * -τ) = n27_R τ := by rw [n27_R]; congr 1; ring
  have e3 : cexp (π * I / (8 * -τ)) = cexp (-(π * I / (8 * τ))) := by
    congr 1; field_simp
  have e4 : cexp (-(π * I / -τ)) = n27_P τ := by rw [n27_P]; congr 1; field_simp
  rw [e1, e2, e3, e4] at h
  exact h

/-- **Lemma P35 (ii)** (in `τ = −u`): `𝔪(−R) = R^{1/8}·N₂(u) − c(u)·(R/P)^{1/8}·𝔪(−P)`, with
`R^{1/8} = e^{−πiτ/8}`, `(R/P)^{1/8} = e^{−πi(τ + 1/τ)/8}`, `c(u) = (iτ)^{−1/2}`. -/
theorem n73b_P35_ii (hτ : τ.im < 0) :
    n14_frakm (-n27_R τ) = cexp (-(π * I * τ / 8)) * n55b_N2 (-τ) -
      (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 8)) * n14_frakm (-n27_P τ) := by
  have h := n73b_thm51_tau hτ
  have h0 := n27_g_ne_zero hτ
  have e1 : cexp (-(π * I * τ / 8)) * cexp (π * I * τ / 8) = 1 := by
    rw [← Complex.exp_add]; simp
  have e2 : cexp (-(π * I * τ / 8)) * cexp (-(π * I / (8 * τ))) =
      cexp (-(π * I * (τ + 1 / τ) / 8)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [← h, ← e2]
  linear_combination (-n14_frakm (-n27_R τ)) * e1

/-- `ρ₊·Π(P)·𝔪(−P) = Π(R)·[𝔪(−R) − R^{1/8}N₂(u)]`: the computation of Lemma P35 (iii) and
Theorem 52, from Theorem 51 and `𝔣(−1/u) = 𝔣(u)`. -/
lemma n73b_key (hτ : τ.im < 0) :
    n27_rhoP τ * ((-n27_P τ; n27_P τ ^ 2)_∞ * n14_frakm (-n27_P τ)) =
      (-n27_R τ; n27_R τ ^ 2)_∞ * (n14_frakm (-n27_R τ) -
        cexp (-(π * I * τ / 8)) * n55b_N2 (-τ)) := by
  have h0 := n27_g_ne_zero hτ
  have h51 := n73b_thm51_tau hτ
  rw [n73b_cpow_neg_half hτ, n27_cc] at h51
  have e4 := n27_g_e4 hτ
  have e3' : cexp (π * I / (8 * τ)) = cexp (π * I / (24 * τ)) ^ 3 :=
    n73b_exp_b 3 _ (by push_cast; field_simp; ring)
  have e3 : cexp (-(π * I / (8 * τ))) = (cexp (π * I / (24 * τ)) ^ 3)⁻¹ := by
    rw [Complex.exp_neg, e3']
  have e1 : cexp (π * I * τ / 8) = cexp (π * I * τ / 24) ^ 3 :=
    n73b_exp_a τ 3 _ (by push_cast; ring)
  have e2 : cexp (-(π * I * τ / 8)) = (cexp (π * I * τ / 24) ^ 3)⁻¹ := by
    rw [Complex.exp_neg, e1]
  rw [n27_g_weber_eq hτ, n27_rhoP, ← h51, e1, e2, e3, e4]
  have ha : cexp (π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hb : cexp (π * I / (24 * τ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-- **Lemma P35 (iii)** (in `τ = −u`):
`W(R) = ρ₊·(−P; P²)∞·𝔪(−P) + s₀(R) + (−R; R²)∞·R^{1/8}·N₂(u)`. -/
theorem n73b_P35_iii (hτ : τ.im < 0) :
    n18_W (n27_R τ) = n27_rhoP τ * (-n27_P τ; n27_P τ ^ 2)_∞ * n14_frakm (-n27_P τ) +
      n18_s0 (-n27_R τ) + (-n27_R τ; n27_R τ ^ 2)_∞ * cexp (-(π * I * τ / 8)) * n55b_N2 (-τ) := by
  rw [mul_assoc (n27_rhoP τ), n73b_key hτ, n18_W]
  ring

/-- **Lemma P35** (v71): for `Im u > 0`, `R = e^{πiu}`, `P = e^{−πi/u}`:
(i) `|N₂(u)| ≤ 1`; (ii) `𝔪(−R) = R^{1/8}·N₂(u) − c(u)·(R/P)^{1/8}·𝔪(−P)`;
(iii) `W(R) = ρ₊·(−P; P²)∞·𝔪(−P) + s₀(R) + (−R; R²)∞·R^{1/8}·N₂(u)`.

Scope: (i) is stated for `Im u > 0`; (ii), (iii) are stated with `τ = −u` (`Im τ < 0`), so that
`R = e^{−πiτ}` (`n27_R`), `P = e^{πi/τ}` (`n27_P`), `R^{1/8} = e^{−πiτ/8}`,
`(R/P)^{1/8} = e^{−πi(τ + 1/τ)/8}`, `c(u) = (iτ)^{−1/2}`, `ρ₊ = n27_rhoP τ`; `𝔪` is `n14_frakm`,
`W` is `n18_W`, `s₀(R)` is `n18_s0 (−R)`, and `N₂` is the integral `n55b_N2` (the text's
definition, Lemma P11 (i) of v58). The proof is the text's: Theorem 51 (`n55b_theorem51`) and
`𝔣(−1/u) = 𝔣(u)`; for (i), `∫₀^∞ cosh(πw/2)/cosh(πw) dw = 1/√2` (`n73b_integral_h`).
[formalises: v71 Lemma P35] -/
theorem n73b_lemmaP35 :
    (∀ u : ℂ, 0 < u.im → ‖n55b_N2 u‖ ≤ 1) ∧
    (∀ τ : ℂ, τ.im < 0 →
      n14_frakm (-n27_R τ) = cexp (-(π * I * τ / 8)) * n55b_N2 (-τ) -
        (I * τ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 8)) * n14_frakm (-n27_P τ)) ∧
    ∀ τ : ℂ, τ.im < 0 →
      n18_W (n27_R τ) = n27_rhoP τ * (-n27_P τ; n27_P τ ^ 2)_∞ * n14_frakm (-n27_P τ) +
        n18_s0 (-n27_R τ) +
          (-n27_R τ; n27_R τ ^ 2)_∞ * cexp (-(π * I * τ / 8)) * n55b_N2 (-τ) :=
  ⟨fun _ hu ↦ n73b_N2_norm_le hu, fun _ hτ ↦ n73b_P35_ii hτ, fun _ hτ ↦ n73b_P35_iii hτ⟩

/-- `n₊ = ½s₀(R) − ½ρ₊s₀(P) + ½R^{1/8}(−R; R²)∞·N₂(u)` as a scalar identity
(`n₊ = ½[W(R) − ρ₊W(P)]`). -/
lemma n73b_nplus (hτ : τ.im < 0) :
    1 / 2 * (n18_W (n27_R τ) - n27_rhoP τ * n18_W (n27_P τ)) =
      1 / 2 * n18_s0 (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_s0 (-n27_P τ) +
        1 / 2 * cexp (-(π * I * τ / 8)) * (-n27_R τ; n27_R τ ^ 2)_∞ * n55b_N2 (-τ) := by
  rw [n73b_P35_iii hτ]
  unfold n18_W
  ring

/-- **Theorem 52** (v66): for `Im τ < 0`, `u = −τ`, the `V₊(R)`-coordinate of `N` is
`n₊ = ½s₀(R) − ½ρ₊·s₀(P) + ½R^{1/8}(−R; R²)∞·N₂(u)`.

Scope: `N`, `ρ_±`, `𝔱`, `V_±` as in `n27_theorem41` (`n27_N`, `n27_rhoP`, `n27_rhoM`,
`n20_frt`, `n20_Vp`, `n20_Vm`); `R^{1/8} = e^{−πiτ/8}`, `s₀(t)` is `n18_s0 (−t)`, and `N₂` is
the integral `n55b_N2` (the period-integral form `k₂·Π₂(τ)` of v57 is not formalised). The
statement is the decomposition `N = n₊·V₊(R) + n₋·V₋(R)` with `n₋ = ½[𝔱(R) − ρ₋𝔱(P)]` (the
coordinates are unique, `n27_g_coord_unique`). No hypotheses: Theorem 50 of v65
(`n27_theorem50`) and Theorem 51 of v66 (`n55b_theorem51`) are proved.
[formalises: v66 Theorem 52] -/
theorem n73b_theorem52 (hτ : τ.im < 0) :
    n27_N τ = (1 / 2 * n18_s0 (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_s0 (-n27_P τ) +
        1 / 2 * cexp (-(π * I * τ / 8)) * (-n27_R τ; n27_R τ ^ 2)_∞ * n55b_N2 (-τ)) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) := by
  rw [← n73b_nplus hτ]
  exact (n27_theorem50.1 τ hτ).1

/-- **Observation S2** (v57): for `Im τ < 0`,
`n₊ = ½·s₀(R) − ρ₊·½·s₀(R̃) + ½·R^{1/8}·(−R; R²)∞·k₂·Π₂(τ)`; this is Theorem 52 of v66.

Scope: as in `n73b_theorem52` (`R̃ = P`, and `k₂·Π₂(τ) = N₂(u)` with `N₂` the integral
`n55b_N2`; the period integral `Π₂(τ) = ∫₀^{i∞} g₂(w)(w − τ)^{−1/2} dw` itself is not
formalised). The Corollary that follows S2 in the text is not included.
[formalises: v57 Observation S2] -/
theorem n73b_observationS2 (hτ : τ.im < 0) :
    n27_N τ = (1 / 2 * n18_s0 (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_s0 (-n27_P τ) +
        1 / 2 * cexp (-(π * I * τ / 8)) * (-n27_R τ; n27_R τ ^ 2)_∞ * n55b_N2 (-τ)) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) :=
  n73b_theorem52 hτ

end MockTheta.N73
