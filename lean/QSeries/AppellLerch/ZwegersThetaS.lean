module

public import QSeries.AppellLerch.ZwegersMu
public import QSeries.AppellLerch.ThetaCube
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Zwegers' `ϑ(z; τ)`: elliptic and modular transformation laws (thesis, Proposition 1.3)

For Zwegers' theta function `zwTheta z τ = Σ_{ν∈½+ℤ} e^{πiν²τ + 2πiν(z+½)}` of
`QSeries.AppellLerch.ZwegersMu` and `Im τ > 0`:

* `zwTheta_eq_jacobiTheta₂`, `zwTheta_eq_jacobiTheta₂_sub`: the two forms
  `ϑ(z) = e^{πiτ/4 ± πi(z+½)}·θ(z + ½ ± τ/2; τ)` with Mathlib's `jacobiTheta₂`;
* `zwTheta_eq_jTheta`: `ϑ(z; τ) = −i e^{πiτ/4 − πiz}·j(e^{2πiz}; e^{2πiτ})`;
* `zwTheta_add_one`: `ϑ(z + 1) = −ϑ(z)`; `zwTheta_add_tau`: `ϑ(z + τ) = −e^{−πiτ−2πiz}ϑ(z)`;
* `zwTheta_ne_zero`: `ϑ(z) ≠ 0` for `z ∉ ℤ + ℤτ`; `differentiable_zwTheta`: entire in `z`;
* `zwTheta_T`: `ϑ(z; τ + 1) = e^{πi/4}ϑ(z; τ)`;
* `zwTheta_S`: `ϑ(z/τ; −1/τ) = −i(−iτ)^{1/2}e^{πiz²/τ}ϑ(z; τ)` (from Mathlib's
  `jacobiTheta₂_functional_equation`).
-/

@[expose] public section

open Complex Filter Topology Real

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Identities

/-- The lattice `ℤ + ℤτ`: `z` lies off it. -/
def ZwOff (τ z : ℂ) : Prop := ∀ m n : ℤ, z ≠ m + n * τ

lemma zwOff_add_one {τ z : ℂ} (h : ZwOff τ z) : ZwOff τ (z + 1) :=
  fun m n e ↦ h (m - 1) n (by push_cast; linear_combination e)

lemma zwOff_add_tau {τ z : ℂ} (h : ZwOff τ z) : ZwOff τ (z + τ) :=
  fun m n e ↦ h m (n - 1) (by push_cast; linear_combination e)

lemma zwOff_sub_one {τ z : ℂ} (h : ZwOff τ z) : ZwOff τ (z - 1) :=
  fun m n e ↦ h (m + 1) n (by push_cast; linear_combination e)

lemma zwOff_sub_tau {τ z : ℂ} (h : ZwOff τ z) : ZwOff τ (z - τ) :=
  fun m n e ↦ h m (n + 1) (by push_cast; linear_combination e)

/-- `z ∉ ℤ + ℤτ` iff `z/τ ∉ ℤ + ℤ(−1/τ)`. -/
lemma zwOff_div {τ z : ℂ} (hτ : τ ≠ 0) (h : ZwOff τ z) : ZwOff (-1 / τ) (z / τ) :=
  fun m n e ↦ h (-n) m (by
    have : z = (z / τ) * τ := by field_simp
    rw [this, e]; field_simp; push_cast; ring)

/-- The lattice `ℤ + ℤτ` is countable. -/
lemma countable_not_zwOff (τ : ℂ) : Set.Countable {z : ℂ | ¬ ZwOff τ z} := by
  refine (Set.countable_range fun p : ℤ × ℤ ↦ (p.1 : ℂ) + p.2 * τ).mono ?_
  intro z hz
  simp only [ZwOff, Set.mem_ofPred_eq, not_forall, not_not] at hz
  obtain ⟨m, n, h⟩ := hz
  exact ⟨(m, n), h.symm⟩

/-- A continuous function vanishing off the lattice `ℤ + ℤτ` vanishes. -/
lemma eq_zero_of_zwOff {f : ℂ → ℂ} (hf : Continuous f) (τ : ℂ)
    (h : ∀ z, ZwOff τ z → f z = 0) (z : ℂ) : f z = 0 := by
  have hd : Dense {z : ℂ | ¬ ZwOff τ z}ᶜ := Set.Countable.dense_compl ℂ (countable_not_zwOff τ)
  have he : Set.EqOn f 0 {z : ℂ | ¬ ZwOff τ z}ᶜ := fun z hz ↦ h z (by simpa using hz)
  exact congrFun (Continuous.ext_on hd hf continuous_const he) z

lemma zw_norm_q_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (2 * π * I * τ)‖ < 1 := by
  have e : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [mul_assoc]
  rw [Complex.norm_exp, e, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

lemma zw_cexp_pi_I_div_two : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = (π / 2 : ℂ) * I by ring, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-- `e^{x − πi/2} = −i e^x`. -/
lemma zw_cexp_sub_pi_I_div_two (x : ℂ) : cexp (x - π * I / 2) = -I * cexp x := by
  rw [Complex.exp_sub, zw_cexp_pi_I_div_two]
  field_simp
  rw [I_sq]; ring

lemma zw_two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- Off the lattice: `e^{2πiz} ∉ q^ℤ`. -/
lemma zwOff_cexp_ne {τ z : ℂ} (h : ZwOff τ z) (k : ℤ) :
    cexp (2 * π * I * z) ≠ cexp (2 * π * I * τ) ^ k := by
  intro e
  rw [zw_cexp_zpow, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n, hn⟩ := e
  exact h n k (mul_left_cancel₀ zw_two_pi_I_ne_zero (by linear_combination hn))

/-- `ϑ(z; τ) = e^{πiτ/4 + πi(z+½)}·θ(z + ½ + τ/2; τ)`. -/
theorem zwTheta_eq_jacobiTheta₂ (z τ : ℂ) :
    zwTheta z τ = cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) *
      jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by
  rw [zwTheta, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

/-- `ϑ(z; τ) = e^{πiτ/4 − πi(z+½)}·θ(z + ½ − τ/2; τ)`. -/
theorem zwTheta_eq_jacobiTheta₂_sub (z τ : ℂ) :
    zwTheta z τ = cexp (π * I * τ / 4 - π * I * (z + 1 / 2)) *
      jacobiTheta₂ (z + 1 / 2 - τ / 2) τ := by
  rw [zwTheta, jacobiTheta₂, ← tsum_mul_left, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add, Equiv.subRight_apply]
  congr 1; push_cast; ring

/-- `ϑ(z; τ) = −i e^{πiτ/4 − πiz}·j(e^{2πiz}; e^{2πiτ})`. -/
theorem zwTheta_eq_jTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwTheta z τ = -I * cexp (π * I * τ / 4 - π * I * z) *
      jTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  rw [zwTheta_eq_jacobiTheta₂_sub, jacobiTheta₂_eq_jTheta _ hτ]
  have e1 : -(cexp (2 * π * I * (z + 1 / 2 - τ / 2)) * cexp (π * I * τ)) =
      cexp (2 * π * I * z) := by
    rw [← Complex.exp_add, show 2 * π * I * (z + 1 / 2 - τ / 2) + π * I * τ =
      2 * π * I * z + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have e2 : cexp (π * I * τ / 4 - π * I * (z + 1 / 2)) =
      -I * cexp (π * I * τ / 4 - π * I * z) := by
    rw [← zw_cexp_sub_pi_I_div_two]; congr 1; ring
  rw [e1, e2]

/-- `ϑ(z + 1) = −ϑ(z)`. -/
theorem zwTheta_add_one (z τ : ℂ) : zwTheta (z + 1) τ = -zwTheta z τ := by
  rw [zwTheta_eq_jacobiTheta₂, zwTheta_eq_jacobiTheta₂,
    show z + 1 + 1 / 2 + τ / 2 = (z + 1 / 2 + τ / 2) + 1 by ring, jacobiTheta₂_add_left,
    show π * I * τ / 4 + π * I * (z + 1 + 1 / 2) = (π * I * τ / 4 + π * I * (z + 1 / 2)) +
      π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `ϑ(z + τ) = −e^{−πiτ−2πiz}ϑ(z)`. -/
theorem zwTheta_add_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwTheta (z + τ) τ = -cexp (-(π * I * τ) - 2 * π * I * z) * zwTheta z τ := by
  rw [zwTheta_eq_jTheta _ hτ, zwTheta_eq_jTheta _ hτ,
    show cexp (2 * π * I * (z + τ)) = cexp (2 * π * I * τ) * cexp (2 * π * I * z) by
      rw [← Complex.exp_add]; ring_nf,
    jTheta_mul_q (Complex.exp_ne_zero _) (zw_norm_q_lt_one hτ) (Complex.exp_ne_zero _)]
  have e : cexp (π * I * τ / 4 - π * I * (z + τ)) =
      cexp (-(π * I * τ) - 2 * π * I * z) * cexp (π * I * τ / 4 - π * I * z) *
        cexp (2 * π * I * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  rw [e]
  have h0 : cexp (2 * π * I * z) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- `ϑ(z; τ) ≠ 0` off the lattice `ℤ + ℤτ`. -/
theorem zwTheta_ne_zero {τ z : ℂ} (hτ : 0 < τ.im) (h : ZwOff τ z) : zwTheta z τ ≠ 0 := by
  rw [zwTheta_eq_jTheta _ hτ]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (Complex.exp_ne_zero _)) ?_
  exact jTheta_ne_zero (Complex.exp_ne_zero _) (zw_norm_q_lt_one hτ) (Complex.exp_ne_zero _)
    (zwOff_cexp_ne h)

/-- `z ↦ ϑ(z; τ)` is entire. -/
theorem differentiable_zwTheta {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun z ↦ zwTheta z τ := by
  have hj : Differentiable ℂ fun z : ℂ ↦ jTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) :=
    fun z ↦ (differentiableAt_jTheta (zw_norm_q_lt_one hτ)
      (Complex.exp_ne_zero (2 * π * I * z))).comp z
      (f := fun z : ℂ ↦ cexp (2 * π * I * z)) (by fun_prop)
  have : (fun z ↦ zwTheta z τ) = fun z ↦ -I * cexp (π * I * τ / 4 - π * I * z) *
      jTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) :=
    funext fun z ↦ zwTheta_eq_jTheta z hτ
  rw [this]
  exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦ -I * cexp (π * I * τ / 4 - π * I * z)).mul hj

/-- **T-law**: `ϑ(z; τ + 1) = e^{πi/4}ϑ(z; τ)`. -/
theorem zwTheta_T (z τ : ℂ) : zwTheta z (τ + 1) = cexp (π * I / 4) * zwTheta z τ := by
  rw [zwTheta, zwTheta, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← Complex.exp_add]
  have hk : ((zTri m : ℤ) : ℂ) * 2 = m * (m + 1) := by exact_mod_cast zTri_mul_two m
  rw [show π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ + 1) + 2 * π * I * ((m : ℂ) + 1 / 2) * (z + 1 / 2) =
      (π * I / 4 + (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((m : ℂ) + 1 / 2) * (z + 1 / 2))) + (zTri m : ℂ) * (2 * π * I) by
      linear_combination (-(π * I)) * hk,
    Complex.exp_add _ ((zTri m : ℂ) * (2 * π * I)), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **S-law** (Zwegers, Proposition 1.3 (4)): `ϑ(z/τ; −1/τ) = −i(−iτ)^{1/2}e^{πiz²/τ}ϑ(z; τ)`. -/
theorem zwTheta_S (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zwTheta (z / τ) (-1 / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * zwTheta z τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    exact fun h ↦ absurd h (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0)
  set Z := z + 1 / 2 + τ / 2 with hZ
  have hF := jacobiTheta₂_functional_equation Z τ
  have hF' : jacobiTheta₂ (Z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * Z ^ 2 / τ) * jacobiTheta₂ Z τ := by
    have : cexp (π * I * Z ^ 2 / τ) * cexp (-π * I * Z ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add, show π * I * Z ^ 2 / τ + -π * I * Z ^ 2 / τ = 0 by ring,
        Complex.exp_zero]
    rw [hF, show (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * Z ^ 2 / τ) * (1 / (-I * τ) ^ (1 / 2 : ℂ) *
      cexp (-π * I * Z ^ 2 / τ) * jacobiTheta₂ (Z / τ) (-1 / τ)) = ((-I * τ) ^ (1 / 2 : ℂ) *
      (1 / (-I * τ) ^ (1 / 2 : ℂ))) * (cexp (π * I * Z ^ 2 / τ) * cexp (-π * I * Z ^ 2 / τ)) *
      jacobiTheta₂ (Z / τ) (-1 / τ) by ring, mul_one_div_cancel hs, this, one_mul, one_mul]
  rw [zwTheta_eq_jacobiTheta₂_sub, zwTheta_eq_jacobiTheta₂ z τ,
    show z / τ + 1 / 2 - -1 / τ / 2 = Z / τ by rw [hZ]; field_simp; ring, hF']
  have e : cexp (π * I * (-1 / τ) / 4 - π * I * (z / τ + 1 / 2)) * cexp (π * I * Z ^ 2 / τ) =
      -I * cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) := by
    rw [mul_assoc, ← Complex.exp_add, ← zw_cexp_sub_pi_I_div_two, ← Complex.exp_add]
    congr 1
    rw [hZ]; field_simp; ring
  linear_combination (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ Z τ * e

end QSeries.AppellLerch
