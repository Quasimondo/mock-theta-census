module

public import MockTheta.N27Defs
public import MockTheta.N14P22
public import QSeries.AppellLerch.QuasiPeriodic
public import QSeries.AppellLerch.ThetaCube
public import QSeries.AppellLerch.EllipticPoles
import Mathlib.Tactic

/-!
# The Mordell integral `h(w; σ)` and the two Appell-type sums of v65 §1–§2: Lemmas P20, P21

Notation of v65 §1–§3: `Im σ > 0`, `q^a = e^{2πiaσ}` (`n27_e_qp σ a`), `q̃^a = e^{−2πia/σ}`
(`n27_e_qtp σ a`), `h(w) = h(w; σ) = ∫_ℝ e^{πiσs²−2πws}/cosh(πs) ds` (`n27_e_h`, Mordell's
integral `QSeries.AppellLerch.mordellH`), and

* `A(w) = e^{πiw}·Σ_{n∈ℤ} q^{n(n+1)/2}/(1 − e^{2πiw}qⁿ)` (`n27_e_A`),
* `B(w) = e^{πiw/σ}·Σ_{n∈ℤ} (−1)ⁿq̃^{n²/2}/(1 − e^{2πiw/σ}q̃ⁿ)` (`n27_e_B`),
* `Θ₀ = Σ_n q^{n(n−1)/2}` (`n27_e_Th0`), `Θ₁ = Σ_n (−1)ⁿq̃^{n²/2}` (`n27_e_Th1`).

Results:

* `n27_lemmaP20`: Lemma P20 (the two functional equations of `h` and the uniqueness of an
  entire function with the homogeneous ones);
* `n27_lemmaP21`: Lemma P21 (the functional equations of `A`, `B` off the lattice `ℤ + ℤσ`,
  and their residues at `w = 0`, as limits of `w·A(w)`, `w·B(w)`).

Tools for Proposition M (`MockTheta.N27EPropM`): `A`, `B`, `Θ₀`, `Θ₁` as Hickerson–Mortenson
sums `alSum` and theta values `jTheta` (`n27_e_A_eq`, `n27_e_B_eq`, `n27_e_Th0_eq`,
`n27_e_Th1_eq`), and Jacobi's imaginary transformation of `j(e^{2πiw}; q)`
(`n27_e_jTheta_transform`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Identities

/-! ### Definitions -/

/-- `q^a = e^{2πiaσ}` (v65, notation of §1–§3). -/
def n27_e_qp (σ a : ℂ) : ℂ := cexp (2 * π * I * a * σ)

/-- `q̃^a = e^{−2πia/σ}` (v65, notation of §1–§3). -/
def n27_e_qtp (σ a : ℂ) : ℂ := cexp (-(2 * π * I * a / σ))

/-- `h(w) = h(w; σ) = ∫_ℝ e^{πiσs²−2πws}/cosh(πs) ds` (v65 §1). -/
def n27_e_h (σ w : ℂ) : ℂ := mordellH w σ

/-- `A(w) = e^{πiw}·Σ_{n∈ℤ} q^{n(n+1)/2}/(1 − e^{2πiw}qⁿ)` (v65 §2). -/
def n27_e_A (σ w : ℂ) : ℂ :=
  cexp (π * I * w) * ∑' n : ℤ, n27_e_qp σ (n * (n + 1) / 2) /
    (1 - cexp (2 * π * I * w) * n27_e_qp σ n)

/-- `B(w) = e^{πiw/σ}·Σ_{n∈ℤ} (−1)ⁿq̃^{n²/2}/(1 − e^{2πiw/σ}q̃ⁿ)` (v65 §2). -/
def n27_e_B (σ w : ℂ) : ℂ :=
  cexp (π * I * w / σ) * ∑' n : ℤ, (-1) ^ n * n27_e_qtp σ (n ^ 2 / 2) /
    (1 - cexp (2 * π * I * w / σ) * n27_e_qtp σ n)

/-- `Θ₀ = Σ_{n∈ℤ} q^{n(n−1)/2}` (v65 §2). -/
def n27_e_Th0 (σ : ℂ) : ℂ := ∑' n : ℤ, n27_e_qp σ (n * (n - 1) / 2)

/-- `Θ₁ = Σ_{n∈ℤ} (−1)ⁿq̃^{n²/2}` (v65 §2). -/
def n27_e_Th1 (σ : ℂ) : ℂ := ∑' n : ℤ, (-1) ^ n * n27_e_qtp σ (n ^ 2 / 2)

/-! ### Elementary facts -/

variable {σ : ℂ}

lemma n27_e_cexp_zpow (a : ℂ) (k : ℤ) : cexp a ^ k = cexp (k * a) :=
  (Complex.exp_int_mul a k).symm

lemma n27_e_sigma_ne_zero (hσ : 0 < σ.im) : σ ≠ 0 := fun h ↦ by simp [h] at hσ

lemma n27_e_inv_im (hσ : 0 < σ.im) : 0 < (-1 / σ).im := mordell_inv_im hσ

/-- `‖e^{2πiτ}‖ < 1` for `Im τ > 0`. -/
lemma n27_e_norm_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (2 * π * I * τ)‖ < 1 := by
  have e : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [mul_assoc]
  rw [Complex.norm_exp, e, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

/-- `p = q̃^{1/2} = e^{−πi/σ}`. -/
def n27_e_p (σ : ℂ) : ℂ := cexp (-(π * I / σ))

lemma n27_e_p_sq (σ : ℂ) : n27_e_p σ ^ 2 = cexp (2 * π * I * (-1 / σ)) := by
  rw [n27_e_p, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n27_e_p_ne_zero (σ : ℂ) : n27_e_p σ ≠ 0 := Complex.exp_ne_zero _

lemma n27_e_p_sq_norm (hσ : 0 < σ.im) : ‖n27_e_p σ ^ 2‖ < 1 := by
  rw [n27_e_p_sq]; exact n27_e_norm_lt_one (n27_e_inv_im hσ)

lemma n27_e_p_norm (hσ : 0 < σ.im) : ‖n27_e_p σ‖ < 1 := by
  have h := n27_e_p_sq_norm hσ
  rw [norm_pow] at h
  nlinarith [norm_nonneg (n27_e_p σ)]

lemma n27_e_qp_int (σ : ℂ) (k : ℤ) : n27_e_qp σ k = cexp (2 * π * I * σ) ^ k := by
  rw [n27_e_qp, n27_e_cexp_zpow]; congr 1; ring

lemma n27_e_qtp_int (σ : ℂ) (k : ℤ) : n27_e_qtp σ k = (n27_e_p σ ^ 2) ^ k := by
  rw [n27_e_p_sq, n27_e_qtp, n27_e_cexp_zpow]; congr 1; ring

lemma n27_e_qp_tri (σ : ℂ) (n : ℤ) :
    n27_e_qp σ (n * (n + 1) / 2) = cexp (2 * π * I * σ) ^ zTri n := by
  rw [← n27_e_qp_int]
  have h : ((zTri n : ℤ) : ℂ) * 2 = n * (n + 1) := by exact_mod_cast zTri_mul_two n
  congr 1
  linear_combination -h / 2

lemma n27_e_qp_choose (σ : ℂ) (n : ℤ) :
    n27_e_qp σ (n * (n - 1) / 2) = cexp (2 * π * I * σ) ^ zChoose2 n := by
  rw [← n27_e_qp_int]
  have h : ((zChoose2 n : ℤ) : ℂ) * 2 = n * (n - 1) := by exact_mod_cast zChoose2_mul_two n
  congr 1
  linear_combination -h / 2

lemma n27_e_qtp_sq (σ : ℂ) (n : ℤ) : n27_e_qtp σ (n ^ 2 / 2) = n27_e_p σ ^ (n ^ 2) := by
  rw [n27_e_p, n27_e_qtp, n27_e_cexp_zpow]; congr 1; push_cast; ring

lemma n27_e_neg_one_zpow_mul_self (r : ℤ) : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by
  rw [← mul_zpow]; norm_num

/-! ### `A`, `B`, `Θ₀`, `Θ₁` through Hickerson–Mortenson sums and theta functions -/

/-- `A(w) = e^{πiw}·Σ_r (−1)ʳq^{r(r−1)/2}(−1)ʳ/(1 − q^{r−1}e^{2πiw})`. -/
theorem n27_e_A_eq (σ w : ℂ) :
    n27_e_A σ w = cexp (π * I * w) *
      alSum (-cexp (2 * π * I * w)) (cexp (2 * π * I * σ)) (-1) := by
  rw [n27_e_A, alSum, ← (Equiv.addRight (1 : ℤ)).tsum_eq (alTerm _ _ _)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [alTerm_add_one (by norm_num : (-1 : ℂ) ≠ 0), n27_e_qp_tri, n27_e_qp_int]
  rw [show (-1 : ℂ) ^ n * cexp (2 * π * I * σ) ^ zTri n * (-1) ^ n =
      ((-1) ^ n * (-1) ^ n) * cexp (2 * π * I * σ) ^ zTri n by ring,
    n27_e_neg_one_zpow_mul_self]
  ring

/-- `B(w) = e^{πiw/σ}·alSum(p·e^{2πiw/σ}, p², p)`, `p = e^{−πi/σ}`. -/
theorem n27_e_B_eq (σ w : ℂ) :
    n27_e_B σ w = cexp (π * I * w / σ) *
      alSum (n27_e_p σ * cexp (2 * π * I * w / σ)) (n27_e_p σ ^ 2) (n27_e_p σ) := by
  rw [n27_e_B, alSum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hp := n27_e_p_ne_zero σ
  rw [alTerm, n27_e_qtp_sq, n27_e_qtp_int]
  have e1 : (n27_e_p σ ^ 2) ^ zChoose2 n * n27_e_p σ ^ n = n27_e_p σ ^ (n ^ 2) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]
    congr 1
    have := zChoose2_mul_two n
    push_cast
    linarith
  have e2 : (n27_e_p σ ^ 2) ^ (n - 1) * (n27_e_p σ * cexp (2 * π * I * w / σ)) * n27_e_p σ =
      cexp (2 * π * I * w / σ) * (n27_e_p σ ^ 2) ^ n := by
    rw [zpow_sub_one₀ (pow_ne_zero 2 hp)]
    field_simp
  rw [mul_assoc ((-1 : ℂ) ^ n), e1, e2]

/-- `Θ₀ = j(−1; q)`. -/
theorem n27_e_Th0_eq (hσ : 0 < σ.im) : n27_e_Th0 σ = jTheta (cexp (2 * π * I * σ)) (-1) := by
  have h := hasSum_jTheta (Complex.exp_ne_zero _) (n27_e_norm_lt_one hσ)
    (by norm_num : (-1 : ℂ) ≠ 0)
  rw [n27_e_Th0, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n27_e_qp_choose, show (-1 : ℂ) ^ n * cexp (2 * π * I * σ) ^ zChoose2 n * (-1) ^ n =
      ((-1) ^ n * (-1) ^ n) * cexp (2 * π * I * σ) ^ zChoose2 n by ring,
    n27_e_neg_one_zpow_mul_self, one_mul]

/-- `Θ₁ = j(p; p²)`, `p = q̃^{1/2}`. -/
theorem n27_e_Th1_eq (hσ : 0 < σ.im) : n27_e_Th1 σ = jTheta (n27_e_p σ ^ 2) (n27_e_p σ) := by
  have hp := n27_e_p_ne_zero σ
  have h := hasSum_jTheta (pow_ne_zero 2 hp) (n27_e_p_sq_norm hσ) hp
  rw [n27_e_Th1, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n27_e_qtp_sq, mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]
  congr 1
  have := zChoose2_mul_two n
  push_cast
  linarith

/-! ### The lattice `ℤ + ℤσ` -/

variable {w : ℂ}

lemma n27_e_two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- Off the lattice `ℤ + ℤσ`: `e^{2πiw} ∉ q^ℤ`. -/
lemma n27_e_u_ne (hw : ∀ m n : ℤ, w ≠ m + n * σ) (k : ℤ) :
    cexp (2 * π * I * w) ≠ cexp (2 * π * I * σ) ^ k := by
  intro h
  rw [n27_e_cexp_zpow, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  exact hw n k (mul_left_cancel₀ n27_e_two_pi_I_ne_zero (by linear_combination hn))

/-- Off the lattice `ℤ + ℤσ`: `e^{2πiw/σ} ∉ (p²)^ℤ`. -/
lemma n27_e_v_ne (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) (k : ℤ) :
    cexp (2 * π * I * w / σ) ≠ (n27_e_p σ ^ 2) ^ k := by
  intro h
  rw [n27_e_p_sq, n27_e_cexp_zpow, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hs := n27_e_sigma_ne_zero hσ
  have e : 2 * π * I * w = 2 * π * I * (((-k : ℤ) : ℂ) + n * σ) := by
    have h2 : 2 * π * I * w = (2 * π * I * w / σ) * σ := by field_simp
    rw [h2, hn]
    field_simp
    push_cast
    ring
  exact hw (-k) n (mul_left_cancel₀ n27_e_two_pi_I_ne_zero e)

/-- Off the lattice `ℤ + ℤσ`: `p²e^{2πiw/σ} ∉ (p²)^ℤ`. -/
lemma n27_e_p2v_ne (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) (k : ℤ) :
    n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ) ≠ (n27_e_p σ ^ 2) ^ k := by
  intro h
  have hp : n27_e_p σ ^ 2 ≠ 0 := pow_ne_zero 2 (n27_e_p_ne_zero σ)
  have hp1 := n27_e_p_ne_zero σ
  refine n27_e_v_ne hσ hw (k - 1) ?_
  rw [zpow_sub_one₀ hp, ← h]
  field_simp

/-- If `e^{2πiw} ∉ q^ℤ`, then `w` is off the lattice. -/
lemma n27_e_lat_of_u_ne (h : ∀ k : ℤ, cexp (2 * π * I * w) ≠ cexp (2 * π * I * σ) ^ k)
    (m n : ℤ) : w ≠ m + n * σ := by
  rintro rfl
  refine h n ?_
  rw [n27_e_cexp_zpow, show 2 * π * I * (m + n * σ) = n * (2 * π * I * σ) + m * (2 * π * I) by
    ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n27_e_lat_add_one (hw : ∀ m n : ℤ, w ≠ m + n * σ) (m n : ℤ) : w + 1 ≠ m + n * σ :=
  fun h ↦ hw (m - 1) n (by push_cast; linear_combination h)

lemma n27_e_lat_add_sigma (hw : ∀ m n : ℤ, w ≠ m + n * σ) (m n : ℤ) : w + σ ≠ m + n * σ :=
  fun h ↦ hw m (n - 1) (by push_cast; linear_combination h)

/-- The lattice `ℤ + ℤσ` is countable. -/
lemma n27_e_lat_countable (σ : ℂ) :
    Set.Countable {w : ℂ | ¬ ∀ m n : ℤ, w ≠ m + n * σ} := by
  refine (Set.countable_range fun p : ℤ × ℤ ↦ (p.1 : ℂ) + p.2 * σ).mono ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hw
  obtain ⟨m, n, h⟩ := hw
  exact ⟨(m, n), h.symm⟩

/-! ### Jacobi's imaginary transformation of `j(e^{2πiw}; q)` -/

/-- `j(e^{2πiw}; q) = (−iσ)^{−1/2}·e^{−πiz²/σ}·j(p²e^{2πiw/σ}; p²)`, `z = w − ½ − σ/2`,
`p² = q̃ = e^{−2πi/σ}` (Jacobi's imaginary transformation, Mathlib's
`jacobiTheta₂_functional_equation`). -/
theorem n27_e_jTheta_transform (hσ : 0 < σ.im) (w : ℂ) :
    jTheta (cexp (2 * π * I * σ)) (cexp (2 * π * I * w)) =
      (-I * σ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (w - 1 / 2 - σ / 2) ^ 2 / σ)) *
        jTheta (n27_e_p σ ^ 2) (n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ)) := by
  have hs := n27_e_sigma_ne_zero hσ
  have h1 := jacobiTheta₂_eq_jTheta (w - 1 / 2 - σ / 2) hσ
  have h2 := jacobiTheta₂_eq_jTheta ((w - 1 / 2 - σ / 2) / σ) (n27_e_inv_im hσ)
  have h3 := jacobiTheta₂_functional_equation (w - 1 / 2 - σ / 2) σ
  have e1 : -(cexp (2 * π * I * (w - 1 / 2 - σ / 2)) * cexp (π * I * σ)) =
      cexp (2 * π * I * w) := by
    rw [← Complex.exp_add, show 2 * π * I * (w - 1 / 2 - σ / 2) + π * I * σ =
      2 * π * I * w - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have e2 : -(cexp (2 * π * I * ((w - 1 / 2 - σ / 2) / σ)) * cexp (π * I * (-1 / σ))) =
      n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ) := by
    rw [n27_e_p_sq, ← Complex.exp_add, ← Complex.exp_add,
      show 2 * π * I * ((w - 1 / 2 - σ / 2) / σ) + π * I * (-1 / σ) =
        (2 * π * I * (-1 / σ) + 2 * π * I * w / σ) - π * I by field_simp; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [e1] at h1
  rw [e2, ← n27_e_p_sq] at h2
  rw [← h1, h3, h2, cpow_neg, one_div,
    show -↑π * I * (w - 1 / 2 - σ / 2) ^ 2 / σ = -(π * I * (w - 1 / 2 - σ / 2) ^ 2 / σ) by ring]

/-! ### Lemma P20 -/

/-- **Lemma P20** (v65 §1): for `Im σ > 0`,
(a) `h(w) + h(w + 1) = 2(−iσ)^{−1/2}·e^{πi(w+½)²/σ}`;
(b) `h(w) + e^{−2πiw−πiσ}·h(w + σ) = 2e^{−πiw−πiσ/4}`;
(c) an entire `d` with `d(w + 1) = −d(w)` and `d(w + σ) = −e^{2πiw+πiσ}·d(w)` vanishes.

Scope: as in the text, with `h(w) = h(w; σ)` (`n27_e_h`, the library's `mordellH`); principal
value of `(−iσ)^{−1/2}`. (a), (b) are the library's `mordellH_add_one`, `mordellH_add_tau`; (c)
follows from the library's `eq_zero_of_quasi_periodic` applied to `e^{πiw}·d(w)`.
[formalises: v65 Lemma P20] -/
theorem n27_lemmaP20 (hσ : 0 < σ.im) :
    (∀ w, n27_e_h σ w + n27_e_h σ (w + 1) =
      2 * (-I * σ) ^ (-(1 / 2) : ℂ) * cexp (π * I * (w + 1 / 2) ^ 2 / σ)) ∧
    (∀ w, n27_e_h σ w + cexp (-(2 * π * I * w) - π * I * σ) * n27_e_h σ (w + σ) =
      2 * cexp (-(π * I * w) - π * I * σ / 4)) ∧
    ∀ d : ℂ → ℂ, Differentiable ℂ d → (∀ w, d (w + 1) = -d w) →
      (∀ w, d (w + σ) = -cexp (2 * π * I * w + π * I * σ) * d w) → ∀ w, d w = 0 := by
  refine ⟨fun w ↦ ?_, fun w ↦ mordellH_add_tau w hσ, fun d hd h1 h2 w ↦ ?_⟩
  · rw [n27_e_h, n27_e_h, mordellH_add_one w hσ, cpow_neg]
    ring
  · set f : ℂ → ℂ := fun w ↦ cexp (π * I * w) * d w with hf_def
    have hf : Differentiable ℂ f := by
      intro w
      exact ((Complex.differentiable_exp.comp (by fun_prop)) w).mul (hd w)
    have hf1 : ∀ w, f (w + 1) = f w := by
      intro w
      simp only [f, h1]
      rw [show π * I * (w + 1) = π * I * w + π * I by ring, Complex.exp_add,
        Complex.exp_pi_mul_I]
      ring
    have hf2 : ∀ w, f (w + σ) = cexp (2 * π * I * (w + (σ + 1 / 2))) * f w := by
      intro w
      simp only [f, h2]
      have e : cexp (2 * π * I * (w + (σ + 1 / 2))) =
          -(cexp (π * I * σ) * cexp (2 * π * I * w + π * I * σ)) := by
        rw [← Complex.exp_add, show 2 * π * I * (w + (σ + 1 / 2)) =
          (π * I * σ + (2 * π * I * w + π * I * σ)) + π * I by ring,
          Complex.exp_add _ (π * I), Complex.exp_pi_mul_I]
        ring
      rw [e, show π * I * (w + σ) = π * I * w + π * I * σ by ring, Complex.exp_add]
      ring
    have := eq_zero_of_quasi_periodic hf hσ hf1 hf2 w
    simpa [f, Complex.exp_ne_zero] using this

/-! ### Lemma P21: the functional equations -/

theorem n27_e_A_add_one (σ w : ℂ) : n27_e_A σ (w + 1) = -n27_e_A σ w := by
  have e1 : cexp (π * I * (w + 1)) = -cexp (π * I * w) := by
    rw [show π * I * (w + 1) = π * I * w + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have e2 : cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w) := by
    rw [show 2 * π * I * (w + 1) = 2 * π * I * w + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [n27_e_A, n27_e_A, e1, e2, neg_mul]

theorem n27_e_A_add_sigma (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) :
    n27_e_A σ (w + σ) = n27_e_qp σ (1 / 2) * cexp (π * I * w) * n27_e_Th0 σ +
      n27_e_qp σ (1 / 2) * cexp (2 * π * I * w) * n27_e_A σ w := by
  have hq0 : cexp (2 * π * I * σ) ≠ 0 := Complex.exp_ne_zero _
  have hq := n27_e_norm_lt_one hσ
  have hu0 : cexp (2 * π * I * w) ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, -cexp (2 * π * I * w) * -1 ≠ cexp (2 * π * I * σ) ^ k := fun k ↦ by
    rw [neg_mul_neg, mul_one]; exact n27_e_u_ne hw k
  have hS := alSum_q_mul hq0 hq (neg_ne_zero.2 hu0) (by norm_num : (-1 : ℂ) ≠ 0) hxz
  rw [n27_e_A_eq, n27_e_A_eq, n27_e_Th0_eq hσ]
  have e1 : -cexp (2 * π * I * (w + σ)) = cexp (2 * π * I * σ) * -cexp (2 * π * I * w) := by
    rw [mul_add, Complex.exp_add]; ring
  have e2 : cexp (π * I * (w + σ)) = n27_e_qp σ (1 / 2) * cexp (π * I * w) := by
    rw [n27_e_qp, ← Complex.exp_add]; congr 1; ring
  rw [e1, hS, e2]
  ring

theorem n27_e_B_add_sigma (hσ : 0 < σ.im) (w : ℂ) : n27_e_B σ (w + σ) = -n27_e_B σ w := by
  have hs := n27_e_sigma_ne_zero hσ
  have e1 : cexp (π * I * (w + σ) / σ) = -cexp (π * I * w / σ) := by
    rw [show π * I * (w + σ) / σ = π * I * w / σ + π * I by field_simp, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have e2 : cexp (2 * π * I * (w + σ) / σ) = cexp (2 * π * I * w / σ) := by
    rw [show 2 * π * I * (w + σ) / σ = 2 * π * I * w / σ + 2 * π * I by field_simp,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [n27_e_B, n27_e_B, e1, e2, neg_mul]

theorem n27_e_B_add_one (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) :
    n27_e_B σ (w + 1) = cexp (-(π * I * w / σ)) * n27_e_Th1 σ -
      cexp (-(2 * π * I * w / σ)) * n27_e_B σ w := by
  have hs := n27_e_sigma_ne_zero hσ
  set P := n27_e_p σ with hP
  set v := cexp (2 * π * I * w / σ) with hv
  set e := cexp (π * I * w / σ) with he
  have hP0 : P ≠ 0 := n27_e_p_ne_zero σ
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, P⁻¹ * v * P ≠ (P ^ 2) ^ k := fun k ↦ by
    rw [show P⁻¹ * v * P = v by field_simp]; exact n27_e_v_ne hσ hw k
  have hS := alSum_q_mul (pow_ne_zero 2 hP0) (n27_e_p_sq_norm hσ) (mul_ne_zero (inv_ne_zero hP0)
    hv0) hP0 hxz
  rw [show P ^ 2 * (P⁻¹ * v) = P * v by field_simp] at hS
  have e1 : P * cexp (2 * π * I * (w + 1) / σ) = P⁻¹ * v := by
    rw [hP, hv, n27_e_p, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp; ring
  have e2 : cexp (π * I * (w + 1) / σ) = e * P⁻¹ := by
    rw [hP, he, n27_e_p, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; field_simp
  have e3 : cexp (-(π * I * w / σ)) = e * v⁻¹ := by
    rw [he, hv, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have e4 : cexp (-(2 * π * I * w / σ)) = v⁻¹ := by rw [hv, ← Complex.exp_neg]
  have hvv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv0
  rw [n27_e_B_eq, n27_e_B_eq, n27_e_Th1_eq hσ, e1, e2, e3, e4]
  linear_combination (v⁻¹ * e) * hS - (e * P⁻¹ * alSum (P⁻¹ * v) (P ^ 2) P) * hvv

/-! ### Lemma P21: the residues at `w = 0` -/

/-- Near any point, the points `w ≠ w₀` are off the lattice `ℤ + ℤσ`. -/
lemma n27_e_eventually_lat (hσ : 0 < σ.im) (w₀ : ℂ) :
    ∀ᶠ w in 𝓝[≠] w₀, ∀ m n : ℤ, w ≠ m + n * σ := by
  have hd : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * w))
      (cexp (2 * π * I * w₀) * (2 * π * I)) w₀ := by
    simpa using ((hasDerivAt_id w₀).const_mul (2 * π * I)).cexp
  have ht : Tendsto (fun w : ℂ ↦ cexp (2 * π * I * w)) (𝓝[≠] w₀)
      (𝓝[≠] (cexp (2 * π * I * w₀))) :=
    hd.tendsto_nhdsNE (mul_ne_zero (Complex.exp_ne_zero _) n27_e_two_pi_I_ne_zero)
  filter_upwards [ht.eventually (eventually_ne_zpow (Complex.exp_ne_zero _)
    (n27_e_norm_lt_one hσ) (Complex.exp_ne_zero _))] with w hw
  exact n27_e_lat_of_u_ne hw.2

/-- `(f(w) − 1)/w → c` for `f(w) = e^{cw}`. -/
lemma n27_e_slope (c : ℂ) :
    Tendsto (fun w : ℂ ↦ (cexp (c * w) - 1) / w) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun w : ℂ ↦ cexp (c * w)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c).cexp
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards with w
  simp [slope_def_field]

lemma n27_e_tendsto_cexp (c : ℂ) :
    Tendsto (fun w : ℂ ↦ cexp (c * w)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous fun w : ℂ ↦ cexp (c * w) := by fun_prop
  have := (hc.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  simpa using this

/-- `Res_{w=0} A = −1/(2πi)`: `w·A(w) → −1/(2πi)`. -/
theorem n27_e_A_residue (hσ : 0 < σ.im) :
    Tendsto (fun w ↦ w * n27_e_A σ w) (𝓝[≠] 0) (𝓝 (-1 / (2 * π * I))) := by
  set q := cexp (2 * π * I * σ) with hq_def
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := n27_e_norm_lt_one hσ
  have hJ1 : qPochhammerInf q q ≠ 0 := qPochhammerInf_self_ne_zero hq
  have hJ0 : qPochhammerInf q q ^ 3 ≠ 0 := pow_ne_zero 3 hJ1
  have hu : Tendsto (fun w : ℂ ↦ cexp (2 * π * I * w)) (𝓝[≠] 0) (𝓝 1) :=
    n27_e_tendsto_cexp _
  have c1 : Tendsto (fun w : ℂ ↦ cexp (π * I * w)) (𝓝[≠] 0) (𝓝 1) := n27_e_tendsto_cexp _
  have c2 : Tendsto (fun w : ℂ ↦ alHat q (-1) (cexp (2 * π * I * w))) (𝓝[≠] 0)
      (𝓝 (alHat q (-1) 1)) :=
    (((differentiableOn_alHat hq0 hq (by norm_num : (-1 : ℂ) ≠ 0)).differentiableAt
      (isOpen_compl_singleton.mem_nhds one_ne_zero)).continuousAt.tendsto).comp hu
  have c3 : Tendsto (fun w : ℂ ↦ jThetaHat q (cexp (2 * π * I * w))) (𝓝[≠] 0)
      (𝓝 (jThetaHat q 1)) :=
    ((differentiableAt_jThetaHat hq one_ne_zero).continuousAt.tendsto).comp hu
  rw [jThetaHat_one] at c3
  have hlim := ((c1.mul c2).div c3 hJ0).mul ((n27_e_slope (2 * π * I)).inv₀
    n27_e_two_pi_I_ne_zero).neg
  rw [alHat_one hq0 hq] at hlim
  have hval : (1 : ℂ) * (-(-1) * qPochhammerInf q q ^ 3) / qPochhammerInf q q ^ 3 *
      -(2 * π * I)⁻¹ = -1 / (2 * π * I) := by
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [n27_e_eventually_lat hσ 0, self_mem_nhdsWithin] with w hw hw0
  have hw0' : w ≠ 0 := hw0
  have hu0 : cexp (2 * π * I * w) ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, -cexp (2 * π * I * w) * -1 ≠ q ^ k := fun k ↦ by
    rw [neg_mul_neg, mul_one]; exact n27_e_u_ne hw k
  have hA := alHat_eq hq0 hq (neg_ne_zero.2 hu0) (by norm_num : (-1 : ℂ) ≠ 0) hxz
  rw [neg_mul_neg, mul_one, jTheta_eq hq] at hA
  have hj : jTheta q (cexp (2 * π * I * w)) ≠ 0 :=
    jTheta_ne_zero hq0 hq hu0 (n27_e_u_ne hw)
  rw [jTheta_eq hq] at hj
  have h1 : cexp (2 * π * I * w) - 1 ≠ 0 := fun h ↦ hj (by rw [show (1 : ℂ) - cexp
    (2 * π * I * w) = -(cexp (2 * π * I * w) - 1) by ring, h, neg_zero, zero_mul])
  have h2 : jThetaHat q (cexp (2 * π * I * w)) ≠ 0 := right_ne_zero_of_mul hj
  simp only [Pi.div_apply]
  have h1' : 1 - cexp (2 * π * I * w) ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  have key : -((cexp (2 * π * I * w) - 1) / w)⁻¹ = w / (1 - cexp (2 * π * I * w)) := by
    rw [inv_div, ← div_neg, neg_sub]
  rw [n27_e_A_eq, ← hq_def, hA, key]
  generalize cexp (2 * π * I * w) = u at h1' h2 ⊢
  field_simp

/-- `Res_{w=0} B = −σ/(2πi)`: `w·B(w) → −σ/(2πi)`. -/
theorem n27_e_B_residue (hσ : 0 < σ.im) :
    Tendsto (fun w ↦ w * n27_e_B σ w) (𝓝[≠] 0) (𝓝 (-σ / (2 * π * I))) := by
  have hs := n27_e_sigma_ne_zero hσ
  set P := n27_e_p σ with hP
  have hP0 : P ≠ 0 := n27_e_p_ne_zero σ
  have hq0 : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0
  have hq : ‖P ^ 2‖ < 1 := n27_e_p_sq_norm hσ
  have hJ1 : qPochhammerInf (P ^ 2) (P ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hq
  have hJ0 : qPochhammerInf (P ^ 2) (P ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hJ1
  have ev : ∀ w : ℂ, cexp (2 * π * I * w / σ) = cexp (2 * π * I / σ * w) := fun w ↦ by
    congr 1; ring
  have hv : Tendsto (fun w : ℂ ↦ cexp (2 * π * I * w / σ)) (𝓝[≠] 0) (𝓝 1) := by
    simp only [ev]; exact n27_e_tendsto_cexp _
  have c1 : Tendsto (fun w : ℂ ↦ cexp (π * I * w / σ)) (𝓝[≠] 0) (𝓝 1) := by
    have e : ∀ w : ℂ, cexp (π * I * w / σ) = cexp (π * I / σ * w) := fun w ↦ by
      congr 1; ring
    simp only [e]; exact n27_e_tendsto_cexp _
  have hv2 : Tendsto (fun w : ℂ ↦ P ^ 2 * cexp (2 * π * I * w / σ)) (𝓝[≠] 0)
      (𝓝 (P ^ 2 * 1)) := tendsto_const_nhds.mul hv
  have c2 : Tendsto (fun w : ℂ ↦ alHat (P ^ 2) P (P ^ 2 * cexp (2 * π * I * w / σ))) (𝓝[≠] 0)
      (𝓝 (alHat (P ^ 2) P (P ^ 2 * 1))) :=
    (((differentiableOn_alHat hq0 hq hP0).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hq0))).continuousAt.tendsto).comp hv2
  have c3 : Tendsto (fun w : ℂ ↦ jThetaHat (P ^ 2) (cexp (2 * π * I * w / σ))) (𝓝[≠] 0)
      (𝓝 (jThetaHat (P ^ 2) 1)) :=
    ((differentiableAt_jThetaHat hq one_ne_zero).continuousAt.tendsto).comp hv
  rw [jThetaHat_one] at c3
  have hsl : Tendsto (fun w : ℂ ↦ (cexp (2 * π * I * w / σ) - 1) / w) (𝓝[≠] 0)
      (𝓝 (2 * π * I / σ)) := by
    simp only [ev]; exact n27_e_slope _
  have hlim := (((c1.mul c2).mul hv.neg).div c3 hJ0).mul
    (hsl.inv₀ (div_ne_zero n27_e_two_pi_I_ne_zero hs)).neg
  rw [alHat_mul_q hq0 hq hP0 one_ne_zero, alHat_one hq0 hq, jTheta_one hq] at hlim
  have hval : (1 : ℂ) * ((P)⁻¹ * (-P * qPochhammerInf (P ^ 2) (P ^ 2) ^ 3) -
      1⁻¹ * jTheta (P ^ 2) P * 0) * -1 / qPochhammerInf (P ^ 2) (P ^ 2) ^ 3 *
      -(2 * π * I / σ)⁻¹ = -σ / (2 * π * I) := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [n27_e_eventually_lat hσ 0, self_mem_nhdsWithin] with w hw hw0
  have hw0' : w ≠ 0 := hw0
  set v := cexp (2 * π * I * w / σ) with hv_def
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, P * v * P ≠ (P ^ 2) ^ k := fun k ↦ by
    rw [show P * v * P = P ^ 2 * v by ring]; exact n27_e_p2v_ne hσ hw k
  have hB := alHat_eq hq0 hq (mul_ne_zero hP0 hv0) hP0 hxz
  rw [show P * v * P = P ^ 2 * v by ring, jTheta_mul_q hq0 hq hv0, jTheta_eq hq] at hB
  have hj : jTheta (P ^ 2) v ≠ 0 := jTheta_ne_zero hq0 hq hv0 (n27_e_v_ne hσ hw)
  rw [jTheta_eq hq] at hj
  have h1 : v - 1 ≠ 0 := fun h ↦ hj (by rw [show (1 : ℂ) - v = -(v - 1) by ring, h, neg_zero,
    zero_mul])
  have h2 : jThetaHat (P ^ 2) v ≠ 0 := right_ne_zero_of_mul hj
  simp only [Pi.div_apply]
  rw [n27_e_B_eq, ← hP, ← hv_def, hB]
  field_simp
  ring

/-- **Lemma P21** (v65 §2): for `Im σ > 0`,
(i) `A(w + 1) = −A(w)`, `A(w + σ) = q^{1/2}e^{πiw}·Θ₀ + q^{1/2}e^{2πiw}·A(w)`;
(ii) `B(w + σ) = −B(w)`, `B(w + 1) = e^{−πiw/σ}·Θ₁ − e^{−2πiw/σ}·B(w)`;
(iii) `Res_{w=0} A = −1/(2πi)`, `Res_{w=0} B = −σ/(2πi)`.

Scope: `A`, `B` are the series of the text (`n27_e_A`, `n27_e_B`, `tsum` over `ℤ`); the
relations with a shift of the series index ((i) second, (ii) second) are stated for `w` off the
lattice `ℤ + ℤσ`, where the series converge (the relations of the meromorphic functions); the
first relations hold for all `w`. The residues (iii) are stated as the limits of `w·A(w)`,
`w·B(w)` as `w → 0`, `w ≠ 0`.
[formalises: v65 Lemma P21] -/
theorem n27_lemmaP21 (hσ : 0 < σ.im) :
    (∀ w, n27_e_A σ (w + 1) = -n27_e_A σ w) ∧
    (∀ w, (∀ m n : ℤ, w ≠ m + n * σ) →
      n27_e_A σ (w + σ) = n27_e_qp σ (1 / 2) * cexp (π * I * w) * n27_e_Th0 σ +
        n27_e_qp σ (1 / 2) * cexp (2 * π * I * w) * n27_e_A σ w) ∧
    (∀ w, n27_e_B σ (w + σ) = -n27_e_B σ w) ∧
    (∀ w, (∀ m n : ℤ, w ≠ m + n * σ) →
      n27_e_B σ (w + 1) = cexp (-(π * I * w / σ)) * n27_e_Th1 σ -
        cexp (-(2 * π * I * w / σ)) * n27_e_B σ w) ∧
    Tendsto (fun w ↦ w * n27_e_A σ w) (𝓝[≠] 0) (𝓝 (-1 / (2 * π * I))) ∧
    Tendsto (fun w ↦ w * n27_e_B σ w) (𝓝[≠] 0) (𝓝 (-σ / (2 * π * I))) :=
  ⟨n27_e_A_add_one σ, fun _ hw ↦ n27_e_A_add_sigma hσ hw, n27_e_B_add_sigma hσ,
    fun _ hw ↦ n27_e_B_add_one hσ hw, n27_e_A_residue hσ, n27_e_B_residue hσ⟩

end MockTheta.N27
