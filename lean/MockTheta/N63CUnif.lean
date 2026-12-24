module

public import MockTheta.N63CNorm
public import MockTheta.N56U2
public import MockTheta.N46P344
import Mathlib.Tactic

/-!
# v252 Theorem 279 (2) and v255 Theorem 284 (2) for `X ≥ X₀`

Notation of `N53T284B`, `N63CNorm`: `X` a natural number (either parity), `x = 1/X`,
`b = √x`, `P = n33_P x`, `z = e^{2πia}`, `I = n29_FI (π/18) x`, `Π = n53_Pi a X`,
`T_dec = n53_Tdec a X`, `L₀ = n63_c_L0 a X`, `E₀ = i·P·e^{−πia}·z^X·I(a/b)`.

With absolute constants `C`, `X₀` (for every `X ≥ X₀`):
* `n63_c_unif_rho1`: `|−iPe^{−πia}I((a − 1)/b) − Π| ≤ (C/X)|Π|` on `[0.01, 1)` (Case C and the
  middle interval, `N56.n56_thm13_unif`);
* `n63_c_unif_rho2`: `E₀ = L₀(1 + ρ₂ᶜ)` with `|ρ₂ᶜ| ≤ C/X` on `(0, 1)` (Cases B, D and
  `N53.n53_lemmaP351_one`);
* `n63_c_unif_rhop`: `|−iPe^{−πia}z^X I((a + 1)/b) − Π| ≤ (C/X)|Π|` on `(0, 0.15]` (Case A on
  `(0, 0.01]`; on `[0.01, 0.15]` from `ρ₁`, `ρ₂` and the shift identity
  `I((a − 1)/b) = z^X I((a + 1)/b) + z^X e^{−πiX} I(a/b)`, `n63_c_shift_X`, since
  `T_dec ≤ 100π/X` there).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N56 QSeries.Analytic

lemma n63_c_xX {x₁ : ℝ} (hx₁ : 0 < x₁) {X : ℕ} (hX : ⌈1 / x₁⌉₊ + 1 ≤ X) :
    0 < X ∧ 0 < n46_xX X ∧ n46_xX X ≤ x₁ := by
  have hX0 : 0 < X := by omega
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  refine ⟨hX0, by unfold n46_xX; positivity, ?_⟩
  have hc : (1 / x₁ : ℝ) ≤ ⌈1 / x₁⌉₊ := Nat.le_ceil _
  have hc2 : ((⌈1 / x₁⌉₊ + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX
  push_cast at hc2
  unfold n46_xX
  rw [inv_le_comm₀ hXr hx₁, ← one_div]
  linarith

/-- The shift identity at `x = 1/X`, any `X ≥ 1`. -/
lemma n63_c_shift_X {X : ℕ} (hX : 0 < X) (a : ℝ) :
    n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) =
      cexp (2 * π * I * a) ^ X * n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) +
      cexp (2 * π * I * a) ^ X * cexp (-(π * I * X)) *
        n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) := by
  have hpi := Real.pi_pos
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  set x := n46_xX X
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hX1 : ((X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hxX : (x : ℂ) = ((X : ℂ))⁻¹ := by simp [x, n46_xX]
  have hx2 : (β : ℂ) ^ 2 = (X : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le, ← hxX]
  have h := n46_I_shift (δ := π / 18) hx (by positivity) (by linarith) (a / β)
  have e1 : ((a / β : ℝ) : ℂ) - 1 / z9_b x = (a - 1) / z9_b x := by rw [hb]; push_cast; ring
  have e2 : ((a / β : ℝ) : ℂ) + 1 / z9_b x = (a + 1) / z9_b x := by rw [hb]; push_cast; ring
  have e3 : ((a / β : ℝ) : ℂ) = a / z9_b x := by rw [hb]; push_cast; ring
  have hP : π * I / x = π * I * X := by rw [hxX, div_inv_eq_mul]
  have hz : cexp (2 * π * I * a) ^ X = cexp (2 * π * I * (a / z9_b x) / z9_b x) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hX2 : (X : ℂ) = ((β : ℂ) ^ 2)⁻¹ := by rw [hx2, inv_inv]
    rw [hb, hX2]; field_simp
  rw [e1, e2, e3, hP] at h
  rw [h, hz, sub_eq_add_neg, Complex.exp_add]
  have : cexp (-(π * I * X)) * cexp (π * I * X) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (cexp (2 * π * I * (a / z9_b x) / z9_b x) *
    n29_FI (π / 18) x ((a + 1) / z9_b x)) * this

/-- **Uniform `ρ₁` on `[0.01, 1)`.** -/
theorem n63_c_unif_rho1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0.01 ≤ a → a < 1 →
      ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        C / X * ‖n53_Pi a X‖ := by
  have hpi := Real.pi_pos
  obtain ⟨K₁, x₁, hx₁, h₁⟩ := n63_c_asymC
  obtain ⟨x₂, hx₂, K₂, h₂⟩ := n56_thm13_unif (by norm_num : (0 : ℝ) < 0.01)
    (by norm_num : (0.99 : ℝ) < 1)
  set x₀ := min x₁ x₂
  have hx₀ : 0 < x₀ := lt_min hx₁ hx₂
  refine ⟨max |K₁| |K₂| + π, by positivity, ⌈1 / x₀⌉₊ + 1, fun X hX a ha0 ha1 ↦ ?_⟩
  obtain ⟨hX0, hx, hxx⟩ := n63_c_xX hx₀ hX
  have ha0' : 0 < a := by linarith
  have hK : ∀ K : ℝ, |K| ≤ max |K₁| |K₂| → (|K| + π) / X * ‖n53_Pi a X‖ ≤
      (max |K₁| |K₂| + π) / X * ‖n53_Pi a X‖ := fun K hK ↦ by gcongr
  rcases le_total a 0.99 with h | h
  · have hb := h₂ a ⟨ha0, h⟩ (π / 18) (by positivity) (by linarith) _ hx
      (hxx.trans (min_le_right _ _))
    rw [← n63_c_M13_eq56 hx] at hb
    exact (n63_c_rho1_of ha0' ha1 hX0 hb).trans (hK _ (le_max_right _ _))
  · have hb := h₁ a h ha1 (π / 18) (by positivity) (by linarith) _ hx
      (hxx.trans (min_le_left _ _))
    exact (n63_c_rho1_of ha0' ha1 hX0 hb).trans (hK _ (le_max_left _ _))

lemma n63_c_Mdec_ne {a x : ℝ} (h0 : 0 < a) (h1 : a < 1) (hx : 0 < x) : n63_c_Mdec a x ≠ 0 := by
  have hpi := Real.pi_pos
  rw [← norm_pos_iff, n63_c_norm_Mdec h0 h1 hx]
  have hW : 0 < ‖n46_W a‖ := by linarith [n53_l_norm_W_ge a]
  have h2W : 0 < ‖1 + 2 * n46_W a‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have := Real.sqrt_pos.2 hx
  have : 0 < Real.sqrt (2 * π * (2 * π * x) * ‖n46_W a‖ / ‖1 + 2 * n46_W a‖) :=
    Real.sqrt_pos.2 (by positivity)
  positivity

/-- **Uniform `ρ₂ᶜ` on `(0, 1)`**: `E₀ = L₀(1 + ρ₂ᶜ)`, `|ρ₂ᶜ| ≤ C/X`. -/
theorem n63_c_unif_rho2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0 < a → a < 1 →
      ∃ r : ℂ, ‖r‖ ≤ C / X ∧
        I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_L0 a X * (1 + r) := by
  have hpi := Real.pi_pos
  obtain ⟨K₁, x₁, hx₁, h₁⟩ := n63_c_asymBD
  obtain ⟨x₂, hx₂, K₂, h₂⟩ := n53_lemmaP351_one (by norm_num : (0 : ℝ) < 0.01)
    (by norm_num : (0.99 : ℝ) < 1)
  set x₀ := min x₁ x₂
  have hx₀ : 0 < x₀ := lt_min hx₁ hx₂
  set C := |K₁| + 2 * π * |K₂| with hCd
  refine ⟨C, by positivity, ⌈1 / x₀⌉₊ + 1, fun X hX a ha0 ha1 ↦ ?_⟩
  obtain ⟨hX0, hx, hxx⟩ := n63_c_xX hx₀ hX
  have hxX : n46_xX X = 1 / X := by rw [n46_xX, one_div]
  suffices hs : ∃ r : ℂ, ‖r‖ ≤ C / X ∧
      n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_Mdec a (n46_xX X) * (1 + r) by
    obtain ⟨r, hr, he⟩ := hs
    refine ⟨r, hr, ?_⟩
    rw [he, n63_c_L0]; ring
  by_cases hm : 0.01 ≤ a ∧ a ≤ 0.99
  · obtain ⟨r, hr, he⟩ := h₂ a hm _ hx (hxx.trans (min_le_right _ _)) (π / 18) (by positivity)
      (by linarith)
    refine ⟨r, ?_, he⟩
    rw [n63_c_norm_t hx] at hr
    refine hr.trans ?_
    rw [hxX]
    calc K₂ * (2 * π * (1 / X)) ≤ |K₂| * (2 * π * (1 / X)) := by
          gcongr; exact le_abs_self _
      _ ≤ C / X := by
          rw [show |K₂| * (2 * π * (1 / (X : ℝ))) = 2 * π * |K₂| / X by ring]
          gcongr; rw [hCd]; linarith [abs_nonneg K₁]
  · have hend : a ≤ 0.01 ∨ 0.99 ≤ a := by
      by_contra hc; push Not at hc; exact hm ⟨hc.1.le, hc.2.le⟩
    have hb := h₁ a ha0 ha1 hend (π / 18) (by positivity) (by linarith) _ hx
      (hxx.trans (min_le_left _ _))
    obtain ⟨r, hr, he⟩ := n63_c_rel (n63_c_Mdec_ne ha0 ha1 hx) hb
    refine ⟨r, hr.trans ?_, he⟩
    rw [hxX]
    calc K₁ * (1 / X) ≤ |K₁| * (1 / X) := by gcongr; exact le_abs_self _
      _ ≤ C / X := by
          rw [show |K₁| * (1 / (X : ℝ)) = |K₁| / X by ring]
          gcongr; rw [hCd]
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (abs_nonneg K₂); linarith

/-- `e^{−y} ≤ 1/y`. -/
lemma n63_c_exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, le_div_iff₀ hy, inv_mul_le_iff₀ (Real.exp_pos y)]
  linarith [Real.add_one_le_exp y]

/-- `T_dec ≤ 100π/X` on `[0.01, 0.99]`. -/
lemma n63_c_Tdec_le {a : ℝ} (h0 : 0.01 ≤ a) (h1 : a ≤ 0.99) {X : ℕ} (hX : 0 < X) :
    n53_Tdec a X ≤ 100 * π / X := by
  have hpi := Real.pi_pos
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hV := n53_vv_Vol_lower (by linarith : 0 < a) (by linarith : a < 1)
  have hm : 0.01 ≤ min a (1 - a) := le_min h0 (by linarith)
  have hC := n53_vv_Cl2_pos
  have hVol : 0.02 ≤ n53_Vol a := by nlinarith
  rw [n53_Tdec, n53_kappa]
  have hy : 0 < X * 0.02 / π := by positivity
  calc ‖n46_W a‖ * Real.exp (-(2 * (X * n53_Vol a / (2 * π))))
      ≤ 2 * Real.exp (-(X * 0.02 / π)) := by
        gcongr
        · exact n53_l_norm_W_le a
        · rw [show 2 * (X * n53_Vol a / (2 * π)) = X * n53_Vol a / π by field_simp]
          gcongr
    _ ≤ 2 * (1 / (X * 0.02 / π)) := by gcongr; exact n63_c_exp_neg_le hy
    _ = 100 * π / X := by field_simp; norm_num

/-- **Uniform `ρ₊` on `(0, 0.15]`.** -/
theorem n63_c_unif_rhop :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ 0.15 →
      ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        C / X * ‖n53_Pi a X‖ := by
  have hpi := Real.pi_pos
  obtain ⟨KA, xA, hxA, hA⟩ := n63_c_asymA
  obtain ⟨C₁, hC₁, X₁, h₁⟩ := n63_c_unif_rho1
  obtain ⟨C₂, hC₂, X₂, h₂⟩ := n63_c_unif_rho2
  set XA := ⌈1 / xA⌉₊ + 1
  set C := (|KA| + π) + C₁ + 100 * π * (1 + C₂) with hCd
  refine ⟨C, by positivity, max XA (max X₁ X₂), fun X hX a ha0 ha1 ↦ ?_⟩
  have hXA : XA ≤ X := (le_max_left _ _).trans hX
  have hX1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  obtain ⟨hX0, hx, hxx⟩ := n63_c_xX hxA hXA
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  have hPi0 := norm_nonneg (n53_Pi a X)
  have hz1 : ‖cexp (2 * π * I * a) ^ X‖ = 1 := n63_c_norm_z a X
  rcases le_total a 0.01 with h | h
  · -- Case A
    have hb := hA a ha0 h (π / 18) (by positivity) (by linarith) _ hx hxx
    have hze : cexp (2 * π * I * a) ^ X *
        cexp (-(4 * π ^ 2 * a) / (-2 * π * I * (n46_xX X : ℂ))) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have hXx : (X : ℂ) * (n46_xX X : ℂ) = 1 := by
        have hX1 : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
        simp only [n46_xX]; push_cast; field_simp
      have hden : -2 * π * I * (n46_xX X : ℂ) ≠ 0 := by
        have h1 : (n46_xX X : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
        have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) I_ne_zero) h1
      have : -(4 * π ^ 2 * a) / (-2 * π * I * (n46_xX X : ℂ)) = -((X : ℂ) * (2 * π * I * a)) := by
        rw [div_eq_iff hden]
        linear_combination (4 * π ^ 2 * a) * hXx - (4 * π ^ 2 * a * X * n46_xX X) * I_sq
      rw [this, add_neg_cancel, Complex.exp_zero]
    have hb' : ‖cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) -
          n51_M13 a (n46_W a) (n46_xX X)‖ ≤
        KA * n46_xX X * ‖n51_M13 a (n46_W a) (n46_xX X)‖ := by
      set M := n51_M13 a (n46_W a) (n46_xX X)
      set e := cexp (-(4 * π ^ 2 * a) / (-2 * π * I * (n46_xX X : ℂ)))
      set z := cexp (2 * π * I * a) ^ X
      have e1 : z * n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - M =
          z * (n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - M * e) := by
        linear_combination M * hze
      have e2 : ‖M‖ = ‖M * e‖ := by
        have := congrArg norm (show M = z * (M * e) by linear_combination (-M) * hze)
        rw [norm_mul, hz1, one_mul] at this; exact this
      rw [e1, norm_mul, hz1, one_mul, e2]; exact hb
    have := n63_c_rho1_of ha0 (by linarith) hX0 hb'
    rw [show -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
        n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) =
      -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * (cexp (2 * π * I * a) ^ X *
        n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X))) by ring]
    refine this.trans ?_
    gcongr
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 100 * π) (by linarith : 0 ≤ 1 + C₂)
    rw [hCd]; linarith
  · -- the middle part `[0.01, 0.15]`
    have hρ₁ := h₁ X hX1 a h (by linarith)
    obtain ⟨r, hr, hE⟩ := h₂ X hX2 a ha0 (by linarith)
    have hsh := n63_c_shift_X hX0 a
    have hs1 : ‖cexp (-(π * I * X))‖ = 1 := by
      rw [show -((π : ℂ) * I * X) = ((-(π * X)) : ℝ) * I by push_cast; ring, n63_c_norm_unit]
    have e : -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - n53_Pi a X =
        (-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) - n53_Pi a X) +
        cexp (-(π * I * X)) * (I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          cexp (2 * π * I * a) ^ X * n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))) := by
      rw [hsh]; ring
    have hT := n63_c_Tdec_le h (by linarith) hX0
    have hr1 : ‖1 + r‖ ≤ 1 + C₂ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      have : C₂ / X ≤ C₂ := div_le_self hC₂ (by exact_mod_cast hX0)
      linarith
    have hE0 : ‖n63_c_L0 a X * (1 + r)‖ ≤ ‖n53_Pi a X‖ * (100 * π / X) * (1 + C₂) := by
      rw [norm_mul, n63_c_L0_norm ha0 (by linarith) hX0]
      gcongr
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hs1, one_mul, hE]
    refine (add_le_add hρ₁ hE0).trans ?_
    rw [show C₁ / X * ‖n53_Pi a X‖ + ‖n53_Pi a X‖ * (100 * π / X) * (1 + C₂) =
      (C₁ + 100 * π * (1 + C₂)) / X * ‖n53_Pi a X‖ by ring]
    gcongr
    rw [hCd]; linarith [abs_nonneg KA]

end MockTheta.N63
