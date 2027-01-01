module

public import MockTheta.N77AK7Theta
import Mathlib.Tactic

/-!
# Periodicity of `Θ₀`, `Θ₁` and the splitting of `Θ_D`

Multiplication by `η² = 7 + 4√3` permutes the lattices of `Θ₀` and `Θ₁` (`n77_ak7_g0`,
`n77_ak7_g1`) and preserves weights and norms, so `Θ₀[h](V, u + L) = Θ₀[h](V, u)` and likewise for
`Θ₁` (`n77_ak7_Th0_periodic`, `n77_ak7_Th1_periodic`). The four maps `λ ↦ (1 ± √3)λ` from the
lattices of `Θ₀`, `Θ₁` to that of `Θ_D` form a bijection (`n77_ak7_E_bij`); this gives
`n77_ak7_ThD_split` and `∫₀^L Θ_D[h] = 2∫₀^L Θ₀[h̃]` (`n77_ak7_int_ThD`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N77

/-- Continuity from continuity on all `[−M, M]`. -/
lemma n77_ak7_cont_of {F : ℝ → ℝ} (hF : ∀ M, ContinuousOn F (Icc (-M) M)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  refine (hF (|x| + 1)).continuousAt (Icc_mem_nhds ?_ ?_) <;>
    linarith [le_abs_self x, neg_abs_le x]

lemma n77_ak7_Th0_cont {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) :
    Continuous (n77_ak7_Th0 h V) := n77_ak7_cont_of (n77_ak7_cont0 hh hV)

lemma n77_ak7_Th1_cont {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) :
    Continuous (n77_ak7_Th1 h V) := n77_ak7_cont_of (n77_ak7_cont1 hh hV)

lemma n77_ak7_ThD_cont {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) :
    Continuous (n77_ak7_ThD h V) := n77_ak7_cont_of (n77_ak7_contD hh hV)

/-! ### Periodicity -/

/-- Multiplication by `η²` on the lattice of `Θ₀`. -/
def n77_ak7_g0 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (7 * p.1 + 8 * p.2 + 1, 6 * p.1 + 7 * p.2 + 1)
  invFun p := (7 * p.1 - 8 * p.2 + 1, -6 * p.1 + 7 * p.2 - 1)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

/-- Multiplication by `η²` on the lattice of `Θ₁`. -/
def n77_ak7_g1 : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (7 * p.1 + 8 * p.2 + 5, 6 * p.1 + 7 * p.2 + 4)
  invFun p := (7 * p.1 - 8 * p.2 - 3, -6 * p.1 + 7 * p.2 + 2)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

lemma n77_ak7_g0_apply (p : ℤ × ℤ) :
    n77_ak7_g0 p = (7 * p.1 + 8 * p.2 + 1, 6 * p.1 + 7 * p.2 + 1) := rfl

lemma n77_ak7_g1_apply (p : ℤ × ℤ) :
    n77_ak7_g1 p = (7 * p.1 + 8 * p.2 + 5, 6 * p.1 + 7 * p.2 + 4) := rfl

lemma n77_ak7_phi0_g0 (p : ℤ × ℤ) : n77_ak7_phi0 (n77_ak7_g0 p) = n77_ak7_phi0 p := by
  rw [n77_ak7_g0_apply]; unfold n77_ak7_phi0 n77_ak7_chi n77_ak7_par; dsimp only
  rcases (by omega : p.1 % 4 = 0 ∨ p.1 % 4 = 1 ∨ p.1 % 4 = 2 ∨ p.1 % 4 = 3) with h | h | h | h <;>
    rcases (by omega : p.2 % 4 = 0 ∨ p.2 % 4 = 1 ∨ p.2 % 4 = 2 ∨ p.2 % 4 = 3) with
      h' | h' | h' | h' <;> split_ifs <;> first | omega | norm_num

lemma n77_ak7_phi1_g1 (p : ℤ × ℤ) : n77_ak7_phi1 (n77_ak7_g1 p) = n77_ak7_phi1 p := by
  rw [n77_ak7_g1_apply]; unfold n77_ak7_phi1 n77_ak7_chi; dsimp only
  rcases (by omega : p.1 % 4 = 0 ∨ p.1 % 4 = 1 ∨ p.1 % 4 = 2 ∨ p.1 % 4 = 3) with h | h | h | h <;>
    rcases (by omega : p.2 % 4 = 0 ∨ p.2 % 4 = 1 ∨ p.2 % 4 = 2 ∨ p.2 % 4 = 3) with
      h' | h' | h' | h' <;> split_ifs <;> first | omega | norm_num

lemma n77_ak7_N0_g0 (p : ℤ × ℤ) : n77_ak7_N0 (n77_ak7_g0 p) = n77_ak7_N0 p := by
  simp only [n77_ak7_g0_apply, n77_ak7_N0]; ring

lemma n77_ak7_N1_g1 (p : ℤ × ℤ) : n77_ak7_N1 (n77_ak7_g1 p) = n77_ak7_N1 p := by
  simp only [n77_ak7_g1_apply, n77_ak7_N1]; ring

lemma n77_ak7_l0_g0 (p : ℤ × ℤ) :
    n77_ak7_l0 (n77_ak7_g0 p) = n77_ak7_l0 p * rexp n77_ak7_L ∧
      n77_ak7_l0c (n77_ak7_g0 p) = n77_ak7_l0c p * rexp (-n77_ak7_L) := by
  rw [n77_ak7_exp_L, n77_ak7_exp_neg_L]
  simp only [n77_ak7_g0_apply, n77_ak7_l0, n77_ak7_l0c]; push_cast
  constructor
  · linear_combination (-16 * (p.2 : ℝ)) * n77_ak7_s3
  · linear_combination (-16 * (p.2 : ℝ)) * n77_ak7_s3

lemma n77_ak7_l1_g1 (p : ℤ × ℤ) :
    n77_ak7_l1 (n77_ak7_g1 p) = n77_ak7_l1 p * rexp n77_ak7_L ∧
      n77_ak7_l1c (n77_ak7_g1 p) = n77_ak7_l1c p * rexp (-n77_ak7_L) := by
  rw [n77_ak7_exp_L, n77_ak7_exp_neg_L]
  simp only [n77_ak7_g1_apply, n77_ak7_l1, n77_ak7_l1c]; push_cast
  constructor
  · linear_combination (-8 * (2 * (p.2 : ℝ) + 1)) * n77_ak7_s3
  · linear_combination (-8 * (2 * (p.2 : ℝ) + 1)) * n77_ak7_s3

theorem n77_ak7_Th0_periodic (h : ℤ → ℝ) (V : ℝ) :
    Function.Periodic (n77_ak7_Th0 h V) n77_ak7_L := by
  intro u
  rw [n77_ak7_Th0, n77_ak7_Th0]
  conv_rhs => rw [← n77_ak7_g0.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [n77_ak7_phi0_g0, n77_ak7_N0_g0, n77_ak7_f_shift, (n77_ak7_l0_g0 p).1, (n77_ak7_l0_g0 p).2]

theorem n77_ak7_Th1_periodic (h : ℤ → ℝ) (V : ℝ) :
    Function.Periodic (n77_ak7_Th1 h V) n77_ak7_L := by
  intro u
  rw [n77_ak7_Th1, n77_ak7_Th1]
  conv_rhs => rw [← n77_ak7_g1.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [n77_ak7_phi1_g1, n77_ak7_N1_g1, n77_ak7_f_shift, (n77_ak7_l1_g1 p).1, (n77_ak7_l1_g1 p).2]

/-! ### The four maps `λ ↦ (1 ± √3)λ` -/

def n77_ak7_P0 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 2 * p.2, 3 * p.1 + 2 * p.2)
def n77_ak7_M0 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 2 * p.2, 2 * p.2 - 3 * p.1 - 1)
def n77_ak7_P1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 2 * p.2 + 1, 3 * p.1 + 2 * p.2 + 1)
def n77_ak7_M1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 2 * p.2 - 1, 2 * p.2 - 3 * p.1)

/-- The combined map. -/
def n77_ak7_E : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℤ)) → ℤ × ℤ :=
  Sum.elim (Sum.elim n77_ak7_P0 n77_ak7_M0) (Sum.elim n77_ak7_P1 n77_ak7_M1)

theorem n77_ak7_E_bij : Function.Bijective n77_ak7_E := by
  constructor
  · rintro ((a | a) | (a | a)) ((b | b) | (b | b)) e <;>
      simp only [n77_ak7_E, Sum.elim_inl, Sum.elim_inr, n77_ak7_P0, n77_ak7_M0, n77_ak7_P1,
        n77_ak7_M1, Prod.mk.injEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;>
      first | (ext <;> omega) | omega
  · rintro ⟨a, j⟩
    rcases Int.emod_two_eq_zero_or_one (a + j) with hp | hp
    · rcases Int.emod_two_eq_zero_or_one ((3 * a - j) / 2) with hm | hm
      · refine ⟨Sum.inl (Sum.inl ((j - a) / 2, (3 * a - j) / 4)), ?_⟩
        simp only [n77_ak7_E, Sum.elim_inl, n77_ak7_P0, Prod.mk.injEq]; omega
      · refine ⟨Sum.inr (Sum.inl ((j - a) / 2, ((3 * a - j) / 2 - 1) / 2)), ?_⟩
        simp only [n77_ak7_E, Sum.elim_inl, Sum.elim_inr, n77_ak7_P1, Prod.mk.injEq]; omega
    · rcases Int.emod_two_eq_zero_or_one ((3 * a + j + 1) / 2) with hm | hm
      · refine ⟨Sum.inl (Sum.inr (-((a + j + 1) / 2), -((3 * a + j + 1) / 4))), ?_⟩
        simp only [n77_ak7_E, Sum.elim_inl, Sum.elim_inr, n77_ak7_M0, Prod.mk.injEq]; omega
      · refine ⟨Sum.inr (Sum.inr (-((a + j + 1) / 2), -(((3 * a + j + 1) / 2 + 1) / 2))), ?_⟩
        simp only [n77_ak7_E, Sum.elim_inr, n77_ak7_M1, Prod.mk.injEq]; omega

lemma n77_ak7_s2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)

/-- `((1 + √3)/√2)² = e^{2c}`, `((1 − √3)/√2)² = e^{−2c}`. -/
lemma n77_ak7_sq_plus : ((1 + √3) / √2) ^ 2 = rexp n77_ak7_c ^ 2 := by
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * n77_ak7_c = 2 * n77_ak7_c by norm_num,
    n77_ak7_exp_2c, div_pow, n77_ak7_s2sq, n77_ak7_eta]
  linear_combination (1 / 2 : ℝ) * n77_ak7_s3

lemma n77_ak7_sq_minus : ((1 - √3) / √2) ^ 2 = rexp (-n77_ak7_c) ^ 2 := by
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -n77_ak7_c = -(2 * n77_ak7_c) by ring,
    n77_ak7_exp_neg_2c, div_pow, n77_ak7_s2sq]
  linear_combination (1 / 2 : ℝ) * n77_ak7_s3

lemma n77_ak7_f_plus (V u a b : ℝ) :
    n77_ak7_f V u (a * ((1 + √3) / √2)) (b * ((1 - √3) / √2)) =
      n77_ak7_f V (u + n77_ak7_c) a b := by
  rw [n77_ak7_f_shift]
  exact n77_ak7_f_sq (by rw [mul_pow, mul_pow, n77_ak7_sq_plus])
    (by rw [mul_pow, mul_pow, n77_ak7_sq_minus])

lemma n77_ak7_f_minus (V u a b : ℝ) :
    n77_ak7_f V u (a * ((1 - √3) / √2)) (b * ((1 + √3) / √2)) =
      n77_ak7_f V (u - n77_ak7_c) a b := by
  rw [show u - n77_ak7_c = u + -n77_ak7_c by ring, n77_ak7_f_shift, neg_neg]
  exact n77_ak7_f_sq (by rw [mul_pow, mul_pow, n77_ak7_sq_minus])
    (by rw [mul_pow, mul_pow, n77_ak7_sq_plus])

lemma n77_ak7_lD_P0 (p : ℤ × ℤ) :
    n77_ak7_lD (n77_ak7_P0 p) = n77_ak7_l0 p * ((1 + √3) / √2) ∧
      n77_ak7_lDc (n77_ak7_P0 p) = n77_ak7_l0c p * ((1 - √3) / √2) := by
  simp only [n77_ak7_lD, n77_ak7_lDc, n77_ak7_l0, n77_ak7_l0c, n77_ak7_P0]; push_cast
  refine ⟨?_, ?_⟩ <;> rw [mul_div_assoc', div_left_inj₀ n77_ak7_s2_pos.ne'] <;>
    linear_combination (-4 * (p.2 : ℝ)) * n77_ak7_s3

lemma n77_ak7_lD_M0 (p : ℤ × ℤ) :
    n77_ak7_lD (n77_ak7_M0 p) = n77_ak7_l0 p * ((1 - √3) / √2) ∧
      n77_ak7_lDc (n77_ak7_M0 p) = n77_ak7_l0c p * ((1 + √3) / √2) := by
  simp only [n77_ak7_lD, n77_ak7_lDc, n77_ak7_l0, n77_ak7_l0c, n77_ak7_M0]; push_cast
  refine ⟨?_, ?_⟩ <;> rw [mul_div_assoc', div_left_inj₀ n77_ak7_s2_pos.ne'] <;>
    linear_combination (4 * (p.2 : ℝ)) * n77_ak7_s3

lemma n77_ak7_lD_P1 (p : ℤ × ℤ) :
    n77_ak7_lD (n77_ak7_P1 p) = n77_ak7_l1 p * ((1 + √3) / √2) ∧
      n77_ak7_lDc (n77_ak7_P1 p) = n77_ak7_l1c p * ((1 - √3) / √2) := by
  simp only [n77_ak7_lD, n77_ak7_lDc, n77_ak7_l1, n77_ak7_l1c, n77_ak7_P1]; push_cast
  refine ⟨?_, ?_⟩ <;> rw [mul_div_assoc', div_left_inj₀ n77_ak7_s2_pos.ne'] <;>
    linear_combination (-2 * (2 * (p.2 : ℝ) + 1)) * n77_ak7_s3

lemma n77_ak7_lD_M1 (p : ℤ × ℤ) :
    n77_ak7_lD (n77_ak7_M1 p) = n77_ak7_l1 p * ((1 - √3) / √2) ∧
      n77_ak7_lDc (n77_ak7_M1 p) = n77_ak7_l1c p * ((1 + √3) / √2) := by
  simp only [n77_ak7_lD, n77_ak7_lDc, n77_ak7_l1, n77_ak7_l1c, n77_ak7_M1]; push_cast
  refine ⟨?_, ?_⟩ <;> rw [mul_div_assoc', div_left_inj₀ n77_ak7_s2_pos.ne'] <;>
    linear_combination (2 * (2 * (p.2 : ℝ) + 1)) * n77_ak7_s3

lemma n77_ak7_chi_M0 (p : ℤ × ℤ) : n77_ak7_chi (n77_ak7_M0 p).1 = n77_ak7_phi0 p := by
  unfold n77_ak7_M0 n77_ak7_phi0 n77_ak7_chi n77_ak7_par; dsimp only
  rcases (by omega : p.1 % 4 = 0 ∨ p.1 % 4 = 1 ∨ p.1 % 4 = 2 ∨ p.1 % 4 = 3) with h | h | h | h <;>
    rcases (by omega : p.2 % 4 = 0 ∨ p.2 % 4 = 1 ∨ p.2 % 4 = 2 ∨ p.2 % 4 = 3) with
      h' | h' | h' | h' <;> split_ifs <;> first | omega | norm_num

lemma n77_ak7_chi_M1 (p : ℤ × ℤ) : n77_ak7_chi (n77_ak7_M1 p).1 = -n77_ak7_phi1 p := by
  unfold n77_ak7_M1 n77_ak7_phi1 n77_ak7_chi; dsimp only
  rcases (by omega : p.1 % 4 = 0 ∨ p.1 % 4 = 1 ∨ p.1 % 4 = 2 ∨ p.1 % 4 = 3) with h | h | h | h <;>
    rcases (by omega : p.2 % 4 = 0 ∨ p.2 % 4 = 1 ∨ p.2 % 4 = 2 ∨ p.2 % 4 = 3) with
      h' | h' | h' | h' <;> split_ifs <;> first | omega | norm_num

/-- `Θ_D[h](u) = Θ₀[h̃](u + c) + Θ₀[h̃](u − c) + (Θ₁[h̃](u + c) − Θ₁[h̃](u − c))`. -/
theorem n77_ak7_ThD_split {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) (u : ℝ) :
    n77_ak7_ThD h V u = n77_ak7_Th0 (fun n ↦ h (-n)) V (u + n77_ak7_c) +
      n77_ak7_Th0 (fun n ↦ h (-n)) V (u - n77_ak7_c) +
      (n77_ak7_Th1 (fun n ↦ h (-n)) V (u + n77_ak7_c) +
        -n77_ak7_Th1 (fun n ↦ h (-n)) V (u - n77_ak7_c)) := by
  have hh' := n77_ak7_HW_neg hh
  set F : ℤ × ℤ → ℝ := fun q ↦ n77_ak7_chi q.1 * h (n77_ak7_ND q) *
    n77_ak7_f V u (n77_ak7_lD q) (n77_ak7_lDc q) with hF
  have e := Equiv.ofBijective n77_ak7_E n77_ak7_E_bij
  have hs : HasSum (F ∘ n77_ak7_E) (n77_ak7_ThD h V u) := by
    have := (n77_ak7_summableD hh hV u).hasSum
    exact ((Equiv.ofBijective n77_ak7_E n77_ak7_E_bij).hasSum_iff).2 this
  refine hs.unique (HasSum.sum (HasSum.sum ?_ ?_) (HasSum.sum ?_ ?_))
  · refine ((n77_ak7_summable0 hh' hV (u + n77_ak7_c)).hasSum).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, n77_ak7_E, Sum.elim_inl, hF, (n77_ak7_lD_P0 p).1,
      (n77_ak7_lD_P0 p).2, n77_ak7_f_plus]
    have e1 : n77_ak7_chi (n77_ak7_P0 p).1 = n77_ak7_phi0 p := n77_ak7_chi_add_two_mul _ _
    have e2 : n77_ak7_ND (n77_ak7_P0 p) = -n77_ak7_N0 p := by
      simp only [n77_ak7_ND, n77_ak7_N0, n77_ak7_P0]; ring
    rw [e1, e2]
  · refine ((n77_ak7_summable0 hh' hV (u - n77_ak7_c)).hasSum).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, n77_ak7_E, Sum.elim_inl, Sum.elim_inr, hF,
      (n77_ak7_lD_M0 p).1, (n77_ak7_lD_M0 p).2, n77_ak7_f_minus]
    have e2 : n77_ak7_ND (n77_ak7_M0 p) = -n77_ak7_N0 p := by
      simp only [n77_ak7_ND, n77_ak7_N0, n77_ak7_M0]; ring
    rw [n77_ak7_chi_M0, e2]
  · refine ((n77_ak7_summable1 hh' hV (u + n77_ak7_c)).hasSum).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, n77_ak7_E, Sum.elim_inl, Sum.elim_inr, hF,
      (n77_ak7_lD_P1 p).1, (n77_ak7_lD_P1 p).2, n77_ak7_f_plus]
    have e1 : n77_ak7_chi (n77_ak7_P1 p).1 = n77_ak7_phi1 p := rfl
    have e2 : n77_ak7_ND (n77_ak7_P1 p) = -n77_ak7_N1 p := by
      simp only [n77_ak7_ND, n77_ak7_N1, n77_ak7_P1]; ring
    rw [e1, e2]
  · refine ((n77_ak7_summable1 hh' hV (u - n77_ak7_c)).hasSum.neg).congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, n77_ak7_E, Sum.elim_inr, hF,
      (n77_ak7_lD_M1 p).1, (n77_ak7_lD_M1 p).2, n77_ak7_f_minus]
    have h1 := n77_ak7_chi_M1 p
    have h2 : n77_ak7_ND (n77_ak7_M1 p) = -n77_ak7_N1 p := by
      simp only [n77_ak7_ND, n77_ak7_N1, n77_ak7_M1]; ring
    rw [h1, h2]; ring

/-- Integral over a period of a shifted periodic continuous function. -/
lemma n77_ak7_int_shift {F : ℝ → ℝ} (hF : Function.Periodic F n77_ak7_L) (c : ℝ) :
    ∫ u in (0 : ℝ)..n77_ak7_L, F (u + c) = ∫ u in (0 : ℝ)..n77_ak7_L, F u := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm n77_ak7_L c,
    hF.intervalIntegral_add_eq c 0, zero_add]

/-- **`∫₀^L Θ_D[h] = 2∫₀^L Θ₀[h̃]`.** -/
theorem n77_ak7_int_ThD {h : ℤ → ℝ} (hh : n77_ak7_HW h) {V : ℝ} (hV : 0 < V) :
    ∫ u in (0 : ℝ)..n77_ak7_L, n77_ak7_ThD h V u =
      2 * ∫ u in (0 : ℝ)..n77_ak7_L, n77_ak7_Th0 (fun n ↦ h (-n)) V u := by
  have hh' := n77_ak7_HW_neg hh
  have c0 := n77_ak7_Th0_cont hh' hV
  have c1 := n77_ak7_Th1_cont hh' hV
  simp_rw [n77_ak7_ThD_split hh hV, sub_eq_add_neg _ n77_ak7_c]
  set G0 := n77_ak7_Th0 (fun n ↦ h (-n)) V
  set G1 := n77_ak7_Th1 (fun n ↦ h (-n)) V
  have i0 : ∀ d : ℝ, IntervalIntegrable (fun u ↦ G0 (u + d)) volume 0 n77_ak7_L := fun d ↦
    (c0.comp (by fun_prop : Continuous fun u : ℝ ↦ u + d)).intervalIntegrable _ _
  have i1 : ∀ d : ℝ, IntervalIntegrable (fun u ↦ G1 (u + d)) volume 0 n77_ak7_L := fun d ↦
    (c1.comp (by fun_prop : Continuous fun u : ℝ ↦ u + d)).intervalIntegrable _ _
  have ni1 : ∀ d : ℝ, IntervalIntegrable (fun u ↦ -G1 (u + d)) volume 0 n77_ak7_L :=
    fun d ↦ (i1 d).neg
  rw [intervalIntegral.integral_add ((i0 _).add (i0 _)) ((i1 _).add (ni1 _)),
    intervalIntegral.integral_add (i0 _) (i0 _), intervalIntegral.integral_add (i1 _) (ni1 _),
    intervalIntegral.integral_neg,
    n77_ak7_int_shift (n77_ak7_Th0_periodic _ V), n77_ak7_int_shift (n77_ak7_Th0_periodic _ V),
    n77_ak7_int_shift (n77_ak7_Th1_periodic _ V), n77_ak7_int_shift (n77_ak7_Th1_periodic _ V)]
  ring

end MockTheta.N77
