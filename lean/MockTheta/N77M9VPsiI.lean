module

public import MockTheta.N67APsi
public import MockTheta.N77M9VProp2R
public import MockTheta.N77M9VProp2R
import Mathlib.Tactic

/-!
# Copy of `MockTheta.N67APsi` for contours with `|α| < 90°`

The lemmas of `MockTheta.N67APsi` with the admissibility condition `|α| ≤ 70°` dropped
(`n77_m9_vRadm`, `n77_m9_vIadm`), for v276 Lemma P375 (1) on the patches of Lemma P377 (3).
Names: `n62_s_X ↦ n77_m9_RX`, `n67_a_X ↦ n77_m9_IX`, `n69_a_X ↦ n77_m9_JX`.

This is the copy of `MockTheta.N77M9W…` (names `n77_m9_vX` for `n77_m9_X`) without the
condition `|x| ≤ ¼`: it is replaced by `Re x < 1` for real `x` and dropped for `Im x ≠ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62 MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N62
  QSeries.Analytic

/-! ### Definitions -/

/-- The admissible contours with `|α| < 90°` (the last clause is automatic). -/
def n77_m9_vIadm (x : ℂ) (δ : ℝ) : Prop :=
  x.im ≠ 0 ∧ True ∧ 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧ |arg x / 2 - δ| < π / 2





variable {x y : ℂ} {δ : ℝ}

/-! ### Geometry -/

lemma n77_m9_vIx_ne (h : n77_m9_vIadm x δ) : x ≠ 0 := fun h0 ↦ h.1 (by rw [h0, zero_im])

lemma n77_m9_vIslit (h : n77_m9_vIadm x δ) : x ∈ slitPlane := Or.inr h.1

lemma n77_m9_vIb_ne (h : n77_m9_vIadm x δ) : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne (n77_m9_vIx_ne h)

lemma n77_m9_vIb_sq (h : n77_m9_vIadm x δ) : z9_b x ^ 2 = x :=
  MockTheta.Z7.z7_sqrt_sq (n77_m9_vIx_ne h)

lemma n77_m9_vIarg_b (h : n77_m9_vIadm x δ) : arg (z9_b x) = arg x / 2 :=
  MockTheta.N54.n54_s_arg_b (n77_m9_vIx_ne h)

lemma n77_m9_vInorm_b_sq (h : n77_m9_vIadm x δ) : ‖z9_b x‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, n77_m9_vIb_sq h]

lemma n77_m9_vIb_eq (h : n77_m9_vIadm x δ) :
    z9_b x = ‖z9_b x‖ * cexp (((arg x / 2 : ℝ) : ℂ) * I) := by
  rw [← n77_m9_vIarg_b h, norm_mul_exp_arg_mul_I]

/-- `Re(b·e^{iδ}) = |b|·cos γ`. -/
lemma n77_m9_vIre_b_mul (h : n77_m9_vIadm x δ) :
    (z9_b x * cexp (δ * I)).re = ‖z9_b x‖ * Real.cos (arg x / 2 + δ) := by
  conv_lhs => rw [n77_m9_vIb_eq h]
  rw [mul_assoc, ← Complex.exp_add, show ((arg x / 2 : ℝ) : ℂ) * I + δ * I =
    ((arg x / 2 + δ : ℝ) : ℂ) * I by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- `Re(e^{iδ}/b) = cos α/|b|`. -/
lemma n77_m9_vIre_div_b (h : n77_m9_vIadm x δ) :
    (cexp (δ * I) / z9_b x).re = Real.cos (arg x / 2 - δ) / ‖z9_b x‖ := by
  have hb := n77_m9_vIb_ne h
  have hn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have e : cexp (δ * I) / z9_b x =
      ((1 / ‖z9_b x‖ : ℝ) : ℂ) * cexp (((-(arg x / 2 - δ)) : ℝ) * I) := by
    conv_lhs => rw [n77_m9_vIb_eq h]
    rw [div_eq_iff (mul_ne_zero hn (Complex.exp_ne_zero _))]
    push_cast
    rw [show (1 / (‖z9_b x‖ : ℂ)) * cexp (-((arg x / 2 : ℂ) - δ) * I) *
      ((‖z9_b x‖ : ℂ) * cexp ((arg x / 2 : ℂ) * I)) =
      ((1 / (‖z9_b x‖ : ℂ)) * ‖z9_b x‖) *
        (cexp (-((arg x / 2 : ℂ) - δ) * I) * cexp ((arg x / 2 : ℂ) * I)) by ring,
      ← Complex.exp_add, one_div_mul_cancel hn, one_mul]
    congr 1; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

/-- `Re(e^{−iδ}/b) = cos γ/|b|`. -/
lemma n77_m9_vIre_e_div_b (h : n77_m9_vIadm x δ) :
    (cexp (-(δ * I)) / z9_b x).re = Real.cos (arg x / 2 + δ) / ‖z9_b x‖ := by
  have hb := n77_m9_vIb_ne h
  have hn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have e : cexp (-(δ * I)) / z9_b x =
      ((1 / ‖z9_b x‖ : ℝ) : ℂ) * cexp (((-(arg x / 2 + δ)) : ℝ) * I) := by
    conv_lhs => rw [n77_m9_vIb_eq h]
    rw [div_eq_iff (mul_ne_zero hn (Complex.exp_ne_zero _))]
    push_cast
    rw [show (1 / (‖z9_b x‖ : ℂ)) * cexp (-((arg x / 2 : ℂ) + δ) * I) *
      ((‖z9_b x‖ : ℂ) * cexp ((arg x / 2 : ℂ) * I)) =
      ((1 / (‖z9_b x‖ : ℂ)) * ‖z9_b x‖) *
        (cexp (-((arg x / 2 : ℂ) + δ) * I) * cexp ((arg x / 2 : ℂ) * I)) by ring,
      ← Complex.exp_add, one_div_mul_cancel hn, one_mul]
    congr 1; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

lemma n77_m9_vIcos_gam_pos (h : n77_m9_vIadm x δ) : 0 < Real.cos (arg x / 2 + δ) := by
  obtain ⟨-, -, hδ, hδ', -⟩ := h
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have := neg_abs_le (arg x / 2); linarith
  · have := le_abs_self (arg x / 2); linarith

lemma n77_m9_vIcos_alpha (h : n77_m9_vIadm x δ) : 0 < Real.cos (arg x / 2 - δ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 h.2.2.2.2).1], (abs_lt.1 h.2.2.2.2).2⟩

lemma n77_m9_vIdadm (h : n77_m9_vIadm x δ) : δ < π / 2 - |arg (z9_b x)| := by
  rw [n77_m9_vIarg_b h]; exact h.2.2.2.1

/-! ### The functional equation in the direction `b` -/

/-- `N(z − ib) = (1 + e^{2πbz − πiX})·N(z)` at a modulus `X` with `Im X > 0`. -/
lemma n77_m9_vIN_shift {X : ℂ} (hX : 0 < X.im) (z : ℂ) :
    z9_N X (z - I * z9_b X) = (1 + cexp (2 * π * z9_b X * z - π * I * X)) * z9_N X z := by
  have hX0 : X ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hX; exact lt_irrefl _ hX
  have hb2 : z9_b X ^ 2 = X := MockTheta.Z7.z7_sqrt_sq hX0
  unfold z9_N
  rw [qPochhammerInf_eq_one_sub_mul _ (z9_norm_Q_lt_one hX)]
  congr 2
  · rw [z9_aN, neg_mul, sub_neg_eq_add, ← Complex.exp_add]
    congr 2
    linear_combination (-2 * π * I) * hb2
  · rw [z9_aN, z9_aN, z9_Q, neg_mul, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    linear_combination (-2 * π * I) * hb2

/-- `D(z − ib) = D(z)` at a modulus `X` (`e^{2π(z − ib)/b} = e^{2πz/b}`). -/
lemma n77_m9_vID_shift {X : ℂ} (hb : z9_b X ≠ 0) (z : ℂ) :
    z9_D X (z - I * z9_b X) = z9_D X z := by
  unfold z9_D z9_aD
  congr 2
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
  field_simp; push_cast; ring

/-- At the modulus `X = 1/x` (`b_X = 1/b`): `N_X(z − ib) = N_X(z)`. -/
lemma n77_m9_vIN_shift_inv {X : ℂ} (hb : z9_b X ≠ 0) (z : ℂ) :
    z9_N X (z - I * (z9_b X)⁻¹) = z9_N X z := by
  unfold z9_N z9_aN
  congr 2
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
  field_simp; push_cast; ring

/-- At the modulus `X = 1/x`: `D_X(z) = (1 + e^{2πz/b_X − πi/X})·D_X(z − ib)`, `b = 1/b_X`. -/
lemma n77_m9_vID_shift_inv {X : ℂ} (hX : 0 < X.im) (z : ℂ) :
    z9_D X z = (1 + cexp (2 * π * z / z9_b X - π * I / X)) * z9_D X (z - I * (z9_b X)⁻¹) := by
  have hX0 : X ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hX; exact lt_irrefl _ hX
  have hb : z9_b X ≠ 0 := MockTheta.Z7.z7_sqrt_ne hX0
  have hb2 : z9_b X ^ 2 = X := MockTheta.Z7.z7_sqrt_sq hX0
  unfold z9_D
  rw [qPochhammerInf_eq_one_sub_mul _ (z9_norm_Qt_lt_one hX)]
  congr 2
  · rw [z9_aD, neg_mul, sub_neg_eq_add, ← Complex.exp_add]
    congr 2; ring
  · rw [z9_aD, z9_aD, z9_Qt, neg_mul, neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    generalize z9_b X = c at hb hb2 ⊢
    subst hb2
    field_simp
    ring

/-- The functional equation away from the zeros of the numerator products. -/
lemma n77_m9_vIPsi_shift_gen (hx : x.im ≠ 0) {z : ℂ}
    (hz : (0 < x.im → z9_N x z ≠ 0 ∧ z9_N x (z - I * z9_b x) ≠ 0) ∧
      (x.im < 0 → z9_N x⁻¹ z ≠ 0 ∧ z9_N x⁻¹ (z - I * z9_b x) ≠ 0)) :
    n34_e_iPhi x (z - I * z9_b x) * (1 + cexp (n29_w x z - π * I * x)) = n34_e_iPhi x z := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, zero_im])
  have hs : x ∈ slitPlane := Or.inr hx
  rcases lt_or_gt_of_ne hx with hi | hi
  · obtain ⟨h1, h2⟩ := hz.2 hi
    have hX := n34_e_im_inv_pos hi
    have hbX : z9_b x⁻¹ = (z9_b x)⁻¹ := n33_b_inv hs
    have hbX0 : z9_b x⁻¹ ≠ 0 := by rw [hbX]; exact inv_ne_zero (n33_b_ne hs)
    have hbb : (z9_b x⁻¹)⁻¹ = z9_b x := by rw [hbX, inv_inv]
    rw [n34_e_iPhi_lower hi h1, n34_e_iPhi_lower hi h2, z9_Phi, z9_Phi, inv_div, inv_div]
    have hN := n77_m9_vIN_shift_inv hbX0 z
    have hD := n77_m9_vID_shift_inv hX z
    rw [hbb] at hN hD
    have e : 2 * π * z / z9_b x⁻¹ - π * I / x⁻¹ = n29_w x z - π * I * x := by
      rw [hbX, n29_w, div_inv_eq_mul, div_inv_eq_mul]; ring
    rw [e] at hD
    rw [hN, hD]
    field_simp
  · obtain ⟨h1, h2⟩ := hz.1 hi
    rw [n34_e_iPhi_upper hi h1, n34_e_iPhi_upper hi h2, z9_Phi, z9_Phi, inv_div, inv_div,
      n77_m9_vID_shift (n33_b_ne hs)]
    have hN := n77_m9_vIN_shift hi z
    have e : 2 * π * z9_b x * z - π * I * x = n29_w x z - π * I * x := rfl
    rw [e] at hN
    rw [hN] at h2 ⊢
    have h3 : 1 + cexp (n29_w x z - π * I * x) ≠ 0 := left_ne_zero_of_mul h2
    field_simp

/-- **The functional equation in the direction `b`** for `Im x ≠ 0`:
`(1/Φ_b)(y − ib)·(1 + e^{2πby − πix}) = (1/Φ_b)(y)` when neither `y` nor `y − ib` is a pole. -/
theorem n77_m9_vIPsi_shift (hx : x.im ≠ 0) (hg : n29_good x y)
    (hg' : n29_good x (y - I * z9_b x)) :
    n34_e_iPhi x (y - I * z9_b x) * (1 + cexp (n29_w x y - π * I * x)) = n34_e_iPhi x y := by
  have hs : x ∈ slitPlane := Or.inr hx
  set X := if 0 < x.im then x else x⁻¹
  have hX : 0 < X.im := by
    simp only [X]; split_ifs with h
    · exact h
    · exact n34_e_im_inv_pos (lt_of_le_of_ne (not_lt.1 h) hx)
  set S : Set ℂ := {z | z9_N X z = 0} ∪ (fun z ↦ z - I * z9_b x) ⁻¹' {z | z9_N X z = 0}
  have hS : S.Countable := by
    refine (n33_m_N_zero_countable hX).union ((n33_m_N_zero_countable hX).preimage ?_)
    intro a c hac; simpa using hac
  refine n34_e_eq_of_countable (f := fun z ↦ n34_e_iPhi x (z - I * z9_b x) *
    (1 + cexp (n29_w x z - π * I * x))) (g := fun z ↦ n34_e_iPhi x z) hS ?_ ?_ fun z hz ↦ ?_
  · have h1 := (n34_e_continuousAt_iPhi hs hg').comp
      (f := fun z : ℂ ↦ (x, z - I * z9_b x)) (x := y) (by fun_prop)
    have h2 : ContinuousAt (fun z ↦ 1 + cexp (n29_w x z - π * I * x)) y := by
      unfold n29_w; fun_prop
    exact h1.mul h2
  · exact (n34_e_continuousAt_iPhi hs hg).comp (f := fun z : ℂ ↦ (x, z)) (x := y) (by fun_prop)
  · simp only [S, mem_union, mem_ofPred_eq, mem_preimage, not_or] at hz
    refine n77_m9_vIPsi_shift_gen hx ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · have e : X = x := by simp only [X, hi, ↓reduceIte]
      rw [e] at hz; exact hz
    · have h0 : ¬ 0 < x.im := by linarith
      have e : X = x⁻¹ := by simp only [X, h0, ↓reduceIte]
      rw [e] at hz; exact hz

/-- The functional equation iterated: `(1/Φ_b)(y − iNb)·Π_{j<N}(1 + e^{2πby − πix(2j+1)}) =
(1/Φ_b)(y)` when no `y − ijb`, `0 ≤ j ≤ N`, is a pole. -/
theorem n77_m9_vIPsi_shift_iter (hx : x.im ≠ 0) (N : ℕ)
    (hg : ∀ j ≤ N, n29_good x (y - I * j * z9_b x)) :
    n34_e_iPhi x (y - I * N * z9_b x) *
      ∏ j ∈ Finset.range N, (1 + cexp (n29_w x y - π * I * x * (2 * j + 1))) =
        n34_e_iPhi x y := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, zero_im])
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih fun j hj ↦ hg j (by omega)]
    have h := n77_m9_vIPsi_shift hx (y := y - I * N * z9_b x) (hg N (by omega))
      (by
        have := hg (N + 1) le_rfl
        rwa [show y - I * ((N + 1 : ℕ) : ℂ) * z9_b x = y - I * N * z9_b x - I * z9_b x by
          push_cast; ring] at this)
    rw [← h]
    have e1 : y - I * ((N + 1 : ℕ) : ℂ) * z9_b x = y - I * N * z9_b x - I * z9_b x := by
      push_cast; ring
    have e2 : n29_w x (y - I * N * z9_b x) - π * I * x =
        n29_w x y - π * I * x * (2 * (N : ℂ) + 1) := by
      unfold n29_w
      linear_combination (-2 * π * I * N) * hb2
    rw [e1, e2]; ring

/-! ### The kernel integral as a line integral of `f_u` -/

/-- `J(u) = ∫ f_u(r·e^{−iδ})·e^{−iδ} dr` for `Im x ≠ 0` (product formula at `x` or at `1/x`). -/
theorem n77_m9_vIFJ_eq (hx : x.im ≠ 0) (u : ℂ) :
    n29_FJ δ x u = ∫ r : ℝ, n67_a_f x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  have hJ : n39_J δ 0 x 0 u =
      ∫ r : ℝ, n67_a_f x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
    unfold n39_J n39_A n67_a_f n33_m_ker n33_m_y0
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [ofReal_zero, zero_mul, mul_zero, zero_add, zero_div, Complex.exp_zero, div_one]
    rw [div_eq_mul_inv]; ring
  rw [← hJ]
  unfold n29_FJ
  rcases lt_or_gt_of_ne hx with hi | hi
  · have h0 : ¬ 0 < x.im := by linarith
    simp only [h0, hi, ↓reduceIte]
    rw [n39_J_lower hi]
    simp
  · simp only [hi, ↓reduceIte]
    rw [n39_J_upper hi]
    unfold N21.n21_J n33_m_Jup
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp [N21.n21_w, mul_comm]

end MockTheta.N77
