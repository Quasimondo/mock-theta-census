module

public import MockTheta.N77OP373C
public import MockTheta.N77OP372
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# v275 Lemma P374 (iii): `Ω_S(P)·Ω_{S⁻¹}(S·P) = I₃`

The second argument of the text (the note of the check): `𝐅(P) := conj W(ρ₀S·P)·W(P)` has first
column `(1, 0, 0)`, satisfies `𝐅(σ₁P) = 𝐅(P)` and `𝐀_y(P)𝐅(σ_xP) = 𝐅(P)𝐀_y(P)` (Lemma P373 (ii)
at `P` and at `ρ₀S·P`, and the real coefficients of `𝐀_y`), and for fixed `(x, c₀)` is entire in
`a`; for `Im x < 0` (`|q| > 1`) and `y ∉ {1, q⁻¹, q⁻², …}` Lemma P372 (ii) gives `𝐅 = I₃`, and
continuation in `x` through the cut plane (`QSeries.Analytic.eqOn_of_lower_slit`) gives `𝐅 = I₃`
wherever both `W`'s are given by their formula. No use of Theorem 27 of v35.

Coordinates: `ρ₀S·P = (RX, RA, RC) = (−conj(−1/x), 1 − conj((a − ½)/x + ½), −conj((c₀ + ½)/x + ½))`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic
  QSeries.Modular

/-- `x`-coordinate of `ρ₀S·P`. -/
def n77_oo_RX (x : ℂ) : ℂ := -(starRingEnd ℂ (-1 / x))

/-- `a`-coordinate of `ρ₀S·P`. -/
def n77_oo_RA (x a : ℂ) : ℂ := 1 - starRingEnd ℂ (n37_Sa x a)

/-- `c₀`-coordinate of `ρ₀S·P`. -/
def n77_oo_RC (x c₀ : ℂ) : ℂ := -(starRingEnd ℂ (n37_Sc x c₀))

/-- `conj W(ρ₀S·P)`. -/
def n77_oo_Wc (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n54_y_W (n77_oo_RX x) (n77_oo_RA x a) (n77_oo_RC x c₀)).map (starRingEnd ℂ)

/-- `𝐅(P) = conj W(ρ₀S·P)·W(P)`. -/
def n77_oo_F (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := n77_oo_Wc x a c₀ * n54_y_W x a c₀

/-- The holomorphic map `(u, b, d) ↦ (1/u, 1 − Sa u b, −Sc u d)`; `ρ₀S·P` is its value at
`(x̄, ā, c̄₀)`. -/
def n77_oo_psi (u b d : ℂ) : ℂ × ℂ × ℂ := (1 / u, 1 - n37_Sa u b, -n37_Sc u d)

lemma n77_oo_R_psi (x a c₀ : ℂ) :
    (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) =
      n77_oo_psi (conj x) (conj a) (conj c₀) := by
  simp [n77_oo_RX, n77_oo_RA, n77_oo_RC, n77_oo_psi, n37_Sa, n37_Sc, map_div₀, map_neg,
    map_one, map_sub, map_add, map_ofNat, Prod.mk.injEq, neg_div]

lemma n77_oo_W_col (x a c₀ : ℂ) :
    n54_y_W x a c₀ 0 0 = 1 ∧ n54_y_W x a c₀ 1 0 = 0 ∧ n54_y_W x a c₀ 2 0 = 0 := by
  simp [n54_y_W, n37_R, n39_Sy, Matrix.mul_apply, Fin.sum_univ_three]

lemma n77_oo_F_col (x a c₀ : ℂ) :
    n77_oo_F x a c₀ 0 0 = 1 ∧ n77_oo_F x a c₀ 1 0 = 0 ∧ n77_oo_F x a c₀ 2 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := n77_oo_W_col x a c₀
  obtain ⟨g0, g1, g2⟩ := n77_oo_W_col (n77_oo_RX x) (n77_oo_RA x a) (n77_oo_RC x c₀)
  simp [n77_oo_F, n77_oo_Wc, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, g0, g1, g2]

lemma n77_oo_RX_slit {x : ℂ} (hx : x ∈ slitPlane) : n77_oo_RX x ∈ slitPlane := by
  have hx0 := slitPlane_ne_zero hx
  have hn : 0 < normSq x := normSq_pos.2 hx0
  have e : n77_oo_RX x = (conj x)⁻¹ := by
    simp only [n77_oo_RX, map_div₀, map_neg, map_one]; ring
  rw [e, mem_slitPlane_iff, inv_re, inv_im, normSq_conj, conj_re, conj_im]
  rcases mem_slitPlane_iff.1 hx with h | h
  · left; positivity
  · right
    simp only [neg_neg, ne_eq, div_eq_zero_iff, not_or]
    exact ⟨h, hn.ne'⟩

/-! ### The two shift laws of `𝐅` -/

lemma n77_oo_AP_unit' (x a c₀ : ℂ) : IsUnit (n77_oo_AP x a c₀).det := n77_oo_AP_unit x a c₀

/-- `𝐅(σ₁P) = 𝐅(P)`. -/
lemma n77_oo_F_s1 {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) :
    n77_oo_F x (a + 1) c₀ = n77_oo_F x a c₀ := by
  set X := n77_oo_RX x
  set C := n77_oo_RC x c₀
  have eA : n77_oo_RA x (a + 1) = n77_oo_RA x a - X := by
    simp only [n77_oo_RA, X, n77_oo_RX, n37_Sa, map_add, map_div₀, map_sub, map_neg, map_one,
      map_ofNat]; ring
  have h1 := n77_oo_W_sx (x := X) (a := n77_oo_RA x a - X) (c₀ := C) hQ
  rw [sub_add_cancel] at h1
  set M := n77_oo_AP X (n77_oo_RA x a - X) C
  have hW : n54_y_W X (n77_oo_RA x (a + 1)) C = n54_y_W X (n77_oo_RA x a) C * M⁻¹ := by
    rw [eA, h1, Matrix.mul_nonsing_inv_cancel_right _ _ (n77_oo_AP_unit _ _ _)]
  have hM : M.map (starRingEnd ℂ) = n77_oo_AP (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀) := by
    rw [← n77_oo_MP_one_zero, ← n77_oo_MP_conj, n77_oo_MP_one_zero]
    simp only [M, X, C, n77_oo_RA, n77_oo_RX, n77_oo_RC, map_add, map_div₀, map_neg, map_one]
    congr 1; ring
  have hWc : n77_oo_Wc x (a + 1) c₀ =
      n77_oo_Wc x a c₀ * (n77_oo_AP (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀))⁻¹ := by
    rw [n77_oo_Wc, hW, Matrix.map_mul, n77_oo_map_inv (n77_oo_AP_unit _ _ _), hM]; rfl
  rw [n77_oo_F, hWc, n77_oo_W_s1 hP, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (n77_oo_AP_unit _ _ _), n77_oo_F]

/-- `𝐀_y(P)·𝐅(σ_xP) = 𝐅(P)·𝐀_y(P)`. -/
lemma n77_oo_F_sx {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) :
    n77_oo_AP x a c₀ * n77_oo_F x (a + x) c₀ = n77_oo_F x a c₀ * n77_oo_AP x a c₀ := by
  have hx0 := slitPlane_ne_zero hP.1
  have hcx : conj x ≠ 0 := by simpa using hx0
  set X := n77_oo_RX x
  set C := n77_oo_RC x c₀
  have eA : n77_oo_RA x (a + x) = n77_oo_RA x a - 1 := by
    simp only [n77_oo_RA, n37_Sa, map_add, map_div₀, map_sub, map_one, map_ofNat]
    field_simp; ring
  have h1 := n77_oo_W_s1 (x := X) (a := n77_oo_RA x a - 1) (c₀ := C) hQ
  rw [sub_add_cancel] at h1
  set M := n77_oo_AP (-1 / X) (n37_Sa X (n77_oo_RA x a - 1) + 1 / X) (n37_Sc X C)
  have hW : n54_y_W X (n77_oo_RA x (a + x)) C = M⁻¹ * n54_y_W X (n77_oo_RA x a) C := by
    rw [eA, h1, Matrix.nonsing_inv_mul_cancel_left _ _ (n77_oo_AP_unit _ _ _)]
  have e1 : -1 / X = -conj x := by
    simp only [X, n77_oo_RX, map_div₀, map_neg, map_one]; field_simp
  have e2 : n37_Sa X (n77_oo_RA x a - 1) + 1 / X = 1 - conj a := by
    simp only [X, n77_oo_RX, n77_oo_RA, n37_Sa, map_add, map_div₀, map_neg, map_one, map_sub,
      map_ofNat]
    field_simp; ring
  have e3 : n37_Sc X C = -conj c₀ := by
    simp only [X, C, n77_oo_RX, n77_oo_RC, n37_Sc, map_add, map_div₀, map_neg, map_one,
      map_ofNat]
    field_simp; ring
  have hM : M.map (starRingEnd ℂ) = n77_oo_AP x a c₀ := by
    have h := n77_oo_MP_conj 1 0 x a c₀
    rw [n77_oo_MP_one_zero, n77_oo_MP_one_zero, ← e1, ← e2, ← e3] at h
    exact h
  have hWc : n77_oo_Wc x (a + x) c₀ = (n77_oo_AP x a c₀)⁻¹ * n77_oo_Wc x a c₀ := by
    rw [n77_oo_Wc, hW, Matrix.map_mul, n77_oo_map_inv (n77_oo_AP_unit _ _ _), hM]; rfl
  rw [n77_oo_F, hWc, n77_oo_W_sx hP, n77_oo_F]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ (n77_oo_AP_unit _ _ _), Matrix.one_mul]

/-! ### Holomorphy -/

lemma n77_oo_psi_diff {u : ℂ} (hu : u ≠ 0) (b d : ℂ) :
    DifferentiableAt ℂ (fun t ↦ n77_oo_psi t b d) u := by
  unfold n77_oo_psi n37_Sa n37_Sc
  fun_prop (disch := exact hu)

lemma n77_oo_psi_diff_b (u d b : ℂ) : DifferentiableAt ℂ (fun t ↦ n77_oo_psi u t d) b := by
  unfold n77_oo_psi n37_Sa n37_Sc
  fun_prop

/-- Entry of `conj W(ρ₀S·P)` as `conj ∘ h ∘ conj`. -/
lemma n77_oo_Wc_entry (x a c₀ : ℂ) (i j : Fin 3) :
    n77_oo_Wc x a c₀ i j =
      conj (n54_y_W (n77_oo_psi (conj x) (conj a) (conj c₀)).1
        (n77_oo_psi (conj x) (conj a) (conj c₀)).2.1
        (n77_oo_psi (conj x) (conj a) (conj c₀)).2.2 i j) := by
  rw [← n77_oo_R_psi]; rfl

lemma n77_oo_Wc_DA_a {x c₀ a : ℂ}
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) :
    n77_oo_DA (fun t ↦ n77_oo_Wc x t c₀) a := by
  intro i j
  have hmem : n77_oo_psi (conj x) (conj a) (conj c₀) ∈ n39_Om := by rw [← n77_oo_R_psi]; exact hQ
  have hd := n77_oo_W_DA (φ := fun t ↦ n77_oo_psi (conj x) t (conj c₀))
    (n77_oo_psi_diff_b _ _ _) hmem i j
  have := DifferentiableAt.conj_conj hd
  rw [conj_conj] at this
  show DifferentiableAt ℂ (fun t ↦ n77_oo_Wc x t c₀ i j) a
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp, n77_oo_Wc_entry, conj_conj]

lemma n77_oo_Wc_DA_x {x a c₀ : ℂ} (hx : x ≠ 0)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) :
    n77_oo_DA (fun t ↦ n77_oo_Wc t a c₀) x := by
  intro i j
  have hmem : n77_oo_psi (conj x) (conj a) (conj c₀) ∈ n39_Om := by rw [← n77_oo_R_psi]; exact hQ
  have hcx : conj x ≠ 0 := by simpa using hx
  have hd := n77_oo_W_DA (φ := fun t ↦ n77_oo_psi t (conj a) (conj c₀))
    (n77_oo_psi_diff hcx _ _) hmem i j
  have := DifferentiableAt.conj_conj hd
  rw [conj_conj] at this
  show DifferentiableAt ℂ (fun t ↦ n77_oo_Wc t a c₀ i j) x
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp, n77_oo_Wc_entry, conj_conj]

/-! ### `𝐅 = I₃` -/

lemma n77_oo_ymbad (c₀ : ℂ) (m : ℕ) :
    {x : ℂ | n34_l_yv x c₀ * z9_Q x ^ m = 1}.Countable := by
  refine (countable_range fun l : ℤ ↦ ((l : ℂ) + 1 / 2 - c₀) / (m + 1)).mono ?_
  intro x hx
  simp only [mem_ofPred_eq] at hx
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have e : n34_l_yv x c₀ * z9_Q x ^ m =
      -cexp (2 * π * I * (c₀ + (m + 1) * x)) := by
    rw [n34_l_yv, z9_Q, ← Complex.exp_nat_mul, neg_mul, neg_mul, mul_assoc, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2; ring
  rw [e] at hx
  have h2 : cexp (2 * π * I * (c₀ + (m + 1) * x) - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I]
    linear_combination hx
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 h2
  refine ⟨l, ?_⟩
  have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e2 : (m + 1) * x = l + 1 / 2 - c₀ := by
    apply mul_left_cancel₀ hpi
    linear_combination (1 / 2 : ℂ) * hl
  simp only
  rw [← e2]; field_simp

lemma n77_oo_Qbad (c₀ : ℂ) :
    {x : ℂ | x ∈ slitPlane ∧
      n77_oo_RC x c₀ + n77_oo_RX x / 2 ∈ n34_mc_P (n77_oo_RX x)}.Countable := by
  refine (countable_range fun q : ℕ × ℕ ↦ (-c₀ - q.1 - 1 / 2) / ((q.2 : ℂ) + 1)).mono ?_
  rintro x ⟨hx, m, n, hmn⟩
  have hx0 := slitPlane_ne_zero hx
  refine ⟨(m, n), ?_⟩
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 := congrArg (starRingEnd ℂ) hmn
  simp only [n77_oo_RC, n77_oo_RX, n37_Sc, map_add, map_neg, map_div₀, map_one, map_mul,
    map_natCast, map_ofNat, conj_conj] at h2
  simp only
  rw [div_eq_iff hn]
  field_simp at h2
  linear_combination h2 / 2

lemma n77_oo_norm_q {x : ℂ} (hx : x.im < 0) : 1 < ‖qOf x‖ := by
  rw [qOf, Complex.norm_exp]
  apply Real.one_lt_exp_iff.2
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
  nlinarith [Real.pi_pos]

/-- `𝐅 = I₃` for `Im x < 0`, `κ ∉ P` at `P` and at `ρ₀S·P`, `y ∉ {1, q⁻¹, …}`. -/
lemma n77_oo_F_lower {x c₀ : ℂ} (hx : x.im < 0) (a₀ : ℂ) (hP : (x, a₀, c₀) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a₀, n77_oo_RC x c₀) ∈ n39_Om)
    (hy : ∀ m : ℕ, n34_l_yv x c₀ * z9_Q x ^ m ≠ 1) (a : ℂ) : n77_oo_F x a c₀ = 1 := by
  have hPa : ∀ b : ℂ, (x, b, c₀) ∈ n39_Om := fun _ ↦ hP
  have hQa : ∀ b : ℂ, (n77_oo_RX x, n77_oo_RA x b, n77_oo_RC x c₀) ∈ n39_Om := fun _ ↦ hQ
  refine n77_oo_P372_periodic (x := x) (y := n34_l_yv x c₀) (n77_oo_norm_q hx)
    (n54_y_yv_ne x c₀) hy (fun b ↦ n77_oo_F x b c₀) (fun i j b ↦ ?_)
    (fun b ↦ n77_oo_F_s1 (hPa b) (hQa b)) (fun b ↦ n77_oo_F_col x b c₀)
    (fun b ↦ n77_oo_F_sx (hPa b) (hQa b)) a
  exact n77_oo_DA_mul (n77_oo_Wc_DA_a (hQa b))
    (n77_oo_W_DA (φ := fun t ↦ (x, t, c₀)) (by fun_prop) (hPa b)) i j

/-- **`𝐅 = I₃`**, i.e. `conj W(ρ₀S·P)·W(P) = I₃`, at every point of the cut plane with `κ ∉ P`
at `P` and at `ρ₀S·P`. -/
theorem n77_oo_F_one {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) : n77_oo_F x a c₀ = 1 := by
  set V : Set ℂ := {t | (t, a, c₀) ∈ n39_Om ∧
    (n77_oo_RX t, n77_oo_RA t a, n77_oo_RC t c₀) ∈ n39_Om}
  have hc := n77_oo_hc 0 (by simpa using hP.2)
  have hVo : IsOpen V := by
    have hs := n77_oo_isOpen_Om (fun _ ↦ a) (fun _ ↦ c₀) continuous_const continuous_const
    have hcont : ContinuousOn (fun t ↦ (n77_oo_RX t, n77_oo_RA t a, n77_oo_RC t c₀))
        {t : ℂ | (t, a, c₀) ∈ n39_Om} := by
      intro t ht
      have ht0 := slitPlane_ne_zero ht.1
      refine ContinuousAt.continuousWithinAt ?_
      have e : (fun t ↦ (n77_oo_RX t, n77_oo_RA t a, n77_oo_RC t c₀)) =
          fun t ↦ n77_oo_psi (conj t) (conj a) (conj c₀) := funext fun t ↦ n77_oo_R_psi t a c₀
      rw [e]
      have hct : conj t ≠ 0 := by simpa using ht0
      exact (n77_oo_psi_diff hct _ _).continuousAt.comp (g := fun u ↦ n77_oo_psi u _ _)
        Complex.continuous_conj.continuousAt
    exact hcont.isOpen_inter_preimage hs n39_Om_open
  have hVs : V ⊆ slitPlane := fun t ht ↦ ht.1.1
  have hVc : (slitPlane \ V).Countable := by
    refine ((n77_oo_Pbad c₀ 0 hc).union (n77_oo_Qbad c₀)).mono fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := ht
    simp only [V, mem_ofPred_eq, not_and_or] at ht2
    rcases ht2 with h | h
    · left; simp only [mem_ofPred_eq]; simpa using fun h' ↦ h ⟨ht1, h'⟩
    · right
      refine ⟨ht1, ?_⟩
      by_contra h'
      exact h ⟨n77_oo_RX_slit ht1, h'⟩
  have hCc : (⋃ m : ℕ, {t : ℂ | n34_l_yv t c₀ * z9_Q t ^ m = 1}).Countable :=
    countable_iUnion fun m ↦ n77_oo_ymbad c₀ m
  ext i j
  refine eqOn_of_lower_slit (f := fun t ↦ n77_oo_F t a c₀ i j) (g := fun _ ↦ (1 : Matrix _ _ ℂ) i j)
    hVo hVs hVc (fun t ht ↦ ?_) (differentiableOn_const _) hCc (fun t ht hti htC ↦ ?_) x ⟨hP, hQ⟩
  · exact (n77_oo_DA_mul (n77_oo_Wc_DA_x (slitPlane_ne_zero ht.1.1) ht.2)
      (n77_oo_W_DA (φ := fun s ↦ (s, a, c₀)) (by fun_prop) ht.1) i j).differentiableWithinAt
  · have hy : ∀ m : ℕ, n34_l_yv t c₀ * z9_Q t ^ m ≠ 1 := fun m h ↦
      htC (mem_iUnion.2 ⟨m, h⟩)
    simp only [n77_oo_F_lower hti a ht.1 ht.2 hy a]

/-! ### Lemma P374 (iii) -/

/-- **`W(P)⁻¹ = conj W(ρ₀S·P)`** wherever both `W`'s are given by their formula. -/
theorem n77_oo_Winv_refl {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) :
    (n54_y_W x a c₀)⁻¹ = n77_oo_Wc x a c₀ :=
  Matrix.inv_eq_left_inv (n77_oo_F_one hP hQ)

/-- `Ω_S(P)·Ω_{S⁻¹}(S·P) = I₃`. -/
theorem n77_oo_SSi {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om) :
    (n54_y_W x a c₀)⁻¹ * n77_oo_OmSi (-1 / x) (n37_Sa x a) (n37_Sc x c₀) = 1 := by
  have hF := n77_oo_F_one hP hQ
  have h2 : n54_y_W x a c₀ * n77_oo_Wc x a c₀ = 1 := mul_eq_one_comm.1 hF
  have h3 : (n54_y_W x a c₀).map (starRingEnd ℂ) *
      n54_y_W (n77_oo_RX x) (n77_oo_RA x a) (n77_oo_RC x c₀) = 1 := by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M.map (starRingEnd ℂ)) h2
    simp only [n77_oo_Wc, Matrix.map_mul, Matrix.map_map] at this
    simpa [Function.comp_def, Matrix.map_one] using this
  have h4 := Matrix.inv_eq_left_inv h3
  have hO : n77_oo_OmSi (-1 / x) (n37_Sa x a) (n37_Sc x c₀) = n54_y_W x a c₀ := by
    change ((n54_y_W (n77_oo_RX x) (n77_oo_RA x a) (n77_oo_RC x c₀))⁻¹).map (starRingEnd ℂ) = _
    rw [h4, Matrix.map_map]
    ext i j; simp
  rw [hO, n77_oo_Winv_refl hP hQ]; exact hF

/-- `Ω_{S⁻¹}(P)·Ω_S(S⁻¹·P) = I₃`. -/
theorem n77_oo_SiS {x a c₀ : ℂ} (hx : x ≠ 0)
    (hP : (-1 / x, n77_oo_Sia x a, n77_oo_Sic x c₀) ∈ n39_Om)
    (hR : (-(starRingEnd ℂ x), 1 - starRingEnd ℂ a, -(starRingEnd ℂ c₀)) ∈ n39_Om) :
    n77_oo_OmSi x a c₀ * (n54_y_W (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c₀))⁻¹ = 1 := by
  have eX : -1 / (-1 / x) = x := by field_simp
  have eA : n37_Sa (-1 / x) (n77_oo_Sia x a) = a := by
    unfold n37_Sa n77_oo_Sia; field_simp; ring
  have eC : n37_Sc (-1 / x) (n77_oo_Sic x c₀) = c₀ := by
    unfold n37_Sc n77_oo_Sic; field_simp; ring
  have hQ : (n77_oo_RX (-1 / x), n77_oo_RA (-1 / x) (n77_oo_Sia x a),
      n77_oo_RC (-1 / x) (n77_oo_Sic x c₀)) ∈ n39_Om := by
    simp only [n77_oo_RX, n77_oo_RA, n77_oo_RC, eX, eA, eC]; exact hR
  have h := n77_oo_SSi hP hQ
  rw [eX, eA, eC] at h
  exact mul_eq_one_comm.1 h

/-- **v275 Lemma P374 (iii)** (the `S·S⁻¹ = I` relation):
`Ω_S(P)·Ω_{S⁻¹}(S·P) = I₃` and `Ω_{S⁻¹}(P)·Ω_S(S⁻¹·P) = I₃`, with `Ω_S(Q) = W(Q)⁻¹`,
`Ω_{S⁻¹}(Q) = conj W(ρ₀Q)⁻¹`; equivalently `W(P)⁻¹ = conj W(ρ₀S·P)`.

Scope: proved by the second argument of the text (Lemma P372 (ii) on `ℍ⁻`, then continuation in
`x`; Theorem 27 of v35 is not used), on the whole cut plane, not only on `ℍ⁺ ∪ ℍ⁻`: the
identities hold at every point at which the `W`'s involved are given by their formula
(`κ ∉ P`, `n39_Om`, at `P` and at `ρ₀S·P`, resp. at `S⁻¹·P` and at `ρ₀P`).
[formalises: v275 Lemma P374 (iii)] -/
theorem n77_oo_P374_iii :
    (∀ x a c₀ : ℂ, (x, a, c₀) ∈ n39_Om →
      (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c₀) ∈ n39_Om →
      (n54_y_W x a c₀)⁻¹ = (n54_y_W (-(starRingEnd ℂ (-1 / x))) (1 - starRingEnd ℂ (n37_Sa x a))
        (-(starRingEnd ℂ (n37_Sc x c₀)))).map (starRingEnd ℂ) ∧
      (n54_y_W x a c₀)⁻¹ * n77_oo_OmSi (-1 / x) (n37_Sa x a) (n37_Sc x c₀) = 1) ∧
    (∀ x a c₀ : ℂ, x ≠ 0 → (-1 / x, n77_oo_Sia x a, n77_oo_Sic x c₀) ∈ n39_Om →
      (-(starRingEnd ℂ x), 1 - starRingEnd ℂ a, -(starRingEnd ℂ c₀)) ∈ n39_Om →
      n77_oo_OmSi x a c₀ * (n54_y_W (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c₀))⁻¹ = 1) :=
  ⟨fun _ _ _ hP hQ ↦ ⟨n77_oo_Winv_refl hP hQ, n77_oo_SSi hP hQ⟩,
    fun _ _ _ hx hP hR ↦ n77_oo_SiS hx hP hR⟩

end MockTheta.N77
