module

public import MockTheta.N77OP306Y
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# v275 Lemma P374 (iv): the braid relation `(TST)(ST) = τ₁τ_x⁻¹S`

The words `ŵ₁ = (TST)(ST)` (letters `T, S, T, S, T` in the order in which they act) and `ŵ₂ = S`
have the same matrix, and `ŵ₁·P = τ₁τ_x⁻¹(S·P)`. The comparison matrix
`𝐘 = Ω_S(P)·𝐌_{0,−1}(S·P)·Ω_{ŵ₁}(P)⁻¹` equals `conj W(ρ₀S·P)·𝐌_{0,−1}(S·P)·W(TSTP)·W(TP)` where
the `W`'s are given by their formula (Lemma P374 (iii)), so it is holomorphic in `x` and entire in
`a`; by `n77_oo_Y_one` it is `I₃`.

Generic points: `Gd(X, C)`: `C + jX ∉ ½ + ℤ` for all `j ∈ ℤ` (`n77_oo_Gd`); it implies
`y ∉ q^ℤ`, `κ ∉ P` for the whole lattice orbit, and `κ ∉ P` at `ρ₀S·(X, C)`. Along the word the
points are `(X(t), C(t))` with `X`, `C` Möbius in `t`, and for `c₀ ∉ ½ + ℤ` the failure set of
`Gd` in `t` is countable (`n77_oo_affbad`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic
  QSeries.Modular

/-- The word `(TST)(ST)` (head acts first). -/
def n77_oo_wBr : List n77_oo_Gen := [.T, .S, .T, .S, .T]

lemma n77_oo_wBr_mat : n77_oo_wmat n77_oo_wBr = n77_oo_wmat [.S] := by
  simp only [n77_oo_wBr, n77_oo_wmat, n77_oo_gmat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The generic condition -/

/-- `C + jX ∉ ½ + ℤ` for all `j`. -/
def n77_oo_Gd (X C : ℂ) : Prop := ∀ j l : ℤ, C + j * X ≠ l + 1 / 2

lemma n77_oo_yq_one {X C : ℂ} {k : ℤ} (h : n34_l_yv X C * z9_Q X ^ k = 1) :
    ∃ l : ℤ, C + (k + 1) * X = l + 1 / 2 := by
  have e : n34_l_yv X C * z9_Q X ^ k = -cexp (2 * π * I * (C + (k + 1) * X)) := by
    rw [n34_l_yv, z9_Q, ← Complex.exp_int_mul, neg_mul, neg_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2; ring
  rw [e] at h
  have h2 : cexp (2 * π * I * (C + (k + 1) * X) - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I]
    linear_combination h
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 h2
  refine ⟨l, ?_⟩
  have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  apply mul_left_cancel₀ hpi
  linear_combination (1 / 2 : ℂ) * hl

lemma n77_oo_Gd_goodP {X C : ℂ} (h : n77_oo_Gd X C) : n77_oo_goodP X C := by
  intro k hk
  obtain ⟨l, hl⟩ := n77_oo_yq_one hk
  exact h (k + 1) l (by push_cast; exact hl)

lemma n77_oo_Gd_lat {X C : ℂ} (h : n77_oo_Gd X C) (r s : ℤ) :
    C + r + s * X + X / 2 ∉ n34_mc_P X := by
  rintro ⟨m, n, hmn⟩
  exact h (s - m) (n - r) (by push_cast; linear_combination hmn)

lemma n77_oo_Gd_P {X C : ℂ} (h : n77_oo_Gd X C) : C + X / 2 ∉ n34_mc_P X := by
  simpa using n77_oo_Gd_lat h 0 0

lemma n77_oo_Gd_LGood {X C : ℂ} (hX : X ∈ slitPlane) (h : n77_oo_Gd X C)
    (hS : n77_oo_Gd (-1 / X) (n37_Sc X C)) : n77_oo_LGood X C :=
  ⟨hX, n77_oo_Gd_lat h, n77_oo_Gd_goodP h, n77_oo_Gd_goodP hS⟩

/-- `ρ₀S·(X, A, C) ∈ Ω` from `Gd(X, C)`. -/
lemma n77_oo_Gd_R {X A C : ℂ} (hX : X ∈ slitPlane) (h : n77_oo_Gd X C) :
    (n77_oo_RX X, n77_oo_RA X A, n77_oo_RC X C) ∈ n39_Om := by
  have hX0 := slitPlane_ne_zero hX
  refine ⟨n77_oo_RX_slit hX, ?_⟩
  rintro ⟨m, n, hmn⟩
  have h2 := congrArg (starRingEnd ℂ) hmn
  simp only [n77_oo_RC, n77_oo_RX, n37_Sc, map_add, map_neg, map_div₀, map_one, map_mul,
    map_natCast, map_ofNat, conj_conj] at h2
  apply h (n + 1) (-(m : ℤ) - 1)
  push_cast
  field_simp at h2
  linear_combination -h2 / 2

/-- Failure sets of affine type are countable. -/
lemma n77_oo_affbad {X Cf : ℂ → ℂ} (α β : ℤ → ℤ → ℂ)
    (hE : ∀ j l : ℤ, ∀ t ∈ slitPlane, Cf t + j * X t = l + 1 / 2 → α j l + β j l * t = 0)
    (hβ : ∀ j l, β j l = 0 → α j l ≠ 0) :
    {t | t ∈ slitPlane ∧ ¬n77_oo_Gd (X t) (Cf t)}.Countable := by
  refine (countable_range fun q : ℤ × ℤ ↦ -α q.1 q.2 / β q.1 q.2).mono ?_
  rintro t ⟨ht, hg⟩
  simp only [n77_oo_Gd, not_forall, not_not] at hg
  obtain ⟨j, l, hjl⟩ := hg
  have e := hE j l t ht hjl
  have hb : β j l ≠ 0 := fun h0 ↦ hβ j l h0 (by rw [h0, zero_mul, add_zero] at e; exact e)
  refine ⟨(j, l), ?_⟩
  simp only
  rw [div_eq_iff hb]; linear_combination -e

/-! ### The points along the words -/

lemma n77_oo_slit_add1 {t : ℂ} (ht : t ∈ slitPlane) : t + 1 ∈ slitPlane := by
  rcases mem_slitPlane_iff.1 ht with h | h
  · exact mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
  · exact mem_slitPlane_iff.2 (Or.inr (by simpa using h))

lemma n77_oo_slit_frac {t : ℂ} (ht : t ∈ slitPlane) : -1 / (t + 1) + 1 ∈ slitPlane := by
  have h1 := n77_oo_slit_add1 ht
  have h10 := slitPlane_ne_zero h1
  have e : -1 / (t + 1) + 1 = t / (t + 1) := by field_simp; ring
  rw [e]
  have hn : 0 < normSq (t + 1) := normSq_pos.2 h10
  rcases mem_slitPlane_iff.1 ht with h | h
  · rcases eq_or_ne t.im 0 with hi | hi
    · refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [div_re]; simp only [add_re, add_im, one_re, one_im, hi, add_zero, mul_zero, zero_div]
      positivity
    · refine mem_slitPlane_iff.2 (Or.inr ?_)
      rw [div_im]; simp only [add_re, add_im, one_re, one_im, add_zero]
      rw [← sub_div]
      exact div_ne_zero (by ring_nf; exact hi) hn.ne'
  · refine mem_slitPlane_iff.2 (Or.inr ?_)
    rw [div_im]; simp only [add_re, add_im, one_re, one_im, add_zero]
    rw [← sub_div]
    exact div_ne_zero (by ring_nf; exact h) hn.ne'

section Points

variable (t a c : ℂ)

/-- `P₁ = T·P`. -/
def n77_oo_q1 : ℂ × ℂ × ℂ := (t + 1, a, c)
/-- `P₃ = TST·P`. -/
def n77_oo_q3 : ℂ × ℂ × ℂ := (-1 / (t + 1) + 1, n37_Sa (t + 1) a, n37_Sc (t + 1) c)

end Points

lemma n77_oo_wBr_act (t a c : ℂ) :
    n77_oo_wact n77_oo_wBr (t, a, c) =
      n77_oo_gact .T (n77_oo_gact .S (n77_oo_gact .T (n77_oo_gact .S (n77_oo_q1 t a c)))) := rfl

lemma n77_oo_wBr_rel {t : ℂ} (ht : t ≠ 0) (ht1 : t + 1 ≠ 0) (a c : ℂ) :
    n77_oo_wact n77_oo_wBr (t, a, c) = n77_oo_lam 0 0 1 (-1) (n77_oo_wact [.S] (t, a, c)) := by
  simp only [n77_oo_wBr, n77_oo_wact, n77_oo_gact, n77_oo_lam, n37_Sa, n37_Sc, Prod.mk.injEq]
  have h3 : -1 / (t + 1) + 1 ≠ 0 := by
    rw [show -1 / (t + 1) + 1 = t / (t + 1) by field_simp; ring]; exact div_ne_zero ht ht1
  rw [show -1 / (t + 1) + 1 = t / (t + 1) by field_simp; ring]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> push_cast <;> ring

lemma n77_oo_wBr_Om (t a c : ℂ) :
    n77_oo_wOm n77_oo_wBr (t, a, c) =
      (n54_y_W (t + 1) a c)⁻¹ *
        (n54_y_W (-1 / (t + 1) + 1) (n37_Sa (t + 1) a) (n37_Sc (t + 1) c))⁻¹ := by
  simp [n77_oo_wBr, n77_oo_wOm, n77_oo_gOm, n77_oo_gact]

lemma n77_oo_wS_Om (t a c : ℂ) : n77_oo_wOm [.S] (t, a, c) = (n54_y_W t a c)⁻¹ := by
  simp [n77_oo_wOm, n77_oo_gOm, n77_oo_gact]

/-- The generic condition at the seven points of the two words. -/
def n77_oo_BrGd (t c : ℂ) : Prop :=
  n77_oo_Gd t c ∧ n77_oo_Gd (t + 1) c ∧
  n77_oo_Gd (-1 / (t + 1)) (n37_Sc (t + 1) c) ∧
  n77_oo_Gd (-1 / (t + 1) + 1) (n37_Sc (t + 1) c) ∧
  n77_oo_Gd (-1 / (-1 / (t + 1) + 1)) (n37_Sc (-1 / (t + 1) + 1) (n37_Sc (t + 1) c)) ∧
  n77_oo_Gd (-1 / (-1 / (t + 1) + 1) + 1) (n37_Sc (-1 / (t + 1) + 1) (n37_Sc (t + 1) c)) ∧
  n77_oo_Gd (-1 / t) (n37_Sc t c)

lemma n77_oo_BrGd_bad {c : ℂ} (hc : ∀ k : ℤ, c ≠ k + 1 / 2) :
    {t | t ∈ slitPlane ∧ ¬n77_oo_BrGd t c}.Countable := by
  have b0 := n77_oo_affbad (X := fun t ↦ t) (Cf := fun _ ↦ c) (fun j l ↦ c - l - 1 / 2)
    (fun j _ ↦ j) (fun j l t _ h ↦ by linear_combination h)
    (fun j l _ h0 ↦ hc l (by linear_combination h0))
  have b1 := n77_oo_affbad (X := fun t ↦ t + 1) (Cf := fun _ ↦ c) (fun j l ↦ c + j - l - 1 / 2)
    (fun j _ ↦ j) (fun j l t _ h ↦ by linear_combination h)
    (fun j l _ h0 ↦ hc (l - j) (by push_cast; linear_combination h0))
  have b2 := n77_oo_affbad (X := fun t ↦ -1 / (t + 1)) (Cf := fun t ↦ n37_Sc (t + 1) c)
    (fun j l ↦ c + 1 / 2 - j - l) (fun _ l ↦ -l)
    (fun j l t ht h ↦ by
      have h1 := slitPlane_ne_zero (n77_oo_slit_add1 ht)
      unfold n37_Sc at h; field_simp at h; linear_combination h / 2)
    (fun j l _ h0 ↦ hc (j + l - 1) (by push_cast; linear_combination h0))
  have b3 := n77_oo_affbad (X := fun t ↦ -1 / (t + 1) + 1) (Cf := fun t ↦ n37_Sc (t + 1) c)
    (fun j l ↦ c + 1 / 2 - l) (fun j l ↦ j - l)
    (fun j l t ht h ↦ by
      have h1 := slitPlane_ne_zero (n77_oo_slit_add1 ht)
      unfold n37_Sc at h; field_simp at h; linear_combination h / 2)
    (fun j l _ h0 ↦ hc (l - 1) (by push_cast; linear_combination h0))
  have b4 := n77_oo_affbad (X := fun t ↦ -1 / (-1 / (t + 1) + 1))
    (Cf := fun t ↦ n37_Sc (-1 / (t + 1) + 1) (n37_Sc (t + 1) c))
    (fun j l ↦ c + 3 / 2 - j) (fun j l ↦ 1 - j - l)
    (fun j l t ht h ↦ by
      have h0 := slitPlane_ne_zero ht
      have h1 := slitPlane_ne_zero (n77_oo_slit_add1 ht)
      rw [show -1 / (t + 1) + 1 = t / (t + 1) by field_simp; ring] at h
      unfold n37_Sc at h; field_simp at h; linear_combination h / 2)
    (fun j l _ h0 ↦ hc (j - 2) (by push_cast; linear_combination h0))
  have b5 := n77_oo_affbad (X := fun t ↦ -1 / (-1 / (t + 1) + 1) + 1)
    (Cf := fun t ↦ n37_Sc (-1 / (t + 1) + 1) (n37_Sc (t + 1) c))
    (fun j l ↦ c + 3 / 2 - j) (fun j l ↦ 1 - l)
    (fun j l t ht h ↦ by
      have h0 := slitPlane_ne_zero ht
      have h1 := slitPlane_ne_zero (n77_oo_slit_add1 ht)
      rw [show -1 / (t + 1) + 1 = t / (t + 1) by field_simp; ring] at h
      unfold n37_Sc at h; field_simp at h; linear_combination h / 2)
    (fun j l _ h0 ↦ hc (j - 2) (by push_cast; linear_combination h0))
  have b6 := n77_oo_affbad (X := fun t ↦ -1 / t) (Cf := fun t ↦ n37_Sc t c)
    (fun j l ↦ c + 1 / 2 - j) (fun j l ↦ -l)
    (fun j l t ht h ↦ by
      have h0 := slitPlane_ne_zero ht
      unfold n37_Sc at h; field_simp at h; linear_combination h / 2)
    (fun j l _ h0 ↦ hc (j - 1) (by push_cast; linear_combination h0))
  refine ((((((b0.union b1).union b2).union b3).union b4).union b5).union b6).mono ?_
  rintro t ⟨ht, hg⟩
  simp only [n77_oo_BrGd, not_and_or] at hg
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-! ### The comparison matrix in holomorphic form -/

/-- First column `(1, 0, 0)`. -/
def n77_oo_c1 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop := M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0

lemma n77_oo_c1_mul {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : n77_oo_c1 A) (hB : n77_oo_c1 B) :
    n77_oo_c1 (A * B) := by
  obtain ⟨a0, a1, a2⟩ := hA
  obtain ⟨b0, b1, b2⟩ := hB
  simp [n77_oo_c1, Matrix.mul_apply, Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]

lemma n77_oo_c1_W (x a c : ℂ) : n77_oo_c1 (n54_y_W x a c) := n77_oo_W_col x a c

lemma n77_oo_c1_Wc (x a c : ℂ) : n77_oo_c1 (n77_oo_Wc x a c) := by
  obtain ⟨g0, g1, g2⟩ := n77_oo_W_col (n77_oo_RX x) (n77_oo_RA x a) (n77_oo_RC x c)
  simp [n77_oo_c1, n77_oo_Wc, g0, g1, g2]

lemma n77_oo_c1_MP (n s : ℤ) (x a c : ℂ) : n77_oo_c1 (n77_oo_MP n s x a c) :=
  n77_oo_M_col _ _ _ _ _

/-- `conj W(ρ₀S·P)·𝐌_{0,−1}(S·P)·W(TSTP)·W(TP)`. -/
def n77_oo_GBr (t a c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_Wc t a c * n77_oo_MP 0 (-1) (-1 / t) (n37_Sa t a) (n37_Sc t c) *
    n54_y_W (-1 / (t + 1) + 1) (n37_Sa (t + 1) a) (n37_Sc (t + 1) c) * n54_y_W (t + 1) a c

/-- The points where the `W`'s of the braid relation are given by their formula. -/
def n77_oo_BrV (t a c : ℂ) : Prop :=
  (t, a, c) ∈ n39_Om ∧ (n77_oo_RX t, n77_oo_RA t a, n77_oo_RC t c) ∈ n39_Om ∧
  (t + 1, a, c) ∈ n39_Om ∧
  (n77_oo_RX (t + 1), n77_oo_RA (t + 1) a, n77_oo_RC (t + 1) c) ∈ n39_Om ∧
  (-1 / (t + 1) + 1, n37_Sa (t + 1) a, n37_Sc (t + 1) c) ∈ n39_Om ∧
  (n77_oo_RX (-1 / (t + 1) + 1), n77_oo_RA (-1 / (t + 1) + 1) (n37_Sa (t + 1) a),
    n77_oo_RC (-1 / (t + 1) + 1) (n37_Sc (t + 1) c)) ∈ n39_Om

lemma n77_oo_BrV_a {t a c : ℂ} (h : n77_oo_BrV t a c) (b : ℂ) : n77_oo_BrV t b c := h

lemma n77_oo_BrV_of {t c : ℂ} (ht : t ∈ slitPlane) (h : n77_oo_BrGd t c) (a : ℂ) :
    n77_oo_BrV t a c := by
  have h1 := n77_oo_slit_add1 ht
  have h3 := n77_oo_slit_frac ht
  exact ⟨⟨ht, n77_oo_Gd_P h.1⟩, n77_oo_Gd_R ht h.1, ⟨h1, n77_oo_Gd_P h.2.1⟩,
    n77_oo_Gd_R h1 h.2.1, ⟨h3, n77_oo_Gd_P h.2.2.2.1⟩, n77_oo_Gd_R h3 h.2.2.2.1⟩

lemma n77_oo_W_unit_of {x a c : ℂ} (hP : (x, a, c) ∈ n39_Om)
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c) ∈ n39_Om) :
    IsUnit (n54_y_W x a c).det :=
  Matrix.isUnit_det_of_left_inverse (n77_oo_F_one hP hQ)

/-- The comparison matrix of the braid relation. -/
def n77_oo_YBr (t a c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := n77_oo_Yw n77_oo_wBr [.S] (-1) (t, a, c)

lemma n77_oo_YBr_eq {t a c : ℂ} (h : n77_oo_BrV t a c) : n77_oo_YBr t a c = n77_oo_GBr t a c := by
  obtain ⟨h0, h0', h1, h1', h3, h3'⟩ := h
  unfold n77_oo_YBr n77_oo_Yw n77_oo_GBr
  rw [n77_oo_wBr_Om, n77_oo_wS_Om, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (n77_oo_W_unit_of h3 h3'),
    Matrix.nonsing_inv_nonsing_inv _ (n77_oo_W_unit_of h1 h1'), n77_oo_Winv_refl h0 h0']
  simp only [n77_oo_wact, n77_oo_gact, Matrix.mul_assoc]

lemma n77_oo_R_contAt {f : ℂ → ℂ × ℂ × ℂ} {u : ℂ} (hf : ContinuousAt f u) (hX : (f u).1 ≠ 0) :
    ContinuousAt (fun v ↦ (n77_oo_RX (f v).1, n77_oo_RA (f v).1 (f v).2.1,
      n77_oo_RC (f v).1 (f v).2.2)) u := by
  have h1 : ContinuousAt (fun v ↦ (f v).1) u := continuousAt_fst.comp hf
  have h2 : ContinuousAt (fun v ↦ (f v).2.1) u :=
    (continuous_fst.comp continuous_snd).continuousAt.comp hf
  have h3 : ContinuousAt (fun v ↦ (f v).2.2) u :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hf
  have cj : ∀ {g : ℂ → ℂ}, ContinuousAt g u → ContinuousAt (fun v ↦ starRingEnd ℂ (g v)) u :=
    fun hg ↦ Complex.continuous_conj.continuousAt.comp hg
  unfold n77_oo_RX n77_oo_RA n77_oo_RC n37_Sa n37_Sc
  refine ContinuousAt.prodMk (cj (continuousAt_const.div h1 hX)).neg
    (ContinuousAt.prodMk (continuousAt_const.sub (cj (((h2.sub continuousAt_const).div h1 hX).add
      continuousAt_const))) (cj (((h3.add continuousAt_const).div h1 hX).add
      continuousAt_const)).neg)

lemma n77_oo_BrV_open (a c : ℂ) : IsOpen {t | n77_oo_BrV t a c} := by
  refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
  have ht0 := slitPlane_ne_zero ht.1.1
  have ht1 := slitPlane_ne_zero (n77_oo_slit_add1 ht.1.1)
  have hX3 : -1 / (t + 1) + 1 ≠ 0 := slitPlane_ne_zero (n77_oo_slit_frac ht.1.1)
  have c0 : ContinuousAt (fun u : ℂ ↦ (u, a, c)) t := by fun_prop
  have c1 : ContinuousAt (fun u : ℂ ↦ (u + 1, a, c)) t := by fun_prop
  have c3 : ContinuousAt
      (fun u : ℂ ↦ (-1 / (u + 1) + 1, n37_Sa (u + 1) a, n37_Sc (u + 1) c)) t := by
    unfold n37_Sa n37_Sc
    exact (by fun_prop (disch := exact ht1) :
      DifferentiableAt ℂ (fun u : ℂ ↦ (-1 / (u + 1) + 1, (a - 1 / 2) / (u + 1) + 1 / 2,
        (c + 1 / 2) / (u + 1) + 1 / 2)) t).continuousAt
  have m := fun {f : ℂ → ℂ × ℂ × ℂ} (hf : ContinuousAt f t) (hm : f t ∈ n39_Om) ↦
    hf.preimage_mem_nhds (n39_Om_open.mem_nhds hm)
  filter_upwards [m c0 ht.1, m (n77_oo_R_contAt c0 ht0) ht.2.1, m c1 ht.2.2.1,
    m (n77_oo_R_contAt c1 ht1) ht.2.2.2.1, m c3 ht.2.2.2.2.1,
    m (n77_oo_R_contAt c3 hX3) ht.2.2.2.2.2] with u h0 h0' h1 h1' h3 h3'
  exact ⟨h0, h0', h1, h1', h3, h3'⟩

lemma n77_oo_GBr_DAx {t a c : ℂ} (h : n77_oo_BrV t a c) :
    n77_oo_DA (fun u ↦ n77_oo_GBr u a c) t := by
  have ht0 := slitPlane_ne_zero h.1.1
  have ht1 := slitPlane_ne_zero (n77_oo_slit_add1 h.1.1)
  have hM : n77_oo_DA (fun u ↦ n77_oo_MP 0 (-1) (-1 / u) (n37_Sa u a) (n37_Sc u c)) t := by
    intro i j
    unfold n77_oo_MP
    exact n77_oo_M_diff (qf := fun u ↦ z9_Q (-1 / u)) (zf := fun u ↦ cexp (2 * π * I * n37_Sa u a))
      (yf := fun u ↦ n34_l_yv (-1 / u) (n37_Sc u c))
      (by unfold z9_Q; fun_prop (disch := exact ht0))
      (by unfold n37_Sa; fun_prop (disch := exact ht0))
      (by unfold n34_l_yv z9_Q n37_Sc; fun_prop (disch := exact ht0))
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (n54_y_yv_ne _ _) 0 (-1)
      (fun j hj ↦ by omega) i j
  have h3 : DifferentiableAt ℂ
      (fun u : ℂ ↦ (-1 / (u + 1) + 1, n37_Sa (u + 1) a, n37_Sc (u + 1) c)) t := by
    unfold n37_Sa n37_Sc; fun_prop (disch := exact ht1)
  have A0 : n77_oo_DA (fun u ↦ n77_oo_Wc u a c) t := n77_oo_Wc_DA_x ht0 h.2.1
  have A1 : n77_oo_DA (fun u ↦ n54_y_W (-1 / (u + 1) + 1) (n37_Sa (u + 1) a)
      (n37_Sc (u + 1) c)) t :=
    n77_oo_W_DA (φ := fun u ↦ (-1 / (u + 1) + 1, n37_Sa (u + 1) a, n37_Sc (u + 1) c)) h3
      h.2.2.2.2.1
  have A2 : n77_oo_DA (fun u ↦ n54_y_W (u + 1) a c) t :=
    n77_oo_W_DA (φ := fun u ↦ (u + 1, a, c)) (by fun_prop) h.2.2.1
  exact n77_oo_DA_mul (n77_oo_DA_mul (n77_oo_DA_mul A0 hM) A1) A2

lemma n77_oo_GBr_DAa {t a c : ℂ} (h : n77_oo_BrV t a c) :
    n77_oo_DA (fun b ↦ n77_oo_GBr t b c) a := by
  have hM : n77_oo_DA (fun b ↦ n77_oo_MP 0 (-1) (-1 / t) (n37_Sa t b) (n37_Sc t c)) a := by
    intro i j
    unfold n77_oo_MP
    exact n77_oo_M_diff (qf := fun _ ↦ z9_Q (-1 / t)) (zf := fun b ↦ cexp (2 * π * I * n37_Sa t b))
      (yf := fun _ ↦ n34_l_yv (-1 / t) (n37_Sc t c)) (by fun_prop)
      (by unfold n37_Sa; fun_prop) (by fun_prop)
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (n54_y_yv_ne _ _) 0 (-1)
      (fun j hj ↦ by omega) i j
  have h3 : DifferentiableAt ℂ
      (fun b : ℂ ↦ (-1 / (t + 1) + 1, n37_Sa (t + 1) b, n37_Sc (t + 1) c)) a := by
    unfold n37_Sa; fun_prop
  have A0 : n77_oo_DA (fun b ↦ n77_oo_Wc t b c) a := n77_oo_Wc_DA_a h.2.1
  have A1 : n77_oo_DA (fun b ↦ n54_y_W (-1 / (t + 1) + 1) (n37_Sa (t + 1) b)
      (n37_Sc (t + 1) c)) a :=
    n77_oo_W_DA (φ := fun b ↦ (-1 / (t + 1) + 1, n37_Sa (t + 1) b, n37_Sc (t + 1) c)) h3
      h.2.2.2.2.1
  have A2 : n77_oo_DA (fun b ↦ n54_y_W (t + 1) b c) a :=
    n77_oo_W_DA (φ := fun b ↦ (t + 1, b, c)) (by fun_prop) h.2.2.1
  exact n77_oo_DA_mul (n77_oo_DA_mul (n77_oo_DA_mul A0 hM) A1) A2

/-- The two words are generic at the points with `BrGd`. -/
lemma n77_oo_wgood_Br {t c : ℂ} (ht : t ∈ slitPlane) (h : n77_oo_BrGd t c) (a : ℂ) :
    n77_oo_wgood n77_oo_wBr (t, a, c) ∧ n77_oo_wgood [.S] (t, a, c) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := h
  have h1 := n77_oo_slit_add1 ht
  have h3 := n77_oo_slit_frac ht
  refine ⟨?_, ?_⟩
  · simp only [n77_oo_wBr, n77_oo_wgood, n77_oo_gact, n77_oo_gbase]
    exact ⟨n77_oo_Gd_goodP g0, n77_oo_Gd_goodP g0, n77_oo_Gd_goodP g1,
      n77_oo_Gd_LGood h1 g1 g2, n77_oo_Gd_goodP g2, n77_oo_Gd_goodP g2, n77_oo_Gd_goodP g3,
      n77_oo_Gd_LGood h3 g3 g4, n77_oo_Gd_goodP g4, n77_oo_Gd_goodP g4, n77_oo_Gd_goodP g5⟩
  · simp only [n77_oo_wgood, n77_oo_gact, n77_oo_gbase]
    exact ⟨n77_oo_Gd_goodP g0, n77_oo_Gd_LGood ht g0 g6, n77_oo_Gd_goodP g6⟩

/-- **The braid relation for `c₀ ∉ ½ + ℤ`**: `𝐘 = I₃` on the cut plane. -/
theorem n77_oo_YBr_one {c : ℂ} (hc : ∀ k : ℤ, c ≠ k + 1 / 2) {t a : ℂ} (h : n77_oo_BrV t a c) :
    n77_oo_YBr t a c = 1 := by
  set V : Set ℂ := {u | n77_oo_BrV u a c}
  set C : Set ℂ := {u | u ∈ slitPlane ∧ ¬n77_oo_BrGd u c}
  have hC : C.Countable := n77_oo_BrGd_bad hc
  have hVo : IsOpen V := n77_oo_BrV_open a c
  have hVs : V ⊆ slitPlane := fun u hu ↦ hu.1.1
  have hsub : slitPlane \ V ⊆ C := fun u hu ↦
    (⟨hu.1, fun hg ↦ hu.2 (n77_oo_BrV_of hu.1 hg a)⟩ : u ∈ slitPlane ∧ ¬n77_oo_BrGd u c)
  have hVc : (slitPlane \ V).Countable := hC.mono hsub
  have hVp : IsPreconnected V := by
    have e : V = slitPlane \ (slitPlane \ V) := by
      ext z; simp only [Set.mem_sdiff, not_and, not_not]
      exact ⟨fun hz ↦ ⟨hVs hz, fun _ ↦ hz⟩, fun hz ↦ hz.2 hz.1⟩
    rw [e]; exact isPreconnected_slitPlane_diff_countable hVc
  have hV1 : ∃ x ∈ V, x.im < 0 := by
    have hHo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
    obtain ⟨z, hz1, hz2⟩ := (Set.Countable.dense_compl ℂ hVc).inter_open_nonempty _ hHo
      ⟨-I, by simp⟩
    refine ⟨z, ?_, hz1⟩
    by_contra hn
    exact hz2 ⟨Or.inr (ne_of_lt hz1), hn⟩
  have hgood : ∀ u ∈ V, u.im < 0 → u ∉ C → n77_oo_BrGd u c := fun u hu _ huC ↦ by
    by_contra hn; exact huC ⟨hu.1.1, hn⟩
  have hrel : ∀ u ∈ V, ∀ b : ℂ, n77_oo_wact n77_oo_wBr (u, b, c) =
      n77_oo_lam 0 0 1 (-1) (n77_oo_wact [.S] (u, b, c)) := fun u hu b ↦
    n77_oo_wBr_rel (slitPlane_ne_zero hu.1.1) (slitPlane_ne_zero (n77_oo_slit_add1 hu.1.1)) b c
  have key := n77_oo_Y_one (Y := fun u b ↦ n77_oo_YBr u b c) (c₀ := c) hVo hVp hV1 hC
    (fun b u hu ↦ by
      have hu' : n77_oo_BrV u b c := n77_oo_BrV_a hu b
      intro i j
      refine (n77_oo_GBr_DAx hu' i j).congr_of_eventuallyEq ?_
      filter_upwards [hVo.mem_nhds hu] with v hv
      rw [n77_oo_YBr_eq (n77_oo_BrV_a hv b)])
    (fun u hu _ _ b ↦ by
      intro i j
      refine (n77_oo_GBr_DAa (n77_oo_BrV_a hu b) i j).congr_of_eventuallyEq ?_
      filter_upwards with v
      rw [n77_oo_YBr_eq (n77_oo_BrV_a hu v)])
    (fun u hu hi huC b ↦ by
      have hw := n77_oo_wgood_Br hu.1.1 (hgood u hu hi huC) b
      exact n77_oo_Yw_s1 n77_oo_wBr_mat hw.1 hw.2 (hrel u hu b))
    (fun u hu hi huC b ↦ by
      have hw := n77_oo_wgood_Br hu.1.1 (hgood u hu hi huC) b
      exact n77_oo_Yw_sx n77_oo_wBr_mat hw.1 hw.2 (hrel u hu b))
    (fun u hu _ _ b ↦ by
      show n77_oo_c1 (n77_oo_YBr u b c)
      rw [n77_oo_YBr_eq (n77_oo_BrV_a hu b)]
      exact n77_oo_c1_mul (n77_oo_c1_mul (n77_oo_c1_mul (n77_oo_c1_Wc _ _ _)
        (n77_oo_c1_MP _ _ _ _ _)) (n77_oo_c1_W _ _ _)) (n77_oo_c1_W _ _ _))
    (fun u hu hi huC m ↦ by
      have := n77_oo_Gd_goodP (hgood u hu hi huC).1 m
      simpa using this)
  exact key t h a

/-- **`Ω_{ŵ₁}(P) = Ω_S(P)·𝐌_{0,−1}(S·P)`** for `c₀ ∉ ½ + ℤ`. -/
theorem n77_oo_braid_gen {c : ℂ} (hc : ∀ k : ℤ, c ≠ k + 1 / 2) {t a : ℂ}
    (h : n77_oo_BrV t a c) :
    n77_oo_wOm n77_oo_wBr (t, a, c) =
      n77_oo_wOm [.S] (t, a, c) * n77_oo_MP 0 (-1) (-1 / t) (n37_Sa t a) (n37_Sc t c) := by
  have hY := n77_oo_YBr_one hc h
  obtain ⟨h0, h0', h1, h1', h3, h3'⟩ := h
  have hu : IsUnit (n77_oo_wOm n77_oo_wBr (t, a, c)).det := by
    rw [n77_oo_wBr_Om, Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ (n77_oo_W_unit_of h1 h1')).mul
      (Matrix.isUnit_nonsing_inv_det _ (n77_oo_W_unit_of h3 h3'))
  unfold n77_oo_YBr n77_oo_Yw at hY
  have := congrArg (· * n77_oo_wOm n77_oo_wBr (t, a, c)) hY
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.one_mul] at this
  rw [← this]
  simp only [n77_oo_wact, n77_oo_gact]

/-! ### All `c₀`: continuity in `c₀` -/

lemma n77_oo_psi_diff_d (u b d : ℂ) : DifferentiableAt ℂ (fun s ↦ n77_oo_psi u b s) d := by
  unfold n77_oo_psi n37_Sa n37_Sc
  fun_prop

lemma n77_oo_Wc_DA_c {x a c : ℂ}
    (hQ : (n77_oo_RX x, n77_oo_RA x a, n77_oo_RC x c) ∈ n39_Om) :
    n77_oo_DA (fun d ↦ n77_oo_Wc x a d) c := by
  intro i j
  have hmem : n77_oo_psi (conj x) (conj a) (conj c) ∈ n39_Om := by rw [← n77_oo_R_psi]; exact hQ
  have hd := n77_oo_W_DA (φ := fun s ↦ n77_oo_psi (conj x) (conj a) s)
    (n77_oo_psi_diff_d _ _ _) hmem i j
  have := DifferentiableAt.conj_conj hd
  rw [conj_conj] at this
  show DifferentiableAt ℂ (fun d ↦ n77_oo_Wc x a d i j) c
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun d ↦ ?_)
  simp only [Function.comp, n77_oo_Wc_entry, conj_conj]

lemma n77_oo_GBr_DAc {t a c : ℂ} (h : n77_oo_BrV t a c) :
    n77_oo_DA (fun d ↦ n77_oo_GBr t a d) c := by
  have hM : n77_oo_DA (fun d ↦ n77_oo_MP 0 (-1) (-1 / t) (n37_Sa t a) (n37_Sc t d)) c := by
    intro i j
    unfold n77_oo_MP
    exact n77_oo_M_diff (qf := fun _ ↦ z9_Q (-1 / t)) (zf := fun _ ↦ cexp (2 * π * I * n37_Sa t a))
      (yf := fun d ↦ n34_l_yv (-1 / t) (n37_Sc t d)) (by fun_prop) (by fun_prop)
      (by unfold n34_l_yv z9_Q n37_Sc; fun_prop)
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (n54_y_yv_ne _ _) 0 (-1)
      (fun j hj ↦ by omega) i j
  have h3 : DifferentiableAt ℂ
      (fun d : ℂ ↦ (-1 / (t + 1) + 1, n37_Sa (t + 1) a, n37_Sc (t + 1) d)) c := by
    unfold n37_Sc; fun_prop
  have A0 : n77_oo_DA (fun d ↦ n77_oo_Wc t a d) c := n77_oo_Wc_DA_c h.2.1
  have A1 : n77_oo_DA (fun d ↦ n54_y_W (-1 / (t + 1) + 1) (n37_Sa (t + 1) a)
      (n37_Sc (t + 1) d)) c :=
    n77_oo_W_DA (φ := fun d ↦ (-1 / (t + 1) + 1, n37_Sa (t + 1) a, n37_Sc (t + 1) d)) h3
      h.2.2.2.2.1
  have A2 : n77_oo_DA (fun d ↦ n54_y_W (t + 1) a d) c :=
    n77_oo_W_DA (φ := fun d ↦ (t + 1, a, d)) (by fun_prop) h.2.2.1
  exact n77_oo_DA_mul (n77_oo_DA_mul (n77_oo_DA_mul A0 hM) A1) A2

lemma n77_oo_P_countable (X : ℂ) : (n34_mc_P X).Countable :=
  (countable_range fun q : ℕ × ℕ ↦ ((q.1 : ℂ) + 1 / 2) * X + q.2 + 1 / 2).mono fun κ hκ ↦ by
    obtain ⟨m, n, h⟩ := hκ
    exact ⟨(m, n), h.symm⟩

/-- `{c | (X, A, g c) ∉ Ω}` is countable for `g` injective. -/
lemma n77_oo_Om_c_bad {X A : ℂ} {g : ℂ → ℂ} (hg : Function.Injective g) :
    {d : ℂ | (X, A, g d) ∉ n39_Om ∧ X ∈ slitPlane}.Countable := by
  have : {d : ℂ | (X, A, g d) ∉ n39_Om ∧ X ∈ slitPlane} ⊆ g ⁻¹' ((· - X / 2) '' n34_mc_P X) := by
    intro d hd'
    obtain ⟨hd, hX⟩ := hd'
    simp only [n39_Om, mem_ofPred_eq, not_and, not_not] at hd
    exact ⟨_, hd hX, by ring⟩
  exact (((n77_oo_P_countable X).image _).preimage_of_injOn hg.injOn).mono this

lemma n77_oo_RC_inj {X : ℂ} (hX : X ≠ 0) {g : ℂ → ℂ} (hg : Function.Injective g) :
    Function.Injective fun d ↦ n77_oo_RC X (g d) := by
  intro d₁ d₂ h
  apply hg
  simp only [n77_oo_RC, neg_inj] at h
  have h2 := (starRingEnd ℂ).injective h
  unfold n37_Sc at h2
  field_simp at h2
  linear_combination h2 / 2

lemma n77_oo_BrV_c_bad {t a : ℂ} (ht : t ∈ slitPlane) : {d | ¬n77_oo_BrV t a d}.Countable := by
  have ht0 := slitPlane_ne_zero ht
  have h1 := n77_oo_slit_add1 ht
  have ht1 := slitPlane_ne_zero h1
  have h3 := n77_oo_slit_frac ht
  have hX3 := slitPlane_ne_zero h3
  have iid : Function.Injective fun d : ℂ ↦ d := fun _ _ h ↦ h
  have isc : Function.Injective fun d : ℂ ↦ n37_Sc (t + 1) d := by
    intro d₁ d₂ h; unfold n37_Sc at h; field_simp at h; linear_combination h / 2
  have b0 := n77_oo_Om_c_bad (X := t) (A := a) iid
  have b0' := n77_oo_Om_c_bad (X := n77_oo_RX t) (A := n77_oo_RA t a) (n77_oo_RC_inj ht0 iid)
  have b1 := n77_oo_Om_c_bad (X := t + 1) (A := a) iid
  have b1' := n77_oo_Om_c_bad (X := n77_oo_RX (t + 1)) (A := n77_oo_RA (t + 1) a)
    (n77_oo_RC_inj ht1 iid)
  have b3 := n77_oo_Om_c_bad (X := -1 / (t + 1) + 1) (A := n37_Sa (t + 1) a) isc
  have b3' := n77_oo_Om_c_bad (X := n77_oo_RX (-1 / (t + 1) + 1))
    (A := n77_oo_RA (-1 / (t + 1) + 1) (n37_Sa (t + 1) a)) (n77_oo_RC_inj hX3 isc)
  refine (((((b0.union b0').union b1).union b1').union b3).union b3').mono ?_
  intro d hd
  simp only [n77_oo_BrV, not_and_or] at hd
  have r0 := n77_oo_RX_slit ht
  have r1 := n77_oo_RX_slit h1
  have r3 := n77_oo_RX_slit h3
  rcases hd with e | e | e | e | e | e
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨e, ht⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, r0⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, h1⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨e, r1⟩))
  · exact Or.inl (Or.inr ⟨e, h3⟩)
  · exact Or.inr ⟨e, r3⟩

/-- **`𝐘 = I₃`** at every point of the cut plane where the `W`'s are given by their formula. -/
theorem n77_oo_YBr_one_all {t a c : ℂ} (h : n77_oo_BrV t a c) : n77_oo_YBr t a c = 1 := by
  have ht := h.1.1
  rw [n77_oo_YBr_eq h]
  ext i j
  refine eq_of_countable_compl_continuousAt (f := fun d ↦ n77_oo_GBr t a d i j)
    ((n77_oo_GBr_DAc h i j).continuousAt)
    (C := range (fun k : ℤ ↦ (k : ℂ) + 1 / 2) ∪ {d | ¬n77_oo_BrV t a d})
    ((countable_range _).union (n77_oo_BrV_c_bad ht)) fun d hd ↦ ?_
  simp only [mem_union, mem_range, mem_ofPred_eq, not_or, not_exists, not_not] at hd
  have hc : ∀ k : ℤ, d ≠ k + 1 / 2 := fun k e ↦ hd.1 k e.symm
  show n77_oo_GBr t a d i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  rw [← n77_oo_YBr_eq hd.2, n77_oo_YBr_one hc hd.2]

lemma n77_oo_wOm_append (w v : List n77_oo_Gen) :
    ∀ p, n77_oo_wOm (w ++ v) p = n77_oo_wOm w p * n77_oo_wOm v (n77_oo_wact w p) := by
  induction w with
  | nil => intro p; simp [n77_oo_wOm, n77_oo_wact]
  | cons g w ih => intro p; simp only [List.cons_append, n77_oo_wOm, n77_oo_wact, ih,
      Matrix.mul_assoc]

/-- **v275 Lemma P374 (iv)** (the braid relation `(TST)(ST) = τ₁τ_x⁻¹S`):
`(TST)(ST)·P = τ₁τ_x⁻¹(S·P)` and `Ω_{ST}(P)·Ω_{TST}(ST·P) = Ω_S(P)·𝐌_{0,−1}(S·P)`.

Scope: Lean coordinates (`T·(x, a, c₀) = (x + 1, a, c₀)`, `S·(x, a, c₀) =
(−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½)`); a word is a list of letters in the order in which they
act, so `ST` is `[T, S]` and `TST` is `[T, S, T]`. The identity is stated at every point of the
cut plane at which the `W`'s involved are given by their formula (`n77_oo_BrV`: `κ ∉ P` at `P`,
`T·P`, `TST·P` and at their images under `ρ₀S`). Proof as in the text: Lemma P373 (iii) for the
covariance, Lemma P372 (ii) on `ℍ⁻` (for `c₀ ∉ ½ + ℤ` off a countable set of `x`), continuation
in `x` through the cut plane, then continuity in `c₀`.
[formalises: v275 Lemma P374 (iv)] -/
theorem n77_oo_P374_iv (x a c₀ : ℂ) (hx : x ∈ slitPlane) :
    n77_oo_wact ([.T, .S] ++ [.T, .S, .T]) (x, a, c₀) =
      n77_oo_lam 0 0 1 (-1) (n77_oo_gact .S (x, a, c₀)) ∧
    (n77_oo_BrV x a c₀ →
      n77_oo_wOm [.T, .S] (x, a, c₀) *
          n77_oo_wOm [.T, .S, .T] (n77_oo_wact [.T, .S] (x, a, c₀)) =
        n77_oo_wOm [.S] (x, a, c₀) * n77_oo_MP 0 (-1) (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) := by
  have hx0 := slitPlane_ne_zero hx
  have hx1 := slitPlane_ne_zero (n77_oo_slit_add1 hx)
  refine ⟨n77_oo_wBr_rel hx0 hx1 a c₀, fun h ↦ ?_⟩
  rw [← n77_oo_wOm_append]
  have hY := n77_oo_YBr_one_all h
  obtain ⟨h0, h0', h1, h1', h3, h3'⟩ := h
  have hu : IsUnit (n77_oo_wOm n77_oo_wBr (x, a, c₀)).det := by
    rw [n77_oo_wBr_Om, Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ (n77_oo_W_unit_of h1 h1')).mul
      (Matrix.isUnit_nonsing_inv_det _ (n77_oo_W_unit_of h3 h3'))
  unfold n77_oo_YBr n77_oo_Yw at hY
  have := congrArg (· * n77_oo_wOm n77_oo_wBr (x, a, c₀)) hY
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.one_mul] at this
  change n77_oo_wOm n77_oo_wBr (x, a, c₀) = _
  rw [← this]
  simp only [n77_oo_wact, n77_oo_gact]

end MockTheta.N77
