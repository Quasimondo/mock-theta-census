module

public import MockTheta.N77OP306E
import Mathlib.Tactic

/-!
# v275 Theorem 306 (ii): word independence on `ℍ⁺`

Two words with the same matrix are connected by elementary moves
(`QSeries.SL2Word.eqv_of_wmat_eq`); along each move the comparison identity holds on `ℍ⁺` at
generic `c₀` (`n77_oo_elem_loc`, `n77_oo_subst`), and it extends to every point where the two
cocycles are given by their formulas by continuity in `c₀` (`n77_oo_ext_c`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic
open QSeries.SL2Word

lemma n77_oo_gact_pos (g : n77_oo_Gen) {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) :
    0 < (n77_oo_gact g p).1.im := by
  cases g <;> simp only [n77_oo_gact]
  · exact z9_im_neg_inv hp
  · exact z9_im_neg_inv hp
  · simpa using hp
  · simpa using hp

lemma n77_oo_wact_pos (w : List n77_oo_Gen) :
    ∀ {p : ℂ × ℂ × ℂ}, 0 < p.1.im → 0 < (n77_oo_wact w p).1.im := by
  induction w with
  | nil => intro p hp; exact hp
  | cons g w ih => intro p hp; exact ih (n77_oo_gact_pos g hp)

lemma n77_oo_N_bad {X : ℂ} (hX : 0 < X.im) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {α β : ℂ}
    (hα : α ≠ 0) : {c : ℂ | z9_N X (ε * n34_l_s X (α * c + β) 0) = 0}.Countable := by
  have hX0 := z9_ne_zero hX
  have hb := z9_b_sq hX
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hQ : z9_Q X ≠ 0 := Complex.exp_ne_zero _
  refine (countable_iUnion fun i : ℕ ↦ n77_oo_exp_bad (α := ε * (2 * π * I) * α)
    (β := ε * (π * I * X + 2 * π * I * β)) (mul_ne_zero (mul_ne_zero hε0
      (by simp [Real.pi_ne_zero, I_ne_zero])) hα)
    (-1 / (cexp (π * I * X) * z9_Q X ^ i))).mono fun c hc ↦ ?_
  simp only [mem_setOf_eq, z9_N] at hc
  obtain ⟨i, hi⟩ := (qPochhammerInf_eq_zero_iff _ (z9_norm_Q_lt_one hX)).1 hc
  refine mem_iUnion.2 ⟨i, ?_⟩
  simp only [mem_setOf_eq]
  have e : 2 * π * z9_b X * (ε * n34_l_s X (α * c + β) 0) =
      ε * (2 * π * I) * α * c + ε * (π * I * X + 2 * π * I * β) := by
    calc 2 * π * z9_b X * (ε * n34_l_s X (α * c + β) 0)
        = 2 * π * ε * I * (1 / 2 + (α * c + β) / X) * z9_b X ^ 2 := by
          unfold n34_l_s; push_cast; ring
      _ = _ := by rw [hb]; field_simp; ring
  unfold z9_aN at hi
  rw [e] at hi
  have hE : cexp (π * I * X) ≠ 0 := Complex.exp_ne_zero _
  rw [eq_div_iff (mul_ne_zero hE (pow_ne_zero _ hQ))]
  linear_combination -hi

theorem n77_oo_Ngood_c_bad (u : List n77_oo_Gen) {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    {c : ℂ | ¬n77_oo_Ngood (n77_oo_wact u (x, a, c))}.Countable := by
  obtain ⟨α, β, hα, hf⟩ := n77_oo_wact_c u hx.ne' a
  set X := (n77_oo_wact u (x, a, 0)).1
  have hX : 0 < X.im := n77_oo_wact_pos u hx
  have hX0 := z9_ne_zero hX
  have hX1 : 0 < (-1 / X).im := z9_im_neg_inv hX
  have hα' : α / X ≠ 0 := div_ne_zero hα hX0
  have e : ∀ c, n37_Sc X (α * c + β) = α / X * c + ((β + 1 / 2) / X + 1 / 2) := fun c ↦ by
    unfold n37_Sc; field_simp; ring
  have b1 := n77_oo_N_bad hX (Or.inl rfl) hα (β := β)
  have b2 := n77_oo_N_bad hX (Or.inr rfl) hα (β := β)
  have b3 := n77_oo_N_bad hX1 (Or.inl rfl) hα' (β := (β + 1 / 2) / X + 1 / 2)
  have b4 := n77_oo_N_bad hX1 (Or.inr rfl) hα' (β := (β + 1 / 2) / X + 1 / 2)
  refine (((b1.union b2).union b3).union b4).mono fun c hc ↦ ?_
  obtain ⟨e1, e2, -⟩ := hf c
  simp only [mem_setOf_eq, n77_oo_Ngood, e1, e2, not_and_or, not_not, e] at hc
  simp only [mem_union, mem_setOf_eq, one_mul, neg_one_mul]
  tauto

/-! ### The comparison relation -/

/-- The comparison identity on `ℍ⁺` at every point where both cocycles and `𝐌_{0,s}` are given by
their formulas. -/
def n77_oo_Rel (w w' : List n77_oo_Gen) : Prop :=
  n77_oo_wmat w = n77_oo_wmat w' ∧
  ∀ r s : ℤ, (∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r s (n77_oo_wact w' p)) →
    ∀ x a c : ℂ, 0 < x.im → n77_oo_wfine w (x, a, c) → n77_oo_wfine w' (x, a, c) →
      n77_oo_Mfine s (n77_oo_wact w' (x, a, c)) →
      n77_oo_wOm w (x, a, c) = n77_oo_wOm w' (x, a, c) *
        n77_oo_MP 0 s (n77_oo_wact w' (x, a, c)).1 (n77_oo_wact w' (x, a, c)).2.1
          (n77_oo_wact w' (x, a, c)).2.2

lemma n77_oo_rel_uniq {w w' : List n77_oo_Gen} {r s r' s' : ℤ}
    (h : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 → n77_oo_wact w p = n77_oo_lam 0 0 r s (n77_oo_wact w' p))
    (h' : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r' s' (n77_oo_wact w' p)) : r = r' ∧ s = s' := by
  have hp : ((I, (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ).1.im ≠ 0 := by simp
  exact n77_oo_lam_uniq (n77_oo_wact_im w' hp) ((h _ hp).symm.trans (h' _ hp))

lemma n77_oo_Rel_refl (w : List n77_oo_Gen) : n77_oo_Rel w w := by
  refine ⟨rfl, fun r s h x a c _ _ _ _ ↦ ?_⟩
  obtain ⟨-, rfl⟩ := n77_oo_rel_uniq h (r' := 0) (s' := 0) fun p _ ↦ (n77_oo_lam_zero0 _).symm
  rw [n77_oo_MP_zero, Matrix.mul_one]

/-- Generic points: all conditions for the words of a finite list. -/
def n77_oo_gen (ws : List (List n77_oo_Gen)) (x a c : ℂ) : Prop :=
  ∀ w ∈ ws, n77_oo_wfine w (x, a, c) ∧ n77_oo_wGd w (x, a, c)

lemma n77_oo_gen_bad (ws : List (List n77_oo_Gen)) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    {c : ℂ | ¬n77_oo_gen ws x a c}.Countable := by
  induction ws with
  | nil => simp [n77_oo_gen]
  | cons w ws ih =>
    refine (((n77_oo_wfine_c_bad w hx a).union (n77_oo_wGd_c_bad w hx a)).union ih).mono ?_
    intro c hc
    simp only [n77_oo_gen, List.mem_cons, forall_eq_or_imp, not_and_or, mem_union,
      mem_setOf_eq] at hc ⊢
    tauto

lemma n77_oo_gen_good {ws : List (List n77_oo_Gen)} {x a c : ℂ} (hx : x.im ≠ 0)
    (h : n77_oo_gen ws x a c) {w : List n77_oo_Gen} (hw : w ∈ ws) :
    n77_oo_wfine w (x, a, c) ∧ n77_oo_wgood w (x, a, c) ∧
      n77_oo_goodP (n77_oo_wact w (x, a, c)).1 (n77_oo_wact w (x, a, c)).2.2 :=
  ⟨(h w hw).1, n77_oo_wgood_of_wGd hx (h w hw).2, n77_oo_Gd_goodP (n77_oo_wGd_end (h w hw).2)⟩

lemma n77_oo_Rel_symm {w w' : List n77_oo_Gen} (h : n77_oo_Rel w w') : n77_oo_Rel w' w := by
  refine ⟨h.1.symm, fun r s hrel x a c hx h₁ h₂ hM ↦ ?_⟩
  have hrel' : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 (-r) (-s) (n77_oo_wact w' p) := fun p hp ↦ by
    rw [hrel p hp, n77_oo_lam_lam]; simp [n77_oo_lam_zero0]
  refine n77_oo_ext_c h₁ h₂ hM ((n77_oo_gen_bad [w, w'] hx.ne' a).union
    (n77_oo_Mfine_c_bad w' (-s) hx.ne' a)) fun d hd d1 d2 ↦ ?_
  simp only [mem_union, mem_setOf_eq, not_or, not_not] at hd
  obtain ⟨hg, hM'⟩ := hd
  obtain ⟨-, -, gR⟩ := n77_oo_gen_good hx.ne' hg (w := w) (by simp)
  have e := h.2 (-r) (-s) hrel' x a d hx d2 d1 hM'
  rw [e, hrel _ hx.ne', Matrix.mul_assoc, n77_oo_MP_lam_inv gR, Matrix.mul_one]

lemma n77_oo_Rel_trans {w₁ w₂ w₃ : List n77_oo_Gen} (h₁ : n77_oo_Rel w₁ w₂)
    (h₂ : n77_oo_Rel w₂ w₃) : n77_oo_Rel w₁ w₃ := by
  refine ⟨h₁.1.trans h₂.1, fun r s hrel x a c hx f₁ f₃ hM ↦ ?_⟩
  obtain ⟨⟨r₁, s₁⟩, hr₁, -⟩ := n77_oo_wrel h₁.1
  obtain ⟨⟨r₂, s₂⟩, hr₂, -⟩ := n77_oo_wrel h₂.1
  simp only at hr₁ hr₂
  have h13 : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w₁ p = n77_oo_lam 0 0 (r₁ + r₂) (s₁ + s₂) (n77_oo_wact w₃ p) := fun p hp ↦ by
    rw [hr₁ p hp, hr₂ p hp, n77_oo_lam_lam]
  obtain ⟨-, rfl⟩ := n77_oo_rel_uniq hrel h13
  refine n77_oo_ext_c f₁ f₃ hM (((n77_oo_gen_bad [w₁, w₂, w₃] hx.ne' a).union
    (n77_oo_Mfine_c_bad w₂ s₁ hx.ne' a)).union (n77_oo_Mfine_c_bad w₃ s₂ hx.ne' a))
    fun d hd d1 d3 ↦ ?_
  simp only [mem_union, mem_setOf_eq, not_or, not_not] at hd
  obtain ⟨⟨hg, hM1⟩, hM2⟩ := hd
  obtain ⟨g2, -, -⟩ := n77_oo_gen_good hx.ne' hg (w := w₂) (by simp)
  obtain ⟨-, -, g3R⟩ := n77_oo_gen_good hx.ne' hg (w := w₃) (by simp)
  rw [h₁.2 r₁ s₁ hr₁ x a d hx d1 g2 hM1, h₂.2 r₂ s₂ hr₂ x a d hx g2 d3 hM2, Matrix.mul_assoc,
    hr₂ _ hx.ne', n77_oo_MP_lam g3R, add_comm]

lemma n77_oo_Rel_step {l l' : List Ltr} (h : Step l l') :
    n77_oo_Rel (l.map n77_oo_trb) (l'.map n77_oo_trb) := by
  obtain ⟨u, e, e', v, he, rfl, rfl⟩ := h
  refine ⟨by rw [n77_oo_wmat_trb, n77_oo_wmat_trb, (Step.wmat_eq ⟨u, e, e', v, he, rfl, rfl⟩)],
    fun r s hrel x a c hx f₁ f₂ hM ↦ ?_⟩
  obtain ⟨re, se, hact, hloc⟩ := n77_oo_elem_loc he
  set U := u.map n77_oo_trb
  set E := e.map n77_oo_trb
  set E' := e'.map n77_oo_trb
  set V := v.map n77_oo_trb
  simp only [List.map_append] at f₁ f₂ hM hrel ⊢
  refine n77_oo_ext_c f₁ f₂ hM ((n77_oo_gen_bad [U ++ E ++ V, U ++ E' ++ V] hx.ne' a).union
    (n77_oo_Ngood_c_bad U hx a)) fun d hd d1 d2 ↦ ?_
  simp only [mem_union, mem_setOf_eq, not_or, not_not] at hd
  obtain ⟨hg, hN⟩ := hd
  obtain ⟨-, g2, -⟩ := n77_oo_gen_good hx.ne' hg (w := U ++ E' ++ V) (by simp)
  set P : ℂ × ℂ × ℂ := (x, a, d)
  have hQ : 0 < (n77_oo_wact U P).1.im := n77_oo_wact_pos U hx
  have fE := (((n77_oo_wfine_append _ _ P).1 d1).1 |> (n77_oo_wfine_append _ _ P).1).2
  have fE' := (((n77_oo_wfine_append _ _ P).1 d2).1 |> (n77_oo_wfine_append _ _ P).1).2
  have hgV : n77_oo_wgood V (n77_oo_wact E' (n77_oo_wact U P)) := by
    have := n77_oo_wgood_append g2
    rwa [n77_oo_wact_append] at this
  obtain ⟨hs1, hs2⟩ := n77_oo_subst (hact _ hQ.ne') (hloc _ hQ fE fE' hN) hgV
  obtain ⟨-, rfl⟩ := n77_oo_lam_uniq (n77_oo_wact_im _ (p := P) hx.ne')
    ((hrel P hx.ne').symm.trans hs1)
  exact hs2

/-- Elementary moves preserve the comparison identity. -/
lemma n77_oo_Rel_eqv {l l' : List Ltr} (h : Eqv l l') :
    n77_oo_Rel (l.map n77_oo_trb) (l'.map n77_oo_trb) := by
  induction h with
  | rel _ _ h => exact n77_oo_Rel_step h
  | refl => exact n77_oo_Rel_refl _
  | symm _ _ _ ih => exact n77_oo_Rel_symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact n77_oo_Rel_trans ih1 ih2

/-- Two words with the same matrix. -/
theorem n77_oo_Rel_of_wmat {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂) :
    n77_oo_Rel w₁ w₂ := by
  have h := n77_oo_Rel_eqv (eqv_of_wmat_eq (w₁ := w₁.map n77_oo_tr) (w₂ := w₂.map n77_oo_tr)
    (by rw [n77_oo_wmat_tr, n77_oo_wmat_tr, hw]))
  rwa [n77_oo_trb_tr, n77_oo_trb_tr] at h

end MockTheta.N77
