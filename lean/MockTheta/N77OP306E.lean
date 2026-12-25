module

public import MockTheta.N77OP306C
public import MockTheta.N77OP374R
public import QSeries.Modular.SL2Presentation
import Mathlib.Tactic

/-!
# v275 Theorem 306 (ii): the elementary moves

For each elementary pair `{ê, ê'}` of the presentation of `SL₂(ℤ)` (`QSeries.SL2Word.Elem`):
`ê·Q = τ₁^{r_e}τ_x^{s_e}(ê'·Q)` and, on `ℍ⁺` where the `W`'s are given by their formulas,
`Ω_ê(Q) = Ω_{ê'}(Q)·𝐌_{0,s_e}(ê'·Q)` (Lemma P374 (ii)–(iv), `n77_oo_elem_loc`); substituting
into a word with Lemma P373 (iii) (`n77_oo_subst`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic
open QSeries.SL2Word

/-- Letters of `QSeries.SL2Word` as letters `n77_oo_Gen`. -/
def n77_oo_trb : Ltr → n77_oo_Gen
  | .S => .S
  | .Si => .Si
  | .T => .T
  | .Ti => .Ti

/-- Letters `n77_oo_Gen` as letters of `QSeries.SL2Word`. -/
def n77_oo_tr : n77_oo_Gen → Ltr
  | .S => .S
  | .Si => .Si
  | .T => .T
  | .Ti => .Ti

lemma n77_oo_trb_tr (w : List n77_oo_Gen) : (w.map n77_oo_tr).map n77_oo_trb = w := by
  induction w with
  | nil => rfl
  | cons g w ih => cases g <;> simp_all [n77_oo_tr, n77_oo_trb]

lemma n77_oo_wmat_tr (w : List n77_oo_Gen) : wmat (w.map n77_oo_tr) = n77_oo_wmat w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons, QSeries.SL2Word.wmat, n77_oo_wmat, ih]
    cases g <;> rfl

lemma n77_oo_wmat_trb (l : List Ltr) : n77_oo_wmat (l.map n77_oo_trb) = wmat l := by
  induction l with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons, QSeries.SL2Word.wmat, n77_oo_wmat, ih]
    cases g <;> rfl

/-! ### Words: appending -/

lemma n77_oo_wact_append (u v : List n77_oo_Gen) (p : ℂ × ℂ × ℂ) :
    n77_oo_wact (u ++ v) p = n77_oo_wact v (n77_oo_wact u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons g u ih => exact ih _

lemma n77_oo_wfine_append (u v : List n77_oo_Gen) :
    ∀ p, n77_oo_wfine (u ++ v) p ↔ n77_oo_wfine u p ∧ n77_oo_wfine v (n77_oo_wact u p) := by
  induction u with
  | nil => intro p; simp [n77_oo_wfine, n77_oo_wact]
  | cons g u ih => intro p; simp only [List.cons_append, n77_oo_wfine, ih, n77_oo_wact, and_assoc]

lemma n77_oo_wgood_append {u v : List n77_oo_Gen} :
    ∀ {p}, n77_oo_wgood (u ++ v) p → n77_oo_wgood v (n77_oo_wact u p) := by
  induction u with
  | nil => intro p h; exact h
  | cons g u ih => intro p h; exact ih h.2.2

lemma n77_oo_MP_zero (x a c : ℂ) : n77_oo_MP 0 0 x a c = 1 := n77_oo_M_zero _ _ _

lemma n77_oo_lam_zero0 (p : ℂ × ℂ × ℂ) : n77_oo_lam 0 0 0 0 p = p := by
  obtain ⟨x, a, c⟩ := p; simp [n77_oo_lam]

lemma n77_oo_lam_lam (r₁ s₁ r₂ s₂ : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_lam 0 0 r₁ s₁ (n77_oo_lam 0 0 r₂ s₂ p) = n77_oo_lam 0 0 (r₁ + r₂) (s₁ + s₂) p := by
  obtain ⟨x, a, c⟩ := p
  simp only [n77_oo_lam, Prod.mk.injEq]; push_cast
  refine ⟨trivial, by ring, by ring⟩ <;> ring

/-- `𝐌_{0,s₂}(R)·𝐌_{0,s₁}(τ₁^{r₂}τ_x^{s₂}R) = 𝐌_{0,s₂+s₁}(R)`. -/
lemma n77_oo_MP_lam {R : ℂ × ℂ × ℂ} (hR : n77_oo_goodP R.1 R.2.2) (r₂ s₂ s₁ : ℤ) :
    n77_oo_MP 0 s₂ R.1 R.2.1 R.2.2 * n77_oo_MP 0 s₁ (n77_oo_lam 0 0 r₂ s₂ R).1
      (n77_oo_lam 0 0 r₂ s₂ R).2.1 (n77_oo_lam 0 0 r₂ s₂ R).2.2 =
      n77_oo_MP 0 (s₂ + s₁) R.1 R.2.1 R.2.2 := by
  obtain ⟨x, a, c⟩ := R
  have h := n77_oo_MP_add (a := a) hR 0 s₂ 0 s₁
  simp only [add_zero, Int.cast_zero, zero_mul] at h
  rw [h]
  simp only [n77_oo_lam, Int.cast_zero, zero_mul, add_zero]
  congr 1
  have := n77_oo_MP_int 0 s₁ x a (c + s₂ * x) 0 r₂
  simp only [Int.cast_zero, add_zero] at this
  rw [← this]; congr 1; ring

lemma n77_oo_MP_lam_inv {R : ℂ × ℂ × ℂ} (hR : n77_oo_goodP R.1 R.2.2) (r s : ℤ) :
    n77_oo_MP 0 (-s) (n77_oo_lam 0 0 r s R).1 (n77_oo_lam 0 0 r s R).2.1
      (n77_oo_lam 0 0 r s R).2.2 * n77_oo_MP 0 s R.1 R.2.1 R.2.2 = 1 := by
  rw [mul_eq_one_comm, n77_oo_MP_lam hR, add_neg_cancel, n77_oo_MP_zero]

/-! ### The elementary moves -/

/-- The conditions `N(±s) ≠ 0` at `Q` and at `S·Q` used for `S⁴` (Lemma P374 (ii)). -/
def n77_oo_Ngood (p : ℂ × ℂ × ℂ) : Prop :=
  z9_N p.1 (n34_l_s p.1 p.2.2 0) ≠ 0 ∧ z9_N p.1 (-n34_l_s p.1 p.2.2 0) ≠ 0 ∧
    z9_N (-1 / p.1) (n34_l_s (-1 / p.1) (n37_Sc p.1 p.2.2) 0) ≠ 0 ∧
    z9_N (-1 / p.1) (-n34_l_s (-1 / p.1) (n37_Sc p.1 p.2.2) 0) ≠ 0

lemma n77_oo_SS_pt {x : ℂ} (hx : x ≠ 0) (a c : ℂ) :
    n77_oo_gact .S (n77_oo_gact .S (x, a, c)) = (x, 1 - a, -c - x) := by
  simp only [n77_oo_gact, n37_Sa, n37_Sc, Prod.mk.injEq]
  refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

/-- **The elementary moves on `ℍ⁺`.** -/
theorem n77_oo_elem_loc {e e' : List Ltr} (he : Elem e e') :
    ∃ r s : ℤ, (∀ Q : ℂ × ℂ × ℂ, Q.1.im ≠ 0 →
      n77_oo_wact (e.map n77_oo_trb) Q = n77_oo_lam 0 0 r s (n77_oo_wact (e'.map n77_oo_trb) Q)) ∧
      ∀ Q : ℂ × ℂ × ℂ, 0 < Q.1.im → n77_oo_wfine (e.map n77_oo_trb) Q →
        n77_oo_wfine (e'.map n77_oo_trb) Q → n77_oo_Ngood Q →
        n77_oo_wOm (e.map n77_oo_trb) Q = n77_oo_wOm (e'.map n77_oo_trb) Q *
          n77_oo_MP 0 s (n77_oo_wact (e'.map n77_oo_trb) Q).1
            (n77_oo_wact (e'.map n77_oo_trb) Q).2.1 (n77_oo_wact (e'.map n77_oo_trb) Q).2.2 := by
  cases he with
  | tti =>
    refine ⟨0, 0, fun Q _ ↦ ?_, fun Q _ _ _ _ ↦ ?_⟩
    · obtain ⟨x, a, c⟩ := Q
      simp [n77_oo_trb, n77_oo_wact, n77_oo_gact, n77_oo_lam]
    · simp [n77_oo_trb, n77_oo_wOm, n77_oo_gOm, n77_oo_wact, n77_oo_MP_zero]
  | tit =>
    refine ⟨0, 0, fun Q _ ↦ ?_, fun Q _ _ _ _ ↦ ?_⟩
    · obtain ⟨x, a, c⟩ := Q
      simp [n77_oo_trb, n77_oo_wact, n77_oo_gact, n77_oo_lam]
    · simp [n77_oo_trb, n77_oo_wOm, n77_oo_gOm, n77_oo_wact, n77_oo_MP_zero]
  | ssi =>
    refine ⟨0, 0, fun Q hQ ↦ ?_, fun Q _ hf _ _ ↦ ?_⟩
    · obtain ⟨x, a, c⟩ := Q
      have hx := n77_oo_im_ne_zero hQ
      simp only [List.map, n77_oo_trb, n77_oo_wact, n77_oo_gact, n77_oo_lam, n37_Sa, n37_Sc,
        n77_oo_Sia, n77_oo_Sic, Prod.mk.injEq]
      push_cast
      refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩
    · obtain ⟨x, a, c⟩ := Q
      have h := n77_oo_SSi hf.1.1 hf.1.2
      simp only [List.map, n77_oo_trb, n77_oo_wOm, n77_oo_gOm, n77_oo_wact, n77_oo_gact,
        Matrix.mul_one, n77_oo_MP_zero, ← Matrix.mul_assoc]
      exact h
  | sis =>
    refine ⟨0, 0, fun Q hQ ↦ ?_, fun Q _ hf _ _ ↦ ?_⟩
    · obtain ⟨x, a, c⟩ := Q
      have hx := n77_oo_im_ne_zero hQ
      simp only [List.map, n77_oo_trb, n77_oo_wact, n77_oo_gact, n77_oo_lam, n37_Sa, n37_Sc,
        n77_oo_Sia, n77_oo_Sic, Prod.mk.injEq]
      push_cast
      refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩
    · obtain ⟨x, a, c⟩ := Q
      have hx := n77_oo_lfine_ne hf.1 (Or.inr rfl)
      have h := n77_oo_SiS hx hf.1.1 hf.1.2
      simp only [List.map, n77_oo_trb, n77_oo_wOm, n77_oo_gOm, n77_oo_wact, n77_oo_gact,
        Matrix.mul_one, n77_oo_MP_zero, ← Matrix.mul_assoc]
      exact h
  | s4 =>
    refine ⟨0, 0, fun Q hQ ↦ ?_, fun Q hQ hf _ hN ↦ ?_⟩
    · obtain ⟨x, a, c⟩ := Q
      have hx := n77_oo_im_ne_zero hQ
      have e := n77_oo_SS_pt hx a c
      have e2 := n77_oo_SS_pt hx (1 - a) (-c - x)
      simp only [List.map, n77_oo_trb, n77_oo_wact] at e ⊢
      rw [e, e2, n77_oo_lam_zero0]
      congr 1 <;> ring
    · obtain ⟨x, a, c⟩ := Q
      have hx := n77_oo_im_ne_zero hQ.ne'
      have e := n77_oo_SS_pt hx a c
      obtain ⟨f0, f1, f2, f3, -⟩ := hf
      simp only [List.map, n77_oo_trb, n77_oo_wOm, n77_oo_wact, n77_oo_MP_zero,
        Matrix.mul_one] at f0 f1 f2 f3 ⊢
      rw [e] at f2 f3 ⊢
      simp only [n77_oo_gOm, n77_oo_gact] at f0 f1 f2 f3 ⊢
      obtain ⟨hN0, hN0', hN1, hN1'⟩ := hN
      have h := (n77_oo_P374_ii hQ a c hN0 hN0' hN1 hN1').2 f0.1.2 f1.1.2 f2.1.2 f3.1.2
      simpa [Matrix.mul_assoc] using h
  | br =>
    refine ⟨1, -1, fun Q hQ ↦ ?_, fun Q hQ hf hf' _ ↦ ?_⟩
    · obtain ⟨x, a, c⟩ := Q
      have hx := n77_oo_im_ne_zero hQ
      have hx1 : x + 1 ≠ 0 := n77_oo_im_ne_zero (by simpa using hQ)
      exact n77_oo_wBr_rel hx hx1 a c
    · obtain ⟨x, a, c⟩ := Q
      have hs : x ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hQ.ne')
      have hv : n77_oo_BrV x a c := by
        simp only [List.map, n77_oo_trb, n77_oo_wfine, n77_oo_gact] at hf
        obtain ⟨-, g1, -, g3, -⟩ := hf
        obtain ⟨g0, -⟩ := hf'
        exact ⟨g0.1, g0.2, g1.1, g1.2, g3.1, g3.2⟩
      have h := (n77_oo_P374_iv x a c hs).2 hv
      rw [← n77_oo_wOm_append] at h
      exact h

/-- **Substituting an elementary move into a word** (Lemma P373 (iii)). -/
theorem n77_oo_subst {u e e' v : List n77_oo_Gen} {r s : ℤ} {p : ℂ × ℂ × ℂ}
    (hact : n77_oo_wact e (n77_oo_wact u p) =
      n77_oo_lam 0 0 r s (n77_oo_wact e' (n77_oo_wact u p)))
    (hloc : n77_oo_wOm e (n77_oo_wact u p) = n77_oo_wOm e' (n77_oo_wact u p) *
      n77_oo_MP 0 s (n77_oo_wact e' (n77_oo_wact u p)).1
        (n77_oo_wact e' (n77_oo_wact u p)).2.1 (n77_oo_wact e' (n77_oo_wact u p)).2.2)
    (hg : n77_oo_wgood v (n77_oo_wact e' (n77_oo_wact u p))) :
    n77_oo_wact (u ++ e ++ v) p = n77_oo_lam 0 0 (n77_oo_lv (n77_oo_wmat v) (r, s)).1
      (n77_oo_lv (n77_oo_wmat v) (r, s)).2 (n77_oo_wact (u ++ e' ++ v) p) ∧
    n77_oo_wOm (u ++ e ++ v) p = n77_oo_wOm (u ++ e' ++ v) p *
      n77_oo_MP 0 (n77_oo_lv (n77_oo_wmat v) (r, s)).2 (n77_oo_wact (u ++ e' ++ v) p).1
        (n77_oo_wact (u ++ e' ++ v) p).2.1 (n77_oo_wact (u ++ e' ++ v) p).2.2 := by
  set Q := n77_oo_wact u p
  set R := n77_oo_wact e' Q
  have hR : n77_oo_goodP R.1 R.2.2 := n77_oo_wgood_P hg
  have hu := n77_oo_MP_unit hR 0 s R.2.1
  have hlat := n77_oo_wOm_lat hg 0 0 r s
  have hlat' := n77_oo_wact_lat hg 0 0 r s
  rw [n77_oo_lv_zero] at hlat hlat'
  dsimp only at hlat hlat'
  simp only [n77_oo_wact_append]
  refine ⟨by rw [hact, hlat'], ?_⟩
  rw [n77_oo_wOm_append, n77_oo_wOm_append, n77_oo_wOm_append, n77_oo_wOm_append,
    n77_oo_wact_append, n77_oo_wact_append, hact, hlat, hloc]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu]

end MockTheta.N77
