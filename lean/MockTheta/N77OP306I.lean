module

public import MockTheta.N77OP306H
public import QSeries.Analytic.CountableEventually
import Mathlib.Tactic

/-!
# v275 Theorem 306 (i): word independence on connected domains meeting `ℍ⁻`
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic

/-! ### The conditions depend on `(x, c₀)` only -/

lemma n77_oo_gact_xc (g : n77_oo_Gen) {p q : ℂ × ℂ × ℂ} (h1 : p.1 = q.1) (h2 : p.2.2 = q.2.2) :
    (n77_oo_gact g p).1 = (n77_oo_gact g q).1 ∧ (n77_oo_gact g p).2.2 = (n77_oo_gact g q).2.2 := by
  cases g <;> simp [n77_oo_gact, h1, h2]

lemma n77_oo_wact_xc (w : List n77_oo_Gen) :
    ∀ {p q : ℂ × ℂ × ℂ}, p.1 = q.1 → p.2.2 = q.2.2 →
      (n77_oo_wact w p).1 = (n77_oo_wact w q).1 ∧
        (n77_oo_wact w p).2.2 = (n77_oo_wact w q).2.2 := by
  induction w with
  | nil => intro p q h1 h2; exact ⟨h1, h2⟩
  | cons g w ih =>
    intro p q h1 h2
    obtain ⟨e1, e2⟩ := n77_oo_gact_xc g h1 h2
    exact ih e1 e2

lemma n77_oo_Om_xc {p q : ℂ × ℂ × ℂ} (h1 : p.1 = q.1) (h2 : p.2.2 = q.2.2) (h : p ∈ n39_Om) :
    q ∈ n39_Om := by
  obtain ⟨hs, hP⟩ := h
  exact ⟨h1 ▸ hs, by rw [← h1, ← h2]; exact hP⟩

lemma n77_oo_lfine_xc (g : n77_oo_Gen) {p q : ℂ × ℂ × ℂ} (h1 : p.1 = q.1) (h2 : p.2.2 = q.2.2)
    (h : n77_oo_lfine g p) : n77_oo_lfine g q := by
  obtain ⟨x, a, c⟩ := p
  obtain ⟨x', a', c'⟩ := q
  simp only at h1 h2
  subst h1 h2
  cases g with
  | S => exact ⟨n77_oo_Om_xc rfl rfl h.1, n77_oo_Om_xc rfl rfl h.2⟩
  | Si => exact ⟨n77_oo_Om_xc rfl rfl h.1, n77_oo_Om_xc rfl rfl h.2⟩
  | T => trivial
  | Ti => trivial

lemma n77_oo_wfine_xc (w : List n77_oo_Gen) :
    ∀ {p q : ℂ × ℂ × ℂ}, p.1 = q.1 → p.2.2 = q.2.2 → n77_oo_wfine w p → n77_oo_wfine w q := by
  induction w with
  | nil => intro p q _ _ _; trivial
  | cons g w ih =>
    intro p q h1 h2 h
    obtain ⟨e1, e2⟩ := n77_oo_gact_xc g h1 h2
    exact ⟨n77_oo_lfine_xc g h1 h2 h.1, ih e1 e2 h.2⟩

lemma n77_oo_wGd_xc (w : List n77_oo_Gen) :
    ∀ {p q : ℂ × ℂ × ℂ}, p.1 = q.1 → p.2.2 = q.2.2 → n77_oo_wGd w p → n77_oo_wGd w q := by
  induction w with
  | nil => intro p q h1 h2 h; simp only [n77_oo_wGd] at h ⊢; rwa [← h1, ← h2]
  | cons g w ih =>
    intro p q h1 h2 h
    obtain ⟨e1, e2⟩ := n77_oo_gact_xc g h1 h2
    exact ⟨by rw [← h1, ← h2]; exact h.1, ih e1 e2 h.2⟩

/-! ### First columns -/

lemma n77_oo_c1_inv {M : Matrix (Fin 3) (Fin 3) ℂ} (h : n77_oo_c1 M) (hu : IsUnit M.det) :
    n77_oo_c1 M⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := h
  have e := Matrix.nonsing_inv_mul M hu
  have f : ∀ i, (M⁻¹ * M) i 0 = M⁻¹ i 0 := fun i ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← f, e]; simp
  · rw [← f, e]; simp
  · rw [← f, e]; simp

lemma n77_oo_c1_gOm {g : n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_lfine g p) :
    n77_oo_c1 (n77_oo_gOm g p) := by
  obtain ⟨x, a, c⟩ := p
  cases g with
  | S => exact n77_oo_c1_inv (n77_oo_c1_W _ _ _) (n77_oo_W_unit_of h.1 h.2)
  | Si => simp only [n77_oo_gOm]; rw [n77_oo_SiOm h]; exact n77_oo_c1_W _ _ _
  | T => simp [n77_oo_gOm, n77_oo_c1]
  | Ti => simp [n77_oo_gOm, n77_oo_c1]

lemma n77_oo_c1_wOm {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wfine w p → n77_oo_c1 (n77_oo_wOm w p) := by
  induction w with
  | nil => intro p _; simp [n77_oo_wOm, n77_oo_c1]
  | cons g w ih => intro p h; exact n77_oo_c1_mul (n77_oo_c1_gOm h.1) (ih h.2)

/-! ### The comparison matrix -/

/-- The hypotheses of the uniqueness argument at the points of `V` for `c₀`. -/
def n77_oo_Tfine (w₁ w₂ : List n77_oo_Gen) (s₀ : ℤ) (x c : ℂ) : Prop :=
  n77_oo_wfine w₁ (x, 0, c) ∧ n77_oo_wfine w₂ (x, 0, c) ∧
    n77_oo_Mfine s₀ (n77_oo_wact w₂ (x, 0, c))

lemma n77_oo_Tfine_a {w₁ w₂ : List n77_oo_Gen} {s₀ : ℤ} {x c : ℂ}
    (h : n77_oo_Tfine w₁ w₂ s₀ x c) (a : ℂ) :
    n77_oo_wfine w₁ (x, a, c) ∧ n77_oo_wfine w₂ (x, a, c) ∧
      n77_oo_Mfine s₀ (n77_oo_wact w₂ (x, a, c)) := by
  refine ⟨n77_oo_wfine_xc w₁ (p := (x, 0, c)) rfl rfl h.1,
    n77_oo_wfine_xc w₂ (p := (x, 0, c)) rfl rfl h.2.1, ?_⟩
  obtain ⟨e1, e2⟩ := n77_oo_wact_xc w₂ (p := (x, 0, c)) (q := (x, a, c)) rfl rfl
  have := h.2.2
  unfold n77_oo_Mfine at this ⊢
  rwa [← e1, ← e2]

lemma n77_oo_Yw_DA {w₁ w₂ : List n77_oo_Gen} {s₀ : ℤ} {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (h₁ : n77_oo_wfine w₁ (f t)) (h₂ : n77_oo_wfine w₂ (f t))
    (hM : n77_oo_Mfine s₀ (n77_oo_wact w₂ (f t))) :
    n77_oo_DA (fun u ↦ n77_oo_Yw w₁ w₂ s₀ (f u)) t := by
  obtain ⟨A2, D2⟩ := n77_oo_wOm_DA hf h₂
  exact n77_oo_DA_mul (n77_oo_DA_mul A2 (n77_oo_MP_DA D2 hM)) (n77_oo_wOm_inv_DA hf h₁)

lemma n77_oo_Yw_eq {w₁ w₂ : List n77_oo_Gen} {s₀ : ℤ} {p : ℂ × ℂ × ℂ}
    (h₁ : n77_oo_wfine w₁ p) (hY : n77_oo_Yw w₁ w₂ s₀ p = 1) :
    n77_oo_wOm w₁ p = n77_oo_wOm w₂ p *
      n77_oo_MP 0 s₀ (n77_oo_wact w₂ p).1 (n77_oo_wact w₂ p).2.1 (n77_oo_wact w₂ p).2.2 := by
  have hu := n77_oo_wOm_unit h₁
  unfold n77_oo_Yw at hY
  have := congrArg (· * n77_oo_wOm w₁ p) hY
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.one_mul] at this
  rw [← this]

/-- The identity for `2c₀ ∉ ℤ`. -/
theorem n77_oo_T306_gen {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂)
    {r₀ s₀ : ℤ} (hrel : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w₁ p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w₂ p))
    {V : Set ℂ} (hVo : IsOpen V) (hVp : IsPreconnected V) (hV1 : ∃ x ∈ V, x.im < 0)
    {c : ℂ} (hc : ∀ k : ℤ, 2 * c ≠ k) (hfine : ∀ x ∈ V, n77_oo_Tfine w₁ w₂ s₀ x c) :
    ∀ x ∈ V, ∀ a, n77_oo_Yw w₁ w₂ s₀ (x, a, c) = 1 := by
  set C : Set ℂ := {x | x.im ≠ 0 ∧ ¬n77_oo_wGd w₁ (x, 0, c)} ∪
    {x | x.im ≠ 0 ∧ ¬n77_oo_wGd w₂ (x, 0, c)}
  have hC : C.Countable := (n77_oo_wGd_bad w₁ 0 hc).union (n77_oo_wGd_bad w₂ 0 hc)
  have hgd : ∀ x, x.im < 0 → x ∉ C → ∀ a,
      n77_oo_wGd w₁ (x, a, c) ∧ n77_oo_wGd w₂ (x, a, c) := fun x hx hxC a ↦ by
    simp only [C, mem_union, mem_setOf_eq, not_or, not_and, not_not] at hxC
    exact ⟨n77_oo_wGd_xc w₁ (p := (x, 0, c)) rfl rfl (hxC.1 hx.ne),
      n77_oo_wGd_xc w₂ (p := (x, 0, c)) rfl rfl (hxC.2 hx.ne)⟩
  have hgood : ∀ x, x.im < 0 → x ∉ C → ∀ a,
      n77_oo_wgood w₁ (x, a, c) ∧ n77_oo_wgood w₂ (x, a, c) := fun x hx hxC a ↦
    ⟨n77_oo_wgood_of_wGd hx.ne (hgd x hx hxC a).1, n77_oo_wgood_of_wGd hx.ne (hgd x hx hxC a).2⟩
  refine n77_oo_Y_one (Y := fun x a ↦ n77_oo_Yw w₁ w₂ s₀ (x, a, c)) (c₀ := c) hVo hVp hV1 hC
    (fun a x hx ↦ ?_) (fun x hx _ _ a ↦ ?_) (fun x _ hi hxC a ↦ ?_) (fun x _ hi hxC a ↦ ?_)
    (fun x hx _ _ a ↦ ?_) (fun x _ hi hxC m ↦ ?_)
  · obtain ⟨h1, h2, h3⟩ := n77_oo_Tfine_a (hfine x hx) a
    exact n77_oo_Yw_DA (f := fun t ↦ (t, a, c)) (by fun_prop) h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := n77_oo_Tfine_a (hfine x hx) a
    exact n77_oo_Yw_DA (f := fun b ↦ (x, b, c)) (by fun_prop) h1 h2 h3
  · obtain ⟨g1, g2⟩ := hgood x hi hxC a
    exact n77_oo_Yw_s1 hw g1 g2 (hrel _ hi.ne)
  · obtain ⟨g1, g2⟩ := hgood x hi hxC a
    exact n77_oo_Yw_sx hw g1 g2 (hrel _ hi.ne)
  · obtain ⟨h1, h2, -⟩ := n77_oo_Tfine_a (hfine x hx) a
    exact n77_oo_c1_mul (n77_oo_c1_mul (n77_oo_c1_wOm h2) (n77_oo_c1_MP _ _ _ _ _))
      (n77_oo_c1_inv (n77_oo_c1_wOm h1) (n77_oo_wOm_unit h1))
  · have := n77_oo_Gd_goodP (n77_oo_wGd_start (hgd x hi hxC 0).1) m
    simpa using this

/-- **v275 Theorem 306 (i)** (word independence on connected domains meeting `ℍ⁻`). Let
`ŵ₁, ŵ₂` be words in `S^{±1}, T^{±1}` with the same matrix `g`. Then there is a unique
`(r₀, s₀) ∈ ℤ²` with `ŵ₁·P = τ₁^{r₀}τ_x^{s₀}(ŵ₂·P)` for all `P` with `Im x ≠ 0`; and on every
open preconnected `V ⊆ ℂ` meeting `ℍ⁻` on which both cocycles are given by their formulas,
`Ω_{ŵ₁}(P) = Ω_{ŵ₂}(P)·𝐌_{0,s₀}(ŵ₂·P)` for all `a` and `x ∈ V`.

Scope: Lean coordinates `P = (x, a, c₀)`, words as lists of letters in the order in which they
act (`n77_oo_wact`, `n77_oo_wOm`, `n77_oo_wmat`). "Meromorphic on `ℂ × ℂ × V`" is replaced by
the pointwise conditions `n77_oo_Tfine` for `c` near `c₀` and all `x ∈ V`: every `W` of both
words is given by its formula and invertible (`κ ∉ P` at its point and at `ρ₀S` of it, or the
analogue for `S⁻¹`), and the denominators of `𝐌_{0,s₀}(ŵ₂·P)` do not vanish; these conditions do
not depend on `a`. The identity is then proved at every point of `V × ℂ × {c₀}`, including
`c₀ ∈ ½ℤ` (by continuity in `c₀`).
[formalises: v275 Theorem 306 (i)] -/
theorem n77_oo_T306_i {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂) :
    (∃! rs : ℤ × ℤ, ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w₁ p = n77_oo_lam 0 0 rs.1 rs.2 (n77_oo_wact w₂ p)) ∧
    ∀ r₀ s₀ : ℤ, (∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w₁ p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w₂ p)) →
    ∀ (V : Set ℂ) (c₀ : ℂ), IsOpen V → IsPreconnected V → (∃ x ∈ V, x.im < 0) →
      (∀ᶠ c in 𝓝 c₀, ∀ x ∈ V, n77_oo_Tfine w₁ w₂ s₀ x c) →
      ∀ x ∈ V, ∀ a, n77_oo_wOm w₁ (x, a, c₀) = n77_oo_wOm w₂ (x, a, c₀) *
        n77_oo_MP 0 s₀ (n77_oo_wact w₂ (x, a, c₀)).1 (n77_oo_wact w₂ (x, a, c₀)).2.1
          (n77_oo_wact w₂ (x, a, c₀)).2.2 := by
  refine ⟨n77_oo_wrel hw, fun r₀ s₀ hrel V c₀ hVo hVp hV1 hfine x hx a ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := n77_oo_Tfine_a (hfine.self_of_nhds x hx) a
  refine n77_oo_Yw_eq h1 ?_
  ext i j
  refine eq_of_eventually_countable_compl
    (f := fun d ↦ n77_oo_Yw w₁ w₂ s₀ (x, a, d) i j)
    ((n77_oo_Yw_DA (f := fun d ↦ (x, a, d)) (by fun_prop) h1 h2 h3 i j).continuousAt)
    (C := range (fun k : ℤ ↦ (k : ℂ) / 2)) (countable_range _) ?_
  filter_upwards [hfine] with d hd hdC
  have hc : ∀ k : ℤ, 2 * d ≠ k := fun k e ↦ hdC ⟨k, by show (k : ℂ) / 2 = d; rw [← e]; ring⟩
  show n77_oo_Yw w₁ w₂ s₀ (x, a, d) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  rw [n77_oo_T306_gen hw hrel hVo hVp hV1 hc hd x hx a]

end MockTheta.N77
