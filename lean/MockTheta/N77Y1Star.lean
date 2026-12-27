module

public import MockTheta.N77OP142
public import MockTheta.N77OP374I
import Mathlib.Tactic

/-!
# Part II, Corollary 10.9: the reflected word and fine points at `c₀ = 0`

* `n77_y1_sw u`: the word `u` with every letter inverted (`S ↔ S⁻¹`, `T ↔ T⁻¹`); its action is
  `ρ₀ ∘ u ∘ ρ₀`, its cocycle `Ω_{u*}(P) = conj Ω_u(ρ₀P)`, its matrix `(A −B; −C D)`;
* `n77_y1_wfine_zero`: for `Im x ≠ 0` every word is fine (`n77_oo_wfine`) at `(x, a, 0)`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

/-! ### The reflected word -/

/-- The inverted letter: `S ↔ S⁻¹`, `T ↔ T⁻¹`. -/
def n77_y1_st : n77_oo_Gen → n77_oo_Gen
  | .S => .Si
  | .Si => .S
  | .T => .Ti
  | .Ti => .T

/-- The reflected word `u*` (every letter inverted). -/
def n77_y1_sw (u : List n77_oo_Gen) : List n77_oo_Gen := u.map n77_y1_st

lemma n77_y1_gact_st (g : n77_oo_Gen) (p : ℂ × ℂ × ℂ) :
    n77_oo_gact (n77_y1_st g) p = n77_oo_rho0 (n77_oo_gact g (n77_oo_rho0 p)) := by
  obtain ⟨x, a, c⟩ := p
  cases g <;>
    simp only [n77_y1_st, n77_oo_gact, n77_oo_rho0_eq, n37_Sa, n37_Sc, n77_oo_Sia,
      n77_oo_Sic, Prod.mk.injEq, map_div₀, map_neg, map_sub, map_add, map_one, map_ofNat,
      Complex.conj_conj] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

lemma n77_y1_gOm_st (g : n77_oo_Gen) (p : ℂ × ℂ × ℂ) :
    n77_oo_gOm (n77_y1_st g) p = (n77_oo_gOm g (n77_oo_rho0 p)).map conj := by
  obtain ⟨x, a, c⟩ := p
  cases g with
  | S => simp only [n77_y1_st, n77_oo_gOm, n77_oo_OmSi, n77_oo_rho0_eq]
  | Si =>
    simp only [n77_y1_st, n77_oo_gOm, n77_oo_OmSi, n77_oo_rho0_eq, Matrix.map_map, map_neg,
      map_sub, map_one, Complex.conj_conj, neg_neg, sub_sub_cancel]
    ext i j
    simp
  | T => simp [n77_y1_st, n77_oo_gOm]
  | Ti => simp [n77_y1_st, n77_oo_gOm]

/-- `u*·P = ρ₀(u·ρ₀P)`. -/
lemma n77_y1_wact_sw (u : List n77_oo_Gen) :
    ∀ p, n77_oo_wact (n77_y1_sw u) p = n77_oo_rho0 (n77_oo_wact u (n77_oo_rho0 p)) := by
  induction u with
  | nil => intro p; simp [n77_y1_sw, n77_oo_wact, n77_oo_rho0_rho0]
  | cons g u ih =>
    intro p
    simp only [n77_y1_sw, List.map_cons, n77_oo_wact] at ih ⊢
    rw [ih, n77_y1_gact_st, n77_oo_rho0_rho0]

/-- `Ω_{u*}(P) = conj Ω_u(ρ₀P)`. -/
lemma n77_y1_wOm_sw (u : List n77_oo_Gen) :
    ∀ p, n77_oo_wOm (n77_y1_sw u) p = (n77_oo_wOm u (n77_oo_rho0 p)).map conj := by
  induction u with
  | nil => intro p; ext i j; simp [n77_y1_sw, n77_oo_wOm, Matrix.one_apply]
  | cons g u ih =>
    intro p
    simp only [n77_y1_sw, List.map_cons, n77_oo_wOm] at ih ⊢
    rw [ih, n77_y1_gOm_st, n77_y1_gact_st, n77_oo_rho0_rho0, Matrix.map_mul]

lemma n77_y1_gmat_st (g : n77_oo_Gen) (i j : Fin 2) :
    n77_oo_gmat (n77_y1_st g) i j = (if i = j then 1 else -1) * n77_oo_gmat g i j := by
  cases g <;> fin_cases i <;> fin_cases j <;> simp [n77_y1_st, n77_oo_gmat]

lemma n77_y1_wmat_sw_apply (u : List n77_oo_Gen) (i j : Fin 2) :
    n77_oo_wmat (n77_y1_sw u) i j = (if i = j then 1 else -1) * n77_oo_wmat u i j := by
  induction u generalizing i j with
  | nil => fin_cases i <;> fin_cases j <;> simp [n77_y1_sw, n77_oo_wmat]
  | cons g u ih =>
    simp only [n77_y1_sw, List.map_cons, n77_oo_wmat, Matrix.mul_apply, Fin.sum_univ_two] at ih ⊢
    rw [ih, ih, n77_y1_gmat_st, n77_y1_gmat_st]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The matrix of `u*` is `(A −B; −C D)`. -/
lemma n77_y1_wmat_sw {u : List n77_oo_Gen} {A B C D : ℤ} (hu : n77_oo_wmat u = !![A, B; C, D]) :
    n77_oo_wmat (n77_y1_sw u) = !![A, -B; -C, D] := by
  ext i j
  rw [n77_y1_wmat_sw_apply, hu]
  fin_cases i <;> fin_cases j <;> simp

lemma n77_y1_sw_append (u v : List n77_oo_Gen) :
    n77_y1_sw (u ++ v) = n77_y1_sw u ++ n77_y1_sw v := List.map_append

/-- `ρ₀λ_{m,n;r,s} = λ_{−m,n;−r,s}ρ₀`. -/
lemma n77_y1_rho0_lam (m n r s : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_rho0 (n77_oo_lam m n r s p) = n77_oo_lam (-m) n (-r) s (n77_oo_rho0 p) := by
  obtain ⟨x, a, c⟩ := p
  simp only [n77_oo_lam, n77_oo_rho0_eq, Prod.mk.injEq, map_add, map_mul, map_intCast,
    Int.cast_neg]
  refine ⟨trivial, by ring, by ring⟩

lemma n77_y1_lam_lam (m n r s m' n' r' s' : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_lam m n r s (n77_oo_lam m' n' r' s' p) =
      n77_oo_lam (m + m') (n + n') (r + r') (s + s') p := by
  obtain ⟨x, a, c⟩ := p
  simp only [n77_oo_lam, Prod.mk.injEq]; push_cast
  exact ⟨trivial, by ring, by ring⟩

/-! ### Fine points at `c₀ = 0` -/

lemma n77_y1_Gd_Om {X A C : ℂ} (hX : X.im ≠ 0) (h : n77_oo_Gd X C) : (X, A, C) ∈ n39_Om := by
  refine ⟨mem_slitPlane_iff.2 (Or.inr hX), ?_⟩
  rintro ⟨m, n, hmn⟩
  apply h (-(m : ℤ)) n
  push_cast
  simp only at hmn
  linear_combination hmn

lemma n77_y1_Gd_refl {X C : ℂ} (h : n77_oo_Gd X C) : n77_oo_Gd (-conj X) (-conj C) := by
  intro j l e
  apply h j (-l - 1)
  have := congrArg conj e
  simp only [map_add, map_neg, map_mul, map_intCast, Complex.conj_conj, map_div₀, map_one,
    map_ofNat] at this
  push_cast
  linear_combination -this

/-- **Every word is fine at `c₀ = 0`** for `Im x ≠ 0`. -/
theorem n77_y1_wfine_zero (w : List n77_oo_Gen) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    n77_oo_wfine w (x, a, 0) := by
  refine n77_oo_wfine_of_take fun k hk ↦ ?_
  set p := n77_oo_wact (w.take k) (x, a, 0) with hp
  have hX : p.1.im ≠ 0 := n77_oo_wact_im (w.take k) (p := (x, a, 0)) hx
  have hG : n77_oo_Gd p.1 p.2.2 := n77_oo_Gd_word0 (w.take k) hx a
  have hnext : ∀ g, n77_oo_gact g p = n77_oo_wact (w.take k ++ [g]) (x, a, 0) := fun g ↦ by
    rw [n77_oo_wact_append]; rfl
  have hGn : ∀ g, n77_oo_Gd (n77_oo_gact g p).1 (n77_oo_gact g p).2.2 := fun g ↦ by
    rw [hnext]; exact n77_oo_Gd_word0 _ hx a
  have hXn : ∀ g, (n77_oo_gact g p).1.im ≠ 0 := fun g ↦ by
    rw [hnext]; exact n77_oo_wact_im _ (p := (x, a, 0)) hx
  generalize w.get ⟨k, hk⟩ = g
  obtain ⟨X, A, C⟩ := p
  cases g with
  | S =>
    refine ⟨n77_y1_Gd_Om hX hG, ?_⟩
    have h1 := n77_y1_Gd_refl (hGn .S)
    have h2 := hXn .S
    simp only [n77_oo_gact] at h1 h2
    simp only [n77_oo_RX, n77_oo_RC]
    refine n77_y1_Gd_Om ?_ h1
    rw [neg_im, Complex.conj_im, neg_neg]; exact h2
  | Si =>
    refine ⟨?_, ?_⟩
    · have h1 := hGn .Si
      have h2 := hXn .Si
      exact n77_y1_Gd_Om (A := (n77_oo_gact .Si (X, A, C)).2.1) h2 h1
    · refine n77_y1_Gd_Om (by simpa using hX) (n77_y1_Gd_refl hG)
  | T => trivial
  | Ti => trivial

end MockTheta.N77
