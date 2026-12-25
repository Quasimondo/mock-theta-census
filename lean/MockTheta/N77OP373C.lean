module

public import MockTheta.N77OP373L
import Mathlib.Tactic

/-!
# v275 Lemma P373 (iii): covariance of the cocycle of any word in `S^{±1}, T^{±1}`

A word is a list of letters `S, S⁻¹, T, T⁻¹` in the order in which they act (`n77_oo_wact`);
its cocycle is the product `Ω_{ĝ₁}(P)·Ω_{ĝ₂}(ĝ₁P)⋯` with `Ω_S(Q) = W(Q)⁻¹`,
`Ω_{S⁻¹}(Q) = conj W(ρ₀Q)⁻¹` and `Ω_{T^{±1}} = I₃` (`n77_oo_wOm`); its matrix is
`n77_oo_wmat` (the product of the letter matrices, last letter on the left). The lattice shift
`λ_{m,n;r,s}P = (x, a + m + nx, c₀ + r + sx)` is `n77_oo_lam`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54

/-- The letters `S, S⁻¹, T, T⁻¹`. -/
inductive n77_oo_Gen
  | S
  | Si
  | T
  | Ti
  deriving DecidableEq

/-- `λ_{m,n;r,s}(x, a, c₀) = (x, a + m + nx, c₀ + r + sx)`. -/
def n77_oo_lam (m n r s : ℤ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p.1, p.2.1 + m + n * p.1, p.2.2 + r + s * p.1)

/-- The action of a letter on `(x, a, c₀)`. -/
def n77_oo_gact : n77_oo_Gen → ℂ × ℂ × ℂ → ℂ × ℂ × ℂ
  | .S, p => (-1 / p.1, n37_Sa p.1 p.2.1, n37_Sc p.1 p.2.2)
  | .Si, p => (-1 / p.1, n77_oo_Sia p.1 p.2.1, n77_oo_Sic p.1 p.2.2)
  | .T, p => (p.1 + 1, p.2.1, p.2.2)
  | .Ti, p => (p.1 - 1, p.2.1, p.2.2)

/-- The cocycle of a letter. -/
def n77_oo_gOm : n77_oo_Gen → ℂ × ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | .S, p => (n54_y_W p.1 p.2.1 p.2.2)⁻¹
  | .Si, p => n77_oo_OmSi p.1 p.2.1 p.2.2
  | .T, _ => 1
  | .Ti, _ => 1

/-- The matrix of a letter. -/
def n77_oo_gmat : n77_oo_Gen → Matrix (Fin 2) (Fin 2) ℤ
  | .S => !![0, -1; 1, 0]
  | .Si => !![0, 1; -1, 0]
  | .T => !![1, 1; 0, 1]
  | .Ti => !![1, -1; 0, 1]

/-- The action of a word (head acts first). -/
def n77_oo_wact : List n77_oo_Gen → ℂ × ℂ × ℂ → ℂ × ℂ × ℂ
  | [], p => p
  | g :: w, p => n77_oo_wact w (n77_oo_gact g p)

/-- The cocycle of a word: `Ω_{w·g}(P) = Ω_g(P)·Ω_w(g·P)`. -/
def n77_oo_wOm : List n77_oo_Gen → ℂ × ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _ => 1
  | g :: w, p => n77_oo_gOm g p * n77_oo_wOm w (n77_oo_gact g p)

/-- The matrix of a word (head = rightmost factor). -/
def n77_oo_wmat : List n77_oo_Gen → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | g :: w => n77_oo_wmat w * n77_oo_gmat g

/-- `(m, n) ↦ (Am − Bn, −Cm + Dn)`. -/
def n77_oo_lv (M : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 - M 0 1 * v.2, -(M 1 0 * v.1) + M 1 1 * v.2)

lemma n77_oo_lv_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) :
    n77_oo_lv (M * N) v = n77_oo_lv M (n77_oo_lv N v) := by
  simp only [n77_oo_lv, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

lemma n77_oo_lv_one (v : ℤ × ℤ) : n77_oo_lv 1 v = v := by
  simp [n77_oo_lv]

/-- Pointwise conditions for one letter (depending on `x, c₀` only). -/
def n77_oo_gbase : n77_oo_Gen → ℂ → ℂ → Prop
  | .S, x, c₀ => n77_oo_LGood x c₀
  | .Si, x, c₀ => n77_oo_LGood (-(starRingEnd ℂ x)) (-(starRingEnd ℂ c₀)) ∧
      n77_oo_goodP (-1 / x) (n77_oo_Sic x c₀)
  | .T, x, c₀ => n77_oo_goodP x c₀
  | .Ti, x, c₀ => n77_oo_goodP x c₀

/-- Generic points for a word: the letter conditions at every intermediate point. -/
def n77_oo_wgood : List n77_oo_Gen → ℂ × ℂ × ℂ → Prop
  | [], p => n77_oo_goodP p.1 p.2.2
  | g :: w, p => n77_oo_goodP p.1 p.2.2 ∧ n77_oo_gbase g p.1 p.2.2 ∧
      n77_oo_wgood w (n77_oo_gact g p)

lemma n77_oo_wgood_P {w : List n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_wgood w p) :
    n77_oo_goodP p.1 p.2.2 := by
  cases w with
  | nil => exact h
  | cons g w => exact h.1

/-! ### Lattice invariance of the conditions -/

lemma n77_oo_yv_int (x c₀ : ℂ) (r : ℤ) : n34_l_yv x (c₀ + r) = n34_l_yv x c₀ := by
  rw [n34_l_yv, n34_l_yv, mul_add, Complex.exp_add, mul_comm (2 * π * I) ((r : ℤ) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n77_oo_goodP_lat {x c₀ : ℂ} (h : n77_oo_goodP x c₀) (r s : ℤ) :
    n77_oo_goodP x (c₀ + r + s * x) := by
  intro k
  rw [show c₀ + r + s * x = c₀ + s * x + r by ring, n77_oo_yv_int]
  exact n77_oo_goodP_add h s k

lemma n77_oo_LGood_lat {x c₀ : ℂ} (h : n77_oo_LGood x c₀) (r s : ℤ) :
    n77_oo_LGood x (c₀ + r + s * x) := by
  have hx0 := slitPlane_ne_zero h.1
  refine ⟨h.1, fun r' s' ↦ ?_, n77_oo_goodP_lat h.2.2.1 r s, ?_⟩
  · have := h.2.1 (r + r') (s + s'); push_cast at this ⊢
    rwa [show c₀ + r + s * x + r' + s' * x = c₀ + (r + r') + (s + s') * x by ring]
  · have e : n37_Sc x (c₀ + r + s * x) = n37_Sc x c₀ + (s : ℤ) + ((-r : ℤ) : ℂ) * (-1 / x) := by
      unfold n37_Sc; push_cast; field_simp; ring
    rw [e]; exact n77_oo_goodP_lat h.2.2.2 s (-r)

lemma n77_oo_gbase_ne {g : n77_oo_Gen} {x c₀ : ℂ} (h : n77_oo_gbase g x c₀)
    (hg : g = .S ∨ g = .Si) : x ≠ 0 := by
  rcases hg with rfl | rfl
  · exact slitPlane_ne_zero h.1
  · have := slitPlane_ne_zero h.1.1
    intro h0; apply this; rw [h0]; simp

lemma n77_oo_gbase_lat {g : n77_oo_Gen} {x c₀ : ℂ} (h : n77_oo_gbase g x c₀) (r s : ℤ) :
    n77_oo_gbase g x (c₀ + r + s * x) := by
  cases g with
  | S => exact n77_oo_LGood_lat h r s
  | T => exact n77_oo_goodP_lat h r s
  | Ti => exact n77_oo_goodP_lat h r s
  | Si =>
    have hx0 := n77_oo_gbase_ne h (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · have := n77_oo_LGood_lat h.1 (-r) s
      convert this using 2
      simp only [map_add, map_mul, map_intCast, map_neg]; push_cast; ring
    · have e : n77_oo_Sic x (c₀ + r + s * x) =
          n77_oo_Sic x c₀ + ((-s : ℤ) : ℂ) + (r : ℤ) * (-1 / x) := by
        unfold n77_oo_Sic; push_cast; field_simp; ring
      rw [e]; exact n77_oo_goodP_lat h.2 (-s) r

/-! ### Pushing `λ` through a letter -/

/-- `g·(λ_{m,n;r,s}P) = λ_{m',n';r',s'}(g·P)` with `(m', n') = lv g (m, n)`. -/
lemma n77_oo_gact_lat (g : n77_oo_Gen) {p : ℂ × ℂ × ℂ} (hx : g = .S ∨ g = .Si → p.1 ≠ 0)
    (m n r s : ℤ) :
    n77_oo_gact g (n77_oo_lam m n r s p) =
      n77_oo_lam (n77_oo_lv (n77_oo_gmat g) (m, n)).1 (n77_oo_lv (n77_oo_gmat g) (m, n)).2
        (n77_oo_lv (n77_oo_gmat g) (r, s)).1 (n77_oo_lv (n77_oo_gmat g) (r, s)).2
        (n77_oo_gact g p) := by
  obtain ⟨x, a, c⟩ := p
  cases g with
  | S =>
    have hx0 := hx (Or.inl rfl)
    simp only [n77_oo_gact, n77_oo_lam, n77_oo_lv, n77_oo_gmat, n37_Sa, n37_Sc, Prod.mk.injEq]
    simp
    refine ⟨?_, ?_⟩ <;> field_simp <;> ring
  | Si =>
    have hx0 := hx (Or.inr rfl)
    simp only [n77_oo_gact, n77_oo_lam, n77_oo_lv, n77_oo_gmat, n77_oo_Sia, n77_oo_Sic,
      Prod.mk.injEq]
    simp
    refine ⟨?_, ?_⟩ <;> field_simp <;> ring
  | T =>
    simp only [n77_oo_gact, n77_oo_lam, n77_oo_lv, n77_oo_gmat, Prod.mk.injEq]
    simp
    refine ⟨?_, ?_⟩ <;> ring
  | Ti =>
    simp only [n77_oo_gact, n77_oo_lam, n77_oo_lv, n77_oo_gmat, Prod.mk.injEq]
    simp
    refine ⟨?_, ?_⟩ <;> ring

lemma n77_oo_gbase_hx {g : n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_gbase g p.1 p.2.2) :
    g = .S ∨ g = .Si → p.1 ≠ 0 := fun hg ↦ n77_oo_gbase_ne h hg

/-- The covariance of one letter's cocycle. -/
lemma n77_oo_gOm_lat {g : n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_gbase g p.1 p.2.2)
    (m n r s : ℤ) :
    n77_oo_gOm g (n77_oo_lam m n r s p) =
      (n77_oo_MP n s p.1 p.2.1 p.2.2)⁻¹ * n77_oo_gOm g p *
        n77_oo_MP (n77_oo_lv (n77_oo_gmat g) (m, n)).2 (n77_oo_lv (n77_oo_gmat g) (r, s)).2
          (n77_oo_gact g p).1 (n77_oo_gact g p).2.1 (n77_oo_gact g p).2.2 := by
  obtain ⟨x, a, c⟩ := p
  cases g with
  | S =>
    have := n77_oo_Winv_lat (a := a) h m n r s
    simpa [n77_oo_gOm, n77_oo_lam, n77_oo_gact, n77_oo_lv, n77_oo_gmat] using this
  | Si =>
    have := n77_oo_OmSi_lat (a := a) h.1 m n r s
    simpa [n77_oo_gOm, n77_oo_lam, n77_oo_gact, n77_oo_lv, n77_oo_gmat] using this
  | T =>
    have hu := n77_oo_MP_unit h n s a
    simp only [n77_oo_gOm, n77_oo_gact, n77_oo_lv, n77_oo_gmat]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [show -(0 * m) + 1 * n = n by ring, show -(0 * r) + 1 * s = s by ring,
      (n77_oo_MP_inv1 n s x a c).2.2, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu]
  | Ti =>
    have hu := n77_oo_MP_unit h n s a
    simp only [n77_oo_gOm, n77_oo_gact, n77_oo_lv, n77_oo_gmat]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    have e := (n77_oo_MP_inv1 n s (x - 1) a c).2.2
    rw [sub_add_cancel] at e
    rw [show -(0 * m) + 1 * n = n by ring, show -(0 * r) + 1 * s = s by ring,
      ← e, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu]

/-! ### Words -/

lemma n77_oo_wgood_lat {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wgood w p → ∀ m n r s : ℤ,
      n77_oo_wgood w (n77_oo_lam m n r s p) := by
  induction w with
  | nil => intro p h m n r s; exact n77_oo_goodP_lat h r s
  | cons g w ih =>
    intro p h m n r s
    refine ⟨n77_oo_goodP_lat h.1 r s, n77_oo_gbase_lat h.2.1 r s, ?_⟩
    rw [n77_oo_gact_lat g (n77_oo_gbase_hx h.2.1)]
    exact ih h.2.2 _ _ _ _

/-- `ĝ·(λ_{m,n;r,s}P) = λ_{Am−Bn, −Cm+Dn; Ar−Bs, −Cr+Ds}(ĝ·P)`. -/
theorem n77_oo_wact_lat {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wgood w p → ∀ m n r s : ℤ,
      n77_oo_wact w (n77_oo_lam m n r s p) =
        n77_oo_lam (n77_oo_lv (n77_oo_wmat w) (m, n)).1 (n77_oo_lv (n77_oo_wmat w) (m, n)).2
          (n77_oo_lv (n77_oo_wmat w) (r, s)).1 (n77_oo_lv (n77_oo_wmat w) (r, s)).2
          (n77_oo_wact w p) := by
  induction w with
  | nil => intro p _ m n r s; simp [n77_oo_wact, n77_oo_wmat, n77_oo_lv_one]
  | cons g w ih =>
    intro p h m n r s
    simp only [n77_oo_wact, n77_oo_wmat, n77_oo_lv_mul]
    rw [n77_oo_gact_lat g (n77_oo_gbase_hx h.2.1), ih h.2.2]

/-- **Covariance of a word cocycle**:
`Ω_ĝ(λ_{m,n;r,s}P) = 𝐌_{n,s}(P)⁻¹·Ω_ĝ(P)·𝐌_{−Cm+Dn, −Cr+Ds}(ĝ·P)`. -/
theorem n77_oo_wOm_lat {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wgood w p → ∀ m n r s : ℤ,
      n77_oo_wOm w (n77_oo_lam m n r s p) =
        (n77_oo_MP n s p.1 p.2.1 p.2.2)⁻¹ * n77_oo_wOm w p *
          n77_oo_MP (n77_oo_lv (n77_oo_wmat w) (m, n)).2 (n77_oo_lv (n77_oo_wmat w) (r, s)).2
            (n77_oo_wact w p).1 (n77_oo_wact w p).2.1 (n77_oo_wact w p).2.2 := by
  induction w with
  | nil =>
    intro p h m n r s
    simp only [n77_oo_wOm, n77_oo_wmat, n77_oo_wact, n77_oo_lv_one, Matrix.mul_one]
    rw [Matrix.nonsing_inv_mul _ (n77_oo_MP_unit h n s p.2.1)]
  | cons g w ih =>
    intro p h m n r s
    have hu := n77_oo_MP_unit (n77_oo_wgood_P h.2.2) (n77_oo_lv (n77_oo_gmat g) (m, n)).2
      (n77_oo_lv (n77_oo_gmat g) (r, s)).2 (n77_oo_gact g p).2.1
    simp only [n77_oo_wOm, n77_oo_wact, n77_oo_wmat, n77_oo_lv_mul]
    rw [n77_oo_gOm_lat h.2.1, n77_oo_gact_lat g (n77_oo_gbase_hx h.2.1), ih h.2.2]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu]

/-- **v275 Lemma P373 (iii).** Let `ĝ` be any word in `S, S⁻¹, T, T⁻¹` with matrix
`g = (A B; C D)` and cocycle `Ω_ĝ` (the product of `Ω_S(Q) = W(Q)⁻¹`,
`Ω_{S⁻¹}(Q) = conj W(ρ₀Q)⁻¹` and `Ω_{T^{±1}} = I₃` along the word). Then
`ĝ·(λ_{m,n;r,s}P) = λ_{Am−Bn, −Cm+Dn; Ar−Bs, −Cr+Ds}(ĝ·P)` and
`Ω_ĝ(λ_{m,n;r,s}P) = 𝐌_{n,s}(P)⁻¹·Ω_ĝ(P)·𝐌_{−Cm+Dn, −Cr+Ds}(ĝ·P)`.

Scope: words are lists of letters in the order in which they act (`n77_oo_wact`,
`n77_oo_wOm`), the matrix `n77_oo_wmat` is the product of the letter matrices; the identity is
stated pointwise, at every `P` at which every intermediate point is generic for its letter
(`n77_oo_wgood`: `n77_oo_LGood` before an `S`, the same at `ρ₀Q` before an `S⁻¹`, and
`y ∉ q^ℤ` at every point), a condition invariant under the lattice shifts and whose complement
in each `x`-slice is countable.
[formalises: v275 Lemma P373 (iii)] -/
theorem n77_oo_P373_iii (w : List n77_oo_Gen) (p : ℂ × ℂ × ℂ) (h : n77_oo_wgood w p)
    (m n r s : ℤ) :
    n77_oo_wact w (n77_oo_lam m n r s p) =
      n77_oo_lam (n77_oo_wmat w 0 0 * m - n77_oo_wmat w 0 1 * n)
        (-(n77_oo_wmat w 1 0 * m) + n77_oo_wmat w 1 1 * n)
        (n77_oo_wmat w 0 0 * r - n77_oo_wmat w 0 1 * s)
        (-(n77_oo_wmat w 1 0 * r) + n77_oo_wmat w 1 1 * s) (n77_oo_wact w p) ∧
    n77_oo_wOm w (n77_oo_lam m n r s p) =
      (n77_oo_MP n s p.1 p.2.1 p.2.2)⁻¹ * n77_oo_wOm w p *
        n77_oo_MP (-(n77_oo_wmat w 1 0 * m) + n77_oo_wmat w 1 1 * n)
          (-(n77_oo_wmat w 1 0 * r) + n77_oo_wmat w 1 1 * s)
          (n77_oo_wact w p).1 (n77_oo_wact w p).2.1 (n77_oo_wact w p).2.2 :=
  ⟨n77_oo_wact_lat h m n r s, n77_oo_wOm_lat h m n r s⟩

/-- **v275 Lemma P373**: parts (i), (ii) and (iii) (`n77_oo_P373_i`, `n77_oo_P373_ii`,
`n77_oo_P373_iii`, with their scopes).
[formalises: v275 Lemma P373] -/
theorem n77_oo_P373 :
    type_of% @n77_oo_P373_i ∧ type_of% @n77_oo_P373_ii ∧ type_of% @n77_oo_P373_iii :=
  ⟨n77_oo_P373_i, n77_oo_P373_ii, n77_oo_P373_iii⟩

end MockTheta.N77
