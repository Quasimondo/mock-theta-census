module

public import QSeries.Arithmetic.BinQuadForm
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Hecke recursion for the number of reduced binary quadratic forms

For `N ≡ 3 (mod 4)` with `3 ∤ N` and a prime `p ≠ 2, 3` we prove (`card_red_mul_sq`)

`#red(N p²) = (p + 1 − (−N / p)) #red(N) − p #red(N / p²)`,

the last term only when `p² ∣ N` (`#red D` counts all classes, primitive or not). The proof is
the classical one by sublattices of index `p`:

* `Cm p t` (`t ∈ P¹(ℤ/p)`, encoded as `Option (ZMod p)`) are representatives of the integer
  matrices of determinant `p` modulo `SL₂(ℤ)` on the right (`exists_coset`, `coset_unique`);
* the Hecke correspondence `HRel p` between pairs `(F, s)`, `F ∈ red N`, and `(G, t)`,
  `G ∈ red (N p²)`, is a bijection onto the pairs with `p² ∣ G ∘ C_t` (`V p G`); since all
  reduced forms involved have only the automorphisms `±1` (`stab_pm`), double counting gives
  `∑_G #V(G) = (p + 1) #red(N)` (`sum_card_V`);
* `#V(G) = 1` if `p` does not divide all coefficients of `G` (`card_V_of_not_dvd`),
  `1 + (−N / p)` if `G = p G'` with `p` not dividing all coefficients of `G'` (projective roots
  of `G'` mod `p`, `card_roots`, `card_V_of_dvd`), and `p + 1` if `p² ∣ G`
  (`card_V_of_dvd_sq`);
* scaling by `k` identifies `red D` with the forms in `red (D k²)` divisible by `k`
  (`card_red_dvdAll`).
-/

@[expose] public section

open Finset Matrix
open scoped MatrixGroups

namespace QSeries.Arithmetic.BQF

/-- Integer `2 × 2` matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-! ## Scaling forms -/

/-- The form `k f = [k a, k b, k c]`. -/
def smul (k : ℤ) (f : Form) : Form := (k * f.1, k * f.2.1, k * f.2.2)

/-- `k` divides all three coefficients of `f`. -/
def DvdAll (k : ℤ) (f : Form) : Prop := k ∣ f.1 ∧ k ∣ f.2.1 ∧ k ∣ f.2.2

instance (k : ℤ) (f : Form) : Decidable (DvdAll k f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The form `f / k` (coefficientwise). -/
def sdiv (k : ℤ) (f : Form) : Form := (f.1 / k, f.2.1 / k, f.2.2 / k)

lemma act_smul (k : ℤ) (f : Form) (M : Mat) : act (smul k f) M = smul k (act f M) := by
  simp only [act, val, smul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma act_scalar (f : Form) (k : ℤ) : act f (k • (1 : Mat)) = smul (k ^ 2) f := by
  simp only [act, val, smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma smul_smul (k l : ℤ) (f : Form) : smul k (smul l f) = smul (k * l) f := by
  simp only [smul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma smul_inj {k : ℤ} (hk : k ≠ 0) {f g : Form} (h : smul k f = smul k g) : f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only [smul, Prod.mk.injEq] at h ⊢
  exact ⟨mul_left_cancel₀ hk h.1, mul_left_cancel₀ hk h.2.1, mul_left_cancel₀ hk h.2.2⟩

lemma smul_sdiv {k : ℤ} {f : Form} (h : DvdAll k f) : smul k (sdiv k f) = f := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3⟩ := h
  simp only [smul, sdiv] at h1 h2 h3 ⊢
  rw [Int.mul_ediv_cancel' h1, Int.mul_ediv_cancel' h2, Int.mul_ediv_cancel' h3]

lemma dvdAll_smul (k : ℤ) (f : Form) : DvdAll k (smul k f) :=
  ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

lemma DvdAll.act {k : ℤ} {f : Form} (h : DvdAll k f) (M : Mat) : DvdAll k (act f M) := by
  rw [← smul_sdiv h, act_smul]
  exact dvdAll_smul _ _

lemma PD_smul_iff {D k : ℕ} (hk : 0 < k) {f : Form} :
    PD (D * k ^ 2) (smul k f) ↔ PD D f := by
  obtain ⟨a, b, c⟩ := f
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hk2 : (0 : ℤ) < (k : ℤ) ^ 2 := by positivity
  simp only [PD, smul]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, pos_of_mul_pos_right h2 hk'.le⟩
    have : (k : ℤ) ^ 2 * (b ^ 2 + D) = (k : ℤ) ^ 2 * (4 * a * c) := by linear_combination h1
    exact mul_left_cancel₀ hk2.ne' this
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination (k : ℤ) ^ 2 * h1, by positivity⟩

lemma IsRed_smul_iff {D k : ℕ} (hk : 0 < k) {f : Form} :
    IsRed (D * k ^ 2) (smul k f) ↔ IsRed D f := by
  obtain ⟨a, b, c⟩ := f
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hk2 : (0 : ℤ) < (k : ℤ) ^ 2 := by positivity
  simp only [IsRed, smul]
  rw [abs_mul, abs_of_pos hk']
  push_cast
  have e1 : (k * b) ^ 2 + D * k ^ 2 = 4 * (k * a) * (k * c) ↔ b ^ 2 + D = 4 * a * c := by
    constructor
    · intro h1
      have : (k : ℤ) ^ 2 * (b ^ 2 + D) = (k : ℤ) ^ 2 * (4 * a * c) := by linear_combination h1
      exact mul_left_cancel₀ hk2.ne' this
    · intro h1
      linear_combination (k : ℤ) ^ 2 * h1
  rw [e1, mul_le_mul_iff_right₀ hk', mul_le_mul_iff_right₀ hk', mul_right_inj' hk'.ne',
    mul_right_inj' hk'.ne']
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun h ↦ ?_⟩
  · have := h4 h
    nlinarith
  · exact mul_nonneg hk'.le (h4 h)

/-- Scaling by `k` is a bijection from the reduced forms of discriminant `−D` onto the reduced
forms of discriminant `−D k²` all of whose coefficients are divisible by `k`. -/
theorem card_red_dvdAll {D k : ℕ} (hD : 0 < D) (hk : 0 < k) :
    #((red (D * k ^ 2)).filter (DvdAll k)) = #(red D) := by
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hDk : 0 < D * k ^ 2 := by positivity
  have : (red (D * k ^ 2)).filter (DvdAll k) =
      (red D).map ⟨smul k, fun f g h ↦ smul_inj hk' h⟩ := by
    ext G
    simp only [mem_filter, mem_map, mem_red hDk, mem_red hD]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨sdiv k G, ?_, smul_sdiv h2⟩
      rw [← IsRed_smul_iff hk, smul_sdiv h2]
      exact h1
    · rintro ⟨F, hF, rfl⟩
      exact ⟨(IsRed_smul_iff hk).2 hF, dvdAll_smul _ _⟩
  rw [this, card_map]


/-! ## Coset representatives for the matrices of determinant `p` -/

variable {p : ℕ}

/-- The representatives `[[1, 0], [s, p]]` (`s ∈ ℤ/p`) and `[[p, 0], [0, 1]]` (`none`) of the
integer matrices of determinant `p` modulo right multiplication by `SL₂(ℤ)`. -/
def Cm (p : ℕ) : Option (ZMod p) → Mat
  | none => !![(p : ℤ), 0; 0, 1]
  | some s => !![1, 0; ((s.val : ℕ) : ℤ), (p : ℤ)]

lemma det_Cm (p : ℕ) (t : Option (ZMod p)) : (Cm p t).det = p := by
  cases t <;> simp [Cm, Matrix.det_fin_two_of]

lemma act_Cm_none (f : Form) :
    act f (Cm p none) = (f.1 * p ^ 2, f.2.1 * p, f.2.2) := by
  simp only [act, val, Cm]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
    cons_val_one, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma act_Cm_some (f : Form) (s : ZMod p) :
    act f (Cm p (some s)) = (val f 1 (s.val : ℤ), (f.2.1 + 2 * f.2.2 * (s.val : ℤ)) * p,
      f.2.2 * p ^ 2) := by
  simp only [act, val, Cm]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
    cons_val_one, Prod.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

lemma coset_of_eq {M δ : Mat} (t : Option (ZMod p)) (hp : (p : ℤ) ≠ 0) (hM : M.det = p)
    (h : M = Cm p t * δ) : ∃ γ : SL(2, ℤ), M = Cm p t * γ := by
  have hd : δ.det = 1 := by
    rw [h, det_mul, det_Cm] at hM
    exact mul_left_cancel₀ hp (by rw [hM, mul_one])
  exact ⟨⟨δ, hd⟩, h⟩

lemma zmod_dvd {x : ℤ} (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 h

lemma zmod_val_cast [NeZero p] (s : ZMod p) : (((s.val : ℕ) : ℤ) : ZMod p) = s := by
  simp

/-- Every integer matrix of determinant `p` is `Cm p t * γ` with `γ ∈ SL₂(ℤ)`. -/
theorem exists_coset [hp : Fact p.Prime] (M : Mat) (hM : M.det = p) :
    ∃ t : Option (ZMod p), ∃ γ : SL(2, ℤ), M = Cm p t * γ := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hdet : ((M 0 0 : ℤ) : ZMod p) * (M 1 1 : ℤ) - (M 0 1 : ℤ) * (M 1 0 : ℤ) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hM
    rw [Matrix.det_fin_two] at this
    push_cast at this
    rw [this, ZMod.natCast_self]
  by_cases h0 : ((M 0 0 : ℤ) : ZMod p) = 0
  · by_cases h1 : ((M 0 1 : ℤ) : ZMod p) = 0
    · refine ⟨none, coset_of_eq none hp0 hM (δ := !![M 0 0 / p, M 0 1 / p; M 1 0, M 1 1]) ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Cm, Matrix.mul_apply, Int.mul_ediv_cancel' (zmod_dvd h0),
          Int.mul_ediv_cancel' (zmod_dvd h1)]
    · set s : ZMod p := (M 1 1 : ZMod p) / (M 0 1 : ZMod p) with hs
      have h10 : ((M 1 0 : ℤ) : ZMod p) = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.1 hdet).resolve_left h1
      have e1 : ((M 1 0 - (s.val : ℤ) * M 0 0 : ℤ) : ZMod p) = 0 := by
        simp [h10, h0]
      have e2 : ((M 1 1 - (s.val : ℤ) * M 0 1 : ℤ) : ZMod p) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, hs]; field_simp; ring
      refine ⟨some s, coset_of_eq (some s) hp0 hM
        (δ := !![M 0 0, M 0 1; (M 1 0 - (s.val : ℤ) * M 0 0) / p,
          (M 1 1 - (s.val : ℤ) * M 0 1) / p]) ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Cm, Matrix.mul_apply, Int.mul_ediv_cancel' (zmod_dvd e1),
          Int.mul_ediv_cancel' (zmod_dvd e2), -ZMod.natCast_val]
  · set s : ZMod p := (M 1 0 : ZMod p) / (M 0 0 : ZMod p) with hs
    have e1 : ((M 1 0 - (s.val : ℤ) * M 0 0 : ℤ) : ZMod p) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hs]; field_simp; ring
    have e2 : ((M 1 1 - (s.val : ℤ) * M 0 1 : ℤ) : ZMod p) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, hs]; field_simp; linear_combination hdet
    refine ⟨some s, coset_of_eq (some s) hp0 hM
      (δ := !![M 0 0, M 0 1; (M 1 0 - (s.val : ℤ) * M 0 0) / p,
        (M 1 1 - (s.val : ℤ) * M 0 1) / p]) ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cm, Matrix.mul_apply, Int.mul_ediv_cancel' (zmod_dvd e1),
        Int.mul_ediv_cancel' (zmod_dvd e2), -ZMod.natCast_val]

/-- The index `t` in `M = Cm p t * γ` is unique. -/
theorem coset_unique [hp : Fact p.Prime] {t t' : Option (ZMod p)} {δ δ' : SL(2, ℤ)}
    (h : Cm p t * (δ : Mat) = Cm p t' * (δ' : Mat)) : t = t' := by
  have e : ∀ i j, (Cm p t * (δ : Mat)) i j = (Cm p t' * (δ' : Mat)) i j := by
    intro i j; rw [h]
  have d1 := congrArg (Int.cast : ℤ → ZMod p) (SL_det δ)
  have d2 := congrArg (Int.cast : ℤ → ZMod p) (SL_det δ')
  push_cast at d1 d2
  have e00 := congrArg (Int.cast : ℤ → ZMod p) (e 0 0)
  have e01 := congrArg (Int.cast : ℤ → ZMod p) (e 0 1)
  have e10 := congrArg (Int.cast : ℤ → ZMod p) (e 1 0)
  have e11 := congrArg (Int.cast : ℤ → ZMod p) (e 1 1)
  cases t with
  | none =>
    cases t' with
    | none => rfl
    | some s' =>
      have e00 : (p : ℤ) * δ 0 0 = δ' 0 0 := by simpa [Cm, Matrix.mul_apply] using e 0 0
      have e01 : (p : ℤ) * δ 0 1 = δ' 0 1 := by simpa [Cm, Matrix.mul_apply] using e 0 1
      rw [← e00, ← e01] at d2
      simp at d2
  | some s =>
    cases t' with
    | none =>
      have e00 : δ 0 0 = p * δ' 0 0 := by simpa [Cm, Matrix.mul_apply] using e 0 0
      have e01 : δ 0 1 = p * δ' 0 1 := by simpa [Cm, Matrix.mul_apply] using e 0 1
      rw [e00, e01] at d1
      simp at d1
    | some s' =>
      have e00 : δ 0 0 = δ' 0 0 := by simpa [Cm, Matrix.mul_apply] using e 0 0
      have e01 : δ 0 1 = δ' 0 1 := by simpa [Cm, Matrix.mul_apply] using e 0 1
      have e10 : ((s.val : ℕ) : ℤ) * δ 0 0 + p * δ 1 0 =
          ((s'.val : ℕ) : ℤ) * δ' 0 0 + p * δ' 1 0 := by
        simpa [Cm, Matrix.mul_apply, -ZMod.natCast_val] using e 1 0
      have e11 : ((s.val : ℕ) : ℤ) * δ 0 1 + p * δ 1 1 =
          ((s'.val : ℕ) : ℤ) * δ' 0 1 + p * δ' 1 1 := by
        simpa [Cm, Matrix.mul_apply, -ZMod.natCast_val] using e 1 1
      have f10 := congrArg (Int.cast : ℤ → ZMod p) e10
      have f11 := congrArg (Int.cast : ℤ → ZMod p) e11
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero] at f10 f11
      congr 1
      rw [e00, e01] at d1
      rw [e00] at f10
      rw [e01] at f11
      have : s - s' = (s - s') * (δ' 0 0 * δ 1 1 - δ' 0 1 * δ 1 0) := by rw [d1, mul_one]
      linear_combination this + δ 1 1 * f10 - δ 1 0 * f11

/-! ## Matrices with `A B = p` -/

/-- If `A B = det A` with `det A ≠ 0`, then `B = adj A`. -/
lemma eq_adj {A B : Mat} (hA : A.det ≠ 0) (h : A * B = A.det • (1 : Mat)) :
    B = A.adjugate := by
  have e : A.adjugate * (A * B) = A.det • B := by
    rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul]
  rw [h, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  have := congrFun (congrFun e i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact (mul_left_cancel₀ hA this).symm

/-- If `A B = p = det A`, then also `B A = p`. -/
lemma comm_p {A B : Mat} (hp : (p : ℤ) ≠ 0) (hA : A.det = p) (h : A * B = (p : ℤ) • (1 : Mat)) :
    B * A = (p : ℤ) • (1 : Mat) := by
  rw [← hA] at h ⊢
  rw [eq_adj (by rw [hA]; exact hp) h, adjugate_mul]

/-- If `A (C_t δ) = A (C_{t'} δ') = p = det A`, then `t = t'`. -/
lemma idx_eq [hp : Fact p.Prime] {A : Mat} (hA : A.det = p) {t t' : Option (ZMod p)}
    {δ δ' : SL(2, ℤ)} (h : A * (Cm p t * (δ : Mat)) = (p : ℤ) • (1 : Mat))
    (h' : A * (Cm p t' * (δ' : Mat)) = (p : ℤ) • (1 : Mat)) : t = t' := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← hA] at h h'
  have := (eq_adj (by rw [hA]; exact hp0) h).trans (eq_adj (by rw [hA]; exact hp0) h').symm
  exact coset_unique this

lemma central {ε : SL(2, ℤ)} (hε : ε = 1 ∨ ε = -1) (M : Mat) :
    (ε : Mat) * M = M * (ε : Mat) := by
  rcases hε with rfl | rfl <;> simp

lemma mul_coe_inv (γ : SL(2, ℤ)) : (γ : Mat) * ((γ⁻¹ : SL(2, ℤ)) : Mat) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma det_Cm_mul (t : Option (ZMod p)) (γ : SL(2, ℤ)) : (Cm p t * (γ : Mat)).det = p := by
  rw [det_mul, det_Cm, Matrix.SpecialLinearGroup.det_coe, mul_one]


lemma mul_inv_mul (A : Mat) (γ γ' : SL(2, ℤ)) :
    A * (γ : Mat) * ((γ⁻¹ * γ' : SL(2, ℤ)) : Mat) = A * (γ' : Mat) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A, mul_coe_inv,
    Matrix.mul_one]

lemma coe_eq_mul_inv_mul (γ γ' : SL(2, ℤ)) :
    (γ' : Mat) = (γ : Mat) * ((γ⁻¹ * γ' : SL(2, ℤ)) : Mat) := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]

/-- Moving a sign `ε = ±1` across `Cm p t`. -/
lemma sign_move {ε : SL(2, ℤ)} (hε : ε = 1 ∨ ε = -1) (A : Mat) (γ δ : SL(2, ℤ))
    (t : Option (ZMod p)) :
    A * (γ : Mat) * (Cm p t * ((ε * δ : SL(2, ℤ)) : Mat)) =
      A * ((γ : Mat) * (ε : Mat)) * (Cm p t * (δ : Mat)) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc (Cm p t), ← central hε]
  simp only [Matrix.mul_assoc]

/-! ## The Hecke correspondence -/

/-- `(F, s)` and `(G, t)` correspond under the Hecke correspondence of index `p`:
`G = F ∘ (C_s γ)` and `C_s γ C_t δ = p` for some `γ, δ ∈ SL₂(ℤ)`. -/
def HRel (p : ℕ) (x y : Form × Option (ZMod p)) : Prop :=
  ∃ γ δ : SL(2, ℤ), y.1 = act x.1 (Cm p x.2 * (γ : Mat)) ∧
    Cm p x.2 * (γ : Mat) * (Cm p y.2 * (δ : Mat)) = (p : ℤ) • (1 : Mat)

lemma PD_act_Cm {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) (t : Option (ZMod p))
    (hp : p ≠ 0) : PD (D * p ^ 2) (act f (Cm p t)) := by
  have := PD_act hD hf (Cm p t) (by rw [det_Cm]; exact_mod_cast hp)
  rwa [det_Cm, Int.natAbs_natCast] at this

/-- If `D ≡ 3 (mod 4)` and `3 ∤ D`, every reduced form of discriminant `−D` has only the
automorphisms `±1`. -/
lemma stab_pm {D : ℕ} (hD4 : D % 4 = 3) (hD3 : D % 3 ≠ 0) {f : Form} (hf : IsRed D f)
    (γ : SL(2, ℤ)) (h : act f γ = f) : γ = 1 ∨ γ = -1 := by
  have hD : 0 < D := by omega
  have h1 := hf.1
  refine red_stab hD hf ?_ ?_ γ h
  · intro hb
    rw [hb] at h1
    have : (D : ℤ) = 4 * (f.1 * f.2.2) := by linear_combination h1
    generalize f.1 * f.2.2 = m at this
    omega
  · rintro ⟨hb, hc⟩
    rw [hb, ← hc] at h1
    have : (D : ℤ) = 3 * (f.1 * f.1) := by linear_combination h1
    generalize f.1 * f.1 = m at this
    omega

/-- The correspondence read backwards: `G ∘ (C_t δ) = p² F` and `C_t δ C_s γ = p`. -/
lemma hrel_back [hp : Fact p.Prime] {F G : Form} {s t : Option (ZMod p)}
    (h : HRel p (F, s) (G, t)) : ∃ γ δ : SL(2, ℤ),
      act G (Cm p t * (δ : Mat)) = smul ((p : ℤ) ^ 2) F ∧
      Cm p t * (δ : Mat) * (Cm p s * (γ : Mat)) = (p : ℤ) • (1 : Mat) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨γ, δ, e1, e2⟩ := h
  simp only at e1 e2
  refine ⟨γ, δ, ?_, comm_p hp0 (det_Cm_mul s γ) e2⟩
  rw [e1, act_mul, e2, act_scalar]

/-- If `(F, s)` corresponds to `(G, t)`, then `p² ∣ G ∘ C_t`. -/
lemma hrel_dvd [Fact p.Prime] {F G : Form} {s t : Option (ZMod p)}
    (h : HRel p (F, s) (G, t)) : DvdAll ((p : ℤ) ^ 2) (act G (Cm p t)) := by
  obtain ⟨γ, δ, e1, -⟩ := hrel_back h
  have : act G (Cm p t) = act (act G (Cm p t * (δ : Mat))) ((δ⁻¹ : SL(2, ℤ)) : Mat) := by
    rw [act_mul, Matrix.mul_assoc, mul_coe_inv, Matrix.mul_one]
  rw [this, e1, act_smul]
  exact dvdAll_smul _ _

/-- Every `(F, s)` with `F ∈ red N` corresponds to some `(G, t)` with `G ∈ red (N p²)`. -/
lemma hrel_fwd_exists [hp : Fact p.Prime] {N : ℕ} (hN : 0 < N) {F : Form} (hF : IsRed N F)
    (s : Option (ZMod p)) : ∃ y ∈ red (N * p ^ 2) ×ˢ (univ : Finset (Option (ZMod p))),
      HRel p (F, s) y := by
  have hp0 := hp.out.ne_zero
  have hNp : 0 < N * p ^ 2 := by have := hp.out.pos; positivity
  obtain ⟨hG, γ, hγ⟩ := rd_spec hNp (PD_act_Cm hN (hF.PD hN) s hp0)
  obtain ⟨t, δ, hδ⟩ := exists_coset (p := p) (((γ⁻¹ : SL(2, ℤ)) : Mat) * (Cm p s).adjugate)
    (by rw [det_mul, det_adjugate, Matrix.SpecialLinearGroup.det_coe, det_Cm]; simp)
  refine ⟨(rd (N * p ^ 2) (act F (Cm p s)), t), ?_, γ, δ, ?_, ?_⟩
  · simp only [mem_product, mem_univ, and_true]
    exact (mem_red hNp _).2 hG
  · simp only
    rw [hγ, act_mul]
  · simp only
    rw [← hδ, Matrix.mul_assoc, ← Matrix.mul_assoc (γ : Mat), mul_coe_inv, Matrix.one_mul,
      mul_adjugate, det_Cm]

/-- `(F, s)` corresponds to at most one `(G, t)` with `G` reduced. -/
lemma hrel_fwd_unique [Fact p.Prime] {N : ℕ} (hD4 : (N * p ^ 2) % 4 = 3)
    (hD3 : (N * p ^ 2) % 3 ≠ 0) {F : Form} {s : Option (ZMod p)}
    {y y' : Form × Option (ZMod p)} (hy : IsRed (N * p ^ 2) y.1) (hy' : IsRed (N * p ^ 2) y'.1)
    (h : HRel p (F, s) y) (h' : HRel p (F, s) y') : y = y' := by
  obtain ⟨G, t⟩ := y
  obtain ⟨G', t'⟩ := y'
  obtain ⟨γ, δ, e1, e2⟩ := h
  obtain ⟨γ', δ', e1', e2'⟩ := h'
  simp only at e1 e2 e1' e2' hy hy'
  have hNp : 0 < N * p ^ 2 := by omega
  have hGG : act G ((γ⁻¹ * γ' : SL(2, ℤ)) : Mat) = G' := by
    rw [e1, e1', act_mul, mul_inv_mul]
  have hG'eq : G' = G := by
    rw [← hGG]
    exact red_unique hNp hy _ (by rw [hGG]; exact hy')
  have hε := stab_pm hD4 hD3 hy _ (hGG.trans hG'eq)
  have e3 := sign_move hε (Cm p s) γ δ' t'
  rw [← coe_eq_mul_inv_mul, e2'] at e3
  exact Prod.ext hG'eq.symm (idx_eq (det_Cm_mul s γ) e2 e3)

/-- Every `(G, t)` with `G ∈ red (N p²)` and `p² ∣ G ∘ C_t` corresponds to some `(F, s)`
with `F ∈ red N`. -/
lemma hrel_bwd_exists [hp : Fact p.Prime] {N : ℕ} (hN : 0 < N) {G : Form}
    (hG : IsRed (N * p ^ 2) G) {t : Option (ZMod p)}
    (hV : DvdAll ((p : ℤ) ^ 2) (act G (Cm p t))) :
    ∃ x ∈ red N ×ˢ (univ : Finset (Option (ZMod p))), HRel p x (G, t) := by
  have hp0 := hp.out.ne_zero
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hNp : 0 < N * p ^ 2 := by have := hp.out.pos; positivity
  obtain ⟨H0, hH⟩ : ∃ H0, smul ((p : ℤ) ^ 2) H0 = act G (Cm p t) := ⟨_, smul_sdiv hV⟩
  have hPD : PD N H0 := by
    have h1 := PD_act_Cm hNp (hG.PD hNp) t hp0
    rw [← hH, show N * p ^ 2 * p ^ 2 = N * (p ^ 2) ^ 2 by ring] at h1
    exact (PD_smul_iff (k := p ^ 2) (by positivity)).1 (by rw [Nat.cast_pow]; exact h1)
  obtain ⟨hF, δ, hδ⟩ := rd_spec hN hPD
  obtain ⟨s, γ, hγ⟩ := exists_coset (p := p) (((δ⁻¹ : SL(2, ℤ)) : Mat) * (Cm p t).adjugate)
    (by rw [det_mul, det_adjugate, Matrix.SpecialLinearGroup.det_coe, det_Cm]; simp)
  have hAB : Cm p t * (δ : Mat) * (Cm p s * (γ : Mat)) = (p : ℤ) • (1 : Mat) := by
    rw [← hγ, Matrix.mul_assoc, ← Matrix.mul_assoc (δ : Mat), mul_coe_inv, Matrix.one_mul,
      mul_adjugate, det_Cm]
  refine ⟨(rd N H0, s), ?_, γ, δ, ?_, comm_p hpZ (det_Cm_mul t δ) hAB⟩
  · simp only [mem_product, mem_univ, and_true]
    exact (mem_red hN _).2 hF
  · simp only
    apply smul_inj (k := (p : ℤ) ^ 2) (by positivity)
    calc smul ((p : ℤ) ^ 2) G = act G ((p : ℤ) • (1 : Mat)) := (act_scalar G p).symm
      _ = act (act (act G (Cm p t)) (δ : Mat)) (Cm p s * (γ : Mat)) := by
        rw [act_mul, act_mul, ← Matrix.mul_assoc, hAB]
      _ = smul ((p : ℤ) ^ 2) (act (rd N H0) (Cm p s * (γ : Mat))) := by
        rw [hδ, ← act_smul, ← act_smul, hH]

/-- `(G, t)` corresponds to at most one `(F, s)` with `F` reduced. -/
lemma hrel_bwd_unique [Fact p.Prime] {N : ℕ} (hD4 : N % 4 = 3) (hD3 : N % 3 ≠ 0) {G : Form}
    {t : Option (ZMod p)} {x x' : Form × Option (ZMod p)} (hx : IsRed N x.1)
    (hx' : IsRed N x'.1) (h : HRel p x (G, t)) (h' : HRel p x' (G, t)) : x = x' := by
  obtain ⟨F, s⟩ := x
  obtain ⟨F', s'⟩ := x'
  obtain ⟨γ, δ, e1, e2⟩ := hrel_back h
  obtain ⟨γ', δ', e1', e2'⟩ := hrel_back h'
  simp only at hx hx'
  have hN : 0 < N := by omega
  have hFF : act F ((δ⁻¹ * δ' : SL(2, ℤ)) : Mat) = F' := by
    apply smul_inj (k := (p : ℤ) ^ 2) (by have := (Fact.out : p.Prime).ne_zero; positivity)
    rw [← act_smul, ← e1, ← e1', act_mul, mul_inv_mul]
  have hF'eq : F' = F := by
    rw [← hFF]
    exact red_unique hN hx _ (by rw [hFF]; exact hx')
  have hε := stab_pm hD4 hD3 hx _ (hFF.trans hF'eq)
  have e3 := sign_move hε (Cm p t) δ γ' s'
  rw [← coe_eq_mul_inv_mul, e2'] at e3
  exact Prod.ext hF'eq.symm (idx_eq (det_Cm_mul t δ) e2 e3)


/-- The indices `t` such that `p²` divides all coefficients of `G ∘ C_t`. -/
def V (p : ℕ) [NeZero p] (G : Form) : Finset (Option (ZMod p)) :=
  univ.filter fun t ↦ DvdAll ((p : ℤ) ^ 2) (act G (Cm p t))

lemma mod_mul_sq [hp : Fact p.Prime] {N : ℕ} (hN4 : N % 4 = 3) (hN3 : N % 3 ≠ 0)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) : (N * p ^ 2) % 4 = 3 ∧ (N * p ^ 2) % 3 ≠ 0 := by
  have h2 : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have h3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  constructor
  · rw [Nat.mul_mod, Nat.pow_mod]
    rcases h4 with h | h <;> simp [h, hN4]
  · rw [Nat.mul_mod, Nat.pow_mod]
    rcases h3' with h | h <;> have := Nat.mod_lt N (show 3 > 0 by norm_num) <;>
      interval_cases hN : N % 3 <;> simp_all

/-- **Double counting along the Hecke correspondence**:
`∑_{G ∈ red(N p²)} #V(G) = (p + 1) #red(N)`. -/
theorem sum_card_V [hp : Fact p.Prime] {N : ℕ} (hN4 : N % 4 = 3) (hN3 : N % 3 ≠ 0)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∑ G ∈ red (N * p ^ 2), #(V p G) = (p + 1) * #(red N) := by
  classical
  obtain ⟨hD4, hD3⟩ := mod_mul_sq hN4 hN3 hp2 hp3
  have hN : 0 < N := by omega
  have hNp : 0 < N * p ^ 2 := by omega
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (HRel p)
    (s := red N ×ˢ (univ : Finset (Option (ZMod p))))
    (t := red (N * p ^ 2) ×ˢ (univ : Finset (Option (ZMod p))))
  have hL : ∀ x ∈ red N ×ˢ (univ : Finset (Option (ZMod p))),
      #(bipartiteAbove (HRel p) (red (N * p ^ 2) ×ˢ univ) x) = 1 := by
    rintro ⟨F, s⟩ hx
    simp only [mem_product, mem_univ, and_true, mem_red hN] at hx
    obtain ⟨y, hy, hr⟩ := hrel_fwd_exists hN hx s
    rw [card_eq_one]
    refine ⟨y, ?_⟩
    ext z
    simp only [bipartiteAbove, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz, hz'⟩
      simp only [mem_product, mem_univ, and_true, mem_red hNp] at hz hy
      exact hrel_fwd_unique hD4 hD3 hz hy hz' hr
    · rintro rfl
      exact ⟨hy, hr⟩
  have hR : ∀ y ∈ red (N * p ^ 2) ×ˢ (univ : Finset (Option (ZMod p))),
      #(bipartiteBelow (HRel p) (red N ×ˢ univ) y) =
        if DvdAll ((p : ℤ) ^ 2) (act y.1 (Cm p y.2)) then 1 else 0 := by
    rintro ⟨G, t⟩ hy
    simp only [mem_product, mem_univ, and_true, mem_red hNp] at hy
    split_ifs with hV
    · obtain ⟨x, hx, hr⟩ := hrel_bwd_exists hN hy hV
      rw [card_eq_one]
      refine ⟨x, ?_⟩
      ext z
      simp only [bipartiteBelow, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hz, hz'⟩
        simp only [mem_product, mem_univ, and_true, mem_red hN] at hz hx
        exact hrel_bwd_unique hN4 hN3 hz hx hz' hr
      · rintro rfl
        exact ⟨hx, hr⟩
    · rw [card_eq_zero, bipartiteBelow, filter_eq_empty_iff]
      rintro ⟨F, s⟩ - hr
      exact hV (hrel_dvd hr)
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_const, card_product, smul_eq_mul, mul_one,
    sum_product] at key
  simp only [V, card_filter]
  rw [← key, card_univ, Fintype.card_option, ZMod.card, mul_comm]


/-! ## The number of indices `#V(G)` -/

lemma two_ne_zero_zmod [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  have h2 : p ∣ 2 := by exact_mod_cast this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)

lemma not_dvd_four [hp : Fact p.Prime] (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 4 := by
  intro h
  have h' : ((4 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 4 p).2 h
  have h2 := two_ne_zero_zmod hp2
  apply h2
  have : (2 : ZMod p) * 2 = 0 := by push_cast at h'; linear_combination h'
  simpa using this

lemma sq_dvd_of_mul [hp : Fact p.Prime] {x y : ℤ} (hx : ¬ (p : ℤ) ∣ x)
    (h : (p : ℤ) ^ 2 ∣ x * y) : (p : ℤ) ^ 2 ∣ y := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hc : IsCoprime ((p : ℤ) ^ 2) x := ((Prime.coprime_iff_not_dvd hpZ).2 hx).pow_left
  exact hc.dvd_of_dvd_mul_left h

lemma not_dvd_four_mul [hp : Fact p.Prime] (hp2 : p ≠ 2) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    ¬ (p : ℤ) ∣ 4 * x := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  intro h
  rcases hpZ.dvd_or_dvd h with h | h
  · exact not_dvd_four hp2 h
  · exact hx h

lemma mem_V_none [hp : Fact p.Prime] (G : Form) :
    none ∈ V p G ↔ (p : ℤ) ∣ G.2.1 ∧ (p : ℤ) ^ 2 ∣ G.2.2 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : (p : ℤ) ^ 2 ∣ G.2.1 * p ↔ (p : ℤ) ∣ G.2.1 := by
    rw [pow_two]; exact mul_dvd_mul_iff_right hp0
  simp only [V, mem_filter, mem_univ, true_and]
  simp only [DvdAll, act_Cm_none, e, dvd_mul_left, true_and]

lemma mem_V_some [Fact p.Prime] (G : Form) (s : ZMod p) :
    some s ∈ V p G ↔ (p : ℤ) ^ 2 ∣ val G 1 (s.val : ℤ) ∧
      (p : ℤ) ∣ G.2.1 + 2 * G.2.2 * (s.val : ℤ) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℤ) ^ 2 ∣ (G.2.1 + 2 * G.2.2 * (s.val : ℤ)) * p ↔
      (p : ℤ) ∣ G.2.1 + 2 * G.2.2 * (s.val : ℤ) := by
    rw [pow_two]; exact mul_dvd_mul_iff_right hp0
  simp only [V, mem_filter, mem_univ, true_and]
  simp only [DvdAll, act_Cm_some, e, dvd_mul_left, and_true]

/-- If `p` does not divide all coefficients of `G` (of discriminant `−N p²`), exactly one index
`t` has `p² ∣ G ∘ C_t`. -/
theorem card_V_of_not_dvd [hp : Fact p.Prime] (hp2 : p ≠ 2) {N : ℕ} {G : Form}
    (hG : G.2.1 ^ 2 + ((N * p ^ 2 : ℕ) : ℤ) = 4 * G.1 * G.2.2) (hd : ¬ DvdAll p G) :
    #(V p G) = 1 := by
  obtain ⟨a, b, c⟩ := G
  simp only at hG
  push_cast at hG
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hpp : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
  rw [card_eq_one]
  by_cases hc : (p : ℤ) ∣ c
  · have hb : (p : ℤ) ∣ b := by
      apply hpZ.dvd_of_dvd_pow (n := 2)
      have : b ^ 2 = 4 * a * c - N * p ^ 2 := by linear_combination hG
      rw [this]
      exact dvd_sub (hc.mul_left _) ((hpp.mul_left _))
    have ha : ¬ (p : ℤ) ∣ a := fun ha ↦ hd ⟨ha, hb, hc⟩
    refine ⟨none, ?_⟩
    ext t
    cases t with
    | none =>
      simp only [mem_singleton, iff_true, mem_V_none]
      refine ⟨hb, sq_dvd_of_mul (not_dvd_four_mul hp2 ha) ?_⟩
      have : 4 * a * c = b ^ 2 + N * p ^ 2 := by linear_combination -hG
      rw [this]
      exact dvd_add (pow_dvd_pow_of_dvd hb 2) (dvd_mul_left _ _)
    | some s =>
      simp only [mem_singleton, reduceCtorEq, iff_false, mem_V_some, not_and]
      intro h1 _
      apply ha
      have h1' := hpp.trans h1
      simp only [val] at h1'
      have : a = (a * 1 ^ 2 + b * 1 * (s.val : ℤ) + c * (s.val : ℤ) ^ 2) - b * (s.val : ℤ) -
          c * (s.val : ℤ) ^ 2 := by ring
      rw [this]
      exact dvd_sub (dvd_sub h1' (hb.mul_right _)) (hc.mul_right _)
  · have hc' : (c : ZMod p) ≠ 0 := fun h ↦ hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h)
    have h2 := two_ne_zero_zmod hp2
    refine ⟨some (-(b : ZMod p) / (2 * c)), ?_⟩
    ext t
    cases t with
    | none =>
      simp only [mem_singleton, reduceCtorEq, iff_false, mem_V_none, not_and]
      exact fun _ h ↦ hc (hpp.trans h)
    | some s =>
      simp only [mem_singleton, Option.some.injEq, mem_V_some]
      constructor
      · rintro ⟨-, h2'⟩
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h2'
        push_cast at this
        rw [ZMod.natCast_zmod_val] at this
        field_simp
        linear_combination this
      · rintro rfl
        have e2 : (p : ℤ) ∣ b + 2 * c * ((-(b : ZMod p) / (2 * c)).val : ℤ) := by
          apply zmod_dvd
          push_cast
          rw [ZMod.natCast_zmod_val]
          field_simp
          ring
        refine ⟨sq_dvd_of_mul (not_dvd_four_mul hp2 hc) ?_, e2⟩
        have : 4 * c * val (a, b, c) 1 ((-(b : ZMod p) / (2 * c)).val : ℤ) =
            (b + 2 * c * ((-(b : ZMod p) / (2 * c)).val : ℤ)) ^ 2 + N * p ^ 2 := by
          simp only [val]
          linear_combination (-1 : ℤ) * hG
        rw [this]
        exact dvd_add (pow_dvd_pow_of_dvd e2 2) (dvd_mul_left _ _)

/-- Number of projective roots of a nonzero binary quadratic form over `ℤ/p`. -/
theorem card_roots [hp : Fact p.Prime] (hp2 : p ≠ 2) {a b c : ZMod p}
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ((((if c = 0 then 1 else 0) + #(univ.filter fun s : ZMod p ↦ a + b * s + c * s ^ 2 = 0) :
      ℕ)) : ℤ) = 1 + quadraticChar (ZMod p) (b ^ 2 - 4 * a * c) := by
  have h2 := two_ne_zero_zmod hp2
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by tauto
      simp [ha]
    · have : (univ.filter fun s : ZMod p ↦ a + b * s + 0 * s ^ 2 = 0) = {-a / b} := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_singleton, zero_mul, add_zero]
        constructor
        · intro h; field_simp; linear_combination h
        · rintro rfl; field_simp; ring
      rw [this, ite_eq_left rfl, card_singleton, mul_zero, sub_zero, quadraticChar_sq_one' hb]
      norm_num
  · rw [ite_eq_right hc, zero_add]
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hsq := quadraticChar_card_sqrts hchar (b ^ 2 - 4 * a * c)
    rw [Set.toFinset_ofPred] at hsq
    rw [add_comm (1 : ℤ), ← hsq]
    congr 1
    have h2c : (2 : ZMod p) * c ≠ 0 := mul_ne_zero h2 hc
    apply card_nbij' (fun s ↦ 2 * c * s + b) (fun u ↦ (u - b) / (2 * c))
    · intro s hs
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      linear_combination 4 * c * hs
    · intro u hu
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      apply mul_left_cancel₀ (mul_ne_zero h2c h2c)
      field_simp
      linear_combination hu
    · intro s _
      simp only
      field_simp
      ring
    · intro u _
      simp only
      field_simp
      ring


/-- If `p` divides all coefficients of `G = p G'` (of discriminant `−N p²`) but `p²` does not,
the indices `t` with `p² ∣ G ∘ C_t` are the projective roots of `G'` modulo `p`: there are
`1 + (−N / p)` of them. -/
theorem card_V_of_dvd [hp : Fact p.Prime] (hp2 : p ≠ 2) {N : ℕ} {G : Form}
    (hG : G.2.1 ^ 2 + ((N * p ^ 2 : ℕ) : ℤ) = 4 * G.1 * G.2.2) (hd : DvdAll p G)
    (hd2 : ¬ DvdAll ((p : ℤ) ^ 2) G) :
    (#(V p G) : ℤ) = 1 + legendreSym p (-(N : ℤ)) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ G', smul p G' = G := ⟨_, smul_sdiv hd⟩
  simp only [smul] at hG
  push_cast at hG
  have hG' : b ^ 2 + N = 4 * a * c := by
    have : (p : ℤ) ^ 2 * (b ^ 2 + N) = (p : ℤ) ^ 2 * (4 * a * c) := by linear_combination hG
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
  have e : ∀ x : ℤ, (p : ℤ) ^ 2 ∣ p * x ↔ (p : ℤ) ∣ x := fun x ↦ by
    rw [pow_two]; exact mul_dvd_mul_iff_left hp0
  have hz : ∀ x : ℤ, (p : ℤ) ∣ x ↔ (x : ZMod p) = 0 := fun x ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd x p).symm
  have hne : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 ∨ (c : ZMod p) ≠ 0 := by
    by_contra hn
    simp only [ne_eq, not_or, not_not, ← hz] at hn
    apply hd2
    simp only [DvdAll, smul, pow_two]
    exact ⟨mul_dvd_mul_left _ hn.1, mul_dvd_mul_left _ hn.2.1, mul_dvd_mul_left _ hn.2.2⟩
  have hnone : DvdAll ((p : ℤ) ^ 2) (act (smul p (a, b, c)) (Cm p none)) ↔ (c : ZMod p) = 0 := by
    rw [act_smul, act_Cm_none]
    simp only [DvdAll, smul, e, ← hz]
    simp only [pow_two, dvd_mul_left, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(dvd_mul_right _ _).mul_left _, h⟩⟩
  have hsome : ∀ s : ZMod p, DvdAll ((p : ℤ) ^ 2) (act (smul p (a, b, c)) (Cm p (some s))) ↔
      (a : ZMod p) + b * s + c * s ^ 2 = 0 := by
    intro s
    rw [act_smul, act_Cm_some]
    simp only [DvdAll, smul, e]
    have h1 : (p : ℤ) ∣ (b + 2 * c * (s.val : ℤ)) * p := dvd_mul_left _ _
    have h2 : (p : ℤ) ∣ c * p ^ 2 := (dvd_pow_self _ two_ne_zero).mul_left _
    simp only [h1, h2, and_true, hz, val]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring_nf
  rw [V, card_filter, Fintype.sum_option]
  simp only [hnone, hsome]
  rw [← card_filter]
  rw [card_roots hp2 hne]
  unfold legendreSym
  congr 2
  push_cast
  have h' := congrArg (Int.cast : ℤ → ZMod p) hG'
  push_cast at h'
  linear_combination h'

/-- If `p²` divides all coefficients of `G`, every index `t` has `p² ∣ G ∘ C_t`. -/
theorem card_V_of_dvd_sq [Fact p.Prime] {G : Form} (hd : DvdAll ((p : ℤ) ^ 2) G) :
    #(V p G) = p + 1 := by
  rw [V, filter_true_of_mem (fun t _ ↦ hd.act _), card_univ, Fintype.card_option, ZMod.card]


/-! ## The recursion -/

/-- A form of discriminant `−N p²` divisible by `p²` exists only if `p² ∣ N`. -/
lemma dvd_of_dvdAll_sq {N : ℕ} {G : Form} (hp0 : p ≠ 0)
    (hG : G.2.1 ^ 2 + ((N * p ^ 2 : ℕ) : ℤ) = 4 * G.1 * G.2.2)
    (hd : DvdAll ((p : ℤ) ^ 2) G) : p ^ 2 ∣ N := by
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ G', smul ((p : ℤ) ^ 2) G' = G := ⟨_, smul_sdiv hd⟩
  simp only [smul] at hG
  push_cast at hG
  have e : (N : ℤ) = (p : ℤ) ^ 2 * (4 * a * c - b ^ 2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hpZ)
    linear_combination hG
  have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := ⟨_, by push_cast; exact e⟩
  exact_mod_cast this

/-- **Hecke recursion for the number of reduced forms**: for `N ≡ 3 (mod 4)`, `3 ∤ N` and a
prime `p ≥ 5`, `#red(N p²) = (p + 1 − (−N / p)) #red(N) − p #red(N / p²)`, the last term only
when `p² ∣ N`. -/
theorem card_red_mul_sq {N p : ℕ} [Fact p.Prime] (hN4 : N % 4 = 3) (hN3 : N % 3 ≠ 0)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ((red (N * p ^ 2)).card : ℤ) = ((p : ℤ) + 1 - legendreSym p (-(N : ℤ))) * (red N).card -
      (if p ^ 2 ∣ N then (p : ℤ) * (red (N / p ^ 2)).card else 0) := by
  have hp : p.Prime := Fact.out
  have hN : 0 < N := by omega
  have hNp : 0 < N * p ^ 2 := by have := hp.pos; positivity
  have hsum := sum_card_V hN4 hN3 hp2 hp3
  have hsumZ : ∑ G ∈ red (N * p ^ 2), (#(V p G) : ℤ) = (p + 1) * #(red N) := by
    exact_mod_cast hsum
  have hterm : ∀ G ∈ red (N * p ^ 2), (#(V p G) : ℤ) =
      1 + (if DvdAll p G then legendreSym p (-(N : ℤ)) else 0) +
        (if DvdAll ((p : ℤ) ^ 2) G then (p : ℤ) - legendreSym p (-(N : ℤ)) else 0) := by
    intro G hG
    have hG' := ((mem_red hNp G).1 hG).1
    by_cases h2 : DvdAll ((p : ℤ) ^ 2) G
    · have hpp : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ two_ne_zero
      have h1 : DvdAll p G := ⟨hpp.trans h2.1, hpp.trans h2.2.1, hpp.trans h2.2.2⟩
      rw [ite_eq_left h1, ite_eq_left h2, card_V_of_dvd_sq h2]
      push_cast
      ring
    · rw [ite_eq_right h2]
      by_cases h1 : DvdAll p G
      · rw [ite_eq_left h1, card_V_of_dvd hp2 hG' h1 h2]
        ring
      · rw [ite_eq_right h1, card_V_of_not_dvd hp2 hG' h1]
        simp
  rw [sum_congr rfl hterm] at hsumZ
  simp only [sum_add_distrib, sum_ite, sum_const, nsmul_eq_mul, smul_zero,
    add_zero, mul_one] at hsumZ
  rw [card_red_dvdAll hN hp.pos] at hsumZ
  have hχ0 : p ^ 2 ∣ N → legendreSym p (-(N : ℤ)) = 0 := fun h ↦ by
    rw [legendreSym.eq_zero_iff]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
    exact dvd_neg.2 (Int.natCast_dvd_natCast.2 ((dvd_pow_self p two_ne_zero).trans h))
  split_ifs with hdvd
  · obtain ⟨M, hM⟩ := hdvd
    have hM0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h, mul_zero] at hM; omega
      · exact h
    have hK : #((red (N * p ^ 2)).filter (DvdAll ((p : ℤ) ^ 2))) = #(red M) := by
      have := card_red_dvdAll (D := M) (k := p ^ 2) hM0 (by have := hp.pos; positivity)
      rw [show M * (p ^ 2) ^ 2 = N * p ^ 2 by rw [hM]; ring, Nat.cast_pow] at this
      exact this
    rw [hK] at hsumZ
    have hMd : N / p ^ 2 = M := by
      rw [hM, Nat.mul_div_cancel_left M (by have := hp.pos; positivity)]
    rw [hMd]
    rw [hχ0 ⟨M, hM⟩] at hsumZ ⊢
    linear_combination hsumZ
  · have hK : (red (N * p ^ 2)).filter (DvdAll ((p : ℤ) ^ 2)) = ∅ :=
      filter_eq_empty_iff.2 fun G hG hd ↦
        hdvd (dvd_of_dvdAll_sq hp.ne_zero ((mem_red hNp G).1 hG).1 hd)
    rw [hK, card_empty] at hsumZ
    linear_combination hsumZ

end QSeries.Arithmetic.BQF
