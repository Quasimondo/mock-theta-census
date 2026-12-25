module

public import MockTheta.N77OP306Y
import Mathlib.Tactic

/-!
# v275 Theorem 306: the action of a word and the lattice shift between two words

For a word `ĝ` with matrix `g = (A B; C D)` and `Im x ≠ 0`:
`ĝ·(x, a, c₀) = (g·x, ½ + (a − ½)/(Cx + D), (c₀ + x/2)/(Cx + D) + U/2 + (V/2 − ½)·g·x)` with
integers `U ≡ AB`, `V ≡ CD (mod 2)` (`n77_oo_wact_form`). Hence two words with the same matrix
satisfy `ŵ₁·P = τ₁^{r₀}τ_x^{s₀}(ŵ₂·P)` for unique `(r₀, s₀) ∈ ℤ²` (`n77_oo_wrel`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54

/-- The point `(g·x, ½ + (a − ½)/(Cx + D), (c₀ + x/2)/(Cx + D) + U/2 + (V/2 − ½)·g·x)`. -/
def n77_oo_form (A B C D U V : ℤ) (x a c : ℂ) : ℂ × ℂ × ℂ :=
  ((A * x + B) / (C * x + D), 1 / 2 + (a - 1 / 2) / (C * x + D),
    (c + x / 2) / (C * x + D) + U / 2 + (V / 2 - 1 / 2) * ((A * x + B) / (C * x + D)))

lemma n77_oo_im_ne_zero {x : ℂ} (hx : x.im ≠ 0) : x ≠ 0 := by
  rintro rfl; simp at hx

lemma n77_oo_den_ne {A B C D : ℤ} (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im ≠ 0) :
    (C : ℂ) * x + D ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · subst h1
    have h2 := congrArg Complex.re h
    simp at h2
    subst h2; simp at hdet
  · exact hx h1

lemma n77_oo_im_neg_inv {x : ℂ} (hx : x.im ≠ 0) : (-1 / x).im ≠ 0 := by
  have h0 := n77_oo_im_ne_zero hx
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_ne_zero hx (by simpa using h0)

lemma n77_oo_gact_im (g : n77_oo_Gen) {p : ℂ × ℂ × ℂ} (hp : p.1.im ≠ 0) :
    (n77_oo_gact g p).1.im ≠ 0 := by
  cases g <;> simp only [n77_oo_gact]
  · exact n77_oo_im_neg_inv hp
  · exact n77_oo_im_neg_inv hp
  · simpa using hp
  · simpa using hp

lemma n77_oo_wact_im (w : List n77_oo_Gen) :
    ∀ {p : ℂ × ℂ × ℂ}, p.1.im ≠ 0 → (n77_oo_wact w p).1.im ≠ 0 := by
  induction w with
  | nil => intro p hp; exact hp
  | cons g w ih => intro p hp; exact ih (n77_oo_gact_im g hp)

lemma n77_oo_gmat_det (g : n77_oo_Gen) : (n77_oo_gmat g).det = 1 := by
  cases g <;> simp [n77_oo_gmat, Matrix.det_fin_two]

lemma n77_oo_wmat_det (w : List n77_oo_Gen) : (n77_oo_wmat w).det = 1 := by
  induction w with
  | nil => simp [n77_oo_wmat]
  | cons g w ih => simp [n77_oo_wmat, Matrix.det_mul, ih, n77_oo_gmat_det]

lemma n77_oo_form_S (A B C D U V : ℤ) (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im ≠ 0)
    (a c : ℂ) :
    n77_oo_form A B C D U V (-1 / x) (n37_Sa x a) (n37_Sc x c) =
      n77_oo_form B (-A) D (-C) U V x a c := by
  have hx0 := n77_oo_im_ne_zero hx
  have hd := n77_oo_den_ne (A := B) (B := -A) (C := D) (D := -C) (by linarith) hx
  push_cast at hd
  have hd' : (C : ℂ) * (-1 / x) + D = (D * x + -C) / x := by field_simp; ring
  simp only [n77_oo_form, n37_Sa, n37_Sc, hd']
  push_cast
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring

lemma n77_oo_form_Si (A B C D U V : ℤ) (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im ≠ 0)
    (a c : ℂ) :
    n77_oo_form A B C D U V (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c) =
      n77_oo_form (-B) A (-D) C U V x a c := by
  have hx0 := n77_oo_im_ne_zero hx
  have hd := n77_oo_den_ne (A := -B) (B := A) (C := -D) (D := C) (by linarith) hx
  push_cast at hd
  have hd2 : (D : ℂ) * x + -C ≠ 0 := by
    intro h; apply hd; linear_combination -h
  have hd' : (C : ℂ) * (-1 / x) + D = -(-(D : ℂ) * x + C) / x := by field_simp; ring
  simp only [n77_oo_form, n77_oo_Sia, n77_oo_Sic, hd']
  push_cast
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring

lemma n77_oo_form_T (A B C D U V : ℤ) (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im ≠ 0)
    (a c : ℂ) :
    n77_oo_form A B C D U V (x + 1) a c =
      n77_oo_form A (A + B) C (C + D) (U + A) (V - C) x a c := by
  have hd := n77_oo_den_ne (A := A) (B := A + B) (C := C) (D := C + D) (by linarith) hx
  push_cast at hd
  have hdc : ((A : ℂ) * D - B * C) = 1 := by exact_mod_cast hdet
  have e1 : (C : ℂ) * (x + 1) + D = C * x + (C + D) := by ring
  have e2 : (A : ℂ) * (x + 1) + B = A * x + (A + B) := by ring
  simp only [n77_oo_form, e1, e2]
  push_cast
  have key : ((C : ℂ) * x + (C + D))⁻¹ =
      A - C * ((A * x + (A + B)) * ((C : ℂ) * x + (C + D))⁻¹) := by
    field_simp; linear_combination -hdc
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [div_eq_mul_inv]
  linear_combination (1 / 2 : ℂ) * key

lemma n77_oo_form_Ti (A B C D U V : ℤ) (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im ≠ 0)
    (a c : ℂ) :
    n77_oo_form A B C D U V (x - 1) a c =
      n77_oo_form A (B - A) C (D - C) (U - A) (V + C) x a c := by
  have hd := n77_oo_den_ne (A := A) (B := B - A) (C := C) (D := D - C) (by linarith) hx
  push_cast at hd
  have hdc : ((A : ℂ) * D - B * C) = 1 := by exact_mod_cast hdet
  have e1 : (C : ℂ) * (x - 1) + D = C * x + (D - C) := by ring
  have e2 : (A : ℂ) * (x - 1) + B = A * x + (B - A) := by ring
  simp only [n77_oo_form, e1, e2]
  push_cast
  have key : ((C : ℂ) * x + (D - C))⁻¹ =
      A - C * ((A * x + (B - A)) * ((C : ℂ) * x + (D - C))⁻¹) := by
    field_simp; linear_combination -hdc
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [div_eq_mul_inv]
  linear_combination (-1 / 2 : ℂ) * key

lemma n77_oo_even_pred (n : ℤ) : Even (n * (n - 1)) := by
  have := Int.even_mul_succ_self (n - 1)
  rwa [sub_add_cancel, mul_comm] at this

/-- **The action of a word**: `ĝ·(x, a, c₀) = (g·x, ½ + (a − ½)/(Cx + D),
(c₀ + x/2)/(Cx + D) + U/2 + (V/2 − ½)·g·x)` for `Im x ≠ 0`, with `U ≡ AB`, `V ≡ CD (mod 2)`. -/
theorem n77_oo_wact_form (w : List n77_oo_Gen) :
    ∃ U V : ℤ, Even (U - n77_oo_wmat w 0 0 * n77_oo_wmat w 0 1) ∧
      Even (V - n77_oo_wmat w 1 0 * n77_oo_wmat w 1 1) ∧
      ∀ x a c : ℂ, x.im ≠ 0 → n77_oo_wact w (x, a, c) =
        n77_oo_form (n77_oo_wmat w 0 0) (n77_oo_wmat w 0 1) (n77_oo_wmat w 1 0)
          (n77_oo_wmat w 1 1) U V x a c := by
  induction w with
  | nil =>
    refine ⟨0, 0, by simp [n77_oo_wmat], by simp [n77_oo_wmat], fun x a c _ ↦ ?_⟩
    simp only [n77_oo_wact, n77_oo_wmat, n77_oo_form]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  | cons g w ih =>
    obtain ⟨U, V, hU, hV, hf⟩ := ih
    have hdet := n77_oo_wmat_det w
    rw [Matrix.det_fin_two] at hdet
    set A := n77_oo_wmat w 0 0
    set B := n77_oo_wmat w 0 1
    set C := n77_oo_wmat w 1 0
    set D := n77_oo_wmat w 1 1
    have hM : ∀ g', n77_oo_wmat (g' :: w) = n77_oo_wmat w * n77_oo_gmat g' := fun _ ↦ rfl
    cases g with
    | S =>
      refine ⟨U, V, ?_, ?_, fun x a c hx ↦ ?_⟩
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hU.add (even_two_mul (A * B)) using 1; ring
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hV.add (even_two_mul (C * D)) using 1; ring
      · simp only [n77_oo_wact, n77_oo_gact]
        rw [hf _ _ _ (n77_oo_im_neg_inv hx), n77_oo_form_S A B C D U V hdet hx]
        simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp; rfl
    | Si =>
      refine ⟨U, V, ?_, ?_, fun x a c hx ↦ ?_⟩
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hU.add (even_two_mul (A * B)) using 1; ring
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hV.add (even_two_mul (C * D)) using 1; ring
      · simp only [n77_oo_wact, n77_oo_gact]
        rw [hf _ _ _ (n77_oo_im_neg_inv hx), n77_oo_form_Si A B C D U V hdet hx]
        simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp; rfl
    | T =>
      refine ⟨U + A, V - C, ?_, ?_, fun x a c hx ↦ ?_⟩
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hU.sub (n77_oo_even_pred A) using 1; ring
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hV.sub (Int.even_mul_succ_self C) using 1; ring
      · simp only [n77_oo_wact, n77_oo_gact]
        rw [hf _ _ _ (by simpa using hx), n77_oo_form_T A B C D U V hdet hx]
        simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp; rfl
    | Ti =>
      refine ⟨U - A, V + C, ?_, ?_, fun x a c hx ↦ ?_⟩
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hU.add (n77_oo_even_pred A) using 1; ring
      · simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        convert hV.add (Int.even_mul_succ_self C) using 1; ring
      · simp only [n77_oo_wact, n77_oo_gact]
        rw [hf _ _ _ (by simpa using hx), n77_oo_form_Ti A B C D U V hdet hx]
        simp only [hM, n77_oo_gmat, Matrix.mul_apply, Fin.sum_univ_two]; simp
        congr 1 <;> ring

lemma n77_oo_lam_uniq {r s r' s' : ℤ} {q : ℂ × ℂ × ℂ} (hq : q.1.im ≠ 0)
    (h : n77_oo_lam 0 0 r s q = n77_oo_lam 0 0 r' s' q) : r = r' ∧ s = s' := by
  have h2 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.2) h
  simp only [n77_oo_lam] at h2
  have hs : s = s' := by
    have h3 := congrArg Complex.im h2
    simp at h3
    rcases h3 with h3 | h3
    · exact_mod_cast h3
    · exact absurd h3 hq
  subst hs
  refine ⟨?_, rfl⟩
  have h4 : (r : ℂ) = r' := by linear_combination h2
  exact_mod_cast h4

/-- **The lattice shift between two words with the same matrix**: `ŵ₁·P = τ₁^{r₀}τ_x^{s₀}(ŵ₂·P)`
for all `P` with `Im x ≠ 0`, for a unique `(r₀, s₀) ∈ ℤ²`. -/
theorem n77_oo_wrel {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂) :
    ∃! rs : ℤ × ℤ, ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w₁ p = n77_oo_lam 0 0 rs.1 rs.2 (n77_oo_wact w₂ p) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, hf₁⟩ := n77_oo_wact_form w₁
  obtain ⟨U₂, V₂, hU₂, hV₂, hf₂⟩ := n77_oo_wact_form w₂
  rw [hw] at hU₁ hV₁ hf₁
  obtain ⟨r, hr⟩ := (hU₁.sub hU₂ : Even _)
  obtain ⟨s, hs⟩ := (hV₁.sub hV₂ : Even _)
  have hr' : U₁ = U₂ + 2 * r := by linarith
  have hs' : V₁ = V₂ + 2 * s := by linarith
  refine ⟨(r, s), fun p hp ↦ ?_, fun rs h ↦ ?_⟩
  · obtain ⟨x, a, c⟩ := p
    rw [hf₁ x a c hp, hf₂ x a c hp]
    simp only [n77_oo_form, n77_oo_lam, hr', hs']
    push_cast
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · have hp : ((I, (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ).1.im ≠ 0 := by simp
    have e1 := h _ hp
    have e2 : n77_oo_wact w₁ (I, 0, 0) = n77_oo_lam 0 0 r s (n77_oo_wact w₂ (I, 0, 0)) := by
      rw [hf₁ _ _ _ hp, hf₂ _ _ _ hp]
      simp only [n77_oo_form, n77_oo_lam, hr', hs']
      push_cast
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
    rw [e1] at e2
    obtain ⟨h1, h2⟩ := n77_oo_lam_uniq (n77_oo_wact_im w₂ hp) e2
    exact Prod.ext h1 h2

end MockTheta.N77
