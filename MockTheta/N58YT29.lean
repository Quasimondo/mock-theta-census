module

public import MockTheta.N58YW
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# v37 Theorem 29 (ii): the continuation of the cocycle of a word to `D_g`

Notation of `MockTheta.N54` (`n54_y_thm29_i`): a point is `p = (x, a, c₀)`, `κ = c₀ + x/2`; the
word `ĝ = T^{n_k}·S ⋯ S·T^{n₀}` is given by `n₀` and `l = [n_k, …, n_1]`; the points where an `S`
acts are `P_j = steps t (T^{n₀}·p)` for the suffixes `n :: t` of `l`; `Ω = W(P₁)⁻¹ ⋯ W(P_k)⁻¹`
(`n54_y_Om`) and `Ω⁻¹ = W(P_k) ⋯ W(P₁)` (`n58_y_Wp`).

* `n58_y_Dg C D`: `D_g = {x : Cx + D ∉ (−∞, 0]}`;
* `n58_y_rows_slit`, `n58_y_steps_mod`: for `x ∈ D_g` every modulus `ξ_j = g_j·x` lies in
  `ℂ \ (−∞, 0]` (a real Möbius map sends non-real `x` to non-real points, and by Lemma W2 real
  `x > −D/C` to positive numbers);
* `n58_y_Wp_locMer`, `n58_y_Om_locMer`: meromorphy along the word (`QSeries.Analytic.LocMer`);
* `n58_y_det_Wp`: `det Ω⁻¹ = Π_j E(P_j)·ν(P_j)²`;
* `n58_y_dense`: the points off the pole and zero sets are dense in `D_g`;
* `n58_y_thm29_ii`: **Theorem 29 (ii)** of v37; `n58_y_thm29`: Theorem 29;
* `n58_y_cor_yq`: the Corollary of v37 §3 (`κ = x/2`).
-/

@[expose] public section

open Complex Set Filter Topology Matrix
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N37
  MockTheta.N39 MockTheta.N54 QSeries.Analytic QSeries.Modular

/-! ### The domain and the moduli -/

/-- `D_g = {x : Cx + D ∉ (−∞, 0]}` in the coordinates `(x, a, c₀)`. -/
def n58_y_Dg (C D : ℤ) : Set (ℂ × ℂ × ℂ) := {p | (C : ℂ) * p.1 + D ∈ slitPlane}

lemma n58_y_Dg_open (C D : ℤ) : IsOpen (n58_y_Dg C D) :=
  isOpen_slitPlane.preimage (by fun_prop)

lemma n58_y_upper_mem {C D : ℤ} (hC : 0 < C) {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.im) :
    p ∈ n58_y_Dg C D := by
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  have : (0 : ℝ) < C := by exact_mod_cast hC
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
  positivity

/-- For `h ∈ SL₂(ℤ)` with both rows positive at real `x` with `Cx + D > 0`, and `x ∈ D_g`: both
rows are nonzero at `x` and `h·x ∈ ℂ \ (−∞, 0]`. -/
lemma n58_y_rows_slit {C D : ℤ} {h : Matrix (Fin 2) (Fin 2) ℤ} (hdet : h.det = 1)
    (hR : ∀ x : ℝ, 0 < C * x + D → RowsPos h x) {x : ℂ}
    (hx : (C : ℂ) * x + D ∈ slitPlane) :
    (h 0 0 : ℂ) * x + h 0 1 ≠ 0 ∧ (h 1 0 : ℂ) * x + h 1 1 ≠ 0 ∧ n54_y_mob h x ∈ slitPlane := by
  rw [Matrix.det_fin_two] at hdet
  by_cases him : x.im = 0
  · have hxr : x = (x.re : ℂ) := (Complex.ext rfl (by simp [him]))
    have hpos : 0 < (C : ℝ) * x.re + D := by
      rcases mem_slitPlane_iff.1 hx with h1 | h1
      · rw [hxr] at h1; simpa using h1
      · rw [hxr] at h1; simp at h1
    obtain ⟨r0, r1⟩ := hR x.re hpos
    have e0 : (h 0 0 : ℂ) * x + h 0 1 = ((h 0 0 * x.re + h 0 1 : ℝ) : ℂ) := by
      rw [hxr]; push_cast; simp
    have e1 : (h 1 0 : ℂ) * x + h 1 1 = ((h 1 0 * x.re + h 1 1 : ℝ) : ℂ) := by
      rw [hxr]; push_cast; simp
    refine ⟨by rw [e0]; exact_mod_cast r0.ne', by rw [e1]; exact_mod_cast r1.ne', ?_⟩
    unfold n54_y_mob
    rw [e0, e1, ← ofReal_div]
    exact mem_slitPlane_iff.2 (Or.inl (by rw [ofReal_re]; positivity))
  · have hrow : ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → (u : ℂ) * x + v ≠ 0 := by
      intro u v huv h0
      have h1 := congrArg Complex.im h0
      simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im] at h1
      have hu : (u : ℝ) = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h him
      have hu' : u = 0 := by exact_mod_cast hu
      rw [hu', Int.cast_zero, zero_mul, zero_add] at h0
      rcases huv with h | h
      · exact h hu'
      · exact h (by exact_mod_cast h0)
    have h0 := hrow (h 0 0) (h 0 1) (by
      by_contra hc; push Not at hc; rw [hc.1, hc.2] at hdet; simp at hdet)
    have h1 := hrow (h 1 0) (h 1 1) (by
      by_contra hc; push Not at hc; rw [hc.1, hc.2] at hdet; simp at hdet)
    refine ⟨h0, h1, mem_slitPlane_iff.2 (Or.inr fun hm ↦ ?_)⟩
    set t := (n54_y_mob h x).re
    have ht : n54_y_mob h x = (t : ℂ) := Complex.ext rfl (by simp [hm])
    unfold n54_y_mob at ht
    rw [div_eq_iff h1] at ht
    have hi := congrArg Complex.im ht
    have hr := congrArg Complex.re ht
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, ofReal_re,
      ofReal_im, mul_re, add_re, intCast_re, sub_zero] at hi hr
    have ha : ((h 0 0 : ℝ) - t * h 1 0) * x.im = 0 := by linear_combination hi
    have ha' : (h 0 0 : ℝ) = t * h 1 0 := by
      rcases mul_eq_zero.1 ha with h | h
      · linarith
      · exact absurd h him
    have hb' : (h 0 1 : ℝ) = t * h 1 1 := by
      have : ((h 0 0 : ℝ) - t * h 1 0) * x.re + (h 0 1 - t * h 1 1) = 0 := by
        linear_combination hr
      rw [ha', sub_self, zero_mul, zero_add] at this; linarith
    have hd : ((h 0 0 * h 1 1 - h 0 1 * h 1 0 : ℤ) : ℝ) = 1 := by exact_mod_cast hdet
    push_cast at hd
    rw [ha', hb'] at hd
    linarith

lemma n58_y_det_Tpow (n : ℤ) : (Tpow n).det = 1 := by
  simp [Tpow, Matrix.det_fin_two]

/-- **The moduli along the word.** For `x ∈ D_g` and a list `t` all of whose suffixes `s` give
rows positive on `Cx + D > 0`: the modulus of `steps t (T^{n₀}·p)` is `g_t·x`,
`g_t = wordS (t ++ [n₀])`, and lies in `ℂ \ (−∞, 0]`. -/
theorem n58_y_steps_mod {C D : ℤ} (n₀ : ℤ) (t : List ℤ)
    (hR : ∀ s, s <:+ t → ∀ x : ℝ, 0 < C * x + D → RowsPos (wordS (s ++ [n₀])) x)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ n58_y_Dg C D) :
    (n54_y_steps t (n54_y_T n₀ p)).1 = n54_y_mob (wordS (t ++ [n₀])) p.1 ∧
      (n54_y_steps t (n54_y_T n₀ p)).1 ∈ slitPlane := by
  induction t with
  | nil =>
    have hm : (n54_y_steps [] (n54_y_T n₀ p)).1 = n54_y_mob (wordS ([] ++ [n₀])) p.1 := by
      simp [n54_y_steps, n54_y_T, n54_y_mob, wordS, Tpow]
    refine ⟨hm, ?_⟩
    rw [hm]
    exact (n58_y_rows_slit (by simpa [wordS] using n58_y_det_Tpow n₀)
      (hR [] List.nil_suffix) hp).2.2
  | cons m s ih =>
    obtain ⟨ihm, ihs⟩ := ih fun s' hs' ↦ hR s' (hs'.trans (List.suffix_cons m s))
    have hne : s ++ [n₀] ≠ [] := by simp
    have hdet := n54_y_det_wordS (s ++ [n₀])
    obtain ⟨h1, h2, -⟩ := n58_y_rows_slit hdet (hR s (List.suffix_cons m s)) hp
    have hm : (n54_y_steps (m :: s) (n54_y_T n₀ p)).1 =
        n54_y_mob (wordS ((m :: s) ++ [n₀])) p.1 := by
      obtain ⟨m', l', hml⟩ := List.exists_cons_of_ne_nil hne
      rw [List.cons_append, hml, wordS_cons_cons, ← hml]
      simp only [n54_y_steps]
      rw [show (n54_y_T m (n54_y_S (n54_y_steps s (n54_y_T n₀ p)))).1 =
        -1 / (n54_y_steps s (n54_y_T n₀ p)).1 + m from rfl, ihm]
      generalize wordS (s ++ [n₀]) = N at h1 h2 ⊢
      simp only [n54_y_mob, Tpow, Smat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      simp only [mul_one, mul_zero, zero_add, add_zero, one_mul, zero_mul]
      field_simp
      ring
    refine ⟨hm, ?_⟩
    rw [hm]
    exact (n58_y_rows_slit (n54_y_det_wordS _) (hR (m :: s) (List.suffix_refl _)) hp).2.2

/-! ### The points of the word -/

/-- `steps t (T^{n₀}·p)`: for a suffix `n :: t` of `l` the point `P_j` where an `S` acts. -/
def n58_y_P (n₀ : ℤ) (t : List ℤ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := n54_y_steps t (n54_y_T n₀ p)

/-- `κ_j ∈ Z` for some point `P_j` of the word (`Z = P` or `−P` type sets). -/
def n58_y_Zw (Z : Set (ℂ × ℂ × ℂ)) (l : List ℤ) (n₀ : ℤ) : Set (ℂ × ℂ × ℂ) :=
  {p | ∃ n t, n :: t <:+ l ∧ n58_y_P n₀ t p ∈ Z}

/-- `Ω⁻¹ = W(P_k) ⋯ W(P₁)` along the word. -/
def n58_y_Wp : List ℤ → ℂ × ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _ => 1
  | _ :: l, p =>
    n54_y_W (n54_y_steps l p).1 (n54_y_steps l p).2.1 (n54_y_steps l p).2.2 * n58_y_Wp l p

/-- `Π_j E(P_j)` along the word. -/
def n58_y_Ep : List ℤ → ℂ × ℂ × ℂ → ℂ
  | [], _ => 1
  | _ :: l, p =>
    n58_y_Ew (n54_y_steps l p).1 (n54_y_steps l p).2.1 (n54_y_steps l p).2.2 * n58_y_Ep l p

/-- `Π_j ν(P_j)` along the word. -/
def n58_y_Nup : List ℤ → ℂ × ℂ × ℂ → ℂ
  | [], _ => 1
  | _ :: l, p =>
    n39_nu (n54_y_steps l p).1 (n54_y_steps l p).2.1 (n54_y_steps l p).2.2 * n58_y_Nup l p

lemma n58_y_S_diffAt {q : ℂ × ℂ × ℂ} (hq : q.1 ≠ 0) : DifferentiableAt ℂ n54_y_S q := by
  unfold n54_y_S n37_Sa n37_Sc
  fun_prop (disch := exact hq)

lemma n58_y_T_diff (n : ℤ) : Differentiable ℂ (n54_y_T n) := by
  unfold n54_y_T; fun_prop

/-- The hypothesis of the word: every point where an `S` acts has modulus in the cut plane. -/
def n58_y_WGood (C D n₀ : ℤ) (l : List ℤ) : Prop :=
  ∀ n t, n :: t <:+ l → ∀ p ∈ n58_y_Dg C D, (n58_y_P n₀ t p).1 ∈ slitPlane

lemma n58_y_WGood_tail {C D n₀ n : ℤ} {l : List ℤ} (h : n58_y_WGood C D n₀ (n :: l)) :
    n58_y_WGood C D n₀ l := fun m t ht ↦ h m t (ht.trans (List.suffix_cons n l))

lemma n58_y_P_diff {C D n₀ : ℤ} (t : List ℤ) (hW : ∀ m s, m :: s <:+ t → ∀ p ∈ n58_y_Dg C D,
    (n58_y_P n₀ s p).1 ∈ slitPlane) : DifferentiableOn ℂ (n58_y_P n₀ t) (n58_y_Dg C D) := by
  induction t with
  | nil => exact (n58_y_T_diff n₀).differentiableOn
  | cons m s ih =>
    have ih' := ih fun m' s' hs ↦ hW m' s' (hs.trans (List.suffix_cons m s))
    intro p hp
    have hd := (ih' p hp).differentiableAt ((n58_y_Dg_open C D).mem_nhds hp)
    have hS := n58_y_S_diffAt (slitPlane_ne_zero (hW m s (List.suffix_refl _) p hp))
    exact (((n58_y_T_diff m) _).comp p (hS.comp p hd)).differentiableWithinAt

lemma n58_y_P_maps {C D n₀ n : ℤ} {l : List ℤ} (hW : n58_y_WGood C D n₀ (n :: l)) :
    DifferentiableOn ℂ (n58_y_P n₀ l) (n58_y_Dg C D) ∧ MapsTo (n58_y_P n₀ l) (n58_y_Dg C D) n39_S :=
  ⟨n58_y_P_diff l fun m s hs ↦ hW m s (hs.trans (List.suffix_cons n l)),
    fun p hp ↦ hW n l (List.suffix_refl _) p hp⟩

lemma n58_y_Zw_sub {Z : Set (ℂ × ℂ × ℂ)} {n₀ n : ℤ} {l : List ℤ} :
    n58_y_P n₀ l ⁻¹' Z ⊆ n58_y_Zw Z (n :: l) n₀ := fun _ hp ↦ ⟨n, l, List.suffix_refl _, hp⟩

lemma n58_y_Zw_mono {Z : Set (ℂ × ℂ × ℂ)} {n₀ n : ℤ} {l : List ℤ} :
    n58_y_Zw Z l n₀ ⊆ n58_y_Zw Z (n :: l) n₀ := fun _ ⟨m, t, ht, hp⟩ ↦
  ⟨m, t, ht.trans (List.suffix_cons n l), hp⟩

/-! ### Meromorphy along the word -/

/-- **`Ω⁻¹ = W(P_k) ⋯ W(P₁)` is meromorphic on `D_g`** with poles at most where some
`κ_j ∈ P(ξ_j)`. -/
theorem n58_y_Wp_locMer {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) (i j : Fin 3) :
    LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zp l n₀) ∅ fun p ↦ n58_y_Wp l (n54_y_T n₀ p) i j := by
  induction l generalizing i j with
  | nil => exact LocMer.const _
  | cons n l ih =>
    obtain ⟨hd, hm⟩ := n58_y_P_maps hW
    have hA : ∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zp (n :: l) n₀) ∅ fun p ↦
        n54_y_W (n58_y_P n₀ l p).1 (n58_y_P n₀ l p).2.1 (n58_y_P n₀ l p).2.2 i j := fun i j ↦
      ((n58_y_W_locMer i j).comp (n58_y_Dg_open C D) hd hm).mono n58_y_Zw_sub (by simp)
    have hB : ∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zp (n :: l) n₀) ∅ fun p ↦
        n58_y_Wp l (n54_y_T n₀ p) i j := fun i j ↦
      (ih (n58_y_WGood_tail hW) i j).mono n58_y_Zw_mono subset_rfl
    exact LocMer.matrix_mul hA hB i j

/-- **`Ω = W(P₁)⁻¹ ⋯ W(P_k)⁻¹` is meromorphic on `D_g`** with poles at most where some
`κ_j ∈ −P(ξ_j)`; the formula is used off the points where some `κ_j ∈ P(ξ_j)`. -/
theorem n58_y_Om_locMer {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) (i j : Fin 3) :
    LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zn l n₀) (n58_y_Zw n58_y_Zp l n₀)
      fun p ↦ n54_y_Om l (n54_y_T n₀ p) i j := by
  refine LocMer.of_union ?_
  induction l generalizing i j with
  | nil => exact LocMer.const _
  | cons n l ih =>
    obtain ⟨hd, hm⟩ := n58_y_P_maps hW
    have hA : ∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zn (n :: l) n₀)
        (n58_y_Zw n58_y_Zp (n :: l) n₀ ∪ n58_y_Zw n58_y_Zn (n :: l) n₀) fun p ↦
        (n54_y_W (n58_y_P n₀ l p).1 (n58_y_P n₀ l p).2.1 (n58_y_P n₀ l p).2.2)⁻¹ i j := fun i j ↦
      ((n58_y_Winv_locMer i j).comp (n58_y_Dg_open C D) hd hm).mono n58_y_Zw_sub
        (fun p hp ↦ hp.elim (fun h ↦ Or.inl (n58_y_Zw_sub h)) fun h ↦ Or.inr (n58_y_Zw_sub h))
    have hB : ∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zn (n :: l) n₀)
        (n58_y_Zw n58_y_Zp (n :: l) n₀ ∪ n58_y_Zw n58_y_Zn (n :: l) n₀) fun p ↦
        n54_y_Om l (n54_y_T n₀ p) i j := fun i j ↦
      (ih (n58_y_WGood_tail hW) i j).mono n58_y_Zw_mono
        (union_subset_union n58_y_Zw_mono n58_y_Zw_mono)
    exact LocMer.matrix_mul hB hA i j

/-! ### `Ω·Ω⁻¹ = 1` and the determinant -/

lemma n58_y_W_unit {q : ℂ × ℂ × ℂ} (hq : q ∈ n39_S) (hP : q ∉ n58_y_Zp) (hN : q ∉ n58_y_Zn) :
    IsUnit (n54_y_W q.1 q.2.1 q.2.2).det := by
  rw [n58_y_det_W hq]
  exact isUnit_iff_ne_zero.2
    (mul_ne_zero (n58_y_Ew_ne hq _ _) (pow_ne_zero 2 (n58_y_nu_ne hq hP hN)))

/-- **`Ω·Ω⁻¹ = 1`** on `D_g` off the points where some `κ_j ∈ ±P(ξ_j)`. -/
theorem n58_y_Om_Wp {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ n58_y_Dg C D) (hP : p ∉ n58_y_Zw n58_y_Zp l n₀) (hN : p ∉ n58_y_Zw n58_y_Zn l n₀) :
    n54_y_Om l (n54_y_T n₀ p) * n58_y_Wp l (n54_y_T n₀ p) = 1 := by
  induction l with
  | nil => simp [n54_y_Om, n58_y_Wp]
  | cons n l ih =>
    have hx : n54_y_steps l (n54_y_T n₀ p) ∈ n39_S := hW n l (List.suffix_refl _) p hp
    have hu := n58_y_W_unit hx (fun h ↦ hP (n58_y_Zw_sub h)) (fun h ↦ hN (n58_y_Zw_sub h))
    have ih' := ih (n58_y_WGood_tail hW) (fun h ↦ hP (n58_y_Zw_mono h))
      (fun h ↦ hN (n58_y_Zw_mono h))
    simp only [n54_y_Om, n58_y_Wp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (n54_y_W _ _ _), Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mul]
    exact ih'

/-- **`det Ω⁻¹ = Π_j E(P_j)·ν(P_j)²`** on `D_g`. -/
theorem n58_y_det_Wp {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ n58_y_Dg C D) :
    (n58_y_Wp l (n54_y_T n₀ p)).det =
      n58_y_Ep l (n54_y_T n₀ p) * n58_y_Nup l (n54_y_T n₀ p) ^ 2 := by
  induction l with
  | nil => simp [n58_y_Wp, n58_y_Ep, n58_y_Nup]
  | cons n l ih =>
    have hx : n54_y_steps l (n54_y_T n₀ p) ∈ n39_S := hW n l (List.suffix_refl _) p hp
    simp only [n58_y_Wp, n58_y_Ep, n58_y_Nup]
    rw [Matrix.det_mul, n58_y_det_W hx, ih (n58_y_WGood_tail hW)]
    ring

/-- `Π_j E(P_j)` is holomorphic on `D_g`. -/
theorem n58_y_Ep_diff {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) :
    DifferentiableOn ℂ (fun p ↦ n58_y_Ep l (n54_y_T n₀ p)) (n58_y_Dg C D) := by
  induction l with
  | nil => exact differentiableOn_const _
  | cons n l ih =>
    obtain ⟨hd, hm⟩ := n58_y_P_maps hW
    exact (n58_y_Ew_diff.comp hd hm).mul (ih (n58_y_WGood_tail hW))

/-- `Π_j E(P_j)` is nowhere zero on `D_g`. -/
theorem n58_y_Ep_ne {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ n58_y_Dg C D) : n58_y_Ep l (n54_y_T n₀ p) ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons n l ih =>
    exact mul_ne_zero (n58_y_Ew_ne (hW n l (List.suffix_refl _) p hp) _ _)
      (ih (n58_y_WGood_tail hW))

/-! ### Density of the regular points -/

lemma n58_y_P_fst (n₀ : ℤ) (t : List ℤ) (p : ℂ × ℂ × ℂ) :
    (n58_y_P n₀ t p).1 = (n58_y_P n₀ t (p.1, 0, 0)).1 := by
  induction t with
  | nil => rfl
  | cons m s ih =>
    change -1 / (n58_y_P n₀ s p).1 + m = -1 / (n58_y_P n₀ s (p.1, 0, 0)).1 + m
    rw [ih]

/-- For fixed `(x, a)`, `c₀ ↦` the `c₀`-coordinate of `P_j` is affine and injective. -/
lemma n58_y_P_affine (n₀ : ℤ) (t : List ℤ) (x a : ℂ)
    (h : ∀ m s, m :: s <:+ t → (n58_y_P n₀ s (x, a, 0)).1 ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ c, (n58_y_P n₀ t (x, a, c)).2.2 = α * c + β := by
  induction t with
  | nil => exact ⟨1, 0, one_ne_zero, fun c ↦ by simp [n58_y_P, n54_y_steps, n54_y_T]⟩
  | cons m s ih =>
    obtain ⟨α, β, hα, e⟩ := ih fun m' s' hs ↦ h m' s' (hs.trans (List.suffix_cons m s))
    have hξ := h m s (List.suffix_refl _)
    refine ⟨α / (n58_y_P n₀ s (x, a, 0)).1, (β + 1 / 2) / (n58_y_P n₀ s (x, a, 0)).1 + 1 / 2,
      div_ne_zero hα hξ, fun c ↦ ?_⟩
    have h1 : (n58_y_P n₀ s (x, a, c)).1 = (n58_y_P n₀ s (x, a, 0)).1 := by
      rw [n58_y_P_fst, n58_y_P_fst n₀ s (x, a, 0)]
    change n37_Sc (n58_y_P n₀ s (x, a, c)).1 (n58_y_P n₀ s (x, a, c)).2.2 = _
    rw [h1, e, n37_Sc]
    field_simp
    ring

lemma n58_y_PP_countable (x : ℂ) : (n34_mc_P x ∪ n58_y_nP x).Countable := by
  refine Set.Countable.union ?_ ?_
  · refine (Set.countable_range fun mn : ℕ × ℕ ↦ ((mn.1 : ℂ) + 1 / 2) * x + mn.2 + 1 / 2).mono ?_
    rintro κ ⟨m, n, rfl⟩; exact ⟨(m, n), rfl⟩
  · refine (Set.countable_range fun mn : ℕ × ℕ ↦
      -(((mn.1 : ℂ) + 1 / 2) * x + mn.2 + 1 / 2)).mono ?_
    rintro κ ⟨m, n, rfl⟩; exact ⟨(m, n), rfl⟩

/-- The `c₀` for which `P_j` has `κ_j ∈ ±P(ξ_j)` form a countable set. -/
lemma n58_y_bad_countable (n₀ : ℤ) (t : List ℤ) (x a : ℂ)
    (h : ∀ m s, m :: s <:+ t → (n58_y_P n₀ s (x, a, 0)).1 ≠ 0) :
    {c : ℂ | (n58_y_P n₀ t (x, a, c)).2.2 + (n58_y_P n₀ t (x, a, c)).1 / 2 ∈
      n34_mc_P (n58_y_P n₀ t (x, a, c)).1 ∪ n58_y_nP (n58_y_P n₀ t (x, a, c)).1}.Countable := by
  obtain ⟨α, β, hα, e⟩ := n58_y_P_affine n₀ t x a h
  have h1 : ∀ c, (n58_y_P n₀ t (x, a, c)).1 = (n58_y_P n₀ t (x, a, 0)).1 := fun c ↦
    (n58_y_P_fst n₀ t (x, a, c)).trans (n58_y_P_fst n₀ t (x, a, 0)).symm
  set ξ := (n58_y_P n₀ t (x, a, 0)).1
  have hs : {c : ℂ | (n58_y_P n₀ t (x, a, c)).2.2 + (n58_y_P n₀ t (x, a, c)).1 / 2 ∈
      n34_mc_P (n58_y_P n₀ t (x, a, c)).1 ∪ n58_y_nP (n58_y_P n₀ t (x, a, c)).1} =
      (fun c ↦ α * c + β + ξ / 2) ⁻¹' (n34_mc_P ξ ∪ n58_y_nP ξ) := by
    ext c; simp only [mem_ofPred_eq, mem_preimage, e c, h1 c]
  rw [hs]
  refine (n58_y_PP_countable ξ).preimage fun c c' hc ↦ ?_
  exact mul_left_cancel₀ hα (by linear_combination hc)

lemma n58_y_suffix_tail {n : ℤ} {t l : List ℤ} (h : n :: t <:+ l) : t <:+ l.tail := by
  cases l with
  | nil => exact absurd (List.eq_nil_of_suffix_nil h) (List.cons_ne_nil _ _)
  | cons b l =>
    rcases List.suffix_cons_iff.1 h with h | h
    · rw [List.cons.inj h |>.2]; exact List.suffix_refl _
    · exact (List.suffix_cons n t).trans h

/-- **The points of `D_g` off the pole and zero sets are dense in `D_g`**, so the meromorphic
continuations are determined by the formulas. -/
theorem n58_y_dense {C D n₀ : ℤ} (l : List ℤ) (hW : n58_y_WGood C D n₀ l) :
    n58_y_Dg C D ⊆ closure (n58_y_Dg C D \ (n58_y_Zw n58_y_Zp l n₀ ∪ n58_y_Zw n58_y_Zn l n₀)) := by
  intro p hp
  rw [mem_closure_iff_nhds]
  intro N hN
  set ι : ℂ → ℂ × ℂ × ℂ := fun c ↦ (p.1, p.2.1, c)
  have hι : Continuous ι := by fun_prop
  have hN' : ι ⁻¹' (N ∩ n58_y_Dg C D) ∈ 𝓝 p.2.2 :=
    hι.continuousAt.preimage_mem_nhds (inter_mem hN ((n58_y_Dg_open C D).mem_nhds hp))
  have hp0 : ∀ c : ℂ, ι c ∈ n58_y_Dg C D := fun c ↦ hp
  set bad : List ℤ → Set ℂ := fun t ↦ {c : ℂ | (n58_y_P n₀ t (p.1, p.2.1, c)).2.2 +
    (n58_y_P n₀ t (p.1, p.2.1, c)).1 / 2 ∈ n34_mc_P (n58_y_P n₀ t (p.1, p.2.1, c)).1 ∪
      n58_y_nP (n58_y_P n₀ t (p.1, p.2.1, c)).1}
  set B : Set ℂ := ⋃ t ∈ {t | t ∈ l.tails}, bad t
  have hB : B.Countable := (List.finite_toSet l.tails).countable.biUnion fun t ht ↦
    n58_y_bad_countable n₀ t p.1 p.2.1 fun m s hs ↦ slitPlane_ne_zero
      (hW m s (hs.trans ((List.mem_tails _ _).1 ht)) _ (hp0 0))
  obtain ⟨c, hc1, hc2⟩ := mem_closure_iff_nhds.1 (hB.dense_compl ℂ p.2.2) _ hN'
  refine ⟨ι c, hc1.1, hc1.2, fun hbad ↦ hc2 ?_⟩
  have key : ∀ n t, n :: t <:+ l → c ∈ bad t → c ∈ B := fun n t ht hc ↦
    mem_iUnion₂.2 ⟨t, (List.mem_tails _ _).2 ((List.suffix_cons n t).trans ht), hc⟩
  rcases hbad with ⟨n, t, ht, hz⟩ | ⟨n, t, ht, hz⟩
  · exact key n t ht (Or.inl hz)
  · exact key n t ht (Or.inr hz)

/-! ### Theorem 29 (ii) -/

/-- The clauses of Theorem 29 (ii) for the word `(l, n₀)` and `D_g = {Cx + D ∉ (−∞, 0]}`:
`Im x > 0` lies in `D_g`; the moduli `ξ_j = g_j·x` of the points `P_j` are in the cut plane;
`Ω⁻¹ = W(P_k) ⋯ W(P₁)` is meromorphic on `D_g` with poles at most where some `κ_j ∈ P(ξ_j)`;
`Ω = W(P₁)⁻¹ ⋯ W(P_k)⁻¹` is meromorphic on `D_g` with poles at most where some `κ_j ∈ −P(ξ_j)`
(the formula used off the points with some `κ_j ∈ P(ξ_j)`); off both sets `Ω·Ω⁻¹ = 1` and
`det Ω·Π_j E(P_j)ν(P_j)² = 1`; `det Ω⁻¹ = Π_j E(P_j)·ν(P_j)²` with `Π_j E(P_j)` holomorphic and
nowhere zero on `D_g`; the points off both sets are dense in `D_g`. -/
def n58_y_ii (C D : ℤ) (l : List ℤ) (n₀ : ℤ) : Prop :=
  (∀ p : ℂ × ℂ × ℂ, 0 < p.1.im → p ∈ n58_y_Dg C D) ∧
  (∀ n t, n :: t <:+ l → ∀ p ∈ n58_y_Dg C D,
    (n58_y_P n₀ t p).1 = n54_y_mob (wordS (t ++ [n₀])) p.1 ∧ (n58_y_P n₀ t p).1 ∈ slitPlane) ∧
  (∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zp l n₀) ∅
    fun p ↦ n58_y_Wp l (n54_y_T n₀ p) i j) ∧
  (∀ i j : Fin 3, LocMer (n58_y_Dg C D) (n58_y_Zw n58_y_Zn l n₀) (n58_y_Zw n58_y_Zp l n₀)
    fun p ↦ n54_y_Om l (n54_y_T n₀ p) i j) ∧
  (∀ p ∈ n58_y_Dg C D, p ∉ n58_y_Zw n58_y_Zp l n₀ → p ∉ n58_y_Zw n58_y_Zn l n₀ →
    n54_y_Om l (n54_y_T n₀ p) * n58_y_Wp l (n54_y_T n₀ p) = 1 ∧
    (n54_y_Om l (n54_y_T n₀ p)).det *
      (n58_y_Ep l (n54_y_T n₀ p) * n58_y_Nup l (n54_y_T n₀ p) ^ 2) = 1) ∧
  (∀ p ∈ n58_y_Dg C D, (n58_y_Wp l (n54_y_T n₀ p)).det =
    n58_y_Ep l (n54_y_T n₀ p) * n58_y_Nup l (n54_y_T n₀ p) ^ 2 ∧ n58_y_Ep l (n54_y_T n₀ p) ≠ 0) ∧
  DifferentiableOn ℂ (fun p ↦ n58_y_Ep l (n54_y_T n₀ p)) (n58_y_Dg C D) ∧
  n58_y_Dg C D ⊆ closure (n58_y_Dg C D \ (n58_y_Zw n58_y_Zp l n₀ ∪ n58_y_Zw n58_y_Zn l n₀))

/-- The word of Lemma W2 and the facts used below. -/
lemma n58_y_word (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) :
    ∃ (l : List ℤ) (n₀ : ℤ), l.head? = some ⌈(A : ℚ) / C⌉ ∧ !![A, B; C, D] = wordS (l ++ [n₀]) ∧
      (∀ m ∈ l.tail, 1 ≤ m) ∧ ∀ s, s <:+ l.tail → ∀ x : ℝ, 0 < C * x + D →
        RowsPos (wordS (s ++ [n₀])) x := by
  obtain ⟨ns, hlen, hhead, hw, hint, hrows⟩ := lemmaW2_word A B C D hdet hC
  have hne : ns ≠ [] := by rintro rfl; simp at hlen
  have hsplit := List.dropLast_append_getLast hne
  obtain ⟨a, b, l', hab⟩ : ∃ a b l', ns = a :: b :: l' := by
    match ns, hlen with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hl : ns.dropLast ≠ [] := by rw [hab]; simp
  refine ⟨ns.dropLast, ns.getLast hne, ?_, by rw [hsplit]; exact hw, ?_, fun s hs ↦ ?_⟩
  · rw [hab] at hhead ⊢; simpa using hhead
  · intro m hm
    rw [List.tail_dropLast] at hm
    exact hint m hm
  · refine hrows (s ++ [ns.getLast hne]) ((List.mem_tails _ _).2 ?_) (by simp)
    have ht : ns.tail = ns.dropLast.tail ++ [ns.getLast hne] := by
      conv_lhs => rw [← hsplit]
      exact List.tail_append_of_ne_nil hl
    rw [ht]
    obtain ⟨w, hw'⟩ := hs
    exact ⟨w, by rw [← hw', List.append_assoc]⟩

/-- Theorem 29 (ii) for a word with the properties of `n58_y_word`. -/
theorem n58_y_ii_of {C D n₀ : ℤ} {l : List ℤ} (hC : 0 < C)
    (hR : ∀ s, s <:+ l.tail → ∀ x : ℝ, 0 < C * x + D → RowsPos (wordS (s ++ [n₀])) x) :
    n58_y_ii C D l n₀ := by
  have hmod : ∀ n t, n :: t <:+ l → ∀ p ∈ n58_y_Dg C D,
      (n58_y_P n₀ t p).1 = n54_y_mob (wordS (t ++ [n₀])) p.1 ∧ (n58_y_P n₀ t p).1 ∈ slitPlane :=
    fun n t ht p hp ↦ n58_y_steps_mod n₀ t (fun s hs ↦ hR s (hs.trans (n58_y_suffix_tail ht))) hp
  have hW : n58_y_WGood C D n₀ l := fun n t ht p hp ↦ (hmod n t ht p hp).2
  refine ⟨fun p hp ↦ n58_y_upper_mem hC hp, hmod, n58_y_Wp_locMer l hW, n58_y_Om_locMer l hW,
    fun p hp hP hN ↦ ⟨n58_y_Om_Wp l hW hp hP hN, ?_⟩, fun p hp ↦ ⟨n58_y_det_Wp l hW hp,
      n58_y_Ep_ne l hW hp⟩, n58_y_Ep_diff l hW, n58_y_dense l hW⟩
  rw [← n58_y_det_Wp l hW hp, ← Matrix.det_mul, n58_y_Om_Wp l hW hp hP hN, Matrix.det_one]

/-- **Theorem 29 (ii)** of v37. Let `g = (A B; C D) ∈ SL₂(ℤ)` with `C > 0` and
`D_g = {x : Cx + D ∉ (−∞, 0]}`. For the word `g = T^{n_k}·S ⋯ S·T^{n₀}` of Lemma W2
(`l = [n_k, …, n_1]`, `n_k = ⌈A/C⌉`), with `P_j` the points where an `S` acts (`κ_j = c_j + ξ_j/2`):
`Ω_ĝ = W(P₁)⁻¹ ⋯ W(P_k)⁻¹` and `Ω_ĝ⁻¹ = W(P_k) ⋯ W(P₁)` continue to meromorphic functions of
`(x, a, c₀)` on `D_g × ℂ × ℂ`; `Ω_ĝ⁻¹` has poles at most where some `κ_j ∈ P(ξ_j)` (the poles
`(m + ½)ξ_j + n + ½` of `ν(P_j)`), `Ω_ĝ` at most where some `κ_j ∈ −P(ξ_j)` (where `ν(P_j)`
vanishes); `det Ω_ĝ = 1/Π_j E(P_j)ν(P_j)²` with `E` elementary (`n58_y_ii`).

Scope: coordinates `(x, a, c₀)` with `κ = c₀ + x/2` (as in `n54_y_thm29_i`); `W = R·𝐒_y` with
the continued `𝐒_y` of Proposition M (iii) (`n39_Sy`), so `Ω_ĝ` is literally the function of (i)
(`n54_y_Om`), and `Im x > 0` lies in `D_g`. "Meromorphic with poles at most on `Z`" is
`QSeries.Analytic.LocMer`: near every point of `D_g` a holomorphic `g`, nonzero off `Z`, makes
`g·f` holomorphic; for `Ω_ĝ` the formula (a product of matrix inverses) is used off the points with
some `κ_j ∈ P(ξ_j)`, where it is not defined, and the continuation is holomorphic there; the
points off both sets are dense, so the continuations are unique. That the sets are actual poles is
not claimed. "Elementary" is the explicit `E = det R·ρ·det 𝐒(a₁, x)/(P(a₁)P(a₁ + x))`
(`n58_y_Ew`, exponentials of rational functions of `x, a, c₀`), holomorphic and nowhere zero.
[formalises: v37 Theorem 29 (ii)] -/
theorem n58_y_thm29_ii (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) :
    ∃ (l : List ℤ) (n₀ : ℤ), l.head? = some ⌈(A : ℚ) / C⌉ ∧ !![A, B; C, D] = wordS (l ++ [n₀]) ∧
      n58_y_ii C D l n₀ := by
  obtain ⟨l, n₀, hh, hw, -, hR⟩ := n58_y_word A B C D hdet hC
  exact ⟨l, n₀, hh, hw, n58_y_ii_of hC hR⟩

/-- **Theorem 29** of v37, both parts, for the same word: (i) as in `n54_y_thm29_i` and (ii) as in
`n58_y_thm29_ii`.

Scope: (i) as in `MockTheta.N54.n54_y_thm29_i` (the identity at every point with `Im x > 0` where
it is given by the formulas, `n54_y_good`); (ii) as in `n58_y_thm29_ii` (meromorphy in the sense of
`QSeries.Analytic.LocMer` on `D_g` with the stated pole sets, `det Ω_ĝ = 1/Π_j E(P_j)ν(P_j)²`
with `E` the explicit elementary function `n58_y_Ew`, actual poles not claimed). Coordinates
`(x, a, c₀)`, `κ = c₀ + x/2`.
[formalises: v37 Theorem 29] -/
theorem n58_y_thm29 (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) :
    ∃ (l : List ℤ) (n₀ : ℤ), l.head? = some ⌈(A : ℚ) / C⌉ ∧ !![A, B; C, D] = wordS (l ++ [n₀]) ∧
      (∀ p : ℂ × ℂ × ℂ, 0 < p.1.im →
        (n54_y_steps l (n54_y_T n₀ p)).1 = n54_y_mob !![A, B; C, D] p.1 ∧
        (n54_y_good l (n54_y_T n₀ p) →
          n54_y_fr (n54_y_steps l (n54_y_T n₀ p)) =
            n54_y_Lam l (n54_y_T n₀ p) * n37_CT ^ n₀ * n54_y_fr p * n54_y_Om l (n54_y_T n₀ p))) ∧
      n58_y_ii C D l n₀ := by
  obtain ⟨l, n₀, hh, hw, -, hR⟩ := n58_y_word A B C D hdet hC
  refine ⟨l, n₀, hh, hw, fun p hp ↦ ⟨?_, fun hg ↦ ?_⟩, n58_y_ii_of hC hR⟩
  · rw [n54_y_mob_word hp, ← hw]
  · rw [n54_y_word (n54_y_im_T hp _) _ hg, n54_y_frame_T hp]
    simp only [Matrix.mul_assoc]

/-! ### The case `y = −q` (`κ = x/2`, `c₀ = 0`) -/

/-- The numerator `N_t` of `2κ_t·(c_t x + d_t)` at `κ = x/2`, as an integer linear form
`(u, v) ↦ ux + v`: `N_{[]} = x + n₀`, `N_{m :: s} = N_s + m·(row 0 of g_s)`. -/
def n58_y_N (n₀ : ℤ) : List ℤ → ℤ × ℤ
  | [] => (1, n₀)
  | m :: s => ((n58_y_N n₀ s).1 + m * wordS (s ++ [n₀]) 0 0,
      (n58_y_N n₀ s).2 + m * wordS (s ++ [n₀]) 0 1)

/-- At `c₀ = 0`: `2κ_t·(c_t x + d_t) = N_t(x)`. -/
lemma n58_y_kappa {C D : ℤ} (n₀ : ℤ) (t : List ℤ)
    (hR : ∀ s, s <:+ t → ∀ x : ℝ, 0 < C * x + D → RowsPos (wordS (s ++ [n₀])) x)
    {x a : ℂ} (hp : ((x, a, 0) : ℂ × ℂ × ℂ) ∈ n58_y_Dg C D) :
    2 * ((n58_y_P n₀ t (x, a, 0)).2.2 + (n58_y_P n₀ t (x, a, 0)).1 / 2) *
      ((wordS (t ++ [n₀]) 1 0 : ℂ) * x + wordS (t ++ [n₀]) 1 1) =
      ((n58_y_N n₀ t).1 : ℂ) * x + (n58_y_N n₀ t).2 := by
  induction t with
  | nil => simp [n58_y_P, n54_y_steps, n54_y_T, n58_y_N, wordS, Tpow]; ring
  | cons m s ih =>
    have ih' := ih fun s' hs' ↦ hR s' (hs'.trans (List.suffix_cons m s))
    obtain ⟨hm, -⟩ :=
      n58_y_steps_mod n₀ s (fun s' hs' ↦ hR s' (hs'.trans (List.suffix_cons m s))) hp
    have hdet := n54_y_det_wordS (s ++ [n₀])
    obtain ⟨h1, h2, -⟩ := n58_y_rows_slit hdet (hR s (List.suffix_cons m s)) hp
    have hne : s ++ [n₀] ≠ [] := by simp
    obtain ⟨m', l', hml⟩ := List.exists_cons_of_ne_nil hne
    have hw : wordS ((m :: s) ++ [n₀]) = Tpow m * Smat * wordS (s ++ [n₀]) := by
      rw [List.cons_append, hml, wordS_cons_cons, ← hml]
    have hrow : (Tpow m * Smat * wordS (s ++ [n₀])) 1 0 = wordS (s ++ [n₀]) 0 0 ∧
        (Tpow m * Smat * wordS (s ++ [n₀])) 1 1 = wordS (s ++ [n₀]) 0 1 := by
      simp [Tpow, Smat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hw, hrow.1, hrow.2]
    change 2 * (n37_Sc (n58_y_P n₀ s (x, a, 0)).1 (n58_y_P n₀ s (x, a, 0)).2.2 +
      (-1 / (n58_y_P n₀ s (x, a, 0)).1 + m) / 2) * _ = _
    simp only [n58_y_N]
    simp only at h1 h2
    rw [show n54_y_steps s (n54_y_T n₀ (x, a, 0)) = n58_y_P n₀ s (x, a, 0) from rfl] at hm
    simp only at hm
    unfold n54_y_mob at hm
    generalize (n58_y_P n₀ s (x, a, 0)).1 = ξ at hm ih' ⊢
    generalize (n58_y_P n₀ s (x, a, 0)).2.2 = c at ih' ⊢
    generalize wordS (s ++ [n₀]) = N at h1 h2 hm ih' ⊢
    subst hm
    have h1' : x * (N 0 0 : ℂ) + N 0 1 ≠ 0 := by rwa [mul_comm]
    have h2' : x * (N 1 0 : ℂ) + N 1 1 ≠ 0 := by rwa [mul_comm]
    have e : 2 * ((c + 1 / 2) / (((N 0 0 : ℂ) * x + N 0 1) / ((N 1 0 : ℂ) * x + N 1 1)) + 1 / 2 +
        (-1 / (((N 0 0 : ℂ) * x + N 0 1) / ((N 1 0 : ℂ) * x + N 1 1)) + m) / 2) *
        ((N 0 0 : ℂ) * x + N 0 1) = 2 * (c + ((N 0 0 : ℂ) * x + N 0 1) /
          ((N 1 0 : ℂ) * x + N 1 1) / 2) * ((N 1 0 : ℂ) * x + N 1 1) +
          m * ((N 0 0 : ℂ) * x + N 0 1) := by
      field_simp
      ring
    rw [n37_Sc]
    push_cast
    linear_combination e + ih'

/-- `N_t > 0` at real `x` with `Cx + D > 0` (the `n_j ≥ 1` of Lemma W2). -/
lemma n58_y_N_pos {C D : ℤ} (n₀ : ℤ) (t : List ℤ) (hint : ∀ m ∈ t, 1 ≤ m)
    (hR : ∀ s, s <:+ t → ∀ x : ℝ, 0 < C * x + D → RowsPos (wordS (s ++ [n₀])) x)
    {y : ℝ} (hy : 0 < C * y + D) : 0 < ((n58_y_N n₀ t).1 : ℝ) * y + (n58_y_N n₀ t).2 := by
  induction t with
  | nil =>
    have h := (hR [] List.nil_suffix y hy).1
    simpa [n58_y_N, wordS, Tpow] using h
  | cons m s ih =>
    have ih' := ih (fun m' hm' ↦ hint m' (List.mem_cons_of_mem m hm'))
      fun s' hs' ↦ hR s' (hs'.trans (List.suffix_cons m s))
    have h0 := (hR s (List.suffix_cons m s) y hy).1
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast hint m List.mem_cons_self
    simp only [n58_y_N]
    push_cast
    nlinarith

/-- An integer linear form positive on the real points of `D_g` has no zero in `D_g`. -/
lemma n58_y_lin_ne {C D : ℤ} (hC : 0 < C) {u v : ℤ}
    (hpos : ∀ y : ℝ, 0 < C * y + D → 0 < (u : ℝ) * y + v) {x : ℂ}
    (hx : (C : ℂ) * x + D ∈ slitPlane) : (u : ℂ) * x + v ≠ 0 := by
  intro h0
  have hi := congrArg Complex.im h0
  have hr := congrArg Complex.re h0
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im, add_re,
    mul_re, sub_zero, zero_re] at hi hr
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  rcases mul_eq_zero.1 hi with hu | him
  · rw [hu, zero_mul, zero_add] at hr
    have := hpos ((1 - D) / C) (by field_simp; norm_num)
    rw [hu, hr] at this; simp at this
  · have hy : 0 < (C : ℝ) * x.re + D := by
      rcases mem_slitPlane_iff.1 hx with h1 | h1
      · simpa [him] using h1
      · simp [him] at h1
    have := hpos x.re hy
    linarith

/-- At `κ = x/2` no `κ_j` lies in `−P(ξ_j)` for `x ∈ D_g`. -/
lemma n58_y_noZn {C D n₀ : ℤ} {l : List ℤ} (hC : 0 < C) (hint : ∀ m ∈ l.tail, 1 ≤ m)
    (hR : ∀ s, s <:+ l.tail → ∀ x : ℝ, 0 < C * x + D → RowsPos (wordS (s ++ [n₀])) x)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ n58_y_Dg C D) (h0 : p.2.2 = 0) : p ∉ n58_y_Zw n58_y_Zn l n₀ := by
  rintro ⟨n, t, ht, m', n', hz⟩
  have htl := n58_y_suffix_tail ht
  have hRt : ∀ s, s <:+ t → ∀ x : ℝ, 0 < C * x + D → RowsPos (wordS (s ++ [n₀])) x :=
    fun s hs ↦ hR s (hs.trans htl)
  have hint' : ∀ m ∈ t, 1 ≤ m := fun m hm ↦ hint m (htl.subset hm)
  obtain ⟨x, a, c⟩ := p
  simp only at h0
  subst h0
  have hk := n58_y_kappa n₀ t hRt hp
  obtain ⟨hm, -⟩ := n58_y_steps_mod n₀ t hRt hp
  obtain ⟨h1, h2, -⟩ := n58_y_rows_slit (n54_y_det_wordS _) (hRt t (List.suffix_refl _)) hp
  have hRtt := hRt t (List.suffix_refl _)
  have hNpos : ∀ y : ℝ, 0 < C * y + D →
      0 < ((n58_y_N n₀ t).1 : ℝ) * y + (n58_y_N n₀ t).2 := fun y hy ↦ n58_y_N_pos n₀ t hint' hRt hy
  rw [show n58_y_P n₀ t (x, a, 0) = n54_y_steps t (n54_y_T n₀ (x, a, 0)) from rfl] at hk hz
  simp only at hm hk hz h1 h2
  unfold n54_y_mob at hm
  rw [hm] at hk hz
  generalize (n54_y_steps t (n54_y_T n₀ (x, a, 0))).2.2 = c at hk hz
  generalize wordS (t ++ [n₀]) = N at hk hz h1 h2 hRtt
  have hL := n58_y_lin_ne hC (u := (n58_y_N n₀ t).1 + (2 * m' + 1) * N 0 0 + (2 * n' + 1) * N 1 0)
    (v := (n58_y_N n₀ t).2 + (2 * m' + 1) * N 0 1 + (2 * n' + 1) * N 1 1) (fun y hy ↦ by
      have e1 := hNpos y hy
      obtain ⟨r0, r1⟩ := hRtt y hy
      push_cast
      nlinarith) hp
  apply hL
  have hξr : ((N 0 0 : ℂ) * x + N 0 1) / ((N 1 0 : ℂ) * x + N 1 1) * ((N 1 0 : ℂ) * x + N 1 1) =
      (N 0 0 : ℂ) * x + N 0 1 := div_mul_cancel₀ _ h2
  simp only
  push_cast
  linear_combination (-1) * hk + 2 * ((N 1 0 : ℂ) * x + N 1 1) * hz - (2 * (m' : ℂ) + 1) * hξr

/-- **Corollary of v37 §3** (`y = −q`, `κ = x/2`, i.e. `c₀ = 0`): for `g` with `C > 0`, `Ω_ĝ` is
holomorphic in `(a, x)` on `ℂ × D_g`: no point `(x, a, 0)`, `x ∈ D_g`, lies in the pole set of
Theorem 29 (ii), so near each such point `Ω_ĝ` agrees (off the points where the formula is not
defined) with a function holomorphic in `(x, a, c₀)`.

Scope: as in `n58_y_thm29_ii`; holomorphy is stated in all three variables near each point of the
slice `c₀ = 0` (restricting to the slice gives holomorphy in `(a, x)`). Not in the results graph
(no id), so untagged. -/
theorem n58_y_cor_yq (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) :
    ∃ (l : List ℤ) (n₀ : ℤ), l.head? = some ⌈(A : ℚ) / C⌉ ∧ !![A, B; C, D] = wordS (l ++ [n₀]) ∧
      n58_y_ii C D l n₀ ∧
      (∀ p ∈ n58_y_Dg C D, p.2.2 = 0 → p ∉ n58_y_Zw n58_y_Zn l n₀) ∧
      ∀ p ∈ n58_y_Dg C D, p.2.2 = 0 → ∃ V ∈ 𝓝 p, ∃ F : ℂ × ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun q ↦ F q i j) V) ∧
        ∀ q ∈ V, q ∈ n58_y_Dg C D → q ∉ n58_y_Zw n58_y_Zp l n₀ → q ∉ n58_y_Zw n58_y_Zn l n₀ →
          F q = n54_y_Om l (n54_y_T n₀ q) := by
  obtain ⟨l, n₀, hh, hw, hint, hR⟩ := n58_y_word A B C D hdet hC
  have hii := n58_y_ii_of hC hR
  have hZ := fun p hp h0 ↦ n58_y_noZn (n₀ := n₀) hC hint hR (p := p) hp h0
  refine ⟨l, n₀, hh, hw, hii, hZ, fun p hp h0 ↦ ?_⟩
  have hloc := fun i j ↦ (hii.2.2.2.1 i j).diffAt hp (hZ p hp h0)
  choose V hV F hF hE using hloc
  refine ⟨⋂ i, ⋂ j, V i j, Filter.iInter_mem.2 fun i ↦ Filter.iInter_mem.2 fun j ↦ hV i j,
    fun q ↦ Matrix.of fun i j ↦ F i j q, fun i j ↦ (hF i j).mono
      ((iInter_subset _ i).trans (iInter_subset _ j)), fun q hq hD hP hN ↦ ?_⟩
  ext i j
  exact hE i j q (mem_iInter.1 (mem_iInter.1 hq i) j) hD hN hP

end MockTheta.N58
