module

public import MockTheta.N77OP142A
import Mathlib.Tactic

/-!
# v275 Corollary 142: comparison with the v33 `Γ₀(2)` cocycle

For `g = (A B; C D) ∈ Γ₀(2)`, `C > 0`, a word `ĝ` of `g` and the v33 cocycle `Ω_g^{v33}`
(`n54_f_OmW` along the word of Theorem 24): at `c₀ = 0` (`y = −q`),
`Ω_ĝ(x, a, 0) = Ω_g^{v33}(x, a)·𝐌_{C/2, s_g}(P_g)`, `P_g = (g·x, a/(Cx+D), 0)`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54
  MockTheta.N58 QSeries.Analytic QSeries.Modular

/-- `P_g = (g·x, a/(Cx+D), 0)`. -/
def n77_oo_Pg (A B C D : ℤ) (x a : ℂ) : ℂ × ℂ × ℂ :=
  ((A * x + B) / (C * x + D), a / (C * x + D), 0)

lemma n77_oo_lam_lam2 (r s m n r' s' : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_lam 0 0 r s (n77_oo_lam m n r' s' p) = n77_oo_lam m n (r + r') (s + s') p := by
  obtain ⟨x, a, c⟩ := p
  simp only [n77_oo_lam, Prod.mk.injEq]; push_cast
  exact ⟨trivial, by ring, by ring⟩

lemma n77_oo_lam_uniq2 {m n r s r' s' : ℤ} {q : ℂ × ℂ × ℂ} (hq : q.1.im ≠ 0)
    (h : n77_oo_lam m n r s q = n77_oo_lam m n r' s' q) : r = r' ∧ s = s' := by
  have h1 : n77_oo_lam 0 0 r s q = n77_oo_lam 0 0 r' s' q := by
    obtain ⟨x, a, c⟩ := q
    simp only [n77_oo_lam, Prod.mk.injEq] at h ⊢
    exact ⟨trivial, by simp, h.2.2⟩
  exact n77_oo_lam_uniq hq h1

/-- **The point relation**: `ĝ·P = σ₁^{(1−A)/2}σ_x^{C/2}τ₁^{r}τ_x^{s}(P_g)` at `c₀ = 0`. -/
theorem n77_oo_C142_pt {u : List n77_oo_Gen} {A B C D : ℤ} (hu : n77_oo_wmat u = !![A, B; C, D])
    (heven : Even C) {m₀ n₀ : ℤ} (hm : 1 - A = 2 * m₀) (hn : C = 2 * n₀) :
    ∃! rs : ℤ × ℤ, ∀ x a : ℂ, x.im ≠ 0 →
      n77_oo_wact u (x, a, 0) = n77_oo_lam m₀ n₀ rs.1 rs.2 (n77_oo_Pg A B C D x a) := by
  obtain ⟨U, V, hU, hV, hf⟩ := n77_oo_wact_form u
  have hdet := n77_oo_wmat_det u
  rw [hu] at hU hV hf hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.det_fin_two_of] at hU hV hf hdet
  obtain ⟨u1, hu1⟩ := hU
  obtain ⟨v1, hv1⟩ := hV
  obtain ⟨e, he⟩ := heven
  -- `U − B` and `D + V − 1` are even
  have hD : ∃ k, D = 2 * k + 1 := by
    have : (D : ZMod 2) = 1 := by
      have h1 := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hdet
      have h2 := congrArg (fun n : ℤ ↦ (n : ZMod 2)) he
      push_cast at h1 h2
      rw [h2] at h1
      have key : ∀ A B D e : ZMod 2, A * D - B * (e + e) = 1 → D = 1 := by decide
      exact key _ _ _ _ h1
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 D 2).1 (by simpa using this.symm)
    exact ⟨k, by omega⟩
  have hA : ∃ k, A = 2 * k + 1 := ⟨-m₀, by omega⟩
  obtain ⟨k, hk⟩ := hD
  obtain ⟨k', hk'⟩ := hA
  set r : ℤ := u1 + k' * B
  set s : ℤ := v1 + e * D + k
  have hr : U - B = 2 * r := by rw [hk'] at hu1; linear_combination hu1
  have hs : D + V - 1 = 2 * s := by
    rw [he] at hv1; linear_combination hv1 + hk
  have hex : ∀ x a : ℂ, x.im ≠ 0 →
      n77_oo_wact u (x, a, 0) = n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a) := by
    intro x a hx
    have hd := n77_oo_den_ne hdet hx
    have hdet' : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
    have hr' : (U : ℂ) - B = 2 * r := by exact_mod_cast hr
    have hs' : (D : ℂ) + V - 1 = 2 * s := by exact_mod_cast hs
    have hm' : 1 - (A : ℂ) = 2 * m₀ := by exact_mod_cast hm
    have hn' : (C : ℂ) = 2 * n₀ := by exact_mod_cast hn
    rw [hf x a 0 hx]
    simp only [n77_oo_form, n77_oo_lam, n77_oo_Pg, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · generalize hdd : (C : ℂ) * x + D = d at hd ⊢
      field_simp
      linear_combination hdet' + d * hm' - (A : ℂ) * hdd + (A * x + B) * hn'
    · generalize hdd : (C : ℂ) * x + D = d at hd ⊢
      field_simp
      linear_combination (A * x + B) * hs' + d * hr' - x * hdet' - (B : ℂ) * hdd
  refine ⟨(r, s), hex, fun rs h ↦ ?_⟩
  have hp : (I : ℂ).im ≠ 0 := by simp
  have hq : (n77_oo_Pg A B C D I 0).1.im ≠ 0 := by
    have e := congrArg (·.1) (hex I 0 hp)
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im u (p := (I, 0, 0)) hp
  obtain ⟨h1, h2⟩ := n77_oo_lam_uniq2 hq ((h I 0 hp).symm.trans (hex I 0 hp))
  exact Prod.ext h1 h2

lemma n77_oo_c1_OmW (ps : List (ℤ × ℤ)) (n₀ : ℤ) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    n77_oo_c1 (n54_f_OmW ps n₀ (x, a)) := by
  induction ps with
  | nil => simp [n54_f_OmW, n77_oo_c1]
  | cons p l ih =>
    obtain ⟨-, -, hs, -, -⟩ := n58_c_Good_cons (n58_c_Good_im (p :: l) n₀ hx)
    have hS : ∀ X B : ℂ, n77_oo_c1 (n33_S X B) := fun X B ↦ by simp [n77_oo_c1, n33_S]
    have hSc : ∀ X B : ℂ, n77_oo_c1 (n54_f_Sc X B) := fun X B ↦ by
      simp [n77_oo_c1, n54_f_Sc, n33_S]
    simp only [n54_f_OmW]
    refine n77_oo_c1_mul (n77_oo_c1_mul ih (n77_oo_c1_inv (hS _ _) ?_)) (hSc _ _)
    exact isUnit_iff_ne_zero.2 (n54_f_S_det_ne hs _)

lemma n77_oo_Pg_diff (A B C D : ℤ) {x : ℂ} (hd : (C : ℂ) * x + D ≠ 0) (a : ℂ) :
    DifferentiableAt ℂ (fun t ↦ n77_oo_Pg A B C D t a) x := by
  have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ (C : ℂ) * t + D) x := by fun_prop
  have h2 : DifferentiableAt ℂ (fun t : ℂ ↦ (A : ℂ) * t + B) x := by fun_prop
  exact (h2.div h1 hd).prodMk (((differentiableAt_const a).div h1 hd).prodMk
    (differentiableAt_const (0 : ℂ)))

lemma n77_oo_Pg_diff_a (A B C D : ℤ) (x : ℂ) (b : ℂ) :
    DifferentiableAt ℂ (fun a ↦ n77_oo_Pg A B C D x a) b := by
  unfold n77_oo_Pg
  fun_prop

/-- **Corollary 142, the identity** on an open preconnected `V ⊆ D_g` meeting `ℍ⁻`. -/
theorem n77_oo_C142_main {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) {ps : List (ℤ × ℤ)} {n₁ : ℤ}
    (hw : wordSigma ps n₁ = !![A, B; C, D])
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos C D n₁ p l)
    {m₀ n₀ r s : ℤ}
    (hrel : ∀ x a : ℂ, x.im ≠ 0 →
      n77_oo_wact u (x, a, 0) = n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a))
    {V : Set ℂ} (hVo : IsOpen V) (hVp : IsPreconnected V)
    (hVD : ∀ x ∈ V, (C : ℂ) * x + D ∈ slitPlane) (hV1 : ∃ x ∈ V, x.im < 0)
    (hfine : ∀ x ∈ V, n77_oo_wfine u (x, 0, 0) ∧ n77_oo_Mfine s (n77_oo_Pg A B C D x 0)) :
    ∀ x ∈ V, ∀ a : ℂ, n77_oo_wOm u (x, a, 0) = n54_f_OmW ps n₁ (x, a) *
      n77_oo_MP n₀ s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
        (n77_oo_Pg A B C D x a).2.2 := by
  have hdet := n77_oo_wmat_det u
  rw [hu, Matrix.det_fin_two_of] at hdet
  have hdet' : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  set Y : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun x a ↦ n54_f_OmW ps n₁ (x, a) *
    n77_oo_MP n₀ s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
      (n77_oo_Pg A B C D x a).2.2 * (n77_oo_wOm u (x, a, 0))⁻¹ with hY
  have wf : ∀ x ∈ V, ∀ a, n77_oo_wfine u (x, a, 0) := fun x hx a ↦
    n77_oo_wfine_xc u (p := (x, 0, 0)) rfl rfl (hfine x hx).1
  have hS : IsOpen {p : ℂ × ℂ | (C : ℂ) * p.2 + D ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  have hOm : ∀ x ∈ V, ∀ a, ∀ i j, DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ n54_f_OmW ps n₁ (p.2, p.1) i j) (a, x) := fun x hx a i j ↦
    (n54_f_OmW_holo ps hpos i j).differentiableAt (hS.mem_nhds (hVD x hx))
  have hXi : ∀ x a, x.im ≠ 0 → (n77_oo_Pg A B C D x a).1.im ≠ 0 := fun x a hx ↦ by
    have e := congrArg (·.1) (hrel x a hx)
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im u (p := (x, a, 0)) hx
  have key := n77_oo_Y_one (Y := Y) (c₀ := 0) hVo hVp hV1 (C := ∅) countable_empty
    (fun a x hx ↦ ?_) (fun x hx _ _ a ↦ ?_) (fun x hx hneg _ a ↦ ?_) (fun x hx hneg _ a ↦ ?_)
    (fun x hx hneg _ a ↦ ?_) (fun x hx hneg _ m ↦ ?_)
  · intro x hx a
    have h := key x hx a
    have hu' := n77_oo_wOm_unit (wf x hx a)
    simp only [hY] at h
    have := congrArg (· * n77_oo_wOm u (x, a, 0)) h
    simpa only [Matrix.one_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hu'] using this.symm
  · -- differentiability in `x`
    have hd := slitPlane_ne_zero (hVD x hx)
    refine n77_oo_DA_mul (n77_oo_DA_mul (fun i j ↦ ?_) ?_) ?_
    · exact (hOm x hx a i j).comp x (by fun_prop : DifferentiableAt ℂ (fun t ↦ (a, t)) x)
    · exact n77_oo_MP_DA (n77_oo_Pg_diff A B C D hd a) (hfine x hx).2
    · exact n77_oo_wOm_inv_DA (f := fun t ↦ (t, a, 0)) (by fun_prop) (wf x hx a)
  · -- differentiability in `a`
    refine n77_oo_DA_mul (n77_oo_DA_mul (fun i j ↦ ?_) ?_) ?_
    · exact (hOm x hx a i j).comp a (by fun_prop : DifferentiableAt ℂ (fun b ↦ (b, x)) a)
    · exact n77_oo_MP_DA (n77_oo_Pg_diff_a A B C D x a) (hfine x hx).2
    · exact n77_oo_wOm_inv_DA (f := fun b ↦ (x, b, 0)) (by fun_prop) (wf x hx a)
  · -- periodicity
    have hxi : x.im ≠ 0 := hneg.ne
    have hd := slitPlane_ne_zero (hVD x hx)
    have hX := hXi x a hxi
    have gP : n77_oo_goodP (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.2 :=
      n77_oo_goodP_zero hX
    have gu := n77_oo_wgood_end (n77_oo_wgood_zero u hxi a)
    rw [hrel x a hxi] at gu
    have hW := n77_oo_wOm_unit (wf x hx a)
    have LC := (n58_lemmaC ps n₁ hw hpos (hVD x hx) a).2
    have br := n77_oo_cM_eq hX (a / (C * x + D)) (-C)
    change n58_c_M (qOf ((A * x + B) / (C * x + D))) _ (-C) = n77_oo_MP (-C) 0
      (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1 (n77_oo_Pg A B C D x a).2.2 at br
    have lat := n77_oo_wOm_lat (n77_oo_wgood_zero u hxi a) 1 0 0 0
    simp only [n77_oo_lv, hu, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, neg_zero, n77_oo_MP_zero, inv_one,
      Matrix.one_mul] at lat
    rw [hrel x a hxi] at lat
    have el : n77_oo_lam 1 0 0 0 (x, a, 0) = (x, a + 1, 0) := by simp [n77_oo_lam]
    rw [el] at lat
    have e1 : n77_oo_Pg A B C D x (a + 1) = n77_oo_lam A (-C) 0 0 (n77_oo_Pg A B C D x a) := by
      simp only [n77_oo_Pg, n77_oo_lam, Prod.mk.injEq]
      refine ⟨trivial, ?_, by simp⟩
      push_cast
      generalize hdd : (C : ℂ) * x + D = d at hd ⊢
      field_simp
      linear_combination -hdet' + (A : ℂ) * hdd
    have c1 := n77_oo_MP_comb gP (-C) 0 n₀ s A 0
    have c2 := n77_oo_MP_comb gP n₀ s (-C) 0 m₀ r
    have hM : n77_oo_MP (-C) 0 (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 *
        n77_oo_MP n₀ s (n77_oo_lam A (-C) 0 0 (n77_oo_Pg A B C D x a)).1
          (n77_oo_lam A (-C) 0 0 (n77_oo_Pg A B C D x a)).2.1
          (n77_oo_lam A (-C) 0 0 (n77_oo_Pg A B C D x a)).2.2 =
        n77_oo_MP n₀ s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 *
        n77_oo_MP (-C) 0 (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).1
          (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).2.1
          (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).2.2 := by
      rw [c1, c2, add_comm (-C) n₀, add_comm (0 : ℤ) s]
    have hu4 := n77_oo_MP_unit gu (-C) 0
      (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).2.1
    simp only [hY]
    rw [LC, br, e1, lat, Matrix.mul_inv_rev, Matrix.mul_assoc _ _ (n77_oo_MP n₀ s _ _ _), hM]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu4]
  · -- twisted periodicity
    have hxi : x.im ≠ 0 := hneg.ne
    have hd := slitPlane_ne_zero (hVD x hx)
    have hX := hXi x a hxi
    have gP : n77_oo_goodP (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.2 :=
      n77_oo_goodP_zero hX
    have gu := n77_oo_wgood_end (n77_oo_wgood_zero u hxi a)
    rw [hrel x a hxi] at gu
    have hW := n77_oo_wOm_unit (wf x hx a)
    have LC := (n58_lemmaC ps n₁ hw hpos (hVD x hx) a).1
    have br := n77_oo_cM_eq hX (a / (C * x + D)) D
    change n58_c_M (qOf ((A * x + B) / (C * x + D))) _ D = n77_oo_MP D 0
      (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1 (n77_oo_Pg A B C D x a).2.2 at br
    have bA := n77_oo_fA_eq x a
    change n54_f_A (qOf x) _ = _ at bA
    have hAu : IsUnit (n77_oo_AP x a 0).det := by
      rw [← n77_oo_fA_eq]
      exact n58_c_A_unit (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have lat := n77_oo_wOm_lat (n77_oo_wgood_zero u hxi a) 0 1 0 0
    simp only [n77_oo_lv, hu, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, neg_zero, zero_sub,
      n77_oo_MP_one_zero] at lat
    rw [hrel x a hxi] at lat
    have el : n77_oo_lam 0 1 0 0 (x, a, 0) = (x, a + x, 0) := by simp [n77_oo_lam]
    rw [el] at lat
    have e1 : n77_oo_Pg A B C D x (a + x) = n77_oo_lam (-B) D 0 0 (n77_oo_Pg A B C D x a) := by
      simp only [n77_oo_Pg, n77_oo_lam, Prod.mk.injEq]
      refine ⟨trivial, ?_, by simp⟩
      push_cast
      generalize hdd : (C : ℂ) * x + D = d at hd ⊢
      field_simp
      linear_combination (-x) * hdet' - (B : ℂ) * hdd
    have c1 := n77_oo_MP_comb gP D 0 n₀ s (-B) 0
    have c2 := n77_oo_MP_comb gP n₀ s D 0 m₀ r
    have hM : n77_oo_MP D 0 (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 *
        n77_oo_MP n₀ s (n77_oo_lam (-B) D 0 0 (n77_oo_Pg A B C D x a)).1
          (n77_oo_lam (-B) D 0 0 (n77_oo_Pg A B C D x a)).2.1
          (n77_oo_lam (-B) D 0 0 (n77_oo_Pg A B C D x a)).2.2 =
        n77_oo_MP n₀ s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 *
        n77_oo_MP D 0 (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).1
          (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).2.1
          (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).2.2 := by
      rw [c1, c2, add_comm D n₀, add_comm (0 : ℤ) s]
    have hu4 := n77_oo_MP_unit gu D 0 (n77_oo_lam m₀ n₀ r s (n77_oo_Pg A B C D x a)).2.1
    simp only [hY]
    rw [LC, bA, br, e1, lat, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hAu, Matrix.mul_assoc _ _ (n77_oo_MP n₀ s _ _ _), hM]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hAu, Matrix.mul_nonsing_inv_cancel_left _ _ hu4]
  · -- first column
    have hxi : x.im ≠ 0 := hneg.ne
    exact n77_oo_c1_mul (n77_oo_c1_mul (n77_oo_c1_OmW ps n₁ hxi a) (n77_oo_c1_MP _ _ _ _ _))
      (n77_oo_c1_inv (n77_oo_c1_wOm (wf x hx a)) (n77_oo_wOm_unit (wf x hx a)))
  · have := n77_oo_goodP_zero hneg.ne (m : ℤ)
    simpa using this

/-- **v275 Corollary 142** (exact comparison with the v33 `Γ₀(2)` cocycle). Let
`g = (A B; C D) ∈ Γ₀(2)` with `C > 0`, `Ω_g^{v33}` the cocycle of v33 Theorem 24 (`n54_f_OmW`
along the positive word of `n54_f_thm24_pos`), `ĝ` a word for `g` and `Ω_ĝ(x, a, 0)` its
general-`y` cocycle at `c₀ = 0` (`y = −q`). With `P_g = (g·x, a/(Cx+D), 0)`: there are unique
`r_g, s_g ∈ ℤ` with `ĝ·P = σ₁^{(1−A)/2}σ_x^{C/2}τ₁^{r_g}τ_x^{s_g}(P_g)`, and
`Ω_ĝ(x, a, 0) = Ω_g^{v33}(x, a)·𝐌_{C/2, s_g}(P_g)`.

Scope: Lean coordinates `(x, a, c₀)`; `ĝ` is any word in `S^{±1}, T^{±1}` with matrix `g` (the
canonical word of Theorem 29 is one). The point relation is stated for `Im x ≠ 0`. "For all
`(a, x) ∈ ℂ × D_g`" is read as in `n77_oo_T306_i`: the identity holds for all `a` and all `x` in
any open preconnected `V ⊆ D_g` meeting `ℍ⁻` on which `Ω_ĝ` and `𝐌_{C/2,s_g}(P_g)` are given by
their formulas (`n77_oo_wfine`, `n77_oo_Mfine`; these do not depend on `a`). The genericity of
every point of the word at `c₀ = 0` (needed for Lemma P373 (iii)) is proved
(`n77_oo_wgood_zero`), so no genericity in `c₀` is assumed.
[formalises: v275 Corollary 142] -/
theorem n77_oo_C142 (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) (heven : Even C) :
    ∃ (ps : List (ℤ × ℤ)) (n₁ : ℤ), !![A, B; C, D] = wordSigma ps n₁ ∧
      ∀ u : List n77_oo_Gen, n77_oo_wmat u = !![A, B; C, D] →
      (∃! rs : ℤ × ℤ, ∀ x a : ℂ, x.im ≠ 0 →
        n77_oo_wact u (x, a, 0) =
          n77_oo_lam ((1 - A) / 2) (C / 2) rs.1 rs.2 (n77_oo_Pg A B C D x a)) ∧
      ∀ r s : ℤ, (∀ x a : ℂ, x.im ≠ 0 →
        n77_oo_wact u (x, a, 0) =
          n77_oo_lam ((1 - A) / 2) (C / 2) r s (n77_oo_Pg A B C D x a)) →
      ∀ V : Set ℂ, IsOpen V → IsPreconnected V → (∀ x ∈ V, (C : ℂ) * x + D ∈ slitPlane) →
        (∃ x ∈ V, x.im < 0) →
        (∀ x ∈ V, n77_oo_wfine u (x, 0, 0) ∧ n77_oo_Mfine s (n77_oo_Pg A B C D x 0)) →
        ∀ x ∈ V, ∀ a : ℂ, n77_oo_wOm u (x, a, 0) = n54_f_OmW ps n₁ (x, a) *
          n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
            (n77_oo_Pg A B C D x a).2.2 := by
  obtain ⟨ps, n₁, hw, -, hpos⟩ := n54_f_wordPos A B C D hdet hC heven
  have hAodd : Odd A := by
    have h1 : Odd (A * D) := by
      have : A * D = B * C + 1 := by linarith
      rw [this]; exact (heven.mul_left B).add_one
    exact (Int.odd_mul.1 h1).1
  have hE : Even (1 - A) := by
    obtain ⟨k, hk⟩ := hAodd
    exact ⟨-k, by omega⟩
  have hm : 1 - A = 2 * ((1 - A) / 2) := (Int.two_mul_ediv_two_of_even hE).symm
  have hn : C = 2 * (C / 2) := (Int.two_mul_ediv_two_of_even heven).symm
  refine ⟨ps, n₁, hw, fun u hu ↦ ⟨n77_oo_C142_pt hu heven hm hn, fun r s hrel V hVo hVp hVD hV1
    hfine ↦ n77_oo_C142_main hu hw.symm hpos hrel hVo hVp hVD hV1 hfine⟩⟩

end MockTheta.N77
