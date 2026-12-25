module

public import MockTheta.N77OP306A
public import MockTheta.N77OP374B
import Mathlib.Tactic

/-!
# v275 Theorem 306: holomorphy and genericity along a word

`n77_oo_wfine w P`: every `W` of the word is given by its formula and invertible (`Q, ρ₀S·Q ∈ Ω`
before an `S`, `S⁻¹·Q, ρ₀Q ∈ Ω` before an `S⁻¹`); a condition on `(x, c₀)` only. Where it holds,
`Ω_ĝ` and `Ω_ĝ⁻¹` are holomorphic along every holomorphic curve (`n77_oo_wOm_DA`,
`n77_oo_wOm_inv_DA`). `n77_oo_wGd w P`: the generic condition `n77_oo_Gd` at every point of the
word; for `Im x ≠ 0` it implies `n77_oo_wgood` (`n77_oo_wgood_of_wGd`), and for
`2c₀ ∉ ℤ` it fails only on a countable set of `x` (`n77_oo_wGd_bad`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic

/-- The conditions of a letter at `Q`: its `W` is given by its formula and is invertible. -/
def n77_oo_lfine : n77_oo_Gen → ℂ × ℂ × ℂ → Prop
  | .S, p => p ∈ n39_Om ∧ (n77_oo_RX p.1, n77_oo_RA p.1 p.2.1, n77_oo_RC p.1 p.2.2) ∈ n39_Om
  | .Si, p => n77_oo_gact .Si p ∈ n39_Om ∧
      (-(starRingEnd ℂ p.1), 1 - starRingEnd ℂ p.2.1, -(starRingEnd ℂ p.2.2)) ∈ n39_Om
  | .T, _ => True
  | .Ti, _ => True

/-- The letter conditions at every point of the word. -/
def n77_oo_wfine : List n77_oo_Gen → ℂ × ℂ × ℂ → Prop
  | [], _ => True
  | g :: w, p => n77_oo_lfine g p ∧ n77_oo_wfine w (n77_oo_gact g p)

/-- Denominators of `𝐌_{n,s}(Q)`: `y q^j ≠ 1` for `0 ≤ j < s`. -/
def n77_oo_Mfine (s : ℤ) (p : ℂ × ℂ × ℂ) : Prop :=
  ∀ j : ℕ, (j : ℤ) < s → n34_l_yv p.1 p.2.2 * z9_Q p.1 ^ j ≠ 1

lemma n77_oo_lfine_ne {g : n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_lfine g p)
    (hg : g = .S ∨ g = .Si) : p.1 ≠ 0 := by
  rcases hg with rfl | rfl
  · exact slitPlane_ne_zero h.1.1
  · intro h0
    have := h.1.1
    simp [n77_oo_gact, h0] at this

lemma n77_oo_SiOm {x a c : ℂ} (h : n77_oo_lfine .Si (x, a, c)) :
    n77_oo_OmSi x a c = n54_y_W (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c) := by
  have hx := n77_oo_lfine_ne h (Or.inr rfl)
  have e := n77_oo_SiS hx h.1 h.2
  have hu : IsUnit (n54_y_W (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c))⁻¹.det :=
    Matrix.isUnit_det_of_left_inverse e
  have hu2 : IsUnit (n54_y_W (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c)).det := by
    exact Matrix.isUnit_nonsing_inv_det_iff.1 hu
  have := congrArg (· * n54_y_W (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c)) e
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2] using this

lemma n77_oo_gOm_unit {g : n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_lfine g p) :
    IsUnit (n77_oo_gOm g p).det := by
  obtain ⟨x, a, c⟩ := p
  cases g with
  | S => exact Matrix.isUnit_nonsing_inv_det _ (n77_oo_W_unit_of h.1 h.2)
  | Si =>
    have hx := n77_oo_lfine_ne h (Or.inr rfl)
    exact Matrix.isUnit_det_of_right_inverse (n77_oo_SiS hx h.1 h.2)
  | T => simp [n77_oo_gOm]
  | Ti => simp [n77_oo_gOm]

lemma n77_oo_wOm_unit {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wfine w p → IsUnit (n77_oo_wOm w p).det := by
  induction w with
  | nil => intro p _; simp [n77_oo_wOm]
  | cons g w ih =>
    intro p h
    simp only [n77_oo_wOm, Matrix.det_mul]
    exact (n77_oo_gOm_unit h.1).mul (ih h.2)

/-! ### Holomorphy -/

lemma n77_oo_DA_inv {F : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {t : ℂ} (hF : n77_oo_DA F t)
    (hu : IsUnit (F t).det) : n77_oo_DA (fun u ↦ (F u)⁻¹) t := by
  have h00 := hF 0 0; have h01 := hF 0 1; have h02 := hF 0 2
  have h10 := hF 1 0; have h11 := hF 1 1; have h12 := hF 1 2
  have h20 := hF 2 0; have h21 := hF 2 1; have h22 := hF 2 2
  have hd : DifferentiableAt ℂ (fun u ↦ (F u).det) t := by
    simp only [Matrix.det_fin_three]; fun_prop
  have hd0 : (F t).det ≠ 0 := hu.ne_zero
  have hdi : DifferentiableAt ℂ (fun u ↦ ((F u).det)⁻¹) t := hd.inv hd0
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma n77_oo_gact_diff (g : n77_oo_Gen) {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (hx : g = .S ∨ g = .Si → (f t).1 ≠ 0) :
    DifferentiableAt ℂ (fun u ↦ n77_oo_gact g (f u)) t := by
  have h1 : DifferentiableAt ℂ (fun u ↦ (f u).1) t := hf.fst
  have h2 : DifferentiableAt ℂ (fun u ↦ (f u).2.1) t := hf.snd.fst
  have h3 : DifferentiableAt ℂ (fun u ↦ (f u).2.2) t := hf.snd.snd
  cases g with
  | S =>
    have h0 := hx (Or.inl rfl)
    simp only [n77_oo_gact, n37_Sa, n37_Sc]
    exact ((differentiableAt_const _).div h1 h0).prodMk
      (((h2.sub_const _).div h1 h0).add_const _ |>.prodMk
        (((h3.add_const _).div h1 h0).add_const _))
  | Si =>
    have h0 := hx (Or.inr rfl)
    simp only [n77_oo_gact, n77_oo_Sia, n77_oo_Sic]
    exact ((differentiableAt_const _).div h1 h0).prodMk
      (((h2.sub_const _).div h1 h0).const_sub _ |>.prodMk
        (((h3.const_sub _).div h1 h0).sub_const _))
  | T => simp only [n77_oo_gact]; exact (h1.add_const 1).prodMk (h2.prodMk h3)
  | Ti => simp only [n77_oo_gact]; exact (h1.sub_const 1).prodMk (h2.prodMk h3)

lemma n77_oo_lfine_ev {g : n77_oo_Gen} {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ} (hf : ContinuousAt f t)
    (h : n77_oo_lfine g (f t)) : ∀ᶠ u in 𝓝 t, n77_oo_lfine g (f u) := by
  have m := fun {φ : ℂ → ℂ × ℂ × ℂ} (hφ : ContinuousAt φ t) (hm : φ t ∈ n39_Om) ↦
    hφ.preimage_mem_nhds (n39_Om_open.mem_nhds hm)
  cases g with
  | S =>
    have h0 := n77_oo_lfine_ne h (Or.inl rfl)
    filter_upwards [m hf h.1, m (n77_oo_R_contAt hf h0) h.2] with u h1 h2
    exact ⟨h1, h2⟩
  | Si =>
    have h0 := n77_oo_lfine_ne h (Or.inr rfl)
    have hS : ContinuousAt (fun u ↦ n77_oo_gact .Si (f u)) t := by
      have h1 : ContinuousAt (fun u ↦ (f u).1) t := continuousAt_fst.comp hf
      have h2 : ContinuousAt (fun u ↦ (f u).2.1) t :=
        (continuous_fst.comp continuous_snd).continuousAt.comp hf
      have h3 : ContinuousAt (fun u ↦ (f u).2.2) t :=
        (continuous_snd.comp continuous_snd).continuousAt.comp hf
      simp only [n77_oo_gact, n77_oo_Sia, n77_oo_Sic]
      exact (continuousAt_const.div h1 h0).prodMk
        ((continuousAt_const.sub ((h2.sub continuousAt_const).div h1 h0)).prodMk
          (((continuousAt_const.sub h3).div h1 h0).sub continuousAt_const))
    have hR : ContinuousAt (fun u ↦ (-(starRingEnd ℂ (f u).1), 1 - starRingEnd ℂ (f u).2.1,
        -(starRingEnd ℂ (f u).2.2))) t := by
      have hc : Continuous (fun p : ℂ × ℂ × ℂ ↦ (-(starRingEnd ℂ p.1), 1 - starRingEnd ℂ p.2.1,
          -(starRingEnd ℂ p.2.2))) := by fun_prop
      exact hc.continuousAt.comp hf
    filter_upwards [m hS h.1, m hR h.2] with u h1 h2
    exact ⟨h1, h2⟩
  | T => exact Eventually.of_forall fun _ ↦ trivial
  | Ti => exact Eventually.of_forall fun _ ↦ trivial

lemma n77_oo_gOm_DA {g : n77_oo_Gen} {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (h : n77_oo_lfine g (f t)) :
    n77_oo_DA (fun u ↦ n77_oo_gOm g (f u)) t := by
  cases g with
  | S =>
    exact n77_oo_DA_inv (F := fun u ↦ n54_y_W (f u).1 (f u).2.1 (f u).2.2) (n77_oo_W_DA hf h.1)
      (n77_oo_W_unit_of h.1 h.2)
  | Si =>
    have h0 := n77_oo_lfine_ne h (Or.inr rfl)
    have hW := n77_oo_W_DA (n77_oo_gact_diff .Si hf fun _ ↦ h0) h.1
    intro i j
    refine (hW i j).congr_of_eventuallyEq ?_
    filter_upwards [n77_oo_lfine_ev hf.continuousAt h] with u hu
    have e := n77_oo_SiOm (x := (f u).1) (a := (f u).2.1) (c := (f u).2.2) hu
    simp only [n77_oo_gOm, n77_oo_gact, e]
  | T => intro i j; simp only [n77_oo_gOm]; fun_prop
  | Ti => intro i j; simp only [n77_oo_gOm]; fun_prop

lemma n77_oo_lfine_hx {g : n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_lfine g p) :
    g = .S ∨ g = .Si → p.1 ≠ 0 := fun hg ↦ n77_oo_lfine_ne h hg

/-- `Ω_ĝ` is holomorphic along a holomorphic curve at points with `n77_oo_wfine`. -/
theorem n77_oo_wOm_DA {w : List n77_oo_Gen} :
    ∀ {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ}, DifferentiableAt ℂ f t → n77_oo_wfine w (f t) →
      n77_oo_DA (fun u ↦ n77_oo_wOm w (f u)) t ∧
        DifferentiableAt ℂ (fun u ↦ n77_oo_wact w (f u)) t := by
  induction w with
  | nil =>
    intro f t hf _
    refine ⟨fun i j ↦ ?_, hf⟩
    simp only [n77_oo_wOm]; fun_prop
  | cons g w ih =>
    intro f t hf h
    have hg := n77_oo_gact_diff g hf (n77_oo_lfine_hx h.1)
    obtain ⟨h1, h2⟩ := ih (f := fun u ↦ n77_oo_gact g (f u)) hg h.2
    exact ⟨n77_oo_DA_mul (n77_oo_gOm_DA hf h.1) h1, h2⟩

lemma n77_oo_wOm_inv_DA {w : List n77_oo_Gen} {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (h : n77_oo_wfine w (f t)) :
    n77_oo_DA (fun u ↦ (n77_oo_wOm w (f u))⁻¹) t :=
  n77_oo_DA_inv (n77_oo_wOm_DA hf h).1 (n77_oo_wOm_unit h)

lemma n77_oo_MP_DA {n s : ℤ} {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ} (hf : DifferentiableAt ℂ f t)
    (h : n77_oo_Mfine s (f t)) :
    n77_oo_DA (fun u ↦ n77_oo_MP n s (f u).1 (f u).2.1 (f u).2.2) t := by
  have h1 : DifferentiableAt ℂ (fun u ↦ (f u).1) t := hf.fst
  have h2 : DifferentiableAt ℂ (fun u ↦ (f u).2.1) t := hf.snd.fst
  have h3 : DifferentiableAt ℂ (fun u ↦ (f u).2.2) t := hf.snd.snd
  intro i j
  unfold n77_oo_MP
  exact n77_oo_M_diff (qf := fun u ↦ z9_Q (f u).1) (zf := fun u ↦ cexp (2 * π * I * (f u).2.1))
    (yf := fun u ↦ n34_l_yv (f u).1 (f u).2.2) (by unfold z9_Q; fun_prop) (by fun_prop)
    (by unfold n34_l_yv z9_Q; fun_prop) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (n54_y_yv_ne _ _) n s h i j

/-! ### Genericity -/

/-- The generic condition at every point of the word. -/
def n77_oo_wGd : List n77_oo_Gen → ℂ × ℂ × ℂ → Prop
  | [], p => n77_oo_Gd p.1 p.2.2
  | g :: w, p => n77_oo_Gd p.1 p.2.2 ∧ n77_oo_wGd w (n77_oo_gact g p)

lemma n77_oo_Gd_conj {X C : ℂ} (h : n77_oo_Gd X C) :
    n77_oo_Gd (-(starRingEnd ℂ X)) (-(starRingEnd ℂ C)) := by
  intro j l hjl
  apply h j (-l - 1)
  have := congrArg (starRingEnd ℂ) hjl
  simp only [map_add, map_neg, map_mul, map_intCast, map_div₀, map_one, map_ofNat,
    conj_conj] at this
  push_cast
  linear_combination -this

lemma n77_oo_slit_of_im {x : ℂ} (hx : x.im ≠ 0) : x ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr hx)

lemma n77_oo_gbase_of_Gd (g : n77_oo_Gen) {p : ℂ × ℂ × ℂ} (hp : p.1.im ≠ 0)
    (h0 : n77_oo_Gd p.1 p.2.2) (h1 : n77_oo_Gd (n77_oo_gact g p).1 (n77_oo_gact g p).2.2) :
    n77_oo_gbase g p.1 p.2.2 := by
  obtain ⟨x, a, c⟩ := p
  have hx0 := n77_oo_im_ne_zero hp
  cases g with
  | S => exact n77_oo_Gd_LGood (n77_oo_slit_of_im hp) h0 h1
  | Si =>
    refine ⟨n77_oo_Gd_LGood (n77_oo_slit_of_im (by simpa using hp)) (n77_oo_Gd_conj h0) ?_,
      n77_oo_Gd_goodP h1⟩
    have h2 := n77_oo_Gd_conj h1
    have e1 : -1 / -(starRingEnd ℂ x) = -(starRingEnd ℂ (-1 / x)) := by simp; ring
    have e2 : n37_Sc (-(starRingEnd ℂ x)) (-(starRingEnd ℂ c)) =
        -(starRingEnd ℂ (n77_oo_Sic x c)) := by
      have hc0 : starRingEnd ℂ x ≠ 0 := by simpa using hx0
      simp only [n37_Sc, n77_oo_Sic, map_sub, map_div₀, map_one, map_ofNat]
      field_simp; ring
    rw [e1, e2]; exact h2
  | T => exact n77_oo_Gd_goodP h0
  | Ti => exact n77_oo_Gd_goodP h0

lemma n77_oo_wGd_end {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wGd w p →
      n77_oo_Gd (n77_oo_wact w p).1 (n77_oo_wact w p).2.2 := by
  induction w with
  | nil => intro p h; exact h
  | cons g w ih => intro p h; exact ih h.2

lemma n77_oo_wGd_start {w : List n77_oo_Gen} {p : ℂ × ℂ × ℂ} (h : n77_oo_wGd w p) :
    n77_oo_Gd p.1 p.2.2 := by
  cases w with
  | nil => exact h
  | cons g w => exact h.1

theorem n77_oo_wgood_of_wGd {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, p.1.im ≠ 0 → n77_oo_wGd w p → n77_oo_wgood w p := by
  induction w with
  | nil => intro p _ h; exact n77_oo_Gd_goodP h
  | cons g w ih =>
    intro p hp h
    exact ⟨n77_oo_Gd_goodP h.1, n77_oo_gbase_of_Gd g hp h.1 (n77_oo_wGd_start h.2),
      ih (n77_oo_gact_im g hp) h.2⟩

lemma n77_oo_wGd_of_take {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, (∀ k ≤ w.length, n77_oo_Gd (n77_oo_wact (w.take k) p).1
      (n77_oo_wact (w.take k) p).2.2) → n77_oo_wGd w p := by
  induction w with
  | nil => intro p h; simpa [n77_oo_wact, n77_oo_wGd] using h 0 le_rfl
  | cons g w ih =>
    intro p h
    refine ⟨by simpa [n77_oo_wact] using h 0 (Nat.zero_le _), ih fun k hk ↦ ?_⟩
    have := h (k + 1) (by simp; omega)
    simpa [n77_oo_wact] using this

/-- For `2c₀ ∉ ℤ`, the generic condition at the end point of a word fails only for countably
many `x` with `Im x ≠ 0`. -/
lemma n77_oo_Gd_end_bad (v : List n77_oo_Gen) (a : ℂ) {c : ℂ} (hc : ∀ k : ℤ, 2 * c ≠ k) :
    {x : ℂ | x.im ≠ 0 ∧ ¬n77_oo_Gd (n77_oo_wact v (x, a, c)).1
      (n77_oo_wact v (x, a, c)).2.2}.Countable := by
  obtain ⟨U, V, -, -, hf⟩ := n77_oo_wact_form v
  have hdet := n77_oo_wmat_det v
  rw [Matrix.det_fin_two] at hdet
  set A := n77_oo_wmat v 0 0
  set B := n77_oo_wmat v 0 1
  set C := n77_oo_wmat v 1 0
  set D := n77_oo_wmat v 1 1
  have hsub : {x : ℂ | x.im ≠ 0 ∧ ¬n77_oo_Gd (n77_oo_wact v (x, a, c)).1
      (n77_oo_wact v (x, a, c)).2.2} ⊆
      ⋃ jl : ℤ × ℤ, {x : ℂ | x.im ≠ 0 ∧ x / 2 + (U / 2 - jl.2 - 1 / 2) * (C * x + D) +
        (V / 2 - 1 / 2 + jl.1) * (A * x + B) + c = 0} := by
    intro x ⟨hx, hn⟩
    simp only [n77_oo_Gd, not_forall, not_not] at hn
    obtain ⟨j, l, hjl⟩ := hn
    refine mem_iUnion.2 ⟨(j, l), hx, ?_⟩
    rw [hf x a c hx] at hjl
    simp only [n77_oo_form] at hjl
    have hd := n77_oo_den_ne hdet hx
    have k1 : ((C : ℂ) * x + D) * ((c + x / 2) / (C * x + D)) = c + x / 2 :=
      mul_div_cancel₀ _ hd
    have k2 : ((C : ℂ) * x + D) * ((A * x + B) / (C * x + D)) = A * x + B :=
      mul_div_cancel₀ _ hd
    linear_combination ((C : ℂ) * x + D) * hjl - k1 - ((V : ℂ) / 2 - 1 / 2 + j) * k2
  refine (countable_iUnion fun jl ↦ ?_).mono hsub
  refine Set.Subsingleton.countable fun x₁ h₁ x₂ h₂ ↦ ?_
  obtain ⟨j, l⟩ := jl
  simp only [mem_setOf_eq] at h₁ h₂
  set α : ℂ := 1 / 2 + (U / 2 - l - 1 / 2) * C + (V / 2 - 1 / 2 + j) * A
  set β : ℂ := (U / 2 - l - 1 / 2) * D + (V / 2 - 1 / 2 + j) * B + c
  have hβ : β ≠ 0 := by
    intro h0
    apply hc (-((U - 2 * l - 1) * D + (V - 1 + 2 * j) * B))
    push_cast
    linear_combination 2 * h0
  have e1 : α * x₁ + β = 0 := by linear_combination h₁.2
  have e2 : α * x₂ + β = 0 := by linear_combination h₂.2
  have hα : α ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at e1; exact hβ e1
  have := mul_left_cancel₀ hα (by linear_combination e1 - e2 : α * x₁ = α * x₂)
  exact this

/-- For `2c₀ ∉ ℤ`, `n77_oo_wGd w (x, a, c₀)` fails only for countably many `x` with `Im x ≠ 0`. -/
theorem n77_oo_wGd_bad (w : List n77_oo_Gen) (a : ℂ) {c : ℂ} (hc : ∀ k : ℤ, 2 * c ≠ k) :
    {x : ℂ | x.im ≠ 0 ∧ ¬n77_oo_wGd w (x, a, c)}.Countable := by
  refine (countable_iUnion fun k : Fin (w.length + 1) ↦
    n77_oo_Gd_end_bad (w.take k) a hc).mono fun x ⟨hx, hn⟩ ↦ ?_
  by_contra hno
  simp only [mem_iUnion, mem_setOf_eq, not_exists, not_and, not_not] at hno
  exact hn (n77_oo_wGd_of_take fun k hk ↦ hno ⟨k, by omega⟩ hx)

end MockTheta.N77
