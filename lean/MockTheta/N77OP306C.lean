module

public import MockTheta.N77OP306I
import Mathlib.Tactic

/-!
# v275 Theorem 306: genericity in `c₀` at a fixed `x` with `Im x ≠ 0`

For fixed `x ∉ ℝ` and `a`, the `c₀`-coordinate of every point of a word is an injective affine
function of `c₀` (`n77_oo_wact_c`). Hence the conditions `n77_oo_wfine`, `n77_oo_wGd`,
`n77_oo_Mfine` and `N(±s) ≠ 0` fail only for countably many `c₀`, and the comparison identity
extends by continuity in `c₀` from such generic points (`n77_oo_ext_c`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic

/-- The points of a word as functions of `c₀`: `x`, `a` fixed, `c₀ ↦ αc₀ + β`, `α ≠ 0`. -/
lemma n77_oo_wact_c (v : List n77_oo_Gen) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ c, (n77_oo_wact v (x, a, c)).2.2 = α * c + β ∧
      (n77_oo_wact v (x, a, c)).1 = (n77_oo_wact v (x, a, 0)).1 ∧
      (n77_oo_wact v (x, a, c)).2.1 = (n77_oo_wact v (x, a, 0)).2.1 := by
  obtain ⟨U, V, -, -, hf⟩ := n77_oo_wact_form v
  have hdet := n77_oo_wmat_det v
  rw [Matrix.det_fin_two] at hdet
  have hd := n77_oo_den_ne hdet hx
  refine ⟨1 / ((n77_oo_wmat v 1 0 : ℂ) * x + n77_oo_wmat v 1 1),
    (x / 2) / ((n77_oo_wmat v 1 0 : ℂ) * x + n77_oo_wmat v 1 1) + U / 2 +
      (V / 2 - 1 / 2) * ((n77_oo_wmat v 0 0 * x + n77_oo_wmat v 0 1) /
        ((n77_oo_wmat v 1 0 : ℂ) * x + n77_oo_wmat v 1 1)), one_div_ne_zero hd, fun c ↦ ?_⟩
  rw [hf x a c hx, hf x a 0 hx]
  refine ⟨?_, by simp [n77_oo_form], by simp [n77_oo_form]⟩
  simp only [n77_oo_form]
  field_simp
  ring

lemma n77_oo_affine_inj {α β : ℂ} (hα : α ≠ 0) : Function.Injective fun c : ℂ ↦ α * c + β :=
  fun _ _ h ↦ mul_left_cancel₀ hα (by simpa using h)

lemma n77_oo_exp_bad {α β : ℂ} (hα : α ≠ 0) (K : ℂ) : {c : ℂ | cexp (α * c + β) = K}.Countable := by
  by_cases hK : K = 0
  · simp [hK, Complex.exp_ne_zero]
  refine ((countable_range fun n : ℤ ↦ (Complex.log K + n * (2 * π * I) - β) / α)).mono ?_
  intro c hc
  simp only [mem_setOf_eq] at hc
  rw [← Complex.exp_log hK, Complex.exp_eq_exp_iff_exists_int] at hc
  obtain ⟨n, hn⟩ := hc
  exact ⟨n, by field_simp; linear_combination -hn⟩

/-- `Gd` at a point whose `c₀`-coordinate is affine in `c₀` fails for countably many `c₀`. -/
lemma n77_oo_Gd_c_bad (X : ℂ) {α β : ℂ} (hα : α ≠ 0) :
    {c : ℂ | ¬n77_oo_Gd X (α * c + β)}.Countable := by
  refine (countable_iUnion fun jl : ℤ × ℤ ↦ (Set.subsingleton_of_forall_eq
    ((jl.2 + 1 / 2 - jl.1 * X - β) / α) fun c hc ↦ ?_).countable
    (s := {c : ℂ | α * c + β + jl.1 * X = jl.2 + 1 / 2})).mono ?_
  · simp only [mem_setOf_eq] at hc
    rw [eq_div_iff hα]; linear_combination hc
  · intro c hc
    simp only [n77_oo_Gd, not_forall, not_not, mem_setOf_eq] at hc
    obtain ⟨j, l, h⟩ := hc
    exact mem_iUnion.2 ⟨(j, l), h⟩

lemma n77_oo_im_slit {X : ℂ} (h : X.im ≠ 0) : X ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr h)

lemma n77_oo_Om_c_bad' {X A : ℂ} (hX : X.im ≠ 0) {g : ℂ → ℂ} (hg : Function.Injective g) :
    {d : ℂ | (X, A, g d) ∉ n39_Om}.Countable := by
  refine (n77_oo_Om_c_bad (X := X) (A := A) hg).mono ?_
  intro d hd
  exact ⟨hd, n77_oo_im_slit hX⟩

lemma n77_oo_RX_im {X : ℂ} (hX : X.im ≠ 0) : (n77_oo_RX X).im ≠ 0 := by
  have := n77_oo_im_neg_inv hX
  unfold n77_oo_RX
  rw [neg_im, conj_im, neg_neg]
  exact this

lemma n77_oo_lfine_c_bad (g : n77_oo_Gen) {X A : ℂ} (hX : X.im ≠ 0) {α β : ℂ} (hα : α ≠ 0) :
    {c : ℂ | ¬n77_oo_lfine g (X, A, α * c + β)}.Countable := by
  have hi := n77_oo_affine_inj (β := β) hα
  have hX0 : X ≠ 0 := n77_oo_im_ne_zero hX
  cases g with
  | S =>
    refine ((n77_oo_Om_c_bad' (A := A) hX hi).union (n77_oo_Om_c_bad' (A := n77_oo_RA X A)
      (n77_oo_RX_im hX) (n77_oo_RC_inj hX0 hi))).mono fun c hc ↦ ?_
    simp only [n77_oo_lfine, not_and_or, mem_setOf_eq, mem_union] at hc ⊢
    exact hc
  | Si =>
    have hi1 : Function.Injective fun c ↦ n77_oo_Sic X (α * c + β) := by
      intro c₁ c₂ h; apply hi; simp only [n77_oo_Sic] at h; field_simp at h
      linear_combination -h / 2
    have hi2 : Function.Injective fun c ↦ -(starRingEnd ℂ (α * c + β)) := by
      intro c₁ c₂ h; apply hi
      have h' := congrArg (fun z ↦ -(starRingEnd ℂ z)) h
      simp only [map_neg, neg_neg, conj_conj] at h'
      exact h'
    refine ((n77_oo_Om_c_bad' (A := n77_oo_Sia X A) (n77_oo_im_neg_inv hX) hi1).union
      (n77_oo_Om_c_bad' (X := -(starRingEnd ℂ X)) (A := 1 - starRingEnd ℂ A)
        (by simpa using hX) hi2)).mono
      fun c hc ↦ ?_
    simp only [n77_oo_lfine, n77_oo_gact, not_and_or, mem_setOf_eq, mem_union] at hc ⊢
    exact hc
  | T => simp [n77_oo_lfine]
  | Ti => simp [n77_oo_lfine]

lemma n77_oo_wfine_of_take {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, (∀ k (hk : k < w.length),
      n77_oo_lfine (w.get ⟨k, hk⟩) (n77_oo_wact (w.take k) p)) → n77_oo_wfine w p := by
  induction w with
  | nil => intro p _; trivial
  | cons g w ih =>
    intro p h
    refine ⟨by simpa [n77_oo_wact] using h 0 (by simp), ih fun k hk ↦ ?_⟩
    have := h (k + 1) (by simp; omega)
    simpa [n77_oo_wact] using this

/-- `n77_oo_wfine` fails for countably many `c₀`. -/
theorem n77_oo_wfine_c_bad (w : List n77_oo_Gen) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    {c : ℂ | ¬n77_oo_wfine w (x, a, c)}.Countable := by
  have H : ∀ k : Fin w.length,
      {c : ℂ | ¬n77_oo_lfine (w.get k) (n77_oo_wact (w.take k) (x, a, c))}.Countable := by
    intro k
    obtain ⟨α, β, hα, hf⟩ := n77_oo_wact_c (w.take k) hx a
    have hX := n77_oo_wact_im (w.take k) (p := (x, a, 0)) hx
    refine (n77_oo_lfine_c_bad (w.get k) (A := (n77_oo_wact (w.take k) (x, a, 0)).2.1) hX hα
      (β := β)).mono fun c hc ↦ ?_
    simp only [mem_setOf_eq] at hc ⊢
    obtain ⟨e1, e2, e3⟩ := hf c
    rwa [show n77_oo_wact (w.take k) (x, a, c) = ((n77_oo_wact (w.take k) (x, a, c)).1,
      (n77_oo_wact (w.take k) (x, a, c)).2.1, (n77_oo_wact (w.take k) (x, a, c)).2.2) from rfl,
      e1, e2, e3] at hc
  refine (countable_iUnion H).mono fun c hc ↦ ?_
  by_contra hn
  simp only [mem_iUnion, mem_setOf_eq, not_exists, not_not] at hn
  exact hc (n77_oo_wfine_of_take fun k hk ↦ hn ⟨k, hk⟩)

/-- `n77_oo_wGd` fails for countably many `c₀`. -/
theorem n77_oo_wGd_c_bad (w : List n77_oo_Gen) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    {c : ℂ | ¬n77_oo_wGd w (x, a, c)}.Countable := by
  have H : ∀ k : Fin (w.length + 1), {c : ℂ | ¬n77_oo_Gd (n77_oo_wact (w.take k) (x, a, c)).1
      (n77_oo_wact (w.take k) (x, a, c)).2.2}.Countable := by
    intro k
    obtain ⟨α, β, hα, hf⟩ := n77_oo_wact_c (w.take k) hx a
    refine (n77_oo_Gd_c_bad (n77_oo_wact (w.take k) (x, a, 0)).1 hα (β := β)).mono
      fun c hc ↦ ?_
    simp only [mem_setOf_eq] at hc ⊢
    obtain ⟨e1, e2, -⟩ := hf c
    rwa [e1, e2] at hc
  refine (countable_iUnion H).mono fun c hc ↦ ?_
  by_contra hn
  simp only [mem_iUnion, mem_setOf_eq, not_exists, not_not] at hn
  exact hc (n77_oo_wGd_of_take fun k hk ↦ hn ⟨k, by omega⟩)

/-- `n77_oo_Mfine s` at the end point fails for countably many `c₀`. -/
theorem n77_oo_Mfine_c_bad (w : List n77_oo_Gen) (s : ℤ) {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    {c : ℂ | ¬n77_oo_Mfine s (n77_oo_wact w (x, a, c))}.Countable := by
  obtain ⟨α, β, hα, hf⟩ := n77_oo_wact_c w hx a
  set X := (n77_oo_wact w (x, a, 0)).1
  refine (countable_iUnion fun j : ℕ ↦ n77_oo_exp_bad (β := 2 * π * I * β)
    (mul_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero]) hα : 2 * π * I * α ≠ 0)
    (-1 / (z9_Q X * z9_Q X ^ j))).mono fun c hc ↦ ?_
  simp only [n77_oo_Mfine, not_forall, not_not, mem_setOf_eq] at hc
  obtain ⟨j, -, hj⟩ := hc
  obtain ⟨e1, e2, -⟩ := hf c
  rw [e1, e2] at hj
  refine mem_iUnion.2 ⟨j, ?_⟩
  simp only [mem_setOf_eq]
  have hQ : z9_Q X ≠ 0 := Complex.exp_ne_zero _
  unfold n34_l_yv at hj
  field_simp
  linear_combination -hj

/-! ### Continuity in `c₀` -/

lemma n77_oo_wfine_ev {w : List n77_oo_Gen} :
    ∀ {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ}, DifferentiableAt ℂ f t → n77_oo_wfine w (f t) →
      ∀ᶠ u in 𝓝 t, n77_oo_wfine w (f u) := by
  induction w with
  | nil => intro f t _ _; exact Eventually.of_forall fun _ ↦ trivial
  | cons g w ih =>
    intro f t hf h
    have hg := n77_oo_gact_diff g hf (n77_oo_lfine_hx h.1)
    filter_upwards [n77_oo_lfine_ev hf.continuousAt h.1, ih hg h.2] with u h1 h2
    exact ⟨h1, h2⟩

lemma n77_oo_Mfine_ev {s : ℤ} {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ} (hf : ContinuousAt f t)
    (h : n77_oo_Mfine s (f t)) : ∀ᶠ u in 𝓝 t, n77_oo_Mfine s (f u) := by
  have hc : ∀ j : ℕ, ContinuousAt (fun u ↦ n34_l_yv (f u).1 (f u).2.2 * z9_Q (f u).1 ^ j) t := by
    intro j
    have h1 : ContinuousAt (fun u ↦ (f u).1) t := continuousAt_fst.comp hf
    have h3 : ContinuousAt (fun u ↦ (f u).2.2) t :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hf
    unfold n34_l_yv z9_Q
    fun_prop
  have hev : ∀ j ∈ Finset.range s.toNat, ∀ᶠ u in 𝓝 t,
      n34_l_yv (f u).1 (f u).2.2 * z9_Q (f u).1 ^ j ≠ 1 := fun j hj ↦
    (hc j).eventually_ne (h j (by simp at hj; omega))
  filter_upwards [(Filter.eventually_all_finset _).2 hev] with u hu j hj
  exact hu j (by simp; omega)

lemma n77_oo_Tfine_ev {w₁ w₂ : List n77_oo_Gen} {s : ℤ} {x a c : ℂ}
    (h₁ : n77_oo_wfine w₁ (x, a, c)) (h₂ : n77_oo_wfine w₂ (x, a, c))
    (hM : n77_oo_Mfine s (n77_oo_wact w₂ (x, a, c))) :
    ∀ᶠ d in 𝓝 c, n77_oo_wfine w₁ (x, a, d) ∧ n77_oo_wfine w₂ (x, a, d) ∧
      n77_oo_Mfine s (n77_oo_wact w₂ (x, a, d)) := by
  have hf : DifferentiableAt ℂ (fun d : ℂ ↦ (x, a, d)) c := by fun_prop
  filter_upwards [n77_oo_wfine_ev hf h₁, n77_oo_wfine_ev hf h₂,
    n77_oo_Mfine_ev (n77_oo_wOm_DA hf h₂).2.continuousAt hM] with d h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Extension in `c₀`**: the comparison identity at generic `c₀` near `c` gives it at `c`. -/
theorem n77_oo_ext_c {w₁ w₂ : List n77_oo_Gen} {s : ℤ} {x a c : ℂ}
    (h₁ : n77_oo_wfine w₁ (x, a, c)) (h₂ : n77_oo_wfine w₂ (x, a, c))
    (hM : n77_oo_Mfine s (n77_oo_wact w₂ (x, a, c))) {K : Set ℂ} (hK : K.Countable)
    (h : ∀ d, d ∉ K → n77_oo_wfine w₁ (x, a, d) → n77_oo_wfine w₂ (x, a, d) →
      n77_oo_wOm w₁ (x, a, d) = n77_oo_wOm w₂ (x, a, d) *
        n77_oo_MP 0 s (n77_oo_wact w₂ (x, a, d)).1 (n77_oo_wact w₂ (x, a, d)).2.1
          (n77_oo_wact w₂ (x, a, d)).2.2) :
    n77_oo_wOm w₁ (x, a, c) = n77_oo_wOm w₂ (x, a, c) *
      n77_oo_MP 0 s (n77_oo_wact w₂ (x, a, c)).1 (n77_oo_wact w₂ (x, a, c)).2.1
        (n77_oo_wact w₂ (x, a, c)).2.2 := by
  refine n77_oo_Yw_eq h₁ ?_
  ext i j
  refine eq_of_eventually_countable_compl (f := fun d ↦ n77_oo_Yw w₁ w₂ s (x, a, d) i j)
    ((n77_oo_Yw_DA (f := fun d ↦ (x, a, d)) (by fun_prop) h₁ h₂ hM i j).continuousAt) hK ?_
  filter_upwards [n77_oo_Tfine_ev h₁ h₂ hM] with d hd3 hdK
  obtain ⟨d1, d2, -⟩ := hd3
  show n77_oo_Yw w₁ w₂ s (x, a, d) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
  unfold n77_oo_Yw
  rw [← h d hdK d1 d2, Matrix.mul_nonsing_inv _ (n77_oo_wOm_unit d1)]

end MockTheta.N77
