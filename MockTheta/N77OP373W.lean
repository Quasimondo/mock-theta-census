module

public import MockTheta.N77OP373U
public import MockTheta.N39Res
public import QSeries.Analytic.SlitContinuation
import Mathlib.Tactic

/-!
# v275 Lemma P373 (ii) on the cut plane: the four shift laws of `W`

The four laws of `MockTheta.N77OP373U` continue from `Im x > 0` to `x ∈ ℂ \ (−∞, 0]`: for fixed
`(a, c₀)` both sides are holomorphic in `x` on the cut plane minus a countable set (the poles
`κ ∈ P` of `W` (`n39_W_mer`) and the zeros `y = 1` of the denominators of `𝐁_y`), and agree for
`Im x > 0` off a countable set; `QSeries.Analytic.eqOn_of_upper_slit` gives the rest.

* `n77_oo_W_sx`: `W(σ_xP) = W(P)·𝐀_y(P)`;
* `n77_oo_W_s1`: `W(σ₁P) = 𝐀_y(σ_x⁻¹S·P)·W(P)`;
* `n77_oo_W_tx`: `W(τ_xP) = W(P)·𝐁_y(P)`;
* `n77_oo_W_t1`: `W(τ₁P) = 𝐁_y(τ_x⁻¹S·P)·W(P)`;

each at every point of the cut plane where both `W`'s are given by their formula (`κ ∉ P` at `P` and
at the shifted point) and the `𝐁_y` involved has no pole.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N37
  MockTheta.N39 MockTheta.N54 QSeries.Analytic QSeries.Modular

/-! ### Tools -/

/-- Entrywise continuation of a matrix identity from the upper half plane. -/
lemma n77_oo_cont {V : Set ℂ} (hVo : IsOpen V) (hVs : V ⊆ slitPlane)
    (hVc : (slitPlane \ V).Countable) {F G : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hF : ∀ x ∈ V, n77_oo_DA F x) (hG : ∀ x ∈ V, n77_oo_DA G x) {C : Set ℂ} (hC : C.Countable)
    (h : ∀ x ∈ V, 0 < x.im → x ∉ C → F x = G x) : ∀ x ∈ V, F x = G x := by
  intro x hx
  ext i j
  exact eqOn_of_upper_slit (f := fun t ↦ F t i j) (g := fun t ↦ G t i j) hVo hVs hVc
    (fun t ht ↦ (hF t ht i j).differentiableWithinAt)
    (fun t ht ↦ (hG t ht i j).differentiableWithinAt) hC
    (fun t ht hti htC ↦ by rw [h t ht hti htC]) x hx

/-- `W` is holomorphic on `Ω = {x ∈ ℂ \ (−∞, 0], κ ∉ P}`, composed with a holomorphic map. -/
lemma n77_oo_W_DA {φ : ℂ → ℂ × ℂ × ℂ} {t : ℂ} (hφ : DifferentiableAt ℂ φ t)
    (ht : φ t ∈ n39_Om) : n77_oo_DA (fun s ↦ n54_y_W (φ s).1 (φ s).2.1 (φ s).2.2) t := by
  intro i j
  have h := ((n39_W_mer i j).1.differentiableAt (n39_Om_open.mem_nhds ht)).comp t hφ
  exact h

/-- Points of the `x`-slice with `c + rx + x/2 ∈ P(x)` form a countable set. -/
lemma n77_oo_Pbad (c : ℂ) (r : ℕ) (hc : ∀ n : ℕ, c ≠ n + 1 / 2) :
    {x : ℂ | c + r * x + x / 2 ∈ n34_mc_P x}.Countable := by
  refine (countable_range fun q : ℕ × ℕ ↦ (c - q.2 - 1 / 2) / ((q.1 : ℂ) - r)).mono ?_
  rintro x ⟨m, n, hmn⟩
  refine ⟨(m, n), ?_⟩
  have hm : (m : ℂ) - r ≠ 0 := by
    intro h0
    apply hc n
    have : (m : ℂ) = r := by linear_combination h0
    rw [this] at hmn
    linear_combination hmn
  simp only
  rw [div_eq_iff hm]
  linear_combination hmn

/-- `c ∉ ½ + ℕ` follows from `c + rx + x/2 ∉ P(x)` at one point. -/
lemma n77_oo_hc {x c : ℂ} (r : ℕ) (h : c + r * x + x / 2 ∉ n34_mc_P x) :
    ∀ n : ℕ, c ≠ n + 1 / 2 := by
  intro n hn
  exact h ⟨r, n, by rw [hn]; push_cast; ring⟩

lemma n77_oo_Om_iff {x a c₀ : ℂ} :
    (x, a, c₀) ∈ n39_Om ↔ x ∈ slitPlane ∧ c₀ + x / 2 ∉ n34_mc_P x := Iff.rfl

/-- `{x | y(x) = 1}` is countable. -/
lemma n77_oo_ybad (c₀ : ℂ) : {x : ℂ | n34_l_yv x c₀ = 1}.Countable := by
  refine (countable_range fun l : ℤ ↦ (l : ℂ) - c₀ - 1 / 2).mono ?_
  intro x hx
  simp only [mem_ofPred_eq] at hx
  rw [n77_oo_yv_eq] at hx
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 hx
  refine ⟨l, ?_⟩
  have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  apply mul_left_cancel₀ hpi
  linear_combination (-1 / 2 : ℂ) * hl

/-- `{x ≠ 0 | y(τ_x⁻¹S·P) = 1}` is countable when `c₀ ≠ −½`. -/
lemma n77_oo_yQbad (c₀ : ℂ) (hc : c₀ ≠ -1 / 2) :
    {x : ℂ | x ≠ 0 ∧ n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) = 1}.Countable := by
  refine (countable_range fun l : ℤ ↦ (c₀ + 1 / 2) / l).mono ?_
  rintro x ⟨hx0, hx⟩
  rw [n77_oo_yS x c₀ hx0, ← Complex.exp_add] at hx
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 hx
  refine ⟨l, ?_⟩
  have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e : (c₀ + 1 / 2) = l * x := by
    have := congrArg (· * x) hl
    field_simp at this
    linear_combination this / 2
  have hl0 : (l : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e; exact hc (by linear_combination e)
  simp only
  rw [e]; field_simp

/-- For `Im x > 0`, `{x | D(s₀) = 0}` is countable when `c₀ ∉ ½ + ℕ`. -/
lemma n77_oo_Dbad (c₀ : ℂ) (hc : ∀ n : ℕ, c₀ ≠ n + 1 / 2) :
    {x : ℂ | 0 < x.im ∧ z9_D x (n34_l_s x c₀ 0) = 0}.Countable := by
  refine (countable_range fun q : ℕ × ℤ ↦ (c₀ - q.1 - 1 / 2) / (q.2 : ℂ)).mono ?_
  rintro x ⟨hx, hD⟩
  obtain ⟨i, l, e⟩ := n39_bad_D hx hc hD
  exact ⟨(i, l), e.symm⟩

lemma n77_oo_isOpen_Om (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x : ℂ | (x, f x, g x) ∈ n39_Om} :=
  n39_Om_open.preimage (continuous_id.prodMk (hf.prodMk hg))

lemma n77_oo_DA_AP {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ} (hd : DifferentiableAt ℂ f t) :
    n77_oo_DA (fun s ↦ n77_oo_AP (f s).1 (f s).2.1 (f s).2.2) t := by
  have h1 : DifferentiableAt ℂ (fun s ↦ (f s).1) t := differentiableAt_fst.comp t hd
  have h2 : DifferentiableAt ℂ (fun s ↦ (f s).2.1) t :=
    (differentiableAt_fst.comp _ differentiableAt_snd).comp t hd
  have h3 : DifferentiableAt ℂ (fun s ↦ (f s).2.2) t :=
    (differentiableAt_snd.comp _ differentiableAt_snd).comp t hd
  exact n77_oo_DA_A (qf := fun s ↦ z9_Q (f s).1) (zf := fun s ↦ cexp (2 * π * I * (f s).2.1))
    (yf := fun s ↦ n34_l_yv (f s).1 (f s).2.2) (by unfold z9_Q; fun_prop) (by fun_prop)
    (by unfold n34_l_yv z9_Q; fun_prop) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (n54_y_yv_ne _ _)

lemma n77_oo_DA_BP {f : ℂ → ℂ × ℂ × ℂ} {t : ℂ} (hd : DifferentiableAt ℂ f t)
    (hy1 : n34_l_yv (f t).1 (f t).2.2 ≠ 1) :
    n77_oo_DA (fun s ↦ n77_oo_BP (f s).1 (f s).2.1 (f s).2.2) t := by
  have h1 : DifferentiableAt ℂ (fun s ↦ (f s).1) t := differentiableAt_fst.comp t hd
  have h2 : DifferentiableAt ℂ (fun s ↦ (f s).2.1) t :=
    (differentiableAt_fst.comp _ differentiableAt_snd).comp t hd
  have h3 : DifferentiableAt ℂ (fun s ↦ (f s).2.2) t :=
    (differentiableAt_snd.comp _ differentiableAt_snd).comp t hd
  exact n77_oo_DA_B (qf := fun s ↦ z9_Q (f s).1) (zf := fun s ↦ cexp (2 * π * I * (f s).2.1))
    (yf := fun s ↦ n34_l_yv (f s).1 (f s).2.2) (by unfold z9_Q; fun_prop) (by fun_prop)
    (by unfold n34_l_yv z9_Q; fun_prop) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hy1

/-- The map `x ↦ S·P` shifted, holomorphic off `0`. -/
lemma n77_oo_Smap_diff {t : ℂ} (ht : t ≠ 0) (a c₀ u v : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ ↦ (-1 / s, n37_Sa s a + u / s, n37_Sc s c₀ + v / s)) t := by
  unfold n37_Sa n37_Sc
  fun_prop (disch := exact ht)

/-! ### The four laws on the cut plane -/

/-- **`W(σ_xP) = W(P)·𝐀_y(P)`** on `ℂ × ℂ × (ℂ \ (−∞, 0])`, at every point with `κ ∉ P`. -/
theorem n77_oo_W_sx {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om) :
    n54_y_W x (a + x) c₀ = n54_y_W x a c₀ * n77_oo_AP x a c₀ := by
  set V : Set ℂ := {t | (t, a, c₀) ∈ n39_Om}
  have hc := n77_oo_hc 0 (by simpa using hP.2)
  refine n77_oo_cont (V := V) (F := fun t ↦ n54_y_W t (a + t) c₀)
    (G := fun t ↦ n54_y_W t a c₀ * n77_oo_AP t a c₀)
    (n77_oo_isOpen_Om (fun _ ↦ a) (fun _ ↦ c₀) continuous_const continuous_const)
    (fun t ht ↦ ht.1) ?_ ?_ ?_ (countable_empty (α := ℂ)) ?_ x hP
  · refine (n77_oo_Pbad c₀ 0 hc).mono fun t ht ↦ ?_
    simp only [Set.mem_sdiff, V, mem_ofPred_eq, n77_oo_Om_iff, not_and, not_not] at ht
    simpa using ht.2 ht.1
  · intro t ht
    exact n77_oo_W_DA (φ := fun s ↦ (s, a + s, c₀)) (by fun_prop) ht
  · intro t ht
    exact n77_oo_DA_mul (n77_oo_W_DA (φ := fun s ↦ (s, a, c₀)) (by fun_prop) ht)
      (n77_oo_DA_AP (f := fun s ↦ (s, a, c₀)) (by fun_prop))
  · intro t ht hti _
    exact n77_oo_W_sx_up hti a c₀ ht.2

/-- **`W(σ₁P) = 𝐀_y(σ_x⁻¹S·P)·W(P)`** on `ℂ × ℂ × (ℂ \ (−∞, 0])`, at every point with `κ ∉ P`;
`σ_x⁻¹S·P = (−1/x, (a − ½)/x + ½ + 1/x, (c₀ + ½)/x + ½)`. -/
theorem n77_oo_W_s1 {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om) :
    n54_y_W x (a + 1) c₀ =
      n77_oo_AP (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀) * n54_y_W x a c₀ := by
  set V : Set ℂ := {t | (t, a, c₀) ∈ n39_Om}
  have hc := n77_oo_hc 0 (by simpa using hP.2)
  refine n77_oo_cont (V := V) (F := fun t ↦ n54_y_W t (a + 1) c₀)
    (G := fun t ↦ n77_oo_AP (-1 / t) (n37_Sa t a + 1 / t) (n37_Sc t c₀) * n54_y_W t a c₀)
    (n77_oo_isOpen_Om (fun _ ↦ a) (fun _ ↦ c₀) continuous_const continuous_const)
    (fun t ht ↦ ht.1) ?_ ?_ ?_ (countable_empty (α := ℂ)) ?_ x hP
  · refine (n77_oo_Pbad c₀ 0 hc).mono fun t ht ↦ ?_
    simp only [Set.mem_sdiff, V, mem_ofPred_eq, n77_oo_Om_iff, not_and, not_not] at ht
    simpa using ht.2 ht.1
  · intro t ht
    exact n77_oo_W_DA (φ := fun s ↦ (s, a + 1, c₀)) (by fun_prop) ht
  · intro t ht
    have ht0 := slitPlane_ne_zero ht.1
    have hd := n77_oo_Smap_diff ht0 a c₀ 1 0
    simp only [zero_div, add_zero] at hd
    exact n77_oo_DA_mul
      (n77_oo_DA_AP (f := fun s ↦ (-1 / s, n37_Sa s a + 1 / s, n37_Sc s c₀)) hd)
      (n77_oo_W_DA (φ := fun s ↦ (s, a, c₀)) (by fun_prop) ht)
  · intro t ht hti _
    exact n77_oo_W_s1_up hti a c₀ ht.2

/-- **`W(τ_xP) = W(P)·𝐁_y(P)`** on `ℂ × ℂ × (ℂ \ (−∞, 0])`, at every point with `κ, κ + x ∉ P`
and `y ≠ 1`. -/
theorem n77_oo_W_tx {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om) (hP' : (x, a, c₀ + x) ∈ n39_Om)
    (hy1 : n34_l_yv x c₀ ≠ 1) :
    n54_y_W x a (c₀ + x) = n54_y_W x a c₀ * n77_oo_BP x a c₀ := by
  set V : Set ℂ := {t | (t, a, c₀) ∈ n39_Om} ∩ {t | (t, a, c₀ + t) ∈ n39_Om} ∩
    {t | n34_l_yv t c₀ ≠ 1}
  have hc := n77_oo_hc 0 (by simpa using hP.2)
  have hc' := n77_oo_hc 1 (by simpa [add_assoc] using hP'.2)
  have hVo : IsOpen V := by
    refine ((n77_oo_isOpen_Om (fun _ ↦ a) (fun _ ↦ c₀) continuous_const continuous_const).inter
      (n77_oo_isOpen_Om (fun _ ↦ a) (fun t ↦ c₀ + t) continuous_const
        (continuous_const.add continuous_id))).inter ?_
    exact isOpen_ne_fun (by unfold n34_l_yv z9_Q; fun_prop) continuous_const
  refine n77_oo_cont (V := V) (F := fun t ↦ n54_y_W t a (c₀ + t))
    (G := fun t ↦ n54_y_W t a c₀ * n77_oo_BP t a c₀) hVo (fun t ht ↦ ht.1.1.1) ?_ ?_ ?_
    (n77_oo_Dbad c₀ hc) ?_ x ⟨⟨hP, hP'⟩, hy1⟩
  · refine (((n77_oo_Pbad c₀ 0 hc).union (n77_oo_Pbad c₀ 1 hc')).union
      (n77_oo_ybad c₀)).mono fun t ht ↦ ?_
    simp only [Set.mem_sdiff, V, mem_inter_iff, mem_ofPred_eq, n77_oo_Om_iff, not_and_or,
      not_not] at ht
    obtain ⟨hs, h⟩ := ht
    rcases h with (h | h) | h
    · rcases h with h | h
      · exact absurd hs h
      · left; left; simpa using h
    · rcases h with h | h
      · exact absurd hs h
      · left; right; simpa [add_assoc] using h
    · right; exact h
  · intro t ht
    exact n77_oo_W_DA (φ := fun s ↦ (s, a, c₀ + s)) (by fun_prop) ht.1.2
  · intro t ht
    exact n77_oo_DA_mul (n77_oo_W_DA (φ := fun s ↦ (s, a, c₀)) (by fun_prop) ht.1.1)
      (n77_oo_DA_BP (f := fun s ↦ (s, a, c₀)) (by fun_prop) ht.2)
  · intro t ht hti htD
    have hD : z9_D t (n34_l_s t c₀ 0) ≠ 0 := fun h ↦ htD ⟨hti, h⟩
    exact n77_oo_W_tx_up hti a c₀ ht.1.1.2 (by simpa [add_assoc] using ht.1.2.2) ht.2 hD

/-- **`W(τ₁P) = 𝐁_y(τ_x⁻¹S·P)·W(P)`** on `ℂ × ℂ × (ℂ \ (−∞, 0])`, at every point with
`κ, κ + 1 ∉ P` and `y(τ_x⁻¹S·P) ≠ 1`; `τ_x⁻¹S·P = (−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½ + 1/x)`. -/
theorem n77_oo_W_t1 {x a c₀ : ℂ} (hP : (x, a, c₀) ∈ n39_Om) (hP' : (x, a, c₀ + 1) ∈ n39_Om)
    (hy1 : n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) ≠ 1) :
    n54_y_W x a (c₀ + 1) =
      n77_oo_BP (-1 / x) (n37_Sa x a) (n37_Sc x c₀ + 1 / x) * n54_y_W x a c₀ := by
  set yQ : ℂ → ℂ := fun t ↦ n34_l_yv (-1 / t) (n37_Sc t c₀ + 1 / t)
  set V : Set ℂ := {t | (t, a, c₀) ∈ n39_Om} ∩ {t | (t, a, c₀ + 1) ∈ n39_Om} ∩
    (slitPlane ∩ yQ ⁻¹' {1}ᶜ)
  have hc := n77_oo_hc 0 (by simpa using hP.2)
  have hc1 := n77_oo_hc 0 (by simpa using hP'.2)
  have hx0 := slitPlane_ne_zero hP.1
  have hcm : c₀ ≠ -1 / 2 := by
    intro h; apply hy1
    rw [n77_oo_yS x c₀ hx0, ← Complex.exp_add, h]
    rw [show -(π * I / x) + 2 * π * I * (-1 / 2 + 1) / x = 0 by field_simp; ring, Complex.exp_zero]
  have hyQ : ContinuousOn yQ slitPlane := by
    intro t ht
    have ht0 := slitPlane_ne_zero ht
    refine ContinuousAt.continuousWithinAt ?_
    simp only [yQ, n34_l_yv, z9_Q, n37_Sc]
    fun_prop (disch := exact ht0)
  have hVo : IsOpen V := by
    refine ((n77_oo_isOpen_Om (fun _ ↦ a) (fun _ ↦ c₀) continuous_const continuous_const).inter
      (n77_oo_isOpen_Om (fun _ ↦ a) (fun _ ↦ c₀ + 1) continuous_const
        continuous_const)).inter ?_
    exact hyQ.isOpen_inter_preimage isOpen_slitPlane isOpen_compl_singleton
  refine n77_oo_cont (V := V) (F := fun t ↦ n54_y_W t a (c₀ + 1))
    (G := fun t ↦ n77_oo_BP (-1 / t) (n37_Sa t a) (n37_Sc t c₀ + 1 / t) * n54_y_W t a c₀) hVo
    (fun t ht ↦ ht.1.1.1) ?_ ?_ ?_ (n77_oo_Dbad c₀ hc) ?_ x ⟨⟨hP, hP'⟩, hP.1, hy1⟩
  · refine (((n77_oo_Pbad c₀ 0 hc).union (n77_oo_Pbad (c₀ + 1) 0 hc1)).union
      (n77_oo_yQbad c₀ hcm)).mono fun t ht ↦ ?_
    simp only [Set.mem_sdiff, V, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_compl_iff,
      mem_singleton_iff, n77_oo_Om_iff, not_and_or, not_not] at ht
    obtain ⟨hs, h⟩ := ht
    rcases h with (h | h) | h | h
    · rcases h with h | h
      · exact absurd hs h
      · left; left; simpa using h
    · rcases h with h | h
      · exact absurd hs h
      · left; right; simpa using h
    · exact absurd hs h
    · right; exact ⟨slitPlane_ne_zero hs, h⟩
  · intro t ht
    exact n77_oo_W_DA (φ := fun s ↦ (s, a, c₀ + 1)) (by fun_prop) ht.1.2
  · intro t ht
    have ht0 := slitPlane_ne_zero ht.1.1.1
    have hd := n77_oo_Smap_diff ht0 a c₀ 0 1
    simp only [zero_div, add_zero] at hd
    exact n77_oo_DA_mul
      (n77_oo_DA_BP (f := fun s ↦ (-1 / s, n37_Sa s a, n37_Sc s c₀ + 1 / s)) hd ht.2.2)
      (n77_oo_W_DA (φ := fun s ↦ (s, a, c₀)) (by fun_prop) ht.1.1)
  · intro t ht hti htD
    have hD : z9_D t (n34_l_s t c₀ 0) ≠ 0 := fun h ↦ htD ⟨hti, h⟩
    exact n77_oo_W_t1_up hti a c₀ ht.1.1.2 (by simpa using ht.1.2.2) hD ht.2.2

end MockTheta.N77
