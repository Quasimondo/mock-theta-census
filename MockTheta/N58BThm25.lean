module

public import MockTheta.N58BLemmaB
public import MockTheta.N54FThm23
import Mathlib.Tactic

/-!
# Theorem 25 of v33: the natural boundary

* `n58_eq_of_inter`: the identity theorem on a preconnected open set from an open subset;
* `n58_core`: a holomorphic function on `ℂ × W` that agrees with `𝐒` on `W ∩ V` (`V` open in
  `ℂ \ (−∞, 0]`) satisfies the two difference equations and the determinant formula on `W`, so
  `W` contains no point `−h/k` (Lemma B);
* `n58_noext_S`, `n58_noext_Sc`, `n58_noext_Om`, `n58_noext_Om1`: Theorem 25 (i), (ii), (iii)
  for one side `V` of the real axis;
* `n58_theorem25`: **Theorem 25** of v33.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular
  QSeries.Analytic

/-- The identity theorem on a preconnected open set `W` from an open set `V` meeting `W`. -/
lemma n58_eq_of_inter {W V : Set ℂ} (hW : IsOpen W) (hc : IsPreconnected W) (hV : IsOpen V)
    {x₂ : ℂ} (hx₂ : x₂ ∈ W ∩ V) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f W)
    (hg : DifferentiableOn ℂ g W) (h : ∀ x ∈ W ∩ V, f x = g x) {x : ℂ} (hx : x ∈ W) :
    f x = g x := by
  have hev : f =ᶠ[𝓝 x₂] g := by
    filter_upwards [(hW.inter hV).mem_nhds hx₂] with y hy using h y hy
  exact (hf.analyticOnNhd hW).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hW) hc
    hx₂.1 hev hx

lemma n58_C_holo0 (a : ℂ) (k j : Fin 3) :
    DifferentiableOn ℂ (fun x : ℂ ↦ n58_C x a k j) {x | x ≠ 0} := by
  intro x hx0
  have hx0 : x ≠ 0 := hx0
  have hp : DifferentiableAt ℂ (fun x : ℂ ↦ n21_p x) x := by
    unfold n21_p qOf; fun_prop (disch := assumption)
  have hpT : DifferentiableAt ℂ (fun x : ℂ ↦ n21_p x / n27_d_T x a) x := by
    unfold n27_d_T
    refine hp.div (hp.mul ?_) (mul_ne_zero (n21_p_ne x) (Complex.exp_ne_zero _))
    fun_prop (disch := assumption)
  refine DifferentiableAt.differentiableWithinAt ?_
  fin_cases k <;> fin_cases j <;> simp [n58_C] <;> fun_prop

lemma n58_detS_holo0 (a : ℂ) : DifferentiableOn ℂ (fun x ↦ n33_detS x a) {x | x ≠ 0} := by
  intro x hx0
  have hx0 : x ≠ 0 := hx0
  have hi : DifferentiableAt ℂ (fun x : ℂ ↦ x⁻¹) x := differentiableAt_inv hx0
  have e : (fun x ↦ n33_detS x a) = fun x : ℂ ↦ -(I / 2 * x⁻¹) * qOf (-(7 * x / 6)) *
      qOf (7 / 12 * (-1 * x⁻¹) / 2) *
        cexp (-(3 * π * I * a) + π * I * a * x⁻¹ - π * I * a ^ 2 * x⁻¹) := by
    funext x; unfold n33_detS; congr 2; ring_nf
  rw [e]; unfold qOf
  exact DifferentiableAt.differentiableWithinAt (by fun_prop)

/-- The core of Theorem 25 (i). Let `W` be open and preconnected, `0 ∉ W`, `−h/k ∈ W`, and `V`
open in `ℂ \ (−∞, 0]` with `W ∩ V ≠ ∅`. No function holomorphic on `ℂ × W` agrees with `𝐒` on
`ℂ × (W ∩ V)`. -/
theorem n58_core {h k : ℕ} (hh : 0 < h) (hk : 0 < k) {W V : Set ℂ} (hW : IsOpen W)
    (hc : IsPreconnected W) (hW0 : ∀ x ∈ W, x ≠ 0) (hV : IsOpen V) (hVs : V ⊆ slitPlane)
    {x₂ : ℂ} (hx₂ : x₂ ∈ W ∩ V) (hx₀ : -(h : ℂ) / k ∈ W)
    {S : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hS : ∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ S p.2 p.1 i j) (univ ×ˢ W))
    (hagree : ∀ x ∈ W ∩ V, ∀ a, S x a = n33_S x a) : False := by
  have hSx : ∀ (c κ : ℂ) (i j : Fin 3), DifferentiableOn ℂ (fun x ↦ S x (c + κ * x) i j) W :=
    fun c κ i j ↦ (hS i j).comp (f := fun x : ℂ ↦ (c + κ * x, x)) (by fun_prop)
      fun x hx ↦ ⟨mem_univ _, hx⟩
  have hS0 : ∀ (a : ℂ) (i j : Fin 3), DifferentiableOn ℂ (fun x ↦ S x a i j) W :=
    fun a i j ↦ by simpa using hSx a 0 i j
  have hW0' : W ⊆ {x | x ≠ 0} := hW0
  have ID := fun {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f W) (hg : DifferentiableOn ℂ g W)
    (h : ∀ x ∈ W ∩ V, f x = g x) {x : ℂ} (hx : x ∈ W) ↦ n58_eq_of_inter hW hc hV hx₂ hf hg h hx
  -- the first relation
  have rel1 : ∀ x ∈ W, ∀ a, S x (a + x) = S x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) := by
    intro x hx a
    ext i j
    refine ID (f := fun x ↦ S x (a + x) i j)
      (g := fun x ↦ (S x a * n54_f_A (qOf x) (cexp (2 * π * I * a))) i j) ?_ ?_ ?_ hx
    · simpa using hSx a 1 i j
    · have hA := fun k ↦ (n58_A_holo (cexp (2 * π * I * a)) k j).differentiableOn (s := W)
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      exact (((hS0 a i 0).mul (hA 0)).add ((hS0 a i 1).mul (hA 1))).add ((hS0 a i 2).mul (hA 2))
    · intro y hy
      rw [hagree y hy, hagree y hy, n58_S_A (hVs hy.2)]
  -- the second relation
  have rel2 : ∀ x ∈ W, ∀ a, S x (a + 1) = n58_C x a * S x a := by
    intro x hx a
    ext i j
    refine ID (f := fun x ↦ S x (a + 1) i j) (g := fun x ↦ (n58_C x a * S x a) i j) ?_ ?_ ?_ hx
    · exact hS0 (a + 1) i j
    · have hC := fun k ↦ (n58_C_holo0 a i k).mono hW0'
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      exact (((hC 0).mul (hS0 a 0 j)).add ((hC 1).mul (hS0 a 1 j))).add ((hC 2).mul (hS0 a 2 j))
    · intro y hy
      rw [hagree y hy, hagree y hy, n58_S_C (hVs hy.2)]
  -- the first column
  have col : ∀ x ∈ W, ∀ a, S x a 0 0 = 1 ∧ S x a 1 0 = 0 ∧ S x a 2 0 = 0 := by
    intro x hx a
    refine ⟨ID (f := fun x ↦ S x a 0 0) (g := fun _ ↦ 1) (hS0 a 0 0) (differentiableOn_const _)
      (fun y hy ↦ by simp [hagree y hy, n33_S]) hx,
      ID (f := fun x ↦ S x a 1 0) (g := fun _ ↦ 0) (hS0 a 1 0) (differentiableOn_const _)
      (fun y hy ↦ by simp [hagree y hy, n33_S]) hx,
      ID (f := fun x ↦ S x a 2 0) (g := fun _ ↦ 0) (hS0 a 2 0) (differentiableOn_const _)
      (fun y hy ↦ by simp [hagree y hy, n33_S]) hx⟩
  -- the determinant
  have hdet : ∀ x ∈ W, ∀ a, (S x a).det = n33_detS x a := by
    intro x hx a
    refine ID (f := fun x ↦ (S x a).det) (g := fun x ↦ n33_detS x a) ?_
      ((n58_detS_holo0 a).mono hW0') (fun y hy ↦ by
        rw [hagree y hy, n33_det_S_eq (hVs hy.2)]) hx
    have h := hS0 a
    simp only [Matrix.det_fin_three]
    fun_prop (disch := assumption)
  -- Lemma B at `x₀ = −h/k`
  set x₀ : ℂ := -(h : ℂ) / k
  refine n58_lemmaB hh hk ⟨fun a ↦ Matrix.of fun i j : Fin 2 ↦ S x₀ a i.succ j.succ,
    fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨c0, c1, c2⟩ := col x₀ hx₀ a
    have e := hdet x₀ hx₀ a
    rw [Matrix.det_fin_three, c0, c1, c2] at e
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show S x₀ a 1 1 * S x₀ a 2 2 - S x₀ a 1 2 * S x₀ a 2 1 = n33_detS x₀ a by
      rw [← e]; ring]
    exact n33_detS_ne (hW0 _ hx₀) a
  · obtain ⟨-, c1, c2⟩ := col x₀ hx₀ a
    have e := rel1 x₀ hx₀ a
    ext i j
    have ei := congrFun (congrFun e i.succ) j.succ
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, n54_f_A, n58_Ab, c1, c2]
        at ei ⊢ <;> exact ei
  · have e := rel2 x₀ hx₀ a
    ext i j
    have ei := congrFun (congrFun e i.succ) j.succ
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, n58_C, n58_Cb] at ei ⊢ <;>
      exact ei

/-! ### The two sides of the real axis -/

/-- `{Im x > 0}` and `{Im x < 0}`. -/
def n58_sides : Set (Set ℂ) := {{x | 0 < x.im}, {x | x.im < 0}}

lemma n58_side_open {V : Set ℂ} (hV : V ∈ n58_sides) : IsOpen V := by
  rcases hV with rfl | rfl
  · exact isOpen_lt continuous_const continuous_im
  · exact isOpen_lt continuous_im continuous_const

lemma n58_side_im {V : Set ℂ} (hV : V ∈ n58_sides) {y : ℂ} (hy : y ∈ V) : y.im ≠ 0 := by
  rcases hV with rfl | rfl
  · exact (show 0 < y.im from hy).ne'
  · exact (show y.im < 0 from hy).ne

lemma n58_side_slit {V : Set ℂ} (hV : V ∈ n58_sides) {y : ℂ} (hy : y ∈ V) : y ∈ slitPlane :=
  Or.inr (n58_side_im hV hy)

lemma n58_side_negslit {V : Set ℂ} (hV : V ∈ n58_sides) {y : ℂ} (hy : y ∈ V) :
    -y ∈ slitPlane :=
  Or.inr (by simpa using n58_side_im hV hy)

lemma n58_side_ball {V : Set ℂ} (hV : V ∈ n58_sides) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (ball (c : ℂ) r ∩ V).Nonempty := by
  have hn : ‖((r / 2 : ℝ) : ℂ) * I‖ < r := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  rcases hV with rfl | rfl
  · refine ⟨c + ((r / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hn
    · show 0 < (_ : ℂ).im
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
      linarith
  · refine ⟨c - ((r / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hn
    · show (_ : ℂ).im < 0
      simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]
      linarith

lemma n58_side_negconj {V : Set ℂ} (hV : V ∈ n58_sides) {y : ℂ} (hy : y ∈ V) : -conj y ∈ V := by
  rcases hV with rfl | rfl <;> simpa using hy

lemma n58_side_psi {V : Set ℂ} (hV : V ∈ n58_sides) {y : ℂ} (hy : y ∈ V) :
    y / (1 - 2 * y) ∈ V := by
  have hw : (1 - 2 * y) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact n58_side_im hV hy this
  have hn : 0 < normSq (1 - 2 * y) := normSq_pos.2 hw
  have e : (y / (1 - 2 * y)).im = y.im / normSq (1 - 2 * y) := by
    rw [div_im]
    simp only [sub_re, one_re, mul_re, sub_im, one_im, mul_im, re_ofNat, im_ofNat]
    field_simp
    ring
  rcases hV with rfl | rfl
  · show 0 < _; rw [e]; exact div_pos hy hn
  · show _ < 0; rw [e]; exact div_neg_of_neg_of_pos hy hn

lemma n58_ball {U : Set ℂ} (hU : IsOpen U) {c : ℝ} (hc : (c : ℂ) ∈ U) {b : ℝ} (hb : 0 < b) :
    ∃ r > 0, r ≤ b ∧ ball (c : ℂ) r ⊆ U := by
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.1 hU _ hc
  exact ⟨min r₀ b, lt_min hr₀ hb, min_le_right _ _,
    (ball_subset_ball (min_le_left _ _)).trans hsub⟩

lemma n58_ball_re {c r : ℝ} {x : ℂ} (hx : x ∈ ball (c : ℂ) r) : |x.re - c| < r := by
  have h := Complex.abs_re_le_norm (x - c)
  rw [mem_ball, dist_eq_norm] at hx
  simp only [sub_re, ofReal_re] at h
  linarith

/-! ### Theorem 25 (i) -/

/-- Theorem 25 (i) for `𝐒` on one side `V` of the axis. -/
theorem n58_noext_S {U V : Set ℂ} (hU : IsOpen U) {x₁ : ℝ} (hx₁ : x₁ < 0) (hx₁U : (x₁ : ℂ) ∈ U)
    (hV : V ∈ n58_sides) :
    ¬ ∃ S : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ S p.2 p.1 i j) (univ ×ˢ U)) ∧
      ∀ x ∈ U ∩ V, ∀ a, S x a = n33_S x a := by
  rintro ⟨S, hS, hag⟩
  obtain ⟨r, hr, hrb, hsub⟩ := n58_ball hU hx₁U (neg_pos.2 hx₁)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x₁ < x₁ + r by linarith)
  have hq0 : q < 0 := by
    have : (q : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hnum : q.num < 0 := Rat.num_neg.2 hq0
  have hcast : -((q.num.natAbs : ℕ) : ℂ) / ((q.den : ℕ) : ℂ) = ((q : ℝ) : ℂ) := by
    have e : ((q.num.natAbs : ℕ) : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos hnum.le
    have e' : ((q.num.natAbs : ℕ) : ℂ) = -(q.num : ℂ) := by
      rw [← Int.cast_natCast, e, Int.cast_neg]
    rw [Complex.ofReal_ratCast, Rat.cast_def, e', neg_neg]
  obtain ⟨x₂, hx₂⟩ := n58_side_ball hV x₁ hr
  refine n58_core (h := q.num.natAbs) (k := q.den) (Int.natAbs_pos.2 hnum.ne) q.pos
    isOpen_ball (convex_ball _ _).isPreconnected ?_ (n58_side_open hV)
    (fun y hy ↦ n58_side_slit hV hy) hx₂ ?_ (fun i j ↦ (hS i j).mono (prod_mono subset_rfl hsub))
    (fun x hx a ↦ hag x ⟨hsub hx.1, hx.2⟩ a)
  · intro x hx h0
    have := n58_ball_re hx
    rw [h0, zero_re] at this
    rw [abs_lt] at this
    linarith
  · rw [hcast, mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- Theorem 25 (i) for `𝐒ᶜ` on one side `V` of the axis (by reflection). -/
theorem n58_noext_Sc {U V : Set ℂ} (hU : IsOpen U) {x₁ : ℝ} (hx₁ : 0 < x₁)
    (hx₁U : (x₁ : ℂ) ∈ U) (hV : V ∈ n58_sides) :
    ¬ ∃ S : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ S p.2 p.1 i j) (univ ×ˢ U)) ∧
      ∀ x ∈ U ∩ V, ∀ a, S x a = n54_f_Sc x a := by
  rintro ⟨S, hS, hag⟩
  refine n58_noext_S (U := (fun x ↦ -conj x) ⁻¹' U) (V := V)
    (hU.preimage (Complex.continuous_conj.neg)) (x₁ := -x₁) (by linarith) ?_ hV
    ⟨fun x a ↦ (S (-conj x) (-conj a)).map conj, fun i j ↦ ?_, fun x hx a ↦ ?_⟩
  · simpa using hx₁U
  · have hG : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ S (-q.2) (-q.1) i j)
        (univ ×ˢ (Neg.neg ⁻¹' U)) :=
      (hS i j).comp (f := fun q : ℂ × ℂ ↦ (-q.1, -q.2)) (by fun_prop)
        (by rintro ⟨a, x⟩ ⟨-, hx⟩; exact ⟨mem_univ _, hx⟩)
    have hopen : IsOpen ((univ : Set ℂ) ×ˢ (Neg.neg ⁻¹' U)) :=
      isOpen_univ.prod (hU.preimage continuous_neg)
    refine (differentiableOn_conj_conj_prod hopen hG).congr_mono ?_ ?_
    · rintro ⟨a, x⟩ -
      simp [conjPair]
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      exact ⟨mem_univ _, by simpa [conjPair] using hx⟩
  · have h1 : -conj x ∈ U ∩ V := ⟨hx.1, n58_side_negconj hV hx.2⟩
    show (S (-conj x) (-conj a)).map conj = n33_S x a
    rw [hag _ h1, n54_f_Sc]
    ext i j
    simp

/-! ### Theorem 25 (ii) -/

/-- Theorem 25 (ii) on one side `V` of the axis. -/
theorem n58_noext_Om {U V : Set ℂ} (hU : IsOpen U) {x₁ : ℝ} (hx₁ : x₁ < -(1 / 2))
    (hx₁U : (x₁ : ℂ) ∈ U) (hV : V ∈ n58_sides) :
    ¬ ∃ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j) (univ ×ˢ U)) ∧
      ∀ x ∈ U ∩ V, ∀ a, Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x)) := by
  rintro ⟨Ω, hΩ, hag⟩
  obtain ⟨r, hr, hrb, hsub⟩ := n58_ball hU hx₁U (show 0 < -x₁ by linarith)
  have hBre : ∀ x ∈ ball (x₁ : ℂ) r, -x ∈ slitPlane := by
    intro x hx
    have := n58_ball_re hx
    rw [abs_lt] at this
    exact Or.inl (by simp only [neg_re]; linarith)
  set U' : Set ℂ := {y | 1 - 2 * y ≠ 0} ∩ (fun y ↦ y / (1 - 2 * y)) ⁻¹' ball (x₁ : ℂ) r
  have hU' : IsOpen U' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (by fun_prop) (by fun_prop))
      isOpen_ball
    intro y hy
    have hy : 1 - 2 * y ≠ 0 := hy
    have : ContinuousAt (fun y : ℂ ↦ y / (1 - 2 * y)) y := by fun_prop (disch := exact hy)
    exact this.continuousWithinAt
  have h1 : (1 : ℂ) + 2 * x₁ ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + 2 * x₁ ≠ 0 by linarith)
  have hx₁' : 0 < x₁ / (1 + 2 * x₁) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hf : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (p.1 / (1 - 2 * p.2), p.2 / (1 - 2 * p.2)))
      (univ ×ˢ U') := by
    rintro ⟨b, y⟩ ⟨-, hy, -⟩
    have hy : 1 - 2 * y ≠ 0 := hy
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.prodMk (by fun_prop (disch := simpa using hy))
      (by fun_prop (disch := simpa using hy))
  refine n58_noext_Sc hU' hx₁' ?_ hV ⟨fun y b ↦ n54_f_Sc (y / (1 - 2 * y)) (b / (1 - 2 * y)) *
    Ω (y / (1 - 2 * y)) (b / (1 - 2 * y)), fun i j ↦ ?_, fun y hy b ↦ ?_⟩
  · have e : (1 : ℂ) - 2 * ((x₁ / (1 + 2 * x₁) : ℝ) : ℂ) = 1 / (1 + 2 * x₁) := by
      push_cast; field_simp; ring
    refine ⟨?_, ?_⟩
    · show 1 - 2 * _ ≠ 0
      rw [e]; exact one_div_ne_zero h1
    · show ((x₁ / (1 + 2 * x₁) : ℝ) : ℂ) / (1 - 2 * ((x₁ / (1 + 2 * x₁) : ℝ) : ℂ)) ∈
        ball (x₁ : ℂ) r
      rw [e]
      convert mem_ball_self hr using 1
      have h1' : (1 : ℂ) + x₁ * 2 ≠ 0 := by rw [mul_comm]; exact h1
      push_cast; field_simp
  · have hSc : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
        n54_f_Sc (p.2 / (1 - 2 * p.2)) (p.1 / (1 - 2 * p.2)) k l) (univ ×ˢ U') := fun k l ↦
      (n54_f_Sc_holo k l).comp
        (f := fun p : ℂ × ℂ ↦ (p.1 / (1 - 2 * p.2), p.2 / (1 - 2 * p.2))) hf (by
        rintro ⟨b, y⟩ ⟨-, -, hy⟩; exact ⟨mem_univ _, hBre _ hy⟩)
    have hO : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
        Ω (p.2 / (1 - 2 * p.2)) (p.1 / (1 - 2 * p.2)) k l) (univ ×ˢ U') := fun k l ↦
      (hΩ k l).comp (f := fun p : ℂ × ℂ ↦ (p.1 / (1 - 2 * p.2), p.2 / (1 - 2 * p.2))) hf
        (by rintro ⟨b, y⟩ ⟨-, -, hy⟩; exact ⟨mem_univ _, hsub hy⟩)
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((hSc i 0).mul (hO 0 j)).add ((hSc i 1).mul (hO 1 j))).add ((hSc i 2).mul (hO 2 j))
  · obtain ⟨⟨hy0, hyB⟩, hyV⟩ := hy
    have hy0 : 1 - 2 * y ≠ 0 := hy0
    set x := y / (1 - 2 * y)
    set a := b / (1 - 2 * y)
    have hxV : x ∈ V := n58_side_psi hV hyV
    have hx : x ∈ U ∩ V := ⟨hsub hyB, hxV⟩
    have hOm : Ω x a = n54_f_Om2 x a := by
      rw [hag x hx a]
      exact (n54_f_Om3_eq_Om (n58_side_slit hV hxV) a).symm.trans
        (n54_f_Om3_eq_Om2 (Or.inl (n58_side_im hV hxV)) a)
    have hu : IsUnit (n54_f_Sc x a).det :=
      isUnit_iff_ne_zero.2 (n54_f_Sc_det_ne (n58_side_negslit hV hxV) a)
    have e1 : 1 + 2 * x = 1 / (1 - 2 * y) := by
      simp only [x]; field_simp; ring
    have hy0' : 1 - y * 2 ≠ 0 := by rw [mul_comm]; exact hy0
    have exp : n54_f_xp x = y := by
      rw [n54_f_xp, e1]; simp only [x]; field_simp
    have eap : n54_f_ap x a = b := by
      rw [n54_f_ap, e1]; simp only [a]; field_simp
    show n54_f_Sc x a * Ω x a = n54_f_Sc y b
    rw [hOm, n54_f_Om2, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, exp, eap]

/-! ### Theorem 25 (iii) -/

/-- Theorem 25 (iii) on one side `V` of the axis. -/
theorem n58_noext_Om1 {U V : Set ℂ} (hU : IsOpen U) {x₁ : ℝ} (hx₁ : x₁ ≠ 0)
    (hx₁U : (x₁ : ℂ) ∈ U) (hV : V ∈ n58_sides) :
    ¬ ∃ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j) (univ ×ˢ U)) ∧
      ∀ x ∈ U ∩ V, ∀ a, Ω x a = (n33_S x a)⁻¹ * n54_f_Sc x (-a) := by
  rintro ⟨Ω, hΩ, hag⟩
  rcases hx₁.lt_or_gt with hneg | hpos
  · -- `x₁ < 0`: `𝐒(a, x) = 𝐒ᶜ(−a, x)·Ω₋₁⁻¹` would continue
    obtain ⟨r, hr, hrb, hsub⟩ := n58_ball hU hx₁U (neg_pos.2 hneg)
    set B := ball (x₁ : ℂ) r
    have hBre : ∀ x ∈ B, -x ∈ slitPlane ∧ x ≠ 0 := by
      intro x hx
      have := n58_ball_re hx
      rw [abs_lt] at this
      refine ⟨Or.inl (by simp only [neg_re]; linarith), fun h ↦ ?_⟩
      rw [h, zero_re] at this
      linarith
    have hΩB : ∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j) (univ ×ˢ B) :=
      fun i j ↦ (hΩ i j).mono (prod_mono subset_rfl hsub)
    obtain ⟨x₂, hx₂⟩ := n58_side_ball hV x₁ hr
    have hScx : ∀ (a : ℂ) (k l : Fin 3), DifferentiableOn ℂ (fun x ↦ n54_f_Sc x a k l) B :=
      fun a k l ↦ (n54_f_Sc_holo k l).comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop)
        fun x hx ↦ ⟨mem_univ _, (hBre x hx).1⟩
    have hdet : ∀ x ∈ B, ∀ a, (Ω x a).det = (n54_f_Sc x (-a)).det * (n33_detS x a)⁻¹ := by
      intro x hx a
      refine n58_eq_of_inter isOpen_ball (convex_ball _ _).isPreconnected (n58_side_open hV)
        hx₂ (f := fun x ↦ (Ω x a).det)
        (g := fun x ↦ (n54_f_Sc x (-a)).det * (n33_detS x a)⁻¹) ?_ ?_ ?_ hx
      · have h := fun k l ↦ (hΩB k l).comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop)
          fun x hx ↦ ⟨mem_univ _, hx⟩
        simp only [Function.comp_def] at h
        simp only [Matrix.det_fin_three]
        fun_prop (disch := assumption)
      · have h := hScx (-a)
        have hd : DifferentiableOn ℂ (fun x ↦ (n33_detS x a)⁻¹) B :=
          ((n58_detS_holo0 a).mono fun x hx ↦ (hBre x hx).2).inv
            fun x hx ↦ n33_detS_ne (hBre x hx).2 a
        simp only [Matrix.det_fin_three]
        fun_prop (disch := assumption)
      · intro y hy
        rw [hag y ⟨hsub hy.1, hy.2⟩ a, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          n33_det_S_eq (n58_side_slit hV hy.2), mul_comm]
    have hdet0 : ∀ p ∈ (univ : Set ℂ) ×ˢ B, (Ω p.2 p.1).det ≠ 0 := by
      rintro ⟨a, x⟩ ⟨-, hx⟩
      rw [hdet x hx a]
      exact mul_ne_zero (n54_f_Sc_det_ne (hBre x hx).1 _)
        (inv_ne_zero (n33_detS_ne (hBre x hx).2 a))
    refine n58_noext_S isOpen_ball hneg (mem_ball_self hr) hV
      ⟨fun x a ↦ n54_f_Sc x (-a) * (Ω x a)⁻¹, fun i j ↦ ?_, fun x hx a ↦ ?_⟩
    · have hSc : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_Sc p.2 (-p.1) k l)
          (univ ×ˢ B) := fun k l ↦
        (n54_f_Sc_holo k l).comp (f := fun p : ℂ × ℂ ↦ (-p.1, p.2)) (by fun_prop)
          (by rintro ⟨a, x⟩ ⟨-, hx⟩; exact ⟨mem_univ _, (hBre x hx).1⟩)
      have hI := differentiableOn_inv_fin_three (M := fun p : ℂ × ℂ ↦ Ω p.2 p.1) hΩB hdet0
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      exact (((hSc i 0).mul (hI 0 j)).add ((hSc i 1).mul (hI 1 j))).add
        ((hSc i 2).mul (hI 2 j))
    · have hxs := n58_side_slit hV hx.2
      have hu1 : IsUnit (n33_S x a).det := isUnit_iff_ne_zero.2 (n54_f_S_det_ne hxs a)
      have hu2 : IsUnit (n54_f_Sc x (-a)).det :=
        isUnit_iff_ne_zero.2 (n54_f_Sc_det_ne (n58_side_negslit hV hx.2) _)
      show n54_f_Sc x (-a) * (Ω x a)⁻¹ = n33_S x a
      rw [hag x ⟨hsub hx.1, hx.2⟩ a, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu1,
        ← mul_assoc, Matrix.mul_nonsing_inv _ hu2, one_mul]
  · -- `x₁ > 0`: `𝐒ᶜ(−a, x) = 𝐒(a, x)·Ω₋₁` would continue
    obtain ⟨r, hr, hrb, hsub⟩ := n58_ball hU hx₁U hpos
    set B := ball (x₁ : ℂ) r
    have hBs : ∀ x ∈ B, x ∈ slitPlane := by
      intro x hx
      have := n58_ball_re hx
      rw [abs_lt] at this
      exact Or.inl (by linarith)
    refine n58_noext_Sc isOpen_ball hpos (mem_ball_self hr) hV
      ⟨fun x b ↦ n33_S x (-b) * Ω x (-b), fun i j ↦ ?_, fun x hx b ↦ ?_⟩
    · have hS : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_S p.2 (-p.1) k l)
          (univ ×ˢ B) := fun k l ↦
        (n33_S_holo k l).comp (f := fun p : ℂ × ℂ ↦ (-p.1, p.2)) (by fun_prop)
          (by rintro ⟨a, x⟩ ⟨-, hx⟩; exact ⟨mem_univ _, hBs x hx⟩)
      have hO : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 (-p.1) k l)
          (univ ×ˢ B) := fun k l ↦
        (hΩ k l).comp (f := fun p : ℂ × ℂ ↦ (-p.1, p.2)) (by fun_prop)
          (by rintro ⟨a, x⟩ ⟨-, hx⟩; exact ⟨mem_univ _, hsub hx⟩)
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      exact (((hS i 0).mul (hO 0 j)).add ((hS i 1).mul (hO 1 j))).add ((hS i 2).mul (hO 2 j))
    · have hu : IsUnit (n33_S x (-b)).det :=
        isUnit_iff_ne_zero.2 (n54_f_S_det_ne (hBs x hx.1) _)
      show n33_S x (-b) * Ω x (-b) = n54_f_Sc x b
      rw [hag x ⟨hsub hx.1, hx.2⟩, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, neg_neg]

/-! ### Theorem 25 -/

/-- **Theorem 25** of v33.
(i) Let `x₁ < 0` and `U` a disc around `x₁` that does not contain `0`. There is no function
holomorphic on `ℂ × U` that agrees with `𝐒(a, x)` for `Im x > 0` (or for `Im x < 0`). The same
holds for `𝐒ᶜ` and `x₁ > 0`.
(ii) Let `x₁ < −½`. There is no function holomorphic in `(a, x)` on `ℂ × U`, `U` a disc around
`x₁`, that agrees with `Ω_γ(a, x)` on one side of the real axis.
(iii) The same holds for `Ω₋₁(a, x) = 𝐒(a, x)⁻¹·𝐒ᶜ(−a, x)` at every real `x₁ ≠ 0`.

Scope: `𝐒 = n33_S`, `𝐒ᶜ = n54_f_Sc`, `Ω_γ(a, x) = 𝐒(a, x)⁻¹·𝐒(a′, x′)`, `x′ = x/(1 + 2x)`,
`a′ = a/(1 + 2x)` (Theorem 21 of v30; on both sides of the axis this is the `Ω_γ` of Theorems
22/23, `n54_f_theorem22`). Matrix functions take `(x, a)`; holomorphy is entrywise and joint
in `(a, x)`. Stronger than the text: `U` is any open set containing `x₁` (not nec. a disc, may
contain `0`); "agrees on one side" is agreement on `U ∩ V` for all `a`, `V` the open upper or
lower half-plane. Proof as in the text, with Lemma B (`n58_lemmaB`) at a rational `−h/k` near
`x₁`; in (iii) for `x₁ < 0` the inverse `Ω₋₁⁻¹` exists because `det Ω₋₁` continues by the
identity theorem to `det 𝐒ᶜ(−a, x)/det 𝐒(a, x) ≠ 0` (closed form `n33_detS`).
[formalises: v33 Theorem 25] -/
theorem n58_theorem25 :
    (∀ (U : Set ℂ) (x₁ : ℝ), IsOpen U → x₁ < 0 → (x₁ : ℂ) ∈ U →
      ∀ V ∈ ({{x | 0 < x.im}, {x | x.im < 0}} : Set (Set ℂ)),
      ¬ ∃ S : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ S p.2 p.1 i j) (univ ×ˢ U)) ∧
        ∀ x ∈ U ∩ V, ∀ a, S x a = n33_S x a) ∧
    (∀ (U : Set ℂ) (x₁ : ℝ), IsOpen U → 0 < x₁ → (x₁ : ℂ) ∈ U →
      ∀ V ∈ ({{x | 0 < x.im}, {x | x.im < 0}} : Set (Set ℂ)),
      ¬ ∃ S : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ S p.2 p.1 i j) (univ ×ˢ U)) ∧
        ∀ x ∈ U ∩ V, ∀ a, S x a = n54_f_Sc x a) ∧
    (∀ (U : Set ℂ) (x₁ : ℝ), IsOpen U → x₁ < -(1 / 2) → (x₁ : ℂ) ∈ U →
      ∀ V ∈ ({{x | 0 < x.im}, {x | x.im < 0}} : Set (Set ℂ)),
      ¬ ∃ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j) (univ ×ˢ U)) ∧
        ∀ x ∈ U ∩ V, ∀ a,
          Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
    (∀ (U : Set ℂ) (x₁ : ℝ), IsOpen U → x₁ ≠ 0 → (x₁ : ℂ) ∈ U →
      ∀ V ∈ ({{x | 0 < x.im}, {x | x.im < 0}} : Set (Set ℂ)),
      ¬ ∃ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j) (univ ×ˢ U)) ∧
        ∀ x ∈ U ∩ V, ∀ a, Ω x a = (n33_S x a)⁻¹ * n54_f_Sc x (-a)) :=
  ⟨fun _ _ hU h1 h2 _ hV ↦ n58_noext_S hU h1 h2 hV,
    fun _ _ hU h1 h2 _ hV ↦ n58_noext_Sc hU h1 h2 hV,
    fun _ _ hU h1 h2 _ hV ↦ n58_noext_Om hU h1 h2 hV,
    fun _ _ hU h1 h2 _ hV ↦ n58_noext_Om1 hU h1 h2 hV⟩

end MockTheta.N58
