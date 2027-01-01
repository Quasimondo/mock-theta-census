module

public import MockTheta.N77Y1Cor109
public import MockTheta.N58YT29
import Mathlib.Tactic

/-!
# Part II, Corollary 10.9: the comparison on the upper half-plane, both signs

* `n77_y2_lw l n₀`: the letter word `T^{n_k}S ⋯ T^{n_1}S·T^{n₀}` of the canonical word `(l, n₀)`
  of v37; its action and cocycle are `n54_y_steps` and `n54_y_Om`;
* `n77_y2_cmp_pos_up`: for `C > 0`, Corollary 142 on `ℍ⁺`: the comparison of `n77_oo_C142` on
  `ℍ⁻` is continued across one real point `x₀ ∈ D_g` (where `g·x₀` is irrational) by the
  holomorphy of the canonical word at `c₀ = 0` (`n58_y_cor_yq`), and then to all of `ℍ⁺`; other
  words by Theorem 306 (iii) at `c₀ = 0` (`n77_y1_T306_zero`);
* `n77_y2_cmp_up`: both signs (for `C < 0` by reflection, as in `n77_y1_cmp_neg`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

/-! ### The letter word of a canonical word -/

/-- `Tⁿ` as a letter word. -/
def n77_y2_tw (n : ℤ) : List n77_oo_Gen :=
  if 0 ≤ n then List.replicate n.toNat .T else List.replicate (-n).toNat .Ti

/-- The letter word of `(l, n₀)`: first `T^{n₀}`, then `S·T^{n}` for each `n` of `l`, from the
last to the first. -/
def n77_y2_lw : List ℤ → ℤ → List n77_oo_Gen
  | [], n₀ => n77_y2_tw n₀
  | n :: l, n₀ => n77_y2_lw l n₀ ++ (.S :: n77_y2_tw n)

lemma n77_y2_rep_T (k : ℕ) : ∀ p : ℂ × ℂ × ℂ,
    n77_oo_wact (List.replicate k .T) p = (p.1 + k, p.2.1, p.2.2) ∧
      n77_oo_wOm (List.replicate k .T) p = 1 := by
  induction k with
  | zero => intro p; simp [n77_oo_wact, n77_oo_wOm]
  | succ k ih =>
    intro p
    obtain ⟨h1, h2⟩ := ih (n77_oo_gact .T p)
    refine ⟨?_, ?_⟩
    · rw [List.replicate_succ, n77_oo_wact, h1]
      exact Prod.ext (by simp only [n77_oo_gact]; push_cast; ring) rfl
    · rw [List.replicate_succ, n77_oo_wOm, h2]; simp [n77_oo_gOm]

lemma n77_y2_rep_Ti (k : ℕ) : ∀ p : ℂ × ℂ × ℂ,
    n77_oo_wact (List.replicate k .Ti) p = (p.1 - k, p.2.1, p.2.2) ∧
      n77_oo_wOm (List.replicate k .Ti) p = 1 := by
  induction k with
  | zero => intro p; simp [n77_oo_wact, n77_oo_wOm]
  | succ k ih =>
    intro p
    obtain ⟨h1, h2⟩ := ih (n77_oo_gact .Ti p)
    refine ⟨?_, ?_⟩
    · rw [List.replicate_succ, n77_oo_wact, h1]
      exact Prod.ext (by simp only [n77_oo_gact]; push_cast; ring) rfl
    · rw [List.replicate_succ, n77_oo_wOm, h2]; simp [n77_oo_gOm]

lemma n77_y2_rep_T_mat (k : ℕ) : n77_oo_wmat (List.replicate k .T) = !![1, (k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, n77_oo_wmat, Nat.cast_zero]; exact Matrix.one_fin_two
  | succ k ih =>
    rw [List.replicate_succ, n77_oo_wmat, ih]
    simp [n77_oo_gmat]
    ring

lemma n77_y2_rep_Ti_mat (k : ℕ) :
    n77_oo_wmat (List.replicate k .Ti) = !![1, -(k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, n77_oo_wmat, Nat.cast_zero, neg_zero]
    exact Matrix.one_fin_two
  | succ k ih =>
    rw [List.replicate_succ, n77_oo_wmat, ih]
    simp [n77_oo_gmat]

lemma n77_y2_tw_act (n : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_wact (n77_y2_tw n) p = n54_y_T n p ∧ n77_oo_wOm (n77_y2_tw n) p = 1 := by
  unfold n77_y2_tw n54_y_T
  split_ifs with h
  · obtain ⟨h1, h2⟩ := n77_y2_rep_T n.toNat p
    refine ⟨?_, h2⟩
    rw [h1]
    have : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [this]
  · obtain ⟨h1, h2⟩ := n77_y2_rep_Ti (-n).toNat p
    refine ⟨?_, h2⟩
    rw [h1]
    have : (((-n).toNat : ℕ) : ℂ) = ((-n : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]
    push_cast; ring_nf

lemma n77_y2_tw_mat (n : ℤ) : n77_oo_wmat (n77_y2_tw n) = Tpow n := by
  unfold n77_y2_tw Tpow
  split_ifs with h
  · rw [n77_y2_rep_T_mat, Int.toNat_of_nonneg h]
  · rw [n77_y2_rep_Ti_mat, Int.toNat_of_nonneg (by omega), neg_neg]

lemma n77_y2_lw_act (l : List ℤ) (n₀ : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_wact (n77_y2_lw l n₀) p = n54_y_steps l (n54_y_T n₀ p) ∧
      n77_oo_wOm (n77_y2_lw l n₀) p = n54_y_Om l (n54_y_T n₀ p) := by
  induction l with
  | nil => exact ⟨(n77_y2_tw_act n₀ p).1, (n77_y2_tw_act n₀ p).2⟩
  | cons n l ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := n77_y2_tw_act n (n77_oo_gact .S (n54_y_steps l (n54_y_T n₀ p)))
    refine ⟨?_, ?_⟩
    · rw [n77_y2_lw, n77_oo_wact_append, h1, n77_oo_wact, h3]
      rfl
    · rw [n77_y2_lw, n77_oo_wOm_append, h1, h2, n77_oo_wOm, h4, mul_one]
      rfl

lemma n77_y2_lw_mat (l : List ℤ) (n₀ : ℤ) : n77_oo_wmat (n77_y2_lw l n₀) = wordS (l ++ [n₀]) := by
  induction l with
  | nil => exact n77_y2_tw_mat n₀
  | cons n l ih =>
    rw [n77_y2_lw, n77_oo_wmat_append, n77_oo_wmat, n77_y2_tw_mat, ih]
    obtain ⟨b, t, hbt⟩ : ∃ b t, l ++ [n₀] = b :: t := by
      cases l with
      | nil => exact ⟨n₀, [], rfl⟩
      | cons c l => exact ⟨c, l ++ [n₀], rfl⟩
    rw [List.cons_append, hbt, wordS_cons_cons]
    simp [n77_oo_gmat, Smat, Matrix.mul_assoc]

/-! ### The word points avoid the pole sets at `c₀ = 0` off the real axis -/

lemma n77_y2_notZ {l : List ℤ} {n₀ : ℤ} {x : ℂ} (hx : x.im ≠ 0) (a : ℂ) :
    (x, a, 0) ∉ n58_y_Zw n58_y_Zp l n₀ ∧ (x, a, 0) ∉ n58_y_Zw n58_y_Zn l n₀ := by
  have hG : ∀ t : List ℤ, n77_oo_Gd (n58_y_P n₀ t (x, a, 0)).1 (n58_y_P n₀ t (x, a, 0)).2.2 := by
    intro t
    have e : n58_y_P n₀ t (x, a, 0) = n77_oo_wact (n77_y2_lw t n₀) (x, a, 0) :=
      (n77_y2_lw_act t n₀ (x, a, 0)).1.symm
    rw [e]
    exact n77_oo_Gd_word0 _ hx a
  refine ⟨?_, ?_⟩
  · rintro ⟨n, t, -, m, k, hmk⟩
    apply hG t (-(m : ℤ)) k
    push_cast
    linear_combination hmk
  · rintro ⟨n, t, -, m, k, hmk⟩
    apply hG t ((m : ℤ) + 1) (-(k : ℤ) - 1)
    push_cast
    linear_combination hmk

/-! ### A real point of `D_g` with irrational image -/

lemma n77_y2_x0 {A B C D : ℤ} (hdet : A * D - B * C = 1) (hC : C ≠ 0) :
    ∃ x₀ : ℝ, (C : ℂ) * x₀ + D ∈ slitPlane ∧
      n77_oo_goodP (n77_oo_Pg A B C D x₀ 0).1 (n77_oo_Pg A B C D x₀ 0).2.2 := by
  have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast hC
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨(√2 / 2 - D) / C, ?_, ?_⟩
  · have e : (C : ℂ) * (((√2 / 2 - D) / C : ℝ) : ℂ) + D = ((√2 / 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [e]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  · intro k h
    obtain ⟨l, hl⟩ := n77_oo_yq_one h
    have eX : (n77_oo_Pg A B C D (((√2 / 2 - D) / C : ℝ) : ℂ) 0).1 = (((A - √2) / C : ℝ) : ℂ) := by
      have hdet' : (A : ℝ) * D - B * C = 1 := by exact_mod_cast hdet
      simp only [n77_oo_Pg]
      push_cast
      have hsc : (√2 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hs2c : (√2 : ℂ) * √2 = 2 := by exact_mod_cast hs2
      have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC
      have hdetc : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
      field_simp
      linear_combination (-(2 : ℂ)) * hdetc + hs2c
    have e0 : (n77_oo_Pg A B C D (((√2 / 2 - D) / C : ℝ) : ℂ) 0).2.2 = 0 := rfl
    rw [eX, e0, zero_add] at hl
    have hr := congrArg Complex.re hl
    simp only [mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, mul_zero, sub_zero,
      add_re, one_re, add_im, one_im, add_zero] at hr
    norm_num at hr
    by_cases hk : (k : ℝ) + 1 = 0
    · rw [hk, zero_mul] at hr
      have : (2 * l + 1 : ℤ) = 0 := by
        have : (2 * l + 1 : ℝ) = 0 := by linarith
        exact_mod_cast this
      omega
    · apply irrational_sqrt_two.ne_rat (A - (l + 1 / 2) * C / (k + 1))
      push_cast
      field_simp
      field_simp at hr
      linear_combination -hr

/-! ### Corollary 142 on the upper half-plane -/

lemma n77_y2_upper_open : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const continuous_im

lemma n77_y2_upper_pre : IsPreconnected {x : ℂ | 0 < x.im} :=
  (convex_halfSpace_im_gt 0).isPreconnected

/-- **Comparison for `C > 0`** on `Im x > 0`: Corollary 142 continued from `ℍ⁻` across a real
point of `D_g` by the holomorphy of the canonical word at `c₀ = 0`. -/
theorem n77_y2_cmp_pos_up {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) (heven : Even C) (hC : 0 < C)
    {ps : List (ℤ × ℤ)} {n₁ : ℤ} (hw : wordSigma ps n₁ = !![A, B; C, D])
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos C D n₁ p l) :
    ∃ m r s : ℤ, ∀ x : ℂ, 0 < x.im → ∀ a : ℂ,
      n77_oo_wact u (x, a, 0) = n77_oo_lam m (C / 2) r s (n77_oo_Pg A B C D x a) ∧
      n77_oo_wOm u (x, a, 0) = n54_f_OmW ps n₁ (x, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 := by
  have hdet := n77_oo_wmat_det u
  rw [hu, Matrix.det_fin_two_of] at hdet
  obtain ⟨l, n₀, -, hwS, -, -, hloc⟩ := n58_y_cor_yq A B C D hdet hC
  set uc := n77_y2_lw l n₀ with huc_def
  have huc : n77_oo_wmat uc = !![A, B; C, D] := by rw [huc_def, n77_y2_lw_mat, ← hwS]
  have hm := n77_y1_odd_A hdet heven
  have hn : C = 2 * (C / 2) := (Int.two_mul_ediv_two_of_even heven).symm
  obtain ⟨⟨r, s⟩, hrel, -⟩ := n77_oo_C142_pt huc heven hm hn
  have hXi : ∀ x a, x.im ≠ 0 → (n77_oo_Pg A B C D x a).1.im ≠ 0 := fun x a hx ↦
    n77_y1_im_ne hdet hx
  have hMf : ∀ x a, x.im ≠ 0 → n77_oo_Mfine s (n77_oo_Pg A B C D x a) := fun x a hx ↦
    n77_y1_Mfine_of_goodP (p := n77_oo_Pg A B C D x a) (n77_oo_goodP_zero (hXi x a hx)) s
  have hlow : ∀ x : ℂ, x.im < 0 → ∀ a : ℂ, n77_oo_wOm uc (x, a, 0) = n54_f_OmW ps n₁ (x, a) *
      n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
        (n77_oo_Pg A B C D x a).2.2 :=
    fun x hx a ↦ n77_oo_C142_main huc hw hpos hrel n77_y1_lower_open n77_y1_lower_pre
      (fun x hx ↦ n77_y1_slit_of_im hC.ne' (ne_of_lt hx)) ⟨-I, by simp⟩
      (fun x' hx' ↦ ⟨n77_y1_wfine_zero uc (ne_of_lt hx') 0, hMf x' 0 (ne_of_lt hx')⟩) x hx a
  have hS : IsOpen {p : ℂ × ℂ | (C : ℂ) * p.2 + D ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  have hGd : ∀ a t, (C : ℂ) * t + D ∈ slitPlane → n77_oo_Mfine s (n77_oo_Pg A B C D t a) →
      n77_oo_DA (fun t ↦ n54_f_OmW ps n₁ (t, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D t a).1 (n77_oo_Pg A B C D t a).2.1
          (n77_oo_Pg A B C D t a).2.2) t := by
    intro a t ht hM
    refine n77_oo_DA_mul (fun i j ↦ ?_)
      (n77_oo_MP_DA (n77_oo_Pg_diff A B C D (slitPlane_ne_zero ht) a) hM)
    exact ((n54_f_OmW_holo ps hpos i j).differentiableAt (hS.mem_nhds ht)).comp t
      (by fun_prop : DifferentiableAt ℂ (fun t ↦ (a, t)) t)
  have hHd : ∀ a t, t.im ≠ 0 → n77_oo_DA (fun t ↦ n77_oo_wOm uc (t, a, 0)) t := fun a t ht ↦
    (n77_oo_wOm_DA (f := fun t ↦ (t, a, (0 : ℂ))) (by fun_prop) (n77_y1_wfine_zero uc ht a)).1
  have hup : ∀ a : ℂ, ∀ x : ℂ, 0 < x.im → n77_oo_wOm uc (x, a, 0) = n54_f_OmW ps n₁ (x, a) *
      n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
        (n77_oo_Pg A B C D x a).2.2 := by
    intro a
    obtain ⟨x₀, hx₀D, hx₀g⟩ := n77_y2_x0 hdet hC.ne'
    obtain ⟨V, hV, F, hFd, hFe⟩ := hloc ((x₀ : ℂ), a, 0) hx₀D rfl
    have hM₀ : n77_oo_Mfine s (n77_oo_Pg A B C D x₀ a) :=
      n77_y1_Mfine_of_goodP (p := n77_oo_Pg A B C D x₀ a) hx₀g s
    have hcP : ContinuousAt (fun t ↦ n77_oo_Pg A B C D t a) (x₀ : ℂ) :=
      (n77_oo_Pg_diff A B C D (slitPlane_ne_zero hx₀D) a).continuousAt
    have hN : {t : ℂ | n77_oo_Mfine s (n77_oo_Pg A B C D t a) ∧ (t, a, (0 : ℂ)) ∈ V ∧
        (C : ℂ) * t + D ∈ slitPlane} ∈ 𝓝 (x₀ : ℂ) := by
      filter_upwards [n77_y1_Mfine_ev hcP hM₀,
        (by fun_prop : Continuous fun t : ℂ ↦ (t, a, (0 : ℂ))).continuousAt.preimage_mem_nhds hV,
        (isOpen_slitPlane.preimage
          (by fun_prop : Continuous fun t : ℂ ↦ (C : ℂ) * t + D)).mem_nhds hx₀D]
        with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    have hFH : ∀ t ∈ ball (x₀ : ℂ) δ, t.im ≠ 0 → F (t, a, 0) = n77_oo_wOm uc (t, a, 0) := by
      intro t ht hti
      rw [hFe (t, a, 0) (hball ht).2.1 (n77_y1_slit_of_im hC.ne' hti) (n77_y2_notZ hti a).1
        (n77_y2_notZ hti a).2, (n77_y2_lw_act l n₀ (t, a, 0)).2]
    have hball_eq : ∀ t ∈ ball (x₀ : ℂ) δ, ∀ i j, (n54_f_OmW ps n₁ (t, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D t a).1 (n77_oo_Pg A B C D t a).2.1
          (n77_oo_Pg A B C D t a).2.2) i j = F (t, a, 0) i j := by
      intro t ht i j
      have hGa : AnalyticOnNhd ℂ (fun t ↦ (n54_f_OmW ps n₁ (t, a) *
          n77_oo_MP (C / 2) s (n77_oo_Pg A B C D t a).1 (n77_oo_Pg A B C D t a).2.1
            (n77_oo_Pg A B C D t a).2.2) i j) (ball (x₀ : ℂ) δ) :=
        DifferentiableOn.analyticOnNhd (fun t ht ↦
          (hGd a t (hball ht).2.2 (hball ht).1 i j).differentiableWithinAt) isOpen_ball
      have hFa : AnalyticOnNhd ℂ (fun t ↦ F (t, a, 0) i j) (ball (x₀ : ℂ) δ) :=
        DifferentiableOn.analyticOnNhd ((hFd i j).comp
          (by fun_prop : DifferentiableOn ℂ (fun t : ℂ ↦ (t, a, (0 : ℂ))) _)
          (fun t ht ↦ (hball ht).2.1)) isOpen_ball
      have hz₀ : (x₀ : ℂ) - ((δ / 2 : ℝ) : ℂ) * I ∈ ball (x₀ : ℂ) δ := by
        rw [mem_ball, dist_eq, show (x₀ : ℂ) - ((δ / 2 : ℝ) : ℂ) * I - x₀ =
          -(((δ / 2 : ℝ) : ℂ) * I) by ring, norm_neg, norm_mul, norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      have hz₀i : ((x₀ : ℂ) - ((δ / 2 : ℝ) : ℂ) * I).im < 0 := by simp; linarith
      refine hGa.eqOn_of_preconnected_of_eventuallyEq hFa (convex_ball _ _).isPreconnected hz₀
        ?_ ht
      filter_upwards [isOpen_ball.mem_nhds hz₀, n77_y1_lower_open.mem_nhds hz₀i] with y hy hyi
      rw [hFH y hy (ne_of_lt hyi), hlow y hyi a]
    have hz₁ : (x₀ : ℂ) + ((δ / 2 : ℝ) : ℂ) * I ∈ ball (x₀ : ℂ) δ := by
      rw [mem_ball, dist_eq, show (x₀ : ℂ) + ((δ / 2 : ℝ) : ℂ) * I - x₀ =
        ((δ / 2 : ℝ) : ℂ) * I by ring, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hz₁i : 0 < ((x₀ : ℂ) + ((δ / 2 : ℝ) : ℂ) * I).im := by simp; linarith
    intro x hx
    ext i j
    have hHa : AnalyticOnNhd ℂ (fun t ↦ n77_oo_wOm uc (t, a, 0) i j) {x : ℂ | 0 < x.im} :=
      DifferentiableOn.analyticOnNhd (fun t ht ↦
        (hHd a t (ne_of_gt ht) i j).differentiableWithinAt) n77_y2_upper_open
    have hGa : AnalyticOnNhd ℂ (fun t ↦ (n54_f_OmW ps n₁ (t, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D t a).1 (n77_oo_Pg A B C D t a).2.1
          (n77_oo_Pg A B C D t a).2.2) i j) {x : ℂ | 0 < x.im} :=
      DifferentiableOn.analyticOnNhd (fun t ht ↦
        (hGd a t (n77_y1_slit_of_im hC.ne' (ne_of_gt ht)) (hMf t a (ne_of_gt ht))
          i j).differentiableWithinAt) n77_y2_upper_open
    refine hHa.eqOn_of_preconnected_of_eventuallyEq hGa n77_y2_upper_pre hz₁i ?_ hx
    filter_upwards [isOpen_ball.mem_nhds hz₁, n77_y2_upper_open.mem_nhds hz₁i] with y hy hyi
    rw [← hFH y hy (ne_of_gt hyi), hball_eq y hy i j]
  obtain ⟨r₀, s₀, hrel₀, hOm₀⟩ := n77_y1_T306_zero (u₁ := u) (u₂ := []) (u₁₂ := uc)
    (by rw [hu, huc]; simp [n77_oo_wmat])
  refine ⟨(1 - A) / 2, r₀ + r, s + s₀, fun x hx a ↦ ?_⟩
  have hxi : x.im ≠ 0 := hx.ne'
  have gP : n77_oo_goodP (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.2 :=
    n77_oo_goodP_zero (hXi x a hxi)
  have e1 := hrel₀ (x, a, 0) hxi
  have e2 := hOm₀ x hxi a
  simp only [n77_oo_wact, n77_oo_wOm, Matrix.one_mul] at e1 e2
  refine ⟨?_, ?_⟩
  · rw [e1, hrel x a hxi, n77_oo_lam_lam2, add_comm s₀ s]
  · rw [e2, hup a x hx, hrel x a hxi, Matrix.mul_assoc, n77_oo_MP_comb gP, add_zero]

end MockTheta.N77
