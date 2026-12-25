module

public import MockTheta.N77CSpec
import Mathlib.Tactic

/-!
# Soundness of the check of one box (`n77_c_box`)

`n77_c_box_spec`: if `n77_c_box P cf = true`, then for every `a` of the box the contour
`C_a = w₀(a) + Γ` (`Γ` given by `cf`) is a certified contour through `w₀(a) = log W(a)` in the form
of `n76_h_cert` with the channels `(u_k, n_k/d_k)` of `P`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-! ### Whole walks -/

lemma n77_c_ov_zero (Q : ℤ) : n77_c_ov Q (0, 0) = 0 := by simp [n77_c_ov, n77_c_qv]

lemma n77_c_xk_zero (Q : ℤ) (A B : ℤ × ℤ) (N : ℤ) : n77_c_xk Q A B N 0 = n77_c_ov Q A := by
  simp [n77_c_xk]

lemma n77_c_xk_N (Q : ℤ) (A B : ℤ × ℤ) {N : ℤ} (hN : 0 < N) :
    n77_c_xk Q A B N N = n77_c_ov Q B := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [n77_c_xk, div_self this]

lemma n77_c_listOK_spec {N : ℕ} {ks : List ℕ} (h : n77_c_listOK N ks = true) :
    ∃ l : List ℕ, ks = 0 :: l ∧ l ≠ [] ∧ (0 :: l).getLast (List.cons_ne_nil _ _) = N ∧ 0 < N := by
  simp only [n77_c_listOK, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases ks with _ | ⟨k, l⟩
  · simp at h1
  · simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hl : (0 :: l).getLast (List.cons_ne_nil _ _) = N := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h2; simpa using h2
    refine ⟨l, rfl, fun hl0 ↦ ?_, hl, h3⟩
    subst hl0; simp at hl; omega

theorem n77_c_walk_full {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2)
    (hd2 : 0 < P.d2) {A B : ℤ × ℤ} {N : ℕ} {ks : List ℕ} (hl : n77_c_listOK N ks = true)
    {st st' : ℤ × ℤ × ℤ} (h : n77_c_walk P cx A B N ks st = some st')
    (hI : n77_c_Inv cx a w0 u1 u2 (n77_c_ov cx.Q A) st) :
    n77_c_Inv cx a w0 u1 u2 (n77_c_ov cx.Q B) st' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + n77_c_seg cx.Q A B t) ∧
        1 / 50 ≤ ‖n77_c_seg cx.Q A B t‖ := by
  obtain ⟨l, rfl, hl0, hlast, hN⟩ := n77_c_listOK_spec hl
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hI0 : n77_c_Inv cx a w0 u1 u2 (n77_c_xk cx.Q A B N ((0 : ℕ) : ℤ)) st := by
    rw [Nat.cast_zero, n77_c_xk_zero]; exact hI
  obtain ⟨h1, h2⟩ := n77_c_walk_spec hc hn1 hd1 hn2 hd2 hN' l 0 st st' h hI0
  rw [hlast, n77_c_xk_N _ _ _ hN'] at h1
  refine ⟨h1, fun t ht ↦ h2 hl0 t ?_⟩
  rw [hlast]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [div_self this] using ht

theorem n77_c_cwalk_full {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2)
    (hd2 : 0 < P.d2) {A : ℤ × ℤ} {C2 : CBall} {R1 : ℤ} {c : ℂ} (hC2 : Mem (c ^ 2) C2)
    (hR1 : ‖c‖ ≤ (R1 : ℝ) / S) {N : ℕ} {ks : List ℕ} (hl : n77_c_listOK N ks = true) {G : ℤ}
    (h : n77_c_cwalk P cx A C2 R1 N ks 0 = some G) :
    n77_c_GInv cx (n77_c_ov cx.Q A) G ∧
      ∀ t ∈ Icc (0 : ℝ) 1, n77_c_CPt P εm u1 u2 c (w0 + t * n77_c_ov cx.Q A) := by
  obtain ⟨l, rfl, hl0, hlast, hN⟩ := n77_c_listOK_spec hl
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hI0 : n77_c_GInv cx (n77_c_xk cx.Q (0, 0) A N ((0 : ℕ) : ℤ)) 0 := by
    rw [Nat.cast_zero, n77_c_xk_zero, n77_c_ov_zero]
    intro z hz
    simp only [add_zero, sub_self, norm_zero, Int.cast_zero, zero_div, le_refl, and_true]
    exact hc.hsl z hz
  obtain ⟨h1, h2⟩ := n77_c_cwalk_spec hc hn1 hd1 hn2 hd2 hC2 hR1 hN' l 0 0 G h hI0
  rw [hlast, n77_c_xk_N _ _ _ hN'] at h1
  refine ⟨h1, fun t ht ↦ ?_⟩
  have := h2 hl0 t (by
    rw [hlast]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simpa [div_self this] using ht)
  simpa [n77_c_seg, n77_c_ov_zero] using this

/-! ### The core by convexity -/

theorem n77_c_core {P : n77_c_Par} {a εm : ℝ} {w0 u1 u2 c : ℂ} (hV1 : n51_gV1 a w0 = 0)
    (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2)
    (hpt : ∀ t ∈ Icc (-1 : ℝ) 1, n77_c_CPt P εm u1 u2 c (w0 + t * c)) :
    ∀ t ∈ Icc (-1 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + t * c) := by
  have hd := fun t ht ↦ n77_c_line_deriv a w0 c (hpt t ht).2.1
  have key : ∀ {u : ℂ} {κ : ℝ}, 0 ≤ κ →
      (∀ t ∈ Icc (-1 : ℝ) 1, 2 * κ * ‖c‖ ^ 2 ≤ (u * (c ^ 2 * n76_r_V2 (w0 + t * c))).im) →
      ∀ t ∈ Icc (-1 : ℝ) 1, κ * min (‖w0 + t * c - w0‖ ^ 2) ‖w0 + t * c - w0‖ ≤
        (u * n77_c_D a w0 (w0 + t * c)).im := by
    intro u κ hκ hq t ht
    have h := n76_r_nonneg_of_convex
      (f := fun t ↦ (u * (n51_gV a (w0 + t * c) - n51_gV a w0)).im - κ * ‖c‖ ^ 2 * t ^ 2)
      (f1 := fun t ↦ (u * (n51_gV1 a (w0 + t * c) * c)).im - 2 * κ * ‖c‖ ^ 2 * t)
      (f2 := fun t ↦ (u * (n76_r_V2 (w0 + t * c) * c * c)).im - 2 * κ * ‖c‖ ^ 2)
      (fun t ht ↦ by
        have := (n76_r_hasDerivAt_im (((hd t ht).1.sub_const (n51_gV a w0)).const_mul u)).sub
          (((hasDerivAt_pow 2 t).const_mul (κ * ‖c‖ ^ 2)))
        convert this using 1; push_cast; ring)
      (fun t ht ↦ by
        have := (n76_r_hasDerivAt_im ((hd t ht).2.const_mul u)).sub
          ((hasDerivAt_id' t).const_mul (2 * κ * ‖c‖ ^ 2))
        convert this using 1; ring)
      (fun t ht ↦ by
        have := hq t ht
        have e : u * (n76_r_V2 (w0 + t * c) * c * c) = u * (c ^ 2 * n76_r_V2 (w0 + t * c)) := by
          ring
        simp only [e]; linarith)
      (by simp) (by simp [hV1]) t ht
    have e1 : ‖w0 + t * c - w0‖ = |t| * ‖c‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [e1]
    have hm : min ((|t| * ‖c‖) ^ 2) (|t| * ‖c‖) ≤ ‖c‖ ^ 2 * t ^ 2 := by
      refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [mul_pow, sq_abs]; ring
    have : κ * min ((|t| * ‖c‖) ^ 2) (|t| * ‖c‖) ≤ κ * ‖c‖ ^ 2 * t ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hκ
    simp only [n77_c_D]
    linarith
  have hk1 : (0 : ℝ) ≤ (P.n1 : ℝ) / P.d1 :=
    div_nonneg (by exact_mod_cast hn1) (by exact_mod_cast hd1.le)
  have hk2 : (0 : ℝ) ≤ (P.n2 : ℝ) / P.d2 :=
    div_nonneg (by exact_mod_cast hn2) (by exact_mod_cast hd2.le)
  intro t ht
  exact ⟨(hpt t ht).1, key hk1 (fun s hs ↦ (hpt s hs).2.2.1) t ht,
    key hk2 (fun s hs ↦ (hpt s hs).2.2.2) t ht⟩

/-! ### The contour -/

/-- The points of the contour: `p₀ = w₀ + c₄`, `c₃`, `c₂`, `c₁`, `w₀ ± d/50`, `−c₁`, `l₂`. -/
def n77_c_pts (w0 c1 c2 c3 c4 l2 d : ℂ) : ℕ → ℂ
  | 0 => w0 + c4
  | 1 => w0 + c3
  | 2 => w0 + c2
  | 3 => w0 + c1
  | 4 => w0 + ((1 / 50 : ℝ) : ℂ) * d
  | 5 => w0 - ((1 / 50 : ℝ) : ℂ) * d
  | 6 => w0 + -c1
  | _ => w0 + l2

/-- A segment traversed backwards. -/
lemma n77_c_rev (w0 A B : ℂ) (τ : ℝ) :
    w0 + B + τ * (w0 + A - (w0 + B)) = w0 + (A + ((1 - τ : ℝ) : ℂ) * (B - A)) := by
  push_cast; ring

lemma n77_c_Icc_rev {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) : 1 - τ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The core segments `[c₁, d/50]`, `[d/50, −d/50]`, `[−d/50, −c₁]` lie on `w₀ + t·c₁`,
`|t| ≤ 1`, and off the middle one `|t·c₁| ≥ 1/50`. -/
lemma n77_c_core_seg {w0 c1 d : ℂ} {sc : ℝ} (hc1 : c1 = (sc : ℂ) * d) (hd : ‖d‖ = 1)
    (hsc : 1 / 50 ≤ sc) {i : ℕ} (hi : i = 3 ∨ i = 4 ∨ i = 5) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (-1 : ℝ) 1, n77_c_pts w0 c1 0 0 0 0 d i + τ * (n77_c_pts w0 c1 0 0 0 0 d (i + 1) -
      n77_c_pts w0 c1 0 0 0 0 d i) = w0 + t * c1 ∧ (i ≠ 4 → 1 / 50 ≤ ‖(t : ℂ) * c1‖) := by
  have hsc0 : 0 < sc := by linarith
  have hk : 1 / (50 * sc) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hk0 : 0 < 1 / (50 * sc) := by positivity
  have hnorm : ∀ t : ℝ, ‖(t : ℂ) * c1‖ = |t| * sc := fun t ↦ by
    rw [hc1, norm_mul, norm_mul, hd, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hsc0, mul_one]
  have hsc' : (sc : ℂ) ≠ 0 := by exact_mod_cast hsc0.ne'
  have hk1 : sc * (1 / (50 * sc)) = 1 / 50 := by field_simp
  obtain ⟨t0, t1⟩ := hτ
  rcases hi with rfl | rfl | rfl
  · refine ⟨1 + τ * (1 / (50 * sc) - 1), ⟨by nlinarith, by nlinarith⟩, ?_, fun _ ↦ ?_⟩
    · simp only [n77_c_pts, hc1]; push_cast; field_simp; ring
    · rw [hnorm, abs_of_nonneg (by nlinarith)]; nlinarith
  · refine ⟨(1 - 2 * τ) * (1 / (50 * sc)), ⟨by nlinarith, by nlinarith⟩, ?_, fun h ↦ absurd rfl h⟩
    simp only [n77_c_pts, hc1]; push_cast; field_simp; ring
  · refine ⟨-(1 / (50 * sc)) + τ * (1 / (50 * sc) - 1), ⟨by nlinarith, by nlinarith⟩, ?_,
      fun _ ↦ ?_⟩
    · simp only [n77_c_pts, hc1]; push_cast; field_simp; ring
    · rw [hnorm, abs_of_nonpos (by nlinarith)]; nlinarith

/-- **The contour from its pieces.** -/
theorem n77_c_assemble {P : n77_c_Par} {a εm : ℝ} {w0 u1 u2 c1 c2 c3 c4 l2 d : ℂ} {sc : ℝ}
    (hc1 : c1 = (sc : ℂ) * d) (hd : ‖d‖ = 1) (hsc : 1 / 50 ≤ sc)
    (hcore : ∀ t ∈ Icc (-1 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + t * c1))
    (hs2 : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (c1 + t * (c2 - c1))) ∧
      1 / 50 ≤ ‖c1 + t * (c2 - c1)‖)
    (hs3 : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (c2 + t * (c3 - c2))) ∧
      1 / 50 ≤ ‖c2 + t * (c3 - c2)‖)
    (hs4 : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (c3 + t * (c4 - c3))) ∧
      1 / 50 ≤ ‖c3 + t * (c4 - c3)‖)
    (hsl : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (-c1 + t * (l2 - -c1))) ∧
      1 / 50 ≤ ‖-c1 + t * (l2 - -c1)‖)
    (hL : ∀ r : ℝ, 0 ≤ r → n77_c_Pt P a εm w0 u1 u2 (w0 + c4 - r))
    (hR : ∀ r : ℝ, 0 ≤ r → n77_c_Pt P a εm w0 u1 u2 (w0 + l2 + r))
    (hdL : 1 / 50 ≤ |c4.im|) (hdR : 1 / 50 ≤ |l2.im|) :
    (∀ w, n76_h_onC 7 (n77_c_pts w0 c1 c2 c3 c4 l2 d) w → n77_c_Pt P a εm w0 u1 u2 w) ∧
      ∀ w, n76_h_offC 7 4 (n77_c_pts w0 c1 c2 c3 c4 l2 d) w → 1 / 50 ≤ ‖w - w0‖ := by
  have hcs : ∀ i, (i = 3 ∨ i = 4 ∨ i = 5) → ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Icc (-1 : ℝ) 1, n77_c_pts w0 c1 c2 c3 c4 l2 d i + τ *
        (n77_c_pts w0 c1 c2 c3 c4 l2 d (i + 1) - n77_c_pts w0 c1 c2 c3 c4 l2 d i) =
        w0 + t * c1 ∧ (i ≠ 4 → 1 / 50 ≤ ‖(t : ℂ) * c1‖) := by
    intro i hi τ hτ
    have := n77_c_core_seg (w0 := w0) hc1 hd hsc hi hτ
    rcases hi with rfl | rfl | rfl <;> exact this
  have eL : ∀ r : ℝ, n77_c_pts w0 c1 c2 c3 c4 l2 d 0 - r = w0 + c4 - r := fun r ↦ rfl
  have eR : ∀ r : ℝ, n77_c_pts w0 c1 c2 c3 c4 l2 d 7 + r = w0 + l2 + r := fun r ↦ rfl
  constructor
  · rintro w (⟨i, hi, τ, hτ, rfl⟩ | ⟨r, hr, rfl | rfl⟩)
    · interval_cases i
      · simp only [n77_c_pts, zero_add]
        rw [n77_c_rev]; exact (hs4 _ (n77_c_Icc_rev hτ)).1
      · simp only [n77_c_pts]
        rw [n77_c_rev]; exact (hs3 _ (n77_c_Icc_rev hτ)).1
      · simp only [n77_c_pts]
        rw [n77_c_rev]; exact (hs2 _ (n77_c_Icc_rev hτ)).1
      · obtain ⟨t, ht, e, -⟩ := hcs 3 (Or.inl rfl) τ hτ; rw [e]; exact hcore t ht
      · obtain ⟨t, ht, e, -⟩ := hcs 4 (Or.inr (Or.inl rfl)) τ hτ; rw [e]; exact hcore t ht
      · obtain ⟨t, ht, e, -⟩ := hcs 5 (Or.inr (Or.inr rfl)) τ hτ; rw [e]; exact hcore t ht
      · simp only [n77_c_pts]
        rw [show w0 + -c1 + (τ : ℂ) * (w0 + l2 - (w0 + -c1)) = w0 + (-c1 + τ * (l2 - -c1)) by
          ring]
        exact (hsl τ hτ).1
    · rw [eL]; exact hL r hr
    · rw [eR]; exact hR r hr
  · rintro w (⟨i, hi, hij, τ, hτ, rfl⟩ | ⟨r, hr, rfl | rfl⟩)
    · interval_cases i
      · simp only [n77_c_pts, zero_add]
        rw [n77_c_rev, add_sub_cancel_left]; exact (hs4 _ (n77_c_Icc_rev hτ)).2
      · simp only [n77_c_pts]
        rw [n77_c_rev, add_sub_cancel_left]; exact (hs3 _ (n77_c_Icc_rev hτ)).2
      · simp only [n77_c_pts]
        rw [n77_c_rev, add_sub_cancel_left]; exact (hs2 _ (n77_c_Icc_rev hτ)).2
      · obtain ⟨t, -, e, h⟩ := hcs 3 (Or.inl rfl) τ hτ
        rw [e, add_sub_cancel_left]; exact h (by decide)
      · exact absurd rfl hij
      · obtain ⟨t, -, e, h⟩ := hcs 5 (Or.inr (Or.inr rfl)) τ hτ
        rw [e, add_sub_cancel_left]; exact h (by decide)
      · simp only [n77_c_pts]
        rw [show w0 + -c1 + (τ : ℂ) * (w0 + l2 - (w0 + -c1)) - w0 = -c1 + τ * (l2 - -c1) by
          ring]
        exact (hsl τ hτ).2
    · rw [eL]
      refine hdL.trans ((le_of_eq ?_).trans (Complex.abs_im_le_norm _))
      simp
    · rw [eR]
      refine hdR.trans ((le_of_eq ?_).trans (Complex.abs_im_le_norm _))
      simp

/-! ### The rays -/

/-- One channel along a ray: `Im(u·D)` grows at least at the rate `(n/d)` if `Re u ≥ 5n/d`,
`Im u ≤ 0`, `Im Δ ≥ r/5`, `Re Δ ≤ 0`. -/
lemma n77_c_rayChan {u : ℂ} {U : CBall} {n d : ℤ} (hu : Mem u U) (hn : 0 ≤ n) (hd : 0 < d)
    (h5 : 5 * n * S ≤ d * (U.re - U.rad)) (him : U.im + U.rad ≤ 0) {Δ D0 : ℂ} {r R : ℝ}
    (hΔ : 1 / 5 * r ≤ Δ.im ∧ Δ.re ≤ 0) (hr : 0 ≤ r) (hD0 : (n : ℝ) / d * R ≤ (u * D0).im) :
    (n : ℝ) / d * (R + r) ≤ (u * (D0 + Δ)).im := by
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hre := (n76_r_re_bounds hu).1
  have hi := (im_bounds_of_mem hu).2
  have hre' : 5 * ((n : ℝ) / d) ≤ u.re := by
    refine le_trans ?_ hre
    have h5' : ((5 * n * S : ℤ) : ℝ) ≤ ((d * (U.re - U.rad) : ℤ) : ℝ) := by exact_mod_cast h5
    push_cast at h5' ⊢
    rw [le_div_iff₀ hS, show 5 * ((n : ℝ) / d) * S = 5 * n * S / d by ring, div_le_iff₀ hd']
    linarith
  have him' : u.im ≤ 0 := by
    refine hi.trans (div_nonpos_of_nonpos_of_nonneg ?_ hS.le); exact_mod_cast him
  have e : (u * (D0 + Δ)).im = (u * D0).im + (u.re * Δ.im + u.im * Δ.re) := by
    simp [mul_im]; ring
  rw [e]
  have h1 : (n : ℝ) / d * r ≤ u.re * Δ.im := by
    have hk : 0 ≤ (n : ℝ) / d := div_nonneg hn' hd'.le
    nlinarith [hΔ.1]
  have h2 : 0 ≤ u.im * Δ.re := mul_nonneg_of_nonpos_of_nonpos him' hΔ.2
  nlinarith

/-! ### Real arithmetic for the rays -/

lemma n77_c_rateL {T piH a x0 I0 Y : ℝ} (hT : 1 ≤ T) (hpi : π ≤ piH / T) (ha0 : x0 ≤ a * T)
    (ha1 : a < 1) (hY : 200 * piH * (T - x0) / T < Y + 1) (hI : 25 * T ≤ 100 * I0 - Y - 56 * T) :
    1 / 5 ≤ I0 / T - 2 * π * (1 - a) - 0.56 := by
  have hT0 : 0 < T := by linarith
  have hpiH : 0 ≤ piH / T := le_trans Real.pi_pos.le hpi
  have h1a : 1 - a ≤ (T - x0) / T := by rw [le_div_iff₀ hT0]; nlinarith
  have hπa : π * (1 - a) ≤ piH / T * ((T - x0) / T) :=
    mul_le_mul hpi h1a (by linarith) hpiH
  have e : 2 * (piH / T * ((T - x0) / T)) = 200 * piH * (T - x0) / T / (100 * T) := by
    field_simp; ring
  have h2 : 200 * piH * (T - x0) / T / (100 * T) < (Y + 1) / (100 * T) :=
    div_lt_div_of_pos_right hY (by positivity)
  have h3 : (81 * T + Y) / (100 * T) ≤ I0 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0]; nlinarith
  have h4 : (81 * T + Y) / (100 * T) - (Y + 1) / (100 * T) = 81 / 100 - 1 / (100 * T) := by
    field_simp; ring
  have h5 : 1 / (100 * T) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

lemma n77_c_rateR {T piL a x1 : ℝ} (hT : 0 < T) (hpi : piL / T ≤ π) (ha1 : a * T ≤ x1)
    (hx1 : x1 < T) (h : T * T ≤ 8 * piL * (T - x1)) : 1 / 5 ≤ 2 * π * (1 - a) := by
  have hx : 0 < T - x1 := by linarith
  have hpiL : 0 < piL := by
    by_contra hc; push Not at hc
    have : 8 * piL * (T - x1) ≤ 0 := by nlinarith
    nlinarith
  have h1a : (T - x1) / T ≤ 1 - a := by rw [div_le_iff₀ hT]; nlinarith
  have hπa : piL / T * ((T - x1) / T) ≤ π * (1 - a) :=
    mul_le_mul hpi h1a (div_nonneg hx.le hT.le) (le_trans (div_nonneg hpiL.le hT.le) hpi)
  have e : piL / T * ((T - x1) / T) = piL * (T - x1) / (T * T) := by field_simp
  have : 1 / 8 ≤ piL * (T - x1) / (T * T) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  linarith

/-- `‖(dr + i·di)/dn‖ = 1` for `dr² + di² = dn²`. -/
lemma n77_c_d_norm {dr di dn : ℤ} (hdn : 0 < dn) (h : dr ^ 2 + di ^ 2 = dn ^ 2) :
    ‖n77_c_qv dn dr di‖ = 1 := by
  have hdn' : (0 : ℝ) < dn := by exact_mod_cast hdn
  have h' : (dr : ℝ) ^ 2 + (di : ℝ) ^ 2 = (dn : ℝ) ^ 2 := by exact_mod_cast h
  have h2 : ‖n77_c_qv dn dr di‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, n77_c_qv_re, n77_c_qv_im]
    field_simp
    linarith
  have := norm_nonneg (n77_c_qv dn dr di)
  nlinarith


/-! ### One box -/

lemma n77_c_ov_neg (Q x y : ℤ) : n77_c_ov Q (-x, -y) = -n77_c_ov Q (x, y) := by
  simp only [n77_c_ov, n77_c_qv]; push_cast; ring

lemma n77_c_ov_norm {Q : ℤ} (hQ : 0 < Q) (A : ℤ × ℤ) :
    ‖n77_c_ov Q A‖ ≤ ((nab A.1 + nab A.2 : ℤ) : ℝ) / Q := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  simp only [n77_c_ov, n77_c_qv_re, n77_c_qv_im, Int.cast_add, nab_cast, abs_div,
    abs_of_pos hQ', add_div]

lemma n77_c_ov_le10 {Q : ℤ} (hQ : 0 < Q) {A : ℤ × ℤ} (h : nab A.1 + nab A.2 ≤ 10 * Q) :
    ‖n77_c_ov Q A‖ ≤ 10 := by
  refine (n77_c_ov_norm hQ A).trans ?_
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_le_iff₀ hQ']
  have : ((nab A.1 + nab A.2 : ℤ) : ℝ) ≤ ((10 * Q : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at this ⊢; linarith

/-- **Soundness of the check of one box.** -/
theorem n77_c_box_spec {P : n77_c_Par} {cf : n77_c_Cfg} (h : n77_c_box P cf = true) {εm : ℝ}
    {u1 u2 : ℂ} (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (he : Mem (cexp (-((εm : ℂ) * I))) P.eB)
    {a : ℝ} (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) :
    |(Complex.log (n46_W a)).im| ≤ π - 2 / 25 ∧ ∃ n j : ℕ, ∃ p : ℕ → ℂ, ∃ d : ℂ,
      n76_h_shape (n46_W a) d n j p ∧
      ∀ w, n76_h_onC n p w → n77_c_Pt P a εm (Complex.log (n46_W a)) u1 u2 w := by
  unfold n77_c_box at h
  obtain ⟨b, hb, rfl⟩ : ∃ b, n77_c_boxO P cf = some b ∧ b = true := by
    cases hO : n77_c_boxO P cf with
    | none => rw [hO] at h; exact absurd h (by decide)
    | some b => rw [hO] at h; exact ⟨b, rfl, h⟩
  obtain ⟨B0, hB0, hb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨V0, hV0, h⟩ := Option.map_eq_some_iff.1 hb
  unfold n77_c_boxT at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh, hray⟩, hv2⟩, hlc⟩, hld⟩, hl2⟩, hl3⟩, hl4⟩, hll⟩, hrest⟩ := h
  unfold n77_c_tail at hrest
  split at hrest
  swap
  · exact absurd hrest (by simp)
  rename_i Gu Gd hGu hGd
  unfold n77_c_tail1 at hrest
  split at hrest
  swap
  · exact absurd hrest (by simp)
  rename_i Lu Ld hLu hLd
  unfold n77_c_tail2 at hrest
  split at hrest
  swap
  · exact absurd hrest (by simp)
  rename_i su sd hsu hsd
  simp only [n77_c_tail3, decide_eq_true_eq] at hrest
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hrest
  -- the shape and ray checks
  simp only [n77_c_shapeOK, decide_eq_true_eq] at hsh
  obtain ⟨hQ, hdn, hpy, hdr, hdi, hm, hQm, hn1b, hn2b, hn3b, hn4b, hnlb, hB0n, hB0i, hx0, hx01,
    hx1⟩ := hsh
  simp only [n77_c_rayOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hray
  obtain ⟨⟨hC4re, hC4rate, hC4i0, hC4i1, hC4h, hc4i, hL2re, hL2i0, hL2i1, hl2i, hx1r, hn1, hd1,
    hn2, hd2, heB, hu1r, hu1i, hu2r, hu2i⟩, hC4geo⟩ := hray
  have hS := S_pos
  -- `a`, `w₀`
  have hapos : 0 < a := by
    have : (0 : ℝ) < cf.x0 := by exact_mod_cast hx0
    exact lt_of_mul_lt_mul_right (show 0 * (S : ℝ) < a * S by linarith) hS.le
  have halt : a < 1 := by
    have : (cf.x1 : ℝ) < S := by exact_mod_cast hx1
    exact lt_of_mul_lt_mul_right (show a * (S : ℝ) < 1 * S by linarith) hS.le
  set w0 := Complex.log (n46_W a) with hw0def
  have hw0B : Mem w0 B0 := n77_c_mem_w0B ha0 ha1 hapos halt hB0
  have hV1 : n51_gV1 a w0 = 0 := (n76_h_W_facts hapos halt).2.2.2.2
  -- the context
  set cx := n77_c_cx cf B0 V0 with hcx
  obtain ⟨V2B, hV2B⟩ := Option.isSome_iff_exists.1 hv2
  have hsl0 := n77_c_v2B_spec hV2B
  have hzsm : Mem cx.zs.c cx.zs := n77_c_mem_center le_rfl
  have ha : |a - (cx.ac : ℝ) / S| ≤ (cx.ra : ℝ) / S := by
    have i1 : cf.x1 - (cf.x0 + cf.x1) / 2 ≤ (cf.x1 - cf.x0) / 2 + 1 := by omega
    have i2 : (cf.x0 + cf.x1) / 2 - cf.x0 ≤ (cf.x1 - cf.x0) / 2 + 1 := by omega
    have j1 : (cf.x1 : ℝ) - (((cf.x0 + cf.x1) / 2 : ℤ) : ℝ) ≤
        (((cf.x1 - cf.x0) / 2 + 1 : ℤ) : ℝ) := by exact_mod_cast i1
    have j2 : (((cf.x0 + cf.x1) / 2 : ℤ) : ℝ) - cf.x0 ≤ (((cf.x1 - cf.x0) / 2 + 1 : ℤ) : ℝ) := by
      exact_mod_cast i2
    have e : a - (cx.ac : ℝ) / S = (a * S - cx.ac) / S := by field_simp
    rw [e, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS, abs_le]
    simp only [cx, n77_c_cx]
    constructor <;> linarith
  have hc : n77_c_CtxOK P cx a εm w0 u1 u2 :=
    { hQ := hQ
      hzs := hzsm
      hw0 := hw0B
      ha := ha
      hV0 := n77_c_mem_vB (n77_c_mem_pt _) hzsm hV0
      hu1 := hu1
      hu2 := hu2
      he := he
      hsl := fun z hz ↦ (hsl0 z hz).1 }
  -- the core
  set c1v := n77_c_ov cf.Q (n77_c_c1 cf) with hc1v
  have hC1 : Mem c1v (n77_c_C1b cf) := n77_c_mem_qB hQ _ _
  have hC2 : Mem (c1v ^ 2) (n77_c_C2 cf) := by rw [sq]; exact mem_mul hC1 hC1
  have hR1 : ‖c1v‖ ≤ (n77_c_R1 cf : ℝ) / S := n77_c_norm_le hC1
  obtain ⟨hGu1, hcu⟩ := n77_c_cwalk_full hc hn1 hd1 hn2 hd2 hC2 hR1 hlc hGu
  obtain ⟨hGd1, hcd⟩ := n77_c_cwalk_full hc hn1 hd1 hn2 hd2 hC2 hR1 hld hGd
  have hcxQ : cx.Q = cf.Q := rfl
  simp only [hcxQ] at hGu1 hcu hGd1 hcd
  have hmc1 : n77_c_ov cf.Q (n77_c_mc1 cf) = -c1v := n77_c_ov_neg _ _ _
  have hcoreP : ∀ t ∈ Icc (-1 : ℝ) 1, n77_c_CPt P εm u1 u2 c1v (w0 + t * c1v) := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · exact hcu t ⟨h0, ht.2⟩
    · have := hcd (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [hmc1] at this
      convert this using 2; push_cast; ring
  have hcore := n77_c_core hV1 hn1 hd1 hn2 hd2 hcoreP
  -- the values at `±c₁`
  have hNc : (0 : ℤ) < cf.Nc := by exact_mod_cast (n77_c_listOK_spec hlc).choose_spec.2.2.2
  have hxu : Mem c1v (n77_c_ptB cf.Q (0, 0) (n77_c_c1 cf) cf.Nc cf.Nc) := by
    have := n77_c_mem_xk hQ hNc (0, 0) (n77_c_c1 cf) cf.Nc
    rwa [n77_c_xk_N _ _ _ hNc] at this
  have hxd : Mem (n77_c_ov cf.Q (n77_c_mc1 cf))
      (n77_c_ptB cf.Q (0, 0) (n77_c_mc1 cf) cf.Nc cf.Nc) := by
    have := n77_c_mem_xk hQ hNc (0, 0) (n77_c_mc1 cf) cf.Nc
    rwa [n77_c_xk_N _ _ _ hNc] at this
  have hIu : n77_c_Inv cx a w0 u1 u2 c1v (Gu, Lu) := ⟨hGu1, n77_c_bpB_spec hc hxu hGu1 hLu⟩
  have hId : n77_c_Inv cx a w0 u1 u2 (n77_c_ov cf.Q (n77_c_mc1 cf)) (Gd, Ld) :=
    ⟨hGd1, n77_c_bpB_spec hc hxd hGd1 hLd⟩
  -- the chains
  obtain ⟨s2, hs2, hs3⟩ := Option.bind_eq_some_iff.1 hsu
  obtain ⟨s3, hs3, hs4⟩ := Option.bind_eq_some_iff.1 hs3
  obtain ⟨W2, P2⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hl2 hs2 hIu
  obtain ⟨W3, P3⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hl3 hs3 W2
  obtain ⟨W4, P4⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hl4 hs4 W3
  obtain ⟨Wl, Pl⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hll hsd hId
  simp only [hcxQ] at W2 P2 W3 P3 W4 P4 Wl Pl
  -- the corners
  have hN4 : (0 : ℤ) < cf.N4 := by exact_mod_cast (n77_c_listOK_spec hl4).choose_spec.2.2.2
  have hNl : (0 : ℤ) < cf.Nl := by exact_mod_cast (n77_c_listOK_spec hll).choose_spec.2.2.2
  set c4v := n77_c_ov cf.Q cf.c4 with hc4v
  set l2v := n77_c_ov cf.Q cf.l2 with hl2v
  have hc4m : Mem c4v (n77_c_ptB cf.Q cf.c3 cf.c4 cf.N4 cf.N4) := by
    have := n77_c_mem_xk hQ hN4 cf.c3 cf.c4 cf.N4; rwa [n77_c_xk_N _ _ _ hN4] at this
  have hl2m : Mem l2v (n77_c_ptB cf.Q (n77_c_mc1 cf) cf.l2 cf.Nl cf.Nl) := by
    have := n77_c_mem_xk hQ hNl (n77_c_mc1 cf) cf.l2 cf.Nl; rwa [n77_c_xk_N _ _ _ hNl] at this
  have k1 := (n77_c_ratio hn1 hd1 hf1 (n77_c_norm_le hc4m)).trans W4.2.1
  have k2 := (n77_c_ratio hn2 hd2 hf2 (n77_c_norm_le hc4m)).trans W4.2.2
  have k3 := (n77_c_ratio hn1 hd1 hf3 (n77_c_norm_le hl2m)).trans Wl.2.1
  have k4 := (n77_c_ratio hn2 hd2 hf4 (n77_c_norm_le hl2m)).trans Wl.2.2
  have hκ1 : (0 : ℝ) ≤ (P.n1 : ℝ) / P.d1 :=
    div_nonneg (by exact_mod_cast hn1) (by exact_mod_cast hd1.le)
  have hκ2 : (0 : ℝ) ≤ (P.n2 : ℝ) / P.d2 :=
    div_nonneg (by exact_mod_cast hn2) (by exact_mod_cast hd2.le)
  -- the balls of the corners
  have hw0' : ‖w0 - B0.c‖ ≤ (B0.rad : ℝ) / S := hw0B
  have hP4 : Mem (w0 + c4v)
      (n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.c4.1 cf.c4.2)) B0.rad) := by
    have := n77_c_mem_grow (mem_add (n77_c_mem_center (x := ⟨B0.re, B0.im, 0⟩) le_rfl)
      (n77_c_mem_qB hQ cf.c4.1 cf.c4.2)) hw0'
    convert this using 1
    rw [c_rad]; simp only [c4v, n77_c_ov]; ring
  have hP7 : Mem (w0 + l2v)
      (n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.l2.1 cf.l2.2)) B0.rad) := by
    have := n77_c_mem_grow (mem_add (n77_c_mem_center (x := ⟨B0.re, B0.im, 0⟩) le_rfl)
      (n77_c_mem_qB hQ cf.l2.1 cf.l2.2)) hw0'
    convert this using 1
    rw [c_rad]; simp only [l2v, n77_c_ov]; ring
  obtain ⟨r4lo, r4hi⟩ := n77_c_re_bounds hP4
  obtain ⟨i4lo, i4hi⟩ := im_bounds_of_mem hP4
  obtain ⟨r7lo, r7hi⟩ := n77_c_re_bounds hP7
  obtain ⟨i7lo, i7hi⟩ := im_bounds_of_mem hP7
  obtain ⟨pLo, pHi⟩ := n77_c_pi_bounds
  have hpi3 := Real.pi_gt_three
  push_cast at r4lo r4hi i4lo i4hi r7lo r7hi i7lo i7hi
  set C4 := n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.c4.1 cf.c4.2)) B0.rad
  set L2 := n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.l2.1 cf.l2.2)) B0.rad
  have cast_div : ∀ {x y : ℤ}, x ≤ y → (x : ℝ) / S ≤ (y : ℝ) / S := fun h ↦
    div_le_div_of_nonneg_right (by exact_mod_cast h) hS.le
  have cast_divl : ∀ {x y : ℤ}, x < y → (x : ℝ) / S < (y : ℝ) / S := fun h ↦
    div_lt_div_of_pos_right (by exact_mod_cast h) hS
  have hSS : ((S : ℤ) : ℝ) / S = 1 := div_self hS.ne'
  have hSS' : (S : ℝ) / S = 1 := div_self hS.ne'
  have hP4re : (w0 + c4v).re ≤ -1 := by
    have := cast_div hC4re; push_cast at this; rw [neg_div, hSS'] at this; linarith
  have hP4im0 : -π < (w0 + c4v).im := by
    have := cast_divl hC4i0; push_cast at this; rw [neg_div] at this; linarith
  have hP4im1 : (w0 + c4v).im < 3 * π := by
    have := cast_divl hC4i1; push_cast at this; rw [mul_div_assoc] at this; linarith
  have hP4h : 0 ≤ (w0 + c4v).im := by
    have := cast_div hC4h; push_cast at this; rw [hSS', mul_div_assoc] at this; linarith
  have hP7re : 0 ≤ (w0 + l2v).re := by
    have := cast_div hL2re; push_cast at this; rw [zero_div] at this; linarith
  have hP7i0 : -3 / 2 ≤ (w0 + l2v).im := by
    have := cast_div hL2i0; push_cast at this
    rw [mul_div_assoc, mul_div_assoc, hSS'] at this; linarith
  have hP7i1 : (w0 + l2v).im ≤ 0 := by
    have := cast_div hL2i1; push_cast at this; rw [zero_div] at this; linarith
  -- the rates
  have hrL : 1 / 5 ≤ (w0 + c4v).im - 2 * π * (1 - a) - 0.56 := by
    have hY := n77_c_fl (200 * n77_c_piHi * (S - cf.x0)) S S_pos'
    have hI : 25 * (S : ℝ) ≤ 100 * ((C4.im - C4.rad : ℤ) : ℝ) -
        ((200 * n77_c_piHi * (S - cf.x0) / S : ℤ) : ℝ) - 56 * S := by
      have : ((25 * S : ℤ) : ℝ) ≤ ((100 * (C4.im - C4.rad) - 200 * n77_c_piHi * (S - cf.x0) / S -
          56 * S : ℤ) : ℝ) := by exact_mod_cast hC4rate
      push_cast at this ⊢; linarith
    have hT : (1 : ℝ) ≤ S := by
      have : (1 : ℤ) ≤ S := by have := S_pos'; omega
      exact_mod_cast this
    have := n77_c_rateL hT pHi ha0 halt (by push_cast at hY ⊢; exact hY) hI
    push_cast at this
    linarith
  have hrR : 1 / 5 ≤ 2 * π * (1 - a) := by
    have h' : ((S * S : ℤ) : ℝ) ≤ ((8 * n77_c_piLo * (S - cf.x1) : ℤ) : ℝ) := by
      exact_mod_cast hx1r
    push_cast at h'
    exact n77_c_rateR hS pLo ha1 (by exact_mod_cast hx1) h'
  -- the rays
  have hreE : 0 ≤ (cexp (-((εm : ℂ) * I))).re := by
    have := (n76_r_re_bounds he).1
    exact le_trans (div_nonneg (by exact_mod_cast heB) hS.le) this
  have hL : ∀ r : ℝ, 0 ≤ r → n77_c_Pt P a εm w0 u1 u2 (w0 + c4v - r) := by
    intro r hr
    obtain ⟨g1, g2⟩ := n77_c_rayL (μ := 1 / 5) hP4re hrL hr
    have eD : n77_c_D a w0 (w0 + c4v - r) = n77_c_D a w0 (w0 + c4v) +
        (n51_gV a (w0 + c4v - r) - n51_gV a (w0 + c4v)) := by simp only [n77_c_D]; ring
    have hdist : min (‖w0 + c4v - r - w0‖ ^ 2) ‖w0 + c4v - r - w0‖ ≤ ‖c4v‖ + r := by
      refine (min_le_right _ _).trans ?_
      rw [show w0 + c4v - r - w0 = c4v - r by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hr]
    refine ⟨⟨?_, ?_, fun hπ ↦ ?_⟩, ?_, ?_⟩
    · have : (w0 + c4v - r).im = (w0 + c4v).im := by simp
      rw [this]; exact hP4im0
    · have : (w0 + c4v - r).im = (w0 + c4v).im := by simp
      rw [this]; exact hP4im1
    · have hπ' : π ≤ (w0 + c4v).im := by
        have : (w0 + c4v - r).im = (w0 + c4v).im := by simp
        rwa [this] at hπ
      have hlam : (cexp (-((εm : ℂ) * I)) * (w0 + c4v - π * I)).re ≤ 0 := by
        rcases hC4geo with hlo | hend
        · exfalso
          have := cast_divl hlo
          push_cast at this
          linarith
        · exact (n77_c_endOK_spec he hP4 hend).2
      constructor
      · have : (w0 + c4v - r).re = (w0 + c4v).re - r := by simp
        rw [this]; linarith
      · have e : cexp (-((εm : ℂ) * I)) * (w0 + c4v - r - π * I) =
            cexp (-((εm : ℂ) * I)) * (w0 + c4v - π * I) - r * cexp (-((εm : ℂ) * I)) := by ring
        rw [e, sub_re, re_ofReal_mul]
        have := mul_nonneg hr hreE
        linarith
    · rw [eD]
      have := n77_c_rayChan hc.hu1 hn1 hd1 hu1r hu1i ⟨g1, g2⟩ hr k1
      exact (mul_le_mul_of_nonneg_left hdist hκ1).trans this
    · rw [eD]
      have := n77_c_rayChan hc.hu2 hn2 hd2 hu2r hu2i ⟨g1, g2⟩ hr k2
      exact (mul_le_mul_of_nonneg_left hdist hκ2).trans this
  have hR : ∀ r : ℝ, 0 ≤ r → n77_c_Pt P a εm w0 u1 u2 (w0 + l2v + r) := by
    intro r hr
    obtain ⟨g1, g2⟩ := n77_c_rayR (μ := 1 / 5) hP7re hP7i0 hP7i1 hrR hr
    have eD : n77_c_D a w0 (w0 + l2v + r) = n77_c_D a w0 (w0 + l2v) +
        (n51_gV a (w0 + l2v + r) - n51_gV a (w0 + l2v)) := by simp only [n77_c_D]; ring
    have hdist : min (‖w0 + l2v + r - w0‖ ^ 2) ‖w0 + l2v + r - w0‖ ≤ ‖l2v‖ + r := by
      refine (min_le_right _ _).trans ?_
      rw [show w0 + l2v + r - w0 = l2v + r by ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hr]
    have him : (w0 + l2v + r).im = (w0 + l2v).im := by simp
    refine ⟨⟨?_, ?_, fun hπ ↦ ?_⟩, ?_, ?_⟩
    · rw [him]; linarith
    · rw [him]; linarith
    · exfalso; rw [him] at hπ; linarith
    · rw [eD]
      have := n77_c_rayChan hc.hu1 hn1 hd1 hu1r hu1i ⟨g1, g2⟩ hr k3
      exact (mul_le_mul_of_nonneg_left hdist hκ1).trans this
    · rw [eD]
      have := n77_c_rayChan hc.hu2 hn2 hd2 hu2r hu2i ⟨g1, g2⟩ hr k4
      exact (mul_le_mul_of_nonneg_left hdist hκ2).trans this
  -- the direction and the contour
  set d := n77_c_qv cf.dn cf.dr cf.di with hd
  have hdn1 : ‖d‖ = 1 := n77_c_d_norm hdn hpy
  have hdn' : (0 : ℝ) < cf.dn := by exact_mod_cast hdn
  have hQ' : (0 : ℝ) < cf.Q := by exact_mod_cast hQ
  set sc : ℝ := (cf.m : ℝ) * cf.dn / cf.Q with hsc
  have hc1d : c1v = (sc : ℂ) * d := by
    simp only [c1v, n77_c_ov, n77_c_c1, n77_c_qv, d, sc]
    have : (cf.dn : ℂ) ≠ 0 := by exact_mod_cast hdn.ne'
    have : (cf.Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    push_cast; field_simp
  have hsc50 : 1 / 50 ≤ sc := by
    have : ((cf.Q : ℤ) : ℝ) ≤ ((50 * cf.m * cf.dn : ℤ) : ℝ) := by exact_mod_cast hQm
    push_cast at this
    rw [hsc, div_le_div_iff₀ (by norm_num) hQ']; linarith
  have hdL : 1 / 50 ≤ |c4v.im| := by
    rw [hc4v, n77_c_ov, n77_c_qv_im, abs_div, abs_of_pos hQ', le_div_iff₀ hQ']
    have : ((cf.Q : ℤ) : ℝ) ≤ ((50 * nab cf.c4.2 : ℤ) : ℝ) := by exact_mod_cast hc4i
    push_cast [nab_cast] at this; linarith
  have hdR : 1 / 50 ≤ |l2v.im| := by
    rw [hl2v, n77_c_ov, n77_c_qv_im, abs_div, abs_of_pos hQ', le_div_iff₀ hQ']
    have : ((cf.Q : ℤ) : ℝ) ≤ ((50 * nab cf.l2.2 : ℤ) : ℝ) := by exact_mod_cast hl2i
    push_cast [nab_cast] at this; linarith
  have hs2 : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (c1v + t * (n77_c_ov cf.Q cf.c2 -
      c1v))) ∧ 1 / 50 ≤ ‖c1v + t * (n77_c_ov cf.Q cf.c2 - c1v)‖ := P2
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (-c1v + t * (l2v - -c1v))) ∧
      1 / 50 ≤ ‖-c1v + t * (l2v - -c1v)‖ := by
    intro t ht; have := Pl t ht; simp only [n77_c_seg, hmc1] at this; exact this
  obtain ⟨hon, hoff⟩ := n77_c_assemble hc1d hdn1 hsc50 hcore hs2 P3 P4 hsl hL hR hdL hdR
  -- `|Im w₀|`, `|w₀|`
  have hw0im : |w0.im| ≤ π - 2 / 25 := by
    have h1 : |w0.im - (B0.im : ℝ) / S| ≤ (B0.rad : ℝ) / S := by
      have := (Complex.abs_im_le_norm (w0 - B0.c)).trans hw0B
      simpa [c] using this
    have h2 : ((25 * (nab B0.im + B0.rad) : ℤ) : ℝ) ≤ ((25 * n77_c_piLo - 2 * S : ℤ) : ℝ) := by
      exact_mod_cast hB0i
    push_cast [nab_cast] at h2
    have h3 : |w0.im| ≤ |(B0.im : ℝ)| / S + (B0.rad : ℝ) / S := by
      have := abs_sub_abs_le_abs_sub w0.im ((B0.im : ℝ) / S)
      rw [abs_div, abs_of_pos hS] at this; linarith
    have h4 : (25 * (|(B0.im : ℝ)| + B0.rad)) / S ≤ (25 * n77_c_piLo - 2 * S) / S :=
      div_le_div_of_nonneg_right h2 hS.le
    have e1 : (25 * (|(B0.im : ℝ)| + B0.rad)) / S = 25 * (|(B0.im : ℝ)| / S + (B0.rad : ℝ) / S) :=
      by ring
    have e2 : (25 * (n77_c_piLo : ℝ) - 2 * S) / S = 25 * ((n77_c_piLo : ℝ) / S) - 2 := by
      field_simp
    linarith
  have hw0n : ‖w0‖ ≤ 10 := by
    refine (n77_c_norm_le hw0B).trans ?_
    rw [div_le_iff₀ hS]
    have : ((n77_c_nUp B0 : ℤ) : ℝ) ≤ ((10 * S : ℤ) : ℝ) := by exact_mod_cast hB0n
    push_cast at this; linarith
  refine ⟨hw0im, 7, 4, n77_c_pts w0 c1v (n77_c_ov cf.Q cf.c2) (n77_c_ov cf.Q cf.c3) c4v l2v d, d,
    ⟨by norm_num, by norm_num, rfl, rfl, hdn1, ?_, ?_, ?_, ?_, hw0n, ?_, hoff⟩, hon⟩
  · rw [hd, n77_c_qv_re]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdr) hdn'.le
  · rw [hd, n77_c_qv_im]
    exact div_nonneg (by exact_mod_cast hdi) hdn'.le
  · exact hP4h
  · exact hP7i1
  · intro i hi
    have h50 : ‖((1 / 50 : ℝ) : ℂ) * d‖ ≤ 10 := by
      rw [norm_mul, hdn1, Complex.norm_real]; norm_num
    rw [← hw0def]
    interval_cases i <;> simp only [n77_c_pts, add_sub_cancel_left, sub_sub_cancel_left, norm_neg]
    · exact n77_c_ov_le10 hQ hn4b
    · exact n77_c_ov_le10 hQ hn3b
    · exact n77_c_ov_le10 hQ hn2b
    · exact n77_c_ov_le10 hQ hn1b
    · exact h50
    · exact h50
    · exact n77_c_ov_le10 hQ hn1b
    · exact n77_c_ov_le10 hQ hnlb

end MockTheta.N77
