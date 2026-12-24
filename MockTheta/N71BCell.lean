module

public import MockTheta.N71BBall
import Mathlib.Tactic

/-!
# Certified checks of `|f_i|` on rectangles, edges and a quadtree (v212, v218)

A rectangle `[x₀, x₁] × [y₀, y₁]` (scaled by `S = 2⁶⁴`) is enclosed in a ball, `f_i` is evaluated
on it in ball arithmetic (`n71_b_fB`), and `|f_i| ≥ q/S` is checked (`n71_b_cellOK`). Edges of
`Ḡ_i = [−1.42, 0.55] × [−1.1, 1.0]` are covered by lists of segments (`n71_b_vOK`, `n71_b_hOK`),
and the rectangle by a quadtree (`n71_b_treeOK`) whose leaves either lie in the disc
`|u − x₀| ≤ 0.86` (where `f_i` has no zero but `x₀` by `V211.wQ_reY`) or carry a check of
`|f_i| ≥ q/S`, with `q ≥ 0.3856·S` near `u = −π/2`.
-/

@[expose] public section

open Complex Finset Metric

noncomputable section

namespace MockTheta.N71

open MockTheta.Ball MockTheta.Ball.B

/-- The closed rectangle `Ḡ_i = [−1.42, 0.55] × [−1.1, 1.0]`. -/
def n71_b_Gbar : Set ℂ := {u | -1.42 ≤ u.re ∧ u.re ≤ 0.55 ∧ -1.1 ≤ u.im ∧ u.im ≤ 1.0}

/-! ### Balls: near and far -/

lemma n71_b_dist_le {u p : ℂ} {x y : B} (hu : Mem u x) (hp : Mem p y) {D : ℤ}
    (h0 : 0 ≤ D - x.rad - y.rad)
    (h : (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 ≤ (D - x.rad - y.rad) ^ 2) :
    ‖u - p‖ ≤ (D : ℝ) / S := by
  have hS := S_pos
  have hc : ‖x.c - y.c‖ ≤ ((D - x.rad - y.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c - y.c‖ ^ 2 ≤ (((D - x.rad - y.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : (((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 : ℤ) : ℝ) ≤
          (((D - x.rad - y.rad) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this ⊢
      simp only [sub_re, sub_im, c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by exact_mod_cast h0) hS.le)
      (by norm_num)).1 hsq
  unfold Mem at hu hp
  have e : u - p = (u - x.c) + (x.c - y.c) - (p - y.c) := by ring
  rw [e]
  have n1 := norm_sub_le ((u - x.c) + (x.c - y.c)) (p - y.c)
  have n2 := norm_add_le (u - x.c) (x.c - y.c)
  have : ((D - x.rad - y.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S + (y.rad : ℝ) / S = (D : ℝ) / S := by
    push_cast; ring
  linarith

lemma n71_b_dist_gt {u p : ℂ} {x y : B} (hu : Mem u x) (hp : Mem p y) {L : ℤ}
    (h0 : 0 ≤ L + x.rad + y.rad)
    (h : (L + x.rad + y.rad) ^ 2 < (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) :
    (L : ℝ) / S < ‖u - p‖ := by
  have hS := S_pos
  have hc : ((L + x.rad + y.rad : ℤ) : ℝ) / S < ‖x.c - y.c‖ := by
    have hsq : (((L + x.rad + y.rad : ℤ) : ℝ) / S) ^ 2 < ‖x.c - y.c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : (((L + x.rad + y.rad) ^ 2 : ℤ) : ℝ) <
          (((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this ⊢
      simp only [sub_re, sub_im, c]
      rw [div_lt_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact (pow_lt_pow_iff_left₀ (div_nonneg (by exact_mod_cast h0) hS.le) (norm_nonneg _)
      (by norm_num)).1 hsq
  unfold Mem at hu hp
  have e : x.c - y.c = (x.c - u) + (u - p) + (p - y.c) := by ring
  have n1 : ‖x.c - y.c‖ ≤ ‖x.c - u‖ + ‖u - p‖ + ‖p - y.c‖ := by
    rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev x.c u] at n1
  have : ((L + x.rad + y.rad : ℤ) : ℝ) / S = (L : ℝ) / S + (x.rad : ℝ) / S + (y.rad : ℝ) / S := by
    push_cast; ring
  linarith

/-! ### One rectangle -/

/-- A radius `≥` the half diagonal of `[x₀, x₁] × [y₀, y₁]`. -/
def n71_b_rad (x0 x1 y0 y1 : ℤ) : ℤ :=
  max ((x1 - x0) / 2 + 1) ((y1 - y0) / 2 + 1) + min ((x1 - x0) / 2 + 1) ((y1 - y0) / 2 + 1) / 2 + 2

/-- `> −(π/2)·S`. -/
def n71_b_XS : ℤ := -28974300916575592723

/-- The check `|f_i| ≥ q/S` on the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
def n71_b_cellOK (x0 x1 y0 y1 : ℤ) (mode N : ℕ) (par q : ℤ) : Bool :=
  rectOK x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1) && decide (mode ≤ 3) &&
    (decide (mode ≠ 1) || decide (0 ≤ y0)) && (decide (mode ≠ 3) || decide (y1 ≤ 0)) &&
    (decide (mode < 2) || decide (n71_b_XS ≤ x0 ∧ x1 ≤ 4 * S)) &&
    (n71_b_fB (rectB x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1)) mode N par).elim false
      fun y ↦ absGe y q

theorem n71_b_cellOK_spec {x0 x1 y0 y1 : ℤ} {mode N : ℕ} {par q : ℤ}
    (h : n71_b_cellOK x0 x1 y0 y1 mode N par q = true) {u : ℂ}
    (hx0 : (x0 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ y1) : (q : ℝ) / S ≤ ‖n71_fi u‖ := by
  simp only [n71_b_cellOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hr, hm3⟩, hm1⟩, hm3'⟩, hm2⟩, hf⟩ := h
  have hS := S_pos
  have hu := mem_rectB hr hx0 hx1 hy0 hy1
  cases hfB : n71_b_fB (rectB x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1)) mode N par with
  | none => rw [hfB] at hf; cases hf
  | some y =>
    rw [hfB] at hf
    refine absGe_spec (n71_b_mem_fB hu hfB ?_ ?_ hm3 ?_) hf
    · intro h1
      rcases hm1 with h | h
      · exact absurd h1 h
      · have : (0 : ℝ) ≤ y0 := by exact_mod_cast h
        nlinarith
    · intro h1
      rcases hm3' with h | h
      · exact absurd h1 h
      · have : (y1 : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
    · intro h2
      rcases hm2 with h | ⟨h0, h4⟩
      · omega
      have h0' : (n71_b_XS : ℝ) ≤ x0 := by exact_mod_cast h0
      have h4' : (x1 : ℝ) ≤ 4 * S := by exact_mod_cast h4
      have hpi := Real.pi_gt_d4
      have hXS : -(Real.pi / 2) * S < n71_b_XS := by
        simp only [n71_b_XS, S]; push_cast; nlinarith
      constructor
      · nlinarith
      · nlinarith

/-! ### Edges -/

/-- `[lo, hi]` is covered by the closed intervals `[p.1, p.2]`, in order (the last one reaching
`hi`). -/
def n71_b_covers : ℤ → List (ℤ × ℤ) → ℤ → Bool
  | _, [], _ => false
  | lo, [p], hi => decide (p.1 ≤ lo ∧ hi ≤ p.2)
  | lo, p :: q :: ps, hi => decide (p.1 ≤ lo) && n71_b_covers p.2 (q :: ps) hi

lemma n71_b_covers_spec : ∀ {ps : List (ℤ × ℤ)} {lo hi : ℤ}, n71_b_covers lo ps hi = true →
    ∀ {x : ℝ}, (lo : ℝ) ≤ x → x ≤ hi → ∃ p ∈ ps, (p.1 : ℝ) ≤ x ∧ x ≤ p.2
  | [], _, _, h, _, _, _ => by simp [n71_b_covers] at h
  | [p], lo, hi, h, x, h0, h1 => by
    simp only [n71_b_covers, decide_eq_true_eq] at h
    refine ⟨p, by simp, ?_, ?_⟩
    · linarith [(by exact_mod_cast h.1 : (p.1 : ℝ) ≤ lo)]
    · linarith [(by exact_mod_cast h.2 : (hi : ℝ) ≤ p.2)]
  | p :: q :: ps, lo, hi, h, x, h0, h1 => by
    simp only [n71_b_covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hx : x ≤ p.2
    · exact ⟨p, by simp, by linarith [(by exact_mod_cast h.1 : (p.1 : ℝ) ≤ lo)], hx⟩
    · obtain ⟨r, hr, hr'⟩ := n71_b_covers_spec h.2 (le_of_lt (not_le.1 hx)) h1
      exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩

/-- A segment: end points, mode, number of terms, parameter of the tail. -/
abbrev n71_b_Seg := ℤ × ℤ × ℕ × ℕ × ℤ

/-- A vertical edge `[xl, xh] × [lo, hi]` covered by segments in `y`. -/
def n71_b_vOK (xl xh q lo hi : ℤ) (L : List n71_b_Seg) : Bool :=
  n71_b_covers lo (L.map fun s ↦ (s.1, s.2.1)) hi &&
    L.all fun s ↦ n71_b_cellOK xl xh s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 q

/-- A horizontal edge `[lo, hi] × [yl, yh]` covered by segments in `x`. -/
def n71_b_hOK (yl yh q lo hi : ℤ) (L : List n71_b_Seg) : Bool :=
  n71_b_covers lo (L.map fun s ↦ (s.1, s.2.1)) hi &&
    L.all fun s ↦ n71_b_cellOK s.1 s.2.1 yl yh s.2.2.1 s.2.2.2.1 s.2.2.2.2 q

theorem n71_b_vOK_spec {xl xh q lo hi : ℤ} {L : List n71_b_Seg}
    (h : n71_b_vOK xl xh q lo hi L = true) {u : ℂ} (hx0 : (xl : ℝ) ≤ u.re * S)
    (hx1 : u.re * S ≤ xh) (hy0 : (lo : ℝ) ≤ u.im * S) (hy1 : u.im * S ≤ hi) :
    (q : ℝ) / S ≤ ‖n71_fi u‖ := by
  simp only [n71_b_vOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, hp1, hp2⟩ := n71_b_covers_spec h.1 hy0 hy1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  exact n71_b_cellOK_spec (h.2 s hs) hx0 hx1 hp1 hp2

theorem n71_b_hOK_spec {yl yh q lo hi : ℤ} {L : List n71_b_Seg}
    (h : n71_b_hOK yl yh q lo hi L = true) {u : ℂ} (hy0 : (yl : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ yh) (hx0 : (lo : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ hi) :
    (q : ℝ) / S ≤ ‖n71_fi u‖ := by
  simp only [n71_b_hOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, hp1, hp2⟩ := n71_b_covers_spec h.1 hx0 hx1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  exact n71_b_cellOK_spec (h.2 s hs) hp1 hp2 hy0 hy1

/-! ### The quadtree -/

/-- A quadtree: a disc leaf, a checked leaf, or four children. -/
inductive n71_b_QT where
  | d
  | l (mode N : ℕ) (par q : ℤ)
  | n (a b c d : n71_b_QT)

/-- `x₀ = −π/6` as a ball. -/
def n71_b_x0B : B := divInt (neg piB) 6

lemma n71_b_mem_x0 : Mem (((-(Real.pi / 6)) : ℝ) : ℂ) n71_b_x0B := by
  have := mem_divInt (mem_neg mem_pi) (d := 6) (by norm_num)
  have e : (((-(Real.pi / 6)) : ℝ) : ℂ) = -(Real.pi : ℂ) / ((6 : ℤ) : ℂ) := by push_cast; ring
  rw [e]; exact this

lemma n71_b_mem_mhp : Mem (((-(Real.pi / 2)) : ℝ) : ℂ) (neg n71_b_hpB) := by
  have := mem_neg n71_b_mem_hp
  have e : (((-(Real.pi / 2)) : ℝ) : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]; exact this

/-- `⌊0.86·S⌋`. -/
def n71_b_D86 : ℤ := 15864199903390214389

/-- `⌈0.16·S⌉`. -/
def n71_b_LR : ℤ := 2951479051793528259

/-- `⌈0.3856·S⌉`. -/
def n71_b_Q : ℤ := 7113064514822403104

/-- The ball about the rectangle lies in `|u − x₀| ≤ 0.86`. -/
def n71_b_inDisc (x : B) : Bool :=
  decide (0 ≤ n71_b_D86 - x.rad - n71_b_x0B.rad ∧ (x.re - n71_b_x0B.re) ^ 2 +
    (x.im - n71_b_x0B.im) ^ 2 ≤ (n71_b_D86 - x.rad - n71_b_x0B.rad) ^ 2)

/-- The ball about the rectangle lies in `|u + π/2| > 0.16`. -/
def n71_b_farLens (x : B) : Bool :=
  decide (0 ≤ n71_b_LR + x.rad + (neg n71_b_hpB).rad ∧
    (n71_b_LR + x.rad + (neg n71_b_hpB).rad) ^ 2 <
      (x.re - (neg n71_b_hpB).re) ^ 2 + (x.im - (neg n71_b_hpB).im) ^ 2)

/-- A leaf. -/
def n71_b_leafOK : n71_b_QT → ℤ → ℤ → ℤ → ℤ → Bool
  | .d, x0, x1, y0, y1 => rectOK x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1) &&
      n71_b_inDisc (rectB x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1)) &&
      n71_b_farLens (rectB x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1))
  | .l mode N par q, x0, x1, y0, y1 => rectOK x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1) &&
      decide (1 ≤ q) && (n71_b_farLens (rectB x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1)) ||
        decide (n71_b_Q ≤ q)) && n71_b_cellOK x0 x1 y0 y1 mode N par q
  | .n _ _ _ _, _, _, _, _ => false

/-- The check of a quadtree on `[x₀, x₁] × [y₀, y₁]`. -/
def n71_b_treeOK : n71_b_QT → ℤ → ℤ → ℤ → ℤ → Bool
  | .n a b c e, x0, x1, y0, y1 =>
      n71_b_treeOK a x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
      n71_b_treeOK b ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
      n71_b_treeOK c x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
      n71_b_treeOK e ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1
  | t, x0, x1, y0, y1 => n71_b_leafOK t x0 x1 y0 y1

/-- The conclusion at a point of a checked cell. -/
def n71_b_Concl (u : ℂ) : Prop :=
  (‖u - (((-(Real.pi / 6)) : ℝ) : ℂ)‖ ≤ 0.86 ∨ 1 / (S : ℝ) ≤ ‖n71_fi u‖) ∧
    (‖u - (((-(Real.pi / 2)) : ℝ) : ℂ)‖ ≤ 0.16 → 0.3856 ≤ ‖n71_fi u‖)

lemma n71_b_Q_ge : (0.3856 : ℝ) ≤ (n71_b_Q : ℝ) / S := by
  rw [le_div_iff₀ S_pos]; norm_num [n71_b_Q, S]

lemma n71_b_far_spec {x : B} (h : n71_b_farLens x = true) {u : ℂ} (hu : Mem u x) :
    0.16 < ‖u - (((-(Real.pi / 2)) : ℝ) : ℂ)‖ := by
  simp only [n71_b_farLens, decide_eq_true_eq] at h
  have := n71_b_dist_gt hu n71_b_mem_mhp h.1 h.2
  have h2 : (0.16 : ℝ) ≤ (n71_b_LR : ℝ) / S := by
    rw [le_div_iff₀ S_pos]; norm_num [n71_b_LR, S]
  linarith

lemma n71_b_leaf_spec {t : n71_b_QT} {x0 x1 y0 y1 : ℤ} (h : n71_b_leafOK t x0 x1 y0 y1 = true)
    {u : ℂ} (hx0 : (x0 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ y1) : n71_b_Concl u := by
  have hS := S_pos
  cases t with
  | d =>
    simp only [n71_b_leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hd⟩, hl⟩ := h
    have hu := mem_rectB hr hx0 hx1 hy0 hy1
    have hfar := n71_b_far_spec hl hu
    simp only [n71_b_inDisc, decide_eq_true_eq] at hd
    have := n71_b_dist_le hu n71_b_mem_x0 hd.1 hd.2
    have h2 : (n71_b_D86 : ℝ) / S ≤ 0.86 := by
      rw [div_le_iff₀ S_pos]; norm_num [n71_b_D86, S]
    exact ⟨Or.inl (by linarith), fun h ↦ absurd h (not_le.2 hfar)⟩
  | l mode N par q =>
    simp only [n71_b_leafOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hq⟩, hl⟩, hc⟩ := h
    have hu := mem_rectB hr hx0 hx1 hy0 hy1
    have hf := n71_b_cellOK_spec hc hx0 hx1 hy0 hy1
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨Or.inr ((div_le_div_of_nonneg_right hq' hS.le).trans hf), fun hn ↦ ?_⟩
    rcases hl with hl | hl
    · exact absurd hn (not_le.2 (n71_b_far_spec hl hu))
    · have : (n71_b_Q : ℝ) ≤ q := by exact_mod_cast hl
      linarith [n71_b_Q_ge, div_le_div_of_nonneg_right this hS.le]
  | n a b c e => simp [n71_b_leafOK] at h

theorem n71_b_tree_spec : ∀ (t : n71_b_QT) {x0 x1 y0 y1 : ℤ}, n71_b_treeOK t x0 x1 y0 y1 = true →
    ∀ {u : ℂ}, (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 →
    n71_b_Concl u
  | .d, _, _, _, _, h, _, hx0, hx1, hy0, hy1 => n71_b_leaf_spec h hx0 hx1 hy0 hy1
  | .l _ _ _ _, _, _, _, _, h, _, hx0, hx1, hy0, hy1 => n71_b_leaf_spec h hx0 hx1 hy0 hy1
  | .n a b c e, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => by
    simp only [n71_b_treeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases le_total (u.re * S) (((x0 + x1) / 2 : ℤ) : ℝ) with hx | hx <;>
    rcases le_total (u.im * S) (((y0 + y1) / 2 : ℤ) : ℝ) with hy | hy
    · exact n71_b_tree_spec a h1 hx0 hx hy0 hy
    · exact n71_b_tree_spec c h3 hx0 hx hy hy1
    · exact n71_b_tree_spec b h2 hx hx1 hy0 hy
    · exact n71_b_tree_spec e h4 hx hx1 hy hy1

end MockTheta.N71
