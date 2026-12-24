module

public import MockTheta.N76KFt
public import MockTheta.N76GLi2
public import MockTheta.N71CBall
public import MockTheta.LemmaP240Check
import Mathlib.Tactic

/-!
# v230 Lemma P299: ball arithmetic for `f̃` and `f̃″`, and the certificate checks

* `n76_kk_kfB W ρ N` encloses `f̃(û) = −π²/20 + (û − π)²/2 − Li₂(e^{iû})/2` on a ball `W` of
  points of the strip (`li2eB` of `QSeries.Ball.Dilog`, `n76_gd_mem_Li2c_exp`);
* `n76_kk_f2B W` encloses `f̃″ = 1 + z/(2(1 − z))`, `z = e^{iû}`, with `e^{iû}` as `e^{ic}·e^{ih}`
  (centre `c`, `|h| ≤ rad`), which is much tighter than `expA` on wide balls;
* a quadtree over integer rectangles with a leaf check (`n76_kk_treeOK`, generic in the leaf
  data) and its soundness (`n76_kk_tree_spec`); the leaf checks for the zeros of `f̃`
  (`n76_kk_zOK`: the rectangle's ball lies in `|û − û^σ| ≤ 1.3`, or `|f̃| ≥ 1/S` on it) and for
  `f̃″` (`n76_kk_dOK`: the ball misses `|û − û^σ| ≤ 1.3`, or `|f̃″ − f̃″(û^σ)| ≤ 0.32` on it);
* lists of segments covering an edge, with `|f̃| ≥ q/S` on each (`n76_kk_segOK`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open QSeries.Ball QSeries.Ball.CBall

/-! ### The balls of `û^σ`, `A₀` -/

/-- A ball of `û^σ = π − i·log φ`. -/
def n76_kk_uB : CBall := ⟨57952155664616982739, -8876791382117197395, 1002⟩

lemma n76_kk_mem_u0 : Mem V210.u0 ⟨0, 8876791382117197395, 1000⟩ := by
  have h := MockTheta.Ball.mem_u0
  unfold MockTheta.Ball.B.Mem MockTheta.Ball.B.c at h
  unfold Mem c
  simpa [MockTheta.Ball.u0B, MockTheta.Ball.S, S] using h

lemma n76_kk_mem_uB : Mem n76_kk_u n76_kk_uB := by
  have h := mem_add mem_pi (mem_neg n76_kk_mem_u0)
  have e : n76_kk_u = (π : ℂ) + -V210.u0 := by simp [n76_kk_u, V210.u0]; ring
  rw [e]; exact h

/-- A ball of `A₀ = π²/20`. -/
def n76_kk_A0B : CBall := divInt (mul piB piB) 20

lemma n76_kk_mem_A0 : Mem ((π : ℂ) ^ 2 / 20) n76_kk_A0B := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 20) (by norm_num)
  rw [n76_kk_A0B]; convert this using 1; push_cast; ring

/-! ### `f̃` on a ball -/

/-- `f̃` on the ball `W` (`ρ`, `N` as in `li2eB`). -/
def n76_kk_kfB (W : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (li2eB W ρ N).map fun L ↦
    add (add (neg n76_kk_A0B) (divInt (mul (add W (neg piB)) (add W (neg piB))) 2))
      (neg (divInt L 2))

lemma n76_kk_mem_kfB {w : ℂ} {W y : CBall} (hw : Mem w W) (hs : w ∈ n76_kk_strip) {ρ : ℤ}
    {N : ℕ} (h : n76_kk_kfB W ρ N = some y) : Mem (n76_kk_F w) y := by
  unfold n76_kk_kfB at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hLm := n76_gd_mem_Li2c_exp hw hs.1 hs.2 hL
  have ha := mem_add hw (mem_neg mem_pi)
  have := mem_add (mem_add (mem_neg n76_kk_mem_A0) (mem_divInt (mem_mul ha ha) (d := 2)
    (by norm_num))) (mem_neg (mem_divInt hLm (d := 2) (by norm_num)))
  convert this using 1
  rw [n76_kk_F]; push_cast; ring

/-! ### `f̃″` on a ball -/

/-- `e^z` on a ball as `e^c·e^h`. -/
def n76_kk_expS (x : CBall) : Option CBall :=
  (expA ⟨x.re, x.im, 0⟩).bind fun a ↦ (expA ⟨0, 0, x.rad⟩).map fun b ↦ mul a b

lemma n76_kk_mem_expS {z : ℂ} {x y : CBall} (hz : Mem z x) (h : n76_kk_expS x = some y) :
    Mem (cexp z) y := by
  unfold n76_kk_expS at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 : Mem x.c ⟨x.re, x.im, 0⟩ := by
    unfold Mem; rw [show (⟨x.re, x.im, 0⟩ : CBall).c = x.c from rfl, sub_self, norm_zero]
    simp
  have h2 : Mem (z - x.c) ⟨0, 0, x.rad⟩ := by
    have e : (⟨0, 0, x.rad⟩ : CBall).c = 0 := by apply Complex.ext <;> simp [c]
    unfold Mem; rw [e, sub_zero]; exact hz
  have := mem_mul (mem_expA h1 ha) (mem_expA h2 hb)
  rwa [← Complex.exp_add, add_sub_cancel] at this

/-- `f̃″ = 1 + z(1 − z)⁻¹/2` on a ball, `z = e^{iû}`. -/
def n76_kk_f2B (W : CBall) : Option CBall :=
  (n76_kk_expS (mulI W)).bind fun z ↦
    (invB (add one (neg z))).map fun iv ↦ add one (divInt (mul z iv) 2)

lemma n76_kk_mem_f2B {w : ℂ} {W y : CBall} (hw : Mem w W) (h : n76_kk_f2B W = some y) :
    Mem (n76_kk_F2 w) y := by
  unfold n76_kk_f2B at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨iv, hiv, rfl⟩ := Option.map_eq_some_iff.1 h
  have hzm := n76_kk_mem_expS (mem_mulI hw) hz
  obtain ⟨him, hne⟩ := mem_invB (mem_add mem_one (mem_neg hzm)) hiv
  have := mem_add mem_one (mem_divInt (mem_mul hzm him) (d := 2) (by norm_num))
  convert this using 1
  rw [n76_kk_F2]
  have hne' : 1 - cexp (I * w) ≠ 0 := by simpa [sub_eq_add_neg] using hne
  push_cast
  field_simp
  ring

/-! ### Rectangles -/

/-- The ball about the rectangle `[x₀, x₁] × [y₀, y₁]` (scaled by `S`). -/
def n76_kk_rect (x0 x1 y0 y1 : ℤ) : CBall :=
  ⟨(x0 + x1) / 2, (y0 + y1) / 2,
    max (max (x1 - (x0 + x1) / 2) ((x0 + x1) / 2 - x0))
      (max (y1 - (y0 + y1) / 2) ((y0 + y1) / 2 - y0)) +
    min (max (x1 - (x0 + x1) / 2) ((x0 + x1) / 2 - x0))
      (max (y1 - (y0 + y1) / 2) ((y0 + y1) / 2 - y0)) / 2 + 1⟩

/-- The ball contains the rectangle. -/
def n76_kk_rectOK (x0 x1 y0 y1 : ℤ) : Bool :=
  decide (0 ≤ (n76_kk_rect x0 x1 y0 y1).rad ∧
    (max (x1 - (x0 + x1) / 2) ((x0 + x1) / 2 - x0)) ^ 2 +
      (max (y1 - (y0 + y1) / 2) ((y0 + y1) / 2 - y0)) ^ 2 ≤ (n76_kk_rect x0 x1 y0 y1).rad ^ 2)

lemma n76_kk_mem_rect {x0 x1 y0 y1 : ℤ} (h : n76_kk_rectOK x0 x1 y0 y1 = true) {u : ℂ}
    (hx0 : (x0 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ y1) : Mem u (n76_kk_rect x0 x1 y0 y1) := by
  simp only [n76_kk_rectOK, decide_eq_true_eq] at h
  have hS := S_pos
  set cx := (x0 + x1) / 2
  set cy := (y0 + y1) / 2
  set dx := max (x1 - cx) (cx - x0)
  set dy := max (y1 - cy) (cy - y0)
  have hx : |u.re - cx / S| ≤ dx / S := by
    have a1 : ((x1 - cx : ℤ) : ℝ) ≤ dx := by exact_mod_cast le_max_left _ _
    have a2 : ((cx - x0 : ℤ) : ℝ) ≤ dx := by exact_mod_cast le_max_right _ _
    push_cast at a1 a2
    have k : |u.re * S - cx| ≤ dx := abs_le.2 ⟨by linarith, by linarith⟩
    have e : u.re - cx / S = (u.re * S - cx) / S := by field_simp
    rw [e, abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right k hS.le
  have hy : |u.im - cy / S| ≤ dy / S := by
    have a1 : ((y1 - cy : ℤ) : ℝ) ≤ dy := by exact_mod_cast le_max_left _ _
    have a2 : ((cy - y0 : ℤ) : ℝ) ≤ dy := by exact_mod_cast le_max_right _ _
    push_cast at a1 a2
    have k : |u.im * S - cy| ≤ dy := abs_le.2 ⟨by linarith, by linarith⟩
    have e : u.im - cy / S = (u.im * S - cy) / S := by field_simp
    rw [e, abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right k hS.le
  exact MockTheta.N71.n71_c_mem_box hx hy h.2 h.1

/-! ### Distances to `û^σ` -/

lemma n76_kk_dist_le {u p : ℂ} {x y : CBall} (hu : Mem u x) (hp : Mem p y) {D : ℤ}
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
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by exact_mod_cast h0) hS.le)
      two_ne_zero).1 hsq
  unfold Mem at hu hp
  have := norm_sub_le_norm_sub_add_norm_sub u x.c p
  have h2 := norm_sub_le_norm_sub_add_norm_sub x.c y.c p
  rw [norm_sub_rev p y.c] at hp
  have e : ((D - x.rad - y.rad : ℤ) : ℝ) / S = (D : ℝ) / S - (x.rad : ℝ) / S - (y.rad : ℝ) / S := by
    push_cast; ring
  linarith

lemma n76_kk_dist_gt {u p : ℂ} {x y : CBall} (hu : Mem u x) (hp : Mem p y) {L : ℤ}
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
      linarith
    exact (pow_lt_pow_iff_left₀ (div_nonneg (by exact_mod_cast h0) hS.le) (norm_nonneg _)
      two_ne_zero).1 hsq
  unfold Mem at hu hp
  have := norm_sub_le_norm_sub_add_norm_sub x.c u y.c
  have h2 := norm_sub_le_norm_sub_add_norm_sub u p y.c
  rw [norm_sub_rev x.c u] at this
  have e : ((L + x.rad + y.rad : ℤ) : ℝ) / S = (L : ℝ) / S + (x.rad : ℝ) / S + (y.rad : ℝ) / S := by
    push_cast; ring
  linarith

/-- `⌊1.3·S⌋`. -/
def n76_kk_Dlo : ℤ := 23980767295822417100

/-- `⌈1.3·S⌉`. -/
def n76_kk_Dhi : ℤ := 23980767295822417101

/-- The ball lies in `|û − û^σ| ≤ 1.3`. -/
def n76_kk_inDisc (x : CBall) : Bool :=
  decide (0 ≤ n76_kk_Dlo - x.rad - n76_kk_uB.rad ∧ (x.re - n76_kk_uB.re) ^ 2 +
    (x.im - n76_kk_uB.im) ^ 2 ≤ (n76_kk_Dlo - x.rad - n76_kk_uB.rad) ^ 2)

/-- The ball misses `|û − û^σ| ≤ 1.3`. -/
def n76_kk_far (x : CBall) : Bool :=
  decide (0 ≤ n76_kk_Dhi + x.rad + n76_kk_uB.rad ∧ (n76_kk_Dhi + x.rad + n76_kk_uB.rad) ^ 2 <
    (x.re - n76_kk_uB.re) ^ 2 + (x.im - n76_kk_uB.im) ^ 2)

lemma n76_kk_inDisc_spec {x : CBall} (h : n76_kk_inDisc x = true) {u : ℂ} (hu : Mem u x) :
    ‖u - n76_kk_u‖ ≤ 1.3 := by
  simp only [n76_kk_inDisc, decide_eq_true_eq] at h
  have := n76_kk_dist_le hu n76_kk_mem_uB h.1 h.2
  have h2 : (n76_kk_Dlo : ℝ) / S ≤ 1.3 := by
    rw [div_le_iff₀ S_pos]; norm_num [n76_kk_Dlo, S]
  linarith

lemma n76_kk_far_spec {x : CBall} (h : n76_kk_far x = true) {u : ℂ} (hu : Mem u x) :
    1.3 < ‖u - n76_kk_u‖ := by
  simp only [n76_kk_far, decide_eq_true_eq] at h
  have := n76_kk_dist_gt hu n76_kk_mem_uB h.1 h.2
  have h2 : (1.3 : ℝ) ≤ (n76_kk_Dhi : ℝ) / S := by
    rw [le_div_iff₀ S_pos]; norm_num [n76_kk_Dhi, S]
  linarith

/-! ### The quadtree -/

/-- A quadtree with leaf data in `α`. -/
inductive n76_kk_QT (α : Type) where
  | leaf (a : α)
  | node (a b c d : n76_kk_QT α)

/-- The check of a quadtree on `[x₀, x₁] × [y₀, y₁]` with the leaf check `ok`. -/
def n76_kk_treeOK {α : Type} (ok : α → ℤ → ℤ → ℤ → ℤ → Bool) :
    n76_kk_QT α → ℤ → ℤ → ℤ → ℤ → Bool
  | .leaf a, x0, x1, y0, y1 => ok a x0 x1 y0 y1
  | .node a b c e, x0, x1, y0, y1 =>
      n76_kk_treeOK ok a x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
      n76_kk_treeOK ok b ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
      n76_kk_treeOK ok c x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
      n76_kk_treeOK ok e ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1

theorem n76_kk_tree_spec {α : Type} {ok : α → ℤ → ℤ → ℤ → ℤ → Bool} {P : ℂ → Prop}
    (hok : ∀ a x0 x1 y0 y1, ok a x0 x1 y0 y1 = true → ∀ u : ℂ, (x0 : ℝ) ≤ u.re * S →
      u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 → P u) :
    ∀ (t : n76_kk_QT α) {x0 x1 y0 y1 : ℤ}, n76_kk_treeOK ok t x0 x1 y0 y1 = true →
    ∀ {u : ℂ}, (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 →
    P u
  | .leaf a, _, _, _, _, h, u, hx0, hx1, hy0, hy1 => hok a _ _ _ _ h u hx0 hx1 hy0 hy1
  | .node a b c e, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => by
    simp only [n76_kk_treeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases le_total (u.re * S) (((x0 + x1) / 2 : ℤ) : ℝ) with hx | hx <;>
    rcases le_total (u.im * S) (((y0 + y1) / 2 : ℤ) : ℝ) with hy | hy
    · exact n76_kk_tree_spec hok a h1 hx0 hx hy0 hy
    · exact n76_kk_tree_spec hok c h3 hx0 hx hy hy1
    · exact n76_kk_tree_spec hok b h2 hx hx1 hy0 hy
    · exact n76_kk_tree_spec hok e h4 hx hx1 hy hy1

/-! ### The leaf checks -/

/-- Zeros: `none` = the cell lies in `|û − û^σ| ≤ 1.3`; `some (ρ, N)` = `|f̃| ≥ 1/S` there. -/
def n76_kk_zOK : Option (ℤ × ℕ) → ℤ → ℤ → ℤ → ℤ → Bool
  | none, x0, x1, y0, y1 => n76_kk_rectOK x0 x1 y0 y1 && n76_kk_inDisc (n76_kk_rect x0 x1 y0 y1)
  | some (ρ, N), x0, x1, y0, y1 => n76_kk_rectOK x0 x1 y0 y1 &&
      (n76_kk_kfB (n76_kk_rect x0 x1 y0 y1) ρ N).elim false fun y ↦ absGe y 1

/-- The conclusion of the zero tree at a point. -/
def n76_kk_ZC (u : ℂ) : Prop :=
  u ∈ n76_kk_strip → ‖u - n76_kk_u‖ ≤ 1.3 ∨ n76_kk_F u ≠ 0

lemma n76_kk_zOK_spec : ∀ a x0 x1 y0 y1, n76_kk_zOK a x0 x1 y0 y1 = true → ∀ u : ℂ,
    (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 → n76_kk_ZC u
  | none, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => fun _ ↦ by
    simp only [n76_kk_zOK, Bool.and_eq_true] at h
    exact Or.inl (n76_kk_inDisc_spec h.2 (n76_kk_mem_rect h.1 hx0 hx1 hy0 hy1))
  | some (ρ, N), x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => fun hs ↦ by
    simp only [n76_kk_zOK, Bool.and_eq_true] at h
    have hu := n76_kk_mem_rect h.1 hx0 hx1 hy0 hy1
    right
    cases hk : n76_kk_kfB (n76_kk_rect x0 x1 y0 y1) ρ N with
    | none => rw [hk] at h; simp at h
    | some y =>
      rw [hk] at h
      have h1 := absGe_spec (n76_kk_mem_kfB hu hs hk) h.2
      intro h0
      rw [h0, norm_zero] at h1
      have : (0 : ℝ) < (1 : ℤ) / (S : ℝ) := by norm_num [S]
      linarith

/-- `⌊0.32·S⌋`. -/
def n76_kk_K : ℤ := 5902958103587056517

/-- `‖w‖ ≤ q/S` on a ball (the Euclidean norm of the centre). -/
def n76_kk_normLe (x : CBall) (q : ℤ) : Bool :=
  decide (0 ≤ q - x.rad ∧ x.re ^ 2 + x.im ^ 2 ≤ (q - x.rad) ^ 2)

lemma n76_kk_normLe_spec {w : ℂ} {x : CBall} (hw : Mem w x) {q : ℤ}
    (h : n76_kk_normLe x q = true) : ‖w‖ ≤ (q : ℝ) / S := by
  simp only [n76_kk_normLe, decide_eq_true_eq] at h
  have h0 : Mem (0 : ℂ) ⟨0, 0, 0⟩ := by
    unfold Mem
    have e : (⟨0, 0, 0⟩ : CBall).c = 0 := by apply Complex.ext <;> simp [c]
    rw [e]; simp
  have h' : (x.re - 0) ^ 2 + (x.im - 0) ^ 2 ≤ (q - x.rad - 0) ^ 2 := by simpa using h.2
  have := n76_kk_dist_le hw h0 (by simpa using h.1) h'
  simpa using this

/-- The ball of `f̃″(û^σ)`. -/
def n76_kk_cB : CBall := ⟨12746386664047952400, 43, 2330⟩

/-- The result of an enclosure is the ball `y`. -/
def n76_kk_isB (o : Option CBall) (y : CBall) : Bool :=
  match o with
  | some x => decide (x.re = y.re ∧ x.im = y.im ∧ x.rad = y.rad)
  | none => false

lemma n76_kk_isB_spec {o : Option CBall} {y : CBall} (h : n76_kk_isB o y = true) :
    o = some y := by
  unfold n76_kk_isB at h
  split at h
  · next x =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases x; cases y; simp_all
  · cases h

/-- `f̃″`: `false` = the cell misses `|û − û^σ| ≤ 1.3`; `true` = `|f̃″ − f̃″(û^σ)| ≤ 0.32`. -/
def n76_kk_dOK : Bool → ℤ → ℤ → ℤ → ℤ → Bool
  | false, x0, x1, y0, y1 => n76_kk_rectOK x0 x1 y0 y1 && n76_kk_far (n76_kk_rect x0 x1 y0 y1)
  | true, x0, x1, y0, y1 => n76_kk_rectOK x0 x1 y0 y1 &&
      (n76_kk_f2B (n76_kk_rect x0 x1 y0 y1)).elim false fun y ↦
        n76_kk_normLe (add y (neg n76_kk_cB)) n76_kk_K

/-- The conclusion of the `f̃″` tree at a point, given `f̃″(û^σ) ∈ n76_kk_cB`. -/
def n76_kk_DC (u : ℂ) : Prop :=
  Mem (n76_kk_F2 n76_kk_u) n76_kk_cB → ‖u - n76_kk_u‖ ≤ 1.3 →
    ‖n76_kk_F2 u - n76_kk_F2 n76_kk_u‖ ≤ 0.32

lemma n76_kk_dOK_spec : ∀ a x0 x1 y0 y1, n76_kk_dOK a x0 x1 y0 y1 = true → ∀ u : ℂ,
    (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 → n76_kk_DC u
  | false, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => fun _ hd ↦ by
    simp only [n76_kk_dOK, Bool.and_eq_true] at h
    exact absurd hd (not_le.2 (n76_kk_far_spec h.2 (n76_kk_mem_rect h.1 hx0 hx1 hy0 hy1)))
  | true, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => fun hc _ ↦ by
    simp only [n76_kk_dOK, Bool.and_eq_true] at h
    have hu := n76_kk_mem_rect h.1 hx0 hx1 hy0 hy1
    cases hk : n76_kk_f2B (n76_kk_rect x0 x1 y0 y1) with
    | none => rw [hk] at h; simp at h
    | some y =>
      rw [hk] at h
      have h1 := n76_kk_normLe_spec (mem_add (n76_kk_mem_f2B hu hk) (mem_neg hc)) h.2
      have h2 : (n76_kk_K : ℝ) / S ≤ 0.32 := by
        rw [div_le_iff₀ S_pos]; norm_num [n76_kk_K, S]
      rw [← sub_eq_add_neg] at h1
      linarith

/-! ### Edges -/

/-- `[lo, hi]` is covered by the closed intervals `[p.1, p.2]` in order. -/
def n76_kk_covers : ℤ → List (ℤ × ℤ) → ℤ → Bool
  | _, [], _ => false
  | lo, [p], hi => decide (p.1 ≤ lo ∧ hi ≤ p.2)
  | lo, p :: q :: ps, hi => decide (p.1 ≤ lo) && n76_kk_covers p.2 (q :: ps) hi

lemma n76_kk_covers_spec : ∀ {ps : List (ℤ × ℤ)} {lo hi : ℤ}, n76_kk_covers lo ps hi = true →
    ∀ {x : ℝ}, (lo : ℝ) ≤ x → x ≤ hi → ∃ p ∈ ps, (p.1 : ℝ) ≤ x ∧ x ≤ p.2
  | [], _, _, h, _, _, _ => by simp [n76_kk_covers] at h
  | [p], lo, hi, h, x, h0, h1 => by
    simp only [n76_kk_covers, decide_eq_true_eq] at h
    refine ⟨p, by simp, ?_, ?_⟩
    · linarith [(by exact_mod_cast h.1 : (p.1 : ℝ) ≤ lo)]
    · linarith [(by exact_mod_cast h.2 : (hi : ℝ) ≤ p.2)]
  | p :: q :: ps, lo, hi, h, x, h0, h1 => by
    simp only [n76_kk_covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hx : x ≤ p.2
    · exact ⟨p, by simp, by linarith [(by exact_mod_cast h.1 : (p.1 : ℝ) ≤ lo)], hx⟩
    · obtain ⟨r, hr, hr'⟩ := n76_kk_covers_spec h.2 (le_of_lt (not_le.1 hx)) h1
      exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩

/-- A segment: end points, `ρ`, `N`. -/
abbrev n76_kk_Seg := ℤ × ℤ × ℤ × ℕ

/-- `|f̃| ≥ q/S` on the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
def n76_kk_cellOK (x0 x1 y0 y1 ρ : ℤ) (N : ℕ) (q : ℤ) : Bool :=
  n76_kk_rectOK x0 x1 y0 y1 &&
    (n76_kk_kfB (n76_kk_rect x0 x1 y0 y1) ρ N).elim false fun y ↦ absGe y q

lemma n76_kk_cellOK_spec {x0 x1 y0 y1 ρ : ℤ} {N : ℕ} {q : ℤ}
    (h : n76_kk_cellOK x0 x1 y0 y1 ρ N q = true) {u : ℂ} (hs : u ∈ n76_kk_strip)
    (hx0 : (x0 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ y1) : (q : ℝ) / S ≤ ‖n76_kk_F u‖ := by
  simp only [n76_kk_cellOK, Bool.and_eq_true] at h
  have hu := n76_kk_mem_rect h.1 hx0 hx1 hy0 hy1
  cases hk : n76_kk_kfB (n76_kk_rect x0 x1 y0 y1) ρ N with
  | none => rw [hk] at h; simp at h
  | some y => rw [hk] at h; exact absGe_spec (n76_kk_mem_kfB hu hs hk) h.2

/-- A vertical edge `[xl, xh] × [lo, hi]` covered by segments in `y`. -/
def n76_kk_vOK (xl xh q lo hi : ℤ) (L : List n76_kk_Seg) : Bool :=
  n76_kk_covers lo (L.map fun s ↦ (s.1, s.2.1)) hi &&
    L.all fun s ↦ n76_kk_cellOK xl xh s.1 s.2.1 s.2.2.1 s.2.2.2 q

/-- A horizontal edge `[lo, hi] × [yl, yh]` covered by segments in `x`. -/
def n76_kk_hOK (yl yh q lo hi : ℤ) (L : List n76_kk_Seg) : Bool :=
  n76_kk_covers lo (L.map fun s ↦ (s.1, s.2.1)) hi &&
    L.all fun s ↦ n76_kk_cellOK s.1 s.2.1 yl yh s.2.2.1 s.2.2.2 q

theorem n76_kk_vOK_spec {xl xh q lo hi : ℤ} {L : List n76_kk_Seg}
    (h : n76_kk_vOK xl xh q lo hi L = true) {u : ℂ} (hs : u ∈ n76_kk_strip)
    (hx0 : (xl : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ xh) (hy0 : (lo : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ hi) : (q : ℝ) / S ≤ ‖n76_kk_F u‖ := by
  simp only [n76_kk_vOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, hp1, hp2⟩ := n76_kk_covers_spec h.1 hy0 hy1
  obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hp
  exact n76_kk_cellOK_spec (h.2 s hs') hs hx0 hx1 hp1 hp2

theorem n76_kk_hOK_spec {yl yh q lo hi : ℤ} {L : List n76_kk_Seg}
    (h : n76_kk_hOK yl yh q lo hi L = true) {u : ℂ} (hs : u ∈ n76_kk_strip)
    (hy0 : (yl : ℝ) ≤ u.im * S) (hy1 : u.im * S ≤ yh) (hx0 : (lo : ℝ) ≤ u.re * S)
    (hx1 : u.re * S ≤ hi) : (q : ℝ) / S ≤ ‖n76_kk_F u‖ := by
  simp only [n76_kk_hOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, hp1, hp2⟩ := n76_kk_covers_spec h.1 hx0 hx1
  obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hp
  exact n76_kk_cellOK_spec (h.2 s hs') hs hp1 hp2 hy0 hy1

/-! ### Rectangles of points and splitting -/

/-- `u` lies in the rectangle `[x₀, x₁] × [y₀, y₁]` (scaled by `S`). -/
def n76_kk_InR (x0 x1 y0 y1 : ℤ) (u : ℂ) : Prop :=
  (x0 : ℝ) ≤ u.re * S ∧ u.re * S ≤ x1 ∧ (y0 : ℝ) ≤ u.im * S ∧ u.im * S ≤ y1

lemma n76_kk_splitX {P : ℂ → Prop} {x0 xm x1 y0 y1 : ℤ}
    (h1 : ∀ u, n76_kk_InR x0 xm y0 y1 u → P u) (h2 : ∀ u, n76_kk_InR xm x1 y0 y1 u → P u) :
    ∀ u, n76_kk_InR x0 x1 y0 y1 u → P u := fun u ⟨a, b, c, d⟩ ↦ by
  rcases le_total (u.re * S) (xm : ℝ) with h | h
  · exact h1 u ⟨a, h, c, d⟩
  · exact h2 u ⟨h, b, c, d⟩

lemma n76_kk_splitY {P : ℂ → Prop} {x0 x1 y0 ym y1 : ℤ}
    (h1 : ∀ u, n76_kk_InR x0 x1 y0 ym u → P u) (h2 : ∀ u, n76_kk_InR x0 x1 ym y1 u → P u) :
    ∀ u, n76_kk_InR x0 x1 y0 y1 u → P u := fun u ⟨a, b, c, d⟩ ↦ by
  rcases le_total (u.im * S) (ym : ℝ) with h | h
  · exact h1 u ⟨a, b, c, h⟩
  · exact h2 u ⟨a, b, h, d⟩

lemma n76_kk_quad {P : ℂ → Prop} {x0 xm x1 y0 ym y1 : ℤ}
    (h1 : ∀ u, n76_kk_InR x0 xm y0 ym u → P u) (h2 : ∀ u, n76_kk_InR xm x1 y0 ym u → P u)
    (h3 : ∀ u, n76_kk_InR x0 xm ym y1 u → P u) (h4 : ∀ u, n76_kk_InR xm x1 ym y1 u → P u) :
    ∀ u, n76_kk_InR x0 x1 y0 y1 u → P u :=
  n76_kk_splitY (n76_kk_splitX h1 h2) (n76_kk_splitX h3 h4)

lemma n76_kk_zR {t : n76_kk_QT (Option (ℤ × ℕ))} {x0 x1 y0 y1 : ℤ}
    (h : n76_kk_treeOK n76_kk_zOK t x0 x1 y0 y1 = true) :
    ∀ u, n76_kk_InR x0 x1 y0 y1 u → n76_kk_ZC u := fun _ ⟨a, b, c, d⟩ ↦
  n76_kk_tree_spec n76_kk_zOK_spec t h a b c d

lemma n76_kk_dR {t : n76_kk_QT Bool} {x0 x1 y0 y1 : ℤ}
    (h : n76_kk_treeOK n76_kk_dOK t x0 x1 y0 y1 = true) :
    ∀ u, n76_kk_InR x0 x1 y0 y1 u → n76_kk_DC u := fun _ ⟨a, b, c, d⟩ ↦
  n76_kk_tree_spec n76_kk_dOK_spec t h a b c d

/-- The conclusion on an edge. -/
def n76_kk_BC (q : ℤ) (u : ℂ) : Prop := u ∈ n76_kk_strip → (q : ℝ) / S ≤ ‖n76_kk_F u‖

lemma n76_kk_vR {xl xh q lo hi : ℤ} {L : List n76_kk_Seg} (h : n76_kk_vOK xl xh q lo hi L = true) :
    ∀ u, n76_kk_InR xl xh lo hi u → n76_kk_BC q u := fun _ ⟨a, b, c, d⟩ hs ↦
  n76_kk_vOK_spec h hs a b c d

lemma n76_kk_hR {yl yh q lo hi : ℤ} {L : List n76_kk_Seg} (h : n76_kk_hOK yl yh q lo hi L = true) :
    ∀ u, n76_kk_InR lo hi yl yh u → n76_kk_BC q u := fun _ ⟨a, b, c, d⟩ hs ↦
  n76_kk_hOK_spec h hs c d a b

/-! ### Short names for the certificate data -/

/-- The disc leaf of the zero tree. -/
def n76_kk_zD : n76_kk_QT (Option (ℤ × ℕ)) := .leaf none

/-- A checked leaf of the zero tree. -/
def n76_kk_zL (ρ : ℤ) (N : ℕ) : n76_kk_QT (Option (ℤ × ℕ)) := .leaf (some (ρ, N))

/-- A node of the zero tree. -/
def n76_kk_zN (a b c d : n76_kk_QT (Option (ℤ × ℕ))) : n76_kk_QT (Option (ℤ × ℕ)) :=
  .node a b c d

/-- A leaf of the `f̃″` tree missing the disc. -/
def n76_kk_dF : n76_kk_QT Bool := .leaf false

/-- A checked leaf of the `f̃″` tree. -/
def n76_kk_dT : n76_kk_QT Bool := .leaf true

/-- A node of the `f̃″` tree. -/
def n76_kk_dN (a b c d : n76_kk_QT Bool) : n76_kk_QT Bool := .node a b c d

end MockTheta.N76
