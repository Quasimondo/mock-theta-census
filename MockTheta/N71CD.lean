module

public import MockTheta.N71CDQ0
public import MockTheta.N71CDQ1
public import MockTheta.N71CDQ2
public import MockTheta.N71CDQ3
public import MockTheta.N71C3Core
public import MockTheta.N71CB
public import MockTheta.N71CV
import Mathlib.Tactic

/-!
# Lemma P269 (d) of v218: the statement (K)

`Y⁽¹⁾_φ = {Ξ ≠ 0 : φ ≤ arg Ξ ≤ 90°, Re(e^{−iφ}Ξ) ≤ γ(σ)}`, and for `φ > θ*`
`Y⁽²⁾_φ = {Ξ ≠ 0 : θ* ≤ arg Ξ ≤ φ, Re(e^{−iφ}Ξ) ≤ γ(σ)}` (`φ = arctan σ`, `θ* = arg Ξ*`).
For `σ ∈ [σ_j, σ_{j+1}]` both lie in the triangle `Q_j` of `N71CDCheck.lean`
(`n71_c_cover`): `arg Ξ ∈ [min(φ, θ*), 90°]` gives `a, b ≥ 0` and `b ≥ s_j a` (as
`tan θ* ≥ 1.732`), and `a + σb = m·Re(e^{−iφ}Ξ) ≤ γm ≤ G_j`. The quadtree excludes `f(Z)` from
every `Q_j`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

open QSeries.Ball

/-- `Y⁽¹⁾_φ`, `φ = arctan σ`. -/
def n71_c_Yset1 (σ : ℝ) : Set ℂ := {w | w ≠ 0 ∧ Real.arctan σ ≤ arg w ∧ arg w ≤ Real.pi / 2 ∧
  (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * w).re ≤ n71_gam σ}

/-- `Y⁽²⁾_φ` (empty unless `φ > θ*`). -/
def n71_c_Yset2 (σ : ℝ) : Set ℂ := {w | arg n71_c_Xi < Real.arctan σ ∧ w ≠ 0 ∧
  arg n71_c_Xi ≤ arg w ∧ arg w ≤ Real.arctan σ ∧
  (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * w).re ≤ n71_gam σ}

/-- The intervals cover `[lo, 8]`. -/
def n71_c_coversQ : List (ℚ × ℚ × ℚ × ℚ) → ℚ → Bool
  | [], _ => false
  | q :: L, lo => decide (q.1 ≤ lo) && (decide (8 ≤ q.2.1) || n71_c_coversQ L q.2.1)

lemma n71_c_coversQ_spec : ∀ (L : List (ℚ × ℚ × ℚ × ℚ)) (lo : ℚ), n71_c_coversQ L lo = true →
    ∀ σ : ℝ, (lo : ℝ) ≤ σ → σ ≤ 8 → ∃ q ∈ L, (q.1 : ℝ) ≤ σ ∧ σ ≤ q.2.1 := by
  intro L
  induction L with
  | nil => intro lo h; simp [n71_c_coversQ] at h
  | cons q L ih =>
    intro lo h σ h1 h2
    simp only [n71_c_coversQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases le_total σ q.2.1 with hs | hs
    · have : (q.1 : ℝ) ≤ lo := by exact_mod_cast h.1
      exact ⟨q, List.mem_cons_self, by linarith, hs⟩
    · rcases h.2 with h8 | h'
      · have : (8 : ℝ) ≤ q.2.1 := by exact_mod_cast h8
        exact ⟨q, List.mem_cons_self, by
          have : (q.1 : ℝ) ≤ lo := by exact_mod_cast h.1
          linarith, by linarith⟩
      · obtain ⟨q', hq', hh⟩ := ih _ h' σ hs h2
        exact ⟨q', List.mem_cons_of_mem _ hq', hh⟩

/-- The properties of the list used by the cover. -/
def n71_c_Qprop (q : ℚ × ℚ × ℚ × ℚ) : Bool :=
  decide (0 ≤ q.1 ∧ 0 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.1 ∧ q.2.2.1 ≤ 1732 / 1000 ∧ 0 ≤ q.2.2.2 ∧
    1 + q.2.1 ^ 2 ≤ q.2.2.2 ^ 2 ∧ q.1 ≤ q.2.1)

lemma n71_c_Qlist_ok : n71_c_Qlist.all n71_c_Qprop = true ∧ n71_c_coversQ n71_c_Qlist (2 / 5) =
    true := by decide +kernel

/-- `arg w ∈ [a, π/2]` gives `Re w, Im w ≥ 0` and `Re w·sin a ≤ Im w·cos a`. -/
lemma n71_c_arg_sector {w : ℂ} (hw : w ≠ 0) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ arg w)
    (hb : arg w ≤ Real.pi / 2) :
    0 ≤ w.re ∧ 0 ≤ w.im ∧ w.re * Real.sin a ≤ w.im * Real.cos a := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hre : w.re = ‖w‖ * Real.cos (arg w) := by rw [cos_arg hw]; field_simp
  have him : w.im = ‖w‖ * Real.sin (arg w) := by rw [sin_arg]; field_simp
  have hc : 0 ≤ Real.cos (arg w) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by
    linarith [Real.pi_pos]) hb
  have hs : 0 ≤ Real.sin (arg w) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos])
  have hd : 0 ≤ Real.sin (arg w - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hd
  refine ⟨by rw [hre]; positivity, by rw [him]; positivity, ?_⟩
  rw [hre, him]; nlinarith

/-- `tan(π/3 − 9·10⁻¹⁰) ≥ 1.732`. -/
lemma n71_c_tan_a0 : 1732 / 1000 * Real.cos (Real.pi / 3 - 1 / 10 ^ 9) ≤
    Real.sin (Real.pi / 3 - 1 / 10 ^ 9) := by
  have hs := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
    (by linarith [Real.pi_gt_three])
  have hc := Real.one_sub_sq_div_two_le_cos (x := 1 / 10 ^ 9)
  have hc1 := Real.cos_le_one (1 / 10 ^ 9)
  obtain ⟨s1, s2⟩ := n71_c_sqrt3
  rw [Real.sin_sub, Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  nlinarith

/-- **The cover**: `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ ⊆ Q_j` for `σ ∈ [σ_j, σ_{j+1}]`. -/
lemma n71_c_cover {q : ℚ × ℚ × ℚ × ℚ} (hq : n71_c_Qprop q = true) {σ : ℝ}
    (h1 : (q.1 : ℝ) ≤ σ) (h2 : σ ≤ q.2.1) {w : ℂ} (hw : w ∈ n71_c_Yset1 σ ∪ n71_c_Yset2 σ) :
    w ∈ n71_c_Qset q := by
  simp only [n71_c_Qprop, decide_eq_true_eq] at hq
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hq
  have q1 : (0 : ℝ) ≤ q.1 := by exact_mod_cast p1
  have q2 : (0 : ℝ) ≤ q.2.2.1 := by exact_mod_cast p2
  have q3 : (q.2.2.1 : ℝ) ≤ q.1 := by exact_mod_cast p3
  have q4 : (q.2.2.1 : ℝ) ≤ 1732 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 p4; push_cast at this; linarith
  have q5 : (0 : ℝ) ≤ q.2.2.2 := by exact_mod_cast p5
  have q6 : (1 + q.2.1 ^ 2 : ℝ) ≤ q.2.2.2 ^ 2 := by exact_mod_cast p6
  have hσ0 : 0 ≤ σ := by linarith
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hmm := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)
  have hat := Real.arctan_lt_pi_div_two σ
  have hat0 : 0 ≤ Real.arctan σ := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hσ0
  -- the common part: `0 ≤ a, 0 ≤ b, s·a ≤ b` and `Re(e^{−iφ}w) ≤ γ`
  have key : 0 ≤ w.re ∧ 0 ≤ w.im ∧ (q.2.2.1 : ℝ) * w.re ≤ w.im ∧
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * w).re ≤ n71_gam σ := by
    rcases hw with ⟨hw0, ha, hb, hg⟩ | ⟨-, hw0, ha, hb, hg⟩
    · obtain ⟨r0, i0, hsc⟩ := n71_c_arg_sector hw0 hat0 ha hb
      rw [Real.sin_arctan, Real.cos_arctan] at hsc
      have e1 : w.re * (σ / √(1 + σ ^ 2)) = w.re * σ / √(1 + σ ^ 2) := by ring
      have e2 : w.im * (1 / √(1 + σ ^ 2)) = w.im / √(1 + σ ^ 2) := by ring
      rw [e1, e2, div_le_div_iff_of_pos_right hm] at hsc
      refine ⟨r0, i0, ?_, hg⟩
      nlinarith [mul_le_mul_of_nonneg_right (q3.trans h1) r0]
    · obtain ⟨t1, -⟩ := abs_lt.1 n71_c_Xi_polar.2
      have hp := Real.pi_gt_three
      have ha0 : Real.pi / 3 - 1 / 10 ^ 9 ≤ arg w := by
        norm_num at t1 ⊢; linarith
      obtain ⟨r0, i0, hsc⟩ := n71_c_arg_sector hw0 (by linarith) ha0 (by linarith)
      have ht := n71_c_tan_a0
      have hc : 0 < Real.cos (Real.pi / 3 - 1 / 10 ^ 9) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      refine ⟨r0, i0, ?_, hg⟩
      have : 1732 / 1000 * w.re ≤ w.im := by
        have a := mul_le_mul_of_nonneg_left ht r0
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right q4 r0]
  obtain ⟨r0, i0, hs, hg⟩ := key
  refine ⟨r0, i0, hs, ?_⟩
  rw [n71_c3_rot_re, div_le_iff₀ hm, n71_c3_gam_eq] at hg
  obtain ⟨v1, v2⟩ := n71_c_V_bounds
  have hM : √(1 + σ ^ 2) ≤ q.2.2.2 := by
    rw [Real.sqrt_le_left q5]
    nlinarith
  have hqup : 8 * σ - 1 - σ ^ 2 ≤ 8 * (q.2.1 : ℝ) - 1 - (q.1 : ℝ) ^ 2 := by nlinarith
  have hmax : max 0 (V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * √(1 + σ ^ 2))) * √(1 + σ ^ 2) ≤
      (n71_c_Vhi : ℝ) * max 0 (8 * (q.2.1 : ℝ) - 1 - (q.1 : ℝ) ^ 2) / 16 := by
    rcases le_total (V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * √(1 + σ ^ 2))) 0 with hc | hc
    · rw [max_eq_left hc, zero_mul]
      have : (0 : ℝ) ≤ n71_c_Vhi := by norm_num [n71_c_Vhi]
      positivity
    · rw [max_eq_right hc]
      have e : V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * √(1 + σ ^ 2)) * √(1 + σ ^ 2) =
          V210.Vcl * (8 * σ - 1 - σ ^ 2) / 16 := by field_simp
      rw [e]
      have hq0 : 0 ≤ 8 * σ - 1 - σ ^ 2 := by
        by_contra hneg; push Not at hneg
        have : V210.Vcl * (8 * σ - 1 - σ ^ 2) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
        have : V210.Vcl * (8 * σ - 1 - σ ^ 2) / (16 * √(1 + σ ^ 2)) < 0 :=
          div_neg_of_neg_of_pos this (by positivity)
        linarith
      have hV : V210.Vcl ≤ (n71_c_Vhi : ℝ) := by norm_num [n71_c_Vhi] at v2 ⊢; linarith
      have a := mul_le_mul hV (le_trans hqup (le_max_right 0 _)) hq0 (by norm_num [n71_c_Vhi])
      linarith
  simp only [n71_c_G]
  push_cast
  have b := mul_le_mul_of_nonneg_left h1 i0
  nlinarith

/-- **Lemma P269 (d)** (`(K)`): for `u ∈ Z` and `0.4 ≤ σ ≤ 8`, `f(u) ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`. -/
theorem n71_c_K {u : ℂ} (hu : u ∈ n71_c_Z) {σ : ℝ} (hσ : σ ∈ Set.Icc (0.4 : ℝ) 8) :
    n71_fi u ∉ n71_c_Yset1 σ ∪ n71_c_Yset2 σ := by
  intro hw
  obtain ⟨hok, hcov⟩ := n71_c_Qlist_ok
  obtain ⟨q, hq, hq1, hq2⟩ := n71_c_coversQ_spec _ _ hcov σ
    (by have := hσ.1; norm_num at this ⊢; linarith) hσ.2
  have hp := List.all_eq_true.1 hok q hq
  have hQ := n71_c_cover hp hq1 hq2 hw
  have hp' := hp
  simp only [n71_c_Qprop, decide_eq_true_eq] at hp'
  obtain ⟨p1, p2, -⟩ := hp'
  have hS := S_pos
  have hz := hu
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  have hre0 : (n71_c_X0 : ℝ) ≤ u.re * S := by
    simp only [n71_c_X0, S]; push_cast; nlinarith
  have hre1 : u.re * S ≤ n71_c_X1 := by simp only [n71_c_X1, S]; push_cast; nlinarith
  have him0 : (n71_c_Y0 : ℝ) ≤ u.im * S := by
    have ht := n71_c_tan20
    have hp := Real.pi_gt_d2
    have : 0.05 ≤ u.im := by
      have hpos : 0.15 ≤ u.re + Real.pi / 2 := by linarith
      nlinarith
    simp only [n71_c_Y0, S]; push_cast; nlinarith
  have him1 : u.im * S ≤ n71_c_Y1 := by simp only [n71_c_Y1, S]; push_cast; nlinarith
  rcases le_total (u.re * S) (n71_c_Xm : ℝ) with hx | hx <;>
    rcases le_total (u.im * S) (n71_c_Ym : ℝ) with hy | hy
  · exact n71_c_tree_spec 11 n71_c_tree0 hz hre0 hx him0 hy q hq p1 p2 hQ
  · exact n71_c_tree_spec 11 n71_c_tree2 hz hre0 hx hy him1 q hq p1 p2 hQ
  · exact n71_c_tree_spec 11 n71_c_tree1 hz hx hre1 him0 hy q hq p1 p2 hQ
  · exact n71_c_tree_spec 11 n71_c_tree3 hz hx hre1 hy him1 q hq p1 p2 hQ

end MockTheta.N71
