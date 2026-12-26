module

public import MockTheta.N77SP363Defs
public import MockTheta.N77SSpec362
import Mathlib.Tactic

/-!
# Soundness of the check of one box for v268 Lemma P363

`n77_ss_box363_spec`: if `n77_ss_box363 b cf = true`, then `n77_ss_P363 b a` (Lemma P363 for the
text's contour `C_a` of the box `b`) for every `a` with `x₀ ≤ a·S ≤ x₁`. Also `n77_ss_rayL9`, the
left ray for `Re P ≤ −0.9`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- **The left ray** `P − r`, `r ≥ 0`, for `Re P ≤ −0.9` and `Im P − 2π(1 − a) − 0.63 ≥ μ`. -/
lemma n77_ss_rayL9 {a μ : ℝ} {P : ℂ} (hre : P.re ≤ -9 / 10)
    (hrate : μ ≤ P.im - 2 * π * (1 - a) - 63 / 100) {r : ℝ} (hr : 0 ≤ r) :
    μ * r ≤ (n51_gV a (P - r) - n51_gV a P).im ∧ (n51_gV a (P - r) - n51_gV a P).re ≤ 0 := by
  have hw : ∀ t : ℝ, (P - t).re = P.re - t ∧ (P - t).im = P.im := fun t ↦ by simp
  have he9 : Real.exp (-(9 / 10)) ≤ 42 / 100 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 20 by norm_num)
    have h2 : Real.exp (9 / 10) = Real.exp (9 / 20) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : (100 / 42 : ℝ) ≤ Real.exp (9 / 10) := by
      rw [h2]; nlinarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hlog : ∀ t : ℝ, 0 ≤ t → ‖cexp (P - t)‖ ≤ 42 / 100 ∧
      ‖Complex.log (1 + cexp (P - t))‖ ≤ 3 / 2 * ‖cexp (P - t)‖ := by
    intro t ht
    have he : ‖cexp (P - t)‖ ≤ 42 / 100 := by
      rw [Complex.norm_exp, (hw t).1]
      exact (Real.exp_le_exp.2 (by linarith)).trans he9
    exact ⟨he, Complex.norm_log_one_add_half_le_self (by linarith)⟩
  have hsl : ∀ t : ℝ, 0 ≤ t → 1 + cexp (P - t) ∈ slitPlane := by
    intro t ht
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have := (Complex.abs_re_le_norm (cexp (P - t))).trans (hlog t ht).1
    rw [add_re, one_re]; linarith [(abs_le.1 this).1]
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t : ℝ ↦ n51_gV a (P - t))
      (-n51_gV1 a (P - t)) t := by
    intro t ht
    have hc : HasDerivAt (fun z : ℂ ↦ P - z) (-1) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_sub P
    have := ((n77_c_hasDerivAt_V a (hsl t ht)).comp (t : ℂ) hc).comp_ofReal
    simpa using this
  have hray := n77_c_ray (μ := μ) hderiv
    (fun t ht ↦ by
      obtain ⟨he, hl⟩ := hlog t ht
      have hl2 := (Complex.abs_im_le_norm _).trans hl
      rw [abs_le] at hl2
      rw [neg_im, n77_c_V1_im, (hw t).2]
      have : 3 / 2 * ‖cexp (P - t)‖ ≤ 63 / 100 := by linarith
      linarith [hl2.1])
    (fun t ht ↦ by
      obtain ⟨he, hl⟩ := hlog t ht
      have hl2 := (Complex.abs_re_le_norm _).trans hl
      rw [abs_le] at hl2
      rw [neg_re, n77_c_V1_re, (hw t).1]
      have : 3 / 2 * ‖cexp (P - t)‖ ≤ 63 / 100 := by linarith
      linarith [hl2.2])
    r hr
  simpa using hray

lemma n77_ss_mem_u13 : Mem 1 n77_ss_P3.u1 := mem_one

lemma n77_ss_mem_u23 : Mem (-I) n77_ss_P3.u2 := by
  have := mem_neg (mem_mulI mem_one); rwa [mul_one] at this

/-- The channels of `n77_ss_P3` are `Im D ≥ m/50` and `Re D ≤ 0`. -/
lemma n77_ss_Pt3 {a : ℝ} {w0 w : ℂ} (h : n77_ss_Pt n77_ss_P3 a w0 1 (-I) w) :
    1 / 50 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (n51_gV a w - n51_gV a w0).im ∧
      (n51_gV a w - n51_gV a w0).re ≤ 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [n77_ss_P3, n77_c_D] at h1 h2
  push_cast at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  have : (-I * (n51_gV a w - n51_gV a w0)).im = -(n51_gV a w - n51_gV a w0).re := by simp
  rw [this] at h2
  linarith

/-- The first point of a ray in the channels of `n77_ss_P3`. -/
lemma n77_ss_pt3 {a : ℝ} {w0 w : ℂ}
    (h : ((n77_ss_P3.n1 : ℤ) : ℝ) / (n77_ss_P3.d1 : ℤ) * ‖w - w0‖ ≤ (1 * n77_c_D a w0 w).im ∧
      ((n77_ss_P3.n2 : ℤ) : ℝ) / (n77_ss_P3.d2 : ℤ) * ‖w - w0‖ ≤ (-I * n77_c_D a w0 w).im) :
    1 / 50 * ‖w - w0‖ ≤ (n51_gV a w - n51_gV a w0).im ∧ (n51_gV a w - n51_gV a w0).re ≤ 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [n77_ss_P3, n77_c_D] at h1 h2
  push_cast at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  have : (-I * (n51_gV a w - n51_gV a w0)).im = -(n51_gV a w - n51_gV a w0).re := by simp
  rw [this] at h2
  linarith

/-- A ray continued from its first point `P`: `Im` grows at a rate `μ ≥ 1/50`, `Re` does not. -/
lemma n77_ss_ray_comb3 {a μ t : ℝ} {w0 P w : ℂ} (ht : 0 ≤ t) (hμ : 1 / 50 ≤ μ)
    (hw : ‖w - w0‖ ≤ ‖P - w0‖ + t)
    (hP : 1 / 50 * ‖P - w0‖ ≤ (n51_gV a P - n51_gV a w0).im ∧
      (n51_gV a P - n51_gV a w0).re ≤ 0)
    (hΔ : μ * t ≤ (n51_gV a w - n51_gV a P).im ∧ (n51_gV a w - n51_gV a P).re ≤ 0) :
    1 / 50 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (n51_gV a w - n51_gV a w0).im ∧
      (n51_gV a w - n51_gV a w0).re ≤ 0 := by
  have e : n51_gV a w - n51_gV a w0 = (n51_gV a P - n51_gV a w0) + (n51_gV a w - n51_gV a P) := by
    ring
  rw [e, add_im, add_re]
  refine ⟨?_, by linarith [hP.2, hΔ.2]⟩
  have hm : min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ ‖P - w0‖ + t := (min_le_right _ _).trans hw
  nlinarith [hP.1, hΔ.1]

/-! ### Balls -/

lemma n77_ss_mem_epsB (b : n77_ss_Box3) : Mem ((n77_ss_eps b : ℝ) : ℂ) (n77_ss_epsB b) := by
  rw [n77_ss_epsB]
  have h := mem_divInt (mem_mul (n77_c_mem_qB (show (0 : ℤ) < 1 by norm_num) b.ep 0) mem_pi)
    (d := 180) (by norm_num)
  convert h using 1
  simp only [n77_ss_eps, n77_c_qv]; push_cast; ring

lemma n77_ss_mem_reB {z : ℂ} {x : CBall} (hz : Mem z x) : Mem (z.re : ℂ) (n77_ss_reB x) := by
  rw [n77_ss_reB]
  have h := mem_divInt (mem_add hz (mem_conj hz)) (d := 2) (by norm_num)
  convert h using 1
  rw [Complex.add_conj]; push_cast; ring

lemma n77_ss_e3_im (b : n77_ss_Box3) :
    (n77_ss_e3 b).im = (cexp (I * (n77_ss_eps b : ℂ))).re := by
  rw [n77_ss_e3, mul_comm ((n77_ss_eps b : ℂ)) I]; simp

lemma n77_ss_mem_lineB (b : n77_ss_Box3) (m : ℤ) :
    Mem (((m / 10 ^ 6 : ℝ) : ℂ) * n77_ss_dir3 b) (n77_ss_lineB b m) := by
  rw [n77_ss_lineB]
  have h := n77_c_mem_qB (show (0 : ℤ) < 10 ^ 6 * 2 ^ 60 by norm_num) (m * b.dr) (m * b.di)
  convert h using 1
  simp only [n77_c_qv, n77_ss_dir3]; push_cast; field_simp; ring

lemma n77_ss_mem_lineB_neg (b : n77_ss_Box3) (m : ℤ) :
    Mem (-(((m / 10 ^ 6 : ℝ) : ℂ) * n77_ss_dir3 b)) (n77_ss_lineB b (-m)) := by
  have h := n77_ss_mem_lineB b (-m)
  convert h using 1; push_cast; ring

lemma n77_ss_mem_XB : Mem n77_ss_X n77_ss_XB := by
  rw [n77_ss_XB]
  have h := n77_c_mem_qB (show (0 : ℤ) < 2 ^ 60 by norm_num) n77_ss_Xr n77_ss_Xi
  convert h using 1
  simp only [n77_c_qv, n77_ss_X]; push_cast; ring

lemma n77_ss_cvx {x y t lo hi : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : lo ≤ x) (hx1 : x < hi)
    (hy0 : lo ≤ y) (hy1 : y < hi) : lo ≤ x + t * (y - x) ∧ x + t * (y - x) < hi := by
  constructor
  · nlinarith
  · rcases lt_or_eq_of_le ht1 with h | h
    · nlinarith
    · subst h; linarith

lemma n77_ss_cvx2 {x y t lo hi : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx0 : lo ≤ x) (hx1 : x ≤ hi)
    (hy0 : lo ≤ y) (hy1 : y ≤ hi) : lo ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ hi := by
  constructor <;> nlinarith

lemma n77_ss_seg_im (A B : ℂ) (t : ℝ) : (A + (t : ℂ) * (B - A)).im = A.im + t * (B.im - A.im) := by
  simp

lemma n77_ss_seg_re (A B : ℂ) (t : ℝ) : (A + (t : ℂ) * (B - A)).re = A.re + t * (B.re - A.re) := by
  simp

/-! ### The check of one box -/

theorem n77_ss_box363_spec {b : n77_ss_Box3} {cf : n77_ss_Cfg3} (h : n77_ss_box363 b cf = true)
    {a : ℝ} (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) : n77_ss_P363 b a := by
  unfold n77_ss_P363 n77_ss_onC3
  unfold n77_ss_box363 at h
  obtain ⟨v, hv, rfl⟩ : ∃ v, n77_ss_boxO3 b cf = some v ∧ v = true := by
    cases hO : n77_ss_boxO3 b cf with
    | none => rw [hO] at h; exact absurd h (by decide)
    | some v => rw [hO] at h; exact ⟨v, rfl, h⟩
  obtain ⟨B0, hB0, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨cx, hcx, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨E, hE, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨Em, hEm, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨iv, hiv, h⟩ := Option.map_eq_some_iff.1 hv
  unfold n77_ss_boxT3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgeo, hcore⟩, hup⟩, hdn⟩, hUY⟩, hYX⟩, hXM⟩, hKR⟩, hpU⟩, hpR⟩ := h
  simp only [n77_ss_geo363, decide_eq_true_eq] at hgeo
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27, g28⟩ := hgeo
  have hS := S_pos
  have cq : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h ↦ Rat.cast_le.2 h
  have cq' : ∀ {x y : ℚ}, x < y → (x : ℝ) < y := fun h ↦ Rat.cast_lt.2 h
  set w0 := n77_ss_w0 a with hw0def
  set d := n77_ss_dir3 b with hddef
  set η := n77_ss_eta3 b with hηdef
  set e := n77_ss_e3 b with hedef
  set ε := n77_ss_eps b with hεdef
  have r1 : (0 : ℝ) < (cf.x0 : ℝ) / S := by have := cq' g1; push_cast at this; exact this
  have r3 : (cf.x1 : ℝ) / S < 1 := by have := cq' g3; push_cast at this; exact this
  obtain ⟨hapos, halt, hxa, hxb⟩ := n77_ss_a_facts hS r1 r3 ha0 ha1
  obtain ⟨hpL', hpH'⟩ := n77_ss_pi_q
  have hpi := Real.pi_pos
  -- `w₀` and the context
  have hw0B : Mem w0 B0 := n77_c_mem_w0B ha0 ha1 hapos halt hB0
  have hV1 : n51_gV1 a w0 = 0 := (n76_h_W_facts hapos halt).2.2.2.2
  obtain ⟨hc, hcxB, -⟩ := n77_ss_cx_spec hcx ha0 ha1 hw0B hV1
  have hw0c : Mem w0 cx.B0 := by rw [hcxB]; exact hw0B
  obtain ⟨b1, b2, b3, b4⟩ := n77_ss_bounds hw0B
  have hn1 : 0 ≤ n77_ss_P3.n1 := by simp [n77_ss_P3]
  have hd1 : 0 < n77_ss_P3.d1 := by simp [n77_ss_P3]
  have hn2 : 0 ≤ n77_ss_P3.n2 := by simp [n77_ss_P3]
  have hd2 : 0 < n77_ss_P3.d2 := by simp [n77_ss_P3]
  have hu1 := n77_ss_mem_u13
  have hu2 := n77_ss_mem_u23
  -- the balls of `e`, `e^{−iε}`, `u_L`
  have hεB := n77_ss_mem_epsB b
  have hEm' : Mem (cexp (I * (ε : ℂ))) E := mem_expC (mem_mulI hεB) hE
  have heB : Mem e (mulI E) := by
    have := mem_mulI hEm'; rwa [hedef, n77_ss_e3, mul_comm (ε : ℂ) I]
  have hemB : Mem (cexp (-((ε : ℂ) * I))) Em := by
    have := mem_expC (mem_neg (mem_mulI hεB)) hEm; rwa [mul_comm (ε : ℂ) I]
  obtain ⟨hivB, hre0⟩ := mem_invB (n77_ss_mem_reB hEm') hiv
  have heim : e.im = (cexp (I * (ε : ℂ))).re := n77_ss_e3_im b
  have huB : Mem ((n77_ss_uL b : ℝ) : ℂ)
      (mul (add (n77_c_qB (10 ^ 6) b.eta 0) (neg piB)) iv) := by
    have h := mem_mul (mem_add (n77_c_mem_qB (show (0 : ℤ) < 10 ^ 6 by norm_num) b.eta 0)
      (mem_neg mem_pi)) hivB
    convert h using 1
    rw [n77_ss_uL, ← hedef, heim]; simp only [n77_c_qv, n77_ss_eta3]; push_cast; ring
  have hUB : Mem (n77_ss_U b) (add (mulI piB) (mul (mul (add (n77_c_qB (10 ^ 6) b.eta 0)
      (neg piB)) iv) (mulI E))) := by
    have h := mem_add (mem_mulI mem_pi) (mem_mul huB heB)
    convert h using 1; rw [n77_ss_U, ← hedef]; ring
  have hYB : Mem (n77_ss_Y b) (add (mulI piB) (mul (n77_c_qB 20 3 0) (mulI E))) := by
    have h := mem_add (mem_mulI mem_pi) (mem_mul (n77_c_mem_qB (show (0 : ℤ) < 20 by norm_num)
      3 0) heB)
    convert h using 1; simp only [n77_ss_Y, n77_c_qv, ← hedef]; push_cast; ring
  have hMB : Mem (n77_ss_M3 b a) (add B0 (n77_ss_lineB b b.s2)) := by
    have h := mem_add hw0B (n77_ss_mem_lineB b b.s2)
    have e' : n77_ss_M3 b a = w0 + (((b.s2 : ℝ) / 10 ^ 6 : ℝ) : ℂ) * d := rfl
    rw [e']; exact h
  have hKB : Mem (n77_ss_K3 b a) (add B0 (n77_ss_lineB b (-250000))) := by
    have h := mem_add hw0B (n77_ss_mem_lineB_neg b 250000)
    convert h using 1; simp only [n77_ss_K3, ← hw0def, ← hddef]; push_cast; ring
  have hRB : Mem ((n77_ss_R3 b : ℝ) : ℂ) (n77_c_qB (10 ^ 6) b.R 0) := by
    have h := n77_c_mem_qB (show (0 : ℤ) < 10 ^ 6 by norm_num) b.R 0
    convert h using 1; simp only [n77_ss_R3, n77_c_qv]; push_cast; ring
  have hXB := n77_ss_mem_XB
  -- the geometry
  obtain ⟨e1, e2, e3, e4⟩ := n77_ss_bounds heB
  obtain ⟨m1, -, -, -⟩ := n77_ss_bounds hemB
  obtain ⟨u1, -, -, -⟩ := n77_ss_bounds huB
  obtain ⟨-, U2, -, -⟩ := n77_ss_bounds hUB
  obtain ⟨-, X2, X3, X4⟩ := n77_ss_bounds hXB
  obtain ⟨-, Y2, -, Y4⟩ := n77_ss_bounds hYB
  obtain ⟨-, -, M3, M4⟩ := n77_ss_bounds hMB
  obtain ⟨-, -, K3, K4⟩ := n77_ss_bounds hKB
  have hlamXB := mem_mul hemB (mem_add hXB (mem_neg (mem_mulI mem_pi)))
  obtain ⟨-, L2, -, -⟩ := n77_ss_bounds hlamXB
  have s4 : 0 < w0.im := lt_of_lt_of_le (by have := cq' g4; push_cast at this; exact this) b3
  have s5 : w0.im < π - 8 / 100 := by
    have := cq' g5; push_cast at this; linarith
  have s6 : (0 : ℤ) < b.s2 := g6
  have s10 : η < 3 * π - 1 / 10 := by
    have := cq' g10; push_cast at this; simp only [hηdef, n77_ss_eta3]; linarith
  have s11 : e.re < 0 := lt_of_le_of_lt e2 (by have := cq' g11; push_cast at this; exact this)
  have s12 : 0 < e.im := lt_of_lt_of_le (by have := cq' g12; push_cast at this; exact this) e3
  have s13 : 0 < (cexp (-((ε : ℂ) * I))).re :=
    lt_of_lt_of_le (by have := cq' g13; push_cast at this; exact this) m1
  have s14 : 3 / 20 < n77_ss_uL b := by
    have u1' := u1; simp only [ofReal_re] at u1'
    have h14 := (Rat.cast_lt (K := ℝ)).2 g14
    rw [show ((3 / 20 : ℚ) : ℝ) = 3 / 20 by norm_num] at h14
    exact lt_of_lt_of_le h14 u1'
  have s15 : (n77_ss_U b).re ≤ -9 / 10 :=
    le_trans U2 (by have := cq g15; push_cast at this; exact this)
  have s16 : 1 / 50 ≤ η - 2 * π * (1 - a) - 63 / 100 := by
    have h16 := cq g16; push_cast at h16
    have : 2 * π * (1 - a) ≤ 2 * ((n77_ss_pH : ℚ) : ℝ) * (1 - (cf.x0 : ℝ) / S) :=
      n77_ss_rate_le hpi.le hpH' (by linarith) (by linarith)
    simp only [hηdef, n77_ss_eta3]; linarith
  have s17 : 1 / 50 ≤ 2 * π * (1 - a) := by
    have h17 := cq g17; push_cast at h17
    have hpL0 : (0 : ℝ) ≤ ((n77_ss_pL : ℚ) : ℝ) := by
      have := cq' g5; push_cast at this; linarith [b4, s4]
    have : 2 * ((n77_ss_pL : ℚ) : ℝ) * (1 - (cf.x1 : ℝ) / S) ≤ 2 * π * (1 - a) :=
      n77_ss_rate_le hpL0 hpL' (by linarith) (by linarith)
    linarith
  have s18 : -1 / 5 ≤ n77_ss_R3 b := by
    have : ((-200000 : ℤ) : ℝ) ≤ b.R := by exact_mod_cast g18
    simp only [n77_ss_R3]; push_cast at this; linarith
  have s19 : n77_ss_X.im < π := lt_of_le_of_lt X4 (by have := cq' g19; push_cast at this; linarith)
  have s20 : 0 < n77_ss_X.im :=
    lt_of_lt_of_le (by have := cq' g20; push_cast at this; exact this) X3
  have s21 : n77_ss_X.re < 0 :=
    lt_of_le_of_lt X2 (by have := cq' g21; push_cast at this; exact this)
  have s22 : n77_ss_lam3 b n77_ss_X < 0 := by
    have := lt_of_le_of_lt L2 (by have := cq' g22; push_cast at this; exact this)
    simpa [n77_ss_lam3, sub_eq_add_neg, mul_comm I (π : ℂ)] using this
  have s23 : (n77_ss_Y b).re < 0 :=
    lt_of_le_of_lt Y2 (by have := cq' g23; push_cast at this; exact this)
  have s24 : (n77_ss_Y b).im ≤ η := le_trans Y4 (by
    have := cq g24; push_cast at this; simp only [hηdef, n77_ss_eta3]; exact this)
  have s25 : 0 ≤ (n77_ss_M3 b a).im :=
    le_trans (by have := cq g25; push_cast at this; exact this) M3
  have s26 : (n77_ss_M3 b a).im < π :=
    lt_of_le_of_lt M4 (by have := cq' g26; push_cast at this; linarith)
  have s27 : 0 ≤ (n77_ss_K3 b a).im :=
    le_trans (by have := cq g27; push_cast at this; exact this) K3
  have s28 : (n77_ss_K3 b a).im < π :=
    lt_of_le_of_lt K4 (by have := cq' g28; push_cast at this; linarith)
  -- facts on `U`, the ray of zeros, `λ`
  have huLe : n77_ss_uL b * e.im = η - π := by
    simp only [n77_ss_uL]; rw [← hedef, div_mul_cancel₀ _ s12.ne']
  have hηπ : π < η := by
    have := mul_pos (show (0 : ℝ) < n77_ss_uL b by linarith) s12; linarith
  have hemE : cexp (-((ε : ℂ) * I)) * e = I := by
    rw [hedef, n77_ss_e3, ← hεdef, mul_left_comm, ← Complex.exp_add]; simp
  have hlamR : ∀ u : ℝ, n77_ss_lam3 b (π * I + u * e) = 0 := by
    intro u
    simp only [n77_ss_lam3, ← hεdef]
    rw [show π * I + (u : ℂ) * e - π * I = (u : ℂ) * e by ring, mul_left_comm, hemE]; simp
  have hUim : (n77_ss_U b).im = η := by
    simp only [n77_ss_U, ← hedef]; simp [huLe]
  have hRim : ∀ u : ℝ, (π * I + u * e).im = π + u * e.im := fun u ↦ by simp
  have hRre : ∀ u : ℝ, (π * I + u * e).re = u * e.re := fun u ↦ by simp
  have hYim : (n77_ss_Y b).im = π + 3 / 20 * e.im := by
    have := hRim (3 / 20); simp only [n77_ss_Y, ← hedef]; push_cast at this ⊢; exact this
  have hYlam : n77_ss_lam3 b (n77_ss_Y b) = 0 := by
    have := hlamR (3 / 20); simp only [n77_ss_Y, ← hedef]; push_cast at this ⊢; exact this
  have hlam_seg : ∀ (A B : ℂ) (t : ℝ), n77_ss_lam3 b (A + t * (B - A)) =
      n77_ss_lam3 b A + t * (n77_ss_lam3 b B - n77_ss_lam3 b A) := by
    intro A B t
    simp only [n77_ss_lam3]
    rw [show cexp (-((n77_ss_eps b : ℂ) * I)) * (A + t * (B - A) - π * I) =
      cexp (-((n77_ss_eps b : ℂ) * I)) * (A - π * I) + (t : ℂ) *
        (cexp (-((n77_ss_eps b : ℂ) * I)) * (B - π * I) -
          cexp (-((n77_ss_eps b : ℂ) * I)) * (A - π * I)) by ring]
    simp
  -- the property (i) at a point
  set Q : ℂ → Prop := fun w ↦ 1 / 50 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤
      (n51_gV a w - n51_gV a w0).im ∧ (n51_gV a w - n51_gV a w0).re ≤ 0 with hQ
  have hsegQ : ∀ {A B : ℂ} {Ab Bb : CBall} {N : ℕ} {ks : List ℕ}, Mem A Ab → Mem B Bb →
      n77_ss_seg3 n77_ss_P3 cx Ab Bb N ks = true → ∀ t ∈ Icc (0 : ℝ) 1, Q (A + t * (B - A)) :=
    fun hA hB hs t ht ↦ n77_ss_Pt3 (n77_ss_seg3_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hA hB hs t ht)
  -- the core and the line
  set c : ℝ := ((100 * cf.sc : ℤ) : ℝ) / 10 ^ 6 with hcdef
  have hc0 : 0 < c := by
    have : (0 : ℝ) < cf.sc := by exact_mod_cast g7
    simp only [hcdef]; push_cast; positivity
  have hcL : c < n77_ss_s2 b := by
    have : ((100 * cf.sc : ℤ) : ℝ) < b.s2 := by exact_mod_cast g8
    simp only [hcdef, n77_ss_s2]; linarith
  have hcR : c < ((250000 : ℤ) : ℝ) / 10 ^ 6 := by
    have : ((100 * cf.sc : ℤ) : ℝ) < 250000 := by
      have : (cf.sc : ℝ) < 2500 := by exact_mod_cast g9
      push_cast; linarith
    simp only [hcdef]; push_cast at this ⊢; linarith
  have hcM := n77_ss_mem_lineB b (100 * cf.sc)
  have hcore' := n77_ss_core_spec hw0c hV1 hu1 hu2 hn1 hd1 hn2 hd2 hcM hcore
  have hline0 : ∀ s : ℝ, -(((250000 : ℤ) : ℝ) / 10 ^ 6) ≤ s → s ≤ n77_ss_s2 b →
      Q (w0 + s * d) :=
    n77_ss_line_cover (F := Q) hc0 hcL hcR (fun t ht ↦ n77_ss_Pt3 (hcore' t ht))
      (fun t ht ↦ hsegQ (mem_add hw0B hcM) hMB hup t ht)
      (fun t ht ↦ hsegQ (mem_add hw0B (n77_ss_mem_lineB_neg b (100 * cf.sc)))
        (mem_add hw0B (n77_ss_mem_lineB_neg b 250000)) hdn t ht)
  have hline : ∀ s : ℝ, -(1 / 4) ≤ s → s ≤ n77_ss_s2 b → Q (w0 + s * d) :=
    fun s hs1 hs2 ↦ hline0 s (by
      have : ((250000 : ℤ) : ℝ) / 10 ^ 6 = 1 / 4 := by norm_num
      linarith) hs2
  -- the left ray
  have hUv := n77_ss_pt3 (n77_ss_ptOK3_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hUB hpU)
  have hleft : ∀ r : ℝ, 0 ≤ r → Q (n77_ss_U b - r) := by
    intro r hr
    have hray := n77_ss_rayL9 (a := a) (μ := 1 / 50) (P := n77_ss_U b) s15
      (by rw [hUim]; linarith) hr
    refine n77_ss_ray_comb3 hr le_rfl ?_ hUv hray
    rw [show n77_ss_U b - (r : ℂ) - w0 = (n77_ss_U b - w0) - (r : ℂ) by ring]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hr])
  -- the real axis
  have hRv := n77_ss_pt3 (n77_ss_ptOK3_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hRB hpR)
  have haxis : ∀ r : ℝ, n77_ss_R3 b ≤ r → Q (r : ℂ) := by
    intro r hr
    have ht : 0 ≤ r - n77_ss_R3 b := by linarith
    have hray := n77_ss_rayAxis a (P := n77_ss_R3 b) s18 ht
    rw [show n77_ss_R3 b + (r - n77_ss_R3 b) = r by ring] at hray
    refine n77_ss_ray_comb3 ht s17 ?_ hRv hray
    have e' : ‖(r : ℂ) - ((n77_ss_R3 b : ℝ) : ℂ)‖ = r - n77_ss_R3 b := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg ht]
    have := norm_sub_le_norm_sub_add_norm_sub (r : ℂ) ((n77_ss_R3 b : ℝ) : ℂ) w0
    linarith
  -- the ray of zeros
  have hUY' := hsegQ hUB hYB hUY
  have hray : ∀ u : ℝ, 3 / 20 ≤ u → u ≤ n77_ss_uL b → Q (π * I + u * e) := by
    intro u hu1' hu2'
    have hk : 0 < n77_ss_uL b - 3 / 20 := by linarith
    have hk' : ((n77_ss_uL b - 3 / 20 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have := hUY' ((n77_ss_uL b - u) / (n77_ss_uL b - 3 / 20))
      ⟨div_nonneg (by linarith) hk.le, by rw [div_le_one hk]; linarith⟩
    have key : (n77_ss_uL b - u) / (n77_ss_uL b - 3 / 20) * (3 / 20 - n77_ss_uL b) =
        u - n77_ss_uL b := by
      rw [div_mul_eq_mul_div, div_eq_iff hk.ne']; ring
    have key' : ((((n77_ss_uL b - u) / (n77_ss_uL b - 3 / 20) : ℝ) : ℂ) *
        ((3 / 20 : ℂ) - (n77_ss_uL b : ℂ))) = (u : ℂ) - (n77_ss_uL b : ℂ) := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) key; push_cast at this ⊢; linear_combination this
    rwa [show n77_ss_U b + (((n77_ss_uL b - u) / (n77_ss_uL b - 3 / 20) : ℝ) : ℂ) *
        (n77_ss_Y b - n77_ss_U b) = π * I + u * e by
      simp only [n77_ss_U, n77_ss_Y, ← hedef]; linear_combination e * key'] at this
  have hYX' := hsegQ hYB hXB hYX
  have hXM' := hsegQ hXB hMB hXM
  have hKR' := hsegQ hKB hRB hKR
  -- the line as a segment from `K` to `M`
  have hs2 : 0 < n77_ss_s2 b := by
    have : (0 : ℝ) < b.s2 := by exact_mod_cast s6
    simp only [n77_ss_s2]; positivity
  have hlineKM : ∀ s : ℝ, -(1 / 4) ≤ s → s ≤ n77_ss_s2 b →
      w0 + s * d = n77_ss_K3 b a + (((s + 1 / 4) / (n77_ss_s2 b + 1 / 4) : ℝ) : ℂ) *
        (n77_ss_M3 b a - n77_ss_K3 b a) ∧
      (s + 1 / 4) / (n77_ss_s2 b + 1 / 4) ∈ Icc (0 : ℝ) 1 := by
    intro s h1 h2
    have hk : 0 < n77_ss_s2 b + 1 / 4 := by linarith
    have hk' : ((n77_ss_s2 b + 1 / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    refine ⟨?_, div_nonneg (by linarith) hk.le, by rw [div_le_one hk]; linarith⟩
    have key : (s + 1 / 4) / (n77_ss_s2 b + 1 / 4) * (n77_ss_s2 b + 1 / 4) = s + 1 / 4 :=
      div_mul_cancel₀ _ hk.ne'
    have key' : (((s + 1 / 4) / (n77_ss_s2 b + 1 / 4) : ℝ) : ℂ) * ((n77_ss_s2 b : ℂ) + 1 / 4) =
        (s : ℂ) + 1 / 4 := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) key; push_cast at this ⊢; linear_combination this
    simp only [n77_ss_K3, n77_ss_M3, ← hddef, ← hw0def]
    linear_combination (-d) * key'
  have hlow : ∀ w : ℂ, 0 ≤ w.im → w.im < π → 0 ≤ w.im ∧ w.im ≤ η ∧
      (π ≤ w.im → n77_ss_lam3 b w ≤ 0 ∧ w.re < 0) :=
    fun w h0 h1 ↦ ⟨h0, by linarith, fun h ↦ absurd h (not_le.2 h1)⟩
  clear hcore hup hdn hUY hYX hXM hKR hpU hpR hcore' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
    g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 hB0 hcx hE hEm hiv hv
  refine ⟨?_, ?_, by rw [show (0.1 : ℝ) = 1 / 10 by norm_num]; exact s10,
    by rw [show (0.08 : ℝ) = 8 / 100 by norm_num]; linarith only [s5], hs2⟩
  · intro w hw
    rcases hw with ⟨r, hr, rfl⟩ | ⟨u, hu1', hu2', rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ |
      ⟨s, hs1, hs2', rfl⟩ | ⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hleft r hr
    · exact hray u hu1' hu2'
    · exact hYX' t ht
    · exact hXM' t ht
    · exact hline s hs1 hs2'
    · exact hKR' t ht
    · exact haxis r hr
  · intro w hw
    rcases hw with ⟨r, hr, rfl⟩ | ⟨u, hu1', hu2', rfl⟩ | ⟨t, ⟨t0, t1⟩, rfl⟩ | ⟨t, ⟨t0, t1⟩, rfl⟩ |
      ⟨s, hs1, hs2', rfl⟩ | ⟨t, ⟨t0, t1⟩, rfl⟩ | ⟨r, hr, rfl⟩
    · have him : (n77_ss_U b - r).im = η := by simp [hUim]
      have hre : (n77_ss_U b - r).re ≤ -9 / 10 - r := by simp; linarith
      have hlam : n77_ss_lam3 b (n77_ss_U b - r) = -(r * (cexp (-((ε : ℂ) * I))).re) := by
        simp only [n77_ss_lam3, ← hεdef, n77_ss_U, ← hedef]
        rw [show π * I + (n77_ss_uL b : ℂ) * e - (r : ℂ) - π * I =
          (n77_ss_uL b : ℂ) * e - r by ring, mul_sub, mul_left_comm, hemE]
        simp <;> ring
      refine ⟨by rw [him]; linarith only [hηπ, hpi], by rw [him],
        fun _ ↦ ⟨?_, by linarith only [hre, hr]⟩⟩
      rw [hlam]
      have := mul_nonneg hr s13.le
      linarith only [this]
    · have hu0 : 0 < u := by linarith
      refine ⟨?_, ?_, fun _ ↦ ⟨by rw [hlamR], ?_⟩⟩
      · rw [hRim]; linarith only [mul_pos hu0 s12, hpi]
      · rw [hRim]; linarith only [mul_le_mul_of_nonneg_right hu2' s12.le, huLe]
      · rw [hRre]; exact mul_neg_of_pos_of_neg hu0 s11
    · rw [n77_ss_seg_im]
      have hY0 : π ≤ (n77_ss_Y b).im := by
        rw [hYim]; linarith only [mul_pos (show (0 : ℝ) < 3 / 20 by norm_num) s12]
      obtain ⟨c0, c1⟩ := n77_ss_cvx2 t0 t1 (show 0 ≤ (n77_ss_Y b).im by linarith only [hY0, hpi])
        s24 s20.le (show n77_ss_X.im ≤ η by linarith only [s19, hηπ])
      refine ⟨c0, c1, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [hlam_seg, hYlam]
        linarith only [mul_nonpos_of_nonneg_of_nonpos t0 s22.le]
      · rw [n77_ss_seg_re]
        exact (n77_ss_cvx t0 t1 (show (n77_ss_Y b).re + n77_ss_X.re ≤ (n77_ss_Y b).re by
          linarith only [s21]) s23 (show (n77_ss_Y b).re + n77_ss_X.re ≤ n77_ss_X.re by
          linarith only [s23]) s21).2
    · obtain ⟨c0, c1⟩ := n77_ss_cvx t0 t1 s20.le s19 s25 s26
      exact hlow _ (by rw [n77_ss_seg_im]; exact c0) (by rw [n77_ss_seg_im]; exact c1)
    · obtain ⟨heq, ⟨τ0, τ1⟩⟩ := hlineKM s hs1 hs2'
      obtain ⟨c0, c1⟩ := n77_ss_cvx τ0 τ1 s27 s28 s25 s26
      rw [heq]
      exact hlow _ (by rw [n77_ss_seg_im]; exact c0) (by rw [n77_ss_seg_im]; exact c1)
    · have hR0 : ((n77_ss_R3 b : ℝ) : ℂ).im = 0 := by simp
      obtain ⟨c0, c1⟩ := n77_ss_cvx t0 t1 s27 s28 (le_of_eq hR0.symm) (by rw [hR0]; exact hpi)
      exact hlow _ (by rw [n77_ss_seg_im]; exact c0) (by rw [n77_ss_seg_im]; exact c1)
    · exact hlow _ (by simp) (by simp; exact hpi)

end MockTheta.N77
