module

public import MockTheta.N77SCont
public import MockTheta.N77CP362Defs
import Mathlib.Tactic

/-!
# The check of one box of `a` for the contours of v267 Lemma P362

`n77_ss_box362 b cf`: for `x₀ ≤ a·S ≤ x₁` inside the box `b` of `contours.json`, the facts of
Lemma P362 on the text's contour `C_a` (`n77_ss_onC`): the geometry with rational enclosures
(`n77_ss_geo362`), the core `|s| ≤ s_c`, the two segments of the line `[s_c, S_L]`,
`[−S_R, −s_c]`, in case B the segment `[U₀, u_T]` of the ray of zeros, and the first points of the
two infinite rays (`MockTheta.N77SDefs`). `n77_ss_box362_spec`: a passing box gives
`n77_ss_P362 b a` for every `a` of it.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The certificate of one box: `x₀ ≤ a·S ≤ x₁`; `s_c`, `S_L`, `S_R`, `U₀`, `R_L`, `R_k` over `10⁴`
(the core, the ends of the certified parts of the line and of the ray of zeros, the first points
of the left ray and of the real axis); `s_B ∈ [sBlo, sBhi]` over `10⁶` (case B); the chunk lists. -/
structure n77_ss_Cfg where
  x0 : ℤ
  x1 : ℤ
  sc : ℤ
  SL : ℤ
  SR : ℤ
  U0 : ℤ
  sBlo : ℤ
  sBhi : ℤ
  RL : ℤ
  Rk : ℤ
  Nc : ℕ
  ku : List ℕ
  kd : List ℕ
  Nu : ℕ
  kU : List ℕ
  Nd : ℕ
  kD : List ℕ
  Nr : ℕ
  kR : List ℕ

/-- `Re d` as a rational. -/
def n77_ss_qdr (b : n77_ss_Box) : ℚ := (b.dr : ℚ) / 2 ^ 60

/-- `Im d` as a rational. -/
def n77_ss_qdi (b : n77_ss_Box) : ℚ := (b.di : ℚ) / 2 ^ 60

/-- `η_L` as a rational. -/
def n77_ss_qeta (b : n77_ss_Box) : ℚ := (b.eta : ℚ) / 10 ^ 6

/-- Lower bound of the real part on a ball. -/
def n77_ss_rL (x : CBall) : ℚ := ((x.re - x.rad : ℤ) : ℚ) / (S : ℚ)

/-- Upper bound of the real part on a ball. -/
def n77_ss_rH (x : CBall) : ℚ := ((x.re + x.rad : ℤ) : ℚ) / (S : ℚ)

/-- Lower bound of the imaginary part on a ball. -/
def n77_ss_iL (x : CBall) : ℚ := ((x.im - x.rad : ℤ) : ℚ) / (S : ℚ)

/-- Upper bound of the imaginary part on a ball. -/
def n77_ss_iH (x : CBall) : ℚ := ((x.im + x.rad : ℤ) : ℚ) / (S : ℚ)

/-- Lower bound of `π`. -/
def n77_ss_pL : ℚ := (n77_c_piLo : ℚ) / (S : ℚ)

/-- Upper bound of `π`. -/
def n77_ss_pH : ℚ := (n77_c_piHi : ℚ) / (S : ℚ)

/-- **The geometry of the box** (rational arithmetic; `B0` a ball of `w₀`). -/
def n77_ss_geo362 (b : n77_ss_Box) (cf : n77_ss_Cfg) (B0 : CBall) : Bool :=
  decide (n77_ss_qdr b < 0 ∧ 0 < n77_ss_qdi b ∧ 0 < (cf.x0 : ℚ) / (S : ℚ) ∧
    cf.x0 < cf.x1 ∧ (cf.x1 : ℚ) / (S : ℚ) < 1 ∧ n77_ss_iH B0 < n77_ss_pL - 1 / 2 ∧
    45 / 100 * n77_ss_qdi b ≤ n77_ss_iL B0 ∧ n77_ss_iH B0 ≤ (cf.SR : ℚ) / 10 ^ 4 * n77_ss_qdi b ∧
    (cf.Rk : ℚ) / 10 ^ 4 ≤ n77_ss_rL B0 - n77_ss_iL B0 * n77_ss_qdr b / n77_ss_qdi b ∧
    n77_ss_qeta b < 3 * n77_ss_pL - 1 / 10 ∧ -1 / 5 ≤ (cf.Rk : ℚ) / 10 ^ 4 ∧
    (cf.RL : ℚ) / 10 ^ 4 ≤ -1 ∧
    1 / 5 ≤ n77_ss_qeta b - 2 * n77_ss_pH * (1 - (cf.x0 : ℚ) / (S : ℚ)) - 56 / 100 ∧
    1 / 5 ≤ 2 * n77_ss_pL * (1 - (cf.x1 : ℚ) / (S : ℚ)) ∧ 0 < cf.sc ∧ cf.sc < cf.SL ∧
    cf.sc < cf.SR ∧
    (if b.caseB then
      n77_ss_pH < n77_ss_qeta b ∧ 0 < n77_ss_qdr b / 2 + 17320508 / 10 ^ 7 / 2 * n77_ss_qdi b ∧
      (cf.sBlo : ℚ) / 10 ^ 6 * (n77_ss_qdr b / 2 + 17320509 / 10 ^ 7 / 2 * n77_ss_qdi b) ≤
        -n77_ss_rH B0 / 2 + 17320508 / 10 ^ 7 / 2 * (n77_ss_pL - n77_ss_iH B0) ∧
      -n77_ss_rL B0 / 2 + 17320509 / 10 ^ 7 / 2 * (n77_ss_pH - n77_ss_iL B0) ≤
        (cf.sBhi : ℚ) / 10 ^ 6 * (n77_ss_qdr b / 2 + 17320508 / 10 ^ 7 / 2 * n77_ss_qdi b) ∧
      45 / 100 ≤ (cf.sBlo : ℚ) / 10 ^ 6 ∧ (cf.sBhi : ℚ) / 10 ^ 6 ≤ (cf.SL : ℚ) / 10 ^ 4 ∧
      n77_ss_pH < n77_ss_iL B0 + (cf.sBlo : ℚ) / 10 ^ 6 * n77_ss_qdi b ∧
      n77_ss_iH B0 + (cf.sBhi : ℚ) / 10 ^ 6 * n77_ss_qdi b ≤ n77_ss_qeta b ∧
      (cf.U0 : ℚ) / 10 ^ 4 ≤ 2 * (n77_ss_iL B0 + (cf.sBlo : ℚ) / 10 ^ 6 * n77_ss_qdi b -
        n77_ss_pH) ∧
      (cf.U0 : ℚ) / 10 ^ 4 < 2 * (n77_ss_qeta b - n77_ss_pH) ∧
      -(17320508 / 10 ^ 7) * (n77_ss_qeta b - n77_ss_pH) ≤ (cf.RL : ℚ) / 10 ^ 4 ∧
      n77_ss_rH B0 + (n77_ss_pL - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b < 0
    else
      45 / 100 * n77_ss_qdi b ≤ n77_ss_qeta b - n77_ss_iH B0 ∧
      n77_ss_qeta b - n77_ss_iL B0 ≤ (cf.SL : ℚ) / 10 ^ 4 * n77_ss_qdi b ∧
      n77_ss_rH B0 + (n77_ss_qeta b - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b ≤
        (cf.RL : ℚ) / 10 ^ 4 ∧
      (n77_ss_qeta b < n77_ss_pL ∨ (n77_ss_pH < n77_ss_qeta b ∧
        n77_ss_rH B0 + (n77_ss_qeta b - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b +
          17320509 / 10 ^ 7 * (n77_ss_qeta b - n77_ss_pL) ≤ 0 ∧
        n77_ss_rH B0 + (n77_ss_pL - n77_ss_iH B0) * n77_ss_qdr b / n77_ss_qdi b < 0))))

/-- A ball of `e = i·e^{iπ/3}` (`mulI` of the value of `expC` at a ball of `iπ/3`). -/
def n77_ss_eB : CBall := ⟨-15975348984942515076, 9223372036854775812, 2452⟩

lemma n77_ss_eB_map : (expC (mulI (divInt piB 3))).map (fun x ↦ ((mulI x).re, (mulI x).im,
    (mulI x).rad)) = some (-15975348984942515076, 9223372036854775812, 2452) := by
  decide +kernel

lemma n77_ss_mem_eB : Mem n77_ss_e n77_ss_eB := by
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 n77_ss_eB_map
  have hm := mem_mulI (mem_expC (mem_mulI (mem_divInt mem_pi (d := 3) (by norm_num))) hy)
  have hy' : mulI y = n77_ss_eB := by
    obtain ⟨r, i, d⟩ := y
    simp only [Prod.mk.injEq, mulI] at he
    obtain ⟨h1, rfl, rfl⟩ := he
    have : i = 15975348984942515076 := by omega
    subst this
    rfl
  rw [hy'] at hm
  rw [n77_ss_e]
  convert hm using 3
  push_cast; ring

/-- The denominator of the points `s·d` of the line. -/
def n77_ss_Dl : ℤ := 10 ^ 4 * 2 ^ 60

/-- The checks given the ball `B0` of `w₀` and the context `cx`. -/
def n77_ss_boxT (b : n77_ss_Box) (cf : n77_ss_Cfg) (B0 : CBall) (cx : n77_ss_Ctx) : Bool :=
  n77_ss_geo362 b cf B0 &&
  n77_ss_core n77_c_P362 cx (n77_c_qB n77_ss_Dl (cf.sc * b.dr) (cf.sc * b.di)) cf.Nc cf.ku
    cf.kd &&
  n77_ss_seg n77_c_P362 cx (add B0 (n77_c_qB n77_ss_Dl (cf.sc * b.dr) (cf.sc * b.di)))
    (add B0 (n77_c_qB n77_ss_Dl (cf.SL * b.dr) (cf.SL * b.di))) cf.Nu cf.kU &&
  n77_ss_seg n77_c_P362 cx (add B0 (n77_c_qB n77_ss_Dl (-(cf.sc * b.dr)) (-(cf.sc * b.di))))
    (add B0 (n77_c_qB n77_ss_Dl (-(cf.SR * b.dr)) (-(cf.SR * b.di)))) cf.Nd cf.kD &&
  n77_ss_ptOK n77_c_P362 cx (n77_c_qB (10 ^ 6) (100 * cf.RL) b.eta) &&
  n77_ss_ptOK n77_c_P362 cx (n77_c_qB (10 ^ 4) cf.Rk 0) &&
  (!b.caseB || n77_ss_seg n77_c_P362 cx
    (add (mulI piB) (mul (n77_c_qB (10 ^ 4) cf.U0 0) n77_ss_eB))
    (add (mulI piB) (mul (add (n77_c_qB (10 ^ 6) (2 * b.eta) 0) (neg (add piB piB)))
      n77_ss_eB)) cf.Nr cf.kR)

/-- The check of one box as an option. -/
def n77_ss_boxO (b : n77_ss_Box) (cf : n77_ss_Cfg) : Option Bool :=
  (n77_c_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_ss_cx 40 cf.x0 cf.x1 B0).map fun cx ↦ n77_ss_boxT b cf B0 cx

/-- **The check of one box.** -/
def n77_ss_box362 (b : n77_ss_Box) (cf : n77_ss_Cfg) : Bool := (n77_ss_boxO b cf).getD false

/-! ### Small lemmas -/

lemma n77_ss_cast_qdr (b : n77_ss_Box) : ((n77_ss_qdr b : ℚ) : ℝ) = (n77_ss_dir b).re := by
  rw [n77_ss_dir_re, n77_ss_qdr]; push_cast; ring

lemma n77_ss_cast_qdi (b : n77_ss_Box) : ((n77_ss_qdi b : ℚ) : ℝ) = (n77_ss_dir b).im := by
  rw [n77_ss_dir_im, n77_ss_qdi]; push_cast; ring

lemma n77_ss_cast_qeta (b : n77_ss_Box) : ((n77_ss_qeta b : ℚ) : ℝ) = n77_ss_etaL b := by
  rw [n77_ss_etaL, n77_ss_qeta]; push_cast; ring

lemma n77_ss_bounds {z : ℂ} {x : CBall} (h : Mem z x) :
    ((n77_ss_rL x : ℚ) : ℝ) ≤ z.re ∧ z.re ≤ ((n77_ss_rH x : ℚ) : ℝ) ∧
      ((n77_ss_iL x : ℚ) : ℝ) ≤ z.im ∧ z.im ≤ ((n77_ss_iH x : ℚ) : ℝ) := by
  obtain ⟨r1, r2⟩ := n77_c_re_bounds h
  obtain ⟨i1, i2⟩ := im_bounds_of_mem h
  simp only [n77_ss_rL, n77_ss_rH, n77_ss_iL, n77_ss_iH]
  push_cast at r1 r2 i1 i2 ⊢
  exact ⟨r1, r2, i1, i2⟩

lemma n77_ss_pi_q : ((n77_ss_pL : ℚ) : ℝ) ≤ π ∧ π ≤ ((n77_ss_pH : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := n77_c_pi_bounds
  simp only [n77_ss_pL, n77_ss_pH]
  push_cast at h1 h2 ⊢
  exact ⟨h1, h2⟩

lemma n77_ss_qv_line (m : ℤ) (b : n77_ss_Box) :
    n77_c_qv n77_ss_Dl (m * b.dr) (m * b.di) = ((m / 10 ^ 4 : ℝ) : ℂ) * n77_ss_dir b := by
  simp only [n77_c_qv, n77_ss_Dl, n77_ss_dir]; push_cast; field_simp; ring

lemma n77_ss_mem_line (m : ℤ) (b : n77_ss_Box) :
    Mem (((m / 10 ^ 4 : ℝ) : ℂ) * n77_ss_dir b) (n77_c_qB n77_ss_Dl (m * b.dr) (m * b.di)) := by
  rw [← n77_ss_qv_line]; exact n77_c_mem_qB (by norm_num [n77_ss_Dl]) _ _

lemma n77_ss_mem_line_neg (m : ℤ) (b : n77_ss_Box) :
    Mem (-(((m / 10 ^ 4 : ℝ) : ℂ) * n77_ss_dir b))
      (n77_c_qB n77_ss_Dl (-(m * b.dr)) (-(m * b.di))) := by
  have h := n77_ss_mem_line (-m) b
  simp only [neg_mul] at h
  convert h using 1; push_cast; ring

lemma n77_ss_mem_u1 : Mem 1 n77_c_P362.u1 := mem_one

lemma n77_ss_mem_u2 : Mem (-I) n77_c_P362.u2 := by
  have := mem_neg (mem_mulI mem_one); rwa [mul_one] at this

/-- The channels of `n77_c_P362` are `Im D ≥ m/20` and `Re D ≤ 0`. -/
lemma n77_ss_Pt362 {a : ℝ} {w0 w : ℂ} (h : n77_ss_Pt n77_c_P362 a w0 1 (-I) w) :
    1 / 20 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (n51_gV a w - n51_gV a w0).im ∧
      (n51_gV a w - n51_gV a w0).re ≤ 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [n77_c_P362, n77_c_D] at h1 h2
  push_cast at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  have : (-I * (n51_gV a w - n51_gV a w0)).im = -(n51_gV a w - n51_gV a w0).re := by simp
  rw [this] at h2
  linarith

lemma n77_ss_affine_le {α β s0 s1 s : ℝ} (h0 : α + β * s0 ≤ 0) (h1 : α + β * s1 ≤ 0)
    (hs0 : s0 ≤ s) (hs1 : s ≤ s1) : α + β * s ≤ 0 := by
  rcases eq_or_lt_of_le (hs0.trans hs1) with h | h
  · have : s = s0 := le_antisymm (h ▸ hs1) hs0
    rw [this]; exact h0
  · have key : (α + β * s) * (s1 - s0) = (α + β * s0) * (s1 - s) + (α + β * s1) * (s - s0) := by
      ring
    have : (α + β * s) * (s1 - s0) ≤ 0 := by
      rw [key]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 (sub_nonneg.2 hs1),
        mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.2 hs0)]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc (sub_pos.2 h)]

end MockTheta.N77
