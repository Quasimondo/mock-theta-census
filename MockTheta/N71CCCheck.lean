module

public import MockTheta.N71CB
import Mathlib.Tactic

/-!
# Lemma P269 (c) of v218: the checks on the ray `Γ_R`, `0 ≤ r ≤ 14`

On the ray `u = p + re^{iπ/6}` the interval `[r₀, r₁]` (in units `1/S`) is enclosed in a ball
(`n71_c_rayCellB`), `f` on it by `n71_c_fiB`, and the ball is tested for `|f| ≥ 0.37`,
`Re f > 0`, `Im f > 0` and the two linear inequalities `sin 55°·Re f ≤ cos 55°·Im f`,
`cos 68°·Im f ≤ sin 68°·Re f` (with rational bounds of the sines and cosines from the balls of
`e^{11πi/36}`, `e^{17πi/45}`). `n71_c_rayOK` bisects an interval until the test passes (at most
`d` times); `n71_c_rayOK_spec` turns a successful check into the statement for every `r`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall

/-- The property of Lemma P269 (c) at a value `w = f(u)`. -/
def n71_c_rayProp (w : ℂ) : Prop :=
  0.37 ≤ ‖w‖ ∧ 11 / 36 * Real.pi ≤ arg w ∧ arg w ≤ 17 / 45 * Real.pi

lemma n71_c_e6 : n71_c_eqB (n71_c_angB 1 6) 15975348984942515097 9223372036854775767 2339 =
    true := by decide +kernel

lemma n71_c_a55 : n71_c_eqB (n71_c_angB 11 36) 10580617728078103413 15110688118455023413 2913 =
    true := by decide +kernel

lemma n71_c_a68 : n71_c_eqB (n71_c_angB 17 45) 6910271957067498889 17103523274469064235 3165 =
    true := by decide +kernel

/-- The ball of `e^{iπ/6}`. -/
def n71_c_e6B : CBall := ⟨15975348984942515097, 9223372036854775767, 2339⟩

lemma n71_c_mem_e6 : Mem (cexp (((Real.pi / 6 : ℝ) : ℂ) * I)) n71_c_e6B := by
  have h := n71_c_mem_angB (by norm_num) (n71_c_eqB_spec n71_c_e6)
  unfold n71_c_e6B
  convert h using 3; push_cast; ring

lemma n71_c_cs55 : (10580617728078103413 - 2913 : ℝ) / S ≤ Real.cos (11 / 36 * Real.pi) ∧
    Real.sin (11 / 36 * Real.pi) ≤ (15110688118455023413 + 2913 : ℝ) / S := by
  have h := n71_c_cos_sin_bounds (n71_c_mem_angB (by norm_num) (n71_c_eqB_spec n71_c_a55))
  rw [show ((11 : ℤ) * Real.pi / (36 : ℤ) : ℝ) = 11 / 36 * Real.pi by push_cast; ring] at h
  push_cast at h
  exact ⟨by convert h.1 using 2; norm_num, by convert h.2.2.2 using 2; norm_num⟩

lemma n71_c_cs68 : Real.cos (17 / 45 * Real.pi) ≤ (6910271957067498889 + 3165 : ℝ) / S ∧
    (17103523274469064235 - 3165 : ℝ) / S ≤ Real.sin (17 / 45 * Real.pi) := by
  have h := n71_c_cos_sin_bounds (n71_c_mem_angB (by norm_num) (n71_c_eqB_spec n71_c_a68))
  rw [show ((17 : ℤ) * Real.pi / (45 : ℤ) : ℝ) = 17 / 45 * Real.pi by push_cast; ring] at h
  push_cast at h
  exact ⟨by convert h.2.1 using 2; norm_num, by convert h.2.2.1 using 2; norm_num⟩

/-- The linear form of `n71_c_lin_ge` on the centre and radius. -/
def n71_c_lin (y : CBall) (α β : ℤ) : ℤ := α * y.re + β * y.im - (nab α + nab β) * y.rad

/-- The tests on a ball `y ∋ f(u)`. -/
def n71_c_propOK (y : CBall) : Bool :=
  absGe y 6825295307272534098 && decide (0 < y.re - y.rad) && decide (0 < y.im - y.rad) &&
    decide (0 ≤ n71_c_lin y (-(15110688118455023413 + 2913)) (10580617728078103413 - 2913)) &&
    decide (0 ≤ n71_c_lin y (17103523274469064235 - 3165) (-(6910271957067498889 + 3165)))

lemma n71_c_propOK_spec {w : ℂ} {y : CBall} (hw : Mem w y) (h : n71_c_propOK y = true) :
    n71_c_rayProp w := by
  simp only [n71_c_propOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hS := S_pos
  obtain ⟨r1, -, i1, -⟩ := n71_c_re_im_bounds hw
  have hre : 0 < w.re := lt_of_lt_of_le (by
    have : (0 : ℝ) < ((y.re - y.rad : ℤ) : ℝ) := by exact_mod_cast h2
    positivity) r1
  have him : 0 < w.im := lt_of_lt_of_le (by
    have : (0 : ℝ) < ((y.im - y.rad : ℤ) : ℝ) := by exact_mod_cast h3
    positivity) i1
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_four
  refine ⟨?_, ?_, ?_⟩
  · have := absGe_spec hw h1
    refine le_trans ?_ this
    rw [le_div_iff₀ hS]; norm_num [S]
  · refine n71_c_le_arg hre (by nlinarith) (by nlinarith) ?_
    have hl := n71_c_lin_ge hw (-(15110688118455023413 + 2913)) (10580617728078103413 - 2913)
    have h4' : (0 : ℝ) ≤ ((n71_c_lin y (-(15110688118455023413 + 2913))
        (10580617728078103413 - 2913) : ℤ) : ℝ) := by exact_mod_cast h4
    unfold n71_c_lin at h4'
    have hl' := le_trans (div_nonneg h4' hS.le) hl
    obtain ⟨c1, s1⟩ := n71_c_cs55
    have a : Real.sin (11 / 36 * Real.pi) * w.re ≤ (15110688118455023413 + 2913 : ℝ) / S * w.re :=
      mul_le_mul_of_nonneg_right s1 hre.le
    have b : (10580617728078103413 - 2913 : ℝ) / S * w.im ≤ Real.cos (11 / 36 * Real.pi) * w.im :=
      mul_le_mul_of_nonneg_right c1 him.le
    have c : (15110688118455023413 + 2913 : ℝ) / S * w.re ≤
        (10580617728078103413 - 2913 : ℝ) / S * w.im := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      push_cast at hl'; linarith
    linarith
  · refine n71_c_arg_le hre (by nlinarith) (by nlinarith) ?_
    have hl := n71_c_lin_ge hw (17103523274469064235 - 3165) (-(6910271957067498889 + 3165))
    have h5' : (0 : ℝ) ≤ ((n71_c_lin y (17103523274469064235 - 3165)
        (-(6910271957067498889 + 3165)) : ℤ) : ℝ) := by exact_mod_cast h5
    unfold n71_c_lin at h5'
    have hl' := le_trans (div_nonneg h5' hS.le) hl
    obtain ⟨c1, s1⟩ := n71_c_cs68
    have a : Real.cos (17 / 45 * Real.pi) * w.im ≤ (6910271957067498889 + 3165 : ℝ) / S * w.im :=
      mul_le_mul_of_nonneg_right c1 him.le
    have b : (17103523274469064235 - 3165 : ℝ) / S * w.re ≤ Real.sin (17 / 45 * Real.pi) * w.re :=
      mul_le_mul_of_nonneg_right s1 hre.le
    have c : (6910271957067498889 + 3165 : ℝ) / S * w.im ≤
        (17103523274469064235 - 3165 : ℝ) / S * w.re := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
      push_cast at hl'; linarith
    linarith

/-! ### Cells on the ray -/

/-- The ball around `p + re^{iπ/6}`, `r₀ ≤ rS ≤ r₁`. -/
def n71_c_rayCellB (r0 r1 : ℤ) : CBall :=
  add (add n71_c_pB (mul ⟨(r0 + r1) / 2, 0, 0⟩ n71_c_e6B)) ⟨0, 0, (r1 - r0) / 2 + 2⟩

lemma n71_c_mem_rayCell {r : ℝ} {r0 r1 : ℤ} (h0 : (r0 : ℝ) ≤ r * S) (h1 : r * S ≤ r1) :
    Mem (n71_c_p + r * cexp (((Real.pi / 6 : ℝ) : ℂ) * I)) (n71_c_rayCellB r0 r1) := by
  have hS := S_pos
  set rc : ℤ := (r0 + r1) / 2
  have hrc : Mem ((rc : ℝ) / S : ℂ) ⟨rc, 0, 0⟩ := by
    unfold Mem; simp only [c, Int.cast_zero, zero_div]
    rw [show ((rc : ℝ) / S : ℂ) - ⟨(rc : ℝ) / S, 0⟩ = 0 by apply Complex.ext <;> simp]
    simp
  have hm := mem_mul hrc n71_c_mem_e6
  have hq := mem_add n71_c_mem_p hm
  obtain ⟨d1, d2⟩ := fdiv_bounds (r0 + r1) 2 (by norm_num)
  obtain ⟨e1, e2⟩ := fdiv_bounds (r1 - r0) 2 (by norm_num)
  have hw : Mem (((r - rc / S : ℝ) : ℂ) * cexp (((Real.pi / 6 : ℝ) : ℂ) * I))
      ⟨0, 0, (r1 - r0) / 2 + 2⟩ := by
    unfold Mem
    simp only [c, Int.cast_zero, zero_div]
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, sub_zero, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    have key : |r * S - rc| ≤ (((r1 - r0) / 2 : ℤ) : ℝ) + 2 := by
      push_cast at d1 d2 e1 e2
      rw [abs_le]; constructor <;> nlinarith
    rw [show r - (rc : ℝ) / S = (r * S - rc) / S by field_simp, abs_div, abs_of_pos hS]
    push_cast
    exact div_le_div_of_nonneg_right key hS.le
  have := mem_add hq hw
  unfold n71_c_rayCellB
  convert this using 1
  push_cast; ring

/-- `e^z` by `k` squarings of `expB8` (for `|Re z| + |Im z| ≤ 4·2^k`). -/
def n71_c_expBk : ℕ → CBall → Option CBall
  | 0, x => expB8 x
  | k + 1, x => (n71_c_expBk k (divInt x 2)).map fun e ↦ mul e e

lemma n71_c_mem_expBk : ∀ (k : ℕ) {z : ℂ} {x y : CBall}, Mem z x → n71_c_expBk k x = some y →
    Mem (cexp z) y := by
  intro k
  induction k with
  | zero => intro z x y hz h; exact mem_expB8 hz h
  | succ k ih =>
    intro z x y hz h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have h2 := ih (mem_divInt hz (d := 2) (by norm_num)) he
    have := mem_mul h2 h2
    rw [← Complex.exp_add] at this
    convert this using 2; push_cast; ring

/-- `f` on the ball `x`, with `n71_c_expBk k`. -/
def n71_c_fiBk (k : ℕ) (x : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (n71_c_expBk k (mulI x)).bind fun e ↦ (serB (mulI e) ρ N 2).map fun L ↦
    add (add n71_c_A1B (divInt (mul x x) 2)) (neg (divInt L 2))

lemma n71_c_mem_fiBk {k : ℕ} {u : ℂ} {x y : CBall} (hu : Mem u x) {ρ : ℤ} {N : ℕ}
    (h : n71_c_fiBk k x ρ N = some y) : Mem (n71_fi u) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hE := mem_mulI (n71_c_mem_expBk k (mem_mulI hu) he)
  have hz := n71_c_norm_lt_of_serB hE hL
  have hLi := mem_serB_polylog hE hL
  have := mem_add (mem_add n71_c_mem_A1 (mem_divInt (mem_mul hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLi (d := 2) (by norm_num)))
  rw [n71_c_fi_eq hz]
  convert this using 1
  push_cast; ring

/-- The test of one cell. -/
def n71_c_cellOK (k : ℕ) (r0 r1 ρ : ℤ) (N : ℕ) : Bool :=
  match n71_c_fiBk k (n71_c_rayCellB r0 r1) ρ N with
  | some y => n71_c_propOK y
  | none => false

/-- The test with at most `d` bisections. -/
def n71_c_rayOK (k : ℕ) (ρ : ℤ) (N : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, r0, r1 => n71_c_cellOK k r0 r1 ρ N
  | d + 1, r0, r1 => n71_c_cellOK k r0 r1 ρ N ||
      (n71_c_rayOK k ρ N d r0 ((r0 + r1) / 2) && n71_c_rayOK k ρ N d ((r0 + r1) / 2) r1)

lemma n71_c_cellOK_spec {k : ℕ} {r0 r1 ρ : ℤ} {N : ℕ} (h : n71_c_cellOK k r0 r1 ρ N = true)
    {r : ℝ} (h0 : (r0 : ℝ) ≤ r * S) (h1 : r * S ≤ r1) :
    n71_c_rayProp (n71_fi (n71_c_p + r * cexp (((Real.pi / 6 : ℝ) : ℂ) * I))) := by
  unfold n71_c_cellOK at h
  cases hy : n71_c_fiBk k (n71_c_rayCellB r0 r1) ρ N with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    exact n71_c_propOK_spec (n71_c_mem_fiBk (n71_c_mem_rayCell h0 h1) hy) h

lemma n71_c_rayOK_spec {k : ℕ} {ρ : ℤ} {N : ℕ} :
    ∀ (d : ℕ) {r0 r1 : ℤ}, n71_c_rayOK k ρ N d r0 r1 = true →
    ∀ {r : ℝ}, (r0 : ℝ) ≤ r * S → r * S ≤ r1 →
    n71_c_rayProp (n71_fi (n71_c_p + r * cexp (((Real.pi / 6 : ℝ) : ℂ) * I))) := by
  intro d
  induction d with
  | zero => intro r0 r1 h r h0 h1; exact n71_c_cellOK_spec h h0 h1
  | succ d ih =>
    intro r0 r1 h r h0 h1
    simp only [n71_c_rayOK, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · exact n71_c_cellOK_spec h h0 h1
    · rcases le_total (r * S) (((r0 + r1) / 2 : ℤ) : ℝ) with hm | hm
      · exact ih ha h0 hm
      · exact ih hb hm h1

end MockTheta.N71
