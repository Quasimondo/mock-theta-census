module

public import MockTheta.N77CAna
import Mathlib.Tactic

/-!
# Ball arithmetic for the contour certificates of v267–v269

On the balls `CBall` of `QSeries.Ball` (scale `S = 2⁶⁴`):

* `n77_c_qB Q re im`: a ball of the rational point `(re + im·i)/Q`;
* `n77_c_grow`, `n77_c_nUp`: enlarging a ball, an upper bound for the norm on a ball;
* `n77_c_vB`: `V(w; a) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` on balls in `−π < Im w < 3π`, `Im w ≠ π`
  (for `Im w > π` through `Li₂(−e^w) = Li₂(−e^{w − 2πi})`);
* `n77_c_v2B`: `V″ = −1 − e^w/(1 + e^w)` on a ball, with a check that `1 + e^w ∉ (−∞, 0]`;
* `n77_c_w0B`: a ball of `w₀(a) = log W(a)` (`W = n46_W a`) for `a` in an interval, through
  `log W = log(−iW) + iπ/2` (`Im W > 0`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-! ### Points, norms, enlargement -/

/-- A ball containing `z` if both coordinates are within `e₁/S`, `e₂/S` of the centre. -/
lemma n77_c_mem_of_coord {z : ℂ} {x : CBall} {e1 e2 : ℝ}
    (h1 : |z.re - (x.re : ℝ) / S| ≤ e1 / S) (h2 : |z.im - (x.im : ℝ) / S| ≤ e2 / S)
    (h : e1 + e2 ≤ x.rad) : Mem z x := by
  unfold Mem
  have hS := S_pos
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, c]
  calc |z.re - (x.re : ℝ) / S| + |z.im - (x.im : ℝ) / S| ≤ e1 / S + e2 / S := add_le_add h1 h2
    _ = (e1 + e2) / S := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h hS.le

lemma n77_c_floor_err (n Q : ℤ) (hQ : 0 < Q) :
    |(n : ℝ) / Q - ((n * S / Q : ℤ) : ℝ) / S| ≤ 1 / S := by
  have hS := S_pos
  obtain ⟨h1, h2⟩ := fdiv_bounds (n * S) Q hQ
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : (n : ℝ) / Q = ((n * S : ℤ) : ℝ) / Q / S := by push_cast; field_simp
  rw [e, ← sub_div, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS, abs_le]
  constructor <;> linarith

/-- The ball of the rational point `(re + im·i)/Q`. -/
def n77_c_qB (Q re im : ℤ) : CBall := ⟨re * S / Q, im * S / Q, 2⟩

/-- The rational point `(re + im·i)/Q`. -/
def n77_c_qv (Q re im : ℤ) : ℂ := ((re : ℂ) + I * im) / Q

lemma n77_c_qv_re (Q re im : ℤ) : (n77_c_qv Q re im).re = (re : ℝ) / Q := by
  simp [n77_c_qv, Complex.div_re, Complex.normSq]
  rcases eq_or_ne (Q : ℝ) 0 with h | h
  · simp [h]
  · field_simp

lemma n77_c_qv_im (Q re im : ℤ) : (n77_c_qv Q re im).im = (im : ℝ) / Q := by
  simp [n77_c_qv, Complex.div_im, Complex.normSq]
  rcases eq_or_ne (Q : ℝ) 0 with h | h
  · simp [h]
  · field_simp

lemma n77_c_mem_qB {Q : ℤ} (hQ : 0 < Q) (re im : ℤ) : Mem (n77_c_qv Q re im) (n77_c_qB Q re im) :=
  n77_c_mem_of_coord (e1 := 1) (e2 := 1)
    (by rw [n77_c_qv_re]; exact n77_c_floor_err re Q hQ)
    (by rw [n77_c_qv_im]; exact n77_c_floor_err im Q hQ) (by simp [n77_c_qB]; norm_num)

/-- The ball enlarged by `r/S`. -/
def n77_c_grow (x : CBall) (r : ℤ) : CBall := ⟨x.re, x.im, x.rad + r⟩

lemma n77_c_mem_grow {z v : ℂ} {x : CBall} {r : ℤ} (hz : Mem z x) (hv : ‖v‖ ≤ (r : ℝ) / S) :
    Mem (z + v) (n77_c_grow x r) := by
  unfold Mem at hz ⊢
  have hc : (n77_c_grow x r).c = x.c := rfl
  rw [hc]
  calc ‖z + v - x.c‖ ≤ ‖z - x.c‖ + ‖v‖ := by
        rw [show z + v - x.c = (z - x.c) + v by ring]; exact norm_add_le _ _
    _ ≤ (x.rad : ℝ) / S + (r : ℝ) / S := add_le_add hz hv
    _ = _ := by simp [n77_c_grow]; ring

/-- An upper bound for `S·‖z‖` on the ball. -/
def n77_c_nUp (x : CBall) : ℤ := normHi x + x.rad

lemma n77_c_norm_le {z : ℂ} {x : CBall} (hz : Mem z x) : ‖z‖ ≤ (n77_c_nUp x : ℝ) / S := by
  have h1 := norm_c_le_normHi x
  unfold Mem at hz
  have := norm_add_le (z - x.c) x.c
  rw [sub_add_cancel] at this
  simp only [n77_c_nUp, Int.cast_add, add_div]
  linarith

lemma n77_c_re_bounds {w : ℂ} {x : CBall} (hw : Mem w x) :
    ((x.re - x.rad : ℤ) : ℝ) / S ≤ w.re ∧ w.re ≤ ((x.re + x.rad : ℤ) : ℝ) / S :=
  n76_r_re_bounds hw

/-- `π` lies in `[piLo/S, piHi/S]`. -/
def n77_c_piLo : ℤ := piB.re - piB.rad

/-- See `n77_c_piLo`. -/
def n77_c_piHi : ℤ := piB.re + piB.rad

lemma n77_c_pi_bounds : (n77_c_piLo : ℝ) / S ≤ π ∧ π ≤ (n77_c_piHi : ℝ) / S := by
  have h := n77_c_re_bounds mem_pi
  simp only [ofReal_re] at h
  exact h

/-! ### `Li₂(e^{iu})` with a choice of the tail -/

/-- `Li₂` on a ball: the series with `N` terms (geometric tail if `ρ < 1`), and if its radius
exceeds `2⁻¹⁶`, also summation by parts with `5N` terms; the smaller ball. -/
def n77_c_li2 (e : CBall) (N : ℕ) : Option CBall :=
  match li2B e (normHi e + e.rad + 1) N with
  | some A =>
    if A.rad ≤ S / 65536 then some A
    else match li2B e S (5 * N) with
      | some B => if B.rad < A.rad then some B else some A
      | none => some A
  | none => li2B e S (5 * N)

lemma n77_c_mem_li2 {z : ℂ} {x y : CBall} (hz : Mem z x) (hz1 : ‖z‖ ≤ 1) {N : ℕ}
    (h : n77_c_li2 x N = some y) : Mem (QSeries.Analytic.li2 z) y := by
  unfold n77_c_li2 at h
  split at h
  · rename_i A hA
    split_ifs at h
    · cases h; exact mem_li2B hz hz1 hA
    · split at h
      · rename_i B hB
        split_ifs at h
        · cases h; exact mem_li2B hz hz1 hB
        · cases h; exact mem_li2B hz hz1 hA
      · cases h; exact mem_li2B hz hz1 hA
  · exact mem_li2B hz hz1 h

/-- `li2eC` with `n77_c_li2`. -/
def n77_c_li2e (wB : CBall) (N : ℕ) : Option CBall :=
  if 0 ≤ wB.im - wB.rad then (expC (mulI wB)).bind fun e ↦ n77_c_li2 e N
  else if wB.im + wB.rad < 0 then
    (expC (neg (mulI wB))).bind fun e ↦ (n77_c_li2 e N).map fun L ↦ li2eReflB wB L
  else
    ((expC (mulI wB)).bind fun e ↦ n77_c_li2 e N).bind fun a ↦
      ((expC (neg (mulI wB))).bind fun e ↦ (n77_c_li2 e N).map fun L ↦ li2eReflB wB L).map
        fun b ↦ hull a b

lemma n77_c_mem_li2e_up {w : ℂ} {wB y : CBall} (hw : Mem w wB) (him : 0 ≤ w.im) {N : ℕ}
    (h : ((expC (mulI wB)).bind fun e ↦ n77_c_li2 e N) = some y) : Mem (li2e w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  have hz := mem_expC (mem_mulI hw) he
  have hz1 : ‖cexp (I * w)‖ ≤ 1 := by
    rw [QSeries.Ball.norm_exp_I_mul]; exact Real.exp_le_one_iff.2 (by linarith)
  simp only [li2e, him, ↓reduceIte]
  exact n77_c_mem_li2 hz hz1 h

lemma n77_c_mem_li2e_dn {w : ℂ} {wB y : CBall} (hw : Mem w wB) (him : w.im < 0) {N : ℕ}
    (h : ((expC (neg (mulI wB))).bind fun e ↦ (n77_c_li2 e N).map fun L ↦ li2eReflB wB L) =
      some y) : Mem (li2e w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hz := mem_expC (mem_neg (mem_mulI hw)) he
  have hz1 : ‖cexp (-(I * w))‖ ≤ 1 := by
    rw [QSeries.Ball.norm_exp_neg_I_mul]; exact Real.exp_le_one_iff.2 him.le
  simp only [li2e, not_le.2 him, ↓reduceIte]
  exact mem_li2eReflB hw (n77_c_mem_li2 hz hz1 hL)

lemma n77_c_mem_li2e {w : ℂ} {wB y : CBall} (hw : Mem w wB) {N : ℕ}
    (h : n77_c_li2e wB N = some y) : Mem (li2e w) y := by
  have hS := S_pos
  obtain ⟨hlo, hhi⟩ := im_bounds_of_mem hw
  unfold n77_c_li2e at h
  split_ifs at h with h1 h2
  · refine n77_c_mem_li2e_up hw ?_ h
    have : (0 : ℝ) ≤ ((wB.im - wB.rad : ℤ) : ℝ) := by exact_mod_cast h1
    exact (div_nonneg this hS.le).trans hlo
  · refine n77_c_mem_li2e_dn hw ?_ h
    have : ((wB.im + wB.rad : ℤ) : ℝ) < 0 := by exact_mod_cast h2
    exact hhi.trans_lt (div_neg_of_neg_of_pos this hS)
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases le_or_gt 0 w.im with hi | hi
    · exact mem_hull_left (n77_c_mem_li2e_up hw hi ha) b
    · exact mem_hull_right a (n77_c_mem_li2e_dn hw hi hb)

/-! ### `V` on balls -/

/-- `−π < Im w < π` on the ball. -/
def n77_c_strip (x : CBall) : Bool :=
  decide (-n77_c_piLo < x.im - x.rad ∧ x.im + x.rad < n77_c_piLo)

lemma n77_c_strip_spec {w : ℂ} {x : CBall} (hw : Mem w x) (h : n77_c_strip x = true) :
    -π < w.im ∧ w.im < π := by
  simp only [n77_c_strip, decide_eq_true_eq] at h
  obtain ⟨i1, i2⟩ := im_bounds_of_mem hw
  obtain ⟨p1, -⟩ := n77_c_pi_bounds
  have hS := S_pos
  have a1 : ((-n77_c_piLo : ℤ) : ℝ) < ((x.im - x.rad : ℤ) : ℝ) := by exact_mod_cast h.1
  have a2 : ((x.im + x.rad : ℤ) : ℝ) < ((n77_c_piLo : ℤ) : ℝ) := by exact_mod_cast h.2
  have b1 : ((-n77_c_piLo : ℤ) : ℝ) / S < ((x.im - x.rad : ℤ) : ℝ) / S :=
    div_lt_div_of_pos_right a1 hS
  have b2 : ((x.im + x.rad : ℤ) : ℝ) / S < ((n77_c_piLo : ℤ) : ℝ) / S :=
    div_lt_div_of_pos_right a2 hS
  rw [Int.cast_neg, neg_div] at b1
  constructor
  · linarith
  · linarith

/-- The ball of `w − 2πi` (or of `w`) used for `Li₂(−e^w)`. -/
def n77_c_shiftB (wB : CBall) : CBall :=
  if wB.im + wB.rad < n77_c_piLo then wB else add wB (neg (mulI n76_r_twoPiB))

lemma n77_c_mem_shiftB {w : ℂ} {wB : CBall} (hw : Mem w wB) :
    ∃ w' : ℂ, Mem w' (n77_c_shiftB wB) ∧ cexp w' = cexp w := by
  unfold n77_c_shiftB
  split_ifs
  · exact ⟨w, hw, rfl⟩
  · refine ⟨w + -(I * (2 * π)), mem_add hw (mem_neg (mem_mulI n76_r_mem_twoPi)), ?_⟩
    rw [Complex.exp_add, show -(I * (2 * (π : ℂ))) = -(2 * π * I) by ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- `V(w; a)` on balls `A ∋ a`, `wB ∋ w` (`N` terms of the series of `Li₂`). -/
def n77_c_vB (N : ℕ) (A wB : CBall) : Option CBall :=
  if n77_c_strip (n77_c_shiftB wB) then
    (n77_c_li2e (add piB (neg (mulI (n77_c_shiftB wB)))) N).map fun L ↦
      add (add (neg (divInt (mul wB wB) 2)) (neg (mul (mulI (mul n76_r_twoPiB (add A (neg one))))
        wB))) L
  else none

lemma n77_c_mem_vB {N : ℕ} {a : ℝ} {w : ℂ} {A wB y : CBall} (ha : Mem (a : ℂ) A)
    (hw : Mem w wB) (h : n77_c_vB N A wB = some y) : Mem (n51_gV a w) y := by
  unfold n77_c_vB at h
  split_ifs at h with hs
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨w', hw', he⟩ := n77_c_mem_shiftB hw
  have hst := n77_c_strip_spec hw' hs
  have hu := mem_add mem_pi (mem_neg (mem_mulI hw'))
  have hre0 : 0 < ((π : ℂ) + -(I * w')).re := by simp; linarith [hst.1]
  have hre1 : ((π : ℂ) + -(I * w')).re < 2 * π := by simp; linarith [hst.2]
  have hLi : Mem (Li2c (cexp (I * ((π : ℂ) + -(I * w'))))) L := by
    rw [n76_gd_Li2c_exp_eq hre0 hre1]; exact n77_c_mem_li2e hu hL
  rw [← n76_r_neg_exp, he] at hLi
  have hm := mem_add (mem_add (mem_neg (mem_divInt (mem_mul hw hw) (d := 2) (by norm_num)))
    (mem_neg (mem_mul (mem_mulI (mem_mul n76_r_mem_twoPi (mem_add ha (mem_neg mem_one)))) hw)))
    hLi
  convert hm using 1
  rw [n51_gV]; push_cast; ring

/-! ### `V″` on balls -/

/-- `1 + e^w ∉ (−∞, 0]` on a ball `x` of `1 + e^w`. -/
def n77_c_slit (x : CBall) : Bool :=
  decide (x.rad < x.re ∨ x.rad < x.im ∨ x.im + x.rad < 0)

lemma n77_c_slit_spec {z : ℂ} {x : CBall} (hz : Mem z x) (h : n77_c_slit x = true) :
    z ∈ slitPlane := by
  simp only [n77_c_slit, decide_eq_true_eq] at h
  have hS := S_pos
  obtain ⟨r1, -⟩ := n77_c_re_bounds hz
  obtain ⟨i1, i2⟩ := im_bounds_of_mem hz
  rw [mem_slitPlane_iff]
  rcases h with h | h | h
  · left
    have : (0 : ℝ) < ((x.re - x.rad : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < _)
    exact lt_of_lt_of_le (div_pos this hS) r1
  · right
    have : (0 : ℝ) < ((x.im - x.rad : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < _)
    exact (lt_of_lt_of_le (div_pos this hS) i1).ne'
  · right
    have : ((x.im + x.rad : ℤ) : ℝ) < 0 := by exact_mod_cast h
    exact (lt_of_le_of_lt i2 (div_neg_of_neg_of_pos this hS)).ne

/-- On a ball `X`: the check `1 + e^w ∉ (−∞, 0]` and a ball of `V″(w)`. -/
def n77_c_v2B (X : CBall) : Option CBall :=
  (expC X).bind fun E ↦ if n77_c_slit (add one E) then
    (invB (add one E)).map fun iv ↦ add (neg one) (neg (mul E iv)) else none

lemma n77_c_mem_v2B {w : ℂ} {X y : CBall} (hw : Mem w X) (h : n77_c_v2B X = some y) :
    1 + cexp w ∈ slitPlane ∧ Mem (n76_r_V2 w) y := by
  unfold n77_c_v2B at h
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hs
  obtain ⟨iv, hiv, rfl⟩ := Option.map_eq_some_iff.1 h
  have hEm := mem_expC hw hE
  have h1E := mem_add mem_one hEm
  refine ⟨n77_c_slit_spec h1E hs, ?_⟩
  obtain ⟨hinv, -⟩ := mem_invB h1E hiv
  have := mem_add (mem_neg mem_one) (mem_neg (mem_mul hEm hinv))
  convert this using 1
  rw [n76_r_V2]; ring

/-! ### `w₀(a)` on an interval of `a` -/

/-- `log W = log(−iW) + iπ/2` for `Im W > 0`. -/
lemma n77_c_log_eq {W : ℂ} (hW : 0 < W.im) :
    Complex.log W = Complex.log (I * -W) + I * ((π : ℂ) / 2) := by
  have hpi := Real.pi_pos
  have hv : 0 < (I * -W).re := by simpa using hW
  have hv0 : I * -W ≠ 0 := fun h ↦ by rw [h] at hv; simp at hv
  have harg : |arg (I * -W)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hv)
  have eIW : I * -W = -(I * W) := by ring
  rw [eIW] at harg
  have hexp : cexp (Complex.log (I * -W) + I * ((π : ℂ) / 2)) = W := by
    rw [Complex.exp_add, Complex.exp_log hv0]
    have : cexp (I * ((π : ℂ) / 2)) = I := by
      rw [show I * ((π : ℂ) / 2) = (π / 2 : ℂ) * I by ring, Complex.exp_mul_I]
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [this]
    have := Complex.I_sq
    linear_combination (-W) * this
  conv_lhs => rw [← hexp]
  apply Complex.log_exp
  · simp only [add_im, Complex.log_im, mul_im, I_re, I_im, zero_mul, one_mul]
    simp
    linarith [(abs_lt.1 harg).1]
  · simp only [add_im, Complex.log_im, mul_im, I_re, I_im, zero_mul, one_mul]
    simp
    linarith [(abs_lt.1 harg).2]

/-- A ball of `4`. -/
def n77_c_fourB : CBall := ⟨4 * S, 0, 0⟩

lemma n77_c_mem_four : Mem (4 : ℂ) n77_c_fourB := by
  have h := n76_r_mem_four
  unfold n76_r_fourB ptB at h
  exact h

/-- A ball of `w₀(a) = log W(a)` for `x₀ ≤ a·S ≤ x₁`. -/
def n77_c_w0B (x0 x1 : ℤ) : Option CBall :=
  (expC (neg (mulI (mul n76_r_twoPiB (realB x0 x1))))).bind fun E ↦
    (sqrtB (neg (add one (mul n77_c_fourB E)))
      (sqrtNewton (neg (add one (mul n77_c_fourB E))).re (neg (add one (mul n77_c_fourB E))).im
        12 (2 * S, 0))).bind fun Sb ↦
      (logB (mulI (neg (divInt (add (neg one) (mulI Sb)) 2)))
        (logNewton (mulI (neg (divInt (add (neg one) (mulI Sb)) 2))) 10 (0, 0))).map
        fun L ↦ add L (mulI (divInt piB 2))

lemma n77_c_mem_w0B {x0 x1 : ℤ} {a : ℝ} (h0 : (x0 : ℝ) ≤ a * S) (h1 : a * S ≤ x1)
    (ha0 : 0 < a) (ha1 : a < 1) {B : CBall} (h : n77_c_w0B x0 x1 = some B) :
    Mem (Complex.log (n46_W a)) B := by
  unfold n77_c_w0B at h
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Sb, hS, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hA := mem_realB h0 h1
  have hEm := mem_expC (mem_neg (mem_mulI (mem_mul n76_r_mem_twoPi hA))) hE
  have hZ := mem_neg (mem_add mem_one (mem_mul n77_c_mem_four hEm))
  have hSq := mem_sqrtB hZ hS
  have hW := mem_divInt (mem_add (mem_neg mem_one) (mem_mulI hSq)) (d := 2) (by norm_num)
  have eW : (-1 + I * (-(1 + 4 * cexp (-(I * (2 * π * a))))) ^ (1 / 2 : ℂ)) / ((2 : ℤ) : ℂ) =
      n46_W a := by
    rw [n46_W, n46_z]
    have : -(I * (2 * (π : ℂ) * a)) = -(2 * π * a * I) := by ring
    rw [this]; norm_num
  rw [eW] at hW
  have hLm := (mem_logB (mem_mulI (mem_neg hW)) hL).1
  have hp := mem_add hLm (mem_mulI (mem_divInt mem_pi (d := 2) (by norm_num)))
  rw [n77_c_log_eq (n46_W_im_pos ha0 ha1)]
  convert hp using 2

end MockTheta.N77
