module

public import MockTheta.LemmaP240
public import MockTheta.LemmaP240Data
import Mathlib.Tactic

/-!
# v210, Lemma P240: the checks on the circle and near `u = 0`

The circle `|𝗌| = R`, `R = 12043/16384`, is covered by rectangles in four families: family `k`
holds the points `𝗌 = iᵏ𝗌′` with `Im 𝗌′ ≥ 0`, `|Re 𝗌′| ≤ X`; a rectangle `[x₀, x₁] × [y₀, y₁]`
(scaled by `S`) contains the arc above `[x₀, x₁]` when `y₀² ≤ R² − max(x₀², x₁²)` and
`R² − min ≤ y₁²`. On the ball around each rectangle the conditions of `CircleHyp` and the bounds
that put `u(𝗌)` in `G` are evaluated in ball arithmetic (`goodB`). The square near `u = 0` of
Lemma P240 (c) is covered by a grid (`boxB`).
-/

@[expose] public section

open Complex Finset Metric Real

namespace MockTheta.Ball

open B

local notation "conj" => starRingEnd ℂ

/-! ### Generic: containment, rectangles, coverings, rotations -/

/-- The ball `y` lies in the ball `x`. -/
def subB (y x : B) : Bool := decide (nab (y.re - x.re) + nab (y.im - x.im) + y.rad ≤ x.rad)

lemma mem_of_subB {z : ℂ} {x y : B} (hz : Mem z y) (h : subB y x = true) : Mem z x := by
  simp only [subB, decide_eq_true_eq] at h
  unfold Mem at *
  have hS := S_pos
  have h1 : ‖y.c - x.c‖ ≤ ((nab (y.re - x.re) + nab (y.im - x.im) : ℤ) : ℝ) / S := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [c, sub_re, sub_im, Int.cast_add, nab_cast, Int.cast_sub, add_div, ← sub_div,
      abs_div, abs_of_pos hS]
  have h2 : ((nab (y.re - x.re) + nab (y.im - x.im) : ℤ) : ℝ) + y.rad ≤ x.rad := by
    exact_mod_cast h
  calc ‖z - x.c‖ ≤ ‖z - y.c‖ + ‖y.c - x.c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (y.rad : ℝ) / S + ((nab (y.re - x.re) + nab (y.im - x.im) : ℤ) : ℝ) / S :=
        add_le_add hz h1
    _ ≤ (x.rad : ℝ) / S := by rw [← add_div]; gcongr; linarith

/-- The ball of radius `r` around the centre of `[x₀, x₁] × [y₀, y₁]` (scaled by `S`). -/
def rectB (x0 x1 y0 y1 r : ℤ) : B := ⟨(x0 + x1) / 2, (y0 + y1) / 2, r⟩

/-- The ball `rectB` contains the rectangle. -/
def rectOK (x0 x1 y0 y1 r : ℤ) : Bool :=
  decide (0 ≤ r ∧ (max ((x0 + x1) / 2 - x0) (x1 - (x0 + x1) / 2)) ^ 2 +
    (max ((y0 + y1) / 2 - y0) (y1 - (y0 + y1) / 2)) ^ 2 ≤ r ^ 2)

lemma abs_sub_le_max {a b c x : ℝ} (h0 : a ≤ x) (h1 : x ≤ b) : |x - c| ≤ max (c - a) (b - c) := by
  rw [abs_le]; constructor <;> [linarith [le_max_left (c - a) (b - c)];
    linarith [le_max_right (c - a) (b - c)]]

lemma mem_rectB {x0 x1 y0 y1 r : ℤ} (h : rectOK x0 x1 y0 y1 r = true) {z : ℂ}
    (hx0 : (x0 : ℝ) ≤ z.re * S) (hx1 : z.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ z.im * S)
    (hy1 : z.im * S ≤ y1) : Mem z (rectB x0 x1 y0 y1 r) := by
  simp only [rectOK, decide_eq_true_eq] at h
  obtain ⟨hr, hq⟩ := h
  have hS := S_pos
  set cx := (x0 + x1) / 2
  set cy := (y0 + y1) / 2
  have ex := abs_sub_le_max (c := (cx : ℝ)) hx0 hx1
  have ey := abs_sub_le_max (c := (cy : ℝ)) hy0 hy1
  have hq' : (max ((cx : ℝ) - x0) (x1 - cx)) ^ 2 + (max ((cy : ℝ) - y0) (y1 - cy)) ^ 2 ≤
      (r : ℝ) ^ 2 := by exact_mod_cast hq
  unfold Mem
  have hn : ‖z - (rectB x0 x1 y0 y1 r).c‖ * S = ‖(⟨z.re * S - cx, z.im * S - cy⟩ : ℂ)‖ := by
    rw [← abs_of_pos hS, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
    congr 1
    apply Complex.ext <;> simp [rectB, c, cx, cy, abs_of_pos hS] <;> field_simp
  rw [le_div_iff₀ hS, hn]
  have hsq : ‖(⟨z.re * S - cx, z.im * S - cy⟩ : ℂ)‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    nlinarith [sq_abs (z.re * S - cx), sq_abs (z.im * S - cy), abs_nonneg (z.re * S - cx),
      abs_nonneg (z.im * S - cy), mul_self_le_mul_self (abs_nonneg _) ex,
      mul_self_le_mul_self (abs_nonneg _) ey]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hr) (by norm_num)).1 hsq

/-- `[lo, hi]` is covered by the intervals `[p.1, p.2]`, in order. -/
def covers : ℤ → List (ℤ × ℤ) → ℤ → Bool
  | lo, [], hi => decide (hi < lo)
  | lo, p :: ps, hi => decide (p.1 ≤ lo) && covers p.2 ps hi

lemma covers_spec {ps : List (ℤ × ℤ)} {lo hi : ℤ} (h : covers lo ps hi = true) {x : ℝ}
    (h0 : (lo : ℝ) ≤ x) (h1 : x ≤ hi) : ∃ p ∈ ps, (p.1 : ℝ) ≤ x ∧ x ≤ p.2 := by
  induction ps generalizing lo with
  | nil =>
    simp only [covers, decide_eq_true_eq] at h
    have : (hi : ℝ) < lo := by exact_mod_cast h
    linarith
  | cons p ps ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hx : x ≤ p.2
    · exact ⟨p, by simp, by linarith [(by exact_mod_cast h.1 : (p.1 : ℝ) ≤ lo)], hx⟩
    · obtain ⟨q, hq, hq'⟩ := ih h.2 (le_of_lt (not_le.1 hx))
      exact ⟨q, by simp [hq], hq'⟩

/-- Rotation by `iᵏ`. -/
def rotB : ℕ → B → B
  | 0, x => x
  | k + 1, x => mulI (rotB k x)

lemma mem_rotB {z : ℂ} {x : B} (hz : Mem z x) (k : ℕ) : Mem (I ^ k * z) (rotB k x) := by
  induction k with
  | zero => simpa [rotB] using hz
  | succ k ih => rw [pow_succ', mul_assoc]; exact mem_mulI ih

/-! ### Polynomials -/

lemma polyC_cons (c : ℂ) (cs : List ℂ) (s : ℂ) : polyC (c :: cs) s = c + polyC cs s * s := rfl

lemma differentiable_polyC (cs : List ℂ) : Differentiable ℂ (polyC cs) := by
  induction cs with
  | nil => exact differentiable_const _
  | cons c cs ih =>
    have : polyC (c :: cs) = fun s ↦ c + polyC cs s * s := rfl
    rw [this]; exact (differentiable_const _).add (ih.mul differentiable_id)

/-- The coefficients are alternately real and imaginary, starting real if `b`. -/
def altB : Bool → List B → Bool
  | _, [] => true
  | true, c :: cs => decide (c.im = 0) && altB false cs
  | false, c :: cs => decide (c.re = 0) && altB true cs

lemma polyC_neg_conj (cs : List B) (b : Bool) (h : altB b cs = true) (s : ℂ) :
    polyC (cs.map B.c) (-conj s) =
      if b then conj (polyC (cs.map B.c) s) else -conj (polyC (cs.map B.c) s) := by
  induction cs generalizing b with
  | nil => cases b <;> simp [polyC]
  | cons c cs ih =>
    cases b
    · simp only [altB, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := ih true h.2
      simp only [List.map_cons, polyC_cons, e, ite_true, Bool.false_eq_true, ite_false]
      have hc : conj c.c = -c.c := by apply Complex.ext <;> simp [B.c, h.1]
      rw [map_add, map_mul, hc]; ring
    · simp only [altB, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := ih false h.2
      simp only [List.map_cons, polyC_cons, e, ite_true, Bool.false_eq_true, ite_false]
      have hc : conj c.c = c.c := by apply Complex.ext <;> simp [B.c, h.1]
      rw [map_add, map_mul, hc]; ring

/-! ### The constants -/

/-- `R = 12043/16384`, so that `RS = R·S = 12043·2⁵⁰`. -/
noncomputable def Rr : ℝ := 12043 / 16384

def RS : ℤ := 12043 * 2 ^ 50

lemma RS_eq : (RS : ℝ) = Rr * S := by norm_num [RS, Rr, S]

lemma Rr_pos : 0 < Rr := by norm_num [Rr]

/-- `√5` as a ball. -/
def sqrt5B : B := ⟨41248173712355948587, 0, 1⟩

lemma mem_sqrt5 : Mem ((√5 : ℝ) : ℂ) sqrt5B := by
  have hS := S_pos
  unfold Mem
  have e : ((√5 : ℝ) : ℂ) - sqrt5B.c = ((√5 - 41248173712355948587 / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sqrt5B, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : (41248173712355948587 / S : ℝ) ≤ √5 := by
    rw [Real.le_sqrt (by positivity) (by norm_num)]; norm_num [S]
  have h2 : √5 ≤ 41248173712355948588 / S := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num [S]
  simp only [sqrt5B, Int.cast_one]
  have : 0 < 1 / (S : ℝ) := by positivity
  constructor
  · linarith
  · have : (41248173712355948588 / S : ℝ) = 41248173712355948587 / S + 1 / S := by
      rw [← add_div]; norm_num
    linarith

/-- `−log(1 − 1/φ) = 2 log φ` as a ball, from the series. -/
def logPhiB : Option B := serB (divInt (add sqrt5B (neg one)) 2) (S * 7 / 10) 160 1

/-- `u₀ = i·log φ` as a ball. -/
def u0B : B := ⟨0, 8876791382117197395, 1000⟩

lemma u0B_ok : (logPhiB.elim false fun y ↦ subB (mulI (divInt y 2)) u0B) = true := by
  decide +kernel

lemma mem_u0 : Mem V210.u0 u0B := by
  have hφ : Mem ((goldenRatio⁻¹ : ℝ) : ℂ) (divInt (add sqrt5B (neg one)) 2) := by
    have := mem_divInt (mem_add mem_sqrt5 (mem_neg mem_one)) (d := 2) (by norm_num)
    convert this using 1
    rw [inv_goldenRatio, goldenConj]
    push_cast; ring
  have hok := u0B_ok
  cases hy : logPhiB with
  | none => rw [hy] at hok; cases hok
  | some y =>
    rw [hy] at hok
    have hp : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos
    have hL := mem_serB hφ (L := -Complex.log (1 - ((goldenRatio⁻¹ : ℝ) : ℂ)))
      (fun h1 ↦ by simpa using Complex.hasSum_taylorSeries_neg_log' h1) hy
    have := mem_mulI (mem_divInt hL (d := 2) (by norm_num))
    refine mem_of_subB ?_ hok
    convert this using 1
    rw [show (1 : ℂ) - ((goldenRatio⁻¹ : ℝ) : ℂ) = ((goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) by
      rw [← V210.inv_gold_sq]; push_cast; ring, ← Complex.ofReal_log (by positivity),
      Real.log_pow, Real.log_inv, V210.u0]
    push_cast; ring

/-! ### The checks on a cell of the circle -/

noncomputable def mR : ℝ := 18 / 1000
noncomputable def aR : ℝ := 79 / 100
noncomputable def bR : ℝ := 12 / 10
noncomputable def ηR : ℝ := 1 / 200
noncomputable def κR : ℝ := 1 / 2
noncomputable def εR : ℝ := 1 / 100

def mI : ℤ := 332041393326771930
def aI : ℤ := 14572927818230545776
def bI : ℤ := 22136092888451461939
def ηI : ℤ := 92233720368547758
def κI : ℤ := 9223372036854775808
/-- An upper bound for `M₂(m − Rε)·ε·S`. -/
def MeI : ℤ := 8937521615469339635
/-- `X ≥ R/√2`, scaled. -/
def XI : ℤ := 9587811161528484875

lemma M2c_le {x : ℝ} (hx : 0 < x) : V210.M2c x ≤ 1 + (1 + x) / (2 * x) := by
  unfold V210.M2c
  have h1 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have h2 : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
    linarith
  have h3 : 0 < x / (1 + x) := by positivity
  gcongr 1 + ?_
  calc 1 / (2 * (1 - Real.exp (-x))) ≤ 1 / (2 * (x / (1 + x))) := by gcongr
    _ = (1 + x) / (2 * x) := by field_simp

lemma MeI_ge : V210.M2c (mR - Rr * εR) * εR ≤ (MeI : ℝ) / S := by
  have hx : 0 < mR - Rr * εR := by norm_num [mR, Rr, εR]
  refine (mul_le_mul_of_nonneg_right (M2c_le hx) (by norm_num [εR])).trans ?_
  norm_num [mR, Rr, εR, MeI, S]

/-- `V` and `U` as functions. -/
noncomputable def Vf : ℂ → ℂ := polyC (Vc.map B.c)
noncomputable def Uf : ℂ → ℂ := polyC (Uc.map B.c)

/-- `1/R²` and `½` as balls. -/
def invR2B : B := ofRat (16384 ^ 2) (12043 ^ 2)
def halfB : B := ⟨S / 2, 0, 0⟩

lemma mem_half : Mem (1 / 2) halfB := by
  unfold Mem
  have : halfB.c = 1 / 2 := by apply Complex.ext <;> norm_num [halfB, c, S]
  rw [this, sub_self, norm_zero]
  simp [halfB]

/-- `‖z‖ ≤ up(x)/S` on the ball `x`. -/
def up (x : B) : ℤ := nab x.re + nab x.im + x.rad

lemma norm_le_up {z : ℂ} {x : B} (hz : Mem z x) : ‖z‖ ≤ (up x : ℝ) / S := by
  have h1 := norm_c_le x
  have := norm_add_le (z - x.c) x.c
  rw [sub_add_cancel] at this
  unfold Mem at hz
  have e : (up x : ℝ) / S = ((nab x.re + nab x.im : ℤ) : ℝ) / S + (x.rad : ℝ) / S := by
    simp only [up]; push_cast; ring
  linarith

lemma re_im_of_mem {z : ℂ} {x : B} (hz : Mem z x) :
    |z.re - (x.re : ℝ) / S| ≤ (x.rad : ℝ) / S ∧ |z.im - (x.im : ℝ) / S| ≤ (x.rad : ℝ) / S := by
  unfold Mem at hz
  constructor
  · exact (abs_re_le_norm (z - x.c)).trans hz
  · exact (abs_im_le_norm (z - x.c)).trans hz

/-- The balls `(w, U, k₂, k₃)` on the ball `sB`. -/
def evalCell (sB : B) (ρ : ℤ) (N : ℕ) : Option (B × B × B × B) :=
  (fBall (add u0B (mul sB (polyB Vc sB))) ρ N).bind fun F ↦
    (fDBall (add u0B (mul sB (polyB Vc sB))) ρ N).map fun D ↦
      (add u0B (mul sB (polyB Vc sB)), polyB Uc sB,
        mul (polyB Uc sB) (add (mul F (mul (mul (conjB sB) invR2B) (mul (conjB sB) invR2B)))
          (neg halfB)),
        add one (neg (mul (polyB Uc sB) (mul D (mul (conjB sB) invR2B)))))

/-- The conditions on the balls. -/
def condB (w U k2 k3 : B) : Bool :=
  decide (mI ≤ w.im - w.rad ∧ nab w.re + w.rad ≤ aI ∧ w.im + w.rad ≤ bI ∧ up k2 ≤ ηI ∧
    up k3 * S + up U * MeI ≤ κI * S)

/-- What the cells certify at a point `𝗌` of the circle. -/
def Good (s : ℂ) : Prop :=
  mR ≤ (V210.u0 + s * Vf s).im ∧ |(V210.u0 + s * Vf s).re| ≤ aR ∧
    (V210.u0 + s * Vf s).im ≤ bR ∧
    ‖Uf s * (V210.fF (V210.u0 + s * Vf s) * (conj s / ((Rr ^ 2 : ℝ) : ℂ)) ^ 2 - 1 / 2)‖ ≤ ηR ∧
    ‖1 - Uf s * fD (V210.u0 + s * Vf s) * (conj s / ((Rr ^ 2 : ℝ) : ℂ))‖ +
      ‖Uf s‖ * (V210.M2c (mR - Rr * εR) * εR) ≤ κR

lemma rad_Vc : ∀ c ∈ Vc, 0 ≤ c.rad := by decide +kernel
lemma rad_Uc : ∀ c ∈ Uc, 0 ≤ c.rad := by decide +kernel

lemma good_of_eval {s : ℂ} {sB : B} (hs : Mem s sB) {ρ : ℤ} {N : ℕ} {w U k2 k3 : B}
    (he : evalCell sB ρ N = some (w, U, k2, k3)) (hc : condB w U k2 k3 = true) : Good s := by
  obtain ⟨F, hF, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨D, hD, he⟩ := Option.map_eq_some_iff.1 he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have hV := mem_polyB hs Vc rad_Vc
  have hU := mem_polyB hs Uc rad_Uc
  have hw := mem_add mem_u0 (mem_mul hs hV)
  have hFm := mem_fBall hw hF
  have hDm := mem_fDBall hw hD
  have hcs : Mem (conj s / ((Rr ^ 2 : ℝ) : ℂ)) (mul (conjB sB) invR2B) := by
    have := mem_mul (mem_conj hs) (mem_ofRat (16384 ^ 2) (q := 12043 ^ 2) (by norm_num))
    have e : conj s / ((Rr ^ 2 : ℝ) : ℂ) =
        conj s * (((16384 ^ 2 : ℤ) : ℂ) / ((12043 ^ 2 : ℤ) : ℂ)) := by
      rw [div_eq_mul_inv]
      congr 1
      push_cast [Rr]
      norm_num
    rw [e]; exact this
  have hk2 := mem_mul hU (mem_add (mem_mul hFm (mem_mul hcs hcs)) (mem_neg mem_half))
  have hk3 := mem_add mem_one (mem_neg (mem_mul hU (mem_mul hDm hcs)))
  simp only [condB, decide_eq_true_eq] at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  have hS := S_pos
  obtain ⟨w1, w2⟩ := re_im_of_mem hw
  set W := add u0B (mul sB (polyB Vc sB))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (mI : ℝ) ≤ W.im - W.rad := by exact_mod_cast c1
    have h2 : mR ≤ (mI : ℝ) / S := by norm_num [mR, mI, S]
    have : (mI : ℝ) / S ≤ (W.im : ℝ) / S - (W.rad : ℝ) / S := by
      rw [← sub_div]; gcongr
    unfold Vf; linarith [abs_le.1 w2]
  · have h1 : ((nab W.re : ℤ) : ℝ) + W.rad ≤ aI := by exact_mod_cast c2
    rw [nab_cast] at h1
    have h2 : (aI : ℝ) / S ≤ aR := by norm_num [aR, aI, S]
    have h3 : |(W.re : ℝ)| / S + (W.rad : ℝ) / S ≤ (aI : ℝ) / S := by
      rw [← add_div]; gcongr
    have := abs_sub_abs_le_abs_sub (V210.u0 + s * Vf s).re ((W.re : ℝ) / S)
    rw [abs_div, abs_of_pos hS] at this
    unfold Vf at this ⊢; linarith
  · have h1 : (W.im : ℝ) + W.rad ≤ bI := by exact_mod_cast c3
    have h2 : (bI : ℝ) / S ≤ bR := by norm_num [bR, bI, S]
    have : (W.im : ℝ) / S + (W.rad : ℝ) / S ≤ (bI : ℝ) / S := by
      rw [← add_div]; gcongr
    unfold Vf; linarith [abs_le.1 w2]
  · have h1 := norm_le_up hk2
    have h2 := (Int.cast_le (R := ℝ)).2 c4
    have h3 : (ηI : ℝ) / S ≤ ηR := by norm_num [ηR, ηI, S]
    unfold Vf Uf
    refine le_trans ?_ (h3.trans' (div_le_div_of_nonneg_right h2 hS.le))
    convert h1 using 2
    simp only [V210.fF]
    ring
  · have h1 := norm_le_up hk3
    have h2 := norm_le_up hU
    have h3 := (Int.cast_le (R := ℝ)).2 c5
    push_cast at h3
    have h4 := MeI_ge
    have h5 : (κI : ℝ) / S = κR := by norm_num [κR, κI, S]
    have hk : ‖1 - Uf s * fD (V210.u0 + s * Vf s) * (conj s / ((Rr ^ 2 : ℝ) : ℂ))‖ ≤
        (up (add one (neg (mul (polyB Uc sB) (mul D (mul (conjB sB) invR2B))))) : ℝ) / S := by
      unfold Vf Uf; convert h1 using 2; ring
    have hu : ‖Uf s‖ ≤ (up (polyB Uc sB) : ℝ) / S := h2
    have hM0 : 0 ≤ V210.M2c (mR - Rr * εR) * εR := by
      have hx : 0 < mR - Rr * εR := by norm_num [mR, Rr, εR]
      unfold V210.M2c
      have : Real.exp (-(mR - Rr * εR)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have : 0 < 1 - Real.exp (-(mR - Rr * εR)) := by linarith
      exact mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith)))
        (by norm_num [εR])
    calc _ ≤ (up (add one (neg (mul (polyB Uc sB) (mul D (mul (conjB sB) invR2B))))) : ℝ) / S +
          (up (polyB Uc sB) : ℝ) / S * ((MeI : ℝ) / S) :=
          add_le_add hk (mul_le_mul hu h4 hM0 (by
            have := (norm_nonneg _).trans hu; exact this))
      _ ≤ (κI : ℝ) / S := by
          set A := (up (add one (neg (mul (polyB Uc sB) (mul D (mul (conjB sB) invR2B))))) : ℝ)
          set Bu := (up (polyB Uc sB) : ℝ)
          have key : A / S + Bu / S * ((MeI : ℝ) / S) = (A * S + Bu * MeI) / (S * S) := by
            field_simp
          rw [key, div_le_div_iff₀ (by positivity) hS]
          nlinarith
      _ = κR := h5

/-- A rectangle of the circle and its ball, with the parameters of the series. -/
structure Cell where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  r : ℤ
  ρ : ℤ
  N : ℕ

/-- The rectangle contains the arc of the circle above `[x₀, x₁]` (upper half). -/
def yOK (c : Cell) : Bool :=
  decide ((c.y0 ≤ 0 ∨ c.y0 ^ 2 + max (c.x0 ^ 2) (c.x1 ^ 2) ≤ RS ^ 2) ∧ 0 ≤ c.y1 ∧
    RS ^ 2 ≤ c.y1 ^ 2 + (if c.x0 ≤ 0 ∧ 0 ≤ c.x1 then 0 else min (c.x0 ^ 2) (c.x1 ^ 2)))

def goodB (k : ℕ) (c : Cell) : Bool :=
  rectOK c.x0 c.x1 c.y0 c.y1 c.r && yOK c &&
    (evalCell (rotB k (rectB c.x0 c.x1 c.y0 c.y1 c.r)) c.ρ c.N).elim false
      fun q ↦ condB q.1 q.2.1 q.2.2.1 q.2.2.2

lemma sq_sphere {s : ℂ} (hs : ‖s‖ = Rr) : (s.re * S) ^ 2 + (s.im * S) ^ 2 = (RS : ℝ) ^ 2 := by
  have : s.re ^ 2 + s.im ^ 2 = Rr ^ 2 := by
    rw [← hs, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [RS_eq]; linear_combination (S : ℝ) ^ 2 * this

lemma goodB_spec {k : ℕ} {c : Cell} (h : goodB k c = true) {s : ℂ} (hs : ‖s‖ = Rr)
    (him : 0 ≤ s.im) (hx0 : (c.x0 : ℝ) ≤ s.re * S) (hx1 : s.re * S ≤ c.x1) : Good (I ^ k * s) := by
  simp only [goodB, Bool.and_eq_true] at h
  obtain ⟨⟨hr, hy⟩, he⟩ := h
  have hS := S_pos
  have hsq := sq_sphere hs
  simp only [yOK, decide_eq_true_eq] at hy
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hxx : (s.re * S) ^ 2 ≤ max ((c.x0 : ℝ) ^ 2) ((c.x1 : ℝ) ^ 2) := by
    rcases le_total 0 (s.re * S) with h0 | h0
    · exact (pow_le_pow_left₀ h0 hx1 2).trans (le_max_right _ _)
    · have : (s.re * S) ^ 2 = (-(s.re * S)) ^ 2 := by ring
      rw [this]
      exact (pow_le_pow_left₀ (by linarith) (by linarith : -(s.re * S) ≤ -c.x0) 2).trans
        (by rw [neg_sq]; exact le_max_left _ _)
  have hmin : (if c.x0 ≤ 0 ∧ 0 ≤ c.x1 then (0 : ℝ) else min ((c.x0 : ℝ) ^ 2) ((c.x1 : ℝ) ^ 2)) ≤
      (s.re * S) ^ 2 := by
    split_ifs with hc
    · positivity
    · push Not at hc
      rcases le_or_gt (c.x0 : ℤ) 0 with h0 | h0
      · have h1 := hc h0
        have : (c.x1 : ℝ) < 0 := by exact_mod_cast h1
        refine (min_le_right _ _).trans ?_
        nlinarith
      · have : (0 : ℝ) < c.x0 := by exact_mod_cast h0
        refine (min_le_left _ _).trans ?_
        nlinarith
  have ey0 : (c.y0 : ℝ) ≤ s.im * S := by
    rcases hy0 with h0 | h0
    · have : (c.y0 : ℝ) ≤ 0 := by exact_mod_cast h0
      nlinarith
    · have h1 : (c.y0 : ℝ) ^ 2 + max ((c.x0 : ℝ) ^ 2) ((c.x1 : ℝ) ^ 2) ≤ (RS : ℝ) ^ 2 := by
        exact_mod_cast h0
      have : (c.y0 : ℝ) ^ 2 ≤ (s.im * S) ^ 2 := by linarith
      by_contra hc
      have h3 : s.im * S < c.y0 := not_le.1 hc
      have h4 : 0 ≤ s.im * S := by positivity
      nlinarith
  have ey1 : s.im * S ≤ c.y1 := by
    have h1 : (RS : ℝ) ^ 2 ≤ (c.y1 : ℝ) ^ 2 + (if c.x0 ≤ 0 ∧ 0 ≤ c.x1 then (0 : ℝ) else
        min ((c.x0 : ℝ) ^ 2) ((c.x1 : ℝ) ^ 2)) := by
      have := hy2; split_ifs at this ⊢ <;> exact_mod_cast this
    have h2 : (s.im * S) ^ 2 ≤ (c.y1 : ℝ) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast hy1) (by norm_num)).1 h2
  have hm := mem_rotB (mem_rectB hr hx0 hx1 ey0 ey1) k
  cases hq : evalCell (rotB k (rectB c.x0 c.x1 c.y0 c.y1 c.r)) c.ρ c.N with
  | none => rw [hq] at he; cases he
  | some q =>
    rw [hq] at he
    obtain ⟨w, U, k2, k3⟩ := q
    exact good_of_eval hm hq he

/-! ### The circle -/

/-- A family: the cells cover `[−X, X]` and pass the checks. -/
def allGood (k : ℕ) (L : List Cell) : Bool :=
  covers (-XI) (L.map fun c ↦ (c.x0, c.x1)) XI && L.all (goodB k)

lemma allGood_spec {k : ℕ} {L : List Cell} (h : allGood k L = true) {s : ℂ} (hs : ‖s‖ = Rr)
    (him : 0 ≤ s.im) (hx : |s.re * S| ≤ XI) : Good (I ^ k * s) := by
  simp only [allGood, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨p, hp, hp1, hp2⟩ := covers_spec h.1 (x := s.re * S) (by
    push_cast; linarith [abs_le.1 hx]) (by linarith [abs_le.1 hx])
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact goodB_spec (h.2 c hc) hs him hp1 hp2

lemma XI_sq : (RS : ℝ) ^ 2 ≤ 2 * (XI : ℝ) ^ 2 := by norm_num [RS, XI]

theorem circle_good {L0 L1 L2 L3 : List Cell} (h0 : allGood 0 L0 = true)
    (h1 : allGood 1 L1 = true) (h2 : allGood 2 L2 = true) (h3 : allGood 3 L3 = true)
    {s : ℂ} (hs : s ∈ sphere (0 : ℂ) Rr) : Good s := by
  rw [mem_sphere_zero_iff_norm] at hs
  have hsq := sq_sphere hs
  have hX := XI_sq
  have hS := S_pos
  by_cases hx : |s.re * S| ≤ XI
  · rcases le_or_gt 0 s.im with him | him
    · simpa using allGood_spec h0 hs him hx
    · have := allGood_spec h2 (s := -s) (by simpa using hs) (by simp; linarith) (by simpa using hx)
      simpa [pow_two] using this
  · push Not at hx
    have hy : |s.im * S| ≤ XI := by
      have h1 : (XI : ℝ) ^ 2 < (s.re * S) ^ 2 := by
        rw [← sq_abs (s.re * S)]
        exact pow_lt_pow_left₀ hx (by norm_num [XI]) (by norm_num)
      have h2 : (s.im * S) ^ 2 ≤ (XI : ℝ) ^ 2 := by linarith
      exact abs_le.2 (abs_le_of_sq_le_sq' h2 (by norm_num [XI]))
    rcases le_or_gt 0 s.re with hre | hre
    · have := allGood_spec h3 (s := I * s) (by simpa using hs) (by simpa using hre)
        (by simpa [abs_neg] using hy)
      rwa [← mul_assoc, ← pow_succ, show (I : ℂ) ^ (3 + 1) = 1 by norm_num [pow_succ],
        one_mul] at this
    · have := allGood_spec h1 (s := -I * s) (by simpa using hs) (by simp; linarith)
        (by simpa using hy)
      rwa [← mul_assoc, pow_one, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg],
        one_mul] at this

/-! ### The square near `u = 0` (Lemma P240 (c)) -/

/-- A row of the grid: `[y₀, y₁]`, the radius of the balls, the parameters of the series, and
the intervals of `Re u`. -/
structure Row where
  y0 : ℤ
  y1 : ℤ
  r : ℤ
  ρ : ℤ
  N : ℕ
  xs : List (ℤ × ℤ)

def b85 : ℤ := 1567973246265311888
def y005 : ℤ := 92233720368547758

/-- `|f| + π|u| > 0.26` on the cell `[x₀, x₁] × [y₀, y₁]`, with `|u| ≥ max(min |x|, y₀)` and
`π ≥ 3.14`. -/
def boxB (x : ℤ × ℤ) (w : Row) : Bool :=
  let q : ℤ := max (if x.1 ≤ 0 ∧ 0 ≤ x.2 then 0 else min (nab x.1) (nab x.2)) w.y0
  let qF : ℤ := (26 * S - 314 * q) / 100 + 1
  rectOK x.1 x.2 w.y0 w.y1 w.r && decide (0 ≤ w.y0) &&
    (decide (qF ≤ 0) ||
      (fBall (rectB x.1 x.2 w.y0 w.y1 w.r) w.ρ w.N).elim false fun F ↦ absGe F qF)

/-- A row passes the checks. -/
def rowB (w : Row) : Bool := covers (-b85) w.xs b85 && w.xs.all fun x ↦ boxB x w

def boxAll (rows : List Row) : Bool :=
  covers y005 (rows.map fun w ↦ (w.y0, w.y1)) b85 && rows.all rowB

lemma boxB_spec {x : ℤ × ℤ} {w : Row} (h : boxB x w = true) {u : ℂ}
    (hx0 : (x.1 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x.2) (hy0 : (w.y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ w.y1) : V210.rhoB < ‖V210.fF u‖ + π * ‖u‖ := by
  simp only [boxB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hy⟩, hF⟩ := h
  have hS := S_pos
  set q : ℤ := max (if x.1 ≤ 0 ∧ 0 ≤ x.2 then 0 else min (nab x.1) (nab x.2)) w.y0
  set qF : ℤ := (26 * S - 314 * q) / 100 + 1
  -- `‖u‖ ≥ q/S`
  have hq : (q : ℝ) / S ≤ ‖u‖ := by
    rw [div_le_iff₀ hS]
    have hyq : (w.y0 : ℝ) ≤ ‖u‖ * S := by
      have := abs_im_le_norm u
      nlinarith [le_abs_self u.im]
    have hxq : ((if x.1 ≤ 0 ∧ 0 ≤ x.2 then 0 else min (nab x.1) (nab x.2) : ℤ) : ℝ) ≤
        ‖u‖ * S := by
      have h1 := abs_re_le_norm u
      split_ifs with hc
      · simp only [Int.cast_zero]; positivity
      · push Not at hc
        have h2 : |u.re * S| ≤ ‖u‖ * S := by
          rw [abs_mul, abs_of_pos hS]; exact mul_le_mul_of_nonneg_right h1 hS.le
        rcases le_or_gt (x.1 : ℤ) 0 with h0 | h0
        · have h3 : (x.2 : ℝ) < 0 := by exact_mod_cast hc h0
          refine le_trans ?_ h2
          push_cast [nab_cast]
          refine (min_le_right _ _).trans ?_
          rw [abs_of_neg h3, abs_of_neg (by linarith : u.re * S < 0)]; linarith
        · have h3 : (0 : ℝ) < x.1 := by exact_mod_cast h0
          refine le_trans ?_ h2
          push_cast [nab_cast]
          refine (min_le_left _ _).trans ?_
          rw [abs_of_pos h3, abs_of_pos (by linarith : 0 < u.re * S)]; linarith
    have : (q : ℝ) = max ((if x.1 ≤ 0 ∧ 0 ≤ x.2 then 0 else min (nab x.1) (nab x.2) : ℤ) : ℝ)
        (w.y0 : ℝ) := by simp only [q]; push_cast; rfl
    rw [this]; exact max_le hxq hyq
  -- `‖f(u)‖ > 0.26 − 3.14·q/S`
  have hqF : (26 * S - 314 * q : ℝ) / 100 < qF := by
    obtain ⟨-, h2⟩ := fdiv_bounds (26 * S - 314 * q) 100 (by norm_num)
    simp only [qF]; push_cast at h2 ⊢; linarith
  have hfF : (qF : ℝ) / S ≤ ‖V210.fF u‖ := by
    rcases hF with h0 | h0
    · have : (qF : ℝ) ≤ 0 := by exact_mod_cast h0
      exact (div_nonpos_of_nonpos_of_nonneg this hS.le).trans (norm_nonneg _)
    · cases he : fBall (rectB x.1 x.2 w.y0 w.y1 w.r) w.ρ w.N with
      | none => rw [he] at h0; cases h0
      | some F =>
        rw [he] at h0
        exact absGe_spec (mem_fBall (mem_rectB hr hx0 hx1 hy0 hy1) he) h0
  have hpi := Real.pi_gt_d2
  have hq0 : (0 : ℝ) ≤ q := by
    have : (0 : ℤ) ≤ q := le_trans (by exact_mod_cast hy) (le_max_right _ _)
    exact_mod_cast this
  unfold V210.rhoB
  have e1 : (26 * S - 314 * q : ℝ) / 100 / S = 0.26 - 3.14 * (q / S) := by
    field_simp; ring
  have : (qF : ℝ) / S > 0.26 - 3.14 * (q / S) := by
    rw [← e1]; exact div_lt_div_of_pos_right hqF hS
  nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le, div_nonneg hq0 hS.le]

lemma boxAll_spec {rows : List Row} (h : boxAll rows = true) {u : ℂ}
    (hu : u ∈ V210.Gset) (hn : ‖u‖ < 0.085) : V210.rhoB < ‖V210.fF u‖ + π * ‖u‖ := by
  simp only [boxAll, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hy, hall⟩ := h
  have hS := S_pos
  have hb : (0.085 : ℝ) * S ≤ b85 := by norm_num [b85, S]
  have hre := abs_re_le_norm u
  have him := abs_im_le_norm u
  obtain ⟨p', hp', hq1, hq2⟩ := covers_spec hy (x := u.im * S)
    (by have : (y005 : ℝ) ≤ 0.005 * S := by norm_num [y005, S]
        nlinarith [hu.2.1]) (by nlinarith [abs_le.1 him])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp'
  have hr := hall w hw
  simp only [rowB, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨p, hp, hp1, hp2⟩ := covers_spec hr.1 (x := u.re * S)
    (by push_cast; nlinarith [abs_le.1 hre]) (by nlinarith [abs_le.1 hre])
  exact boxB_spec (hr.2 p hp) hp1 hp2 hq1 hq2

end MockTheta.Ball
