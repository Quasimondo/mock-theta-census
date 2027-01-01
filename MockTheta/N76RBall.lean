module

public import MockTheta.N76HZ1
public import MockTheta.N76GLi2
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic

/-!
# v270 Lemma P365: ball arithmetic for the contour certificate

The certificate of `psi_star/v270/certify_z1.py`, redone with one direction
`d = (−589 + 300i)/661` (`|d| = 1`, `arg d = 153.0°`) for all `a ∈ [0.95, 1]`, the left ray at
the height `6/5` and the right ray at the height `−1`. The property `n76_r_good a` collects
what the certificate checks at one `a` (with `w₀ = log W₀(a)`, `D(w) = V(w) − V(w₀)`):

* `w₀` lies in `[−0.55, −0.4] × [−0.1, 0.3]`;
* the core: `Im(d²V″(w₀ + σd)) ≥ 1/10`, `Re(d²V″(w₀ + σd)) ≤ 0` for `|σ| ≤ 1`;
* the line: `Im D ≥ s/20`, `Re D ≤ 0` at `w₀ + sd`, `1 ≤ s ≤ 2.65`, and at `w₀ − sd`,
  `1 ≤ s ≤ 2.9`;
* the two corner points `P_L = −2.1 + 1.2i`, `P_R = 1.4 − i`: `Im D ≥ |P − w₀|/20`, `Re D ≤ 0`.

Here these are enclosed in balls (`n76_r_w0B`: `W₀` by `sqrtB`, `w₀` by `logB`; `n76_r_VB`: `V`
with `Li₂(−e^w) = Li₂(e^{i(π − iw)})` by `li2eC`; `n76_r_V2B`: `V″ = −1 − e^w/(1 + e^w)`), and
checked by adaptive bisection in `s` and in `a` (`n76_r_bis`, `n76_r_aOK`); `n76_r_aOK_spec`:
a successful check gives `n76_r_good a` on the whole interval of `a`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N51 MockTheta.N53 QSeries.Ball QSeries.Ball.CBall

/-! ### The objects -/

/-- The direction of the line, `(−589 + 300i)/661`. -/
def n76_r_d : ℂ := (-589 + 300 * I) / 661

/-- The saddle `w₀(a) = log W₀(a)`. -/
def n76_r_w0 (a : ℝ) : ℂ := Complex.log (n76_h_W1 a)

/-- `D(w) = V(w) − V(w₀)`. -/
def n76_r_D (a : ℝ) (w : ℂ) : ℂ := n51_gV a w - n51_gV a (n76_r_w0 a)

/-- `V″(w) = −1 − e^w/(1 + e^w)`. -/
def n76_r_V2 (w : ℂ) : ℂ := -1 - cexp w / (1 + cexp w)

/-- The corner point of the left ray, `−2.1 + 1.2i`. -/
def n76_r_PL : ℂ := (-21 : ℂ) / 10 + I * ((6 : ℂ) / 5)

/-- The corner point of the right ray, `1.4 − i`. -/
def n76_r_PR : ℂ := (7 : ℂ) / 5 + -(I * 1)

/-- What the certificate checks at one `a` (see the module docstring). -/
def n76_r_good (a : ℝ) : Prop :=
  (-0.55 ≤ (n76_r_w0 a).re ∧ (n76_r_w0 a).re ≤ -0.4 ∧ -0.1 ≤ (n76_r_w0 a).im ∧
    (n76_r_w0 a).im ≤ 0.3) ∧
  (∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 →
    1 / 10 ≤ (n76_r_d ^ 2 * n76_r_V2 (n76_r_w0 a + σ * n76_r_d)).im ∧
    (n76_r_d ^ 2 * n76_r_V2 (n76_r_w0 a + σ * n76_r_d)).re ≤ 0) ∧
  (∀ s : ℝ, 1 ≤ s → s ≤ 2.65 → s / 20 ≤ (n76_r_D a (n76_r_w0 a + s * n76_r_d)).im ∧
    (n76_r_D a (n76_r_w0 a + s * n76_r_d)).re ≤ 0) ∧
  (∀ s : ℝ, 1 ≤ s → s ≤ 2.9 → s / 20 ≤ (n76_r_D a (n76_r_w0 a + s * -n76_r_d)).im ∧
    (n76_r_D a (n76_r_w0 a + s * -n76_r_d)).re ≤ 0) ∧
  (‖n76_r_PL - n76_r_w0 a‖ / 20 ≤ (n76_r_D a n76_r_PL).im ∧ (n76_r_D a n76_r_PL).re ≤ 0) ∧
  (‖n76_r_PR - n76_r_w0 a‖ / 20 ≤ (n76_r_D a n76_r_PR).im ∧ (n76_r_D a n76_r_PR).re ≤ 0)

/-! ### Small facts on balls -/

lemma n76_r_re_bounds {w : ℂ} {x : CBall} (hw : Mem w x) :
    ((x.re - x.rad : ℤ) : ℝ) / S ≤ w.re ∧ w.re ≤ ((x.re + x.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at hw
  have h := (Complex.abs_re_le_norm (w - x.c)).trans hw
  rw [sub_re, abs_le] at h
  simp only [c] at h
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [h.1, h.2]

/-- The ball of an exact point `(re + im·i)/S` has it as a member. -/
lemma n76_r_mem_ptc (re im : ℤ) : Mem ((re : ℂ) / S + I * ((im : ℂ) / S)) (ptB re im) := by
  have : (ptB re im).c = (re : ℂ) / S + I * ((im : ℂ) / S) := by
    apply Complex.ext <;> simp [ptB, c]
  rw [← this]; exact mem_ptB re im

/-- A ball of `d`. -/
def n76_r_dB : CBall := divInt (ptB (-589 * S) (300 * S)) 661

lemma n76_r_mem_d : Mem n76_r_d n76_r_dB := by
  unfold n76_r_dB
  have h := mem_divInt (n76_r_mem_ptc (-589 * S) (300 * S)) (d := 661) (by norm_num)
  have hS : (S : ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  convert h using 1
  rw [n76_r_d]; push_cast; field_simp

/-- A ball of `2π`. -/
def n76_r_twoPiB : CBall := add piB piB

lemma n76_r_mem_twoPi : Mem (2 * (π : ℂ)) n76_r_twoPiB := by
  have := mem_add mem_pi mem_pi
  rw [two_mul]; exact this

/-- A ball of `4`. -/
def n76_r_fourB : CBall := ptB (4 * S) 0

lemma n76_r_mem_four : Mem (4 : ℂ) n76_r_fourB := by
  unfold n76_r_fourB
  have h := n76_r_mem_ptc (4 * S) 0
  have hS : (S : ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  convert h using 1
  push_cast; field_simp; ring

lemma n76_r_mem_PL : Mem n76_r_PL (add (ofRat (-21) 10) (mulI (ofRat 6 5))) := by
  have h := mem_add (mem_ofRat (-21) (q := 10) (by norm_num))
    (mem_mulI (mem_ofRat 6 (q := 5) (by norm_num)))
  convert h using 1
  rw [n76_r_PL]; push_cast; ring

lemma n76_r_mem_PR : Mem n76_r_PR (add (ofRat 7 5) (neg (mulI one))) := by
  have h := mem_add (mem_ofRat 7 (q := 5) (by norm_num)) (mem_neg (mem_mulI mem_one))
  convert h using 1
  rw [n76_r_PR]; push_cast; ring

/-! ### `w₀` on an interval of `a` -/

/-- The ball of `W₀` from the ball `Q` of `1 + 4e^{−2πia}`. -/
def n76_r_WB (Q : CBall) : Option CBall :=
  (sqrtB Q (sqrtNewton Q.re Q.im 8 (2 * S, 0))).map fun Sb ↦ divInt (add (neg one) Sb) 2

/-- The ball of `w₀ = log W₀` from the ball of `W₀`. -/
def n76_r_LB (Wb : CBall) : Option CBall := logB Wb (logNewton Wb 6 (-S / 2, 0))

/-- The ball of `w₀(a)` for `x₀ ≤ a·S ≤ x₁`. -/
def n76_r_w0B (x0 x1 : ℤ) : Option CBall :=
  (expC (neg (mulI (mul n76_r_twoPiB (realB x0 x1))))).bind fun E ↦
    (n76_r_WB (add one (mul n76_r_fourB E))).bind n76_r_LB

lemma n76_r_mem_w0B {x0 x1 : ℤ} {a : ℝ} (h0 : (x0 : ℝ) ≤ a * S) (h1 : a * S ≤ x1) {B : CBall}
    (h : n76_r_w0B x0 x1 = some B) : Mem (n76_r_w0 a) B := by
  unfold n76_r_w0B at h
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Wb, hW, h⟩ := Option.bind_eq_some_iff.1 h
  unfold n76_r_WB at hW
  obtain ⟨Sb, hS, rfl⟩ := Option.map_eq_some_iff.1 hW
  have hA := mem_realB h0 h1
  have hEm := mem_expC (mem_neg (mem_mulI (mem_mul n76_r_mem_twoPi hA))) hE
  have hQ := mem_add mem_one (mem_mul n76_r_mem_four hEm)
  have hSq := mem_sqrtB hQ hS
  have hWm := mem_divInt (mem_add (mem_neg mem_one) hSq) (d := 2) (by norm_num)
  have e : n76_h_W1 a = (-1 + (1 + 4 * cexp (-(I * (2 * π * a)))) ^ (1 / 2 : ℂ)) /
      ((2 : ℤ) : ℂ) := by
    rw [n76_h_W1]; push_cast; ring_nf
  rw [← e] at hWm
  exact (mem_logB hWm h).1

/-! ### `V` and `V″` on balls -/

/-- `V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` on balls `A ∋ a`, `wB ∋ w` (`40` terms). -/
def n76_r_VB (A wB : CBall) : Option CBall :=
  (li2eC (add piB (neg (mulI wB))) 40).map fun L ↦
    add (add (neg (divInt (mul wB wB) 2)) (neg (mul (mulI (mul n76_r_twoPiB (add A (neg one))))
      wB))) L

/-- The ball lies in the strip `|Im w| < 3`. -/
def n76_r_strip (x : CBall) : Bool := decide (-3 * S < x.im - x.rad ∧ x.im + x.rad < 3 * S)

lemma n76_r_strip_spec {w : ℂ} {x : CBall} (hw : Mem w x) (h : n76_r_strip x = true) :
    -π < w.im ∧ w.im < π := by
  simp only [n76_r_strip, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := im_bounds_of_mem hw
  have hS := S_pos
  have hpi := Real.pi_gt_three
  have a1 : (-3 : ℝ) < ((x.im - x.rad : ℤ) : ℝ) / S := by
    rw [lt_div_iff₀ hS]; have : ((-3 * S : ℤ) : ℝ) < ((x.im - x.rad : ℤ) : ℝ) := by
      exact_mod_cast h.1
    push_cast at this ⊢; linarith
  have a2 : ((x.im + x.rad : ℤ) : ℝ) / S < 3 := by
    rw [div_lt_iff₀ hS]; have : ((x.im + x.rad : ℤ) : ℝ) < ((3 * S : ℤ) : ℝ) := by
      exact_mod_cast h.2
    push_cast at this ⊢; linarith
  constructor <;> linarith

lemma n76_r_neg_exp (w : ℂ) : -cexp w = cexp (I * ((π : ℂ) + -(I * w))) := by
  have h1 : I * -(I * w) = w := by rw [mul_neg, ← mul_assoc, I_mul_I]; ring
  have : I * ((π : ℂ) + -(I * w)) = w + π * I := by rw [mul_add, h1]; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n76_r_mem_VB {a : ℝ} {w : ℂ} {A wB y : CBall} (ha : Mem (a : ℂ) A) (hw : Mem w wB)
    (hs : -π < w.im ∧ w.im < π) (h : n76_r_VB A wB = some y) : Mem (n51_gV a w) y := by
  unfold n76_r_VB at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hu := mem_add mem_pi (mem_neg (mem_mulI hw))
  have hre0 : 0 < ((π : ℂ) + -(I * w)).re := by simp; linarith [hs.1]
  have hre1 : ((π : ℂ) + -(I * w)).re < 2 * π := by simp; linarith [hs.2]
  have hLi : Mem (Li2c (cexp (I * ((π : ℂ) + -(I * w))))) L := by
    rw [n76_gd_Li2c_exp_eq hre0 hre1]; exact mem_li2eC hu hL
  rw [← n76_r_neg_exp] at hLi
  have hm := mem_add (mem_add (mem_neg (mem_divInt (mem_mul hw hw) (d := 2) (by norm_num)))
    (mem_neg (mem_mul (mem_mulI (mem_mul n76_r_mem_twoPi (mem_add ha (mem_neg mem_one)))) hw)))
    hLi
  convert hm using 1
  rw [n51_gV]; push_cast; ring

/-- `V″ = −1 − e^w(1 + e^w)⁻¹` on a ball. -/
def n76_r_V2B (wB : CBall) : Option CBall :=
  (expC wB).bind fun E ↦ (invB (add one E)).map fun iv ↦ add (neg one) (neg (mul E iv))

lemma n76_r_mem_V2B {w : ℂ} {wB y : CBall} (hw : Mem w wB) (h : n76_r_V2B wB = some y) :
    Mem (n76_r_V2 w) y := by
  unfold n76_r_V2B at h
  obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨iv, hiv, rfl⟩ := Option.map_eq_some_iff.1 h
  have hEm := mem_expC hw hE
  obtain ⟨hinv, -⟩ := mem_invB (mem_add mem_one hEm) hiv
  have := mem_add (mem_neg mem_one) (mem_neg (mem_mul hEm hinv))
  convert this using 1
  rw [n76_r_V2]; ring

/-! ### Adaptive bisection -/

/-- Bisection of `[s₀, s₁]` (scaled by `S`) to depth `n` with the leaf check `leaf`. -/
def n76_r_bis (leaf : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → Bool
  | 0, s0, s1 => leaf s0 s1
  | n + 1, s0, s1 => leaf s0 s1 ||
      (n76_r_bis leaf n s0 ((s0 + s1) / 2) && n76_r_bis leaf n ((s0 + s1) / 2) s1)

theorem n76_r_bis_spec {leaf : ℤ → ℤ → Bool} {P : ℝ → Prop}
    (hleaf : ∀ s0 s1, leaf s0 s1 = true → ∀ s : ℝ, (s0 : ℝ) ≤ s * S → s * S ≤ s1 → P s) :
    ∀ (n : ℕ) {s0 s1 : ℤ}, n76_r_bis leaf n s0 s1 = true →
      ∀ s : ℝ, (s0 : ℝ) ≤ s * S → s * S ≤ s1 → P s
  | 0, _, _, h, s, h0, h1 => hleaf _ _ h s h0 h1
  | n + 1, s0, s1, h, s, h0, h1 => by
    simp only [n76_r_bis, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · exact hleaf _ _ h s h0 h1
    · rcases le_total (s * S) (((s0 + s1) / 2 : ℤ) : ℝ) with hm | hm
      · exact n76_r_bis_spec hleaf n ha s h0 hm
      · exact n76_r_bis_spec hleaf n hb s hm h1

/-! ### The leaf checks -/

/-- A ball of `d²`. -/
def n76_r_ddB : CBall := mul n76_r_dB n76_r_dB

/-- The core on `σ ∈ [s₀, s₁]`: `Im(d²V″) ≥ 1/10`, `Re(d²V″) ≤ 0`. -/
def n76_r_coreLeaf (B0 : CBall) (s0 s1 : ℤ) : Bool :=
  (n76_r_V2B (add B0 (mul (realB s0 s1) n76_r_dB))).elim false fun v ↦
    (fun q : CBall ↦ decide (S ≤ 10 * (q.im - q.rad) ∧ q.re + q.rad ≤ 0)) (mul n76_r_ddB v)

/-- The check of `D` on a ball: `Im D ≥ t/(20S)`, `Re D ≤ 0`. -/
def n76_r_Dok (D : CBall) (t : ℤ) : Bool := decide (t ≤ 20 * (D.im - D.rad) ∧ D.re + D.rad ≤ 0)

lemma n76_r_Dok_spec {z : ℂ} {D : CBall} (hz : Mem z D) {t : ℤ} (h : n76_r_Dok D t = true) :
    (t : ℝ) / S / 20 ≤ z.im ∧ z.re ≤ 0 := by
  simp only [n76_r_Dok, decide_eq_true_eq] at h
  have hS := S_pos
  obtain ⟨h1, -⟩ := im_bounds_of_mem hz
  obtain ⟨-, h2⟩ := n76_r_re_bounds hz
  constructor
  · refine le_trans ?_ h1
    have : (t : ℝ) ≤ 20 * ((D.im - D.rad : ℤ) : ℝ) := by exact_mod_cast h.1
    rw [div_div, div_le_div_iff₀ (by positivity) hS]; nlinarith
  · refine h2.trans ?_
    have : ((D.re + D.rad : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.2
    exact div_nonpos_of_nonpos_of_nonneg this hS.le

/-- The line on `s ∈ [s₀, s₁]`, direction `e` (`d` or `−d`). -/
def n76_r_lineLeaf (A B0 VB0 e : CBall) (s0 s1 : ℤ) : Bool :=
  n76_r_strip (add B0 (mul (realB s0 s1) e)) &&
    (n76_r_VB A (add B0 (mul (realB s0 s1) e))).elim false fun v ↦ n76_r_Dok (add v (neg VB0)) s1

/-- A corner point `P`: `Im D ≥ |P − w₀|/20`, `Re D ≤ 0`. -/
def n76_r_ptLeaf (A B0 VB0 P : CBall) : Bool :=
  n76_r_strip P && (n76_r_VB A P).elim false fun v ↦
    n76_r_Dok (add v (neg VB0)) (nab (add P (neg B0)).re + nab (add P (neg B0)).im +
      (add P (neg B0)).rad)

/-- The rectangle of `w₀`. -/
def n76_r_geo (B0 : CBall) : Bool :=
  decide (-55 * S ≤ 100 * (B0.re - B0.rad) ∧ 100 * (B0.re + B0.rad) ≤ -40 * S ∧
    -10 * S ≤ 100 * (B0.im - B0.rad) ∧ 100 * (B0.im + B0.rad) ≤ 30 * S)

/-- The checks of one box of `a`, given the balls `A ∋ a`, `B0 ∋ w₀`, `VB0 ∋ V(w₀)`. -/
def n76_r_box3 (A B0 VB0 : CBall) (nC nL : ℕ) : Bool :=
  n76_r_bis (n76_r_coreLeaf B0) nC (-S) S &&
  n76_r_bis (n76_r_lineLeaf A B0 VB0 n76_r_dB) nL S (53 * S / 20 + 1) &&
  n76_r_bis (n76_r_lineLeaf A B0 VB0 (neg n76_r_dB)) nL S (58 * S / 20 + 1) &&
  n76_r_ptLeaf A B0 VB0 (add (ofRat (-21) 10) (mulI (ofRat 6 5))) &&
  n76_r_ptLeaf A B0 VB0 (add (ofRat 7 5) (neg (mulI one)))

/-- The checks of one box of `a`, given `A ∋ a` and `B0 ∋ w₀` (first a cheap test that the
radius of `B0` is at most `0.06`, so that too wide boxes fail fast). -/
def n76_r_box2 (A B0 : CBall) (nC nL : ℕ) : Bool :=
  decide (100 * B0.rad ≤ 6 * S) && n76_r_geo B0 && n76_r_strip B0 &&
    (n76_r_VB A B0).elim false fun VB0 ↦ n76_r_box3 A B0 VB0 nC nL

/-- The checks of the box `x₀ ≤ a·S ≤ x₁`. -/
def n76_r_box (nC nL : ℕ) (x0 x1 : ℤ) : Bool :=
  (n76_r_w0B x0 x1).elim false fun B0 ↦ n76_r_box2 (realB x0 x1) B0 nC nL

/-- Bisection in `a`. -/
def n76_r_aOK (nC nL : ℕ) (n : ℕ) (x0 x1 : ℤ) : Bool := n76_r_bis (n76_r_box nC nL) n x0 x1

/-! ### Soundness -/

lemma n76_r_elim_some {α : Type} {o : Option α} {f : α → Bool} (h : o.elim false f = true) :
    ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => simp at h
  | some x => exact ⟨x, rfl, h⟩

lemma n76_r_mem_line {a s : ℝ} {B0 e : CBall} {s0 s1 : ℤ} {E : ℂ} (hB : Mem (n76_r_w0 a) B0)
    (he : Mem E e) (h0 : (s0 : ℝ) ≤ s * S) (h1 : s * S ≤ s1) :
    Mem (n76_r_w0 a + s * E) (add B0 (mul (realB s0 s1) e)) :=
  mem_add hB (mem_mul (mem_realB h0 h1) he)

lemma n76_r_aux_div {s T u : ℝ} (hT : 0 < T) (h : s * T ≤ u) : s / 20 ≤ u / T / 20 := by
  rw [div_le_div_iff_of_pos_right (by norm_num), le_div_iff₀ hT]; exact h

lemma n76_r_aux_ge {s T : ℝ} (hT : 0 < T) (h : 1 ≤ s) : T ≤ s * T := by nlinarith

lemma n76_r_aux_neg {s T : ℝ} (hT : 0 < T) (h : -1 ≤ s) : -T ≤ s * T := by nlinarith

lemma n76_r_aux_le {s T c : ℝ} (hT : 0 < T) (h : s ≤ c) : s * T ≤ c * T := by nlinarith

lemma n76_r_aux_lo {x m T c : ℝ} (hT : 0 < T) (h1 : m / T ≤ x) (h2 : c * T ≤ 100 * m) :
    c / 100 ≤ x := by
  refine le_trans ?_ h1
  rw [le_div_iff₀ hT]; linarith

lemma n76_r_aux_hi {x m T c : ℝ} (hT : 0 < T) (h1 : x ≤ m / T) (h2 : 100 * m ≤ c * T) :
    x ≤ c / 100 := by
  refine h1.trans ?_
  rw [div_le_iff₀ hT]; linarith

theorem n76_r_box_spec {nC nL : ℕ} {x0 x1 : ℤ} (h : n76_r_box nC nL x0 x1 = true) {a : ℝ}
    (h0 : (x0 : ℝ) ≤ a * S) (h1 : a * S ≤ x1) : n76_r_good a := by
  have hS := S_pos
  obtain ⟨B0, hB0, h⟩ := n76_r_elim_some h
  have hB := n76_r_mem_w0B h0 h1 hB0
  have hA := mem_realB h0 h1
  unfold n76_r_box2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hgeo⟩, hst⟩, h⟩ := h
  obtain ⟨VB0, hV0, h⟩ := n76_r_elim_some h
  have hVm := n76_r_mem_VB hA hB (n76_r_strip_spec hB hst) hV0
  unfold n76_r_box3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hl⟩, hr⟩, hpl⟩, hpr⟩ := h
  -- the rectangle
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [n76_r_geo, decide_eq_true_eq] at hgeo
    obtain ⟨g1, g2, g3, g4⟩ := hgeo
    obtain ⟨r1, r2⟩ := n76_r_re_bounds hB
    obtain ⟨i1, i2⟩ := im_bounds_of_mem hB
    have k1 : ((-55 * S : ℤ) : ℝ) ≤ ((100 * (B0.re - B0.rad) : ℤ) : ℝ) := by exact_mod_cast g1
    have k2 : ((100 * (B0.re + B0.rad) : ℤ) : ℝ) ≤ ((-40 * S : ℤ) : ℝ) := by exact_mod_cast g2
    have k3 : ((-10 * S : ℤ) : ℝ) ≤ ((100 * (B0.im - B0.rad) : ℤ) : ℝ) := by exact_mod_cast g3
    have k4 : ((100 * (B0.im + B0.rad) : ℤ) : ℝ) ≤ ((30 * S : ℤ) : ℝ) := by exact_mod_cast g4
    have e1 := n76_r_aux_lo (c := -55) hS r1 (by push_cast at k1 ⊢; linarith)
    have e2 := n76_r_aux_hi (c := -40) hS r2 (by push_cast at k2 ⊢; linarith)
    have e3 := n76_r_aux_lo (c := -10) hS i1 (by push_cast at k3 ⊢; linarith)
    have e4 := n76_r_aux_hi (c := 30) hS i2 (by push_cast at k4 ⊢; linarith)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at e1 e2 e3 e4 ⊢ <;> linarith
  -- the core
  · intro σ hσ0 hσ1
    have hP := n76_r_bis_spec (P := fun σ : ℝ ↦ 1 / 10 ≤
        (n76_r_d ^ 2 * n76_r_V2 (n76_r_w0 a + σ * n76_r_d)).im ∧
        (n76_r_d ^ 2 * n76_r_V2 (n76_r_w0 a + σ * n76_r_d)).re ≤ 0) ?_ nC hc σ
      (by push_cast; exact n76_r_aux_neg hS hσ0)
      (by simpa using n76_r_aux_le hS hσ1)
    · exact hP
    intro s0 s1 hleaf s hs0 hs1
    obtain ⟨v, hv, hq⟩ := n76_r_elim_some hleaf
    have hvm := n76_r_mem_V2B (n76_r_mem_line hB n76_r_mem_d hs0 hs1) hv
    have hdd : Mem (n76_r_d * n76_r_d) n76_r_ddB := mem_mul n76_r_mem_d n76_r_mem_d
    have hq' := mem_mul hdd hvm
    simp only [decide_eq_true_eq] at hq
    obtain ⟨i1, -⟩ := im_bounds_of_mem hq'
    obtain ⟨-, r2⟩ := n76_r_re_bounds hq'
    rw [← pow_two] at i1 r2
    constructor
    · refine le_trans ?_ i1
      have : ((S : ℤ) : ℝ) ≤ ((10 * ((n76_r_ddB.mul v).im - (n76_r_ddB.mul v).rad) : ℤ) : ℝ) := by
        exact_mod_cast hq.1
      push_cast at this ⊢
      rw [le_div_iff₀ hS]; linarith
    · refine r2.trans ?_
      have : (((n76_r_ddB.mul v).re + (n76_r_ddB.mul v).rad : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast hq.2
      exact div_nonpos_of_nonpos_of_nonneg this hS.le
  -- the two line pieces
  · intro s hs0 hs1
    refine n76_r_bis_spec (P := fun s : ℝ ↦ 1 ≤ s → s / 20 ≤
        (n76_r_D a (n76_r_w0 a + s * n76_r_d)).im ∧
        (n76_r_D a (n76_r_w0 a + s * n76_r_d)).re ≤ 0) ?_ nL hl s
      (n76_r_aux_ge hS hs0) ?_ hs0
    · intro s0 s1 hleaf s hs0 hs1 hs
      simp only [n76_r_lineLeaf, Bool.and_eq_true] at hleaf
      obtain ⟨hst, hleaf⟩ := hleaf
      obtain ⟨v, hv, hD⟩ := n76_r_elim_some hleaf
      have hw := n76_r_mem_line hB n76_r_mem_d hs0 hs1
      have hvm := n76_r_mem_VB hA hw (n76_r_strip_spec hw hst) hv
      have := n76_r_Dok_spec (mem_add hvm (mem_neg hVm)) hD
      rw [← sub_eq_add_neg] at this
      exact ⟨le_trans (n76_r_aux_div hS hs1) this.1, this.2⟩
    · have k : (53 * S / 20 : ℝ) < ((53 * S / 20 + 1 : ℤ) : ℝ) := by
        have := (fdiv_bounds (53 * S) 20 (by norm_num)).2
        push_cast at this ⊢; linarith
      have := n76_r_aux_le hS hs1
      linarith
  · intro s hs0 hs1
    refine n76_r_bis_spec (P := fun s : ℝ ↦ 1 ≤ s → s / 20 ≤
        (n76_r_D a (n76_r_w0 a + s * -n76_r_d)).im ∧
        (n76_r_D a (n76_r_w0 a + s * -n76_r_d)).re ≤ 0) ?_ nL hr s
      (n76_r_aux_ge hS hs0) ?_ hs0
    · intro s0 s1 hleaf s hs0 hs1 hs
      simp only [n76_r_lineLeaf, Bool.and_eq_true] at hleaf
      obtain ⟨hst, hleaf⟩ := hleaf
      obtain ⟨v, hv, hD⟩ := n76_r_elim_some hleaf
      have hw := n76_r_mem_line hB (mem_neg n76_r_mem_d) hs0 hs1
      have hvm := n76_r_mem_VB hA hw (n76_r_strip_spec hw hst) hv
      have := n76_r_Dok_spec (mem_add hvm (mem_neg hVm)) hD
      rw [← sub_eq_add_neg] at this
      exact ⟨le_trans (n76_r_aux_div hS hs1) this.1, this.2⟩
    · have k : (58 * S / 20 : ℝ) < ((58 * S / 20 + 1 : ℤ) : ℝ) := by
        have := (fdiv_bounds (58 * S) 20 (by norm_num)).2
        push_cast at this ⊢; linarith
      have := n76_r_aux_le hS hs1
      linarith
  -- the two corner points
  · simp only [n76_r_ptLeaf, Bool.and_eq_true] at hpl
    obtain ⟨hst, hpl⟩ := hpl
    obtain ⟨v, hv, hD⟩ := n76_r_elim_some hpl
    have hvm := n76_r_mem_VB hA n76_r_mem_PL (n76_r_strip_spec n76_r_mem_PL hst) hv
    have := n76_r_Dok_spec (mem_add hvm (mem_neg hVm)) hD
    rw [← sub_eq_add_neg] at this
    refine ⟨le_trans ?_ this.1, this.2⟩
    have hd := absLe_spec (mem_add n76_r_mem_PL (mem_neg hB)) (q := nab (add (add (ofRat (-21) 10)
      (mulI (ofRat 6 5))) (neg B0)).re + nab (add (add (ofRat (-21) 10)
      (mulI (ofRat 6 5))) (neg B0)).im + (add (add (ofRat (-21) 10)
      (mulI (ofRat 6 5))) (neg B0)).rad) (by unfold absLe; exact decide_eq_true le_rfl)
    rw [← sub_eq_add_neg] at hd
    linarith
  · simp only [n76_r_ptLeaf, Bool.and_eq_true] at hpr
    obtain ⟨hst, hpr⟩ := hpr
    obtain ⟨v, hv, hD⟩ := n76_r_elim_some hpr
    have hvm := n76_r_mem_VB hA n76_r_mem_PR (n76_r_strip_spec n76_r_mem_PR hst) hv
    have := n76_r_Dok_spec (mem_add hvm (mem_neg hVm)) hD
    rw [← sub_eq_add_neg] at this
    refine ⟨le_trans ?_ this.1, this.2⟩
    have hd := absLe_spec (mem_add n76_r_mem_PR (mem_neg hB)) (q := nab (add (add (ofRat 7 5)
      (neg (mulI one))) (neg B0)).re + nab (add (add (ofRat 7 5)
      (neg (mulI one))) (neg B0)).im + (add (add (ofRat 7 5)
      (neg (mulI one))) (neg B0)).rad) (by unfold absLe; exact decide_eq_true le_rfl)
    rw [← sub_eq_add_neg] at hd
    linarith

theorem n76_r_aOK_spec {nC nL n : ℕ} {x0 x1 : ℤ} (h : n76_r_aOK nC nL n x0 x1 = true) {a : ℝ}
    (h0 : (x0 : ℝ) ≤ a * S) (h1 : a * S ≤ x1) : n76_r_good a :=
  n76_r_bis_spec (P := n76_r_good) (fun _ _ hb _ ha0 ha1 ↦ n76_r_box_spec hb ha0 ha1) n h a h0 h1

end MockTheta.N76
