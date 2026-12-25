module

public import MockTheta.MinusMorseX
public import MockTheta.LemmaP240Check
import Mathlib.Tactic

/-!
# v212: a certified lower bound for `Re f″(û₀ + y)/f″(û₀)` on `|y| ≤ 0.86`

With `u = 1 − e^{i(π/3 + y)}`, `f″(û₀ + y) = ½ + 1/(2u)` (`F2`) and
`Re(f″(û₀ + y)/f″(û₀)) = ½ + Re(2f″(û₀)u)/(3|u|²)`, so `Re(f″(û₀ + y)/f″(û₀)) ≥ m` follows from
`Re(2f″(û₀)u − (3m − 3/2)|u|²) ≥ 0`, a condition without division, checked in ball arithmetic.
For the radii `ρ_j = 0.86·j/40` the thresholds `m_j` (`mt j`, in thousandths) are certified by a
quadtree of squares covering `[−1, 1]²` (`treeOK`): a square either misses every disc `|y| ≤ ρ_j`
or carries the condition at the threshold of the smallest disc it meets.
-/

@[expose] public section

open Complex

namespace MockTheta.Ball.MY

open B V211

local notation "conj" => starRingEnd ℂ

/-! ### The algebraic reduction -/

lemma F2_zero_re : (F2 0).re = 3 / 4 := by rw [F2_zero]; simp

lemma F2_zero_mul_conj : F2 0 * conj (F2 0) = 3 / 4 := by
  rw [mul_conj, Complex.normSq_eq_norm_sq, norm_F2_zero, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast; norm_num

lemma ratio_eq {u : ℂ} (hu : u ≠ 0) :
    (1 / 2 + 1 / (2 * u)) / F2 0 =
      2 / 3 * conj (F2 0) + conj (2 * F2 0 * u) / ((3 * Complex.normSq u : ℝ) : ℂ) := by
  have hF0 : F2 0 ≠ 0 := by rw [← cc_sq]; exact pow_ne_zero 2 cc_ne
  have hn : (Complex.normSq u : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hu).ne'
  have hm := F2_zero_mul_conj
  have hu' : u * conj u = (Complex.normSq u : ℂ) := mul_conj u
  rw [div_eq_iff hF0, map_mul, map_mul, map_ofNat]
  push_cast
  field_simp
  linear_combination (-4 * u * (Complex.normSq u : ℂ) - 4 * u * conj u) * hm - 3 * hu'

/-- `Re(2f″(û₀)u − (3m − 3/2)|u|²) ≥ 0` gives `Re((½ + 1/(2u))/f″(û₀)) ≥ m`. -/
lemma ratio_ge {u : ℂ} (hu : u ≠ 0) {m : ℝ}
    (hG : 0 ≤ (2 * F2 0 * u + -(((3 * m - 3 / 2 : ℝ) : ℂ) * (u * conj u))).re) :
    m ≤ ((1 / 2 + 1 / (2 * u)) / F2 0).re := by
  have hn := Complex.normSq_pos.2 hu
  have h1 : (2 / 3 * conj (F2 0)).re = 1 / 2 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, conj_re,
      F2_zero_re]
    norm_num
  rw [ratio_eq hu, add_re, Complex.div_ofReal_re, conj_re, h1]
  rw [mul_conj, add_re, neg_re, ← ofReal_mul, ofReal_re] at hG
  rw [← sub_nonneg]
  have e2 : 1 / 2 + (2 * F2 0 * u).re / (3 * Complex.normSq u) - m =
      ((2 * F2 0 * u).re - (3 * m - 3 / 2) * Complex.normSq u) / (3 * Complex.normSq u) := by
    field_simp; ring
  rw [e2]
  exact div_nonneg (by linarith) (by positivity)

/-! ### Constants as balls -/

/-- `⌊(√3/2)·S⌋`. -/
def h3 : ℤ := 15975348984942515101

/-- `√3/2` as a ball. -/
def h3B : B := ⟨h3, 0, 1⟩

lemma mem_h3 : Mem (((√3 / 2 : ℝ)) : ℂ) h3B := by
  have hS := S_pos
  unfold Mem
  have e : ((√3 / 2 : ℝ) : ℂ) - h3B.c = ((√3 / 2 - h3 / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [h3B, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : (2 * h3 / S : ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num [h3, S]) (by norm_num)]; norm_num [h3, S]
  have h2 : √3 ≤ 2 * (h3 + 1) / S := by
    rw [Real.sqrt_le_left (by norm_num [h3, S])]; norm_num [h3, S]
  simp only [h3B, Int.cast_one]
  have e1 : (2 * h3 / S : ℝ) = 2 * (h3 / S) := by ring
  have e2 : (2 * (h3 + 1) / S : ℝ) = 2 * (h3 / S) + 2 * (1 / S) := by ring
  constructor <;> linarith

/-- `2f″(û₀) = 3/2 + i√3/2` as a ball. -/
def F2B : B := add ⟨3 * S / 2, 0, 0⟩ (mulI h3B)

lemma mem_F2B : Mem (2 * F2 0) F2B := by
  have h1 : Mem (3 / 2) (⟨3 * S / 2, 0, 0⟩ : B) := by
    unfold Mem
    have : (⟨3 * S / 2, 0, 0⟩ : B).c = 3 / 2 := by apply Complex.ext <;> norm_num [c, S]
    rw [this, sub_self, norm_zero]; simp
  have e : 2 * F2 0 = 3 / 2 + I * ((√3 / 2 : ℝ) : ℂ) := by rw [F2_zero]; push_cast; ring
  rw [e]
  exact mem_add h1 (mem_mulI mem_h3)

/-- `û₀ = π/3` as a ball. -/
def w0B : B := divInt piB 3

lemma mem_w0 : Mem w0 w0B := by
  have h := mem_divInt mem_pi (d := 3) (by norm_num)
  rw [w0]; push_cast at h ⊢; exact h

/-- `3m − 3/2` for `m = p/1000`. -/
def cB (p : ℤ) : B := ofRat (6 * p - 3000) 2000

lemma mem_cB (p : ℤ) : Mem (((3 * (p / 1000 : ℝ) - 3 / 2 : ℝ)) : ℂ) (cB p) := by
  have h := mem_ofRat (6 * p - 3000) (q := 2000) (by norm_num)
  rw [cB]; convert h using 1; push_cast; ring

/-! ### The check at a ball -/

/-- The ball of `2f″(û₀)u − (3m − 3/2)u ū`, `u = 1 − e^{i(û₀ + y)}`, `y` in `yB`. -/
def gB (yB : B) (p : ℤ) : Option B :=
  (expB8 (mulI (add w0B yB))).map fun E ↦
    add (mul F2B (add one (neg E)))
      (neg (mul (cB p) (mul (add one (neg E)) (conjB (add one (neg E))))))

/-- Its real part is `≥ 0`. -/
def gOK (yB : B) (p : ℤ) : Bool :=
  match gB yB p with
  | some G => decide (G.rad ≤ G.re)
  | none => false

lemma gOK_spec {y : ℂ} {yB : B} (hy : Mem y yB) (hy1 : ‖y‖ < 1) {p : ℤ}
    (h : gOK yB p = true) : (p : ℝ) / 1000 ≤ (F2 y / F2 0).re := by
  unfold gOK gB at h
  rcases hE : expB8 (mulI (add w0B yB)) with _ | E
  · rw [hE] at h; simp at h
  rw [hE] at h
  simp only [Option.map_some, decide_eq_true_eq] at h
  have mE := mem_expB8 (mem_mulI (mem_add mem_w0 hy)) hE
  have mu : Mem (1 - cexp (I * (w0 + y))) (add one (neg E)) := by
    rw [sub_eq_add_neg]; exact mem_add mem_one (mem_neg mE)
  have mG := mem_add (mem_mul mem_F2B mu)
    (mem_neg (mem_mul (mem_cB p) (mem_mul mu (mem_conj mu))))
  set G := add (mul F2B (add one (neg E)))
    (neg (mul (cB p) (mul (add one (neg E)) (conjB (add one (neg E))))))
  have hre := (re_im_of_mem mG).1
  have hS := S_pos
  have hG : (G.rad : ℝ) / S ≤ (G.re : ℝ) / S := by
    gcongr
  have h0 := (abs_le.1 hre).1
  have hu := one_sub_ne hy1
  exact ratio_ge hu (by linarith)

/-! ### Squares and the quadtree -/

/-- The thresholds `m_j`, in thousandths, for `ρ_j = 0.86·j/40`. -/
def mT : List ℤ :=
  [927, 915, 903, 891, 880, 868, 857, 846, 834, 823, 812, 801, 790, 779, 767, 756, 744, 733, 721,
    708, 696, 683, 670, 656, 641, 626, 609, 592, 573, 553, 530, 506, 479, 448, 414, 374, 328, 273,
    208, 128]

/-- `m_j`. -/
def mt (j : ℕ) : ℤ := mT.getD (j - 1) 0

/-- The disc `|y| ≤ ρ_j` misses the points at squared distance `> d2/S²`. -/
def far (j : ℕ) (d2 : ℤ) : Bool := decide ((43 * (j : ℤ)) ^ 2 * S ^ 2 < 2000 ^ 2 * d2)

/-- The check on the square `[x₀, x₁] × [y₀, y₁]` (scaled by `S`). -/
def cellOK (x0 x1 y0 y1 : ℤ) : Bool :=
  (List.range 40).all (fun i ↦ far (i + 1) (max 0 (max x0 (-x1)) ^ 2 + max 0 (max y0 (-y1)) ^ 2))
  || (rectOK x0 x1 y0 y1 (max (x1 - x0) (y1 - y0) * 7072 / 10000 + 2) &&
    gOK (rectB x0 x1 y0 y1 (max (x1 - x0) (y1 - y0) * 7072 / 10000 + 2))
      (mt (((List.range 40).filter fun i ↦
        far (i + 1) (max 0 (max x0 (-x1)) ^ 2 + max 0 (max y0 (-y1)) ^ 2)).length + 1)) &&
    (List.range 40).all fun i ↦
      far (i + 1) (max 0 (max x0 (-x1)) ^ 2 + max 0 (max y0 (-y1)) ^ 2) ||
        decide (mt (i + 1) ≤ mt (((List.range 40).filter fun i ↦
          far (i + 1) (max 0 (max x0 (-x1)) ^ 2 + max 0 (max y0 (-y1)) ^ 2)).length + 1)))

/-- The quadtree of depth `n` on a square. -/
def treeOK : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, x0, x1, y0, y1 => cellOK x0 x1 y0 y1
  | n + 1, x0, x1, y0, y1 => cellOK x0 x1 y0 y1 ||
      (treeOK n x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
        treeOK n ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
        treeOK n x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
        treeOK n ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1)

/-- The conclusion at `z`. -/
def Concl (z : ℂ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 40 → ‖z‖ ≤ 43 * j / 2000 → (mt j : ℝ) / 1000 ≤ (F2 z / F2 0).re

lemma dist_le {x0 x1 : ℤ} {t : ℝ} (h0 : (x0 : ℝ) ≤ t) (h1 : t ≤ x1) :
    ((max 0 (max x0 (-x1)) : ℤ) : ℝ) ^ 2 ≤ t ^ 2 := by
  push_cast
  have ha : 0 ≤ max (0 : ℝ) (max (x0 : ℝ) (-(x1 : ℝ))) := le_max_left _ _
  have hb : max (0 : ℝ) (max (x0 : ℝ) (-(x1 : ℝ))) ≤ |t| :=
    max_le (abs_nonneg _) (max_le (h0.trans (le_abs_self _)) ((neg_le_neg h1).trans
      (neg_le_abs _)))
  rw [← sq_abs t]
  exact pow_le_pow_left₀ ha hb 2

lemma cellOK_spec {x0 x1 y0 y1 : ℤ} (h : cellOK x0 x1 y0 y1 = true) {z : ℂ}
    (hx0 : (x0 : ℝ) ≤ z.re * S) (hx1 : z.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ z.im * S)
    (hy1 : z.im * S ≤ y1) : Concl z := by
  intro j hj1 hj hzn
  set d2 := max 0 (max x0 (-x1)) ^ 2 + max 0 (max y0 (-y1)) ^ 2 with hd2
  have hS := S_pos
  have hnf : far j d2 = false := by
    rw [far, decide_eq_false_iff_not, not_lt]
    have h1 := dist_le hx0 hx1
    have h2 := dist_le hy0 hy1
    have hn : z.re ^ 2 + z.im ^ 2 ≤ (43 * j / 2000 : ℝ) ^ 2 := by
      rw [show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
      exact pow_le_pow_left₀ (norm_nonneg _) hzn 2
    have : (2000 : ℝ) ^ 2 * d2 ≤ (43 * (j : ℝ)) ^ 2 * S ^ 2 := by
      rw [hd2]; push_cast
      push_cast at h1 h2
      have e : (43 * (j : ℝ)) ^ 2 * S ^ 2 = 2000 ^ 2 * ((43 * j / 2000) ^ 2 * S ^ 2) := by ring
      rw [e]
      gcongr
      nlinarith
    exact_mod_cast this
  have hj' : j - 1 + 1 = j := by omega
  have hjr : j - 1 ∈ List.range 40 := List.mem_range.2 (by omega)
  simp only [cellOK, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨⟨hr, hg⟩, ha⟩
  · have := h _ hjr; rw [hj'] at this; rw [← hd2, hnf] at this; exact absurd this (by simp)
  · rw [← hd2] at hg ha
    have hk := ha _ hjr
    rw [hj', hnf] at hk
    have hk : mt j ≤ mt (((List.range 40).filter fun i ↦ far (i + 1) d2).length + 1) := by
      simpa using hk
    have hz := mem_rectB hr hx0 hx1 hy0 hy1
    have hz1 : ‖z‖ < 1 := hzn.trans_lt (by
      have : (j : ℝ) ≤ 40 := by exact_mod_cast hj
      linarith)
    refine le_trans ?_ (gOK_spec hz hz1 hg)
    gcongr

lemma treeOK_spec : ∀ (n : ℕ) {x0 x1 y0 y1 : ℤ}, treeOK n x0 x1 y0 y1 = true → ∀ {z : ℂ},
    (x0 : ℝ) ≤ z.re * S → z.re * S ≤ x1 → (y0 : ℝ) ≤ z.im * S → z.im * S ≤ y1 → Concl z
  | 0, _, _, _, _, h, _, hx0, hx1, hy0, hy1 => cellOK_spec h hx0 hx1 hy0 hy1
  | n + 1, x0, x1, y0, y1, h, z, hx0, hx1, hy0, hy1 => by
    simp only [treeOK, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact cellOK_spec h hx0 hx1 hy0 hy1
    · rcases le_total (z.re * S) (((x0 + x1) / 2 : ℤ) : ℝ) with hx | hx <;>
      rcases le_total (z.im * S) (((y0 + y1) / 2 : ℤ) : ℝ) with hy | hy
      · exact treeOK_spec n h1 hx0 hx hy0 hy
      · exact treeOK_spec n h3 hx0 hx hy hy1
      · exact treeOK_spec n h2 hx hx1 hy0 hy
      · exact treeOK_spec n h4 hx hx1 hy hy1

end MockTheta.Ball.MY
