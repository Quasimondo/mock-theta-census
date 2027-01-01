module

public import QSeries.Ball.PowNorm
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Ball arithmetic in `ℂ` at a variable scale

The balls of `QSeries.Ball.Basic` have the fixed scale `S = 2⁶⁴`. Here the same integer triples
`CBall` are read at any scale `s > 0`: centre `(re + im·i)/s`, radius `rad/s` (`MemS s z x`).
The scale-free operations `add`, `neg`, `mulI`, `divInt` and the checks `absGe`, `normUpOK` are
reused; the product `mulGS s` (and `mulSS s`, with the sharp bounds `sqrtUp` for the centres),
`oneS s`, `ofRatS s`, powers `powBS s`, `e^z` (`expBS s N`, `N` terms, for `‖z‖ ≤ 1/2` and
`s ≤ 2^N`; `expB8S s N` for `|Re z| + |Im z| ≤ 4`) depend on `s`. A real number `t` with
`(c − r)/s ≤ t ≤ (c + r)/s` lies in the ball `⟨c, 0, r⟩` (`memS_ofReal`); `goldenBS s` is a ball
of `φ` at scale `s`. With a large scale (e.g. `2¹²⁸`) long recurrences, whose ball radii grow
exponentially, stay accurate.
-/

@[expose] public section

open Complex Finset

namespace QSeries.Ball

open CBall

namespace CBall

/-- The centre of a ball at scale `s`. -/
noncomputable def cs (s : ℤ) (x : CBall) : ℂ := ⟨(x.re : ℝ) / s, (x.im : ℝ) / s⟩

/-- `z` lies in the ball `x` read at scale `s`. -/
def MemS (s : ℤ) (z : ℂ) (x : CBall) : Prop := ‖z - x.cs s‖ ≤ (x.rad : ℝ) / s

end CBall

/-- The ball `{1}` at scale `s`. -/
def oneS (s : ℤ) : CBall := ⟨s, 0, 0⟩

/-- The product at scale `s`, given bounds `kx/s`, `ky/s` for the norms of the centres. -/
def mulGS (s : ℤ) (x y : CBall) (kx ky : ℤ) : CBall :=
  ⟨(x.re * y.re - x.im * y.im) / s, (x.re * y.im + x.im * y.re) / s,
    (kx * y.rad + ky * x.rad + x.rad * y.rad) / s + 3⟩

/-- The product at scale `s` with the bounds `|re| + |im|` for the centres. -/
def mulS0 (s : ℤ) (x y : CBall) : CBall :=
  mulGS s x y (nab x.re + nab x.im) (nab y.re + nab y.im)

/-- The product at scale `s` with the sharp bounds `sqrtUp` for the centres when they pass
`normUpOK`. -/
def mulSS (s : ℤ) (x y : CBall) : CBall :=
  if normUpOK x (sqrtUp x) && normUpOK y (sqrtUp y) then mulGS s x y (sqrtUp x) (sqrtUp y)
  else mulS0 s x y

/-- The rational `p/q` (`q > 0`) at scale `s`. -/
def ofRatS (s p q : ℤ) : CBall := ⟨p * s / q, 0, 1⟩

/-- The `n`-th power at scale `s`. -/
def powBS (s : ℤ) (x : CBall) : ℕ → CBall
  | 0 => oneS s
  | n + 1 => mulSS s (powBS s x n) x

section lemmas

variable {s : ℤ} (hs : 0 < s)
include hs

lemma rs_pos : (0 : ℝ) < s := by exact_mod_cast hs

lemma rad_nonnegS {z : ℂ} {x : CBall} (h : MemS s z x) : (0 : ℝ) ≤ x.rad := by
  have := (norm_nonneg _).trans h
  rwa [le_div_iff₀ (rs_pos hs), zero_mul] at this

lemma norm_cs_le (x : CBall) : ‖x.cs s‖ ≤ ((nab x.re + nab x.im : ℤ) : ℝ) / s := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp only [cs, Int.cast_add, nab_cast, add_div, abs_div, abs_of_pos (rs_pos hs)]

lemma norm_cs_le_of_normUpOK {x : CBall} {t : ℤ} (h : normUpOK x t = true) :
    ‖x.cs s‖ ≤ (t : ℝ) / s := by
  simp only [normUpOK, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hS := rs_pos hs
  have ht : (0 : ℝ) ≤ (t : ℝ) / s := div_nonneg (by exact_mod_cast h0) hS.le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
  have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((t ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  simp only [cs]
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith

lemma norm_le_of_normUpOK_S {w : ℂ} {x : CBall} (hw : MemS s w x) {t : ℤ}
    (h : normUpOK x t = true) : ‖w‖ ≤ ((t + x.rad : ℤ) : ℝ) / s := by
  have e1 := norm_cs_le_of_normUpOK hs h
  have := norm_add_le (w - x.cs s) (x.cs s)
  rw [sub_add_cancel] at this
  unfold MemS at hw
  push_cast
  rw [add_div]
  linarith

lemma norm_le_of_memS {w : ℂ} {x : CBall} (hw : MemS s w x) :
    ‖w‖ ≤ ((nab x.re + nab x.im + x.rad : ℤ) : ℝ) / s := by
  have e1 := norm_cs_le hs x
  have := norm_add_le (w - x.cs s) (x.cs s)
  rw [sub_add_cancel] at this
  unfold MemS at hw
  push_cast at e1 ⊢
  rw [add_div]
  linarith

lemma round_errS (n d : ℤ) (hd : 0 < d) :
    |(n : ℝ) / (d * s) - ((n / d : ℤ) : ℝ) / s| ≤ 1 / s := by
  obtain ⟨h1, h2⟩ := fdiv_bounds n d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hS := rs_pos hs
  rw [show (n : ℝ) / (d * s) - ((n / d : ℤ) : ℝ) / s = ((n : ℝ) / d - ((n / d : ℤ) : ℝ)) / s by
    field_simp, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS, abs_le]
  constructor <;> linarith

lemma norm_roundS (a b d : ℤ) (hd : 0 < d) :
    ‖(⟨(a : ℝ) / (d * s), (b : ℝ) / (d * s)⟩ : ℂ) -
      ⟨((a / d : ℤ) : ℝ) / s, ((b / d : ℤ) : ℝ) / s⟩‖ ≤ 2 / s := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := round_errS hs a d hd
  have h2 := round_errS hs b d hd
  simp only [sub_re, sub_im]
  calc _ ≤ 1 / (s : ℝ) + 1 / s := add_le_add h1 h2
    _ = 2 / s := by ring

lemma mem_oneS : MemS s 1 (oneS s) := by
  have : (oneS s).cs s = 1 := by
    apply Complex.ext <;> simp [oneS, cs, (rs_pos hs).ne']
  unfold MemS
  rw [this, sub_self, norm_zero]
  simp [oneS]

omit hs in
lemma mem_addS {z w : ℂ} {x y : CBall} (hz : MemS s z x) (hw : MemS s w y) :
    MemS s (z + w) (add x y) := by
  unfold MemS at *
  have hc : (add x y).cs s = x.cs s + y.cs s := by
    apply Complex.ext <;> simp [add, cs, add_div]
  rw [hc, show z + w - (x.cs s + y.cs s) = (z - x.cs s) + (w - y.cs s) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hz hw).trans (le_of_eq ?_))
  simp [add, add_div]

omit hs in
lemma mem_negS {z : ℂ} {x : CBall} (hz : MemS s z x) : MemS s (-z) (neg x) := by
  unfold MemS at *
  have hc : (neg x).cs s = -x.cs s := by apply Complex.ext <;> simp [neg, cs, neg_div]
  rw [hc, show -z - -x.cs s = -(z - x.cs s) by ring, norm_neg]
  simpa [neg] using hz

omit hs in
lemma mem_mulIS {z : ℂ} {x : CBall} (hz : MemS s z x) : MemS s (I * z) (mulI x) := by
  unfold MemS at *
  have hc : (mulI x).cs s = I * x.cs s := by apply Complex.ext <;> simp [mulI, cs, neg_div]
  rw [hc, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  simpa [mulI] using hz

lemma mem_mulGS {z w : ℂ} {x y : CBall} (hz : MemS s z x) (hw : MemS s w y) {kx ky : ℤ}
    (e1 : ‖x.cs s‖ ≤ (kx : ℝ) / s) (e2 : ‖y.cs s‖ ≤ (ky : ℝ) / s) :
    MemS s (z * w) (mulGS s x y kx ky) := by
  have rx := rad_nonnegS hs hz
  have ry := rad_nonnegS hs hw
  unfold MemS at *
  set M : ℤ := kx * y.rad + ky * x.rad + x.rad * y.rad
  have hS := rs_pos hs
  have hxy : x.cs s * y.cs s = ⟨((x.re * y.re - x.im * y.im : ℤ) : ℝ) / (s * s),
      ((x.re * y.im + x.im * y.re : ℤ) : ℝ) / (s * s)⟩ := by
    apply Complex.ext <;> simp [cs] <;> field_simp
  have hr := norm_roundS hs (x.re * y.re - x.im * y.im) (x.re * y.im + x.im * y.re) s hs
  rw [← hxy] at hr
  have hmc : (mulGS s x y kx ky).cs s = ⟨(((x.re * y.re - x.im * y.im) / s : ℤ) : ℝ) / s,
      (((x.re * y.im + x.im * y.re) / s : ℤ) : ℝ) / s⟩ := rfl
  rw [← hmc] at hr
  have hzw : ‖z * w - x.cs s * y.cs s‖ ≤ (M : ℝ) / (s * s) := by
    rw [show z * w - x.cs s * y.cs s = (z - x.cs s) * y.cs s + x.cs s * (w - y.cs s) +
      (z - x.cs s) * (w - y.cs s) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have t1 := mul_le_mul hz e2 (norm_nonneg _) (div_nonneg rx hS.le)
    have hN : (0 : ℝ) ≤ (kx : ℝ) / s := (norm_nonneg _).trans e1
    have t2 := mul_le_mul e1 hw (norm_nonneg _) hN
    have t3 := mul_le_mul hz hw (norm_nonneg _) (div_nonneg rx hS.le)
    refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
    simp only [M, Int.cast_add, Int.cast_mul]
    field_simp
    ring
  obtain ⟨-, hM⟩ := fdiv_bounds M s hs
  have hmr : ((mulGS s x y kx ky).rad : ℝ) = ((M / s : ℤ) : ℝ) + 3 := by simp [mulGS, M]
  calc ‖z * w - (mulGS s x y kx ky).cs s‖ ≤ ‖z * w - x.cs s * y.cs s‖ +
        ‖x.cs s * y.cs s - (mulGS s x y kx ky).cs s‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (M : ℝ) / (s * s) + 2 / s := add_le_add hzw hr
    _ ≤ ((mulGS s x y kx ky).rad : ℝ) / s := by
        rw [hmr, show (M : ℝ) / (s * s) = (M : ℝ) / s / s by rw [div_div]]
        rw [← add_div, div_le_div_iff_of_pos_right hS]
        linarith

lemma mem_mulS0 {z w : ℂ} {x y : CBall} (hz : MemS s z x) (hw : MemS s w y) :
    MemS s (z * w) (mulS0 s x y) :=
  mem_mulGS hs hz hw (norm_cs_le hs x) (norm_cs_le hs y)

lemma mem_mulSS {z w : ℂ} {x y : CBall} (hz : MemS s z x) (hw : MemS s w y) :
    MemS s (z * w) (mulSS s x y) := by
  unfold mulSS
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact mem_mulGS hs hz hw (norm_cs_le_of_normUpOK hs h.1) (norm_cs_le_of_normUpOK hs h.2)
  · exact mem_mulS0 hs hz hw

lemma mem_powBS {z : ℂ} {x : CBall} (hz : MemS s z x) (n : ℕ) :
    MemS s (z ^ n) (powBS s x n) := by
  induction n with
  | zero => simpa [powBS] using mem_oneS hs
  | succ n ih => rw [pow_succ, powBS]; exact mem_mulSS hs ih hz

lemma mem_divIntS {z : ℂ} {x : CBall} (hz : MemS s z x) {d : ℤ} (hd : 0 < d) :
    MemS s (z / d) (divInt x d) := by
  have rx := rad_nonnegS hs hz
  unfold MemS at *
  have hS := rs_pos hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hxd : x.cs s / d = ⟨(x.re : ℝ) / (d * s), (x.im : ℝ) / (d * s)⟩ := by
    apply Complex.ext <;> simp [cs] <;>
      field_simp
  have hr := norm_roundS hs x.re x.im d hd
  rw [← hxd] at hr
  have hdc : (divInt x d).cs s = ⟨((x.re / d : ℤ) : ℝ) / s, ((x.im / d : ℤ) : ℝ) / s⟩ := rfl
  rw [← hdc] at hr
  have h1 : ‖z / d - x.cs s / d‖ ≤ (x.rad : ℝ) / d / s := by
    rw [← sub_div, norm_div, Complex.norm_intCast, abs_of_pos hd', div_div, mul_comm,
      ← div_div]
    gcongr
  obtain ⟨-, hM⟩ := fdiv_bounds x.rad d hd
  calc ‖z / d - (divInt x d).cs s‖ ≤ ‖z / d - x.cs s / d‖ + ‖x.cs s / d - (divInt x d).cs s‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (x.rad : ℝ) / d / s + 2 / s := add_le_add h1 hr
    _ ≤ ((divInt x d).rad : ℝ) / s := by
        rw [← add_div, div_le_div_iff_of_pos_right hS]
        simp only [divInt, Int.cast_add, Int.cast_ofNat]
        linarith

lemma mem_ofRatS (p : ℤ) {q : ℤ} (hq : 0 < q) : MemS s ((p : ℂ) / q) (ofRatS s p q) := by
  unfold MemS
  have hS := rs_pos hs
  obtain ⟨h1, h2⟩ := fdiv_bounds (p * s) q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : (p : ℂ) / q - (ofRatS s p q).cs s =
      (((p : ℝ) / q - ((p * s / q : ℤ) : ℝ) / s : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ofRatS, cs]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have e : (p : ℝ) / q = ((p * s : ℤ) : ℝ) / q / s := by push_cast; field_simp
  rw [e]
  simp only [ofRatS, Int.cast_one]
  constructor
  · rw [← sub_div, le_div_iff₀ hS]
    have : -(1 / (s : ℝ)) * s = -1 := by field_simp
    linarith
  · rw [← sub_div, div_le_div_iff_of_pos_right hS]; linarith

/-- A real number `t` with `(c − r)/s ≤ t ≤ (c + r)/s` lies in the ball `⟨c, 0, r⟩`. -/
lemma memS_ofReal {t : ℝ} {c r : ℤ} (h1 : ((c - r : ℤ) : ℝ) / s ≤ t)
    (h2 : t ≤ ((c + r : ℤ) : ℝ) / s) : MemS s (t : ℂ) ⟨c, 0, r⟩ := by
  unfold MemS
  have hS := rs_pos hs
  have : (t : ℂ) - (⟨c, 0, r⟩ : CBall).cs s = ((t - c / s : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [cs]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  push_cast at h1 h2
  rw [sub_div] at h1
  rw [add_div] at h2
  constructor <;> simp only <;> linarith

lemma absGe_specS {w : ℂ} {x : CBall} (hw : MemS s w x) {q : ℤ} (h : absGe x q = true) :
    (q : ℝ) / s ≤ ‖w‖ := by
  simp only [absGe, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hS := rs_pos hs
  have hcn : ((q + x.rad : ℤ) : ℝ) / s ≤ ‖x.cs s‖ := by
    have hsq : (((q + x.rad : ℤ) : ℝ) / s) ^ 2 ≤ ‖x.cs s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : (((q + x.rad) ^ 2 : ℤ) : ℝ) ≤ ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at this
      simp only [cs]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (div_nonneg (by exact_mod_cast h0) hS.le) (norm_nonneg _)
      (by norm_num)).1 hsq
  have := norm_sub_norm_le (x.cs s) (x.cs s - w)
  rw [sub_sub_cancel, norm_sub_rev] at this
  unfold MemS at hw
  have e : ((q + x.rad : ℤ) : ℝ) / s = (q : ℝ) / s + (x.rad : ℝ) / s := by push_cast; ring
  linarith

end lemmas

/-! ### The exponential -/

/-- One step of `expTS`. -/
def expStepS (s : ℤ) (x : CBall) (m : ℕ) (p : CBall × CBall) : CBall × CBall :=
  (divInt (mulSS s p.1 x) ((m : ℤ) + 1), add p.2 p.1)

/-- `(z^m/m!, Σ_{j<m} z^j/j!)` as balls at scale `s`. -/
def expTS (s : ℤ) (x : CBall) : ℕ → CBall × CBall
  | 0 => (oneS s, zero)
  | m + 1 => expStepS s x m (expTS s x m)

/-- `e^z` at scale `s` for `‖z‖ ≤ 1/2`, `N ≥ 2` terms, `s ≤ 2^N`. -/
def expBS (s : ℤ) (N : ℕ) (x : CBall) : Option CBall :=
  if 2 * (nab x.re + nab x.im + x.rad) ≤ s ∧ 2 ≤ N ∧ s ≤ 2 ^ N then
    some ⟨(expTS s x N).2.re, (expTS s x N).2.im, (expTS s x N).2.rad + 1⟩
  else none

/-- `e^z` at scale `s` for `|Re z| + |Im z| ≤ 4`: `(e^{z/8})⁸`. -/
def expB8S (s : ℤ) (N : ℕ) (x : CBall) : Option CBall :=
  (expBS s N (divInt x 8)).map fun e ↦
    let e2 := mulSS s e e; let e4 := mulSS s e2 e2; mulSS s e4 e4

section explemmas

variable {s : ℤ} (hs : 0 < s)
include hs

omit hs in
lemma mem_zeroS : MemS s 0 zero := by simp [MemS, zero, cs, Complex.ext_iff]

lemma mem_expTS {z : ℂ} {x : CBall} (hz : MemS s z x) (m : ℕ) :
    MemS s (z ^ m / m.factorial) (expTS s x m).1 ∧
      MemS s (∑ j ∈ range m, z ^ j / j.factorial) (expTS s x m).2 := by
  induction m with
  | zero => exact ⟨by simpa [expTS] using mem_oneS hs, by simpa [expTS] using mem_zeroS⟩
  | succ m ih =>
    change MemS s _ (expStepS s x m (expTS s x m)).1 ∧ MemS s _ (expStepS s x m (expTS s x m)).2
    refine ⟨?_, ?_⟩
    · have := mem_divIntS hs (mem_mulSS hs ih.1 hz) (d := (m : ℤ) + 1) (by positivity)
      have e : z ^ (m + 1) / ((m + 1).factorial : ℂ) =
          z ^ m / m.factorial * z / (((m : ℤ) + 1 : ℤ) : ℂ) := by
        push_cast [Nat.factorial_succ]
        field_simp
        ring
      rw [e]
      exact this
    · rw [sum_range_succ]
      exact mem_addS ih.2 ih.1

lemma mem_expBS {z : ℂ} {x y : CBall} {N : ℕ} (hz : MemS s z x) (h : expBS s N x = some y) :
    MemS s (cexp z) y := by
  unfold expBS at h
  split_ifs at h with hc
  cases h
  obtain ⟨hc, hN, hsN⟩ := hc
  have hS := rs_pos hs
  have hn : ‖z‖ ≤ 1 / 2 := by
    have := norm_le_of_memS hs hz
    have hc' : (2 : ℝ) * ((nab x.re + nab x.im + x.rad : ℤ) : ℝ) ≤ s := by exact_mod_cast hc
    refine this.trans ?_
    rw [div_le_iff₀ hS]; linarith
  have hN1 : 0 < N := by omega
  have hb := Complex.exp_bound (x := z) (by linarith) (n := N) hN1
  have hf : ((Nat.succ N : ℕ) : ℝ) * ((Nat.factorial N : ℕ) * (N : ℕ) : ℝ)⁻¹ ≤ 1 := by
    have h1 : N ≤ Nat.factorial N := Nat.self_le_factorial N
    have h2 : (N : ℝ) + 1 ≤ (Nat.factorial N : ℝ) * N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : (N : ℝ) ≤ Nat.factorial N := by exact_mod_cast h1
      nlinarith
    rw [mul_inv_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hp : ‖z‖ ^ N ≤ 1 / s := by
    have h2N : ((s : ℤ) : ℝ) ≤ ((2 ^ N : ℤ) : ℝ) := by exact_mod_cast hsN
    push_cast at h2N
    calc ‖z‖ ^ N ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (norm_nonneg _) hn N
      _ = 1 / 2 ^ N := by rw [div_pow, one_pow]
      _ ≤ 1 / s := one_div_le_one_div_of_le hS h2N
  have he : ‖cexp z - ∑ m ∈ range N, z ^ m / m.factorial‖ ≤ 1 / s := by
    refine hb.trans ?_
    calc ‖z‖ ^ N * ((Nat.succ N : ℝ) * ((Nat.factorial N : ℝ) * (N : ℕ))⁻¹)
        ≤ 1 / s * 1 := by
          refine mul_le_mul hp (by exact_mod_cast hf) (by positivity) (by positivity)
      _ = 1 / s := mul_one _
  have hT := (mem_expTS hs hz N).2
  unfold MemS at hT ⊢
  have hcc : (⟨(expTS s x N).2.re, (expTS s x N).2.im, (expTS s x N).2.rad + 1⟩ : CBall).cs s =
      (expTS s x N).2.cs s := rfl
  rw [hcc]
  calc ‖cexp z - (expTS s x N).2.cs s‖ ≤ ‖cexp z - ∑ m ∈ range N, z ^ m / m.factorial‖ +
        ‖∑ m ∈ range N, z ^ m / m.factorial - (expTS s x N).2.cs s‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / s + ((expTS s x N).2.rad : ℝ) / s := add_le_add he hT
    _ = _ := by push_cast; ring

lemma mem_expB8S {z : ℂ} {x y : CBall} {N : ℕ} (hz : MemS s z x) (h : expB8S s N x = some y) :
    MemS s (cexp z) y := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := mem_expBS hs (mem_divIntS hs hz (d := 8) (by norm_num)) he
  have h2 := mem_mulSS hs h1 h1
  have h4 := mem_mulSS hs h2 h2
  have h8 := mem_mulSS hs h4 h4
  convert h8 using 1
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

end explemmas

/-! ### The golden ratio -/

/-- `φ` at scale `s`: the centre `⌊sφ⌋` from the integer square root of `5s²`, radius `1`. -/
def goldenBS (s : ℤ) : CBall := ⟨(s + (Int.toNat (5 * s * s)).sqrt) / 2, 0, 1⟩

/-- The check that `goldenBS s` encloses `φ`: with `p` its centre, `(2p − s)² ≤ 5s²` and
`5s² ≤ (2p + 2 − s)²`, `2p ≥ s`. -/
def goldenOK (s : ℤ) : Bool :=
  decide (s ≤ 2 * (goldenBS s).re ∧ (2 * (goldenBS s).re - s) ^ 2 ≤ 5 * s * s ∧
    5 * s * s ≤ (2 * (goldenBS s).re + 2 - s) ^ 2)

lemma goldenBS_bounds {s : ℤ} (hs : 0 < s) (h : goldenOK s = true) :
    (((goldenBS s).re - 1 : ℤ) : ℝ) / s ≤ Real.goldenRatio ∧
      Real.goldenRatio ≤ (((goldenBS s).re + 1 : ℤ) : ℝ) / s := by
  simp only [goldenOK, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  set p := (goldenBS s).re
  have hS := rs_pos hs
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have h0' : (s : ℝ) ≤ 2 * p := by exact_mod_cast h0
  have h1' : ((2 * p - s : ℤ) : ℝ) ^ 2 ≤ 5 * s * s := by exact_mod_cast h1
  have h2' : (5 * s * s : ℝ) ≤ ((2 * p + 2 - s : ℤ) : ℝ) ^ 2 := by exact_mod_cast h2
  push_cast at h1' h2'
  have ha : (2 * p - s : ℝ) / s ≤ √5 := by
    rw [Real.le_sqrt (div_nonneg (by linarith) hS.le) h5, div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hb : √5 ≤ (2 * p + 2 - s : ℝ) / s := by
    rw [Real.sqrt_le_left (div_nonneg (by linarith) hS.le), div_pow,
      le_div_iff₀ (by positivity)]
    linarith
  rw [Real.goldenRatio]
  push_cast
  constructor
  · rw [div_le_iff₀ hS]
    rw [div_le_iff₀ hS] at ha
    nlinarith
  · rw [le_div_iff₀ hS]
    rw [le_div_iff₀ hS] at hb
    nlinarith

lemma mem_goldenBS {s : ℤ} (hs : 0 < s) (h : goldenOK s = true) :
    MemS s (Real.goldenRatio : ℂ) (goldenBS s) := by
  obtain ⟨h1, h2⟩ := goldenBS_bounds hs h
  exact memS_ofReal hs h1 h2

end QSeries.Ball
