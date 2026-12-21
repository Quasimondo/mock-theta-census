module

public import MockTheta.LemmaP242
import Mathlib.Tactic

/-!
# Ball arithmetic in `ℂ`, checked by the kernel

A ball has a centre `(re + im·i)/S` and a radius `rad/S`, with integers `re`, `im`, `rad` and
the fixed scale `S = 2⁶⁴`. Every operation comes with a lemma: if `z` lies in the ball `x` (and `w`
in `y`), the result of the operation on `z` (and `w`) lies in the computed ball. A finite check is
then a `Bool` computation on integers, which `decide +kernel` evaluates in the kernel (no extra
axiom). Used for the certified computations of Lemmas P240 and P241 of v210.

`Li₂(z)` is summed directly, with the geometric tail; the norm bound `ρ` of the ball also bounds
the growth of the radii, so that `|z|` close to `1` (`Im u = 0.005`, about 2500 terms) works.
`e^z` is `(e^{z/8})⁸` with 64 terms of the series for `e^{z/8}`.
-/

@[expose] public section

open Complex Finset

namespace MockTheta.Ball

/-- The scale `2⁶⁴` of the fixed-point numbers. -/
def S : ℤ := 18446744073709551616

/-- A ball in `ℂ`: centre `(re + im·i)/S`, radius `rad/S`. -/
structure B where
  re : ℤ
  im : ℤ
  rad : ℤ

/-- `|n|` as an integer, by `natAbs`. -/
def nab (n : ℤ) : ℤ := (n.natAbs : ℤ)

namespace B

/-- The centre of a ball. -/
noncomputable def c (x : B) : ℂ := ⟨(x.re : ℝ) / S, (x.im : ℝ) / S⟩

/-- `z` lies in the ball `x`. -/
def Mem (z : ℂ) (x : B) : Prop := ‖z - x.c‖ ≤ (x.rad : ℝ) / S

/-- The ball `{0}`. -/
def zero : B := ⟨0, 0, 0⟩

/-- The ball `{1}`. -/
def one : B := ⟨S, 0, 0⟩

def add (x y : B) : B := ⟨x.re + y.re, x.im + y.im, x.rad + y.rad⟩

def neg (x : B) : B := ⟨-x.re, -x.im, x.rad⟩

/-- The product, given bounds `kx/S`, `ky/S` for the norms of the centres. -/
def mulG (x y : B) (kx ky : ℤ) : B :=
  ⟨(x.re * y.re - x.im * y.im) / S, (x.re * y.im + x.im * y.re) / S,
    (kx * y.rad + ky * x.rad + x.rad * y.rad) / S + 3⟩

def mul (x y : B) : B := mulG x y (nab x.re + nab x.im) (nab y.re + nab y.im)

/-- Division by a positive integer `d`. -/
def divInt (x : B) (d : ℤ) : B := ⟨x.re / d, x.im / d, x.rad / d + 3⟩

end B

open B

/-! ### Rounding -/

lemma S_pos : (0 : ℝ) < S := by norm_num [S]

lemma S_pos' : (0 : ℤ) < S := by norm_num [S]

lemma nab_cast (n : ℤ) : ((nab n : ℤ) : ℝ) = |(n : ℝ)| := by
  rw [nab, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]

/-- Floor division by `d > 0`: `n/d − 1 < ⌊n/d⌋ ≤ n/d`. -/
lemma fdiv_bounds (n d : ℤ) (hd : 0 < d) :
    (((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d) ∧ ((n : ℝ) / d < ((n / d : ℤ) : ℝ) + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : n / d * d ≤ n := Int.ediv_mul_le n hd.ne'
  have h2 : n < (n / d + 1) * d := Int.lt_ediv_add_one_mul_self n hd
  constructor
  · rw [le_div_iff₀ hd']; exact_mod_cast h1
  · rw [div_lt_iff₀ hd']; exact_mod_cast h2

lemma round_err (n d : ℤ) (hd : 0 < d) :
    |(n : ℝ) / (d * S) - ((n / d : ℤ) : ℝ) / S| ≤ 1 / S := by
  obtain ⟨h1, h2⟩ := fdiv_bounds n d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show (n : ℝ) / (d * S) - ((n / d : ℤ) : ℝ) / S = ((n : ℝ) / d - ((n / d : ℤ) : ℝ)) / S by
    field_simp, abs_div, abs_of_pos S_pos, div_le_div_iff_of_pos_right S_pos, abs_le]
  constructor <;> linarith

/-- Rounding both coordinates of `(a + b·i)/(dS)` costs at most `2/S`. -/
lemma norm_round (a b d : ℤ) (hd : 0 < d) :
    ‖(⟨(a : ℝ) / (d * S), (b : ℝ) / (d * S)⟩ : ℂ) -
      ⟨((a / d : ℤ) : ℝ) / S, ((b / d : ℤ) : ℝ) / S⟩‖ ≤ 2 / S := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := round_err a d hd
  have h2 := round_err b d hd
  simp only [sub_re, sub_im]
  calc _ ≤ 1 / (S : ℝ) + 1 / S := add_le_add h1 h2
    _ = 2 / S := by ring

lemma norm_c_le (x : B) : ‖x.c‖ ≤ ((nab x.re + nab x.im : ℤ) : ℝ) / S := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp only [c, Int.cast_add, nab_cast, add_div, abs_div, abs_of_pos S_pos]

lemma rad_nonneg {z : ℂ} {x : B} (h : Mem z x) : (0 : ℝ) ≤ x.rad := by
  have := (norm_nonneg _).trans h
  rwa [le_div_iff₀ S_pos, zero_mul] at this

/-! ### The operations -/

lemma mem_zero : Mem 0 zero := by simp [Mem, zero, c, Complex.ext_iff]

lemma mem_one : Mem 1 one := by
  have : one.c = 1 := by
    apply Complex.ext <;> simp [one, c, S_pos.ne']
  unfold Mem
  rw [this, sub_self, norm_zero]
  simp [one]

lemma mem_add {z w : ℂ} {x y : B} (hz : Mem z x) (hw : Mem w y) : Mem (z + w) (add x y) := by
  unfold Mem at *
  have hc : (add x y).c = x.c + y.c := by apply Complex.ext <;> simp [add, c, add_div]
  rw [hc, show z + w - (x.c + y.c) = (z - x.c) + (w - y.c) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hz hw).trans (le_of_eq ?_))
  simp [add, add_div]

lemma mem_neg {z : ℂ} {x : B} (hz : Mem z x) : Mem (-z) (neg x) := by
  unfold Mem at *
  have hc : (neg x).c = -x.c := by apply Complex.ext <;> simp [neg, c, neg_div]
  rw [hc, show -z - -x.c = -(z - x.c) by ring, norm_neg]
  simpa [neg] using hz

lemma mem_mulG {z w : ℂ} {x y : B} (hz : Mem z x) (hw : Mem w y) {kx ky : ℤ}
    (e1 : ‖x.c‖ ≤ (kx : ℝ) / S) (e2 : ‖y.c‖ ≤ (ky : ℝ) / S) : Mem (z * w) (mulG x y kx ky) := by
  have rx := rad_nonneg hz
  have ry := rad_nonneg hw
  unfold Mem at *
  set M : ℤ := kx * y.rad + ky * x.rad + x.rad * y.rad
  have hS := S_pos
  have hxy : x.c * y.c = ⟨((x.re * y.re - x.im * y.im : ℤ) : ℝ) / (S * S),
      ((x.re * y.im + x.im * y.re : ℤ) : ℝ) / (S * S)⟩ := by
    apply Complex.ext <;> simp [c] <;> field_simp
  have hr := norm_round (x.re * y.re - x.im * y.im) (x.re * y.im + x.im * y.re) S S_pos'
  rw [← hxy] at hr
  have hmc : (mulG x y kx ky).c = ⟨(((x.re * y.re - x.im * y.im) / S : ℤ) : ℝ) / S,
      (((x.re * y.im + x.im * y.re) / S : ℤ) : ℝ) / S⟩ := rfl
  rw [← hmc] at hr
  have hzw : ‖z * w - x.c * y.c‖ ≤ (M : ℝ) / (S * S) := by
    rw [show z * w - x.c * y.c = (z - x.c) * y.c + x.c * (w - y.c) + (z - x.c) * (w - y.c) by
      ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul]
    have t1 := mul_le_mul hz e2 (norm_nonneg _) (div_nonneg rx hS.le)
    have hN : (0 : ℝ) ≤ (kx : ℝ) / S := (norm_nonneg _).trans e1
    have t2 := mul_le_mul e1 hw (norm_nonneg _) hN
    have t3 := mul_le_mul hz hw (norm_nonneg _) (div_nonneg rx hS.le)
    refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
    simp only [M, Int.cast_add, Int.cast_mul]
    field_simp
    ring
  obtain ⟨-, hM⟩ := fdiv_bounds M S S_pos'
  have hmr : ((mulG x y kx ky).rad : ℝ) = ((M / S : ℤ) : ℝ) + 3 := by simp [mulG, M]
  calc ‖z * w - (mulG x y kx ky).c‖ ≤ ‖z * w - x.c * y.c‖ + ‖x.c * y.c - (mulG x y kx ky).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (M : ℝ) / (S * S) + 2 / S := add_le_add hzw hr
    _ ≤ ((mulG x y kx ky).rad : ℝ) / S := by
        rw [hmr, show (M : ℝ) / (S * S) = (M : ℝ) / S / S by rw [div_div]]
        rw [← add_div, div_le_div_iff_of_pos_right hS]
        linarith

lemma mem_mul {z w : ℂ} {x y : B} (hz : Mem z x) (hw : Mem w y) : Mem (z * w) (mul x y) :=
  mem_mulG hz hw (norm_c_le x) (norm_c_le y)

lemma mem_divInt {z : ℂ} {x : B} (hz : Mem z x) {d : ℤ} (hd : 0 < d) :
    Mem (z / d) (divInt x d) := by
  have rx := rad_nonneg hz
  unfold Mem at *
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hxd : x.c / d = ⟨(x.re : ℝ) / (d * S), (x.im : ℝ) / (d * S)⟩ := by
    apply Complex.ext <;> simp [c] <;>
      field_simp
  have hr := norm_round x.re x.im d hd
  rw [← hxd] at hr
  have hdc : (divInt x d).c = ⟨((x.re / d : ℤ) : ℝ) / S, ((x.im / d : ℤ) : ℝ) / S⟩ := rfl
  rw [← hdc] at hr
  have h1 : ‖z / d - x.c / d‖ ≤ (x.rad : ℝ) / d / S := by
    rw [← sub_div, norm_div, Complex.norm_intCast, abs_of_pos hd', div_div, mul_comm,
      ← div_div]
    gcongr
  obtain ⟨-, hM⟩ := fdiv_bounds x.rad d hd
  calc ‖z / d - (divInt x d).c‖ ≤ ‖z / d - x.c / d‖ + ‖x.c / d - (divInt x d).c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (x.rad : ℝ) / d / S + 2 / S := add_le_add h1 hr
    _ ≤ ((divInt x d).rad : ℝ) / S := by
        rw [← add_div, div_le_div_iff_of_pos_right hS]
        simp only [divInt, Int.cast_add, Int.cast_ofNat]
        linarith

/-! ### The exponential -/

/-- One step of `expT`. -/
def expStep (x : B) (m : ℕ) (p : B × B) : B × B :=
  (divInt (mul p.1 x) ((m : ℤ) + 1), add p.2 p.1)

/-- `(z^m/m!, Σ_{j<m} z^j/j!)` as balls. -/
def expT (x : B) : ℕ → B × B
  | 0 => (one, zero)
  | m + 1 => expStep x m (expT x m)

lemma expT_succ (x : B) (m : ℕ) : expT x (m + 1) = expStep x m (expT x m) := rfl

lemma c_rad (s : B) (r : ℤ) : (⟨s.re, s.im, r⟩ : B).c = s.c := rfl

lemma mem_expT {z : ℂ} {x : B} (hz : Mem z x) (m : ℕ) :
    Mem (z ^ m / m.factorial) (expT x m).1 ∧
      Mem (∑ j ∈ range m, z ^ j / j.factorial) (expT x m).2 := by
  induction m with
  | zero => exact ⟨by simpa [expT] using mem_one, by simpa [expT] using mem_zero⟩
  | succ m ih =>
    rw [expT_succ]
    refine ⟨?_, ?_⟩
    · have := mem_divInt (mem_mul ih.1 hz) (d := (m : ℤ) + 1) (by positivity)
      have e : z ^ (m + 1) / ((m + 1).factorial : ℂ) =
          z ^ m / m.factorial * z / (((m : ℤ) + 1 : ℤ) : ℂ) := by
        push_cast [Nat.factorial_succ]
        field_simp
        ring
      rw [e]
      exact this
    · rw [sum_range_succ]
      exact mem_add ih.2 ih.1

/-- `e^z` for `‖z‖ ≤ 1/2` on the ball: 64 terms of the series. -/
def expB (x : B) : Option B :=
  if 2 * (nab x.re + nab x.im + x.rad) ≤ S then
    some ⟨(expT x 64).2.re, (expT x 64).2.im, (expT x 64).2.rad + 1⟩
  else none

lemma mem_expB {z : ℂ} {x y : B} (hz : Mem z x) (h : expB x = some y) : Mem (cexp z) y := by
  unfold expB at h
  split_ifs at h with hc
  cases h
  have hS := S_pos
  have rx := rad_nonneg hz
  have hn : ‖z‖ ≤ 1 / 2 := by
    have e1 := norm_c_le x
    have : ‖z‖ ≤ ‖x.c‖ + (x.rad : ℝ) / S := by
      have := norm_add_le (z - x.c) x.c
      rw [sub_add_cancel] at this
      unfold Mem at hz
      linarith
    have hc' : (2 : ℝ) * ((nab x.re + nab x.im : ℤ) + x.rad) ≤ S := by exact_mod_cast hc
    have : ‖z‖ ≤ (((nab x.re + nab x.im : ℤ) : ℝ) + x.rad) / S := by
      rw [add_div]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ hS]; linarith
  have hb := Complex.exp_bound (x := z) (by linarith) (n := 64) (by norm_num)
  have hf : ((Nat.succ 64 : ℕ) : ℝ) * ((Nat.factorial 64 : ℕ) * (64 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    have : (64 : ℝ) ≤ (Nat.factorial 64 : ℕ) := by exact_mod_cast Nat.self_le_factorial 64
    rw [mul_inv_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hp : ‖z‖ ^ 64 ≤ 1 / S := by
    calc ‖z‖ ^ 64 ≤ (1 / 2 : ℝ) ^ 64 := pow_le_pow_left₀ (norm_nonneg _) hn 64
      _ = 1 / S := by norm_num [S]
  have he : ‖cexp z - ∑ m ∈ range 64, z ^ m / m.factorial‖ ≤ 1 / S := by
    refine hb.trans ?_
    calc ‖z‖ ^ 64 * ((Nat.succ 64 : ℝ) * ((Nat.factorial 64 : ℝ) * (64 : ℕ))⁻¹)
        ≤ 1 / S * 1 := by
          refine mul_le_mul hp (by exact_mod_cast hf) (by positivity) (by positivity)
      _ = 1 / S := mul_one _
  have hT := (mem_expT hz 64).2
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖cexp z - (expT x 64).2.c‖ ≤ ‖cexp z - ∑ m ∈ range 64, z ^ m / m.factorial‖ +
        ‖∑ m ∈ range 64, z ^ m / m.factorial - (expT x 64).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / S + ((expT x 64).2.rad : ℝ) / S := add_le_add he hT
    _ = _ := by push_cast; ring

/-- `e^z` for `|Re z| + |Im z| ≤ 4` on the ball: `(e^{z/8})⁸`. -/
def expB8 (x : B) : Option B :=
  (expB (divInt x 8)).map fun e ↦ let e2 := mul e e; let e4 := mul e2 e2; mul e4 e4

lemma mem_expB8 {z : ℂ} {x y : B} (hz : Mem z x) (h : expB8 x = some y) :
    Mem (cexp z) y := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := mem_expB (mem_divInt hz (d := 8) (by norm_num)) he
  have h2 := mem_mul h1 h1
  have h4 := mem_mul h2 h2
  have h8 := mem_mul h4 h4
  convert h8 using 1
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The dilogarithm -/

/-- One step of `li2T`. -/
def li2Step (x : B) (k : ℤ) (m : ℕ) (p : B × B) : B × B :=
  (mulG p.1 x (nab p.1.re + nab p.1.im) k, add p.2 (divInt p.1 (((m : ℤ) + 1) ^ 2)))

/-- `(z^{m+1}, Σ_{j<m} z^{j+1}/(j+1)²)` as balls. -/
def li2T (x : B) (k : ℤ) : ℕ → B × B
  | 0 => (x, zero)
  | m + 1 => li2Step x k m (li2T x k m)

lemma li2T_succ (x : B) (k : ℤ) (m : ℕ) : li2T x k (m + 1) = li2Step x k m (li2T x k m) := rfl

lemma mem_li2T {z : ℂ} {x : B} (hz : Mem z x) {k : ℤ} (hk : ‖x.c‖ ≤ (k : ℝ) / S) (m : ℕ) :
    Mem (z ^ (m + 1)) (li2T x k m).1 ∧
      Mem (∑ j ∈ range m, z ^ (j + 1) / ((j : ℂ) + 1) ^ 2) (li2T x k m).2 := by
  induction m with
  | zero => exact ⟨by simpa [li2T] using hz, by simpa [li2T] using mem_zero⟩
  | succ m ih =>
    rw [li2T_succ]
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; exact mem_mulG ih.1 hz (norm_c_le _) hk
    · rw [sum_range_succ]
      have := mem_divInt ih.1 (d := ((m : ℤ) + 1) ^ 2) (by positivity)
      push_cast at this
      exact mem_add ih.2 this

/-- An upper bound for `(ρ/S)^k`, times `S`. -/
def powUp (ρ : ℤ) : ℕ → ℤ
  | 0 => S
  | k + 1 => powUp ρ k * ρ / S + 1

lemma powUp_ge {ρ : ℤ} (hρ : 0 ≤ ρ) (k : ℕ) :
    ((ρ : ℝ) / S) ^ k ≤ (powUp ρ k : ℝ) / S := by
  have hS := S_pos
  induction k with
  | zero => simp [powUp, hS.ne']
  | succ k ih =>
    obtain ⟨-, h2⟩ := fdiv_bounds (powUp ρ k * ρ) S S_pos'
    have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [pow_succ]
    calc ((ρ : ℝ) / S) ^ k * (ρ / S) ≤ (powUp ρ k : ℝ) / S * (ρ / S) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((powUp ρ k * ρ : ℤ) : ℝ) / S / S := by push_cast; field_simp
      _ ≤ (powUp ρ (k + 1) : ℝ) / S := by
          gcongr
          simp only [powUp, Int.cast_add, Int.cast_one]
          linarith

lemma li2_tail {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    ‖V210.Li2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ ≤ ρ ^ (N + 1) / (1 - ρ) := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have hs := V210.summable_Li2 (hz.trans_lt hρ)
  rw [V210.Li2, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one h0 hρ).mul_left (ρ ^ (N + 1))
  refine (tsum_of_norm_bounded hg fun i ↦ ?_).trans (le_of_eq (by ring))
  rw [norm_div, norm_pow, norm_pow]
  have h1 : 1 ≤ ‖((i + N : ℕ) : ℂ) + 1‖ := by
    rw [show ((i + N : ℕ) : ℂ) + 1 = ((i + N + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos _
  have h2 : 1 ≤ ‖((i + N : ℕ) : ℂ) + 1‖ ^ 2 := one_le_pow₀ h1
  calc ‖z‖ ^ (i + N + 1) / ‖((i + N : ℕ) : ℂ) + 1‖ ^ 2 ≤ ‖z‖ ^ (i + N + 1) :=
        div_le_self (by positivity) h2
    _ ≤ ρ ^ (i + N + 1) := pow_le_pow_left₀ (norm_nonneg _) hz _
    _ = ρ ^ (N + 1) * ρ ^ i := by ring

/-- `Li₂(z)` on a ball inside `‖z‖ ≤ ρ/S < 1`: `N` terms and the geometric tail. -/
def li2B (x : B) (ρ : ℤ) (N : ℕ) : Option B :=
  if 0 ≤ x.rad ∧ x.rad ≤ ρ ∧ ρ < S ∧ x.re ^ 2 + x.im ^ 2 ≤ (ρ - x.rad) ^ 2 then
    some ⟨(li2T x (ρ - x.rad) N).2.re, (li2T x (ρ - x.rad) N).2.im,
      (li2T x (ρ - x.rad) N).2.rad + powUp ρ (N + 1) * S / (S - ρ) + 1⟩
  else none

lemma mem_li2B {z : ℂ} {x y : B} (hz : Mem z x) {ρ : ℤ} {N : ℕ} (h : li2B x ρ N = some y) :
    Mem (V210.Li2 z) y := by
  unfold li2B at h
  split_ifs at h with hc
  cases h
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hc
  have hS := S_pos
  have hρ0 : 0 ≤ ρ := hr0.trans hr1
  have hρS : (ρ : ℝ) < S := by exact_mod_cast hr2
  -- `‖z‖ ≤ ρ/S`
  have hcn : ‖x.c‖ ≤ ((ρ - x.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c‖ ^ 2 ≤ (((ρ - x.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((ρ - x.rad) ^ 2 : ℤ) := by exact_mod_cast hr3
      push_cast at this
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by
      exact_mod_cast sub_nonneg.2 hr1) hS.le) (by norm_num)).1 hsq
  have hzn : ‖z‖ ≤ (ρ : ℝ) / S := by
    have := norm_add_le (z - x.c) x.c
    rw [sub_add_cancel] at this
    unfold Mem at hz
    have e : ((ρ - x.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S = (ρ : ℝ) / S := by
      push_cast; ring
    linarith
  have hρ1 : (ρ : ℝ) / S < 1 := by rw [div_lt_one hS]; exact hρS
  have ht := li2_tail hzn hρ1 N
  have hp := powUp_ge hρ0 (N + 1)
  have hd : (0 : ℤ) < S - ρ := by omega
  obtain ⟨-, hq⟩ := fdiv_bounds (powUp ρ (N + 1) * S) (S - ρ) hd
  have htail : ((ρ : ℝ) / S) ^ (N + 1) / (1 - ρ / S) ≤
      (((powUp ρ (N + 1) * S / (S - ρ) : ℤ) : ℝ) + 1) / S := by
    have hd' : (0 : ℝ) < S - ρ := by linarith
    calc ((ρ : ℝ) / S) ^ (N + 1) / (1 - ρ / S) ≤ (powUp ρ (N + 1) : ℝ) / S / (1 - ρ / S) := by
          gcongr
      _ = ((powUp ρ (N + 1) * S : ℤ) : ℝ) / ((S - ρ : ℤ) : ℝ) / S := by
          push_cast; field_simp
      _ ≤ _ := by gcongr
  have hT := (mem_li2T hz (by exact_mod_cast hcn) N).2
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖V210.Li2 z - (li2T x (ρ - x.rad) N).2.c‖ ≤
        ‖V210.Li2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ +
        ‖∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 - (li2T x (ρ - x.rad) N).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((powUp ρ (N + 1) * S / (S - ρ) : ℤ) : ℝ) + 1) / S +
          ((li2T x (ρ - x.rad) N).2.rad : ℝ) / S :=
        add_le_add (ht.trans htail) hT
    _ = _ := by push_cast; ring

/-! ### `f = A₀ − Φ` at a point -/

/-- `π` as a ball (from `3.14159265358979323846 < π < 3.14159265358979323847`). -/
def piB : B := ⟨57952155664616982739, 0, 2⟩

lemma mem_pi : Mem (Real.pi : ℂ) piB := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold Mem
  have : (Real.pi : ℂ) - piB.c = ((Real.pi - 57952155664616982739 / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [piB, c]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [piB, S]
  constructor <;> push_cast <;> linarith

/-- `A₀ = π²/20` as a ball. -/
def A0B : B := divInt (mul piB piB) 20

lemma mem_A0 : Mem (V210.A0 : ℂ) A0B := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 20) (by norm_num)
  have e : ((V210.A0 : ℝ) : ℂ) = (Real.pi : ℂ) * Real.pi / ((20 : ℤ) : ℂ) := by
    simp [V210.A0, sq]
  rw [e]
  exact this

/-- `f(u) = A₀ − Φ(u)` at the point `u = (ux + uy·i)/S`. -/
def fB (ux uy ρ : ℤ) (N : ℕ) : Option B :=
  (expB8 ⟨-uy, ux, 0⟩).bind fun e ↦ (li2B e ρ N).map fun L ↦
    add (add A0B (divInt (mul ⟨ux, uy, 0⟩ ⟨ux, uy, 0⟩) 2)) (neg (divInt L 2))

/-- The point `(ux + uy·i)/S`. -/
noncomputable def pt (ux uy : ℤ) : ℂ := ⟨(ux : ℝ) / S, (uy : ℝ) / S⟩

lemma mem_fB {ux uy ρ : ℤ} {N : ℕ} {y : B} (h : fB ux uy ρ N = some y) :
    Mem ((V210.A0 : ℂ) - V210.Phi (pt ux uy)) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hu : Mem (pt ux uy) ⟨ux, uy, 0⟩ := by simp [Mem, pt, c]
  have hiu : Mem (I * pt ux uy) ⟨-uy, ux, 0⟩ := by
    have : I * pt ux uy = B.c ⟨-uy, ux, 0⟩ := by
      apply Complex.ext <;> simp [pt, c, neg_div]
    simp [Mem, this]
  have hE := mem_expB8 hiu he
  have hLi := mem_li2B hE hL
  have := mem_add (mem_add mem_A0 (mem_divInt (mem_mul hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLi (d := 2) (by norm_num)))
  convert this using 1
  simp only [V210.Phi]
  push_cast
  ring

/-- `|w| ≥ q/S` for every `w` of the ball. -/
def absGe (x : B) (q : ℤ) : Bool := decide (0 ≤ q + x.rad ∧ (q + x.rad) ^ 2 ≤ x.re ^ 2 + x.im ^ 2)

lemma absGe_spec {w : ℂ} {x : B} (hw : Mem w x) {q : ℤ} (h : absGe x q = true) :
    (q : ℝ) / S ≤ ‖w‖ := by
  simp only [absGe, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hS := S_pos
  have hcn : ((q + x.rad : ℤ) : ℝ) / S ≤ ‖x.c‖ := by
    have hsq : (((q + x.rad : ℤ) : ℝ) / S) ^ 2 ≤ ‖x.c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : (((q + x.rad) ^ 2 : ℤ) : ℝ) ≤ ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at this
      simp only [c]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (div_nonneg (by exact_mod_cast h0) hS.le) (norm_nonneg _)
      (by norm_num)).1 hsq
  have := norm_sub_norm_le x.c (x.c - w)
  rw [sub_sub_cancel, norm_sub_rev] at this
  unfold Mem at hw
  have e : ((q + x.rad : ℤ) : ℝ) / S = (q : ℝ) / S + (x.rad : ℝ) / S := by push_cast; ring
  linarith

/-- The check `|f(u)| ≥ q/S` at `u = (ux + uy·i)/S`. -/
def chkF (ux uy q ρ : ℤ) (N : ℕ) : Bool :=
  (fB ux uy ρ N).elim false fun y ↦ absGe y q

lemma chkF_spec {ux uy q ρ : ℤ} {N : ℕ} (h : chkF ux uy q ρ N = true) :
    (q : ℝ) / S ≤ ‖(V210.A0 : ℂ) - V210.Phi (pt ux uy)‖ := by
  unfold chkF at h
  cases hf : fB ux uy ρ N with
  | none => rw [hf] at h; cases h
  | some y => rw [hf] at h; exact absGe_spec (mem_fB hf) h

/-! ### A test

`|f(u)| ≥ 1/4` at `u = 0.53999… + 0.43199…·i`, near `u₁` of Lemma P241 where `f = 1/4`
(the value there is `0.25005`); `ρ = 0.66`, 110 terms of `Li₂`. -/

example : chkF 9961162019573296332 7969029615658576937 4611686018427387904
    12175228801465209815 110 = true := by decide +kernel

end MockTheta.Ball
