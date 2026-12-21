module

public import QSeries.Ball.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Ball arithmetic in `ℂ`: power series

On top of `QSeries.Ball.Basic`:

* `e^z`: `expB` (64 terms, for `‖z‖ ≤ 1/2`, with the remainder from `Complex.exp_bound`) and
  `expB8` (`(e^{z/8})⁸`, for `|Re z| + |Im z| ≤ 4`);
* the series `Σ_{j≥0} z^{j+1}/(j+1)^e` (`serB`, `N` terms plus the geometric tail, on a ball
  inside `‖z‖ ≤ ρ/S < 1`): `polylogSeries e z`, which is `Li₂(z)` for `e = 2`, and
  `−log(1 − z)` for `e = 1` (`mem_serB_neg_log`);
* polynomials by Horner's rule (`polyB`).

Each `…B` returns `Option CBall` (`none` when its precondition fails), with a lemma
`mem_…B : Mem z x → …B x = some y → Mem (f z) y`. The examples at the end show the pattern: a
`Bool` check evaluated by `decide +kernel`, and a real inequality derived from it.

Source: the mock theta census formalisation (`MockTheta/Ball.lean`, `MockTheta/BallF.lean`).
-/

@[expose] public section

open Complex Finset

namespace QSeries.Ball

open CBall

/-! ### The exponential -/


/-- One step of `expT`. -/
def expStep (x : CBall) (m : ℕ) (p : CBall × CBall) : CBall × CBall :=
  (divInt (mul p.1 x) ((m : ℤ) + 1), add p.2 p.1)

/-- `(z^m/m!, Σ_{j<m} z^j/j!)` as balls. -/
def expT (x : CBall) : ℕ → CBall × CBall
  | 0 => (one, zero)
  | m + 1 => expStep x m (expT x m)

lemma expT_succ (x : CBall) (m : ℕ) : expT x (m + 1) = expStep x m (expT x m) := rfl

lemma c_rad (s : CBall) (r : ℤ) : (⟨s.re, s.im, r⟩ : CBall).c = s.c := rfl

lemma mem_expT {z : ℂ} {x : CBall} (hz : Mem z x) (m : ℕ) :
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
def expB (x : CBall) : Option CBall :=
  if 2 * (nab x.re + nab x.im + x.rad) ≤ S then
    some ⟨(expT x 64).2.re, (expT x 64).2.im, (expT x 64).2.rad + 1⟩
  else none

lemma mem_expB {z : ℂ} {x y : CBall} (hz : Mem z x) (h : expB x = some y) : Mem (cexp z) y := by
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
def expB8 (x : CBall) : Option CBall :=
  (expB (divInt x 8)).map fun e ↦ let e2 := mul e e; let e4 := mul e2 e2; mul e4 e4

lemma mem_expB8 {z : ℂ} {x y : CBall} (hz : Mem z x) (h : expB8 x = some y) :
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

/-! ### Series `Σ z^{j+1}/(j+1)^e` -/

/-- One step of `serT`. -/
def serStep (x : CBall) (k : ℤ) (e : ℕ) (m : ℕ) (p : CBall × CBall) : CBall × CBall :=
  (mulG p.1 x (nab p.1.re + nab p.1.im) k, add p.2 (divInt p.1 (((m : ℤ) + 1) ^ e)))

/-- `(z^{m+1}, Σ_{j<m} z^{j+1}/(j+1)^e)` as balls. -/
def serT (x : CBall) (k : ℤ) (e : ℕ) : ℕ → CBall × CBall
  | 0 => (x, zero)
  | m + 1 => serStep x k e m (serT x k e m)

lemma serT_succ (x : CBall) (k : ℤ) (e m : ℕ) :
    serT x k e (m + 1) = serStep x k e m (serT x k e m) := rfl

lemma mem_serT {z : ℂ} {x : CBall} (hz : Mem z x) {k : ℤ} (hk : ‖x.c‖ ≤ (k : ℝ) / S) (e m : ℕ) :
    Mem (z ^ (m + 1)) (serT x k e m).1 ∧
      Mem (∑ j ∈ range m, z ^ (j + 1) / ((j : ℂ) + 1) ^ e) (serT x k e m).2 := by
  induction m with
  | zero => exact ⟨by simpa [serT] using hz, by simpa [serT] using mem_zero⟩
  | succ m ih =>
    rw [serT_succ]
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; exact mem_mulG ih.1 hz (norm_c_le _) hk
    · rw [sum_range_succ]
      have := mem_divInt ih.1 (d := ((m : ℤ) + 1) ^ e) (by positivity)
      push_cast at this
      exact mem_add ih.2 this

lemma ser_tail {a : ℕ → ℂ} {L : ℂ} (h : HasSum a L) {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hb : ∀ j, ‖a j‖ ≤ ρ ^ (j + 1)) (N : ℕ) :
    ‖L - ∑ j ∈ range N, a j‖ ≤ ρ ^ (N + 1) / (1 - ρ) := by
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one h0 hρ).mul_left (ρ ^ (N + 1))
  refine (tsum_of_norm_bounded hg fun i ↦ ?_).trans (le_of_eq (by ring))
  refine (hb _).trans (le_of_eq ?_)
  ring

lemma norm_ser_term_le (z : ℂ) (e j : ℕ) : ‖z ^ (j + 1) / ((j : ℂ) + 1) ^ e‖ ≤ ‖z‖ ^ (j + 1) := by
  rw [norm_div, norm_pow, norm_pow]
  have h1 : 1 ≤ ‖(j : ℂ) + 1‖ := by
    rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos _
  exact div_le_self (by positivity) (one_le_pow₀ h1)

/-- `Σ_{j≥0} z^{j+1}/(j+1)^e` on a ball inside `‖z‖ ≤ ρ/S < 1`: `N` terms and the tail. -/
def serB (x : CBall) (ρ : ℤ) (N e : ℕ) : Option CBall :=
  if 0 ≤ x.rad ∧ x.rad ≤ ρ ∧ ρ < S ∧ x.re ^ 2 + x.im ^ 2 ≤ (ρ - x.rad) ^ 2 then
    some ⟨(serT x (ρ - x.rad) e N).2.re, (serT x (ρ - x.rad) e N).2.im,
      (serT x (ρ - x.rad) e N).2.rad + powUp ρ (N + 1) * S / (S - ρ) + 1⟩
  else none

lemma mem_serB {z : ℂ} {x y : CBall} (hz : Mem z x) {ρ : ℤ} {N e : ℕ} {L : ℂ}
    (hL : ‖z‖ < 1 → HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1) ^ e) L)
    (h : serB x ρ N e = some y) : Mem L y := by
  unfold serB at h
  split_ifs at h with hc
  cases h
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hc
  have hS := S_pos
  have hρ0 : 0 ≤ ρ := hr0.trans hr1
  have hρS : (ρ : ℝ) < S := by exact_mod_cast hr2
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
  have ht := ser_tail (hL (hzn.trans_lt hρ1)) (by positivity) hρ1
    (fun j ↦ (norm_ser_term_le z e j).trans (pow_le_pow_left₀ (norm_nonneg _) hzn _)) N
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
  have hT := (mem_serT hz (by exact_mod_cast hcn) e N).2
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖L - (serT x (ρ - x.rad) e N).2.c‖ ≤
        ‖L - ∑ j ∈ range N, z ^ (j + 1) / ((j : ℂ) + 1) ^ e‖ +
        ‖∑ j ∈ range N, z ^ (j + 1) / ((j : ℂ) + 1) ^ e - (serT x (ρ - x.rad) e N).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((powUp ρ (N + 1) * S / (S - ρ) : ℤ) : ℝ) + 1) / S +
          ((serT x (ρ - x.rad) e N).2.rad : ℝ) / S :=
        add_le_add (ht.trans htail) hT
    _ = _ := by push_cast; ring

/-! ### The polylogarithm series -/

/-- `Σ_{j≥0} z^{j+1}/(j+1)^e`: the polylogarithm `Li_e(z)` for `‖z‖ < 1` (`Li₂` for `e = 2`;
`−log(1 − z)` for `e = 1`). -/
noncomputable def polylogSeries (e : ℕ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, z ^ (j + 1) / ((j : ℂ) + 1) ^ e

lemma hasSum_polylogSeries (e : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1) ^ e) (polylogSeries e z) := by
  refine (Summable.of_norm_bounded (g := fun j : ℕ ↦ ‖z‖ ^ (j + 1)) ?_ fun j ↦ ?_).hasSum
  · simpa [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right ‖z‖
  · exact norm_ser_term_le z e j

/-- `polylogSeries e z` on a ball inside `‖z‖ ≤ ρ/S < 1`. -/
lemma mem_serB_polylog {z : ℂ} {x y : CBall} (hz : Mem z x) {ρ : ℤ} {N e : ℕ}
    (h : serB x ρ N e = some y) : Mem (polylogSeries e z) y :=
  mem_serB hz (fun h1 ↦ hasSum_polylogSeries e h1) h

/-- `−log(1 − z)` on a ball inside `‖z‖ ≤ ρ/S < 1` (`e = 1`). -/
lemma mem_serB_neg_log {z : ℂ} {x y : CBall} (hz : Mem z x) {ρ : ℤ} {N : ℕ}
    (h : serB x ρ N 1 = some y) : Mem (-Complex.log (1 - z)) y :=
  mem_serB hz (fun h1 ↦ by simpa using Complex.hasSum_taylorSeries_neg_log' h1) h

/-! ### Polynomials -/

/-- `c₀ + c₁s + ⋯` by Horner's rule. -/
noncomputable def polyC (cs : List ℂ) (s : ℂ) : ℂ := cs.foldr (fun c acc ↦ c + acc * s) 0

/-- `c₀ + c₁x + ⋯` by Horner's rule, on balls. -/
def polyB (cs : List CBall) (x : CBall) : CBall := cs.foldr (fun c acc ↦ add c (mul acc x)) zero

lemma mem_polyB {z : ℂ} {x : CBall} (hz : Mem z x) (cs : List CBall) (hc : ∀ c ∈ cs, 0 ≤ c.rad) :
    Mem (polyC (cs.map CBall.c) z) (polyB cs x) := by
  induction cs with
  | nil => simpa [polyC, polyB] using mem_zero
  | cons a cs ih =>
    simp only [polyC, polyB, List.map_cons, List.foldr_cons] at ih ⊢
    have ha : Mem a.c a := by
      unfold Mem; rw [sub_self, norm_zero]
      exact div_nonneg (by exact_mod_cast hc a (by simp)) S_pos.le
    exact mem_add ha (mem_mul (ih fun c h ↦ hc c (by simp [h])) hz)


/-! ### Examples

The pattern: a `Bool` check on integers, evaluated in the kernel by `decide +kernel`, and its
`…_spec` lemma turning it into a statement about complex numbers. -/

/-- `‖e^{1/2}‖ ≥ 1.6487`: `expB8` on a ball around `1/2`, then `absGe`. -/
example : (16487 : ℝ) / 10000 ≤ ‖cexp (1 / 2)‖ := by
  have hm : Mem (((1 : ℤ) : ℂ) / ((2 : ℤ) : ℂ)) (ofRat 1 2) := mem_ofRat 1 (by norm_num)
  have hc : (expB8 (ofRat 1 2)).elim false (fun y ↦ absGe y 30413146954324937750) = true := by
    decide +kernel
  cases he : expB8 (ofRat 1 2) with
  | none => rw [he] at hc; cases hc
  | some y =>
    rw [he] at hc
    have h := absGe_spec (mem_expB8 hm he) hc
    push_cast at h
    refine le_trans ?_ h
    norm_num [S]

/-- `‖Li₂(1/2)‖ ≤ 0.5823` (`Li₂(1/2) = π²/12 − (log 2)²/2 = 0.58224…`): 80 terms of the series
and the geometric tail, then `absLe`. -/
example : ‖polylogSeries 2 (1 / 2)‖ ≤ (5823 : ℝ) / 10000 := by
  have hm : Mem (((1 : ℤ) : ℂ) / ((2 : ℤ) : ℂ)) (ofRat 1 2) := mem_ofRat 1 (by norm_num)
  have hc : (serB (ofRat 1 2) 9223372036854775809 80 2).elim false
      (fun y ↦ absLe y 10741539074121071905) = true := by
    decide +kernel
  cases he : serB (ofRat 1 2) 9223372036854775809 80 2 with
  | none => rw [he] at hc; cases hc
  | some y =>
    rw [he] at hc
    have h := absLe_spec (mem_serB_polylog hm he) hc
    push_cast at h
    refine h.trans ?_
    norm_num [S]

end QSeries.Ball
