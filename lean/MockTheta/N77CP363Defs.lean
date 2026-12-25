module

public import MockTheta.N77CWinDefs
public import MockTheta.N77CBox2
import Mathlib.Tactic

/-!
# The parameters of Lemmas P363 and P364 (b)

* balls of `e^{−iε}` for `ε = 15°, 20°, 30°, 40°, 50°, 60°` (`n77_c_e15`, …);
* `n77_c_P363 e`: the channels `(1, 1/50)`, `(−i, 0)` with the angle ball `e`;
* `n77_c_c363_1`–`5`: a passing box of the step `k` of the staircase `ε₁(a)` gives
  `n76_h_cert a (1/50) (ε₁(a)) (n46_W a)` on the box (by `n77_c_cert_mono` where the box reaches
  below the step);
* `n77_c_W1`, `n77_c_W2`: the window parameters of Lemma P364 (b) (`n77_c_W2` with `n77_c_box2`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-! ### Balls of `e^{−iπp/q}` -/

lemma n77_c_mem_lit {p q r i d : ℤ} (hq : 0 < q)
    (h : (expC (neg (mulI (divInt (mul piB ⟨p * S, 0, 0⟩) q)))).map
      (fun x : CBall ↦ (x.re, x.im, x.rad)) = some (r, i, d)) :
    Mem (cexp (-(((π * p / q : ℝ) : ℂ) * I))) ⟨r, i, d⟩ := by
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
  have hp : Mem ((p : ℝ) : ℂ) (⟨p * S, 0, 0⟩ : CBall) := by
    unfold Mem
    have : (⟨p * S, 0, 0⟩ : CBall).c = ((p : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c, S_pos.ne']
    rw [this, sub_self, norm_zero]; simp
  have hm := mem_expC (mem_neg (mem_mulI (mem_divInt (mem_mul mem_pi hp) hq))) hy
  have hy' : y = ⟨r, i, d⟩ := by
    obtain ⟨r', i', d'⟩ := y
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl
  rw [hy'] at hm
  convert hm using 2
  push_cast; ring

/-- `e^{−iπ/12}`. -/
def n77_c_e15 : CBall := ⟨17818186511740872223, -4774368686408090030, 1938⟩
/-- `e^{−iπ/9}`. -/
def n77_c_e20 : CBall := ⟨17334269283591052489, -6309158051982071162, 2037⟩
/-- `e^{−iπ/6}`. -/
def n77_c_e30 : CBall := ⟨15975348984942515087, -9223372036854775813, 2199⟩
/-- `e^{−2iπ/9}`. -/
def n77_c_e40 : CBall := ⟨14131025791303141753, -11857338529639097701, 2323⟩
/-- `e^{−5iπ/18}`. -/
def n77_c_e50 : CBall := ⟨11857338529639097667, -14131025791303141775, 2401⟩
/-- `e^{−iπ/3}`. -/
def n77_c_e60 : CBall := ⟨9223372036854775788, -15975348984942515102, 2457⟩

lemma n77_c_mem_e15 : Mem (cexp (-(((π / 12 : ℝ) : ℂ) * I))) n77_c_e15 := by
  have := n77_c_mem_lit (p := 1) (q := 12) (r := 17818186511740872223)
    (i := -4774368686408090030) (d := 1938)
    (by norm_num) (by decide +kernel)
  rw [show (π / 12 : ℝ) = π * ((1 : ℤ) : ℝ) / ((12 : ℤ) : ℝ) by push_cast; ring]
  exact this

lemma n77_c_mem_e20 : Mem (cexp (-(((π / 9 : ℝ) : ℂ) * I))) n77_c_e20 := by
  have := n77_c_mem_lit (p := 1) (q := 9) (r := 17334269283591052489)
    (i := -6309158051982071162) (d := 2037)
    (by norm_num) (by decide +kernel)
  rw [show (π / 9 : ℝ) = π * ((1 : ℤ) : ℝ) / ((9 : ℤ) : ℝ) by push_cast; ring]
  exact this

lemma n77_c_mem_e30 : Mem (cexp (-(((π / 6 : ℝ) : ℂ) * I))) n77_c_e30 := by
  have := n77_c_mem_lit (p := 1) (q := 6) (r := 15975348984942515087)
    (i := -9223372036854775813) (d := 2199)
    (by norm_num) (by decide +kernel)
  rw [show (π / 6 : ℝ) = π * ((1 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) by push_cast; ring]
  exact this

lemma n77_c_mem_e40 : Mem (cexp (-(((2 * π / 9 : ℝ) : ℂ) * I))) n77_c_e40 := by
  have := n77_c_mem_lit (p := 2) (q := 9) (r := 14131025791303141753)
    (i := -11857338529639097701) (d := 2323)
    (by norm_num) (by decide +kernel)
  rw [show (2 * π / 9 : ℝ) = π * ((2 : ℤ) : ℝ) / ((9 : ℤ) : ℝ) by push_cast; ring]
  exact this

lemma n77_c_mem_e50 : Mem (cexp (-(((5 * π / 18 : ℝ) : ℂ) * I))) n77_c_e50 := by
  have := n77_c_mem_lit (p := 5) (q := 18) (r := 11857338529639097667)
    (i := -14131025791303141775) (d := 2401)
    (by norm_num) (by decide +kernel)
  rw [show (5 * π / 18 : ℝ) = π * ((5 : ℤ) : ℝ) / ((18 : ℤ) : ℝ) by push_cast; ring]
  exact this

lemma n77_c_mem_e60 : Mem (cexp (-(((π / 3 : ℝ) : ℂ) * I))) n77_c_e60 := by
  have := n77_c_mem_lit (p := 1) (q := 3) (r := 9223372036854775788)
    (i := -15975348984942515102) (d := 2457)
    (by norm_num) (by decide +kernel)
  rw [show (π / 3 : ℝ) = π * ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) by push_cast; ring]
  exact this

/-! ### Lemma P363 -/

/-- The parameters of Lemma P363 for the angle ball `e`. -/
def n77_c_P363 (e : CBall) : n77_c_Par := n77_c_parC 1 50 e 40

lemma n77_c_eps1_nonneg (a : ℝ) : 0 ≤ n76_h_eps1 a := by
  have := Real.pi_pos
  unfold n76_h_eps1; split_ifs <;> positivity

lemma n77_c_c363 {e : CBall} {ε : ℝ} (he : Mem (cexp (-((ε : ℂ) * I))) e) (hε : ε ≤ π / 2)
    {cf : n77_c_Cfg} (h : n77_c_box (n77_c_P363 e) cf = true)
    (hs : ∀ a : ℝ, a * S ≤ cf.x1 → n76_h_eps1 a ≤ ε) :
    ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a) := fun a h0 h1 ↦ by
  have := n77_c_cert_of_boxG he h h0 h1
  have e : ((1 : ℤ) : ℝ) / ((50 : ℤ) : ℝ) = 1 / 50 := by norm_num
  rw [e] at this
  exact n77_c_cert_mono (n77_c_eps1_nonneg a) (hs a h1) hε this

lemma n77_c_lt_of_x1 {x1 b : ℤ} (hb : 100 * x1 < b * S) {a : ℝ} (h1 : a * S ≤ x1) :
    a < b / 100 := by
  have hS : (0 : ℝ) < S := S_pos
  have : (100 : ℝ) * x1 < b * S := by exact_mod_cast hb
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

/-- A box of the step `15°`. -/
lemma n77_c_c363_1 {cf : n77_c_Cfg} (h : n77_c_box (n77_c_P363 n77_c_e15) cf = true)
    (hb : 100 * cf.x1 < 10 * S) : ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a) :=
  n77_c_c363 n77_c_mem_e15 (by linarith [Real.pi_pos]) h fun a h1 ↦ by
    have := n77_c_lt_of_x1 hb h1
    have hp := Real.pi_pos
    unfold n76_h_eps1
    split_ifs <;> norm_num at this ⊢ <;> linarith

/-- A box of the step `20°`. -/
lemma n77_c_c363_2 {cf : n77_c_Cfg} (h : n77_c_box (n77_c_P363 n77_c_e20) cf = true)
    (hb : 100 * cf.x1 < 15 * S) : ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a) :=
  n77_c_c363 n77_c_mem_e20 (by linarith [Real.pi_pos]) h fun a h1 ↦ by
    have := n77_c_lt_of_x1 hb h1
    have hp := Real.pi_pos
    unfold n76_h_eps1
    split_ifs <;> norm_num at this ⊢ <;> linarith

/-- A box of the step `30°`. -/
lemma n77_c_c363_3 {cf : n77_c_Cfg} (h : n77_c_box (n77_c_P363 n77_c_e30) cf = true)
    (hb : 100 * cf.x1 < 20 * S) : ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a) :=
  n77_c_c363 n77_c_mem_e30 (by linarith [Real.pi_pos]) h fun a h1 ↦ by
    have := n77_c_lt_of_x1 hb h1
    have hp := Real.pi_pos
    unfold n76_h_eps1
    split_ifs <;> norm_num at this ⊢ <;> linarith

/-- A box of the step `40°`. -/
lemma n77_c_c363_4 {cf : n77_c_Cfg} (h : n77_c_box (n77_c_P363 n77_c_e40) cf = true)
    (hb : 100 * cf.x1 < 25 * S) : ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a) :=
  n77_c_c363 n77_c_mem_e40 (by linarith [Real.pi_pos]) h fun a h1 ↦ by
    have := n77_c_lt_of_x1 hb h1
    have hp := Real.pi_pos
    unfold n76_h_eps1
    split_ifs <;> norm_num at this ⊢ <;> linarith

/-- A box of the step `50°`. -/
lemma n77_c_c363_5 {cf : n77_c_Cfg} (h : n77_c_box (n77_c_P363 n77_c_e50) cf = true) :
    ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_cert a (1 / 50) (n76_h_eps1 a) (n46_W a) :=
  n77_c_c363 n77_c_mem_e50 (by linarith [Real.pi_pos]) h fun a _ ↦ by
    have hp := Real.pi_pos
    unfold n76_h_eps1
    split_ifs <;> linarith

/-! ### Lemma P364 (b) -/

/-- The window `[15°, 30°]`. -/
def n77_c_W1 : n77_c_Par := n77_c_parW n77_c_e15 n77_c_e30 40

/-- The window `[30°, 60°]`. -/
def n77_c_W2 : n77_c_Par := n77_c_parW n77_c_e30 n77_c_e60 40

lemma n77_c_cW1 {cf : n77_c_Cfg} (h : n77_c_box n77_c_W1 cf = true) :
    ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_certW a (1 / 20) (π / 12) (π / 6) (n46_W a) := fun _ h0 h1 ↦
  n77_c_certW_of_box n77_c_mem_e15 n77_c_mem_e30 h h0 h1

lemma n77_c_cW2 {cf : n77_c_Cfg} (h : n77_c_box2 n77_c_W2 cf = true) :
    ∀ a : ℝ, (cf.x0 : ℝ) ≤ a * S → a * S ≤ cf.x1 →
      n76_h_certW a (1 / 20) (π / 6) (π / 3) (n46_W a) := fun _ h0 h1 ↦ by
  obtain ⟨him, k, j, p, dd, hsh, hpt⟩ :=
    n77_c_box2_spec h n77_c_mem_e30 n77_c_mem_e60 n77_c_mem_e60 h0 h1
  refine ⟨him, k, j, p, dd, hsh, fun w hw ↦ ?_⟩
  obtain ⟨hg, h1, h2⟩ := hpt w hw
  have e : ((1 : ℤ) : ℝ) / ((20 : ℤ) : ℝ) = 1 / 20 := by norm_num
  simp only [n77_c_W2, n77_c_parW, e] at h1 h2
  exact ⟨hg, h1, h2⟩

end MockTheta.N77
