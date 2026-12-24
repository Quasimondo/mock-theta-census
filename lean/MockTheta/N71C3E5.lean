module

public import MockTheta.N71C3Core
public import MockTheta.N48FP245
import Mathlib.Tactic

/-!
# Lemma P269 (e5) of v218: `Re(e^{−iφ}f(x)) + π·x̂·cos φ ≥ γ + 0.18`

For real `x` with `0.19 ≤ x̂ = x + π/2 ≤ π/3`: `f(x) = (3/8)(x̂ − π/3)² + (i/2)(V − Cl₂(x̂))`
(`N48.n48_fform`). The interval of `x̂` is cut at `l_k = 0.19 + k/50` (`k = 0, …, 42`); on
`[l_k, l_k + 1/50]`:

* `Re f + πx̂ ≥ A_k = π⁻l_k + (3/8)(π⁻/3 − l_k)²`, `π⁻ = 3.141592` (`n71_c3_A_le`: the function
  increases in `x̂`);
* `Im f ≥ B_k = max(0, (1.01494 − r(1 − q_k))/2)`, `r = l_k + 1/50`, where `q_k ≤ log(2 sin(r/2))`
  is certified by balls (`n71_c3_sinok`), from `Cl₂(x̂) ≤ Cl₂(r) ≤ r(1 − log(2 sin(r/2)))`;
  `B_k = 0` for `r > 1.0471`, from `Cl₂(x̂) ≤ Cl₂(π/3) = V` (`n71_c3_B_le`).

Then `n71_c3_ok_spec` with `k = 0.2` (one `decide +kernel` for the 43 intervals).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly

/-- Upper bound of the real part and lower bound of the imaginary part from a ball. -/
lemma n71_c3_mem_bounds {w : ℂ} {y : CBall} (hw : Mem w y) :
    w.re ≤ ((y.re : ℝ) + y.rad) / S ∧ ((y.im : ℝ) - y.rad) / S ≤ w.im := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm (w - y.c)).trans hw)).2
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm (w - y.c)).trans hw)).1
  simp only [Complex.sub_re, Complex.sub_im, CBall.c] at h1 h2
  constructor
  · rw [add_div]; linarith
  · rw [sub_div]; linarith

/-- `Re(upper) < 2·Im(lower)` for two balls. -/
def n71_c3_lt2 : Option CBall → Option CBall → Bool
  | some e, some s => decide (e.re + e.rad < 2 * (s.im - s.rad))
  | _, _ => false

lemma n71_c3_lt2_spec {oe os : Option CBall} (h : n71_c3_lt2 oe os = true) :
    ∃ e s, oe = some e ∧ os = some s ∧ e.re + e.rad < 2 * (s.im - s.rad) := by
  match oe, os, h with
  | some e, some s, h => exact ⟨e, s, rfl, rfl, by simpa [n71_c3_lt2] using h⟩

/-- The ball check `e^{p/10⁶} < 2 sin((21 + 2k)/200)`. -/
def n71_c3_sinok (p : ℤ) (k : ℕ) : Bool :=
  n71_c3_lt2 (expB8 (ofRat p 1000000)) (expB8 (mulI (ofRat (21 + 2 * (k : ℤ)) 200)))

lemma n71_c3_sinok_spec {p : ℤ} {k : ℕ} (h : n71_c3_sinok p k = true) :
    Real.exp (p / 1000000) < 2 * Real.sin ((21 + 2 * k) / 200) := by
  obtain ⟨e, s, he, hs, h⟩ := n71_c3_lt2_spec h
  have hE := (n71_c3_mem_bounds (mem_expB8 (mem_ofRat p (by norm_num)) he)).1
  have hS := (n71_c3_mem_bounds (mem_expB8 (mem_mulI (mem_ofRat (21 + 2 * (k : ℤ))
    (by norm_num))) hs)).2
  have e1 : (p : ℂ) / ((1000000 : ℤ) : ℂ) = ((p / 1000000 : ℝ) : ℂ) := by push_cast; ring
  have e2 : I * (((21 + 2 * (k : ℤ) : ℤ) : ℂ) / ((200 : ℤ) : ℂ)) =
      (((21 + 2 * k) / 200 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, ← Complex.ofReal_exp, Complex.ofReal_re] at hE
  rw [e2, Complex.exp_ofReal_mul_I_im] at hS
  have hS' := S_pos
  have h' : ((e.re : ℝ) + e.rad) < 2 * ((s.im : ℝ) - s.rad) := by exact_mod_cast h
  have : ((e.re : ℝ) + e.rad) / S < 2 * (((s.im : ℝ) - s.rad) / S) := by
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right hS']; exact h'
  linarith

/-- `l_k = 0.19 + k/50`. -/
def n71_c3_l (k : ℕ) : ℚ := 19 / 100 + k / 50

/-- `A_k = π⁻l_k + (3/8)(π⁻/3 − l_k)²`, `π⁻ = 3.141592`. -/
def n71_c3_A (k : ℕ) : ℚ :=
  3141592 / 1000000 * n71_c3_l k +
    3 / 8 * (3141592 / 3000000 - n71_c3_l k) * (3141592 / 3000000 - n71_c3_l k)

/-- `B_k = max(0, (1.01494 − r(1 − p/10⁶))/2)`, `r = l_k + 1/50`, if `r ≤ 1.0471` and the ball
check succeeds, else `0`. -/
def n71_c3_B (p : ℤ) (k : ℕ) : ℚ :=
  if n71_c3_l k + 1 / 50 ≤ 10471 / 10000 ∧ n71_c3_sinok p k = true then
    max 0 ((101494 / 100000 - (n71_c3_l k + 1 / 50) * (1 - p / 1000000)) / 2)
  else 0

/-- The values `q_k·10⁶` (`q_k ≤ log(2 sin(r_k/2))`). -/
def n71_c3_qs : List ℤ :=
  [-1562487, -1471883, -1388901, -1312374, -1241382, -1175192, -1113206, -1054933, -999964,
    -947956, -898614, -851688, -806961, -764245, -723376, -684207, -646611, -610475, -575695,
    -542181, -509850, -478630, -448451, -419254, -390982, -363585, -337016, -311232, -286194,
    -261865, -238211, -215202, -192808, -171002, -149760, -129058, -108873, -89186, -69977,
    -51228, -32923, -15044, 0]

/-- The checks on the 43 intervals. -/
def n71_c3_e5ok : Bool :=
  (List.range 43).all fun k ↦ decide (n71_c3_l k ≤ 3141592 / 3000000) &&
    n71_c3_ok (n71_c3_A k) (n71_c3_B (n71_c3_qs.getD k 0) k) (1 / 5) 12

lemma n71_c3_e5ok_true : n71_c3_e5ok = true := by decide +kernel

lemma n71_c3_l_cast (k : ℕ) : (n71_c3_l k : ℝ) = 19 / 100 + k / 50 := by
  simp [n71_c3_l]

/-- `Re f + πx̂ ≥ A_k` on `[l_k, π/3]`. -/
lemma n71_c3_A_le {k : ℕ} {y : ℝ} (hl : (n71_c3_l k : ℝ) ≤ y) (hy : y ≤ π / 3)
    (hl3 : n71_c3_l k ≤ 3141592 / 3000000) :
    (n71_c3_A k : ℝ) ≤ 3 / 8 * (y - π / 3) ^ 2 + π * y := by
  have hA : (n71_c3_A k : ℝ) = 3141592 / 1000000 * n71_c3_l k +
      3 / 8 * (3141592 / 3000000 - n71_c3_l k) * (3141592 / 3000000 - n71_c3_l k) := by
    simp [n71_c3_A]
  have hl3' : (n71_c3_l k : ℝ) ≤ 3141592 / 3000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hl3; push_cast at this; exact this
  have hL : (0 : ℝ) ≤ n71_c3_l k := by rw [n71_c3_l_cast]; positivity
  rw [hA]
  set L := (n71_c3_l k : ℝ)
  have hp := Real.pi_gt_d6
  have h1 : 3 / 8 * (π / 3 - L) ^ 2 + π * L ≤ 3 / 8 * (y - π / 3) ^ 2 + π * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ π - 3 / 8 * (2 * π / 3 - y - L) by
      nlinarith)]
  have h2 : (3141592 / 3000000 - L) * (3141592 / 3000000 - L) ≤ (π / 3 - L) ^ 2 := by
    rw [← pow_two]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- `Im f ≥ B_k` on `[l_k, l_k + 1/50] ∩ [0, π/3]`. -/
lemma n71_c3_B_le (hV : 1.01494 ≤ V210.Vcl) (p : ℤ) {k : ℕ} {y : ℝ}
    (hl : (n71_c3_l k : ℝ) ≤ y) (hr : y ≤ (n71_c3_l k : ℝ) + 1 / 50) (hy : y ≤ π / 3) :
    (n71_c3_B p k : ℝ) ≤ (V210.Vcl - V189.Cl2 y) / 2 := by
  have hp := Real.pi_gt_d6
  have hL : (19 / 100 : ℝ) ≤ n71_c3_l k := by
    rw [n71_c3_l_cast]; have : (0 : ℝ) ≤ k / 50 := by positivity
    linarith
  have hπ3 : π / 3 ∈ Icc 0 (π / 3) := ⟨by positivity, le_rfl⟩
  have hy0 : y ∈ Icc 0 (π / 3) := ⟨by linarith, hy⟩
  have h0 : V189.Cl2 y ≤ V210.Vcl := V210.Vcl_eq ▸ V189.Cl2_monotoneOn hy0 hπ3 hy
  unfold n71_c3_B
  split_ifs with hc
  · obtain ⟨hr1, hs⟩ := hc
    push_cast
    refine max_le (by linarith) ?_
    have hr1' : (n71_c3_l k : ℝ) + 1 / 50 ≤ 10471 / 10000 := by
      have := (Rat.cast_le (K := ℝ)).2 hr1; push_cast at this; exact this
    set r := (n71_c3_l k : ℝ) + 1 / 50
    have hrπ : r ≤ π / 3 := by linarith
    have hr0 : 0 < r := by linarith
    have hmono : V189.Cl2 y ≤ V189.Cl2 r :=
      V189.Cl2_monotoneOn hy0 ⟨hr0.le, hrπ⟩ hr
    have hsmall := V189.Cl2_le_small hr0 hrπ
    have hsin := n71_c3_sinok_spec hs
    have er : ((21 : ℝ) + 2 * k) / 200 = r / 2 := by
      simp only [r, n71_c3_l_cast]; ring
    rw [er] at hsin
    have hlog : (p : ℝ) / 1000000 ≤ Real.log (2 * Real.sin (r / 2)) := by
      rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos ((p : ℝ) / 1000000)])]
      exact hsin.le
    have := mul_le_mul_of_nonneg_left hlog hr0.le
    nlinarith
  · push_cast; linarith

/-- **(e5)** For `0.4 ≤ σ ≤ 8` and real `x` with `0.19 ≤ x̂ = x + π/2 ≤ π/3`, given
`V ≥ 1.01494`: `γ(σ) + 0.18 ≤ Re(e^{−iφ}f(x)) + π·x̂·cos φ`, `φ = arctan σ`. -/
theorem n71_c3_e5 (hV : 1.01494 ≤ V210.Vcl) {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) {x : ℝ}
    (h1 : 0.19 ≤ x + π / 2) (h2 : x + π / 2 ≤ π / 3) :
    n71_gam σ + 0.18 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi x).re +
      π * (x + π / 2) * Real.cos (Real.arctan σ) := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hf : n71_fi x = ((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
      (((V210.Vcl - V189.Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I :=
    N48.n48_fform (by linarith) (by linarith)
  rw [n71_c3_rot_re, Real.cos_arctan, hf]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  set y := x + π / 2 with hy
  have ex : x + π / 6 = y - π / 3 := by rw [hy]; ring
  rw [ex]
  -- the interval
  set k := ⌊(y - 0.19) * 50⌋₊ with hk
  have hk0 : (k : ℝ) ≤ (y - 0.19) * 50 := Nat.floor_le (by linarith)
  have hk1 : (y - 0.19) * 50 < k + 1 := Nat.lt_floor_add_one _
  have hk43 : k < 43 := by
    have : (k : ℝ) < 43 := by linarith
    exact_mod_cast this
  have hall := n71_c3_e5ok_true
  unfold n71_c3_e5ok at hall
  rw [List.all_eq_true] at hall
  have hkk := hall k (List.mem_range.2 hk43)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkk
  have hl : (n71_c3_l k : ℝ) ≤ y := by rw [n71_c3_l_cast]; linarith
  have hr : y ≤ (n71_c3_l k : ℝ) + 1 / 50 := by rw [n71_c3_l_cast]; linarith
  have h := n71_c3_ok_spec hkk.2 hσ (a := 3 / 8 * (y - π / 3) ^ 2 + π * y)
    (b := (V210.Vcl - V189.Cl2 y) / 2) (n71_c3_A_le hl h2 hkk.1)
    (n71_c3_B_le hV _ hl hr h2)
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  norm_num at h ⊢
  convert h using 1
  field_simp
  ring

end MockTheta.N71
