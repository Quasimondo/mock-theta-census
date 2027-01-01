module

public import MockTheta.N76SDefs
public import MockTheta.N71C3E5
public import MockTheta.N52CBP283
import Mathlib.Tactic

/-!
# v225 Lemma P285 (e): reduction of the inequalities in `σ` to polynomial checks

With `m = (1 + σ²)^{1/2}`, `φ = arctan σ`: `Re(e^{−iφ}Ξ) = (Re Ξ + σ·Im Ξ)/m` and
`γ(σ)·m = max(0, V(18σ − 1 − σ²)/36) + δ₀(1 + σ²)`, `δ₀ = 0.0007` (`n76_ss_gam_mul`). An
inequality `γ(σ) + c ≤ (a + bσ)/m` on `[0.35, 20]` with `a ≥ A`, `b ≥ B` (rationals) follows from
the positivity of `T₀ = A + Bσ − δ₀(1 + σ²)`, `T₀² − c²(1 + σ²)`, `T₁ = T₀ − V⁺(18σ − 1 − σ²)/36`
and `T₁² − c²(1 + σ²)` on `[0.35, 20]`, `V⁺ = 1.014942 ≥ V` (`n77_e_ok_spec`); these checks are
`QSeries.Ball.RatPoly.check` (exact rational arithmetic, `decide +kernel`).

For (e5), `n77_e_e5`: the interval `0.1 ≤ x̂ ≤ π/3` is cut into 50 cells `[l, r]` (`n77_e_cells`);
on a cell, `Re f + πx̂ ≥ π⁻l + (3/8)(π⁻/3 − l)²` (it increases in `x̂`), and
`Im f = (V − Cl₂(x̂))/2 ≥ (V − Cl₂(r))/2` with `Cl₂(r) ≤ r(1 − log r) + r³/72 + r⁵/2000` for
`r ≤ 4/5` (`N52.n52_cb_Cl2_le_U`; `log r ≥ q` from a ball for `e^q`), else `Im f ≥ 0`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly MockTheta.N71 MockTheta.N76

/-! ### The reduction -/

/-- `V⁺ = 1.014942`. -/
def n77_e_vu : ℚ := 507471 / 500000

/-- `T₀ = A + Bσ − δ₀(1 + σ²)`. -/
def n77_e_T0 (A B : ℚ) : List ℚ := [A - 7 / 10000, B, -(7 / 10000)]

/-- `T₁ = T₀ − V⁺(18σ − 1 − σ²)/36`. -/
def n77_e_T1 (A B : ℚ) : List ℚ :=
  [A - 7 / 10000 + n77_e_vu / 36, B - n77_e_vu / 2, -(7 / 10000) + n77_e_vu / 36]

/-- `T² − c²(1 + σ²)` for `T = t₀ + t₁σ + t₂σ²`. -/
def n77_e_sq (t0 t1 t2 c : ℚ) : List ℚ :=
  [t0 * t0 - c * c, 2 * t0 * t1, t1 * t1 + 2 * t0 * t2 - c * c, 2 * t1 * t2, t2 * t2]

/-- The four checks on `[0.35, 20]` with at most `n` bisections. -/
def n77_e_ok (A B c : ℚ) (n : ℕ) : Bool :=
  decide (0 ≤ c) && check (n77_e_T0 A B) (7 / 20) 20 n &&
    check (n77_e_sq (A - 7 / 10000) B (-(7 / 10000)) c) (7 / 20) 20 n &&
    check (n77_e_T1 A B) (7 / 20) 20 n &&
    check (n77_e_sq (A - 7 / 10000 + n77_e_vu / 36) (B - n77_e_vu / 2)
      (-(7 / 10000) + n77_e_vu / 36) c) (7 / 20) 20 n

lemma n77_e_sq_eval (t0 t1 t2 c : ℚ) (σ : ℝ) : evalR (n77_e_sq t0 t1 t2 c) σ =
    ((t0 : ℝ) + t1 * σ + t2 * σ ^ 2) ^ 2 - (c : ℝ) ^ 2 * (1 + σ ^ 2) := by
  simp only [n77_e_sq, evalR_cons, evalR_nil]; push_cast; ring

/-- `c·m < T` from `T > 0` and `T² > c²m²`. -/
lemma n77_e_lt_of_sq {c T m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hT : 0 < T)
    (h : 0 < T ^ 2 - c ^ 2 * m ^ 2) : c * m < T := by
  by_contra hn; push_neg at hn
  have := mul_le_mul hn hn hT.le (by positivity)
  nlinarith

/-- **The reduction**: if the checks succeed, then `γ(σ) + c ≤ (a + bσ)/m` for
`σ ∈ [0.35, 20]`, `a ≥ A`, `b ≥ B`. -/
theorem n77_e_ok_spec {A B c : ℚ} {n : ℕ} (h : n77_e_ok A B c n = true) {σ : ℝ}
    (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) {a b : ℝ} (ha : (A : ℝ) ≤ a) (hb : (B : ℝ) ≤ b) :
    n76_ss_gam σ + c ≤ (a + b * σ) / √(1 + σ ^ 2) := by
  simp only [n77_e_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, e0⟩, e1⟩, e2⟩, e3⟩ := h
  have hl : ((7 / 20 : ℚ) : ℝ) ≤ σ := by push_cast; linarith
  have hr : σ ≤ ((20 : ℚ) : ℝ) := by push_cast; linarith
  have f0 := check_spec e0 hl hr
  have f1 := check_spec e1 hl hr
  have f2 := check_spec e2 hl hr
  have f3 := check_spec e3 hl hr
  rw [n77_e_sq_eval] at f1 f3
  simp only [n77_e_vu] at f3
  simp only [n77_e_T0, n77_e_T1, n77_e_vu, evalR_cons, evalR_nil] at f0 f2
  push_cast at f0 f1 f2 f3 hc
  have hm := n76_ss_m_pos σ
  have hs := n76_ss_m_sq σ
  set m := √(1 + σ ^ 2)
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hS : (A : ℝ) + B * σ ≤ a + b * σ := by
    have := mul_le_mul_of_nonneg_right hb (by linarith : (0 : ℝ) ≤ σ); linarith
  have k0 := n77_e_lt_of_sq hc' hm.le (T := A + B * σ - 7 / 10000 * (1 + σ ^ 2))
    (by linarith) (by rw [hs]; convert f1 using 2; ring)
  have k1 := n77_e_lt_of_sq hc' hm.le
    (T := A + B * σ - 7 / 10000 * (1 + σ ^ 2) - 507471 / 500000 * (18 * σ - 1 - σ ^ 2) / 36)
    (by linarith) (by rw [hs]; convert f3 using 2; ring)
  rw [le_div_iff₀ hm, add_mul, n76_ss_gam_mul]
  obtain ⟨v1, v2⟩ := n76_ss_V
  rcases le_total (V210.Vcl * σ / 2 - (1 + σ ^ 2) * V210.Vcl / 36) 0 with hW | hW
  · rw [max_eq_left hW]; nlinarith
  · rw [max_eq_right hW]
    have hP : 0 ≤ 18 * σ - 1 - σ ^ 2 := by nlinarith
    have hV := mul_le_mul_of_nonneg_right v2 hP
    nlinarith

/-! ### The cells of (e5) -/

/-- `A(l) = π⁻l + (3/8)(π⁻/3 − l)²`, `π⁻ = 3.141592`. -/
def n77_e_A (l : ℚ) : ℚ :=
  3141592 / 1000000 * l + 3 / 8 * (3141592 / 3000000 - l) * (3141592 / 3000000 - l)

/-- The ball check `e^{q/10⁶} ≤ k/1000`. -/
def n77_e_logok (k : ℕ) (q : ℤ) : Bool :=
  n71_c3_reIn (expB8 (ofRat q 1000000)) 0 1 k 1000

/-- `B(r) = max(0, (V⁻ − (r(1 − q/10⁶) + r³/72 + r⁵/2000))/2)` for `r = k/1000 ≤ 4/5` if the
ball check succeeds, else `0`. -/
def n77_e_B (k : ℕ) (q : ℤ) : ℚ :=
  if k ≤ 800 ∧ 0 < k ∧ n77_e_logok k q = true then
    max 0 ((101494160640 / 10 ^ 11 - ((k / 1000 : ℚ) * (1 - q / 1000000) +
      (k / 1000 : ℚ) ^ 3 / 72 + (k / 1000 : ℚ) ^ 5 / 2000)) / 2)
  else 0

/-- One cell `[l/1000, r/1000]`. -/
def n77_e_cell (l r : ℕ) (q : ℤ) : Bool :=
  decide (100 ≤ l ∧ l < r ∧ (l / 1000 : ℚ) ≤ 3141592 / 3000000) &&
    n77_e_ok (n77_e_A (l / 1000)) (n77_e_B r q) (7 / 1000) 12

/-- A chain of cells starting at `l/1000`. -/
def n77_e_chain : ℕ → List (ℕ × ℤ) → Bool
  | _, [] => true
  | l, (r, q) :: rest => n77_e_cell l r q && n77_e_chain r rest

/-- The last point of a chain. -/
def n77_e_last : ℕ → List (ℕ × ℤ) → ℕ
  | l, [] => l
  | _, (r, _) :: rest => n77_e_last r rest

/-- The cells of (e5): right ends `r·10⁻³` and `q·10⁻⁶ ≤ log(r·10⁻³)` (`r ≤ 800`). -/
def n77_e_cells : List (ℕ × ℤ) :=
  [(140, -1966114), (180, -1714800), (220, -1514129), (260, -1347075), (300, -1203974),
    (320, -1139436), (340, -1078811), (360, -1021653), (380, -967586), (390, -941610),
    (400, -916292), (410, -891600), (420, -867502), (430, -843972), (440, -820982),
    (450, -798509), (458, -780888), (466, -763571), (474, -746549), (479, -736056),
    (484, -725672), (489, -715394), (494, -705221), (499, -695151), (504, -685181),
    (509, -675309), (514, -665534), (519, -655853), (524, -646265), (529, -636768),
    (537, -621759), (545, -606971), (553, -592399), (563, -574477), (573, -556871),
    (583, -539570), (593, -522562), (613, -489392), (633, -457286), (653, -426180),
    (693, -366727), (733, -310611), (773, -257478), (813, 0), (853, 0), (893, 0), (933, 0),
    (973, 0), (1013, 0), (1053, 0)]

lemma n77_e_cells_ok : n77_e_chain 100 n77_e_cells = true := by decide +kernel

lemma n77_e_last_cells : n77_e_last 100 n77_e_cells = 1053 := by decide

/-- `Re f + πx̂ ≥ A(l)` on `[l, π/3]`. -/
lemma n77_e_A_le {l : ℚ} {y : ℝ} (hl0 : 0 ≤ l) (hl : (l : ℝ) ≤ y) (hy : y ≤ π / 3)
    (hl3 : l ≤ 3141592 / 3000000) :
    (n77_e_A l : ℝ) ≤ 3 / 8 * (y - π / 3) ^ 2 + π * y := by
  have hA : (n77_e_A l : ℝ) = 3141592 / 1000000 * l +
      3 / 8 * (3141592 / 3000000 - l) * (3141592 / 3000000 - l) := by
    simp [n77_e_A]
  have hl3' : (l : ℝ) ≤ 3141592 / 3000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hl3; push_cast at this; exact this
  have hL : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  rw [hA]
  set L := (l : ℝ)
  have hp := Real.pi_gt_d6
  have h1 : 3 / 8 * (π / 3 - L) ^ 2 + π * L ≤ 3 / 8 * (y - π / 3) ^ 2 + π * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (show 0 ≤ π - 3 / 8 * (2 * π / 3 - y - L) by
      nlinarith)]
  have h2 : (3141592 / 3000000 - L) * (3141592 / 3000000 - L) ≤ (π / 3 - L) ^ 2 := by
    rw [← pow_two]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

lemma n77_e_logok_spec {k : ℕ} {q : ℤ} (h : n77_e_logok k q = true) :
    Real.exp (q / 1000000) ≤ k / 1000 := by
  unfold n77_e_logok at h
  have hm : Mem ((q : ℂ) / ((1000000 : ℤ) : ℂ)) (ofRat q 1000000) := mem_ofRat q (by norm_num)
  cases he : expB8 (ofRat q 1000000) with
  | none => rw [he] at h; cases h
  | some y =>
    rw [he] at h
    have := (n71_c3_reIn_spec (mem_expB8 hm he) (by norm_num) (by norm_num) h).2
    have e1 : (q : ℂ) / ((1000000 : ℤ) : ℂ) = ((q / 1000000 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, ← Complex.ofReal_exp, Complex.ofReal_re] at this
    push_cast at this
    exact this

/-- `Im f ≥ B(r)` on `[0.1, r] ∩ [0, π/3]`. -/
lemma n77_e_B_le (k : ℕ) (q : ℤ) {y : ℝ} (hy0 : 0 < y) (hr : y ≤ (k : ℝ) / 1000)
    (hy : y ≤ π / 3) : (n77_e_B k q : ℝ) ≤ (V210.Vcl - V189.Cl2 y) / 2 := by
  have hp := Real.pi_gt_d6
  obtain ⟨v1, v2⟩ := n76_ss_V
  have hπ3 : π / 3 ∈ Icc 0 (π / 3) := ⟨by positivity, le_rfl⟩
  have hy0' : y ∈ Icc 0 (π / 3) := ⟨hy0.le, hy⟩
  have h0 : V189.Cl2 y ≤ V210.Vcl := V210.Vcl_eq ▸ V189.Cl2_monotoneOn hy0' hπ3 hy
  unfold n77_e_B
  split_ifs with hc
  · obtain ⟨hk8, hk0, hs⟩ := hc
    push_cast
    refine max_le (by linarith) ?_
    have hk8' : (k : ℝ) ≤ 800 := by exact_mod_cast hk8
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    set r := (k : ℝ) / 1000 with hrdef
    have hr0 : 0 < r := by positivity
    have hr8 : r ≤ 4 / 5 := by rw [hrdef]; linarith
    have hmono : V189.Cl2 y ≤ V189.Cl2 r :=
      V189.Cl2_monotoneOn hy0' ⟨hr0.le, by linarith⟩ hr
    have hU := N52.n52_cb_Cl2_le_U hr0 hr8
    rw [N52.n52_cb_U] at hU
    have hlog : (q : ℝ) / 1000000 ≤ Real.log r := by
      rw [Real.le_log_iff_exp_le hr0]
      exact n77_e_logok_spec hs
    have := mul_le_mul_of_nonneg_left hlog hr0.le
    nlinarith
  · push_cast; linarith

/-- The inequality of (e5) at `x̂ = y`, in the form of the checks. -/
def n77_e_P (y : ℝ) : Prop :=
  ∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → y ≤ π / 3 →
    n76_ss_gam σ + 7 / 1000 ≤ (3 / 8 * (y - π / 3) ^ 2 + π * y +
      (V210.Vcl - V189.Cl2 y) / 2 * σ) / √(1 + σ ^ 2)

lemma n77_e_cell_spec {l r : ℕ} {q : ℤ} (h : n77_e_cell l r q = true) {y : ℝ}
    (hl : (l : ℝ) / 1000 ≤ y) (hr : y ≤ (r : ℝ) / 1000) : n77_e_P y := by
  intro σ h0 h1 hy
  simp only [n77_e_cell, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl1, -, hl3⟩, hok⟩ := h
  have hl1' : (100 : ℝ) ≤ l := by exact_mod_cast hl1
  have hy0 : 0 < y := by
    have : (0 : ℝ) < l / 1000 := by positivity
    linarith
  have := n77_e_ok_spec hok h0 h1 (n77_e_A_le (by positivity) (by push_cast; exact hl) hy hl3)
    (n77_e_B_le r q hy0 hr hy)
  push_cast at this
  exact this

lemma n77_e_chain_spec : ∀ (L : List (ℕ × ℤ)) (l : ℕ), n77_e_chain l L = true → L ≠ [] →
    ∀ y : ℝ, (l : ℝ) / 1000 ≤ y → y ≤ (n77_e_last l L : ℝ) / 1000 → n77_e_P y
  | [], _, _, h, _, _, _ => absurd rfl h
  | (r, q) :: rest, l, hc, _, y, hl, hy => by
    simp only [n77_e_chain, Bool.and_eq_true] at hc
    rcases le_total y ((r : ℝ) / 1000) with h | h
    · exact n77_e_cell_spec hc.1 hl h
    · cases rest with
      | nil => simp only [n77_e_last] at hy; exact n77_e_cell_spec hc.1 hl hy
      | cons s rest' =>
        exact n77_e_chain_spec (s :: rest') r hc.2 (List.cons_ne_nil _ _) y h hy

/-- **(e5)** For `0.35 ≤ σ ≤ 20` and real `x` with `0.1 ≤ x̂ = x + π/2 ≤ π/3`:
`γ(σ) + 0.007 ≤ Re(e^{−iφ}f(x)) + π·x̂·cos φ`, `φ = arctan σ`. -/
theorem n77_e_e5 {σ : ℝ} (h0 : 0.35 ≤ σ) (h1 : σ ≤ 20) {x : ℝ} (hx1 : 0.1 ≤ x + π / 2)
    (hx2 : x + π / 2 ≤ π / 3) :
    n76_ss_gam σ + 0.007 ≤
      n76_ss_rot σ (n71_fi x) + π * (x + π / 2) * Real.cos (Real.arctan σ) := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  have hf : n71_fi x = ((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
      (((V210.Vcl - V189.Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I :=
    N48.n48_fform (by linarith) (by linarith)
  have hP := n77_e_chain_spec n77_e_cells 100 n77_e_cells_ok (by simp [n77_e_cells])
    (x + π / 2) (by norm_num; linarith) (by rw [n77_e_last_cells]; push_cast; linarith)
    σ h0 h1 hx2
  rw [n76_ss_rot_eq, Real.cos_arctan, hf]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have ex : x + π / 6 = x + π / 2 - π / 3 := by ring
  rw [ex]
  have hm := n76_ss_m_pos σ
  norm_num at hP ⊢
  convert hP using 1
  field_simp
  ring

end MockTheta.N77
