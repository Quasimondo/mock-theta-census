module

public import MockTheta.LemmaP240Check
import Mathlib.Tactic

/-!
# v210, Lemma P240 (a): the analytic bounds and the checks

For `f = A₀ − Φ` (`V210.fF`) on the closed rectangle `Ḡ = [−0.8, 0.8] × [0.005, 1.3]`:

* `|f′| ≤ 6` on `Ḡ` (`z6_norm_fD_le`), so `f` is `6`-Lipschitz on the convex set `Ḡ`;
* near the double zero, `f(u₀ + h) ≠ 0` for `0 < |h| ≤ 0.2` (`z6_disc`): with
  `c = f″(u₀) = 1 + φ/2`, `|f(u₀ + h) − ch²/2| ≤ 0.82|h|²` and `c/2 > 0.9`, because
  `|f″(u₀ + w) − c| ≤ 0.82` for `|w| ≤ 0.2`;
* checks in ball arithmetic: `f` at a point with the dilogarithm series cut after `N` terms and
  the tail `ρ^{N+1}/((N + 1)²(1 − ρ))` (`z6_chk`); points on the three edges `Im u = 0.005`,
  `Re u = 0.8`, `Im u = 1.3` with `|f| ≥ 0.27 + 6·(half length)` (`z6_bot`, `z6_right`,
  `z6_top`); and a quadtree on `[0, 0.8] × [0.005, 1.3]` whose leaves lie in the disc
  `|u − u₀| ≤ 0.2` or have `|f(centre)| > 6·radius` (`z6_treeOK`).

The argument principle is not used: the zeros are excluded cell by cell.
-/

@[expose] public section

open Complex Finset Metric Real

namespace MockTheta.Z6

open MockTheta.Ball MockTheta.Ball.B MockTheta.V210

/-! ### The closed rectangle and the Lipschitz bound -/

/-- The closed rectangle `Ḡ = [−0.8, 0.8] × [0.005, 1.3]`. -/
def z6_Gbar : Set ℂ := {u | -0.8 ≤ u.re ∧ u.re ≤ 0.8 ∧ 0.005 ≤ u.im ∧ u.im ≤ 1.3}

lemma z6_convex : Convex ℝ z6_Gbar := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  simp only [z6_Gbar, Set.mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.re + 0.8),
      mul_nonneg hb (by linarith : 0 ≤ y.re + 0.8)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 0.8 - x.re),
      mul_nonneg hb (by linarith : 0 ≤ 0.8 - y.re)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.im - 0.005),
      mul_nonneg hb (by linarith : 0 ≤ y.im - 0.005)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1.3 - x.im),
      mul_nonneg hb (by linarith : 0 ≤ 1.3 - y.im)]

lemma z6_im_pos {u : ℂ} (hu : u ∈ z6_Gbar) : 0 < u.im := by linarith [hu.2.2.1]

lemma z6_exp_six : (202 : ℝ) ≤ Real.exp 6 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (202 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
    _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h.le 6

/-- `|f′| ≤ 6` on `Ḡ`. -/
lemma z6_norm_fD_le {u : ℂ} (hu : u ∈ z6_Gbar) : ‖Ball.fD u‖ ≤ 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  set z := cexp (I * u)
  have hz : ‖z‖ = Real.exp (-u.im) := norm_cexp_I_mul u
  have he : (1.005 : ℝ) ≤ Real.exp 0.005 := by
    have := Real.add_one_le_exp (0.005 : ℝ); linarith
  have hz1 : ‖z‖ ≤ 1 / 1.005 := by
    rw [hz]
    calc Real.exp (-u.im) ≤ Real.exp (-0.005) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 0.005)⁻¹ := Real.exp_neg _
      _ ≤ 1 / 1.005 := by rw [one_div]; exact inv_anti₀ (by norm_num) he
  set w := 1 - z
  have hwre : 0 ≤ w.re := by
    have := re_le_norm z
    simp only [w, sub_re, one_re]; linarith
  have hwlo : 0.004975 ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this; linarith
  have hwhi : ‖w‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) z
    rw [norm_one] at this; linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hl1 : Real.log ‖w‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hw0; linarith
  have hl2 : -6 ≤ Real.log ‖w‖ := by
    rw [Real.le_log_iff_exp_le hw0, Real.exp_neg]
    calc (Real.exp 6)⁻¹ ≤ (202 : ℝ)⁻¹ := inv_anti₀ (by norm_num) z6_exp_six
      _ ≤ ‖w‖ := by linarith
  have harg : |arg w| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hwre
  have hlog : ‖Complex.log w‖ ≤ 6 + π / 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    have : |Real.log ‖w‖| ≤ 6 := abs_le.2 ⟨hl2, by linarith⟩
    linarith
  have hun : ‖u‖ ≤ 2.1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a1 : |u.re| ≤ 0.8 := abs_le.2 ⟨h1, h2⟩
    have a2 : |u.im| ≤ 1.3 := abs_le.2 ⟨by linarith, h4⟩
    linarith
  have hpi := Real.pi_lt_d2
  calc ‖Ball.fD u‖ = ‖u + I / 2 * Complex.log w‖ := rfl
    _ ≤ ‖u‖ + ‖I / 2‖ * ‖Complex.log w‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 2.1 + 1 / 2 * (6 + π / 2) := by
        rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
        gcongr
    _ ≤ 6 := by linarith

/-- `f` is `6`-Lipschitz on `Ḡ`. -/
lemma z6_lip {p u : ℂ} (hp : p ∈ z6_Gbar) (hu : u ∈ z6_Gbar) :
    ‖fF u - fF p‖ ≤ 6 * ‖u - p‖ :=
  z6_convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := Ball.fD)
    (fun _ hv ↦ (hasDerivAt_fF (z6_im_pos hv)).hasDerivWithinAt)
    (fun _ hv ↦ z6_norm_fD_le hv) hp hu

/-! ### The dilogarithm with the sharper tail -/

lemma z6_li2_tail {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1) (N : ℕ) :
    ‖Li2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ ≤
      ρ ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - ρ)) := by
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have hs := summable_Li2 (hz.trans_lt hρ)
  rw [Li2, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one h0 hρ).mul_left (ρ ^ (N + 1) / ((N : ℝ) + 1) ^ 2)
  refine (tsum_of_norm_bounded hg fun i ↦ ?_).trans (le_of_eq (by field_simp))
  rw [norm_div, norm_pow, norm_pow]
  have h1 : (N : ℝ) + 1 ≤ ‖((i + N : ℕ) : ℂ) + 1‖ := by
    rw [show ((i + N : ℕ) : ℂ) + 1 = ((i + N + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h2 : ((N : ℝ) + 1) ^ 2 ≤ ‖((i + N : ℕ) : ℂ) + 1‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc ‖z‖ ^ (i + N + 1) / ‖((i + N : ℕ) : ℂ) + 1‖ ^ 2 ≤ ρ ^ (i + N + 1) / ((N : ℝ) + 1) ^ 2 :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) h2
    _ = ρ ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * ρ ^ i := by ring

/-- `Li₂(z)` on a ball inside `‖z‖ ≤ ρ/S < 1`: `N` terms and the tail
`ρ^{N+1}/((N + 1)²(1 − ρ))`. -/
def z6_li2B (x : B) (ρ : ℤ) (N : ℕ) : Option B :=
  if 0 ≤ x.rad ∧ x.rad ≤ ρ ∧ ρ < S ∧ x.re ^ 2 + x.im ^ 2 ≤ (ρ - x.rad) ^ 2 then
    some ⟨(li2T x (ρ - x.rad) N).2.re, (li2T x (ρ - x.rad) N).2.im,
      (li2T x (ρ - x.rad) N).2.rad + powUp ρ (N + 1) * S / ((S - ρ) * ((N : ℤ) + 1) ^ 2) + 1⟩
  else none

lemma z6_mem_li2B {z : ℂ} {x y : B} (hz : Mem z x) {ρ : ℤ} {N : ℕ}
    (h : z6_li2B x ρ N = some y) : Mem (Li2 z) y := by
  unfold z6_li2B at h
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
  have ht := z6_li2_tail hzn hρ1 N
  have hp := powUp_ge hρ0 (N + 1)
  have hN : (0 : ℤ) < ((N : ℤ) + 1) ^ 2 := by positivity
  have hd : (0 : ℤ) < (S - ρ) * ((N : ℤ) + 1) ^ 2 := mul_pos (by omega) hN
  obtain ⟨-, hq⟩ := fdiv_bounds (powUp ρ (N + 1) * S) ((S - ρ) * ((N : ℤ) + 1) ^ 2) hd
  have htail : ((ρ : ℝ) / S) ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - ρ / S)) ≤
      (((powUp ρ (N + 1) * S / ((S - ρ) * ((N : ℤ) + 1) ^ 2) : ℤ) : ℝ) + 1) / S := by
    have hd' : (0 : ℝ) < S - ρ := by linarith
    have hN' : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    calc ((ρ : ℝ) / S) ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - ρ / S)) ≤
          (powUp ρ (N + 1) : ℝ) / S / (((N : ℝ) + 1) ^ 2 * (1 - ρ / S)) := by
          have : (0 : ℝ) < 1 - ρ / S := by rw [sub_pos, div_lt_one hS]; exact hρS
          gcongr
      _ = ((powUp ρ (N + 1) * S : ℤ) : ℝ) / (((S - ρ) * ((N : ℤ) + 1) ^ 2 : ℤ) : ℝ) / S := by
          push_cast; field_simp
      _ ≤ _ := by gcongr
  have hT := (mem_li2T hz (by exact_mod_cast hcn) N).2
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖Li2 z - (li2T x (ρ - x.rad) N).2.c‖ ≤
        ‖Li2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ +
        ‖∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 - (li2T x (ρ - x.rad) N).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((powUp ρ (N + 1) * S / ((S - ρ) * ((N : ℤ) + 1) ^ 2) : ℤ) : ℝ) + 1) / S +
          ((li2T x (ρ - x.rad) N).2.rad : ℝ) / S := by
        refine add_le_add (ht.trans ?_) hT
        convert htail using 2
    _ = _ := by push_cast; ring

/-- `f(u) = A₀ − Φ(u)` at the point `u = (ux + uy·i)/S`, with `z6_li2B`. -/
def z6_fB (ux uy ρ : ℤ) (N : ℕ) : Option B :=
  (expB8 ⟨-uy, ux, 0⟩).bind fun e ↦ (z6_li2B e ρ N).map fun L ↦
    add (add A0B (divInt (mul ⟨ux, uy, 0⟩ ⟨ux, uy, 0⟩) 2)) (neg (divInt L 2))

lemma z6_mem_fB {ux uy ρ : ℤ} {N : ℕ} {y : B} (h : z6_fB ux uy ρ N = some y) :
    Mem (fF (pt ux uy)) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hu : Mem (pt ux uy) ⟨ux, uy, 0⟩ := by simp [Mem, pt, c]
  have hiu : Mem (I * pt ux uy) ⟨-uy, ux, 0⟩ := by
    have : I * pt ux uy = B.c ⟨-uy, ux, 0⟩ := by
      apply Complex.ext <;> simp [pt, c, neg_div]
    simp [Mem, this]
  have hE := mem_expB8 hiu he
  have hLi := z6_mem_li2B hE hL
  have := mem_add (mem_add mem_A0 (mem_divInt (mem_mul hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLi (d := 2) (by norm_num)))
  convert this using 1
  simp only [fF, Phi]
  push_cast
  ring

/-- The check `|f(u)| ≥ q/S` at `u = (ux + uy·i)/S`. -/
def z6_chk (ux uy q ρ : ℤ) (N : ℕ) : Bool :=
  (z6_fB ux uy ρ N).elim false fun y ↦ absGe y q

lemma z6_chk_spec {ux uy q ρ : ℤ} {N : ℕ} (h : z6_chk ux uy q ρ N = true) :
    (q : ℝ) / S ≤ ‖fF (pt ux uy)‖ := by
  unfold z6_chk at h
  cases hf : z6_fB ux uy ρ N with
  | none => rw [hf] at h; cases h
  | some y => rw [hf] at h; exact absGe_spec (z6_mem_fB hf) h

/-- `S²/(S + y) + 1`, an upper bound for `S·e^{−y/S}`. -/
def z6_rho (y : ℤ) : ℤ := S * S / (S + y) + 1

/-! ### The double zero: no other zero in `|u − u₀| ≤ 0.2` -/

lemma z6_gold : 0.618 ≤ goldenRatio⁻¹ ∧ goldenRatio⁻¹ ≤ 0.61805 := by
  rw [inv_goldenRatio]
  have h1 : (2.236 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √5 ≤ 2.2361 := by
    have := Real.sqrt_le_sqrt (show (5 : ℝ) ≤ 2.2361 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  change 0.618 ≤ -((1 - √5) / 2) ∧ -((1 - √5) / 2) ≤ 0.61805
  constructor <;> linarith

lemma z6_exp_bound {w : ℂ} (hw : ‖w‖ ≤ 0.2) : ‖cexp (I * w) - 1‖ ≤ 0.23 := by
  have hx : ‖I * w‖ ≤ 1 := by rw [norm_mul, Complex.norm_I, one_mul]; linarith
  have h := Complex.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h
  have hn : ‖I * w‖ = ‖w‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  rw [hn] at h
  have e : cexp (I * w) - 1 = (cexp (I * w) - (1 + I * w)) + I * w := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [hn]
  have : ‖w‖ ^ 2 * ((Nat.succ 2 : ℕ) * ((Nat.factorial 2 : ℕ) * 2 : ℝ)⁻¹) ≤ 0.03 := by
    norm_num [Nat.factorial]
    nlinarith [norm_nonneg w]
  linarith

/-- `f″(u₀ + w)` is within `0.82` of `f″(u₀)` for `|w| ≤ 0.2`. -/
lemma z6_f2_close {w : ℂ} (hw : ‖w‖ ≤ 0.2) :
    ‖(1 + cexp (I * (u0 + w)) / (2 * (1 - cexp (I * (u0 + w))))) -
      (1 + cexp (I * u0) / (2 * (1 - cexp (I * u0))))‖ ≤ 0.82 := by
  obtain ⟨hb1, hb2⟩ := z6_gold
  set b := goldenRatio⁻¹
  have hE : cexp (I * (u0 + w)) = (b : ℂ) * cexp (I * w) := by
    rw [mul_add, Complex.exp_add, exp_I_u0]
  rw [hE, exp_I_u0]
  set e := cexp (I * w)
  have hen : ‖e‖ ≤ 1.25 := by
    rw [norm_cexp_I_mul]
    have h1 := Real.add_one_le_exp (-0.2)
    have h2 : Real.exp (-w.im) ≤ Real.exp 0.2 :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le w.im, abs_im_le_norm w])
    have h3 : Real.exp 0.2 = (Real.exp (-0.2))⁻¹ := by rw [Real.exp_neg, inv_inv]
    have h4 : (Real.exp (-0.2))⁻¹ ≤ 1.25 := by
      rw [show (1.25 : ℝ) = (0.8)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hab : ‖(b : ℂ) * e - b‖ ≤ 0.23 * b := by
    rw [show (b : ℂ) * e - b = b * (e - 1) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    have := z6_exp_bound hw
    nlinarith
  have ha : 0.2274 ≤ ‖1 - (b : ℂ) * e‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((b : ℂ) * e)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    nlinarith [norm_nonneg e]
  have hb : (1 : ℂ) - b = ((1 - b : ℝ) : ℂ) := by push_cast; ring
  have hbn : ‖(1 : ℂ) - b‖ = 1 - b := by
    rw [hb, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ha0 : (1 : ℂ) - b * e ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha; linarith
  have hb0 : (1 : ℂ) - b ≠ 0 := fun h ↦ by rw [h, norm_zero] at hbn; linarith
  have key : (1 + (b : ℂ) * e / (2 * (1 - b * e))) - (1 + b / (2 * (1 - b))) =
      ((b : ℂ) * e - b) / (2 * (1 - b * e) * (1 - b)) := by
    field_simp; ring
  rw [key, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hbn,
    div_le_iff₀ (mul_pos (mul_pos two_pos (by linarith)) (by linarith))]
  have hm : 0.2274 * (1 - b) ≤ ‖1 - (b : ℂ) * e‖ * (1 - b) :=
    mul_le_mul_of_nonneg_right ha (by linarith)
  nlinarith

lemma z6_log_gold : 0.38 ≤ Real.log goldenRatio := by
  have h := Real.one_sub_inv_le_log_of_pos goldenRatio_pos
  linarith [z6_gold.2]

/-- **No other zero near `u₀`**: `f(u₀ + h) ≠ 0` for `0 < |h| ≤ 0.2`. -/
lemma z6_disc {h : ℂ} (hh : ‖h‖ ≤ 0.2) (h0 : h ≠ 0) : fF (u0 + h) ≠ 0 := by
  set c2 := 1 + cexp (I * u0) / (2 * (1 - cexp (I * u0)))
  have hlg := z6_log_gold
  have him : ∀ w : ℂ, ‖w‖ ≤ 0.2 → 0 < (u0 + w).im := fun w hw ↦ by
    rw [add_im, u0_im]; linarith [neg_abs_le w.im, abs_im_le_norm w]
  -- `G₁(w) = f′(u₀ + w) − c₂w`
  have hG1 : ∀ w ∈ closedBall (0 : ℂ) 0.2, HasDerivWithinAt (fun w ↦ Ball.fD (u0 + w) - c2 * w)
      ((1 + cexp (I * (u0 + w)) / (2 * (1 - cexp (I * (u0 + w))))) - c2)
      (closedBall (0 : ℂ) 0.2) w := fun w hw ↦ by
    have h1 := (hasDerivAt_fD (him w (mem_closedBall_zero_iff.1 hw))).comp w
      ((hasDerivAt_id w).const_add u0)
    have h2 := (hasDerivAt_id w).const_mul c2
    simp only [mul_one, id] at h1 h2
    exact (h1.sub h2).hasDerivWithinAt
  have hG1b : ∀ w ∈ closedBall (0 : ℂ) 0.2, ‖Ball.fD (u0 + w) - c2 * w‖ ≤ 0.82 * ‖w‖ := by
    intro w hw
    have := (convex_closedBall (0 : ℂ) 0.2).norm_image_sub_le_of_norm_hasDerivWithin_le hG1
      (fun v hv ↦ z6_f2_close (mem_closedBall_zero_iff.1 hv)) (mem_closedBall_self (by norm_num))
      hw
    simpa [fD_u0] using this
  -- `g(w) = f(u₀ + w) − c₂w²/2`
  have hhb : closedBall (0 : ℂ) ‖h‖ ⊆ closedBall (0 : ℂ) 0.2 := closedBall_subset_closedBall hh
  have hg : ∀ w ∈ closedBall (0 : ℂ) ‖h‖, HasDerivWithinAt (fun w ↦ fF (u0 + w) - c2 / 2 * w ^ 2)
      (Ball.fD (u0 + w) - c2 * w) (closedBall (0 : ℂ) ‖h‖) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun w ↦ fF (u0 + w)) (Ball.fD (u0 + w)) w := by
      have := (hasDerivAt_fF (him w (mem_closedBall_zero_iff.1 (hhb hw)))).comp w
        ((hasDerivAt_id w).const_add u0)
      rw [mul_one] at this
      exact this
    have h2 : HasDerivAt (fun w ↦ c2 / 2 * w ^ 2) (c2 * w) w := by
      convert (hasDerivAt_pow 2 w).const_mul (c2 / 2) using 1
      push_cast; ring
    exact (h1.sub h2).hasDerivWithinAt
  have hgb := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (C := 0.82 * ‖h‖) (fun w hw ↦ (hG1b w (hhb hw)).trans
      (by have := mem_closedBall_zero_iff.1 hw; gcongr))
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
  simp only [add_zero, fF_u0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, sub_self] at hgb
  -- `c₂ ≥ 1.8`
  obtain ⟨hb1, hb2⟩ := z6_gold
  have hc2 : c2 = ((1 + goldenRatio⁻¹ / (2 * (1 - goldenRatio⁻¹)) : ℝ) : ℂ) := by
    simp only [c2, exp_I_u0]; push_cast; ring
  have hc2r : 1.8 ≤ 1 + goldenRatio⁻¹ / (2 * (1 - goldenRatio⁻¹)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]; nlinarith
  intro hf
  have e : fF (u0 + h) - c2 / 2 * h ^ 2 = -(c2 / 2 * h ^ 2) := by rw [hf, zero_sub]
  rw [e, norm_neg, norm_mul, norm_div, hc2, Complex.norm_real, Complex.norm_ofNat, norm_pow,
    Real.norm_of_nonneg (by linarith)] at hgb
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h0
  nlinarith [mul_pos hp hp]

/-! ### The edges -/

/-- `⌊0.8·S⌋`. -/
def z6_X8 : ℤ := 14757395258967641292
/-- `⌈0.005·S⌉`. -/
def z6_Y0 : ℤ := 92233720368547759
/-- `⌊1.3·S⌋`. -/
def z6_Y13 : ℤ := 23980767295822417100
/-- `> 0.27·S`. -/
def z6_Q27 : ℤ := 4980620899901578938
/-- `⌊0.2·S⌋`. -/
def z6_D2 : ℤ := 3689348814741910323

lemma z6_consts : (z6_X8 : ℝ) ≤ 0.8 * S ∧ 0.8 * (S : ℝ) < z6_X8 + 1 ∧
    0.005 * (S : ℝ) ≤ z6_Y0 ∧ (z6_Y0 : ℝ) < 0.005 * S + 1 ∧ (z6_Y13 : ℝ) ≤ 1.3 * S ∧
    1.3 * (S : ℝ) < z6_Y13 + 1 ∧ 0.27 * (S : ℝ) < z6_Q27 ∧ (z6_D2 : ℝ) ≤ 0.2 * S := by
  norm_num [z6_X8, z6_Y0, z6_Y13, z6_Q27, z6_D2, S]

/-- The point `pt px py` is in `Ḡ`. -/
lemma z6_pt_mem {px py : ℤ} (hx : nab px ≤ z6_X8) (hy0 : z6_Y0 ≤ py) (hy1 : py ≤ z6_Y13) :
    pt px py ∈ z6_Gbar := by
  obtain ⟨c1, -, c3, -, c5, -⟩ := z6_consts
  have hS := S_pos
  have hx' : |(px : ℝ)| ≤ z6_X8 := by rw [← nab_cast]; exact_mod_cast hx
  have hy0' : (z6_Y0 : ℝ) ≤ py := by exact_mod_cast hy0
  have hy1' : (py : ℝ) ≤ z6_Y13 := by exact_mod_cast hy1
  obtain ⟨a1, a2⟩ := abs_le.1 hx'
  simp only [z6_Gbar, Set.mem_ofPred_eq, pt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hS]; linarith
  · rw [div_le_iff₀ hS]; linarith
  · rw [le_div_iff₀ hS]; linarith
  · rw [div_le_iff₀ hS]; linarith

/-- The midpoint of `[a, b]` is within `(b − a)/2 + 2` of every point of it. -/
lemma z6_mid {a b : ℤ} {t : ℝ} (ha : (a : ℝ) ≤ t) (hb : t ≤ b) :
    |t - (((a + b) / 2 : ℤ) : ℝ)| ≤ (((b - a) / 2 : ℤ) : ℝ) + 2 := by
  obtain ⟨m1, m2⟩ := fdiv_bounds (a + b) 2 (by norm_num)
  obtain ⟨k1, k2⟩ := fdiv_bounds (b - a) 2 (by norm_num)
  push_cast at m1 m2 k1 k2
  rw [abs_le]; constructor <;> linarith

/-- From `|f(p)| ≥ (Q₂₇ + 6d)/S` and `|u − p| ≤ d/S`: `|f(u)| > 0.27`. -/
lemma z6_key {u : ℂ} (hu : u ∈ z6_Gbar) {px py d : ℤ} (hp : pt px py ∈ z6_Gbar)
    (hd : ‖u - pt px py‖ ≤ (d : ℝ) / S)
    (hc : ((z6_Q27 + 6 * d : ℤ) : ℝ) / S ≤ ‖fF (pt px py)‖) : 0.27 < ‖fF u‖ := by
  have hl := z6_lip hp hu
  have h1 : ‖fF (pt px py)‖ ≤ ‖fF u‖ + ‖fF u - fF (pt px py)‖ := by
    have := norm_sub_norm_le (fF (pt px py)) (fF u)
    rw [norm_sub_rev] at this; linarith
  have hS := S_pos
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := z6_consts
  have e : ((z6_Q27 + 6 * d : ℤ) : ℝ) / S = (z6_Q27 : ℝ) / S + 6 * ((d : ℝ) / S) := by
    push_cast; ring
  have hq : 0.27 < (z6_Q27 : ℝ) / S := by rw [lt_div_iff₀ hS]; linarith
  linarith

/-- The check of a segment `[a, b]` of a horizontal edge `Im u = y/S` (`N` terms). -/
def z6_hOK (y ρ : ℤ) (s : ℤ × ℤ × ℕ) : Bool :=
  decide (nab ((s.1 + s.2.1) / 2) ≤ z6_X8) &&
    z6_chk ((s.1 + s.2.1) / 2) y (z6_Q27 + 6 * ((s.2.1 - s.1) / 2 + 3)) ρ s.2.2

/-- The check of a segment `[a, b]` of the vertical edge `Re u = x/S`. -/
def z6_vOK (x : ℤ) (s : ℤ × ℤ × ℕ) : Bool :=
  decide (z6_Y0 ≤ (s.1 + s.2.1) / 2 ∧ (s.1 + s.2.1) / 2 ≤ z6_Y13) &&
    z6_chk x ((s.1 + s.2.1) / 2) (z6_Q27 + 6 * ((s.2.1 - s.1) / 2 + 3))
      (z6_rho ((s.1 + s.2.1) / 2)) s.2.2

/-- The intervals of a list of segments. -/
def z6_ivs (L : List (ℤ × ℤ × ℕ)) : List (ℤ × ℤ) := L.map fun s ↦ (s.1, s.2.1)

/-- The bottom edge `Im u = 0.005`, `0 ≤ Re u ≤ 0.8`. -/
def z6_bot (L : List (ℤ × ℤ × ℕ)) : Bool :=
  covers 0 (z6_ivs L) (z6_X8 + 1) && L.all (z6_hOK z6_Y0 (z6_rho z6_Y0))

/-- The top edge `Im u = 1.3`, `0 ≤ Re u ≤ 0.8`. -/
def z6_top (L : List (ℤ × ℤ × ℕ)) : Bool :=
  covers 0 (z6_ivs L) (z6_X8 + 1) && L.all (z6_hOK z6_Y13 (z6_rho z6_Y13))

/-- The right edge `Re u = 0.8`, `0.005 ≤ Im u ≤ 1.3`. -/
def z6_right (L : List (ℤ × ℤ × ℕ)) : Bool :=
  covers (z6_Y0 - 1) (z6_ivs L) (z6_Y13 + 1) && L.all (z6_vOK z6_X8)

lemma z6_find {L : List (ℤ × ℤ × ℕ)} {lo hi : ℤ} (h : covers lo (z6_ivs L) hi = true) {t : ℝ}
    (h0 : (lo : ℝ) ≤ t) (h1 : t ≤ hi) : ∃ s ∈ L, (s.1 : ℝ) ≤ t ∧ t ≤ s.2.1 := by
  obtain ⟨p, hp, hp1, hp2⟩ := covers_spec h h0 h1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  exact ⟨s, hs, hp1, hp2⟩

lemma z6_norm_le {u : ℂ} {px py : ℤ} {d1 d2 : ℝ} (h1 : |u.re * S - px| ≤ d1)
    (h2 : |u.im * S - py| ≤ d2) : ‖u - pt px py‖ ≤ (d1 + d2) / S := by
  have hS := S_pos
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, pt]
  rw [show u.re - px / S = (u.re * S - px) / S by field_simp,
    show u.im - py / S = (u.im * S - py) / S by field_simp, abs_div, abs_div, abs_of_pos hS,
    ← add_div]
  gcongr

lemma z6_hOK_spec {y ρ : ℤ} {s : ℤ × ℤ × ℕ} (h : z6_hOK y ρ s = true) (hy0 : z6_Y0 ≤ y)
    (hy1 : y ≤ z6_Y13) {u : ℂ} (hu : u ∈ z6_Gbar) (hs0 : (s.1 : ℝ) ≤ u.re * S)
    (hs1 : u.re * S ≤ s.2.1) (hy : |u.im * S - y| ≤ 1) : 0.27 < ‖fF u‖ := by
  simp only [z6_hOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hc⟩ := h
  refine z6_key hu (z6_pt_mem hm hy0 hy1) (d := (s.2.1 - s.1) / 2 + 3) ?_ (z6_chk_spec hc)
  refine (z6_norm_le (z6_mid hs0 hs1) hy).trans (le_of_eq ?_)
  push_cast; ring

lemma z6_vOK_spec {x : ℤ} {s : ℤ × ℤ × ℕ} (h : z6_vOK x s = true) (hx : nab x ≤ z6_X8)
    {u : ℂ} (hu : u ∈ z6_Gbar) (hs0 : (s.1 : ℝ) ≤ u.im * S) (hs1 : u.im * S ≤ s.2.1)
    (hxu : |u.re * S - x| ≤ 1) : 0.27 < ‖fF u‖ := by
  simp only [z6_vOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm0, hm1⟩, hc⟩ := h
  refine z6_key hu (z6_pt_mem hx hm0 hm1) (d := (s.2.1 - s.1) / 2 + 3) ?_ (z6_chk_spec hc)
  refine (z6_norm_le hxu (z6_mid hs0 hs1)).trans (le_of_eq ?_)
  push_cast; ring

lemma z6_bot_spec {L : List (ℤ × ℤ × ℕ)} (h : z6_bot L = true) {u : ℂ} (hu : u ∈ z6_Gbar)
    (hre : 0 ≤ u.re) (him : u.im = 0.005) : 0.27 < ‖fF u‖ := by
  simp only [z6_bot, Bool.and_eq_true, List.all_eq_true] at h
  have hS := S_pos
  obtain ⟨c1, c2, c3, c4, -, -, -, -⟩ := z6_consts
  obtain ⟨s, hs, h0, h1⟩ := z6_find h.1 (t := u.re * S) (by push_cast; positivity)
    (by push_cast; nlinarith [hu.2.1])
  refine z6_hOK_spec (h.2 s hs) le_rfl (by norm_num [z6_Y0, z6_Y13]) hu h0 h1 ?_
  rw [him, abs_le]; constructor <;> linarith

lemma z6_top_spec {L : List (ℤ × ℤ × ℕ)} (h : z6_top L = true) {u : ℂ} (hu : u ∈ z6_Gbar)
    (hre : 0 ≤ u.re) (him : u.im = 1.3) : 0.27 < ‖fF u‖ := by
  simp only [z6_top, Bool.and_eq_true, List.all_eq_true] at h
  have hS := S_pos
  obtain ⟨c1, c2, -, -, c5, c6, -, -⟩ := z6_consts
  obtain ⟨s, hs, h0, h1⟩ := z6_find h.1 (t := u.re * S) (by push_cast; positivity)
    (by push_cast; nlinarith [hu.2.1])
  refine z6_hOK_spec (h.2 s hs) (by norm_num [z6_Y0, z6_Y13]) le_rfl hu h0 h1 ?_
  rw [him, abs_le]; constructor <;> linarith

lemma z6_right_spec {L : List (ℤ × ℤ × ℕ)} (h : z6_right L = true) {u : ℂ} (hu : u ∈ z6_Gbar)
    (hre : u.re = 0.8) : 0.27 < ‖fF u‖ := by
  simp only [z6_right, Bool.and_eq_true, List.all_eq_true] at h
  have hS := S_pos
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -⟩ := z6_consts
  obtain ⟨-, -, h3, h4⟩ := hu
  obtain ⟨s, hs, h0, h1⟩ := z6_find h.1 (t := u.im * S) (by push_cast; nlinarith)
    (by push_cast; nlinarith)
  refine z6_vOK_spec (h.2 s hs) (by norm_num [nab, z6_X8]) ⟨by linarith, by linarith, h3, h4⟩
    h0 h1 ?_
  rw [hre, abs_le]; constructor <;> linarith

/-! ### The interior: a quadtree -/

/-- A quadtree: a leaf with the number of terms of `Li₂`, or four children. -/
inductive z6_QT where
  | l (N : ℕ)
  | n (a b c d : z6_QT)

/-- The radius of the ball around the cell `[x₀, x₁] × [y₀, y₁]`. -/
def z6_r (x0 x1 y0 y1 : ℤ) : ℤ := max (x1 - x0) (y1 - y0) * 7072 / 10000 + 2

/-- The ball of radius `r` about `(px + py·i)/S` lies in `|u − u₀| ≤ 0.2`. -/
def z6_inDisc (px py r : ℤ) : Bool :=
  decide (0 ≤ z6_D2 - r - u0B.rad ∧
    (px - u0B.re) ^ 2 + (py - u0B.im) ^ 2 ≤ (z6_D2 - r - u0B.rad) ^ 2)

/-- A leaf: the centre in `Ḡ`, and either the ball in the disc about `u₀` or
`|f(centre)| > 6·radius`. -/
def z6_leafOK (N : ℕ) (x0 x1 y0 y1 : ℤ) : Bool :=
  rectOK x0 x1 y0 y1 (z6_r x0 x1 y0 y1) &&
    decide (nab ((x0 + x1) / 2) ≤ z6_X8 ∧ z6_Y0 ≤ (y0 + y1) / 2 ∧ (y0 + y1) / 2 ≤ z6_Y13) &&
    (z6_inDisc ((x0 + x1) / 2) ((y0 + y1) / 2) (z6_r x0 x1 y0 y1) ||
      z6_chk ((x0 + x1) / 2) ((y0 + y1) / 2) (6 * z6_r x0 x1 y0 y1 + 1)
        (z6_rho ((y0 + y1) / 2)) N)

/-- The check of a quadtree on `[x₀, x₁] × [y₀, y₁]`. -/
def z6_treeOK : z6_QT → ℤ → ℤ → ℤ → ℤ → Bool
  | .l N, x0, x1, y0, y1 => z6_leafOK N x0 x1 y0 y1
  | .n a b c d, x0, x1, y0, y1 =>
      z6_treeOK a x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
      z6_treeOK b ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
      z6_treeOK c x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
      z6_treeOK d ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1

lemma z6_leaf_spec {N : ℕ} {x0 x1 y0 y1 : ℤ} (h : z6_leafOK N x0 x1 y0 y1 = true) {u : ℂ}
    (hx0 : (x0 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ y1) (hu : u ∈ z6_Gbar) (hne : u ≠ u0) : fF u ≠ 0 := by
  simp only [z6_leafOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hm, hy0', hy1'⟩, hc⟩ := h
  set r := z6_r x0 x1 y0 y1
  set px := (x0 + x1) / 2
  set py := (y0 + y1) / 2
  have hS := S_pos
  have hmem : ‖u - pt px py‖ ≤ (r : ℝ) / S := mem_rectB hr hx0 hx1 hy0 hy1
  have hp := z6_pt_mem hm hy0' hy1'
  rcases hc with hd | hc
  · simp only [z6_inDisc, decide_eq_true_eq] at hd
    obtain ⟨hd0, hd1⟩ := hd
    set R := z6_D2 - r - u0B.rad
    have hR : (0 : ℝ) ≤ R := by exact_mod_cast hd0
    have hpu : ‖pt px py - u0B.c‖ ≤ (R : ℝ) / S := by
      have hsq : ‖pt px py - u0B.c‖ ^ 2 ≤ ((R : ℝ) / S) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
        have : (((px - u0B.re) ^ 2 + (py - u0B.im) ^ 2 : ℤ) : ℝ) ≤ ((R ^ 2 : ℤ) : ℝ) := by
          exact_mod_cast hd1
        push_cast at this
        simp only [sub_re, sub_im, pt, c]
        rw [le_div_iff₀ (by positivity)]
        field_simp
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg hR hS.le) (by norm_num)).1 hsq
    have hu0 := mem_u0
    unfold Mem at hu0
    have hdist : ‖u - u0‖ ≤ 0.2 := by
      have e : u - u0 = (u - pt px py) + (pt px py - u0B.c) - (u0 - u0B.c) := by ring
      rw [e]
      have n1 := norm_sub_le ((u - pt px py) + (pt px py - u0B.c)) (u0 - u0B.c)
      have n2 := norm_add_le (u - pt px py) (pt px py - u0B.c)
      obtain ⟨-, -, -, -, -, -, -, c8⟩ := z6_consts
      have : (r : ℝ) / S + R / S + u0B.rad / S = z6_D2 / S := by
        simp only [R]; push_cast; ring
      have : (z6_D2 : ℝ) / S ≤ 0.2 := by rw [div_le_iff₀ hS]; linarith
      linarith
    have e : u = u0 + (u - u0) := by ring
    rw [e]
    exact z6_disc hdist (sub_ne_zero.2 hne)
  · have hf := z6_chk_spec hc
    have hl := z6_lip hp hu
    intro h0
    rw [h0, zero_sub, norm_neg] at hl
    have : ((6 * r + 1 : ℤ) : ℝ) / S ≤ 6 * ((r : ℝ) / S) := by
      calc _ ≤ ‖fF (pt px py)‖ := hf
        _ ≤ 6 * ‖u - pt px py‖ := hl
        _ ≤ 6 * ((r : ℝ) / S) := by gcongr
    have e : ((6 * r + 1 : ℤ) : ℝ) / S = 6 * ((r : ℝ) / S) + 1 / S := by push_cast; ring
    rw [e] at this
    have : (0 : ℝ) < 1 / S := by positivity
    linarith

lemma z6_tree_spec : ∀ (t : z6_QT) {x0 x1 y0 y1 : ℤ}, z6_treeOK t x0 x1 y0 y1 = true →
    ∀ {u : ℂ}, (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 →
    u ∈ z6_Gbar → u ≠ u0 → fF u ≠ 0
  | .l _, _, _, _, _, h, _, hx0, hx1, hy0, hy1, hu, hne => z6_leaf_spec h hx0 hx1 hy0 hy1 hu hne
  | .n a b c d, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1, hu, hne => by
    simp only [z6_treeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases le_total (u.re * S) (((x0 + x1) / 2 : ℤ) : ℝ) with hx | hx <;>
    rcases le_total (u.im * S) (((y0 + y1) / 2 : ℤ) : ℝ) with hy | hy
    · exact z6_tree_spec a h1 hx0 hx hy0 hy hu hne
    · exact z6_tree_spec c h3 hx0 hx hy hy1 hu hne
    · exact z6_tree_spec b h2 hx hx1 hy0 hy hu hne
    · exact z6_tree_spec d h4 hx hx1 hy hy1 hu hne

end MockTheta.Z6
