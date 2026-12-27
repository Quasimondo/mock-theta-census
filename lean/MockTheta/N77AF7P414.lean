module

public import MockTheta.N77AF6P414
public import MockTheta.N46G0
public import MockTheta.LemmaP189bd
import Mathlib.Tactic

/-!
# v290 Lemma P414 (3): the wedge `(0°, 0.2°]` for `I₊`

For `0 < φ ≤ 0.2°` and `θ = φ/2`: `h_{+,θ,φ}(λ) ≥ 0.38φ·min(λ², |λ|)` (`n77_af7_P414_three`),
and the whole Lemma P414 (`n77_af7_P414`).

Proof (variant of the text's). `λ ≥ 0`: `h″ = 1 + Re[ζ/(1 − ζ)]/2 ≥ 3/4` (`ζ = e^{iw}`, `|ζ| ≤ 1`).
`λ = −r < 0`: `h(−r) = Re[e^{−iφ}G(w)]`, `G(w) = w²/4 − π²/24 + Li₂(e^{−iw})/2 + iV/2`
(`n77_af7_h_neg`), and on the real axis `G(x) = (3/8)(|x| − π/3)² + i(V − Cl₂(x))/2`
(`n77_af7_G_real`), so with `x = π/3 − r`
`h(−r) ≥ cos φ·(3/8)(|x| − π/3)² + sin φ·(V − Cl₂(x))/2 − |G(w) − G(x)|`.
* `r ≤ 0.4`: `|ζ/(1 − ζ)| ≤ 1/|sin Re w|` gives `h″ ≥ 0.16`.
* `r ∈ [0.4, 1.8] ∪ [2.4, 4]`: `|Li₂(a) − Li₂(b)| ≤ |a − b|H₄₀₀ + 4/401` from the series
  (`n77_af7_Li2_sub`), `|w − x| ≤ rθ`.
* `r ∈ [1.8, 2.4]` (near the saddle `−π/3`): `|G″| ≤ 1.25` on a rectangle around the segment,
  `G′(−π/3) = 0`, so `|G(w) − G(x)| ≤ 1.25(|x + π/3| + rθ)rθ`; with `Cl₂ ≥ 0.885` on
  `[0.75, 1.36]` the term `sin φ·(V + Cl₂(|x|))/2 ≥ 0.94φ` wins.
* `r ≥ 4`: crude bounds.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.N69 MockTheta.N76

/-! ### Generic estimates -/

lemma n77_af7_exp_sub_one {ζ : ℂ} (hζ : ζ.re ≤ 0) : ‖cexp ζ - 1‖ ≤ ‖ζ‖ := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ cexp (t * ζ))
      (ζ * cexp (t * ζ)) (Icc 0 1) t := by
    intro t _
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ζ).cexp
    refine HasDerivAt.hasDerivWithinAt ?_
    convert this using 1
    · rfl
    rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, ofReal_one, one_mul, mul_comm]
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖ζ * cexp (t * ζ)‖ ≤ ‖ζ‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have : (↑t * ζ).re ≤ 0 := by
      rw [re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hζ
    calc ‖ζ‖ * Real.exp ((↑t * ζ).re) ≤ ‖ζ‖ * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 this
      _ = ‖ζ‖ := mul_one _
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa using this

lemma n77_af7_pow_sub {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    calc _ ≤ ‖a * (a ^ k - b ^ k)‖ + ‖(a - b) * b ^ k‖ := norm_add_le _ _
      _ ≤ 1 * (k * ‖a - b‖) + ‖a - b‖ * 1 := by
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hb
      _ = _ := by push_cast; ring

/-- `|Li₂(a) − Li₂(b)| ≤ |a − b|H_N + 4/(N + 1)` on the closed unit disc. -/
lemma n77_af7_Li2_sub {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (N : ℕ) :
    ‖V210.Li2 a - V210.Li2 b‖ ≤ ‖a - b‖ * (harmonic N : ℝ) + 4 / ((N : ℝ) + 1) := by
  set f : ℕ → ℂ := fun m ↦ (a ^ (m + 1) - b ^ (m + 1)) / ((m : ℂ) + 1) ^ 2 with hf
  have hsa : Summable fun m : ℕ ↦ a ^ (m + 1) / ((m : ℂ) + 1) ^ 2 :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_Li2_term_le ha)
      summable_inv_sq').of_norm
  have hsb : Summable fun m : ℕ ↦ b ^ (m + 1) / ((m : ℂ) + 1) ^ 2 :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_Li2_term_le hb)
      summable_inv_sq').of_norm
  have he : V210.Li2 a - V210.Li2 b = ∑' m, f m := by
    unfold V210.Li2; rw [← hsa.tsum_sub hsb]
    exact tsum_congr fun m ↦ by rw [hf]; ring
  have hnf : ∀ m : ℕ, ‖f m‖ = ‖a ^ (m + 1) - b ^ (m + 1)‖ / ((m : ℝ) + 1) ^ 2 := fun m ↦ by
    simp only [hf]
    rw [norm_div, norm_pow, show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : ∀ m : ℕ, ‖f m‖ ≤ 2 / ((m : ℝ) + 1) ^ 2 := fun m ↦ by
    rw [hnf]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg _) ha (n := m + 1),
      pow_le_one₀ (norm_nonneg _) hb (n := m + 1)]
  have h1 : ∀ m : ℕ, ‖f m‖ ≤ ‖a - b‖ / ((m : ℝ) + 1) := fun m ↦ by
    rw [hnf, div_le_div_iff₀ (by positivity) (by positivity)]
    have := n77_af7_pow_sub ha hb (m + 1)
    push_cast at this
    have hm : 0 ≤ (m : ℝ) + 1 := by positivity
    calc ‖a ^ (m + 1) - b ^ (m + 1)‖ * ((m : ℝ) + 1)
        ≤ ((m + 1) * ‖a - b‖) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right this hm
      _ = ‖a - b‖ * ((m : ℝ) + 1) ^ 2 := by ring
  have hs : Summable fun m ↦ ‖f m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h2 (summable_inv_sq'.mul_left 2 |>.congr
      fun m ↦ by ring)
  rw [he]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← hs.sum_add_tsum_nat_add N]
  have hh : ∑ m ∈ Finset.range N, ‖f m‖ ≤ ‖a - b‖ * (harmonic N : ℝ) := by
    calc ∑ m ∈ Finset.range N, ‖f m‖ ≤ ∑ m ∈ Finset.range N, ‖a - b‖ / ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun m _ ↦ h1 m
      _ = ‖a - b‖ * (harmonic N : ℝ) := by
          rw [harmonic]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [div_eq_mul_inv]
  have ht : ∑' m : ℕ, ‖f (m + N)‖ ≤ 4 / ((N : ℝ) + 1) := by
    have hs2 : Summable fun m : ℕ ↦ 2 * (1 / (((m + N : ℕ) : ℝ) + 1) ^ 2) :=
      ((summable_inv_sq'.comp_injective (add_left_injective N)).congr fun m ↦ by
        simp only [Function.comp]).mul_left 2
    calc ∑' m : ℕ, ‖f (m + N)‖ ≤ ∑' m : ℕ, 2 * (1 / (((m + N : ℕ) : ℝ) + 1) ^ 2) :=
          (hs.comp_injective (add_left_injective N)).tsum_le_tsum
            (fun m ↦ (h2 (m + N)).trans_eq (by ring)) hs2
      _ = 2 * ∑' m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 1) ^ 2 := tsum_mul_left
      _ ≤ 2 * (2 / ((N : ℝ) + 1)) := by gcongr; exact tail_inv_sq_le N
      _ = 4 / ((N : ℝ) + 1) := by ring
  linarith

lemma n77_af7_harm_nonneg (N : ℕ) : (0 : ℝ) ≤ (harmonic N : ℝ) := by
  unfold harmonic; push_cast; positivity

lemma n77_af7_harm : (harmonic 400 : ℝ) ≤ 7 := by
  have h := harmonic_le_one_add_log 400
  have hl : Real.log 400 ≤ 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (400 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := by gcongr
  push_cast at h
  linarith

/-- `|ζ/(1 − ζ)| ≤ 1/|sin Re w|` for `ζ = e^{iw}`. -/
lemma n77_af7_ratio (w : ℂ) (h : Real.sin w.re ≠ 0) :
    ‖cexp (I * w) / (1 - cexp (I * w))‖ ≤ 1 / |Real.sin w.re| := by
  have him : (cexp (I * w)).im = Real.exp (-w.im) * Real.sin w.re := by
    rw [Complex.exp_im]; simp
  have hn := n69_f_norm_eI w
  have hpos : 0 < Real.exp (-w.im) * |Real.sin w.re| := mul_pos (Real.exp_pos _) (abs_pos.2 h)
  have hle : Real.exp (-w.im) * |Real.sin w.re| ≤ ‖1 - cexp (I * w)‖ := by
    have := Complex.abs_im_le_norm (1 - cexp (I * w))
    rw [sub_im, one_im, zero_sub, abs_neg, him, abs_mul, abs_of_pos (Real.exp_pos _)] at this
    exact this
  rw [norm_div, hn, div_le_div_iff₀ (hpos.trans_le hle) (abs_pos.2 h), one_mul]
  exact hle

/-- `Re[ζ/(1 − ζ)] ≥ −1/2` for `|ζ| ≤ 1`. -/
lemma n77_af7_re_ratio {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : -1 / 2 ≤ (ζ / (1 - ζ)).re := by
  by_cases h : ζ = 1
  · subst h; norm_num
  have hN : 0 < normSq (1 - ζ) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm h))
  have h2 : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm ζ
    rw [normSq_apply] at this
    nlinarith [norm_nonneg ζ]
  rw [Complex.div_re, ← add_div, le_div_iff₀ hN]
  rw [normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im]
  nlinarith

/-! ### The phase below the axis -/

/-- `G(w) = w²/4 − π²/24 + Li₂(e^{−iw})/2 + iV/2`. -/
def n77_af7_G (w : ℂ) : ℂ :=
  w ^ 2 / 4 - (π : ℂ) ^ 2 / 24 + V210.Li2 (cexp (-(I * w))) / 2 + I * Vcl / 2

lemma n77_af7_F0 : n77_af6_F 0 ((π / 3 : ℝ) : ℂ) = I * Vcl / 2 := by
  have hp := Real.pi_pos
  have hL : n69_f_L ((π / 3 : ℝ) : ℂ) = ((π ^ 2 / 36 : ℝ) : ℂ) + Vcl * I := by
    rw [n69_f_L]
    simp only [ofReal_im, le_refl, ↓reduceIte]
    rw [show I * ((π / 3 : ℝ) : ℂ) = ((π / 3 : ℝ) : ℂ) * I by ring,
      Li2_exp, Cc2_eq (by positivity) (by linarith), Vcl_eq]
    push_cast; ring
  rw [n77_af6_F, hL]; push_cast; ring

lemma n77_af7_h_neg {θ φ l : ℝ} (hs : 0 < Real.sin θ) (hl : l < 0) :
    n77_af6_h 0 (π / 3) θ φ l = (cexp (-(φ * I)) * n77_af7_G (n77_af6_w (π / 3) θ l)).re := by
  have him : (n77_af6_w (π / 3) θ l).im < 0 := n77_af6_neg_im hs hl
  rw [n77_af6_h, n77_af7_F0]
  congr 2
  rw [n77_af6_F, n69_f_L]
  simp only [not_le.2 him, ↓reduceIte]
  rw [n77_af7_G]
  push_cast; ring

/-- On the real axis. -/
lemma n77_af7_G_real {x : ℝ} (hx : |x| ≤ 2 * π) :
    n77_af7_G x = ((3 / 8 * (|x| - π / 3) ^ 2 : ℝ) : ℂ) + I * (((Vcl - Cl2 x) / 2 : ℝ) : ℂ) := by
  have hz : cexp (-(I * (x : ℂ))) = cexp (((-x : ℝ) : ℂ) * I) := by push_cast; ring_nf
  have hc : Cc2 (-x) = π ^ 2 / 6 - |x| * (2 * π - |x|) / 4 := by
    rcases le_total 0 x with h | h
    · rw [Cc2_neg, abs_of_nonneg h]
      exact Cc2_eq h (by rw [abs_of_nonneg h] at hx; exact hx)
    · rw [abs_of_nonpos h]
      exact Cc2_eq (by linarith) (by rw [abs_of_nonpos h] at hx; exact hx)
  have hx2 : (x : ℂ) ^ 2 = ((|x| : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← ofReal_pow, sq_abs]
  rw [n77_af7_G, hz, Li2_exp, hc, Cl2_neg, hx2]
  push_cast; ring

lemma n77_af7_split {φ : ℝ} {w : ℂ} {x : ℝ} (hx : |x| ≤ 2 * π) :
    Real.cos φ * (3 / 8 * (|x| - π / 3) ^ 2) + Real.sin φ * ((Vcl - Cl2 x) / 2) -
      ‖n77_af7_G w - n77_af7_G x‖ ≤ (cexp (-(φ * I)) * n77_af7_G w).re := by
  have e : cexp (-(φ * I)) * n77_af7_G w = cexp (-(φ * I)) * n77_af7_G x +
      cexp (-(φ * I)) * (n77_af7_G w - n77_af7_G x) := by ring
  have hE : cexp (-(φ * I)) = cexp (((-φ : ℝ) : ℂ) * I) := by push_cast; ring_nf
  have h1 : (cexp (-(φ * I)) * n77_af7_G x).re =
      Real.cos φ * (3 / 8 * (|x| - π / 3) ^ 2) + Real.sin φ * ((Vcl - Cl2 x) / 2) := by
    rw [n77_af7_G_real hx, hE]
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  have h2 : -‖n77_af7_G w - n77_af7_G x‖ ≤
      (cexp (-(φ * I)) * (n77_af7_G w - n77_af7_G x)).re := by
    have := (abs_le.1 (Complex.abs_re_le_norm (cexp (-(φ * I)) *
      (n77_af7_G w - n77_af7_G x)))).1
    have hn : ‖cexp (-(φ * I))‖ = 1 := by rw [hE, Complex.norm_exp_ofReal_mul_I]
    rwa [norm_mul, hn, one_mul] at this
  rw [e, add_re, h1]
  linarith

/-- `|G(w) − G(x)|` through the series. -/
lemma n77_af7_Gdiff {w : ℂ} {x : ℝ} (hw : w.im ≤ 0) (N : ℕ) :
    ‖n77_af7_G w - n77_af7_G x‖ ≤ ‖w - x‖ * (2 * |x| + ‖w - x‖) / 4 +
      (‖w - x‖ * (harmonic N : ℝ) + 4 / ((N : ℝ) + 1)) / 2 := by
  have ha : ‖cexp (-(I * w))‖ ≤ 1 := by rw [n69_f_norm_emI]; exact Real.exp_le_one_iff.2 hw
  have hb1 : ‖cexp (-(I * (x : ℂ)))‖ = 1 := by rw [n69_f_norm_emI]; simp
  have hab : ‖cexp (-(I * w)) - cexp (-(I * (x : ℂ)))‖ ≤ ‖w - x‖ := by
    have e : cexp (-(I * w)) - cexp (-(I * (x : ℂ))) =
        cexp (-(I * (x : ℂ))) * (cexp (-(I * (w - x))) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf
    rw [e, norm_mul, hb1, one_mul]
    refine (n77_af7_exp_sub_one ?_).trans ?_
    · simp only [neg_re, mul_re, I_re, I_im, sub_re, sub_im, ofReal_re, ofReal_im]
      linarith
    · rw [norm_neg, norm_mul, norm_I, one_mul]
  have e : n77_af7_G w - n77_af7_G x = (w - x) * (w + x) / 4 +
      (V210.Li2 (cexp (-(I * w))) - V210.Li2 (cexp (-(I * (x : ℂ))))) / 2 := by
    rw [n77_af7_G, n77_af7_G]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have : ‖w + x‖ ≤ 2 * |x| + ‖w - x‖ := by
      calc ‖w + x‖ = ‖(w - x) + 2 * (x : ℂ)‖ := by ring_nf
        _ ≤ ‖w - x‖ + ‖2 * (x : ℂ)‖ := norm_add_le _ _
        _ = 2 * |x| + ‖w - x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring
    gcongr
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
    refine (n77_af7_Li2_sub ha (le_of_eq hb1) N).trans ?_
    gcongr
    exact_mod_cast n77_af7_harm_nonneg N

lemma n77_af7_wx (θ l : ℝ) :
    ‖n77_af6_w (π / 3) θ l - ((π / 3 + l : ℝ) : ℂ)‖ ≤ |l| * |θ| := by
  have e : n77_af6_w (π / 3) θ l - ((π / 3 + l : ℝ) : ℂ) = l * (cexp (I * θ) - 1) := by
    rw [n77_af6_w]; push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)

/-! ### The cases far from the saddle -/

lemma n77_af7_caseS {φ r : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hr : 0 < r) (hr4 : r ≤ 4) :
    Real.cos φ * (3 / 8 * (|π / 3 - r| - π / 3) ^ 2) -
      (r * (φ / 2) * (2 * |π / 3 - r| + r * (φ / 2)) / 4 + (r * (φ / 2) * 7 + 4 / 401) / 2) ≤
    n77_af6_h 0 (π / 3) (φ / 2) φ (-r) := by
  have hp1 := Real.pi_gt_d6
  have hθ0 : 0 < φ / 2 := by positivity
  have hsθ : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  set w := n77_af6_w (π / 3) (φ / 2) (-r) with hw
  have hwim : w.im ≤ 0 := by rw [hw, n77_af6_w_im]; nlinarith
  have hxabs : |π / 3 - r| ≤ 2 * π := by rw [abs_le]; constructor <;> linarith
  rw [n77_af7_h_neg hsθ (by linarith)]
  refine le_trans ?_ (n77_af7_split (φ := φ) (w := w) hxabs)
  have hV : 0 ≤ Real.sin φ * ((Vcl - Cl2 (π / 3 - r)) / 2) := by
    refine mul_nonneg (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)).le ?_
    have := abs_Cl2_le (π / 3 - r)
    rw [← Vcl_eq] at this
    linarith [(abs_le.1 this).2]
  have hδ : ‖w - ((π / 3 - r : ℝ) : ℂ)‖ ≤ r * (φ / 2) := by
    have := n77_af7_wx (φ / 2) (-r)
    rwa [show π / 3 + -r = π / 3 - r by ring, abs_neg, abs_of_pos hr, abs_of_pos hθ0] at this
  have hH := n77_af7_harm
  have hG := n77_af7_Gdiff (x := π / 3 - r) hwim 400
  have h401 : (4 : ℝ) / (((400 : ℕ) : ℝ) + 1) = 4 / 401 := by norm_num
  rw [h401] at hG
  have hδ0 := norm_nonneg (w - ((π / 3 - r : ℝ) : ℂ))
  have e1 : ‖w - ((π / 3 - r : ℝ) : ℂ)‖ * (2 * |π / 3 - r| + ‖w - ((π / 3 - r : ℝ) : ℂ)‖) ≤
      r * (φ / 2) * (2 * |π / 3 - r| + r * (φ / 2)) := by gcongr
  have e2 : ‖w - ((π / 3 - r : ℝ) : ℂ)‖ * (harmonic 400 : ℝ) ≤ r * (φ / 2) * 7 :=
    mul_le_mul hδ hH (by exact_mod_cast n77_af7_harm_nonneg 400) (by positivity)
  linarith

/-- The numerical step of `n77_af7_caseS`. -/
lemma n77_af7_numS {φ r a q R : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hr : 0 < r)
    (hrR : r ≤ R) (hxa : |π / 3 - r| ≤ a) (hq0 : 0 ≤ q) (hq : q ≤ (|π / 3 - r| - π / 3) ^ 2)
    (hnum : 0.38 * 0.0035 * R + (R * 0.00175 * (2 * a + R * 0.00175) / 4 +
      (R * 0.00175 * 7 + 4 / 401) / 2) ≤ 0.9999 * (3 / 8 * q)) :
    0.38 * φ * r ≤ Real.cos φ * (3 / 8 * (|π / 3 - r| - π / 3) ^ 2) -
      (r * (φ / 2) * (2 * |π / 3 - r| + r * (φ / 2)) / 4 + (r * (φ / 2) * 7 + 4 / 401) / 2) := by
  have hc : 0.9999 ≤ Real.cos φ := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ); nlinarith
  have hθ : φ / 2 ≤ 0.00175 := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hrt : r * (φ / 2) ≤ R * 0.00175 := mul_le_mul hrR hθ (by positivity) hR0
  have t1 : 0.9999 * (3 / 8 * q) ≤ Real.cos φ * (3 / 8 * (|π / 3 - r| - π / 3) ^ 2) :=
    mul_le_mul hc (by linarith) (by positivity) (by linarith)
  have t2 : r * (φ / 2) * (2 * |π / 3 - r| + r * (φ / 2)) ≤
      R * 0.00175 * (2 * a + R * 0.00175) :=
    mul_le_mul hrt (by linarith) (by positivity) (by positivity)
  have t3 : 0.38 * φ * r ≤ 0.38 * 0.0035 * R := by
    have := mul_le_mul hφ hrR hr.le (by norm_num); nlinarith
  linarith

lemma n77_af7_S1 {φ r : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hr1 : 0.4 ≤ r) (hr2 : r ≤ 1.8) :
    0.38 * φ * r ≤ n77_af6_h 0 (π / 3) (φ / 2) φ (-r) := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  refine le_trans ?_ (n77_af7_caseS hφ0 (by linarith) (by linarith) (by linarith))
  have hx : |π / 3 - r| ≤ 0.7529 := abs_le.2 ⟨by linarith, by linarith⟩
  refine n77_af7_numS hφ0 hφ (by linarith) hr2 hx (q := 0.0865) (by norm_num) ?_ (by norm_num)
  have : 0.2942 ≤ π / 3 - |π / 3 - r| := by linarith
  nlinarith

lemma n77_af7_S2 {φ r : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hr1 : 2.4 ≤ r) (hr2 : r ≤ 2.8) :
    0.38 * φ * r ≤ n77_af6_h 0 (π / 3) (φ / 2) φ (-r) := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  refine le_trans ?_ (n77_af7_caseS hφ0 (by linarith) (by linarith) (by linarith))
  have he : |π / 3 - r| = r - π / 3 := by rw [abs_of_neg (by linarith)]; ring
  have hx : |π / 3 - r| ≤ 1.753 := by rw [he]; linarith
  refine n77_af7_numS hφ0 hφ (by linarith) hr2 hx (q := 0.0933) (by norm_num) ?_ (by norm_num)
  rw [he]
  have : 0.3056 ≤ r - π / 3 - π / 3 := by linarith
  nlinarith

lemma n77_af7_S3 {φ r : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hr1 : 2.8 ≤ r) (hr2 : r ≤ 4) :
    0.38 * φ * r ≤ n77_af6_h 0 (π / 3) (φ / 2) φ (-r) := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  refine le_trans ?_ (n77_af7_caseS hφ0 (by linarith) (by linarith) hr2)
  have he : |π / 3 - r| = r - π / 3 := by rw [abs_of_neg (by linarith)]; ring
  have hx : |π / 3 - r| ≤ 2.953 := by rw [he]; linarith
  refine n77_af7_numS hφ0 hφ (by linarith) hr2 hx (q := 0.4978) (by norm_num) ?_ (by norm_num)
  rw [he]
  have : 0.7056 ≤ r - π / 3 - π / 3 := by linarith
  nlinarith

lemma n77_af7_caseA {φ r : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hr : 4 ≤ r) :
    0.38 * φ * r ≤ n77_af6_h 0 (π / 3) (φ / 2) φ (-r) := by
  have hp2 := Real.pi_lt_d6; have hp1 := Real.pi_gt_d6
  have hθ0 : 0 < φ / 2 := by positivity
  have hsθ : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  rw [n77_af7_h_neg hsθ (by linarith)]
  set w := n77_af6_w (π / 3) (φ / 2) (-r) with hw
  have hwim : w.im ≤ 0 := by rw [hw, n77_af6_w_im]; nlinarith
  set c : ℂ := -(π : ℂ) ^ 2 / 24 + V210.Li2 (cexp (-(I * w))) / 2 + I * Vcl / 2 with hc
  have e1 : cexp (-(φ * I)) * cexp (((φ / 2 : ℝ) : ℂ) * I) = cexp (((-(φ / 2)) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (-(φ * I)) * cexp (((φ / 2 : ℝ) : ℂ) * I) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, e1, ← Complex.exp_add]; push_cast; ring_nf; simp
  have hE : cexp (-(φ * I)) = cexp (((-φ : ℝ) : ℂ) * I) := by push_cast; ring_nf
  have e : cexp (-(φ * I)) * n77_af7_G w = (((π / 3) ^ 2 / 4 : ℝ) : ℂ) * cexp (-(φ * I)) -
      ((π / 6 * r : ℝ) : ℂ) * cexp (((-(φ / 2)) : ℝ) * I) + ((r ^ 2 / 4 : ℝ) : ℂ) +
      cexp (-(φ * I)) * c := by
    have hw2 : w = ((π / 3 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * cexp (((φ / 2 : ℝ) : ℂ) * I) := by
      rw [hw, n77_af6_w]
    rw [n77_af7_G, hc, hw2]
    push_cast
    push_cast at e1 e2
    linear_combination (-(π / 6 * r : ℂ)) * e1 + ((r : ℂ) ^ 2 / 4) * e2
  have hcn : ‖c‖ ≤ 1.7412 := by
    have hL := N46.n46_norm_Li2_le (z := cexp (-(I * w)))
      (by rw [n69_f_norm_emI]; exact Real.exp_le_one_iff.2 hwim)
    have hV := Vcl_le'
    have hV0 : 0 ≤ Vcl := by linarith [Vcl_ge]
    have : ‖c‖ ≤ π ^ 2 / 24 + π ^ 2 / 6 / 2 + Vcl / 2 := by
      rw [hc]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]; norm_num
      · rw [norm_div]; norm_num; linarith
      · rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hV0]; norm_num
    nlinarith
  have hre : -‖c‖ ≤ (cexp (-(φ * I)) * c).re := by
    have := (abs_le.1 (Complex.abs_re_le_norm (cexp (-(φ * I)) * c))).1
    have hn : ‖cexp (-(φ * I))‖ = 1 := by rw [hE, Complex.norm_exp_ofReal_mul_I]
    rwa [norm_mul, hn, one_mul] at this
  have hre0 : (cexp (-(φ * I))).re = Real.cos φ := by
    rw [hE, exp_ofReal_mul_I_re, Real.cos_neg]
  rw [e, add_re, add_re, sub_re, re_ofReal_mul, re_ofReal_mul, ofReal_re, hre0,
    exp_ofReal_mul_I_re, Real.cos_neg]
  have hc1 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc2 : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  have t1 : 0 ≤ (π / 3) ^ 2 / 4 * Real.cos φ := by positivity
  have t2 : π / 6 * r * Real.cos (φ / 2) ≤ π / 6 * r :=
    mul_le_of_le_one_right (by positivity) hc2
  have hpr : π / 6 * r ≤ 0.5236 * r := by nlinarith
  have hφr : 0.38 * φ * r ≤ 0.00133 * r := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r - 4) (by linarith : (0 : ℝ) ≤ r)]

/-! ### Near the saddle `−π/3` -/

/-- `G` with the principal `Li₂` of `ℂ ∖ [1, ∞)`. -/
def n77_af7_Gc (v : ℂ) : ℂ :=
  v ^ 2 / 4 - (π : ℂ) ^ 2 / 24 + Li2c (cexp (-(I * v))) / 2 + I * Vcl / 2

/-- `G′(v) = v/2 + (i/2)log(1 − e^{−iv})`. -/
def n77_af7_G1 (v : ℂ) : ℂ := v / 2 + I / 2 * Complex.log (1 - cexp (-(I * v)))

/-- `G″(v) = 1/2 − e^{−iv}/(2(1 − e^{−iv}))`. -/
def n77_af7_G2 (v : ℂ) : ℂ := 1 / 2 - cexp (-(I * v)) / (2 * (1 - cexp (-(I * v))))

lemma n77_af7_hasDerivAt_Gc {v : ℂ} (hz : cexp (-(I * v)) ∈ Uslit) :
    HasDerivAt n77_af7_Gc (n77_af7_G1 v) v := by
  have h := (((((hasDerivAt_id v).pow 2).div_const 4).sub_const ((π : ℂ) ^ 2 / 24)).add
    (((hasDerivAt_Li2c hz).comp v (n69_f_hasDerivAt_emI v)).div_const 2)).add_const
      (I * Vcl / 2)
  refine h.congr_deriv ?_
  have h0 := Complex.exp_ne_zero (-(I * v))
  rw [fL_eq h0, n77_af7_G1]
  simp only [id]
  field_simp
  ring

lemma n77_af7_hasDerivAt_G1 {v : ℂ} (hz : cexp (-(I * v)) ∈ Uslit) :
    HasDerivAt n77_af7_G1 (n77_af7_G2 v) v := by
  have h := ((hasDerivAt_id v).div_const 2).add
    ((((n69_f_hasDerivAt_emI v).const_sub 1).clog hz).const_mul (I / 2))
  refine h.congr_deriv ?_
  have h1 : 1 - cexp (-(I * v)) ≠ 0 := slitPlane_ne_zero hz
  rw [n77_af7_G2]
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n77_af7_G_eq {v : ℂ} (hv : v.im ≤ 0) (hz : cexp (-(I * v)) ∈ Uslit) :
    n77_af7_G v = n77_af7_Gc v := by
  rw [n77_af7_G, n77_af7_Gc, Li2c_eq_Li2 _ (n69_f_ne_one hz)]
  rw [n69_f_norm_emI]; exact Real.exp_le_one_iff.2 hv

lemma n77_af7_G1_s : n77_af7_G1 ((-(π / 3) : ℝ) : ℂ) = 0 := by
  have hp := Real.pi_pos
  have e : 1 - cexp (-(I * ((-(π / 3) : ℝ) : ℂ))) = cexp (((-(π / 3)) : ℝ) * I) := by
    have e1 : -(I * ((-(π / 3) : ℝ) : ℂ)) = ((π / 3 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1]
    apply Complex.ext
    · rw [sub_re, one_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg,
        Real.cos_pi_div_three]; norm_num
    · rw [sub_im, one_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg]; ring
  rw [n77_af7_G1, e, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The rectangle around the segments near the saddle. -/
def n77_af7_K : Set ℂ := {v | -1.36 ≤ v.re ∧ v.re ≤ -0.74 ∧ -0.005 ≤ v.im ∧ v.im ≤ 0}

lemma n77_af7_convK : Convex ℝ n77_af7_K := by
  intro x hx y hy a b ha hb hab
  simp only [n77_af7_K, Set.mem_ofPred_eq, add_re, add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨g1, g2, g3, g4⟩ := hy
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma n77_af7_K_mem {v : ℂ} (hv : v ∈ n77_af7_K) :
    cexp (-(I * v)) ∈ Uslit ∧ 0.67 ≤ Real.sin (-v.re) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hp := Real.pi_gt_three
  have hs : 0.67 ≤ Real.sin (-v.re) := by
    have := Real.sin_gt_sub_cube (x := 0.74) (by norm_num)
    have hm : Real.sin 0.74 ≤ Real.sin (-v.re) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    norm_num at this; linarith
  refine ⟨?_, hs⟩
  rw [mem_Ud]; right
  have : (cexp (-(I * v))).im = Real.exp v.im * Real.sin (-v.re) := by
    rw [Complex.exp_im]; simp
  rw [this]; exact mul_ne_zero (Real.exp_pos _).ne' (by linarith)

lemma n77_af7_G2_le {v : ℂ} (hv : v ∈ n77_af7_K) : ‖n77_af7_G2 v‖ ≤ 1.25 := by
  have hs := (n77_af7_K_mem hv).2
  have hr := n77_af7_ratio (-v) (by rw [neg_re]; linarith)
  rw [neg_re, abs_of_pos (by linarith)] at hr
  have e : n77_af7_G2 v = 1 / 2 - (cexp (I * -v) / (1 - cexp (I * -v))) / 2 := by
    rw [n77_af7_G2, show I * -v = -(I * v) by ring]; field_simp
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_one]
  have : 1 / Real.sin (-v.re) ≤ 1 / 0.67 := one_div_le_one_div_of_le (by norm_num) hs
  linarith

lemma n77_af7_seg {x w v : ℂ} (hv : v ∈ segment ℝ x w) : ‖v - x‖ ≤ ‖w - x‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  have e : a • x + b • w - x = b • (w - x) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [e, norm_smul, Real.norm_of_nonneg hb]
  have : b ≤ 1 := by linarith
  nlinarith [norm_nonneg (w - x)]

/-- `Cl₂ ≥ 0.885` on `[0.75, 1.36]`. -/
lemma n77_af7_Cl2_lb {y : ℝ} (h1 : 0.75 ≤ y) (h2 : y ≤ 1.36) : 0.885 ≤ Cl2 y := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hd : ∀ t ∈ Icc (0.75 : ℝ) 1.36, HasDerivWithinAt Cl2 (-Real.log (2 * Real.sin (t / 2)))
      (Icc 0.75 1.36) t :=
    fun t ht ↦ (hasDerivAt_Cl2 (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0.75 : ℝ) 1.36, ‖-Real.log (2 * Real.sin (t / 2))‖ ≤ 0.366 := by
    intro t ht
    have hs1 : 0.7324 ≤ 2 * Real.sin (t / 2) := by
      have := Real.sin_gt_sub_cube (x := 0.375) (by norm_num)
      have hm : Real.sin 0.375 ≤ Real.sin (t / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
          (by linarith [ht.1])
      norm_num at this; linarith
    have hs2 : 2 * Real.sin (t / 2) ≤ 1.36 := by
      have := Real.sin_le (x := t / 2) (by linarith [ht.1]); linarith [ht.2]
    have hpos : 0 < 2 * Real.sin (t / 2) := by linarith
    rw [norm_neg, Real.norm_eq_abs, abs_le]
    constructor
    · have := Real.one_sub_inv_le_log_of_pos hpos
      have : (2 * Real.sin (t / 2))⁻¹ ≤ 1 / 0.7324 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hs1
      linarith
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (x := π / 3) ⟨by linarith, by linarith⟩ ⟨h1, h2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hV : Cl2 (π / 3) = Vcl := Vcl_eq.symm
  have hV1 := Vcl_ge
  have hy : |y - π / 3| ≤ 0.3129 := by rw [abs_le]; constructor <;> linarith
  have := (abs_le.1 h).1
  rw [hV] at this
  nlinarith [abs_nonneg (y - π / 3)]

set_option maxHeartbeats 800000 in
-- many local definitions and nonlinear numerics
lemma n77_af7_caseE {φ r : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hr1 : 1.8 ≤ r) (hr2 : r ≤ 2.4) :
    0.38 * φ * r ≤ n77_af6_h 0 (π / 3) (φ / 2) φ (-r) := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hθ0 : 0 < φ / 2 := by positivity
  have hsθ : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsθ' : Real.sin (φ / 2) ≤ φ / 2 := Real.sin_le hθ0.le
  have hcθ : 1 - (φ / 2) ^ 2 / 2 ≤ Real.cos (φ / 2) := Real.one_sub_sq_div_two_le_cos
  have hcθ1 : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  set w := n77_af6_w (π / 3) (φ / 2) (-r) with hw
  set x : ℝ := π / 3 - r with hx
  set s : ℂ := ((-(π / 3) : ℝ) : ℂ) with hs
  have hwre : w.re = π / 3 - r * Real.cos (φ / 2) := by rw [hw, n77_af6_w_re]; ring
  have hwim : w.im = -(r * Real.sin (φ / 2)) := by rw [hw, n77_af6_w_im]; ring
  have hwK : w ∈ n77_af7_K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwre]; nlinarith
    · rw [hwre]; nlinarith
    · rw [hwim]; nlinarith
    · rw [hwim]; nlinarith
  have hxK : (x : ℂ) ∈ n77_af7_K := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ofReal_re, ofReal_im, hx] <;> linarith
  have hsK : s ∈ n77_af7_K := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hs, ofReal_re, ofReal_im] <;> linarith
  have hxabs : |x| ≤ 2 * π := by rw [abs_le]; constructor <;> linarith
  rw [n77_af7_h_neg hsθ (by linarith)]
  refine le_trans ?_ (n77_af7_split (φ := φ) (w := w) hxabs)
  -- the error
  have hδ : ‖w - (x : ℂ)‖ ≤ r * (φ / 2) := by
    have := n77_af7_wx (φ / 2) (-r)
    rwa [show π / 3 + -r = x by rw [hx]; ring, abs_neg, abs_of_pos (by linarith),
      abs_of_pos hθ0] at this
  have hK1 : ∀ v ∈ n77_af7_K, ‖n77_af7_G1 v‖ ≤ 1.25 * ‖v - s‖ := by
    intro v hv
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := n77_af7_G1)
      (f' := n77_af7_G2) (s := n77_af7_K)
      (fun u hu ↦ (n77_af7_hasDerivAt_G1 (n77_af7_K_mem hu).1).hasDerivWithinAt)
      (fun u hu ↦ n77_af7_G2_le hu) n77_af7_convK hsK hv
    rwa [hs, n77_af7_G1_s, sub_zero] at this
  have hseg : segment ℝ (x : ℂ) w ⊆ n77_af7_K := n77_af7_convK.segment_subset hxK hwK
  have hxs : ‖(x : ℂ) - s‖ = |x + π / 3| := by
    rw [hs, show (x : ℂ) - ((-(π / 3) : ℝ) : ℂ) = ((x + π / 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hb : ∀ v ∈ segment ℝ (x : ℂ) w,
      ‖n77_af7_G1 v‖ ≤ 1.25 * (|x + π / 3| + ‖w - (x : ℂ)‖) := by
    intro v hv
    refine (hK1 v (hseg hv)).trans ?_
    have : ‖v - s‖ ≤ |x + π / 3| + ‖w - (x : ℂ)‖ := by
      calc ‖v - s‖ ≤ ‖v - x‖ + ‖(x : ℂ) - s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖w - (x : ℂ)‖ + |x + π / 3| := by rw [hxs]; gcongr; exact n77_af7_seg hv
        _ = _ := by ring
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := n77_af7_Gc)
    (f' := n77_af7_G1)
    (fun u hu ↦ (n77_af7_hasDerivAt_Gc (n77_af7_K_mem (hseg hu)).1).hasDerivWithinAt) hb
    (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [← n77_af7_G_eq hwK.2.2.2 (n77_af7_K_mem hwK).1,
    ← n77_af7_G_eq hxK.2.2.2 (n77_af7_K_mem hxK).1] at hmvt
  -- numerics
  set ξ := x + π / 3 with hξ
  have hξa : |ξ| ≤ 0.31 := by rw [abs_le]; constructor <;> linarith
  have hxa : |x| - π / 3 = -ξ := by rw [abs_of_neg (by linarith)]; ring
  have hCl : Cl2 x = -Cl2 (-x) := by rw [Cl2_neg, neg_neg]
  have hCl1 := n77_af7_Cl2_lb (y := -x) (by linarith) (by linarith)
  have hV1 := Vcl_ge
  have hc : 0.9999 ≤ Real.cos φ := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ); nlinarith
  have hsin : 0.9999 * φ ≤ Real.sin φ := by
    have := Real.sin_gt_sub_cube hφ0; nlinarith
  have hrt : r * (φ / 2) ≤ 1.2 * φ := by nlinarith
  have hδ0 := norm_nonneg (w - (x : ℂ))
  have t1 : 0.9999 * (3 / 8 * ξ ^ 2) ≤ Real.cos φ * (3 / 8 * (|x| - π / 3) ^ 2) := by
    rw [hxa, neg_sq]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have t2 : 0.9999 * φ * 0.9425 ≤ Real.sin φ * ((Vcl - Cl2 x) / 2) := by
    rw [hCl]
    exact mul_le_mul hsin (by linarith) (by norm_num) (by linarith)
  have t3 : ‖n77_af7_G w - n77_af7_G x‖ ≤ 1.25 * (|ξ| + 1.2 * φ) * (1.2 * φ) := by
    refine hmvt.trans ?_
    have := hδ.trans hrt
    have h0 : 0 ≤ 1.25 * (|ξ| + ‖w - (x : ℂ)‖) := by positivity
    calc 1.25 * (|ξ| + ‖w - (x : ℂ)‖) * ‖w - (x : ℂ)‖
        ≤ 1.25 * (|ξ| + 1.2 * φ) * ‖w - (x : ℂ)‖ := by gcongr
      _ ≤ 1.25 * (|ξ| + 1.2 * φ) * (1.2 * φ) := by gcongr
  have t4 : 0.38 * φ * r ≤ 0.38 * φ * 2.4 := by nlinarith
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  have hu2 : ξ ^ 2 = u ^ 2 := (sq_abs ξ).symm
  have hsq := sq_nonneg (0.6 * u - 1.25 * φ)
  have hφφ := mul_nonneg hφ0.le (by linarith : (0 : ℝ) ≤ 0.0035 - φ)
  have key : 0.38 * φ * 2.4 ≤ 0.9999 * (3 / 8 * ξ ^ 2) + 0.9999 * φ * 0.9425 -
      1.25 * (u + 1.2 * φ) * (1.2 * φ) := by
    rw [hu2]; nlinarith
  linarith

/-! ### Near `λ = 0` and `λ ≥ 0` -/

lemma n77_af7_H2_eq (φ l : ℝ) : n77_af6_H2 (π / 3) (φ / 2) φ l =
    1 + (cexp (I * n77_af6_w (π / 3) (φ / 2) l) /
      (1 - cexp (I * n77_af6_w (π / 3) (φ / 2) l))).re / 2 := by
  have e2 : cexp (-(φ * I)) * cexp (((φ / 2 : ℝ) : ℂ) * I) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf; simp
  rw [n77_af6_H2, e2, one_mul, n69_f_S, neg_div]
  set q := cexp (I * n77_af6_w (π / 3) (φ / 2) l) / (1 - cexp (I * n77_af6_w (π / 3) (φ / 2) l))
  rw [show (1 : ℂ) - -q / 2 = 1 + q / 2 by ring, add_re, one_re, Complex.div_ofNat_re]

/-- One-sided version of `N76.n76_gp_quad`. -/
lemma n77_af7_quad {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (h0 : g 0 = 0) (h1 : g1 0 = 0) {c x : ℝ}
    (hc : ∀ y ∈ uIcc 0 x, c ≤ g2 y) : c * x ^ 2 / 2 ≤ g x := by
  set k : ℝ → ℝ := fun t ↦ g t - c * t ^ 2 / 2
  set k1 : ℝ → ℝ := fun t ↦ g1 t - c * t
  have hk : ∀ t, HasDerivAt k (k1 t) t := fun t ↦ by
    have := (hg t).sub (((hasDerivAt_pow 2 t).const_mul c).div_const 2)
    refine this.congr_deriv ?_
    simp only [k1]; push_cast; ring
  have hk1 : ∀ t, HasDerivAt k1 (g2 t - c) t := fun t ↦ by
    have := (hg1 t).sub ((hasDerivAt_id t).const_mul c)
    refine this.congr_deriv ?_
    simp
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t ↦ (hk t).continuousAt
  have hk1c : Continuous k1 := continuous_iff_continuousAt.2 fun t ↦ (hk1 t).continuousAt
  have hk0 : k 0 = 0 := by simp [k, h0]
  have hk10 : k1 0 = 0 := by simp [k1, h1]
  suffices 0 ≤ k x by simp only [k] at this; linarith
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k1 hx0 hkc.continuousOn
      fun t _ ↦ hk t
    obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope k1 (fun t ↦ g2 t - c) hξ.2
      hk1c.continuousOn fun t _ ↦ hk1 t
    have hηa : η ∈ uIcc 0 x := by
      rw [uIcc_of_ge hx0.le]; constructor <;> linarith [hξ.1, hξ.2, hη.1, hη.2]
    have hpos : 0 ≤ g2 η - c := by linarith [hc η hηa]
    rw [hk10] at hηe
    have hξneg : ξ < 0 := hξ.2
    have hk1ξ : k1 ξ ≤ 0 := by
      have : (0 - k1 ξ) / (0 - ξ) ≥ 0 := by rw [← hηe]; exact hpos
      have h' : 0 < 0 - ξ := by linarith
      rw [ge_iff_le, le_div_iff₀ h'] at this; linarith
    rw [hk0] at hξe
    have h' : 0 < 0 - x := by linarith
    have : k1 ξ * (0 - x) = 0 - k x := by rw [hξe]; field_simp
    nlinarith
  · simp [hk0]
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k1 hx0 hkc.continuousOn
      fun t _ ↦ hk t
    obtain ⟨η, hη, hηe⟩ := exists_hasDerivAt_eq_slope k1 (fun t ↦ g2 t - c) hξ.1
      hk1c.continuousOn fun t _ ↦ hk1 t
    have hηa : η ∈ uIcc 0 x := by
      rw [uIcc_of_le hx0.le]; constructor <;> linarith [hξ.1, hξ.2, hη.1, hη.2]
    have hpos : 0 ≤ g2 η - c := by linarith [hc η hηa]
    rw [hk10] at hηe
    have hk1ξ : 0 ≤ k1 ξ := by
      have : (k1 ξ - 0) / (ξ - 0) ≥ 0 := by rw [← hηe]; exact hpos
      have h' : 0 < ξ - 0 := by linarith [hξ.1]
      rw [ge_iff_le, le_div_iff₀ h'] at this; linarith
    rw [hk0] at hξe
    have : k1 ξ * (x - 0) = k x - 0 := by rw [hξe]; field_simp
    nlinarith

lemma n77_af7_H2_pos {φ l : ℝ} (hs : 0 < Real.sin (φ / 2)) (hl : 0 ≤ l) :
    3 / 4 ≤ n77_af6_H2 (π / 3) (φ / 2) φ l := by
  rw [n77_af7_H2_eq]
  have hn : ‖cexp (I * n77_af6_w (π / 3) (φ / 2) l)‖ ≤ 1 := by
    rw [n69_f_norm_eI, n77_af6_w_im]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have := n77_af7_re_ratio hn
  linarith

lemma n77_af7_H2_small {φ l : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ 0.0035) (hl0 : -0.4 ≤ l)
    (hl : l ≤ 0) : 0.16 ≤ n77_af6_H2 (π / 3) (φ / 2) φ l := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  rw [n77_af7_H2_eq]
  set w := n77_af6_w (π / 3) (φ / 2) l
  have hre : w.re = π / 3 + l * Real.cos (φ / 2) := n77_af6_w_re l
  have hc0 : 0 ≤ Real.cos (φ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc1 : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  have hw1 : 0.64 ≤ w.re := by rw [hre]; nlinarith
  have hw2 : w.re ≤ π / 2 := by rw [hre]; nlinarith
  have hsn : 0.5963 ≤ Real.sin w.re := by
    have := Real.sin_gt_sub_cube (x := 0.64) (by norm_num)
    have hm : Real.sin 0.64 ≤ Real.sin w.re :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hw2 hw1
    norm_num at this; linarith
  have hr := n77_af7_ratio w (by linarith)
  rw [abs_of_pos (by linarith)] at hr
  have h1 : 1 / Real.sin w.re ≤ 1 / 0.5963 := one_div_le_one_div_of_le (by norm_num) hsn
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm
    (cexp (I * w) / (1 - cexp (I * w)))).trans (hr.trans h1))).1
  linarith

/-! ### Lemma P414 (3) -/

/-- **Lemma P414 (3)** of v290: for `0 < φ ≤ 0.2°` and `θ = φ/2`, `cos(φ − θ) > 0.9999` and
`h_{+,φ/2,φ}(λ) ≥ 0.38φ·min(λ², |λ|)` for all real `λ`.

Scope: `h_{+,θ,φ} = n77_af5_hp θ φ` (as in Lemma P414 (2)). The proof differs from the text's
case analysis in the middle ranges: for `λ = −r`, `r ∈ [0.4, 1.8] ∪ [2.4, 4]` it bounds
`Li₂(e^{−iw}) − Li₂(e^{−ix})` through the series instead of `Φ′` along the segment, and on
`[1.8, 2.4]` it bounds `G″` and compares with the real axis instead of expanding to third order
at the saddle; the ranges `r ≤ 0.4` and `λ ≥ 0` use `h″` as in the text.

[formalises: v290 Lemma P414 (3)] -/
theorem n77_af7_P414_three : ∀ φ ∈ Ioc 0 (n77_af3_deg 0.2),
    0.9999 < Real.cos (φ - φ / 2) ∧
      ∀ l : ℝ, 0.38 * φ * min (l ^ 2) |l| ≤ n77_af5_hp (φ / 2) φ l := by
  intro φ ⟨hφ0, hφ1⟩
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hφ : φ ≤ 0.0035 := by unfold n77_af3_deg at hφ1; linarith
  refine ⟨?_, fun l ↦ ?_⟩
  · rw [show φ - φ / 2 = φ / 2 by ring]
    have := Real.one_sub_sq_div_two_le_cos (x := φ / 2); nlinarith
  rw [n77_af6_hp_eq]
  have hθ0 : 0 < φ / 2 := by positivity
  have hs : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hx : |π / 3 - π| < π := by rw [abs_lt]; constructor <;> linarith
  have hg := fun t ↦ n77_af6_hasDerivAt_h (m := 0) (φ := φ) hx hs t
  have hg1 := fun t ↦ n77_af6_hasDerivAt_dh (m := 0) (φ := φ) hx hs t
  have h0 : n77_af6_h 0 (π / 3) (φ / 2) φ 0 = 0 := n77_af6_h_zero
  have h1 : n77_af6_dh 0 (π / 3) (φ / 2) φ 0 = 0 := n77_af6_dh_zero n77_af6_dF_p
  have hmin2 : min (l ^ 2) |l| ≤ l ^ 2 := min_le_left _ _
  have hmin1 : min (l ^ 2) |l| ≤ |l| := min_le_right _ _
  have hk : 0 ≤ 0.38 * φ := by positivity
  rcases le_or_gt 0 l with hl | hl
  · have hq := n77_af7_quad hg hg1 h0 h1 (c := 3 / 4) (x := l) fun y hy ↦ by
      rw [uIcc_of_le hl] at hy; exact n77_af7_H2_pos hs hy.1
    have := mul_le_mul_of_nonneg_left hmin2 hk
    nlinarith
  rcases le_or_gt (-0.4) l with hl4 | hl4
  · have hq := n77_af7_quad hg hg1 h0 h1 (c := 0.16) (x := l) fun y hy ↦ by
      rw [uIcc_of_ge hl.le] at hy; exact n77_af7_H2_small hφ0 hφ (by linarith [hy.1]) hy.2
    have := mul_le_mul_of_nonneg_left hmin2 hk
    nlinarith
  have hla : |l| = -l := abs_of_neg hl
  have key : 0.38 * φ * (-l) ≤ n77_af6_h 0 (π / 3) (φ / 2) φ (-(-l)) := by
    rcases le_or_gt (-l) 1.8 with h18 | h18
    · exact n77_af7_S1 hφ0 hφ (by linarith) h18
    rcases le_or_gt (-l) 2.4 with h24 | h24
    · exact n77_af7_caseE hφ0 hφ h18.le h24
    rcases le_or_gt (-l) 2.8 with h28 | h28
    · exact n77_af7_S2 hφ0 hφ h24.le h28
    rcases le_or_gt (-l) 4 with h4 | h4
    · exact n77_af7_S3 hφ0 hφ h28.le h4
    · exact n77_af7_caseA hφ0 hφ h4.le
  rw [neg_neg] at key
  have := mul_le_mul_of_nonneg_left hmin1 hk
  rw [hla] at this ⊢
  linarith

/-- **Lemma P414** of v290, all parts: the 14 patches for `I₋` (`n77_af6_P414_one`), the 15
patches for `I₊` (`n77_af6_P414_two`) and the wedge (`n77_af7_P414_three`).

Scope: as in the three parts.

[formalises: v290 Lemma P414] -/
theorem n77_af7_P414 : n77_af5_P414one ∧ n77_af5_P414two ∧ type_of% n77_af7_P414_three :=
  ⟨n77_af6_P414_one, n77_af6_P414_two, n77_af7_P414_three⟩

end MockTheta.N77
