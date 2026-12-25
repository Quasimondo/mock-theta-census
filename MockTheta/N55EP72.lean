module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import QSeries.Analytic.PeriodicFourier
import Mathlib.Tactic

/-!
# v94 Lemma P72: periodic functions whose `S`-transform continues to `ℂ′`

Let `M ≥ 1` and `h` holomorphic on the upper half-plane with `h(w + M) = h(w)`, such that
`z ↦ z⁻¹h(−1/z)` continues to a holomorphic function `k` on `ℂ′ = ℂ ∖ (−∞, 0]`.

* (i) `h` continues to an entire `M`-periodic function (`n55e_P72_entire`), with the Fourier
  expansion `Σ c_m e^{2πimw/M}` and `c_m = O(e^{−Km})` (`n55e_lemmaP72_i`, via
  `QSeries.Analytic.PeriodicFourier`);
* (ii) if `k(z) = O(|z|^{−C})` on `Re z ≥ 0`, `0 < |z| ≤ 1`, with `C < 1`, then `h = 0`
  (`n55e_lemmaP72_ii`).

The continuation is that of the text: `g₀(w) = −w⁻¹k(−1/w)` on `Re w < 0` and
`g(w) = g₀(w − NM)` for any `N` with `Re(w − NM) < 0` (well defined by the identity theorem
on the left half-plane).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N55

open Complex Filter Topology Set Function

section P72

variable {M : ℕ} {h k : ℂ → ℂ}

/-- The continuation of `h` to the left half-plane: `g₀(w) = −w⁻¹·k(−1/w)`. -/
def n55e_P72_g0 (k : ℂ → ℂ) (w : ℂ) : ℂ := -w⁻¹ * k (-1 / w)

theorem n55e_P72_neg_inv_mem {w : ℂ} (hw : w.re < 0) : -1 / w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have : (-1 / w).re = -w.re / normSq w := by
    rw [neg_div, neg_re, one_div, inv_re]; ring
  rw [this]
  exact div_pos (by linarith) (normSq_pos.mpr hw0)

theorem n55e_P72_g0_diff (hk : DifferentiableOn ℂ k slitPlane) {w : ℂ} (hw : w.re < 0) :
    DifferentiableAt ℂ (n55e_P72_g0 k) w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ -1 / w) w :=
    (differentiableAt_const _).div differentiableAt_id hw0
  have h2 : DifferentiableAt ℂ k (-1 / w) :=
    hk.differentiableAt (isOpen_slitPlane.mem_nhds (n55e_P72_neg_inv_mem hw))
  exact ((differentiableAt_inv hw0).neg).mul (h2.comp w h1)

theorem n55e_P72_g0_eq (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z) {w : ℂ}
    (hw : 0 < w.im) : n55e_P72_g0 k w = h w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have him : 0 < (-1 / w).im := by
    rw [neg_div, neg_im, one_div, inv_im]
    exact by
      have := normSq_pos.mpr hw0
      rw [neg_div, neg_neg]; positivity
  have := hhk (-1 / w) him
  rw [n55e_P72_g0, ← this]
  have e : -1 / (-1 / w) = w := by field_simp
  rw [e]
  field_simp

/-- One step of periodicity of `g₀` on the left half-plane (identity theorem). -/
theorem n55e_P72_g0_step (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane)
    (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z) {w : ℂ} (hw : w.re < 0) :
    n55e_P72_g0 k (w - M) = n55e_P72_g0 k w := by
  set L : Set ℂ := {w | w.re < 0}
  have hLo : IsOpen L := isOpen_re_lt 0
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hsub : ∀ w ∈ L, (w - M).re < 0 := fun w hw ↦ by
    simp only [sub_re, natCast_re]; simp only [L, mem_ofPred_eq] at hw; linarith
  have hf1 : DifferentiableOn ℂ (fun w ↦ n55e_P72_g0 k (w - M)) L := fun w hw ↦
    ((n55e_P72_g0_diff hk (hsub w hw)).comp w
      (differentiableAt_id.sub (differentiableAt_const _))).differentiableWithinAt
  have hf2 : DifferentiableOn ℂ (n55e_P72_g0 k) L := fun w hw ↦
    (n55e_P72_g0_diff hk hw).differentiableWithinAt
  have hz₀ : (-1 + I : ℂ) ∈ L := by simp [L]
  have heq : (fun w ↦ n55e_P72_g0 k (w - M)) =ᶠ[𝓝 (-1 + I)] n55e_P72_g0 k := by
    have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
    filter_upwards [hU.mem_nhds (by simp : (0 : ℝ) < (-1 + I).im)] with w hw
    have hw' : 0 < (w - M).im := by simpa using hw
    rw [n55e_P72_g0_eq hhk hw', n55e_P72_g0_eq hhk hw, ← hper _ hw', sub_add_cancel]
  exact (hf1.analyticOnNhd hLo).eqOn_of_preconnected_of_eventuallyEq (hf2.analyticOnNhd hLo)
    (convex_halfSpace_re_lt 0).isPreconnected hz₀ heq hw

/-- The entire continuation: `g(w) = g₀(w − NM)` with `N = ⌊Re w / M⌋ + 1`. -/
def n55e_P72_g (M : ℕ) (k : ℂ → ℂ) (w : ℂ) : ℂ :=
  n55e_P72_g0 k (w - ((⌊w.re / M⌋ + 1 : ℤ) : ℂ) * M)

theorem n55e_P72_g0_iter (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane) (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z)
    (n : ℕ) {w : ℂ} (hw : w.re < 0) : n55e_P72_g0 k (w - n * M) = n55e_P72_g0 k w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw' : (w - n * M).re < 0 := by
      simp only [sub_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
      have : (0 : ℝ) ≤ n * M := by positivity
      linarith
    rw [← ih, ← n55e_P72_g0_step hper hk hhk hw']
    congr 1; push_cast; ring

theorem n55e_P72_g_eq (hM : 1 ≤ M) (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane) (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z)
    (w : ℂ) (N : ℤ) (hN : w.re < N * M) :
    n55e_P72_g M k w = n55e_P72_g0 k (w - N * M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ N₁ N₂ : ℤ, N₁ ≤ N₂ → w.re < N₁ * M →
      n55e_P72_g0 k (w - N₂ * M) = n55e_P72_g0 k (w - N₁ * M) := by
    intro N₁ N₂ h12 h1
    have hw1 : (w - N₁ * M).re < 0 := by
      simp only [sub_re, mul_re, intCast_re, intCast_im, natCast_re, natCast_im, mul_zero,
        sub_zero]
      linarith
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h12)
    rw [← n55e_P72_g0_iter hper hk hhk n hw1]
    congr 1
    have : (N₂ : ℂ) = N₁ + n := by exact_mod_cast (by omega : N₂ = N₁ + n)
    rw [this]; ring
  set N₀ : ℤ := ⌊w.re / M⌋ + 1 with hN₀
  have h0 : w.re < N₀ * M := by
    have := Int.lt_floor_add_one (w.re / M)
    rw [div_lt_iff₀ hM0] at this
    simpa [hN₀] using this
  change n55e_P72_g0 k (w - (N₀ : ℂ) * M) = _
  rcases le_total N₀ N with h | h
  · exact (key N₀ N h h0).symm
  · exact key N N₀ h hN

/-- `h` is invariant under all integer multiples of the period. -/
theorem n55e_P72_h_zper (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w) (j : ℤ) {w : ℂ}
    (hw : 0 < w.im) : h (w + j * M) = h w := by
  have hn : ∀ n : ℕ, ∀ w : ℂ, 0 < w.im → h (w + n * M) = h w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w hw
      have hw' : 0 < (w + n * M).im := by simpa using hw
      rw [← ih w hw, ← hper _ hw']
      congr 1; push_cast; ring
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · exact_mod_cast hn n w hw
  · have hw' : 0 < (w + -(n : ℤ) * M).im := by simpa using hw
    have := hn n _ hw'
    push_cast at this ⊢
    rw [← this]; congr 1; ring

/-- **Lemma P72 (i), the continuation**: `h` continues to an entire `M`-periodic function. -/
theorem n55e_P72_entire (hM : 1 ≤ M) (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane) (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z) :
    Differentiable ℂ (n55e_P72_g M k) ∧ (∀ w : ℂ, 0 < w.im → n55e_P72_g M k w = h w) ∧
      ∀ w : ℂ, n55e_P72_g M k (w + M) = n55e_P72_g M k w := by
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_, fun w ↦ ?_⟩
  · set N : ℤ := ⌊w.re / M⌋ + 2 with hN
    have h0 : w.re + 1 < N * M := by
      have := Int.lt_floor_add_one (w.re / M)
      rw [div_lt_iff₀ (by linarith)] at this
      have e : (N : ℝ) * M = (⌊w.re / M⌋ + 1 : ℤ) * M + M := by rw [hN]; push_cast; ring
      rw [e]; push_cast; linarith
    have hev : n55e_P72_g M k =ᶠ[𝓝 w] fun w' ↦ n55e_P72_g0 k (w' - N * M) := by
      filter_upwards [Metric.ball_mem_nhds w one_pos] with w' hw'
      refine n55e_P72_g_eq hM hper hk hhk w' N ?_
      have h4 : ‖w' - w‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw'
      have h3 : |w'.re - w.re| ≤ 1 := by
        have := (abs_re_le_norm (w' - w)).trans h4.le
        simpa using this
      linarith [abs_le.mp h3]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hre : (w - N * M).re < 0 := by
      simp only [sub_re, mul_re, intCast_re, intCast_im, natCast_re, natCast_im, mul_zero,
        sub_zero]
      linarith
    exact (n55e_P72_g0_diff hk hre).comp w (differentiableAt_id.sub (differentiableAt_const _))
  · set N : ℤ := ⌊w.re / M⌋ + 1 with hN
    have h0 : w.re < N * M := by
      have := Int.lt_floor_add_one (w.re / M)
      rw [div_lt_iff₀ (by linarith)] at this
      simpa [hN] using this
    rw [n55e_P72_g_eq hM hper hk hhk w N h0]
    have hw' : 0 < (w - N * M).im := by simpa using hw
    rw [n55e_P72_g0_eq hhk hw', ← n55e_P72_h_zper hper N hw']
    congr 1; ring
  · set N : ℤ := ⌊w.re / M⌋ + 1 with hN
    have h0 : w.re < N * M := by
      have := Int.lt_floor_add_one (w.re / M)
      rw [div_lt_iff₀ (by linarith)] at this
      simpa [hN] using this
    rw [n55e_P72_g_eq hM hper hk hhk w N h0,
      n55e_P72_g_eq hM hper hk hhk (w + M) (N + 1) (by simp; linarith)]
    congr 1; push_cast; ring

theorem n55e_P72_g0_bound {C c : ℝ}
    (hbd : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 → ‖k z‖ ≤ c * ‖z‖ ^ (-C)) {w : ℂ}
    (hw : w.re < 0) (hw1 : 1 ≤ ‖w‖) : ‖n55e_P72_g0 k w‖ ≤ |c| * ‖w‖ ^ (C - 1) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hn0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hz := n55e_P72_neg_inv_mem hw
  have hzre : 0 ≤ (-1 / w).re := by
    have : (-1 / w).re = -w.re / normSq w := by
      rw [neg_div, neg_re, one_div, inv_re]; ring
    rw [this]; exact div_nonneg (by linarith) (normSq_nonneg w)
  have hzn : ‖-1 / w‖ = ‖w‖⁻¹ := by rw [norm_div, norm_neg, norm_one, one_div]
  have hz1 : ‖-1 / w‖ ≤ 1 := by rw [hzn]; exact inv_le_one_of_one_le₀ hw1
  have hb := hbd (-1 / w) hzre (by simp [hw0]) hz1
  rw [hzn, Real.inv_rpow hn0.le, Real.rpow_neg hn0.le, inv_inv] at hb
  rw [n55e_P72_g0, norm_mul, norm_neg, norm_inv, Real.rpow_sub_one hn0.ne', div_eq_mul_inv]
  calc ‖w‖⁻¹ * ‖k (-1 / w)‖ ≤ ‖w‖⁻¹ * (c * ‖w‖ ^ C) := by gcongr
    _ ≤ ‖w‖⁻¹ * (|c| * ‖w‖ ^ C) := by gcongr; exact le_abs_self c
    _ = |c| * (‖w‖ ^ C * ‖w‖⁻¹) := by ring

/-- **Lemma P72 (ii)**: if moreover `k(z) = O(|z|^{−C})` on `Re z ≥ 0`, `0 < |z| ≤ 1`, with
`C < 1`, then `h = 0`.

Scope: `M ≥ 1` is a natural number; "holomorphic on `ℂ′`" is `DifferentiableOn ℂ k slitPlane`
(`ℂ′ = ℂ ∖ (−∞, 0]`), the continuation hypothesis is `z⁻¹·h(−1/z) = k(z)` for `Im z > 0`; the
holomorphy of `h` on the upper half-plane is not assumed (it follows from that of `k`). The
`O`-bound is `‖k(z)‖ ≤ c·|z|^{−C}` for all `z ≠ 0` with `Re z ≥ 0`, `|z| ≤ 1`, with one constant
`c`. The conclusion is `h(w) = 0` for `Im w > 0`. The proof is that of the text (the continuation
of part (i), boundedness on a period strip, Liouville).
[formalises: v94 Lemma P72 (ii)] -/
theorem n55e_lemmaP72_ii (hM : 1 ≤ M) (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane) (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z)
    {C c : ℝ} (hC : C < 1)
    (hbd : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 → ‖k z‖ ≤ c * ‖z‖ ^ (-C)) :
    ∀ w : ℂ, 0 < w.im → h w = 0 := by
  obtain ⟨hg, hgh, hgp⟩ := n55e_P72_entire hM hper hk hhk
  set g := n55e_P72_g M k with hgdef
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hP : Periodic g (M : ℂ) := hgp
  -- on the strip `Re w ≤ −M`, `|w| ≥ 1`: `g = g₀`
  have hstrip : ∀ w : ℂ, w.re ≤ -M → ‖g w‖ ≤ |c| * ‖w‖ ^ (C - 1) ∧ 1 ≤ ‖w‖ := by
    intro w hw
    have hre : w.re < 0 := by linarith
    have hw1 : 1 ≤ ‖w‖ := by
      have := abs_re_le_norm w
      rw [abs_of_neg hre] at this; linarith
    refine ⟨?_, hw1⟩
    rw [hgdef, n55e_P72_g_eq hM hper hk hhk w 0 (by simpa using hre)]
    simpa using n55e_P72_g0_bound hbd hre hw1
  have hpow : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ^ (C - 1) ≤ 1 := fun w hw ↦
    Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith)
  have hbdd : ∀ w : ℂ, ‖g w‖ ≤ |c| := by
    intro w
    set N : ℤ := ⌊w.re / M⌋ + 1 with hN
    have h0 : w.re < N * M := by
      have := Int.lt_floor_add_one (w.re / M)
      rw [div_lt_iff₀ (by linarith)] at this
      simpa [hN] using this
    have h1 : (w - ((N + 1 : ℤ) : ℂ) * M).re ≤ -M := by
      simp only [sub_re, mul_re, intCast_re, intCast_im, natCast_re, natCast_im, mul_zero,
        sub_zero]
      push_cast; nlinarith
    rw [← hP.sub_int_mul_eq (N + 1)]
    obtain ⟨b1, b2⟩ := hstrip _ h1
    calc _ ≤ |c| * _ := b1
      _ ≤ |c| * 1 := by gcongr; exact hpow _ b2
      _ = |c| := mul_one _
  have hconst : ∀ w : ℂ, g w = g (-M) := fun w ↦
    hg.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨|c|, by
      rintro _ ⟨v, rfl⟩; exact hbdd v⟩) w (-M)
  have hzero : g (-M) = 0 := by
    have hle : ∀ t : ℝ, 1 ≤ t → ‖g (-M)‖ ≤ |c| * t ^ (C - 1) := by
      intro t ht
      have hre : (-(M : ℂ) + t * I).re ≤ -M := by simp
      obtain ⟨b1, b2⟩ := hstrip _ hre
      rw [← hconst (-(M : ℂ) + t * I)]
      refine b1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
      have : t ≤ ‖-(M : ℂ) + t * I‖ := by
        have := abs_im_le_norm (-(M : ℂ) + t * I)
        simp only [add_im, neg_im, natCast_im, neg_zero, mul_im, ofReal_re, I_im, mul_one,
          ofReal_im, I_re, mul_zero, add_zero, zero_add] at this
        rw [abs_of_nonneg (by linarith)] at this; exact this
      exact Real.rpow_le_rpow_of_nonpos (by linarith) this (by linarith)
    have ht : Tendsto (fun t : ℝ ↦ |c| * t ^ (C - 1)) atTop (𝓝 (|c| * 0)) := by
      refine (tendsto_const_nhds).mul ?_
      have := tendsto_rpow_neg_atTop (y := 1 - C) (by linarith)
      simpa using this
    rw [mul_zero] at ht
    have : ‖g (-M)‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨1, hle⟩)
    exact norm_le_zero_iff.mp this
  intro w hw
  rw [← hgh w hw, hconst, hzero]

/-- **Lemma P72 (i)**: `h` continues to an entire `M`-periodic function `g`, which is the sum of
its Fourier series `Σ_{m ∈ ℤ} c_m e^{2πimw/M}` on all of `ℂ`, with `c_m = O(e^{−Km})` as
`m → +∞` for every `K`.

Scope: `M ≥ 1` is a natural number; "holomorphic on `ℂ′`" is `DifferentiableOn ℂ k slitPlane`
(`ℂ′ = ℂ ∖ (−∞, 0]`), the continuation hypothesis is `z⁻¹·h(−1/z) = k(z)` for `Im z > 0`; the
holomorphy of `h` on the upper half-plane is not assumed (it follows). The coefficients are
`c_m = (1/M)∫_0^M g(t)e^{−2πimt/M} dt` (`QSeries.Analytic.periodicFourierCoeff`); the
expansion is proved for every `w ∈ ℂ` (not only `Im w > 0`), and the bound
`|c_m| ≤ B_K e^{−Km}` holds for all `m ∈ ℤ`. The continuation is that of the text; the
expansion is Mathlib's Fourier series on horizontal lines, not the Laurent series of
`H(e^{2πiw/M})`.
[formalises: v94 Lemma P72 (i)] -/
theorem n55e_lemmaP72_i (hM : 1 ≤ M) (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane) (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w : ℂ, 0 < w.im → g w = h w) ∧
      (∀ w : ℂ, g (w + M) = g w) ∧
      (∀ w : ℂ, HasSum (fun m : ℤ ↦ QSeries.Analytic.periodicFourierCoeff M g m *
        cexp (2 * Real.pi * I * m * w / M)) (g w)) ∧
      ∀ K : ℝ, ∃ B : ℝ, ∀ m : ℤ,
        ‖QSeries.Analytic.periodicFourierCoeff M g m‖ ≤ B * Real.exp (-K * m) := by
  obtain ⟨hg, hgh, hgp⟩ := n55e_P72_entire hM hper hk hhk
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hgp' : ∀ w : ℂ, n55e_P72_g M k (w + ((M : ℝ) : ℂ)) = n55e_P72_g M k w := fun w ↦ by
    simpa using hgp w
  refine ⟨n55e_P72_g M k, hg, hgh, hgp, fun w ↦ ?_, fun K ↦ ?_⟩
  · simpa using QSeries.Analytic.hasSum_periodicFourier hM0 hg hgp' w
  · simpa using QSeries.Analytic.periodicFourierCoeff_decay hM0 hg hgp' K

/-- **Lemma P72** (v94), both parts.

Scope: as in `n55e_lemmaP72_i` and `n55e_lemmaP72_ii`: `M ≥ 1` natural, `k` holomorphic on
`slitPlane`, `z⁻¹h(−1/z) = k(z)` for `Im z > 0` (holomorphy of `h` follows and is not assumed),
coefficients `c_m = (1/M)∫_0^M g(t)e^{−2πimt/M} dt` of the entire continuation `g`, and the
bound of (ii) as `‖k(z)‖ ≤ c·|z|^{−C}` for `z ≠ 0`, `Re z ≥ 0`, `|z| ≤ 1`.
[formalises: v94 Lemma P72] -/
theorem n55e_lemmaP72 (hM : 1 ≤ M) (hper : ∀ w : ℂ, 0 < w.im → h (w + M) = h w)
    (hk : DifferentiableOn ℂ k slitPlane) (hhk : ∀ z : ℂ, 0 < z.im → z⁻¹ * h (-1 / z) = k z) :
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w : ℂ, 0 < w.im → g w = h w) ∧
      (∀ w : ℂ, g (w + M) = g w) ∧
      (∀ w : ℂ, HasSum (fun m : ℤ ↦ QSeries.Analytic.periodicFourierCoeff M g m *
        cexp (2 * Real.pi * I * m * w / M)) (g w)) ∧
      ∀ K : ℝ, ∃ B : ℝ, ∀ m : ℤ,
        ‖QSeries.Analytic.periodicFourierCoeff M g m‖ ≤ B * Real.exp (-K * m)) ∧
    ∀ C c : ℝ, C < 1 →
      (∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ‖z‖ ≤ 1 → ‖k z‖ ≤ c * ‖z‖ ^ (-C)) →
      ∀ w : ℂ, 0 < w.im → h w = 0 :=
  ⟨n55e_lemmaP72_i hM hper hk hhk, fun _ _ hC hbd ↦ n55e_lemmaP72_ii hM hper hk hhk hC hbd⟩

end P72

end MockTheta.N55
