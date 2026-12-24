module

public import MockTheta.N55DEven
public import MockTheta.Dilog
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The residue-class comparison for `log|(−q; q)_n|` at `q = ζe^{−t}`, `ζ` of even order `N = 2M`

`log|(−q)_n| = Σ_{j≤n} F(ζ^j, jt)` with `F(w, s) = log|1 + we^{−s}|`. For `ζ^j ≠ −1` the
function `F(ζ^j, ·)` is bounded and `|F(w, x) − F(w, y)| ≤ (e^{−x} − e^{−y})/m`; the sum of these
terms is compared with the integrals `G̃(w, x) = ∫₀^x F(w, s) ds` by a telescoping over the shift
`j ↦ j + N` (`ζ^{j+N} = ζ^j`). The terms with `ζ^j = −1` (`j ≡ M mod N`) have
`F = log(1 − e^{−s})` with the antiderivative `Li₂(e^{−s})`. With `Π_c (1 + ζ^c w) = 1 − w^N`:

* `n57c_upper`: `Nt·log|(−q)_n| ≤ (Li₂(e^{−Nnt}) − π²/6)/N + A(Mt) + Nt·E`;
* `n57c_lower`: `Nt·log|(−q)_n| ≥ (Li₂(e^{−Nnt}) − π²/6)/N − Nt·E + Nt·log(1 − e^{−Mt})`,

with `A(V) = π²/6 − Li₂(e^{−V})` and a constant `E` depending on `ζ` only.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Set

noncomputable section

namespace MockTheta.N57

open MockTheta.V189 MockTheta.N55

/-! ### Definitions -/

/-- `F(w, s) = log|1 + we^{−s}|`. -/
def n57c_F (w : ℂ) (s : ℝ) : ℝ := Real.log ‖1 + w * (Real.exp (-s) : ℂ)‖

/-- `F̃(w, s) = F(w, s)` for `w ≠ −1`, and `0` for `w = −1`. -/
def n57c_Ft (w : ℂ) (s : ℝ) : ℝ := if w = -1 then 0 else n57c_F w s

/-- `G̃(w, x) = ∫₀^x F̃(w, s) ds`. -/
def n57c_Gt (w : ℂ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, n57c_Ft w s

/-- `A(V) = π²/6 − Li₂(e^{−V}) = ∫₀^V −log(1 − e^{−s}) ds`. -/
def n57c_A (V : ℝ) : ℝ := Real.pi ^ 2 / 6 - Li2R (Real.exp (-V))

/-- A lower bound for `|1 + wy|`, `y ≥ 0`, `|w| = 1`. -/
def n57c_m (w : ℂ) : ℝ := if 0 ≤ w.re then 1 else |w.im|

/-! ### Generic sums -/

lemma n57c_shift_telescope (a : ℕ → ℝ) (N n : ℕ) :
    ∑ i ∈ range n, (a (i + N) - a i) = ∑ i ∈ range N, (a (n + i) - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 := sum_range_sub (fun i ↦ a (n + i)) N
    have h2 : ∑ i ∈ range N, (a (n + 1 + i) - a i) = ∑ i ∈ range N, (a (n + i) - a i) +
        ∑ i ∈ range N, (a (n + (i + 1)) - a (n + i)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show n + 1 + i = n + (i + 1) by ring]; ring
    rw [h2, h1]; simp only [add_zero]

lemma n57c_sum_periodic (g : ℕ → ℝ) (N : ℕ) (hg : ∀ i, g (i + N) = g i) (k : ℕ) :
    ∑ i ∈ range N, g (k + i) = ∑ i ∈ range N, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := sum_range_succ (fun i ↦ g (k + i)) N
    have h2 := sum_range_succ' (fun i ↦ g (k + i)) N
    have h3 : g (k + N) = g (k + 0) := by rw [hg, add_zero]
    have h4 : ∑ i ∈ range N, g (k + 1 + i) = ∑ i ∈ range N, g (k + (i + 1)) :=
      sum_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]
    rw [h4]; linarith

lemma n57c_exists_pos_le (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ c ∈ s, 0 < f c) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ c ∈ s, m ≤ f c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m, hm0, hm1, hm⟩ := ih fun c hc ↦ hf c (mem_insert_of_mem hc)
    have hfa := hf a (mem_insert_self a s)
    refine ⟨min m (f a), lt_min hm0 hfa, (min_le_left _ _).trans hm1, fun c hc ↦ ?_⟩
    rcases mem_insert.1 hc with rfl | hc
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hm c hc)

/-! ### Roots of unity -/

lemma n57c_norm_zeta_pow {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (j : ℕ) :
    ‖ζ ^ j‖ = 1 := by
  rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]

lemma n57c_zeta_add {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (j : ℕ) :
    ζ ^ (j + 2 * M) = ζ ^ j := by
  rw [pow_add, hζ.pow_eq_one, mul_one]

lemma n57c_zeta_mod {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (j : ℕ) :
    ζ ^ j = ζ ^ (j % (2 * M)) := by
  conv_lhs => rw [← Nat.div_add_mod j (2 * M)]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

lemma n57c_zeta_eq_neg_one_iff {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (j : ℕ) : ζ ^ j = -1 ↔ 2 * M ∣ j + M := by
  have hζM := n55d_zeta_M hζ hM
  rw [← hζ.pow_eq_one_iff_dvd, pow_add, hζM]
  constructor
  · intro h; rw [h]; ring
  · intro h; linear_combination -h

lemma n57c_zeta_lt {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {c : ℕ}
    (hc : c < 2 * M) : ζ ^ c = -1 ↔ c = M := by
  rw [n57c_zeta_eq_neg_one_iff hζ hM]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  · rintro rfl; exact ⟨1, by ring⟩

lemma n57c_zeta_succ_lt {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {i : ℕ}
    (hi : i < 2 * M) : ζ ^ (i + 1) = -1 ↔ i + 1 = M := by
  rw [n57c_zeta_eq_neg_one_iff hζ hM]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  · intro h; rw [h]; exact ⟨1, by ring⟩

/-! ### The bound `m ≤ |1 + wy|` -/

lemma n57c_re_im_sq {w : ℂ} (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h; nlinarith

lemma n57c_norm_sq {w : ℂ} (hw : ‖w‖ = 1) (y : ℝ) :
    ‖1 + w * (y : ℂ)‖ ^ 2 = (w.re + y) ^ 2 + w.im ^ 2 := by
  have h1 := n57c_re_im_sq hw
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, add_im, one_im,
    mul_im, zero_add]
  linear_combination (y ^ 2 - 1) * h1

lemma n57c_m_le {w : ℂ} (hw : ‖w‖ = 1) {y : ℝ} (hy : 0 ≤ y) : n57c_m w ≤ ‖1 + w * (y : ℂ)‖ := by
  have h := n57c_norm_sq hw y
  have h1 := n57c_re_im_sq hw
  have hn := norm_nonneg (1 + w * (y : ℂ))
  unfold n57c_m
  split_ifs with h0
  · have : 1 ≤ ‖1 + w * (y : ℂ)‖ ^ 2 := by nlinarith
    nlinarith
  · have : |w.im| ^ 2 ≤ ‖1 + w * (y : ℂ)‖ ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (w.re + y)]
    nlinarith [abs_nonneg w.im]

lemma n57c_m_pos {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ -1) : 0 < n57c_m w := by
  unfold n57c_m
  split_ifs with h0
  · exact one_pos
  · refine abs_pos.2 fun him ↦ hw1 ?_
    have h1 := n57c_re_im_sq hw
    rw [him] at h1
    have hre : w.re = -1 := by nlinarith
    exact Complex.ext (by simp [hre]) (by simp [him])

lemma n57c_exists_m {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
      ∀ j : ℕ, ζ ^ j ≠ -1 → ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + ζ ^ j * (y : ℂ)‖ := by
  obtain ⟨m, hm0, hm1, hm⟩ := n57c_exists_pos_le ((range (2 * M)).filter (fun c ↦ ζ ^ c ≠ -1))
    (fun c ↦ n57c_m (ζ ^ c)) (fun c hc ↦ n57c_m_pos (n57c_norm_zeta_pow hζ hM c)
      (mem_filter.1 hc).2)
  refine ⟨m, hm0, hm1, fun j hj y hy ↦ ?_⟩
  rw [n57c_zeta_mod hζ j] at hj ⊢
  exact (hm _ (mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), hj⟩)).trans
    (n57c_m_le (n57c_norm_zeta_pow hζ hM _) hy)

/-! ### Properties of `F` -/

lemma n57c_one_sub_le_norm {w : ℂ} (hw : ‖w‖ = 1) {y : ℝ} (hy : 0 ≤ y) :
    1 - y ≤ ‖1 + w * (y : ℂ)‖ := by
  have h := norm_sub_le (1 + w * (y : ℂ)) (w * (y : ℂ))
  rw [add_sub_cancel_right, norm_one, norm_mul, hw, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hy] at h
  linarith

lemma n57c_norm_le_two {w : ℂ} (hw : ‖w‖ = 1) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖1 + w * (y : ℂ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, hw, one_mul, Complex.norm_real, Real.norm_of_nonneg hy]
  linarith

lemma n57c_abs_log_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have k1 : Real.log a - Real.log b ≤ |a - b| / m := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne']
    calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  have k2 : Real.log b - Real.log a ≤ |a - b| / m := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hb0 ha0)).trans ?_
    rw [div_sub_one ha0.ne']
    calc (b - a) / a ≤ |a - b| / a := by gcongr; rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  exact abs_le.2 ⟨by linarith, k1⟩

/-- `|F(w, x) − F(w, y)| ≤ (e^{−x} − e^{−y})/m` for `x ≤ y`. -/
lemma n57c_F_lip {w : ℂ} (hw : ‖w‖ = 1) {m : ℝ} (hm : 0 < m)
    (hmw : ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + w * (y : ℂ)‖) {x y : ℝ} (hxy : x ≤ y) :
    |n57c_F w x - n57c_F w y| ≤ (Real.exp (-x) - Real.exp (-y)) / m := by
  unfold n57c_F
  refine (n57c_abs_log_sub_le hm (hmw _ (Real.exp_pos _).le) (hmw _ (Real.exp_pos _).le)).trans ?_
  gcongr
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hw, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg]
  linarith [Real.exp_le_exp.2 (neg_le_neg hxy)]

lemma n57c_F_abs_le {w : ℂ} (hw : ‖w‖ = 1) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hmw : ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + w * (y : ℂ)‖) {s : ℝ} (hs : 0 ≤ s) :
    |n57c_F w s| ≤ Real.log 2 - Real.log m := by
  have h1 := hmw _ (Real.exp_pos (-s)).le
  have h2 := n57c_norm_le_two hw (Real.exp_pos (-s)).le (Real.exp_le_one_iff.2 (by linarith))
  have hl1 := Real.log_le_log hm h1
  have hl2 := Real.log_le_log (hm.trans_le h1) h2
  have hm0 : Real.log m ≤ 0 := Real.log_nonpos hm.le hm1
  have h20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold n57c_F
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma n57c_F_continuous {w : ℂ} {m : ℝ} (hm : 0 < m)
    (hmw : ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + w * (y : ℂ)‖) : Continuous (n57c_F w) := by
  unfold n57c_F
  refine Continuous.log (by fun_prop) fun s ↦ ?_
  exact (hm.trans_le (hmw _ (Real.exp_pos (-s)).le)).ne'

lemma n57c_F_neg_one (s : ℝ) (hs : 0 < s) :
    n57c_F (-1) s = Real.log (1 - Real.exp (-s)) := by
  have h : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold n57c_F
  rw [show (1 : ℂ) + -1 * (Real.exp (-s) : ℂ) = ((1 - Real.exp (-s) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-! ### `F̃` and `G̃` along the powers of `ζ` -/

section Zeta

variable {M : ℕ} {ζ : ℂ} {m : ℝ}

/-- The hypotheses on `m`. -/
def n57c_Hm (ζ : ℂ) (m : ℝ) : Prop :=
  0 < m ∧ m ≤ 1 ∧ ∀ j : ℕ, ζ ^ j ≠ -1 → ∀ y : ℝ, 0 ≤ y → m ≤ ‖1 + ζ ^ j * (y : ℂ)‖

/-- The bound `B = log 2 − log m` for `|F̃|`. -/
def n57c_B (m : ℝ) : ℝ := Real.log 2 - Real.log m

lemma n57c_B_nonneg (hm : n57c_Hm ζ m) : 0 ≤ n57c_B m := by
  have := Real.log_nonpos hm.1.le hm.2.1
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold n57c_B; linarith

lemma n57c_Ft_continuous (hm : n57c_Hm ζ m) (j : ℕ) : Continuous (n57c_Ft (ζ ^ j)) := by
  unfold n57c_Ft
  by_cases h : ζ ^ j = -1
  · simp only [h, ↓reduceIte]; exact continuous_const
  · simp only [h, ↓reduceIte]; exact n57c_F_continuous hm.1 (hm.2.2 j h)

lemma n57c_Ft_abs_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) (j : ℕ)
    {s : ℝ} (hs : 0 ≤ s) : |n57c_Ft (ζ ^ j) s| ≤ n57c_B m := by
  unfold n57c_Ft
  by_cases h : ζ ^ j = -1
  · simp only [h, ↓reduceIte, abs_zero]; exact n57c_B_nonneg hm
  · simp only [h, ↓reduceIte]
    exact n57c_F_abs_le (n57c_norm_zeta_pow hζ hM j) hm.1 hm.2.1 (hm.2.2 j h) hs

lemma n57c_Ft_lip (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) (j : ℕ)
    {x y : ℝ} (hxy : x ≤ y) :
    |n57c_Ft (ζ ^ j) x - n57c_Ft (ζ ^ j) y| ≤ (Real.exp (-x) - Real.exp (-y)) / m := by
  unfold n57c_Ft
  by_cases h : ζ ^ j = -1
  · simp only [h, ↓reduceIte, sub_zero, abs_zero]
    exact div_nonneg (by linarith [Real.exp_le_exp.2 (neg_le_neg hxy)]) hm.1.le
  · simp only [h, ↓reduceIte]
    exact n57c_F_lip (n57c_norm_zeta_pow hζ hM j) hm.1 (hm.2.2 j h) hxy

lemma n57c_hasDerivAt_Gt (hm : n57c_Hm ζ m) (j : ℕ) (x : ℝ) :
    HasDerivAt (n57c_Gt (ζ ^ j)) (n57c_Ft (ζ ^ j) x) x :=
  ((n57c_Ft_continuous hm j).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma n57c_Gt_continuous (hm : n57c_Hm ζ m) (j : ℕ) : Continuous (n57c_Gt (ζ ^ j)) :=
  continuous_iff_continuousAt.2 fun x ↦ (n57c_hasDerivAt_Gt hm j x).continuousAt

lemma n57c_Gt_zero (w : ℂ) : n57c_Gt w 0 = 0 := by
  simp [n57c_Gt]

lemma n57c_Gt_sub (hm : n57c_Hm ζ m) (j : ℕ) (x y : ℝ) :
    n57c_Gt (ζ ^ j) y - n57c_Gt (ζ ^ j) x = ∫ s in x..y, n57c_Ft (ζ ^ j) s := by
  unfold n57c_Gt
  exact intervalIntegral.integral_interval_sub_left
    ((n57c_Ft_continuous hm j).intervalIntegrable _ _)
    ((n57c_Ft_continuous hm j).intervalIntegrable _ _)

lemma n57c_Gt_lip (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) (j : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |n57c_Gt (ζ ^ j) y - n57c_Gt (ζ ^ j) x| ≤ n57c_B m * (y - x) := by
  rw [n57c_Gt_sub hm, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := n57c_Ft (ζ ^ j)) (C := n57c_B m) fun s hs ↦ by
      rw [uIoc_of_le hxy] at hs
      rw [Real.norm_eq_abs]
      exact n57c_Ft_abs_le hζ hM hm j (by linarith [hs.1])
  rwa [abs_of_nonneg (by linarith)] at this

/-- The comparison at one point: `|hF̃(x) − (G̃(x + h) − G̃(x))| ≤ h(e^{−x} − e^{−x−h})/m`. -/
lemma n57c_point (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) (j : ℕ)
    {x h : ℝ} (hh : 0 ≤ h) :
    |h * n57c_Ft (ζ ^ j) x - (n57c_Gt (ζ ^ j) (x + h) - n57c_Gt (ζ ^ j) x)| ≤
      h * ((Real.exp (-x) - Real.exp (-(x + h))) / m) := by
  rw [n57c_Gt_sub hm]
  have e : h * n57c_Ft (ζ ^ j) x = ∫ _ in x..x + h, n57c_Ft (ζ ^ j) x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const
    ((n57c_Ft_continuous hm j).intervalIntegrable _ _), ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
    (f := fun s ↦ n57c_Ft (ζ ^ j) x - n57c_Ft (ζ ^ j) s)
    (C := (Real.exp (-x) - Real.exp (-(x + h))) / m) fun s hs ↦ by
      rw [uIoc_of_le (by linarith)] at hs
      rw [Real.norm_eq_abs]
      refine (n57c_Ft_lip hζ hM hm j hs.1.le).trans ?_
      gcongr
      · exact hm.1.le
      · exact hs.2
  rw [show x + h - x = h by ring, abs_of_nonneg hh] at this
  linarith

end Zeta

/-! ### `Li₂(e^{−cx})` -/

lemma n57c_continuousOn_Li2 {c : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (fun x ↦ Li2R (Real.exp (-(c * x)))) (Ici 0) :=
  continuousOn_Li2R.comp (by fun_prop) fun x hx ↦
    ⟨by linarith [Real.exp_pos (-(c * x))],
      Real.exp_le_one_iff.2 (by have := mul_nonneg hc (mem_Ici.1 hx); linarith)⟩

lemma n57c_continuousOn_LiM : ContinuousOn (fun x ↦ Li2R (Real.exp (-x))) (Ici 0) := by
  simpa using n57c_continuousOn_Li2 (c := 1) zero_le_one

lemma n57c_hasDerivAt_Li2 {c x : ℝ} (hcx : 0 < c * x) :
    HasDerivAt (fun x ↦ Li2R (Real.exp (-(c * x))))
      (c * Real.log (1 - Real.exp (-(c * x)))) x := by
  have h1 : |Real.exp (-(c * x))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h2 : HasDerivAt (fun x ↦ Real.exp (-(c * x))) (Real.exp (-(c * x)) * (-c)) x := by
    have := ((hasDerivAt_id x).const_mul c).neg.exp
    simpa using this
  have := (hasDerivAt_Li2R h1).comp x h2
  refine this.congr_deriv ?_
  have h3 := mul_Li2d h1
  linear_combination (-c) * h3

lemma n57c_hasDerivAt_LiM {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ Li2R (Real.exp (-x))) (Real.log (1 - Real.exp (-x))) x := by
  simpa using n57c_hasDerivAt_Li2 (c := 1) (x := x) (by simpa using hx)

lemma n57c_log_one_sub_exp_nonpos {s : ℝ} (hs : 0 < s) : Real.log (1 - Real.exp (-s)) ≤ 0 :=
  Real.log_nonpos (by linarith [Real.exp_lt_one_iff.2 (show -s < 0 by linarith)])
    (by linarith [Real.exp_pos (-s)])

lemma n57c_LiM_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Li2R (Real.exp (-y)) ≤ Li2R (Real.exp (-x)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun x ↦ Real.log (1 - Real.exp (-x))) n57c_continuousOn_LiM
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hx (show (0 : ℝ) ≤ y by linarith) hxy
  · rw [interior_Ici] at hz
    exact (n57c_hasDerivAt_LiM hz).hasDerivWithinAt
  · rw [interior_Ici] at hz
    exact n57c_log_one_sub_exp_nonpos hz

lemma n57c_LiM_le {x : ℝ} (hx : 0 ≤ x) : Li2R (Real.exp (-x)) ≤ Real.pi ^ 2 / 6 := by
  have := n57c_LiM_anti le_rfl hx
  rwa [neg_zero, Real.exp_zero, Li2R_one] at this

lemma n57c_mvt_le {Φ F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hc : ContinuousOn Φ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt Φ (F x) x) (hM : ∀ x ∈ Ioo a b, F x ≤ M) :
    Φ b - Φ a ≤ M * (b - a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  · rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hd x hx).deriv]; exact hM x hx

lemma n57c_le_mvt {Φ F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hc : ContinuousOn Φ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt Φ (F x) x) (hM : ∀ x ∈ Ioo a b, M ≤ F x) :
    M * (b - a) ≤ Φ b - Φ a := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  · rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hd x hx).deriv]; exact hM x hx

/-- The class `j ≡ M` at one point: `F_M` increases, so `hF_M(x) ≤ ∫_x^{x+h} F_M ≤ hF_M(x+h)`. -/
lemma n57c_pointM {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    h * Real.log (1 - Real.exp (-x)) ≤ Li2R (Real.exp (-(x + h))) - Li2R (Real.exp (-x)) ∧
      Li2R (Real.exp (-(x + h))) - Li2R (Real.exp (-x)) ≤
        h * Real.log (1 - Real.exp (-(x + h))) := by
  have hc : ContinuousOn (fun x ↦ Li2R (Real.exp (-x))) (Icc x (x + h)) :=
    n57c_continuousOn_LiM.mono fun s hs ↦ mem_Ici.2 (by linarith [hs.1])
  have hd : ∀ s ∈ Ioo x (x + h), HasDerivAt (fun x ↦ Li2R (Real.exp (-x)))
      (Real.log (1 - Real.exp (-s))) s := fun s hs ↦ n57c_hasDerivAt_LiM (by linarith [hs.1])
  have hpos : ∀ s, 0 < s → 0 < 1 - Real.exp (-s) := fun s hs ↦ by
    linarith [Real.exp_lt_one_iff.2 (show -s < 0 by linarith)]
  constructor
  · have := n57c_le_mvt (by linarith) hc hd (M := Real.log (1 - Real.exp (-x))) fun s hs ↦
      Real.log_le_log (hpos x hx) (by linarith [Real.exp_le_exp.2 (neg_le_neg hs.1.le)])
    simpa [show x + h - x = h by ring, mul_comm] using this
  · have := n57c_mvt_le (by linarith) hc hd (M := Real.log (1 - Real.exp (-(x + h))))
      fun s hs ↦ Real.log_le_log (hpos s (by linarith [hs.1]))
        (by linarith [Real.exp_le_exp.2 (neg_le_neg hs.2.le)])
    simpa [show x + h - x = h by ring, mul_comm] using this

/-! ### The class `j ≡ M mod N` -/

lemma n57c_sum_classM {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (if ζ ^ (i + 1) = -1 then f (i + 1) else 0) =
      ∑ k ∈ range ((n + M) / (2 * M)), f (M + 2 * M * k) := by
  induction n with
  | zero => rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hd : 2 * M ∣ n + 1 + M
    · have hz : ζ ^ (n + 1) = -1 := (n57c_zeta_eq_neg_one_iff hζ hM _).2 hd
      have hν : (n + 1 + M) / (2 * M) = (n + M) / (2 * M) + 1 := by
        rw [show n + 1 + M = (n + M) + 1 by ring, Nat.succ_div_of_dvd (by
          rw [show n + M + 1 = n + 1 + M by ring]; exact hd)]
      have hk : n + 1 = M + 2 * M * ((n + M) / (2 * M)) := by
        have h1 := Nat.div_mul_cancel hd
        rw [hν] at h1
        nlinarith
      rw [hν, sum_range_succ, ite_eq_left hz, ← hk]
    · have hz : ¬ ζ ^ (n + 1) = -1 := fun h ↦ hd ((n57c_zeta_eq_neg_one_iff hζ hM _).1 h)
      have hν : (n + 1 + M) / (2 * M) = (n + M) / (2 * M) := by
        rw [show n + 1 + M = (n + M) + 1 by ring, Nat.succ_div_of_not_dvd (by
          rw [show n + M + 1 = n + 1 + M by ring]; exact hd)]
      rw [ite_eq_right hz, add_zero, hν]

lemma n57c_xk (M k : ℕ) (t : ℝ) :
    ((M + 2 * M * (k + 1) : ℕ) : ℝ) * t = ((M + 2 * M * k : ℕ) : ℝ) * t + 2 * M * t := by
  push_cast; ring

lemma n57c_classM_upper {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (2 * M * t) * ∑ k ∈ range ((n + M) / (2 * M)),
      Real.log (1 - Real.exp (-(((M + 2 * M * k : ℕ) : ℝ) * t))) ≤
      Li2R (Real.exp (-(n * t))) - Li2R (Real.exp (-(M * t))) := by
  set G : ℕ → ℝ := fun k ↦ Li2R (Real.exp (-(((M + 2 * M * k : ℕ) : ℝ) * t))) with hG
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hstep : ∀ k, (2 * M * t) * Real.log (1 - Real.exp (-(((M + 2 * M * k : ℕ) : ℝ) * t))) ≤
      G (k + 1) - G k := by
    intro k
    have hx : 0 < ((M + 2 * M * k : ℕ) : ℝ) * t := mul_pos (by exact_mod_cast (by omega)) ht
    simp only [hG, n57c_xk]
    exact (n57c_pointM hx (by positivity)).1
  rw [mul_sum]
  refine (sum_le_sum fun k _ ↦ hstep k).trans ?_
  rw [sum_range_sub]
  have h0 : G 0 = Li2R (Real.exp (-(M * t))) := by simp [hG]
  rw [h0]
  have hlt := Nat.lt_div_mul_add (a := n + M) (show 0 < 2 * M by omega)
  have hle : (n : ℝ) * t ≤ ((M + 2 * M * ((n + M) / (2 * M)) : ℕ) : ℝ) * t := by
    gcongr; exact_mod_cast (by nlinarith)
  have := n57c_LiM_anti (by positivity) hle
  simp only [hG]; linarith

lemma n57c_classM_lower {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Li2R (Real.exp (-(n * t))) - Real.pi ^ 2 / 6 +
      (2 * M * t) * Real.log (1 - Real.exp (-(M * t))) ≤
    (2 * M * t) * ∑ k ∈ range ((n + M) / (2 * M)),
      Real.log (1 - Real.exp (-(((M + 2 * M * k : ℕ) : ℝ) * t))) := by
  set G : ℕ → ℝ := fun k ↦ Li2R (Real.exp (-(((M + 2 * M * k : ℕ) : ℝ) * t))) with hG
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : 0 < 2 * M * t := by positivity
  have hLn := n57c_LiM_le (show 0 ≤ (n : ℝ) * t by positivity)
  have hlogM := n57c_log_one_sub_exp_nonpos (show 0 < (M : ℝ) * t by positivity)
  have hdiv := Nat.div_mul_le_self (n + M) (2 * M)
  generalize (n + M) / (2 * M) = K at hdiv ⊢
  rcases K with _ | K
  · simp only [range_zero, sum_empty, mul_zero]
    nlinarith
  rw [sum_range_succ', mul_add]
  have hstep : ∀ k, G (k + 1) - G k ≤
      (2 * M * t) * Real.log (1 - Real.exp (-(((M + 2 * M * (k + 1) : ℕ) : ℝ) * t))) := by
    intro k
    have hx : 0 < ((M + 2 * M * k : ℕ) : ℝ) * t := mul_pos (by exact_mod_cast (by omega)) ht
    simp only [hG, n57c_xk]
    exact (n57c_pointM hx hh.le).2
  have hs := sum_le_sum fun k (_ : k ∈ range K) ↦ hstep k
  rw [sum_range_sub, ← mul_sum] at hs
  have h0 : G 0 = Li2R (Real.exp (-(M * t))) := by simp [hG]
  have hG0 := n57c_LiM_le (show 0 ≤ (M : ℝ) * t by positivity)
  have hle : ((M + 2 * M * K : ℕ) : ℝ) * t ≤ (n : ℝ) * t := by
    gcongr; exact_mod_cast (by nlinarith)
  have hGK := n57c_LiM_anti (by positivity) hle
  have e0 : ((M + 2 * M * 0 : ℕ) : ℝ) * t = M * t := by simp
  rw [e0]
  simp only [hG] at hs h0
  linarith

/-! ### `Σ_c F(ζ^c, s) = log(1 − e^{−Ns})` and the integrals `G̃` -/

lemma n57c_sum_F {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s : ℝ}
    (hs : 0 < s) :
    ∑ c ∈ range (2 * M), n57c_F (ζ ^ c) s = Real.log (1 - Real.exp (-(2 * M * s))) := by
  have hy : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hne : ∀ c ∈ range (2 * M), ‖1 + ζ ^ c * (Real.exp (-s) : ℂ)‖ ≠ 0 := fun c _ ↦ by
    have := n57c_one_sub_le_norm (n57c_norm_zeta_pow hζ hM c) (Real.exp_pos (-s)).le
    exact (show (0 : ℝ) < _ by linarith).ne'
  unfold n57c_F
  rw [← Real.log_prod hne, ← norm_prod]
  have hp := n55d_prod_roots hζ (by omega) (Real.exp (-s) : ℂ)
  rw [show ∏ c ∈ range (2 * M), (1 + ζ ^ c * (Real.exp (-s) : ℂ)) =
      ∏ l ∈ range (2 * M), (1 + (Real.exp (-s) : ℂ) * ζ ^ l) from
    prod_congr rfl fun _ _ ↦ by ring, hp, (even_two_mul M).neg_pow, ← Complex.ofReal_pow,
    ← Real.exp_nat_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    show ((2 * M : ℕ) : ℝ) * -s = -(2 * M * s) by push_cast; ring, Real.norm_of_nonneg]
  have hMr : (0 : ℝ) ≤ M := M.cast_nonneg
  have : Real.exp (-(2 * M * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  linarith

lemma n57c_sum_Ft {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s : ℝ}
    (hs : 0 < s) :
    ∑ c ∈ range (2 * M), n57c_Ft (ζ ^ c) s =
      Real.log (1 - Real.exp (-(2 * M * s))) - Real.log (1 - Real.exp (-s)) := by
  have h1 : ∀ c ∈ range (2 * M), n57c_Ft (ζ ^ c) s =
      n57c_F (ζ ^ c) s - (if c = M then n57c_F (-1) s else 0) := by
    intro c hc
    have hc' := n57c_zeta_lt hζ hM (mem_range.1 hc)
    unfold n57c_Ft
    by_cases h : c = M
    · rw [ite_eq_left h, hc'.2 h]; simp
    · rw [ite_eq_right (fun h' ↦ h (hc'.1 h')), ite_eq_right h, sub_zero]
  rw [sum_congr rfl h1, sum_sub_distrib, sum_ite_eq' (range (2 * M)) M,
    ite_eq_left (mem_range.2 (by omega)), n57c_sum_F hζ hM hs, n57c_F_neg_one s hs]

section Zeta2

variable {M : ℕ} {ζ : ℂ} {m : ℝ}

/-- `Σ_c G̃(ζ^c, x) = ∫₀^x (log(1 − e^{−Ns}) − log(1 − e^{−s})) ds` in closed form. -/
lemma n57c_sum_Gt (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) x =
      (Li2R (Real.exp (-(2 * M * x))) - Real.pi ^ 2 / 6) / (2 * M) -
        Li2R (Real.exp (-x)) + Real.pi ^ 2 / 6 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set Φ : ℝ → ℝ := fun x ↦ ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) x -
      ((Li2R (Real.exp (-(2 * M * x))) - Real.pi ^ 2 / 6) / (2 * M) -
        Li2R (Real.exp (-x)) + Real.pi ^ 2 / 6) with hΦ
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, n57c_Gt_zero, Li2R_one]
  suffices Φ x = 0 by simp only [hΦ] at this; linarith
  rcases hx.eq_or_lt with rfl | hx
  · exact hΦ0
  have hc : ContinuousOn Φ (Icc 0 x) := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun c _ ↦
      (n57c_Gt_continuous hm c).continuousOn) ?_
    refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.div_const (ContinuousOn.sub ?_
      continuousOn_const) _) ?_) continuousOn_const
    · exact (n57c_continuousOn_Li2 (by positivity)).mono Icc_subset_Ici_self
    · exact n57c_continuousOn_LiM.mono Icc_subset_Ici_self
  have hd : ∀ s ∈ Ioo 0 x, HasDerivAt Φ 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun x ↦ ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) x)
        (∑ c ∈ range (2 * M), n57c_Ft (ζ ^ c) s) s :=
      HasDerivAt.fun_sum fun c _ ↦ n57c_hasDerivAt_Gt hm c s
    have h2 := ((((n57c_hasDerivAt_Li2 (c := 2 * M) (x := s) (by nlinarith [hs.1])).sub_const
      (Real.pi ^ 2 / 6)).div_const (2 * M)).sub (n57c_hasDerivAt_LiM hs.1)).add_const
      (Real.pi ^ 2 / 6)
    refine (h1.sub h2).congr_deriv ?_
    rw [n57c_sum_Ft hζ hM hs.1]
    field_simp
    ring
  obtain ⟨ξ, -, h⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) hx hc hd
  rw [hΦ0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at h
  exact h.resolve_right hx.ne'

end Zeta2

/-! ### The sum over the classes `j ≢ M` -/

section Zeta3

variable {M : ℕ} {ζ : ℂ} {m : ℝ}

/-- The classes `j ≢ M`: `|Nt·Σ_{j≤n} F̃(ζ^j, jt) − Σ_c G̃(ζ^c, nt)| ≤ Nt·(N/m + 2NB)`. -/
lemma n57c_R_bound (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    |(2 * M * t) * ∑ i ∈ range n, n57c_Ft (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) -
      ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) (n * t)| ≤
      (2 * M * t) * (2 * M / m + 2 * (2 * M) * n57c_B m) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : 0 < 2 * M * t := by positivity
  have hB := n57c_B_nonneg hm
  set h := 2 * (M : ℝ) * t with hhdef
  set A : ℕ → ℝ := fun j ↦ n57c_Gt (ζ ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * t) with hA
  set b : ℕ → ℝ := fun j ↦ Real.exp (-(((j + 1 : ℕ) : ℝ) * t)) with hb
  have hcast : ∀ j : ℕ, ((j + 2 * M + 1 : ℕ) : ℝ) * t = ((j + 1 : ℕ) : ℝ) * t + h := by
    intro j; simp only [hhdef]; push_cast; ring
  have hz : ∀ j : ℕ, ζ ^ (j + 2 * M + 1) = ζ ^ (j + 1) := by
    intro j; rw [show j + 2 * M + 1 = (j + 1) + 2 * M by ring]; exact n57c_zeta_add hζ _
  have h1 : ∀ i, |h * n57c_Ft (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) - (A (i + 2 * M) - A i)| ≤
      h * ((b i - b (i + 2 * M)) / m) := by
    intro i
    simp only [hA, hb, hcast, hz]
    exact n57c_point hζ hM hm (i + 1) hh.le
  have h2 := n57c_shift_telescope A (2 * M) n
  have h3 : ∑ i ∈ range n, (b i - b (i + 2 * M)) ≤ 2 * M := by
    have e := n57c_shift_telescope b (2 * M) n
    have : ∑ i ∈ range n, (b i - b (i + 2 * M)) = ∑ i ∈ range (2 * M), (b i - b (n + i)) := by
      rw [show ∑ i ∈ range n, (b i - b (i + 2 * M)) = -∑ i ∈ range n, (b (i + 2 * M) - b i) by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring, e,
        ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [this]
    calc ∑ i ∈ range (2 * M), (b i - b (n + i)) ≤ ∑ i ∈ range (2 * M), (1 : ℝ) :=
          sum_le_sum fun i _ ↦ by
            have h0 : 0 < b (n + i) := Real.exp_pos _
            have h1 : b i ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
            linarith
      _ = 2 * M := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h4 : |∑ i ∈ range (2 * M), A (n + i) - ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) (n * t)| ≤
      2 * M * (n57c_B m * h) := by
    have hp := n57c_sum_periodic (fun c ↦ n57c_Gt (ζ ^ c) (n * t)) (2 * M)
      (fun i ↦ by simp only [n57c_zeta_add hζ]) (n + 1)
    rw [← hp, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range (2 * M), |A (n + i) - n57c_Gt (ζ ^ (n + 1 + i)) (n * t)|
        ≤ ∑ i ∈ range (2 * M), n57c_B m * h := sum_le_sum fun i hi ↦ by
          have hi' := mem_range.1 hi
          simp only [hA]
          rw [show n + i + 1 = n + 1 + i by ring]
          have hle : (n : ℝ) * t ≤ ((n + 1 + i : ℕ) : ℝ) * t := by
            gcongr; exact_mod_cast (by omega)
          refine (n57c_Gt_lip hζ hM hm (n + 1 + i) (by positivity) hle).trans ?_
          gcongr
          simp only [hhdef]; push_cast
          have : (i : ℝ) + 1 ≤ 2 * M := by exact_mod_cast (show i + 1 ≤ 2 * M by omega)
          nlinarith
      _ = 2 * M * (n57c_B m * h) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h5 : |∑ i ∈ range (2 * M), A i| ≤ 2 * M * (n57c_B m * h) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range (2 * M), |A i| ≤ ∑ i ∈ range (2 * M), n57c_B m * h :=
          sum_le_sum fun i hi ↦ by
            have hi' := mem_range.1 hi
            have := n57c_Gt_lip hζ hM hm (i + 1) le_rfl
              (show (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * t by positivity)
            rw [n57c_Gt_zero, sub_zero, sub_zero] at this
            simp only [hA]
            refine this.trans ?_
            gcongr
            simp only [hhdef]; push_cast
            have : (i : ℝ) + 1 ≤ 2 * M := by exact_mod_cast (show i + 1 ≤ 2 * M by omega)
            nlinarith
      _ = 2 * M * (n57c_B m * h) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hE : |∑ i ∈ range n, (h * n57c_Ft (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) -
      (A (i + 2 * M) - A i))| ≤ h * (2 * M / m) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ h1 i).trans ?_)
    rw [← mul_sum, ← sum_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hm.1.le) hh.le
  have key : h * ∑ i ∈ range n, n57c_Ft (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) -
      ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) (n * t) =
      ∑ i ∈ range n, (h * n57c_Ft (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) -
        (A (i + 2 * M) - A i)) +
      (∑ i ∈ range (2 * M), A (n + i) - ∑ c ∈ range (2 * M), n57c_Gt (ζ ^ c) (n * t)) -
      ∑ i ∈ range (2 * M), A i := by
    rw [sum_sub_distrib, h2, sum_sub_distrib, mul_sum]; ring
  rw [key]
  have e : h * (2 * M / m) + 2 * M * (n57c_B m * h) + 2 * M * (n57c_B m * h) =
      h * (2 * M / m + 2 * (2 * M) * n57c_B m) := by ring
  obtain ⟨l1, u1⟩ := abs_le.1 hE
  obtain ⟨l2, u2⟩ := abs_le.1 h4
  obtain ⟨l3, u3⟩ := abs_le.1 h5
  rw [abs_le]; constructor <;> linarith

lemma n57c_q_pow (ζ : ℂ) (t : ℝ) (j : ℕ) :
    (ζ * cexp (-t)) ^ j = ζ ^ j * ((Real.exp (-((j : ℝ) * t)) : ℝ) : ℂ) := by
  rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_exp]; push_cast; ring_nf

/-- `log|(−q)_n| = Σ_{j≤n} F̃(ζ^j, jt) + Σ_{j≤n, ζ^j = −1} log(1 − e^{−jt})`. -/
lemma n57c_log_negPoch (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ =
      ∑ i ∈ range n, n57c_Ft (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) +
      ∑ i ∈ range n, (if ζ ^ (i + 1) = -1 then
        Real.log (1 - Real.exp (-(((i + 1 : ℕ) : ℝ) * t))) else 0) := by
  rw [n55d_negPoch_eq, norm_prod, Real.log_prod, ← sum_add_distrib]
  · refine sum_congr rfl fun i _ ↦ ?_
    have hs : 0 < ((i + 1 : ℕ) : ℝ) * t := by positivity
    rw [n57c_q_pow]
    change n57c_F (ζ ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t) = _
    unfold n57c_Ft
    by_cases h : ζ ^ (i + 1) = -1
    · rw [h, ite_eq_left rfl, ite_eq_left rfl, zero_add]; exact n57c_F_neg_one _ hs
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
  · intro i _
    rw [n57c_q_pow]
    have := n57c_one_sub_le_norm (n57c_norm_zeta_pow hζ hM (i + 1))
      (Real.exp_pos (-(((i + 1 : ℕ) : ℝ) * t))).le
    have h2 : Real.exp (-(((i + 1 : ℕ) : ℝ) * t)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    exact (show (0 : ℝ) < _ by linarith).ne'

/-- The upper bound: `Nt·log|(−q)_n| ≤ (Li₂(e^{−Nnt}) − π²/6)/N + A(Mt) + Nt·E`. -/
theorem n57c_upper (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    (2 * M * t) * Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ ≤
      (Li2R (Real.exp (-(2 * M * (n * t)))) - Real.pi ^ 2 / 6) / (2 * M) + n57c_A (M * t) +
        (2 * M * t) * (2 * M / m + 2 * (2 * M) * n57c_B m) := by
  have hc := n57c_sum_classM hζ hM (fun j ↦ Real.log (1 - Real.exp (-((j : ℝ) * t)))) n
  rw [n57c_log_negPoch hζ hM ht, mul_add, hc]
  have hR := n57c_R_bound hζ hM hm ht n
  have hS := n57c_sum_Gt hζ hM hm (show 0 ≤ (n : ℝ) * t by positivity)
  have hQ := n57c_classM_upper hM ht n
  rw [abs_le] at hR
  unfold n57c_A
  linarith [hR.2]

/-- The lower bound: `Nt·log|(−q)_n| ≥ (Li₂(e^{−Nnt}) − π²/6)/N − Nt·E + Nt·log(1 − e^{−Mt})`. -/
theorem n57c_lower (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hm : n57c_Hm ζ m) {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    (Li2R (Real.exp (-(2 * M * (n * t)))) - Real.pi ^ 2 / 6) / (2 * M) -
      (2 * M * t) * (2 * M / m + 2 * (2 * M) * n57c_B m) +
      (2 * M * t) * Real.log (1 - Real.exp (-(M * t))) ≤
    (2 * M * t) * Real.log ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) n‖ := by
  have hc := n57c_sum_classM hζ hM (fun j ↦ Real.log (1 - Real.exp (-((j : ℝ) * t)))) n
  rw [n57c_log_negPoch hζ hM ht, mul_add, hc]
  have hR := n57c_R_bound hζ hM hm ht n
  have hS := n57c_sum_Gt hζ hM hm (show 0 ≤ (n : ℝ) * t by positivity)
  have hQ := n57c_classM_lower hM ht n
  rw [abs_le] at hR
  linarith [hR.1]

end Zeta3

end MockTheta.N57
