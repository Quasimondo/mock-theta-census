module

public import MockTheta.N74LP91
public import QSeries.Analytic.PgramSimplePole
import Mathlib.Tactic

/-!
# v110 Lemma P91 (iv): the growth bound `|G_k(y)| ≤ C·3^{|μ(y)|}/d(y)`

Notation of `MockTheta.N74LP91`. `d(y) = min(1, dist(y, P_k))` (`n74_l_d`); the coordinate
`μ(y)` of v110 (`y − c_b = i(μb + ν/b)`) is `M − ½` at `y = z9_pt x M N`, and every `y` is of
this form (`n74_l_exists_pt`). The bound is stated as `d(y)·|G_k(y)| ≤ C·3^{|μ(y)|}`, which
also covers the points of `P_k` (there `d = 0`).

Proof as in the text: `d·|G_k|` is locally bounded (at a pole it is at most `|(y − p)G_k(y)|`,
which has a limit, `QSeries.Analytic.tendsto_sub_mul_of_meromorphicOrderAt_ge`), hence bounded
on a compact period strip `|μ| ≤ 2`, `0 ≤ ν ≤ 1`, hence on the strip `|μ| ≤ 2` by periodicity;
outside, the equation of (i) gives `a_{j+2} ≤ 1 + a_j + a_{j+1}` (and the mirror inequality),
because `d` is invariant under `Λ`.
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic

noncomputable section

namespace MockTheta.N74

open MockTheta.Z7 MockTheta.Z9 MockTheta.N22 MockTheta.N23
open scoped Real

variable {x : ℂ}

/-- `d(y) = min(1, dist(y, P_k))`. -/
def n74_l_d (x : ℂ) (k : ℕ) (y : ℂ) : ℝ := min 1 (infDist y (n74_l_P x k))

/-- The lattice vector `A·ib + B·i/b` of `Λ`. -/
def n74_l_lv (x : ℂ) (A B : ℤ) : ℂ := (A : ℂ) * (I * z9_b x) + (B : ℂ) * (I / z9_b x)

lemma n74_l_pt_add_lv (x : ℂ) (M N : ℝ) (A B : ℤ) :
    z9_pt x M N + n74_l_lv x A B = z9_pt x (M + A) (N + B) := by
  simp only [z9_pt, n74_l_lv]; push_cast; ring

/-- Every `y ∈ ℂ` is `i(Mb + N/b)` for real `M, N`. -/
lemma n74_l_exists_pt (hx : 0 < x.im) (y : ℂ) : ∃ M N : ℝ, y = z9_pt x M N := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hxim : x.im ≠ 0 := hx.ne'
  set b := z9_b x with hbdef
  set u := b / I * y with hu
  refine ⟨u.im / x.im, u.re - u.im / x.im * x.re, ?_⟩
  have hu' : u = ((u.re - u.im / x.im * x.re : ℝ) : ℂ) + ((u.im / x.im : ℝ) : ℂ) * x := by
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]; ring
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
      field_simp
  have hy : y = I / b * u := by rw [hu]; field_simp
  conv_lhs => rw [hy, hu']
  simp only [z9_pt]
  rw [← hbdef, ← h2]
  field_simp
  ring

lemma n74_l_mem_P_add (x : ℂ) (k : ℕ) (A B : ℤ) (y : ℂ) :
    y + n74_l_lv x A B ∈ n74_l_P x k ↔ y ∈ n74_l_P x k := by
  simp only [n74_l_P, mem_ofPred_eq]
  constructor
  · rintro ⟨m, n, hmn⟩
    refine ⟨m - A, n - B, add_right_cancel (b := n74_l_lv x A B) ?_⟩
    rw [hmn, n74_l_pt_add_lv]; push_cast; ring_nf
  · rintro ⟨m, n, rfl⟩
    refine ⟨m + A, n + B, ?_⟩
    rw [n74_l_pt_add_lv]; push_cast; ring_nf

/-- `d` is invariant under `Λ`. -/
lemma n74_l_d_add (x : ℂ) (k : ℕ) (A B : ℤ) (y : ℂ) :
    n74_l_d x k (y + n74_l_lv x A B) = n74_l_d x k y := by
  set v := n74_l_lv x A B
  have himg : (fun z ↦ z + v) '' n74_l_P x k = n74_l_P x k := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (n74_l_mem_P_add x k A B w).2 hw
    · intro hz
      exact ⟨z - v, (n74_l_mem_P_add x k A B (z - v)).1 (by rwa [sub_add_cancel]),
        sub_add_cancel z v⟩
  have h := infDist_image (isometry_add_right v) (x := y) (t := n74_l_P x k)
  rw [himg] at h
  simp only [n74_l_d, h]

lemma n74_l_d_nonneg (x : ℂ) (k : ℕ) (y : ℂ) : 0 ≤ n74_l_d x k y :=
  le_min zero_le_one infDist_nonneg

lemma n74_l_d_le_one (x : ℂ) (k : ℕ) (y : ℂ) : n74_l_d x k y ≤ 1 := min_le_left _ _

lemma n74_l_d_of_mem {k : ℕ} {y : ℂ} (hy : y ∈ n74_l_P x k) : n74_l_d x k y = 0 := by
  rw [n74_l_d, infDist_zero_of_mem hy]; simp

/-- `|z(i(Mb + N/b))| = e^{2π(M − ½)Im x}`. -/
lemma n74_l_norm_z (hx : 0 < x.im) (M N : ℝ) :
    ‖n74_l_z x (z9_pt x M N)‖ = Real.exp (2 * π * x.im * (M - 1 / 2)) := by
  rw [n74_l_z, norm_neg, mul_assoc (2 * (π : ℂ)), n74_l_b_mul_sub hx, Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]
  ring

/-- The weighted function `d·|G_k|`. -/
def n74_l_f (x : ℂ) (k : ℕ) (y : ℂ) : ℝ := n74_l_d x k y * ‖n74_l_G x k y‖

lemma n74_l_f_nonneg (x : ℂ) (k : ℕ) (y : ℂ) : 0 ≤ n74_l_f x k y :=
  mul_nonneg (n74_l_d_nonneg x k y) (norm_nonneg _)

lemma n74_l_f_period (hx : 0 < x.im) (k : ℕ) (M N : ℝ) (n : ℤ) :
    n74_l_f x k (z9_pt x M (N + n)) = n74_l_f x k (z9_pt x M N) := by
  have hper : Function.Periodic (n74_l_G x k) (I / z9_b x) := fun y ↦ n74_l_G_periodic hx k y
  have e : z9_pt x M (N + n) = z9_pt x M N + n74_l_lv x 0 n := by
    rw [n74_l_pt_add_lv]; simp
  have e' : z9_pt x M (N + n) = z9_pt x M N + n * (I / z9_b x) := by
    simp only [z9_pt]; push_cast; ring
  rw [n74_l_f, n74_l_f, e, n74_l_d_add, ← e, e', hper.int_mul n]

/-- `d·|G_k|` is bounded near every point. -/
lemma n74_l_f_local (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) (y : ℂ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, n74_l_f x k z ≤ C := by
  by_cases hy : y ∈ n74_l_P x k
  · obtain ⟨hm, ho⟩ := n74_l_simplePoleAt_G hx hk y
    obtain ⟨L, hL⟩ := tendsto_sub_mul_of_meromorphicOrderAt_ge hm ho
    refine ⟨‖L‖ + 1, ?_⟩
    have h1 := hL.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with z hz
    by_cases hzy : z = y
    · rw [hzy, n74_l_f, n74_l_d_of_mem hy, zero_mul]; positivity
    · have hd : n74_l_d x k z ≤ ‖z - y‖ :=
        (min_le_right _ _).trans ((infDist_le_dist_of_mem hy).trans (dist_eq_norm z y).le)
      calc n74_l_f x k z ≤ ‖z - y‖ * ‖n74_l_G x k z‖ :=
            mul_le_mul_of_nonneg_right hd (norm_nonneg _)
        _ = ‖(z - y) * n74_l_G x k z‖ := (norm_mul _ _).symm
        _ ≤ ‖L‖ + 1 := (hz hzy).le
  · have hc := (n74_l_analyticAt_G hx hk hy).continuousAt
    refine ⟨‖n74_l_G x k y‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one ‖n74_l_G x k y‖))] with z hz
    calc n74_l_f x k z ≤ 1 * ‖n74_l_G x k z‖ :=
          mul_le_mul_of_nonneg_right (n74_l_d_le_one x k z) (norm_nonneg _)
      _ ≤ ‖n74_l_G x k y‖ + 1 := by rw [one_mul]; exact hz.le

/-- `d·|G_k|` is bounded on the strip `|μ| ≤ 2`. -/
lemma n74_l_f_strip (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ C : ℝ, ∀ M N : ℝ, |M - 1 / 2| ≤ 2 → n74_l_f x k (z9_pt x M N) ≤ C := by
  have hK : IsCompact ((fun p : ℝ × ℝ ↦ z9_pt x p.1 p.2) ''
      (Icc (-3 / 2 : ℝ) (5 / 2) ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by simp only [z9_pt]; fun_prop)
  obtain ⟨C, hC⟩ := exists_bound_on_compact_of_locally_bounded hK
    fun y _ ↦ n74_l_f_local hx hk y
  refine ⟨C, fun M N hM ↦ ?_⟩
  rw [abs_le] at hM
  have hN := n74_l_f_period hx k M (N - ⌊N⌋) ⌊N⌋
  rw [sub_add_cancel] at hN
  rw [hN]
  refine hC _ ⟨(M, N - ⌊N⌋), ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, rfl⟩
  · linarith [Int.floor_le N]
  · linarith [Int.lt_floor_add_one N]

/-- The step upwards: for `μ ≥ 0`, `a(y) ≤ 1 + a(y − 2ib) + a(y − ib)`. -/
lemma n74_l_f_up (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {M : ℝ} (hM : 1 / 2 ≤ M)
    (N : ℝ) : n74_l_f x k (z9_pt x M N) ≤
      1 + n74_l_f x k (z9_pt x (M - 2) N) + n74_l_f x k (z9_pt x (M - 1) N) := by
  have f1 := n74_l_f_nonneg x k (z9_pt x (M - 2) N)
  have f2 := n74_l_f_nonneg x k (z9_pt x (M - 1) N)
  set y := z9_pt x (M - 2) N with hy
  have e1 : z9_pt x (M - 1) N = y + n74_l_lv x 1 0 := by
    rw [hy, n74_l_pt_add_lv]; push_cast; ring_nf
  have e2 : z9_pt x M N = y + n74_l_lv x 2 0 := by rw [hy, n74_l_pt_add_lv]; push_cast; ring_nf
  have d1 : n74_l_d x k (z9_pt x (M - 1) N) = n74_l_d x k y := by rw [e1, n74_l_d_add]
  have d2 : n74_l_d x k (z9_pt x M N) = n74_l_d x k y := by rw [e2, n74_l_d_add]
  by_cases hP : y ∈ n74_l_P x k
  · have h0 : n74_l_f x k (z9_pt x M N) = 0 := by
      rw [n74_l_f, d2, n74_l_d_of_mem hP, zero_mul]
    linarith
  have heq := n74_l_G_eq hx hk hP
  have ha : y + I * z9_b x = z9_pt x (M - 1) N := by
    rw [e1, n74_l_lv]; push_cast; ring
  have hb : y + 2 * I * z9_b x = z9_pt x M N := by
    rw [e2, n74_l_lv]; push_cast; ring
  rw [ha, hb] at heq
  have hQ0 : z9_Q x ≠ 0 := z9_Q_ne_zero x
  have hz0 : n74_l_z x y ≠ 0 := by
    rw [n74_l_z_eq]; exact neg_ne_zero.2 (pow_ne_zero _ (n74_l_zeta_ne x y))
  have hG : n74_l_G x k (z9_pt x M N) = z9_Q x ^ 2 / n74_l_z x y * (1 - n74_l_G x k y) +
      z9_Q x * n74_l_G x k (z9_pt x (M - 1) N) := by
    linear_combination (norm := skip) (z9_Q x ^ 2 / n74_l_z x y) * heq
    field_simp
    ring
  have hQn : ‖z9_Q x‖ ≤ 1 := (z9_norm_Q_lt_one hx).le
  have hQz : ‖z9_Q x ^ 2 / n74_l_z x y‖ ≤ 1 := by
    rw [norm_div, norm_pow, z9_norm_Q, hy, n74_l_norm_z hx, ← Real.exp_nat_mul, ← Real.exp_sub,
      Real.exp_le_one_iff]
    push_cast; nlinarith [mul_nonneg (mul_pos Real.pi_pos hx).le (sub_nonneg.2 hM)]
  have hd0 := n74_l_d_nonneg x k y
  have hd1 := n74_l_d_le_one x k y
  have hnorm : ‖n74_l_G x k (z9_pt x M N)‖ ≤ (1 + ‖n74_l_G x k y‖) +
      ‖n74_l_G x k (z9_pt x (M - 1) N)‖ := by
    rw [hG]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hQz).trans
        ((norm_sub_le _ _).trans (by rw [norm_one]))
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hQn
  simp only [n74_l_f, d1, d2]
  calc n74_l_d x k y * ‖n74_l_G x k (z9_pt x M N)‖
      ≤ n74_l_d x k y * ((1 + ‖n74_l_G x k y‖) + ‖n74_l_G x k (z9_pt x (M - 1) N)‖) :=
        mul_le_mul_of_nonneg_left hnorm hd0
    _ = n74_l_d x k y + n74_l_d x k y * ‖n74_l_G x k y‖ +
        n74_l_d x k y * ‖n74_l_G x k (z9_pt x (M - 1) N)‖ := by ring
    _ ≤ _ := by linarith

/-- The step downwards: for `μ ≤ −2`, `a(y) ≤ 1 + a(y + ib) + a(y + 2ib)`. -/
lemma n74_l_f_down (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {M : ℝ}
    (hM : M ≤ -3 / 2) (N : ℝ) : n74_l_f x k (z9_pt x M N) ≤
      1 + n74_l_f x k (z9_pt x (M + 1) N) + n74_l_f x k (z9_pt x (M + 2) N) := by
  have f1 := n74_l_f_nonneg x k (z9_pt x (M + 1) N)
  have f2 := n74_l_f_nonneg x k (z9_pt x (M + 2) N)
  set y := z9_pt x M N with hy
  have e1 : z9_pt x (M + 1) N = y + n74_l_lv x 1 0 := by
    rw [hy, n74_l_pt_add_lv]; push_cast; ring_nf
  have e2 : z9_pt x (M + 2) N = y + n74_l_lv x 2 0 := by
    rw [hy, n74_l_pt_add_lv]; push_cast; ring_nf
  have d1 : n74_l_d x k (z9_pt x (M + 1) N) = n74_l_d x k y := by rw [e1, n74_l_d_add]
  have d2 : n74_l_d x k (z9_pt x (M + 2) N) = n74_l_d x k y := by rw [e2, n74_l_d_add]
  by_cases hP : y ∈ n74_l_P x k
  · have h0 : n74_l_f x k y = 0 := by rw [n74_l_f, n74_l_d_of_mem hP, zero_mul]
    linarith
  have heq := n74_l_G_eq hx hk hP
  have ha : y + I * z9_b x = z9_pt x (M + 1) N := by
    rw [e1, n74_l_lv]; push_cast; ring
  have hb : y + 2 * I * z9_b x = z9_pt x (M + 2) N := by
    rw [e2, n74_l_lv]; push_cast; ring
  rw [ha, hb] at heq
  have hQ1 : ‖n74_l_z x y / z9_Q x‖ ≤ 1 := by
    rw [norm_div, z9_norm_Q, hy, n74_l_norm_z hx, ← Real.exp_sub, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hx).le (by linarith : (0 : ℝ) ≤ -3 / 2 - M),
      mul_pos Real.pi_pos hx]
  have hQ2 : ‖n74_l_z x y / z9_Q x ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_pow, z9_norm_Q, hy, n74_l_norm_z hx, ← Real.exp_nat_mul, ← Real.exp_sub,
      Real.exp_le_one_iff]
    push_cast
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hx).le (by linarith : (0 : ℝ) ≤ -3 / 2 - M)]
  have hd0 := n74_l_d_nonneg x k y
  have hd1 := n74_l_d_le_one x k y
  have hnorm : ‖n74_l_G x k y‖ ≤ 1 + ‖n74_l_G x k (z9_pt x (M + 1) N)‖ +
      ‖n74_l_G x k (z9_pt x (M + 2) N)‖ := by
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (le_of_eq norm_one) ?_)) ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hQ1
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hQ2
  simp only [n74_l_f, d1, d2]
  calc n74_l_d x k y * ‖n74_l_G x k y‖
      ≤ n74_l_d x k y * (1 + ‖n74_l_G x k (z9_pt x (M + 1) N)‖ +
          ‖n74_l_G x k (z9_pt x (M + 2) N)‖) := mul_le_mul_of_nonneg_left hnorm hd0
    _ = n74_l_d x k y + n74_l_d x k y * ‖n74_l_G x k (z9_pt x (M + 1) N)‖ +
        n74_l_d x k y * ‖n74_l_G x k (z9_pt x (M + 2) N)‖ := by ring
    _ ≤ _ := by linarith

/-- The bound on the strips `|μ| ≤ 2 + n`. -/
lemma n74_l_f_induct (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, ∀ M N : ℝ, |M - 1 / 2| ≤ 2 + n →
      n74_l_f x k (z9_pt x M N) ≤ B * 3 ^ n := by
  obtain ⟨C, hC⟩ := n74_l_f_strip hx hk
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun n ↦ ?_⟩
  set B := max C 0 + 1
  have hB : 1 ≤ B := by linarith [le_max_right C 0]
  induction n with
  | zero =>
    intro M N hM
    simp only [CharP.cast_eq_zero, add_zero] at hM
    simp only [pow_zero, mul_one]
    linarith [hC M N hM, le_max_left C 0]
  | succ n ih =>
    intro M N hM
    have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    have hstep : 1 + 2 * (B * 3 ^ n) ≤ B * 3 ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    by_cases hin : |M - 1 / 2| ≤ 2 + n
    · refine (ih M N hin).trans ?_
      rw [pow_succ]; nlinarith
    push_cast at hM
    rw [not_le] at hin
    rcases le_or_gt 0 (M - 1 / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hM hin
      have a1 := ih (M - 2) N (by rw [abs_le]; constructor <;> linarith)
      have a2 := ih (M - 1) N (by rw [abs_le]; constructor <;> linarith)
      have := n74_l_f_up hx hk (M := M) (by linarith) N
      linarith
    · rw [abs_of_neg hneg] at hM hin
      have a1 := ih (M + 1) N (by rw [abs_le]; constructor <;> linarith)
      have a2 := ih (M + 2) N (by rw [abs_le]; constructor <;> linarith)
      have := n74_l_f_down hx hk (M := M) (by linarith) N
      linarith

/-- **Lemma P91 (iv)** of v110: `|G_k(y)| ≤ C·3^{|μ(y)|}/d(y)`, `d(y) = min(1, dist(y, P_k))`.

Scope: as in (i)–(iii) (`MockTheta.N74LP91`); `y = i(Mb + N/b)` (every `y` is of this form,
`n74_l_exists_pt`), `μ(y) = M − ½`; stated as `d(y)·|G_k(y)| ≤ C·3^{|μ(y)|}`, which for
`y ∉ P_k` (`d > 0`) is the text's bound and at `P_k` is trivial.
[formalises: v110 Lemma P91 (iv)] -/
theorem n74_l_lemmaP91_iv (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ C > 0, ∀ M N : ℝ,
      n74_l_d x k (z9_pt x M N) * ‖n74_l_G x k (z9_pt x M N)‖ ≤ C * (3 : ℝ) ^ |M - 1 / 2| := by
  obtain ⟨B, hB, hf⟩ := n74_l_f_induct hx hk
  refine ⟨B, by linarith, fun M N ↦ ?_⟩
  set t := |M - 1 / 2| - 2
  set n := ⌈t⌉₊
  have h1 : |M - 1 / 2| ≤ 2 + n := by linarith [Nat.le_ceil t]
  have h2 : (n : ℝ) ≤ |M - 1 / 2| := by
    rcases le_or_gt t 0 with ht | ht
    · rw [show n = 0 from Nat.ceil_eq_zero.2 ht]; simp
    · linarith [Nat.ceil_lt_add_one ht.le]
  refine (hf n M N h1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

/-- **Lemma P91** of v110, all four parts: (i) `n74_l_lemmaP91_i`, (ii) `n74_l_lemmaP91_ii`,
(iii) `n74_l_lemmaP91_iii`, (iv) `n74_l_lemmaP91_iv`.

Scope: as in the parts. `Im x > 0`, `k ∈ {1, 2, 3}`, `G_k = n74_l_G x k`, `P_k = n74_l_P x k`,
`u_j = n74_l_u (z7_r x) j`; the only input is Theorem 87 of v86 (formalised,
`MockTheta.N23.n23_theorem87`).
[formalises: v110 Lemma P91] -/
theorem n74_l_lemmaP91 (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ((∀ y : ℂ, MeromorphicAt (n74_l_G x k) y) ∧
      (∀ y : ℂ, n74_l_G x k (y + I / z9_b x) = n74_l_G x k y) ∧
      ∀ y : ℂ, y ∉ n74_l_P x k →
        n74_l_G x k y = 1 + n74_l_z x y / z9_Q x * n74_l_G x k (y + I * z9_b x) -
          n74_l_z x y / z9_Q x ^ 2 * n74_l_G x k (y + 2 * I * z9_b x)) ∧
    ((∀ y : ℂ, -1 ≤ meromorphicOrderAt (n74_l_G x k) y) ∧
      ∀ y : ℂ, y ∉ n74_l_P x k → AnalyticAt ℂ (n74_l_G x k) y) ∧
    ((∀ m n : ℤ, n74_l_G x k (z9_pt x (m + 1 / 2) (n + 1 / 2)) = n74_l_u (z7_r x) (-m)) ∧
      ∀ Θr : ℂ → ℂ, n74_l_Rule (z7_r x) Θr → ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → ∀ j : ℤ,
        n23_GhatOf (z7_r x) Θr (ε * z7_r x ^ (2 * j)) = n74_l_u (z7_r x) j) ∧
    ∃ C > 0, ∀ M N : ℝ,
      n74_l_d x k (z9_pt x M N) * ‖n74_l_G x k (z9_pt x M N)‖ ≤ C * (3 : ℝ) ^ |M - 1 / 2| :=
  ⟨n74_l_lemmaP91_i hx hk, n74_l_lemmaP91_ii hx hk, n74_l_lemmaP91_iii hx hk,
    n74_l_lemmaP91_iv hx hk⟩

end MockTheta.N74
