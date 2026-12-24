module

public import MockTheta.N74LP91iv
public import MockTheta.Z9T120
import Mathlib.Tactic

/-!
# v110 Theorem 121, part 1: the estimates

Notation of `MockTheta.N74LP91`, `MockTheta.N74LP91iv` and `MockTheta.Z9T120`.

* `n74_l_norm_pt_ge1`, `n74_l_norm_pt_ge2`: `|i(ab + c/b)| ≥ |a|·Im x/|b|` and
  `≥ |c|·(Im x/|x|²)·|b|`; so the coordinates are continuous and the lattice is discrete.
* `n74_l_G_line_M`, `n74_l_G_line_N`: on the lines `μ ∈ θ + ℤ` and `ν ∈ θ + ℤ`, `0 < θ < ½`,
  which keep a fixed distance from `P_k`, `|G_k| ≤ C·3^{|μ|}` (Lemma P91 (iv)).
* `n74_l_u_bound`: `|u_{−m}| ≤ C·3^m` (Lemma P91 (iii), (iv)).
* `n74_l_res_G`: at every point `p` of `P_k`, `(y − p)G_k(y) → Res_p G_k` (`n22_res`) and
  `|Res_p G_k| ≤ C·3^{|μ(p)|}` (Lemma P91 (ii), (iv)).
* `n74_l_gauss_three`: `e^{−AM²}·3^{|M − ½|} ≤ K·e^{−AM²/2}` for `M ≥ 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic

noncomputable section

namespace MockTheta.N74

open MockTheta.Z7 MockTheta.Z9 MockTheta.N22
open scoped Real

variable {x : ℂ}

/-! ### Coordinates and distances -/

lemma n74_l_pt_sub (x : ℂ) (M N M' N' : ℝ) :
    z9_pt x M N - z9_pt x M' N' = z9_pt x (M - M') (N - N') := by
  simp only [z9_pt]; push_cast; ring

lemma n74_l_norm_pt_ge1 (hx : 0 < x.im) (a c : ℝ) :
    |a| * x.im / ‖z9_b x‖ ≤ ‖z9_pt x a c‖ := by
  have hb := z9_b_ne_zero hx
  rw [div_le_iff₀ (norm_pos_iff.2 hb), mul_comm ‖z9_pt x a c‖, ← norm_mul, z9_b_mul_pt hx,
    norm_mul, Complex.norm_I, one_mul]
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
  simp [abs_mul, abs_of_pos hx]

lemma n74_l_norm_pt_ge2 (hx : 0 < x.im) (a c : ℝ) :
    |c| * (x.im / normSq x) * ‖z9_b x‖ ≤ ‖z9_pt x a c‖ := by
  have e0 : z9_pt x a c = I * z9_b x * ((a : ℂ) + c / x) := by
    have hb := z9_b_ne_zero hx
    have h2 := z9_b_sq hx
    rw [z9_pt]; generalize z9_b x = β at hb h2 ⊢; subst h2; field_simp
  rw [e0, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm ‖z9_b x‖]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _))
    (norm_nonneg _)
  rw [add_im, ofReal_im, zero_add, show ((c : ℂ) / x).im = c * (-(x.im / normSq x)) from by
    rw [div_eq_mul_inv, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, z9_im_inv],
    abs_mul, abs_neg, abs_of_nonneg (div_nonneg hx.le (normSq_nonneg x))]

/-- The constant `κ = min(Im x/|b|, (Im x/|x|²)·|b|) > 0`. -/
def n74_l_kappa (x : ℂ) : ℝ := min (x.im / ‖z9_b x‖) (x.im / normSq x * ‖z9_b x‖)

lemma n74_l_kappa_pos (hx : 0 < x.im) : 0 < n74_l_kappa x := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  have hn := normSq_pos.2 (z9_ne_zero hx)
  exact lt_min (div_pos hx hb) (mul_pos (div_pos hx hn) hb)

lemma n74_l_P_nonempty (x : ℂ) (k : ℕ) : (n74_l_P x k).Nonempty :=
  ⟨_, 0, 0, rfl⟩

/-- Points whose first coordinate keeps a distance `η` from the first coordinates of `P_k`. -/
lemma n74_l_infDist_ge_M (hx : 0 < x.im) {k : ℕ} {M N η : ℝ}
    (h : ∀ m : ℤ, η ≤ |M - (m + n74_l_a k)|) :
    η * x.im / ‖z9_b x‖ ≤ infDist (z9_pt x M N) (n74_l_P x k) := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  refine (le_infDist (n74_l_P_nonempty x k)).2 fun p hp ↦ ?_
  obtain ⟨m, n, rfl⟩ := hp
  rw [dist_eq_norm, n74_l_pt_sub]
  refine le_trans ?_ (n74_l_norm_pt_ge1 hx _ _)
  gcongr
  exact h m

/-- Points whose second coordinate keeps a distance `η` from the second coordinates of `P_k`. -/
lemma n74_l_infDist_ge_N (hx : 0 < x.im) {k : ℕ} {M N η : ℝ}
    (h : ∀ n : ℤ, η ≤ |N - (n + n74_l_c k)|) :
    η * (x.im / normSq x) * ‖z9_b x‖ ≤ infDist (z9_pt x M N) (n74_l_P x k) := by
  have hn := normSq_pos.2 (z9_ne_zero hx)
  refine (le_infDist (n74_l_P_nonempty x k)).2 fun p hp ↦ ?_
  obtain ⟨m, n, rfl⟩ := hp
  rw [dist_eq_norm, n74_l_pt_sub]
  refine le_trans ?_ (n74_l_norm_pt_ge2 hx _ _)
  gcongr
  exact h n

lemma n74_l_a_half (k : ℕ) (m : ℤ) : ∃ j : ℤ, (m : ℝ) + n74_l_a k = j / 2 := by
  unfold n74_l_a
  split_ifs
  · exact ⟨2 * m + 1, by push_cast; ring⟩
  · exact ⟨2 * m, by push_cast; ring⟩

lemma n74_l_c_half (k : ℕ) (n : ℤ) : ∃ j : ℤ, (n : ℝ) + n74_l_c k = j / 2 := by
  unfold n74_l_c
  split_ifs
  · exact ⟨2 * n + 1, by push_cast; ring⟩
  · exact ⟨2 * n, by push_cast; ring⟩

/-- `min(θ, ½ − θ) ≤ |θ + j/2|` for `0 < θ < ½`. -/
lemma n74_l_half_dist {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) (j : ℤ) :
    min θ (1 / 2 - θ) ≤ |θ + j / 2| := by
  rcases le_or_gt 0 j with hj | hj
  · have : (0 : ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_nonneg (by linarith)]
    linarith [min_le_left θ (1 / 2 - θ)]
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    rw [abs_of_neg (by linarith)]
    linarith [min_le_right θ (1 / 2 - θ)]

/-! ### Bounds for `G_k` -/

/-- On the lines `μ ∈ θ + ℤ`: `|G_k| ≤ C·3^{|μ|}`. -/
lemma n74_l_G_line_M (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1 / 2) :
    ∃ C > 0, ∀ (t : ℤ) (N : ℝ), ‖n74_l_G x k (z9_pt x (θ + t) N)‖ ≤
      C * (3 : ℝ) ^ |θ + t - 1 / 2| := by
  obtain ⟨C, hC, hb⟩ := n74_l_lemmaP91_iv hx hk
  set η := min θ (1 / 2 - θ)
  have hη : 0 < η := lt_min h0 (by linarith)
  set d₀ := min 1 (η * x.im / ‖z9_b x‖)
  have hd₀ : 0 < d₀ :=
    lt_min one_pos (div_pos (mul_pos hη hx) (norm_pos_iff.2 (z9_b_ne_zero hx)))
  refine ⟨C / d₀, div_pos hC hd₀, fun t N ↦ ?_⟩
  have hd : d₀ ≤ n74_l_d x k (z9_pt x (θ + t) N) := by
    refine min_le_min le_rfl (n74_l_infDist_ge_M hx fun m ↦ ?_)
    obtain ⟨j, hj⟩ := n74_l_a_half k m
    rw [hj, show θ + (t : ℝ) - j / 2 = θ + ((2 * t - j : ℤ) : ℝ) / 2 by push_cast; ring]
    exact n74_l_half_dist h0 h1 _
  have := hb (θ + t) N
  rw [div_mul_eq_mul_div, le_div_iff₀ hd₀]
  calc ‖n74_l_G x k (z9_pt x (θ + t) N)‖ * d₀ ≤
      n74_l_d x k (z9_pt x (θ + t) N) * ‖n74_l_G x k (z9_pt x (θ + t) N)‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ _ := this

/-- On the lines `ν ∈ θ + ℤ`: `|G_k| ≤ C·3^{|μ|}`. -/
lemma n74_l_G_line_N (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1 / 2) :
    ∃ C > 0, ∀ (M : ℝ) (t : ℤ), ‖n74_l_G x k (z9_pt x M (θ + t))‖ ≤
      C * (3 : ℝ) ^ |M - 1 / 2| := by
  obtain ⟨C, hC, hb⟩ := n74_l_lemmaP91_iv hx hk
  set η := min θ (1 / 2 - θ)
  have hη : 0 < η := lt_min h0 (by linarith)
  have hbn := norm_pos_iff.2 (z9_b_ne_zero hx)
  have hn := normSq_pos.2 (z9_ne_zero hx)
  set d₀ := min 1 (η * (x.im / normSq x) * ‖z9_b x‖)
  have hd₀ : 0 < d₀ := lt_min one_pos (by positivity)
  refine ⟨C / d₀, div_pos hC hd₀, fun M t ↦ ?_⟩
  have hd : d₀ ≤ n74_l_d x k (z9_pt x M (θ + t)) := by
    refine min_le_min le_rfl (n74_l_infDist_ge_N hx fun n ↦ ?_)
    obtain ⟨j, hj⟩ := n74_l_c_half k n
    rw [hj, show θ + (t : ℝ) - j / 2 = θ + ((2 * t - j : ℤ) : ℝ) / 2 by push_cast; ring]
    exact n74_l_half_dist h0 h1 _
  have := hb M (θ + t)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd₀]
  calc ‖n74_l_G x k (z9_pt x M (θ + t))‖ * d₀ ≤
      n74_l_d x k (z9_pt x M (θ + t)) * ‖n74_l_G x k (z9_pt x M (θ + t))‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ _ := this

/-- `|u_{−m}| ≤ C·3^m`. -/
lemma n74_l_u_bound (hx : 0 < x.im) :
    ∃ C > 0, ∀ m : ℕ, ‖n74_l_u (z7_r x) (-(m : ℤ))‖ ≤ C * 3 ^ m := by
  have hk : (1 : ℕ) = 1 ∨ (1 : ℕ) = 2 ∨ (1 : ℕ) = 3 := Or.inl rfl
  obtain ⟨C, hC, hb⟩ := n74_l_lemmaP91_iv hx hk
  set d₀ := min 1 (1 / 2 * x.im / ‖z9_b x‖)
  have hd₀ : 0 < d₀ :=
    lt_min one_pos (div_pos (by linarith) (norm_pos_iff.2 (z9_b_ne_zero hx)))
  refine ⟨C / d₀, div_pos hC hd₀, fun m ↦ ?_⟩
  have e := n74_l_G_lattice hx hk m 0
  push_cast at e
  rw [← e]
  have hd : d₀ ≤ n74_l_d x 1 (z9_pt x (m + 1 / 2) (0 + 1 / 2)) := by
    refine min_le_min le_rfl (n74_l_infDist_ge_M hx fun m' ↦ ?_)
    simp only [n74_l_a, show (1 : ℕ) ≠ 3 by norm_num, ite_false, add_zero]
    rw [show (m : ℝ) + 1 / 2 - m' = 1 / 2 + ((m - m' : ℤ) : ℝ) by push_cast; ring]
    rcases le_or_gt 0 (m - m' : ℤ) with h | h
    · have : (0 : ℝ) ≤ ((m - m' : ℤ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : ((m - m' : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : (m : ℤ) - m' ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  have h3 := hb (m + 1 / 2) (0 + 1 / 2)
  rw [show (m : ℝ) + 1 / 2 - 1 / 2 = m by ring, abs_of_nonneg (Nat.cast_nonneg m),
    Real.rpow_natCast] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hd₀]
  calc _ ≤ n74_l_d x 1 (z9_pt x (m + 1 / 2) (0 + 1 / 2)) *
      ‖n74_l_G x 1 (z9_pt x (m + 1 / 2) (0 + 1 / 2))‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ _ := h3

/-- Distinct points of `P_k` are at distance at least `κ`. -/
lemma n74_l_P_sep (hx : 0 < x.im) {k : ℕ} {p q : ℂ} (hp : p ∈ n74_l_P x k)
    (hq : q ∈ n74_l_P x k) (hpq : p ≠ q) : n74_l_kappa x ≤ ‖p - q‖ := by
  obtain ⟨m, n, rfl⟩ := hp
  obtain ⟨m', n', rfl⟩ := hq
  rw [n74_l_pt_sub]
  by_cases hm : m = m'
  · have hn : n ≠ n' := fun h ↦ hpq (by rw [hm, h])
    refine (min_le_right _ _).trans (le_trans ?_ (n74_l_norm_pt_ge2 hx _ _))
    have : (1 : ℝ) ≤ |(n : ℝ) + n74_l_c k - (n' + n74_l_c k)| := by
      rw [show (n : ℝ) + n74_l_c k - (n' + n74_l_c k) = ((n - n' : ℤ) : ℝ) by push_cast; ring,
        ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hn)
    have h0 : 0 ≤ x.im / normSq x * ‖z9_b x‖ :=
      mul_nonneg (div_nonneg hx.le (normSq_nonneg x)) (norm_nonneg _)
    nlinarith
  · refine (min_le_left _ _).trans (le_trans ?_ (n74_l_norm_pt_ge1 hx _ _))
    have : (1 : ℝ) ≤ |(m : ℝ) + n74_l_a k - (m' + n74_l_a k)| := by
      rw [show (m : ℝ) + n74_l_a k - (m' + n74_l_a k) = ((m - m' : ℤ) : ℝ) by push_cast; ring,
        ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
    rw [div_le_div_iff_of_pos_right (norm_pos_iff.2 (z9_b_ne_zero hx))]
    nlinarith

/-- **The residues of `G_k`**: at `p = i(Mb + N/b) ∈ P_k`, `(y − p)G_k(y) → Res_p G_k` and
`|Res_p G_k| ≤ C·3^{|M − ½|}`. -/
lemma n74_l_res_G (hx : 0 < x.im) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ C > 0, ∀ M N : ℝ, z9_pt x M N ∈ n74_l_P x k →
      Tendsto (fun y ↦ (y - z9_pt x M N) * n74_l_G x k y) (𝓝[≠] (z9_pt x M N))
        (𝓝 (n22_res (n74_l_G x k) (z9_pt x M N))) ∧
      ‖n22_res (n74_l_G x k) (z9_pt x M N)‖ ≤ C * (3 : ℝ) ^ |M - 1 / 2| := by
  obtain ⟨C, hC, hb⟩ := n74_l_lemmaP91_iv hx hk
  have hκ := n74_l_kappa_pos hx
  have hbn := norm_pos_iff.2 (z9_b_ne_zero hx)
  refine ⟨3 * C, mul_pos (by norm_num) hC, fun M N hp ↦ ?_⟩
  set p := z9_pt x M N
  obtain ⟨hm, ho⟩ := n74_l_simplePoleAt_G hx hk p
  obtain ⟨L, hL⟩ := tendsto_sub_mul_of_meromorphicOrderAt_ge hm ho
  have hres : n22_res (n74_l_G x k) p = L := hL.limUnder_eq
  rw [hres]
  refine ⟨hL, le_of_tendsto hL.norm ?_⟩
  set r := min 1 (min (n74_l_kappa x / 2) (x.im / ‖z9_b x‖))
  have hr : 0 < r := lt_min one_pos (lt_min (by linarith) (div_pos hx hbn))
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hr)] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  obtain ⟨My, Ny, rfl⟩ := n74_l_exists_pt hx y
  have hd : ‖z9_pt x My Ny - p‖ ≤ n74_l_d x k (z9_pt x My Ny) := by
    refine le_min (hy.le.trans (min_le_left _ _))
      ((le_infDist (n74_l_P_nonempty x k)).2 fun q hq ↦ ?_)
    by_cases hqp : q = p
    · rw [hqp, dist_eq_norm]
    · have h1 := n74_l_P_sep hx hp hq (Ne.symm hqp)
      have h2 : ‖p - q‖ ≤ ‖z9_pt x My Ny - p‖ + dist (z9_pt x My Ny) q := by
        rw [dist_eq_norm]
        calc ‖p - q‖ = ‖-(z9_pt x My Ny - p) + (z9_pt x My Ny - q)‖ := by ring_nf
          _ ≤ _ := by rw [← norm_neg (z9_pt x My Ny - p)]; exact norm_add_le _ _
      have h3 : ‖z9_pt x My Ny - p‖ < n74_l_kappa x / 2 :=
        hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
  have hM : |My - M| ≤ 1 := by
    have h1 := n74_l_norm_pt_ge1 hx (My - M) (Ny - N)
    rw [← n74_l_pt_sub] at h1
    have h2 : ‖z9_pt x My Ny - p‖ < x.im / ‖z9_b x‖ :=
      hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : |My - M| * x.im / ‖z9_b x‖ < x.im / ‖z9_b x‖ := h1.trans_lt h2
    rw [div_lt_div_iff_of_pos_right hbn] at h3
    nlinarith
  have h3 : (3 : ℝ) ^ |My - 1 / 2| ≤ 3 * 3 ^ |M - 1 / 2| := by
    calc (3 : ℝ) ^ |My - 1 / 2| ≤ 3 ^ (1 + |M - 1 / 2|) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := abs_sub_le My M (1 / 2)
          rw [abs_sub_comm] at hM
          linarith [abs_sub_comm M My]
      _ = 3 * 3 ^ |M - 1 / 2| := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  calc ‖(z9_pt x My Ny - p) * n74_l_G x k (z9_pt x My Ny)‖
      = ‖z9_pt x My Ny - p‖ * ‖n74_l_G x k (z9_pt x My Ny)‖ := norm_mul _ _
    _ ≤ n74_l_d x k (z9_pt x My Ny) * ‖n74_l_G x k (z9_pt x My Ny)‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ ≤ C * 3 ^ |My - 1 / 2| := hb My Ny
    _ ≤ C * (3 * 3 ^ |M - 1 / 2|) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = 3 * C * 3 ^ |M - 1 / 2| := by ring

/-- `e^{−AM²}·3^{|M − ½|} ≤ K·e^{−AM²/2}` for `M ≥ 0`. -/
lemma n74_l_gauss_three {A : ℝ} (hA : 0 < A) {M : ℝ} (hM : 0 ≤ M) :
    Real.exp (-(A * M ^ 2)) * (3 : ℝ) ^ |M - 1 / 2| ≤
      Real.exp (Real.log 3 / 2 + Real.log 3 ^ 2 / (2 * A)) * Real.exp (-(A / 2 * M ^ 2)) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |M - 1 / 2| ≤ M + 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have h2 := z9_quad_le hA (Real.log 3) M
  nlinarith

end MockTheta.N74
