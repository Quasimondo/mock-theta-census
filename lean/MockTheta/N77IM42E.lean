module

public import MockTheta.N77IM42Pow
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `E = Σ_b a_{2b}` at `q = −e^{−t}` is of the size `t^{−1/2}e^{π²/(60t)}`

From the two-sided bound `e^{−2}e^{h(2bt)/t} ≤ a_{2b} ≤ 2e^{h(2bt)/t}` of `N77IM42Pow`:

* the Gaussian sum `Σ_b e^{−(2bt − u)²/t} ≤ 8/√t` (`n77_ii_gauss`), with
  `h(u) ≤ π²/60 − (u − u*)²` (Lemma P160 (c)), gives `E ≤ 16·t^{−1/2}e^{π²/(60t)}`;
* `h(u) ≥ π²/60 − 8(u − u*)²` for `|u − u*| ≤ u*/2` (`n77_ii_h_lower`, from `h″ ≥ −8` there),
  summed over the `⌊1/(2√t)⌋` indices with `2bt ∈ [u* − √t, u*]`, gives
  `E ≥ (e^{−10}/4)·t^{−1/2}e^{π²/(60t)}` (`n77_ii_E_bounds`).
-/

@[expose] public section

open Real Set Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open MockTheta.N57 MockTheta.V189

/-! ### The Gaussian sum -/

lemma n77_ii_exp_neg_sq_le (Y : ℝ) : exp (-Y ^ 2) ≤ 2 * exp (-Y) := by
  have h2 : exp (1 / 4) ≤ 2 := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 2)]
    exact exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
  calc exp (-Y ^ 2) ≤ exp (1 / 4) * exp (-Y) := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [sq_nonneg (Y - 1 / 2)])
    _ ≤ 2 * exp (-Y) := by gcongr

/-- `Σ_b e^{−(2bt − u)²/t} ≤ 8/√t` for `0 < t ≤ 1/4`, `u ≥ 0`. -/
lemma n77_ii_gauss {t u : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hu : 0 ≤ u) :
    Summable (fun b : ℕ ↦ exp (-(((2 * b : ℕ) : ℝ) * t - u) ^ 2 / t)) ∧
      ∑' b : ℕ, exp (-(((2 * b : ℕ) : ℝ) * t - u) ^ 2 / t) ≤ 8 / √t := by
  set s := √t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hss : s ^ 2 = t := Real.sq_sqrt ht.le
  have hs2 : s ≤ 1 / 2 := by
    rw [hs, Real.sqrt_le_left (by norm_num)]; linarith
  set x := u / (2 * t)
  have hx0 : 0 ≤ x := by positivity
  set N := ⌊x⌋₊
  have hN1 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hN2 : x < N + 1 := Nat.lt_floor_add_one x
  set r := exp (-(2 * s))
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := n57b_exp_neg_lt_one (by linarith)
  have h1r : s ≤ 1 - r := by
    have := n57b_one_sub_exp_neg_ge (s := 2 * s) (by linarith) (by linarith); linarith
  set F := fun b : ℕ ↦ exp (-(((2 * b : ℕ) : ℝ) * t - u) ^ 2 / t)
  -- `F b ≤ 2e^{−2s|b − x|}`
  have hF : ∀ b : ℕ, F b ≤ 2 * exp (-(2 * s * |(b : ℝ) - x|)) := by
    intro b
    have e : (((2 * b : ℕ) : ℝ) * t - u) ^ 2 / t = (2 * s * |(b : ℝ) - x|) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, hss]
      simp only [x]; push_cast
      field_simp
    simp only [F]; rw [neg_div, e]
    exact n77_ii_exp_neg_sq_le _
  have hlow : ∀ b : ℕ, b < N → F b ≤ 2 * r ^ (N - b) := by
    intro b hb
    refine (hF b).trans ?_
    have hb' : ((N - b : ℕ) : ℝ) ≤ |(b : ℝ) - x| := by
      rw [Nat.cast_sub hb.le, abs_sub_comm, abs_of_nonneg (by
        have : (b : ℝ) < N := by exact_mod_cast hb
        linarith)]
      linarith
    simp only [r]; rw [← exp_nat_mul]
    gcongr; nlinarith
  have hhigh : ∀ k : ℕ, F (k + N) ≤ 6 * r ^ k := by
    intro k
    refine (hF (k + N)).trans ?_
    have hb' : (k : ℝ) - 1 ≤ |((k + N : ℕ) : ℝ) - x| := by
      refine le_trans ?_ (le_abs_self _); push_cast; linarith
    have h3 : exp (2 * s) ≤ 3 := by
      calc exp (2 * s) ≤ exp 1 := exp_le_exp.2 (by linarith)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have : exp (-(2 * s * |((k + N : ℕ) : ℝ) - x|)) ≤ exp (2 * s) * r ^ k := by
      simp only [r]; rw [← exp_nat_mul, ← exp_add]
      apply exp_le_exp.2; nlinarith
    have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
    nlinarith
  have hgeo : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have hFpos : ∀ b, 0 ≤ F b := fun b ↦ (exp_pos _).le
  have hsumN : Summable (fun k ↦ F (k + N)) :=
    Summable.of_nonneg_of_le (fun k ↦ hFpos _) hhigh (hgeo.mul_left 6)
  have hsum : Summable F := (summable_nat_add_iff N).1 hsumN
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add N]
  have hA : ∑ b ∈ range N, F b ≤ 2 / (1 - r) := by
    calc ∑ b ∈ range N, F b ≤ ∑ b ∈ range N, 2 * r ^ (N - b) :=
          sum_le_sum fun b hb ↦ hlow b (mem_range.1 hb)
      _ = 2 * ∑ j ∈ range N, r ^ (j + 1) := by
          rw [← mul_sum, ← sum_range_reflect]
          congr 1; refine sum_congr rfl fun j hj ↦ ?_
          congr 1; have := mem_range.1 hj; omega
      _ ≤ 2 * ∑' j : ℕ, r ^ j := by
          gcongr
          calc ∑ j ∈ range N, r ^ (j + 1) ≤ ∑ j ∈ range N, r ^ j :=
                sum_le_sum fun j _ ↦ pow_le_pow_of_le_one hr0 hr1.le (by omega)
            _ ≤ _ := hgeo.sum_le_tsum _ fun j _ ↦ pow_nonneg hr0 j
      _ = 2 / (1 - r) := by rw [tsum_geometric_of_lt_one hr0 hr1]; ring
  have hB : ∑' k, F (k + N) ≤ 6 / (1 - r) := by
    calc ∑' k, F (k + N) ≤ ∑' k : ℕ, 6 * r ^ k := hsumN.tsum_le_tsum hhigh (hgeo.mul_left 6)
      _ = 6 / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
  have h8 : 8 / (1 - r) ≤ 8 / s := div_le_div_of_nonneg_left (by norm_num) hs0 h1r
  have : 2 / (1 - r) + 6 / (1 - r) = 8 / (1 - r) := by ring
  linarith

/-! ### `E` from above -/

lemma n77_ii_summable_even {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun b : ℕ ↦ n57b_a t (2 * b)) :=
  (n57b_summable_a ht ht1).comp_injective (fun a b h ↦ by simpa using h)

lemma n77_ii_E_upper {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    ∑' b : ℕ, n57b_a t (2 * b) ≤ 16 / √t * exp (π ^ 2 / 60 / t) := by
  obtain ⟨hs, hg⟩ := n77_ii_gauss ht ht4 n57b_us_pos.le
  have hle : ∀ b : ℕ, n57b_a t (2 * b) ≤
      2 * exp (π ^ 2 / 60 / t) * exp (-(((2 * b : ℕ) : ℝ) * t - n57b_us) ^ 2 / t) := by
    intro b
    refine (n77_ii_a_even_bounds ht (by linarith) b).2.trans ?_
    rw [mul_assoc, ← exp_add]
    gcongr
    have := n57b_h_le_quad (u := ((2 * b : ℕ) : ℝ) * t) (by positivity)
    rw [← add_div, div_le_div_iff_of_pos_right ht]
    linarith
  calc ∑' b : ℕ, n57b_a t (2 * b)
      ≤ ∑' b : ℕ, 2 * exp (π ^ 2 / 60 / t) *
          exp (-(((2 * b : ℕ) : ℝ) * t - n57b_us) ^ 2 / t) :=
        (n77_ii_summable_even ht (by linarith)).tsum_le_tsum hle (hs.mul_left _)
    _ = 2 * exp (π ^ 2 / 60 / t) * ∑' b : ℕ, exp (-(((2 * b : ℕ) : ℝ) * t - n57b_us) ^ 2 / t) :=
        tsum_mul_left
    _ ≤ 2 * exp (π ^ 2 / 60 / t) * (8 / √t) := by gcongr
    _ = 16 / √t * exp (π ^ 2 / 60 / t) := by ring

/-! ### `h` near `u*` from below -/

lemma n77_ii_us_ge : 1 / 6 ≤ n57b_us := by
  have hφ : 3 / 2 ≤ goldenRatio := by
    rw [goldenRatio]
    have : 2 ≤ √5 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have he : exp (1 / 3) ≤ 3 / 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 3) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have : 1 / 3 ≤ log goldenRatio := by
    rw [← exp_le_exp, exp_log goldenRatio_pos]; linarith
  rw [n57b_us]; linarith

lemma n77_ii_h2_ge {v : ℝ} (hv : 1 / 12 ≤ v) : -8 ≤ n57b_h2 v := by
  have hv0 : 0 < v := by linarith
  have h1 : 2 * v * exp (-2 * v) ≤ 1 - exp (-2 * v) := by
    have := add_one_le_exp (2 * v)
    have e : exp (-2 * v) * exp (2 * v) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-2 * v)]
  have hpos : 0 < 1 - exp (-2 * v) := by nlinarith [exp_pos (-2 * v)]
  have : exp (-2 * v) / (1 - exp (-2 * v)) ≤ 6 := by
    rw [div_le_iff₀ hpos]; nlinarith [exp_pos (-2 * v)]
  rw [n57b_h2]; linarith

lemma n77_ii_h1_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn n57b_h1 (Icc a b) := fun x hx ↦
  (n57b_hasDerivAt_h1 (by linarith [hx.1])).continuousAt.continuousWithinAt

/-- `h(u) ≥ π²/60 − 8(u − u*)²` for `|u − u*| ≤ u*/2`. -/
lemma n77_ii_h_lower {u : ℝ} (hu : |u - n57b_us| ≤ n57b_us / 2) :
    π ^ 2 / 60 - 8 * (u - n57b_us) ^ 2 ≤ n57b_h u := by
  have h6 := n77_ii_us_ge
  set w := n57b_us
  have hw0 : 0 < w := by linarith
  have hu1 : w / 2 ≤ u := by linarith [neg_abs_le (u - w)]
  have hu2 : u ≤ 3 * w / 2 := by linarith [le_abs_self (u - w)]
  have hh := n57b_h_us
  have h10 := n57b_h1_us
  have hcont : ContinuousOn n57b_h (Icc (w / 2) (3 * w / 2)) :=
    n57b_continuousOn_h.mono fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1]
  rcases le_total w u with hwu | huw
  · -- `u ≥ u*`
    have hb : ∀ v ∈ Ioo w u, -8 * (u - w) ≤ n57b_h1 v := by
      intro v hv
      have := n57b_le_mvt (M := -8) hv.1.le (n77_ii_h1_cont hw0)
        (fun x hx ↦ n57b_hasDerivAt_h1 (by linarith [hx.1]))
        (fun x hx ↦ n77_ii_h2_ge (by linarith [hx.1]))
      linarith [hv.2]
    have := n57b_le_mvt hwu (hcont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx ↦ n57b_hasDerivAt_h (by linarith [hx.1])) hb
    nlinarith
  · -- `u ≤ u*`
    have hb : ∀ v ∈ Ioo u w, n57b_h1 v ≤ 8 * (w - u) := by
      intro v hv
      have := n57b_le_mvt (M := -8) hv.2.le (n77_ii_h1_cont (by linarith [hv.1]))
        (fun x hx ↦ n57b_hasDerivAt_h1 (by linarith [hx.1, hv.1]))
        (fun x hx ↦ n77_ii_h2_ge (by linarith [hx.1, hv.1]))
      linarith [hv.1]
    have := n57b_mvt_le huw (hcont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx ↦ n57b_hasDerivAt_h (by linarith [hx.1])) hb
    nlinarith

/-! ### `E` from below -/

lemma n77_ii_E_lower {t : ℝ} (ht : 0 < t) (ht0 : t ≤ 1 / 400) :
    exp (-10) / 4 / √t * exp (π ^ 2 / 60 / t) ≤ ∑' b : ℕ, n57b_a t (2 * b) := by
  have h6 := n77_ii_us_ge
  set w := n57b_us
  set s := √t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hss : s ^ 2 = t := Real.sq_sqrt ht.le
  have hs20 : s ≤ 1 / 20 := by
    rw [hs, Real.sqrt_le_left (by norm_num)]; linarith
  set B := ⌈(w - s) / (2 * t)⌉₊
  set L := ⌊1 / (2 * s)⌋₊
  have hB1 : (w - s) / (2 * t) ≤ B := Nat.le_ceil _
  have hB2 : (B : ℝ) < (w - s) / (2 * t) + 1 := Nat.ceil_lt_add_one (by
    have : 0 ≤ w - s := by linarith
    positivity)
  have hL1 : (L : ℝ) ≤ 1 / (2 * s) := Nat.floor_le (by positivity)
  have hL2 : 1 / (2 * s) < L + 1 := Nat.lt_floor_add_one _
  have hL3 : 1 / (4 * s) ≤ L := by
    have : 1 / (2 * s) - 1 / (4 * s) = 1 / (4 * s) := by field_simp; ring
    have : 1 ≤ 1 / (4 * s) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hterm : ∀ b ∈ Finset.Ico B (B + L), exp (-10) * exp (π ^ 2 / 60 / t) ≤ n57b_a t (2 * b) := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.1 hb
    have hbB : (B : ℝ) ≤ b := by exact_mod_cast hb1
    have hbL : (b : ℝ) + 1 ≤ B + L := by exact_mod_cast hb2
    have hlo : w - s ≤ 2 * b * t := by
      have := mul_le_mul_of_nonneg_left (hB1.trans hbB) (by linarith : (0 : ℝ) ≤ 2 * t)
      rw [mul_div_cancel₀ _ (by positivity)] at this; linarith
    have hhi : 2 * b * t ≤ w := by
      have e1 : 2 * t * ((w - s) / (2 * t)) = w - s := mul_div_cancel₀ _ (by positivity)
      have e2 : 2 * t * (1 / (2 * s)) = s := by
        rw [← hss]; field_simp
      have : (b : ℝ) ≤ (w - s) / (2 * t) + 1 / (2 * s) := by linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * t)
      rw [mul_add, e1, e2] at this; linarith
    have habs : |((2 * b : ℕ) : ℝ) * t - w| ≤ s := by
      rw [abs_le]; push_cast; constructor <;> linarith
    have hh := n77_ii_h_lower (u := ((2 * b : ℕ) : ℝ) * t) (habs.trans (by linarith))
    have hsq : (((2 * b : ℕ) : ℝ) * t - w) ^ 2 ≤ t := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hss.le
    refine le_trans ?_ (n77_ii_a_even_bounds ht (by linarith) b).1
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.2
    have : π ^ 2 / 60 / t - 8 ≤ n57b_h (((2 * b : ℕ) : ℝ) * t) / t := by
      rw [sub_le_iff_le_add, div_add' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]
      nlinarith
    linarith
  have hsum := n77_ii_summable_even ht (by linarith)
  calc exp (-10) / 4 / √t * exp (π ^ 2 / 60 / t)
      = (1 / (4 * s)) * (exp (-10) * exp (π ^ 2 / 60 / t)) := by rw [← hs]; field_simp
    _ ≤ L * (exp (-10) * exp (π ^ 2 / 60 / t)) := by gcongr
    _ = ∑ b ∈ Finset.Ico B (B + L), exp (-10) * exp (π ^ 2 / 60 / t) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
    _ ≤ ∑ b ∈ Finset.Ico B (B + L), n57b_a t (2 * b) := sum_le_sum hterm
    _ ≤ ∑' b : ℕ, n57b_a t (2 * b) :=
        hsum.sum_le_tsum _ fun b _ ↦ (n57b_a_pos ht _).le

/-- `E = Σ_b a_{2b}` is of the size `t^{−1/2}e^{π²/(60t)}` at `q = −e^{−t}`. -/
theorem n77_ii_E_bounds : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    c / √t * exp (π ^ 2 / 60 / t) ≤ ∑' b : ℕ, n57b_a t (2 * b) ∧
      ∑' b : ℕ, n57b_a t (2 * b) ≤ C / √t * exp (π ^ 2 / 60 / t) :=
  ⟨exp (-10) / 4, 16, 1 / 400, by positivity, by norm_num, fun t ht ht0 ↦
    ⟨n77_ii_E_lower ht ht0, n77_ii_E_upper ht (by linarith)⟩⟩

end MockTheta.N77
