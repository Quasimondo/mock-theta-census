module

public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# Lemmas P274 of v220 and P277 of v221: the partial products near a root of unity

Let `ζ` be a root of unity, `ν` the order of `ζ²`, `q = ζe^{−τ}`, `τ = t(1 + iσ)` with
`0 < t ≤ ½` and `|σ| ≤ σ_max`. For `p ∈ {1, 2}` and `ε_p = (−1)^ν·ζ^{pν}`:
`−Σ_{k<M} log|1 + q^{2k+p}| = Re[(Li₂(ε_p) − Li₂(ε_p·e^{−2νMτ}))/(2ν²τ)] + O(log(2/t))`
uniformly in `M` (`n48_e_core`). `p = 1` is Lemma P274 (a) (`ε_1 = ε`), `p = 2` is Lemma P277
(`ε_2 = (−1)^ν = ε′`, the sum `Σ_{k=1}^M log|1 + q^{2k}|` written `Σ_{k<M} log|1 + q^{2k+2}|`),
and Lemma P274 (b) is the case `ζ = 1` of P277 with `Li₂(−1) = −π²/12`.

The proof is that of the text: `−log|1 + w| = Re Σ_{j≥1} (−1)^j w^j/j`, the geometric sum in
`k`, and the comparison of the `j`-th term with the `j = νl`-th term of the `Li₂` series. The
lower bounds `|1 − ω·e^{−2w}| ≥ c` on the sector `|Im w| ≤ σ_max·Re w` (for `ω = ζ^{2j} ≠ 1`, and
for `ω = 1`, `|w| ≥ ¼`) come from compactness on `Re w ≤ 1`; near `0`,
`|e^{−pw}/(1 − e^{−2w}) − 1/(2w)| ≤ 6` for `|w| ≤ ¼` from `|e^x − 1 − x| ≤ |x|²`.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N48

/-! ### Lower bounds on the sector -/

/-- A continuous function without zeros on a compact set is bounded away from `0` there. -/
lemma n48_e_compact_lb {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {F : X → ℂ} (hF : Continuous F) (h0 : ∀ x ∈ K, F x ≠ 0) :
    ∃ c > 0, ∀ x ∈ K, c ≤ ‖F x‖ := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (continuous_norm.comp hF).continuousOn
  exact ⟨‖F x0‖, norm_pos_iff.2 (h0 x0 hx0), fun x hx ↦ hmin hx⟩

/-- The truncated closed sector `0 ≤ Re w ≤ 1`, `|Im w| ≤ σ_max·Re w`. -/
def n48_e_sec (σm : ℝ) : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ σm * w.re}

lemma n48_e_isCompact_sec (σm : ℝ) : IsCompact (n48_e_sec σm) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {w : ℂ | 0 ≤ w.re} := isClosed_le continuous_const continuous_re
    have h2 : IsClosed {w : ℂ | w.re ≤ 1} := isClosed_le continuous_re continuous_const
    have h3 : IsClosed {w : ℂ | |w.im| ≤ σm * w.re} :=
      isClosed_le (continuous_abs.comp continuous_im) (continuous_const.mul continuous_re)
    exact h1.inter (h2.inter h3)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + |σm|)).subset fun w hw ↦ ?_
    obtain ⟨h0, h1, h2⟩ := hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im w
    have : σm * w.re ≤ |σm| := by
      calc σm * w.re ≤ |σm| * w.re := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |σm| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |σm| := mul_one _
    rw [abs_of_nonneg h0] at *
    linarith

lemma n48_e_norm_exp_m2 (w : ℂ) : ‖cexp (-2 * w)‖ = Real.exp (-2 * w.re) := by
  rw [Complex.norm_exp]; simp

/-- If `|ω| = 1` and `ω·e^{−2w} = 1` on the sector, then `w = 0` and `ω = 1`. -/
lemma n48_e_zero_of {σm : ℝ} {ω w : ℂ} (hω : ‖ω‖ = 1) (h0 : 0 ≤ w.re) (h2 : |w.im| ≤ σm * w.re)
    (h : ω * cexp (-2 * w) = 1) : w = 0 ∧ ω = 1 := by
  have hn := congrArg norm h
  rw [norm_mul, hω, one_mul, n48_e_norm_exp_m2, norm_one] at hn
  have hre : w.re = 0 := by
    have := Real.exp_eq_one_iff _ |>.1 hn; linarith
  have him : w.im = 0 := by
    rw [hre, mul_zero] at h2; exact abs_nonpos_iff.1 h2
  have hw : w = 0 := Complex.ext hre him
  refine ⟨hw, ?_⟩
  rw [hw, mul_zero, Complex.exp_zero, mul_one] at h; exact h

/-- `|1 − ω·e^{−2w}| ≥ 1/2` for `|ω| = 1` and `Re w ≥ 1`. -/
lemma n48_e_lb_far {ω w : ℂ} (hω : ‖ω‖ = 1) (h1 : 1 ≤ w.re) :
    1 / 2 ≤ ‖1 - ω * cexp (-2 * w)‖ := by
  have hn : ‖ω * cexp (-2 * w)‖ ≤ 1 / 2 := by
    rw [norm_mul, hω, one_mul, n48_e_norm_exp_m2]
    have h3 : Real.exp (-2 * w.re) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.add_one_le_exp 2
    nlinarith [Real.exp_pos (-2)]
  have := norm_sub_norm_le (1 : ℂ) (ω * cexp (-2 * w))
  rw [norm_one] at this; linarith

/-- `|1 − e^{−2w}| ≥ c` on the sector outside the disc `|w| < ¼`. -/
lemma n48_e_lb_one (σm : ℝ) : ∃ c > 0, ∀ w : ℂ, 0 < w.re → |w.im| ≤ σm * w.re →
    1 / 4 ≤ ‖w‖ → c ≤ ‖1 - cexp (-2 * w)‖ := by
  set K := n48_e_sec σm ∩ {w : ℂ | 1 / 4 ≤ ‖w‖}
  have hK : IsCompact K :=
    (n48_e_isCompact_sec σm).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨c, hc, hcK⟩ := n48_e_compact_lb hK (F := fun w ↦ 1 - cexp (-2 * w)) (by fun_prop)
    (fun w hw h ↦ by
      obtain ⟨⟨h0, -, h2⟩, h4⟩ := hw
      have := n48_e_zero_of (ω := 1) norm_one h0 h2 (by rw [one_mul]; exact (sub_eq_zero.1 h).symm)
      rw [this.1] at h4; simp only [Set.mem_ofPred_eq, norm_zero] at h4; norm_num at h4)
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), fun w h0 h2 h4 ↦ ?_⟩
  rcases le_total 1 w.re with h1 | h1
  · have := n48_e_lb_far (ω := 1) norm_one h1
    rw [one_mul] at this
    exact (min_le_right _ _).trans this
  · exact (min_le_left _ _).trans (hcK w ⟨⟨h0.le, h1, h2⟩, h4⟩)

/-- `|1 − ζ^{2j}·e^{−2w}| ≥ c` on the sector for `ν ∤ j`, `ν` the order of `ζ²`. -/
lemma n48_e_lb_root (ζ : ℂ) (ν : ℕ) (hν : 0 < ν) (hζν : ζ ^ (2 * ν) = 1)
    (hdiv : ∀ r : ℕ, ζ ^ (2 * r) = 1 → ν ∣ r) (σm : ℝ) :
    ∃ c > 0, ∀ j : ℕ, ¬ ν ∣ j → ∀ w : ℂ, 0 < w.re → |w.im| ≤ σm * w.re →
      c ≤ ‖1 - ζ ^ (2 * j) * cexp (-2 * w)‖ := by
  have hζ : ‖ζ‖ = 1 := by
    have h := congrArg norm hζν
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  set W : Finset ℂ := ((Finset.range ν).filter (fun r ↦ ¬ ν ∣ r)).image (fun r ↦ ζ ^ (2 * r))
  have hW : ∀ ω ∈ W, ‖ω‖ = 1 ∧ ω ≠ 1 := by
    intro ω hω
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hω
    refine ⟨by rw [norm_pow, hζ, one_pow], fun h ↦ (Finset.mem_filter.1 hr).2 (hdiv r h)⟩
  set K : Set (ℂ × ℂ) := (W : Set ℂ) ×ˢ n48_e_sec σm
  have hK : IsCompact K := (W.finite_toSet.isCompact).prod (n48_e_isCompact_sec σm)
  obtain ⟨c, hc, hcK⟩ := n48_e_compact_lb hK (F := fun x ↦ 1 - x.1 * cexp (-2 * x.2))
    (by fun_prop) (fun x hx h ↦ by
      obtain ⟨hx1, h0, -, h2⟩ := hx
      have := n48_e_zero_of (hW _ hx1).1 h0 h2 (sub_eq_zero.1 h).symm
      exact (hW _ hx1).2 this.2)
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), fun j hj w h0 h2 ↦ ?_⟩
  have hjm : ζ ^ (2 * j) = ζ ^ (2 * (j % ν)) := by
    conv_lhs => rw [← Nat.div_add_mod j ν]
    rw [mul_add, pow_add, show 2 * (ν * (j / ν)) = 2 * ν * (j / ν) by ring, pow_mul, hζν,
      one_pow, one_mul]
  have hmem : ζ ^ (2 * j) ∈ W := by
    rw [hjm]
    refine Finset.mem_image.2 ⟨j % ν, Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.mod_lt _ hν), fun h ↦ hj ?_⟩, rfl⟩
    exact (Nat.dvd_mod_iff dvd_rfl).1 h
  rcases le_total 1 w.re with h1 | h1
  · exact (min_le_right _ _).trans (n48_e_lb_far (hW _ hmem).1 h1)
  · exact (min_le_left _ _).trans (hcK (ζ ^ (2 * j), w) ⟨hmem, h0.le, h1, h2⟩)

/-! ### The kernel `e^{−pw}/(1 − e^{−2w}) − 1/(2w)` -/

/-- `|e^{−pw}/(1 − e^{−2w}) − 1/(2w)| ≤ 6` for `0 < |w| ≤ ¼` and `p ≤ 2`. -/
lemma n48_e_kernel_small {p : ℕ} (hp2 : p ≤ 2) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ ≤ 1 / 4) :
    ‖cexp (-(p * w)) / (1 - cexp (-2 * w)) - 1 / (2 * w)‖ ≤ 6 := by
  have hn0 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set E1 := cexp (-2 * w) - 1 - (-2 * w)
  have hE1 : ‖E1‖ ≤ 4 * ‖w‖ ^ 2 := by
    have h : ‖-2 * w‖ = 2 * ‖w‖ := by simp
    have := Complex.norm_exp_sub_one_sub_id_le (x := -2 * w) (by rw [h]; linarith)
    rw [h] at this; nlinarith
  set E2 := cexp (-(p * w)) - 1
  have hE2 : ‖E2‖ ≤ 4 * ‖w‖ := by
    have h : ‖-((p : ℂ) * w)‖ = p * ‖w‖ := by simp
    have hp : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
    have := Complex.norm_exp_sub_one_le (x := -((p : ℂ) * w)) (by rw [h]; nlinarith)
    rw [h] at this; nlinarith
  set D := 1 - cexp (-2 * w)
  have hD : D = 2 * w - E1 := by simp only [D, E1]; ring
  have hDn : ‖w‖ ≤ ‖D‖ := by
    rw [hD]
    have := norm_sub_norm_le (2 * w) E1
    have h2 : ‖2 * w‖ = 2 * ‖w‖ := by simp
    nlinarith
  have hD0 : D ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hn0 hDn)
  have he : cexp (-(p * w)) / D - 1 / (2 * w) = (2 * w * E2 + E1) / (2 * w * D) := by
    have : cexp (-(p * w)) = E2 + 1 := by simp only [E2]; ring
    rw [this]; field_simp; rw [hD]; ring
  rw [he, norm_div]
  have hden : 2 * ‖w‖ ^ 2 ≤ ‖2 * w * D‖ := by
    rw [norm_mul, norm_mul]; simp only [Complex.norm_ofNat]; nlinarith
  have hnum : ‖2 * w * E2 + E1‖ ≤ 12 * ‖w‖ ^ 2 := by
    calc ‖2 * w * E2 + E1‖ ≤ ‖2 * w * E2‖ + ‖E1‖ := norm_add_le _ _
      _ = 2 * ‖w‖ * ‖E2‖ + ‖E1‖ := by rw [norm_mul, norm_mul]; simp
      _ ≤ 2 * ‖w‖ * (4 * ‖w‖) + 4 * ‖w‖ ^ 2 := by gcongr
      _ = 12 * ‖w‖ ^ 2 := by ring
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  nlinarith

/-! ### Two sums -/

/-- `Σ_{j ≥ 1, j·a ≥ 1/4} 1/(j²a) ≤ 8`. -/
lemma n48_e_ind_sum {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ if 1 / 4 ≤ ((n : ℝ) + 1) * a then 1 / (((n : ℝ) + 1) ^ 2 * a) else 0) ∧
    ∑' n : ℕ, (if 1 / 4 ≤ ((n : ℝ) + 1) * a then 1 / (((n : ℝ) + 1) ^ 2 * a) else 0) ≤ 8 := by
  set f : ℕ → ℝ := fun n ↦ if 1 / 4 ≤ ((n : ℝ) + 1) * a then 1 / (((n : ℝ) + 1) ^ 2 * a) else 0
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by simp only [f]; split_ifs <;> positivity
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le hf0 (fun n ↦ ?_)
      ((V210.summable_inv_sq).mul_left (1 / a))
    simp only [f]; split_ifs
    · rw [div_mul_div_comm, one_mul, mul_comm]
    · positivity
  refine ⟨hsum, ?_⟩
  set N : ℕ := ⌈1 / (4 * a)⌉₊
  have hN : 1 / (4 * a) ≤ N := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    rw [h, Nat.cast_zero] at hN
    have : 0 < 1 / (4 * a) := by positivity
    linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have ha4 : 1 / a ≤ 4 * N := by
    rw [div_le_iff₀ (by positivity)] at hN
    rw [div_le_iff₀ ha]; nlinarith
  have hzero : ∀ n : ℕ, n + 1 < N → f n = 0 := fun n hn ↦ by
    simp only [f]
    split_ifs with h
    swap; · rfl
    exfalso
    have h2 : 1 / (4 * a) ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast; rw [div_le_iff₀ (by positivity)]; nlinarith
    have := Nat.ceil_le.2 h2
    omega
  -- partial sums: `Σ_{n<m} f n ≤ 8N(1/N − 1/max(N, m+1))`
  have key : ∀ m : ℕ, ∑ i ∈ range m, f i ≤
      8 * N * (1 / N - 1 / (max (N : ℝ) ((m : ℝ) + 1))) := by
    intro m
    induction m with
    | zero =>
      simp only [range_zero, sum_empty, Nat.cast_zero, zero_add]
      rw [max_eq_left hNr]; simp
    | succ m ih =>
      rw [sum_range_succ]
      by_cases hm : m + 1 < N
      · rw [hzero m hm, add_zero]
        have hm' : ((m + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hm
        have hm'' : (m : ℝ) + 1 ≤ N := by push_cast at hm'; linarith
        rw [max_eq_left hm'', max_eq_left hm'] at *
        exact ih
      · push Not at hm
        have hmr : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm
        rw [max_eq_right hmr] at ih
        rw [max_eq_right (by push_cast; linarith)]
        have hfm : f m ≤ 4 * N / ((m : ℝ) + 1) ^ 2 := by
          simp only [f]; split_ifs
          · rw [div_le_div_iff₀ (by positivity) (by positivity)]
            rw [div_le_iff₀ ha] at ha4; nlinarith
          · positivity
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h3 : 4 * N / ((m : ℝ) + 1) ^ 2 ≤
            8 * N * (1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
          push_cast
          rw [show 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) =
            1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) by field_simp; ring]
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
        linarith
  refine Real.tsum_le_of_sum_range_le hf0 fun m ↦ (key m).trans ?_
  have : 0 ≤ 8 * N * (1 / (max (N : ℝ) ((m : ℝ) + 1))) := by positivity
  have e : 8 * (N : ℝ) * (1 / N) = 8 := by field_simp
  nlinarith

/-- `−log(1 − e^{−t}) ≤ log(2/t)` for `0 < t ≤ 1`. -/
lemma n48_e_neg_log_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    -Real.log (1 - Real.exp (-t)) ≤ Real.log (2 / t) := by
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h1 := Real.add_one_le_exp t
  have h2 : Real.exp (-t) ≤ 1 - t / 2 := by nlinarith [Real.exp_pos (-t)]
  have h3 : t / 2 ≤ 1 - Real.exp (-t) := by linarith
  have h4 := Real.log_le_log (by positivity) h3
  rw [show 2 / t = (t / 2)⁻¹ by field_simp, Real.log_inv]
  linarith

/-! ### The comparison with the `Li₂` series -/

lemma n48_e_summable_Li2 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2) (V210.Li2 z) := by
  refine (Summable.of_norm_bounded V210.summable_inv_sq fun m ↦ ?_).hasSum
  rw [norm_div, norm_pow, norm_pow]
  have h : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
  rw [h]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

/-- **The core estimate** (Lemma P274 (a) for `p = 1`, Lemma P277 for `p = 2`): for `ζ` with
`ζ^{2ν} = 1`, `ν` the order of `ζ²`, `q = ζe^{−τ}`, `τ = t(1 + iσ)`, `0 < t ≤ ½`, `|σ| ≤ σ_max`:
`|−Σ_{k<M} log|1 + q^{2k+p}| − Re[(Li₂(ε_p) − Li₂(ε_p e^{−2νMτ}))/(2ν²τ)]| ≤ C·log(2/t)`,
`ε_p = (−1)^ν ζ^{pν}`. -/
theorem n48_e_core (ζ : ℂ) (ν p : ℕ) (hν : 0 < ν) (hζν : ζ ^ (2 * ν) = 1)
    (hdiv : ∀ r : ℕ, ζ ^ (2 * r) = 1 → ν ∣ r) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (σm : ℝ) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (M : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ σm →
      |-(∑ k ∈ range M, Real.log ‖1 + (ζ * cexp (-(t * (1 + σ * I)))) ^ (2 * k + p)‖) -
        ((V210.Li2 ((-1) ^ ν * ζ ^ (p * ν)) - V210.Li2 ((-1) ^ ν * ζ ^ (p * ν) *
          cexp (-(2 * ν * M * (t * (1 + σ * I)))))) / (2 * ν ^ 2 * (t * (1 + σ * I)))).re| ≤
        C * Real.log (2 / t) := by
  have hζ : ‖ζ‖ = 1 := by
    have h := congrArg norm hζν
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  obtain ⟨c₁, hc₁, hlb1⟩ := n48_e_lb_root ζ ν hν hζν hdiv σm
  obtain ⟨c₂, hc₂, hlb2⟩ := n48_e_lb_one σm
  set K := 1 / c₁ + 6 * Real.exp (1 / 4) + 1 / c₂ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * K + 8, fun t σ M ht ht2 hσ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτ
  have hτre : τ.re = t := by simp [hτ]
  have hτim : τ.im = t * σ := by simp [hτ]
  have hτn : t ≤ ‖τ‖ := hτre ▸ Complex.re_le_norm τ
  have hτn0 : 0 < ‖τ‖ := lt_of_lt_of_le ht hτn
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 hτn0
  set q := ζ * cexp (-τ) with hq
  set x := Real.exp (-t) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hqn : ‖q‖ = x := by rw [hq, norm_mul, hζ, one_mul, Complex.norm_exp, neg_re, hτre]
  have hexp : ∀ m : ℕ, cexp (-τ) ^ m = cexp (-((m : ℂ) * τ)) := fun m ↦ by
    rw [← Complex.exp_nat_mul]; ring_nf
  have hxpow : ∀ m : ℕ, x ^ m = Real.exp (-((m : ℝ) * t)) := fun m ↦ by
    rw [hx, ← Real.exp_nat_mul]; ring_nf
  -- the sector
  have hsec : ∀ j : ℕ, 0 < j → 0 < ((j : ℂ) * τ).re ∧
      |((j : ℂ) * τ).im| ≤ σm * ((j : ℂ) * τ).re := fun j hj ↦ by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, mul_im, add_zero, hτre,
      hτim]
    refine ⟨by positivity, ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos hj', abs_of_pos ht]
    have := mul_le_mul_of_nonneg_left hσ (by positivity : (0 : ℝ) ≤ j * t)
    linarith
  -- the logarithms
  set A : ℕ → ℂ := fun n ↦ ∑ k ∈ range M, (-(q ^ (2 * k + p))) ^ (n + 1) / ((n : ℂ) + 1)
  set L : ℂ := ∑ k ∈ range M, -Complex.log (1 - -(q ^ (2 * k + p)))
  have hqk : ∀ m : ℕ, 0 < m → ‖q ^ m‖ < 1 := fun m hm ↦ by
    rw [norm_pow, hqn]; exact pow_lt_one₀ hx0.le hx1 (by omega)
  have hA : HasSum A L := hasSum_sum fun k _ ↦
    Complex.hasSum_taylorSeries_neg_log' (by rw [norm_neg]; exact hqk _ (by omega))
  have hLre : L.re = -(∑ k ∈ range M, Real.log ‖1 + q ^ (2 * k + p)‖) := by
    simp only [L, Complex.re_sum, neg_re, Complex.log_re, sub_neg_eq_add, Finset.sum_neg_distrib]
  -- the `Li₂` side
  set ε : ℂ := (-1) ^ ν * ζ ^ (p * ν) with hε
  set E := cexp (-(2 * ν * M * τ)) with hE
  have hεn : ‖ε‖ = 1 := by rw [hε, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, hζ]; simp
  have hEn : ‖E‖ ≤ 1 := by
    rw [hE, Complex.norm_exp]
    apply Real.exp_le_one_iff.2
    have h : (2 * (ν : ℂ) * M * τ).re = 2 * ν * M * t := by simp [hτre]
    rw [neg_re, h]
    have : 0 ≤ 2 * (ν : ℝ) * M * t := mul_nonneg (by positivity) ht.le
    linarith
  set B : ℕ → ℂ := fun n ↦ if ν ∣ n + 1 then
    (-1) ^ (n + 1) / ((n : ℂ) + 1) * (1 - q ^ (2 * (n + 1) * M)) *
      (ζ ^ (p * (n + 1)) / (2 * ((n : ℂ) + 1) * τ)) else 0
  have hB : HasSum B ((V210.Li2 ε - V210.Li2 (ε * E)) / (2 * ν ^ 2 * τ)) := by
    have H := ((n48_e_summable_Li2 hεn.le).sub (n48_e_summable_Li2 (z := ε * E)
      (by rw [norm_mul, hεn, one_mul]; exact hEn))).div_const (2 * ν ^ 2 * τ)
    set g : ℕ → ℕ := fun m ↦ ν * (m + 1) - 1
    have hg1 : ∀ m, g m + 1 = ν * (m + 1) := fun m ↦ by
      simp only [g]; have : 1 ≤ ν * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have hg : Function.Injective g := fun a b h ↦ by
      have := hg1 a; rw [h, hg1 b] at this
      have := Nat.eq_of_mul_eq_mul_left hν this; omega
    have hz : ∀ n ∉ Set.range g, B n = 0 := fun n hn ↦ by
      simp only [B]
      split_ifs with h
      · exfalso; obtain ⟨d, hd⟩ := h
        have hd1 : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · rw [h0] at hd; omega
          · exact h0
        exact hn ⟨d - 1, by have := hg1 (d - 1); rw [Nat.sub_add_cancel hd1] at this; omega⟩
      · rfl
    refine (hg.hasSum_iff hz).1 ?_
    convert H using 1
    funext m
    simp only [Function.comp, B]
    have hdvd : ν ∣ g m + 1 := by rw [hg1]; exact dvd_mul_right _ _
    simp only [hdvd, ↓reduceIte]
    have hc : ((g m : ℕ) : ℂ) + 1 = (ν : ℂ) * ((m : ℂ) + 1) := by
      exact_mod_cast hg1 m
    rw [hc, hg1]
    have h1 : q ^ (2 * (ν * (m + 1)) * M) = E ^ (m + 1) := by
      rw [hq, mul_pow, hexp, show 2 * (ν * (m + 1)) * M = 2 * ν * ((m + 1) * M) by ring,
        pow_mul, hζν, one_pow, one_mul, hE, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have h2 : (-1 : ℂ) ^ (ν * (m + 1)) * ζ ^ (p * (ν * (m + 1))) = ε ^ (m + 1) := by
      rw [hε, mul_pow, ← pow_mul, ← pow_mul, show p * (ν * (m + 1)) = p * ν * (m + 1) by ring]
    rw [h1, mul_pow ε E, ← h2]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    field_simp
  -- the terms
  set f : ℕ → ℝ := fun n ↦
    if 1 / 4 ≤ ((n : ℝ) + 1) * ‖τ‖ then 1 / (((n : ℝ) + 1) ^ 2 * ‖τ‖) else 0
  set maj : ℕ → ℝ := fun n ↦ 2 * K * (x ^ (n + 1) / ((n : ℝ) + 1)) + f n
  have hterm : ∀ n, ‖A n - B n‖ ≤ maj n := by
    intro n
    set j := n + 1 with hj
    have hj0 : 0 < j := Nat.succ_pos n
    have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
    have hjc : ((n : ℂ) + 1) = (j : ℂ) := by rw [hj]; push_cast; ring
    have hjr' : ((n : ℝ) + 1) = (j : ℝ) := by rw [hj]; push_cast; ring
    set Q := q ^ (2 * j) with hQ
    have hQn : ‖Q‖ < 1 := hqk _ (by omega)
    have hQ1 : Q ≠ 1 := fun h ↦ by rw [h, norm_one] at hQn; exact lt_irrefl _ hQn
    have hAn : A n = (-1) ^ j / (j : ℂ) * (1 - q ^ (2 * j * M)) * (q ^ (p * j) / (1 - Q)) := by
      simp only [A]
      have hk : ∀ k ∈ range M, (-(q ^ (2 * k + p))) ^ (n + 1) / ((n : ℂ) + 1) =
          (-1) ^ j * q ^ (p * j) / (j : ℂ) * Q ^ k := fun k _ ↦ by
        rw [hjc, neg_pow, ← pow_mul, hQ, ← pow_mul, show (2 * k + p) * (n + 1) =
          p * j + 2 * j * k by rw [hj]; ring, pow_add]
        ring
      rw [Finset.sum_congr rfl hk, ← Finset.mul_sum, geom_sum_eq hQ1, hQ, ← pow_mul]
      have h1 : q ^ (2 * j) - 1 ≠ 0 := sub_ne_zero.2 (by rw [← hQ]; exact hQ1)
      have h2 : 1 - q ^ (2 * j) ≠ 0 := sub_ne_zero.2 (by rw [← hQ]; exact fun h ↦ hQ1 h.symm)
      field_simp
      ring
    set b : ℂ := q ^ (p * j) / (1 - Q) - if ν ∣ j then ζ ^ (p * j) / (2 * ((j : ℂ) * τ)) else 0
    have hAB : A n - B n = (-1) ^ j / (j : ℂ) * (1 - q ^ (2 * j * M)) * b := by
      rw [hAn]
      simp only [B, b, ← hj, hjc]
      split_ifs <;> ring
    -- the bound on `b`
    set w : ℂ := (j : ℂ) * τ with hw
    obtain ⟨hw0, hw2⟩ : 0 < w.re ∧ |w.im| ≤ σm * w.re := hsec j hj0
    have hwre : w.re = j * t := by simp [hw, hτre]
    have hwn : ‖w‖ = j * ‖τ‖ := by rw [hw, norm_mul, Complex.norm_natCast]
    have hqp : q ^ (p * j) = ζ ^ (p * j) * cexp (-((p : ℂ) * w)) := by
      rw [hq, mul_pow, hexp, hw]; push_cast; ring_nf
    have hQw : Q = ζ ^ (2 * j) * cexp (-2 * w) := by
      rw [hQ, hq, mul_pow, hexp, hw]; push_cast; ring_nf
    have hxj : Real.exp (-w.re) = x ^ j := by rw [hxpow, hwre]
    have hqpn : ‖q ^ (p * j)‖ ≤ x ^ j := by
      rw [norm_pow, hqn]
      exact pow_le_pow_of_le_one hx0.le hx1.le (by nlinarith)
    set ind : ℝ := if 1 / 4 ≤ (j : ℝ) * ‖τ‖ then 1 / (2 * (j * ‖τ‖)) else 0
    have hind0 : 0 ≤ ind := by simp only [ind]; split_ifs <;> positivity
    have hxj0 : 0 < x ^ j := pow_pos hx0 j
    have hb : ‖b‖ ≤ K * x ^ j + ind := by
      by_cases hdv : ν ∣ j
      · have hζ2 : ζ ^ (2 * j) = 1 := by
          obtain ⟨d, hd⟩ := hdv
          rw [hd, ← mul_assoc, pow_mul, hζν, one_pow]
        have hbg : b = ζ ^ (p * j) *
            (cexp (-((p : ℂ) * w)) / (1 - cexp (-2 * w)) - 1 / (2 * w)) := by
          simp only [b, hdv, ↓reduceIte]
          rw [hqp, hQw, hζ2, one_mul]; ring
        rw [hbg, norm_mul, norm_pow, hζ, one_pow, one_mul]
        rcases le_total ‖w‖ (1 / 4) with hws | hwl
        · have h6 := n48_e_kernel_small hp2 (w := w) (by
            intro h; rw [h, zero_re] at hw0; exact lt_irrefl _ hw0) hws
          have hre : w.re ≤ 1 / 4 := (Complex.re_le_norm w).trans hws
          have : 1 ≤ Real.exp (1 / 4) * x ^ j := by
            rw [← hxj, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
          have : 6 ≤ 6 * Real.exp (1 / 4) * x ^ j := by nlinarith
          have : 6 * Real.exp (1 / 4) * x ^ j ≤ K * x ^ j := by
            apply mul_le_mul_of_nonneg_right _ hxj0.le
            have : 0 ≤ 1 / c₁ := by positivity
            have : 0 ≤ 1 / c₂ := by positivity
            linarith
          linarith
        · have hlb := hlb2 w hw0 hw2 hwl
          have hD0 : 0 < ‖1 - cexp (-2 * w)‖ := lt_of_lt_of_le hc₂ hlb
          have hen : ‖cexp (-((p : ℂ) * w))‖ ≤ x ^ j := by
            rw [Complex.norm_exp, ← hxj]
            apply Real.exp_le_exp.2
            have : ((p : ℂ) * w).re = p * w.re := by simp
            rw [neg_re, this]
            have hp : (1 : ℝ) ≤ p := by exact_mod_cast hp1
            nlinarith
          have h1 : ‖cexp (-((p : ℂ) * w)) / (1 - cexp (-2 * w))‖ ≤ x ^ j / c₂ := by
            rw [norm_div]
            calc ‖cexp (-((p : ℂ) * w))‖ / ‖1 - cexp (-2 * w)‖ ≤ x ^ j / ‖1 - cexp (-2 * w)‖ :=
                  div_le_div_of_nonneg_right hen hD0.le
              _ ≤ x ^ j / c₂ := div_le_div_of_nonneg_left hxj0.le hc₂ hlb
          have h2 : ‖1 / (2 * w)‖ = ind := by
            have hc : 1 / 4 ≤ (j : ℝ) * ‖τ‖ := by rw [← hwn]; exact hwl
            simp only [ind, hc, ↓reduceIte]
            rw [norm_div, norm_one, norm_mul, hwn]; simp
          have h3 := norm_sub_le (cexp (-((p : ℂ) * w)) / (1 - cexp (-2 * w))) (1 / (2 * w))
          have : x ^ j / c₂ ≤ K * x ^ j := by
            rw [div_eq_mul_inv, mul_comm]
            apply mul_le_mul_of_nonneg_right _ hxj0.le
            have : 0 ≤ 1 / c₁ := by positivity
            have : 0 ≤ 6 * Real.exp (1 / 4) := by positivity
            rw [inv_eq_one_div]; linarith
          linarith
      · have hbq : b = q ^ (p * j) / (1 - Q) := by simp only [b, hdv, ↓reduceIte, sub_zero]
        have hlb := hlb1 j hdv w hw0 hw2
        rw [← hQw] at hlb
        have hD0 : 0 < ‖1 - Q‖ := lt_of_lt_of_le hc₁ hlb
        rw [hbq, norm_div]
        have : ‖q ^ (p * j)‖ / ‖1 - Q‖ ≤ x ^ j / c₁ :=
          (div_le_div_of_nonneg_right hqpn hD0.le).trans
            (div_le_div_of_nonneg_left hxj0.le hc₁ hlb)
        have : x ^ j / c₁ ≤ K * x ^ j := by
          rw [div_eq_mul_inv, mul_comm]
          apply mul_le_mul_of_nonneg_right _ hxj0.le
          have : 0 ≤ 1 / c₂ := by positivity
          have : 0 ≤ 6 * Real.exp (1 / 4) := by positivity
          rw [inv_eq_one_div]; linarith
        linarith
    -- assemble
    have hQM : ‖1 - q ^ (2 * j * M)‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) (q ^ (2 * j * M))
      have h2 : ‖q ^ (2 * j * M)‖ ≤ 1 := by
        rw [norm_pow, hqn]; exact pow_le_one₀ hx0.le hx1.le
      rw [norm_one] at this; linarith
    rw [hAB, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast]
    have hmaj : maj n = 2 / (j : ℝ) * (K * x ^ j + ind) := by
      simp only [maj, f, ind, hjr', ← hj]
      split_ifs
      · field_simp
      · field_simp; ring
    rw [hmaj]
    calc 1 / (j : ℝ) * ‖1 - q ^ (2 * j * M)‖ * ‖b‖ ≤ 1 / (j : ℝ) * 2 * (K * x ^ j + ind) := by
          gcongr
      _ = 2 / (j : ℝ) * (K * x ^ j + ind) := by ring
  -- the sums
  obtain ⟨hfs, hft⟩ := n48_e_ind_sum hτn0
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_pos hx0]; exact hx1)
  have hmajs : HasSum maj (2 * K * (-Real.log (1 - x)) + ∑' n, f n) :=
    (hlog.mul_left (2 * K)).add hfs.hasSum
  have hnorm := (hA.sub hB).norm_le_of_bounded hmajs hterm
  have hre := Complex.abs_re_le_norm (L - (V210.Li2 ε - V210.Li2 (ε * E)) / (2 * ν ^ 2 * τ))
  rw [sub_re, hLre] at hre
  have hl1 := n48_e_neg_log_le ht (by linarith)
  have hl2 : 1 ≤ Real.log (2 / t) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    rw [le_div_iff₀ ht]
    have := mul_le_mul_of_nonneg_left ht2 (Real.exp_pos 1).le
    linarith
  calc _ ≤ 2 * K * (-Real.log (1 - x)) + ∑' n, f n := hre.trans hnorm
    _ ≤ 2 * K * Real.log (2 / t) + 8 := by gcongr
    _ ≤ (2 * K + 8) * Real.log (2 / t) := by
      have e : (2 * K + 8) * Real.log (2 / t) = 2 * K * Real.log (2 / t) + 8 * Real.log (2 / t) :=
        by ring
      linarith


/-! ### The roots `e^{iπh/k}` -/

/-- The roots `ζ = e^{iπh/k}` (`h, k` coprime): `ζ` has finite order, `ν = k`, and
`(−1)^ν·ζ^ν = (−1)^{h+k}`. -/
lemma n48_e_root_hk (h : ℤ) (k : ℕ) (hk : 0 < k) (hc : IsCoprime h (k : ℤ)) :
    IsOfFinOrder (cexp (π * I * h / k)) ∧ orderOf (cexp (π * I * h / k) ^ 2) = k ∧
      (-1) ^ orderOf (cexp (π * I * h / k) ^ 2) * cexp (π * I * h / k) ^
        orderOf (cexp (π * I * h / k) ^ 2) = (-1 : ℂ) ^ (h + k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsq : cexp (π * I * h / k) ^ 2 = cexp (2 * π * I * (h / k)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime h k hk.ne' hc
  have hord : orderOf (cexp (π * I * h / k) ^ 2) = k := by rw [hsq]; exact hprim.eq_orderOf.symm
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨2 * k, by positivity, by
    rw [pow_mul, hsq, hprim.pow_eq_one]⟩, hord, ?_⟩
  rw [hord]
  have hzk : cexp (π * I * h / k) ^ k = (-1 : ℂ) ^ h := by
    rw [← Complex.exp_nat_mul, show (k : ℂ) * (π * I * h / k) = (h : ℂ) * (π * I) by
      field_simp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hzk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_comm]

/-- `(−1)^{h+k} = 1` for coprime `h, k` exactly when `h` and `k` are odd. -/
lemma n48_e_sign_hk (h : ℤ) (k : ℕ) (hc : IsCoprime h (k : ℤ)) :
    (-1 : ℂ) ^ (h + k) = 1 ↔ Odd h ∧ Odd k := by
  have hnb : ¬ (Even h ∧ Even (k : ℤ)) := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
    have hu := hc.isUnit_of_dvd' (x := 2) ⟨a, by omega⟩ ⟨b, by omega⟩
    rw [Int.isUnit_iff] at hu; omega
  rw [← Int.odd_natCast]
  rcases Int.even_or_odd (h + k) with he | ho
  · rw [he.neg_one_zpow, eq_self_iff_true, true_iff]
    rw [Int.even_add] at he
    by_contra hn
    rw [not_and_or, Int.not_odd_iff_even, Int.not_odd_iff_even] at hn
    rcases hn with h1 | h1 <;> exact hnb ⟨by tauto, by tauto⟩
  · rw [ho.neg_one_zpow]
    constructor
    · intro h1; norm_num at h1
    · rintro ⟨h1, h2⟩
      exact absurd (h1.add_odd h2) (Int.not_even_iff_odd.2 ho)

/-- The order of `ζ = e^{iπh/k}` (`h, k` coprime) is `2k` for odd `h` and `k` for even `h`
(then `k` is odd). -/
lemma n48_e_order_hk (h : ℤ) (k : ℕ) (hk : 0 < k) (hc : IsCoprime h (k : ℤ)) :
    (Odd h → orderOf (cexp (π * I * h / k)) = 2 * k) ∧
    (Even h → orderOf (cexp (π * I * h / k)) = k ∧ Odd k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨m, hm⟩ := ho
    have h2 : IsCoprime h 2 := ⟨1, -m, by rw [hm]; ring⟩
    have hc2 : IsCoprime h ((2 * k : ℕ) : ℤ) := by push_cast; exact h2.mul_right hc
    have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime h (2 * k) (by omega) hc2
    rw [show cexp (π * I * h / k) = cexp (2 * π * I * (h / ((2 * k : ℕ) : ℂ))) by
      congr 1; push_cast; field_simp]
    exact hprim.eq_orderOf.symm
  · obtain ⟨m, hm⟩ := he
    have hcm : IsCoprime m (k : ℤ) := by
      rw [hm, show m + m = 2 * m by ring] at hc; exact hc.of_mul_left_right
    have hprim := Complex.isPrimitiveRoot_exp_of_isCoprime m k hk.ne' hcm
    refine ⟨?_, ?_⟩
    · rw [show cexp (π * I * h / k) = cexp (2 * π * I * (m / k)) by
        congr 1; rw [hm]; push_cast; field_simp; ring]
      exact hprim.eq_orderOf.symm
    · rcases Nat.even_or_odd k with ⟨r, hr⟩ | hko
      · exfalso
        have hu := hc.isUnit_of_dvd' (x := 2) ⟨m, by omega⟩ ⟨r, by rw [hr]; push_cast; ring⟩
        rw [Int.isUnit_iff] at hu; omega
      · exact hko

/-- `(−1)^k = 1` exactly when `k` is even. -/
lemma n48_e_sign_k (k : ℕ) : (-1 : ℂ) ^ k = 1 ↔ Even k :=
  neg_one_pow_eq_one_iff_even (by norm_num)

/-- `ε = (−1)^{h+k} = 1` iff the order of `ζ = e^{iπh/k}` is `2` modulo `4`. -/
lemma n48_e_sign_order_hk (h : ℤ) (k : ℕ) (hk : 0 < k) (hc : IsCoprime h (k : ℤ)) :
    ((-1 : ℂ) ^ (h + k) = 1 ↔ orderOf (cexp (π * I * h / k)) % 4 = 2) := by
  rw [n48_e_sign_hk h k hc]
  obtain ⟨hodd, hev⟩ := n48_e_order_hk h k hk hc
  rcases Int.even_or_odd h with he | ho
  · obtain ⟨h1, h2⟩ := hev he
    rw [h1]
    obtain ⟨r, hr⟩ := h2
    exact ⟨fun ⟨h3, _⟩ ↦ absurd he (Int.not_even_iff_odd.2 h3), fun h4 ↦ by omega⟩
  · rw [hodd ho]
    constructor
    · rintro ⟨-, ⟨r, hr⟩⟩; omega
    · intro h4; exact ⟨ho, Nat.odd_iff.2 (by omega)⟩

/-- `ε′ = (−1)^k = 1` iff the order of `ζ = e^{iπh/k}` is divisible by `4`. -/
lemma n48_e_sign_order_k (h : ℤ) (k : ℕ) (hk : 0 < k) (hc : IsCoprime h (k : ℤ)) :
    ((-1 : ℂ) ^ k = 1 ↔ 4 ∣ orderOf (cexp (π * I * h / k))) := by
  rw [n48_e_sign_k]
  obtain ⟨hodd, hev⟩ := n48_e_order_hk h k hk hc
  rcases Int.even_or_odd h with he | ho
  · obtain ⟨h1, ⟨r, hr⟩⟩ := hev he
    rw [h1]
    constructor
    · rintro ⟨s, hs⟩; omega
    · rintro ⟨s, hs⟩; omega
  · rw [hodd ho]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, by omega⟩
    · rintro ⟨s, hs⟩; exact ⟨s, by omega⟩

/-! ### The statements -/

lemma n48_e_ord (ζ : ℂ) (hζ : IsOfFinOrder ζ) :
    0 < orderOf (ζ ^ 2) ∧ ζ ^ (2 * orderOf (ζ ^ 2)) = 1 ∧
      ∀ r : ℕ, ζ ^ (2 * r) = 1 → orderOf (ζ ^ 2) ∣ r :=
  ⟨hζ.pow.orderOf_pos, by rw [pow_mul, pow_orderOf_eq_one],
    fun r h ↦ orderOf_dvd_of_pow_eq_one (by rw [← pow_mul]; exact h)⟩

lemma n48_e_sum_Icc (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, f k = ∑ k ∈ range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma n48_e_Li2_neg_one : V210.Li2 (-1) = -((π : ℂ) ^ 2 / 12) := by
  rw [← Complex.exp_pi_mul_I, show (π : ℂ) * I = ((π : ℝ) : ℂ) * I from rfl, V189.Li2_exp,
    V189.Cl2_pi, V189.Cc2_eq Real.pi_pos.le (by linarith [Real.pi_pos])]
  push_cast; ring

/-- **Lemma P274 (a)** of v220: for a root of unity `ζ`, `ν` the order of `ζ²` and
`ε = (−1)^ν·ζ^ν`: `ε = ±1`, and there is `C` with
`|−Σ_{k=0}^{M−1} log|1 + q^{2k+1}| − Re{[Li₂(ε) − Li₂(ε·e^{−2νMτ})]/(2ν²τ)}| ≤ C·log(2/t)` for
`q = ζe^{−τ}`, `τ = t(1 + iσ)`, `0 < t ≤ ½`, `|σ| ≤ σ_max` and all `M ≥ 0`.

[formalises: v220 Lemma P274 (a)]

Scope: "root of unity" is `IsOfFinOrder ζ` in `ℂ`, `ν = orderOf (ζ²)`; `Li₂` is the series
`V210.Li2` (the arguments have modulus `≤ 1`); `σ_max` is any real number (the text has
`σ_max > 0`; for `σ_max < 0` the statement is empty). The remark of the text on
`ζ = e^{iπh/k}` (`ν = k`, `ε = (−1)^{h+k}`) is in the whole theorem `n48_eP274`. -/
theorem n48_eP274_a (ζ : ℂ) (hζ : IsOfFinOrder ζ) (σm : ℝ) :
    ((-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2) = 1 ∨
      (-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2) = -1) ∧
    ∃ C : ℝ, ∀ (t σ : ℝ) (M : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ σm →
      |-(∑ k ∈ range M, Real.log ‖1 + (ζ * cexp (-(t * (1 + σ * I)))) ^ (2 * k + 1)‖) -
        ((V210.Li2 ((-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2)) -
          V210.Li2 ((-1) ^ orderOf (ζ ^ 2) * ζ ^ orderOf (ζ ^ 2) *
            cexp (-(2 * orderOf (ζ ^ 2) * M * (t * (1 + σ * I)))))) /
          (2 * orderOf (ζ ^ 2) ^ 2 * (t * (1 + σ * I)))).re| ≤ C * Real.log (2 / t) := by
  obtain ⟨h0, h1, h2⟩ := n48_e_ord ζ hζ
  refine ⟨mul_self_eq_one_iff.1 ?_, ?_⟩
  · rw [← sq, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, pow_mul (-1 : ℂ) 2, neg_one_sq,
      one_pow, one_mul, h1]
  · obtain ⟨C, hC⟩ := n48_e_core ζ (orderOf (ζ ^ 2)) 1 h0 h1 h2 le_rfl (by norm_num) σm
    simp only [one_mul] at hC
    exact ⟨C, hC⟩

/-- The estimate of Lemma P277 of v221 (see `n48_eP277`). -/
theorem n48_e_P277_main (ζ : ℂ) (hζ : IsOfFinOrder ζ) (σm : ℝ) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (M : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ σm →
      |-(∑ k ∈ Finset.Icc 1 M, Real.log ‖1 + (ζ * cexp (-(t * (1 + σ * I)))) ^ (2 * k)‖) -
        ((V210.Li2 ((-1) ^ orderOf (ζ ^ 2)) - V210.Li2 ((-1) ^ orderOf (ζ ^ 2) *
            cexp (-(2 * orderOf (ζ ^ 2) * M * (t * (1 + σ * I)))))) /
          (2 * orderOf (ζ ^ 2) ^ 2 * (t * (1 + σ * I)))).re| ≤ C * Real.log (2 / t) := by
  obtain ⟨h0, h1, h2⟩ := n48_e_ord ζ hζ
  obtain ⟨C, hC⟩ := n48_e_core ζ (orderOf (ζ ^ 2)) 2 h0 h1 h2 (by norm_num) le_rfl σm
  refine ⟨C, fun t σ M ht ht2 hσ ↦ ?_⟩
  have := hC t σ M ht ht2 hσ
  rw [h1, mul_one] at this
  rw [n48_e_sum_Icc (fun k ↦ Real.log ‖1 + (ζ * cexp (-(t * (1 + σ * I)))) ^ (2 * k)‖)]
  simpa only [show ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 from fun k ↦ by ring] using this

/-- **Lemma P277** of v221: for a root of unity `ζ`, `ν` the order of `ζ²` and `ε′ = (−1)^ν`,
there is `C` with
`|−Σ_{k=1}^{M} log|1 + q^{2k}| − Re{[Li₂(ε′) − Li₂(ε′·e^{−2νMτ})]/(2ν²τ)}| ≤ C·log(2/t)` for
`q = ζe^{−τ}`, `τ = t(1 + iσ)`, `0 < t ≤ ½`, `|σ| ≤ σ_max` and all `M ≥ 0`; for
`ζ = e^{iπh/k}` with coprime `h, k`: `ν = k`, and `ε′ = 1` exactly when `k` is even, that is
when the order of `ζ` is divisible by `4`.

[formalises: v221 Lemma P277]

Scope: "root of unity" is `IsOfFinOrder ζ` in `ℂ`, `ν = orderOf (ζ²)`; `Li₂` is the series
`V210.Li2`; `σ_max` is any real number; the sum `Σ_{k=1}^M` is over `Finset.Icc 1 M`. In the
remark `h ∈ ℤ`, `k ≥ 1`, `IsCoprime h k`. The sentence "for `ζ = 1` this is Lemma P274 (b)"
is `n48_eP274_b`. -/
theorem n48_eP277 :
    (∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (σm : ℝ), type_of% (n48_e_P277_main ζ hζ σm)) ∧
    (∀ (h : ℤ) (k : ℕ), 0 < k → IsCoprime h (k : ℤ) →
      orderOf (cexp (π * I * h / k) ^ 2) = k ∧
      ((-1 : ℂ) ^ orderOf (cexp (π * I * h / k) ^ 2) = 1 ↔ Even k) ∧
      ((-1 : ℂ) ^ orderOf (cexp (π * I * h / k) ^ 2) = 1 ↔ 4 ∣ orderOf (cexp (π * I * h / k)))) :=
  ⟨n48_e_P277_main, fun h k hk hc ↦ ⟨(n48_e_root_hk h k hk hc).2.1, by
    rw [(n48_e_root_hk h k hk hc).2.1]; exact n48_e_sign_k k, by
    rw [(n48_e_root_hk h k hk hc).2.1]; exact n48_e_sign_order_k h k hk hc⟩⟩

/-- **Lemma P274 (b)** of v220: for `ζ = 1`, i.e. `q = e^{−τ}`, there is `C` with
`|−Σ_{k=1}^{M} log|1 + q^{2k}| − Re{[−π²/12 − Li₂(−e^{−2Mτ})]/(2τ)}| ≤ C·log(2/t)`.

[formalises: v220 Lemma P274 (b)]

Scope: `Li₂` the series `V210.Li2`, `σ_max` any real number; the case `ζ = 1` (`ν = 1`,
`ε′ = −1`) of the proof of `n48_e_P277_main`, with `Li₂(−1) = −π²/12`. -/
theorem n48_eP274_b (σm : ℝ) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (M : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ σm →
      |-(∑ k ∈ Finset.Icc 1 M, Real.log ‖1 + cexp (-(t * (1 + σ * I))) ^ (2 * k)‖) -
        ((-((π : ℂ) ^ 2 / 12) - V210.Li2 (-cexp (-(2 * M * (t * (1 + σ * I)))))) /
          (2 * (t * (1 + σ * I)))).re| ≤ C * Real.log (2 / t) := by
  obtain ⟨C, hC⟩ := n48_e_core 1 1 2 one_pos (by simp) (fun r _ ↦ one_dvd r) (by norm_num)
    le_rfl σm
  refine ⟨C, fun t σ M ht ht2 hσ ↦ ?_⟩
  have := hC t σ M ht ht2 hσ
  simp only [one_pow, mul_one, one_mul, pow_one, Nat.cast_one, neg_one_mul,
    n48_e_Li2_neg_one] at this
  rw [n48_e_sum_Icc (fun k ↦ Real.log ‖1 + cexp (-(t * (1 + σ * I))) ^ (2 * k)‖)]
  simpa only [show ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 from fun k ↦ by ring] using this

/-- **Lemma P274** of v220, whole: parts (a) and (b).

[formalises: v220 Lemma P274]

Scope: the conjunction of `n48_eP274_a` (for every root of unity `ζ`) and `n48_eP274_b`, see
their scope lines, and the remark of the statement for `ζ = e^{iπh/k}` (`h ∈ ℤ`, `k ≥ 1`,
`IsCoprime h k`): `ζ` is a root of unity, `ν = k`, `ε = (−1)^{h+k}` (a `zpow`), and `ε = 1` iff
`h` and `k` are odd iff `orderOf ζ ≡ 2 (mod 4)`. -/
theorem n48_eP274 :
    (∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (σm : ℝ), type_of% (n48_eP274_a ζ hζ σm)) ∧
    (∀ σm : ℝ, type_of% (n48_eP274_b σm)) ∧
    (∀ (h : ℤ) (k : ℕ), 0 < k → IsCoprime h (k : ℤ) →
      IsOfFinOrder (cexp (π * I * h / k)) ∧ orderOf (cexp (π * I * h / k) ^ 2) = k ∧
      (-1) ^ orderOf (cexp (π * I * h / k) ^ 2) * cexp (π * I * h / k) ^
        orderOf (cexp (π * I * h / k) ^ 2) = (-1 : ℂ) ^ (h + k) ∧
      ((-1 : ℂ) ^ (h + k) = 1 ↔ Odd h ∧ Odd k) ∧
      ((-1 : ℂ) ^ (h + k) = 1 ↔ orderOf (cexp (π * I * h / k)) % 4 = 2)) :=
  ⟨n48_eP274_a, n48_eP274_b, fun h k hk hc ↦
    ⟨(n48_e_root_hk h k hk hc).1, (n48_e_root_hk h k hk hc).2.1, (n48_e_root_hk h k hk hc).2.2,
      n48_e_sign_hk h k hc, n48_e_sign_order_hk h k hk hc⟩⟩

end MockTheta.N48
