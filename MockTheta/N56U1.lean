module

public import MockTheta.N51GrowHeight
public import MockTheta.N51GrowTaylor
public import MockTheta.N53L1
import Mathlib.Tactic

/-!
# v22 Theorem 13 (a) uniformly in `a`: the constants of (L1) and of the Taylor bound

Notation of v22 §1–§2 (`N51GrowDefs`): `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W > 0`,
`r₀ = log|W|`, `η₀ = arg W ∈ (0, π)`, `V = n51_gV a` (`V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)`),
the contour `γ = n51_gGam r₀ η₀` of v22 §2.

The fixed-`a` proofs (`N51.n51_gh_C4`, `N51.n51_grow_L1`, `N51.n51_g_taylor`) give constants
that are not stated explicitly; here they are redone with explicit constants, which are then
bounded on `[a₁, a₂] ⊂ (0, 1)` (the reading of v22 §2 in v258 Lemma P351 (2)):

* `n56_u_C4`: `Im V(r₀ + iη) − Im V(w₀) ≥ (k/2)(η − η₀)²` on `[0, π]` for every
  `0 < k ≤ |W|/(1 + |W|)²·2·min(η₀, π − η₀)/π²` (the proof of `N51.n51_gh_C4`);
* `n56_u_L1`: (L1) along `γ` with any `0 < c` below five explicit quantities built from such a
  `k` (the proof of `N51.n51_grow_L1`);
* `n56_u_taylor`: the Taylor bound along `C₄` with the bound `B` of `V` on a disc as a
  hypothesis (the proof of `N51.n51_g_taylor`), and `n56_u_Bunif`: such a `B` uniform on
  `[a₁, a₂]`;
* `n56_u_min_arg`, `n56_u_k_low`: the elementary lower bounds used for uniformity.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N56

open MockTheta.V189 MockTheta.N46 MockTheta.N47 MockTheta.N49 MockTheta.N51 MockTheta.N53
  QSeries.Analytic

section W

variable {a : ℝ} {W : ℂ}

/-- **`C₄` with an explicit constant**: for `0 < k ≤ |W|/(1 + |W|)²·2·min(η₀, π − η₀)/π²`,
`Im V(r₀ + iη) − Im V(w₀) ≥ (k/2)(η − η₀)²` for `0 ≤ η ≤ π` (proof of `N51.n51_gh_C4`). -/
theorem n56_u_C4 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) {k : ℝ}
    (hkle : k ≤ ‖W‖ / (1 + ‖W‖) ^ 2 * (2 * min (arg W) (π - arg W) / π ^ 2)) :
    ∀ η ∈ Icc 0 π, k / 2 * (η - arg W) ^ 2 ≤ (n51_gV a ((Real.log ‖W‖ : ℂ) + η * I)).im -
        (n51_gV a (Complex.log W)).im := by
  set r₀ := Real.log ‖W‖ with hr₀
  set η₀ := arg W with hη₀
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hpi := Real.pi_pos
  set ρ := Real.exp r₀ with hρ
  have hρW : ρ = ‖W‖ := Real.exp_log (norm_pos_iff.2 (n51_gW_ne hWi))
  have hρ0 : 0 < ρ := Real.exp_pos _
  set B : ℝ → ℝ := fun η ↦ 1 + 2 * ρ * Real.cos η + ρ ^ 2 with hB
  set φ : ℝ → ℝ := fun σ ↦ (n51_gV a ((r₀ : ℂ) + σ * I)).im with hφ
  set g : ℝ → ℝ := fun η ↦ -r₀ - Real.log (B η) / 2 with hg
  have hg0 : g η₀ = 0 := by
    have h := (n51_gcrit_re_im ha0 ha1 hW hWi).2
    have hB0 : B η₀ = ‖1 + W‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.exp_log (n51_gW_ne hWi), n51_gh_log_W,
        n51_gh_normSq]
    have : Real.log (B η₀) = 2 * Real.log ‖1 + W‖ := by rw [hB0, Real.log_pow]; norm_num
    simp only [g, this]; linarith
  have hBpos : ∀ η, 0 ≤ η → η < π → 0 < B η := fun η h0 h1 ↦
    n51_gh_B_pos r₀ (by rw [abs_lt]; constructor <;> linarith)
  have hBM : ∀ η, B η ≤ (1 + ρ) ^ 2 := fun η ↦ by
    simp only [B]; nlinarith [Real.cos_le_one η]
  set κ := 2 * min η₀ (π - η₀) / π ^ 2 with hκ
  have hκ0 : 0 < κ := by
    have : 0 < min η₀ (π - η₀) := lt_min hη0 (by linarith)
    positivity
  set k' := ρ / (1 + ρ) ^ 2 * κ with hk'
  have hkk' : k ≤ k' := by simp only [k', hρW]; exact hkle
  have hgk : ∀ η, 0 ≤ η → η < π → k * (η - η₀) ^ 2 ≤ g η * (η - η₀) := by
    intro η h0 h1
    have hq := n51_gh_cos_quad hη0.le hη1.le h0 h1.le
    have hAB : B η₀ - B η = 2 * ρ * (Real.cos η₀ - Real.cos η) := by simp only [B]; ring
    have hsq : 0 ≤ κ * (η - η₀) ^ 2 := by positivity
    have hl := n51_gh_log_diff (hBpos η₀ hη0.le hη1) (hBpos η h0 h1) (hBM η₀) (hBM η)
      (t := η - η₀) (by rw [hAB]; nlinarith)
    have hge : g η = (Real.log (B η₀) - Real.log (B η)) / 2 := by
      have : g η = g η - g η₀ := by rw [hg0, sub_zero]
      rw [this]; simp only [g]; ring
    rw [hge, hAB] at *
    have hM : 0 < (1 + ρ) ^ 2 := by positivity
    have e : 2 * ρ * (Real.cos η₀ - Real.cos η) / (1 + ρ) ^ 2 * (η - η₀) =
        2 * (ρ / (1 + ρ) ^ 2) * ((Real.cos η₀ - Real.cos η) * (η - η₀)) := by
      field_simp
    rw [e] at hl
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * (ρ / (1 + ρ) ^ 2))
    have h2 : k * (η - η₀) ^ 2 ≤ k' * (η - η₀) ^ 2 :=
      mul_le_mul_of_nonneg_right hkk' (sq_nonneg _)
    simp only [k'] at h2
    nlinarith
  have hd : ∀ x, 0 ≤ x → x < π → HasDerivAt φ (g x) x := fun x h0 h1 ↦
    n51_gh_phi_deriv a r₀ (by rw [abs_lt]; constructor <;> linarith)
  intro η hη
  change k / 2 * (η - η₀) ^ 2 ≤ φ η - φ η₀
  rcases le_total η₀ η with h | h
  · refine n51_gh_quad_right (g := g) (x₁ := π) ?_ (fun x hx ↦ hd x (by linarith [hx.1])
      hx.2) (fun x hx ↦ ?_) ⟨h, hη.2⟩
    · intro x hx
      rcases hx.2.lt_or_eq with hx2 | hx2
      · exact (hd x (by linarith [hx.1]) hx2).continuousAt.continuousWithinAt
      · subst hx2
        exact (n51_gh_phi_cont_pi a r₀).mono fun y hy ↦ hy.2
    · have h1 := hgk x (by linarith [hx.1]) hx.2
      have h2 : 0 < x - η₀ := by linarith [hx.1]
      nlinarith
  · refine n51_gh_quad_left (g := g) (x₁ := 0) ?_ (fun x hx ↦ hd x hx.1.le (by linarith [hx.2]))
      (fun x hx ↦ ?_) ⟨hη.1, h⟩
    · intro x hx
      exact (hd x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · have h1 := hgk x hx.1.le (by linarith [hx.2])
      have h2 : x - η₀ < 0 := by linarith [hx.2]
      nlinarith

/-- **(L1) along `γ` with explicit constants**: given the `C₄` bound with some `k > 0`, every
`0 < c` with `c ≤ k/2`, `c ≤ (k/2)·η₀`, `c ≤ 2π(1 − a)`, `c ≤ 2πa` and
`c ≤ (k/2)·min(η₀, π − η₀)²/(2π + 2)` satisfies
`Im V(γ(s)) − Im V(w₀) ≥ c·min(s², |s|)` (proof of `N51.n51_grow_L1`). -/
theorem n56_u_L1 (ha0 : 0 < a) (ha1 : a < 1) (hWi : 0 < W.im) {k c : ℝ} (hk : 0 < k)
    (hC4 : ∀ η ∈ Icc 0 π, k / 2 * (η - arg W) ^ 2 ≤
      (n51_gV a ((Real.log ‖W‖ : ℂ) + η * I)).im - (n51_gV a (Complex.log W)).im)
    (hc0 : 0 < c) (hc_k : c ≤ k / 2) (hc_kη : c ≤ k / 2 * arg W) (hc_es : c ≤ 2 * π * (1 - a))
    (hc_a : c ≤ 2 * π * a)
    (hc_m : c ≤ k / 2 * min (arg W) (π - arg W) ^ 2 / (2 * π + 2)) :
    ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_gV a (n51_gGam (Real.log ‖W‖) (arg W) s) - n51_gV a (Complex.log W)).im := by
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hpi := Real.pi_pos
  set r₀ := Real.log ‖W‖ with hr₀
  set η₀ := arg W with hη₀
  set H0 := (n51_gV a (Complex.log W)).im with hH0
  set es := 2 * π * (1 - a) with hes
  set μ := min η₀ (π - η₀) with hμ
  have hμ0 : 0 < μ := lt_min hη0 (by linarith)
  set c₁ := (n51_gV a (π * I + (r₀ : ℂ))).im with hc₁
  have hc1 : k / 2 * (π - η₀) ^ 2 ≤ c₁ - H0 := by
    have := hC4 π ⟨hpi.le, le_rfl⟩
    rwa [add_comm] at this
  have hC5 : k / 2 * η₀ ^ 2 ≤ es * r₀ - H0 := by
    have := hC4 0 ⟨le_rfl, hpi.le⟩
    rw [ofReal_zero, zero_mul, add_zero, n51_gh_imV_real] at this
    simpa using this
  have hμa : μ ^ 2 ≤ η₀ ^ 2 := by
    have := min_le_left η₀ (π - η₀); nlinarith
  have hμb : μ ^ 2 ≤ (π - η₀) ^ 2 := by
    have := min_le_right η₀ (π - η₀); nlinarith
  -- `−Im V(w₀) ≥ (k/2)μ²`
  have hH0μ : k / 2 * μ ^ 2 ≤ -H0 := by
    have hk2 : 0 ≤ k / 2 := by positivity
    rcases le_or_gt r₀ 0 with hr | hr
    · have hes0 : 0 ≤ es := by simp only [es]; nlinarith
      have : es * r₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hes0 hr
      have := mul_le_mul_of_nonneg_left hμa hk2
      linarith
    · have hc1' : c₁ = -(2 * π * a * r₀) := by
        rw [hc₁]; exact n51_gh_imV_pi_pos a hr
      have : 0 < 2 * π * a * r₀ := by positivity
      have := mul_le_mul_of_nonneg_left hμb hk2
      linarith
  set m₃ := k / 2 * μ ^ 2 with hm₃
  have hm₃a : m₃ ≤ -H0 := hH0μ
  have hm₃b : m₃ ≤ k / 2 * (π - η₀) ^ 2 := by simp only [m₃]; nlinarith
  have hc_m' : c ≤ m₃ / (2 * π + 2) := by simpa [m₃] using hc_m
  intro s
  have hmin0 : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg _) (abs_nonneg _)
  have hmin_abs : min (s ^ 2) |s| ≤ |s| := min_le_right _ _
  have hmin_sq : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
  have hcm : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * π + 1 → c * t ≤ m₃ := by
    intro t ht0 ht1
    calc c * t ≤ m₃ / (2 * π + 2) * (2 * π + 1) := mul_le_mul hc_m' ht1 ht0 (by
          simp only [m₃]; positivity)
      _ ≤ m₃ := by
        have : 0 ≤ m₃ := by simp only [m₃]; positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hbd : |s| ≤ 2 * π + 1 → c * min (s ^ 2) |s| ≤ m₃ := fun h ↦
    (mul_le_mul_of_nonneg_left hmin_abs hc0.le).trans (hcm _ (abs_nonneg _) h)
  clear hc_m hc_m' hH0μ hμa hμb
  rw [sub_im, ← hH0]
  unfold n51_gGam
  split_ifs with h1 h2 h3 h4
  · -- `C₁`
    rw [n51_gh_imV_top]
    have hs : |s| = -s := abs_of_neg (by linarith)
    have e1 := hcm (-(η₀ - 2 * π - 1)) (by linarith) (by linarith)
    have e2 := mul_le_mul_of_nonneg_right hc_a (by linarith : 0 ≤ η₀ - 2 * π - 1 - s)
    have e3 : c * min (s ^ 2) |s| ≤ c * -s :=
      (mul_le_mul_of_nonneg_left hmin_abs hc0.le).trans_eq (by rw [hs])
    nlinarith
  · -- `C₂`
    push Not at h1
    rw [n51_gh_imV_axis a (by linarith) (by linarith)]
    have := (Cl2_Icc (x := η₀ - 1 - s - π) (by linarith) (by linarith)).1
    have := hbd (by rw [abs_le]; constructor <;> linarith)
    linarith
  · -- `C₃`
    push Not at h2
    rw [n51_gh_imV_pi_lin a r₀ (by linarith)]
    have := hbd (by rw [abs_le]; constructor <;> linarith)
    rcases le_total 0 c₁ with hc | hc
    · have : 0 ≤ (s - (η₀ - π - 1)) * c₁ := mul_nonneg (by linarith) hc
      linarith
    · have : c₁ ≤ (s - (η₀ - π - 1)) * c₁ := by nlinarith
      linarith
  · -- `C₄`
    push Not at h3
    have h := hC4 (η₀ - s) ⟨by linarith, by linarith⟩
    rw [show η₀ - s - η₀ = -s by ring, neg_sq] at h
    have := mul_le_mul hc_k hmin_sq hmin0 (by positivity)
    linarith
  · -- `C₅`
    push Not at h4
    rw [← ofReal_add, n51_gh_imV_real]
    have hs : |s| = s := abs_of_pos (hη0.trans h4)
    have e1 : c * min (s ^ 2) |s| ≤ c * s :=
      (mul_le_mul_of_nonneg_left hmin_abs hc0.le).trans_eq (by rw [hs])
    have e2 := mul_le_mul_of_nonneg_right hc_es (sub_nonneg.2 h4.le)
    have e3 := mul_le_mul_of_nonneg_right hc_kη hη0.le
    have e5 : 2 * π * (1 - a) * (r₀ + (s - η₀)) = es * (s - η₀) + es * r₀ := by rw [hes]; ring
    rw [e5]
    have e6 : c * s = c * (s - η₀) + c * η₀ := by ring
    have e7 : k / 2 * arg W * η₀ = k / 2 * η₀ ^ 2 := by rw [← hη₀]; ring
    linarith

/-- **Taylor at `w₀` along `C₄` with explicit constants**: if `|V(w₀ + z)| ≤ B` for `|z| ≤ R`,
`0 < R ≤ (π − η₀)/2`, then with `A₂ = (1 + 2W)/(1 + W)` there is `A₃`,
`|A₃| ≤ (2|B|/R⁴·(R/2)⁴ + 2|B| + |A₂|/2·(R/2)²)/(R/2)³`, with
`|V(w₀ − is) − V(w₀) − A₂s²/2 − A₃s³| ≤ 2|B|/R⁴·s⁴` for `|s| ≤ R/2`. -/
theorem n56_u_taylor (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) {R B : ℝ} (hR : 0 < R) (hRW : R ≤ (π - arg W) / 2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖n51_gV a (Complex.log W + z)‖ ≤ B) :
    ∃ A3 : ℂ, ‖A3‖ ≤ (2 * |B| / R ^ 4 * (R / 2) ^ 4 + 2 * |B| +
        ‖(1 + 2 * W) / (1 + W)‖ / 2 * (R / 2) ^ 2) / (R / 2) ^ 3 ∧
      ∀ s : ℝ, |s| ≤ R / 2 →
      ‖n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
        ((1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ 2 * |B| / R ^ 4 * s ^ 4 := by
  have hA := n51_gW_arg hWi
  set f : ℂ → ℂ := fun z ↦ n51_gV a (Complex.log W + z) with hf
  have hstrip : ∀ z ∈ closedBall (0 : ℂ) R, |(Complex.log W + z).im| < π := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_im_le_norm z
    rw [abs_le] at h1
    rw [add_im, log_im, abs_lt]; constructor <;> linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R,
      HasDerivAt f (n51_gV1 a (Complex.log W + z)) z := fun z hz ↦ by
    have := (n51_gV_hasDeriv a (hstrip z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n51_gV1 a (Complex.log W + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, n51_gV1_w0 ha0 ha1 hW hWi]
  have hD2 : iteratedDeriv 2 f 0 = -(1 + 2 * W) / (1 + W) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n51_gV1_hasDeriv a (hstrip 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      (Complex.log W))
    rw [mul_one] at this
    rw [show (fun z ↦ n51_gV1 a (Complex.log W + z)) = n51_gV1 a ∘ HAdd.hAdd (Complex.log W)
      from rfl, this.deriv]
    simp only [add_zero, Complex.exp_log (n51_gW_ne hWi)]
    have := n51_gW_one_ne hWi
    field_simp; ring
  set A3 := iteratedDeriv 3 f 0 / 6 * I
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hT : ∀ s : ℝ, |s| ≤ R / 2 →
      ‖n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
        A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ 2 * |B| / R ^ 4 * s ^ 4 := by
    intro s hs
    have hz : ‖-I * (s : ℂ)‖ ≤ R / 2 := by
      rwa [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hT := norm_sub_taylor_le_of_sphere hR hdiff
      (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
      zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
      add_zero] at hT
    have e : f (-I * s) - (f 0 + -(1 + 2 * W) / (1 + W) / ((Nat.succ 1 * 1 : ℕ) : ℂ) *
        (-I * s) ^ 2 + iteratedDeriv 3 f 0 / ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) *
        (-I * s) ^ 3) =
        n51_gV a (Complex.log W - I * s) - n51_gV a (Complex.log W) -
          A2 / 2 * s ^ 2 - A3 * s ^ 3 := by
      simp only [hf, add_zero, A2, A3]
      rw [show Complex.log W + -I * s = Complex.log W - I * s by ring]
      push_cast
      ring_nf
      rw [I_sq, I_pow_three]
      ring
    rw [e] at hT
    refine hT.trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_pow, show |s| ^ 4 = s ^ 4 by rw [pow_abs]; exact abs_of_nonneg (by positivity)]
    have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
    have hR4 : 0 < R ^ 4 := by positivity
    rw [mul_div_assoc', div_mul_eq_mul_div]
    gcongr
  refine ⟨A3, ?_, hT⟩
  -- the bound of `A₃` from the Taylor bound at `s = R/2`
  set s₀ : ℝ := R / 2
  have hs₀ : 0 < s₀ := by positivity
  have h1 := hT s₀ (by rw [abs_of_pos hs₀])
  have hs₀m : -I * ((s₀ : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs₀.le]
    simp only [s₀]; linarith
  have hb1 : ‖n51_gV a (Complex.log W - I * s₀)‖ ≤ |B| := by
    have := hB _ hs₀m
    rw [show Complex.log W + -I * (s₀ : ℂ) = Complex.log W - I * s₀ by ring] at this
    exact this.trans (le_abs_self B)
  have hb0 : ‖n51_gV a (Complex.log W)‖ ≤ |B| := by
    have := hB 0 h0; rw [add_zero] at this; exact this.trans (le_abs_self B)
  rw [le_div_iff₀ (by positivity)]
  have e : A3 * (s₀ : ℂ) ^ 3 = -(n51_gV a (Complex.log W - I * s₀) - n51_gV a (Complex.log W) -
      A2 / 2 * (s₀ : ℂ) ^ 2 - A3 * (s₀ : ℂ) ^ 3) + n51_gV a (Complex.log W - I * s₀) -
      n51_gV a (Complex.log W) - A2 / 2 * (s₀ : ℂ) ^ 2 := by ring
  have hn : ‖A3 * (s₀ : ℂ) ^ 3‖ = ‖A3‖ * s₀ ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
  have hA2n : ‖A2 / 2 * (s₀ : ℂ) ^ 2‖ = ‖A2‖ / 2 * s₀ ^ 2 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs₀.le,
      Complex.norm_ofNat]
  rw [← hn, e]
  refine (norm_sub_le _ _).trans ?_
  rw [hA2n]
  have := norm_sub_le (-(n51_gV a (Complex.log W - I * s₀) - n51_gV a (Complex.log W) -
      A2 / 2 * (s₀ : ℂ) ^ 2 - A3 * (s₀ : ℂ) ^ 3) + n51_gV a (Complex.log W - I * s₀))
    (n51_gV a (Complex.log W))
  have := norm_add_le (-(n51_gV a (Complex.log W - I * s₀) - n51_gV a (Complex.log W) -
      A2 / 2 * (s₀ : ℂ) ^ 2 - A3 * (s₀ : ℂ) ^ 3)) (n51_gV a (Complex.log W - I * s₀))
  rw [norm_neg] at this
  linarith

/-- `min(η₀, π − η₀) ≥ Im W/2` (as `|W| ≤ 2`). -/
lemma n56_u_min_arg (hWi : 0 < W.im) (hW2 : ‖W‖ ≤ 2) : W.im / 2 ≤ min (arg W) (π - arg W) := by
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hs := Complex.sin_arg W
  have hWp : 0 < ‖W‖ := norm_pos_iff.2 (n51_gW_ne hWi)
  have h1 : W.im / 2 ≤ Real.sin (arg W) := by
    rw [hs]; exact div_le_div_of_nonneg_left hWi.le hWp hW2
  have h2 := Real.sin_le hη0.le
  have h3 : Real.sin (arg W) ≤ π - arg W := by
    rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)
  exact le_min (by linarith) (by linarith)

/-- `|W|/(1 + |W|)² ≥ 2/9` for `½ ≤ |W| ≤ 2`, so the `C₄` constant is at least `Im W/50`. -/
lemma n56_u_k_low (hWi : 0 < W.im) (hW1 : 1 / 2 ≤ ‖W‖) (hW2 : ‖W‖ ≤ 2) :
    W.im / 50 ≤ ‖W‖ / (1 + ‖W‖) ^ 2 * (2 * min (arg W) (π - arg W) / π ^ 2) := by
  have hm := n56_u_min_arg hWi hW2
  have hpi := Real.pi_pos
  have hpi2 : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
  have hq : 2 / 9 ≤ ‖W‖ / (1 + ‖W‖) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hκ : W.im / π ^ 2 ≤ 2 * min (arg W) (π - arg W) / π ^ 2 := by
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hκ0 : 0 ≤ W.im / π ^ 2 := by positivity
  calc W.im / 50 ≤ 2 / 9 * (W.im / π ^ 2) := by
        rw [show 2 / 9 * (W.im / π ^ 2) = W.im * (2 / (9 * π ^ 2)) by ring]
        rw [show W.im / 50 = W.im * (1 / 50) by ring]
        apply mul_le_mul_of_nonneg_left _ hWi.le
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    _ ≤ _ := mul_le_mul hq hκ hκ0 (by positivity)

end W

/-- **A bound of `V` on the discs, uniform on `[a₁, a₂]`**: if `R ≤ (π − arg W(a))/2` on
`[a₁, a₂] ⊂ (0, 1)`, there is `B` with `|V_a(w₀(a) + z)| ≤ B` for all `a ∈ [a₁, a₂]`,
`|z| ≤ R`. -/
theorem n56_u_Bunif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) {R : ℝ}
    (hRK : ∀ a ∈ Icc a₁ a₂, R ≤ (π - arg (n46_W a)) / 2) :
    ∃ B : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖n51_gV a (Complex.log (n46_W a) + z)‖ ≤ B := by
  set S : Set (ℝ × ℂ) := Icc a₁ a₂ ×ˢ closedBall (0 : ℂ) R
  set F : ℝ × ℂ → ℂ := fun p ↦ n51_gV p.1 (Complex.log (n46_W p.1) + p.2)
  have hc : ContinuousOn F S := by
    intro p hp
    obtain ⟨ha, hz⟩ := hp
    have ha0 : 0 < p.1 := by linarith [ha.1]
    have ha1 : p.1 < 1 := by linarith [ha.2]
    have hWi := n46_W_im_pos ha0 ha1
    have hA := n51_gW_arg hWi
    have hR := hRK p.1 ha
    have hstrip : |(Complex.log (n46_W p.1) + p.2).im| < π := by
      rw [mem_closedBall_zero_iff] at hz
      have h1 := abs_im_le_norm p.2
      rw [abs_le] at h1
      rw [add_im, log_im, abs_lt]; constructor <;> linarith
    have hWc : ContinuousAt (fun q : ℝ × ℂ ↦ n46_W q.1) p :=
      (n46_hasDerivAt_W ha0 ha1).continuousAt.comp continuousAt_fst
    have hslit : n46_W p.1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hWi.ne')
    have hw : ContinuousAt (fun q : ℝ × ℂ ↦ Complex.log (n46_W q.1) + q.2) p :=
      ((continuousAt_clog hslit).comp (f := fun q : ℝ × ℂ ↦ n46_W q.1) hWc).add continuousAt_snd
    have hL : ContinuousAt (fun q : ℝ × ℂ ↦ Li2c (-cexp (Complex.log (n46_W q.1) + q.2))) p :=
      (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hstrip)).continuousAt.comp
        (f := fun q : ℝ × ℂ ↦ -cexp (Complex.log (n46_W q.1) + q.2)) hw.cexp.neg
    have ha : ContinuousAt (fun q : ℝ × ℂ ↦ ((q.1 : ℝ) : ℂ)) p :=
      (continuous_ofReal.comp continuous_fst).continuousAt
    have : ContinuousAt F p := by
      simp only [F, n51_gV]
      exact ((hw.pow 2).div_const 2).neg.sub
        ((continuousAt_const.mul (ha.sub continuousAt_const)).mul hw) |>.add hL
    exact this.continuousWithinAt
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hc
  exact ⟨B, fun a ha z hz ↦ hB (a, z) ⟨ha, hz⟩⟩

end MockTheta.N56
