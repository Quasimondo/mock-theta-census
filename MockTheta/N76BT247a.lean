module

public import MockTheta.N76BP300
public import MockTheta.Z10Thm241a
import Mathlib.Tactic

/-!
# v236 Theorem 247: local estimates near `X = 0`

For the proof of Theorem 247 of v236 (the `O(1)` term of Theorem 241 (a) of v231):
* `|e^a − e^b| ≤ |a − b|e^{max(Re a, Re b)}` (`n76_norm_exp_sub_exp_le`);
* `S(X) = Σ_r z^r𝔞_r(X)` is Lipschitz near `0` with `S(0) = F_{[m]}(z; ζ)` (`n76_S_lip`,
  `n76_S_zero`);
* `|U(X) − X·log 2| ≤ K|X|²` near `0` (`n76_U_taylor`);
* on the line `Re x = ½`, `|F_z(x) − F_{[m]}(z; ζ)e^{λx}| ≤ CT(1 + |y|)²e^{½ + 3Ty²/4 − 2παy}`
  for `x = ½ + iy`, `|Ty|` small, `λ = log 2 + 2πiα` (`n76_pt`);
* the linear model: `−i∫_{−η}^{η} e^{λ(½+iy)}K(½ + iy) dy = e^λ/(1 − e^λ) + (B − T)/(e^λ − 1)`
  with the two horizontal sides `B`, `T` of the rectangle `[½, 3/2] × [−η, η]` (`n76_lin`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval NNReal

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.Z2 QSeries.Analytic

/-- `|e^a − e^b| ≤ |a − b|·e^M` for `Re a, Re b ≤ M`. -/
lemma n76_norm_exp_sub_exp_le {a b : ℂ} {M : ℝ} (ha : a.re ≤ M) (hb : b.re ≤ M) :
    ‖cexp a - cexp b‖ ≤ Real.exp M * ‖a - b‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := cexp) (f' := cexp)
    (s := {c : ℂ | c.re ≤ M}) (fun x _ ↦ (Complex.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ ?_) (convex_halfSpace_re_le M) hb ha
  rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hx

/-- `F_{[m]}(z; ζ) = Σ_{r<m} z^r ζ^{r(r+1)/2}(−ζ; ζ)_r`. -/
def n76_Fm (m : ℕ) (ζ z : ℂ) : ℂ := ∑ r ∈ range m, z ^ r * ζ ^ (r * (r + 1) / 2) * pochN ζ r

/-- `S(X) = Σ_{r<m} z^r 𝔞_r(X)`. -/
def n76_S (m : ℕ) (ζ z : ℂ) (X : ℂ) : ℂ := ∑ r ∈ range m, z ^ r * z8_a m ζ r X

lemma n76_g_one {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) : zf_g m ζ 1 = 1 := by
  simp [zf_g, div_self (zf_one_add_root_ne hζ hodd _)]

lemma n76_a_zero {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {r : ℕ} (hr : r < m) :
    z8_a m ζ r 0 = ζ ^ (r * (r + 1) / 2) * pochN ζ r := by
  rw [n76_a_eq0 hodd hζ (by simp) (by simp [Real.pi_pos]) hr]
  simp only [neg_zero, zero_div, Complex.exp_zero, one_pow, mul_one, one_mul, n76_g_one hodd hζ]
  rw [pochN]

lemma n76_S_zero {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) :
    n76_S m ζ z 0 = n76_Fm m ζ z := by
  rw [n76_S, n76_Fm]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [n76_a_zero hodd hζ (mem_range.1 hr)]; ring

/-- The open set where all `1 + ζ^{ρ+1}e^{−X/m}` have positive real part. -/
def n76_O (m : ℕ) (ζ : ℂ) : Set ℂ :=
  ⋂ ρ ∈ range m, {X : ℂ | 0 < (1 + ζ ^ (ρ + 1) * cexp (-X / m)).re}

lemma n76_isOpen_O (m : ℕ) (ζ : ℂ) : IsOpen (n76_O m ζ) :=
  isOpen_biInter_finset fun _ _ ↦ isOpen_lt continuous_const (by fun_prop)

lemma n76_zero_mem_O {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (0 : ℂ) ∈ n76_O m ζ := by
  simp only [n76_O, mem_iInter, mem_ofPred_eq]
  intro ρ _
  exact n76_re_one_add_pos hodd hζ.pow_eq_one (X := 0) (by simp) (by simp [Real.pi_pos]) (ρ + 1)

lemma n76_differentiableOn_S {m : ℕ} {ζ : ℂ} (z : ℂ) :
    DifferentiableOn ℂ (n76_S m ζ z) (n76_O m ζ) := by
  intro X hX
  refine DifferentiableAt.differentiableWithinAt ?_
  simp only [n76_O, mem_iInter, mem_ofPred_eq] at hX
  have hl : ∀ ρ ∈ range m, DifferentiableAt ℂ (z8_l m ζ (ρ + 1)) X := fun ρ hρ ↦ by
    have h1 : DifferentiableAt ℂ (fun X : ℂ ↦ 1 + ζ ^ (ρ + 1) * cexp (-X / m)) X := by fun_prop
    exact h1.clog (Complex.mem_slitPlane_iff.2 (Or.inl (hX ρ hρ)))
  have hB : ∀ r, DifferentiableAt ℂ (z8_B m ζ r) X := fun r ↦ by
    unfold z8_B
    refine DifferentiableAt.sub (DifferentiableAt.add (by fun_prop) ?_) (by fun_prop)
    exact DifferentiableAt.fun_sum fun ρ hρ ↦ (hl ρ hρ).const_mul _
  unfold n76_S z8_a
  exact DifferentiableAt.fun_sum fun r _ ↦ ((hB r).cexp.const_mul _).const_mul _

/-- `S` is Lipschitz near `0`. -/
lemma n76_S_lip {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ X : ℂ, ‖X‖ ≤ δ → ‖n76_S m ζ z X - n76_S m ζ z 0‖ ≤ K * ‖X‖ := by
  have han : AnalyticAt ℂ (n76_S m ζ z) 0 := (n76_differentiableOn_S z).analyticAt
    ((n76_isOpen_O m ζ).mem_nhds (n76_zero_mem_O hodd hζ))
  obtain ⟨K, s, hs, hK⟩ := (han.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨ε / 2, K, by positivity, K.2, fun X hX ↦ ?_⟩
  have hX' : X ∈ s := hball (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have h0 : (0 : ℂ) ∈ s := hball (Metric.mem_ball_self hε)
  have := hK.dist_le_mul X hX' 0 h0
  rwa [dist_eq_norm, dist_zero_right] at this

lemma n76_U1_zero : z8_U1 0 = (Real.log 2 : ℂ) := by
  rw [z8_U1, neg_zero, Complex.exp_zero, zero_add, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_log (by norm_num)]

/-- `|U(X) − X·log 2| ≤ K|X|²` near `0`. -/
lemma n76_U_taylor : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ X : ℂ, ‖X‖ ≤ δ →
    ‖z8_U X - X * (Real.log 2 : ℂ)‖ ≤ K * ‖X‖ ^ 2 := by
  have hSt0 : (0 : ℂ) ∈ z10_St := by simp [z10_St, Real.pi_pos]
  have han : AnalyticAt ℂ z8_U1 0 := DifferentiableOn.analyticAt
    (fun X hX ↦ (z10_hasDerivAt_U1 hX).differentiableAt.differentiableWithinAt)
    (z10_isOpen_St.mem_nhds hSt0)
  obtain ⟨K, s, hs, hK⟩ := (han.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  set δ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  refine ⟨δ, K, hδ0, K.2, fun X hX ↦ ?_⟩
  have hsub : ∀ w : ℂ, ‖w‖ ≤ δ → w ∈ s ∧ w ∈ z10_St := fun w hw ↦ by
    refine ⟨hball (by rw [Metric.mem_ball, dist_zero_right]; linarith [min_le_left (ε / 2) 1]),
      ?_⟩
    simp only [z10_St, mem_ofPred_eq]
    have := Complex.abs_im_le_norm w
    linarith [min_le_right (ε / 2) 1, Real.pi_gt_three]
  set g : ℂ → ℂ := fun w ↦ z8_U w - w * (Real.log 2 : ℂ)
  have hg : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖X‖, HasDerivWithinAt g
      (z8_U1 w - (Real.log 2 : ℂ)) (Metric.closedBall (0 : ℂ) ‖X‖) w := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw' := hsub w (hw.trans hX)
    have := (z10_hasDerivAt_U hw'.2).sub ((hasDerivAt_id w).mul_const (Real.log 2 : ℂ))
    simp only [one_mul] at this
    exact this.hasDerivWithinAt
  have hbd : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖X‖, ‖z8_U1 w - (Real.log 2 : ℂ)‖ ≤ K * ‖X‖ :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hw' := hsub w (hw.trans hX)
      have h0 := hsub 0 (by simp [hδ0.le])
      have := hK.dist_le_mul w hw'.1 0 h0.1
      rw [dist_eq_norm, dist_zero_right, n76_U1_zero] at this
      exact this.trans (by gcongr)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbd (convex_closedBall 0 _)
    (Metric.mem_closedBall_self (norm_nonneg X)) (by simp : X ∈ Metric.closedBall (0 : ℂ) ‖X‖)
  simp only [g, z8_U_zero, zero_mul, sub_zero] at this
  calc _ ≤ K * ‖X‖ * ‖X‖ := this
    _ = K * ‖X‖ ^ 2 := by ring

/-- **The pointwise approximation on `Re x = ½`.** There are `δ, C, t₀ > 0` such that for
`0 < t ≤ t₀`, `|z| = 1`, `|α| ≤ ½` and real `y` with `|Ty| ≤ δ` (`T = m²t`):
`|F_z(½ + iy) − F_{[m]}(z; ζ)e^{λ(½+iy)}| ≤ CT(1 + |y|)²e^{½ + 3Ty²/4 − 2παy}`,
`λ = log 2 + 2πiα`. -/
theorem n76_pt {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ δ C t₀ : ℝ, 0 < δ ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ α : ℝ, |α| ≤ 1 / 2 →
      ∀ y : ℝ, |(m : ℝ) ^ 2 * t * y| ≤ δ →
      ‖z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) -
        n76_Fm m ζ z * cexp ((((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) *
          (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤
        C * ((m : ℝ) ^ 2 * t) * (1 + |y|) ^ 2 *
          Real.exp (1 / 2 + 3 * ((m : ℝ) ^ 2 * t) * y ^ 2 / 4 - 2 * π * α * y) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨δ₁, K₁, hδ₁, hK₁, hS⟩ := n76_S_lip hodd hζ z
  obtain ⟨δ₂, K₂, hδ₂, hK₂, hU⟩ := n76_U_taylor
  obtain ⟨C₁, hC₁⟩ := z10_P300b hodd hζ
  obtain ⟨Ca, hCa⟩ := z10_a_bound hodd hζ
  set δ := min (min δ₁ δ₂) 1 / 2 with hδd
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₁ / 2 := by
    rw [hδd]; gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ / 2 := by
    rw [hδd]; gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 / 2 := by rw [hδd]; gcongr; exact min_le_right _ _
  set Fm := n76_Fm m ζ z
  set Smax := ‖Fm‖ + K₁ * δ₁
  set C := K₂ * Smax + K₁ + 2 * m * |Ca| * |C₁|
  refine ⟨δ, C, min (δ / (m : ℝ) ^ 2) (1 / (|C₁| + 1)), hδ0, by positivity,
    fun t ht htt α hα y hy ↦ ?_⟩
  have htδ : t ≤ δ / (m : ℝ) ^ 2 := htt.trans (min_le_left _ _)
  have htC : t ≤ 1 / (|C₁| + 1) := htt.trans (min_le_right _ _)
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hTδ : T ≤ δ := by rw [hTd]; rw [le_div_iff₀ (by positivity)] at htδ; linarith
  have htT : t ≤ T := by
    rw [hTd]; nlinarith [show (1 : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith]
  have hTc : (m : ℂ) ^ 2 * t = (T : ℂ) := by rw [hTd]; push_cast; ring
  set x : ℂ := ((1 / 2 : ℝ) : ℂ) + y * I with hxd
  set X : ℂ := (m : ℂ) ^ 2 * t * x with hXd
  have hXe : X = ((T / 2 : ℝ) : ℂ) + ((T * y : ℝ) : ℂ) * I := by
    rw [hXd, hTc, hxd]; push_cast; ring
  have hXre : X.re = T / 2 := by rw [hXe]; simp
  have hXim : X.im = T * y := by rw [hXe]; simp
  have hXn : ‖X‖ ≤ T * (1 + |y|) := by
    rw [hXe]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_of_pos hT]
    nlinarith [abs_nonneg y]
  have hXδ : ‖X‖ ≤ 2 * δ := by
    have h1 : |T * y| ≤ δ := hy
    rw [hXe]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    linarith
  have hXre0 : 0 ≤ X.re := by rw [hXre]; positivity
  have hXim3 : |X.im| ≤ 3 := by rw [hXim]; exact (show |T * y| ≤ δ from hy).trans (by linarith)
  -- the representation of `F_z`
  have hrep : ∀ r ∈ range m, ∃ E : ℂ, ‖E‖ ≤ C₁ * t ∧
      z8_f m ζ t r x = cexp (z8_U X / (T : ℂ)) * z8_a m ζ r X * cexp E := fun r hr ↦ by
    obtain ⟨E, hE, hf⟩ := hC₁ t ht r (mem_range.1 hr) x hXre0 hXim3
    exact ⟨E, hE, by rw [hf, hXd, hTc]⟩
  choose! E hE hf using hrep
  set ε := ∑ r ∈ range m, z ^ r * z8_a m ζ r X * (cexp (E r) - 1) with hεd
  have hE1 : ∀ r ∈ range m, ‖E r‖ ≤ 1 := fun r hr ↦ by
    refine (hE r hr).trans ?_
    rw [le_div_iff₀ (by positivity)] at htC
    nlinarith [le_abs_self C₁, abs_nonneg C₁]
  have hε : ‖ε‖ ≤ m * (|Ca| * (2 * (|C₁| * t))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ r ∈ range m, ‖z ^ r * z8_a m ζ r X * (cexp (E r) - 1)‖ ≤
        |Ca| * (2 * (|C₁| * t)) := fun r hr ↦ by
      rw [norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
      gcongr
      · exact (hCa r (mem_range.1 hr) X hXre0 hXim3).trans (le_abs_self _)
      · refine (Complex.norm_exp_sub_one_le (hE1 r hr)).trans ?_
        gcongr
        exact (hE r hr).trans (by gcongr; exact le_abs_self _)
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hXT : X = (T : ℂ) * x := by rw [hXd, hTc]
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set lam : ℂ := ((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α
  set a := z10_V α X / (T : ℂ)
  set b := lam * x
  have hFz : z10_F m ζ t z α x = cexp a * (n76_S m ζ z X + ε) := by
    rw [z10_F, n76_S, hεd, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [hf r hr]
    have e : cexp a = cexp (2 * π * I * α * x) * cexp (z8_U X / (T : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [a, z10_V]
      rw [hXT]
      field_simp
    rw [e]; ring
  have hb : cexp b = cexp (lam * x) := rfl
  -- real parts
  set Mx := 1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y
  have hare : a.re ≤ Mx := by
    have hre : a.re = (z10_V α X).re / T := by
      simp only [a]; rw [Complex.div_ofReal_re]
    rw [hre, z10_V_re, div_le_iff₀ hT]
    have h1 := z10_re_U_le (s := T / 2) (by positivity) (y := T * y)
      (by linarith [show |T * y| ≤ δ from hy, Real.pi_gt_three])
    rw [← hXe] at h1
    have h2 := z10_U_le_self (s := T / 2) (by positivity)
    rw [hXim]
    have hM : Mx * T = T / 2 + 3 * (T * y) ^ 2 / 4 - 2 * π * α * (T * y) := by
      simp only [Mx]; ring
    linarith
  have hbre : b.re ≤ Mx := by
    have e : b = ((Real.log 2 / 2 - 2 * π * α * y : ℝ) : ℂ) +
        ((Real.log 2 * y + π * α : ℝ) : ℂ) * I := by
      simp only [b, lam, hxd]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have : b.re = Real.log 2 / 2 - 2 * π * α * y := by
      rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
    rw [this]
    have hl := Real.log_two_lt_d9
    change Real.log 2 / 2 - 2 * π * α * y ≤ 1 / 2 + 3 * T * y ^ 2 / 4 - 2 * π * α * y
    nlinarith [mul_nonneg hT.le (sq_nonneg y)]
  -- the three terms
  have hSX := hS X (by linarith)
  have hS0 := n76_S_zero hodd hζ z
  have hSn : ‖n76_S m ζ z X‖ ≤ Smax := by
    have := norm_sub_norm_le (n76_S m ζ z X) (n76_S m ζ z 0)
    rw [hS0] at this hSX
    have : K₁ * ‖X‖ ≤ K₁ * δ₁ := by gcongr; linarith
    simp only [Smax]; linarith
  have hab : ‖a - b‖ ≤ K₂ * T * (1 + |y|) ^ 2 := by
    have e : a - b = (z8_U X - X * (Real.log 2 : ℂ)) / (T : ℂ) := by
      simp only [a, b, lam, z10_V]
      rw [hXT]; field_simp; ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, div_le_iff₀ hT]
    refine (hU X (by linarith)).trans ?_
    have : ‖X‖ ^ 2 ≤ (T * (1 + |y|)) ^ 2 := by gcongr
    calc K₂ * ‖X‖ ^ 2 ≤ K₂ * (T * (1 + |y|)) ^ 2 := by gcongr
      _ = K₂ * T * (1 + |y|) ^ 2 * T := by ring
  have hdiff : z10_F m ζ t z α x - Fm * cexp b =
      (cexp a - cexp b) * n76_S m ζ z X + cexp b * (n76_S m ζ z X - Fm) + cexp a * ε := by
    rw [hFz]; ring
  have heb : ‖cexp b‖ ≤ Real.exp Mx := by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hbre
  have hea : ‖cexp a‖ ≤ Real.exp Mx := by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hare
  have hexp := n76_norm_exp_sub_exp_le hare hbre
  rw [hS0] at hSX
  have hy0 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hy1 : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ hy0
  have hy2 : 1 + |y| ≤ (1 + |y|) ^ 2 := le_self_pow₀ hy0 two_ne_zero
  have hEx := Real.exp_pos Mx
  calc ‖z10_F m ζ t z α x - Fm * cexp (lam * x)‖ = ‖(cexp a - cexp b) * n76_S m ζ z X +
        cexp b * (n76_S m ζ z X - Fm) + cexp a * ε‖ := by rw [← hb, hdiff]
    _ ≤ ‖cexp a - cexp b‖ * ‖n76_S m ζ z X‖ + ‖cexp b‖ * ‖n76_S m ζ z X - Fm‖ +
        ‖cexp a‖ * ‖ε‖ := by
        have h1 := norm_add_le ((cexp a - cexp b) * n76_S m ζ z X +
          cexp b * (n76_S m ζ z X - Fm)) (cexp a * ε)
        have h2 := norm_add_le ((cexp a - cexp b) * n76_S m ζ z X)
          (cexp b * (n76_S m ζ z X - Fm))
        simp only [norm_mul] at h1 h2 ⊢
        linarith
    _ ≤ (Real.exp Mx * (K₂ * T * (1 + |y|) ^ 2)) * Smax + Real.exp Mx * (K₁ * (T * (1 + |y|))) +
        Real.exp Mx * (m * (|Ca| * (2 * (|C₁| * t)))) := by
        gcongr
        · exact hexp.trans (by gcongr)
        · exact hSX.trans (by gcongr)
    _ ≤ C * T * (1 + |y|) ^ 2 * Real.exp Mx := by
        have h1 : K₁ * (T * (1 + |y|)) ≤ K₁ * T * (1 + |y|) ^ 2 := by
          rw [← mul_assoc]; gcongr
        have h2 : (m : ℝ) * (|Ca| * (2 * (|C₁| * t))) ≤
            2 * m * |Ca| * |C₁| * T * (1 + |y|) ^ 2 := by
          have : (m : ℝ) * (|Ca| * (2 * (|C₁| * t))) = 2 * m * |Ca| * |C₁| * t := by ring
          rw [this]
          have h0 : 0 ≤ 2 * m * |Ca| * |C₁| := by positivity
          calc 2 * m * |Ca| * |C₁| * t ≤ 2 * m * |Ca| * |C₁| * T := by gcongr
            _ = 2 * m * |Ca| * |C₁| * T * 1 := by ring
            _ ≤ _ := by gcongr
        have hSm : 0 ≤ Smax := (norm_nonneg _).trans hSn
        have e1 : (Real.exp Mx * (K₂ * T * (1 + |y|) ^ 2)) * Smax +
            Real.exp Mx * (K₁ * (T * (1 + |y|))) +
            Real.exp Mx * (m * (|Ca| * (2 * (|C₁| * t)))) = Real.exp Mx *
            (K₂ * Smax * T * (1 + |y|) ^ 2 + K₁ * (T * (1 + |y|)) +
              m * (|Ca| * (2 * (|C₁| * t)))) := by ring
        have e2 : C * T * (1 + |y|) ^ 2 * Real.exp Mx = Real.exp Mx *
            (K₂ * Smax * T * (1 + |y|) ^ 2 + K₁ * T * (1 + |y|) ^ 2 +
              2 * m * |Ca| * |C₁| * T * (1 + |y|) ^ 2) := by simp only [C]; ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h1) h2) hEx.le

/-- **The linear model.** For `e^λ ≠ 1` and `η > 0`:
`−i∫_{−η}^{η} e^{λ(½+iy)}K(½ + iy) dy = e^λ/(1 − e^λ) + (B − T)/(e^λ − 1)`, `K = (e^{2πix} − 1)⁻¹`,
`B`, `T` the integrals of `e^{λx}K(x)` along the bottom and top sides of `[½, 3/2] × [−η, η]`. -/
theorem n76_lin {lam : ℂ} (hl : cexp lam ≠ 1) {η : ℝ} (hη : 0 < η) :
    -I * ∫ y : ℝ in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        sumKer (((1 / 2 : ℝ) : ℂ) + y * I) =
      cexp lam / (1 - cexp lam) +
        ((∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + (-η : ℝ) * I)) *
            sumKer (x + (-η : ℝ) * I)) -
          ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + η * I)) * sumKer (x + η * I)) /
          (cexp lam - 1) := by
  have h := sum_eq_rectInt_mul_sumKer (f := fun x ↦ cexp (lam * x)) (U := univ) isOpen_univ
    (by fun_prop) hη 1 (fun _ _ _ _ ↦ mem_univ _)
  rw [Finset.sum_range_one, rectInt] at h
  simp only [Nat.cast_zero, zero_add, mul_one] at h
  have e32 : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  rw [e32] at h
  have hright : (∫ y : ℝ in (-η)..η, cexp (lam * (((3 / 2 : ℝ) : ℂ) + y * I)) *
      sumKer (((3 / 2 : ℝ) : ℂ) + y * I)) = cexp lam * ∫ y : ℝ in (-η)..η,
        cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have e1 : ((3 / 2 : ℝ) : ℂ) + y * I = (((1 / 2 : ℝ) : ℂ) + y * I) + 1 := by push_cast; ring
    rw [e1, sumKer_add_one, mul_add, mul_one, Complex.exp_add]; ring
  rw [hright] at h
  have hl1 : cexp lam - 1 ≠ 0 := sub_ne_zero.2 hl
  have hl2 : 1 - cexp lam ≠ 0 := fun h' ↦ hl1 (by linear_combination -h')
  set L := ∫ y : ℝ in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set B := ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + (-η : ℝ) * I)) *
    sumKer (x + (-η : ℝ) * I)
  set Tp := ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + η * I)) * sumKer (x + η * I)
  have hL : I * L * (cexp lam - 1) = cexp lam - B + Tp := by linear_combination -h
  have hIL : I * L = (cexp lam - B + Tp) / (cexp lam - 1) := by rw [eq_div_iff hl1]; exact hL
  rw [neg_mul, hIL, show cexp lam / (1 - cexp lam) = -cexp lam / (cexp lam - 1) by
    rw [← neg_sub, div_neg, neg_div] ]
  ring

end MockTheta.N76
