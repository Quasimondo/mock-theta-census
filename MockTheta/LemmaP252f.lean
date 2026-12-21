module

public import MockTheta.LemmaP252e
import Mathlib.Tactic

/-!
# v213 Lemma P252, part 6: the assembly

`g_s(h/2) = Σ_m T_m = Σ_m χ(hm)T_m + Σ_m (1 − χ(hm))T_m`. The second sum is exponentially small
against `e^{Ψ*/h}` (the tails), the first is `Σ_n g(n) = ∫g + O(h^J e^{Ψ*/h})` (Poisson), and
`∫g = h^{−1}∫χ(μ)F(μ, h)dμ` is the Laplace integral on `[μ* − δ₀, μ* + δ₀]` plus two exponentially
small pieces.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V213.P252

open MockTheta.V190 MockTheta.V213 MockTheta.V213.P251

variable {w0 : ℝ}

/-! ### The sums -/

lemma gc_eq_tsum (h : ℝ) : V189.gc (sW w0) ((h / 2 : ℝ) : ℂ) = ∑' m, Tm w0 h m := by
  unfold V189.gc Tm
  congr 1
  funext m
  congr 2
  · congr 1; push_cast; ring
  · congr 2; push_cast; ring

lemma χb_zero (hw : 0 < w0) (hw1 : w0 < 1) : χb w0 0 = 0 :=
  χb_eq_zero (by rw [mem_ball_iff hw hw1]; intro h; linarith [h.1, μs_pos hw hw1])

lemma χb_one {μ : ℝ} (hμ : |μ - μs w0| ≤ δ0 w0) : χb w0 μ = 1 :=
  (χb w0).one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hμ)

lemma gP_nat (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    gP w0 h m = χb w0 (h * m) • Tm w0 h m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gP, χb_zero hw hw1]
  · rw [gP, Tm, term_eq hw hh hm.ne', Fh]
    push_cast; rfl

lemma gP_neg (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    gP w0 h ((-(n + 1 : ℤ) : ℤ) : ℝ) = 0 := by
  refine gP_eq_zero hw hw1 hh fun hx ↦ ?_
  have : (0 : ℝ) < μs w0 / 2 / h := by have := μs_pos hw hw1; positivity
  have h1 := hx.1
  push_cast at h1
  linarith

lemma χT_eq_zero (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 3 * μs w0 / 2 / h ≤ m) : χb w0 (h * m) • Tm w0 h m = 0 := by
  rw [← gP_nat hw hw1 hh]
  refine gP_eq_zero hw hw1 hh fun hx ↦ ?_
  linarith [hx.2]

lemma hasSum_χT (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) :
    HasSum (fun m : ℕ ↦ χb w0 (h * m) • Tm w0 h m) (∑' n : ℤ, gP w0 h n) := by
  set M := ⌈3 * μs w0 / 2 / h⌉₊
  have hfin : ∀ m ∉ Finset.range M, χb w0 (h * m) • Tm w0 h m = 0 := fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm
    exact χT_eq_zero hw hw1 hh ((Nat.le_ceil _).trans (by exact_mod_cast hm))
  have h1 : HasSum (fun m : ℕ ↦ χb w0 (h * m) • Tm w0 h m)
      (∑ m ∈ Finset.range M, χb w0 (h * m) • Tm w0 h m) :=
    hasSum_sum_of_ne_finset_zero (f := fun m : ℕ ↦ χb w0 (h * m) • Tm w0 h m) hfin
  have h2 : HasSum (fun n : ℤ ↦ gP w0 h n) (∑ m ∈ Finset.range M, χb w0 (h * m) • Tm w0 h m + 0) :=
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ gP w0 h n)
      (by simpa [gP_nat hw hw1 hh] using h1)
      (by
        have : (fun n : ℕ ↦ gP w0 h ((-((n : ℤ) + 1) : ℤ) : ℝ)) = fun _ ↦ 0 := by
          funext n; exact_mod_cast gP_neg hw hw1 hh n
        rw [this]; exact hasSum_zero)
  rw [add_zero] at h2
  rw [h2.tsum_eq]; exact h1

/-! ### The tails -/

lemma exp_neg_div_le {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (n : ℕ) :
    Real.exp (-(c / h)) ≤ n.factorial * (h / c) ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (c / h) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : (c / h) ^ n * (h / c) ^ n = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm c h, div_self (by positivity), one_pow]
  calc (1 : ℝ) = (c / h) ^ n * (h / c) ^ n := e.symm
    _ ≤ Real.exp (c / h) * n.factorial * (h / c) ^ n := by gcongr
    _ = _ := by ring

/-- The range `0 < h ≤ h₀` of the estimates. -/
def hq0 (w0 : ℝ) : ℝ := min 1 (min (δ0 w0 / 2) (δ0 w0 ^ 2))

lemma hq0_pos (w0 : ℝ) : 0 < hq0 w0 := by
  have := δ0_pos w0; unfold hq0; positivity

/-- `|T_m| ≤ K·e^{(Ψ* − δ²/4)/h}` when `μ*/2 ≤ hm` and `|hm − μ*| ≥ δ₀`. -/
lemma norm_Tm_far (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (hh0 : h ≤ hq0 w0) {m : ℕ}
    (hm : m ≠ 0) (ha : μs w0 / 2 ≤ h * m) (hfar : δ0 w0 ≤ |h * m - μs w0|) :
    ‖Tm w0 h m‖ ≤ CG (μs w0 / 2) * Real.exp ((Pst w0 - δ0 w0 ^ 2 / 4) / h) := by
  have hμ := μs_pos hw hw1
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hhδ : h ≤ δ0 w0 / 2 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ := δ0_eq hw hw1
  rw [Tm, term_eq hw hh hm, show ((h : ℂ) * (m : ℂ)) = ((h * m : ℝ) : ℂ) by push_cast; ring]
  refine (norm_Fq_real_le hh hh1 (by positivity) (by linarith) ha).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hh.le))
      (CG_pos _).le)
  have hv := PsiR_le hw hw1 (v := h * m - μs w0) (by linarith)
  rw [add_sub_cancel] at hv
  have : δ0 w0 ^ 2 ≤ (h * m - μs w0) ^ 2 := by
    rw [← sq_abs (h * m - μs w0)]; exact pow_le_pow_left₀ (δ0_pos w0).le hfar 2
  unfold Pst; linarith

lemma tail_bound (hw : 0 < w0) (hw1 : w0 < 1) (J : ℕ) : ∃ C, ∀ h : ℝ, 0 < h → h ≤ hq0 w0 →
    Summable (fun m : ℕ ↦ (1 - χb w0 (h * m)) • Tm w0 h m) ∧
    ‖∑' m : ℕ, (1 - χb w0 (h * m)) • Tm w0 h m‖ ≤ C * h ^ J * Real.exp (Pst w0 / h) := by
  have hμ := μs_pos hw hw1
  set δ := δ0 w0
  have hδ : δ = μs w0 / 4 := δ0_eq hw hw1
  have hδ0 : 0 < δ := δ0_pos w0
  set ρ := rr w0 (μs w0 + δ)
  have hρ1 : ρ < 1 := rho_lt hw hw1 hδ0
  have hρ0 : 0 ≤ ρ := rr_nonneg hw (by linarith)
  set c := δ ^ 2 / 4
  have hc : 0 < c := by positivity
  set K := CG (μs w0 / 2)
  have hK := CG_pos (μs w0 / 2)
  refine ⟨(μs w0 + 1 + 1 / (1 - ρ)) * K * ((J + 1).factorial / c ^ (J + 1)),
    fun h hh hh0 ↦ ?_⟩
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hhδ : h ≤ δ / 2 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  set m1 := ⌊(μs w0 - δ) / h⌋₊
  set m2 := ⌈(μs w0 + δ) / h⌉₊
  have hm1a : h * m1 ≤ μs w0 - δ := by
    have := Nat.floor_le (show 0 ≤ (μs w0 - δ) / h from div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at this; linarith
  have hm1b : μs w0 - δ - h < h * m1 := by
    have := Nat.lt_floor_add_one ((μs w0 - δ) / h)
    rw [div_lt_iff₀ hh] at this; linarith
  have hm1 : m1 ≠ 0 := by
    have : 1 ≤ m1 := Nat.one_le_floor_iff _ |>.2 (by rw [le_div_iff₀ hh]; linarith)
    omega
  have hm2a : μs w0 + δ ≤ h * m2 := by
    have := Nat.le_ceil ((μs w0 + δ) / h)
    rw [div_le_iff₀ hh] at this; linarith
  have hm2 : m2 ≠ 0 := by
    intro h0; rw [h0] at hm2a; simp at hm2a; linarith
  set B := K * Real.exp ((Pst w0 - δ ^ 2 / 4) / h)
  have hT1 : ‖Tm w0 h m1‖ ≤ B := norm_Tm_far hw hw1 hh hh0 hm1 (by linarith)
    (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  have hT2 : ‖Tm w0 h m2‖ ≤ B := norm_Tm_far hw hw1 hh hh0 hm2 (by linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hw0 : ∀ m : ℕ, 0 ≤ 1 - χb w0 (h * m) := fun m ↦ by linarith [(χb w0).le_one (x := h * m)]
  have hw1' : ∀ m : ℕ, 1 - χb w0 (h * m) ≤ 1 := fun m ↦ by
    linarith [(χb w0).nonneg (x := h * m)]
  obtain ⟨hs, hle⟩ := tsum_tail_le (t := fun m ↦ ‖Tm w0 h m‖) (w := fun m ↦ 1 - χb w0 (h * m))
    (fun m ↦ norm_nonneg _) hw0 hw1' hρ0 hρ1
    (fun m hm ↦ (norm_Tm_le_left hw hw1 hh (by linarith) m hm).trans hT1)
    (fun n ↦ (norm_Tm_le_right hw hw1 hh hδ0 hm2a n).trans (by gcongr))
    (fun m hm1' hm2' ↦ by
      have h1 : μs w0 - δ < h * m := by
        have := Nat.floor_lt (show 0 ≤ (μs w0 - δ) / h from div_nonneg (by linarith) hh.le)
          |>.1 hm1'
        rw [div_lt_iff₀ hh] at this; linarith
      have h2 : h * m < μs w0 + δ := by
        have := Nat.lt_ceil.1 hm2'
        rw [lt_div_iff₀ hh] at this; linarith
      rw [χb_one (abs_le.2 ⟨by linarith, by linarith⟩), sub_self])
  have hnorm : ∀ m : ℕ, ‖(1 - χb w0 (h * m)) • Tm w0 h m‖ = (1 - χb w0 (h * m)) * ‖Tm w0 h m‖ :=
    fun m ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 m)]
  have hs' : Summable fun m : ℕ ↦ ‖(1 - χb w0 (h * m)) • Tm w0 h m‖ := by
    simp only [hnorm]; exact hs
  refine ⟨hs'.of_norm, ?_⟩
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  simp only [hnorm]
  refine hle.trans ?_
  have hm1c : (m1 : ℝ) + 1 ≤ μs w0 / h := by
    have : (m1 : ℝ) ≤ (μs w0 - δ) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have : (μs w0 - δ) / h + 1 ≤ μs w0 / h := by
      rw [div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    linarith
  have hE := exp_neg_div_le hc hh (J + 1)
  have hB : B = K * Real.exp (Pst w0 / h) * Real.exp (-(c / h)) := by
    simp only [B, c]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1h : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  have hρ' : 0 < 1 - ρ := by linarith
  have hA : (m1 : ℝ) + 1 + 1 / (1 - ρ) ≤ (μs w0 + 1 + 1 / (1 - ρ)) / h := by
    rw [add_div, add_div, div_div]
    have : 1 / (1 - ρ) ≤ 1 / ((1 - ρ) * h) := by
      rw [div_le_div_iff₀ hρ' (by positivity)]; nlinarith
    have : (1 : ℝ) ≤ 1 / h := h1h
    linarith
  rw [hB]
  have hE0 := Real.exp_pos (Pst w0 / h)
  calc ((m1 : ℝ) + 1 + 1 / (1 - ρ)) * (K * Real.exp (Pst w0 / h) * Real.exp (-(c / h)))
      ≤ ((μs w0 + 1 + 1 / (1 - ρ)) / h) *
        (K * Real.exp (Pst w0 / h) * ((J + 1).factorial * (h / c) ^ (J + 1))) := by
        gcongr
    _ = (μs w0 + 1 + 1 / (1 - ρ)) * K * ((J + 1).factorial / c ^ (J + 1)) * h ^ J *
        Real.exp (Pst w0 / h) := by
        have hc0 : c ≠ 0 := hc.ne'
        rw [div_pow]
        field_simp
        ring

/-! ### The integral -/

/-- `G(μ) = χ(μ)·F(μ, h)`. -/
def Gμ (w0 h : ℝ) (μ : ℝ) : ℂ := χb w0 μ • Fq w0 h μ

lemma integral_gP (h : ℝ) : ∫ x, gP w0 h x = |h⁻¹| • ∫ μ, Gμ w0 h μ := by
  have e : gP w0 h = fun x ↦ Gμ w0 h (h * x) := by
    funext x; simp only [gP, Gμ, Fh]; push_cast; rfl
  rw [e, Measure.integral_comp_mul_left (Gμ w0 h) h]

lemma continuousAt_Gμ {h : ℝ} (hh : 0 < h) {μ : ℝ} (hμ : 0 < μ) : ContinuousAt (Gμ w0 h) μ := by
  have h1 : ContinuousAt (fun μ : ℝ ↦ Fq w0 h μ) μ :=
    (differentiableAt_Fq hh (by simpa using hμ)).continuousAt.comp
      continuous_ofReal.continuousAt
  exact ((χb w0).continuous.continuousAt).smul h1

lemma Gμ_eq_zero {h : ℝ} {μ : ℝ}
    (hμ : μ ∉ Ioo (μs w0 - 2 * δ0 w0) (μs w0 + 2 * δ0 w0)) : Gμ w0 h μ = 0 := by
  rw [Gμ, χb_eq_zero, zero_smul]
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  intro ⟨h1, h2⟩
  exact hμ ⟨by linarith, by linarith⟩

lemma norm_Gμ_far (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (hh0 : h ≤ hq0 w0) {μ : ℝ}
    (ha : μs w0 / 2 ≤ μ) (hfar : δ0 w0 ≤ |μ - μs w0|) :
    ‖Gμ w0 h μ‖ ≤ CG (μs w0 / 2) * Real.exp ((Pst w0 - δ0 w0 ^ 2 / 4) / h) := by
  have hμ := μs_pos hw hw1
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hhδ : h ≤ δ0 w0 / 2 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ := δ0_eq hw hw1
  rw [Gμ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χb w0).nonneg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χb w0).le_one).trans ?_
  refine (norm_Fq_real_le hh hh1 (by positivity) (by linarith) ha).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hh.le))
      (CG_pos _).le)
  have hv := PsiR_le hw hw1 (v := μ - μs w0) (by linarith)
  rw [add_sub_cancel] at hv
  have : δ0 w0 ^ 2 ≤ (μ - μs w0) ^ 2 := by
    rw [← sq_abs (μ - μs w0)]; exact pow_le_pow_left₀ (δ0_pos w0).le hfar 2
  unfold Pst; linarith

/-- `∫G = ∫_{μ*−2δ₀}^{μ*−δ₀}G + ∫_{μ*−δ₀}^{μ*+δ₀}F + ∫_{μ*+δ₀}^{μ*+2δ₀}G`. -/
lemma integral_Gμ_split (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) :
    ∫ μ, Gμ w0 h μ = (∫ μ in (μs w0 - 2 * δ0 w0)..(μs w0 - δ0 w0), Gμ w0 h μ) +
      (∫ v in (-δ0 w0)..(δ0 w0), Fq w0 h (μs w0 + v)) +
      (∫ μ in (μs w0 + δ0 w0)..(μs w0 + 2 * δ0 w0), Gμ w0 h μ) := by
  have hμ := μs_pos hw hw1
  have hδ := δ0_eq hw hw1
  have hδ0 := δ0_pos w0
  set a := μs w0 - 2 * δ0 w0
  set b := μs w0 + 2 * δ0 w0
  have hcont : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable (Gμ w0 h) volume c d :=
    fun c d hac hcd hdb ↦ (ContinuousOn.intervalIntegrable fun μ hμ' ↦ by
      rw [uIcc_of_le hcd] at hμ'
      exact (continuousAt_Gμ hh (by simp only [a] at hac; linarith [hμ'.1])).continuousWithinAt)
  have e1 : ∫ μ, Gμ w0 h μ = ∫ μ in a..b, Gμ w0 h μ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun μ (hμ' : μ ∉ Ioc a b) ↦
      Gμ_eq_zero fun h' ↦ hμ' (show μ ∈ Ioc a b from ⟨h'.1, h'.2.le⟩)).symm
  have e2 : ∫ μ in (μs w0 - δ0 w0)..(μs w0 + δ0 w0), Gμ w0 h μ =
      ∫ v in (-δ0 w0)..(δ0 w0), Fq w0 h (μs w0 + v) := by
    have : ∫ v in (-δ0 w0)..(δ0 w0), Fq w0 h (μs w0 + v) =
        ∫ μ in (μs w0 - δ0 w0)..(μs w0 + δ0 w0), Fq w0 h (μ : ℂ) := by
      have := intervalIntegral.integral_comp_add_left (a := -δ0 w0) (b := δ0 w0)
        (fun μ : ℝ ↦ Fq w0 h (μ : ℂ)) (μs w0)
      simp only [ofReal_add, ← sub_eq_add_neg] at this
      exact this
    rw [this]
    refine intervalIntegral.integral_congr fun μ hμ' ↦ ?_
    rw [uIcc_of_le (by linarith)] at hμ'
    simp only [Gμ]
    rw [χb_one (abs_le.2 ⟨by linarith [hμ'.1], by linarith [hμ'.2]⟩), one_smul]
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (b := μs w0 - δ0 w0)
      (hcont _ _ le_rfl (by linarith) (by linarith)) (hcont _ _ (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (a := μs w0 - δ0 w0)
      (b := μs w0 + δ0 w0) (hcont _ _ (by linarith) (by linarith) (by linarith))
      (hcont _ _ (by linarith) (by linarith) le_rfl), e2]
  ring

/-! ### The constant -/

/-- `D = ½ + (1 − w₀)/w₀` as a real number. -/
def Dr (w0 : ℝ) : ℝ := 1 / 2 + (1 - w0) / w0

lemma Dr_pos (hw : 0 < w0) (hw1 : w0 < 1) : 0 < Dr w0 := by
  unfold Dr; have : 0 < (1 - w0) / w0 := div_pos (by linarith) hw; linarith

lemma Dq_eq (hw : 0 < w0) : Dq w0 = (Dr w0 : ℂ) := by
  have : (w0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  rw [Dq, yS, one_sub_x0c, x0c, Dr]; push_cast; ring

/-- The constant `K = e^{g(0)}/√D` of Lemma P252. -/
def Kq (w0 : ℝ) : ℂ := cexp (gA w0 0) / ((√(Dr w0) : ℝ) : ℂ)

lemma Kq_ne (hw : 0 < w0) (hw1 : w0 < 1) : Kq w0 ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _)
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 (Dr_pos hw hw1)).ne')

lemma const_q (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) :
    ((h⁻¹ : ℝ) : ℂ) * ((((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (2 * π * (h : ℂ) / Dq w0) ^ (1 / 2 : ℂ)) = 1 / ((√(Dr w0) : ℝ) : ℂ) := by
  have hD := Dr_pos hw hw1
  have h2 : 0 ≤ 2 * π * h / Dr w0 := by positivity
  rw [Dq_eq hw,
    show 2 * π * (h : ℂ) / (Dr w0 : ℂ) = ((2 * π * h / Dr w0 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h2,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ofReal_mul, ← ofReal_mul, ← ofReal_one,
    ← ofReal_div]
  congr 1
  rw [← Real.sqrt_mul (by positivity), show h / (2 * π) * (2 * π * h / Dr w0) = h ^ 2 / Dr w0 by
    field_simp, Real.sqrt_div' _ hD.le, Real.sqrt_sq hh.le]
  field_simp

lemma Fq_μs_add {h : ℝ} (v : ℝ) : Fq w0 h ((μs w0 : ℂ) + v) =
    (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp ((Pst w0 / h : ℝ) : ℂ) *
      (Gq h (μs w0 + v) * cexp (Psv w0 v / h)) := by
  rw [Fq, Psv]
  have : cexp (PsiQ w0 ((μs w0 : ℂ) + v) / h) =
      cexp ((Pst w0 / h : ℝ) : ℂ) * cexp ((PsiQ w0 ((μs w0 : ℂ) + v) - Pst w0) / h) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-! ### Lemma P252 -/

/-- **Lemma P252 (b)** for `A = ½`, `B = ¼`: for `0 < w₀ < 1`, `s = w₀e^L` and `y = (1 − w₀)/w₀`,
`g_s(h/2) = e^{Ψ*/h}·K·(Σ_{j<J} a_j(½, ¼; y)h^j + O(h^J))` as `h → 0+`.

[formalises: v213 Lemma P252 (b, the case A = ½, B = ¼)]

Scope: `F_s(e^{−h})` with `A = ½`, `B = ¼` is `g_s(h/2)` of Lemma P184 (`V189.gc`); `a_j(A, B; y)`
is the recipe (S) (`aS`, `MockTheta/RecipeS.lean`). The constant is kept as `K = e^{g(0)}/√D`
(`Kq`, nonzero); its closed form `X^B(X + A(1 − X))^{−1/2}` is not derived here. Only the case
`A = ½`, `B = ¼` needed for Theorem 226 is formalised; part (a) is `norm_Fq_real_le`. The
parameter is `w₀ ∈ (0, 1)`, `s = w₀e^L` (`sW`), which covers every `s > 0`. -/
theorem lemmaP252_half (hw : 0 < w0) (hw1 : w0 < 1) (J : ℕ) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ hq0 w0 → ∃ ε : ℂ, ‖ε‖ ≤ C * h ^ J ∧
      V189.gc (sW w0) ((h / 2 : ℝ) : ℂ) = cexp ((Pst w0 / h : ℝ) : ℂ) *
        (Kq w0 * (∑ j ∈ Finset.range J, aS (1 / 2) (1 / 4) (yS w0) j * (h : ℂ) ^ j + ε)) := by
  have hμ := μs_pos hw hw1
  have hδ0 := δ0_pos w0
  obtain ⟨Cp, hCp⟩ := poisson_error hw hw1 (2 * J + 2) (by omega)
  obtain ⟨CL, hCL⟩ := laplace_q hw hw1 J
  obtain ⟨Ct, hCt⟩ := tail_bound hw hw1 J
  set c := δ0 w0 ^ 2 / 4
  have hc : 0 < c := by positivity
  set Co := 2 * δ0 w0 * CG (μs w0 / 2) * ((J + 1).factorial / c ^ (J + 1))
  set Call := |CL| + Co + |Cp| + |Ct|
  refine ⟨Call / ‖Kq w0‖, fun h hh hh0 ↦ ?_⟩
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hsq : √h ≤ δ0 w0 := by
    have : h ≤ δ0 w0 ^ 2 := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc √h ≤ √(δ0 w0 ^ 2) := Real.sqrt_le_sqrt this
      _ = δ0 w0 := Real.sqrt_sq hδ0.le
  have hsa : 2 * √h ≤ μs w0 / 2 := by rw [δ0_eq hw hw1] at hsq; linarith
  set E := Real.exp (Pst w0 / h)
  have hE0 : 0 < E := Real.exp_pos _
  set Ec := cexp ((Pst w0 / h : ℝ) : ℂ)
  have hEc : ‖Ec‖ = E := by rw [Complex.norm_exp, ofReal_re]
  -- the pieces
  obtain ⟨hts, htb⟩ := hCt h hh hh0
  have hP := hCp h hh hh1 hsa
  have hL := hCL h hh hh1
  set S := ∑ j ∈ Finset.range J, aS (1 / 2) (1 / 4) (yS w0) j * (h : ℂ) ^ j
  set I0 := ∫ v in (-δ0 w0)..(δ0 w0), Gq h (μs w0 + v) * cexp (Psv w0 v / h)
  set P := (2 * π * (h : ℂ) / Dq w0) ^ (1 / 2 : ℂ)
  set Lerr := I0 - P * (cexp (gA w0 0) * S)
  set O1 := ∫ μ in (μs w0 - 2 * δ0 w0)..(μs w0 - δ0 w0), Gμ w0 h μ
  set O2 := ∫ μ in (μs w0 + δ0 w0)..(μs w0 + 2 * δ0 w0), Gμ w0 h μ
  set sq := (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set tail := ∑' m : ℕ, (1 - χb w0 (h * m)) • Tm w0 h m
  set Perr := ∑' n : ℤ, gP w0 h n - ∫ x, gP w0 h x
  have hM : ∫ v in (-δ0 w0)..(δ0 w0), Fq w0 h (μs w0 + v) = sq * Ec * I0 := by
    simp only [Fq_μs_add, I0]
    rw [intervalIntegral.integral_const_mul]
  -- the decomposition
  have hsum : V189.gc (sW w0) ((h / 2 : ℝ) : ℂ) = ∑' n : ℤ, gP w0 h n + tail := by
    rw [gc_eq_tsum, ← (hasSum_χT hw hw1 hh).tsum_eq, ← (hasSum_χT hw hw1 hh).summable.tsum_add hts]
    congr 1; funext m
    rw [← add_smul]; simp
  have hint : ∫ x, gP w0 h x = ((h⁻¹ : ℝ) : ℂ) * (O1 + sq * Ec * I0 + O2) := by
    rw [integral_gP, integral_Gμ_split hw hw1 hh, hM, abs_of_pos (inv_pos.2 hh),
      Complex.real_smul]
  set R := ((h⁻¹ : ℝ) : ℂ) * sq * Ec * Lerr + ((h⁻¹ : ℝ) : ℂ) * (O1 + O2) + Perr + tail
  have hmain : V189.gc (sW w0) ((h / 2 : ℝ) : ℂ) = Ec * (Kq w0 * S) + R := by
    have hcq := const_q hw hw1 hh
    rw [hsum, show ∑' n : ℤ, gP w0 h n = (∫ x, gP w0 h x) + Perr by simp [Perr], hint]
    have e : ((h⁻¹ : ℝ) : ℂ) * sq * (P * (cexp (gA w0 0) * S)) * Ec = Ec * (Kq w0 * S) := by
      rw [Kq, show ((h⁻¹ : ℝ) : ℂ) * sq * (P * (cexp (gA w0 0) * S)) * Ec =
        (((h⁻¹ : ℝ) : ℂ) * (sq * P)) * cexp (gA w0 0) * S * Ec by ring, hcq]
      ring
    have hI0 : I0 = P * (cexp (gA w0 0) * S) + Lerr := by simp [Lerr]
    rw [hI0]
    linear_combination e
  -- the bounds
  have hsq1 : ‖sq‖ ≤ √h := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (div_le_self hh.le (by nlinarith [Real.pi_gt_three]))
  have hhinv : ‖((h⁻¹ : ℝ) : ℂ)‖ = h⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
  have hB1 : ‖((h⁻¹ : ℝ) : ℂ) * sq * Ec * Lerr‖ ≤ |CL| * h ^ J * E := by
    rw [norm_mul, norm_mul, norm_mul, hhinv, hEc]
    have hss : √h * √h = h := Real.mul_self_sqrt hh.le
    calc h⁻¹ * ‖sq‖ * E * ‖Lerr‖ ≤ h⁻¹ * √h * E * (|CL| * (h ^ J * √h)) := by
          gcongr
          exact hL.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = |CL| * h ^ J * E * (h⁻¹ * (√h * √h)) := by ring
      _ = |CL| * h ^ J * E := by rw [hss, inv_mul_cancel₀ hh.ne', mul_one]
  have hO : ∀ {a b : ℝ}, a ≤ b → μs w0 / 2 ≤ a → (∀ μ ∈ Ioc a b, δ0 w0 ≤ |μ - μs w0|) →
      ‖∫ μ in a..b, Gμ w0 h μ‖ ≤ CG (μs w0 / 2) * Real.exp ((Pst w0 - δ0 w0 ^ 2 / 4) / h) *
        |b - a| := fun hab ha hfar ↦ by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun μ hμ' ↦ ?_
    rw [uIoc_of_le hab] at hμ'
    exact norm_Gμ_far hw hw1 hh hh0 (by linarith [hμ'.1]) (hfar μ hμ')
  have hO1 := hO (a := μs w0 - 2 * δ0 w0) (b := μs w0 - δ0 w0) (by linarith)
    (by rw [δ0_eq hw hw1]; linarith) fun μ hμ' ↦ by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hμ'.2])]; linarith [hμ'.2]
  have hO2 := hO (a := μs w0 + δ0 w0) (b := μs w0 + 2 * δ0 w0) (by linarith)
    (by linarith) fun μ hμ' ↦ by
      rw [abs_of_nonneg (by linarith [hμ'.1])]; linarith [hμ'.1]
  have hexp : Real.exp ((Pst w0 - δ0 w0 ^ 2 / 4) / h) =
      E * Real.exp (-(c / h)) := by
    rw [← Real.exp_add]; congr 1; simp only [c]; ring
  have hsmall := exp_neg_div_le hc hh (J + 1)
  have hB2 : ‖((h⁻¹ : ℝ) : ℂ) * (O1 + O2)‖ ≤ Co * h ^ J * E := by
    rw [norm_mul, hhinv]
    have h12 : ‖O1 + O2‖ ≤ 2 * δ0 w0 * CG (μs w0 / 2) * (E * Real.exp (-(c / h))) := by
      refine (norm_add_le _ _).trans ?_
      rw [hexp] at hO1 hO2
      have e1 : |μs w0 - δ0 w0 - (μs w0 - 2 * δ0 w0)| = δ0 w0 := by
        rw [abs_of_nonneg (by linarith)]; ring
      have e2 : |μs w0 + 2 * δ0 w0 - (μs w0 + δ0 w0)| = δ0 w0 := by
        rw [abs_of_nonneg (by linarith)]; ring
      rw [e1] at hO1; rw [e2] at hO2
      linarith
    have hCG := CG_pos (μs w0 / 2)
    calc h⁻¹ * ‖O1 + O2‖ ≤ h⁻¹ * (2 * δ0 w0 * CG (μs w0 / 2) *
          (E * ((J + 1).factorial * (h / c) ^ (J + 1)))) := by
          gcongr
          exact h12.trans (by gcongr)
      _ = Co * h ^ J * E := by
          simp only [Co]
          rw [div_pow]
          field_simp
          ring
  have hB3 : ‖Perr‖ ≤ |Cp| * h ^ J * E := by
    refine hP.trans ?_
    have e : √h ^ (2 * J + 2) / h = h ^ J := by
      rw [pow_add, pow_mul, Real.sq_sqrt hh.le]
      field_simp
    rw [mul_div_assoc, e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      hE0.le
  have hB4 : ‖tail‖ ≤ |Ct| * h ^ J * E :=
    htb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity)) hE0.le)
  have hR : ‖R‖ ≤ Call * h ^ J * E := by
    have n1 := norm_add_le (((h⁻¹ : ℝ) : ℂ) * sq * Ec * Lerr + ((h⁻¹ : ℝ) : ℂ) * (O1 + O2) + Perr)
      tail
    have n2 := norm_add_le (((h⁻¹ : ℝ) : ℂ) * sq * Ec * Lerr + ((h⁻¹ : ℝ) : ℂ) * (O1 + O2)) Perr
    have n3 := norm_add_le (((h⁻¹ : ℝ) : ℂ) * sq * Ec * Lerr) (((h⁻¹ : ℝ) : ℂ) * (O1 + O2))
    have : Call * h ^ J * E = |CL| * h ^ J * E + Co * h ^ J * E + |Cp| * h ^ J * E +
      |Ct| * h ^ J * E := by simp only [Call]; ring
    simp only [R]
    linarith
  -- the conclusion
  have hK := Kq_ne hw hw1
  have hEc0 : Ec ≠ 0 := Complex.exp_ne_zero _
  refine ⟨R / (Ec * Kq w0), ?_, ?_⟩
  · rw [norm_div, norm_mul, hEc, div_le_iff₀ (by positivity)]
    calc ‖R‖ ≤ Call * h ^ J * E := hR
      _ = Call / ‖Kq w0‖ * h ^ J * (E * ‖Kq w0‖) := by
        field_simp [norm_ne_zero_iff.2 hK]
  · rw [hmain]
    field_simp

end MockTheta.V213.P252
