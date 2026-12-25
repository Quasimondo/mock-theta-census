module

public import MockTheta.Z5P252e
import Mathlib.Tactic

/-!
# v213 Lemma P252 for general `A`, `B`, part 6: the assembly

As `MockTheta/LemmaP252f.lean`: `F_s(e^{−h}) = Σ_m χ(hm)T_m + Σ_m (1 − χ(hm))T_m`; the tails are
bounded by part (a) and `Ψ(μ) ≤ Ψ* − c` for `|μ − μ*| ≥ δ₀` (with the slope `c₁ = X(1 − e^{−δ₀})`
on the right, for `h·|B| ≤ c₁/2`), the rest by Poisson's formula and the Laplace method. The
constant `K = e^{g(0)}/√D` is `X^B(X + A(1 − X))^{−1/2}`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.Z5.P252

open MockTheta.V190 MockTheta.V213

variable {P : Prm}

/-! ### The sums -/

lemma Fs_eq_tsum (h : ℝ) : ((Fs P.A P.B (sP P) h : ℝ) : ℂ) = ∑' m, Tm P h m := by
  rw [Fs, Complex.ofReal_tsum]; congr 1; funext m; rw [Tm_eq]

lemma χb_zero : χb P 0 = 0 :=
  χb_eq_zero (by rw [mem_ball_iff]; intro h; linarith [h.1, mu_pos P])

lemma χb_one {μ : ℝ} (hμ : |μ - mu P| ≤ δ0 P) : χb P μ = 1 :=
  (χb P).one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hμ)

lemma gP_nat {h : ℝ} (hh : 0 < h) (m : ℕ) :
    gP P h m = χb P (h * m) • Tm P h m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gP, χb_zero]
  · rw [gP, term_eq P hh hm.ne', Fh]
    push_cast; rfl

lemma gP_neg {h : ℝ} (hh : 0 < h) (n : ℕ) :
    gP P h ((-(n + 1 : ℤ) : ℤ) : ℝ) = 0 := by
  refine gP_eq_zero hh fun hx ↦ ?_
  have : (0 : ℝ) < mu P / 2 / h := by have := mu_pos P; positivity
  have h1 := hx.1
  push_cast at h1
  linarith

lemma χT_eq_zero {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 3 * mu P / 2 / h ≤ m) : χb P (h * m) • Tm P h m = 0 := by
  rw [← gP_nat hh]
  refine gP_eq_zero hh fun hx ↦ ?_
  linarith [hx.2]

lemma hasSum_χT {h : ℝ} (hh : 0 < h) :
    HasSum (fun m : ℕ ↦ χb P (h * m) • Tm P h m) (∑' n : ℤ, gP P h n) := by
  set M := ⌈3 * mu P / 2 / h⌉₊
  have hfin : ∀ m ∉ Finset.range M, χb P (h * m) • Tm P h m = 0 := fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm
    exact χT_eq_zero hh ((Nat.le_ceil _).trans (by exact_mod_cast hm))
  have h1 : HasSum (fun m : ℕ ↦ χb P (h * m) • Tm P h m)
      (∑ m ∈ Finset.range M, χb P (h * m) • Tm P h m) :=
    hasSum_sum_of_ne_finset_zero (f := fun m : ℕ ↦ χb P (h * m) • Tm P h m) hfin
  have h2 : HasSum (fun n : ℤ ↦ gP P h n) (∑ m ∈ Finset.range M, χb P (h * m) • Tm P h m + 0) :=
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ gP P h n)
      (by simpa [gP_nat hh] using h1)
      (by
        have : (fun n : ℕ ↦ gP P h ((-((n : ℤ) + 1) : ℤ) : ℝ)) = fun _ ↦ 0 := by
          funext n; exact_mod_cast gP_neg hh n
        rw [this]; exact hasSum_zero)
  rw [add_zero] at h2
  rw [h2.tsum_eq]; exact h1

/-! ### The tails -/

lemma Ef_right (δ v : ℝ) : Ef δ + (1 - Real.exp (-δ)) * (v - δ) ≤ Ef v := by
  have h1 := Ef_nonneg (v - δ)
  have h2 : Real.exp (-v) = Real.exp (-δ) * Real.exp (-(v - δ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.exp_pos (-δ)
  unfold Ef at *
  rw [h2]
  nlinarith [mul_nonneg h3.le h1]

lemma Ef_left {δ v : ℝ} (hδ : 0 ≤ δ) (hv : v ≤ -δ) : Ef (-δ) ≤ Ef v := by
  have h1 : Real.exp (-v) = Real.exp δ * Real.exp (-v - δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-v - δ)
  have h3 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  have h4 : 0 ≤ (Real.exp δ - 1) * (Real.exp (-v - δ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  unfold Ef
  rw [h1, neg_neg]
  nlinarith

/-- The gap `c = X·min(E(δ₀), E(−δ₀)) > 0`. -/
def cF (P : Prm) : ℝ := P.X * min (Ef (δ0 P)) (Ef (-δ0 P))

lemma cF_pos : 0 < cF P :=
  mul_pos P.hX0 (lt_min (Ef_pos (δ0_pos P).ne') (Ef_pos (by linarith [δ0_pos P])))

/-- `Ψ(μ) ≤ Ψ* − c` for `|μ − μ*| ≥ δ₀`. -/
lemma PsiR_far {μ : ℝ} (hμ : 0 ≤ μ) (hfar : δ0 P ≤ |μ - mu P|) : PsiR P μ ≤ Pst P - cF P := by
  have h1 := PsiR_le P (v := μ - mu P) (by linarith)
  rw [add_sub_cancel] at h1
  have hδ := (δ0_pos P).le
  have hE : min (Ef (δ0 P)) (Ef (-δ0 P)) ≤ Ef (μ - mu P) := by
    rcases le_abs'.1 hfar with h | h
    · exact (min_le_right _ _).trans (Ef_left hδ h)
    · have := Ef_right (δ0 P) (μ - mu P)
      have : 0 ≤ (1 - Real.exp (-δ0 P)) * (μ - mu P - δ0 P) :=
        mul_nonneg (by linarith [Real.exp_le_one_iff.2 (show -δ0 P ≤ 0 by linarith)])
          (by linarith)
      exact (min_le_left _ _).trans (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hE P.hX0.le
  have h3 := mul_nonneg P.hA (sq_nonneg (μ - mu P))
  unfold cF Pst
  nlinarith

/-- The slope `c₁ = X(1 − e^{−δ₀})` of the right tail. -/
def cR (P : Prm) : ℝ := P.X * (1 - Real.exp (-δ0 P))

lemma cR_pos : 0 < cR P :=
  mul_pos P.hX0 (by linarith [Real.exp_lt_one_iff.2 (show -δ0 P < 0 by linarith [δ0_pos P])])

/-- The range `0 < h ≤ h₀` of the estimates. -/
def hq0 (P : Prm) : ℝ := min 1 (min (δ0 P / 2) (min (δ0 P ^ 2) (cR P / (2 * |P.B| + 1))))

lemma hq0_pos : 0 < hq0 P := by
  have := δ0_pos P; have := cR_pos (P := P); unfold hq0; positivity

lemma hq0_le_one : hq0 P ≤ 1 := min_le_left _ _

lemma hq0_le_δ : hq0 P ≤ δ0 P / 2 := (min_le_right _ _).trans (min_le_left _ _)

lemma hq0_le_sq : hq0 P ≤ δ0 P ^ 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma hq0_le_cR : hq0 P ≤ cR P / (2 * |P.B| + 1) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

lemma neg_mul_le_abs (b x : ℝ) (hx : 0 ≤ x) : -(b * x) ≤ |b| * x := by
  have := mul_le_mul_of_nonneg_right (neg_le_abs b) hx
  linarith

lemma norm_Tm_left {h : ℝ} (hh : 0 < h) {m : ℕ} (hm' : h * m ≤ mu P - δ0 P) :
    ‖Tm P h m‖ ≤ Real.exp (|P.B| * (mu P + δ0 P + 1)) * Real.exp ((Pst P - cF P) / h) := by
  have hμ := mu_pos P
  have hδ0 := δ0_pos P
  refine (norm_Tm_le P hh m).trans ?_
  have hP := PsiR_far (P := P) (μ := h * m) (by positivity) (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  have hB : -(P.B * (h * m)) ≤ |P.B| * (mu P + δ0 P + 1) :=
    (neg_mul_le_abs _ _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : PsiR P (h * m) / h ≤ (Pst P - cF P) / h := div_le_div_of_nonneg_right hP hh.le
  linarith

lemma norm_Tm_right {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hhB : h * |P.B| ≤ cR P / 2) {m2 : ℕ}
    (hm2a : mu P + δ0 P ≤ h * m2) (hm2b : h * m2 < mu P + δ0 P + h) (n : ℕ) :
    ‖Tm P h (m2 + n)‖ ≤ Real.exp (|P.B| * (mu P + δ0 P + 1)) *
      Real.exp ((Pst P - cF P) / h) * Real.exp (-(cR P / 2)) ^ n := by
  refine (norm_Tm_le P hh _).trans ?_
  have hμ0 := mu_pos P
  have hδp := δ0_pos P
  set δ := δ0 P
  set c1 := cR P
  set c := cF P
  set μ := h * ((m2 + n : ℕ) : ℝ)
  have hn0 : 0 ≤ h * n := by positivity
  have hμe : μ = h * m2 + h * n := by simp only [μ]; push_cast; ring
  have hv : δ ≤ μ - mu P := by linarith
  have h1 := PsiR_le P (v := μ - mu P) (by linarith [δ0_pos P])
  rw [add_sub_cancel] at h1
  have h2 := mul_le_mul_of_nonneg_left (Ef_right δ (μ - mu P)) P.hX0.le
  have hmin : c ≤ P.X * Ef δ := mul_le_mul_of_nonneg_left (min_le_left _ _) P.hX0.le
  have hA := mul_nonneg P.hA (sq_nonneg (μ - mu P))
  have h3 : PsiR P μ ≤ Pst P - c - c1 * (μ - mu P - δ) := by
    have e : c1 * (μ - mu P - δ) = P.X * ((1 - Real.exp (-δ)) * (μ - mu P - δ)) := by
      simp only [c1, cR, δ]; ring
    have h2' : P.X * Ef δ + P.X * ((1 - Real.exp (-δ)) * (μ - mu P - δ)) ≤
        P.X * Ef (μ - mu P) := by rw [← mul_add]; exact h2
    unfold Pst
    linarith
  have hc1 : 0 ≤ c1 := cR_pos.le
  have h4 : c1 * (h * n) ≤ c1 * (μ - mu P - δ) := mul_le_mul_of_nonneg_left (by linarith) hc1
  have h5 : PsiR P μ / h ≤ (Pst P - c) / h - c1 * n := by
    rw [div_le_iff₀ hh]
    have e : ((Pst P - c) / h - c1 * n) * h = Pst P - c - c1 * (h * n) := by
      field_simp
    rw [e]; linarith
  have h6 : -(P.B * μ) ≤ |P.B| * (mu P + δ + 1) + c1 / 2 * n := by
    have e1 := neg_mul_le_abs P.B μ (by linarith)
    have hBn := abs_nonneg P.B
    have e2 : |P.B| * μ ≤ |P.B| * (mu P + δ + h) + |P.B| * (h * n) := by
      have := mul_le_mul_of_nonneg_left hm2b.le hBn
      rw [hμe, mul_add]; linarith
    have e3 : |P.B| * (h * n) ≤ c1 / 2 * n := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      calc |P.B| * (h * n) = (h * |P.B|) * n := by ring
        _ ≤ c1 / 2 * n := mul_le_mul_of_nonneg_right hhB this
    have e4 : |P.B| * (mu P + δ + h) ≤ |P.B| * (mu P + δ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hBn
    linarith
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : (n : ℝ) * -(c1 / 2) = -(c1 / 2 * n) := by ring
  rw [this]
  linarith

lemma tail_bound (J : ℕ) : ∃ C, ∀ h : ℝ, 0 < h → h ≤ hq0 P →
    Summable (fun m : ℕ ↦ (1 - χb P (h * m)) • Tm P h m) ∧
    ‖∑' m : ℕ, (1 - χb P (h * m)) • Tm P h m‖ ≤ C * h ^ J * Real.exp (Pst P / h) := by
  have hμ := mu_pos P
  set δ := δ0 P
  have hδ : δ = mu P / 4 := δ0_eq P
  have hδ0 : 0 < δ := δ0_pos P
  set c1 := cR P
  have hc1 : 0 < c1 := cR_pos
  set ρ := Real.exp (-(c1 / 2))
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  set c := cF P
  have hc : 0 < c := cF_pos
  set K := Real.exp (|P.B| * (mu P + δ + 1))
  have hK := Real.exp_pos (|P.B| * (mu P + δ + 1))
  refine ⟨(mu P + 1 + 1 / (1 - ρ)) * K * ((J + 1).factorial / c ^ (J + 1)),
    fun h hh hh0 ↦ ?_⟩
  have hh1 : h ≤ 1 := hh0.trans hq0_le_one
  have hhδ : h ≤ δ / 2 := hh0.trans hq0_le_δ
  have hhB : h * |P.B| ≤ c1 / 2 := by
    have h1 := hh0.trans hq0_le_cR
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg P.B]
  set m1 := ⌊(mu P - δ) / h⌋₊
  set m2 := ⌈(mu P + δ) / h⌉₊
  have hm1a : h * m1 ≤ mu P - δ := by
    have := Nat.floor_le (show 0 ≤ (mu P - δ) / h from div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at this; linarith
  have hm2a : mu P + δ ≤ h * m2 := by
    have := Nat.le_ceil ((mu P + δ) / h)
    rw [div_le_iff₀ hh] at this; linarith
  have hm2b : h * m2 < mu P + δ + h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (mu P + δ) / h from div_nonneg (by linarith) hh.le)
    have := mul_lt_mul_of_pos_left this hh
    rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one] at this
    linarith
  set Bd := K * Real.exp ((Pst P - c) / h)
  have hleft : ∀ m ≤ m1, ‖Tm P h m‖ ≤ Bd := fun m hm ↦
    norm_Tm_left hh (le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hh.le) hm1a)
  have hright : ∀ n, ‖Tm P h (m2 + n)‖ ≤ Bd * ρ ^ n := fun n ↦
    norm_Tm_right hh hh1 hhB hm2a hm2b n
  have hw0 : ∀ m : ℕ, 0 ≤ 1 - χb P (h * m) := fun m ↦ by linarith [(χb P).le_one (x := h * m)]
  have hw1' : ∀ m : ℕ, 1 - χb P (h * m) ≤ 1 := fun m ↦ by
    linarith [(χb P).nonneg (x := h * m)]
  obtain ⟨hs, hle⟩ := V213.P252.tsum_tail_le (t := fun m ↦ ‖Tm P h m‖)
    (w := fun m ↦ 1 - χb P (h * m)) (fun m ↦ norm_nonneg _) hw0 hw1' hρ0 hρ1 hleft hright
    (fun m hm1' hm2' ↦ by
      have h1 : mu P - δ < h * m := by
        have := Nat.floor_lt (show 0 ≤ (mu P - δ) / h from div_nonneg (by linarith) hh.le)
          |>.1 hm1'
        rw [div_lt_iff₀ hh] at this; linarith
      have h2 : h * m < mu P + δ := by
        have := Nat.lt_ceil.1 hm2'
        rw [lt_div_iff₀ hh] at this; linarith
      rw [χb_one (abs_le.2 ⟨by linarith, by linarith⟩), sub_self])
  have hnorm : ∀ m : ℕ, ‖(1 - χb P (h * m)) • Tm P h m‖ = (1 - χb P (h * m)) * ‖Tm P h m‖ :=
    fun m ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 m)]
  have hs' : Summable fun m : ℕ ↦ ‖(1 - χb P (h * m)) • Tm P h m‖ := by
    simp only [hnorm]; exact hs
  refine ⟨hs'.of_norm, ?_⟩
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  simp only [hnorm]
  refine hle.trans ?_
  have hm1c : (m1 : ℝ) + 1 ≤ mu P / h := by
    have : (m1 : ℝ) ≤ (mu P - δ) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have : (mu P - δ) / h + 1 ≤ mu P / h := by
      rw [div_add_one hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    linarith
  have hE := V213.P252.exp_neg_div_le hc hh (J + 1)
  have hB : Bd = K * Real.exp (Pst P / h) * Real.exp (-(c / h)) := by
    rw [show Bd = K * Real.exp ((Pst P - c) / h) from rfl, mul_assoc K,
      ← Real.exp_add (Pst P / h)]
    congr 2; ring
  have h1h : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  have hρ' : 0 < 1 - ρ := by linarith
  have hA : (m1 : ℝ) + 1 + 1 / (1 - ρ) ≤ (mu P + 1 + 1 / (1 - ρ)) / h := by
    rw [add_div, add_div, div_div]
    have : 1 / (1 - ρ) ≤ 1 / ((1 - ρ) * h) := by
      rw [div_le_div_iff₀ hρ' (by positivity)]; nlinarith
    have : (1 : ℝ) ≤ 1 / h := h1h
    linarith
  rw [hB]
  have hE0 := Real.exp_pos (Pst P / h)
  calc ((m1 : ℝ) + 1 + 1 / (1 - ρ)) * (K * Real.exp (Pst P / h) * Real.exp (-(c / h)))
      ≤ ((mu P + 1 + 1 / (1 - ρ)) / h) *
        (K * Real.exp (Pst P / h) * ((J + 1).factorial * (h / c) ^ (J + 1))) := by
        gcongr
    _ = (mu P + 1 + 1 / (1 - ρ)) * K * ((J + 1).factorial / c ^ (J + 1)) * h ^ J *
        Real.exp (Pst P / h) := by
        have hc0 : c ≠ 0 := hc.ne'
        rw [div_pow]
        field_simp
        ring

/-! ### The integral -/

/-- `G(μ) = χ(μ)·F(μ, h)`. -/
def Gμ (P : Prm) (h : ℝ) (μ : ℝ) : ℂ := χb P μ • Fq P h μ

lemma integral_gP (h : ℝ) : ∫ x, gP P h x = |h⁻¹| • ∫ μ, Gμ P h μ := by
  have e : gP P h = fun x ↦ Gμ P h (h * x) := by
    funext x; simp only [gP, Gμ, Fh]; push_cast; rfl
  rw [e, Measure.integral_comp_mul_left (Gμ P h) h]

lemma continuousAt_Gμ {h : ℝ} (hh : 0 < h) {μ : ℝ} (hμ : 0 < μ) : ContinuousAt (Gμ P h) μ := by
  have h1 : ContinuousAt (fun μ : ℝ ↦ Fq P h μ) μ :=
    (differentiableAt_Fq P hh (by simpa using hμ)).continuousAt.comp
      continuous_ofReal.continuousAt
  exact ((χb P).continuous.continuousAt).smul h1

lemma Gμ_eq_zero {h : ℝ} {μ : ℝ}
    (hμ : μ ∉ Ioo (mu P - 2 * δ0 P) (mu P + 2 * δ0 P)) : Gμ P h μ = 0 := by
  rw [Gμ, χb_eq_zero, zero_smul]
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  intro ⟨h1, h2⟩
  exact hμ ⟨by linarith, by linarith⟩

lemma norm_Gμ_far {h : ℝ} (hh : 0 < h) (hh0 : h ≤ hq0 P) {μ : ℝ}
    (ha : mu P / 2 ≤ μ) (hb : μ ≤ 2 * mu P) (hfar : δ0 P ≤ |μ - mu P|) :
    ‖Gμ P h μ‖ ≤ CG P (mu P / 2) * Real.exp ((Pst P - cF P) / h) := by
  have hμ := mu_pos P
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hhδ : h ≤ δ0 P / 2 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ := δ0_eq P
  rw [Gμ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χb P).nonneg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χb P).le_one).trans ?_
  refine (norm_Fq_real_le P hh hh1 (by positivity) (by linarith) ha hb).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hh.le))
      (CG_pos _ _).le)
  exact PsiR_far (by linarith) hfar

/-- `∫G = ∫_{μ*−2δ₀}^{μ*−δ₀}G + ∫_{μ*−δ₀}^{μ*+δ₀}F + ∫_{μ*+δ₀}^{μ*+2δ₀}G`. -/
lemma integral_Gμ_split {h : ℝ} (hh : 0 < h) :
    ∫ μ, Gμ P h μ = (∫ μ in (mu P - 2 * δ0 P)..(mu P - δ0 P), Gμ P h μ) +
      (∫ v in (-δ0 P)..(δ0 P), Fq P h (mu P + v)) +
      (∫ μ in (mu P + δ0 P)..(mu P + 2 * δ0 P), Gμ P h μ) := by
  have hμ := mu_pos P
  have hδ := δ0_eq P
  have hδ0 := δ0_pos P
  set a := mu P - 2 * δ0 P
  set b := mu P + 2 * δ0 P
  have hcont : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable (Gμ P h) volume c d :=
    fun c d hac hcd hdb ↦ (ContinuousOn.intervalIntegrable fun μ hμ' ↦ by
      rw [uIcc_of_le hcd] at hμ'
      exact (continuousAt_Gμ hh (by simp only [a] at hac; linarith [hμ'.1])).continuousWithinAt)
  have e1 : ∫ μ, Gμ P h μ = ∫ μ in a..b, Gμ P h μ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun μ (hμ' : μ ∉ Ioc a b) ↦
      Gμ_eq_zero fun h' ↦ hμ' (show μ ∈ Ioc a b from ⟨h'.1, h'.2.le⟩)).symm
  have e2 : ∫ μ in (mu P - δ0 P)..(mu P + δ0 P), Gμ P h μ =
      ∫ v in (-δ0 P)..(δ0 P), Fq P h (mu P + v) := by
    have : ∫ v in (-δ0 P)..(δ0 P), Fq P h (mu P + v) =
        ∫ μ in (mu P - δ0 P)..(mu P + δ0 P), Fq P h (μ : ℂ) := by
      have := intervalIntegral.integral_comp_add_left (a := -δ0 P) (b := δ0 P)
        (fun μ : ℝ ↦ Fq P h (μ : ℂ)) (mu P)
      simp only [ofReal_add, ← sub_eq_add_neg] at this
      exact this
    rw [this]
    refine intervalIntegral.integral_congr fun μ hμ' ↦ ?_
    rw [uIcc_of_le (by linarith)] at hμ'
    simp only [Gμ]
    rw [χb_one (abs_le.2 ⟨by linarith [hμ'.1], by linarith [hμ'.2]⟩), one_smul]
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (b := mu P - δ0 P)
      (hcont _ _ le_rfl (by linarith) (by linarith)) (hcont _ _ (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (a := mu P - δ0 P)
      (b := mu P + δ0 P) (hcont _ _ (by linarith) (by linarith) (by linarith))
      (hcont _ _ (by linarith) (by linarith) le_rfl), e2]
  ring

/-! ### The constant -/

/-- `D = A + X/(1 − X)` as a real number. -/
def Dr (P : Prm) : ℝ := P.A + P.X / (1 - P.X)

lemma Dr_pos : 0 < Dr P := by
  unfold Dr; have : 0 < P.X / (1 - P.X) := div_pos P.hX0 (by linarith [P.hX1])
  linarith [P.hA]

lemma Dq_eq : Dq P = (Dr P : ℂ) := by
  rw [Dq, yS, x0c, Dr]; push_cast; ring

/-- The constant `K = e^{g(0)}/√D` of Lemma P252. -/
def Kq (P : Prm) : ℂ := cexp (gA P 0) / ((√(Dr P) : ℝ) : ℂ)

lemma Kq_ne : Kq P ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _)
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 (Dr_pos (P := P))).ne')

lemma const_q {h : ℝ} (hh : 0 < h) :
    ((h⁻¹ : ℝ) : ℂ) * ((((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (2 * π * (h : ℂ) / Dq P) ^ (1 / 2 : ℂ)) = 1 / ((√(Dr P) : ℝ) : ℂ) := by
  have hD := Dr_pos (P := P)
  have h2 : 0 ≤ 2 * π * h / Dr P := by positivity
  rw [Dq_eq,
    show 2 * π * (h : ℂ) / (Dr P : ℂ) = ((2 * π * h / Dr P : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h2,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ofReal_mul, ← ofReal_mul, ← ofReal_one,
    ← ofReal_div]
  congr 1
  rw [← Real.sqrt_mul (by positivity), show h / (2 * π) * (2 * π * h / Dr P) = h ^ 2 / Dr P by
    field_simp, Real.sqrt_div' _ hD.le, Real.sqrt_sq hh.le]
  field_simp

lemma Fq_μs_add {h : ℝ} (v : ℝ) : Fq P h ((mu P : ℂ) + v) =
    (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp ((Pst P / h : ℝ) : ℂ) *
      (Gq P h (mu P + v) * cexp (Psv P v / h)) := by
  rw [Fq, Psv]
  have : cexp (PsiQ P ((mu P : ℂ) + v) / h) =
      cexp ((Pst P / h : ℝ) : ℂ) * cexp ((PsiQ P ((mu P : ℂ) + v) - Pst P) / h) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-! ### Lemma P252 -/

/-- **Lemma P252 (b)** for the parameters `P`: `F_s(e^{−h}) = e^{Ψ*/h}·K·(Σ_{j<J} a_j(A, B; y)h^j +
O(h^J))` as `h → 0+`, with `s = (1 − X)/X^A`, `y = X/(1 − X)` and `K = e^{g(0)}/√D`. -/
theorem lemmaP252_gen (J : ℕ) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ hq0 P → ∃ ε : ℂ, ‖ε‖ ≤ C * h ^ J ∧
      ((Fs P.A P.B (sP P) h : ℝ) : ℂ) = cexp ((Pst P / h : ℝ) : ℂ) *
        (Kq P * (∑ j ∈ Finset.range J, aS P.A P.B (yS P) j * (h : ℂ) ^ j + ε)) := by
  have hμ := mu_pos P
  have hδ0 := δ0_pos P
  obtain ⟨Cp, hCp⟩ := poisson_error (2 * J + 2) (by omega)
  obtain ⟨CL, hCL⟩ := laplace_q J
  obtain ⟨Ct, hCt⟩ := tail_bound J
  set c := cF P
  have hc : 0 < c := cF_pos
  set Co := 2 * δ0 P * CG P (mu P / 2) * ((J + 1).factorial / c ^ (J + 1))
  set Call := |CL| + Co + |Cp| + |Ct|
  refine ⟨Call / ‖Kq P‖, fun h hh hh0 ↦ ?_⟩
  have hh1 : h ≤ 1 := hh0.trans hq0_le_one
  have hsq : √h ≤ δ0 P := by
    have : h ≤ δ0 P ^ 2 := hh0.trans hq0_le_sq
    calc √h ≤ √(δ0 P ^ 2) := Real.sqrt_le_sqrt this
      _ = δ0 P := Real.sqrt_sq hδ0.le
  have hsa : 2 * √h ≤ mu P / 2 := by rw [δ0_eq] at hsq; linarith
  set E := Real.exp (Pst P / h)
  have hE0 : 0 < E := Real.exp_pos _
  set Ec := cexp ((Pst P / h : ℝ) : ℂ)
  have hEc : ‖Ec‖ = E := by rw [Complex.norm_exp, ofReal_re]
  -- the pieces
  obtain ⟨hts, htb⟩ := hCt h hh hh0
  have hP := hCp h hh hh1 hsa
  have hL := hCL h hh hh1
  set S := ∑ j ∈ Finset.range J, aS P.A P.B (yS P) j * (h : ℂ) ^ j
  set I0 := ∫ v in (-δ0 P)..(δ0 P), Gq P h (mu P + v) * cexp (Psv P v / h)
  set Pw := (2 * π * (h : ℂ) / Dq P) ^ (1 / 2 : ℂ)
  set Lerr := I0 - Pw * (cexp (gA P 0) * S)
  set O1 := ∫ μ in (mu P - 2 * δ0 P)..(mu P - δ0 P), Gμ P h μ
  set O2 := ∫ μ in (mu P + δ0 P)..(mu P + 2 * δ0 P), Gμ P h μ
  set sq := (((h / (2 * π)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set tail := ∑' m : ℕ, (1 - χb P (h * m)) • Tm P h m
  set Perr := ∑' n : ℤ, gP P h n - ∫ x, gP P h x
  have hM : ∫ v in (-δ0 P)..(δ0 P), Fq P h (mu P + v) = sq * Ec * I0 := by
    simp only [Fq_μs_add, I0]
    rw [intervalIntegral.integral_const_mul]
  -- the decomposition
  have hsum : ((Fs P.A P.B (sP P) h : ℝ) : ℂ) = ∑' n : ℤ, gP P h n + tail := by
    rw [Fs_eq_tsum, ← (hasSum_χT hh).tsum_eq, ← (hasSum_χT hh).summable.tsum_add hts]
    congr 1; funext m
    rw [← add_smul]; simp
  have hint : ∫ x, gP P h x = ((h⁻¹ : ℝ) : ℂ) * (O1 + sq * Ec * I0 + O2) := by
    rw [integral_gP, integral_Gμ_split hh, hM, abs_of_pos (inv_pos.2 hh),
      Complex.real_smul]
  set R := ((h⁻¹ : ℝ) : ℂ) * sq * Ec * Lerr + ((h⁻¹ : ℝ) : ℂ) * (O1 + O2) + Perr + tail
  have hmain : ((Fs P.A P.B (sP P) h : ℝ) : ℂ) = Ec * (Kq P * S) + R := by
    have hcq := const_q (P := P) hh
    rw [hsum, show ∑' n : ℤ, gP P h n = (∫ x, gP P h x) + Perr by simp [Perr], hint]
    have e : ((h⁻¹ : ℝ) : ℂ) * sq * (Pw * (cexp (gA P 0) * S)) * Ec = Ec * (Kq P * S) := by
      rw [Kq, show ((h⁻¹ : ℝ) : ℂ) * sq * (Pw * (cexp (gA P 0) * S)) * Ec =
        (((h⁻¹ : ℝ) : ℂ) * (sq * Pw)) * cexp (gA P 0) * S * Ec by ring, hcq]
      ring
    have hI0 : I0 = Pw * (cexp (gA P 0) * S) + Lerr := by simp [Lerr]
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
  have hO : ∀ {a b : ℝ}, a ≤ b → mu P / 2 ≤ a → b ≤ 2 * mu P →
      (∀ μ ∈ Ioc a b, δ0 P ≤ |μ - mu P|) →
      ‖∫ μ in a..b, Gμ P h μ‖ ≤ CG P (mu P / 2) * Real.exp ((Pst P - cF P) / h) *
        |b - a| := fun hab ha hb hfar ↦ by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun μ hμ' ↦ ?_
    rw [uIoc_of_le hab] at hμ'
    exact norm_Gμ_far hh hh0 (by linarith [hμ'.1]) (by linarith [hμ'.2]) (hfar μ hμ')
  have hO1 := hO (a := mu P - 2 * δ0 P) (b := mu P - δ0 P) (by linarith)
    (by rw [δ0_eq]; linarith) (by linarith) fun μ hμ' ↦ by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hμ'.2])]; linarith [hμ'.2]
  have hO2 := hO (a := mu P + δ0 P) (b := mu P + 2 * δ0 P) (by linarith)
    (by linarith) (by rw [δ0_eq]; linarith) fun μ hμ' ↦ by
      rw [abs_of_nonneg (by linarith [hμ'.1])]; linarith [hμ'.1]
  have hexp : Real.exp ((Pst P - cF P) / h) =
      E * Real.exp (-(c / h)) := by
    rw [← Real.exp_add]; congr 1; simp only [c]; ring
  have hsmall := V213.P252.exp_neg_div_le hc hh (J + 1)
  have hB2 : ‖((h⁻¹ : ℝ) : ℂ) * (O1 + O2)‖ ≤ Co * h ^ J * E := by
    rw [norm_mul, hhinv]
    have h12 : ‖O1 + O2‖ ≤ 2 * δ0 P * CG P (mu P / 2) * (E * Real.exp (-(c / h))) := by
      refine (norm_add_le _ _).trans ?_
      rw [hexp] at hO1 hO2
      have e1 : |mu P - δ0 P - (mu P - 2 * δ0 P)| = δ0 P := by
        rw [abs_of_nonneg (by linarith)]; ring
      have e2 : |mu P + 2 * δ0 P - (mu P + δ0 P)| = δ0 P := by
        rw [abs_of_nonneg (by linarith)]; ring
      rw [e1] at hO1; rw [e2] at hO2
      linarith
    have hCG := CG_pos P (mu P / 2)
    calc h⁻¹ * ‖O1 + O2‖ ≤ h⁻¹ * (2 * δ0 P * CG P (mu P / 2) *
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
  have hK := Kq_ne (P := P)
  have hEc0 : Ec ≠ 0 := Complex.exp_ne_zero _
  refine ⟨R / (Ec * Kq P), ?_, ?_⟩
  · rw [norm_div, norm_mul, hEc, div_le_iff₀ (by positivity)]
    calc ‖R‖ ≤ Call * h ^ J * E := hR
      _ = Call / ‖Kq P‖ * h ^ J * (E * ‖Kq P‖) := by
        field_simp [norm_ne_zero_iff.2 hK]
  · rw [hmain]
    field_simp

end MockTheta.Z5.P252
