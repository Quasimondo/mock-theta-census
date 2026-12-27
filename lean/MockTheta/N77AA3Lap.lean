module

public import MockTheta.N77AA2P399b
public import MockTheta.N77AA1P400b
public import MockTheta.Z10Lap
import Mathlib.Tactic

/-!
# v284 Theorem 327: Laplace's method on a full horizontal line

For `F(x) = Σ_{r<m} f_r(x)` (`n77_aa3_F`) and a critical point `X*` of `V_α` with
`|Im X*| ≤ 2π/3`:

* `n77_aa3_line_le`: `Re V_α(s + iy*) ≤ Re V_α(X*) − (3/8)(s − s*)²` (Lemma P400 (b));
* `n77_aa3_re_V_le`: `Re V_α(s + iy) ≤ A + B|s| − (3/8)s²` uniformly in `|y| ≤ 2π/3`;
* `n77_aa3_bound`: `|F(x)| ≤ K e^{Re V_α(X)/T + 2|Re X|}` for `|Im X| ≤ 2π/3` (Lemma P399 (b));
* `n77_aa3_decay`: for fixed `t`, `|F(x)| ≤ C/(1 + (Re x)²)` on `|Im x| ≤ 2π/(3T)`;
* `n77_aa3_window`: Lemma P188 of v189 on `|s − s*| ≤ 1`;
* `n77_aa3_gauss`: the Gaussian bound used for the tails and for `I₊`, `I₋`;
* `n77_aa3_line_laplace`: `∫_ℝ F(x + iy*/T) dx = T⁻¹(2πT/β)^{1/2}e^{V_α(X*)/T}(Σ_r z^r𝔞_r(X*)
  + O(T))`, `β = −U″(X*)`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44

/-- `F(x) = Σ_{r<m} f_r(x)`. -/
def n77_aa3_F (m : ℕ) (ζ : ℂ) (t : ℝ) (z : ℂ) (α : ℝ) (x : ℂ) : ℂ :=
  ∑ r ∈ range m, n76_f m ζ t z α r x

lemma n77_aa3_F_diff {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    (z : ℂ) (α : ℝ) : DifferentiableOn ℂ (n77_aa3_F m ζ t z α) (n76_strip m t) := by
  intro x hx
  have : n77_aa3_F m ζ t z α = fun x ↦ ∑ r ∈ range m, n76_f m ζ t z α r x := rfl
  rw [this]
  refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).differentiableWithinAt
  exact (n76_P300a_analytic hodd hζ ht z α r x hx).differentiableAt

/-- The Taylor step of Lemma P400 (b) at any critical point with `|Im X*| ≤ 2π/3`. -/
theorem n77_aa3_line_le {α : ℝ} {Xs : ℂ} (hU1 : z8_U1 Xs = -(2 * π * I * α))
    (hy : |Xs.im| ≤ 2 * π / 3) (s : ℝ) :
    (z10_V α ((s : ℂ) + Xs.im * I)).re ≤ (z10_V α Xs).re - 3 / 8 * (s - Xs.re) ^ 2 := by
  have hπ := Real.pi_pos
  set y := Xs.im
  have hy' : |y| < π := by linarith
  have h := n77_aa1_concave_aux (κ := 3 / 8) (s₀ := Xs.re)
    (h := fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re)
    (h1 := fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re)
    (h2 := fun u : ℝ ↦ (z8_U2 ((u : ℂ) + y * I)).re)
    (fun u ↦ n44_line hy' (fun X hX ↦ n44_hasDerivAt_V α hX) u)
    (fun u ↦ n44_line (F := fun X ↦ 2 * π * I * α + z8_U1 X) hy'
      (fun X hX ↦ n44_hasDerivAt_V1 α hX) u)
    (fun u ↦ by have := n77_aa1_re_U2_le (s := u) hy; linarith [n77_aa1_const_gt])
    (by show (2 * π * I * α + z8_U1 ((Xs.re : ℂ) + y * I)).re = 0
        rw [Complex.re_add_im, hU1]; simp) s
  beta_reduce at h
  rwa [Complex.re_add_im] at h

/-- `Re V_α(s + iy) ≤ A + B|s| − (3/8)s²` uniformly for `|y| ≤ 2π/3`. -/
theorem n77_aa3_re_V_le (α : ℝ) : ∃ A B : ℝ, ∀ s y : ℝ, |y| ≤ 2 * π / 3 →
    (z10_V α ((s : ℂ) + y * I)).re ≤ A + B * |s| - 3 / 8 * s ^ 2 := by
  have hπ := Real.pi_pos
  have hK : IsCompact (Icc (-(2 * π / 3)) (2 * π / 3)) := isCompact_Icc
  have hmem : ∀ y ∈ Icc (-(2 * π / 3)) (2 * π / 3), ((0 : ℝ) : ℂ) + y * I ∈ z10_St :=
    fun y hy ↦ z10_mem_St (by rw [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hc1 : ContinuousOn (fun y : ℝ ↦ z10_V α (((0 : ℝ) : ℂ) + y * I))
      (Icc (-(2 * π / 3)) (2 * π / 3)) := fun y hy ↦
    (ContinuousAt.comp (g := z10_V α) (f := fun y : ℝ ↦ ((0 : ℝ) : ℂ) + y * I)
      (n44_hasDerivAt_V α (hmem y hy)).continuousAt (by fun_prop)).continuousWithinAt
  have hc2 : ContinuousOn (fun y : ℝ ↦ 2 * π * I * α + z8_U1 (((0 : ℝ) : ℂ) + y * I))
      (Icc (-(2 * π / 3)) (2 * π / 3)) := fun y hy ↦
    (ContinuousAt.comp (g := fun X ↦ 2 * π * I * α + z8_U1 X)
      (f := fun y : ℝ ↦ ((0 : ℝ) : ℂ) + y * I)
      (n44_hasDerivAt_V1 α (hmem y hy)).continuousAt (by fun_prop)).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hc1
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hc2
  refine ⟨M₁, M₂, fun s y hy ↦ ?_⟩
  have hy' : |y| < π := by linarith
  have hyI : y ∈ Icc (-(2 * π / 3)) (2 * π / 3) := abs_le.1 hy
  set c := (2 * π * I * α + z8_U1 (((0 : ℝ) : ℂ) + y * I)).re with hc
  have h := n77_aa1_concave_aux (κ := 3 / 8) (s₀ := 0)
    (h := fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re - c * u)
    (h1 := fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re - c)
    (h2 := fun u : ℝ ↦ (z8_U2 ((u : ℂ) + y * I)).re)
    (fun u ↦ by
      have := (n44_line hy' (fun X hX ↦ n44_hasDerivAt_V α hX) u).fun_sub
        ((hasDerivAt_id u).const_mul c)
      simpa using this)
    (fun u ↦ (n44_line (F := fun X ↦ 2 * π * I * α + z8_U1 X) hy'
      (fun X hX ↦ n44_hasDerivAt_V1 α hX) u).sub_const c)
    (fun u ↦ by have := n77_aa1_re_U2_le (s := u) hy; linarith [n77_aa1_const_gt])
    (sub_self c) s
  simp only [mul_zero, sub_zero] at h
  have h1 : (z10_V α (((0 : ℝ) : ℂ) + y * I)).re ≤ M₁ := (re_le_norm _).trans (hM₁ y hyI)
  have h2 : |c| ≤ M₂ := (abs_re_le_norm _).trans (hM₂ y hyI)
  have h3 : c * s ≤ M₂ * |s| := by
    calc c * s ≤ |c * s| := le_abs_self _
      _ = |c| * |s| := abs_mul _ _
      _ ≤ M₂ * |s| := by gcongr
  linarith

/-- `e^{a + b|u| − cu²} ≤ M/(1 + u²)` for `c > 0`. -/
lemma n77_aa3_exp_quad (a b c : ℝ) (hc : 0 < c) :
    ∃ M, ∀ u : ℝ, Real.exp (a + b * |u| - c * u ^ 2) ≤ M / (1 + u ^ 2) := by
  set k := min 1 (c / 2) with hkd
  have hk : 0 < k := lt_min one_pos (by linarith)
  refine ⟨Real.exp (a + b ^ 2 / (2 * c)) / k, fun u ↦ ?_⟩
  have h0 : 2 * c * (b * |u|) ≤ b ^ 2 + c ^ 2 * u ^ 2 := by
    nlinarith [sq_nonneg (b - c * |u|), sq_abs u]
  have h1 : b * |u| ≤ b ^ 2 / (2 * c) + c / 2 * u ^ 2 := by
    have e : b ^ 2 / (2 * c) + c / 2 * u ^ 2 = (b ^ 2 + c ^ 2 * u ^ 2) / (2 * c) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have h2 : k * (1 + u ^ 2) ≤ Real.exp (c / 2 * u ^ 2) := by
    have := Real.add_one_le_exp (c / 2 * u ^ 2)
    have hk1 : k ≤ 1 := min_le_left _ _
    have hk2 : k ≤ c / 2 := min_le_right _ _
    nlinarith [sq_nonneg u]
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (a + b * |u| - c * u ^ 2) * (1 + u ^ 2)
      ≤ Real.exp (a + b ^ 2 / (2 * c) - c / 2 * u ^ 2) * (1 + u ^ 2) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg u]
    _ = Real.exp (a + b ^ 2 / (2 * c)) / k * (k * (1 + u ^ 2)) /
          Real.exp (c / 2 * u ^ 2) := by
        rw [Real.exp_sub]; field_simp
    _ ≤ Real.exp (a + b ^ 2 / (2 * c)) / k := by
        rw [div_le_iff₀ (Real.exp_pos _)]; gcongr

/-- `|F(x)| ≤ K e^{Re V_α(X)/T + 2|Re X|}`, `X = Tx`, `|Im X| ≤ 2π/3`. -/
theorem n77_aa3_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₀ : ℝ, 0 ≤ K ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ,
      ∀ x : ℂ, |(m : ℝ) ^ 2 * t * x.im| ≤ 2 * π / 3 →
      ‖n77_aa3_F m ζ t z α x‖ ≤ K * Real.exp ((z10_V α ((m : ℂ) ^ 2 * t * x)).re /
        ((m : ℝ) ^ 2 * t) + 2 * |((m : ℂ) ^ 2 * t * x).re|) := by
  have hπ := Real.pi_pos
  obtain ⟨t₀, C, ht₀, hC⟩ :=
    (n77_aa2_P399b hodd hζ (y₁ := 2 * π / 3) (by positivity) (by linarith)).2.2
  refine ⟨m * (|C| * 2), min t₀ (1 / (|C| + 1)), by positivity,
    lt_min ht₀ (by positivity), fun t ht htt z hz α x hx ↦ ?_⟩
  have ht1 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / (|C| + 1) := htt.trans (min_le_right _ _)
  have hCt : |C| * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht2; nlinarith [abs_nonneg C]
  set X := (m : ℂ) ^ 2 * t * x with hXd
  set E := Real.exp ((z10_V α X).re / ((m : ℝ) ^ 2 * t) + 2 * |X.re|) with hE
  rw [n77_aa3_F]
  refine (norm_sum_le _ _).trans ?_
  rw [show (m : ℝ) * (|C| * 2) * E = ∑ r ∈ range m, |C| * 2 * E by
    rw [sum_const, card_range, nsmul_eq_mul]; ring]
  refine sum_le_sum fun r hr ↦ ?_
  obtain ⟨⟨η, hη, hf⟩, ha⟩ := hC t ht ht1 z hz α r (mem_range.1 hr) x hx
  rw [hf, norm_mul, norm_mul, Complex.norm_exp]
  have hre : (z10_V α X / ((m : ℂ) ^ 2 * t)).re = (z10_V α X).re / ((m : ℝ) ^ 2 * t) := by
    rw [show ((m : ℂ) ^ 2 * t) = (((m : ℝ) ^ 2 * t : ℝ) : ℂ) by push_cast; ring,
      div_ofReal_re]
  rw [hre]
  have h1 : ‖1 + η‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_one]; nlinarith [le_abs_self C, abs_nonneg C])
  have h2 : Real.exp (2 * max (-X.re) 0) ≤ Real.exp (2 * |X.re|) := by
    gcongr; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hC0 : C ≤ |C| := le_abs_self C
  have ha' : ‖z ^ r * z8_a m ζ r X‖ ≤ |C| * Real.exp (2 * |X.re|) :=
    ha.trans (by gcongr)
  calc Real.exp ((z10_V α X).re / ((m : ℝ) ^ 2 * t)) * ‖z ^ r * z8_a m ζ r X‖ * ‖1 + η‖ ≤
      Real.exp ((z10_V α X).re / ((m : ℝ) ^ 2 * t)) * (|C| * Real.exp (2 * |X.re|)) * 2 := by
        gcongr
    _ = |C| * 2 * E := by rw [hE, Real.exp_add]; ring

/-- For fixed `t`, `|F(x)| ≤ C/(1 + (Re x)²)` on `|Im x| ≤ 2π/(3T)`. -/
theorem n77_aa3_decay {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, ∃ C : ℝ,
      ∀ x : ℂ, |x.im| ≤ 2 * π / 3 / ((m : ℝ) ^ 2 * t) →
        ‖n77_aa3_F m ζ t z α x‖ ≤ C / (1 + x.re ^ 2) := by
  obtain ⟨K, t₀, hK, ht₀, hb⟩ := n77_aa3_bound hodd hζ
  refine ⟨t₀, ht₀, fun t ht htt z hz α ↦ ?_⟩
  have hm := hodd.pos
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  obtain ⟨A, B, hAB⟩ := n77_aa3_re_V_le α
  obtain ⟨M, hM⟩ := n77_aa3_exp_quad (A / T) (|B| + 2 * T) (3 / 8 * T) (by positivity)
  refine ⟨K * M, fun x hx ↦ ?_⟩
  have hTc' : (m : ℂ) ^ 2 * t = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  have hTc : (m : ℂ) ^ 2 * t * x = ((T * x.re : ℝ) : ℂ) + ((T * x.im : ℝ) : ℂ) * I := by
    rw [hTc']; apply Complex.ext <;> simp
  have hxi : |T * x.im| ≤ 2 * π / 3 := by
    rw [abs_mul, abs_of_pos hT]; rwa [le_div_iff₀' hT] at hx
  have h := hb t ht htt z hz α x (by rw [← hTd]; exact hxi)
  rw [hTc, ← hTd] at h
  have hre : (((T * x.re : ℝ) : ℂ) + ((T * x.im : ℝ) : ℂ) * I).re = T * x.re := by simp
  rw [hre] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) (hM x.re)) hK
  have h1 := hAB (T * x.re) (T * x.im) hxi
  rw [abs_mul, abs_of_pos hT] at h1 ⊢
  have h2 : (z10_V α (((T * x.re : ℝ) : ℂ) + ((T * x.im : ℝ) : ℂ) * I)).re / T ≤
      (A + B * (T * |x.re|) - 3 / 8 * (T * x.re) ^ 2) / T :=
    div_le_div_of_nonneg_right h1 hT.le
  have h3 : (A + B * (T * |x.re|) - 3 / 8 * (T * x.re) ^ 2) / T =
      A / T + B * |x.re| - 3 / 8 * T * x.re ^ 2 := by field_simp
  have h4 : B * |x.re| ≤ |B| * |x.re| :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _)
  have h5 : (|B| + 2 * T) * |x.re| = |B| * |x.re| + 2 * T * |x.re| := by ring
  have h6 : 3 / 8 * T * x.re ^ 2 = 3 / 8 * T * x.re ^ 2 := rfl
  linarith

/-- `A(v, τ) = e^{−V_α(X* + v)/τ}F((X* + v)/Re τ)` with `t = Re τ/m²`. -/
def n77_aa3_A (m : ℕ) (ζ z : ℂ) (α : ℝ) (Xs : ℂ) (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (-z10_V α (Xs + v) / τ) * n77_aa3_F m ζ (τ.re / (m : ℝ) ^ 2) z α ((Xs + v) / (τ.re : ℂ))

set_option maxHeartbeats 1000000 in
-- the hypotheses of Lemma P188 are checked in one context
/-- **Laplace's method** on `|s − s*| ≤ 1` of the line `Im X = y*` (Lemma P188 of v189). -/
theorem n77_aa3_window {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    {Xs : ℂ} (hU1 : z8_U1 Xs = -(2 * π * I * α)) (hy : |Xs.im| ≤ 2 * π / 3)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ C T₁ : ℝ, 0 < T₁ ∧ ∀ t : ℝ, 0 < t → (m : ℝ) ^ 2 * t < T₁ → ∃ e : ℂ,
      ‖e‖ ≤ C * ((m : ℝ) ^ 2 * t) ∧
      ∫ x in (Xs.re - 1) / ((m : ℝ) ^ 2 * t)..(Xs.re + 1) / ((m : ℝ) ^ 2 * t),
        n77_aa3_F m ζ t z α (x + ((Xs.im / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) =
        (((m : ℝ) ^ 2 * t : ℝ) : ℂ)⁻¹ *
          (2 * π * (((m : ℝ) ^ 2 * t : ℝ) : ℂ) / (-z8_U2 Xs)) ^ (1 / 2 : ℂ) *
          cexp (z10_V α Xs / (((m : ℝ) ^ 2 * t : ℝ) : ℂ)) * (z10_aS m ζ z Xs 0 + e) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  set s₀ := Xs.re with hs₀
  set y₀ := Xs.im with hy₀
  have hXs : Xs = (s₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im Xs).symm
  have hy₀π : |y₀| < π := by linarith
  have hy1 : (0 : ℝ) ≤ 2 * π / 3 := by positivity
  have hy2 : 2 * π / 3 < π := by linarith
  obtain ⟨C₁, hC₁⟩ := n77_aa2_P300b_all hodd hζ hy1 hy2
  obtain ⟨Ca, hCa⟩ := n77_aa2_a_bound hodd hζ hy1 hy2
  set T₀ : ℝ := min 1 (1 / (|C₁| + 1)) with hT₀
  have hT₀0 : 0 < T₀ := lt_min one_pos (by positivity)
  set 𝒯 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ T₀} with h𝒯
  set Ba : ℝ := (|Ca| + 1) * Real.exp (2 * (|s₀| + 1)) with hBa
  set K : ℝ := m * (2 * Ba * (|C₁| + 1)) with hK
  have hτeq : ∀ τ ∈ 𝒯, τ = ((τ.re : ℝ) : ℂ) := fun τ hτ ↦ Complex.ext (by simp) (by simp [hτ.1])
  -- the open set
  set S : Set ℂ := {v | Xs + v ∈ z10_St} with hS
  have hSo : IsOpen S := z10_isOpen_St.preimage (continuous_const.add continuous_id)
  have hSv : ∀ v : ℝ, ((v : ℂ)) ∈ S := fun v ↦ by
    change |(Xs + v).im| < π; simpa using hy₀π
  have hS0 : (0 : ℂ) ∈ S := by simpa using hSv 0
  have haD : DifferentiableOn ℂ (z10_aS m ζ z Xs) S := fun v hv ↦ by
    change DifferentiableWithinAt ℂ (fun v ↦ ∑ r ∈ range m, z ^ r * z8_a m ζ r (Xs + v)) S v
    refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).differentiableWithinAt
    exact (((n77_aa2_a_diff hodd hζ r).differentiableAt (z10_isOpen_St.mem_nhds hv)).comp v
      ((differentiableAt_const _).add differentiableAt_id)).const_mul _
  have hΨd : ∀ v ∈ S, HasDerivAt (z10_Ψ α Xs) (2 * π * I * α + z8_U1 (Xs + v)) v :=
    fun v hv ↦ (HasDerivAt.comp_const_add Xs v (z10_hasDerivAt_V α hv)).sub_const _
  have hVc : ∀ v : ℝ, ContinuousAt (fun v : ℝ ↦ z10_V α (Xs + v)) v := fun v ↦
    ContinuousAt.comp (g := z10_V α) (f := fun v : ℝ ↦ Xs + v)
      (z10_hasDerivAt_V α (hSv v)).differentiableAt.continuousAt (by fun_prop)
  -- hypotheses of Lemma P188
  have hΨc : ContinuousOn (fun v : ℝ ↦ z10_Ψ α Xs v) (Icc (-1) 1) := fun v _ ↦
    ((hVc v).sub continuousAt_const).continuousWithinAt
  have hac : ContinuousOn (fun v : ℝ ↦ z10_aS m ζ z Xs v) (Icc (-1) 1) := fun v _ ↦
    ((haD.differentiableAt (hSo.mem_nhds (hSv v))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hΨa : AnalyticAt ℂ (z10_Ψ α Xs) 0 :=
    DifferentiableOn.analyticAt (fun v hv ↦ (hΨd v hv).differentiableAt
      |>.differentiableWithinAt) (hSo.mem_nhds hS0)
  have haa : AnalyticAt ℂ (z10_aS m ζ z Xs) 0 := haD.analyticAt (hSo.mem_nhds hS0)
  have hΨ0 : z10_Ψ α Xs 0 = 0 := by simp [z10_Ψ]
  have hΨ1 : deriv (z10_Ψ α Xs) 0 = 0 := by
    rw [(hΨd 0 hS0).deriv, add_zero, hU1]; ring
  have hΨ2 : deriv (deriv (z10_Ψ α Xs)) 0 = -(-z8_U2 Xs) := by
    have hev : deriv (z10_Ψ α Xs) =ᶠ[𝓝 0] fun v ↦ 2 * π * I * α + z8_U1 (Xs + v) := by
      filter_upwards [hSo.mem_nhds hS0] with v hv using (hΨd v hv).deriv
    rw [hev.deriv_eq]
    have hd := (HasDerivAt.comp_const_add Xs 0
      (z10_hasDerivAt_U1 (by rw [add_zero]; change |Xs.im| < π; exact hy₀π))).const_add
        (2 * π * I * α)
    rw [hd.deriv, add_zero, neg_neg]
  have hT0 : ∀ τ ∈ 𝒯, τ ≠ 0 := fun τ hτ h ↦ by
    have := hτ.2.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hT : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ 1 →
      (z10_Ψ α Xs v / τ).re ≤ -(3 / 8) * v ^ 2 / ‖τ‖ := fun τ hτ v _ ↦ by
    rw [hτeq τ hτ, div_ofReal_re, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le,
      div_le_div_iff_of_pos_right hτ.2.1]
    have h := n77_aa3_line_le hU1 hy (s₀ + v)
    have e : ((s₀ + v : ℝ) : ℂ) + y₀ * I = Xs + v := by rw [hXs]; push_cast; ring
    rw [e] at h
    rw [z10_Ψ, sub_re]
    have : (s₀ + v - s₀) ^ 2 = v ^ 2 := by ring
    rw [this] at h
    linarith
  have hAc : ∀ τ ∈ 𝒯, ContinuousOn (fun v : ℝ ↦ n77_aa3_A m ζ z α Xs v τ) (Icc (-1) 1) :=
    fun τ hτ v _ ↦ by
      have ht : 0 < τ.re / (m : ℝ) ^ 2 := div_pos hτ.2.1 (by positivity)
      have hmem : (Xs + v) / (τ.re : ℂ) ∈ n76_strip m (τ.re / (m : ℝ) ^ 2) := by
        change |(m : ℝ) ^ 2 * (τ.re / (m : ℝ) ^ 2) * ((Xs + v) / (τ.re : ℂ)).im| < π
        rw [div_ofReal_im]
        have : (m : ℝ) ^ 2 * (τ.re / (m : ℝ) ^ 2) * ((Xs + v).im / τ.re) = (Xs + v).im := by
          have := hτ.2.1.ne'
          field_simp
        rw [this]; simpa using hy₀π
      have h2 : ContinuousAt (fun v : ℝ ↦ n77_aa3_F m ζ (τ.re / (m : ℝ) ^ 2) z α
          ((Xs + v) / (τ.re : ℂ))) v :=
        ContinuousAt.comp (f := fun v : ℝ ↦ (Xs + v) / (τ.re : ℂ))
          ((n77_aa3_F_diff hodd hζ.pow_eq_one ht z α).differentiableAt
          ((n76_isOpen_strip m _).mem_nhds hmem)).continuousAt (by fun_prop)
      exact (((hVc v).neg.div_const τ).cexp.mul h2).continuousWithinAt
  have hAK : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ 1 →
      ‖n77_aa3_A m ζ z α Xs v τ - z10_aS m ζ z Xs v‖ ≤ K * ‖τ‖ := fun τ hτ v hv ↦ by
    set T := τ.re with hTd
    have hT0' : 0 < T := hτ.2.1
    have hT1 : T ≤ 1 := hτ.2.2.trans (min_le_left _ _)
    set t := T / (m : ℝ) ^ 2 with htd
    have ht : 0 < t := div_pos hT0' (by positivity)
    have htT : t ≤ T := by
      rw [htd, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      nlinarith
    have hmt : (m : ℝ) ^ 2 * t ≤ 1 := by rw [htd]; field_simp; exact hT1
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hTc0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
    have hτT : (m : ℂ) ^ 2 * (t : ℂ) = τ := by
      rw [hτeq τ hτ, ← hTd, htd]; push_cast; field_simp
    have hX : (m : ℂ) ^ 2 * (t : ℂ) * ((Xs + v) / (T : ℂ)) = Xs + v := by
      rw [htd]; push_cast; field_simp
    rw [abs_le] at hv
    have hXim : |((m : ℂ) ^ 2 * (t : ℂ) * ((Xs + v) / (T : ℂ))).im| ≤ 2 * π / 3 := by
      rw [hX]; simpa using hy
    have hterm : ∀ r ∈ range m, ‖z ^ r * (cexp (-z8_U (Xs + v) / τ) *
        z8_f m ζ t r ((Xs + v) / (T : ℂ)) - z8_a m ζ r (Xs + v))‖ ≤
        2 * Ba * (|C₁| + 1) * T := fun r hr ↦ by
      obtain ⟨E, hE, hf⟩ := hC₁ t ht hmt r (mem_range.1 hr) _ hXim
      rw [hf, hX, hτT, norm_mul, norm_pow, hz, one_pow, one_mul]
      have h1 : cexp (-z8_U (Xs + v) / τ) * (cexp (z8_U (Xs + v) / τ) *
          z8_a m ζ r (Xs + v) * cexp E) - z8_a m ζ r (Xs + v) =
          z8_a m ζ r (Xs + v) * (cexp E - 1) := by
        have : cexp (-z8_U (Xs + v) / τ) * cexp (z8_U (Xs + v) / τ) = 1 := by
          rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
        linear_combination (z8_a m ζ r (Xs + v) * cexp E) * this
      rw [h1, norm_mul]
      have hE1 : ‖E‖ ≤ 1 := by
        refine hE.trans ?_
        have : |C₁| * t ≤ |C₁| * T₀ := by gcongr; exact htT.trans hτ.2.2
        have h2 : |C₁| * T₀ ≤ 1 := by
          have : T₀ ≤ 1 / (|C₁| + 1) := min_le_right _ _
          rw [le_div_iff₀ (by positivity)] at this
          nlinarith [abs_nonneg C₁]
        nlinarith [le_abs_self C₁, abs_nonneg C₁]
      have h3 := norm_exp_sub_one_le hE1
      have h4 : ‖z8_a m ζ r (Xs + v)‖ ≤ Ba := by
        have := hCa r (mem_range.1 hr) (Xs + v) (by simpa using hy)
        refine this.trans ?_
        rw [hBa]
        have hmx : max (-(Xs + v).re) 0 ≤ |s₀| + 1 := by
          refine max_le ?_ (by positivity)
          simp only [add_re, ofReal_re]
          have := neg_abs_le s₀
          linarith
        have : Real.exp (2 * max (-(Xs + v).re) 0) ≤ Real.exp (2 * (|s₀| + 1)) := by
          gcongr
        calc Ca * Real.exp (2 * max (-(Xs + v).re) 0) ≤
            |Ca| * Real.exp (2 * max (-(Xs + v).re) 0) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
          _ ≤ (|Ca| + 1) * Real.exp (2 * (|s₀| + 1)) := by gcongr; linarith
      have h5 : ‖E‖ ≤ (|C₁| + 1) * T := by
        refine hE.trans ?_
        nlinarith [le_abs_self C₁, abs_nonneg C₁]
      calc ‖z8_a m ζ r (Xs + v)‖ * ‖cexp E - 1‖ ≤ Ba * (2 * ((|C₁| + 1) * T)) := by
            gcongr; exact h3.trans (by linarith)
        _ = _ := by ring
    have hexp : cexp (-z10_V α (Xs + v) / τ) * cexp (2 * π * I * α * ((Xs + v) / (T : ℂ))) =
        cexp (-z8_U (Xs + v) / τ) := by
      rw [← Complex.exp_add, hτeq τ hτ, ← hTd, z10_V]
      congr 1
      have : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
      field_simp
      ring
    have hsum : n77_aa3_A m ζ z α Xs v τ - z10_aS m ζ z Xs v = ∑ r ∈ range m,
        z ^ r * (cexp (-z8_U (Xs + v) / τ) * z8_f m ζ t r ((Xs + v) / (T : ℂ)) -
          z8_a m ζ r (Xs + v)) := by
      rw [n77_aa3_A, n77_aa3_F, ← hTd, ← htd, z10_aS, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [n76_f, ← hexp]
      ring
    have hn : ‖τ‖ = T := by
      conv_lhs => rw [hτeq τ hτ]
      rw [Complex.norm_real, Real.norm_of_nonneg hT0'.le]
    rw [hsum, hn]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, hK]; ring
  obtain ⟨C, hC⟩ := lemmaP188 (Ψ := z10_Ψ α Xs) (a := z10_aS m ζ z Xs)
    (A := n77_aa3_A m ζ z α Xs) (β := -z8_U2 Xs) (T := 𝒯) one_pos
    (by norm_num : (0 : ℝ) < 3 / 8) hΨc hac hΨa haa hΨ0 hΨ1 hΨ2 hT0 hT hAc hAK
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hCε⟩ := hC
  refine ⟨C, min ε T₀, lt_min hε hT₀0, fun t ht htT ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0' : 0 < T := by positivity
  have hτ : ((T : ℝ) : ℂ) ∈ 𝒯 := ⟨by simp, by simpa using hT0', by
    simpa using (htT.trans_le (min_le_right _ _)).le⟩
  have hdist : dist ((T : ℝ) : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hT0'.le]
    exact htT.trans_le (min_le_left _ _)
  obtain ⟨-, e, he, hI⟩ := hCε hdist hτ
  refine ⟨e, by simpa [Real.norm_of_nonneg hT0'.le] using he, ?_⟩
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
  have hpt : ∀ v : ℝ, n77_aa3_A m ζ z α Xs v (T : ℂ) * cexp (z10_Ψ α Xs v / (T : ℂ)) =
      cexp (-z10_V α Xs / T) *
        n77_aa3_F m ζ t z α (((v / T + s₀ / T : ℝ) : ℂ) + ((y₀ / T : ℝ) : ℂ) * I) := by
    intro v
    have h1 : (T : ℂ).re / (m : ℝ) ^ 2 = t := by
      rw [ofReal_re, hTd]; field_simp
    have h2 : (Xs + v) / ((T : ℂ).re : ℂ) =
        ((v / T + s₀ / T : ℝ) : ℂ) + ((y₀ / T : ℝ) : ℂ) * I := by
      rw [ofReal_re, hXs]; push_cast; field_simp; ring
    rw [n77_aa3_A, h1, h2, z10_Ψ, mul_comm, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hint : ∫ v in (-1 : ℝ)..1, n77_aa3_A m ζ z α Xs v (T : ℂ) *
        cexp (z10_Ψ α Xs v / (T : ℂ)) =
      cexp (-z10_V α Xs / T) * ((T : ℂ) *
        ∫ x in (s₀ - 1) / T..(s₀ + 1) / T, n77_aa3_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add
        (f := fun x : ℝ ↦ n77_aa3_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)) hT0'.ne',
      Complex.real_smul]
    congr 3 <;> ring
  rw [hint] at hI
  have hE1 : cexp (z10_V α Xs / T) * cexp (-z10_V α Xs / T) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  set J := ∫ x in (s₀ - 1) / T..(s₀ + 1) / T, n77_aa3_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)
  calc J = (cexp (z10_V α Xs / T) * cexp (-z10_V α Xs / T)) * ((T : ℂ)⁻¹ * (T : ℂ)) * J := by
        rw [hE1, inv_mul_cancel₀ hTc]; ring
    _ = (T : ℂ)⁻¹ * cexp (z10_V α Xs / T) * (cexp (-z10_V α Xs / T) * ((T : ℂ) * J)) := by ring
    _ = _ := by rw [hI]; ring

/-- A Gaussian bound on a line integral. -/
theorem n77_aa3_gauss {T L c s₀ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hL : 0 ≤ L) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, ‖g x‖ ≤ L * Real.exp ((c - (T * x - s₀) ^ 2 / 4) / T + 2 * |T * x|)) :
    ‖∫ x, g x‖ ≤ L * Real.exp (c / T + 2 * |s₀| + 8) * √(8 * π / T) := by
  have hb : ∀ x : ℝ, ‖g x‖ ≤ L * Real.exp (c / T + 2 * |s₀| + 8) *
      Real.exp (-(T / 8) * (x - s₀ / T) ^ 2) := by
    intro x
    refine (hg x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL
    have e : (T / 8) * (x - s₀ / T) ^ 2 = (T * x - s₀) ^ 2 / (8 * T) := by
      field_simp
    have h1 : |T * x| ≤ |s₀| + |T * x - s₀| := by
      have := abs_add_le (T * x - s₀) s₀
      rw [sub_add_cancel] at this; linarith
    have h2 : 2 * |T * x - s₀| ≤ (T * x - s₀) ^ 2 / (8 * T) + 8 * T := by
      have e2 : (T * x - s₀) ^ 2 / (8 * T) + 8 * T = ((T * x - s₀) ^ 2 + 64 * T ^ 2) / (8 * T) := by
        field_simp; ring
      rw [e2, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|T * x - s₀| - 8 * T), sq_abs (T * x - s₀)]
    have e3 : (c - (T * x - s₀) ^ 2 / 4) / T = c / T - 2 * ((T * x - s₀) ^ 2 / (8 * T)) := by
      field_simp; ring
    rw [neg_mul, e, e3]
    linarith
  have hint : Integrable (fun x : ℝ ↦ L * Real.exp (c / T + 2 * |s₀| + 8) *
      Real.exp (-(T / 8) * (x - s₀ / T) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (s₀ / T)).const_mul _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hb)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (fun x ↦ Real.exp (-(T / 8) * x ^ 2)),
    integral_gaussian]
  congr 2
  field_simp

end MockTheta.N77
