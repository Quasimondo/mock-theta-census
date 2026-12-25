module

public import MockTheta.N9T249b
public import QSeries.Analytic.LaplaceQuad
import Mathlib.Tactic

/-!
# v237 Theorem 249: the window at the saddle

On `|v| ≤ δ`, `X = X* + v = m²t·x`: by Lemma P300 (b) of v231 (`z8_P300b`),
`G(x) = e^{U(X)/T} Q(v)` with
`Q(v) = Σ_r ζ^r 𝔞_r(X)(1 − e^{−v/m}e^{−rt})e^{E_r}`, `|E_r| ≤ Ct` (`n9_Q_eq`), and

  `|Q(v) − ((1/m)A₀′(X*) v² + t B₁)| ≤ C(|v|³ + t|v| + t²)`  (`n9_Q_bound`)

when `A₀(X*) = 0`, where `A₀(X) = Σ_r ζ^r 𝔞_r(X)` (`n9_A0`) and `B₁ = Σ_r r ζ^r 𝔞_r(X*)`
(`n9_B` at `0`). Laplace's method in the form `QSeries.Analytic.laplace_quad` then gives
`∫ G = (2πT/β)^{1/2} e^{π²/(60T)} ((1/(mβ))A₀′(X*) + B₁/m²) + O(T e^{π²/(60T)})` over the window
(`n9_window`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N9

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.Z2 QSeries.Analytic

/-- `A₀(X* + v) = Σ_r ζ^r 𝔞_r(X* + v)`. -/
def n9_A0 (m : ℕ) (ζ : ℂ) (v : ℂ) : ℂ := ∑ r ∈ range m, ζ ^ r * z8_a m ζ r (z8_Xs + v)

/-- `B(X* + v) = Σ_r r ζ^r 𝔞_r(X* + v)`. -/
def n9_B (m : ℕ) (ζ : ℂ) (v : ℂ) : ℂ :=
  ∑ r ∈ range m, (r : ℂ) * (ζ ^ r * z8_a m ζ r (z8_Xs + v))

/-- `Q(v) = e^{−U(X* + v)/T} G((X* + v)/T)`, `T = m²t`. -/
def n9_Q (m : ℕ) (ζ : ℂ) (y t : ℝ) (v : ℝ) : ℂ :=
  cexp (-z8_U (z8_Xs + v) / ((m : ℂ) ^ 2 * t)) *
    n9_G m ζ y t (((z8_Xs + v) / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ)

/-- `‖e^w − 1‖ ≤ e‖w‖` for `‖w‖ ≤ 1`. -/
lemma n9_exp_sub_one {w : ℂ} {B : ℝ} (hw : ‖w‖ ≤ B) :
    ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp B := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one] at h
  exact h.trans (by gcongr)

/-- The term `r` of `Q` against `(1 − e^{−v/m})𝔞 + rt𝔞`. -/
lemma n9_term {ar E : ℂ} {v t Ca C₁ : ℝ} {m r : ℕ} (hm : 0 < m) (hr : r < m)
    (hCa : 0 ≤ Ca) (hC₁ : 0 ≤ C₁) (har : ‖ar‖ ≤ Ca) (hE : ‖E‖ ≤ C₁ * t) (hC₁t : C₁ * t ≤ 1)
    (hv : |v| ≤ 1) (ht : 0 ≤ t) (hmt : m * t ≤ 1) :
    ‖ar * (1 - cexp (-(v : ℂ) / m - r * t)) * cexp E - (1 - cexp (-(v : ℂ) / m)) * ar -
        r * t * ar‖ ≤ Ca * (Real.exp 3 * (C₁ + 1) * (m : ℝ) ^ 2) * (t * |v| + t ^ 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrm : (r : ℝ) ≤ m := by exact_mod_cast hr.le
  set w₁ : ℂ := -(v : ℂ) / m with hw₁
  set w₂ : ℂ := -((r : ℂ) * t) with hw₂
  have hn1 : ‖w₁‖ ≤ |v| := by
    rw [hw₁, norm_div, norm_neg, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg v) hm'
  have hn2 : ‖w₂‖ ≤ m * t := by
    rw [hw₂, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ht]
    gcongr
  have hn1' : ‖w₁‖ ≤ 1 := hn1.trans hv
  have hn2' : ‖w₂‖ ≤ 1 := hn2.trans hmt
  have hn12 : ‖w₁ + w₂‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have e : ar * (1 - cexp (-(v : ℂ) / m - r * t)) * cexp E - (1 - cexp (-(v : ℂ) / m)) * ar -
      r * t * ar = ar * (1 - cexp (w₁ + w₂)) * (cexp E - 1) -
      ar * (cexp w₁ - 1) * (cexp w₂ - 1) - ar * (cexp w₂ - 1 - w₂) := by
    rw [Complex.exp_add, show -(v : ℂ) / m - r * t = w₁ + w₂ by rw [hw₁, hw₂]; ring,
      Complex.exp_add]
    rw [hw₂]; ring
  have b1 : ‖1 - cexp (w₁ + w₂)‖ ≤ (|v| + m * t) * Real.exp 2 := by
    rw [← norm_neg, neg_sub]
    refine (n9_exp_sub_one hn12).trans ?_
    gcongr
    exact (norm_add_le _ _).trans (add_le_add hn1 hn2)
  have b2 : ‖cexp E - 1‖ ≤ C₁ * t * Real.exp 1 := by
    refine (n9_exp_sub_one (hE.trans hC₁t)).trans ?_
    gcongr
  have b3 : ‖cexp w₁ - 1‖ ≤ |v| * Real.exp 1 := (n9_exp_sub_one hn1').trans (by gcongr)
  have b4 : ‖cexp w₂ - 1‖ ≤ m * t * Real.exp 1 := (n9_exp_sub_one hn2').trans (by gcongr)
  have b5 : ‖cexp w₂ - 1 - w₂‖ ≤ (m * t) ^ 2 * Real.exp 1 := by
    refine (norm_exp_sub_one_sub_le w₂).trans ?_
    gcongr
  have he1 : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have he2 : Real.exp 2 * Real.exp 1 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have he11 : Real.exp 1 * Real.exp 1 ≤ Real.exp 3 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
  have hv0 := abs_nonneg v
  have hmt0 : 0 ≤ (m : ℝ) * t := by positivity
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hE3 : 0 < Real.exp 3 := Real.exp_pos 3
  have t1 : ‖ar‖ * ‖1 - cexp (w₁ + w₂)‖ * ‖cexp E - 1‖ ≤
      Ca * (Real.exp 3 * C₁ * (m : ℝ) ^ 2) * (t * |v| + t ^ 2) := by
    calc ‖ar‖ * ‖1 - cexp (w₁ + w₂)‖ * ‖cexp E - 1‖ ≤
          Ca * ((|v| + m * t) * Real.exp 2) * (C₁ * t * Real.exp 1) := by gcongr
      _ = Ca * (Real.exp 3 * C₁) * (t * |v| + m * t ^ 2) := by rw [← he2]; ring
      _ ≤ Ca * (Real.exp 3 * C₁) * ((m : ℝ) ^ 2 * (t * |v| + t ^ 2)) := by
          gcongr
          nlinarith [mul_nonneg ht hv0, sq_nonneg t, sq_nonneg ((m : ℝ) - 1)]
      _ = _ := by ring
  have t2 : ‖ar‖ * ‖cexp w₁ - 1‖ * ‖cexp w₂ - 1‖ ≤
      Ca * (Real.exp 3 * (m : ℝ) ^ 2) * (t * |v|) := by
    calc ‖ar‖ * ‖cexp w₁ - 1‖ * ‖cexp w₂ - 1‖ ≤
          Ca * (|v| * Real.exp 1) * (m * t * Real.exp 1) := by gcongr
      _ = Ca * (Real.exp 1 * Real.exp 1) * m * (t * |v|) := by ring
      _ ≤ Ca * Real.exp 3 * (m : ℝ) ^ 2 * (t * |v|) := by
          gcongr
          nlinarith
      _ = _ := by ring
  have t3 : ‖ar‖ * ‖cexp w₂ - 1 - w₂‖ ≤ Ca * (Real.exp 3 * (m : ℝ) ^ 2) * t ^ 2 := by
    calc ‖ar‖ * ‖cexp w₂ - 1 - w₂‖ ≤ Ca * ((m * t) ^ 2 * Real.exp 1) := by gcongr
      _ ≤ Ca * ((m * t) ^ 2 * Real.exp 3) := by gcongr
      _ = _ := by ring
  have hpos : 0 ≤ Ca * (Real.exp 3 * C₁ * (m : ℝ) ^ 2) * (t * |v| + t ^ 2) := by positivity
  nlinarith [mul_nonneg ht hv0, sq_nonneg t]

/-- The representation of `Q` by Lemma P300 (b). -/
theorem n9_Q_eq {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, 0 < t → ∀ v : ℝ, |v| ≤ 1 / 5 → ∃ E : ℕ → ℂ,
      (∀ r, r < m → ‖E r‖ ≤ C₁ * t) ∧
      n9_Q m ζ y t v = ∑ r ∈ range m, ζ ^ r * z8_a m ζ r (z8_Xs + v) *
        (1 - cexp (-(v : ℂ) / m - r * t)) * cexp (E r) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hXs := z8_Xs_bounds
  obtain ⟨C₁, hC₁⟩ := z8_P300b hodd hζ
  refine ⟨|C₁|, abs_nonneg _, fun t ht v hv ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = (T : ℂ) := by rw [hTd]; push_cast; ring
  have hTc0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  set x : ℂ := (((z8_Xs + v) / T : ℝ) : ℂ) with hx
  have hX : (m : ℂ) ^ 2 * (t : ℂ) * x = (z8_Xs : ℂ) + v := by
    rw [hTc, hx]; push_cast; field_simp
  rw [abs_le] at hv
  have hXre : 0 ≤ ((m : ℂ) ^ 2 * (t : ℂ) * x).re := by rw [hX]; simp; linarith
  have hXim : |((m : ℂ) ^ 2 * (t : ℂ) * x).im| ≤ 1 := by rw [hX]; simp
  have hex : ∀ r, ∃ E : ℂ, r < m → ‖E‖ ≤ |C₁| * t ∧
      z8_f m ζ t r x = cexp (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
        z8_a m ζ r ((m : ℂ) ^ 2 * t * x) * cexp E := fun r ↦ by
    by_cases hr : r < m
    · obtain ⟨E, hE, hf⟩ := hC₁ t ht r hr x hXre hXim
      exact ⟨E, fun _ ↦ ⟨hE.trans (by gcongr; exact le_abs_self _), hf⟩⟩
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose E hE using hex
  refine ⟨E, fun r hr ↦ (hE r hr).1, ?_⟩
  have hye := z8_y_eq hm hy0 hy
  have hyinv : (y : ℂ)⁻¹ = cexp ((z8_Xs : ℂ) / m) := by
    rw [hye, ← Complex.ofReal_inv, ← Real.exp_neg, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [n9_Q, n9_G, ← hx, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [(hE r (mem_range.1 hr)).2, hX]
  have h1 : cexp (-z8_U (z8_Xs + v) / ((m : ℂ) ^ 2 * t)) *
      cexp (z8_U (z8_Xs + v) / ((m : ℂ) ^ 2 * t)) = 1 := by
    rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
  have h2 : (y : ℂ)⁻¹ * cexp (-((m * x + r) * t)) = cexp (-(v : ℂ) / m - r * t) := by
    rw [hyinv, ← Complex.exp_add]
    congr 1
    have : (m : ℂ) * x * t = ((z8_Xs : ℂ) + v) / m := by
      rw [eq_div_iff hmc, ← hX]; ring
    linear_combination -this
  rw [h2]
  linear_combination (ζ ^ r * (1 - cexp (-(v : ℂ) / m - r * t)) *
    z8_a m ζ r (z8_Xs + v) * cexp (E r)) * h1

lemma n9_diffOn_a {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) (r : ℕ) :
    DifferentiableOn ℂ (fun v : ℂ ↦ z8_a m ζ r (z8_Xs + v))
      {v | 0 < ((z8_Xs : ℂ) + v).re} := fun v hv ↦
  ((z8_differentiableAt_a hm hζ1 r hv).comp v
    ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt

lemma n9_isOpen_S : IsOpen {v : ℂ | 0 < ((z8_Xs : ℂ) + v).re} :=
  isOpen_lt continuous_const (continuous_re.comp (continuous_const.add continuous_id))

lemma n9_zero_mem_S : (0 : ℂ) ∈ {v : ℂ | 0 < ((z8_Xs : ℂ) + v).re} := by
  have := z8_Xs_bounds
  change 0 < ((z8_Xs : ℂ) + 0).re; simp; linarith

lemma n9_analyticAt_A0 {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) :
    AnalyticAt ℂ (n9_A0 m ζ) 0 := by
  have hD : DifferentiableOn ℂ (n9_A0 m ζ) {v | 0 < ((z8_Xs : ℂ) + v).re} := by
    change DifferentiableOn ℂ (fun v ↦ ∑ r ∈ range m, ζ ^ r * z8_a m ζ r (z8_Xs + v)) _
    exact DifferentiableOn.fun_sum fun r _ ↦ (n9_diffOn_a hm hζ1 r).const_mul _
  exact hD.analyticAt (n9_isOpen_S.mem_nhds n9_zero_mem_S)

lemma n9_analyticAt_B {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) :
    AnalyticAt ℂ (n9_B m ζ) 0 := by
  have hD : DifferentiableOn ℂ (n9_B m ζ) {v | 0 < ((z8_Xs : ℂ) + v).re} := by
    change DifferentiableOn ℂ (fun v ↦ ∑ r ∈ range m,
      (r : ℂ) * (ζ ^ r * z8_a m ζ r (z8_Xs + v))) _
    exact DifferentiableOn.fun_sum fun r _ ↦
      ((n9_diffOn_a hm hζ1 r).const_mul _).const_mul _
  exact hD.analyticAt (n9_isOpen_S.mem_nhds n9_zero_mem_S)

/-- The amplitude near the saddle, when `A₀(X*) = 0`. -/
theorem n9_Q_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) (hA : n9_A0 m ζ 0 = 0) :
    ∃ δ₀ CR t₁ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 5 ∧ 0 ≤ CR ∧ 0 < t₁ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ v : ℝ, |v| ≤ δ₀ →
      ‖n9_Q m ζ y t v - (deriv (n9_A0 m ζ) 0 / m * (v : ℂ) ^ 2 + n9_B m ζ 0 * t)‖ ≤
        CR * (|v| ^ 3 + t * |v| + t ^ 2) := by
  have hm := hodd.pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hXs := z8_Xs_bounds
  obtain ⟨C₁, hC₁0, hC₁⟩ := n9_Q_eq hodd hζ hy0 hy
  obtain ⟨Ca', hCa'⟩ := z8_a_bound hodd hζ
  set Ca := |Ca'| with hCa
  have hCa0 : 0 ≤ Ca := abs_nonneg _
  obtain ⟨ρA, hρA, MA', hMA'⟩ := taylor_bound (n9_analyticAt_A0 hm hζ1) 2
  obtain ⟨ρB, hρB, MB', hMB'⟩ := taylor_bound (n9_analyticAt_B hm hζ1) 1
  set MA := |MA'| with hMA
  set MB := |MB'| with hMB
  set A1 := deriv (n9_A0 m ζ) 0 with hA1
  set K := Ca * (Real.exp 3 * (C₁ + 1) * (m : ℝ) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (1 / 5) (min ρA ρB), m * K + Real.exp 1 * MA + Real.exp 1 * ‖A1‖ + MB,
    1 / (C₁ + m), lt_min (by norm_num) (lt_min hρA hρB), min_le_left _ _, by positivity,
    by positivity, fun t ht ht1 v hv ↦ ?_⟩
  have hv5 : |v| ≤ 1 / 5 := hv.trans (min_le_left _ _)
  have hvA : |v| ≤ ρA := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvB : |v| ≤ ρB := hv.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hv1 : |v| ≤ 1 := hv5.trans (by norm_num)
  have hv0 := abs_nonneg v
  have hnv : ‖(v : ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hCm : 0 < C₁ + m := by positivity
  have hC₁t : C₁ * t ≤ 1 := by
    have h1 : (C₁ + m) * t ≤ 1 := by
      rw [le_div_iff₀ hCm] at ht1; linarith
    nlinarith
  have hmt : m * t ≤ 1 := by
    have h1 : (C₁ + m) * t ≤ 1 := by
      rw [le_div_iff₀ hCm] at ht1; linarith
    nlinarith
  obtain ⟨E, hE, hQ⟩ := hC₁ t ht v hv5
  rw [abs_le] at hv5
  -- the terms
  have har : ∀ r ∈ range m, ‖ζ ^ r * z8_a m ζ r (z8_Xs + v)‖ ≤ Ca := fun r hr ↦ by
    rw [norm_mul, norm_pow, hζ1, one_pow, one_mul]
    have := hCa' r (mem_range.1 hr) ((z8_Xs : ℂ) + v) (by simp; linarith) (by simp)
    exact this.trans (le_abs_self _)
  set c : ℂ := 1 - cexp (-(v : ℂ) / m) with hc
  have hsum : n9_Q m ζ y t v - c * n9_A0 m ζ v - t * n9_B m ζ v =
      ∑ r ∈ range m, (ζ ^ r * z8_a m ζ r (z8_Xs + v) *
        (1 - cexp (-(v : ℂ) / m - r * t)) * cexp (E r) -
        c * (ζ ^ r * z8_a m ζ r (z8_Xs + v)) -
        r * t * (ζ ^ r * z8_a m ζ r (z8_Xs + v))) := by
    rw [hQ, n9_A0, n9_B, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    ring
  have b1 : ‖n9_Q m ζ y t v - c * n9_A0 m ζ v - t * n9_B m ζ v‖ ≤
      m * K * (t * |v| + t ^ 2) := by
    rw [hsum]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun r hr ↦
      n9_term hm (mem_range.1 hr) hCa0 hC₁0 (har r hr) (hE r (mem_range.1 hr)) hC₁t hv1
        ht.le hmt).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, hK]
    ring
  -- `c A₀(v) − (A₀′/m) v²`
  have hw : ‖-(v : ℂ) / m‖ ≤ |v| := by
    rw [norm_div, norm_neg, hnv, Complex.norm_natCast]
    exact div_le_self hv0 hm'
  have hc1 : ‖c‖ ≤ |v| * Real.exp 1 := by
    rw [hc, ← norm_neg, neg_sub]
    exact (n9_exp_sub_one (hw.trans hv1)).trans (by gcongr)
  have hc2 : ‖c - (v : ℂ) / m‖ ≤ |v| ^ 2 * Real.exp 1 := by
    have h := norm_exp_sub_one_sub_le (-(v : ℂ) / m)
    have e : c - (v : ℂ) / m = -(cexp (-(v : ℂ) / m) - 1 - -(v : ℂ) / m) := by rw [hc]; ring
    rw [e, norm_neg]
    refine h.trans ?_
    gcongr
    exact hw.trans hv1
  have hTA : ‖n9_A0 m ζ v - A1 * v‖ ≤ MA * |v| ^ 2 := by
    have h := hMA' (v : ℂ) (by rw [hnv]; exact hvA)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one, pow_zero,
      mul_one, pow_one, hA, hnv] at h
    refine h.trans ?_
    gcongr
    exact le_abs_self _
  have hTB : ‖n9_B m ζ v - n9_B m ζ 0‖ ≤ MB * |v| := by
    have h := hMB' (v : ℂ) (by rw [hnv]; exact hvB)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, pow_one,
      hnv] at h
    refine h.trans ?_
    gcongr
    exact le_abs_self _
  have b2 : ‖c * n9_A0 m ζ v - A1 / m * (v : ℂ) ^ 2‖ ≤
      (Real.exp 1 * MA + Real.exp 1 * ‖A1‖) * |v| ^ 3 := by
    have e : c * n9_A0 m ζ v - A1 / m * (v : ℂ) ^ 2 =
        c * (n9_A0 m ζ v - A1 * v) + (c - (v : ℂ) / m) * (A1 * v) := by
      field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hnv]
    calc ‖c‖ * ‖n9_A0 m ζ v - A1 * v‖ + ‖c - (v : ℂ) / m‖ * (‖A1‖ * |v|) ≤
          |v| * Real.exp 1 * (MA * |v| ^ 2) + |v| ^ 2 * Real.exp 1 * (‖A1‖ * |v|) := by
          gcongr
      _ = _ := by ring
  have b3 : ‖(t : ℂ) * n9_B m ζ v - n9_B m ζ 0 * t‖ ≤ MB * (t * |v|) := by
    have e : (t : ℂ) * n9_B m ζ v - n9_B m ζ 0 * t = t * (n9_B m ζ v - n9_B m ζ 0) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc t * ‖n9_B m ζ v - n9_B m ζ 0‖ ≤ t * (MB * |v|) := by gcongr
      _ = _ := by ring
  have e : n9_Q m ζ y t v - (A1 / m * (v : ℂ) ^ 2 + n9_B m ζ 0 * t) =
      (n9_Q m ζ y t v - c * n9_A0 m ζ v - t * n9_B m ζ v) +
      (c * n9_A0 m ζ v - A1 / m * (v : ℂ) ^ 2) + ((t : ℂ) * n9_B m ζ v - n9_B m ζ 0 * t) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add b1 b2)) b3).trans ?_)
  have h3 : 0 ≤ |v| ^ 3 := by positivity
  have h4 : 0 ≤ t * |v| := by positivity
  have h5 : 0 ≤ t ^ 2 := by positivity
  have hMA0 : 0 ≤ MA := abs_nonneg _
  have hMB0 : 0 ≤ MB := abs_nonneg _
  have hmK : 0 ≤ m * K := by positivity
  have hEA : 0 ≤ Real.exp 1 * MA + Real.exp 1 * ‖A1‖ := by positivity
  nlinarith [mul_nonneg hmK h3, mul_nonneg hEA h4, mul_nonneg hEA h5, mul_nonneg hMB0 h3,
    mul_nonneg hMB0 h5]

/-- The cubic bound of the phase: `|Ψ(v) + (β/2)v²| ≤ C₃|v|³` near `0`. -/
theorem n9_Ψ_cubic : ∃ ρ C₃ : ℝ, 0 < ρ ∧ 0 ≤ C₃ ∧ ∀ v : ℝ, |v| ≤ ρ →
    ‖z8_Ψ v + z8_beta / 2 * (v : ℂ) ^ 2‖ ≤ C₃ * |v| ^ 3 := by
  set S : Set ℂ := {v | (z8_Xs : ℂ) + v ∈ z8_St} with hS
  have hSo : IsOpen S := z8_isOpen_St.preimage (continuous_const.add continuous_id)
  have hS0 : (0 : ℂ) ∈ S := by
    change (z8_Xs : ℂ) + 0 ∈ z8_St; rw [add_zero]; exact z8_St_ofReal _
  have hΨa : AnalyticAt ℂ z8_Ψ 0 :=
    DifferentiableOn.analyticAt (fun v hv ↦ (z8_hasDerivAt_Ψ hv).differentiableAt
      |>.differentiableWithinAt) (hSo.mem_nhds hS0)
  have hΨ0 : z8_Ψ 0 = 0 := by simp [z8_Ψ]
  have hΨ1 : deriv z8_Ψ 0 = 0 := by
    rw [(z8_hasDerivAt_Ψ hS0).deriv, add_zero, z8_U1_Xs]
  have hΨ2 : deriv (deriv z8_Ψ) 0 = -(z8_beta : ℂ) := by
    have hev : deriv z8_Ψ =ᶠ[𝓝 0] fun v ↦ z8_U1 (z8_Xs + v) := by
      filter_upwards [hSo.mem_nhds hS0] with v hv using (z8_hasDerivAt_Ψ hv).deriv
    rw [hev.deriv_eq]
    have hd := HasDerivAt.comp_const_add (z8_Xs : ℂ) 0
      (z8_hasDerivAt_U1 (by rw [add_zero]; exact z8_St_ofReal z8_Xs))
    rw [hd.deriv, add_zero, z8_U2_Xs]
  obtain ⟨ρ, hρ, M, hM⟩ := taylor_bound hΨa 3
  refine ⟨ρ, |M|, hρ, abs_nonneg _, fun v hv ↦ ?_⟩
  have hnv : ‖(v : ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h := hM (v : ℂ) (by rw [hnv]; exact hv)
  have h2 : iteratedDeriv 2 z8_Ψ 0 = -(z8_beta : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hΨ2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one, pow_zero,
    mul_one, pow_one, hΨ0, hΨ1, h2, hnv, zero_mul, Nat.succ_eq_add_one, Nat.cast_ofNat,
    Nat.reduceAdd] at h
  have e : z8_Ψ v + z8_beta / 2 * (v : ℂ) ^ 2 =
      z8_Ψ v - -(z8_beta : ℂ) / 2 * (v : ℂ) ^ 2 := by ring
  rw [e]
  refine h.trans ?_
  gcongr
  exact le_abs_self _

/-- **The window.** With `κ = A₀′(X*)/(mβ) + B₁/m²`, `T = m²t`, for a small `δ > 0`:
`∫_{(X*−δ)/T}^{(X*+δ)/T} G(x) dx = (2πT/β)^{1/2} e^{π²/(60T)} κ + O(T e^{π²/(60T)})`. -/
theorem n9_window {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) (hA : n9_A0 m ζ 0 = 0) :
    ∃ δ C t₁ : ℝ, 0 < δ ∧ δ ≤ 1 / 5 ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖(∫ x in ((z8_Xs - δ) / ((m : ℝ) ^ 2 * t))..((z8_Xs + δ) / ((m : ℝ) ^ 2 * t)),
          n9_G m ζ y t x) -
        ((√(2 * π * ((m : ℝ) ^ 2 * t) / z8_beta) *
          Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) *
          (deriv (n9_A0 m ζ) 0 / (m * z8_beta) + n9_B m ζ 0 / (m : ℂ) ^ 2)‖ ≤
        C * ((m : ℝ) ^ 2 * t * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t))) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hβ := z8_beta_pos
  have hβc : (z8_beta : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hXs := z8_Xs_bounds
  obtain ⟨δ₀, CR, t₁, hδ₀, hδ₀5, hCR, ht₁, hQb⟩ := n9_Q_bound hodd hζ hy0 hy hA
  obtain ⟨ρ, C₃, hρ, hC₃, hΨ3⟩ := n9_Ψ_cubic
  set δ := min δ₀ (min ρ (z8_beta / (4 * (C₃ + 1)))) with hδd
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hρ (by positivity))
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδ2 : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : C₃ * δ ≤ z8_beta / 4 := by
    have h1 : δ ≤ z8_beta / (4 * (C₃ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨C, hC⟩ := laplace_quad hβ hδ hC₃ hδ3 hCR (Ψ := fun v : ℝ ↦ z8_Ψ v)
    (fun v hv ↦ hΨ3 v (hv.trans hδ2)) (deriv (n9_A0 m ζ) 0 / m) (n9_B m ζ 0)
  refine ⟨δ, |C|, min t₁ (1 / (m : ℝ) ^ 2), hδ, hδ1.trans hδ₀5,
    lt_min ht₁ (by positivity), fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans (min_le_left _ _)
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 1 := by
    have := htt.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [hTd]; linarith
  have htT : t ≤ T := by
    rw [hTd]
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    nlinarith
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = (T : ℂ) := by rw [hTd]; push_cast; ring
  have hTc0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  set E := Real.exp (π ^ 2 / 60 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the integrand
  have hpt : ∀ v : ℝ, cexp (z8_Ψ v / T) * n9_Q m ζ y t v =
      ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) * n9_G m ζ y t ((v / T + z8_Xs / T : ℝ) : ℂ) := by
    intro v
    have h2 : (z8_Xs + v) / T = v / T + z8_Xs / T := by ring
    rw [n9_Q, hTc, ← hTd, h2, z8_Ψ, z8_U_Xs, ← mul_assoc, ← Complex.exp_add]
    congr 1
    rw [ofReal_exp]; congr 1; push_cast; ring
  have hGc : ∀ v : ℝ, -δ ≤ v → ContinuousAt
      (fun v : ℝ ↦ n9_G m ζ y t ((v / T + z8_Xs / T : ℝ) : ℂ)) v := fun v hv ↦ by
    have hmem : ((v / T + z8_Xs / T : ℝ) : ℂ) ∈ z8_Om m := by
      change -(1 / (2 * (m : ℝ))) < ((v / T + z8_Xs / T : ℝ) : ℂ).re
      rw [ofReal_re]
      have h1 : 0 ≤ v / T + z8_Xs / T := by
        rw [← add_div]; exact div_nonneg (by linarith [hδ1, hδ₀5]) hT0.le
      have : 0 < 1 / (2 * (m : ℝ)) := by positivity
      linarith
    exact ContinuousAt.comp (f := fun v : ℝ ↦ ((v / T + z8_Xs / T : ℝ) : ℂ))
      ((n9_differentiableOn_G hm hζ.pow_eq_one y ht).differentiableAt
      ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt (by fun_prop)
  have hint : IntervalIntegrable (fun v : ℝ ↦ cexp (z8_Ψ v / T) * n9_Q m ζ y t v)
      volume (-δ) δ := by
    simp_rw [hpt]
    refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact (continuousAt_const.mul (hGc v hv.1)).continuousWithinAt
  have hI := hC T t hT0 hT1 ht.le htT (n9_Q m ζ y t)
    (fun v hv ↦ hQb t ht ht1 v (hv.trans hδ1)) hint
  have hintE : ∫ v in (-δ)..δ, cexp (z8_Ψ v / T) * n9_Q m ζ y t v =
      ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) * ((T : ℂ) *
        ∫ x in ((z8_Xs - δ) / T)..((z8_Xs + δ) / T), n9_G m ζ y t x) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add (f := fun x : ℝ ↦ n9_G m ζ y t x) hT0.ne',
      Complex.real_smul]
    congr 3 <;> ring
  rw [hintE] at hI
  set I := ∫ x in ((z8_Xs - δ) / T)..((z8_Xs + δ) / T), n9_G m ζ y t x with hId
  set A1 := deriv (n9_A0 m ζ) 0
  set B1 := n9_B m ζ 0
  set s : ℝ := √(2 * π * T / z8_beta)
  have hEE : (E : ℂ) * ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) = 1 := by
    rw [hE, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have hkey : I - ((s * E : ℝ) : ℂ) * (A1 / (m * z8_beta) + B1 / (m : ℂ) ^ 2) =
      (E : ℂ) * (T : ℂ)⁻¹ * (((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) * ((T : ℂ) * I) -
        (s : ℂ) * (A1 / m * T / z8_beta + B1 * t)) := by
    have ht' : (t : ℂ) = (T : ℂ) / (m : ℂ) ^ 2 := by
      rw [← hTc]; field_simp
    have h1 : (T : ℂ)⁻¹ * (T : ℂ) = 1 := inv_mul_cancel₀ hTc0
    rw [ht', ofReal_mul]
    linear_combination (-((T : ℂ)⁻¹ * T * I)) * hEE +
      (-I + s * E * (A1 / (m * z8_beta) + B1 / (m : ℂ) ^ 2)) * h1
  rw [hkey, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hE0.le, Real.norm_of_nonneg hT0.le]
  calc E * T⁻¹ * _ ≤ E * T⁻¹ * (C * T ^ 2) := by gcongr
    _ = C * (T * E) := by field_simp
    _ ≤ |C| * (T * E) := by gcongr; exact le_abs_self _

end MockTheta.N9
