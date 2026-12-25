module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# q-series with polynomially bounded coefficients

For `a : ℕ → ℂ` with `‖a n‖ ≤ K (n + 1)^D` (`PolyBdC a`) and `qser a τ = Σ a(n) e^{2πiτn}`:

* `qser_summable`: absolute convergence on the upper half-plane;
* `qser_differentiableOn`: holomorphy on the upper half-plane;
* `qser_growth`: `‖qser a τ‖ ≤ K (1 + (Im τ)^{-A})`;
* `qser_decay`: if `a n = 0` for `n < B`, then `‖qser a τ‖ ≤ K e^{-2πB Im τ}` for `Im τ ≥ 1`;
* `qser_eq_zero`: uniqueness of coefficients;
* `qser_add_int`: periodicity;
* `polyBdC_intCast`, `polyBdC_conv`: integer coefficients and Cauchy products.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped Real Nat

namespace QSeries.Modular

/-- Polynomially bounded complex coefficients. -/
def PolyBdC (a : ℕ → ℂ) : Prop := ∃ K : ℝ, ∃ D : ℕ, ∀ n, ‖a n‖ ≤ K * ((n : ℝ) + 1) ^ D

/-- `Σ_n a(n) e^{2πiτn}`. -/
def qser (a : ℕ → ℂ) (τ : ℂ) : ℂ := ∑' n : ℕ, a n * Complex.exp (2 * π * Complex.I * τ * n)

variable {a b : ℕ → ℂ} {τ : ℂ}

/-- The constant in a polynomial bound is nonnegative. -/
lemma qser_bound_nonneg {K : ℝ} {D : ℕ} (h : ∀ n, ‖a n‖ ≤ K * ((n : ℝ) + 1) ^ D) : 0 ≤ K := by
  simpa using (norm_nonneg _).trans (h 0)

/-- Norm of a term. -/
lemma qser_norm_term (c : ℂ) (τ : ℂ) (n : ℕ) :
    ‖c * Complex.exp (2 * π * Complex.I * τ * n)‖ = ‖c‖ * Real.exp (-(2 * π * τ.im * n)) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp

/-- The majorant `Σ (n+1)^D e^{-2πvn}` converges. -/
lemma qser_summable_majorant (D : ℕ) {v : ℝ} (hv : 0 < v) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * Real.exp (-(2 * π * v * n)) := by
  set r := Real.exp (-(2 * π * v)) with hr
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have := Real.pi_pos
    linarith [mul_pos (mul_pos two_pos this) hv]
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ D * r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one D hr1 :
      Summable fun n : ℕ ↦ (n : ℝ) ^ D * r ^ n)
  have hs2 := hs.mul_left r⁻¹
  refine hs2.congr fun n ↦ ?_
  have hr0 : r ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp (-(2 * π * v * n)) = r ^ n := by
    rw [hr, ← Real.exp_nat_mul]; ring_nf
  rw [he, pow_succ, Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_comm r⁻¹, mul_assoc,
    mul_comm (r ^ n), inv_mul_cancel_left₀ hr0]

/-- Termwise bound by the majorant. -/
lemma qser_term_le {K : ℝ} {D : ℕ} (h : ∀ n, ‖a n‖ ≤ K * ((n : ℝ) + 1) ^ D) {ε : ℝ}
    (hε : ε ≤ τ.im) (n : ℕ) :
    ‖a n * Complex.exp (2 * π * Complex.I * τ * n)‖ ≤
      K * (((n : ℝ) + 1) ^ D * Real.exp (-(2 * π * ε * n))) := by
  rw [qser_norm_term, ← mul_assoc]
  have hK := qser_bound_nonneg h
  have he : Real.exp (-(2 * π * τ.im * n)) ≤ Real.exp (-(2 * π * ε * n)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 2 * π * (n : ℝ) := by positivity
    nlinarith
  exact mul_le_mul (h n) he (Real.exp_pos _).le (by positivity)

/-- Absolute convergence on the upper half-plane. -/
theorem qser_summable (ha : PolyBdC a) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖a n * Complex.exp (2 * π * Complex.I * τ * n)‖ := by
  obtain ⟨K, D, h⟩ := ha
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (qser_term_le h le_rfl)
    ((qser_summable_majorant D hτ).mul_left K)

/-- Holomorphy on the upper half-plane. -/
theorem qser_differentiableOn (ha : PolyBdC a) :
    DifferentiableOn ℂ (qser a) {τ : ℂ | 0 < τ.im} := by
  obtain ⟨K, D, h⟩ := ha
  have hloc : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (qser a) {τ : ℂ | ε < τ.im} := by
    intro ε hε
    refine differentiableOn_tsum_of_summable_norm ((qser_summable_majorant D hε).mul_left K)
      (fun n ↦ ?_) (isOpen_lt continuous_const Complex.continuous_im)
      (fun n w hw ↦ qser_term_le h (le_of_lt hw) n)
    exact (differentiable_const _).differentiableOn.mul
      ((Complex.differentiable_exp.comp ((differentiable_const _).mul
        differentiable_id |>.mul (differentiable_const _))).differentiableOn)
  intro τ hτ
  have hτ' : (0 : ℝ) < τ.im := hτ
  have hd := hloc (τ.im / 2) (by linarith)
  have hmem : {w : ℂ | τ.im / 2 < w.im} ∈ 𝓝 τ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by change τ.im / 2 < τ.im; linarith)
  exact (hd.differentiableAt hmem).differentiableWithinAt

/-- Bound by the sum of the norms. -/
lemma qser_norm_le_tsum (ha : PolyBdC a) (hτ : 0 < τ.im) :
    ‖qser a τ‖ ≤ ∑' n, ‖a n * Complex.exp (2 * π * Complex.I * τ * n)‖ :=
  norm_tsum_le_tsum_norm (qser_summable ha hτ)

/-- Exponential decay of order `B` at `i∞` when `a n = 0` for `n < B`. -/
theorem qser_decay (ha : PolyBdC a) {B : ℕ} (hB : ∀ n < B, a n = 0) :
    ∃ K : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖qser a τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)) := by
  have hs := qser_summable ha (τ := Complex.I) (by simp)
  refine ⟨Real.exp (2 * π * B) * ∑' n, ‖a n * Complex.exp (2 * π * Complex.I * Complex.I * n)‖,
    fun τ hτ ↦ ?_⟩
  refine (qser_norm_le_tsum ha (by linarith)).trans ?_
  rw [show ∀ x y z : ℝ, x * y * z = x * (z * y) from fun x y z ↦ by ring, ← tsum_mul_left,
    ← tsum_mul_left]
  refine (qser_summable ha (by linarith)).tsum_le_tsum (fun n ↦ ?_)
    ((hs.mul_left _).mul_left _)
  rw [qser_norm_term, qser_norm_term]
  by_cases hn : n < B
  · simp [hB n hn]
  push Not at hn
  have hnB : (B : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Complex.I_im]
  rw [show Real.exp (2 * π * B) * (Real.exp (-(2 * π * B * τ.im)) *
      (‖a n‖ * Real.exp (-(2 * π * 1 * n)))) = ‖a n‖ * (Real.exp (2 * π * B) *
      Real.exp (-(2 * π * 1 * n)) * Real.exp (-(2 * π * B * τ.im))) by ring,
    ← Real.exp_add, ← Real.exp_add]
  gcongr
  have h1 : 0 ≤ (τ.im - 1) * ((n : ℝ) - B) := mul_nonneg (by linarith) (by linarith)
  have := Real.pi_pos
  nlinarith

/-- `Σ (n+1)^D e^{-2xn} ≤ D! e^x x^{-D} (1 + x⁻¹)`. -/
lemma qser_majorant_le (D : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ D * Real.exp (-(2 * x * n)) ≤
      D ! * Real.exp x * x⁻¹ ^ D * (1 + x⁻¹) := by
  have hs1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * Real.exp (-(2 * x * n)) := by
    have := qser_summable_majorant D (v := x / π) (by positivity)
    refine this.congr fun n ↦ ?_
    congr 3; field_simp
  set q := Real.exp (-x) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have hg := summable_geometric_of_lt_one hq0 hq1
  have hpt : ∀ n : ℕ, ((n : ℝ) + 1) ^ D * Real.exp (-(2 * x * n)) ≤
      (D ! * Real.exp x * x⁻¹ ^ D) * q ^ n := by
    intro n
    have h1 := Real.pow_div_factorial_le_exp (x := ((n : ℝ) + 1) * x) (by positivity) D
    have hD : (0 : ℝ) < D ! := by exact_mod_cast Nat.factorial_pos D
    rw [div_le_iff₀ hD, mul_pow] at h1
    have hqn : q ^ n = Real.exp (-(x * n)) := by
      rw [hq, ← Real.exp_nat_mul]; ring_nf
    rw [hqn]
    have hxD : x⁻¹ ^ D * x ^ D = 1 := by rw [← mul_pow, inv_mul_cancel₀ hx.ne', one_pow]
    have hee : Real.exp (((n : ℝ) + 1) * x) * Real.exp (-(2 * x * n)) =
        Real.exp x * Real.exp (-(x * n)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc ((n : ℝ) + 1) ^ D * Real.exp (-(2 * x * n))
        = x⁻¹ ^ D * (((n : ℝ) + 1) ^ D * x ^ D) * Real.exp (-(2 * x * n)) := by
          rw [show x⁻¹ ^ D * (((n : ℝ) + 1) ^ D * x ^ D) = (x⁻¹ ^ D * x ^ D) * ((n : ℝ) + 1) ^ D
            by ring, hxD, one_mul]
      _ ≤ x⁻¹ ^ D * (Real.exp (((n : ℝ) + 1) * x) * D !) * Real.exp (-(2 * x * n)) := by
          gcongr
      _ = x⁻¹ ^ D * D ! * (Real.exp (((n : ℝ) + 1) * x) * Real.exp (-(2 * x * n))) := by ring
      _ = (D ! * Real.exp x * x⁻¹ ^ D) * Real.exp (-(x * n)) := by rw [hee]; ring
  refine (hs1.tsum_le_tsum hpt (hg.mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hC : 0 ≤ (D ! : ℝ) * Real.exp x * x⁻¹ ^ D := by positivity
  gcongr
  -- `(1 - e^{-x})⁻¹ ≤ 1 + x⁻¹`
  have he : q * (1 + x) ≤ 1 := by
    have := Real.add_one_le_exp x
    rw [hq, Real.exp_neg]
    rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have : (1 + x⁻¹) * (1 - q) = 1 + x⁻¹ * (1 - q * (1 + x)) - q + q * 1 := by
    field_simp; ring
  rw [this]
  have : 0 ≤ x⁻¹ * (1 - q * (1 + x)) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Polynomial growth in `1 / Im τ`. -/
theorem qser_growth (ha : PolyBdC a) :
    ∃ K : ℝ, ∃ A : ℕ, ∀ τ : ℂ, 0 < τ.im → ‖qser a τ‖ ≤ K * (1 + τ.im⁻¹ ^ A) := by
  obtain ⟨K0, hK0⟩ := qser_decay ha (B := 0) (by simp)
  obtain ⟨K, D, h⟩ := ha
  have hK := qser_bound_nonneg h
  set C := |K0| + 2 * K * D ! * Real.exp π
  have hC1 : 0 ≤ 2 * K * D ! * Real.exp π := by positivity
  refine ⟨C, D + 1, fun τ hτ ↦ ?_⟩
  have hw0 : 0 ≤ τ.im⁻¹ ^ (D + 1) := by positivity
  by_cases h1 : 1 ≤ τ.im
  · have := hK0 τ h1
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    have : ‖qser a τ‖ ≤ C := this.trans ((le_abs_self _).trans (by linarith))
    nlinarith [abs_nonneg K0]
  push Not at h1
  set v := τ.im
  set w := v⁻¹ with hw
  have hw1 : 1 ≤ w := by rw [hw]; exact one_le_inv₀ hτ |>.mpr h1.le
  have hx : 0 < π * v := by positivity
  have hxw : (π * v)⁻¹ ≤ w := by
    rw [hw]; apply inv_anti₀ hτ; nlinarith [Real.two_le_pi]
  have hmaj := qser_majorant_le D hx
  have hsum := (qser_summable ⟨K, D, h⟩ hτ).tsum_le_tsum (qser_term_le h le_rfl)
    ((qser_summable_majorant D hτ).mul_left K)
  rw [tsum_mul_left] at hsum
  have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * Real.exp (-(2 * π * v * n))) =
      fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * Real.exp (-(2 * (π * v) * n)) := by
    funext n; ring_nf
  rw [heq] at hsum
  have hexp : Real.exp (π * v) ≤ Real.exp π := by
    apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
  have hb : (D ! : ℝ) * Real.exp (π * v) * (π * v)⁻¹ ^ D * (1 + (π * v)⁻¹) ≤
      D ! * Real.exp π * (2 * w ^ (D + 1)) := by
    have h2 : w ^ D * (1 + w) ≤ 2 * w ^ (D + 1) := by
      have : w ^ D ≤ w ^ (D + 1) := pow_le_pow_right₀ hw1 (Nat.le_succ D)
      rw [pow_succ] at this ⊢; nlinarith
    have h3 : (π * v)⁻¹ ^ D * (1 + (π * v)⁻¹) ≤ w ^ D * (1 + w) := by gcongr
    calc (D ! : ℝ) * Real.exp (π * v) * (π * v)⁻¹ ^ D * (1 + (π * v)⁻¹)
        = D ! * Real.exp (π * v) * ((π * v)⁻¹ ^ D * (1 + (π * v)⁻¹)) := by ring
      _ ≤ D ! * Real.exp π * (w ^ D * (1 + w)) := by gcongr
      _ ≤ D ! * Real.exp π * (2 * w ^ (D + 1)) := by gcongr
  calc ‖qser a τ‖ ≤ K * (D ! * Real.exp π * (2 * w ^ (D + 1))) :=
        (qser_norm_le_tsum ⟨K, D, h⟩ hτ).trans (hsum.trans
          (mul_le_mul_of_nonneg_left (hmaj.trans hb) hK))
    _ = 2 * K * D ! * Real.exp π * w ^ (D + 1) := by ring
    _ ≤ C * (1 + w ^ (D + 1)) := by nlinarith [abs_nonneg K0]

/-- Uniqueness of coefficients. -/
theorem qser_eq_zero (ha : PolyBdC a) (h : ∀ τ : ℂ, 0 < τ.im → qser a τ = 0) :
    ∀ n, a n = 0 := by
  obtain ⟨K, D, hK⟩ := ha
  have hK0 := qser_bound_nonneg hK
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  set c : ℕ → ℂ := fun j ↦ if j = n then 0 else a j with hc
  have hcb : PolyBdC c := ⟨K, D, fun j ↦ by
    by_cases hj : j = n
    · simp only [hc, hj, ite_true, norm_zero]; positivity
    · simp only [hc, hj, ite_false]; exact hK j⟩
  have hc0 : ∀ j < n + 1, c j = 0 := fun j hj ↦ by
    by_cases hjn : j = n
    · simp [hc, hjn]
    · simp only [hc, hjn, ite_false]; exact ih j (by omega)
  obtain ⟨M, hM⟩ := qser_decay hcb hc0
  have key : ∀ t : ℝ, 1 ≤ t →
      ‖a n‖ * Real.exp (-(2 * π * t * n)) ≤ M * Real.exp (-(2 * π * (n + 1 : ℕ) * t)) := by
    intro t ht
    set τ : ℂ := t * Complex.I with hτ
    have hτi : τ.im = t := by simp [hτ]
    have hs := (qser_summable ⟨K, D, hK⟩ (τ := τ) (by rw [hτi]; linarith)).of_norm
    have hsplit := hs.tsum_eq_add_tsum_ite n
    have hcq : qser c τ = ∑' j, if j = n then 0 else
        a j * Complex.exp (2 * π * Complex.I * τ * j) := by
      unfold qser; congr 1; funext j; by_cases hj : j = n <;> simp [hc, hj]
    have h0 : qser a τ = 0 := h τ (by rw [hτi]; linarith)
    unfold qser at h0
    rw [hsplit, ← hcq] at h0
    have := hM τ (by rw [hτi]; exact ht)
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, qser_norm_term, hτi] at this
    exact this
  by_contra hne
  have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
  have key2 : ∀ t : ℝ, 1 ≤ t → ‖a n‖ ≤ M * Real.exp (-(2 * π * t)) := by
    intro t ht
    have h1 := key t ht
    have he : Real.exp (-(2 * π * (n + 1 : ℕ) * t)) =
        Real.exp (-(2 * π * t * n)) * Real.exp (-(2 * π * t)) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [he, show M * (Real.exp (-(2 * π * t * n)) * Real.exp (-(2 * π * t))) =
      M * Real.exp (-(2 * π * t)) * Real.exp (-(2 * π * t * n)) by ring, mul_comm] at h1
    exact le_of_mul_le_mul_left (by linarith [h1]) (Real.exp_pos (-(2 * π * t * n)))
  have htend : Tendsto (fun t : ℝ ↦ M * Real.exp (-(2 * π * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * π * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul M
  have := ge_of_tendsto htend (eventually_ge_atTop 1 |>.mono key2)
  linarith

/-- Periodicity under `τ ↦ τ + m`. -/
theorem qser_add_int (a : ℕ → ℂ) (τ : ℂ) (m : ℤ) : qser a (τ + m) = qser a τ := by
  unfold qser
  congr 1; funext n
  rw [show 2 * π * Complex.I * (τ + m) * n =
      2 * π * Complex.I * τ * n + ((m * n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integer coefficients with a polynomial bound. -/
theorem polyBdC_intCast {a : ℕ → ℤ} (K : ℝ) (D : ℕ)
    (h : ∀ n, |(a n : ℝ)| ≤ K * ((n : ℝ) + 1) ^ D) : PolyBdC fun n ↦ (a n : ℂ) :=
  ⟨K, D, fun n ↦ by rw [Complex.norm_intCast]; exact h n⟩

/-- Cauchy products of polynomially bounded coefficients. -/
theorem polyBdC_conv (ha : PolyBdC a) (hb : PolyBdC b) :
    PolyBdC fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i) := by
  obtain ⟨K1, D1, h1⟩ := ha
  obtain ⟨K2, D2, h2⟩ := hb
  have hK1 := qser_bound_nonneg h1
  have hK2 := qser_bound_nonneg h2
  refine ⟨K1 * K2, D1 + D2 + 1, fun n ↦ ?_⟩
  have hpt : ∀ i ∈ Finset.range (n + 1),
      ‖a i * b (n - i)‖ ≤ K1 * K2 * ((n : ℝ) + 1) ^ (D1 + D2) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hin
    have hni : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
    rw [norm_mul, pow_add]
    calc ‖a i‖ * ‖b (n - i)‖ ≤ (K1 * ((i : ℝ) + 1) ^ D1) * (K2 * (((n - i : ℕ) : ℝ) + 1) ^ D2) :=
          mul_le_mul (h1 i) (h2 _) (norm_nonneg _) (by positivity)
      _ ≤ (K1 * ((n : ℝ) + 1) ^ D1) * (K2 * ((n : ℝ) + 1) ^ D2) := by gcongr
      _ = _ := by ring
  calc ‖∑ i ∈ Finset.range (n + 1), a i * b (n - i)‖
      ≤ ∑ i ∈ Finset.range (n + 1), ‖a i * b (n - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), K1 * K2 * ((n : ℝ) + 1) ^ (D1 + D2) := Finset.sum_le_sum hpt
    _ = K1 * K2 * ((n : ℝ) + 1) ^ (D1 + D2 + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end QSeries.Modular
