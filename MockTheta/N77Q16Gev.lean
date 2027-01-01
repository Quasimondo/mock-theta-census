module

public import MockTheta.N77Q16Shift
public import MockTheta.N77Q15C148
import Mathlib.Tactic

/-!
# Gevrey bounds and Borel summability for `ψ₀*` from a remainder bound

Notation: `t = −2πix`, `q = e^{2πix}`, `b = √x`, `H_c = n77_m9_H x c` (`c` real),
`E(s) = e^{its}`, `D_N = n43_D t (its) N`, `N = ⌊c₁/|t|⌋`, `c₁ = n77_m9_c1 (1/20) κ`.

* `n77_q16_SR c κ e₁ e₂`: for small `x` with `e₁ ≤ arg x ≤ e₂` and every admissible straight
  `Γ_δ` in the box `|α|, |γ| ≤ 88°`, `|∫_{Γ_δ} H_c·E·D_N| ≤ E₀·e^{−(log 2 − L c₁)N}`;
* `n77_q16_gev`: from it, with `a = c + x`, `e^{2πic} = −1`,
  `|q·iPe^{−πia}J(a/b) − Σ_{k<K} ã⁰ₖtᵏ| ≤ A·K!·(B|t|)ᴷ` on the closed sector (shift identity with
  complex `a`, `n77_q16_shift`, and v17 Theorem 4 (I)–(III) for `τ⁰ₙ`);
* `n77_q16_GJ`, `n77_q16_GJI`: `Pq^{1/2}J(b + 1/(2b))` and `Pq^{1/2}(J − I)(b + 1/(2b))` on the cut
  plane, which are this function at `c = ½` and `c = 3/2` (`J(u) − I(u) = −J(u + 1/b)`);
* `n77_q16_BS`, `n77_q16_BS_of`: Borel summability along the directions `[θ₋, θ₊]` with the
  coefficients `ã⁰ₖ = n62_s_a0 k` of `Φ₀` (Nevanlinna–Sokal).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
  QSeries.Modular
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62 MockTheta.N69

/-! ### The remainder bound -/

/-- **The remainder bound for `H_c·E` on the range `e₁ ≤ arg x ≤ e₂`**. -/
def n77_q16_SR (c κ e1 e2 : ℝ) : Prop :=
  ∃ E t₀ : ℝ, 0 ≤ E ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t₀ → e1 ≤ arg x →
    arg x ≤ e2 → ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ n77_q10_A → |arg x / 2 + δ| ≤ n77_q10_A →
      ‖∫ r : ℝ, n77_m9_H x c (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
          n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) (n77_q13_N κ x) *
            n62_s_eg x δ‖ ≤
        E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * n77_m9_c1 (1 / 20) κ) *
          n77_q13_N κ x))

theorem n77_q16_SR_union {c κ e1 e2 e2' e3 : ℝ} (h1 : n77_q16_SR c κ e1 e2)
    (h2 : n77_q16_SR c κ e2' e3) (he : e2' ≤ e2) : n77_q16_SR c κ e1 e3 := by
  obtain ⟨E1, t1, hE1, ht1, h1⟩ := h1
  obtain ⟨E2, t2, hE2, ht2, h2⟩ := h2
  refine ⟨max E1 E2, min t1 t2, le_max_of_le_left hE1, lt_min ht1 ht2,
    fun x hx ht ha1 ha3 δ hδ hδ1 hδ2 ↦ ?_⟩
  rcases le_total (arg x) e2 with h | h
  · exact (h1 x hx (ht.trans (min_le_left _ _)) ha1 h δ hδ hδ1 hδ2).trans
      (by gcongr; exact le_max_left _ _)
  · exact (h2 x hx (ht.trans (min_le_right _ _)) (he.trans h) ha3 δ hδ hδ1 hδ2).trans
      (by gcongr; exact le_max_right _ _)

/-! ### The Gevrey bound at a point -/

/-- The function `q·iPe^{−πia}J(a/b)` with `a = c + x`. -/
def n77_q16_Gc (c : ℝ) (x : ℂ) : ℂ :=
  qOf x * (I * cexp (-(π * I * ((c : ℂ) + x))) * n33_P x * n33_FJ x (((c : ℂ) + x) / z9_b x))

lemma n77_q16_tau (n : ℕ) (x : ℂ) :
    n43_tau n (n62_s_t x) = qOf x ^ n * n43_tau0 n (n62_s_t x) := by
  unfold n43_tau n43_tau0 qOf n62_s_t
  rw [← Complex.exp_nat_mul, mul_div_assoc', ← Complex.exp_add]
  congr 2; ring

lemma n77_q16_norm_exp (z : ℂ) : ‖cexp z‖ ≤ Real.exp ‖z‖ :=
  (Complex.norm_exp_le_exp_norm z)

/-- **The Gevrey bound at a point** from the remainder bound on one admissible straight line. -/
theorem n77_q16_gev_pt {c κ E : ℝ} (hcz : cexp (2 * π * I * c) = -1) (hκ : 0 < κ) (hE : 0 ≤ E)
    {x : ℂ} (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (hα : 9 / 100 ≤ π * Real.cos (arg x / 2 - δ))
    (ht : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ / 4)
    (hR : ‖∫ r : ℝ, n77_m9_H x c (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) (n77_q13_N κ x) *
          n62_s_eg x δ‖ ≤
      E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * n77_m9_c1 (1 / 20) κ) *
        n77_q13_N κ x))) (K : ℕ) :
    ‖n77_q16_Gc c x - ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
      ((2 * E) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)) * K ! *
        (10 / n77_m9_c1 (1 / 20) κ * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hc25, -, hν0, hν1⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set c₁ := n77_m9_c1 (1 / 20) κ
  have hxne : x ≠ 0 := slitPlane_ne_zero hx
  set N := n77_q13_N κ x with hNdef
  set T := ‖n62_s_t x‖ with hT
  have htn : T = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < T := by rw [htn]; have := norm_pos_iff.2 hxne; positivity
  have hN' : (N : ℝ) * T ≤ c₁ := by
    have := Nat.floor_le (a := c₁ / T) (by positivity)
    rwa [le_div_iff₀ htp] at this
  have hcond : n69_a_cond x δ N := by
    unfold n69_a_cond
    have hcg : Real.cos (arg x / 2 + δ) ≤ 1 := Real.cos_le_one _
    have hcg0 : 0 ≤ Real.cos (arg x / 2 + δ) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [neg_abs_le (arg x / 2)], by linarith [le_abs_self (arg x / 2)]⟩
    rcases le_or_gt ((N : ℝ) - 1 / 2) 0 with h0 | h0
    · have : ((N : ℝ) - 1 / 2) * T * Real.cos (arg x / 2 + δ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 htp.le) hcg0
      nlinarith
    · have h1 : ((N : ℝ) - 1 / 2) * T * Real.cos (arg x / 2 + δ) ≤ ((N : ℝ) - 1 / 2) * T :=
        mul_le_of_le_one_right (mul_nonneg h0.le htp.le) hcg
      nlinarith
  set a : ℂ := (c : ℂ) + x with ha
  have hS := n77_q16_shift hx hx4 hδ hδ' hcond a
  have hz : cexp (2 * π * I * a) = -qOf x := by
    rw [ha, show 2 * π * I * ((c : ℂ) + x) = 2 * π * I * c + 2 * π * I * x by ring,
      Complex.exp_add, hcz, qOf]; ring
  have hq0 : qOf x ≠ 0 := Complex.exp_ne_zero _
  -- the sum
  have hsum : qOf x * ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) *
      n43_tau n (n62_s_t x) = ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hz, n77_q16_tau, inv_neg, neg_pow, inv_pow]
    field_simp
    ring
  -- the remainder
  set R0 := ∫ r : ℝ, n77_m9_H x c (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
    n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ with hR0
  have hint : ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
      n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ =
      cexp (-(π * I * x)) * R0 := by
    rw [hR0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [ha]
    rw [n77_q16_Hc_shift]; ring
  have hF : n77_q16_Gc c x - ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) =
      qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
        (cexp (-(π * I * x)) * R0) := by
    rw [n77_q16_Gc, ← ha, hS, ← hint, mul_add, hsum]; ring
  -- the factor
  have hxT : ‖2 * π * I * x‖ = T := by
    rw [htn, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, norm_I, mul_one]
  have hq1 : ‖qOf x‖ ≤ Real.exp T := by
    rw [qOf, ← hxT]; exact n77_q16_norm_exp _
  have hzi : ‖(cexp (2 * π * I * a))⁻¹‖ ≤ Real.exp T := by
    rw [← Complex.exp_neg, show -(2 * π * I * a) = -(2 * π * I * c) + -(2 * π * I * x) by
      rw [ha]; ring, Complex.exp_add, norm_mul,
      show -(2 * π * I * (c : ℂ)) = ((-(2 * π * c) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (n77_q16_norm_exp _).trans (le_of_eq ?_)
    rw [norm_neg, hxT]
  have h8 : ‖cexp (n62_s_t x / 8)‖ ≤ Real.exp (T / 8) := by
    refine (n77_q16_norm_exp _).trans (le_of_eq ?_)
    rw [norm_div, Complex.norm_ofNat]
  have h2 : ‖cexp (-(π * I * x))‖ ≤ Real.exp (T / 2) := by
    refine (n77_q16_norm_exp _).trans (le_of_eq ?_)
    rw [norm_neg, show π * I * x = (2 * π * I * x) / 2 by ring, norm_div, hxT, Complex.norm_ofNat]
  have hfac : ‖qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
      cexp (-(π * I * x))‖ ≤ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hp : ‖(cexp (2 * π * I * a))⁻¹‖ ^ N ≤ Real.exp T ^ N :=
      pow_le_pow_left₀ (norm_nonneg _) hzi N
    rw [← Real.exp_nat_mul] at hp
    calc _ ≤ Real.exp T * Real.exp (N * T) * Real.exp (T / 8) * Real.exp (T / 2) := by gcongr
      _ = Real.exp (T + N * T + T / 8 + T / 2) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (1 / 2) := by
          refine Real.exp_le_exp.2 ?_
          have : T ≤ 1 / 100 := by linarith
          nlinarith
      _ ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h2' : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
  have hF2 : ‖n77_q16_Gc c x - ∑ n ∈ Finset.range ⌊c₁ / T⌋₊, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
      (2 * E) * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * c₁) * ⌊c₁ / T⌋₊)) := by
    change ‖n77_q16_Gc c x - ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤ _
    rw [hF, show qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
      (cexp (-(π * I * x)) * R0) = (qOf x * (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
        cexp (-(π * I * x))) * R0 by ring, norm_mul]
    calc _ ≤ 2 * (E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * c₁) * N))) :=
          mul_le_mul hfac hR (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have h := n77_m9_core_fact (τ := n43_tau0) (cf := n62_s_tk0) n62_s_M_nonneg
    n62_s_lam_nonneg n62_s_lam_le n62_s_tau0_hasSum n62_s_tk0_le hc0 hc25 hν0 hν1 (2 * E)
    (by positivity) (n62_s_t x) _ (n62_s_t_ne hxne) ht hF2 K
  exact h

/-- **The Gevrey bound on a closed sector** from the remainder bound. -/
theorem n77_q16_gev {c κ e1 e2 : ℝ} (hcz : cexp (2 * π * I * c) = -1) (hκ : 0 < κ)
    (he1 : -n77_q10_E ≤ e1) (he2 : e2 ≤ n77_q10_E) (hR : n77_q16_SR c κ e1 e2) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 → e1 ≤ arg x → arg x ≤ e2 →
      ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
        ‖n77_q16_Gc c x - ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨E, tR, hE, htR, hR⟩ := hR
  obtain ⟨hc0, -, -, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hEE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  refine ⟨(2 * E) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2), 10 / n77_m9_c1 (1 / 20) κ,
    min (n77_m9_c1 (1 / 20) κ / 4) (min tR (π / 2)), by positivity, by positivity,
    lt_min (by positivity) (lt_min htR (by positivity)), fun x hx h1 h2 ht K ↦ ?_⟩
  have hn := n62_s_norm_t x
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hn] at this; nlinarith
  have hε : |arg x| ≤ 170 * π / 180 := by
    rw [← hEE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hεa := abs_le.1 hε
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h] at hεa; linarith [hεa.2], hx⟩
  set δ : ℝ := π / 180
  have hh : |arg x / 2| ≤ 85 * π / 180 := by
    rw [abs_div, abs_two]; linarith
  have hha := abs_le.1 hh
  have hδ1 : |arg x / 2 - δ| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by simp only [δ]; linarith, by simp only [δ]; linarith⟩
  have hδ2 : |arg x / 2 + δ| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by simp only [δ]; linarith, by simp only [δ]; linarith⟩
  have hδ' : δ < π / 2 - |arg x / 2| := by simp only [δ]; linarith
  have hα : 9 / 100 ≤ π * Real.cos (arg x / 2 - δ) := by
    have hc : Real.cos n77_q10_A ≤ Real.cos (arg x / 2 - δ) := by
      rw [← Real.cos_abs (arg x / 2 - δ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [n77_q10_A_lt]) hδ1
    have := n77_q10_cos88
    nlinarith
  have hrem := hR x hx (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) h1 h2 δ
    (by positivity) hδ1 hδ2
  exact n77_q16_gev_pt hcz hκ hE hslit hx4 (by positivity) hδ' hα (ht.trans (min_le_left _ _))
    hrem K

/-! ### Borel summability from the Gevrey bound -/

/-- **Borel summability of `G(it/2π)` along `[θ₋, θ₊]`** with the coefficients `ã⁰ₖ` of `Φ₀`: the
Borel transform continues to the strips (with the Nevanlinna–Sokal bound) and
`G(it/2π) = 𝒮_θ[B](t)` on `C_R(θ)`. -/
def n77_q16_BS (G : ℂ → ℂ) (θm θp : ℝ) : Prop :=
  ∃ A σ R : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R ∧ ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ σ' > σ, ∀ θ ∈ Icc θm θp, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
      ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R →
      G (I * t / (2 * π)) = borelSum θ B t)

/-- **Nevanlinna–Sokal on the directions `[θ₋, θ₊]`** for a function holomorphic on the cut plane
with a Gevrey bound on the closed sector `[e₁, e₂]` (half degrees), `e₁ ≤ θ₋`, `θ₊ + 180° ≤ e₂`. -/
theorem n77_q16_BS_of {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G slitPlane) {e1 e2 : ℤ}
    (h1 : -360 ≤ e1) (h2 : e2 ≤ 360)
    (hgev : ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 → n77_q10_hd e1 ≤ arg x →
      arg x ≤ n77_q10_hd e2 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
        ‖G x - ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t x‖) ^ K)
    {θm θp : ℝ} (hθ : θm ≤ θp) (hθ1 : n77_q10_hd e1 ≤ θm) (hθ2 : θp + π ≤ n77_q10_hd e2) :
    n77_q16_BS G θm θp := by
  have hpi := Real.pi_pos
  obtain ⟨A, Bc, t₁, hA, hB, ht₁, hgev⟩ := hgev
  set t₀ := min t₁ (2 * π)
  have ht₀ : 0 < t₀ := lt_min ht₁ (by positivity)
  refine ⟨A, Bc, t₀, hA, hB, ht₀, ?_⟩
  have hsec : ∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc t₀ →
      I * t / (2 * π) ∈ n77_q10_sec 1 e1 e2 := fun θ hθ' t ht ↦
    n77_q10_disc_sec h1 h2 ht₀ (by simp only [t₀]; linarith [min_le_right t₁ (2 * π)])
      (hθ1.trans hθ'.1) (by linarith [hθ'.2]) ht
  have hdiffL : Differentiable ℂ (fun t : ℂ ↦ I * t / (2 * π)) := by fun_prop
  obtain ⟨B, hBd, hBs, hBb, hBe⟩ := nevanlinna_sokal_sector (f := fun t ↦ G (I * t / (2 * π)))
    (c := n62_s_a0) (A := A) (σ := Bc) (R := t₀) (Θ := Icc θm θp) (θ₀ := θm) ⟨le_rfl, hθ⟩ hB ht₀
    (fun θ hθ' ↦ hG.comp hdiffL.differentiableOn fun t ht ↦ (hsec θ hθ' t ht).1)
    (fun θ hθ' N t ht ↦ by
      have hm := hsec θ hθ' t ht
      have hn := n77_m9_norm_lt_of_disc ht₀ ht
      rw [n77_m9_norm_rot] at hn
      have := hgev (I * t / (2 * π)) (slitPlane_ne_zero hm.1) hm.2.2.1.le hm.2.2.2.le
        (by rw [n77_q10_t_it]; exact hn.le.trans (min_le_left _ _)) N
      rw [n77_q10_t_it] at this
      refine this.trans (le_of_eq ?_)
      rw [mul_pow]; ring)
  exact ⟨B, hBd, hBs, hBb, hBe⟩

/-! ### The cut-plane functions of `ψ₀*` -/

/-- `Pq^{1/2}J(b + 1/(2b))` on the cut plane. -/
def n77_q16_GJ (x : ℂ) : ℂ :=
  n33_P x * qOf (x / 2) * n33_FJ x (z9_b x + 1 / (2 * z9_b x))

/-- `Pq^{1/2}(J − I)(b + 1/(2b))` on the cut plane. -/
def n77_q16_GJI (x : ℂ) : ℂ :=
  n33_P x * qOf (x / 2) *
    (n33_FJ x (z9_b x + 1 / (2 * z9_b x)) - n33_FI x (z9_b x + 1 / (2 * z9_b x)))

lemma n77_q16_FIJ_diff {u : ℂ → ℂ} {x : ℂ} (hx : x ∈ slitPlane) (hu : DifferentiableAt ℂ u x) :
    DifferentiableAt ℂ (fun s : ℂ ↦ n33_FI s (u s)) x ∧
    DifferentiableAt ℂ (fun s : ℂ ↦ n33_FJ s (u s)) x := by
  have hm : (x, u x) ∈ slitPlane ×ˢ (univ : Set ℂ) := ⟨hx, mem_univ _⟩
  have hU : slitPlane ×ˢ (univ : Set ℂ) ∈ 𝓝 (x, u x) :=
    (isOpen_slitPlane.prod isOpen_univ).mem_nhds hm
  have hI := (n33_holo.1.differentiableAt hU).comp x (differentiableAt_id.prodMk hu)
  have hJ := (n33_holo.2.differentiableAt hU).comp x (differentiableAt_id.prodMk hu)
  exact ⟨hI, hJ⟩

lemma n77_q16_u_diff (k : ℂ) {x : ℂ} (hx : x ∈ slitPlane) :
    DifferentiableAt ℂ (fun s : ℂ ↦ z9_b s + k / (2 * z9_b s)) x := by
  have hb : DifferentiableAt ℂ z9_b x := n33_differentiableAt_b hx
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)
  exact hb.add ((differentiableAt_const _).div (hb.const_mul 2) (mul_ne_zero two_ne_zero hb0))

lemma n77_q16_q_diff (x : ℂ) : DifferentiableAt ℂ (fun s : ℂ ↦ qOf (s / 2)) x := by
  unfold qOf; fun_prop

lemma n77_q16_GJ_diff : DifferentiableOn ℂ n77_q16_GJ slitPlane := by
  intro x hx
  have hP := n33_differentiableAt_P hx
  have hJ := (n77_q16_FIJ_diff hx (n77_q16_u_diff 1 hx)).2
  exact ((hP.mul (n77_q16_q_diff x)).mul hJ).differentiableWithinAt

lemma n77_q16_GJI_diff : DifferentiableOn ℂ n77_q16_GJI slitPlane := by
  intro x hx
  have hP := n33_differentiableAt_P hx
  obtain ⟨hI, hJ⟩ := n77_q16_FIJ_diff hx (n77_q16_u_diff 1 hx)
  exact ((hP.mul (n77_q16_q_diff x)).mul (hJ.sub hI)).differentiableWithinAt

lemma n77_q16_qq (x : ℂ) : qOf x * cexp (-(π * I * x)) = qOf (x / 2) := by
  unfold qOf; rw [← Complex.exp_add]; congr 1; ring

lemma n77_q16_ab {x : ℂ} (hx : x ≠ 0) (c : ℝ) :
    ((c : ℂ) + x) / z9_b x = z9_b x + (2 * c) / (2 * z9_b x) := by
  have hb := MockTheta.Z7.z7_sqrt_ne hx
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx
  calc ((c : ℂ) + x) / z9_b x = ((c : ℂ) + z9_b x ^ 2) / z9_b x := by rw [hb2]
    _ = _ := by field_simp; ring

/-- `G_{1/2} = Pq^{1/2}J(b + 1/(2b))`. -/
lemma n77_q16_Gc_half {x : ℂ} (hx : x ≠ 0) : n77_q16_Gc (1 / 2) x = n77_q16_GJ x := by
  have e : cexp (-(π * I * (((1 / 2 : ℝ) : ℂ) + x))) = -I * cexp (-(π * I * x)) := by
    rw [show -(π * I * (((1 / 2 : ℝ) : ℂ) + x)) = -(π / 2 * I) + -(π * I * x) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg (π / 2 * I), Complex.exp_pi_div_two_mul_I, inv_I]
  rw [n77_q16_Gc, n77_q16_GJ, e, n77_q16_ab hx, ← n77_q16_qq]
  have : (2 * ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [this]
  linear_combination (-(qOf x * cexp (-(π * I * x)) * n33_P x *
    n33_FJ x (z9_b x + 1 / (2 * z9_b x)))) * I_mul_I

/-- `G_{3/2} = −Pq^{1/2}J(b + 3/(2b))`. -/
lemma n77_q16_Gc_three {x : ℂ} (hx : x ≠ 0) : n77_q16_Gc (3 / 2) x =
    -(n33_P x * qOf (x / 2) * n33_FJ x (z9_b x + 3 / (2 * z9_b x))) := by
  have e : cexp (-(π * I * (((3 / 2 : ℝ) : ℂ) + x))) = I * cexp (-(π * I * x)) := by
    rw [show -(π * I * (((3 / 2 : ℝ) : ℂ) + x)) = (π / 2 * I + -(2 * π * I)) + -(π * I * x) by
      push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_neg (2 * π * I),
      Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I]; simp
  rw [n77_q16_Gc, e, n77_q16_ab hx, ← n77_q16_qq]
  have : (2 * ((3 / 2 : ℝ) : ℂ)) = 3 := by push_cast; ring
  rw [this]
  linear_combination (qOf x * cexp (-(π * I * x)) * n33_P x *
    n33_FJ x (z9_b x + 3 / (2 * z9_b x))) * I_mul_I

/-- **`J(u) − I(u) = −J(u + 1/b)`** at `u = b + 1/(2b)`, on the sector `|arg x| < 179.5°`,
`|x| < 1` (identity theorem from the real axis, v30 Proposition E and the real-axis identity). -/
theorem n77_q16_JmI {x : ℂ} (hx : x ∈ n77_q10_sec 1 (-359) 359) :
    n33_FJ x (z9_b x + 1 / (2 * z9_b x)) - n33_FI x (z9_b x + 1 / (2 * z9_b x)) =
      -n33_FJ x (z9_b x + 3 / (2 * z9_b x)) := by
  have hpi := Real.pi_pos
  have hU : n77_q10_sec 1 (-359) 359 ⊆ slitPlane := fun x hx ↦ hx.1
  have hf : DifferentiableOn ℂ (fun s ↦ n33_FJ s (z9_b s + 1 / (2 * z9_b s)) -
      n33_FI s (z9_b s + 1 / (2 * z9_b s))) (n77_q10_sec 1 (-359) 359) := fun x hx ↦ by
    obtain ⟨hI, hJ⟩ := n77_q16_FIJ_diff (hU hx) (n77_q16_u_diff 1 (hU hx))
    exact (hJ.sub hI).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun s ↦ -n33_FJ s (z9_b s + 3 / (2 * z9_b s)))
      (n77_q10_sec 1 (-359) 359) := fun x hx ↦
    (n77_q16_FIJ_diff (hU hx) (n77_q16_u_diff 3 (hU hx))).2.neg.differentiableWithinAt
  refine n77_q10_sec_unique one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg
    (fun y hy _ ↦ ?_) hx
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hb : z9_b (y : ℂ) ≠ 0 := MockTheta.Z7.z7_sqrt_ne hy0
  have hb2 : z9_b (y : ℂ) ^ 2 = y := MockTheta.Z7.z7_sqrt_sq hy0
  have e1 : z9_b (y : ℂ) + 1 / (2 * z9_b y) = (((y + 1 / 2 : ℝ) : ℂ)) / z9_b y := by
    rw [eq_div_iff hb]; push_cast; field_simp; linear_combination 2 * hb2
  have e2 : z9_b (y : ℂ) + 3 / (2 * z9_b y) = (((y + 1 / 2 + 1 : ℝ) : ℂ)) / z9_b y := by
    rw [eq_div_iff hb]; push_cast; field_simp; linear_combination 2 * hb2
  rw [e1, e2, ← (n77_q15_real_eq hy _).1, ← (n77_q15_real_eq hy _).2,
    ← (n77_q15_real_eq hy _).2,
    MockTheta.N63.n63_e_JmI_line hy (by positivity) (by linarith) (y + 1 / 2),
    MockTheta.N63.n63_e_J_line hy (y + 1 / 2 + 1)]

end MockTheta.N77
