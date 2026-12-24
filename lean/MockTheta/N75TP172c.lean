module

public import MockTheta.N75TP172b
import Mathlib.Tactic

/-!
# v178 Lemma P172 (d), sharp power: the tail and the denominator

For a primitive `N`-th root of unity `ζ`, `N = 2M`, `q = ζe^{−t}`, `0 < Nt ≤ 1`, `‖u‖ = 1`:

* `n75_t_tail_le`: `‖(uq; q)_∞‖ ≤ exp(−Re Li₂(u^N)/(N²t) + log(2/t) + N·B)`;
* `n75_t_den_ge`: `‖(−q; q)_∞‖ ≥ exp(−π²/(6N²t) − N·B′)`,

with constants `B`, `B′` depending on `N` only. The factors `1 − uq^{j+1}` are split into the
`N` classes `j ≡ c (mod N)`; each class is `1 − w_c e^{−x}` along `x = (c+1)t + kNt` with
`w_c = uζ^{c+1}`, compared with the primitive `F_{w_c}` (`N75TP172b`); the class values
`F_{w_c}(0) = Re Li₂(w_c)` add up to `Re Li₂(u^N)/N` (`n75_t_li2_dist`). At most one class has
`w_c` near `1`; only that class costs `log(2/t)`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- Reindexing `j = c + mk`. -/
lemma n75_t_prod_reindex {β : Type*} [CommMonoid β] (φ : ℕ → β) (m K : ℕ) :
    ∏ j ∈ range (m * K), φ j = ∏ c ∈ range m, ∏ k ∈ range K, φ (c + m * k) := by
  rw [Finset.prod_comm]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add_one, prod_range_add, ih, prod_range_succ]
    congr 1
    exact prod_congr rfl fun c _ ↦ by rw [add_comm]

/-- The factor with index `c + Nk`. -/
lemma n75_t_factor (hζ : IsPrimitiveRoot ζ (2 * M)) (u : ℂ) (t : ℝ) (c k : ℕ) :
    1 - u * (ζ * cexp (-(t : ℂ))) * (ζ * cexp (-(t : ℂ))) ^ (c + 2 * M * k) =
      1 - u * ζ ^ (c + 1) * ((Real.exp (-(((c : ℝ) + 1) * t + k * (2 * M * t))) : ℝ) : ℂ) := by
  have hz : ζ ^ (c + 2 * M * k + 1) = ζ ^ (c + 1) := by
    rw [show c + 2 * M * k + 1 = c + 1 + 2 * M * k by ring, pow_add, pow_mul, hζ.pow_eq_one,
      one_pow, mul_one]
  rw [mul_assoc u, ← pow_succ', mul_pow, hz, ← Complex.exp_nat_mul, Complex.ofReal_exp,
    ← mul_assoc]
  congr 2
  push_cast; ring

lemma n75_t_factor_pos {w : ℂ} (hw : ‖w‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    0 < ‖1 - w * (Real.exp (-x) : ℂ)‖ := by
  have h := n75_t_norm_we_lt hw hx
  have : ‖(1 : ℂ)‖ - ‖w * (Real.exp (-x) : ℂ)‖ ≤ ‖1 - w * (Real.exp (-x) : ℂ)‖ :=
    norm_sub_norm_le _ _
  rw [norm_one] at this
  linarith

/-- `‖(uq; q)_{Nk}‖ = exp(Σ_c Σ_k log ‖1 − w_c e^{−x_{c,k}}‖)`. -/
lemma n75_t_norm_partial (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {u : ℂ} (hu : ‖u‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ‖qPochhammer (u * (ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (2 * M * K)‖ =
      Real.exp (∑ c ∈ range (2 * M), ∑ k ∈ range K,
        n75_t_f (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t))) := by
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  unfold qPochhammer
  rw [n75_t_prod_reindex, norm_prod, Real.exp_sum]
  refine prod_congr rfl fun c _ ↦ ?_
  rw [norm_prod, Real.exp_sum]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [n75_t_factor hζ, n75_t_f, Real.exp_log]
  refine n75_t_factor_pos ?_ (by positivity)
  rw [norm_mul, norm_pow, hζn, one_pow, mul_one]; exact hu

lemma n75_t_tendsto_poch (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (a : ℂ) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun K : ℕ ↦ ‖qPochhammer a (ζ * cexp (-(t : ℂ))) (2 * M * K)‖) atTop
      (𝓝 ‖qPochhammerInf a (ζ * cexp (-(t : ℂ)))‖) := by
  have h := tendsto_qPochhammer_qPochhammerInf a (n75_m_norm_q_lt hζ hM ht)
  have hK : Tendsto (fun K : ℕ ↦ 2 * M * K) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega)
  exact (continuous_norm.tendsto _).comp (h.comp hK)

lemma n75_t_tendsto_pt {x₀ h : ℝ} (hh : 0 < h) :
    Tendsto (fun K : ℕ ↦ x₀ + K * h) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hh)

lemma n75_t_tendsto_g : Tendsto (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at this
  exact this

/-- The radius `ρ = c_N/2`: at most one `c < N` has `‖1 − uζ^{c+1}‖ < ρ`. -/
lemma n75_t_card_sing (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {u : ℂ} (hu : ‖u‖ = 1) :
    ((range (2 * M)).filter fun c ↦ ‖1 - u * ζ ^ (c + 1)‖ < rootGap (2 * M) / 2).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_range] at ha hb
  by_contra hab
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  -- `‖ζ^{a+1} − ζ^{b+1}‖ < c_N`
  have h1 : ‖u * ζ ^ (a + 1) - u * ζ ^ (b + 1)‖ < rootGap (2 * M) := by
    have := norm_add_le (u * ζ ^ (a + 1) - 1) (1 - u * ζ ^ (b + 1))
    rw [show u * ζ ^ (a + 1) - 1 + (1 - u * ζ ^ (b + 1)) = u * ζ ^ (a + 1) - u * ζ ^ (b + 1) by
      ring, norm_sub_rev (u * ζ ^ (a + 1)) 1] at this
    linarith [ha.2, hb.2]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hD : ¬ 2 * M ∣ b - a := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega
    have h2 := rootGap_le_norm_one_sub_pow_mul (by omega) hζ hD (y := 1) zero_le_one
    have e : u * ζ ^ (a + 1) - u * ζ ^ (b + 1) = u * ζ ^ (a + 1) * (1 - ζ ^ (b - a) * (1 : ℝ)) := by
      rw [Complex.ofReal_one, mul_one, mul_sub, mul_one, mul_assoc, ← pow_add,
        show a + 1 + (b - a) = b + 1 by omega]
    rw [e, norm_mul, norm_mul, hu, norm_pow, hζn, one_pow, one_mul, one_mul] at h1
    linarith
  · have hD : ¬ 2 * M ∣ a - b := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega
    have h2 := rootGap_le_norm_one_sub_pow_mul (by omega) hζ hD (y := 1) zero_le_one
    have e : u * ζ ^ (a + 1) - u * ζ ^ (b + 1) =
        -(u * ζ ^ (b + 1) * (1 - ζ ^ (a - b) * (1 : ℝ))) := by
      rw [Complex.ofReal_one, mul_one, mul_sub, mul_one, mul_assoc, ← pow_add,
        show b + 1 + (a - b) = a + 1 by omega]
      ring
    rw [e, norm_neg, norm_mul, norm_mul, hu, norm_pow, hζn, one_pow, one_mul, one_mul] at h1
    linarith

/-- The constant `B_N = 1 + log 2 + 2/δ + log(1/δ)`, `δ = c_N/4`. -/
def n75_t_B (M : ℕ) : ℝ :=
  1 + Real.log 2 + 2 / (rootGap (2 * M) / 4) + Real.log (1 / (rootGap (2 * M) / 4))

lemma n75_t_B_nonneg (hM : 0 < M) : 0 ≤ n75_t_B M := by
  have h0 := rootGap_pos (show 0 < 2 * M by omega)
  have h1 := rootGap_le_one (2 * M)
  unfold n75_t_B
  have : 0 ≤ Real.log (1 / (rootGap (2 * M) / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- One class of the tail: `h·Σ_k f_c ≤ F_c(x_K) − F_c(0) + h(B + [c singular]·log(2/t))
− (h/2)·log(1 − e^{−x_K})`. -/
lemma n75_t_tail_class (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 < t) (hh1 : 2 * M * t ≤ 1) (c : ℕ) (hc : c < 2 * M) (K : ℕ) :
    (2 * M * t) * ∑ k ∈ range K, n75_t_f (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t)) ≤
      n75_t_F (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + K * (2 * M * t)) -
        n75_t_F (u * ζ ^ (c + 1)) 0 +
      (2 * M * t) * (n75_t_B M + (if ‖1 - u * ζ ^ (c + 1)‖ < rootGap (2 * M) / 2 then
        Real.log (2 / t) else 0)) -
      (2 * M * t) / 2 * Real.log (1 - Real.exp (-(((c : ℝ) + 1) * t + K * (2 * M * t)))) := by
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hwn : ‖u * ζ ^ (c + 1)‖ = 1 := by rw [norm_mul, norm_pow, hζn, one_pow, mul_one, hu]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hx₀ : 0 < ((c : ℝ) + 1) * t := by positivity
  have hxh : ((c : ℝ) + 1) * t ≤ 2 * M * t := by
    have : (c : ℝ) + 1 ≤ 2 * M := by exact_mod_cast hc
    nlinarith
  have hg0 : Real.log (1 - Real.exp (-(((c : ℝ) + 1) * t + K * (2 * M * t)))) ≤ 0 := by
    have hp : 0 < ((c : ℝ) + 1) * t + K * (2 * M * t) := by positivity
    exact Real.log_nonpos (by have := Real.exp_lt_one_iff.2 (by linarith :
      -(((c : ℝ) + 1) * t + K * (2 * M * t)) < 0); linarith)
      (by have := Real.exp_pos (-(((c : ℝ) + 1) * t + K * (2 * M * t))); linarith)
  have hh : 0 < 2 * M * t := by positivity
  have hρ0 := rootGap_pos (show 0 < 2 * M by omega)
  have hρ1 := rootGap_le_one (2 * M)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlt : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by
    rw [le_div_iff₀ ht]; nlinarith)
  have hlδ : 0 ≤ Real.log (1 / (rootGap (2 * M) / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  split_ifs with hs
  · have h := n75_t_class_sing_le hwn hx₀ hxh hh1 K
    have hL : Real.log (2 / (((c : ℝ) + 1) * t)) ≤ Real.log (2 / t) := by
      refine Real.log_le_log (by positivity) ?_
      refine div_le_div_of_nonneg_left (by norm_num) ht ?_
      have : (1 : ℝ) ≤ c + 1 := by have := c.cast_nonneg (α := ℝ); linarith
      nlinarith
    have : (2 * M * t) * (1 + Real.log 2 + Real.log (2 / (((c : ℝ) + 1) * t))) ≤
        (2 * M * t) * (n75_t_B M + Real.log (2 / t)) := by
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      unfold n75_t_B
      have : 0 ≤ 2 / (rootGap (2 * M) / 4) := by positivity
      linarith
    linarith
  · push Not at hs
    have hlow : ∀ s : ℝ, 0 ≤ s → rootGap (2 * M) / 2 / 2 ≤
        ‖1 - u * ζ ^ (c + 1) * (Real.exp (-s) : ℂ)‖ := fun s hs0 ↦
      half_le_norm_one_sub_mul hwn (by positivity) (by linarith) hs (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by linarith))
    have h := n75_t_class_ns_le hwn.le (by positivity) (by linarith) hlow hx₀ hxh hh1 K
    have e : rootGap (2 * M) / 2 / 2 = rootGap (2 * M) / 4 := by ring
    rw [e] at h
    have : (2 * M * t) * (2 / (rootGap (2 * M) / 4) + Real.log (1 / (rootGap (2 * M) / 4))) ≤
        (2 * M * t) * (n75_t_B M + 0) := by
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      unfold n75_t_B
      linarith
    nlinarith

end MockTheta.N75
