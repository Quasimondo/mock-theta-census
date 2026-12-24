module

public import MockTheta.N75TP172c
import Mathlib.Tactic

/-!
# v178 Lemma P172 (d), sharp power: the tail and denominator bounds

For a primitive `N`-th root of unity `ζ`, `N = 2M`, `q = ζe^{−t}`, `0 < Nt ≤ 1`:

* `n75_t_tail_le`: `‖(uq; q)_∞‖ ≤ exp(−Re Li₂(u^N)/(N²t) + log(2/t) + N·B_N)` for `‖u‖ = 1`;
* `n75_t_den_ge`: `exp(−π²/(6N²t) − N·B′_N) ≤ ‖(−q; q)_∞‖`, `B′_N = 2/c_N + log 2`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_t_sum_F_zero (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ∑ c ∈ range (2 * M), n75_t_F (u * ζ ^ (c + 1)) 0 = (li2 (u ^ (2 * M))).re / (2 * M) := by
  simp_rw [n75_t_F_zero]
  rw [← Complex.re_sum, n75_t_li2_dist (by omega) hζ hu, Complex.div_natCast_re]
  push_cast; ring

lemma n75_t_tendsto_F_pt {w : ℂ} (hw : ‖w‖ ≤ 1) {x₀ h : ℝ} (hh : 0 < h) :
    Tendsto (fun K : ℕ ↦ n75_t_F w (x₀ + K * h)) atTop (𝓝 0) :=
  (n75_t_F_tendsto hw).comp (n75_t_tendsto_pt hh)

lemma n75_t_tendsto_g_pt {x₀ h : ℝ} (hh : 0 < h) :
    Tendsto (fun K : ℕ ↦ Real.log (1 - Real.exp (-(x₀ + K * h)))) atTop (𝓝 0) :=
  n75_t_tendsto_g.comp (n75_t_tendsto_pt hh)

/-- **The tail.** -/
theorem n75_t_tail_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : 0 < t) (hh1 : 2 * M * t ≤ 1) :
    ‖qPochhammerInf (u * (ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ)))‖ ≤
      Real.exp (-(li2 (u ^ (2 * M))).re / ((2 * M : ℝ) ^ 2 * t) + Real.log (2 / t) +
        2 * M * n75_t_B M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (0 : ℝ) < 2 * M * t := by positivity
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hwn : ∀ c : ℕ, ‖u * ζ ^ (c + 1)‖ ≤ 1 := fun c ↦ by
    rw [norm_mul, norm_pow, hζn, one_pow, mul_one, hu]
  set ind : ℕ → ℝ := fun c ↦
    if ‖1 - u * ζ ^ (c + 1)‖ < rootGap (2 * M) / 2 then Real.log (2 / t) else 0 with hind
  have hle : ∀ K : ℕ, ‖qPochhammer (u * (ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ)))
      (2 * M * K)‖ ≤ Real.exp (∑ c ∈ range (2 * M), (1 / (2 * M * t)) *
        (n75_t_F (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + K * (2 * M * t)) -
          n75_t_F (u * ζ ^ (c + 1)) 0 + (2 * M * t) * (n75_t_B M + ind c) -
          (2 * M * t) / 2 * Real.log (1 - Real.exp (-(((c : ℝ) + 1) * t + K * (2 * M * t)))))) := by
    intro K
    rw [n75_t_norm_partial hζ hM hu.le ht K]
    refine Real.exp_le_exp.2 (sum_le_sum fun c hc ↦ ?_)
    have h1 := n75_t_tail_class hζ hM hu ht hh1 c (mem_range.1 hc) K
    have e : ∑ k ∈ range K, n75_t_f (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t)) =
        1 / (2 * M * t) * ((2 * M * t) * ∑ k ∈ range K,
          n75_t_f (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t))) := by
      rw [← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlim : Tendsto (fun K : ℕ ↦ Real.exp (∑ c ∈ range (2 * M), (1 / (2 * M * t)) *
        (n75_t_F (u * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + K * (2 * M * t)) -
          n75_t_F (u * ζ ^ (c + 1)) 0 + (2 * M * t) * (n75_t_B M + ind c) -
          (2 * M * t) / 2 * Real.log (1 - Real.exp (-(((c : ℝ) + 1) * t + K * (2 * M * t)))))))
      atTop (𝓝 (Real.exp (∑ c ∈ range (2 * M), (1 / (2 * M * t)) *
        (0 - n75_t_F (u * ζ ^ (c + 1)) 0 + (2 * M * t) * (n75_t_B M + ind c) -
          (2 * M * t) / 2 * 0)))) := by
    refine (Real.continuous_exp.tendsto _).comp (tendsto_finsetSum _ fun c _ ↦ ?_)
    refine Tendsto.const_mul _ (Tendsto.sub (Tendsto.add (Tendsto.sub
      (n75_t_tendsto_F_pt (hwn c) hh) tendsto_const_nhds) tendsto_const_nhds)
      (Tendsto.const_mul _ (n75_t_tendsto_g_pt hh)))
  have hmain := le_of_tendsto_of_tendsto' (n75_t_tendsto_poch hζ hM _ ht) hlim hle
  refine hmain.trans (Real.exp_le_exp.2 ?_)
  have e1 : ∀ c ∈ range (2 * M), (1 / (2 * M * t)) *
      (0 - n75_t_F (u * ζ ^ (c + 1)) 0 + (2 * M * t) * (n75_t_B M + ind c) -
        (2 * M * t) / 2 * 0) =
      -(1 / (2 * M * t)) * n75_t_F (u * ζ ^ (c + 1)) 0 + n75_t_B M + ind c := by
    intro c _; field_simp; ring
  rw [sum_congr rfl e1, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
    n75_t_sum_F_zero hζ hM hu.le, nsmul_eq_mul]
  have hind : ∑ c ∈ range (2 * M), ind c ≤ Real.log (2 / t) := by
    simp only [hind]
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard := n75_t_card_sing hζ hM hu
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hlt : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by
      rw [le_div_iff₀ ht]; nlinarith)
    have : ((filter (fun c ↦ ‖1 - u * ζ ^ (c + 1)‖ < rootGap (2 * M) / 2)
        (range (2 * M))).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith
  have e2 : -(1 / (2 * M * t)) * ((li2 (u ^ (2 * M))).re / (2 * M)) =
      -(li2 (u ^ (2 * M))).re / ((2 * M : ℝ) ^ 2 * t) := by
    field_simp
  push_cast
  rw [e2]
  linarith

/-- The constant `B′_N = 2/c_N + log 2`. -/
def n75_t_B2 (M : ℕ) : ℝ := 2 / rootGap (2 * M) + Real.log 2

/-- One class of the denominator. -/
lemma n75_t_den_class (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (hh1 : 2 * M * t ≤ 1) (c : ℕ) (hc : c < 2 * M) (K : ℕ) :
    (if c + 1 = M then n75_t_F (ζ ^ M * ζ ^ (c + 1)) (K * (2 * M * t))
      else n75_t_F (ζ ^ M * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + K * (2 * M * t))) -
      n75_t_F (ζ ^ M * ζ ^ (c + 1)) 0 - (2 * M * t) * n75_t_B2 M ≤
    (2 * M * t) * ∑ k ∈ range K,
      n75_t_f (ζ ^ M * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (0 : ℝ) < 2 * M * t := by positivity
  have hρ0 := rootGap_pos (show 0 < 2 * M by omega)
  have hB : 0 ≤ n75_t_B2 M := by
    unfold n75_t_B2
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  split_ifs with hcM
  · have hw : ζ ^ M * ζ ^ (c + 1) = 1 := by
      rw [hcM, ← pow_add, show M + M = 2 * M by ring, hζ.pow_eq_one]
    have hx : ∀ k : ℕ, ((c : ℝ) + 1) * t + k * (2 * M * t) = 2 * M * t / 2 + k * (2 * M * t) := by
      intro k
      have : ((c : ℝ) + 1) = M := by exact_mod_cast hcM
      rw [this]; ring
    simp_rw [hx, hw]
    have := n75_t_class_mid_ge hh K
    nlinarith
  · have hD : ¬ 2 * M ∣ M + (c + 1) := by
      rintro ⟨d, hd⟩
      rcases d with _ | _ | d
      · omega
      · omega
      · nlinarith
    have hw : ζ ^ M * ζ ^ (c + 1) = ζ ^ (M + (c + 1)) := by rw [← pow_add]
    have hlow : ∀ s : ℝ, 0 ≤ s → rootGap (2 * M) ≤
        ‖1 - ζ ^ M * ζ ^ (c + 1) * (Real.exp (-s) : ℂ)‖ := fun s _ ↦ by
      rw [hw]
      exact rootGap_le_norm_one_sub_pow_mul (by omega) hζ hD (Real.exp_pos _).le
    have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
    have hwn : ‖ζ ^ M * ζ ^ (c + 1)‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow, hζn, one_pow, one_pow, mul_one]
    have hx₀ : 0 < ((c : ℝ) + 1) * t := by positivity
    have hxh : ((c : ℝ) + 1) * t ≤ 2 * M * t := by
      have : (c : ℝ) + 1 ≤ 2 * M := by exact_mod_cast hc
      nlinarith
    have := n75_t_class_ns_ge hwn hρ0 hlow hx₀ hxh hh1 K
    unfold n75_t_B2
    linarith

/-- **The denominator.** -/
theorem n75_t_den_ge (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (hh1 : 2 * M * t ≤ 1) :
    Real.exp (-(π ^ 2 / 6) / ((2 * M : ℝ) ^ 2 * t) - 2 * M * n75_t_B2 M) ≤
      ‖qPochhammerInf (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ)))‖ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (0 : ℝ) < 2 * M * t := by positivity
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hζM := n75_m_zeta_M hζ hM
  have hun : ‖ζ ^ M‖ = 1 := by rw [norm_pow, hζn, one_pow]
  have hwn : ∀ c : ℕ, ‖ζ ^ M * ζ ^ (c + 1)‖ ≤ 1 := fun c ↦ by
    rw [norm_mul, norm_pow, norm_pow, hζn, one_pow, one_pow, mul_one]
  have hneg : -(ζ * cexp (-(t : ℂ))) = ζ ^ M * (ζ * cexp (-(t : ℂ))) := by rw [hζM]; ring
  rw [hneg]
  set V : ℕ → ℕ → ℝ := fun c K ↦ if c + 1 = M then n75_t_F (ζ ^ M * ζ ^ (c + 1)) (K * (2 * M * t))
      else n75_t_F (ζ ^ M * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + K * (2 * M * t)) with hV
  have hge : ∀ K : ℕ, Real.exp (∑ c ∈ range (2 * M), (1 / (2 * M * t)) *
      (V c K - n75_t_F (ζ ^ M * ζ ^ (c + 1)) 0 - (2 * M * t) * n75_t_B2 M)) ≤
      ‖qPochhammer (ζ ^ M * (ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (2 * M * K)‖ := by
    intro K
    rw [n75_t_norm_partial hζ hM hun.le ht K]
    refine Real.exp_le_exp.2 (sum_le_sum fun c hc ↦ ?_)
    have h1 := n75_t_den_class hζ hM ht hh1 c (mem_range.1 hc) K
    have e : ∑ k ∈ range K, n75_t_f (ζ ^ M * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t)) =
        1 / (2 * M * t) * ((2 * M * t) * ∑ k ∈ range K,
          n75_t_f (ζ ^ M * ζ ^ (c + 1)) (((c : ℝ) + 1) * t + k * (2 * M * t))) := by
      rw [← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlim : Tendsto (fun K : ℕ ↦ Real.exp (∑ c ∈ range (2 * M), (1 / (2 * M * t)) *
      (V c K - n75_t_F (ζ ^ M * ζ ^ (c + 1)) 0 - (2 * M * t) * n75_t_B2 M))) atTop
      (𝓝 (Real.exp (∑ c ∈ range (2 * M), (1 / (2 * M * t)) *
      (0 - n75_t_F (ζ ^ M * ζ ^ (c + 1)) 0 - (2 * M * t) * n75_t_B2 M)))) := by
    refine (Real.continuous_exp.tendsto _).comp (tendsto_finsetSum _ fun c _ ↦ ?_)
    refine Tendsto.const_mul _ (Tendsto.sub (Tendsto.sub ?_ tendsto_const_nhds)
      tendsto_const_nhds)
    simp only [hV]
    split_ifs
    · have := n75_t_tendsto_F_pt (hwn c) (x₀ := 0) hh
      simpa using this
    · exact n75_t_tendsto_F_pt (hwn c) hh
  have hmain := le_of_tendsto_of_tendsto' hlim (n75_t_tendsto_poch hζ hM _ ht) hge
  refine le_trans (Real.exp_le_exp.2 ?_) hmain
  have e1 : ∀ c ∈ range (2 * M), (1 / (2 * M * t)) *
      (0 - n75_t_F (ζ ^ M * ζ ^ (c + 1)) 0 - (2 * M * t) * n75_t_B2 M) =
      -(1 / (2 * M * t)) * n75_t_F (ζ ^ M * ζ ^ (c + 1)) 0 - n75_t_B2 M := by
    intro c _; field_simp; ring
  rw [sum_congr rfl e1, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    n75_t_sum_F_zero hζ hM hun.le, nsmul_eq_mul]
  have h1 : (ζ ^ M) ^ (2 * M) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [h1]
  have h2 : (li2 1).re ≤ π ^ 2 / 6 := n75_m_re_li2_le (by simp)
  have e2 : -(1 / (2 * M * t)) * ((li2 1).re / (2 * M)) = -(li2 1).re / ((2 * M : ℝ) ^ 2 * t) := by
    field_simp
  push_cast
  rw [e2]
  have h3 : -(π ^ 2 / 6) / ((2 * M : ℝ) ^ 2 * t) ≤ -(li2 1).re / ((2 * M : ℝ) ^ 2 * t) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

end MockTheta.N75
