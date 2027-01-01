module

public import MockTheta.N75HT188d
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 5: the inner sums and the decomposition for `b < 0`

* For `b ≤ 0` and `0 ≤ w₀ < log 2`: `I_n(t) − J_n(nt) → 0` uniformly in the `n` with
  `|b|·Nnt ≤ w₀` (`n75_h_IJ_w`), so `W_k → Ω⁺(ζ)` uniformly in a window around `v_c` when
  `|b|v_c < log 2` (`n75_h_W_approx_neg`).
* The double series converges absolutely (Lemma P167 of v174), and for a finite set `S` of blocks
  `f = Σ_{k∈S} β_{Nk}W_k + Σ_{n ∉ blocks of S} β_n I_n`, the rest bounded by the sum of the
  moduli of the terms `(m, n)` with `⌊n/N⌋ ∉ S` (`n75_h_decomp_neg`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.N55 MockTheta.K159

section Inner

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b d : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hs : s = 1 ∨ s = -1)
include hN hζ ha had hs

/-- For `b ≤ 0`: `I_n(t) − J_n(nt) → 0` uniformly in the `n` with `|b|·Nnt ≤ w₀`. -/
lemma n75_h_IJ_w (hb : b ≤ 0) {w₀ : ℝ} (hw : w₀ < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ n : ℕ, -(b : ℝ) * (N * (n * t)) ≤ w₀ →
      Summable (n75_h_tm ζ a b d s t n) ∧
      ‖n75_h_I188 ζ a b d s t n - n75_h_J N ζ a b d s n (n * t)‖ ≤ ε := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  obtain ⟨C, ρ, t₂, hC, hρ0, hρ1, ht₂, hd⟩ := n75_h_dom_w hN hζ ha had hs hw
  set D : ℝ → ℝ := fun t ↦ ∑' m : ℕ, ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖ *
    Real.exp (w₀ * m / N) with hDdef
  have hbd2 : ∀ t : ℝ, 0 ≤ t → t ≤ t₂ → ∀ m : ℕ,
      ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖ * Real.exp (w₀ * m / N) ≤
        2 * C * ρ ^ m := by
    intro t ht htt m
    have h1 := hd t ht htt m
    have h2 := hd 0 le_rfl ht₂.le m
    have := mul_le_mul_of_nonneg_right (norm_sub_le (n75_d_gam179 ζ a d s t m)
      (n75_d_gam179 ζ a d s 0 m)) (Real.exp_pos (w₀ * m / N)).le
    linarith
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun t m ↦ ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖ *
        Real.exp (w₀ * m / N))
      (g := fun _ ↦ (0 : ℝ)) (bound := fun m ↦ 2 * C * ρ ^ m)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _) (fun m ↦ ?_) ?_
    · simpa using h
    · have := (((n75_d_gam179_tendsto hN hζ a d s m).sub_const
        (n75_d_gam179 ζ a d s 0 m)).norm).mul_const (Real.exp (w₀ * m / N))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT ht₂] with t h m
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbd2 t h.1.le h.2.le m
  obtain ⟨t₁, ht₁, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hD ε hε
  refine ⟨min (t₁ / 2) t₂, by positivity, fun t ht htt n hn ↦ ?_⟩
  have htt₁ : t < t₁ := by linarith [min_le_left (t₁ / 2) t₂]
  have htt₂ : t ≤ t₂ := htt.trans (min_le_right _ _)
  have hDt := h (x := t) ht (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htt₁)
  rw [Real.dist_eq, sub_zero] at hDt
  have hexp : ∀ m : ℕ, Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) ≤ Real.exp (w₀ * m / N) := by
    intro m
    refine Real.exp_le_exp.2 ?_
    have e : -(t * ((b * m * n : ℤ) : ℝ)) = (-(b : ℝ) * (N * (n * t))) * m / N := by
      push_cast; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) hNr.le
  have hbd : ∀ m : ℕ, ‖n75_h_tm ζ a b d s t n m‖ ≤ C * ρ ^ m := by
    intro m
    rw [n75_h_tm, norm_mul, n75_d_norm_qpow hN.pos hζ]
    exact (mul_le_mul_of_nonneg_left (hexp m) (norm_nonneg _)).trans (hd t ht.le htt₂ m)
  have hsI := Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C) hbd
  refine ⟨hsI, ?_⟩
  have hv : Real.exp (-(b * N * (n * t))) < 2 := by
    have h1 : Real.exp (-(b * N * (n * t))) ≤ Real.exp w₀ := Real.exp_le_exp.2 (by
      have : -(b * N * (n * t)) = -(b : ℝ) * (N * (n * t)) := by ring
      rw [this]; exact hn)
    have h2 : Real.exp w₀ < 2 := by
      rw [← Real.exp_log two_pos]; exact Real.exp_lt_exp.2 hw
    linarith
  have hJ := n75_h_J_hasSum hN hζ had hs n hv
  have hdiff : ∀ m : ℕ, ‖n75_h_tm ζ a b d s t n m - n75_h_jt ζ a b d s n (n * t) m‖ ≤
      ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖ * Real.exp (w₀ * m / N) := by
    intro m
    rw [n75_h_tm, n75_h_jt, n75_h_qpow]
    have e : (Real.exp (-(t * ((b * m * n : ℤ) : ℝ))) : ℂ) =
        (Real.exp (-(b * (n * t) * m)) : ℂ) := by congr 2; push_cast; ring
    rw [e, show n75_d_gam179 ζ a d s t m * (ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ))
      - n75_d_gam179 ζ a d s 0 m * ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ) =
      (n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m) *
        (ζ ^ (b * m * n) * (Real.exp (-(b * (n * t) * m)) : ℂ)) by ring, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, norm_zpow, hζ.norm'_eq_one hN.pos.ne', one_zpow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have := hexp m
    rwa [show -(t * ((b * m * n : ℤ) : ℝ)) = -(b * (n * t) * m) by push_cast; ring] at this
  have hsD : Summable (fun m ↦ ‖n75_d_gam179 ζ a d s t m - n75_d_gam179 ζ a d s 0 m‖ *
      Real.exp (w₀ * m / N)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hbd2 t ht.le htt₂)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (2 * C))
  have hsub := (hsI.hasSum.sub hJ)
  rw [n75_h_I188, ← hsub.tsum_eq]
  have hs3 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff hsD
  refine (norm_tsum_le_tsum_norm hs3).trans ?_
  refine (hs3.tsum_le_tsum hdiff hsD).trans ?_
  exact (le_abs_self _).trans hDt.le

end Inner

section Window

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hc : 0 < c) (hs : s = 1 ∨ s = -1) (hb : b < 0)
  {vc : ℝ} (hvc0 : 0 < vc) (hlog : |(b : ℝ)| * vc < Real.log 2)
include hN hζ ha had hc hs hb hvc0 hlog

/-- For `b < 0`, `|b|v_c < log 2`: `W_k → Ω⁺(ζ)` uniformly in a window. -/
lemma n75_h_W_approx_neg {η : ℝ} (hη : 0 < η) : ∃ ε₀ t₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ k : ℕ, |k * (N ^ 2 * t) - vc| ≤ ε₀ →
      ‖n75_h_W188 N ζ s a b c d e t k - n75_h_Omega188 N ζ s a b c d e vc‖ ≤ η := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  have hbr : (b : ℝ) < 0 := by exact_mod_cast hb
  have habs : |(b : ℝ)| = -b := abs_of_neg hbr
  set δ₁ := Real.log 2 - |(b : ℝ)| * vc with hδ₁
  have hδ₁0 : 0 < δ₁ := by linarith
  set w₀ := |(b : ℝ)| * vc + δ₁ / 2 with hw₀
  have hw : w₀ < Real.log 2 := by linarith
  set ε₁ := δ₁ / (4 * (|(b : ℝ)| + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hbε : |(b : ℝ)| * (2 * ε₁) ≤ δ₁ / 2 := by
    rw [hε₁]
    have : |(b : ℝ)| / (|(b : ℝ)| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have e : |(b : ℝ)| * (2 * (δ₁ / (4 * (|(b : ℝ)| + 1)))) =
        δ₁ / 2 * (|(b : ℝ)| / (|(b : ℝ)| + 1)) := by field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) this
  have hv : Real.exp (-(b * vc)) < 2 := by
    rw [← Real.exp_log two_pos]
    refine Real.exp_lt_exp.2 ?_
    rw [habs] at hlog; linarith
  obtain ⟨δ, hδ, hG⟩ := Metric.continuousAt_iff.1
    (n75_h_G188_cont (N := N) ζ hs a b c d e hv) (η / 2) (by positivity)
  set Rs := n75_d_Rs N c e with hRs
  have hRs0 : 0 ≤ Rs := n75_d_Rs_nonneg N c e
  obtain ⟨t₁, ht₁, hL⟩ := n75_h_IJ_w hN hζ ha had hs hb.le hw
    (ε := η / (2 * (Rs + 1))) (by positivity)
  refine ⟨min (min (δ / 2) (1 / 2)) ε₁, min t₁ (min (δ / 2) (ε₁ / N ^ 2)), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), by positivity, fun t ht ht₀ k hk ↦ ?_⟩
  have htt₁ : t ≤ t₁ := ht₀.trans (min_le_left _ _)
  have htδ : t ≤ δ / 2 := ht₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htN : t ≤ ε₁ / N ^ 2 := ht₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hNt : (N : ℝ) ^ 2 * t ≤ ε₁ := by
    rw [le_div_iff₀ (by positivity)] at htN; linarith
  have hε₁1 : ε₁ ≤ 1 / 4 := by
    rw [hε₁, div_le_iff₀ (by positivity)]
    have : δ₁ ≤ Real.log 2 := by
      have : 0 ≤ |(b : ℝ)| * vc := by positivity
      linarith
    have := Real.log_two_lt_d9
    nlinarith [abs_nonneg (b : ℝ)]
  have htt : t ≤ 1 := by nlinarith
  set u : ℝ := k * (N ^ 2 * t) with hu
  have hu0 : 0 ≤ u := by positivity
  have hku : |u - vc| ≤ δ / 2 := hk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hku1 : u ≤ vc + ε₁ := by
    have := hk.trans (min_le_right _ _); linarith [le_abs_self (u - vc)]
  have hG1 : ‖n75_h_G188 N ζ s a b c d e u t - n75_h_Omega188 N ζ s a b c d e vc‖ ≤ η / 2 := by
    have h := hG (x := (u, t)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_pos ht]
      exact max_lt (by linarith) (by linarith))
    rw [dist_eq_norm, n75_h_G188_vc hN.pos] at h
    exact h.le
  have hW1 : ‖n75_h_W188 N ζ s a b c d e t k - n75_h_G188 N ζ s a b c d e u t‖ ≤ η / 2 := by
    rw [n75_h_W188, n75_h_G188, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : ZMod N, ‖n75_d_R180 N ζ c e j.val u t * n75_h_I188 ζ a b d s t (j.val + N * k) -
          n75_d_R180 N ζ c e j.val u t * n75_h_J N ζ a b d s j.val (u / N + j.val * t)‖ ≤
        ∑ j : ZMod N, Real.exp |(n75_d_E1 c e j.val : ℝ)| * 2 ^ j.val * (η / (2 * (Rs + 1))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← mul_sub, norm_mul]
          have hn : (((j.val + N * k : ℕ) : ℝ) * t) = u / N + j.val * t := by
            rw [hu]; push_cast; field_simp; ring
          have hjN : (j.val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt j).le
          have hnw : -(b : ℝ) * (N * (((j.val + N * k : ℕ) : ℝ) * t)) ≤ w₀ := by
            rw [hn]
            have e1 : (N : ℝ) * (u / N + j.val * t) = u + N * j.val * t := by field_simp
            rw [e1]
            have h2 : (N : ℝ) * j.val * t ≤ ε₁ := by
              have h0 : (N : ℝ) * j.val ≤ N ^ 2 := by
                rw [sq]; exact mul_le_mul_of_nonneg_left hjN hNr.le
              have := mul_le_mul_of_nonneg_right h0 ht.le
              linarith
            have h3 : u + N * j.val * t ≤ vc + 2 * ε₁ := by linarith
            have h4 : -(b : ℝ) * (u + N * j.val * t) ≤ -(b : ℝ) * (vc + 2 * ε₁) :=
              mul_le_mul_of_nonneg_left h3 (by linarith)
            have h5 : -(b : ℝ) * (vc + 2 * ε₁) = -(b : ℝ) * vc + -(b : ℝ) * (2 * ε₁) := by ring
            rw [hw₀, habs]
            rw [habs] at hbε
            linarith
          have h := (hL t ht htt₁ (j.val + N * k) hnw).2
          rw [hn, n75_h_J_period hN.pos hζ] at h
          exact mul_le_mul (n75_d_R180_bd hN.pos hζ hc.le j.val hu0 ht.le htt) h (norm_nonneg _)
            (by positivity)
      _ = Rs * (η / (2 * (Rs + 1))) := by rw [hRs, n75_d_Rs, Finset.sum_mul]
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  calc _ ≤ ‖n75_h_W188 N ζ s a b c d e t k - n75_h_G188 N ζ s a b c d e u t‖ +
        ‖n75_h_G188 N ζ s a b c d e u t - n75_h_Omega188 N ζ s a b c d e vc‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add hW1 hG1
    _ = η := by ring

end Window

end MockTheta.N75
