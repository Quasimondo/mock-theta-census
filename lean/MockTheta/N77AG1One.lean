module

public import MockTheta.N77AG1OneK
public import MockTheta.N77AB3Minus3
public import MockTheta.N76PP304
public import MockTheta.N76MP298
import Mathlib.Tactic

/-!
# The sector at `q = 1` for `OE(n)` (v232 Theorem 243)

On `τ = t(1 + iσ)`, `t = t_n`, `J = J(n)`, `|σ| ≤ Λ = √224`, with
`S_J(τ) = (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} α_jτ^j`:
* `3 ≤ |σ| ≤ Λ`: Lemma P305 (b) of v232,
  `|g₁(τ)|e^{nt} ≤ Ct^{−1/2}(e^{A₀/(10t)} + e^{0.032/t})e^{nt}`
  (exponents `V/16 + A₀/10`, `V/16 + 0.032`);
* `|σ| ≤ 3`: Lemma P305 (a) with the remainder at the cut (`n77_ag1_K`);
* the model `(t/2π)∫_{−3}^{3}S_J(τ)e^{nτ}dσ = (2/√5)^{1/2}Σ_{j<J} α_j𝔅_j(A₀, n)` up to the arc
  of the circle `|τ| = √10t` (`n77_ab3_seg_sum`), where `Re(A₀/τ) ≤ A₀/(10t)` and
  `Σ_{j<J}|α_j||τ|^j ≤ KJ` (`|α_j| ≤ Kj!ρ₁^{−j}`, `J√10t ≤ ρ₁`).

So (`n77_ag1_sector_one`) the sector gives `M_J(n) = (2/√5)^{1/2}Σ_{j<J} α_j𝔅_j(A₀, n)` up to
`O(t^{−k}e^{0.1265/t})`. The text completes the segment by the arcs `|τ| = √10t` and rays to `−∞`;
here the whole circle `|τ| = √10t` is used (the same exponent `V/16 + A₀/10`).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.Z7 MockTheta.N71 MockTheta.N76

/-- `|Σ_{j<J} c_jz^j| ≤ KJ` when `|c_j| ≤ Kj!ρ^{−j}` and `J|z| ≤ ρ`. -/
lemma n77_ag1_sum_le {c : ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hK : ∀ j, ‖c j‖ ≤ K * j.factorial * ρ⁻¹ ^ j) {J : ℕ} {z : ℂ} (hJz : J * ‖z‖ ≤ ρ) :
    ‖∑ j ∈ Finset.range J, c j * z ^ j‖ ≤ K * J := by
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range J, ‖c j * z ^ j‖ ≤ K := fun j hj ↦ by
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.1 hj).le
    rw [norm_mul, norm_pow]
    have hf : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    have hb : (j : ℝ) * ‖z‖ / ρ ≤ 1 := by
      rw [div_le_one hρ]; exact (mul_le_mul_of_nonneg_right hjJ (norm_nonneg z)).trans hJz
    have hb1 : ((j : ℝ) * ‖z‖ / ρ) ^ j ≤ 1 := pow_le_one₀ (by positivity) hb
    calc ‖c j‖ * ‖z‖ ^ j ≤ K * j.factorial * ρ⁻¹ ^ j * ‖z‖ ^ j := by gcongr; exact hK j
      _ ≤ K * (j : ℝ) ^ j * ρ⁻¹ ^ j * ‖z‖ ^ j := by gcongr
      _ = K * ((j : ℝ) * ‖z‖ / ρ) ^ j := by rw [div_eq_mul_inv]; ring
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one K
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp [mul_comm]

lemma n77_ag1_pMJ_nonneg (J : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 ≤ n76_pMJ J κ := by
  refine Real.sSup_nonneg fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hm : 0 ≤ min (J : ℝ) (0.9 * A0 * κ) :=
    le_min (Nat.cast_nonneg J) (by have := n76_A0_pos; positivity)
  have hp : 0 < n76_fR * κ := mul_pos n76_fR_pos hκ
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith [hx.1])) (Real.rpow_pos_of_pos hp _)).le

/-- `Re(A/z) = A·Re z/|z|²` for real `A`. -/
lemma n77_ag1_re_div (A : ℝ) (z : ℂ) : ((A : ℂ) / z).re = A * z.re / ‖z‖ ^ 2 := by
  rw [Complex.div_re, Complex.sq_norm]; simp

lemma n77_ag1_bI_sum (A : ℂ) (n : ℕ) (J : ℕ) (c : ℕ → ℂ) (τ : ℂ) :
    ∑ j ∈ Finset.range J, c j * bI A n j τ =
      cexp (A / τ) * (∑ j ∈ Finset.range J, c j * τ ^ j) * cexp (n * τ) := by
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bI, Complex.exp_add]; push_cast; ring

/-- The pointwise bounds of the sector at `q = 1`, with one constant. -/
lemma n77_ag1_one_pts : ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → n71_f_t n ≤ ε₀ →
    (∀ σ : ℝ, 3 ≤ |σ| → |σ| ≤ √224 →
      ‖gc 1 ((n71_f_t n : ℂ) * (1 + σ * I)) * cexp (n * ((n71_f_t n : ℂ) * (1 + σ * I)))‖ ≤
        C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n)) ∧
    (∀ σ : ℝ, |σ| ≤ 3 →
      ‖gc 1 ((n71_f_t n : ℂ) * (1 + σ * I)) * cexp (n * ((n71_f_t n : ℂ) * (1 + σ * I))) -
        ((√(2 / √5) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n),
          V190.aP j * bI A0 n j ((n71_f_t n : ℂ) * (1 + σ * I))‖ ≤
        C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n)) := by
  obtain ⟨t₁, C₁, ht₁, hA⟩ := (n76_lemP305_full 3).1
  obtain ⟨t₂, C₂, ht₂, hB⟩ := (n76_lemP305_full √224).2
  refine ⟨|C₁| * (2 + 344 * Real.exp 3) + 2 * |C₂|, 3, min (min t₁ t₂) 0.004, by positivity,
    fun n hn htn ↦ ?_⟩
  set t := n71_f_t n
  set J := n71_f_J n
  have ht1 : t ≤ t₁ := htn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht4 : t ≤ 0.004 := htn.trans (min_le_right _ _)
  have hc := n71_f_cut_of hn ht4
  have ht := hc.pos
  have h1t := hc.one_le_inv
  have hJ1 := hc.one_le_J
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := n71_f_nt hn
  have hV := Vcl_le'
  have hA0 := A0_lt
  have hA00 := n76_A0_pos
  have h13 : 1 ≤ (1 / t) ^ 3 := one_le_pow₀ h1t
  have hsq : (√t)⁻¹ ≤ (1 / t) ^ 3 := by
    have hst : t ≤ √t := (Real.le_sqrt ht.le ht.le).2 (by nlinarith)
    have : (√t)⁻¹ ≤ 1 / t := by rw [one_div]; exact inv_anti₀ ht hst
    exact this.trans (le_self_pow₀ h1t (by norm_num))
  have hX : ∀ x : ℝ, x + Vcl / 16 ≤ 0.1265 → Real.exp (x / t) * Real.exp (n * t) ≤
      Real.exp (0.1265 / t) := fun x hx ↦ by
    rw [hnt, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    rw [show x / t + Vcl / (16 * t) = (x + Vcl / 16) / t by field_simp]
    exact div_le_div_of_nonneg_right hx ht.le
  have hnorm : ∀ σ : ℝ, ‖cexp (n * ((t : ℂ) * (1 + σ * I)))‖ = Real.exp (n * t) := fun σ ↦ by
    rw [Complex.norm_exp]; congr 1; simp
  have hE0 : 0 ≤ Real.exp (0.1265 / t) := (Real.exp_pos _).le
  refine ⟨fun σ hσ3 hσΛ ↦ ?_, fun σ hσ3 ↦ ?_⟩
  · -- `3 ≤ |σ| ≤ Λ`
    have hb := hB t σ ht ht2 hσΛ
    rw [re_inv_tau ht] at hb
    have hσ2 : 9 ≤ σ ^ 2 := by
      have := mul_self_le_mul_self (by norm_num) hσ3; rw [← sq_abs]; nlinarith
    have hk : A0 * (1 / (t * (1 + σ ^ 2))) ≤ A0 / 10 / t := by
      rw [show A0 / 10 / t = A0 * (1 / (t * 10)) by field_simp]
      gcongr; linarith
    rw [norm_mul, hnorm]
    have e1 := hX (A0 / 10) (by linarith)
    have e2 := hX 0.032 (by linarith)
    calc ‖gc 1 ((t : ℂ) * (1 + σ * I))‖ * Real.exp (n * t)
        ≤ |C₂| * (1 / t) ^ 3 * (Real.exp (A0 / 10 / t) + Real.exp (0.032 / t)) *
            Real.exp (n * t) := by
          gcongr
          refine hb.trans ?_
          gcongr
          exact le_abs_self _
      _ = |C₂| * (1 / t) ^ 3 * (Real.exp (A0 / 10 / t) * Real.exp (n * t) +
            Real.exp (0.032 / t) * Real.exp (n * t)) := by ring
      _ ≤ |C₂| * (1 / t) ^ 3 * (Real.exp (0.1265 / t) + Real.exp (0.1265 / t)) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ |C₁| * (2 + 344 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
            positivity
          nlinarith
  · -- `|σ| ≤ 3`
    have ha := hA t σ J ht ht1 hσ3 hJ1
    rw [re_inv_tau ht] at ha
    have hs1 : 1 ≤ 1 + σ ^ 2 := by nlinarith
    have hs10 : 1 + σ ^ 2 ≤ 10 := by
      have := sq_le_sq' (abs_le.1 hσ3).1 (abs_le.1 hσ3).2; nlinarith
    have hK := n77_ag1_K hc hs1 hs10
    have hp := n77_ag1_pMJ_nonneg J (show 0 < 1 / (t * (1 + σ ^ 2)) by positivity)
    have e : gc 1 ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))) -
        ((√(2 / √5) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.aP j * bI A0 n j ((t : ℂ) * (1 + σ * I))
        = (gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j) *
            cexp (n * ((t : ℂ) * (1 + σ * I))) := by
      rw [n77_ag1_bI_sum]; ring
    rw [e, norm_mul, hnorm]
    set P := Real.exp (A0 * (1 / (t * (1 + σ ^ 2)))) * (J * n76_pMJ J (1 / (t * (1 + σ ^ 2))))
    have hP0 : 0 ≤ P := by positivity
    have e2 := hX 0.032 (by linarith)
    have e3 : Real.exp (n * t) ≤ Real.exp (0.1265 / t) := by
      have := hX 0 (by linarith); simpa using this
    have hK' : P * Real.exp (n * t) ≤ 344 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
      have : P * Real.exp (n * t) = Real.exp (A0 * (1 / (t * (1 + σ ^ 2)))) * Real.exp (n * t) *
          (J * n76_pMJ J (1 / (t * (1 + σ ^ 2)))) := by simp only [P]; ring
      rw [this]; exact hK
    calc ‖gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ * Real.exp (n * t)
        ≤ (|C₁| * (1 / t) ^ 3 * Real.exp (0.032 / t) + |C₁| * (1 + P)) * Real.exp (n * t) := by
          gcongr
          refine ha.trans (add_le_add ?_ ?_)
          · gcongr; exact le_abs_self _
          · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C₁| * (1 / t) ^ 3 * (Real.exp (0.032 / t) * Real.exp (n * t)) +
            |C₁| * Real.exp (n * t) + |C₁| * (P * Real.exp (n * t)) := by ring
      _ ≤ |C₁| * (1 / t) ^ 3 * Real.exp (0.1265 / t) + |C₁| * ((1 / t) ^ 3 *
            Real.exp (0.1265 / t)) +
            |C₁| * (344 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t)) := by
          gcongr
          nlinarith
      _ ≤ _ := by
          have : 0 ≤ 2 * |C₂| * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by positivity
          nlinarith

/-- **The sector at `q = 1`** for `OE(n)`, the integral of `g₁(τ)e^{nτ}` against
`M_J(n) = (2/√5)^{1/2}Σ_{j<J} α_j𝔅_j(A₀, n)`. -/
theorem n77_ag1_sector_one : ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√224)..√224,
        gc 1 ((n71_f_t n : ℂ) * (1 + σ * I)) * cexp (n * ((n71_f_t n : ℂ) * (1 + σ * I)))) -
      ((√(2 / √5) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n), V190.aP j * z7_bess A0 n j‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n) := by
  obtain ⟨C, k, ε₀, hε₀, hpt⟩ := n77_ag1_one_pts
  obtain ⟨K, hK⟩ := n76_thm240_full.2.2
  have hK' : ∀ j, ‖V190.aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j := fun j ↦ (hK j).1
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK' 0); simpa using this
  obtain ⟨N₀, hN₀⟩ := n77_ab3_eventually_t (lt_min hε₀ (by norm_num : (0 : ℝ) < 0.004))
  set s := √(2 / √5)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨30 * |C| + s * (4 * K), k + 1, N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n hn
  obtain ⟨p1, p2⟩ := hpt n hn1 (htε.trans (min_le_left _ _))
  have ht4 : n71_f_t n ≤ 0.004 := htε.trans (min_le_right _ _)
  have hc := n71_f_cut_of hn1 ht4
  set t := n71_f_t n
  set J := n71_f_J n
  have ht := hc.pos
  have ht1 : t ≤ 1 := by linarith
  have h1t : 1 ≤ 1 / t := hc.one_le_inv
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := n71_f_nt hn1
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have hA0 := A0_lt
  have hA00 := n76_A0_pos
  have hΛ3 : 3 ≤ √224 := Real.le_sqrt_of_sq_le (by norm_num)
  have hΛ15 : √224 ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set Λ := √224
  set G : ℝ → ℂ := fun σ ↦ gc 1 ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I)))
  set Mo : ℝ → ℂ := fun σ ↦ ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J,
    V190.aP j * bI A0 n j ((t : ℂ) * (1 + σ * I))
  have hGc : Continuous G := continuous_gc_line (c := 1) (by simp) ht n
  have hMc : Continuous Mo := continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (n77_ab3_continuous_bI_line _ _ j ht))
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b ↦ hGc.intervalIntegrable a b
  have hMi : ∀ a b, IntervalIntegrable Mo volume a b := fun a b ↦ hMc.intervalIntegrable a b
  -- the model segment
  set M := Real.exp (0.1265 / t) * (K * (1 / t))
  have h10 : √(1 + (3 : ℝ) ^ 2) = √10 := by norm_num
  have h10b : √10 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hseg := n77_ab3_seg_sum A0 n J V190.aP (μ := 3) (M := M) ht (by norm_num)
    (by norm_num) fun z hz hre ↦ by
      rw [h10] at hz
      have hz' : ‖z‖ = √10 * t := by rw [hz, mul_comm]
      have hJz : (J : ℝ) * ‖z‖ ≤ n76_fR := by
        rw [hz']
        calc (J : ℝ) * (√10 * t) = √10 * ((J : ℝ) * t) := by ring
          _ ≤ 4 * (√Vcl / 8) := mul_le_mul h10b hc.Jt_le (by positivity) (by norm_num)
          _ ≤ n76_fR := by norm_num [n76_fR]; linarith [n71_f_kappa_hi]
      have hP := n77_ag1_sum_le n76_fR_pos hK' hJz
      have e : ∑ j ∈ Finset.range J, V190.aP j * bI A0 n j z =
          cexp (A0 / z + n * z) * ∑ j ∈ Finset.range J, V190.aP j * z ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [bI]; push_cast; ring
      rw [e, norm_mul]
      have hJt : (J : ℝ) ≤ 1 / t := hc.J_le_inv
      refine mul_le_mul ?_ (hP.trans (mul_le_mul_of_nonneg_left hJt hK0)) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [Complex.norm_exp, add_re]
      refine Real.exp_le_exp.2 ?_
      have h1 : ((A0 : ℂ) / z).re ≤ A0 / 10 / t := by
        rw [n77_ag1_re_div, hz', mul_pow, Real.sq_sqrt (by norm_num)]
        rw [div_le_div_iff₀ (by positivity) ht]
        have : A0 * z.re * t ≤ A0 * t * t := by
          have := mul_le_mul_of_nonneg_left hre hA00.le
          nlinarith
        nlinarith
      have h2 : ((n : ℂ) * z).re ≤ n * t := by
        rw [show ((n : ℂ) * z).re = n * z.re by simp]
        exact mul_le_mul_of_nonneg_left hre (Nat.cast_nonneg n)
      have h3 : A0 / 10 / t + Vcl / (16 * t) ≤ 0.1265 / t := by
        rw [show A0 / 10 / t + Vcl / (16 * t) = (A0 / 10 + Vcl / 16) / t by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) ht.le
      linarith
  rw [h10] at hseg
  -- the splitting
  have hsplit : (∫ σ in (-Λ)..Λ, G σ) = (∫ σ in (-Λ)..(-3), G σ) +
      (∫ σ in (-3 : ℝ)..3, (G σ - Mo σ)) + (∫ σ in (3 : ℝ)..Λ, G σ) +
      (∫ σ in (-3 : ℝ)..3, Mo σ) := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hGi (-Λ) (-3)) (hGi (-3) Λ)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hGi (-3) 3) (hGi 3 Λ)
    have e4 : (∫ σ in (-3 : ℝ)..3, (G σ - Mo σ)) = (∫ σ in (-3 : ℝ)..3, G σ) -
        ∫ σ in (-3 : ℝ)..3, Mo σ := intervalIntegral.integral_sub (hGi _ _) (hMi _ _)
    rw [e4, ← e1, ← e2]; ring
  have hMo : (∫ σ in (-3 : ℝ)..3, Mo σ) = ((s : ℝ) : ℂ) * ∫ σ in (-3 : ℝ)..3,
      ∑ j ∈ Finset.range J, V190.aP j * bI A0 n j ((t : ℂ) * (1 + σ * I)) :=
    intervalIntegral.integral_const_mul _ _
  set B := ∑ j ∈ Finset.range J, V190.aP j * z7_bess A0 n j
  set Y := ∫ σ in (-3 : ℝ)..3,
      ∑ j ∈ Finset.range J, V190.aP j * bI A0 n j ((t : ℂ) * (1 + σ * I))
  set T : ℂ := ((t / (2 * π) : ℝ) : ℂ)
  set A1 := ∫ σ in (-Λ)..(-3), G σ
  set A2 := ∫ σ in (-3 : ℝ)..3, (G σ - Mo σ)
  set A3 := ∫ σ in (3 : ℝ)..Λ, G σ
  have hid : T * (∫ σ in (-Λ)..Λ, G σ) - ((s : ℝ) : ℂ) * B =
      T * (A1 + A2 + A3) + ((s : ℝ) : ℂ) * (T * Y - B) := by
    rw [hsplit, hMo]; ring
  change ‖T * (∫ σ in (-Λ)..Λ, G σ) - ((s : ℝ) : ℂ) * B‖ ≤ _
  rw [hid]
  set E := C * (1 / t) ^ k * Real.exp (0.1265 / t)
  have hb1 : ‖A1‖ ≤ E * (-3 - -Λ) := n77_ab3_int_le_const (by linarith) fun σ h h' ↦
    p1 σ (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hb2 : ‖A2‖ ≤ E * (3 - -3) := n77_ab3_int_le_const (by norm_num) fun σ h h' ↦
    p2 σ (abs_le.2 ⟨h, h'⟩)
  have hb3 : ‖A3‖ ≤ E * (Λ - 3) := n77_ab3_int_le_const hΛ3 fun σ h h' ↦
    p1 σ (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hE : E ≤ |C| * (1 / t) ^ (k + 1) * Real.exp (0.1265 / t) := by
    simp only [E]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc C * (1 / t) ^ k ≤ |C| * (1 / t) ^ k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * (1 / t) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by omega)) (abs_nonneg _)
  have hT : ‖T‖ ≤ 1 := by
    simp only [T]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hA : ‖A1 + A2 + A3‖ ≤ 30 * (|C| * (1 / t) ^ (k + 1) * Real.exp (0.1265 / t)) := by
    have hsum : ‖A1 + A2 + A3‖ ≤ ‖A1‖ + ‖A2‖ + ‖A3‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hE0' : 0 ≤ E := by have := (norm_nonneg A2).trans hb2; linarith
    have : E * (-3 - -Λ) + E * (3 - -3) + E * (Λ - 3) ≤ 30 * E := by nlinarith
    nlinarith
  have hS : ‖((s : ℝ) : ℂ) * (T * Y - B)‖ ≤
      s * (4 * K) * ((1 / t) ^ (k + 1) * Real.exp (0.1265 / t)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hseg.trans ?_) hs0
    have hp : 1 ≤ (1 / t) ^ (k + 1) := one_le_pow₀ h1t
    have ht' : t * (1 / t) = 1 := by field_simp
    calc t * √10 * M = √10 * K * Real.exp (0.1265 / t) * (t * (1 / t)) := by simp only [M]; ring
      _ ≤ 4 * K * Real.exp (0.1265 / t) * ((1 / t) ^ (k + 1)) := by
          rw [ht']; gcongr
      _ = _ := by ring
  calc ‖T * (A1 + A2 + A3) + ((s : ℝ) : ℂ) * (T * Y - B)‖
      ≤ ‖T‖ * ‖A1 + A2 + A3‖ + ‖((s : ℝ) : ℂ) * (T * Y - B)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ 1 * (30 * (|C| * (1 / t) ^ (k + 1) * Real.exp (0.1265 / t))) +
          s * (4 * K) * ((1 / t) ^ (k + 1) * Real.exp (0.1265 / t)) := by
        gcongr
    _ = _ := by ring

end MockTheta.N77
