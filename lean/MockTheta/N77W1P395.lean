module

public import MockTheta.N77W1Sq
public import MockTheta.N77W1T326
import Mathlib.Tactic

/-!
# v283 Lemma P395 (2) by the text's Euler–Maclaurin route

With `q = e^{−s}`, `h = √s` and `c = (π/2)^{1/2}/2 = ∫₀^∞ e^{−2x²} dx`:

* `n77_w1_A_exp`: the signed quadrant sum `A(δ; h) = Σ_{r<2}(−1)^r(S(α(r, δ), β(r, δ)) +
  S(α(r, 1 − δ), β(r, 1 − δ)))` (`1/6 ≤ δ ≤ 5/6`) satisfies
  `hA = −Σ_{m<N}h^{2m}J_{2m}T_{2m}(δ) + O(h^{2N})`: the 2D formula `n77_w1_em2` for the four
  quadrants, `Σε = 0` kills `∬F`, the corner sums cancel in reflected pairs
  (`n77_w1_corner_refl`) and `T_k = 0` for odd `k`;
* `n77_w1_G_exp`: `(h/2)Σ_k e^{−2(h/2)²(k+1/2)²} = c + O(h^{2N+1})` (`B_{2m+1}(1/2) = 0`);
* `n77_w1_TJ`: `−J_{2m}T_{2m} = c·b_{j,m}` for `δ = 1/5` (`j = 0`) and `δ = 2/5` (`j = 1`);
* `n77_w1_p395_two_direct`: Lemma P395 (2), from P395 (1) (`n77_v1_p395_one`) and square
  completion (`n77_w1_sq`).
-/

@[expose] public section

open Complex Set Filter Topology Finset QSeries.Analytic Asymptotics MockTheta.N6
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- The signed quadrant sum `A(δ; h)`. -/
def n77_w1_A (δ h : ℝ) : ℂ :=
  ∑ r ∈ range 2, (-1 : ℂ) ^ r * (n77_w1_S (n77_w1_al r δ) (n77_w1_be r δ) h +
    n77_w1_S (n77_w1_al r (1 - δ)) (n77_w1_be r (1 - δ)) h)

/-- `T_k(δ) = Σ_{r<2}(−1)^r(c_k(α(r, δ)) + c_k(β(r, δ)) + c_k(α(r, 1 − δ)) + c_k(β(r, 1 − δ)))`. -/
def n77_w1_T (δ : ℝ) (k : ℕ) : ℂ :=
  ∑ r ∈ range 2, (-1 : ℂ) ^ r * (n77_w1_c k (n77_w1_al r δ) + n77_w1_c k (n77_w1_be r δ) +
    n77_w1_c k (n77_w1_al r (1 - δ)) + n77_w1_c k (n77_w1_be r (1 - δ)))

/-- `c = (π/2)^{1/2}/2`. -/
def n77_w1_cG : ℂ := (π / 2 : ℂ) ^ (1 / 2 : ℂ) / 2

lemma n77_w1_cG_ne : n77_w1_cG ≠ 0 := by
  unfold n77_w1_cG
  refine div_ne_zero ?_ two_ne_zero
  rw [Ne, cpow_eq_zero_iff, not_and_or]; left
  intro h; exfalso
  have : (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ofReal_eq_zero] at h; linarith [Real.pi_pos]

lemma n77_w1_c_one_sub (k : ℕ) (x : ℝ) :
    n77_w1_c k (1 - x) = (-1) ^ (k + 1) * n77_w1_c k x := by
  simp only [n77_w1_c, bernoulliFun_eval_one_sub]; push_cast; ring

lemma n77_w1_al_refl (δ : ℝ) : n77_w1_al 1 δ = 1 - n77_w1_be 0 (1 - δ) := by
  unfold n77_w1_al n77_w1_be; push_cast; ring

lemma n77_w1_be_refl (δ : ℝ) : n77_w1_be 1 δ = 1 - n77_w1_al 0 (1 - δ) := by
  unfold n77_w1_al n77_w1_be; push_cast; ring

lemma n77_w1_al_refl' (δ : ℝ) : n77_w1_al 1 (1 - δ) = 1 - n77_w1_be 0 δ := by
  unfold n77_w1_al n77_w1_be; push_cast; ring

lemma n77_w1_be_refl' (δ : ℝ) : n77_w1_be 1 (1 - δ) = 1 - n77_w1_al 0 δ := by
  unfold n77_w1_al n77_w1_be; push_cast; ring

lemma n77_w1_T_odd (δ : ℝ) {k : ℕ} (hk : Odd k) : n77_w1_T δ k = 0 := by
  have hs : ((-1 : ℂ) ^ (k + 1)) = 1 := by
    rw [pow_succ, hk.neg_one_pow]; norm_num
  unfold n77_w1_T
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    pow_one]
  rw [n77_w1_al_refl, n77_w1_be_refl, n77_w1_al_refl', n77_w1_be_refl', n77_w1_c_one_sub,
    n77_w1_c_one_sub, n77_w1_c_one_sub, n77_w1_c_one_sub, hs]
  ring

lemma n77_w1_mem (δ : ℝ) (h1 : 1 / 6 ≤ δ) (h2 : δ ≤ 5 / 6) :
    n77_w1_al 0 δ ∈ Icc (0 : ℝ) 1 ∧ n77_w1_be 0 δ ∈ Icc (0 : ℝ) 1 ∧
    n77_w1_al 1 δ ∈ Icc (0 : ℝ) 1 ∧ n77_w1_be 1 δ ∈ Icc (0 : ℝ) 1 := by
  unfold n77_w1_al n77_w1_be
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

lemma n77_w1_sum_even (f : ℕ → ℂ) (hf : ∀ m, f (2 * m + 1) = 0) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ m ∈ range N, f (2 * m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, hf, Finset.sum_range_succ]; ring

/-- **The expansion of `hA`.** -/
theorem n77_w1_A_exp {δ : ℝ} (h1 : 1 / 6 ≤ δ) (h2 : δ ≤ 5 / 6) (N : ℕ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖(h : ℂ) * n77_w1_A δ h + ∑ m ∈ range N, (h : ℂ) ^ (2 * m) * n77_w1_J (2 * m) *
        n77_w1_T δ (2 * m)‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨a0, b0, a1, b1⟩ := n77_w1_mem δ h1 h2
  obtain ⟨a0', b0', a1', b1'⟩ := n77_w1_mem (1 - δ) (by linarith) (by linarith)
  have hK : 1 ≤ 2 * N + 1 := by omega
  obtain ⟨C1, hC1⟩ := n77_w1_em2 hK a0 b0
  obtain ⟨C2, hC2⟩ := n77_w1_em2 hK a0' b0'
  obtain ⟨C3, hC3⟩ := n77_w1_em2 hK a1 b1
  obtain ⟨C4, hC4⟩ := n77_w1_em2 hK a1' b1'
  refine ⟨‖n77_w1_J (2 * N) * n77_w1_T δ (2 * N)‖ + C1 + C2 + C3 + C4, fun h hh hh1 ↦ ?_⟩
  obtain ⟨E1, hE1, e1⟩ := hC1 h hh hh1
  obtain ⟨E2, hE2, e2⟩ := hC2 h hh hh1
  obtain ⟨E3, hE3, e3⟩ := hC3 h hh hh1
  obtain ⟨E4, hE4, e4⟩ := hC4 h hh hh1
  simp only [show 2 * N + 1 - 1 = 2 * N by omega] at hE1 hE2 hE3 hE4
  have hc3 : n77_w1_corner (2 * N + 1) (n77_w1_al 1 δ) (n77_w1_be 1 δ) h =
      n77_w1_corner (2 * N + 1) (n77_w1_al 0 (1 - δ)) (n77_w1_be 0 (1 - δ)) h := by
    rw [n77_w1_al_refl, n77_w1_be_refl, n77_w1_corner_refl]
  have hc4 : n77_w1_corner (2 * N + 1) (n77_w1_al 1 (1 - δ)) (n77_w1_be 1 (1 - δ)) h =
      n77_w1_corner (2 * N + 1) (n77_w1_al 0 δ) (n77_w1_be 0 δ) h := by
    rw [n77_w1_al_refl', n77_w1_be_refl', n77_w1_corner_refl]
  set L : ℝ → ℝ → ℂ := fun α β ↦ ∑ k ∈ range (2 * N + 1),
    (n77_w1_c k α + n77_w1_c k β) * (h : ℂ) ^ k * n77_w1_J k
  have hT : ∑ k ∈ range (2 * N + 1), n77_w1_T δ k * (h : ℂ) ^ k * n77_w1_J k =
      L (n77_w1_al 0 δ) (n77_w1_be 0 δ) + L (n77_w1_al 0 (1 - δ)) (n77_w1_be 0 (1 - δ)) -
      L (n77_w1_al 1 δ) (n77_w1_be 1 δ) - L (n77_w1_al 1 (1 - δ)) (n77_w1_be 1 (1 - δ)) := by
    simp only [L, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [n77_w1_T, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have hsplit : ∑ k ∈ range (2 * N + 1), n77_w1_T δ k * (h : ℂ) ^ k * n77_w1_J k =
      ∑ m ∈ range N, (h : ℂ) ^ (2 * m) * n77_w1_J (2 * m) * n77_w1_T δ (2 * m) +
        (h : ℂ) ^ (2 * N) * (n77_w1_J (2 * N) * n77_w1_T δ (2 * N)) := by
    rw [Finset.sum_range_succ, n77_w1_sum_even _ (fun m ↦ by
      rw [n77_w1_T_odd δ (odd_two_mul_add_one m)]; ring)]
    congr 1
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
    · ring
  have hA : (h : ℂ) * n77_w1_A δ h = -∑ k ∈ range (2 * N + 1), n77_w1_T δ k * (h : ℂ) ^ k *
      n77_w1_J k + (E1 + E2 - E3 - E4) := by
    rw [hT]
    simp only [n77_w1_A, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      one_mul, pow_one]
    simp only [L]
    linear_combination e1 + e2 - e3 - e4 - hc3 - hc4
  rw [hA, hsplit]
  have hp : ‖(h : ℂ) ^ (2 * N)‖ = h ^ (2 * N) := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
  calc _ = ‖-((h : ℂ) ^ (2 * N) * (n77_w1_J (2 * N) * n77_w1_T δ (2 * N))) +
        (E1 + E2 - E3 - E4)‖ := by congr 1; ring
    _ ≤ ‖(h : ℂ) ^ (2 * N) * (n77_w1_J (2 * N) * n77_w1_T δ (2 * N))‖ +
        (‖E1‖ + ‖E2‖ + ‖E3‖ + ‖E4‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]; gcongr
        refine (norm_sub_le _ _).trans ?_
        have := (norm_sub_le (E1 + E2) E3)
        have := norm_add_le E1 E2
        linarith
    _ ≤ _ := by
        rw [norm_mul, hp]
        nlinarith [hE1, hE2, hE3, hE4]

lemma n77_w1_F_zero_eq : (fun z ↦ n77_w1_F z 0) = fun z ↦ cexp ((-2) * z ^ 2) := by
  funext z; simp only [n77_w1_F]; congr 1; ring

lemma n77_w1_I_zero : n77_w1_I 0 = n77_w1_cG := by
  have := n77_w1_I_even 0
  rw [neg_zero] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero,
    mul_one] at this
  unfold n77_w1_cG; linear_combination this / 2

/-- `G(h) = Σ_k e^{−2(h/2)²(k + 1/2)²}`. -/
def n77_w1_G (h : ℝ) : ℂ := ∑' k : ℕ, n77_w1_F ((h / 2 * (k + 1 / 2) : ℝ) : ℂ) 0

/-- **The expansion of `(h/2)G`.** -/
theorem n77_w1_G_exp (N : ℕ) : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ‖((h / 2 : ℝ) : ℂ) * n77_w1_G h - n77_w1_cG‖ ≤ C * h ^ (2 * N + 1) := by
  obtain ⟨M, hM0, hEM⟩ := hasSum_eulerMaclaurin_entire (K := 2 * N + 1) (by omega)
  refine ⟨M * Real.exp 501, fun h hh hh1 ↦ ?_⟩
  have hdec : ExpDecayDisc (fun z ↦ n77_w1_F z 0) (Real.exp 501) := by
    simpa using n77_w1_F_decayY (le_refl (0 : ℝ))
  obtain ⟨ρ, hρ, hS⟩ := hEM _ _ (n77_w1_F_diff 0) hdec (1 / 2) ⟨by norm_num, by norm_num⟩
    (h / 2) (by positivity)
  have hz : ∀ k ∈ range (2 * N + 1), ((bernoulliFun (k + 1) (1 / 2) / (k + 1)! : ℝ) : ℂ) *
      (((h / 2 : ℝ) : ℂ) ^ k * iteratedDeriv k (fun z ↦ n77_w1_F z 0) 0) = 0 := by
    intro k _
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : bernoulliFun (k + 1) (1 / 2) = 0 := by
        rw [show k + 1 = 2 * m + 1 by omega, one_div]; exact bernoulliFun_eval_half_eq_zero m
      rw [this]; simp
    · rw [n77_w1_F_zero_eq, hm, iteratedDeriv_cexp_sq_odd]; simp
  rw [Finset.sum_eq_zero hz, sub_zero] at hS
  have hI : (∫ x in Ioi (0 : ℝ), n77_w1_F x 0) = n77_w1_cG := by
    rw [← n77_w1_I_zero, n77_w1_I]
  rw [hI] at hS
  have hG : n77_w1_G h = ((h / 2 : ℝ) : ℂ)⁻¹ * n77_w1_cG + ρ := by
    rw [n77_w1_G, hS.tsum_eq]
  have hh2 : ((h / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : h / 2 ≠ 0)
  rw [hG, mul_add, ← mul_assoc, mul_inv_cancel₀ hh2, one_mul, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : (h / 2) ^ (2 * N + 1 - 1) ≤ h ^ (2 * N) := by
    rw [show 2 * N + 1 - 1 = 2 * N by omega]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc h / 2 * ‖ρ‖ ≤ h * (M * Real.exp 501 * h ^ (2 * N)) := by
        have := hρ.trans (mul_le_mul_of_nonneg_left hp (by positivity))
        nlinarith [norm_nonneg ρ]
    _ = _ := by ring

/-! ### The coefficients -/

lemma n77_w1_bF (k : ℕ) (x : ℚ) :
    bernoulliFun k (x : ℝ) = (((Polynomial.bernoulli k).eval x : ℚ) : ℝ) := by
  unfold bernoulliFun
  rw [Polynomial.eval_map, show (x : ℝ) = algebraMap ℚ ℝ x from rfl, Polynomial.eval₂_at_apply]
  rfl

lemma n77_w1_cq (k : ℕ) (x : ℚ) :
    n77_w1_c k (x : ℝ) = (((Polynomial.bernoulli (k + 1)).eval x : ℚ) : ℂ) / ((k + 1)! : ℂ) := by
  unfold n77_w1_c; rw [n77_w1_bF]; push_cast; rfl

lemma n77_w1_TJ_gen {δ : ℝ} (j : Fin 2)
    (hT : ∀ m, n77_w1_T δ (2 * m) = (n77_v2_S j (2 * m + 1) : ℂ) / ((2 * m + 1)! : ℂ)) (m : ℕ) :
    -(n77_w1_J (2 * m) * n77_w1_T δ (2 * m)) = n77_w1_cG * (n77_v2_b j m : ℂ) := by
  rw [hT, n77_w1_J, ← n77_w1_I_deriv, n77_w1_I_deriv_even, n77_v2_b, Nat.factorial_succ]
  have f1 : ((2 * m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f3 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
  unfold n77_w1_cG
  push_cast
  field_simp

lemma n77_w1_T0 (m : ℕ) :
    n77_w1_T (1 / 5) (2 * m) = (n77_v2_S 0 (2 * m + 1) : ℂ) / ((2 * m + 1)! : ℂ) := by
  unfold n77_w1_T n77_v2_S
  rw [n77_v2_chi_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    if_true]
  rw [show n77_w1_al 0 (1 / 5) = ((11 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 0 (1 / 5) = ((1 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be],
    show n77_w1_al 0 (1 - 1 / 5) = ((29 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 0 (1 - 1 / 5) = ((19 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be],
    show n77_w1_al 1 (1 / 5) = ((41 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 1 (1 / 5) = ((31 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be],
    show n77_w1_al 1 (1 - 1 / 5) = ((59 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 1 (1 - 1 / 5) = ((49 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be]]
  simp only [n77_w1_cq]
  push_cast
  norm_num
  ring

lemma n77_w1_T1 (m : ℕ) :
    n77_w1_T (2 / 5) (2 * m) = (n77_v2_S 1 (2 * m + 1) : ℂ) / ((2 * m + 1)! : ℂ) := by
  unfold n77_w1_T n77_v2_S
  rw [n77_v2_chi_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    Fin.one_eq_zero_iff, if_false]
  rw [show n77_w1_al 0 (2 / 5) = ((17 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 0 (2 / 5) = ((7 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be],
    show n77_w1_al 0 (1 - 2 / 5) = ((23 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 0 (1 - 2 / 5) = ((13 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be],
    show n77_w1_al 1 (2 / 5) = ((47 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 1 (2 / 5) = ((37 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be],
    show n77_w1_al 1 (1 - 2 / 5) = ((53 / 60 : ℚ) : ℝ) by norm_num [n77_w1_al],
    show n77_w1_be 1 (1 - 2 / 5) = ((43 / 60 : ℚ) : ℝ) by norm_num [n77_w1_be]]
  simp only [n77_w1_cq]
  push_cast
  norm_num
  ring

/-! ### The final estimate -/

lemma n77_w1_ratio {a g c P : ℂ} {e1 e2 : ℝ} (hc : c ≠ 0) (ha : ‖a - c * P‖ ≤ e1)
    (hg : ‖g - c‖ ≤ e2) (he2 : e2 ≤ ‖c‖ / 2) : ‖a / g - P‖ ≤ 2 * (e1 + ‖P‖ * e2) / ‖c‖ := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hgn : ‖c‖ / 2 ≤ ‖g‖ := by
    have := norm_sub_norm_le c g
    rw [norm_sub_rev] at this; linarith
  have hg0 : g ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : a / g - P = (a - c * P + P * (c - g)) / g := by field_simp; ring
  rw [e, norm_div]
  have hn : ‖a - c * P + P * (c - g)‖ ≤ e1 + ‖P‖ * e2 := by
    have h2 : ‖P * (c - g)‖ ≤ ‖P‖ * e2 := by
      rw [norm_mul, norm_sub_rev]; exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    linarith [norm_add_le (a - c * P) (P * (c - g))]
  have he : 0 ≤ e1 + ‖P‖ * e2 := (norm_nonneg _).trans hn
  calc ‖a - c * P + P * (c - g)‖ / ‖g‖ ≤ (e1 + ‖P‖ * e2) / (‖c‖ / 2) := by
        gcongr
    _ = _ := by field_simp

/-- From the expansions of `hA` and `(h/2)G` to the expansion of `hA/((h/2)G)`. -/
theorem n77_w1_final {δ : ℝ} (h1 : 1 / 6 ≤ δ) (h2 : δ ≤ 5 / 6) (j : Fin 2)
    (hTJ : ∀ m, -(n77_w1_J (2 * m) * n77_w1_T δ (2 * m)) = n77_w1_cG * (n77_v2_b j m : ℂ))
    (X : ℝ → ℂ) (hX : ∀ s : ℝ, 0 < s → ((√s / 2 : ℝ) : ℂ) * n77_w1_G √s ≠ 0 →
      X s = ((√s : ℝ) : ℂ) * n77_w1_A δ √s / (((√s / 2 : ℝ) : ℂ) * n77_w1_G √s)) (N : ℕ) :
    (fun s : ℝ ↦ X s - ∑ m ∈ range N, (n77_v2_b j m : ℂ) * (s : ℂ) ^ m) =O[𝓝[>] 0]
      (fun s : ℝ ↦ s ^ N) := by
  obtain ⟨CA, hCA⟩ := n77_w1_A_exp h1 h2 N
  obtain ⟨CG, hCG⟩ := n77_w1_G_exp N
  set c := n77_w1_cG
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 n77_w1_cG_ne
  set Pm := ∑ m ∈ range N, ‖(n77_v2_b j m : ℂ)‖
  set r := ‖c‖ / (2 * (|CG| + 1))
  have hr : 0 < r := by positivity
  set s₀ := min 1 (r ^ 2)
  have hs₀ : 0 < s₀ := lt_min one_pos (by positivity)
  refine IsBigO.of_bound (2 * (|CA| + Pm * |CG|) / ‖c‖) ?_
  filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  have hs1' : s ≤ 1 := hs1.le.trans (min_le_left _ _)
  set h := √s
  have hh : 0 < h := Real.sqrt_pos.2 hs0
  have hh1 : h ≤ 1 := by simpa [h] using Real.sqrt_le_sqrt hs1'
  have hsq : h ^ 2 = s := Real.sq_sqrt hs0.le
  have hhr : h < r := by
    have : s < r ^ 2 := hs1.trans_le (min_le_right _ _)
    nlinarith [sq_nonneg (h - r), sq_nonneg (h + r)]
  have hpow : h ^ (2 * N) = s ^ N := by rw [pow_mul, hsq]
  have hP : ∀ m, (s : ℂ) ^ m = (h : ℂ) ^ (2 * m) := fun m ↦ by
    rw [pow_mul, ← hsq]; push_cast; ring
  have hcP : c * ∑ m ∈ range N, (n77_v2_b j m : ℂ) * (s : ℂ) ^ m =
      -∑ m ∈ range N, (h : ℂ) ^ (2 * m) * n77_w1_J (2 * m) * n77_w1_T δ (2 * m) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hP]; linear_combination (-(h : ℂ) ^ (2 * m)) * hTJ m
  have hPn : ‖∑ m ∈ range N, (n77_v2_b j m : ℂ) * (s : ℂ) ^ m‖ ≤ Pm := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs0.le hs1')
  have hA := hCA h hh hh1
  have hG := hCG h hh hh1
  have hh2N : h ^ (2 * N + 1) ≤ h ^ (2 * N) := pow_le_pow_of_le_one hh.le hh1 (by omega)
  have hh2N' : h ^ (2 * N + 1) ≤ h := by
    simpa using pow_le_pow_of_le_one hh.le hh1 (show 1 ≤ 2 * N + 1 by omega)
  have hG' : ‖((h / 2 : ℝ) : ℂ) * n77_w1_G h - c‖ ≤ |CG| * h ^ (2 * N + 1) :=
    hG.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hG3 : |CG| * h ^ (2 * N + 1) ≤ ‖c‖ / 2 := by
    calc |CG| * h ^ (2 * N + 1) ≤ (|CG| + 1) * r := by
          gcongr
          · linarith
          · exact hh2N'.trans hhr.le
      _ = ‖c‖ / 2 := by simp only [r]; field_simp
  have hA' : ‖((h : ℝ) : ℂ) * n77_w1_A δ h - c * ∑ m ∈ range N, (n77_v2_b j m : ℂ) * (s : ℂ) ^ m‖
      ≤ |CA| * s ^ N := by
    rw [hcP, sub_neg_eq_add, ← hpow]
    exact hA.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hden : ((h / 2 : ℝ) : ℂ) * n77_w1_G h ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hG'
    linarith
  rw [hX s hs0 hden]
  have key := n77_w1_ratio n77_w1_cG_ne hA' hG' hG3
  rw [Real.norm_of_nonneg (pow_nonneg hs0.le N)]
  refine key.trans ?_
  have hPs : ‖∑ m ∈ range N, (n77_v2_b j m : ℂ) * (s : ℂ) ^ m‖ * (|CG| * h ^ (2 * N + 1)) ≤
      Pm * |CG| * s ^ N := by
    rw [← hpow]
    calc _ ≤ Pm * (|CG| * h ^ (2 * N)) := by
          gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hc0]
  have : 2 * (|CA| + Pm * |CG|) / ‖c‖ * s ^ N * ‖c‖ = 2 * (|CA| * s ^ N + Pm * |CG| * s ^ N) := by
    field_simp
  rw [this]; linarith

/-! ### From P395 (1) -/

lemma n77_w1_psi {s h : ℝ} (hs : h ^ 2 = s) :
    (∑' k : ℕ, cexp (-(s : ℂ)) ^ (k * (k + 1) / 2)) = cexp ((s : ℂ) / 8) * n77_w1_G h := by
  rw [n77_w1_G, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk : ((k * (k + 1) / 2 : ℕ) : ℂ) = (k : ℂ) * (k + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self k).two_dvd (by norm_num)]; push_cast; ring
  have hs' : (h : ℂ) ^ 2 = s := by exact_mod_cast hs
  rw [← Complex.exp_nat_mul, hk, n77_w1_F, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination ((1 : ℂ) / 2 * (k + 1 / 2) ^ 2) * hs'

lemma n77_w1_dbl {s h : ℝ} (hs0 : 0 < s) (hs : h ^ 2 = s) (δ e0 : ℝ) (hδ1 : 1 / 6 ≤ δ)
    (hδ2 : δ ≤ 5 / 6) (e1 e2 : ℕ → ℤ → ℤ)
    (he1 : ∀ n j, -((e1 n j : ℝ) * s) = e0 * s - s * (5 * ((n : ℝ) + δ) ^ 2 -
      3 * ((j : ℝ) + 1 / 6) ^ 2))
    (he2 : ∀ n j, -((e2 n j : ℝ) * s) = e0 * s - s * (5 * ((n : ℝ) + (1 - δ)) ^ 2 -
      3 * ((j : ℝ) + 1 / 6) ^ 2)) :
    ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j) *
      (cexp (-(s : ℂ)) ^ (e1 n j) + cexp (-(s : ℂ)) ^ (e2 n j)) =
    cexp ((e0 * s : ℝ) : ℂ) * n77_w1_A δ h := by
  rw [n77_w1_A, ← n77_w1_sq hs0 hs hδ1 (by linarith), ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have k1 : cexp (-(s : ℂ)) ^ (e1 n j) = cexp ((e0 * s : ℝ) : ℂ) *
      cexp ((-(s * (5 * ((n : ℝ) + δ) ^ 2 - 3 * ((j : ℝ) + 1 / 6) ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add, ← ofReal_intCast, ← ofReal_neg, ← ofReal_mul,
      ← ofReal_add]
    congr 2; linear_combination he1 n j
  have k2 : cexp (-(s : ℂ)) ^ (e2 n j) = cexp ((e0 * s : ℝ) : ℂ) *
      cexp ((-(s * (5 * ((n : ℝ) + (1 - δ)) ^ 2 - 3 * ((j : ℝ) + 1 / 6) ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add, ← ofReal_intCast, ← ofReal_neg, ← ofReal_mul,
      ← ofReal_add]
    congr 2; linear_combination he2 n j
  rw [k1, k2]; ring

lemma n77_w1_X0 {s : ℝ} (hs0 : 0 < s) (hden : ((√s / 2 : ℝ) : ℂ) * n77_w1_G √s ≠ 0) :
    2 * (cexp (s / 120) * n6_c101_phi0 (-cexp (-s))) =
      ((√s : ℝ) : ℂ) * n77_w1_A (1 / 5) √s / (((√s / 2 : ℝ) : ℂ) * n77_w1_G √s) := by
  set h := √s
  have hs : h ^ 2 = s := Real.sq_sqrt hs0.le
  set q := cexp (-(s : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp]; simp only [neg_re, ofReal_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hP := (n77_v1_p395_one hq0 hq).1
  rw [n77_w1_psi hs] at hP
  have hD : ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j) *
      q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * (1 + q ^ (6 * n + 3)) =
      cexp (((7 / 60) * s : ℝ) : ℂ) * n77_w1_A (1 / 5) h := by
    rw [← n77_w1_dbl hs0 hs (1 / 5) (7 / 60) (by norm_num) (by norm_num)
      (fun n j ↦ 5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j)
      (fun n j ↦ 5 * (n : ℤ) ^ 2 + 8 * n + 3 - 3 * j ^ 2 - j)
      (fun n j ↦ by push_cast; ring) (fun n j ↦ by push_cast; ring)]
    refine tsum_congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have : q ^ (5 * (n : ℤ) ^ 2 + 8 * n + 3 - 3 * j ^ 2 - j) =
        q ^ (5 * (n : ℤ) ^ 2 + 2 * n - 3 * j ^ 2 - j) * q ^ (6 * n + 3) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [this]; ring
  rw [hD] at hP
  have hh : (h : ℂ) = 2 * ((h / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [eq_div_iff hden, hh]
  have e8 : cexp ((s : ℂ) / 8) = cexp ((s : ℂ) / 120) * cexp (((7 / 60) * s : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e8] at hP
  have hne : cexp ((s : ℂ) / 120) ≠ 0 := Complex.exp_ne_zero _
  have hne' : cexp (((7 / 60) * s : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have key : cexp ((s : ℂ) / 120) * n77_w1_G h * n6_c101_phi0 (-q) = n77_w1_A (1 / 5) h := by
    apply mul_left_cancel₀ hne'
    linear_combination hP
  linear_combination (2 * ((h / 2 : ℝ) : ℂ)) * key

lemma n77_w1_X1 {s : ℝ} (hs0 : 0 < s) (hden : ((√s / 2 : ℝ) : ℂ) * n77_w1_G √s ≠ 0) :
    -2 * (cexp (49 * s / 120) * n6_c101_phi1 (-cexp (-s))) =
      ((√s : ℝ) : ℂ) * n77_w1_A (2 / 5) √s / (((√s / 2 : ℝ) : ℂ) * n77_w1_G √s) := by
  set h := √s
  have hs : h ^ 2 = s := Real.sq_sqrt hs0.le
  set q := cexp (-(s : ℂ))
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp]; simp only [neg_re, ofReal_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hP := (n77_v1_p395_one hq0 hq).2
  rw [n77_w1_psi hs] at hP
  have hD : ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1 : ℂ) ^ ((n : ℤ) + j + 1) *
      q ^ (5 * (n : ℤ) ^ 2 + 4 * n + 1 - 3 * j ^ 2 - j) * (1 + q ^ (2 * n + 1)) =
      -(cexp (((-17 / 60) * s : ℝ) : ℂ) * n77_w1_A (2 / 5) h) := by
    rw [← n77_w1_dbl hs0 hs (2 / 5) (-17 / 60) (by norm_num) (by norm_num)
      (fun n j ↦ 5 * (n : ℤ) ^ 2 + 4 * n + 1 - 3 * j ^ 2 - j)
      (fun n j ↦ 5 * (n : ℤ) ^ 2 + 6 * n + 2 - 3 * j ^ 2 - j)
      (fun n j ↦ by push_cast; ring) (fun n j ↦ by push_cast; ring), ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : q ^ (5 * (n : ℤ) ^ 2 + 6 * n + 2 - 3 * j ^ 2 - j) =
        q ^ (5 * (n : ℤ) ^ 2 + 4 * n + 1 - 3 * j ^ 2 - j) * q ^ (2 * n + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  rw [hD] at hP
  have hh : (h : ℂ) = 2 * ((h / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [eq_div_iff hden, hh]
  have hne : cexp ((s : ℂ) / 8) ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (49 * (s : ℂ) / 120) * cexp (((-17 / 60) * s : ℝ) : ℂ) = cexp ((s : ℂ) / 8) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have key : cexp (49 * (s : ℂ) / 120) * n77_w1_G h * n6_c101_phi1 (-q) = -n77_w1_A (2 / 5) h := by
    apply mul_left_cancel₀ hne
    linear_combination cexp (49 * (s : ℂ) / 120) * hP - n77_w1_A (2 / 5) h * e1
  linear_combination (-2 * ((h / 2 : ℝ) : ℂ)) * key

/-- **Lemma P395 (2), by the text's Euler–Maclaurin route** (no transformation laws). With
`q = e^{−s}`, `s → 0⁺`, for every `N`: `2e^{s/120}φ₀(−q) = Σ_{m<N}b_{0,m}s^m + O(s^N)` and
`−2e^{49s/120}φ₁(−q) = Σ_{m<N}b_{1,m}s^m + O(s^N)`. The proof: P395 (1), square completion
(`n77_w1_sq`), the 2D Euler–Maclaurin formula with corner-pair cancellation
(`n77_w1_A_exp`), the Gaussian even part (`n77_w1_I_deriv_even`) and the 1D formula for `ψ`
(`n77_w1_G_exp`).
[formalises: v283 Lemma P395 (2, by the text's Euler–Maclaurin route)] -/
theorem n77_w1_p395_two_direct : n77_w1_P395two := fun N ↦
  ⟨n77_w1_final (by norm_num) (by norm_num) 0 (n77_w1_TJ_gen 0 n77_w1_T0) _
      (fun _ hs hd ↦ n77_w1_X0 hs hd) N,
    n77_w1_final (by norm_num) (by norm_num) 1 (n77_w1_TJ_gen 1 n77_w1_T1) _
      (fun _ hs hd ↦ n77_w1_X1 hs hd) N⟩

end MockTheta.N77
