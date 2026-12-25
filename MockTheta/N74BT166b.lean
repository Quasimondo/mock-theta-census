module

public import MockTheta.N74BT166a
public import MockTheta.N74BBlk
import Mathlib.Tactic

/-!
# v172 Theorem 166, part 2: the decomposition by blocks, the bounds and the phase step
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

variable {N : ℕ} {ζ : ℂ}

/-- `𝔉_C(d, e) = n74_b_f ζ t 1 1 1 1 2 d e (−1) 1`, `e = 2k`. -/
def n74_b_FC (ζ : ℂ) (t : ℝ) (d k : ℕ) : ℂ := n74_b_f ζ t 1 1 1 1 2 d (2 * k) (-1) 1

/-- The decomposition `𝔉_C = Σ_b b_{Nb}·G(y_b, t)` and `𝔉_C = Σ_m b_m·Ψ(t, q^m)`. -/
lemma n74_b_FC_blocks (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun m : ℕ ↦ n74_b_bm ζ d t m * n74_b_Psi ζ k t ((ζ * cexp (-t)) ^ m)) ∧
    n74_b_FC ζ t d k = ∑' m : ℕ, n74_b_bm ζ d t m * n74_b_Psi ζ k t ((ζ * cexp (-t)) ^ m) ∧
    n74_b_FC ζ t d k = ∑' b : ℕ, n74_b_bm ζ d t (N * b) *
      n74_b_G N ζ d k (Real.exp (-(N * b * t))) t := by
  have hN := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  obtain ⟨C, -, hP⟩ := n74_b_P167 (a := 1) (b := 1) (c := 2) hN hζ (Or.inl rfl) (Or.inl rfl)
    (d : ℤ) (2 * (k : ℤ)) one_pos two_pos (by norm_num) (Or.inr rfl) (Or.inl rfl) one_pos
  have hS := (hP ∅ 0 (fun _ _ _ _ h ↦ absurd h (Set.notMem_empty _)) t ht ht1).1
  set T : ℕ × ℕ → ℂ := n74_b_term ζ t 1 1 1 1 2 d (2 * (k : ℤ)) (-1) 1
  have hT : Summable T := hS.of_norm
  have hTe : ∀ m n : ℕ, T (m, n) = n74_b_bm ζ d t m * n57c_T ζ t (k + m) n := by
    intro m n
    exact n74_b_termC hζ0 hd t k m n
  set g : ℕ → ℂ := fun m ↦ n74_b_bm ζ d t m * n74_b_Psi ζ k t ((ζ * cexp (-t)) ^ m)
  have hgT : ∀ m, ∑' n, T (m, n) = g m := by
    intro m
    simp only [hTe, g, n74_b_Psi, n74_b_T_shift]
    rw [tsum_mul_left]
  have hg : Summable g := by
    have := hT.prod; simpa only [hgT] using this
  have hf : n74_b_FC ζ t d k = ∑' m, g m := by
    rw [n74_b_FC, n74_b_f, hT.tsum_prod]
    exact tsum_congr hgT
  refine ⟨hg, hf, ?_⟩
  rw [hf, ← (n74_b_a_hasSum_blocks hg hN).tsum_eq]
  refine tsum_congr fun b ↦ ?_
  simp only [g, n74_b_G, mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [n74_b_bm_block hζ hd t b c, n74_b_q_block hζ t b c]
  ring

lemma n74_b_poch_le {q : ℂ} (hq : ‖q‖ ≤ 1) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (c : ℕ) :
    ‖qPochhammer (-((y : ℂ) * q)) q c‖ ≤ 2 ^ c := by
  unfold qPochhammer
  rw [norm_prod]
  calc ∏ i ∈ range c, ‖1 - -((y : ℂ) * q) * q ^ i‖ ≤ ∏ _i ∈ range c, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hy0]
        have : y * ‖q‖ * ‖q‖ ^ i ≤ 1 := by
          have := pow_le_one₀ (norm_nonneg q) hq (n := i)
          have := mul_le_one₀ hy1 (norm_nonneg q) hq
          nlinarith [norm_nonneg q, pow_nonneg (norm_nonneg q) i]
        linarith
    _ = 2 ^ c := by rw [prod_const, card_range]

/-- `|G(y, t)| ≤ C_G` on `[0, 1]²`. -/
lemma n74_b_G_bound (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) (d k : ℕ) :
    ∃ CG : ℝ, 0 < CG ∧ ∀ y t : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ t → ‖n74_b_G N ζ d k y t‖ ≤ CG := by
  obtain ⟨CΨ, hCΨ, -, hΨ⟩ := n74_b_Psi_cont hodd hζ k
  have hN := hodd.pos
  refine ⟨N * (2 ^ N * CΨ), by positivity, fun y t hy0 hy1 ht ↦ ?_⟩
  have hq : ‖ζ * cexp (-t)‖ ≤ 1 := by
    rw [n74_b_norm_q hN hζ]; exact Real.exp_le_one_iff.2 (by linarith)
  unfold n74_b_G
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c ∈ range N, ‖n74_b_Rc ζ d c y t * n74_b_Psi ζ k t ((y : ℂ) * (ζ * cexp (-t)) ^ c)‖
      ≤ ∑ _c ∈ range N, 2 ^ N * CΨ := by
        refine sum_le_sum fun c hc ↦ ?_
        have hcN : c ≤ N := (mem_range.1 hc).le
        rw [norm_mul]
        have hw : ‖(y : ℂ) * (ζ * cexp (-t)) ^ c‖ ≤ 1 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0]
          exact mul_le_one₀ hy1 (by positivity) (pow_le_one₀ (norm_nonneg _) hq)
        refine mul_le_mul ?_ (hΨ t ht _ hw).2 (norm_nonneg _) (by positivity)
        unfold n74_b_Rc
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0]
        have h1 : y ^ c ≤ 1 := pow_le_one₀ hy0 hy1
        have h2 : ‖ζ * cexp (-t)‖ ^ (c * (c + d) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
        have h3 := n74_b_poch_le hq hy0 hy1 c
        have h4 : (2 : ℝ) ^ c ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hcN
        calc y ^ c * ‖ζ * cexp (-t)‖ ^ (c * (c + d) / 2) *
              ‖qPochhammer (-((y : ℂ) * (ζ * cexp (-t)))) (ζ * cexp (-t)) c‖
            ≤ 1 * 1 * 2 ^ c := by gcongr
          _ ≤ 2 ^ N := by linarith
    _ = N * (2 ^ N * CΨ) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The bound `|b_m| ≤ e^C·e^{π²/(60N²t)}·e^{−(mt − u₁)²/(2t)}`. -/
lemma n74_b_bm_gauss (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ m : ℕ,
      Real.exp (-C) * Real.exp (n74_b_kN N (m * t) / t - d * m * t / 2) ≤ ‖n74_b_bm ζ d t m‖ ∧
      ‖n74_b_bm ζ d t m‖ ≤ Real.exp C * Real.exp (π ^ 2 / (60 * (N : ℝ) ^ 2) / t) *
        Real.exp (-((m * t - n74_b_u1 N) ^ 2 / (2 * t))) := by
  obtain ⟨C, hC, hb⟩ := n74_b_P166b_bounds hodd hζ hd
  have hN := hodd.pos
  refine ⟨C, hC, fun t ht m ↦ ⟨(hb t ht m).1, (hb t ht m).2.trans ?_⟩⟩
  rw [mul_assoc (Real.exp C)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add, Real.exp_le_exp]
  have hk := n74_b_kN_le hN (m * t)
  have h1 : n74_b_kN N (m * t) / t ≤
      π ^ 2 / (60 * (N : ℝ) ^ 2) / t - (m * t - n74_b_u1 N) ^ 2 / (2 * t) := by
    rw [div_le_iff₀ ht]
    have : (π ^ 2 / (60 * (N : ℝ) ^ 2) / t - (m * t - n74_b_u1 N) ^ 2 / (2 * t)) * t =
        π ^ 2 / (60 * (N : ℝ) ^ 2) - (m * t - n74_b_u1 N) ^ 2 / 2 := by field_simp
    rw [this]; exact hk
  have : 0 ≤ (d : ℝ) * m * t / 2 := by positivity
  linarith

/-- `‖Π a_i − Π b_i‖ ≤ 2ⁿ Σ ‖a_i − b_i‖` for factors of norm at most `2`. -/
lemma n74_b_prod_sub_le (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 2) (hb : ∀ i, ‖b i‖ ≤ 2) (n : ℕ) :
    ‖∏ i ∈ range n, a i - ∏ i ∈ range n, b i‖ ≤ 2 ^ n * ∑ i ∈ range n, ‖a i - b i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hA : ‖∏ i ∈ range n, a i‖ ≤ 2 ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ range n, ‖a i‖ ≤ ∏ _i ∈ range n, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ha i
        _ = 2 ^ n := by rw [prod_const, card_range]
    have e : (∏ i ∈ range n, a i) * a n - (∏ i ∈ range n, b i) * b n =
        (∏ i ∈ range n, a i) * (a n - b n) + (∏ i ∈ range n, a i - ∏ i ∈ range n, b i) * b n := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖∏ i ∈ range n, a i‖ * ‖a n - b n‖ ≤ 2 ^ n * ‖a n - b n‖ :=
      mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    have h2 : ‖∏ i ∈ range n, a i - ∏ i ∈ range n, b i‖ * ‖b n‖ ≤
        2 ^ n * (∑ i ∈ range n, ‖a i - b i‖) * 2 :=
      mul_le_mul ih (hb n) (norm_nonneg _) (by positivity)
    have h3 : 0 ≤ ∑ i ∈ range n, ‖a i - b i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have h4 : 0 ≤ ‖a n - b n‖ := norm_nonneg _
    rw [pow_succ]
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

lemma n74_b_unit_sub_one {D : ℂ} {r : ℝ} (hD : D ≠ 0) (hr : 0 < r) :
    ‖n74_b_unit D - 1‖ ≤ 2 * ‖D - r‖ / r := by
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD
  have h1 : ‖n74_b_unit D - D / r‖ = |r - ‖D‖| / r := by
    have e : D / (‖D‖ : ℂ) - D / (r : ℂ) = D * (((1 / ‖D‖ - 1 / r : ℝ)) : ℂ) := by
      push_cast; ring
    have e2 : ‖D‖ * (1 / ‖D‖ - 1 / r) = (r - ‖D‖) / r := by field_simp
    rw [n74_b_unit, e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖D‖ * |1 / ‖D‖ - 1 / r| = |‖D‖ * (1 / ‖D‖ - 1 / r)| := by
          rw [abs_mul, abs_of_pos hDn]
      _ = |r - ‖D‖| / r := by rw [e2, abs_div, abs_of_pos hr]
  have h2 : ‖D / r - 1‖ = ‖D - r‖ / r := by
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [show D / (r : ℂ) - 1 = (D - r) / r by rw [sub_div, div_self hr0], norm_div,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h3 : |r - ‖D‖| ≤ ‖D - r‖ := by
    have := abs_norm_sub_norm_le D (r : ℂ)
    rwa [Complex.norm_real, Real.norm_of_nonneg hr.le, abs_sub_comm] at this
  calc ‖n74_b_unit D - 1‖ ≤ ‖n74_b_unit D - D / r‖ + ‖D / r - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖D - r‖ / r + ‖D - r‖ / r := by
        rw [h1, h2]; gcongr
    _ = 2 * ‖D - r‖ / r := by ring

/-- The phase step: `|u(b_{N(b+1)}) − u(b_{Nb})| ≤ 2^{N+1}N²t`. -/
lemma n74_b_phase_step (hodd : Odd N) (hζ : IsPrimitiveRoot ζ N) {d : ℕ} (hd : Odd d) {t : ℝ}
    (ht : 0 < t) (b : ℕ) :
    ‖n74_b_unit (n74_b_bm ζ d t (N * (b + 1))) - n74_b_unit (n74_b_bm ζ d t (N * b))‖ ≤
      2 ^ (N + 1) * (N : ℝ) ^ 2 * t := by
  have hN := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  set y := Real.exp (-(N * b * t))
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ N * b * t := by positivity
    linarith)
  set q := ζ * cexp (-t)
  have hbm0 : ∀ m, n74_b_bm ζ d t m ≠ 0 := fun m ↦
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hζ0 (Complex.exp_ne_zero _)))
      (n74_b_poch_ne hodd hζ t m)
  have hblk := n74_b_bm_block hζ hd t b N
  rw [show N * b + N = N * (b + 1) by ring] at hblk
  -- `R_N(y, t) = ρ·D` with `ρ > 0` and `D = (−yq; q)_N`
  obtain ⟨j, hj⟩ : ∃ j, N * (N + d) / 2 = N * j :=
    ⟨(N + d) / 2, Nat.mul_div_assoc N (hodd.add_odd hd).two_dvd⟩
  set D := qPochhammer (-((y : ℂ) * q)) q N
  set ρ : ℝ := y ^ N * Real.exp (-(N * j * t))
  have hρ : 0 < ρ := by positivity
  have hR : n74_b_Rc ζ d N y t = D * ρ := by
    have e : cexp (-t) ^ (N * j) = ((Real.exp (-(N * j * t)) : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp]; push_cast; ring_nf
    unfold n74_b_Rc
    rw [hj, pow_mul, mul_pow, hζ.pow_eq_one, one_mul, ← pow_mul, e]
    simp only [ρ, D, q]; push_cast; ring
  have hD0 : D ≠ 0 := by
    intro h0
    have := hbm0 (N * (b + 1))
    rw [hblk, hR, h0, zero_mul, mul_zero] at this
    exact this rfl
  -- `D` is close to `1 + y^N`
  have hprod : ∏ i ∈ range N, (1 + (y : ℂ) * ζ ^ (i + 1)) = 1 + (y : ℂ) ^ N := by
    have h1 := n74_b_prod_odd hodd hζ (y : ℂ)
    have h2 : ∏ i ∈ range (N + 1), (1 + ζ ^ i * (y : ℂ)) =
        (∏ i ∈ range N, (1 + ζ ^ (i + 1) * (y : ℂ))) * (1 + ζ ^ 0 * y) := prod_range_succ' _ _
    have h3 : ∏ i ∈ range (N + 1), (1 + ζ ^ i * (y : ℂ)) =
        (∏ i ∈ range N, (1 + ζ ^ i * (y : ℂ))) * (1 + ζ ^ 0 * y) := by
      rw [prod_range_succ, hζ.pow_eq_one, pow_zero]
    have hne : (1 + ζ ^ 0 * (y : ℂ)) ≠ 0 := by
      rw [pow_zero, one_mul]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + y).ne'
    have := mul_right_cancel₀ hne (h2.symm.trans h3)
    rw [h1] at this
    rw [← this]; exact prod_congr rfl fun i _ ↦ by ring
  have hDe : D = ∏ i ∈ range N, (1 + (y : ℂ) * q ^ (i + 1)) := by
    simp only [D, qPochhammer]; exact prod_congr rfl fun i _ ↦ by ring
  have hq1 : ‖q‖ ≤ 1 := by
    rw [n74_b_norm_q hN hζ]; exact Real.exp_le_one_iff.2 (by linarith)
  have hnz : ∀ i : ℕ, ‖ζ ^ i‖ = 1 := fun i ↦ by rw [norm_pow, hζ.norm'_eq_one hN.ne', one_pow]
  have hfac : ∀ i : ℕ, ‖(1 : ℂ) + (y : ℂ) * q ^ (i + 1)‖ ≤ 2 := by
    intro i
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    have := mul_le_one₀ hy1 (by positivity) (pow_le_one₀ (norm_nonneg q) hq1 (n := i + 1))
    linarith
  have hfac2 : ∀ i : ℕ, ‖(1 : ℂ) + (y : ℂ) * ζ ^ (i + 1)‖ ≤ 2 := by
    intro i
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, hnz, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    linarith
  have hdiff : ∀ i ∈ range N, ‖((1 : ℂ) + (y : ℂ) * q ^ (i + 1)) - (1 + (y : ℂ) * ζ ^ (i + 1))‖ ≤
      N * t := by
    intro i hi
    have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast (mem_range.1 hi)
    rw [show ((1 : ℂ) + (y : ℂ) * q ^ (i + 1)) - (1 + (y : ℂ) * ζ ^ (i + 1)) =
      (y : ℂ) * ζ ^ (i + 1) * (cexp (-t) ^ (i + 1) - 1) by simp only [q]; ring,
      norm_mul, norm_mul, hnz, Complex.norm_real, Real.norm_of_nonneg hy0.le, mul_one,
      ← Complex.exp_nat_mul]
    have h1 : ‖cexp (((i + 1 : ℕ) : ℂ) * -(t : ℂ)) - 1‖ ≤ (i + 1) * t := by
      have e : ((i + 1 : ℕ) : ℂ) * -(t : ℂ) = ((-((i + 1) * t) : ℝ) : ℂ) := by push_cast; ring
      rw [e, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by
          have := Real.exp_le_one_iff.2 (show -((i + 1) * t) ≤ 0 by nlinarith)
          linarith)]
      have := Real.add_one_le_exp (-((i + 1) * t))
      linarith
    calc y * ‖cexp (((i + 1 : ℕ) : ℂ) * -(t : ℂ)) - 1‖ ≤ 1 * ((i + 1) * t) :=
          mul_le_mul hy1 h1 (norm_nonneg _) zero_le_one
      _ ≤ N * t := by nlinarith
  have hclose : ‖D - ((1 + y ^ N : ℝ) : ℂ)‖ ≤ 2 ^ N * (N * (N * t)) := by
    rw [hDe, show (((1 + y ^ N : ℝ)) : ℂ) = 1 + (y : ℂ) ^ N by push_cast; ring, ← hprod]
    refine (n74_b_prod_sub_le _ _ hfac hfac2 N).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i ∈ range N, ‖((1 : ℂ) + (y : ℂ) * q ^ (i + 1)) - (1 + (y : ℂ) * ζ ^ (i + 1))‖
        ≤ ∑ _i ∈ range N, (N : ℝ) * t := sum_le_sum hdiff
      _ = N * (N * t) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hr : (1 : ℝ) ≤ 1 + y ^ N := by have := pow_nonneg hy0.le N; linarith
  have hu := n74_b_unit_sub_one hD0 (by linarith : (0 : ℝ) < 1 + y ^ N)
  rw [hblk, hR, ← mul_assoc, n74_b_unit_mul_real hρ (hbm0 _) hD0]
  rw [show n74_b_unit (n74_b_bm ζ d t (N * b)) * n74_b_unit D - n74_b_unit (n74_b_bm ζ d t (N * b))
    = n74_b_unit (n74_b_bm ζ d t (N * b)) * (n74_b_unit D - 1) by ring, norm_mul,
    n74_b_norm_unit (hbm0 _), one_mul]
  calc ‖n74_b_unit D - 1‖ ≤ 2 * ‖D - ((1 + y ^ N : ℝ) : ℂ)‖ / (1 + y ^ N) := hu
    _ ≤ 2 * ‖D - ((1 + y ^ N : ℝ) : ℂ)‖ / 1 := by
        gcongr
    _ ≤ 2 * (2 ^ N * (N * (N * t))) / 1 := by gcongr
    _ = 2 ^ (N + 1) * (N : ℝ) ^ 2 * t := by ring

end MockTheta.N74
