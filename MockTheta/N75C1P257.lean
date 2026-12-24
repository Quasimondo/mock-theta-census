module

public import MockTheta.LemmaP191
public import MockTheta.N48Base
import Mathlib.Tactic

/-!
# v215 Lemma P257: the product in the base `−Q`

`(w; −Q)_∞ = (w; Q²)_∞(−wQ; Q²)_∞` and `(−w; Q)_∞ = (−w; Q²)_∞(−wQ; Q²)_∞` (even and odd
factors), so `1/(w; −Q)_∞ = (−w; Q²)_∞/((w; Q²)_∞(−w; Q)_∞)`; Lemma P185 (b) of v189 for the
pairs `(w, 2τ)`, `(−w, τ)`, `(−w, 2τ)` and `Li₂(w) + Li₂(−w) = Li₂(w²)/2` give (b), Lemma P191
of v190 for the same pairs gives (c), and Lemma P185 (a) for the base `−Q` gives (d).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V190 MockTheta.V210

/-- `R⁽⁴⁾(w, τ) = R(w, 2τ) + R(−w, τ) − R(−w, 2τ)`. -/
def n75_c1_R4 (w τ : ℂ) : ℂ := Rrem w (2 * τ) + Rrem (-w) τ - Rrem (-w) (2 * τ)

/-- `R⁽⁴⁾_K(w, τ) = R_K(w, 2τ) + R_K(−w, τ) − R_K(−w, 2τ)`. -/
def n75_c1_R4K (K : ℕ) (w τ : ℂ) : ℂ := RK K w (2 * τ) + RK K (-w) τ - RK K (-w) (2 * τ)

/-- The constant of (c). -/
def n75_c1_C257 (K : ℕ) : ℝ := CP191 K * (2 * 2 ^ (2 * K - 1) + 1)

lemma n75_c1_multipliable (w : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Multipliable fun k : ℕ ↦ 1 - w * x ^ k := by
  have h : Summable fun k : ℕ ↦ ‖-(w * x ^ k)‖ := by
    simp only [norm_neg, norm_mul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left _
  exact (multipliable_one_add_of_summable h).congr fun k ↦ by ring

lemma n75_c1_even_odd (w x : ℂ) (he : HasProd (fun k : ℕ ↦ 1 - w * (x ^ 2) ^ k) a)
    (ho : HasProd (fun k : ℕ ↦ 1 - (w * x) * (x ^ 2) ^ k) b) :
    HasProd (fun k : ℕ ↦ 1 - w * x ^ k) (a * b) :=
  HasProd.even_mul_odd (f := fun k : ℕ ↦ 1 - w * x ^ k)
    (he.congr_fun fun k ↦ by rw [pow_mul])
    (ho.congr_fun fun k ↦ by rw [pow_succ, pow_mul]; ring)

/-- **Lemma P257 (a)** of v215: for all `w` and `|Q| < 1`, `(w; −Q)_∞ = (w; Q²)_∞·(−wQ; Q²)_∞`,
`(−w; Q)_∞ = (−w; Q²)_∞·(−wQ; Q²)_∞`; hence `(w; −Q)_∞·(−w; Q²)_∞ = (w; Q²)_∞·(−w; Q)_∞`, and
`1/(w; −Q)_∞ = (−w; Q²)_∞/((w; Q²)_∞·(−w; Q)_∞)` when `(−w; Q²)_∞ ≠ 0`.

Scope: `(a; x)_∞` is the infinite product `∏' k, (1 − a·x^k)`, which converges (`HasProd`) for
every `a` when `|x| < 1`; the quotient is stated under `(−w; Q²)_∞ ≠ 0` (true for `w ≠ −Q^{−2k}`;
for `w = −1` both products `(−w; Q²)_∞`, `(−w; Q)_∞` vanish and the quotient is `0/0`), with
`x/0 = 0` otherwise. -/
theorem n75_c1_P257_a (w Q : ℂ) (hQ : ‖Q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - w * (-Q) ^ k)
      ((∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w * Q) * (Q ^ 2) ^ k)) ∧
    HasProd (fun k : ℕ ↦ 1 - (-w) * Q ^ k)
      ((∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w * Q) * (Q ^ 2) ^ k)) ∧
    (∏' k : ℕ, (1 - w * (-Q) ^ k)) * ∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k) =
      (∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w) * Q ^ k) ∧
    ((∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)) ≠ 0 →
      (∏' k : ℕ, (1 - w * (-Q) ^ k))⁻¹ = (∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)) /
        ((∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w) * Q ^ k))) := by
  have hQ2 : ‖Q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
  have h1 := n75_c1_even_odd w (-Q) (n75_c1_multipliable w (by rwa [neg_sq])).hasProd
    ((n75_c1_multipliable (-w * Q) hQ2).hasProd.congr_fun fun k ↦ by rw [neg_sq]; ring)
  have h1' : HasProd (fun k : ℕ ↦ 1 - w * (-Q) ^ k)
      ((∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w * Q) * (Q ^ 2) ^ k)) := by
    simpa only [neg_sq] using h1
  have h2 := n75_c1_even_odd (-w) Q (n75_c1_multipliable (-w) hQ2).hasProd
    (n75_c1_multipliable (-w * Q) hQ2).hasProd
  refine ⟨h1', h2, ?_, fun hB ↦ ?_⟩
  · rw [h1'.tprod_eq, h2.tprod_eq]; ring
  · set A := ∏' k : ℕ, (1 - w * (-Q) ^ k)
    set B := ∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)
    set C := ∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)
    set D := ∏' k : ℕ, (1 - (-w) * Q ^ k)
    have hABCD : A * B = C * D := by
      simp only [A, B, C, D]; rw [h1'.tprod_eq, h2.tprod_eq]; ring
    by_cases hA : A = 0
    · rw [hA, zero_mul] at hABCD
      rw [hA, inv_zero, ← hABCD, div_zero]
    · rw [← hABCD]; field_simp

lemma n75_c1_norm_Rrem_two {τ : ℂ} (hτ : τ ∈ Sec) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (-(τ.re / 2))) :
    ‖Rrem z (2 * τ)‖ ≤ 32 / 3 := by
  have h2τ : 2 * τ ∈ Sec := by simpa using Sec_smul hτ (c := 2) two_pos
  set t := τ.re
  have ht : 0 < t := hτ.1
  set q := Real.exp (-(t / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hz1 : ‖z‖ < 1 := hz.trans_lt hq1
  have hg : HasSum (fun m : ℕ ↦ 2 * ‖2 * τ‖ / 3 * q ^ (m + 1))
      (2 * ‖2 * τ‖ / 3 * (q / (1 - q))) := by
    have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    rw [← div_eq_mul_inv] at this
    exact (this.congr_fun fun m ↦ by ring).mul_left _ |>.congr_fun fun m ↦ rfl
  have hle := (hasSum_Rrem h2τ hz1).norm_le_of_bounded hg fun m ↦ by
    rw [norm_mul, norm_pow, mul_comm]
    gcongr
    exact norm_aR_le h2τ m
  have hE : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hqE : q * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
  have hfrac : q / (1 - q) ≤ 2 / t := by
    rw [div_le_div_iff₀ (by linarith) ht]
    nlinarith
  have h4 := norm_le_four_re hτ
  have h2n : ‖2 * τ‖ = 2 * ‖τ‖ := by rw [norm_mul, Complex.norm_two]
  calc ‖Rrem z (2 * τ)‖ ≤ 2 * ‖2 * τ‖ / 3 * (q / (1 - q)) := hle
    _ ≤ 2 * (2 * (4 * t)) / 3 * (2 / t) := by
        rw [h2n]; gcongr
    _ = 32 / 3 := by field_simp; ring

lemma n75_c1_Li2_dup {w : ℂ} (hw : ‖w‖ ≤ 1) : Li2 w + Li2 (-w) = Li2 (w ^ 2) / 2 := by
  have hd := N48.n48_Li2_dist (N := 2) (ξ := -1) two_pos N48.n48_prim_neg_one (by norm_num) hw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, mul_neg] at hd
  rw [hd]; norm_num

/-- **Lemma P257 (b)** of v215: for `τ ∈ 𝒮`, `Q = e^{−2τ}`, `|w| ≤ 1`, `w ≠ ±1`:
`log 1/(w; −Q)_∞ = Li₂(w²)/(8τ) − ½log(1 − w) + R⁽⁴⁾(w, τ)`, with `|R⁽⁴⁾| ≤ C` for
`|w| ≤ e^{−t/2}` and `|R⁽⁴⁾| ≤ C|τ|(1/|1 − w| + 1/|1 + w|)` for `|w| ≤ 1`.

Scope: `𝒮` is `V189.Sec`; `R` is `V189.Rrem` (Lemma P185 (b) of v189), `R⁽⁴⁾` is `n75_c1_R4`; `Li₂`
is the series `V210.Li2`, `log` the principal branch; the logarithmic identity is stated as the
product `Π_k(1 − w(−Q)^k)` (`HasProd`) equal to `exp(−(…))`; the constants are explicit:
`C = 80/3` and `C = 16`; the first bound holds for `|w| ≤ e^{−t/2}`, `t = Re τ`, without `w ≠ ±1`.
-/
theorem n75_c1_P257_b {τ : ℂ} (hτ : τ ∈ Sec) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → w ≠ -1 → HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k)
      (cexp (-(Li2 (w ^ 2) / (8 * τ) - log (1 - w) / 2 + n75_c1_R4 w τ)))) ∧
    (∀ w : ℂ, ‖w‖ ≤ Real.exp (-(τ.re / 2)) → ‖n75_c1_R4 w τ‖ ≤ 80 / 3) ∧
    (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → w ≠ -1 →
      ‖n75_c1_R4 w τ‖ ≤ 16 * ‖τ‖ * (1 / ‖1 - w‖ + 1 / ‖1 + w‖)) := by
  have h2τ : 2 * τ ∈ Sec := by simpa using Sec_smul hτ (c := 2) two_pos
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; simp [h] at this
  refine ⟨fun w hw hw1 hwm ↦ ?_, fun w hw ↦ ?_, fun w hw hw1 hwm ↦ ?_⟩
  · have hnw : ‖-w‖ ≤ 1 := by rwa [norm_neg]
    have hnw1 : -w ≠ 1 := fun h ↦ hwm (by rw [← h, neg_neg])
    have e2 : cexp (-2 * (2 * τ)) = cexp (-2 * τ) ^ 2 := by
      rw [← Complex.exp_nat_mul]; ring_nf
    have P1 := ((lemmaP185_b h2τ).2.1 w hw hw1).2
    have P2 := ((lemmaP185_b hτ).2.1 (-w) hnw hnw1).2
    have P3 := ((lemmaP185_b h2τ).2.1 (-w) hnw hnw1).2
    rw [e2] at P1 P3
    set Q := cexp (-2 * τ)
    have hQ : ‖Q‖ < 1 := norm_q_lt hτ.1
    have hQ2 : ‖Q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
    obtain ⟨m, hm⟩ : ∃ m, HasProd (fun k : ℕ ↦ 1 - (-w * Q) * (Q ^ 2) ^ k) m :=
      ⟨_, (n75_c1_multipliable (-w * Q) hQ2).hasProd⟩
    have hA := n75_c1_even_odd w (-Q) (P1.congr_fun fun k ↦ by rw [neg_sq])
      (hm.congr_fun fun k ↦ by rw [neg_sq]; ring)
    have hD := n75_c1_even_odd (-w) Q P3 hm
    have hm2 := hD.unique P2
    set L1 := Li2 w / (2 * (2 * τ)) - log (1 - w) / 2 + Rrem w (2 * τ)
    set L2 := Li2 (-w) / (2 * τ) - log (1 - -w) / 2 + Rrem (-w) τ
    set L3 := Li2 (-w) / (2 * (2 * τ)) - log (1 - -w) / 2 + Rrem (-w) (2 * τ)
    have hmv : m = cexp (-L2 + L3) := by
      rw [Complex.exp_add, ← hm2, mul_right_comm, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
    rw [hmv, ← Complex.exp_add] at hA
    convert hA using 2
    simp only [L1, L2, L3, n75_c1_R4]
    have hLi : Li2 (w ^ 2) = 2 * (Li2 w + Li2 (-w)) := by rw [n75_c1_Li2_dup hw]; ring
    rw [hLi]
    field_simp
    ring
  · have h1 := n75_c1_norm_Rrem_two hτ hw
    have h2 := norm_Rrem_le_const hτ (z := -w) (by rwa [norm_neg])
    have h3 := n75_c1_norm_Rrem_two hτ (z := -w) (by rwa [norm_neg])
    rw [n75_c1_R4]
    calc ‖Rrem w (2 * τ) + Rrem (-w) τ - Rrem (-w) (2 * τ)‖
        ≤ ‖Rrem w (2 * τ)‖ + ‖Rrem (-w) τ‖ + ‖Rrem (-w) (2 * τ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 32 / 3 + 16 / 3 + 32 / 3 := by gcongr
      _ = 80 / 3 := by norm_num
  · have hnw : ‖-w‖ ≤ 1 := by rwa [norm_neg]
    have hnw1 : -w ≠ 1 := fun h ↦ hwm (by rw [← h, neg_neg])
    have e1 : ‖1 - -w‖ = ‖1 + w‖ := by rw [sub_neg_eq_add]
    have p1 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
    have p2 : 0 < ‖1 + w‖ := by
      rw [← e1]; exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hnw1))
    have h1 := norm_Rrem_le h2τ hw hw1
    have h2 := norm_Rrem_le hτ hnw hnw1
    have h3 := norm_Rrem_le h2τ hnw hnw1
    rw [e1] at h2 h3
    have h2n : ‖2 * τ‖ = 2 * ‖τ‖ := by rw [norm_mul, Complex.norm_two]
    rw [h2n] at h1 h3
    rw [n75_c1_R4]
    have hτn := norm_nonneg τ
    calc ‖Rrem w (2 * τ) + Rrem (-w) τ - Rrem (-w) (2 * τ)‖
        ≤ ‖Rrem w (2 * τ)‖ + ‖Rrem (-w) τ‖ + ‖Rrem (-w) (2 * τ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 16 * (2 * ‖τ‖) / (3 * ‖1 - w‖) + 16 * ‖τ‖ / (3 * ‖1 + w‖) +
          16 * (2 * ‖τ‖) / (3 * ‖1 + w‖) := by gcongr
      _ = 32 / 3 * (‖τ‖ * (1 / ‖1 - w‖)) + 16 * (‖τ‖ * (1 / ‖1 + w‖)) := by
          field_simp; ring
      _ ≤ 16 * ‖τ‖ * (1 / ‖1 - w‖ + 1 / ‖1 + w‖) := by
          nlinarith [mul_nonneg hτn (one_div_nonneg.2 p1.le)]

lemma n75_c1_inv_pow_le {a δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (n : ℕ) : 1 / a ^ n ≤ 1 / δ ^ n :=
  one_div_le_one_div_of_le (pow_pos hδ n) (pow_le_pow_left₀ hδ.le ha n)

/-- **Lemma P257 (c)** of v215: for `K ≥ 1`, `τ ∈ 𝒮`, `|w| ≤ 1`, `|1 − w| ≥ δ₀`, `|1 + w| ≥ δ₀`:
`R⁽⁴⁾(w, τ) = Σ_{k=1}^{K−1} (B_{2k}/(2k)!)·[(4τ)^{2k−1}Li_{2−2k}(w) − (4^{2k−1} − 2^{2k−1})·
τ^{2k−1}·Li_{2−2k}(−w)] + R⁽⁴⁾_K(w, τ)` with `|R⁽⁴⁾_K| ≤ C·|τ|^{2K−1}/δ₀^{2K−1}`.

Scope: the sum is over `j = k − 1 < K − 1`; `B_{2k}/(2k)!` is `bc k`, `Li_{2−2k}` is
`Lneg (2k − 2)`, the rational function of Lemma P191 of v190; `R⁽⁴⁾_K` is `n75_c1_R4K` (from `RK`
of v190), the constant `C = n75_c1_C257 K` depends on `K` only; the hypotheses `δ₀ ≤ 1` and
`|τ| ≤ 1/(8K)` of the text are not needed (any `δ₀ > 0`). -/
theorem n75_c1_P257_c {K : ℕ} (hK : 1 ≤ K) {τ : ℂ} (hτ : τ ∈ Sec) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {δ₀ : ℝ} (hδ : 0 < δ₀) (h1 : δ₀ ≤ ‖1 - w‖) (h2 : δ₀ ≤ ‖1 + w‖) :
    n75_c1_R4 w τ = ∑ j ∈ Finset.range (K - 1), bc (j + 1) *
        ((4 * τ) ^ (2 * j + 1) * Lneg (2 * j) w -
        (4 ^ (2 * j + 1) - 2 ^ (2 * j + 1)) * τ ^ (2 * j + 1) * Lneg (2 * j) (-w)) +
      n75_c1_R4K K w τ ∧
    ‖n75_c1_R4K K w τ‖ ≤ n75_c1_C257 K * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1) := by
  have h2τ : 2 * τ ∈ Sec := by simpa using Sec_smul hτ (c := 2) two_pos
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1; linarith
  have hnw : ‖-w‖ ≤ 1 := by rwa [norm_neg]
  have hnw1 : -w ≠ 1 := fun h ↦ by
    rw [show w = -1 by rw [← h, neg_neg], add_neg_cancel, norm_zero] at h2; linarith
  refine ⟨?_, ?_⟩
  · simp only [n75_c1_R4, n75_c1_R4K, RK, mul_sub, Finset.sum_sub_distrib]
    have e : ∀ j : ℕ, bc (j + 1) * ((4 ^ (2 * j + 1) - 2 ^ (2 * j + 1)) * τ ^ (2 * j + 1) *
        Lneg (2 * j) (-w)) = bc (j + 1) * (2 * (2 * τ)) ^ (2 * j + 1) * Lneg (2 * j) (-w) -
        bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (-w) := fun j ↦ by
      rw [mul_pow, mul_pow, show (4 : ℂ) ^ (2 * j + 1) = 2 ^ (2 * j + 1) * 2 ^ (2 * j + 1) by
        rw [← mul_pow]; norm_num]
      ring
    have e' : ∀ j : ℕ, bc (j + 1) * ((4 * τ) ^ (2 * j + 1) * Lneg (2 * j) w) =
        bc (j + 1) * (2 * (2 * τ)) ^ (2 * j + 1) * Lneg (2 * j) w := fun j ↦ by
      rw [show (2 : ℂ) * (2 * τ) = 4 * τ by ring]; ring
    simp only [e, e', Finset.sum_sub_distrib]
    ring
  · have hR1 := norm_RK_le h2τ hK hw hw1
    have hR2 := norm_RK_le hτ hK hnw hnw1
    have hR3 := norm_RK_le h2τ hK hnw hnw1
    have e1 : ‖1 - -w‖ = ‖1 + w‖ := by rw [sub_neg_eq_add]
    rw [e1] at hR2 hR3
    have h2n : ‖2 * τ‖ ^ (2 * K - 1) = 2 ^ (2 * K - 1) * ‖τ‖ ^ (2 * K - 1) := by
      rw [norm_mul, Complex.norm_two, mul_pow]
    rw [h2n] at hR1 hR3
    set n := 2 * K - 1
    have i1 := n75_c1_inv_pow_le hδ h1 n
    have i2 := n75_c1_inv_pow_le hδ h2 n
    have hC : 0 ≤ CP191 K := by
      have := (norm_nonneg _).trans hR2
      have hp : 0 < ‖1 + w‖ ^ n := pow_pos (hδ.trans_le h2) n
      have : 0 ≤ CP191 K * ‖τ‖ ^ n := by
        rw [div_eq_mul_one_div] at this
        exact nonneg_of_mul_nonneg_left this (by positivity)
      rcases (norm_nonneg τ).eq_or_lt with h0 | h0
      · -- `τ ≠ 0` on `𝒮`
        exfalso; have := hτ.1; rw [norm_eq_zero.1 h0.symm] at this; simp at this
      · exact nonneg_of_mul_nonneg_left this (pow_pos h0 n)
    set A := CP191 K * ‖τ‖ ^ n
    have hA : 0 ≤ A := by positivity
    have b1 : ‖RK K w (2 * τ)‖ ≤ 2 ^ n * A * (1 / δ₀ ^ n) := by
      refine hR1.trans ?_
      rw [show CP191 K * (2 ^ n * ‖τ‖ ^ n) / ‖1 - w‖ ^ n = 2 ^ n * A * (1 / ‖1 - w‖ ^ n) by
        simp only [A]; ring]
      gcongr
    have b2 : ‖RK K (-w) τ‖ ≤ A * (1 / δ₀ ^ n) := by
      refine hR2.trans ?_
      rw [show CP191 K * ‖τ‖ ^ n / ‖1 + w‖ ^ n = A * (1 / ‖1 + w‖ ^ n) by simp only [A]; ring]
      gcongr
    have b3 : ‖RK K (-w) (2 * τ)‖ ≤ 2 ^ n * A * (1 / δ₀ ^ n) := by
      refine hR3.trans ?_
      rw [show CP191 K * (2 ^ n * ‖τ‖ ^ n) / ‖1 + w‖ ^ n = 2 ^ n * A * (1 / ‖1 + w‖ ^ n) by
        simp only [A]; ring]
      gcongr
    rw [n75_c1_R4K]
    calc ‖RK K w (2 * τ) + RK K (-w) τ - RK K (-w) (2 * τ)‖
        ≤ ‖RK K w (2 * τ)‖ + ‖RK K (-w) τ‖ + ‖RK K (-w) (2 * τ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 2 ^ n * A * (1 / δ₀ ^ n) + A * (1 / δ₀ ^ n) + 2 ^ n * A * (1 / δ₀ ^ n) := by gcongr
      _ = n75_c1_C257 K * ‖τ‖ ^ n / δ₀ ^ n := by simp only [A, n75_c1_C257, n]; ring

/-- **Lemma P257 (d)** of v215: for `|w| = e^{−t/2}`, `log|1/(w; −Q)_∞| ≤ S(t, π − 2tσ)`, with the
function `S` of Lemma P185 (a) of v189.

Scope: `τ = t + i·tσ` with `t = Re τ > 0` (so `tσ = Im τ`), `Q = e^{−2τ}`; `S` is `V189.Smaj`;
`(w; −Q)_∞` is any value of the product `Π_k(1 − w(−Q)^k)` (a `HasProd`; it exists). -/
theorem n75_c1_P257_d {τ : ℂ} (hτ : 0 < τ.re) {w : ℂ} (hw : ‖w‖ = Real.exp (-(τ.re / 2))) :
    (∃ P : ℂ, HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k) P) ∧
    ∀ P : ℂ, HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k) P →
      Real.log ‖P⁻¹‖ ≤ Smaj τ.re (π - 2 * τ.im) := by
  have hQ : ‖-cexp (-2 * τ)‖ < 1 := by rw [norm_neg]; exact norm_q_lt hτ
  have hw1 : ‖w‖ < 1 := by rw [hw]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hP := lemmaP185_a hw1 hQ
  have hb := hP.2 τ.re (π - 2 * τ.im) hw (by
    have e : cexp (-2 * (τ.re : ℂ) + ((π - 2 * τ.im : ℝ) : ℂ) * I) =
        cexp (-2 * τ) * cexp (π * I) := by
      rw [← Complex.exp_add]; congr 1
      conv_rhs => rw [← Complex.re_add_im τ]
      push_cast; ring
    rw [e, Complex.exp_pi_mul_I]; ring)
  exact ⟨⟨_, hP.1⟩, fun P h ↦ by rw [h.unique hP.1]; exact hb⟩

/-- **Lemma P257** of v215, (a)–(d).

Scope: as in `n75_c1_P257_a` (for every `w` and `|Q| < 1`), `n75_c1_P257_b`, `n75_c1_P257_c` (for
all
`K ≥ 1`, `τ ∈ 𝒮`, `|w| ≤ 1`, `δ₀ > 0`) and `n75_c1_P257_d` (for `Re τ > 0`, `|w| = e^{−t/2}`).
[formalises: v215 Lemma P257] -/
theorem n75_c1_P257 :
    (∀ w Q : ℂ, ‖Q‖ < 1 → HasProd (fun k : ℕ ↦ 1 - w * (-Q) ^ k)
      ((∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w * Q) * (Q ^ 2) ^ k)) ∧
    HasProd (fun k : ℕ ↦ 1 - (-w) * Q ^ k)
      ((∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w * Q) * (Q ^ 2) ^ k)) ∧
    (∏' k : ℕ, (1 - w * (-Q) ^ k)) * ∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k) =
      (∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w) * Q ^ k) ∧
    ((∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)) ≠ 0 →
      (∏' k : ℕ, (1 - w * (-Q) ^ k))⁻¹ = (∏' k : ℕ, (1 - (-w) * (Q ^ 2) ^ k)) /
        ((∏' k : ℕ, (1 - w * (Q ^ 2) ^ k)) * ∏' k : ℕ, (1 - (-w) * Q ^ k)))) ∧
    (∀ τ : ℂ, τ ∈ Sec →
      (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → w ≠ -1 → HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k)
        (cexp (-(Li2 (w ^ 2) / (8 * τ) - log (1 - w) / 2 + n75_c1_R4 w τ)))) ∧
      (∀ w : ℂ, ‖w‖ ≤ Real.exp (-(τ.re / 2)) → ‖n75_c1_R4 w τ‖ ≤ 80 / 3) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → w ≠ -1 →
        ‖n75_c1_R4 w τ‖ ≤ 16 * ‖τ‖ * (1 / ‖1 - w‖ + 1 / ‖1 + w‖))) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ τ : ℂ, τ ∈ Sec → ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ δ₀ : ℝ, 0 < δ₀ →
      δ₀ ≤ ‖1 - w‖ → δ₀ ≤ ‖1 + w‖ →
      n75_c1_R4 w τ = ∑ j ∈ Finset.range (K - 1), bc (j + 1) *
          ((4 * τ) ^ (2 * j + 1) * Lneg (2 * j) w -
          (4 ^ (2 * j + 1) - 2 ^ (2 * j + 1)) * τ ^ (2 * j + 1) * Lneg (2 * j) (-w)) +
        n75_c1_R4K K w τ ∧
      ‖n75_c1_R4K K w τ‖ ≤ n75_c1_C257 K * ‖τ‖ ^ (2 * K - 1) / δ₀ ^ (2 * K - 1)) ∧
    (∀ τ : ℂ, 0 < τ.re → ∀ w : ℂ, ‖w‖ = Real.exp (-(τ.re / 2)) →
      (∃ P : ℂ, HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k) P) ∧
      ∀ P : ℂ, HasProd (fun k : ℕ ↦ 1 - w * (-cexp (-2 * τ)) ^ k) P →
        Real.log ‖P⁻¹‖ ≤ Smaj τ.re (π - 2 * τ.im)) :=
  ⟨fun w Q hQ ↦ n75_c1_P257_a w Q hQ, fun _ hτ ↦ n75_c1_P257_b hτ,
    fun _ hK _ hτ _ hw _ hδ h1 h2 ↦ n75_c1_P257_c hK hτ hw hδ h1 h2,
    fun _ hτ _ hw ↦ n75_c1_P257_d hτ hw⟩

end MockTheta.N75
