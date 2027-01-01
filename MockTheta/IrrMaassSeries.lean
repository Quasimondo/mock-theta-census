module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v239, Theorem 254, Step 1: `W₂(q)` and `L(q)` as values of `G_a(q; q²)`

For `0 < q ≤ 1/2`:

* `L(q) = q/(1 + q²) · G_{−q⁴}(q; q²)` (shift `n = m + 1`);
* `W₂(q) = −2q/(1 + q) · G_{−q³}(q; q²)`.

v239 derives the second from Heine's second transformation. Here it comes from Fine's
transformation `G_{−q³}(Z; q²) = (1 + q)/(1 − Z) · K(Z)`,
`K(Z) = Σ_n (−qZ; q²)_n (−q)ⁿ/(q²Z; q²)_n`, proved by a first-order functional-equation argument:
both sides satisfy `(1 − Z) F(Z) = (1 + q) − (q + q²Z) F(q²Z)`, and the difference `D` of the two
sides then satisfies `|D(Zₙ)| ≤ (17/28) |D(Zₙ₊₁)|` along the orbit `Zₙ = q^{2n+1}` (`n ≥ 1`) while
staying bounded, so it vanishes. At `Z = q`, `K(q) = Σ (−q²; q²)_n (−q)ⁿ/(q³; q²)_n`, and
`W₂(q) = −2q/(1 − q) · K(q)` by the shift `n = m + 1`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V239

lemma apoch_succ_zero {R : Type*} [CommRing R] (a Q : R) (n : ℕ) :
    apoch a Q 0 (n + 1) = (1 - a) * apoch (a * Q) Q 0 n := by
  simp only [apoch, prod_range_succ', zero_add, pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun i _ ↦ by ring

lemma tsum_geom_bound {f : ℕ → ℝ} {C r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (h : ∀ n, |f n| ≤ C * r ^ n) : Summable f ∧ |∑' n, f n| ≤ C / (1 - r) := by
  have hg : Summable (fun n ↦ C * r ^ n) := (summable_geometric_of_lt_one hr0 hr).mul_left C
  have hf : Summable f := Summable.of_norm_bounded hg fun n ↦ by rw [Real.norm_eq_abs]; exact h n
  refine ⟨hf, ?_⟩
  calc |∑' n, f n| ≤ ∑' n, |f n| := by simpa using norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' n, C * r ^ n := Summable.tsum_le_tsum h hf.abs hg
    _ = C / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]; ring

section fine

variable {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
include hq0 hq

omit hq0 hq in
lemma one_le_apoch_neg {c Q : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q) (k n : ℕ) :
    1 ≤ apoch (-c) Q k n :=
  one_le_prod₀ fun i _ ↦ by
    rw [neg_mul, sub_neg_eq_add]; exact le_add_of_nonneg_right (by positivity)

/-- `c_n = (q²; q²)_n/(−q³; q²)_n`. -/
noncomputable def cX (q : ℝ) (n : ℕ) : ℝ := qc (q ^ 2) n / apoch (-(q ^ 3)) (q ^ 2) 0 n

omit hq0 hq in
lemma GA_eq_cX (q Z : ℝ) : GA (q ^ 2) (-(q ^ 3)) Z = ∑' n, cX q n * Z ^ n := rfl

lemma cX_bounds (n : ℕ) : 0 ≤ cX q n ∧ cX q n ≤ 1 := by
  have h0 : 0 ≤ q ^ 2 := sq_nonneg q
  have h1 : q ^ 2 ≤ 1 / 2 := by nlinarith
  have ha := one_le_apoch_neg (pow_nonneg hq0.le 3) h0 0 n
  have hc0 := poch_nonneg' h0 h1 1 n
  have hc1 := poch_le_one' h0 h1 1 n
  refine ⟨div_nonneg hc0 (by linarith), ?_⟩
  rw [cX, div_le_one (by linarith)]
  exact hc1.trans ha

omit hq in
lemma cX_succ (n : ℕ) :
    cX q (n + 1) * (1 + q * (q ^ 2) ^ (n + 1)) = cX q n * (1 - (q ^ 2) ^ (n + 1)) := by
  have ha := one_le_apoch_neg (pow_nonneg hq0.le 3) (sq_nonneg q) 0 n
  have hb : 0 < 1 + q * (q ^ 2) ^ (n + 1) := by positivity
  have e : apoch (-(q ^ 3)) (q ^ 2) 0 (n + 1) =
      apoch (-(q ^ 3)) (q ^ 2) 0 n * (1 + q * (q ^ 2) ^ (n + 1)) := by
    rw [apoch, prod_range_succ, ← apoch]; congr 1; ring
  rw [cX, cX, qc_succ, e]
  field_simp

omit hq0 hq in
lemma cX_zero : cX q 0 = 1 := by simp [cX, qc, poch, apoch]

lemma abs_cX_mul_le {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) (n : ℕ) :
    |cX q n * Z ^ n| ≤ 1 * (1 / 2) ^ n := by
  obtain ⟨h0, h1⟩ := cX_bounds hq0 hq n
  rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (pow_nonneg hZ0 n), one_mul]
  calc cX q n * Z ^ n ≤ 1 * Z ^ n := by gcongr
    _ ≤ (1 / 2) ^ n := by rw [one_mul]; gcongr

lemma GA_bound {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) :
    Summable (fun n ↦ cX q n * Z ^ n) ∧ |GA (q ^ 2) (-(q ^ 3)) Z| ≤ 2 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (abs_cX_mul_le hq0 hq hZ0 hZ)
  refine ⟨h.1, ?_⟩
  rw [GA_eq_cX]; linarith [h.2]

/-- The functional equation of `G_{−q³}(Z; q²)`. -/
lemma GA_func_fine {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) :
    (1 - Z) * GA (q ^ 2) (-(q ^ 3)) Z =
      (1 + q) - (q + q ^ 2 * Z) * GA (q ^ 2) (-(q ^ 3)) (q ^ 2 * Z) := by
  have hQZ0 : 0 ≤ q ^ 2 * Z := by positivity
  have hQZ : q ^ 2 * Z ≤ 1 / 2 := by nlinarith
  have s1 := (GA_bound hq0 hq hZ0 hZ).1
  have s2 := (GA_bound hq0 hq hQZ0 hQZ).1
  set v : ℕ → ℝ := fun n ↦ cX q n * Z ^ n + q * (cX q n * (q ^ 2 * Z) ^ n)
  have hv : Summable v := s1.add (s2.mul_left q)
  have e1 : ∑' n, v n = GA (q ^ 2) (-(q ^ 3)) Z + q * GA (q ^ 2) (-(q ^ 3)) (q ^ 2 * Z) := by
    rw [GA_eq_cX, GA_eq_cX, ← tsum_mul_left, ← s1.tsum_add (s2.mul_left q)]
  have hsucc : ∀ n, v (n + 1) = Z * (cX q n * Z ^ n - q ^ 2 * (cX q n * (q ^ 2 * Z) ^ n)) := by
    intro n
    have h := cX_succ hq0 n
    simp only [v]
    linear_combination (Z ^ (n + 1)) * h
  have e2 : ∑' n, v (n + 1) =
      Z * (GA (q ^ 2) (-(q ^ 3)) Z - q ^ 2 * GA (q ^ 2) (-(q ^ 3)) (q ^ 2 * Z)) := by
    simp_rw [hsucc]
    rw [tsum_mul_left, s1.tsum_sub (s2.mul_left _), tsum_mul_left, GA_eq_cX, GA_eq_cX]
  have e3 := hv.tsum_eq_zero_add
  have hv0 : v 0 = 1 + q := by simp [v, cX_zero]
  rw [e1, hv0, e2] at e3
  linear_combination e3

/-- The terms of `K(Z) = Σ (−qZ; q²)_n (−q)ⁿ/(q²Z; q²)_n`. -/
noncomputable def tK (q Z : ℝ) (n : ℕ) : ℝ :=
  apoch (-(q * Z)) (q ^ 2) 0 n * (-q) ^ n / apoch (q ^ 2 * Z) (q ^ 2) 0 n

/-- `K(Z)`. -/
noncomputable def KF (q Z : ℝ) : ℝ := ∑' n, tK q Z n

lemma den_ge {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) (n : ℕ) :
    (7 / 8) ^ n ≤ apoch (q ^ 2 * Z) (q ^ 2) 0 n := by
  have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith
  rw [show ((7 : ℝ) / 8) ^ n = ∏ _i ∈ range n, (7 / 8 : ℝ) by rw [prod_const, card_range], apoch]
  refine prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ ?_
  have : (q ^ 2) ^ (0 + i) ≤ 1 := pow_le_one₀ (sq_nonneg q) (by linarith)
  have h1 : q ^ 2 * Z ≤ 1 / 8 := by nlinarith
  have h2 : q ^ 2 * Z * (q ^ 2) ^ (0 + i) ≤ q ^ 2 * Z :=
    mul_le_of_le_one_right (by positivity) this
  linarith

lemma num_le {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) (n : ℕ) :
    apoch (-(q * Z)) (q ^ 2) 0 n ≤ (5 / 4) ^ n := by
  rw [show ((5 : ℝ) / 4) ^ n = ∏ _i ∈ range n, (5 / 4 : ℝ) by rw [prod_const, card_range], apoch]
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · rw [neg_mul, sub_neg_eq_add]; positivity
  · have : (q ^ 2) ^ (0 + i) ≤ 1 := pow_le_one₀ (sq_nonneg q) (by nlinarith)
    have : 0 ≤ (q ^ 2) ^ (0 + i) := pow_nonneg (sq_nonneg q) _
    rw [neg_mul, sub_neg_eq_add]
    nlinarith [mul_nonneg hq0.le hZ0]

lemma abs_tK_le {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) (n : ℕ) :
    |tK q Z n| ≤ 1 * (5 / 7) ^ n := by
  have hd := den_ge hq0 hq hZ0 hZ n
  have hdp : 0 < apoch (q ^ 2 * Z) (q ^ 2) 0 n := lt_of_lt_of_le (by positivity) hd
  have hn0 := one_le_apoch_neg (mul_nonneg hq0.le hZ0) (sq_nonneg q) 0 n
  have hn := num_le hq0 hq hZ0 hZ n
  rw [tK, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hq0, abs_of_pos hdp,
    abs_of_pos (by linarith), one_mul, div_le_iff₀ hdp]
  calc apoch (-(q * Z)) (q ^ 2) 0 n * q ^ n ≤ (5 / 4) ^ n * q ^ n := by gcongr
    _ = (5 / 4 * q) ^ n := by rw [mul_pow]
    _ ≤ (5 / 8) ^ n := by gcongr; linarith
    _ = (5 / 7) ^ n * (7 / 8) ^ n := by rw [← mul_pow]; norm_num
    _ ≤ (5 / 7) ^ n * apoch (q ^ 2 * Z) (q ^ 2) 0 n := by gcongr

lemma KF_bound {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) :
    Summable (tK q Z) ∧ |KF q Z| ≤ 7 / 2 := by
  have h := tsum_geom_bound (by norm_num) (by norm_num) (abs_tK_le hq0 hq hZ0 hZ)
  refine ⟨h.1, ?_⟩
  rw [KF]; linarith [h.2]

lemma tK_succ {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) (n : ℕ) :
    tK q Z (n + 1) = -q * (1 + q * Z) / (1 - q ^ 2 * Z) * tK q (q ^ 2 * Z) n := by
  have hQZ0 : 0 ≤ q ^ 2 * Z := by positivity
  have hQZ : q ^ 2 * Z ≤ 1 / 2 := by nlinarith
  have hd := den_ge hq0 hq hQZ0 hQZ n
  have hdp : 0 < apoch (q ^ 2 * (q ^ 2 * Z)) (q ^ 2) 0 n := lt_of_lt_of_le (by positivity) hd
  have h1 : 0 < 1 - q ^ 2 * Z := by nlinarith
  rw [tK, tK, apoch_succ_zero, apoch_succ_zero, show -(q * Z) * q ^ 2 = -(q * (q ^ 2 * Z)) by ring,
    show q ^ 2 * Z * q ^ 2 = q ^ 2 * (q ^ 2 * Z) by ring]
  field_simp
  ring

lemma KF_func {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) :
    KF q Z = 1 - q * (1 + q * Z) / (1 - q ^ 2 * Z) * KF q (q ^ 2 * Z) := by
  have hQZ0 : 0 ≤ q ^ 2 * Z := by positivity
  have hQZ : q ^ 2 * Z ≤ 1 / 2 := by nlinarith
  have s1 := (KF_bound hq0 hq hZ0 hZ).1
  have s2 := (KF_bound hq0 hq hQZ0 hQZ).1
  rw [KF, s1.tsum_eq_zero_add]
  simp_rw [tK_succ hq0 hq hZ0 hZ]
  rw [tsum_mul_left, ← KF]
  have : tK q Z 0 = 1 := by simp [tK, apoch]
  rw [this]; ring

/-- The right-hand side `(1 + q) K(Z)/(1 − Z)` of Fine's transformation. -/
noncomputable def HF (q Z : ℝ) : ℝ := (1 + q) * KF q Z / (1 - Z)

lemma HF_func {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) :
    (1 - Z) * HF q Z = (1 + q) - (q + q ^ 2 * Z) * HF q (q ^ 2 * Z) := by
  have h1 : 0 < 1 - q ^ 2 * Z := by nlinarith
  have h2 : 0 < 1 - Z := by linarith
  have e := KF_func hq0 hq hZ0 hZ
  rw [HF, HF, e]
  field_simp

lemma HF_bound {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) : |HF q Z| ≤ 21 / 2 := by
  have hK := (KF_bound hq0 hq hZ0 hZ).2
  have h2 : 0 < 1 - Z := by linarith
  rw [HF, abs_div, abs_mul, abs_of_pos h2, abs_of_pos (by linarith), div_le_iff₀ h2]
  have : 0 ≤ |KF q Z| := abs_nonneg _
  nlinarith

/-- **Fine's transformation** at `Z = q`: `G_{−q³}(q; q²) = (1 + q) K(q)/(1 − q)`. -/
lemma GA_eq_HF : GA (q ^ 2) (-(q ^ 3)) q = HF q q := by
  set D : ℝ → ℝ := fun Z ↦ GA (q ^ 2) (-(q ^ 3)) Z - HF q Z
  set Zn : ℕ → ℝ := fun n ↦ q * (q ^ 2) ^ n
  have hZn0 : ∀ n, 0 ≤ Zn n := fun n ↦ by positivity
  have hZnq : ∀ n, Zn n ≤ q := fun n ↦ by
    simp only [Zn]
    have : (q ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg q) (by nlinarith)
    nlinarith
  have hZn : ∀ n, Zn n ≤ 1 / 2 := fun n ↦ (hZnq n).trans hq
  have hsucc : ∀ n, Zn (n + 1) = q ^ 2 * Zn n := fun n ↦ by simp only [Zn]; ring
  have hD : ∀ n, (1 - Zn n) * D (Zn n) = -((q + q ^ 2 * Zn n) * D (Zn (n + 1))) := by
    intro n
    have h1 := GA_func_fine hq0 hq (hZn0 n) (hZn n)
    have h2 := HF_func hq0 hq (hZn0 n) (hZn n)
    simp only [D]
    rw [hsucc]
    linear_combination h1 - h2
  have hB : ∀ n, |D (Zn n)| ≤ 25 / 2 := fun n ↦ by
    have h1 := (GA_bound hq0 hq (hZn0 n) (hZn n)).2
    have h2 := HF_bound hq0 hq (hZn0 n) (hZn n)
    simp only [D]
    calc _ ≤ |GA (q ^ 2) (-(q ^ 3)) (Zn n)| + |HF q (Zn n)| := abs_sub _ _
      _ ≤ 25 / 2 := by linarith
  have hstep : ∀ n, 1 ≤ n → |D (Zn n)| ≤ 17 / 28 * |D (Zn (n + 1))| := by
    intro n hn
    have hsmall : Zn n ≤ 1 / 8 := by
      simp only [Zn]
      have h1 : (q ^ 2) ^ n ≤ q ^ 2 := pow_le_of_le_one (sq_nonneg q) (by nlinarith) (by omega)
      have h2 : q * (q ^ 2) ^ n ≤ q * q ^ 2 := mul_le_mul_of_nonneg_left h1 hq0.le
      have h3 : q * q ^ 2 ≤ 1 / 2 * (1 / 2) ^ 2 := by gcongr
      linarith
    have h := congrArg abs (hD n)
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by linarith [hZn n]),
      abs_of_pos (add_pos_of_pos_of_nonneg hq0 (mul_nonneg (sq_nonneg q) (hZn0 n)))] at h
    have ha := abs_nonneg (D (Zn n))
    have hb := abs_nonneg (D (Zn (n + 1)))
    have : q + q ^ 2 * Zn n ≤ 17 / 32 := by nlinarith [hZn0 n]
    nlinarith
  have hall : ∀ k n, 1 ≤ n → |D (Zn n)| ≤ (17 / 28) ^ k * (25 / 2) := by
    intro k
    induction k with
    | zero => intro n _; simpa using hB n
    | succ k ih =>
      intro n hn
      calc |D (Zn n)| ≤ 17 / 28 * |D (Zn (n + 1))| := hstep n hn
        _ ≤ 17 / 28 * ((17 / 28) ^ k * (25 / 2)) := by gcongr; exact ih _ (by omega)
        _ = _ := by ring
  have hlim : Tendsto (fun k : ℕ ↦ (17 / 28 : ℝ) ^ k * (25 / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 17 / 28)
      (by norm_num)).mul_const (25 / 2 : ℝ)
  have h1 : D (Zn 1) = 0 := by
    have : |D (Zn 1)| ≤ 0 := ge_of_tendsto' hlim fun k ↦ hall k 1 le_rfl
    exact abs_nonpos_iff.1 this
  have h0 := hD 0
  rw [h1, mul_zero, neg_zero] at h0
  have hZ0 : Zn 0 = q := by simp [Zn]
  rw [hZ0] at h0
  have : D q = 0 := (mul_eq_zero.1 h0).resolve_left (by linarith)
  simpa [D, sub_eq_zero] using this

/-- Step 1 of v239 Theorem 254 for `W₂`: `W₂(q) = −2q/(1 + q) · G_{−q³}(q; q²)` for
`0 < q ≤ 1/2`. v239 uses Heine's second transformation; here Fine's transformation
`G_{−q³}(q; q²) = (1 + q)/(1 − q) · Σ (−q²; q²)_n (−q)ⁿ/(q³; q²)_n` is proved by a first-order
functional-equation argument (`GA_eq_HF`). -/
theorem W2s_eq : W2s q = -2 * q / (1 + q) * GA (q ^ 2) (-(q ^ 3)) q := by
  have h1 : 0 < 1 - q := by linarith
  have hterm : ∀ n, apoch (-1) (q ^ 2) 0 (n + 1) * (-q) ^ (n + 1) / apoch q (q ^ 2) 0 (n + 1) =
      -2 * q / (1 - q) * tK q q n := by
    intro n
    have hd := den_ge hq0 hq hq0.le hq n
    have hdp : 0 < apoch (q ^ 2 * q) (q ^ 2) 0 n := lt_of_lt_of_le (by positivity) hd
    rw [apoch_succ_zero, apoch_succ_zero, tK, show (-1 : ℝ) * q ^ 2 = -(q * q) by ring,
      show q * q ^ 2 = q ^ 2 * q by ring]
    field_simp
    ring
  rw [W2s, tsum_congr hterm, tsum_mul_left, ← KF, GA_eq_HF hq0 hq, HF]
  field_simp

/-- Step 1 of v239 Theorem 254 for `L`: `L(q) = q/(1 + q²) · G_{−q⁴}(q; q²)` for `0 < q ≤ 1/2`
(the shift `n = m + 1`). -/
theorem Ls_eq : Ls q = q / (1 + q ^ 2) * GA (q ^ 2) (-(q ^ 4)) q := by
  have hterm : ∀ n, qc (q ^ 2) n * q ^ (n + 1) / apoch (-(q ^ 2)) (q ^ 2) 0 (n + 1) =
      q / (1 + q ^ 2) * (qc (q ^ 2) n / apoch (-(q ^ 4)) (q ^ 2) 0 n * q ^ n) := by
    intro n
    have ha := one_le_apoch_neg (pow_nonneg hq0.le 4) (sq_nonneg q) 0 n
    rw [apoch_succ_zero, show -(q ^ 2) * q ^ 2 = -(q ^ 4) by ring]
    have : (0 : ℝ) < apoch (-(q ^ 4)) (q ^ 2) 0 n := by linarith
    simp only [div_eq_mul_inv, mul_inv, pow_succ]
    ring
  rw [Ls, tsum_congr hterm, tsum_mul_left]
  rfl

end fine

end MockTheta.V239
