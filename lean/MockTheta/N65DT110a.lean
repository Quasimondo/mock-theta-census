module

public import MockTheta.N60GT110
public import QSeries.Analytic.CircleTsumBound
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v102 Theorem 110 (b): the functional `L` on a circle and the two displayed formulas

`L[g] = Σ_{a,B≥1} Q^{aB}g_{a+B−1} − Σ_{a,B≤0} Q^{aB}g_{a+B−1}` (v102 §0 item 2) is taken with the
Laurent coefficients of `g` on the circle `|t| = r`, `|Q| < r < 1`:
`g_s = (1/2πi)∮_{|t|=r} g(t)t^{−s−1}dt` (`n65d_coef`, `n65d_L`). For `g` holomorphic on the
annulus `|Q| < |t| < 1` these are the coefficients of its Laurent series, so this is the `L` of the
text; it is defined for every `g` continuous on the circle.

* Lemma P81 in this form (`n65d_P81`): `L[g] = −(Q)∞²(1/2πi)∮_{|t|=r} θ(t²)/θ(t)²·g(t)dt` for every
  `g` continuous on the circle (Kronecker's formula at `x = y = t`, `n60g_kronecker`, and
  termwise integration, `QSeries.Analytic.hasSum_circleIntegral_of_bound`).
* Lemma P80 in the form of §0 (`n65d_P80`): `u_k = ½Q^{−k}(Q)∞·L[tᵏ/(t; Q)∞]`, from P81 and
  Theorem 110 (a) (`n60g_integral`).
* The two displayed formulas of Theorem 110 (b) (`n65d_b1`, `n65d_b2`): `u_{j−c}` and
  `u_{j−c−1}` as contour integrals of `Φ_{j−c}`, `Φ_{j−c−1}`, and the finite `q`-binomial theorem
  (`qPochhammer_eq_sum_qChoose`) under the integral.
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic QSeries.AppellLerch
open MockTheta.N60
open scoped Real

noncomputable section

namespace MockTheta.N65

variable {q : ℂ}

/-! ### The functional `L` -/

/-- The Laurent coefficient on `|t| = r`: `g_s = (1/2πi)∮ g(t)t^{−s−1}dt`. -/
def n65d_coef (r : ℝ) (g : ℂ → ℂ) (s : ℤ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ t in C(0, r), g t * t ^ (-s - 1)

/-- `L[g] = Σ_{a,B≥1} Q^{aB}g_{a+B−1} − Σ_{a,B≤0} Q^{aB}g_{a+B−1}` (`a, B ≥ 1` written
`a + 1, B + 1`, `a, B ≤ 0` written `−a, −B`), with the coefficients on `|t| = r`. -/
def n65d_L (q : ℂ) (r : ℝ) (g : ℂ → ℂ) : ℂ :=
  (∑' p : ℕ × ℕ, q ^ ((p.1 + 1) * (p.2 + 1)) * n65d_coef r g ((p.1 : ℤ) + p.2 + 1)) -
    ∑' p : ℕ × ℕ, q ^ (p.1 * p.2) * n65d_coef r g (-(p.1 : ℤ) - p.2 - 1)

/-- The Kronecker quotient `θ(t²)/θ(t)²`. -/
def n65d_kq (q t : ℂ) : ℂ := n60g_th q (t ^ 2) / n60g_th q t ^ 2

lemma n65d_qinf_ne (hq : ‖q‖ < 1) : qPochhammerInf q q ≠ 0 :=
  qPochhammerInf_ne_zero q hq fun i h ↦ by
    have h1 : ‖q * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖q‖ * ‖q‖ ^ i ≤ ‖q‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ < 1 := by rw [mul_one]; exact hq
    rw [h, norm_one] at h1; exact lt_irrefl _ h1

lemma n65d_tinf_ne (hq : ‖q‖ < 1) {t : ℂ} (ht : ‖t‖ < 1) : qPochhammerInf t q ≠ 0 :=
  qPochhammerInf_ne_zero t hq fun i h ↦ by
    have h1 : ‖t * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ * ‖q‖ ^ i ≤ ‖t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ < 1 := by rw [mul_one]; exact ht
    rw [h, norm_one] at h1; exact lt_irrefl _ h1

lemma n65d_norm_g1 {r : ℝ} {t : ℂ} (ht : ‖t‖ = r) (hr : 0 ≤ r) (p : ℕ × ℕ) :
    ‖n60g_g1 q t p‖ = ‖n60g_g1 q (r : ℂ) p‖ := by
  simp [n60g_g1, norm_pow, ht, Complex.norm_real, Real.norm_of_nonneg hr]

lemma n65d_norm_g2 {r : ℝ} {t : ℂ} (ht : ‖t‖ = r) (hr : 0 ≤ r) (p : ℕ × ℕ) :
    ‖n60g_g2 q t p‖ = ‖n60g_g2 q (r : ℂ) p‖ := by
  simp [n60g_g2, norm_pow, norm_inv, ht, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Lemma P81** (v102), for every `g` continuous on `|t| = r`, `|Q| < r < 1`:
`L[g] = −(Q)∞²·(1/2πi)∮_{|t|=r} θ(t²)/θ(t)²·g(t) dt`. -/
theorem n65d_P81 (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere 0 r)) :
    n65d_L q r g = -qPochhammerInf q q ^ 2 * ((2 * π * I)⁻¹ *
      ∮ t in C(0, r), n65d_kq q t * g t) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hqn := norm_pos_iff.mpr hq0
  have hr0 : 0 < r := hqn.trans hqr
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hsph : ∀ t ∈ sphere (0 : ℂ) r, ‖t‖ = r := fun t ht ↦ by simpa using ht
  have hne : ∀ t ∈ sphere (0 : ℂ) r, t ≠ 0 := fun t ht h0 ↦ by
    have := hsph t ht; rw [h0, norm_zero] at this; linarith
  obtain ⟨Mg, hMg⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hg
  set f : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℂ → ℂ := Sum.elim (fun p t ↦ g t * n60g_g2 q t p)
    (fun p t ↦ (-1) * (g t * n60g_g1 q t p)) with hf
  set M : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ := Sum.elim (fun p ↦ Mg * ‖n60g_g2 q (r : ℂ) p‖)
    (fun p ↦ Mg * ‖n60g_g1 q (r : ℂ) p‖)
  have hcont : ∀ i, ContinuousOn (f i) (sphere 0 r) := by
    rintro (p | p)
    · refine hg.mul (continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow _) ?_))
      exact fun t ht ↦ pow_ne_zero _ (hne t ht)
    · exact continuousOn_const.mul (hg.mul (continuousOn_const.mul (continuousOn_pow _)))
  have hM : ∀ i, ∀ z ∈ sphere (0 : ℂ) r, ‖f i z‖ ≤ M i := by
    rintro (p | p) z hz
    · simp only [hf, M, Sum.elim_inl, norm_mul]
      rw [n65d_norm_g2 (hsph z hz) hr0.le]
      exact mul_le_mul_of_nonneg_right (hMg z hz) (norm_nonneg _)
    · simp only [hf, M, Sum.elim_inr, norm_mul, norm_neg, norm_one, one_mul]
      rw [n65d_norm_g1 (hsph z hz) hr0.le]
      exact mul_le_mul_of_nonneg_right (hMg z hz) (norm_nonneg _)
  have hs : Summable M := by
    refine Summable.sum M ?_ ?_
    · exact (n60g_summable_g2 hq0 hq (by rw [hnr]; exact hqr)).mul_left Mg
    · exact (n60g_summable_g1 hq (by rw [hnr]; exact hr)).mul_left Mg
  set F : ℂ → ℂ := fun t ↦ -qPochhammerInf q q ^ 2 * (n65d_kq q t * g t)
  have hF : ∀ z ∈ sphere (0 : ℂ) r, HasSum (fun i ↦ f i z) (F z) := by
    intro z hz
    have hz1 := hsph z hz
    have h1 := ((n60g_summable_g1 hq (by rw [hz1]; exact hr)).of_norm.hasSum.mul_left
      (g z)).mul_left (-1)
    have h2 := (n60g_summable_g2 hq0 hq (by rw [hz1]; exact hqr)).of_norm.hasSum.mul_left (g z)
    have h := HasSum.sum (f := fun i ↦ f i z) h2 h1
    convert h using 1
    have hK := n60g_kronecker hq0 (t := z) (by rw [hz1]; exact hqr) (by rw [hz1]; exact hr)
    have hQ := n65d_qinf_ne hq
    simp only [F, n65d_kq, n60g_jTheta] at hK ⊢
    have hth : n60g_th q z ≠ 0 := by
      intro h0
      have : jTheta q z = 0 := by rw [n60g_jTheta, h0, zero_mul]
      have hj := jTheta_ne_zero hq0 hq (hne z hz)
        (ne_zpow_of_norm_lt hq0 (by rw [hz1]; exact hqr) (by rw [hz1]; exact hr))
      exact hj this
    rw [show z * z = z ^ 2 by ring] at hK
    rw [show g z * ∑' b, n60g_g2 q z b + -1 * (g z * ∑' b, n60g_g1 q z b) =
      -(g z * ((∑' b, n60g_g1 q z b) - ∑' b, n60g_g2 q z b)) by ring, hK]
    field_simp
  have hI := hasSum_circleIntegral_of_bound hr0.le hcont hM hs hF
  have hs1 := (hI.summable.comp_injective Sum.inl_injective).hasSum
  have hs2 := (hI.summable.comp_injective Sum.inr_injective).hasSum
  have hT := hI.unique (HasSum.sum hs1 hs2)
  have hci : ∀ c : ℂ, (2 * π * I)⁻¹ * (2 * π * I * c) = c := fun c ↦ by
    have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    field_simp
  have e1 : ∀ p : ℕ × ℕ, q ^ ((p.1 + 1) * (p.2 + 1)) * n65d_coef r g ((p.1 : ℤ) + p.2 + 1) =
      (2 * π * I)⁻¹ * ((fun i ↦ ∮ z in C(0, r), f i z) ∘ Sum.inl) p := by
    intro p
    simp only [n65d_coef, Function.comp, hf, Sum.elim_inl, n60g_g2]
    rw [mul_left_comm, ← circleIntegral.integral_const_mul]
    congr 1
    refine circleIntegral.integral_congr hr0.le fun t _ ↦ ?_
    rw [show -((p.1 : ℤ) + p.2 + 1) - 1 = -((p.1 + p.2 + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    ring
  have e2 : ∀ p : ℕ × ℕ, q ^ (p.1 * p.2) * n65d_coef r g (-(p.1 : ℤ) - p.2 - 1) =
      -((2 * π * I)⁻¹ * ((fun i ↦ ∮ z in C(0, r), f i z) ∘ Sum.inr) p) := by
    intro p
    simp only [n65d_coef, Function.comp, hf, Sum.elim_inr, n60g_g1]
    rw [circleIntegral.integral_const_mul (-1 : ℂ), neg_one_mul, mul_neg, neg_neg,
      mul_left_comm, ← circleIntegral.integral_const_mul (q ^ (p.1 * p.2))]
    congr 1
    refine circleIntegral.integral_congr hr0.le fun t _ ↦ ?_
    rw [show -(-(p.1 : ℤ) - p.2 - 1) - 1 = ((p.1 + p.2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    ring
  rw [n65d_L, tsum_congr e1, tsum_congr e2, tsum_mul_left, tsum_neg, tsum_mul_left,
    sub_neg_eq_add, ← mul_add, ← hT]
  simp only [F]
  rw [circleIntegral.integral_const_mul]
  ring

/-! ### Lemma P80 in the form of §0 -/

lemma n65d_cont_tpow (hq : ‖q‖ < 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (k : ℤ) :
    ContinuousOn (fun t ↦ t ^ k / qPochhammerInf t q) (sphere 0 r) := by
  intro t ht
  have htr : ‖t‖ = r := by simpa using ht
  have h0 : t ≠ 0 := fun h ↦ by rw [h, norm_zero] at htr; linarith
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.div (continuousAt_zpow₀ _ _ (Or.inl h0))
    (differentiable_qPochhammerInf hq).continuous.continuousAt
    (n65d_tinf_ne hq (by rw [htr]; exact hr))

/-- `θ(t²)/θ(t)²·tᵏ/(t; Q)∞ = −2Qᵏ/(Q)∞³·Φ_k(t)`. -/
lemma n65d_kq_mul_eq (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) (t : ℂ) :
    n65d_kq q t * (t ^ k / qPochhammerInf t q) =
      -2 * q ^ k / qPochhammerInf q q ^ 3 * n60g_Phi q k t := by
  have hQ := n65d_qinf_ne hq
  have hqk : q ^ k ≠ 0 := zpow_ne_zero _ hq0
  simp only [n65d_kq, n60g_Phi, zpow_neg]
  field_simp

/-- **Lemma P80** (v102) in the form of §0: `u_k = ½Q^{−k}(Q)∞·L[tᵏ/(t; Q)∞]`. -/
theorem n65d_P80 (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (k : ℤ) :
    n60g_u q k = 1 / 2 * q ^ (-k) * qPochhammerInf q q *
      n65d_L q r (fun t ↦ t ^ k / qPochhammerInf t q) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  have hQ := n65d_qinf_ne hq
  have hqk : q ^ k ≠ 0 := zpow_ne_zero _ hq0
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [n65d_P81 hq0 hqr hr (n65d_cont_tpow hq hr0 hr k)]
  simp only [n65d_kq_mul_eq hq hq0 k]
  rw [circleIntegral.integral_const_mul, n60g_integral hq0 hqr hr, zpow_neg]
  field_simp

/-! ### The two displayed formulas of (b) -/

/-- A finite combination of the `Φ_{j−d}`:
`Σ_j β_jΦ_{j−d}(t) = −½(Q)∞³θ(t²)/θ(t)²·(t^{−d}/(t; Q)∞)·Σ_j β_jQ^{d−j}tʲ`. -/
lemma n65d_sum_Phi (hq0 : q ≠ 0) (d : ℤ) (β : ℕ → ℂ) (S : Finset ℕ) (t : ℂ) (ht : t ≠ 0) :
    ∑ j ∈ S, β j * n60g_Phi q ((j : ℤ) - d) t =
      -(1 / 2) * qPochhammerInf q q ^ 3 * n65d_kq q t *
        (t ^ (-d) / qPochhammerInf t q * ∑ j ∈ S, β j * q ^ (d - j) * t ^ j) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [n60g_Phi, n65d_kq]
  have hd : t ^ d ≠ 0 := zpow_ne_zero _ ht
  rw [zpow_sub₀ ht, zpow_natCast, neg_sub, zpow_neg]
  field_simp

lemma n65d_circle_sum {r : ℝ} (hr : 0 ≤ r) (S : Finset ℕ) (f : ℕ → ℂ → ℂ)
    (hf : ∀ j ∈ S, ContinuousOn (f j) (sphere 0 r)) :
    (∮ t in C(0, r), ∑ j ∈ S, f j t) = ∑ j ∈ S, ∮ t in C(0, r), f j t := by
  induction S using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [circleIntegral.integral_add ((hf a (mem_insert_self a S)).circleIntegrable hr)
      ((continuousOn_finsetSum _ fun j hj ↦ hf j (mem_insert_of_mem hj)).circleIntegrable hr),
      ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

lemma n65d_cont_Phi (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (j : ℤ) :
    ContinuousOn (n60g_Phi q j) (sphere 0 r) := fun t ht ↦ by
  have hqn := norm_pos_iff.mpr hq0
  have htr : ‖t‖ = r := by simpa using ht
  have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [htr]; exact hqn.trans hqr)
  exact (n60g_differentiableAt hq0 (hqr.trans hr) j ht0
    (ne_zpow_of_norm_lt hq0 (by rw [htr]; exact hqr) (by rw [htr]; exact hr))).continuousAt
    |>.continuousWithinAt

/-- A combination of the `u_{j−d}` is the integral of the combination of the `Φ_{j−d}`. -/
lemma n65d_sum_u (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (d : ℤ) (β : ℕ → ℂ)
    (S : Finset ℕ) :
    ∑ j ∈ S, β j * n60g_u q ((j : ℤ) - d) =
      (2 * π * I)⁻¹ * ∮ t in C(0, r), ∑ j ∈ S, β j * n60g_Phi q ((j : ℤ) - d) t := by
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr.le
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [n65d_circle_sum hr0 S (fun j t ↦ β j * n60g_Phi q ((j : ℤ) - d) t)
    fun j _ ↦ continuousOn_const.mul (n65d_cont_Phi hq0 hqr hr _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circleIntegral.integral_const_mul, n60g_integral hq0 hqr hr]
  field_simp

/-- The finite `q`-binomial theorem: `Σ_{j≤c} (−1)ʲ[c; j]Q^{j(j−1)/2}xʲ = (x; Q)_c`. -/
lemma n65d_qbinom (x : ℂ) (c : ℕ) :
    ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j * q ^ j.choose 2 * x ^ j =
      qPochhammer x q c := by
  rw [qPochhammer_eq_sum_qChoose]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow]; ring

lemma n65d_on_sphere {r : ℝ} (hqr : ‖q‖ < r) (hq0 : q ≠ 0) {t : ℂ}
    (ht : t ∈ sphere (0 : ℂ) r) : ‖t‖ = r ∧ t ≠ 0 := by
  have htr : ‖t‖ = r := by simpa using ht
  refine ⟨htr, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at htr
  have := norm_pos_iff.mpr hq0
  linarith

/-- `(tQ^{−m}; Q)_c/(t; Q)∞ = (tQ^{−m}; Q)_m/(tQ^{c−m}; Q)∞` for `c ≥ m`, `|t| < 1`. -/
lemma n65d_poch_cancel (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {t : ℂ} (ht : ‖t‖ < 1) {c m : ℕ}
    (hmc : m ≤ c) :
    qPochhammer (t * q ^ (-(m : ℤ))) q c / qPochhammerInf t q =
      qPochhammer (t * q ^ (-(m : ℤ))) q m / qPochhammerInf (t * q ^ ((c : ℤ) - m)) q := by
  have hT := n65d_tinf_ne hq ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmc
  have h1 := qPochhammerInf_eq_qPochhammer_mul t hq k
  have e1 : t * q ^ ((m + k : ℕ) - (m : ℤ)) = t * q ^ k := by
    rw [show ((m + k : ℕ) : ℤ) - m = (k : ℤ) by push_cast; ring, zpow_natCast]
  have e2 : qPochhammer (t * q ^ (-(m : ℤ))) q (m + k) =
      qPochhammer (t * q ^ (-(m : ℤ))) q m * qPochhammer t q k := by
    rw [qPochhammer_add']
    congr 2
    rw [mul_assoc, ← zpow_natCast q m, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
  have hk : qPochhammer t q k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact hT h1
  have hI : qPochhammerInf (t * q ^ k) q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact hT h1
  rw [e1, e2, h1]
  field_simp

/-- **Theorem 110 (b)**, first displayed formula: for `c ≥ m ≥ 0`,
`(1/(Q)_c)Σ_{j≤c}(−1)ʲ[c; j]Q^{j(j−1)/2+(1−m)j}u_{j−c} =
½(Q)∞(Q^c/(Q)_c)·L[t^{−c}(tQ^{−m}; Q)_m/(tQ^{c−m}; Q)∞]`. -/
theorem n65d_b1 (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) {c m : ℕ} (hmc : m ≤ c) :
    (qPochhammer q q c)⁻¹ * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
        q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j) * n60g_u q ((j : ℤ) - c) =
      1 / 2 * qPochhammerInf q q * (q ^ c / qPochhammer q q c) *
        n65d_L q r (fun t ↦ t ^ (-(c : ℤ)) * qPochhammer (t * q ^ (-(m : ℤ))) q m /
          qPochhammerInf (t * q ^ ((c : ℤ) - m)) q) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  set g : ℂ → ℂ := fun t ↦ t ^ (-(c : ℤ)) * qPochhammer (t * q ^ (-(m : ℤ))) q m /
    qPochhammerInf (t * q ^ ((c : ℤ) - m)) q
  have hgeq : ∀ t ∈ sphere (0 : ℂ) r, g t =
      t ^ (-(c : ℤ)) / qPochhammerInf t q * qPochhammer (t * q ^ (-(m : ℤ))) q c := by
    intro t ht
    obtain ⟨htr, ht0⟩ := n65d_on_sphere hqr hq0 ht
    have := n65d_poch_cancel hq hq0 (t := t) (by rw [htr]; exact hr) hmc
    simp only [g]
    rw [mul_div_assoc, ← this]
    ring
  have hg : ContinuousOn g (sphere 0 r) := by
    refine ContinuousOn.congr ?_ hgeq
    refine ((n65d_cont_tpow hq hr0 hr _).mul ?_)
    exact (Continuous.continuousOn (by unfold qPochhammer; fun_prop :
      Continuous fun t : ℂ ↦ qPochhammer (t * q ^ (-(m : ℤ))) q c))
  rw [n65d_P81 hq0 hqr hr hg, Finset.mul_sum]
  simp only [← mul_assoc _ _ (n60g_u q _)]
  rw [n65d_sum_u hq0 hqr hr]
  have hint : (∮ t in C(0, r), ∑ j ∈ range (c + 1), (qPochhammer q q c)⁻¹ * ((-1) ^ j *
      qChoose q c j * q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j)) * n60g_Phi q ((j : ℤ) - c) t) =
      ∮ t in C(0, r), (-(1 / 2) * qPochhammerInf q q ^ 3 * (q ^ c / qPochhammer q q c)) *
        (n65d_kq q t * g t) := by
    refine circleIntegral.integral_congr hr0.le fun t ht ↦ ?_
    obtain ⟨_, ht0⟩ := n65d_on_sphere hqr hq0 ht
    show _ = _
    rw [n65d_sum_Phi hq0 _ _ _ t ht0, hgeq t ht]
    have hs : ∑ j ∈ range (c + 1), (qPochhammer q q c)⁻¹ * ((-1) ^ j * qChoose q c j *
        q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j)) * q ^ ((c : ℤ) - j) * t ^ j =
        (qPochhammer q q c)⁻¹ * q ^ c * qPochhammer (t * q ^ (-(m : ℤ))) q c := by
      rw [← n65d_qbinom (t * q ^ (-(m : ℤ))) c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have e : q ^ ((1 - (m : ℤ)) * j) * q ^ ((c : ℤ) - j) = q ^ c * (q ^ (-(m : ℤ))) ^ j := by
        rw [← zpow_natCast (q ^ (-(m : ℤ))), ← zpow_mul, ← zpow_natCast q c, ← zpow_add₀ hq0,
          ← zpow_add₀ hq0]
        ring_nf
      rw [mul_pow]
      linear_combination ((qPochhammer q q c)⁻¹ * (-1) ^ j * qChoose q c j * q ^ j.choose 2 *
        t ^ j) * e
    rw [hs]
    ring
  rw [hint, circleIntegral.integral_const_mul]
  ring

/-- **Theorem 110 (b)**, second displayed formula (for every `c, m ≥ 0`; the text has
`c ≥ m − 1 ≥ −1`): `(1/(Q)_c)Σ_{j≤c}(−1)ʲ[c; j]Q^{j(j−1)/2+(1−m)j+j−c−1}u_{j−c−1} =
½(Q)∞(1/(Q)_c)·L[t^{−c−1}(tQ^{1−m}; Q)_c/(t; Q)∞]`. -/
theorem n65d_b2 (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (c m : ℕ) :
    (qPochhammer q q c)⁻¹ * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
        q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j + j - c - 1) * n60g_u q ((j : ℤ) - (c + 1)) =
      1 / 2 * qPochhammerInf q q * (qPochhammer q q c)⁻¹ *
        n65d_L q r (fun t ↦ t ^ (-(c : ℤ) - 1) * qPochhammer (t * q ^ (1 - (m : ℤ))) q c /
          qPochhammerInf t q) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  set g : ℂ → ℂ := fun t ↦ t ^ (-(c : ℤ) - 1) * qPochhammer (t * q ^ (1 - (m : ℤ))) q c /
    qPochhammerInf t q
  have hgeq : ∀ t, g t =
      t ^ (-((c : ℤ) + 1)) / qPochhammerInf t q * qPochhammer (t * q ^ (1 - (m : ℤ))) q c := by
    intro t
    simp only [g]
    rw [show -(c : ℤ) - 1 = -((c : ℤ) + 1) by ring]
    ring
  have hg : ContinuousOn g (sphere 0 r) := by
    refine ContinuousOn.congr ?_ fun t _ ↦ hgeq t
    refine ((n65d_cont_tpow hq hr0 hr _).mul ?_)
    exact (Continuous.continuousOn (by unfold qPochhammer; fun_prop :
      Continuous fun t : ℂ ↦ qPochhammer (t * q ^ (1 - (m : ℤ))) q c))
  rw [n65d_P81 hq0 hqr hr hg, Finset.mul_sum]
  simp only [← mul_assoc _ _ (n60g_u q _)]
  rw [n65d_sum_u hq0 hqr hr]
  have hint : (∮ t in C(0, r), ∑ j ∈ range (c + 1), (qPochhammer q q c)⁻¹ * ((-1) ^ j *
      qChoose q c j * q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j + j - c - 1)) *
        n60g_Phi q ((j : ℤ) - (c + 1)) t) =
      ∮ t in C(0, r), (-(1 / 2) * qPochhammerInf q q ^ 3 * (qPochhammer q q c)⁻¹) *
        (n65d_kq q t * g t) := by
    refine circleIntegral.integral_congr hr0.le fun t ht ↦ ?_
    obtain ⟨_, ht0⟩ := n65d_on_sphere hqr hq0 ht
    show _ = _
    rw [n65d_sum_Phi hq0 _ _ _ t ht0, hgeq t]
    have hs : ∑ j ∈ range (c + 1), (qPochhammer q q c)⁻¹ * ((-1) ^ j * qChoose q c j *
        q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j + j - c - 1)) * q ^ ((c : ℤ) + 1 - j) * t ^ j =
        (qPochhammer q q c)⁻¹ * qPochhammer (t * q ^ (1 - (m : ℤ))) q c := by
      rw [← n65d_qbinom (t * q ^ (1 - (m : ℤ))) c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have e : q ^ ((1 - (m : ℤ)) * j + j - c - 1) * q ^ ((c : ℤ) + 1 - j) =
          (q ^ (1 - (m : ℤ))) ^ j := by
        rw [← zpow_natCast (q ^ (1 - (m : ℤ))), ← zpow_mul, ← zpow_add₀ hq0]
        ring_nf
      rw [mul_pow]
      linear_combination ((qPochhammer q q c)⁻¹ * (-1) ^ j * qChoose q c j * q ^ j.choose 2 *
        t ^ j) * e
    rw [hs]
    ring
  rw [hint, circleIntegral.integral_const_mul]
  ring

end MockTheta.N65
