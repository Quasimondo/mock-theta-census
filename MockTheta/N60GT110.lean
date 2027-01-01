module

public import QSeries.AppellLerch.KroneckerSum
public import QSeries.Analytic.CircleLaurentRadius
public import QSeries.Analytic.QPochhammerZeros
public import QSeries.Analytic.EulerExpansion
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-!
# v102 Theorem 110 (a) and the first statement of (b): `u_j` as contour integrals

Notation of v102 over `ℂ`: `0 < |Q| < 1`, `θ(x) = (x; Q)∞(Q/x; Q)∞` (`n60g_th`; so
`j(x; Q) = θ(x)·(Q; Q)∞`, `QSeries.AppellLerch.jTheta`),
`Φ_j(t) = −½·Q^{−j}·(Q)∞³·tʲ·θ(t²)/(θ(t)²·(t; Q)∞)` (`n60g_Phi`), and
`u_j = ½·Q^{−j}·(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−j−1}` (`n60g_u`; the right side of
Lemma P80, `1/(Q)ₙ = 0` for `n < 0`; with `a, B ≥ 1` written `a + 1, B + 1` and `a, B ≤ 0`
written `−a, −B`).

The proof is that of v102 (Lemma P80 with Lemma P81): on `|t| = r`, `|Q| < r < 1`, Kronecker's
formula at `x = y = t` (`QSeries.AppellLerch.hasSum_kronecker`) and Euler's expansion of
`1/(t; Q)∞` give an absolutely convergent Laurent series of `Φ_j` indexed by
`(n, a, B)` in two copies of `ℕ³`, and the integral picks the coefficients of `t⁻¹`
(`QSeries.Analytic.hasSum_circleIntegral_of_laurent_radius`). The residues at the poles
`t = Q^{n+1}` are computed from `j′(Qᵏ)` (the functional equation of `j`) and the simple zeros
of `(t; Q)∞`. For a polynomial weight `p` (part (b)), `Φ_p` is the combination
`Σ_κ p_κΦ_{−κ}` (`n60g_Phip_eq`), and (a) applies term by term (`n60g_partb`).
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic QSeries.AppellLerch QSeries.Identities
open scoped Real

noncomputable section

namespace MockTheta.N60

variable {q : ℂ}

/-! ### Definitions -/

/-- `θ(x) = (x; Q)∞(Q/x; Q)∞`. -/
def n60g_th (q x : ℂ) : ℂ := qPochhammerInf x q * qPochhammerInf (q / x) q

/-- `Φ_j(t) = −½·Q^{−j}·(Q)∞³·tʲ·θ(t²)/(θ(t)²·(t; Q)∞)`. -/
def n60g_Phi (q : ℂ) (j : ℤ) (t : ℂ) : ℂ :=
  -(1 / 2) * q ^ (-j) * qPochhammerInf q q ^ 3 * t ^ j * n60g_th q (t ^ 2) /
    (n60g_th q t ^ 2 * qPochhammerInf t q)

/-- `1/(Q)_m` for `m ≥ 0`, and `0` for `m < 0`. -/
def n60g_ip (q : ℂ) (m : ℤ) : ℂ := if 0 ≤ m then (qPochhammer q q m.toNat)⁻¹ else 0

/-- The right side of Lemma P80:
`u_j = ½Q^{−j}(Q)∞·[Σ_{a,B≥0} Q^{(a+1)(B+1)}/(Q)_{a+B+1−j} − Σ_{a,B≥0} Q^{aB}/(Q)_{−a−B−j−1}]`. -/
def n60g_u (q : ℂ) (j : ℤ) : ℂ :=
  1 / 2 * q ^ (-j) * qPochhammerInf q q *
    ((∑' p : ℕ × ℕ, q ^ ((p.1 + 1) * (p.2 + 1)) * n60g_ip q ((p.1 : ℤ) + p.2 + 1 - j)) -
      ∑' p : ℕ × ℕ, q ^ (p.1 * p.2) * n60g_ip q (-(p.1 : ℤ) - p.2 - j - 1))

lemma n60g_jTheta (q x : ℂ) : jTheta q x = n60g_th q x * qPochhammerInf q q := rfl

/-! ### Kronecker's formula in the form of v102 -/

/-- The first quadrant: `Σ_{a,B≥0} Q^{aB}t^{a+B}`. -/
def n60g_g1 (q t : ℂ) (p : ℕ × ℕ) : ℂ := q ^ (p.1 * p.2) * t ^ (p.1 + p.2)

/-- The second quadrant: `Σ_{a,B≥0} Q^{(a+1)(B+1)}t^{−(a+1)−(B+1)}`. -/
def n60g_g2 (q t : ℂ) (p : ℕ × ℕ) : ℂ := q ^ ((p.1 + 1) * (p.2 + 1)) * (t ^ (p.1 + p.2 + 2))⁻¹

lemma n60g_norm_g1_le (hq : ‖q‖ < 1) {t : ℂ} (p : ℕ × ℕ) :
    ‖n60g_g1 q t p‖ ≤ ‖t‖ ^ p.1 * ‖t‖ ^ p.2 := by
  rw [n60g_g1, norm_mul, norm_pow, norm_pow, pow_add]
  have : ‖q‖ ^ (p.1 * p.2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
  have h0 : 0 ≤ ‖t‖ ^ p.1 * ‖t‖ ^ p.2 := by positivity
  nlinarith

lemma n60g_norm_g2_le (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {t : ℂ} (ht0 : t ≠ 0) (p : ℕ × ℕ) :
    ‖n60g_g2 q t p‖ ≤ ‖q‖⁻¹ * ((‖q‖ / ‖t‖) ^ (p.1 + 1) * (‖q‖ / ‖t‖) ^ (p.2 + 1)) := by
  have hqn := norm_pos_iff.mpr hq0
  have htn := norm_pos_iff.mpr ht0
  rw [n60g_g2, norm_mul, norm_inv, norm_pow, norm_pow]
  have h1 : ‖q‖ ^ ((p.1 + 1) * (p.2 + 1)) ≤ ‖q‖ ^ (p.1 + p.2 + 1) :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le (by nlinarith [Nat.zero_le (p.1 * p.2)])
  calc ‖q‖ ^ ((p.1 + 1) * (p.2 + 1)) * (‖t‖ ^ (p.1 + p.2 + 2))⁻¹
      ≤ ‖q‖ ^ (p.1 + p.2 + 1) * (‖t‖ ^ (p.1 + p.2 + 2))⁻¹ := by gcongr
    _ = _ := by rw [div_pow, div_pow]; field_simp; ring

lemma n60g_summable_g1 (hq : ‖q‖ < 1) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun p ↦ ‖n60g_g1 q t p‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n60g_norm_g1_le hq)
    ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg t) ht) (fun _ ↦ by positivity)
      fun _ ↦ by positivity)

lemma n60g_summable_g2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {t : ℂ} (hqt : ‖q‖ < ‖t‖) :
    Summable fun p ↦ ‖n60g_g2 q t p‖ := by
  have hqn := norm_pos_iff.mpr hq0
  have ht0 : t ≠ 0 := norm_pos_iff.mp (hqn.trans hqt)
  have hρ0 : 0 ≤ ‖q‖ / ‖t‖ := by positivity
  have hρ : ‖q‖ / ‖t‖ < 1 := (div_lt_one (hqn.trans hqt)).mpr hqt
  have hg : Summable fun n : ℕ ↦ (‖q‖ / ‖t‖) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ0 hρ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (n60g_norm_g2_le hq0 hq ht0)
    ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left _)

/-- Kronecker's formula at `x = y = t`, `|Q| < |t| < 1`:
`Σ_{a,B≥0} Q^{aB}t^{a+B} − Σ_{a,B≥1} Q^{aB}t^{−a−B} = (Q)∞³·j(t²)/j(t)²`. -/
theorem n60g_kronecker (hq0 : q ≠ 0) {t : ℂ} (hqt : ‖q‖ < ‖t‖) (ht : ‖t‖ < 1) :
    (∑' p, n60g_g1 q t p) - ∑' p, n60g_g2 q t p =
      qPochhammerInf q q ^ 3 * jTheta q (t * t) / (jTheta q t * jTheta q t) := by
  have hq : ‖q‖ < 1 := hqt.trans ht
  have hqn := norm_pos_iff.mpr hq0
  have ht0 : t ≠ 0 := norm_pos_iff.mp (hqn.trans hqt)
  have hK := hasSum_kronecker hq0 hqt ht ht0 (ne_zpow_of_norm_lt hq0 hqt ht)
  have h1 : HasSum (fun a : ℕ ↦ t ^ (a : ℤ) / (1 - t * q ^ (a : ℤ))) (∑' p, n60g_g1 q t p) := by
    refine (n60g_summable_g1 hq ht).of_norm.hasSum.prod_fiberwise fun a ↦ ?_
    have hw : ‖t * q ^ a‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ * ‖q‖ ^ a ≤ ‖t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ < 1 := by rw [mul_one]; exact ht
    have := (hasSum_geometric_of_norm_lt_one hw).mul_left (t ^ a)
    convert this using 1
    · funext B
      simp only [n60g_g1]
      rw [mul_pow, ← pow_mul, pow_add]; ring
    · rw [zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have h2 : HasSum (fun a : ℕ ↦ t ^ (-((a : ℤ) + 1)) / (1 - t * q ^ (-((a : ℤ) + 1))))
      (-∑' p, n60g_g2 q t p) := by
    refine HasSum.congr_fun (HasSum.neg ?_) fun a ↦ (neg_neg _).symm
    refine (n60g_summable_g2 hq0 hq hqt).of_norm.hasSum.prod_fiberwise fun a ↦ ?_
    set w := q ^ (a + 1) / t with hw
    have hw1 : ‖w‖ < 1 := by
      rw [hw, norm_div, norm_pow, div_lt_one (hqn.trans hqt)]
      calc ‖q‖ ^ (a + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
        _ < ‖t‖ := hqt
    have hw1' : 1 - w ≠ 0 := by
      intro h
      have : w = 1 := by linear_combination -h
      rw [this, norm_one] at hw1; exact lt_irrefl _ hw1
    have hqa : q ^ (a + 1) ≠ 0 := pow_ne_zero _ hq0
    have := (hasSum_geometric_of_norm_lt_one hw1).mul_left ((t ^ (a + 1))⁻¹ * w)
    convert this using 1
    · funext B
      simp only [n60g_g2, hw, div_pow]
      rw [show (a + 1) * (B + 1) = (a + 1) * B + (a + 1) by ring, pow_add, pow_mul]
      field_simp
      ring
    · have e : q ^ (-((a : ℤ) + 1)) = (q ^ (a + 1))⁻¹ := by
        rw [zpow_neg, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have e2 : t ^ (-((a : ℤ) + 1)) = (t ^ (a + 1))⁻¹ := by
        rw [zpow_neg, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [e, e2]
      have h3 : 1 - t * (q ^ (a + 1))⁻¹ ≠ 0 := by
        intro h
        apply hw1'
        rw [hw]
        field_simp at h ⊢
        linear_combination -h
      rw [hw] at hw1' ⊢
      field_simp
      rw [← div_neg, neg_sub]
  have := (HasSum.of_nat_of_neg_add_one h1 h2).unique hK
  linear_combination this

/-! ### The Laurent series of `Φ_j` on `|t| = r` -/

/-- The index set: two copies of `ℕ × ℕ²` (`(n, a, B)`). -/
abbrev N60gIdx := (ℕ × (ℕ × ℕ)) ⊕ (ℕ × (ℕ × ℕ))

/-- `A = −½Q^{−j}(Q)∞`. -/
def n60g_A (q : ℂ) (j : ℤ) : ℂ := -(1 / 2) * q ^ (-j) * qPochhammerInf q q

/-- The Laurent coefficients of `Φ_j`. -/
def n60g_c (q : ℂ) (j : ℤ) : N60gIdx → ℂ :=
  Sum.elim (fun p ↦ n60g_A q j * (q ^ (p.2.1 * p.2.2) / qPochhammer q q p.1))
    (fun p ↦ -n60g_A q j * (q ^ ((p.2.1 + 1) * (p.2.2 + 1)) / qPochhammer q q p.1))

/-- The Laurent exponents of `Φ_j`. -/
def n60g_e (j : ℤ) : N60gIdx → ℤ :=
  Sum.elim (fun p ↦ (p.1 : ℤ) + j + ((p.2.1 + p.2.2 : ℕ) : ℤ))
    (fun p ↦ (p.1 : ℤ) + j - ((p.2.1 + p.2.2 + 2 : ℕ) : ℤ))

lemma n60g_Phi_eq (hq0 : q ≠ 0) {t : ℂ} (hqt : ‖q‖ < ‖t‖) (ht : ‖t‖ < 1) (j : ℤ) :
    n60g_Phi q j t = n60g_A q j * t ^ j * (qPochhammerInf t q)⁻¹ *
      ((∑' p, n60g_g1 q t p) - ∑' p, n60g_g2 q t p) := by
  have hq : ‖q‖ < 1 := hqt.trans ht
  have hqn := norm_pos_iff.mpr hq0
  have ht0 : t ≠ 0 := norm_pos_iff.mp (hqn.trans hqt)
  have hP := qPochhammerInf_self_ne_zero hq
  have hj : jTheta q t ≠ 0 := jTheta_ne_zero hq0 hq ht0 (ne_zpow_of_norm_lt hq0 hqt ht)
  have hth : n60g_th q t ≠ 0 := by rw [n60g_jTheta] at hj; exact left_ne_zero_of_mul hj
  have htP : qPochhammerInf t q ≠ 0 := by
    rw [n60g_jTheta, n60g_th] at hj
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hj)
  rw [n60g_kronecker hq0 hqt ht, n60g_jTheta, n60g_jTheta, n60g_Phi, n60g_A, sq t]
  field_simp

/-- On `|Q| < |t| < 1`: `Φ_j(t) = Σ_i c_i t^{e_i}`, absolutely. -/
theorem n60g_laurent (hq0 : q ≠ 0) {t : ℂ} (hqt : ‖q‖ < ‖t‖) (ht : ‖t‖ < 1) (j : ℤ) :
    Summable (fun i ↦ ‖n60g_c q j i * t ^ n60g_e j i‖) ∧
      HasSum (fun i ↦ n60g_c q j i * t ^ n60g_e j i) (n60g_Phi q j t) := by
  have hq : ‖q‖ < 1 := hqt.trans ht
  have hqn := norm_pos_iff.mpr hq0
  have ht0 : t ≠ 0 := norm_pos_iff.mp (hqn.trans hqt)
  set E : ℕ → ℂ := fun n ↦ t ^ n / qPochhammer q q n
  have hE : Summable fun n ↦ ‖E n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_pow_div_qPochhammer_le hq le_rfl n)
      ((summable_geometric_of_lt_one (norm_nonneg t) ht).div_const _)
  have hEs : HasSum E (qPochhammerInf t q)⁻¹ := hasSum_inv_qPochhammerInf hq ht
  have hg1 := n60g_summable_g1 hq ht
  have hg2 := n60g_summable_g2 hq0 hq hqt
  have e1 : ∀ p : ℕ × (ℕ × ℕ), n60g_c q j (Sum.inl p) * t ^ n60g_e j (Sum.inl p) =
      n60g_A q j * t ^ j * (E p.1 * n60g_g1 q t p.2) := fun p ↦ by
    simp only [n60g_c, n60g_e, Sum.elim_inl, E, n60g_g1]
    rw [zpow_add₀ ht0, zpow_add₀ ht0, zpow_natCast, zpow_natCast]
    ring
  have e2 : ∀ p : ℕ × (ℕ × ℕ), n60g_c q j (Sum.inr p) * t ^ n60g_e j (Sum.inr p) =
      -(n60g_A q j * t ^ j) * (E p.1 * n60g_g2 q t p.2) := fun p ↦ by
    simp only [n60g_c, n60g_e, Sum.elim_inr, E, n60g_g2]
    rw [zpow_sub₀ ht0, zpow_add₀ ht0, zpow_natCast, zpow_natCast]
    ring
  have s1 := hE.mul_norm hg1
  have s2 := hE.mul_norm hg2
  refine ⟨Summable.sum _ ?_ ?_, ?_⟩
  · refine (s1.mul_left ‖n60g_A q j * t ^ j‖).congr fun p ↦ ?_
    simp only [Function.comp, e1, norm_mul]
  · refine (s2.mul_left ‖n60g_A q j * t ^ j‖).congr fun p ↦ ?_
    simp only [Function.comp, e2, norm_mul, norm_neg]
  · have H1 := ((hEs.mul (n60g_summable_g1 hq ht).of_norm.hasSum s1.of_norm).mul_left
      (n60g_A q j * t ^ j))
    have H2 := ((hEs.mul (n60g_summable_g2 hq0 hq hqt).of_norm.hasSum s2.of_norm).mul_left
      (-(n60g_A q j * t ^ j)))
    have := HasSum.sum (f := fun i ↦ n60g_c q j i * t ^ n60g_e j i)
      (H1.congr_fun fun p ↦ e1 p) (H2.congr_fun fun p ↦ e2 p)
    convert this using 1
    rw [n60g_Phi_eq hq0 hqt ht]
    ring

/-! ### The integral -/

lemma n60g_fiber1 (j : ℤ) (C : ℂ) (a B : ℕ) :
    HasSum (fun n : ℕ ↦ if (n : ℤ) + j + ((a + B : ℕ) : ℤ) = -1 then
        C * (q ^ (a * B) / qPochhammer q q n) else 0)
      (C * (q ^ (a * B) * n60g_ip q (-(a : ℤ) - B - j - 1))) := by
  by_cases h : 0 ≤ -(a : ℤ) - B - j - 1
  · have hv : n60g_ip q (-(a : ℤ) - B - j - 1) =
        (qPochhammer q q (-(a : ℤ) - B - j - 1).toNat)⁻¹ := ite_eq_left h
    convert hasSum_single (-(a : ℤ) - B - j - 1).toNat fun n hn ↦ ite_eq_right ?_ using 1
    · rw [ite_eq_left (by push_cast; omega), hv, div_eq_mul_inv]
    · intro h2; apply hn; push_cast at h2; omega
  · have hv : n60g_ip q (-(a : ℤ) - B - j - 1) = 0 := ite_eq_right h
    rw [hv, mul_zero, mul_zero]
    convert hasSum_zero with n
    rw [ite_eq_right (by push_cast; omega)]

lemma n60g_fiber2 (j : ℤ) (C : ℂ) (a B : ℕ) :
    HasSum (fun n : ℕ ↦ if (n : ℤ) + j - ((a + B + 2 : ℕ) : ℤ) = -1 then
        C * (q ^ ((a + 1) * (B + 1)) / qPochhammer q q n) else 0)
      (C * (q ^ ((a + 1) * (B + 1)) * n60g_ip q ((a : ℤ) + B + 1 - j))) := by
  by_cases h : 0 ≤ (a : ℤ) + B + 1 - j
  · have hv : n60g_ip q ((a : ℤ) + B + 1 - j) = (qPochhammer q q ((a : ℤ) + B + 1 - j).toNat)⁻¹ :=
      ite_eq_left h
    convert hasSum_single ((a : ℤ) + B + 1 - j).toNat fun n hn ↦ ite_eq_right ?_ using 1
    · rw [ite_eq_left (by push_cast; omega), hv, div_eq_mul_inv]
    · intro h2; apply hn; push_cast at h2; omega
  · have hv : n60g_ip q ((a : ℤ) + B + 1 - j) = 0 := ite_eq_right h
    rw [hv, mul_zero, mul_zero]
    convert hasSum_zero with n
    rw [ite_eq_right (by push_cast; omega)]

/-- `∮_{|t|=r} Φ_j(t) dt = 2πi·u_j` for `|Q| < r < 1`. -/
theorem n60g_integral (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (j : ℤ) :
    (∮ t in C(0, r), n60g_Phi q j t) = 2 * π * I * n60g_u q j := by
  have hqn := norm_pos_iff.mpr hq0
  have hr0 : 0 < r := hqn.trans hqr
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hc : Summable fun i ↦ ‖n60g_c q j i‖ * r ^ n60g_e j i := by
    refine (n60g_laurent hq0 (by rw [hnr]; exact hqr) (by rw [hnr]; exact hr) j).1.congr
      fun i ↦ ?_
    rw [norm_mul, norm_zpow, hnr]
  have hL := hasSum_circleIntegral_of_laurent_radius hr0 hc fun z hz ↦
    (n60g_laurent hq0 (hz ▸ hqr) (hz ▸ hr) j).2
  set R : N60gIdx → ℂ := fun i ↦ if n60g_e j i = -1 then 2 * π * I * n60g_c q j i else 0
  have hs : Summable R := hL.summable
  have hs1 : Summable (R ∘ Sum.inl) := hs.comp_injective Sum.inl_injective
  have hs2 : Summable (R ∘ Sum.inr) := hs.comp_injective Sum.inr_injective
  have F1 : HasSum (fun p : ℕ × ℕ ↦ 2 * π * I * n60g_A q j *
      (q ^ (p.1 * p.2) * n60g_ip q (-(p.1 : ℤ) - p.2 - j - 1))) (∑' i, (R ∘ Sum.inl) i) := by
    have h := (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.mpr hs1.hasSum
    refine h.prod_fiberwise fun p ↦ ?_
    convert n60g_fiber1 (q := q) j (2 * π * I * n60g_A q j) p.1 p.2 using 1
    funext n
    simp only [R, Function.comp, Equiv.prodComm_apply, Prod.swap_prod_mk, n60g_e, n60g_c,
      Sum.elim_inl]
    by_cases hh : (n : ℤ) + j + ((p.1 + p.2 : ℕ) : ℤ) = -1
    · simp only [hh, ↓reduceIte]; ring
    · simp only [hh, ↓reduceIte]
  have F2 : HasSum (fun p : ℕ × ℕ ↦ 2 * π * I * -n60g_A q j *
      (q ^ ((p.1 + 1) * (p.2 + 1)) * n60g_ip q ((p.1 : ℤ) + p.2 + 1 - j)))
      (∑' i, (R ∘ Sum.inr) i) := by
    have h := (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.mpr hs2.hasSum
    refine h.prod_fiberwise fun p ↦ ?_
    convert n60g_fiber2 (q := q) j (2 * π * I * -n60g_A q j) p.1 p.2 using 1
    funext n
    simp only [R, Function.comp, Equiv.prodComm_apply, Prod.swap_prod_mk, n60g_e, n60g_c,
      Sum.elim_inr]
    by_cases hh : (n : ℤ) + j - ((p.1 + p.2 + 2 : ℕ) : ℤ) = -1
    · simp only [hh, ↓reduceIte]; ring
    · simp only [hh, ↓reduceIte]
  have hT := hL.unique (hs1.hasSum.sum hs2.hasSum)
  rw [hT, ← F1.tsum_eq, ← F2.tsum_eq, tsum_mul_left, tsum_mul_left, n60g_u, n60g_A]
  ring

/-! ### Poles and residues -/

lemma n60g_th_differentiableAt (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    DifferentiableAt ℂ (n60g_th q) x := by
  have h := differentiable_qPochhammerInf hq
  exact (h x).mul (DifferentiableAt.comp x (h _) ((differentiableAt_const q).div
    differentiableAt_id hx))

lemma n60g_num_differentiableAt (hq : ‖q‖ < 1) (j : ℤ) {x : ℂ} (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ -(1 / 2) * q ^ (-j) * qPochhammerInf q q ^ 3 * t ^ j *
      n60g_th q (t ^ 2)) x :=
  ((differentiableAt_const _).mul (differentiableAt_zpow.mpr (Or.inl hx))).mul
    (DifferentiableAt.comp x (n60g_th_differentiableAt hq (pow_ne_zero 2 hx))
      (differentiableAt_pow 2))

lemma n60g_den_differentiableAt (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun t ↦ n60g_th q t ^ 2 * qPochhammerInf t q) x :=
  ((n60g_th_differentiableAt hq hx).pow 2).mul (differentiable_qPochhammerInf hq x)

/-- `Φ_j` is meromorphic on `ℂ ∖ {0}`. -/
theorem n60g_meromorphicOn (hq : ‖q‖ < 1) (j : ℤ) :
    MeromorphicOn (n60g_Phi q j) {0}ᶜ := by
  intro x hx
  have ho : ({0}ᶜ : Set ℂ) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  have hN : AnalyticAt ℂ (fun t ↦ -(1 / 2) * q ^ (-j) * qPochhammerInf q q ^ 3 * t ^ j *
      n60g_th q (t ^ 2)) x :=
    DifferentiableOn.analyticAt
      (fun y hy ↦ (n60g_num_differentiableAt hq j hy).differentiableWithinAt) ho
  have hD : AnalyticAt ℂ (fun t ↦ n60g_th q t ^ 2 * qPochhammerInf t q) x :=
    DifferentiableOn.analyticAt
      (fun y hy ↦ (n60g_den_differentiableAt hq hy).differentiableWithinAt) ho
  exact hN.meromorphicAt.div hD.meromorphicAt

/-- `Φ_j` is holomorphic at every `t ≠ 0` outside `Q^ℤ`. -/
theorem n60g_differentiableAt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℤ) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ∀ k : ℤ, t ≠ q ^ k) : DifferentiableAt ℂ (n60g_Phi q j) t := by
  have hj : jTheta q t ≠ 0 := jTheta_ne_zero hq0 hq ht0 ht
  have hth : n60g_th q t ≠ 0 := by rw [n60g_jTheta] at hj; exact left_ne_zero_of_mul hj
  have htP : qPochhammerInf t q ≠ 0 := by
    rw [n60g_jTheta, n60g_th] at hj
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hj)
  exact (n60g_num_differentiableAt hq j ht0).div (n60g_den_differentiableAt hq ht0)
    (mul_ne_zero (pow_ne_zero 2 hth) htP)

/-- `j′(1) = −(Q)∞³`. -/
lemma n60g_hasDerivAt_j_one (hq : ‖q‖ < 1) :
    HasDerivAt (jTheta q) (-(qPochhammerInf q q ^ 3)) 1 := by
  have h := ((hasDerivAt_id' (1 : ℂ)).const_sub 1).fun_mul
    (differentiableAt_jThetaHat hq one_ne_zero).hasDerivAt
  have e : jTheta q = fun z ↦ (1 - z) * jThetaHat q z := funext fun z ↦ jTheta_eq hq z
  rw [e]
  convert h using 1
  rw [jThetaHat_one]
  ring

/-- `qᵏ·j′(qᵏ) = −(−1)ᵏq^{−k(k−1)/2}·(Q)∞³`. -/
lemma n60g_deriv_j (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    q ^ k * deriv (jTheta q) (q ^ k) =
      -((-1) ^ k * q ^ (-zChoose2 k) * qPochhammerInf q q ^ 3) := by
  have hqk : q ^ k ≠ 0 := zpow_ne_zero _ hq0
  have hd : HasDerivAt (jTheta q) (deriv (jTheta q) (q ^ k)) (q ^ k * 1) := by
    rw [mul_one]; exact (differentiableAt_jTheta hq hqk).hasDerivAt
  have hL : HasDerivAt (fun z : ℂ ↦ jTheta q (q ^ k * z))
      (deriv (jTheta q) (q ^ k) * (q ^ k * 1)) 1 :=
    hd.comp (1 : ℂ) ((hasDerivAt_id' (1 : ℂ)).const_mul (q ^ k))
  have hz := hasDerivAt_zpow (-k) (1 : ℂ) (Or.inl one_ne_zero)
  have hR := ((hz.const_mul ((-1) ^ k * q ^ (-zChoose2 k))).fun_mul
    (n60g_hasDerivAt_j_one hq))
  have hev : (fun z : ℂ ↦ jTheta q (q ^ k * z)) =ᶠ[𝓝 1]
      fun z ↦ (-1) ^ k * q ^ (-zChoose2 k) * z ^ (-k) * jTheta q z := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
    exact jTheta_zpow_mul hq0 hq hz k
  have key := hL.unique (hR.congr_of_eventuallyEq hev)
  have hj1 : jTheta q 1 = 0 := by simpa using jTheta_zpow hq0 hq 0
  rw [hj1] at key
  simp only [one_zpow, mul_one, mul_zero, zero_add] at key
  linear_combination key

/-- A function vanishing at `x₀` divided by `t − x₀` tends to its derivative. -/
lemma n60g_tendsto_div {f : ℂ → ℂ} {f' x₀ : ℂ} (hf : HasDerivAt f f' x₀) (h0 : f x₀ = 0) :
    Tendsto (fun t ↦ f t / (t - x₀)) (𝓝[≠] x₀) (𝓝 f') := by
  refine (hasDerivAt_iff_tendsto_slope.mp hf).congr fun t ↦ ?_
  rw [slope_def_field, h0, sub_zero]

/-- The residue of `Φ_j` at `t = Q^{n+1}`: `Q^{jn}·Q^{−n(n+1)}·(Q; Q)ₙ`. -/
theorem n60g_residue (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℤ) (n : ℕ) :
    Tendsto (fun t ↦ (t - q ^ (n + 1)) * n60g_Phi q j t) (𝓝[≠] (q ^ (n + 1)))
      (𝓝 (q ^ (j * n) * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n)) := by
  set k : ℤ := (n : ℤ) + 1 with hk
  set t₀ := q ^ (n + 1) with ht₀
  have ht₀k : t₀ = q ^ k := by rw [ht₀, hk, ← zpow_natCast]; push_cast; rfl
  have hP := qPochhammerInf_self_ne_zero hq
  have ht₀0 : t₀ ≠ 0 := pow_ne_zero _ hq0
  have hj₀ : jTheta q t₀ = 0 := by rw [ht₀k]; exact jTheta_zpow hq0 hq k
  have hj₂ : jTheta q (t₀ ^ 2) = 0 := by
    rw [ht₀k, ← zpow_natCast, ← zpow_mul]; exact jTheta_zpow hq0 hq _
  -- the derivatives
  have d1 := (differentiableAt_jTheta hq ht₀0).hasDerivAt
  have hp2 : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * t₀) t₀ := by
    simpa using hasDerivAt_pow 2 t₀
  have hj2 : HasDerivAt (jTheta q) (deriv (jTheta q) (t₀ ^ 2)) ((fun t : ℂ ↦ t ^ 2) t₀) :=
    (differentiableAt_jTheta hq (pow_ne_zero 2 ht₀0)).hasDerivAt
  have d2 : HasDerivAt (fun t ↦ jTheta q (t ^ 2)) (deriv (jTheta q) (t₀ ^ 2) * (2 * t₀)) t₀ :=
    HasDerivAt.comp (h := fun t : ℂ ↦ t ^ 2) t₀ hj2 hp2
  have l1 := n60g_tendsto_div d1 hj₀
  have l2 := n60g_tendsto_div d2 hj₂
  have hPt : qPochhammerInf t₀ q ≠ 0 := by
    refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
    have h1 : ‖q ^ (n + 1) * q ^ i‖ < 1 := by
      rw [← pow_add, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [ht₀] at h; rw [h, norm_one] at h1; exact lt_irrefl _ h1
  have lP : Tendsto (fun t ↦ qPochhammerInf t q) (𝓝[≠] t₀) (𝓝 (qPochhammerInf t₀ q)) :=
    (differentiable_qPochhammerInf hq t₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have lz : Tendsto (fun t : ℂ ↦ t ^ j) (𝓝[≠] t₀) (𝓝 (t₀ ^ j)) :=
    ((continuousAt_zpow₀ t₀ j (Or.inl ht₀0)).tendsto).mono_left nhdsWithin_le_nhds
  have hd1 : deriv (jTheta q) t₀ ≠ 0 := by rw [ht₀k]; exact deriv_jTheta_zpow_ne_zero hq0 hq k
  have L := ((lz.const_mul (-(1 / 2) * q ^ (-j) * qPochhammerInf q q ^ 4)).mul l2).div
    ((l1.pow 2).mul lP) (mul_ne_zero (pow_ne_zero 2 hd1) hPt)
  have heq : ∀ᶠ t in 𝓝[≠] t₀, -(1 / 2) * q ^ (-j) * qPochhammerInf q q ^ 4 * t ^ j *
      (jTheta q (t ^ 2) / (t - t₀)) / ((jTheta q t / (t - t₀)) ^ 2 * qPochhammerInf t q) =
      (t - t₀) * n60g_Phi q j t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    rw [n60g_Phi, n60g_jTheta, n60g_jTheta]
    field_simp
  refine (L.congr' heq).trans (le_of_eq ?_)
  congr 1
  -- the value
  have D1 := n60g_deriv_j hq0 hq k
  have D2 := n60g_deriv_j hq0 hq (2 * k)
  have e2 : t₀ ^ 2 = q ^ (2 * k) := by rw [ht₀k, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
  rw [← ht₀k] at D1
  rw [← e2] at D2
  have hPn := qPochhammerInf_eq_qPochhammer_mul q hq n
  rw [← pow_succ', ← ht₀] at hPn
  have hz1 := zChoose2_mul_two k
  have hz2 := zChoose2_mul_two (2 * k)
  have hs : ((-1 : ℂ)) ^ (2 * k) = 1 := by rw [zpow_mul]; norm_num
  have hs2 : (((-1 : ℂ)) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [hs, one_mul] at D2
  set δ1 := deriv (jTheta q) t₀
  set δ2 := deriv (jTheta q) (t₀ ^ 2)
  have hE : q ^ (-j) * t₀ ^ j * t₀ * q ^ (2 * zChoose2 k) =
      q ^ (j * n) * q ^ (-((n : ℤ) * k)) * q ^ zChoose2 (2 * k) := by
    rw [ht₀k, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
      ← zpow_add₀ hq0]
    congr 1
    rw [hk] at hz1 hz2 ⊢
    linarith
  have hqz : q ^ (-zChoose2 k) * q ^ zChoose2 k = 1 := by rw [← zpow_add₀ hq0]; simp
  have hqz2 : q ^ (-zChoose2 (2 * k)) * q ^ zChoose2 (2 * k) = 1 := by rw [← zpow_add₀ hq0]; simp
  have hqz3 : q ^ (2 * zChoose2 k) = (q ^ zChoose2 k) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
  rw [hqz3] at hE
  have hQn := qPochhammer_self_ne_zero hq n
  have hd1e : δ1 = -((-1) ^ k * q ^ (-zChoose2 k) * qPochhammerInf q q ^ 3) / t₀ := by
    field_simp; linear_combination D1
  have hd2e : δ2 = -(q ^ (-zChoose2 (2 * k)) * qPochhammerInf q q ^ 3) / t₀ ^ 2 := by
    field_simp; linear_combination D2
  have hPt' : qPochhammerInf t₀ q = qPochhammerInf q q / qPochhammer q q n := by
    rw [hPn]; field_simp
  rw [hd1e, hd2e, hPt']
  field_simp
  set X := q ^ (-zChoose2 k)
  set X' := q ^ zChoose2 k
  set Y := q ^ (-zChoose2 (2 * k))
  set Y' := q ^ zChoose2 (2 * k)
  linear_combination (-(X ^ 2 * (q ^ (j * n) * q ^ (-((n : ℤ) * k))))) * hs2 +
    (-(q ^ (-j) * t₀ ^ j * t₀ * Y * (X * X' + 1))) * hqz + (X ^ 2 * Y) * hE +
    (X ^ 2 * (q ^ (j * n) * q ^ (-((n : ℤ) * k)))) * hqz2

/-- At `t = Q^{−m}`, `m ≥ 0`, the pole of `Φ_j` has order at most `2`: `(t − Q^{−m})²Φ_j(t)`
has a limit. -/
theorem n60g_order_two (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (j : ℤ) (m : ℕ) :
    ∃ L : ℂ, Tendsto (fun t ↦ (t - (q ^ m)⁻¹) ^ 2 * n60g_Phi q j t) (𝓝[≠] ((q ^ m)⁻¹))
      (𝓝 L) := by
  set t₀ := (q ^ m)⁻¹ with ht₀
  have ht₀k : t₀ = q ^ (-(m : ℤ)) := by rw [ht₀, zpow_neg, zpow_natCast]
  have ht₀0 : t₀ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have hj₀ : jTheta q t₀ = 0 := by rw [ht₀k]; exact jTheta_zpow hq0 hq _
  have hj₂ : jTheta q (t₀ ^ 2) = 0 := by
    rw [ht₀k, ← zpow_natCast, ← zpow_mul]; exact jTheta_zpow hq0 hq _
  have hP₀ : qPochhammerInf t₀ q = 0 :=
    (qPochhammerInf_eq_zero_iff _ hq).mpr
      ⟨m, by rw [ht₀]; exact inv_mul_cancel₀ (pow_ne_zero _ hq0)⟩
  have d1 := (differentiableAt_jTheta hq ht₀0).hasDerivAt
  have hp2 : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * t₀) t₀ := by
    simpa using hasDerivAt_pow 2 t₀
  have hj2 : HasDerivAt (jTheta q) (deriv (jTheta q) (t₀ ^ 2)) ((fun t : ℂ ↦ t ^ 2) t₀) :=
    (differentiableAt_jTheta hq (pow_ne_zero 2 ht₀0)).hasDerivAt
  have d2 : HasDerivAt (fun t ↦ jTheta q (t ^ 2)) (deriv (jTheta q) (t₀ ^ 2) * (2 * t₀)) t₀ :=
    HasDerivAt.comp (h := fun t : ℂ ↦ t ^ 2) t₀ hj2 hp2
  have d3 := (differentiable_qPochhammerInf hq t₀).hasDerivAt
  have l1 := n60g_tendsto_div d1 hj₀
  have l2 := n60g_tendsto_div d2 hj₂
  have l3 := n60g_tendsto_div d3 hP₀
  have lz : Tendsto (fun t : ℂ ↦ t ^ j) (𝓝[≠] t₀) (𝓝 (t₀ ^ j)) :=
    ((continuousAt_zpow₀ t₀ j (Or.inl ht₀0)).tendsto).mono_left nhdsWithin_le_nhds
  have hd1 : deriv (jTheta q) t₀ ≠ 0 := by rw [ht₀k]; exact deriv_jTheta_zpow_ne_zero hq0 hq _
  have hd3 : deriv (fun a ↦ qPochhammerInf a q) t₀ ≠ 0 := deriv_qPochhammerInf_ne_zero hq0 hq m
  have L := ((lz.const_mul (-(1 / 2) * q ^ (-j) * qPochhammerInf q q ^ 4)).mul l2).div
    ((l1.pow 2).mul l3) (mul_ne_zero (pow_ne_zero 2 hd1) hd3)
  refine ⟨_, L.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  rw [Pi.div_apply, n60g_Phi, n60g_jTheta, n60g_jTheta]
  field_simp

/-! ### Part (b): polynomial weights -/

/-- `Φ_p(t) = −½(Q)∞³·θ(t²)/(θ(t)²(t; Q)∞)·p(Q/t)`. -/
def n60g_Phip (q : ℂ) (p : Polynomial ℂ) (t : ℂ) : ℂ :=
  -(1 / 2) * qPochhammerInf q q ^ 3 * n60g_th q (t ^ 2) / (n60g_th q t ^ 2 * qPochhammerInf t q) *
    p.eval (q / t)

lemma n60g_Phip_eq (p : Polynomial ℂ) (t : ℂ) :
    n60g_Phip q p t =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n60g_Phi q (-(i : ℤ)) t := by
  rw [n60g_Phip, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [n60g_Phi, neg_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow]
  ring

lemma n60g_continuousOn_sphere (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (j : ℤ) :
    ContinuousOn (n60g_Phi q j) (Metric.sphere 0 r) := fun t ht ↦ by
  have hqn := norm_pos_iff.mpr hq0
  have htr : ‖t‖ = r := by simpa using ht
  have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [htr]; exact hqn.trans hqr)
  exact (n60g_differentiableAt hq0 (hqr.trans hr) j ht0
    (ne_zpow_of_norm_lt hq0 (by rw [htr]; exact hqr) (by rw [htr]; exact hr))).continuousAt
    |>.continuousWithinAt

lemma n60g_integral_sum (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (c : ℕ → ℂ)
    (S : Finset ℕ) :
    (∮ t in C(0, r), ∑ i ∈ S, c i * n60g_Phi q (-(i : ℤ)) t) =
      ∑ i ∈ S, c i * ∮ t in C(0, r), n60g_Phi q (-(i : ℤ)) t := by
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr.le
  have hc : ∀ T : Finset ℕ, ContinuousOn (fun t ↦ ∑ i ∈ T, c i * n60g_Phi q (-(i : ℤ)) t)
      (Metric.sphere 0 r) := fun T ↦
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
      (n60g_continuousOn_sphere hq0 hqr hr _)
  induction S using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hadd := circleIntegral.integral_add
      ((continuousOn_const.mul (n60g_continuousOn_sphere hq0 hqr hr (-(a : ℤ)))).circleIntegrable
        (c := 0) (f := fun t ↦ c a * n60g_Phi q (-(a : ℤ)) t) hr0)
      ((hc S).circleIntegrable hr0)
    rw [hadd, ih, circleIntegral.integral_const_mul]

/-- Theorem 110 (b), first part: the residues of `Φ_p` and the value of the rule. -/
theorem n60g_partb (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (p : Polynomial ℂ) :
    (∀ n : ℕ, Tendsto (fun t ↦ (t - q ^ (n + 1)) * n60g_Phip q p t) (𝓝[≠] (q ^ (n + 1)))
      (𝓝 (p.eval (q ^ n)⁻¹ * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n))) ∧
    ∀ r : ℝ, ‖q‖ < r → r < 1 →
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n60g_u q (-(i : ℤ)) =
        (2 * π * I)⁻¹ * ∮ t in C(0, r), n60g_Phip q p t := by
  refine ⟨fun n ↦ ?_, fun r hqr hr ↦ ?_⟩
  · have h := tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun i _ ↦
      (n60g_residue hq0 hq (-(i : ℤ)) n).const_mul (p.coeff i)
    simp only [n60g_Phip_eq, Finset.mul_sum]
    convert h using 2
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show -(i : ℤ) * n = ((i * n : ℕ) : ℤ) * (-1) by push_cast; ring, zpow_mul, zpow_natCast,
        zpow_neg_one, ← inv_pow, ← pow_mul, mul_comm n i]
      ring
  · have h2π : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    simp only [n60g_Phip_eq]
    rw [n60g_integral_sum hq0 hqr hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [n60g_integral hq0 hqr hr]
    field_simp

/-! ### The tagged statement -/

/-- **Theorem 110 (a and the first statement of b)** of v102: (a) for `|Q| < r < 1` and
`j ∈ ℤ`, `u_j = (1/2πi)∮_{|t|=r} Φ_j(t) dt` with
`Φ_j(t) = −½Q^{−j}(Q)∞³tʲθ(t²)/(θ(t)²(t; Q)∞)`; `Φ_j` is meromorphic on `ℂ ∖ {0}` with poles
only at `t = Qⁱ`, simple for `i ≥ 1` with `Res_{t=Q^{n+1}} Φ_j = Q^{jn}Q^{−n(n+1)}(Q; Q)ₙ`
(`≠ 0`), and of order at most `2` for `i ≤ 0`; (b) for a polynomial `p` and
`Φ_p(t) = −½(Q)∞³θ(t²)/(θ(t)²(t; Q)∞)·p(Q/t)`, `Res_{t=Q^{n+1}} Φ_p = p(Q^{−n})Q^{−n(n+1)}(Q)ₙ`,
and the value `Σ_κ p_κ u_{−κ}` of the rule is `(1/2πi)∮_{|t|=r} Φ_p dt`.

Scope: over `ℂ` with `0 < |Q| < 1`, `θ = n60g_th`, `Φ_j = n60g_Phi`, `Φ_p = n60g_Phip`; `u_j`
is the right side of Lemma P80 evaluated at `Q` (`n60g_u`; that this is the lattice value
`Ĝ(−Qʲ)` is Lemma P80, formalised as an identity of formal series in `MockTheta.V102P80`), and
Kronecker's identity is `QSeries.AppellLerch.hasSum_kronecker`. Residues are stated as limits of
`(t − t₀)Φ`, "order at most 2" as the existence of the limit of `(t − t₀)²Φ`, "poles only at
`Qⁱ`" as holomorphy at every other `t ≠ 0`. The two displayed formulas of (b) (the
`q`-binomial sums against `L[…]`) and part (c) are not formalised.
[formalises: v102 Theorem 110 (a and the first statement of b)] -/
theorem n60_theorem110 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ r : ℝ, ‖q‖ < r → r < 1 → ∀ j : ℤ,
      n60g_u q j = (2 * π * I)⁻¹ * ∮ t in C(0, r), n60g_Phi q j t) ∧
    (∀ j : ℤ, MeromorphicOn (n60g_Phi q j) {0}ᶜ ∧
      ∀ t : ℂ, t ≠ 0 → (∀ k : ℤ, t ≠ q ^ k) → DifferentiableAt ℂ (n60g_Phi q j) t) ∧
    (∀ (j : ℤ) (n : ℕ),
      Tendsto (fun t ↦ (t - q ^ (n + 1)) * n60g_Phi q j t) (𝓝[≠] (q ^ (n + 1)))
        (𝓝 (q ^ (j * n) * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n)) ∧
      q ^ (j * n) * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n ≠ 0) ∧
    (∀ (j : ℤ) (m : ℕ), ∃ L : ℂ,
      Tendsto (fun t ↦ (t - (q ^ m)⁻¹) ^ 2 * n60g_Phi q j t) (𝓝[≠] ((q ^ m)⁻¹)) (𝓝 L)) ∧
    ∀ p : Polynomial ℂ,
      (∀ n : ℕ, Tendsto (fun t ↦ (t - q ^ (n + 1)) * n60g_Phip q p t) (𝓝[≠] (q ^ (n + 1)))
        (𝓝 (p.eval (q ^ n)⁻¹ * q ^ (-((n : ℤ) * (n + 1))) * qPochhammer q q n))) ∧
      ∀ r : ℝ, ‖q‖ < r → r < 1 →
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n60g_u q (-(i : ℤ)) =
          (2 * π * I)⁻¹ * ∮ t in C(0, r), n60g_Phip q p t := by
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨fun r hqr hr j ↦ ?_, fun j ↦ ⟨n60g_meromorphicOn hq j,
    fun t ht0 ht ↦ n60g_differentiableAt hq0 hq j ht0 ht⟩,
    fun j n ↦ ⟨n60g_residue hq0 hq j n, ?_⟩, fun j m ↦ n60g_order_two hq0 hq j m,
    fun p ↦ n60g_partb hq0 hq p⟩
  · rw [n60g_integral hq0 hqr hr]
    field_simp
  · exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0))
      (qPochhammer_self_ne_zero hq n)

end MockTheta.N60
