module

public import MockTheta.N14P22
public import QSeries.AppellLerch.EulerSum
import Mathlib.Tactic

/-!
# The function `a(ζ)` of v64 §3 and Step B of the proof of Theorem 47

Notation of v64: `0 < |p| < 1`, `Q = p²`, `Π = (p; Q)∞`,

`𝒜(ζ) = Σ_{r∈ℤ} (−1)ʳQ^{r(r+1)/2}ζʳ/((1 − ζQʳ)(ζpQʳ; Q)∞)`,  `a(ζ) = −ζ·𝒜(ζ)/j(ζ; Q)`

(`n18_A`, `n18_a`); these are `𝒜_u`, `a_u` of `QSeries.AppellLerch.EulerSum` in the base `Q` with
`u = p`.

* `n18_hasSum_stepB`: for `ζ, pζ ∉ Q^ℤ`, `Σ_j c_j·m(Qʲp, Q, ζ) = (Q; Q)∞·[m(1, Q, ζ)/Π − a(ζ)]`
  (the double series of Step B at a general point `ζ`);
* `n18_a_sub`:
  `a(ζ) − a(ζ') = [m(1, Q, ζ) − m(1, Q, ζ')]/Π − S₁·[m(p, Q, ζ) − m(p, Q, ζ')]/(Q; Q)∞`;
* `n18_a_neg_inv_sub`, `n18_a_neg_inv_sub_eta`: the value `a(−1/p) − a(−1)` of Lemma P19;
* `n18_stepB`: Step B, `Δ = −2𝔪(Q)/Π² + 2a(−1)/Π`.
-/

@[expose] public section

namespace MockTheta.N18

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {p : ℂ}

/-- The term `(−1)ʳQ^{r(r+1)/2}ζʳ/((1 − ζQʳ)(ζpQʳ; Q)∞)` of `𝒜(ζ)`, `Q = p²` (v64 §3). -/
noncomputable def n18_Aterm (p ζ : ℂ) (r : ℤ) : ℂ :=
  (-1) ^ r * (p ^ 2) ^ zTri r * ζ ^ r /
    ((1 - ζ * (p ^ 2) ^ r) * qPochhammerInf (ζ * p * (p ^ 2) ^ r) (p ^ 2))

/-- `𝒜(ζ) = Σ_{r∈ℤ} (−1)ʳQ^{r(r+1)/2}ζʳ/((1 − ζQʳ)(ζpQʳ; Q)∞)`, `Q = p²` (v64 §3). -/
noncomputable def n18_A (p ζ : ℂ) : ℂ := ∑' r : ℤ, n18_Aterm p ζ r

/-- `a(ζ) = −ζ·𝒜(ζ)/j(ζ; Q)`, `Q = p²` (v64 §3). -/
noncomputable def n18_a (p ζ : ℂ) : ℂ := -ζ * n18_A p ζ / n14_j ζ (p ^ 2)

/-- The coefficient `(−1)ʲp^{j²+3j+1}/((Q; Q)_j(1 − p^{2j+1}))` of Step B. -/
noncomputable def n18_c (p : ℂ) (j : ℕ) : ℂ :=
  eulerCoeff (p ^ 2) j * (p ^ 2) ^ j * (p * (p ^ 2) ^ j) / (1 - p * (p ^ 2) ^ j)

theorem n18_sq_ne_zero (hp0 : p ≠ 0) : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0

theorem n18_norm_sq_lt (hp : ‖p‖ < 1) : ‖p ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp two_ne_zero

/-- `|p·Qʲ| < 1`. -/
theorem n18_norm_mul_pow_lt (hp : ‖p‖ < 1) (j : ℕ) : ‖p * (p ^ 2) ^ j‖ < 1 := by
  rw [← pow_mul, ← pow_succ', norm_pow]
  exact pow_lt_one₀ (norm_nonneg p) hp (by omega)

theorem n18_mul_pow_ne_one (hp : ‖p‖ < 1) (j : ℕ) : p * (p ^ 2) ^ j ≠ 1 := fun h ↦ by
  have := n18_norm_mul_pow_lt hp j
  rw [h, norm_one] at this
  exact lt_irrefl _ this

/-- `p ∉ Q^ℤ`, `Q = p²`. -/
theorem n18_ne_sq_zpow (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) : p ≠ (p ^ 2) ^ k := fun h ↦ by
  have hrn := norm_pos_iff.mpr hp0
  have h1 : ‖p‖ ^ (1 : ℤ) = ‖p‖ ^ (2 * k) := by
    rw [zpow_one, ← norm_zpow, zpow_mul, zpow_ofNat, ← h]
  have := zpow_right_injective₀ hrn hp.ne h1
  omega

/-- `Σ_{r∈ℤ} |q|^{r(r+1)/2}|z|ʳ < ∞`. -/
theorem n18_summable_norm_tri {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun r : ℤ ↦ ‖(-1) ^ r * q ^ zTri r * z ^ r‖ :=
  summable_norm_alTri hq0 hq hz

/-- `Σ_j |c_j| < ∞`. -/
theorem n18_summable_norm_c (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Summable fun j : ℕ ↦ ‖n18_c p j‖ :=
  summable_norm_calACoeff (n18_sq_ne_zero hp0) (n18_norm_sq_lt hp) (n18_mul_pow_ne_one hp)

/-- **The double series of Step B** (v64 §4), for every `ζ` with `ζ, pζ ∉ Q^ℤ`: the series of
`𝒜(ζ)` converges, and
`Σ_j c_j·m(Qʲp, Q, ζ) = (Q; Q)∞·[m(1, Q, ζ)/Π − a(ζ)]`,
`c_j = (−1)ʲp^{j²+3j+1}/((Q; Q)_j(1 − p^{2j+1}))`. -/
theorem n18_hasSum_stepB (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ (p ^ 2) ^ k) (hpζ : ∀ k : ℤ, p * ζ ≠ (p ^ 2) ^ k) :
    Summable (n18_Aterm p ζ) ∧
    HasSum (fun j : ℕ ↦ n18_c p j * n14_m ((p ^ 2) ^ j * p) (p ^ 2) ζ)
      (qPochhammerInf (p ^ 2) (p ^ 2) *
        (n14_m 1 (p ^ 2) ζ / qPochhammerInf p (p ^ 2) - n18_a p ζ)) :=
  hasSum_calACoeff_mul_appellLerch (n18_sq_ne_zero hp0) (n18_norm_sq_lt hp) hp0
    (n18_mul_pow_ne_one hp) hζ0 hζ hpζ

/-- `S₁ = Σ_{j≥0} p^{2j²+3j+1}/((Q; Q)_j(1 − p^{2j+1}))`, the sum `−S[1]` of v59. -/
noncomputable def n18_S1 (p : ℂ) : ℂ :=
  ∑' j : ℕ, p ^ (2 * j ^ 2 + 3 * j + 1) / (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1)))

/-- `p·Qʲ = p^{2j+1}`. -/
theorem n18_mul_pow_eq (p : ℂ) (j : ℕ) : p * (p ^ 2) ^ j = p ^ (2 * j + 1) := by
  rw [← pow_mul, ← pow_succ']

/-- `c_j·(−1)ʲQ^{j(j−1)/2}pʲ` is the term of `S₁`. -/
theorem n18_c_mul (hp : ‖p‖ < 1) (j : ℕ) :
    n18_c p j * ((-1) ^ j * (p ^ 2) ^ j.choose 2 * p ^ j) =
      p ^ (2 * j ^ 2 + 3 * j + 1) / (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1))) := by
  have hP := qPochhammer_self_ne_zero (n18_norm_sq_lt hp) j
  have hd : 1 - p ^ (2 * j + 1) ≠ 0 := by
    rw [← n18_mul_pow_eq]; exact sub_ne_zero.mpr (n18_mul_pow_ne_one hp j).symm
  have hs : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have e : (p ^ 2) ^ j.choose 2 * (p ^ 2) ^ j * (p * (p ^ 2) ^ j) * ((p ^ 2) ^ j.choose 2 * p ^ j) =
      p ^ (2 * j ^ 2 + 3 * j + 1) := by
    simp only [← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    have := add_two_mul_choose_two j
    omega
  rw [n18_c, eulerCoeff, n18_mul_pow_eq, ← e, n18_mul_pow_eq]
  field_simp
  linear_combination (p ^ 2) ^ (j.choose 2 * 2) * (p ^ 2) ^ j * p ^ (2 * j + 1) * p ^ j * hs

/-- The series of `S₁` converges. -/
theorem n18_hasSum_S1 (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    HasSum (fun j : ℕ ↦ n18_c p j * ((-1) ^ j * (p ^ 2) ^ j.choose 2 * p ^ j)) (n18_S1 p) := by
  have hs : Summable fun j : ℕ ↦ n18_c p j * ((-1) ^ j * (p ^ 2) ^ j.choose 2 * p ^ j) := by
    refine Summable.of_norm_bounded (n18_summable_norm_c hp0 hp) fun j ↦ ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (mul_le_mul (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hp.le))
      (pow_le_one₀ (norm_nonneg _) hp.le) (by positivity) zero_le_one).trans (mul_one 1).le
  rw [n18_S1, ← tsum_congr fun j ↦ n18_c_mul hp j]
  exact hs.hasSum

/-- **The dependence of `a` on `ζ`** (from Step B of v64 §4 at two points): for
`ζ, ζ', pζ, pζ' ∉ Q^ℤ`,
`a(ζ) − a(ζ') = [m(1, Q, ζ) − m(1, Q, ζ')]/Π − S₁·[m(p, Q, ζ) − m(p, Q, ζ')]/(Q; Q)∞`. -/
theorem n18_a_sub (hp0 : p ≠ 0) (hp : ‖p‖ < 1) {ζ ζ' : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ (p ^ 2) ^ k) (hpζ : ∀ k : ℤ, p * ζ ≠ (p ^ 2) ^ k) (hζ0' : ζ' ≠ 0)
    (hζ' : ∀ k : ℤ, ζ' ≠ (p ^ 2) ^ k) (hpζ' : ∀ k : ℤ, p * ζ' ≠ (p ^ 2) ^ k) :
    n18_a p ζ - n18_a p ζ' =
      (n14_m 1 (p ^ 2) ζ - n14_m 1 (p ^ 2) ζ') / qPochhammerInf p (p ^ 2) -
        n18_S1 p * (n14_m p (p ^ 2) ζ - n14_m p (p ^ 2) ζ') / qPochhammerInf (p ^ 2) (p ^ 2) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have h := ((n18_hasSum_stepB hp0 hp hζ0 hζ hpζ).2.sub
    (n18_hasSum_stepB hp0 hp hζ0' hζ' hpζ').2)
  have h2 := (n18_hasSum_S1 hp0 hp).mul_right (n14_m p (p ^ 2) ζ - n14_m p (p ^ 2) ζ')
  have h3 := h.unique (h2.congr_fun fun j ↦ ?_)
  · field_simp
    field_simp at h3
    linear_combination -h3
  · change n18_c p j * appellLerch ((p ^ 2) ^ j * p) (p ^ 2) ζ -
      n18_c p j * appellLerch ((p ^ 2) ^ j * p) (p ^ 2) ζ' = _ * _ * (appellLerch p (p ^ 2) ζ -
        appellLerch p (p ^ 2) ζ')
    rw [appellLerch_pow_mul hQ0 hQ hp0 hζ0 hζ hpζ, appellLerch_pow_mul hQ0 hQ hp0 hζ0' hζ' hpζ']
    ring

/-- `−1/p ∉ Q^ℤ`. -/
theorem n18_neg_inv_ne (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) : -p⁻¹ ≠ (p ^ 2) ^ k := fun h ↦ by
  refine mul_neg_one_ne_sq_zpow hp0 hp (k + 1) ?_
  rw [zpow_add_one₀ (n18_sq_ne_zero hp0), ← h]
  field_simp

/-- `e₁ = Π·e₂`: `(p; p)∞ = (p; p²)∞(p²; p²)∞`. -/
theorem n18_e1_eq (hp : ‖p‖ < 1) :
    qPochhammerInf p p = qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) := by
  rw [qPochhammerInf_even_mul_odd hp p, ← pow_two]

/-- `φ(−p) = Π²·(Q; Q)∞`. -/
theorem n18_phi_neg (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n14_phi (-p) = qPochhammerInf p (p ^ 2) ^ 2 * qPochhammerInf (p ^ 2) (p ^ 2) := by
  rw [n14_phi_eq (neg_ne_zero.mpr hp0) (by rwa [norm_neg]), neg_neg, neg_sq]
  exact jTheta_sq_self hp0

/-- The value of Lemma P19 (v64): `a(−1/p) − a(−1) = −φ(−p)⁴/(4Π(Q; Q)∞³)`. -/
theorem n18_a_neg_inv_sub (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n18_a p (-p⁻¹) - n18_a p (-1) =
      -(n14_phi (-p) ^ 4 /
        (4 * qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) ^ 3)) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hn1 := neg_one_ne_zpow (q := p ^ 2) two_ne_zero hQ
  have hz0 : -p⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hp0)
  have hz := n18_neg_inv_ne hp0 hp
  have hpz : ∀ k : ℤ, p * -p⁻¹ ≠ (p ^ 2) ^ k := fun k ↦ by
    rw [show p * -p⁻¹ = -1 by field_simp]; exact hn1 k
  have hp1 := mul_neg_one_ne_sq_zpow hp0 hp
  have hnp0 : -p ≠ 0 := neg_ne_zero.mpr hp0
  have hnp : ∀ k : ℤ, -p ≠ (p ^ 2) ^ k := fun k ↦ by
    rw [show -p = p * -1 by ring]; exact hp1 k
  have h := n18_a_sub hp0 hp hz0 hz hpz h1 hn1 hp1
  -- the term with `m(p, Q, ·)` vanishes
  have e1 : n14_m p (p ^ 2) (-p⁻¹) - n14_m p (p ^ 2) (-1) = 0 := by
    change appellLerch p (p ^ 2) (-p⁻¹) - appellLerch p (p ^ 2) (-1) = 0
    rw [appellLerch_sub hQ0 hQ hp0 h1 hz0 hn1 hz hp1 hpz,
      show p * -1 * -p⁻¹ = 1 by field_simp, jTheta_one hQ]
    simp
  -- the term with `m(1, Q, ·)` is a difference of two values of `P`
  have e2 : n14_m 1 (p ^ 2) (-p⁻¹) - n14_m 1 (p ^ 2) (-1) =
      -(n14_phi (-p) ^ 4 / 4) / qPochhammerInf (p ^ 2) (p ^ 2) ^ 3 := by
    change appellLerch 1 (p ^ 2) (-p⁻¹) - appellLerch 1 (p ^ 2) (-1) = _
    have h3 := n14_P_neg_one_sub (r := -p) hnp0 (by rwa [norm_neg])
    rw [neg_sq, n14_P_eq hQ0 hQ h1 hn1, n14_P_eq hQ0 hQ hnp0 hnp] at h3
    rw [appellLerch_one_sub_eq_weierP hQ0 hQ h1 hz0 hn1 hz, show -p⁻¹ = (-p)⁻¹ by field_simp,
      weierP_inv hQ0 hnp0, ← h3]
    ring
  rw [h, e1, e2]
  field_simp
  ring

/-- **Lemma P19, the value** (v64): `a(−1/p) − a(−1) = −e₁⁷/(4e₂⁶)`, `e_k = (p^k; p^k)∞`. -/
theorem n18_a_neg_inv_sub_eta (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n18_a p (-p⁻¹) - n18_a p (-1) =
      -(qPochhammerInf p p ^ 7 / (4 * qPochhammerInf (p ^ 2) (p ^ 2) ^ 6)) := by
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
  rw [n18_a_neg_inv_sub hp0 hp, n18_phi_neg hp0 hp, n18_e1_eq hp]
  field_simp

/-- `S[θ] = −Σ_{j≥0} p^{2j²+3j+1}θ_j/((Q; Q)_j(1 − p^{2j+1}))` (v59, in the base `p` of v64). -/
noncomputable def n18_Stheta (p : ℂ) : ℂ :=
  -∑' j : ℕ, p ^ (2 * j ^ 2 + 3 * j + 1) * n14_theta p j /
    (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1)))

/-- `Δ = S[θ]/(Π·(Q; Q)∞)` (v59, in the base `p` of v64). -/
noncomputable def n18_Delta (p : ℂ) : ℂ :=
  n18_Stheta p / (qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2))

/-- **Step B** of the proof of Theorem 47 (v64 §4): the series of `S[θ]` converges and
`Δ = −2·m(1, Q, −1)/Π² + 2·a(−1)/Π`. -/
theorem n18_stepB (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Summable (fun j : ℕ ↦ p ^ (2 * j ^ 2 + 3 * j + 1) * n14_theta p j /
      (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1)))) ∧
    n18_Delta p = -2 * n14_frakm (p ^ 2) / qPochhammerInf p (p ^ 2) ^ 2 +
      2 * n18_a p (-1) / qPochhammerInf p (p ^ 2) := by
  have hQ0 := n18_sq_ne_zero hp0
  have hQ := n18_norm_sq_lt hp
  have hJ : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hPi : qPochhammerInf p (p ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero _ hQ (n18_mul_pow_ne_one hp)
  have h := ((n18_hasSum_stepB hp0 hp (by norm_num : (-1 : ℂ) ≠ 0)
    (neg_one_ne_zpow two_ne_zero hQ) (mul_neg_one_ne_sq_zpow hp0 hp)).2).mul_left 2
  have h2 : HasSum (fun j : ℕ ↦ p ^ (2 * j ^ 2 + 3 * j + 1) * n14_theta p j /
      (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1))))
      (2 * (qPochhammerInf (p ^ 2) (p ^ 2) *
        (n14_m 1 (p ^ 2) (-1) / qPochhammerInf p (p ^ 2) - n18_a p (-1)))) := by
    refine h.congr_fun fun j ↦ ?_
    have hθ := (n14_lemmaP17 hp0 hp).2.2 j
    have hpj : p ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hp0
    have hs : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    have e : (p ^ 2) ^ j.choose 2 * p ^ j = p ^ (j ^ 2) := by
      rw [← pow_mul, ← pow_add]; congr 1
      have := add_two_mul_choose_two j
      omega
    rw [show p ^ (2 * j ^ 2 + 3 * j + 1) * n14_theta p j /
        (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1))) =
        p ^ (2 * j ^ 2 + 3 * j + 1) / (qPochhammer (p ^ 2) (p ^ 2) j * (1 - p ^ (2 * j + 1))) *
          n14_theta p j by ring, ← n18_c_mul hp j, hθ,
      show (p ^ 2) ^ j * p = p ^ (2 * j + 1) by rw [← pow_mul, ← pow_succ], ← e]
    have hs2 : (-1 : ℂ) ^ (j * 2) = 1 := by rw [pow_mul']; norm_num
    field_simp
    linear_combination (n18_c p j * n14_m (p ^ (2 * j + 1)) (p ^ 2) (-1)) * hs2
  refine ⟨h2.summable, ?_⟩
  rw [n18_Delta, n18_Stheta, h2.tsum_eq]
  field_simp
  ring

end MockTheta.N18
