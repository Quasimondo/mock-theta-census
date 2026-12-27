module

public import QSeries.AppellLerch.NegDegree
public import QSeries.AppellLerch.KroneckerSum
public import QSeries.AppellLerch.RankBilateral
public import QSeries.AppellLerch.ThetaCube
public import QSeries.AppellLerch.ThetaPairProduct
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The Lambert series of the universal mock theta function `g₃`

For `q ∈ ℂ`, `0 < |q| < 1`, and `x ≠ 0` with `x ∉ q^ℤ`, the universal mock theta function
`g₃(x, q) = Σ_{n≥0} q^{n(n+1)}/((x; q)_{n+1}(q/x; q)_{n+1})` (`g3Ser`) satisfies

`(q; q)_∞·g₃(x, q) = Σ_{n∈ℤ} (−1)ⁿq^{3n(n+1)/2}/(1 − qⁿx)`   (`qPochhammerInf_mul_g3Ser`),

and, if moreover `x³ ∉ (q³)^ℤ`, splitting `1/(1 − u) = (1 + u + u²)/(1 − u³)`,

`(q; q)_∞·g₃(x, q) = S(x³, q³, q³) + x·S(x³/q, q³, q⁴) + x²·S(x³/q², q³, q⁵)`

with the Appell–Lerch series `S = alSum` (`qPochhammerInf_mul_g3Ser_eq_alSum`; this is
Hickerson–Mortenson's Proposition 3.2 up to changes of `z`).

## Proof

Multiplied by `j(x; q)` both sides become holomorphic on `ℂ ∖ {0}`:
`j(x)·g₃(x)/(q)_∞ = Σ q^{n(n+1)}(xq^{n+1})_∞(q^{n+2}/x)_∞` (`g3Ent`) and
`j(x)·Σ cₙ/(1 − qⁿx) = Σ cₙ·jDiv q n x` (`g3LamEnt`). The first satisfies
`G(qx) = x²G(x) + (1 + x)(x)_∞(q/x)_∞` by telescoping with
`Tₙ = (1 − x²)q^{n(n+1)}(xq^{n+1})_∞(q^{n+1}/x)_∞` (`g3Ent_mul_q`); the second
`L(qx) = x²L(x) + (q)_∞ j(x)(1 + x)` by an index shift, `1/(u³(1 − u)) = u⁻³ + u⁻² + u⁻¹ +
1/(1 − u)` and `j(1; q³) = 0`, `j(q; q³) = j(q²; q³) = (q)_∞` (`g3LamEnt_mul_q`). Hence
`D = (q)²_∞G − L` satisfies `D(qx) = x²D(x)` and vanishes (`eq_zero_of_mul_pow_dilation`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset Set QSeries.Identities QSeries.Analytic

noncomputable section

variable {q : ℂ}

/-- The universal mock theta function `g₃(x, q) = Σ_n q^{n(n+1)}/((x; q)_{n+1}(q/x; q)_{n+1})`. -/
def g3Ser (x q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1)) / (qPochhammer x q (n + 1) * qPochhammer (q / x) q (n + 1))

/-- The terms `q^{n(n+1)}(xq^{n+1}; q)_∞(q^{n+2}/x; q)_∞` of `j(x)g₃(x)/(q)_∞`. -/
def g3EntTerm (q x : ℂ) (n : ℕ) : ℂ :=
  q ^ (n * (n + 1)) *
    (qPochhammerInf (x * q ^ (n + 1)) q * qPochhammerInf (q / x * q ^ (n + 1)) q)

/-- `G(x) = Σ_n q^{n(n+1)}(xq^{n+1}; q)_∞(q^{n+2}/x; q)_∞`, holomorphic on `ℂ ∖ {0}`. -/
def g3Ent (q x : ℂ) : ℂ := ∑' n : ℕ, g3EntTerm q x n

/-- The coefficients `cₙ = (−1)ⁿq^{3n(n−1)/2}q^{3n} = (−1)ⁿq^{3n(n+1)/2}`. -/
def g3LamCoef (q : ℂ) (n : ℤ) : ℂ := (-1) ^ n * (q ^ 3) ^ zChoose2 n * (q ^ 3) ^ n

/-- The Lambert series `Σ_n cₙ/(1 − qⁿx)`. -/
def g3Lam (q x : ℂ) : ℂ := ∑' n : ℤ, g3LamCoef q n / (1 - q ^ n * x)

/-- `L(x) = Σ_n cₙ·j(x)/(1 − qⁿx)`, holomorphic on `ℂ ∖ {0}`. -/
def g3LamEnt (q x : ℂ) : ℂ := ∑' n : ℤ, g3LamCoef q n * jDiv q n x

/-! ### Bounds and holomorphy -/

lemma g3_norm_pow_le (hq : ‖q‖ < 1) (n : ℕ) : ‖q‖ ^ (n * (n + 1)) ≤ ‖q‖ ^ n :=
  pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right n (by omega))

lemma g3_summable_pow (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ ‖q‖ ^ (n * (n + 1)) :=
  (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le (fun _ ↦ by positivity)
    (g3_norm_pow_le hq)

/-- The bound of `g3EntTerm` on `a ≤ |x| ≤ b`. -/
theorem norm_g3EntTerm_le (hq : ‖q‖ < 1) {a b : ℝ} (ha : 0 < a) {x : ℂ} (h1 : a ≤ ‖x‖)
    (h2 : ‖x‖ ≤ b) (n : ℕ) :
    ‖g3EntTerm q x n‖ ≤ ‖q‖ ^ (n * (n + 1)) *
      (Real.exp (b / (1 - ‖q‖)) * Real.exp (‖q‖ / a / (1 - ‖q‖))) := by
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have hx : 0 < ‖x‖ := ha.trans_le h1
  have hqn : ‖q‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have e1 : ‖x * q ^ (n + 1)‖ ≤ b := by
    rw [norm_mul, norm_pow]
    calc ‖x‖ * ‖q‖ ^ (n + 1) ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hqn hx.le
      _ ≤ b := by linarith
  have e2 : ‖q / x * q ^ (n + 1)‖ ≤ ‖q‖ / a := by
    rw [norm_mul, norm_div, norm_pow]
    calc ‖q‖ / ‖x‖ * ‖q‖ ^ (n + 1) ≤ ‖q‖ / ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left hqn (by positivity)
      _ ≤ ‖q‖ / a := by rw [mul_one]; exact div_le_div_of_nonneg_left (norm_nonneg q) ha h1
  rw [g3EntTerm, norm_mul, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity)
  · exact (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right e1 h1q.le))
  · exact (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right e2 h1q.le))

theorem summable_norm_g3EntTerm (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    Summable fun n ↦ ‖g3EntTerm q x n‖ :=
  ((g3_summable_pow hq).mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ norm_g3EntTerm_le hq (norm_pos_iff.mpr hx) le_rfl le_rfl n

lemma g3_annulus (u0 : ℂ) (hu0 : u0 ≠ 0) :
    IsOpen {u : ℂ | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} ∧
      {u : ℂ | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} ⊆ {0}ᶜ ∧
      u0 ∈ {u : ℂ | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} := by
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const), fun u hu h0 ↦ ?_,
      ⟨by linarith, by linarith⟩⟩
  rw [mem_singleton_iff] at h0
  subst h0
  have := hu.1
  rw [norm_zero] at this
  linarith

/-- `G` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_g3Ent (hq : ‖q‖ < 1) : DifferentiableOn ℂ (g3Ent q) {0}ᶜ := by
  intro u0 hu0
  obtain ⟨hUo, hUsub, hmem⟩ := g3_annulus u0 hu0
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  have hP := differentiable_qPochhammerInf hq
  have hdiv : DifferentiableOn ℂ (fun u : ℂ ↦ q / u) {0}ᶜ :=
    (differentiableOn_const q).div differentiableOn_id fun x hx ↦ hx
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (U := {u : ℂ | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖}) (F := fun (n : ℕ) (u : ℂ) ↦ g3EntTerm q u n)
    ((g3_summable_pow hq).mul_right _)
    (fun n ↦ by
      refine (differentiableOn_const _).mul (DifferentiableOn.mul ?_ ?_)
      · exact (hP.comp (differentiable_id.mul_const _)).differentiableOn
      · exact (hP.comp_differentiableOn (hdiv.mul_const _)).mono hUsub) hUo
    (fun n u hu ↦ norm_g3EntTerm_le (a := ‖u0‖ / 2) (b := 2 * ‖u0‖) hq (by positivity)
      hu.1.le hu.2.le n)
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

lemma g3LamCoef_norm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖g3LamCoef q n‖ := by
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3' : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  refine (summable_norm_jTheta_term hq3 hq3' hq3).congr fun n ↦ ?_
  rw [g3LamCoef, norm_mul, norm_mul, norm_mul, norm_zpow (-1 : ℂ), norm_neg, norm_one, one_zpow,
    one_mul]

/-- `L` is holomorphic on `ℂ ∖ {0}`. -/
theorem differentiableOn_g3LamEnt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (g3LamEnt q) {0}ᶜ := by
  intro u0 hu0
  obtain ⟨hUo, hUsub, hmem⟩ := g3_annulus u0 hu0
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  set C : ℝ := (1 + ‖q‖ / (‖u0‖ / 2)) * Real.exp (2 * ‖u0‖ / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / (‖u0‖ / 2) / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ with hC
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (U := {u : ℂ | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖})
    (F := fun (n : ℤ) (u : ℂ) ↦ g3LamCoef q n * jDiv q n u)
    ((g3LamCoef_norm hq0 hq).mul_right C)
    (fun n ↦ (differentiableOn_const _).mul ((differentiableOn_jDiv hq n).mono hUsub)) hUo
    (fun n u hu ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_jDiv_le hq (by positivity) hu.1.le hu.2.le n)
        (norm_nonneg _))
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-! ### The functional equation of `G` -/

/-- The telescoping terms `Tₙ = (1 − x²)q^{n(n+1)}(xq^{n+1}; q)_∞(q^{n+1}/x; q)_∞`. -/
def g3T (q x : ℂ) (n : ℕ) : ℂ :=
  (1 - x ^ 2) * q ^ (n * (n + 1)) *
    (qPochhammerInf (x * q ^ (n + 1)) q * qPochhammerInf (q ^ (n + 1) / x) q)

lemma g3T_eq (hq : ‖q‖ < 1) (x : ℂ) (n : ℕ) :
    g3T q x n = (1 - x ^ 2) * (1 - q ^ (n + 1) / x) * g3EntTerm q x n := by
  rw [g3T, g3EntTerm, qPochhammerInf_eq_one_sub_mul (q ^ (n + 1) / x) hq,
    show q ^ (n + 1) / x * q = q / x * q ^ (n + 1) by ring]
  ring

lemma g3EntTerm_sub (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) (n : ℕ) :
    g3EntTerm q (q * x) n - x ^ 2 * g3EntTerm q x n = g3T q x n - g3T q x (n + 1) := by
  set P1 := qPochhammerInf (x * q ^ (n + 2)) q
  set P2 := qPochhammerInf (q ^ (n + 2) / x) q
  have a1 : qPochhammerInf (q * x * q ^ (n + 1)) q = P1 := by
    congr 1; ring
  have a2 : qPochhammerInf (q / (q * x) * q ^ (n + 1)) q = (1 - q ^ (n + 1) / x) * P2 := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq]
    congr 1
    · congr 1; field_simp
    · congr 1; field_simp; ring
  have a3 : qPochhammerInf (x * q ^ (n + 1)) q = (1 - x * q ^ (n + 1)) * P1 := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq]; congr 2; ring
  have a4 : qPochhammerInf (q / x * q ^ (n + 1)) q = P2 := by congr 1; ring
  have a5 : qPochhammerInf (q ^ (n + 1) / x) q = (1 - q ^ (n + 1) / x) * P2 := by
    rw [qPochhammerInf_eq_one_sub_mul _ hq]; congr 2; ring
  have a6 : qPochhammerInf (x * q ^ (n + 1 + 1)) q = P1 := rfl
  have a7 : qPochhammerInf (q ^ (n + 1 + 1) / x) q = P2 := rfl
  have e : q ^ ((n + 1) * (n + 1 + 1)) = q ^ (n * (n + 1)) * (q ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  simp only [g3EntTerm, g3T]
  rw [a1, a2, a3, a4, a5, a6, a7, e]
  field_simp
  ring

lemma g3_tendsto_pow_div (hq : ‖q‖ < 1) (x : ℂ) :
    Tendsto (fun n : ℕ ↦ q ^ (n + 1) / x) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  simpa using h.div_const x

/-- **The functional equation of `G`**: `G(qx) = x²G(x) + (1 + x)(x; q)_∞(q/x; q)_∞`. -/
theorem g3Ent_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    g3Ent q (q * x) =
      x ^ 2 * g3Ent q x + (1 + x) * qPochhammerInf x q * qPochhammerInf (q / x) q := by
  have s1 : Summable (g3EntTerm q x) := (summable_norm_g3EntTerm hq hx).of_norm
  have s0 : Summable (g3EntTerm q (q * x)) :=
    (summable_norm_g3EntTerm hq (mul_ne_zero hq0 hx)).of_norm
  have hT : Tendsto (g3T q x) atTop (𝓝 0) := by
    have h1 := s1.tendsto_atTop_zero
    have h2 := ((tendsto_const_nhds (x := (1 : ℂ))).sub (g3_tendsto_pow_div hq x))
    have h3 := ((tendsto_const_nhds (x := 1 - x ^ 2)).mul h2).mul h1
    simp only [sub_zero, mul_one, mul_zero] at h3
    exact h3.congr fun n ↦ (g3T_eq hq x n).symm
  have hs := (s0.sub (s1.mul_left (x ^ 2)))
  have hsum := hasSum_sub_succ_of_tendsto hT (hs.congr fun n ↦ g3EntTerm_sub hq0 hq hx n)
  have e := (s0.hasSum.sub (s1.hasSum.mul_left (x ^ 2))).unique
    (hsum.congr_fun fun n ↦ g3EntTerm_sub hq0 hq hx n)
  rw [g3Ent, g3Ent]
  rw [sub_zero, g3T] at e
  rw [qPochhammerInf_eq_one_sub_mul x hq]
  simp only [zero_add, mul_one, pow_one, pow_zero] at e
  linear_combination e

/-! ### The functional equation of `L` -/

lemma g3_pow_zpow_comm (q : ℂ) (n : ℕ) (m : ℤ) : (q ^ n) ^ m = (q ^ m) ^ n := by
  rw [← zpow_natCast q n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma g3_zc2_succ (u : ℤ) : zChoose2 (u + 1) = zChoose2 u + u := by
  have h1 := zChoose2_mul_two (u + 1); have h2 := zChoose2_mul_two u
  have : zChoose2 (u + 1) * 2 = (zChoose2 u + u) * 2 := by linear_combination h1 - h2
  omega

lemma g3LamCoef_pred (hq0 : q ≠ 0) (m : ℤ) :
    g3LamCoef q (m - 1) = -(g3LamCoef q m * (q ^ 3) ^ (-m)) := by
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have e := g3_zc2_succ (m - 1)
  rw [sub_add_cancel] at e
  simp only [g3LamCoef]
  rw [e, zpow_add₀ hq3, zpow_sub_one₀ hq3, zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_neg]
  have h1 : ((q ^ 3) ^ m) ≠ 0 := zpow_ne_zero _ hq3
  field_simp

lemma g3LamCoef_mul_zpow (hq0 : q ≠ 0) (k i : ℕ) (hki : k + i = 3) (m : ℤ) :
    g3LamCoef q m * (q ^ i) ^ (-m) = (-1) ^ m * (q ^ 3) ^ zChoose2 m * (q ^ k) ^ m := by
  have ht : q ^ m ≠ 0 := zpow_ne_zero _ hq0
  simp only [g3LamCoef]
  rw [zpow_neg]
  simp only [g3_pow_zpow_comm]
  rw [← hki, pow_add]
  field_simp
  ring

lemma g3_hasSum_coef (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k i : ℕ) (hki : k + i = 3) :
    HasSum (fun m ↦ g3LamCoef q m * (q ^ i) ^ (-m)) (jTheta (q ^ 3) (q ^ k)) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  exact (hasSum_jTheta (pow_ne_zero 3 hq0) hq3 (pow_ne_zero k hq0)).congr_fun
    fun m ↦ g3LamCoef_mul_zpow hq0 k i hki m

lemma g3_pf (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) (m : ℤ) :
    (q ^ 3) ^ (-m) * jDiv q m x = x ^ 3 * jDiv q m x +
      jTheta q x * ((q ^ 3) ^ (-m) + x * (q ^ 2) ^ (-m) + x ^ 2 * (q ^ 1) ^ (-m)) := by
  have h := one_sub_mul_jDiv hq0 hq m hx
  have ht : q ^ m ≠ 0 := zpow_ne_zero _ hq0
  rw [← h, zpow_neg, zpow_neg, zpow_neg, g3_pow_zpow_comm, g3_pow_zpow_comm, g3_pow_zpow_comm]
  field_simp
  ring

lemma g3_summable_lam (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    Summable fun m : ℤ ↦ g3LamCoef q m * jDiv q m x := by
  have hx' := norm_pos_iff.mpr hx
  refine Summable.of_norm (((g3LamCoef_norm hq0 hq).mul_right ((1 + ‖q‖ / ‖x‖) *
    Real.exp (‖x‖ / (1 - ‖q‖)) ^ 2 * Real.exp (‖q‖ / ‖x‖ / (1 - ‖q‖)) ^ 2 *
      ‖qPochhammerInf q q‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_jDiv_le hq hx' le_rfl le_rfl m) (norm_nonneg _)

/-- **The functional equation of `L`**: `L(qx) = x²L(x) + (q; q)_∞ j(x)(1 + x)`. -/
theorem g3LamEnt_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    g3LamEnt q (q * x) = x ^ 2 * g3LamEnt q x + qPochhammerInf q q * jTheta q x * (1 + x) := by
  set F : ℤ → ℂ := fun m ↦ g3LamCoef q (m - 1) * -(jDiv q m x / x) with hF
  have e1 : g3LamEnt q (q * x) = ∑' n : ℤ, F (n + 1) := by
    rw [g3LamEnt]
    refine tsum_congr fun n ↦ ?_
    rw [jDiv_mul_q hq0 hq n hx, hF]
    simp only [add_sub_cancel_right]
  have e2 : ∑' n : ℤ, F (n + 1) = ∑' n : ℤ, F n := (Equiv.addRight (1 : ℤ)).tsum_eq F
  have hS : HasSum (fun m ↦ (q ^ 3) ^ (-m) * (g3LamCoef q m * jDiv q m x))
      (x ^ 3 * g3LamEnt q x + jTheta q x * (jTheta (q ^ 3) (q ^ 0) +
        x * jTheta (q ^ 3) (q ^ 1) + x ^ 2 * jTheta (q ^ 3) (q ^ 2))) := by
    have h0 := g3_hasSum_coef hq0 hq 0 3 (by norm_num)
    have h1 := g3_hasSum_coef hq0 hq 1 2 (by norm_num)
    have h2 := g3_hasSum_coef hq0 hq 2 1 (by norm_num)
    have hL := (g3_summable_lam hq0 hq hx).hasSum
    have hsum := ((hL.mul_left (x ^ 3)).add (h0.mul_left (jTheta q x))).add
      ((h1.mul_left (jTheta q x * x)).add (h2.mul_left (jTheta q x * x ^ 2)))
    convert hsum.congr_fun fun m ↦ ?_ using 1
    · rw [g3LamEnt]; ring
    · have hp := g3_pf hq0 hq hx m
      linear_combination (g3LamCoef q m) * hp
  have e3 : ∑' n : ℤ, F n = (x ^ 3 * g3LamEnt q x + jTheta q x * (jTheta (q ^ 3) (q ^ 0) +
        x * jTheta (q ^ 3) (q ^ 1) + x ^ 2 * jTheta (q ^ 3) (q ^ 2))) / x := by
    rw [← hS.tsum_eq, ← tsum_div_const]
    refine tsum_congr fun m ↦ ?_
    rw [hF]
    simp only
    rw [g3LamCoef_pred hq0]
    ring
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  rw [e1, e2, e3, pow_zero, jTheta_one hq3, pow_one, jTheta_cube_self hq0 hq,
    jTheta_cube_sq hq0 hq]
  field_simp
  ring

/-! ### Vanishing of `D = (q)²_∞G − L` -/

theorem g3_D_eq_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    qPochhammerInf q q ^ 2 * g3Ent q x - g3LamEnt q x = 0 := by
  set D : ℂ → ℂ := fun x ↦ qPochhammerInf q q ^ 2 * g3Ent q x - g3LamEnt q x with hD
  have hDd : DifferentiableOn ℂ D {0}ᶜ :=
    ((differentiableOn_g3Ent hq).const_mul _).sub (differentiableOn_g3LamEnt hq0 hq)
  have hfe : ∀ x : ℂ, x ≠ 0 → D (q * x) = 1 * x ^ 2 * D x := by
    intro v hv
    simp only [hD]
    rw [g3Ent_mul_q hq0 hq hv, g3LamEnt_mul_q hq0 hq hv, jTheta]
    ring
  exact eq_zero_of_mul_pow_dilation hq0 hq (n := 2) (by norm_num) hDd hfe hx

/-! ### The Lambert series -/

lemma g3_poch_ne_zero (hq : ‖q‖ < 1) {a : ℂ} (h : qPochhammerInf a q ≠ 0) (m : ℕ) :
    qPochhammer a q m ≠ 0 := fun h0 ↦ h (by
  rw [qPochhammerInf_eq_qPochhammer_mul a hq m, h0, zero_mul])

/-- **The Lambert series of `g₃`**: `(q; q)_∞ g₃(x, q) = Σ_{n∈ℤ} (−1)ⁿq^{3n(n+1)/2}/(1 − qⁿx)` for
`x ≠ 0`, `x ∉ q^ℤ`. -/
theorem qPochhammerInf_mul_g3Ser (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ q ^ k) : qPochhammerInf q q * g3Ser x q = g3Lam q x := by
  have hj := jTheta_ne_zero hq0 hq hx hxq
  have h1 : qPochhammerInf x q ≠ 0 := fun h ↦ hj (by rw [jTheta, h]; ring)
  have h2 : qPochhammerInf (q / x) q ≠ 0 := fun h ↦ hj (by rw [jTheta, h]; ring)
  have hJ : qPochhammerInf q q ≠ 0 := fun h ↦ hj (by rw [jTheta, h]; ring)
  have hk : ∀ k : ℤ, 1 - q ^ k * x ≠ 0 := fun k h ↦ hxq (-k) (by
    rw [zpow_neg]; field_simp; linear_combination -h)
  have eG : g3Ent q x = qPochhammerInf x q * qPochhammerInf (q / x) q * g3Ser x q := by
    rw [g3Ser, ← tsum_mul_left, g3Ent]
    refine tsum_congr fun n ↦ ?_
    have a1 := g3_poch_ne_zero hq h1 (n + 1)
    have a2 := g3_poch_ne_zero hq h2 (n + 1)
    rw [g3EntTerm, qPochhammerInf_eq_qPochhammer_mul x hq (n + 1),
      qPochhammerInf_eq_qPochhammer_mul (q / x) hq (n + 1)]
    field_simp
  have eL : g3LamEnt q x = jTheta q x * g3Lam q x := by
    rw [g3Lam, ← tsum_mul_left, g3LamEnt]
    refine tsum_congr fun n ↦ ?_
    have h := one_sub_mul_jDiv hq0 hq n hx
    rw [← h]
    field_simp [hk n]
  have hD := g3_D_eq_zero hq0 hq hx
  rw [eG, eL, jTheta] at hD
  have hP : qPochhammerInf x q * qPochhammerInf (q / x) q * qPochhammerInf q q ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) hJ
  apply mul_left_cancel₀ hP
  linear_combination hD

/-! ### Splitting into three Appell–Lerch series -/

lemma g3_alTerm_sum (hq0 : q ≠ 0) {x : ℂ}
    (hx3 : ∀ k : ℤ, x ^ 3 * q ^ 3 ≠ (q ^ 3) ^ k) (n : ℤ) :
    alTerm (x ^ 3) (q ^ 3) (q ^ 3) n + x * alTerm (x ^ 3 / q) (q ^ 3) (q ^ 4) n +
      x ^ 2 * alTerm (x ^ 3 / q ^ 2) (q ^ 3) (q ^ 5) n = g3LamCoef q n / (1 - q ^ n * x) := by
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have ht : q ^ n ≠ 0 := zpow_ne_zero _ hq0
  have hd3 : 1 - (q ^ n) ^ 3 * x ^ 3 ≠ 0 := fun h ↦ hx3 (1 - n) (by
    rw [zpow_sub₀ hq3, zpow_one, g3_pow_zpow_comm]
    field_simp
    linear_combination -h)
  have hd : 1 - q ^ n * x ≠ 0 := fun h ↦ hd3 (by
    linear_combination (1 + q ^ n * x + (q ^ n * x) ^ 2) * h)
  simp only [alTerm, g3LamCoef]
  rw [zpow_sub_one₀ hq3]
  simp only [g3_pow_zpow_comm]
  have e1 : 1 - (q ^ n) ^ 3 * (q ^ 3)⁻¹ * x ^ 3 * q ^ 3 = 1 - (q ^ n) ^ 3 * x ^ 3 := by
    field_simp
  have e2 : 1 - (q ^ n) ^ 3 * (q ^ 3)⁻¹ * (x ^ 3 / q) * q ^ 4 = 1 - (q ^ n) ^ 3 * x ^ 3 := by
    field_simp
  have e3 : 1 - (q ^ n) ^ 3 * (q ^ 3)⁻¹ * (x ^ 3 / q ^ 2) * q ^ 5 =
      1 - (q ^ n) ^ 3 * x ^ 3 := by
    field_simp
  rw [e1, e2, e3]
  field_simp
  ring

/-- **The Lambert series of `g₃` as three Appell–Lerch series**: for `x ≠ 0` with
`x³ ∉ (q³)^ℤ`, `Σ cₙ/(1 − qⁿx) = S(x³, q³, q³) + x·S(x³/q, q³, q⁴) + x²·S(x³/q², q³, q⁵)`. -/
theorem g3Lam_eq_alSum (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hx3 : ∀ k : ℤ, x ^ 3 * q ^ 3 ≠ (q ^ 3) ^ k) :
    g3Lam q x = alSum (x ^ 3) (q ^ 3) (q ^ 3) + x * alSum (x ^ 3 / q) (q ^ 3) (q ^ 4) +
      x ^ 2 * alSum (x ^ 3 / q ^ 2) (q ^ 3) (q ^ 5) := by
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3' : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hx3' : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have h1 := hasSum_alTerm hq3 hq3' hx3' hq3 hx3
  have h2 := hasSum_alTerm hq3 hq3' (div_ne_zero hx3' hq0) (pow_ne_zero 4 hq0)
    (fun k h ↦ hx3 k (by rw [← h]; field_simp))
  have h3 := hasSum_alTerm hq3 hq3' (div_ne_zero hx3' (pow_ne_zero 2 hq0)) (pow_ne_zero 5 hq0)
    (fun k h ↦ hx3 k (by rw [← h]; field_simp))
  exact (((h1.add (h2.mul_left x)).add (h3.mul_left (x ^ 2))).congr_fun
    fun n ↦ (g3_alTerm_sum hq0 hx3 n).symm).tsum_eq.symm ▸ rfl

/-- `(q; q)_∞ g₃(x, q) = S(x³, q³, q³) + x·S(x³/q, q³, q⁴) + x²·S(x³/q², q³, q⁵)` for `x ≠ 0` with
`x³ ∉ (q³)^ℤ` (Hickerson–Mortenson's Proposition 3.2 before the changes of `z`). -/
theorem qPochhammerInf_mul_g3Ser_eq_alSum (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hx3 : ∀ k : ℤ, x ^ 3 * q ^ 3 ≠ (q ^ 3) ^ k) :
    qPochhammerInf q q * g3Ser x q = alSum (x ^ 3) (q ^ 3) (q ^ 3) +
      x * alSum (x ^ 3 / q) (q ^ 3) (q ^ 4) + x ^ 2 * alSum (x ^ 3 / q ^ 2) (q ^ 3) (q ^ 5) := by
  rw [qPochhammerInf_mul_g3Ser hq0 hq hx (fun k h ↦ hx3 (k + 1) (by
    rw [h, zpow_add_one₀ (pow_ne_zero 3 hq0), g3_pow_zpow_comm])), g3Lam_eq_alSum hq0 hq hx hx3]

end

end QSeries.AppellLerch
