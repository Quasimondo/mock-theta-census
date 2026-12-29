module

public import MockTheta.N77AL2T344
public import QSeries.Analytic.DiscConeSqHolo
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# The series of Theorem 344 (iii) of v293 and the algebra at the fixed point `c₀ = −x/2`

Notation of v293 §0, §4 and of `MockTheta.N77AL2Ser`; `h = Q^{1/2}`.

* `n77_al4_U0`, `n77_al4_U1`: the double sums of v293 §0,
  `U₀ = Σ_{j>m≥0} h^{j²+2jm−m²+2j−2m−1}/(h²; h²)_j`, `U₁ = Σ_{j>m≥0} h^{j²+2jm−m²+2j−1}/(h²; h²)_j`
  (series in `h = Q^{1/2}`), holomorphic on the unit disc;
* `n77_al4_F`: `𝔣(h) = (−h²; h²)_∞(h; h²)_∞[G H + h G U₁ − H U₀] − ½[H A(−h) + G B(−h)]`
  (`G`, `H` at `h²`), holomorphic on the unit disc (`n77_al4_F_diff`);
* `n77_al4_Q0_a`, `n77_al4_Q0_b`: `𝒬₀^{c₀}(1 − x/2) = −iQ^{1/8}U₀`, `𝒬₀^{c₀}(1 + x/2) = −iQ^{5/8}U₁`
  at `c₀ = −x/2` (v293 §4, (iii));
* `n77_al4_rA`: `r̂₀·𝒜 = −i·Q^{1/2}·[G H + Q^{1/2} G U₁ − H U₀]/(−P; P²)_∞` at `a₁ = 1`;
* `n77_al4_eta`: `(−P; P²)_∞·(−Q; Q)_∞·(Q^{1/2}; Q)_∞ = P^{1/24}Q^{−1/48}` (v293 §4).
-/

@[expose] public section

open Complex Set Filter Topology Metric Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N27 MockTheta.N28 MockTheta.N73 QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-- `U₀ = Σ_{j>m≥0} h^{j²+2jm−m²+2j−2m−1}/(h²; h²)_j` (v293 §0, `h = Q^{1/2}`). -/
def n77_al4_U0 (h : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j, h ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1) / (h ^ 2; h ^ 2)_j

/-- `U₁ = Σ_{j>m≥0} h^{j²+2jm−m²+2j−1}/(h²; h²)_j` (v293 §0, `h = Q^{1/2}`). -/
def n77_al4_U1 (h : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j, h ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1) / (h ^ 2; h ^ 2)_j

/-- `𝔣(h) = (−h²; h²)_∞(h; h²)_∞[G(h²)H(h²) + h·G(h²)U₁ − H(h²)U₀] − ½[H(h²)A(−h) + G(h²)B(−h)]`. -/
def n77_al4_F (h : ℂ) : ℂ :=
  (-(h ^ 2); h ^ 2)_∞ * (h; h ^ 2)_∞ * (n77_al2_G (h ^ 2) * n77_al2_H (h ^ 2) +
      h * n77_al2_G (h ^ 2) * n77_al4_U1 h - n77_al2_H (h ^ 2) * n77_al4_U0 h) -
    (n77_al2_H (h ^ 2) * n73a_falseA (-h) + n77_al2_G (h ^ 2) * n73a_falseB (-h)) / 2

lemma n77_al4_cone_le {j m : ℕ} (hm : m < j) :
    m ^ 2 + 2 * m + 1 + j * (j - 1) ≤ j ^ 2 + 2 * j * m + 2 * j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : m ≤ k := by omega
  nlinarith

lemma n77_al4_choose_le {j m : ℕ} (hm : m < j) :
    2 * j.choose 2 ≤ j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1 := by
  have h1 := n77_al4_cone_le hm
  have h2 : 2 * j.choose 2 ≤ j * (j - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_le _ _
  omega

lemma n77_al4_U0_diff : DifferentiableOn ℂ n77_al4_U0 (ball 0 1) :=
  differentiableOn_tsum_cone_sq _ fun _ _ hm ↦ n77_al4_choose_le hm

lemma n77_al4_U1_diff : DifferentiableOn ℂ n77_al4_U1 (ball 0 1) :=
  differentiableOn_tsum_cone_sq _ fun _ _ hm ↦ (n77_al4_choose_le hm).trans (by omega)

lemma n77_al4_neg_mapsTo : MapsTo (fun h : ℂ ↦ -h) (ball 0 1) (ball 0 1) := fun h hh ↦ by
  rw [mem_ball_zero_iff] at hh ⊢; rwa [norm_neg]

/-- `𝔣` is holomorphic on the unit disc. -/
theorem n77_al4_F_diff : DifferentiableOn ℂ n77_al4_F (ball 0 1) := by
  have hN : DifferentiableOn ℂ (fun h : ℂ ↦ (-(h ^ 2); h ^ 2)_∞) (ball 0 1) :=
    differentiableOn_qPochhammerInf_neg.comp (differentiable_pow 2).differentiableOn
      n77_al2_sq_mapsTo
  have hK : DifferentiableOn ℂ (fun h : ℂ ↦ (h; h ^ 2)_∞) (ball 0 1) := fun h hh ↦ by
    have h2 : ‖h ^ 2‖ < 1 := mem_ball_zero_iff.1 (n77_al2_sq_mapsTo hh)
    exact ((differentiableAt_qPochhammerInf_prod h2).comp h
      (f := fun h : ℂ ↦ (h, h ^ 2)) (by fun_prop)).differentiableWithinAt
  have hG := n77_al2_comp_sq n77_al2_G_diff
  have hH := n77_al2_comp_sq n77_al2_H_diff
  have hA : DifferentiableOn ℂ (fun h : ℂ ↦ n73a_falseA (-h)) (ball 0 1) :=
    n77_al2_A_diff.comp (differentiableOn_neg _) n77_al4_neg_mapsTo
  have hB : DifferentiableOn ℂ (fun h : ℂ ↦ n73a_falseB (-h)) (ball 0 1) :=
    n77_al2_B_diff.comp (differentiableOn_neg _) n77_al4_neg_mapsTo
  unfold n77_al4_F
  exact ((hN.mul hK).mul (((hG.mul hH).add ((differentiableOn_id.mul hG).mul
    n77_al4_U1_diff)).sub (hH.mul n77_al4_U0_diff))).sub
    (((hH.mul hA).add (hG.mul hB)).div_const 2)

/-! ### `𝒬₀` at the fixed point -/

lemma n77_al4_exp_int (n : ℕ) (y : ℂ) :
    cexp (-(2 * π * I * (n : ℂ)) + y) = cexp y := by
  rw [Complex.exp_add, show -(2 * π * I * (n : ℂ)) = ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]

lemma n77_al4_cast0 {j m : ℕ} (hm : m < j) :
    ((j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1 : ℕ) : ℂ) =
      (j : ℂ) ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1 := by
  have h := n77_al4_cone_le hm
  rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring

lemma n77_al4_cast1 {j m : ℕ} (hm : m < j) :
    ((j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1 : ℕ) : ℂ) =
      (j : ℂ) ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1 := by
  have h := n77_al4_cone_le hm
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring

/-- `𝒬₀^{c₀}(1 − x/2) = −i·Q^{1/8}·U₀(Q^{1/2})` at `c₀ = −x/2`. -/
lemma n77_al4_Q0_a (x : ℂ) :
    n27_Q0 x (-x / 2) (1 + -x / 2) = -(I * n27_Qp x (1 / 8) * n77_al4_U0 (n27_Qp x (1 / 2))) := by
  have e1 : cexp (-(π * I * (1 + -x / 2))) = -n27_Qp x (-(1 / 4)) := by
    rw [n27_Qp, show -(π * I * (1 + -x / 2)) = -(2 * π * I * (-(1 / 4)) * x) + -(π * I) by ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    ring
  have ht : ∀ j m : ℕ, m < j → n27_c x j * cexp (2 * π * I * j * (-x / 2)) *
      cexp (-(2 * π * I * (1 + -x / 2) * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      n27_Qp x (1 / 2) ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1) /
        (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j := by
    intro j m hm
    have a1 : cexp (2 * π * I * j * (-x / 2)) = n27_Qp x ((j : ℂ) / 2) := by
      rw [n27_Qp]; congr 1; ring
    have a2 : cexp (-(2 * π * I * (1 + -x / 2) * m)) = n27_Qp x (-(m : ℂ) / 2) := by
      rw [n27_Qp, show -(2 * π * I * (1 + -x / 2) * m) =
        -(2 * π * I * (m : ℂ)) + -(2 * π * I * (-(m : ℂ) / 2) * x) by ring, n77_al4_exp_int]
    rw [n27_c, a1, a2, ← n77_al1_Q_eq, ← n77_al1_Qp_nat, n77_al4_cast0 hm]
    have h3 : n27_Qp x ((j : ℂ) ^ 2 / 2) * n27_Qp x ((j : ℂ) / 2) * n27_Qp x (-(m : ℂ) / 2) *
        n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
        n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1) / 2) := by
      rw [n77_al1_Qp_add, n77_al1_Qp_add, n77_al1_Qp_add]; congr 1; ring
    rw [← h3]; ring
  rw [n27_Q0, n77_al4_U0, e1]
  have hs : (∑' j : ℕ, ∑ m ∈ range j, n27_c x j * cexp (2 * π * I * j * (-x / 2)) *
      cexp (-(2 * π * I * (1 + -x / 2) * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)) =
      ∑' j : ℕ, ∑ m ∈ range j,
        n27_Qp x (1 / 2) ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1) /
          (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j :=
    tsum_congr fun j ↦ sum_congr rfl fun m hm ↦ ht j m (mem_range.1 hm)
  rw [hs]
  have hq : n27_Qp x (3 / 8) * n27_Qp x (-(1 / 4)) = n27_Qp x (1 / 8) := by
    rw [n77_al1_Qp_add]; norm_num
  linear_combination (-(I * ∑' j : ℕ, ∑ m ∈ range j,
    n27_Qp x (1 / 2) ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 2 * m - 1) /
      (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j)) * hq

/-- `𝒬₀^{c₀}(1 + x/2) = −i·Q^{5/8}·U₁(Q^{1/2})` at `c₀ = −x/2`. -/
lemma n77_al4_Q0_b (x : ℂ) :
    n27_Q0 x (-x / 2) (1 + x + -x / 2) =
      -(I * n27_Qp x (5 / 8) * n77_al4_U1 (n27_Qp x (1 / 2))) := by
  have e1 : cexp (-(π * I * (1 + x + -x / 2))) = -n27_Qp x (1 / 4) := by
    rw [n27_Qp, show -(π * I * (1 + x + -x / 2)) = -(2 * π * I * (1 / 4) * x) + -(π * I) by ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    ring
  have ht : ∀ j m : ℕ, m < j → n27_c x j * cexp (2 * π * I * j * (-x / 2)) *
      cexp (-(2 * π * I * (1 + x + -x / 2) * m)) *
        n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      n27_Qp x (1 / 2) ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1) /
        (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j := by
    intro j m hm
    have a1 : cexp (2 * π * I * j * (-x / 2)) = n27_Qp x ((j : ℂ) / 2) := by
      rw [n27_Qp]; congr 1; ring
    have a2 : cexp (-(2 * π * I * (1 + x + -x / 2) * m)) = n27_Qp x ((m : ℂ) / 2) := by
      rw [n27_Qp, show -(2 * π * I * (1 + x + -x / 2) * m) =
        -(2 * π * I * (m : ℂ)) + -(2 * π * I * ((m : ℂ) / 2) * x) by ring, n77_al4_exp_int]
    rw [n27_c, a1, a2, ← n77_al1_Q_eq, ← n77_al1_Qp_nat, n77_al4_cast1 hm]
    have h3 : n27_Qp x ((j : ℂ) ^ 2 / 2) * n27_Qp x ((j : ℂ) / 2) * n27_Qp x ((m : ℂ) / 2) *
        n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
        n27_Qp x (((j : ℂ) ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1) / 2) := by
      rw [n77_al1_Qp_add, n77_al1_Qp_add, n77_al1_Qp_add]; congr 1; ring
    rw [← h3]; ring
  rw [n27_Q0, n77_al4_U1, e1]
  have hs : (∑' j : ℕ, ∑ m ∈ range j, n27_c x j * cexp (2 * π * I * j * (-x / 2)) *
      cexp (-(2 * π * I * (1 + x + -x / 2) * m)) *
        n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)) =
      ∑' j : ℕ, ∑ m ∈ range j,
        n27_Qp x (1 / 2) ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1) /
          (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j :=
    tsum_congr fun j ↦ sum_congr rfl fun m hm ↦ ht j m (mem_range.1 hm)
  rw [hs]
  have hq : n27_Qp x (3 / 8) * n27_Qp x (1 / 4) = n27_Qp x (5 / 8) := by
    rw [n77_al1_Qp_add]; norm_num
  linear_combination (-(I * ∑' j : ℕ, ∑ m ∈ range j,
    n27_Qp x (1 / 2) ^ (j ^ 2 + 2 * j * m + 2 * j - m ^ 2 - 1) /
      (n27_Qp x (1 / 2) ^ 2; n27_Qp x (1 / 2) ^ 2)_j)) * hq

/-! ### `r̂₀·𝒜` at `a₁ = 1`, `c₀ = −x/2` -/

lemma n77_al4_negPP_ne (hx : x.im < 0) : (-n27_P x; n27_P x ^ 2)_∞ ≠ 0 := by
  have hP := n27_red_norm_P_lt_one hx
  have hP' : ‖-n27_P x‖ < 1 := by rwa [norm_neg]
  have h2 : ‖n27_P x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hP two_ne_zero
  refine qPochhammerInf_ne_zero _ h2 fun i h ↦ ?_
  have := n77_al2_norm_mul_pow_lt hP' h2 i
  rw [h, norm_one] at this; exact lt_irrefl _ this

/-- `r̂₀·𝒜·(−P; P²)_∞ = −i·h·[G H + h G U₁ − H U₀]` at `a₁ = 1`, `c₀ = −x/2`, `h = Q^{1/2}`,
`G`, `H` at `h² = Q`. -/
lemma n77_al4_rA (hx : x.im < 0) :
    n27_rhat x (-x / 2) 1 * n77_al1_calA x (-x / 2) 1 * (-n27_P x; n27_P x ^ 2)_∞ =
      -(I * n27_Qp x (1 / 2) *
        (n77_al2_G (n27_Qp x (1 / 2) ^ 2) * n77_al2_H (n27_Qp x (1 / 2) ^ 2) +
          n27_Qp x (1 / 2) * n77_al2_G (n27_Qp x (1 / 2) ^ 2) * n77_al4_U1 (n27_Qp x (1 / 2)) -
          n77_al2_H (n27_Qp x (1 / 2) ^ 2) * n77_al4_U0 (n27_Qp x (1 / 2)))) := by
  have hx0 := n27_x_ne_zero hx
  have hD := n77_al4_negPP_ne hx
  have hr : n27_rhat x (-x / 2) 1 * (-n27_P x; n27_P x ^ 2)_∞ = -n27_Qp x (-(1 / 8)) := by
    have e : π * I * (-x / 2) ^ 2 / x + 2 * π * I * 1 * (-x / 2) / x =
        -(2 * π * I * (-(1 / 8)) * x) + -(π * I) := by field_simp; ring
    rw [n27_rhat, n28_exp_half hx, e, Complex.exp_add, Complex.exp_neg (π * I),
      Complex.exp_pi_mul_I, show n27_P x * -1 = -n27_P x by ring, n27_Qp]
    field_simp
  have e1 : cexp (-(2 * π * I * 1)) = 1 := by
    rw [show -(2 * π * I * 1) = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  have e3 : cexp (-(2 * π * I * (1 + x))) = n27_Q x := by
    rw [n77_al1_exp_shift, e1, mul_one]
  have e4 : cexp (2 * π * I * (-x / 2)) = n27_Qp x (1 / 2) := by rw [n27_Qp]; congr 1; ring
  have e5 : cexp (-(π * I * (1 + -x / 2))) = -n27_Qp x (-(1 / 4)) := by
    rw [n27_Qp, show -(π * I * (1 + -x / 2)) = -(2 * π * I * (-(1 / 4)) * x) + -(π * I) by ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    ring
  have hA : n77_al1_calA x (-x / 2) 1 = I * n27_Qp x (5 / 8) *
      (n77_al2_G (n27_Qp x (1 / 2) ^ 2) * n77_al2_H (n27_Qp x (1 / 2) ^ 2) +
        n27_Qp x (1 / 2) * n77_al2_G (n27_Qp x (1 / 2) ^ 2) * n77_al4_U1 (n27_Qp x (1 / 2)) -
        n77_al2_H (n27_Qp x (1 / 2) ^ 2) * n77_al4_U0 (n27_Qp x (1 / 2))) := by
    rw [n77_al1_calA, show (1 : ℂ) + x + -x / 2 = 1 + x + -x / 2 from rfl, n77_al4_Q0_a,
      n77_al4_Q0_b, e1, e3, e4, e5, n77_al2_NQ_one, n77_al2_NQ_Q, n77_al1_Q_eq]
    have q1 : n27_Qp x (1 / 2) * n27_Qp x (1 / 8) = n27_Qp x (5 / 8) := by
      rw [n77_al1_Qp_add]; norm_num
    have q2 : n27_Qp x (1 / 2) * n27_Qp x (3 / 8) * n27_Qp x (-(1 / 4)) = n27_Qp x (5 / 8) := by
      rw [n77_al1_Qp_add, n77_al1_Qp_add]; norm_num
    set G := n77_al2_G (n27_Qp x (1 / 2) ^ 2)
    set H := n77_al2_H (n27_Qp x (1 / 2) ^ 2)
    linear_combination (-(I * H * n77_al4_U0 (n27_Qp x (1 / 2)))) * q1 + (I * G * H) * q2
  have hq : n27_Qp x (-(1 / 8)) * n27_Qp x (5 / 8) = n27_Qp x (1 / 2) := by
    rw [n77_al1_Qp_add]; norm_num
  rw [mul_right_comm, hr, hA]
  linear_combination (-(I * (n77_al2_G (n27_Qp x (1 / 2) ^ 2) * n77_al2_H (n27_Qp x (1 / 2) ^ 2) +
        n27_Qp x (1 / 2) * n77_al2_G (n27_Qp x (1 / 2) ^ 2) * n77_al4_U1 (n27_Qp x (1 / 2)) -
        n77_al2_H (n27_Qp x (1 / 2) ^ 2) * n77_al4_U0 (n27_Qp x (1 / 2))))) * hq

/-! ### The `η`-quotient -/

/-- `(−P; P²)_∞·(−Q; Q)_∞·(Q^{1/2}; Q)_∞·Q^{1/48} = P^{1/24}` (v293 §4). -/
lemma n77_al4_eta (hx : x.im < 0) :
    (-n27_P x; n27_P x ^ 2)_∞ * ((-n27_Q x; n27_Q x)_∞ *
      (n27_Qp x (1 / 2); n27_Qp x (1 / 2) ^ 2)_∞) * n27_Qp x (1 / 48) = n27_Pp x (1 / 24) := by
  have hx0 := n27_x_ne_zero hx
  have hP := n27_red_norm_P_lt_one hx
  have hP2 : ‖n27_P x ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hP two_ne_zero
  have hy : 0 < (1 / x).im := by
    rw [one_div, Complex.inv_im, neg_div, lt_neg, neg_zero]
    exact div_neg_of_neg_of_pos hx (Complex.normSq_pos.2 hx0)
  -- `(−P²; P²)_∞` from the dual at `1/x`
  have ha := qPochhammerInf_neg_self_dual hy
  have q1 : qOf (-(1 / x) / 24) = n27_Pp x (-(1 / 12)) := by
    rw [qOf, n27_Pp]; congr 1; field_simp; ring
  have q2 : qOf (1 / (1 / x) / 48) = n27_Qp x (-(1 / 48)) := by
    rw [qOf, n27_Qp]; congr 1; field_simp
  have q3 : qOf (-1 / (1 / x) / 2) = n27_Qp x (1 / 2) := by
    rw [qOf, n27_Qp]; congr 1; field_simp
  rw [n77_al2_qOf_inv hx0, q1, q2, q3] at ha
  have hc := QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hP2
  have hd := QSeries.AppellLerch.qPochhammerInf_mul_neg hP2 (n27_P x)
  have hb := n77_al2_eta1 hx
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  set A := (-n27_P x; n27_P x ^ 2)_∞
  set B := (n27_P x; n27_P x ^ 2)_∞
  set E := (-(n27_P x ^ 2); n27_P x ^ 2)_∞
  set F := (n27_P x ^ 2; (n27_P x ^ 2) ^ 2)_∞
  set N := (-n27_Q x; n27_Q x)_∞
  set K := (n27_Qp x (1 / 2); n27_Qp x (1 / 2) ^ 2)_∞
  set s := ((√2 : ℝ) : ℂ)
  have hpp : n27_Pp x (-(1 / 12)) * n27_Pp x (1 / 12) = 1 := n77_al2_Pp_neg x _
  have hqq : n27_Qp x (-(1 / 48)) * n27_Qp x (1 / 48) = 1 := n77_al2_Qp_neg x _
  have ha2 : s * E = n27_Pp x (-(1 / 12)) * n27_Qp x (-(1 / 48)) * K := by
    rw [ha]; field_simp
  have a' : s * n27_Pp x (1 / 12) * n27_Qp x (1 / 48) * E = K := by
    linear_combination (n27_Pp x (1 / 12) * n27_Qp x (1 / 48)) * ha2 +
      (K * n27_Qp x (-(1 / 48)) * n27_Qp x (1 / 48)) * hpp + K * hqq
  have hp24 : n27_Pp x (1 / 24) * n27_Pp x (1 / 24) = n27_Pp x (1 / 12) := by
    simp only [n27_Pp, ← Complex.exp_add]; ring_nf
  have hq48 : n27_Qp x (1 / 48) * n27_Qp x (1 / 48) = n27_Qp x (1 / 24) := by
    rw [n77_al1_Qp_add]; norm_num
  linear_combination (-(A * N * n27_Qp x (1 / 48))) * a' + (A * E * n27_Pp x (1 / 24)) * hb +
    (E * n27_Pp x (1 / 24)) * hd + n27_Pp x (1 / 24) * hc -
    (A * N * s * E * n27_Qp x (1 / 48) ^ 2) * hp24 + (A * N * s * E * n27_Pp x (1 / 24) ^ 2) * hq48

end MockTheta.N77
