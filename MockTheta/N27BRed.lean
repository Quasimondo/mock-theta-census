module

public import MockTheta.N27BMu
public import MockTheta.N27BSum
import Mathlib.Tactic

/-!
# The reduction step of Theorems 37 (v55) and 38 (v56): sums of Mordell integrals

Pure series algebra (no integrals): with `c_j = Q^{j²/2}/(Q; Q)_j`,

* `n27_hasSum_c_mul_K`: `Σ_j c_j·𝒦_{w̃}(a₁ + jx) = n27_T38 x c₀ a₁` (the braces of Theorem 38 of
  v56), where `𝒦_{w̃}` is the sum of Mordell integrals `n27_K x c₀` (`w̃ = e^{2πic₀/x}`);
* `n27_hasSum_c_mul_K2`: `Σ_j c_j·𝒦″(a + jx) = n27_T37I x a` (the braces of the formula for `I`
  of Theorem 37 of v55), `𝒦″ = n27_K2 x`.

The proof follows v55 §3 ("The shift by jx", "The shift by k", "The first term", "The other
terms") and the bullet "Assembly" of the proof of Theorem 38 of v56: for each `j` the series over
`k` is split by the iterated rules (M1), (M2) (`n27_mu_sub_nat`, `n27_mu_add_nat_mul_x`) into
`Q^{j²/2}z₁^{−j}·[C·μ(a₁ − ½) + E] + δ_j·C` (`n27_red_hasSum_k`), which needs only the
convergence of `C[r]`, `E[r]` and no interchange of the sums over `j` and `k`; the sum over `j`
then gives `N_Q(1/z₁)·[C·μ(a₁ − ½) + E] + C·𝒬₁(a₁)` (`n27_red_hasSum_jk`). The first term of
`𝒦_{w̃}` gives `r̂₀·[N_Q(1/z₁)·μ(a) + 𝒬₀^{c₀}(a)]` (`n27_red_first`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch

variable {x : ℂ}

/-! ### Exponential identities -/

lemma n27_red_exp_nat_mul_pi_I (n : ℕ) : cexp (n * (π * I)) = (-1) ^ n := by
  rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma n27_red_exp_nat_mul_neg_pi_I (n : ℕ) : cexp (n * (-(π * I))) = (-1) ^ n := by
  rw [Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma n27_red_neg_one_pow_odd (j k : ℕ) : (-1 : ℂ) ^ (j * (2 * k + 1)) = (-1) ^ j := by
  rw [show j * (2 * k + 1) = 2 * (j * k) + j by ring, pow_add, pow_mul]
  norm_num

/-- `e^{−2πi(a₁+jx)(k+½)/x} = (−1)ʲ·e^{−2πia₁(k+½)/x}`. -/
lemma n27_red_exp_E1 (hx : x.im < 0) (a₁ : ℂ) (j k : ℕ) :
    cexp (-(2 * π * I * (a₁ + j * x) * (k + 1 / 2) / x)) =
      (-1) ^ j * cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) := by
  have hx0 := n27_x_ne_zero hx
  have e : -(2 * π * I * (a₁ + j * x) * (k + 1 / 2) / x) =
      -(2 * π * I * a₁ * (k + 1 / 2) / x) + ((j * (2 * k + 1) : ℕ) : ℂ) * (-(π * I)) := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_add, n27_red_exp_nat_mul_neg_pi_I, n27_red_neg_one_pow_odd, mul_comm]

/-- At `c = a₁ − k − ½`: `e^{−2πijc} = (−1)ʲ·z₁^{−j}`. -/
lemma n27_red_exp_E2 (a₁ : ℂ) (j k : ℕ) :
    cexp (-(2 * π * I * j * (a₁ - k - 1 / 2))) = (-1) ^ j * cexp (-(2 * π * I * a₁)) ^ j := by
  have e : -(2 * π * I * j * (a₁ - k - 1 / 2)) =
      (j : ℂ) * (-(2 * π * I * a₁)) + ((j * (2 * k + 1) : ℕ) : ℂ) * (π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul, n27_red_exp_nat_mul_pi_I,
    n27_red_neg_one_pow_odd, mul_comm]

/-- At `c = a₁ − k − ½`: `e^{−πic} = i·(−1)ᵏ·e^{−πia₁}`. -/
lemma n27_red_exp_E3 (a₁ : ℂ) (k : ℕ) :
    cexp (-(π * I * (a₁ - k - 1 / 2))) = I * (-1) ^ k * cexp (-(π * I * a₁)) := by
  have e : -(π * I * (a₁ - k - 1 / 2)) = (k : ℂ) * (π * I) + -(π * I * a₁) + π * I / 2 := by
    ring
  rw [e, Complex.exp_add, Complex.exp_add, n27_red_exp_nat_mul_pi_I, cexp_pi_I_div_two]
  ring

/-- At `c = a₁ − k − ½`: `e^{−2πimc} = (−1)ᵐ·e^{−2πia₁m}`. -/
lemma n27_red_exp_E4 (a₁ : ℂ) (k m : ℕ) :
    cexp (-(2 * π * I * m * (a₁ - k - 1 / 2))) = (-1) ^ m * cexp (-(2 * π * I * a₁ * m)) := by
  have e : -(2 * π * I * m * (a₁ - k - 1 / 2)) =
      -(2 * π * I * a₁ * m) + ((m * (2 * k + 1) : ℕ) : ℂ) * (π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, n27_red_exp_nat_mul_pi_I, n27_red_neg_one_pow_odd, mul_comm]

/-- `c_j·Q^{j²/2} = Q^{j²}/(Q; Q)_j`. -/
lemma n27_red_c_mul_Qp (x : ℂ) (j : ℕ) :
    n27_c x j * n27_Qp x (j ^ 2 / 2) = n27_Q x ^ (j ^ 2) / (n27_Q x; n27_Q x)_j := by
  have h : n27_Qp x (j ^ 2 / 2) * n27_Qp x (j ^ 2 / 2) = n27_Q x ^ (j ^ 2) := by
    rw [n27_Qp, n27_Q, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [n27_c, ← h]
  ring

/-! ### The series over `k` for fixed `j`, and the sum over `j` -/

/-- For fixed `j`, by (M2) iterated at `c = a₁ − k − ½` and (M1) iterated:
`Σ_k r_k·P^{(k+½)²}·e^{−2πi(a₁+jx)(k+½)/x}·μ(a₁ + jx − k − ½)
  = Q^{j²/2}z₁^{−j}·[C[r](a₁)·μ(a₁ − ½) + E[r](a₁)] + δ_j·C[r](a₁)`,
`δ_j = −Q^{3/8}e^{−πia₁}·(−1)ʲ·Σ_{m<j} (−1)ᵐe^{−2πia₁m}Q^{(2jm+j−1−m−m²)/2}`. -/
theorem n27_red_hasSum_k (hx : x.im < 0) {r : ℕ → ℂ} (a₁ : ℂ)
    (hC : Summable fun k : ℕ ↦ (-1) ^ k * r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)))
    (hE : Summable fun k : ℕ ↦ r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) *
        ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a₁ - 1 / 2 - i)) (j : ℕ) :
    HasSum (fun k : ℕ ↦ r k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (a₁ + j * x) * (k + 1 / 2) / x)) *
        n27_mu x (a₁ + j * x - k - 1 / 2))
      (n27_Qp x (j ^ 2 / 2) * cexp (-(2 * π * I * a₁)) ^ j *
          (n27_Cof x r a₁ * n27_mu x (a₁ - 1 / 2) + n27_Eof x r a₁) +
        -(n27_Qp x (3 / 8) * cexp (-(π * I * a₁))) *
          ((-1) ^ j * ∑ m ∈ Finset.range j, (-1) ^ m * cexp (-(2 * π * I * a₁ * m)) *
            n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)) * n27_Cof x r a₁) := by
  set S := ∑ m ∈ Finset.range j, (-1 : ℂ) ^ m * cexp (-(2 * π * I * a₁ * m)) *
    n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) with hS
  set A := n27_Qp x (j ^ 2 / 2) * cexp (-(2 * π * I * a₁)) ^ j
  set D := -(n27_Qp x (3 / 8) * cexp (-(π * I * a₁))) * ((-1) ^ j * S)
  set μ' := n27_mu x (a₁ - 1 / 2)
  have key : ∀ k : ℕ, r k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (a₁ + j * x) * (k + 1 / 2) / x)) *
        n27_mu x (a₁ + j * x - k - 1 / 2) =
      A * ((-1) ^ k * r k * n27_Pp x ((k + 1 / 2) ^ 2) *
          cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) * μ' +
        r k * n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) *
          ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a₁ - 1 / 2 - i)) +
      D * ((-1) ^ k * r k * n27_Pp x ((k + 1 / 2) ^ 2) *
          cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x))) := by
    intro k
    have hsum : ∑ m ∈ Finset.range j, cexp (-(2 * π * I * m * (a₁ - k - 1 / 2))) *
        n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) = S :=
      Finset.sum_congr rfl fun m _ ↦ by rw [n27_red_exp_E4]
    have hM1 : n27_mu x (a₁ - k - 1 / 2) =
        (-1) ^ k * μ' + ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a₁ - 1 / 2 - i) := by
      rw [show a₁ - (k : ℂ) - 1 / 2 = (a₁ - 1 / 2) - k by ring, n27_mu_sub_nat hx]
    rw [n27_red_exp_E1 hx, show a₁ + (j : ℂ) * x - k - 1 / 2 = (a₁ - k - 1 / 2) + j * x by ring,
      n27_mu_add_nat_mul_x hx, n27_red_exp_E2, n27_red_exp_E3, hsum, hM1]
    have hjj : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hII : I * I = -1 := I_mul_I
    linear_combination (r k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) * n27_Qp x (j ^ 2 / 2) *
        cexp (-(2 * π * I * a₁)) ^ j *
        ((-1) ^ k * μ' + ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a₁ - 1 / 2 - i))) * hjj +
      (r k * n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) *
        (-1) ^ j * (-1) ^ k * n27_Qp x (3 / 8) * cexp (-(π * I * a₁)) * S) * hII
  have h := (((hC.hasSum.mul_right μ').add hE.hasSum).mul_left A).add (hC.hasSum.mul_left D)
  convert h using 1
  · funext k
    exact key k
  · rfl

/-- The sum over `j`: `Σ_j c_j·Σ_k r_k·P^{(k+½)²}·e^{−2πi(a₁+jx)(k+½)/x}·μ(a₁ + jx − k − ½)
  = N_Q(1/z₁)·[C[r](a₁)·μ(a₁ − ½) + E[r](a₁)] + C[r](a₁)·𝒬₁(a₁)`. -/
theorem n27_red_hasSum_jk (hx : x.im < 0) {r : ℕ → ℂ} (a₁ : ℂ)
    (hC : Summable fun k : ℕ ↦ (-1) ^ k * r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)))
    (hE : Summable fun k : ℕ ↦ r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a₁ * (k + 1 / 2) / x)) *
        ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a₁ - 1 / 2 - i)) :
    HasSum (fun j : ℕ ↦ n27_c x j * ∑' k : ℕ, r k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (a₁ + j * x) * (k + 1 / 2) / x)) *
        n27_mu x (a₁ + j * x - k - 1 / 2))
      (n27_NQ x (cexp (-(2 * π * I * a₁))) *
          (n27_Cof x r a₁ * n27_mu x (a₁ - 1 / 2) + n27_Eof x r a₁) +
        n27_Cof x r a₁ * n27_Q1 x a₁) := by
  set V := n27_Cof x r a₁ * n27_mu x (a₁ - 1 / 2) + n27_Eof x r a₁
  set C := n27_Cof x r a₁
  set z := cexp (-(2 * π * I * a₁))
  set W := n27_Qp x (3 / 8) * cexp (-(π * I * a₁))
  have h := ((n27_red_summable_NQ hx z).hasSum.mul_right V).add
    ((n27_red_summable_Q1 hx a₁).hasSum.mul_left (C * -W))
  convert h using 1
  · funext j
    rw [(n27_red_hasSum_k hx a₁ hC hE j).tsum_eq]
    have hs : ∑ m ∈ Finset.range j, (-1) ^ j * n27_c x j * (-1) ^ m *
        cexp (-(2 * π * I * a₁ * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
        n27_c x j * ((-1) ^ j * ∑ m ∈ Finset.range j, (-1) ^ m * cexp (-(2 * π * I * a₁ * m)) *
          n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hs]
    linear_combination (z ^ j * V) * n27_red_c_mul_Qp x j
  · rw [n27_Q1, n27_NQ]
    ring

/-- The first term of `𝒦_{w̃}(a₁ + jx)` times `c_j`:
`c_j·e^{πic₀²/x + 2πi(a₁+jx)c₀/x}·μ(a₁ + jx + c₀)/(Pw̃; P²)_∞
  = r̂₀·μ(a)·Q^{j²}z₁^{−j}/(Q; Q)_j + r̂₀·i·Q^{3/8}e^{−πia}·Σ_{m<j} c_j e^{2πijc₀}z^{−m}Q^{…}`,
`a = a₁ + c₀`. -/
theorem n27_red_first (hx : x.im < 0) (a₁ c₀ : ℂ) (j : ℕ) :
    n27_c x j * (cexp (π * I * c₀ ^ 2 / x + 2 * π * I * (a₁ + j * x) * c₀ / x) *
        n27_mu x (a₁ + j * x + c₀) / (n27_P x * cexp (2 * π * I * c₀ / x); n27_P x ^ 2)_∞) =
      n27_rhat x c₀ a₁ * n27_mu x (a₁ + c₀) *
          (n27_Q x ^ (j ^ 2) * cexp (-(2 * π * I * a₁)) ^ j / (n27_Q x; n27_Q x)_j) +
        n27_rhat x c₀ a₁ * (I * n27_Qp x (3 / 8) * cexp (-(π * I * (a₁ + c₀)))) *
          ∑ m ∈ Finset.range j, n27_c x j * cexp (2 * π * I * j * c₀) *
            cexp (-(2 * π * I * (a₁ + c₀) * m)) *
              n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
  have hx0 := n27_x_ne_zero hx
  have e5 : cexp (π * I * c₀ ^ 2 / x + 2 * π * I * (a₁ + j * x) * c₀ / x) =
      cexp (π * I * c₀ ^ 2 / x + 2 * π * I * a₁ * c₀ / x) * cexp (2 * π * I * j * c₀) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have e6 : cexp (2 * π * I * j * c₀) * cexp (-(2 * π * I * j * (a₁ + c₀))) =
      cexp (-(2 * π * I * a₁)) ^ j := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hs : ∑ m ∈ Finset.range j, n27_c x j * cexp (2 * π * I * j * c₀) *
      cexp (-(2 * π * I * (a₁ + c₀) * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) =
      n27_c x j * cexp (2 * π * I * j * c₀) * ∑ m ∈ Finset.range j,
        cexp (-(2 * π * I * m * (a₁ + c₀))) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show 2 * π * I * (m : ℂ) * (a₁ + c₀) = 2 * π * I * (a₁ + c₀) * m by ring]
    ring
  rw [e5, show a₁ + (j : ℂ) * x + c₀ = (a₁ + c₀) + j * x by ring, n27_mu_add_nat_mul_x hx, hs,
    n27_rhat]
  linear_combination
    (cexp (π * I * c₀ ^ 2 / x + 2 * π * I * a₁ * c₀ / x) * n27_mu x (a₁ + c₀) /
      (n27_P x * cexp (2 * π * I * c₀ / x); n27_P x ^ 2)_∞) *
      (cexp (2 * π * I * j * c₀) * cexp (-(2 * π * I * j * (a₁ + c₀))) *
        n27_red_c_mul_Qp x j + n27_Q x ^ (j ^ 2) / (n27_Q x; n27_Q x)_j * e6)

/-! ### The two identities -/

/-- **Reduction for `𝒦_{w̃}`** (Theorem 38 of v56, bullet "Assembly"; at `c₀ = 0` the formula for
`J` of Theorem 37 of v55): `Σ_j c_j·𝒦_{w̃}(a₁ + jx)`, with `𝒦_{w̃}` the sum of Mordell integrals
of Lemma P10 (ii), is the brace
`N_Q(1/z₁)·[r̂₀·μ(a) + C_{w̃}(a₁)·μ(a₁ − ½) + E_{w̃}(a₁)] + r̂₀·𝒬₀^{c₀}(a) + C_{w̃}(a₁)·𝒬₁(a₁)`.
The hypothesis `hω` (`w̃P^{2k+1} ≠ 1`) of the text is not needed here. -/
theorem n27_hasSum_c_mul_K {x : ℂ} (hx : x.im < 0) (a₁ c₀ : ℂ)
    (hω : ∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) :
    HasSum (fun j : ℕ ↦ n27_c x j * n27_K x c₀ (a₁ + j * x)) (n27_T38 x c₀ a₁) := by
  have _ := hω
  set ω := cexp (2 * π * I * c₀ / x)
  have h1 := ((n27_red_summable_NQ hx (cexp (-(2 * π * I * a₁)))).hasSum.mul_left
    (n27_rhat x c₀ a₁ * n27_mu x (a₁ + c₀))).add
    ((n27_red_summable_Q0 hx c₀ (a₁ + c₀)).hasSum.mul_left
      (n27_rhat x c₀ a₁ * (I * n27_Qp x (3 / 8) * cexp (-(π * I * (a₁ + c₀))))))
  have h2 := n27_red_hasSum_jk hx (r := n27_rho x ω) a₁ (n27_red_summable_Cof_rho hx ω a₁)
    (n27_red_summable_Eof_rho hx ω a₁)
  convert h1.add h2 using 1
  · funext j
    rw [n27_K, mul_add, n27_red_first hx a₁ c₀ j]
  · rw [n27_T38, n27_Q0, n27_NQ]
    ring

/-- **Reduction for `𝒦″`** (Theorem 37 of v55, the formula for `I`): `Σ_j c_j·𝒦″(a + jx)`, with
`𝒦″` the sum of Mordell integrals of Lemma P10 (ii), is the brace
`N_Q(1/z)·[C″(a)·μ(a − ½) + E″(a)] + C″(a)·𝒬₁(a)`. -/
theorem n27_hasSum_c_mul_K2 {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    HasSum (fun j : ℕ ↦ n27_c x j * n27_K2 x (a + j * x)) (n27_T37I x a) :=
  n27_red_hasSum_jk hx a (n27_red_summable_Cof_rho2 hx a) (n27_red_summable_Eof_rho2 hx a)

end MockTheta.N27
