module

public import RogersRamanujan.NumberTheory.QTheory.RogersRamanujan
public import RogersRamanujan.NumberTheory.QTheory.Basic
public import RogersRamanujan.NumberTheory.QTheory.Bailey
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Lemma P420 of v294: a Bailey pair with the pole `1/(1 − q^{2n+1})`

Notation of v294 §0: `|q| < 1`, `Q = q²`, `T_j = j(j + 1)/2`, `Sₙ = Σ_{j=0}^{2n} q^{T_j}`
(`n77_al3_S`), Bailey pairs relative to `a = Q` with base `Q` in the sense of
`Bailey.IsBaileyPair (q²) (q²)`: `βₙ = Σ_{r≤n} α_r·U(n, r)`,
`U(n, r) = 1/((Q; Q)_{n−r}(Q²; Q)_{n+r})` (`n77_al3_U`, `0` for `r > n`).

* `n77_al3_lemmaP420_a`: the relation (a)
  `(1 − q^{2n+1})[U(n, r) − Q^{2r+2}U(n, r + 1)] = (1 − q^{2r+1})U(n, r) +
  q^{2r+1}(1 − q^{2r+3})U(n, r + 1)`;
* `n77_al3_lemmaP420_b`: (b) `αₙ = (−1)ⁿq^{n²}(1 + q^{2n+1})Sₙ/(1 − q²)` (`n77_al3_alpha`) and
  `βₙ = 1/((q²; q²)ₙ(1 − q^{2n+1}))` (`n77_al3_beta`) form a Bailey pair relative to `q²`;
* `n77_al3_lemmaP420`: both.

The classical pair (B3) of v294 (`β⁰ₙ = 1/(Q; Q)ₙ`,
`α⁰_r = (−1)^r Q^{r(3r+1)/2}(1 − Q^{2r+1})/(1 − Q)`)
is the second Rogers–Ramanujan pair of the RogersRamanujan library
(`isBaileyPair_αt₂_βt`), so (b) is proved without hypotheses.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `Sₙ = Σ_{j=0}^{2n} q^{j(j+1)/2}`. -/
def n77_al3_S (q : ℂ) (n : ℕ) : ℂ := ∑ j ∈ range (2 * n + 1), q ^ (j * (j + 1) / 2)

/-- `αₙ = (−1)ⁿq^{n²}(1 + q^{2n+1})Sₙ/(1 − q²)`. -/
def n77_al3_alpha (q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * q ^ (n ^ 2) * (1 + q ^ (2 * n + 1)) * n77_al3_S q n / (1 - q ^ 2)

/-- `βₙ = 1/((q²; q²)ₙ(1 − q^{2n+1}))`. -/
def n77_al3_beta (q : ℂ) (n : ℕ) : ℂ := 1 / ((q ^ 2; q ^ 2)_n * (1 - q ^ (2 * n + 1)))

/-- `U(n, r) = 1/((Q; Q)_{n−r}(Q²; Q)_{n+r})` for `r ≤ n`, `0` for `r > n` (`Q = q²`). -/
def n77_al3_U (q : ℂ) (n r : ℕ) : ℂ :=
  if r ≤ n then 1 / ((q ^ 2; q ^ 2)_(n - r) * (q ^ 2 * q ^ 2; q ^ 2)_(n + r)) else 0

lemma n77_al3_poch_ne {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) : (a; q)_n ≠ 0 := by
  unfold qPochhammer
  rw [prod_ne_zero_iff]
  intro i _ h
  have h1 : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖ ^ i ≤ ‖a‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq
      _ < 1 := by simpa using ha
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at h1
  exact lt_irrefl _ h1

lemma n77_al3_sq_lt {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)

lemma n77_al3_poch1_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : (q ^ 2; q ^ 2)_n ≠ 0 :=
  n77_al3_poch_ne (n77_al3_sq_lt hq) (n77_al3_sq_lt hq).le n

lemma n77_al3_poch2_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : (q ^ 2 * q ^ 2; q ^ 2)_n ≠ 0 := by
  refine n77_al3_poch_ne ?_ (n77_al3_sq_lt hq).le n
  rw [norm_mul]
  have := n77_al3_sq_lt hq
  nlinarith [norm_nonneg (q ^ 2)]

lemma n77_al3_one_sub_pow_ne {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : 1 - q ^ k ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  have : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk
  rw [← h, norm_one] at this
  exact lt_irrefl _ this

/-- **Lemma P420 (a)** (v294): for all `n, r ≥ 0`,
`(1 − q^{2n+1})·[U(n, r) − Q^{2r+2}U(n, r + 1)] =
(1 − q^{2r+1})·U(n, r) + q^{2r+1}(1 − q^{2r+3})·U(n, r + 1)`.

Scope: `q ∈ ℂ`, `|q| < 1` (so that all `U(n, r)` are defined), `Q = q²`.
[formalises: v294 Lemma P420 (a)] -/
theorem n77_al3_lemmaP420_a {q : ℂ} (hq : ‖q‖ < 1) (n r : ℕ) :
    (1 - q ^ (2 * n + 1)) * (n77_al3_U q n r - (q ^ 2) ^ (2 * r + 2) * n77_al3_U q n (r + 1)) =
      (1 - q ^ (2 * r + 1)) * n77_al3_U q n r +
        q ^ (2 * r + 1) * (1 - q ^ (2 * r + 3)) * n77_al3_U q n (r + 1) := by
  rcases lt_trichotomy r n with h | rfl | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + 1 + k := ⟨n - (r + 1), by omega⟩
    have e1 : r + 1 + k - r = k + 1 := by omega
    have e2 : r + 1 + k - (r + 1) = k := by omega
    have e3 : r + 1 + k + (r + 1) = (2 * r + k + 1) + 1 := by omega
    have e4 : r + 1 + k + r = 2 * r + k + 1 := by omega
    simp only [n77_al3_U, ite_eq_left h.le, ite_eq_left (show r + 1 ≤ r + 1 + k by omega), e1, e2,
      e3, e4]
    rw [qPochhammer_succ' (n := k), qPochhammer_succ' (n := 2 * r + k + 1)]
    have h1 := n77_al3_poch1_ne hq k
    have h2 := n77_al3_poch2_ne hq (2 * r + k + 1)
    have h3 : 1 - q ^ 2 * (q ^ 2) ^ k ≠ 0 := by
      rw [← pow_mul, ← pow_add]; exact n77_al3_one_sub_pow_ne hq (by omega)
    have h4 : 1 - q ^ 2 * q ^ 2 * (q ^ 2) ^ (2 * r + k + 1) ≠ 0 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; exact n77_al3_one_sub_pow_ne hq (by omega)
    generalize (q ^ 2; q ^ 2)_k = P at h1 ⊢
    generalize (q ^ 2 * q ^ 2; q ^ 2)_(2 * r + k + 1) = R at h2 ⊢
    generalize hA : 1 - q ^ 2 * (q ^ 2) ^ k = A at h3 ⊢
    generalize hB : 1 - q ^ 2 * q ^ 2 * (q ^ 2) ^ (2 * r + k + 1) = B at h4 ⊢
    field_simp
    rw [← hA, ← hB]
    ring
  · simp [n77_al3_U]
  · simp [n77_al3_U, show ¬ r ≤ n by omega, show ¬ r + 1 ≤ n by omega]

/-- `e_r·(1 − q²) = Σ_{j=0}^{2r+1} q^{T_j}`, `d_r = (−1)^r q^{r²}e_r`. -/
def n77_al3_d (q : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ r * q ^ (r ^ 2) * (∑ j ∈ range (2 * r + 2), q ^ (j * (j + 1) / 2)) / (1 - q ^ 2)

lemma n77_al3_T2 (m : ℕ) : (2 * m + 2) * (2 * m + 2 + 1) / 2 = (m + 1) * (2 * m + 3) := by
  rw [show (2 * m + 2) * (2 * m + 2 + 1) = 2 * ((m + 1) * (2 * m + 3)) by ring]
  omega

lemma n77_al3_T3 (m : ℕ) :
    (2 * m + 3) * (2 * m + 3 + 1) / 2 = (m + 1) * (2 * m + 3) + (2 * m + 3) := by
  rw [show (2 * m + 3) * (2 * m + 3 + 1) = 2 * ((m + 1) * (2 * m + 3) + (2 * m + 3)) by ring]
  omega

lemma n77_al3_T1 (m : ℕ) : (2 * m + 1) * (2 * m + 1 + 1) / 2 = m * (2 * m + 1) + (2 * m + 1) := by
  rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * (m * (2 * m + 1) + (2 * m + 1)) by ring]
  omega

lemma n77_al3_choose (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

/-- `α₀ = d₀`. -/
lemma n77_al3_F0 {q : ℂ} : n77_al3_alpha q 0 = n77_al3_d q 0 := by
  simp [n77_al3_alpha, n77_al3_d, n77_al3_S, sum_range_succ]

/-- `α⁰₀ = (1 − q)d₀`. -/
lemma n77_al3_F0b {q : ℂ} (hq : ‖q‖ < 1) :
    RogersRamanujan.αt₂ (q ^ 2) 0 = (1 - q ^ (2 * 0 + 1)) * n77_al3_d q 0 := by
  have h := n77_al3_one_sub_pow_ne hq (k := 2) (by norm_num)
  simp [RogersRamanujan.αt₂, n77_al3_d, sum_range_succ, qInt]
  field_simp
  ring

/-- `α_{m+1} = d_{m+1} − Q^{2m+2}d_m`. -/
lemma n77_al3_F1 (q : ℂ) (m : ℕ) :
    n77_al3_alpha q (m + 1) = n77_al3_d q (m + 1) - (q ^ 2) ^ (2 * m + 2) * n77_al3_d q m := by
  simp only [n77_al3_alpha, n77_al3_d, n77_al3_S]
  rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring, show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by
    ring]
  rw [sum_range_succ _ (2 * m + 2 + 1), sum_range_succ _ (2 * m + 2), n77_al3_T2, n77_al3_T3]
  rw [show 2 * m + 2 + 1 = 2 * m + 3 by ring]
  ring

/-- `α⁰_{m+1} = (1 − q^{2m+3})(d_{m+1} + q^{2m+1}d_m)`. -/
lemma n77_al3_F2 {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    RogersRamanujan.αt₂ (q ^ 2) (m + 1) =
      (1 - q ^ (2 * (m + 1) + 1)) * (n77_al3_d q (m + 1) + q ^ (2 * m + 1) * n77_al3_d q m) := by
  have h := n77_al3_one_sub_pow_ne hq (k := 2) (by norm_num)
  have hI : (1 - q ^ 2) * qInt (q ^ 2) (2 * (m + 1) + 1) = 1 - (q ^ 2) ^ (2 * (m + 1) + 1) :=
    one_sub_mul_qInt
  have hI2 : qInt (q ^ 2) (2 * (m + 1) + 1) = (1 - (q ^ 2) ^ (2 * (m + 1) + 1)) / (1 - q ^ 2) := by
    rw [← hI]; field_simp
  simp only [RogersRamanujan.αt₂, hI2, n77_al3_d]
  rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring]
  rw [sum_range_succ _ (2 * m + 2 + 1), sum_range_succ _ (2 * m + 2), n77_al3_T2, n77_al3_T3]
  have hc := n77_al3_choose m
  have hexp : ((m + 1) ^ 2 + (m + 1) + (m + 1).choose 2) * 2 =
      (m + 1) ^ 2 + (m + 1) * (2 * m + 3) := by
    nlinarith [hc]
  have hpow : (q ^ 2) ^ ((m + 1) ^ 2 + (m + 1) + (m + 1).choose 2) =
      q ^ ((m + 1) ^ 2 + (m + 1) * (2 * m + 3)) := by
    rw [← pow_mul, mul_comm 2, hexp]
  rw [hpow]
  field_simp
  ring

/-- The partial sums:
`(1 − q^{2n+1})Σ_{r≤m} α_rU(n, r) = Σ_{r≤m} α⁰_rU(n, r) + d_m U(n, m+1) c_m`. -/
lemma n77_al3_partial {q : ℂ} (hq : ‖q‖ < 1) (n m : ℕ) :
    (1 - q ^ (2 * n + 1)) * ∑ r ∈ range (m + 1), n77_al3_alpha q r * n77_al3_U q n r =
      ∑ r ∈ range (m + 1), RogersRamanujan.αt₂ (q ^ 2) r * n77_al3_U q n r +
        n77_al3_d q m * n77_al3_U q n (m + 1) *
          (q ^ (2 * m + 1) * (1 - q ^ (2 * m + 3)) +
            (1 - q ^ (2 * n + 1)) * (q ^ 2) ^ (2 * m + 2)) := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton]
    rw [n77_al3_F0, n77_al3_F0b hq]
    have ha := n77_al3_lemmaP420_a hq n 0
    simp only [mul_zero, zero_add] at ha ⊢
    linear_combination n77_al3_d q 0 * ha
  | succ m ih =>
    rw [sum_range_succ _ (m + 1), mul_add, ih,
      sum_range_succ (fun r ↦ RogersRamanujan.αt₂ (q ^ 2) r * n77_al3_U q n r) (m + 1),
      n77_al3_F1, n77_al3_F2 hq]
    have ha := n77_al3_lemmaP420_a hq n (m + 1)
    linear_combination n77_al3_d q (m + 1) * ha

/-- **Lemma P420 (b)** (v294): `αₙ = (−1)ⁿq^{n²}(1 + q^{2n+1})Sₙ/(1 − q²)` and
`βₙ = 1/((q²; q²)ₙ(1 − q^{2n+1}))` form a Bailey pair relative to `a = q²` with base `q²`.

Scope: `q ∈ ℂ`, `|q| < 1`; Bailey pairs in the sense of `Bailey.IsBaileyPair` (the definition of
v294 §0); the classical input (B3) is the library's `isBaileyPair_αt₂_βt`, so no
hypothesis remains.
[formalises: v294 Lemma P420 (b)] -/
theorem n77_al3_lemmaP420_b {q : ℂ} (hq : ‖q‖ < 1) :
    Bailey.IsBaileyPair (q ^ 2) (q ^ 2) (n77_al3_alpha q) (n77_al3_beta q) := by
  have hpu : ∀ k, IsUnit (q ^ 2; q ^ 2)_k := fun k ↦ (n77_al3_poch1_ne hq k).isUnit
  have hB3 := isBaileyPair_αt₂_βt hpu
  have hbinv : ∀ x : ℂ, x ≠ 0 → bInv x = x⁻¹ := fun x hx ↦
    bInv_eq_of_mul_eq_one (mul_inv_cancel₀ hx)
  have hU : ∀ f : ℕ → ℂ, ∀ n, ∑ r ∈ range (n + 1),
      f r * bInv (q ^ 2; q ^ 2)_(n - r) * bInv (q ^ 2 * q ^ 2; q ^ 2)_(n + r) =
      ∑ r ∈ range (n + 1), f r * n77_al3_U q n r := by
    intro f n
    refine sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := by simp at hr; omega
    rw [n77_al3_U, ite_eq_left hrn, hbinv _ (n77_al3_poch1_ne hq _),
      hbinv _ (n77_al3_poch2_ne hq _)]
    field_simp
  intro n
  have h := hB3 n
  rw [hU] at h ⊢
  have hP := n77_al3_partial hq n n
  rw [n77_al3_U, ite_eq_right (by omega), mul_zero, zero_mul, add_zero, ← h, RogersRamanujan.βt,
    hbinv _ (n77_al3_poch1_ne hq _)] at hP
  have hne := n77_al3_one_sub_pow_ne hq (k := 2 * n + 1) (by omega)
  rw [n77_al3_beta, one_div, mul_inv, ← hP]
  field_simp

/-- **Lemma P420** (v294), both parts.

Scope: `q ∈ ℂ`, `|q| < 1`; (a) for all `n, r`, (b) as a `Bailey.IsBaileyPair` relative to `q²`
with base `q²`; no hypotheses (the classical pair (B3) is proved in the RogersRamanujan library).
[formalises: v294 Lemma P420] -/
theorem n77_al3_lemmaP420 {q : ℂ} (hq : ‖q‖ < 1) :
    (∀ n r : ℕ, (1 - q ^ (2 * n + 1)) *
        (n77_al3_U q n r - (q ^ 2) ^ (2 * r + 2) * n77_al3_U q n (r + 1)) =
      (1 - q ^ (2 * r + 1)) * n77_al3_U q n r +
        q ^ (2 * r + 1) * (1 - q ^ (2 * r + 3)) * n77_al3_U q n (r + 1)) ∧
    Bailey.IsBaileyPair (q ^ 2) (q ^ 2) (n77_al3_alpha q) (n77_al3_beta q) :=
  ⟨n77_al3_lemmaP420_a hq, n77_al3_lemmaP420_b hq⟩

end MockTheta.N77
