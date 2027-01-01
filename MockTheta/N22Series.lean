module

public import MockTheta.N22C2
public import MockTheta.V111P93
import Mathlib.Tactic

/-!
# v111 Lemma P93: the series identities at a complex nome

The series identities of Lemma P93 of v111 (formal in `MockTheta/V111P93.lean`) as identities
of convergent series: `s = Q̃^{1/4} ∈ ℂ`, `0 < |s| < 1`, `Q̃ = s⁴`, `p = Q̃^{1/2} = s²`.

* `n22_tφ`, `n22_tψ`, `n22_tX`, `n22_tχ`: the tenth order mock theta functions at a complex
  nome; `n22_tφb`, `n22_tψb`, `n22_tX1`, `n22_tχ1`: their companions `φ^♭`, `ψ^♭`, `X₁`, `χ₁`.
* `n22_Φ s a W = Σ_{ν≥1} Q̃^{ν²/4}W^ν/(a; Q̃)_ν` (`Φ₊`: `a = s²`, `Φ₋`: `a = −s²`);
  `n22_DE s N = D_e`, `n22_DO s N = D_o` (`N ∈ ℤ`); `𝔇` is `n22_D` of `MockTheta/N22C2.lean`.
* `n22_k2_split`: `𝔇(σỸ₀) = D_e − σi(−1)ʲD_o` at `Ỹ₀ = −i(−1)ʲQ̃^{1/4−N}`, `σ = ±1`;
  `n22_DE0`, `n22_DO0`, `n22_DE1`, `n22_DO1`: the values for `N = 0, 1`.
* `n22_k3`: the four values of `Φ₊`; `n22_k1`: the two values of `Φ₋`.

The proofs are those of `V111P93.lean`, with norms in place of valuations.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic

noncomputable section

namespace MockTheta.N22

open MockTheta.V111 MockTheta.V118C

variable {s q : ℂ}

/-! ### The tenth order functions and their companions -/

/-- `φ(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1}`. -/
def n22_tφ (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2) / qPochhammer q (q ^ 2) (n + 1)

/-- `ψ(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1}`. -/
def n22_tψ (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) / qPochhammer q (q ^ 2) (n + 1)

/-- `φ^♭`: the series of `φ` with the extra sign `(−1)^{n+1}`. -/
def n22_tφb (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * q ^ (n * (n + 1) / 2) / qPochhammer q (q ^ 2) (n + 1)

/-- `ψ^♭`: the series of `ψ` with the extra sign `(−1)^{n+1}`. -/
def n22_tψb (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / qPochhammer q (q ^ 2) (n + 1)

/-- `X(q) = Σ_{n≥0} (−1)ⁿq^{n²}/(−q; q)_{2n}`. -/
def n22_tX (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2) / qPochhammer (-q) q (2 * n)

/-- `χ(q) = Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(−q; q)_{2n+1}`. -/
def n22_tχ (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (-q) q (2 * n + 1)

/-- `X₁(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(−q; q)_{2n}`. -/
def n22_tX1 (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (-q) q (2 * n)

/-- `χ₁(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(−q; q)_{2n+1}`. -/
def n22_tχ1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (-q) q (2 * n + 1)

/-! ### Bounds and summability -/

/-- `|(a; q)_n| ≥ (ρ; ρ)∞` for `|a|, |q| ≤ ρ = |q₀| < 1`. -/
lemma n22_norm_qp_ge {a q q₀ : ℂ} (h1 : ‖q₀‖ < 1) (ha : ‖a‖ ≤ ‖q₀‖) (hq : ‖q‖ ≤ ‖q₀‖)
    (n : ℕ) : qPochhammerInf ‖q₀‖ ‖q₀‖ ≤ ‖qPochhammer a q n‖ := by
  have h0 : 0 ≤ ‖q₀‖ := norm_nonneg q₀
  refine (qPochhammerInf_le_qPochhammer_real h0 h1 n).trans ?_
  rw [qPochhammer, qPochhammer, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ‖q₀‖ * ‖q₀‖ ^ i ≤ 1 := mul_pow_le_one' h1.le h0 h1.le i
    linarith
  · have h := norm_sub_norm_le (1 : ℂ) (a * q ^ i)
    rw [norm_one, norm_mul, norm_pow] at h
    have : ‖a‖ * ‖q‖ ^ i ≤ ‖q₀‖ * ‖q₀‖ ^ i := by gcongr
    linarith

lemma n22_qp_ne {a q q₀ : ℂ} (h1 : ‖q₀‖ < 1) (ha : ‖a‖ ≤ ‖q₀‖) (hq : ‖q‖ ≤ ‖q₀‖) (n : ℕ) :
    qPochhammer a q n ≠ 0 := fun h ↦ by
  have := n22_norm_qp_ge h1 ha hq n
  rw [h, norm_zero] at this
  exact (qPochhammerInf_norm_pos h1).not_ge this

lemma n22_qp_succ (a q : ℂ) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := prod_range_succ _ _

lemma n22_norm_sign (n : ℕ) : ‖((-1 : ℂ)) ^ n‖ ≤ 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

lemma n22_norm_sq_le (hq : ‖q‖ < 1) : ‖q ^ 2‖ ≤ ‖q‖ := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

/-- Series `Σ uₙq^{eₙ}/dₙ` with `|uₙ| ≤ 1`, `|dₙ| ≥ c > 0` and `eₙ ≥ n` are summable. -/
lemma n22_summ (hq : ‖q‖ < 1) {c : ℝ} (hc : 0 < c) {u d : ℕ → ℂ} {e : ℕ → ℕ}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hd : ∀ n, c ≤ ‖d n‖) (he : ∀ n, n ≤ e n) :
    Summable fun n ↦ u n * q ^ e n / d n :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const c)
    fun n ↦ by
      rw [norm_div, norm_mul, norm_pow]
      refine div_le_div₀ (by positivity) ?_ hc (hd n)
      calc ‖u n‖ * ‖q‖ ^ e n ≤ 1 * ‖q‖ ^ n :=
            mul_le_mul (hu n) (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n))
              (by positivity) zero_le_one
        _ = _ := one_mul _

section Rel

variable (hq : ‖q‖ < 1)
include hq

lemma n22_neg_den_ne (n : ℕ) : qPochhammer (-q) q n ≠ 0 :=
  n22_qp_ne hq (by rw [norm_neg]) le_rfl n

lemma n22_hasSum_X :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2) / qPochhammer (-q) q (2 * n)) (n22_tX q) :=
  (n22_summ hq (qPochhammerInf_norm_pos hq) n22_norm_sign
    (fun n ↦ n22_norm_qp_ge hq (by rw [norm_neg]) le_rfl _) fun n ↦ by nlinarith).hasSum

lemma n22_hasSum_χ :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ ((n + 1) ^ 2) / qPochhammer (-q) q (2 * n + 1))
      (n22_tχ q) :=
  (n22_summ hq (qPochhammerInf_norm_pos hq) n22_norm_sign
    (fun n ↦ n22_norm_qp_ge hq (by rw [norm_neg]) le_rfl _) fun n ↦ by nlinarith).hasSum

lemma n22_hasSum_X1 :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (-q) q (2 * n))
      (n22_tX1 q) :=
  (n22_summ hq (qPochhammerInf_norm_pos hq) n22_norm_sign
    (fun n ↦ n22_norm_qp_ge hq (by rw [norm_neg]) le_rfl _) fun n ↦ by nlinarith).hasSum

lemma n22_hasSum_χ1 :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (-q) q (2 * n + 1))
      (n22_tχ1 q) :=
  (n22_summ hq (qPochhammerInf_norm_pos hq) n22_norm_sign
    (fun n ↦ n22_norm_qp_ge hq (by rw [norm_neg]) le_rfl _) fun n ↦ by nlinarith).hasSum

omit hq in
lemma n22_den_succ (n : ℕ) :
    qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
  rw [n22_qp_succ]; ring

/-- `Σ (−1)^l q^{l²}/(−q; q)_{2l+1} = X(q) − χ(q)`. -/
lemma n22_rel_X :
    HasSum (fun l : ℕ ↦ (-1) ^ l * q ^ (l ^ 2) / qPochhammer (-q) q (2 * l + 1))
      (n22_tX q - n22_tχ q) := by
  refine ((n22_hasSum_X hq).sub (n22_hasSum_χ hq)).congr_fun fun l ↦ ?_
  have h1 := n22_neg_den_ne hq (2 * l)
  have h2 := n22_neg_den_ne hq (2 * l + 1)
  rw [n22_den_succ] at h2 ⊢
  have h3 := right_ne_zero_of_mul h2
  field_simp
  ring

/-- `Σ (−1)^l q^{l²−l}/(−q; q)_{2l} = 2 − χ₁(q) − X₁(q)`. -/
lemma n22_rel_X1 :
    HasSum (fun l : ℕ ↦ (-1) ^ l * q ^ (l ^ 2 - l) / qPochhammer (-q) q (2 * l))
      (2 - n22_tχ1 q - n22_tX1 q) := by
  set a : ℕ → ℂ := fun l ↦ (-1) ^ l * q ^ (l ^ 2 - l) / qPochhammer (-q) q (2 * l)
  set b : ℕ → ℂ := fun n ↦ (-1) ^ n * q ^ (n ^ 2 + n) / qPochhammer (-q) q (2 * n)
  have hab : HasSum (fun l ↦ a l + b l) (2 - n22_tχ1 q) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton]
    rw [show (2 : ℂ) - n22_tχ1 q - (a 0 + b 0) = -n22_tχ1 q by
      simp [a, b, qPochhammer]; ring]
    refine ((n22_hasSum_χ1 hq).neg).congr_fun fun m ↦ ?_
    simp only [a, b]
    have h1 := n22_neg_den_ne hq (2 * m + 1)
    have h2 := n22_neg_den_ne hq (2 * m + 1 + 1)
    have e1 : (m + 1) ^ 2 - (m + 1) = m ^ 2 + m := by
      rw [show (m + 1) ^ 2 = m ^ 2 + m + (m + 1) by ring, Nat.add_sub_cancel]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, e1, n22_den_succ] at *
    have h3 := right_ne_zero_of_mul h2
    field_simp
    ring
  refine (hab.sub (n22_hasSum_X1 hq)).congr_fun fun l ↦ ?_
  simp only [a, b]
  ring

end Rel

/-! ### `k = 3` and `k = 1`: the series `Φ_±` -/

/-- `Φ(W) = Σ_{ν≥1} s^{ν²}W^ν/(a; s⁴)_ν`; `Φ₊` is `a = s²`, `Φ₋` is `a = −s²`. -/
def n22_Φ (s a W : ℂ) : ℂ :=
  ∑' n : ℕ, s ^ ((n + 1) ^ 2) * W ^ (n + 1) / qPochhammer a (s ^ 4) (n + 1)

lemma n22_norm_s4_le (hs : ‖s‖ < 1) : ‖s ^ 4‖ ≤ ‖s ^ 2‖ := by
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg s) hs.le (by norm_num)

lemma n22_Φ_den_ne (hs : ‖s‖ < 1) {a : ℂ} (ha : ‖a‖ ≤ ‖s ^ 2‖) (n : ℕ) :
    qPochhammer a (s ^ 4) n ≠ 0 :=
  n22_qp_ne (norm_sq_lt_one hs) ha (n22_norm_s4_le hs) n

lemma n22_choose_le_sq (k : ℕ) : k.choose 2 ≤ k ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

lemma n22_hasSum_Φ (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {a : ℂ} (ha : ‖a‖ ≤ ‖s ^ 2‖) (W : ℂ) :
    HasSum (fun n : ℕ ↦ s ^ ((n + 1) ^ 2) * W ^ (n + 1) / qPochhammer a (s ^ 4) (n + 1))
      (n22_Φ s a W) := by
  have hc := qPochhammerInf_norm_pos (norm_sq_lt_one hs)
  have hg := (summable_nat_add_iff 1).mpr
    ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hs0) hs ‖W‖).div_const
      (qPochhammerInf ‖s ^ 2‖ ‖s ^ 2‖))
  refine (Summable.of_norm_bounded hg fun n ↦ ?_).hasSum
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  refine div_le_div₀ (by positivity) ?_ hc
    (n22_norm_qp_ge (norm_sq_lt_one hs) ha (n22_norm_s4_le hs) _)
  gcongr ?_ * _
  exact pow_le_pow_of_le_one (norm_nonneg s) hs.le (n22_choose_le_sq _)

/-- The functional equation `Φ₊(W) = p⁻¹Φ₊(Wp²) + p^{1/2}W·[1 + Φ₊(Wp)]`. -/
lemma n22_Φ_fe (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (W : ℂ) : n22_Φ s (s ^ 2) W = (s ^ 2)⁻¹ *
    n22_Φ s (s ^ 2) (W * s ^ 4) + s * W * (1 + n22_Φ s (s ^ 2) (W * s ^ 2)) := by
  have h1 := (n22_hasSum_Φ hs0 hs le_rfl (W * s ^ 4)).mul_left (s ^ 2)⁻¹
  have h2 : HasSum (fun n : ℕ ↦ s * W * (if n = 0 then 1 else
      s ^ ((n - 1 + 1) ^ 2) * (W * s ^ 2) ^ (n - 1 + 1) /
        qPochhammer (s ^ 2) (s ^ 4) (n - 1 + 1)))
      (s * W * (1 + n22_Φ s (s ^ 2) (W * s ^ 2))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [mul_add, mul_one, add_sub_cancel_left]
    exact (n22_hasSum_Φ hs0 hs le_rfl (W * s ^ 2)).mul_left _
  refine (n22_hasSum_Φ hs0 hs le_rfl W).unique ((h1.add h2).congr_fun fun n ↦ ?_)
  have hd : ∀ k, qPochhammer (s ^ 2) (s ^ 4) k ≠ 0 := n22_Φ_den_ne hs le_rfl
  rcases n with _ | m
  · have h1 : (1 : ℂ) - s ^ 2 ≠ 0 := by simpa [qPochhammer] using hd 1
    simp only [↓reduceIte, qPochhammer, Finset.prod_range_one, pow_zero, mul_one,
      zero_add, one_pow, pow_one]
    field_simp
    ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := hd (m + 1)
    have h2 := hd (m + 1 + 1)
    rw [n22_qp_succ _ _ (m + 1)] at h2 ⊢
    have h3 := right_ne_zero_of_mul h2
    field_simp
    ring

/-- `Φ₊(c·s) = Σ cⁿ⁺¹p^{(n+1)(n+2)/2}/(p; p²)_{n+1}`. -/
lemma n22_Φ_up (c : ℂ) : n22_Φ s (s ^ 2) (c * s) = ∑' n : ℕ, c ^ (n + 1) *
    (s ^ 2) ^ ((n + 1) * (n + 2) / 2) / qPochhammer (s ^ 2) ((s ^ 2) ^ 2) (n + 1) := by
  rw [n22_Φ, show (s ^ 2) ^ 2 = s ^ 4 by ring]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul, ve_two_div (n + 1)]
  ring

/-- `Φ₊(c·s⁻¹) = Σ cⁿ⁺¹p^{n(n+1)/2}/(p; p²)_{n+1}`. -/
lemma n22_Φ_dn (hs0 : s ≠ 0) (c : ℂ) : n22_Φ s (s ^ 2) (c * s⁻¹) = ∑' n : ℕ, c ^ (n + 1) *
    (s ^ 2) ^ (n * (n + 1) / 2) / qPochhammer (s ^ 2) ((s ^ 2) ^ 2) (n + 1) := by
  rw [n22_Φ, show (s ^ 2) ^ 2 = s ^ 4 by ring]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul, ve_two_div n, mul_pow, inv_pow]
  have e : s ^ ((n + 1) ^ 2) * (s ^ (n + 1))⁻¹ = s ^ (n * (n + 1)) := by
    rw [show (n + 1) ^ 2 = n * (n + 1) + (n + 1) by ring, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hs0), mul_one]
  rw [← e]
  ring

/-- Lemma P93 (k = 3) at a complex nome: `Φ₊(p^{1/2}) = ψ(p)`, `Φ₊(−p^{1/2}) = ψ^♭(p)`,
`Φ₊(p^{−3/2}) = (1 + φ(p) + ψ(p))/p`, `Φ₊(−p^{−3/2}) = (ψ^♭(p) − 1 − φ^♭(p))/p`. -/
theorem n22_k3 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n22_Φ s (s ^ 2) s = n22_tψ (s ^ 2) ∧
    n22_Φ s (s ^ 2) (-s) = n22_tψb (s ^ 2) ∧
    n22_Φ s (s ^ 2) (s ^ 3)⁻¹ = (1 + n22_tφ (s ^ 2) + n22_tψ (s ^ 2)) / s ^ 2 ∧
    n22_Φ s (s ^ 2) (-(s ^ 3)⁻¹) = (n22_tψb (s ^ 2) - 1 - n22_tφb (s ^ 2)) / s ^ 2 := by
  have a1 : n22_Φ s (s ^ 2) s = n22_tψ (s ^ 2) := by
    have h := n22_Φ_up (s := s) 1
    rw [one_mul] at h
    rw [h, n22_tψ]; simp only [one_pow, one_mul]
  have a2 : n22_Φ s (s ^ 2) (-s) = n22_tψb (s ^ 2) := by
    rw [neg_eq_neg_one_mul, n22_Φ_up, n22_tψb]
  have b1 : n22_Φ s (s ^ 2) s⁻¹ = n22_tφ (s ^ 2) := by
    have h := n22_Φ_dn hs0 1
    rw [one_mul] at h
    rw [h, n22_tφ]; simp only [one_pow, one_mul]
  have b2 : n22_Φ s (s ^ 2) (-s⁻¹) = n22_tφb (s ^ 2) := by
    rw [neg_eq_neg_one_mul, n22_Φ_dn hs0, n22_tφb]
  have f1 := n22_Φ_fe hs0 hs (s ^ 3)⁻¹
  have f2 := n22_Φ_fe hs0 hs (-(s ^ 3)⁻¹)
  have e1 : (s ^ 3)⁻¹ * s ^ 4 = s := by field_simp
  have e2 : (s ^ 3)⁻¹ * s ^ 2 = s⁻¹ := by field_simp
  rw [neg_mul, neg_mul, e1, e2, a2, b2] at f2
  rw [e1, e2, a1, b1] at f1
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [f1]; field_simp; ring
  · rw [f2]; field_simp; ring

lemma n22_sign1 {J : ℂ} (hJ : J ^ 2 = -1) (ν : ℕ) :
    (1 + J) * J ^ ν = (-1) ^ (ν * (ν + 1) / 2) * (1 + J * (-1) ^ ν) := by
  induction ν using Nat.strong_induction_on with
  | _ ν ih =>
    rcases lt_or_ge ν 4 with hs | hs
    · interval_cases ν
      · simp
      · norm_num; linear_combination hJ
      · norm_num; linear_combination (1 + J) * hJ
      · norm_num; linear_combination (J ^ 2 + J - 1) * hJ
    · obtain ⟨t, rfl⟩ : ∃ t, ν = t + 4 := ⟨ν - 4, by omega⟩
      have h := ih t (by omega)
      have hT : (t + 4) * (t + 4 + 1) / 2 = t * (t + 1) / 2 + 2 * (2 * t + 5) := by
        rw [show (t + 4) * (t + 4 + 1) = t * (t + 1) + (2 * t + 5) * 2 * 2 by ring,
          Nat.add_mul_div_right _ _ two_pos]; ring
      have j4 : J ^ 4 = 1 := by linear_combination (J ^ 2 - 1) * hJ
      rw [hT, pow_add (-1 : ℂ) _ (2 * (2 * t + 5)), pow_mul, neg_one_sq, one_pow, mul_one,
        pow_add J, pow_add (-1 : ℂ) t 4, j4]
      norm_num
      linear_combination h

lemma n22_hasSum_ψ (hq : ‖q‖ < 1) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    Summable fun n : ℕ ↦ c n * q ^ ((n + 1) * (n + 2) / 2) / qPochhammer q (q ^ 2) (n + 1) :=
  n22_summ hq (qPochhammerInf_norm_pos hq) hc
    (fun n ↦ n22_norm_qp_ge hq le_rfl (n22_norm_sq_le hq) _)
    fun n ↦ by have := (ve_tri_ge n).2; omega

/-- Lemma P93 (k = 1), the general form: `Φ₋(J·p^{1/2})·(1 + J) = ψ(−p) + J·ψ^♭(−p)` for any
`J` with `J² = −1`. -/
lemma n22_k1_aux (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {J : ℂ} (hJ : J ^ 2 = -1) :
    n22_Φ s (-(s ^ 2)) (J * s) * (1 + J) = n22_tψ (-(s ^ 2)) + J * n22_tψb (-(s ^ 2)) := by
  have hq : ‖-(s ^ 2)‖ < 1 := by rw [norm_neg]; exact norm_sq_lt_one hs
  have h1 : HasSum (fun n : ℕ ↦ (-(s ^ 2)) ^ ((n + 1) * (n + 2) / 2) /
      qPochhammer (-(s ^ 2)) ((-(s ^ 2)) ^ 2) (n + 1)) (n22_tψ (-(s ^ 2))) :=
    ((n22_hasSum_ψ hq (fun _ ↦ (1 : ℂ)) fun _ ↦ by simp).congr fun n ↦ by simp).hasSum
  have h2 := (n22_hasSum_ψ hq (fun n ↦ (-1 : ℂ) ^ (n + 1)) fun n ↦ n22_norm_sign _).hasSum
  have h3 := (n22_hasSum_Φ hs0 hs (a := -(s ^ 2)) (by rw [norm_neg]) (J * s)).mul_right (1 + J)
  refine h3.unique ((h1.add (h2.mul_left J)).congr_fun fun n ↦ ?_)
  rw [neg_sq, ← pow_mul, neg_pow, ← pow_mul, ve_two_div (n + 1)]
  have hs' := n22_sign1 hJ (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at hs' ⊢
  have epp : s ^ ((n + 1) * (n + 2)) = s ^ ((n + 1) ^ 2) * s ^ (n + 1) := by
    rw [← pow_add]; ring_nf
  rw [show 2 * 2 = 4 from rfl, mul_pow, epp]
  linear_combination (s ^ ((n + 1) ^ 2) * s ^ (n + 1) /
    qPochhammer (-(s ^ 2)) (s ^ 4) (n + 1)) * hs'

/-- Lemma P93 (k = 1) at a complex nome: `Φ₋(±i·p^{1/2}) = (ψ(−p) ± i·ψ^♭(−p))/(1 ± i)`. -/
theorem n22_k1 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n22_Φ s (-(s ^ 2)) (I * s) = (n22_tψ (-(s ^ 2)) + I * n22_tψb (-(s ^ 2))) / (1 + I) ∧
    n22_Φ s (-(s ^ 2)) (-I * s) = (n22_tψ (-(s ^ 2)) - I * n22_tψb (-(s ^ 2))) / (1 - I) := by
  have hJ : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  have hp : (1 : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hm : (1 : ℂ) - I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  constructor
  · rw [eq_div_iff hp, n22_k1_aux hs0 hs I_sq]
  · rw [eq_div_iff hm, sub_eq_add_neg, n22_k1_aux hs0 hs hJ, neg_mul, ← sub_eq_add_neg]

/-! ### `k = 2`: the even and odd parts of `𝔇` -/

/-- `D_e = Σ_l (−1)^l Q̃^{l²+l−2Nl}/(−Q̃; Q̃)_{2l}`. -/
def n22_DE (s : ℂ) (N : ℤ) : ℂ :=
  ∑' l : ℕ, (-1) ^ l * s ^ (4 * ((l : ℤ) ^ 2 + l - 2 * N * l)) /
    qPochhammer (-(s ^ 4)) (s ^ 4) (2 * l)

/-- `D_o = Q̃^{3/4−N}·Σ_l (−1)^l Q̃^{l²+2l−2Nl}/(−Q̃; Q̃)_{2l+1}`. -/
def n22_DO (s : ℂ) (N : ℤ) : ℂ :=
  s ^ (3 - 4 * N) * ∑' l : ℕ, (-1) ^ l * s ^ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * N * l)) /
    qPochhammer (-(s ^ 4)) (s ^ 4) (2 * l + 1)

lemma n22_summ_z (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (A : ℤ) {c : ℝ} (hc : 0 < c) (d : ℕ → ℂ)
    (hd : ∀ l, c ≤ ‖d l‖) :
    Summable fun l : ℕ ↦ (-1) ^ l * s ^ (4 * ((l : ℤ) ^ 2 + A * l)) / d l := by
  have hρ : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (norm_nonneg s) hs).mul_left
    (‖s‖ ^ (-((4 * A - 1) ^ 2)))).div_const c) fun l ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow]
  refine div_le_div₀ (by positivity) ?_ hc (hd l)
  rw [← zpow_natCast ‖s‖ l, ← zpow_add₀ hρ.ne']
  refine zpow_le_zpow_right_of_le_one₀ hρ hs.le ?_
  nlinarith [sq_nonneg (4 * (l : ℤ) + (4 * A - 1)), sq_nonneg (4 * A - 1)]

lemma n22_hasSum_DE (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (N : ℤ) :
    HasSum (fun l : ℕ ↦ (-1) ^ l * s ^ (4 * ((l : ℤ) ^ 2 + l - 2 * N * l)) /
      qPochhammer (-(s ^ 4)) (s ^ 4) (2 * l)) (n22_DE s N) :=
  ((n22_summ_z hs0 hs (1 - 2 * N) (qPochhammerInf_norm_pos (n22_norm_r4 hs)) _
    fun l ↦ n22_norm_neg_qp_ge hs _).congr fun l ↦ by congr 3; ring).hasSum

lemma n22_hasSum_DO (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (N : ℤ) :
    HasSum (fun l : ℕ ↦ s ^ (3 - 4 * N) * ((-1) ^ l *
      s ^ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * N * l)) /
        qPochhammer (-(s ^ 4)) (s ^ 4) (2 * l + 1))) (n22_DO s N) :=
  ((n22_summ_z hs0 hs (2 - 2 * N) (qPochhammerInf_norm_pos (n22_norm_r4 hs)) _
    fun l ↦ n22_norm_neg_qp_ge hs _).congr fun l ↦ by congr 3; ring).hasSum.mul_left _

lemma n22_zpl (s : ℂ) (z : ℤ) (l : ℕ) : (s ^ z) ^ l = s ^ (z * l) := by
  rw [← zpow_natCast, ← zpow_mul]

lemma n22_zadd (hs0 : s ≠ 0) (a : ℕ) (z : ℤ) : s ^ a * s ^ z = s ^ ((a : ℤ) + z) := by
  rw [← zpow_natCast, ← zpow_add₀ hs0]

/-- Lemma P93 (k = 2), the splitting, at a complex nome: at `Ỹ₀ = −i(−1)ʲQ̃^{1/4−N}`,
`𝔇(σỸ₀) = D_e − σi(−1)ʲD_o` for `σ = ±1` (`𝔇_± = D_e ∓ i(−1)ʲD_o`). -/
theorem n22_k2_split (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (j N : ℤ) {σ : ℂ} (hσ : σ ^ 2 = 1) :
    n22_D s (σ * (-I * (-1) ^ j * s ^ (1 - 4 * N))) =
      n22_DE s N - σ * I * (-1) ^ j * n22_DO s N := by
  set Y := σ * (-I * (-1) ^ j * s ^ (1 - 4 * N)) with hYd
  have he : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hY2 : Y ^ 2 = -(s ^ (2 - 8 * N)) := by
    have : (s ^ (1 - 4 * N)) ^ 2 = s ^ (2 - 8 * N) := by
      rw [n22_zpl]; congr 1; push_cast; ring
    rw [hYd, mul_pow, mul_pow, mul_pow, neg_sq, hσ, I_sq, he, this]; ring
  have hD := n22_hasSum_D hs0 hs Y
  refine hD.unique (HasSum.even_add_odd ((n22_hasSum_DE hs0 hs N).congr_fun fun l ↦ ?_)
    (((n22_hasSum_DO hs0 hs N).mul_left (-(σ * I * (-1) ^ j))).congr_fun fun l ↦ ?_)) |>.trans
    (by ring)
  · rw [n22_Dt, pow_mul Y 2 l, hY2, neg_pow, n22_zpl]
    have key : s ^ (2 * l * (2 * l + 1)) * s ^ ((2 - 8 * N) * l) =
        s ^ (4 * ((l : ℤ) ^ 2 + l - 2 * N * l)) := by
      rw [n22_zadd hs0]; congr 1; push_cast; ring
    rw [← key]; ring
  · rw [n22_Dt, pow_succ Y, pow_mul Y 2 l, hY2, neg_pow, n22_zpl, hYd]
    have key : s ^ ((2 * l + 1) * (2 * l + 1 + 1)) * s ^ ((2 - 8 * N) * l) * s ^ (1 - 4 * N) =
        s ^ (3 - 4 * N) * s ^ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * N * l)) := by
      rw [n22_zadd hs0, ← zpow_add₀ hs0, ← zpow_add₀ hs0]; congr 1; push_cast; ring
    linear_combination (-σ * I * (-1) ^ j * (-1) ^ l /
      qPochhammer (-(s ^ 4)) (s ^ 4) (2 * l + 1)) * key

lemma n22_q4e (s : ℂ) (k : ℕ) (z : ℤ) (h : 4 * (k : ℤ) = z) : (s ^ 4) ^ k = s ^ z := by
  rw [← h, ← pow_mul, ← zpow_natCast]; push_cast; rfl

/-- `N = 0`: `D_e = X₁(Q̃)`. -/
lemma n22_DE0 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : n22_DE s 0 = n22_tX1 (s ^ 4) :=
  (n22_hasSum_DE hs0 hs 0).unique ((n22_hasSum_X1 (n22_norm_r4 hs)).congr_fun fun l ↦ by
    rw [n22_q4e s _ (4 * ((l : ℤ) ^ 2 + l - 2 * 0 * l)) (by push_cast; ring)])

/-- `N = 0`: `D_o = Q̃^{−1/4}χ(Q̃)`. -/
lemma n22_DO0 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : n22_DO s 0 = s⁻¹ * n22_tχ (s ^ 4) :=
  (n22_hasSum_DO hs0 hs 0).unique (((n22_hasSum_χ (n22_norm_r4 hs)).mul_left _).congr_fun
    fun l ↦ by
      rw [n22_q4e s _ (4 * ((l : ℤ) ^ 2 + 2 * l) + 4) (by push_cast; ring), zpow_add₀ hs0,
        ← zpow_neg_one, show (3 : ℤ) - 4 * 0 = -1 + 4 by norm_num, zpow_add₀ hs0]
      ring_nf)

/-- `N = 1`: `D_e = 2 − χ₁(Q̃) − X₁(Q̃)`. -/
lemma n22_DE1 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n22_DE s 1 = 2 - n22_tχ1 (s ^ 4) - n22_tX1 (s ^ 4) :=
  (n22_hasSum_DE hs0 hs 1).unique ((n22_rel_X1 (n22_norm_r4 hs)).congr_fun fun l ↦ by
    rw [n22_q4e s _ (4 * ((l : ℤ) ^ 2 + l - 2 * 1 * l))
      (by rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero l)]; push_cast; ring)])

/-- `N = 1`: `D_o = Q̃^{−1/4}(X(Q̃) − χ(Q̃))`. -/
lemma n22_DO1 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n22_DO s 1 = s⁻¹ * (n22_tX (s ^ 4) - n22_tχ (s ^ 4)) :=
  (n22_hasSum_DO hs0 hs 1).unique (((n22_rel_X (n22_norm_r4 hs)).mul_left _).congr_fun
    fun l ↦ by
      rw [n22_q4e s _ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * 1 * l)) (by push_cast; ring),
        show (3 : ℤ) - 4 * 1 = -1 by norm_num, zpow_neg_one])

end MockTheta.N22
